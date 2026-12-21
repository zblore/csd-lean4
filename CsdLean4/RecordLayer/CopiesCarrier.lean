/-
Copyright (c) 2026 Zayn Blore. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zayn Blore
-/
module

public import CsdLean4.RecordLayer.UnifiedTripleCarrier
public import CsdLean4.RecordLayer.UnifiedPlacedStart

/-!
# A carrier of any number of copies of one system

**Category:** 7-SigmaLayer (the record layer; the geometry half of records→spacetime).
BACKLOG #447 (work package 2: many clocks in one flow), towards #298 and #446. No new
assumption.

`RecordLayer/UnifiedTripleCarrier.lean` has three carriers in one composite and the six
relabellings that bring a pair of them to the front. Six triangles with one resting clock need
thirteen clocks. This module has `n` copies of one system in one composite, for every `n`, and
for every pair of them a relabelling that brings the pair to the front.

* `CopiesIdx`, `copiesH`, `copiesH_isHermitian` — the index `ν × (ν × ⋯ × PUnit)` and the
  composite's matrix, each copy with the same `H` and no term between copies;
* `noCopyRay`, `eq_noCopyRay`, `copiesRay` — the product ray of `n` rays;
* ★★ `arenaKick_idxFreeU_copies` — **a product ray stays a product, each copy moving by its own
  propagator**;
* `swapFront`, `copiesExt`, ★ `copiesRay_ext` — the relabelling that brings copy `a` to the
  front, and what it does to a product ray;
* `copiesPairEquiv`, ★ `copiesRay_pair` — the same for a pair of copies, in either order;
* ★★★ `freeShift_copies_pair` — **an observable of two copies, read in the composite of
  `n + 2`: its pointer's displacement is that for those two copies alone**.

## Exact scope

* **No term between copies**: the composite's matrix is the sum of the copies' matrices. The
  statement is about the uncoupled orbit from a product ray.
* **A pair is given as a copy `a` and a position `b` among the others**; the second copy is
  `a.succAbove b`. Every ordered pair of different copies is of that form.
* **No clock or gate is chosen here.**

References: `RecordLayer/UnifiedTripleCarrier.lean` (`pairObs`, `arenaObs_pairObs_of_eq`,
`freeShift_pair12`); `RecordLayer/UnifiedCoincidenceFlow.lean`
(`arenaKick_idxFreeU_composite`); `RecordLayer/UnifiedPlacedStart.lean`
(`idxArenaEquiv_prodCongr_prodRay`, `idxArenaEquiv_refl`); `CV/ProductRay.lean` (`prodRay`);
`specs/BACKLOG.md` #447; `specs/future-work.md`.
-/

@[expose] public section

noncomputable section

open CSD.CV CSD.LF4 Projectivization Matrix.UnitaryGroup MeasureTheory NormedSpace Set
open scoped Manifold ContDiff Matrix Matrix.Norms.L2Operator LinearAlgebra.Projectivization
open scoped Topology Kronecker

namespace CSD.RecordLayer

universe u

/-! ### Changes of index of rays -/

section Index

variable {α β γ : Type*} [Fintype α] [Fintype β] [Fintype γ]

/-- A change of index after another. -/
theorem idxArenaEquiv_trans (σ : α ≃ β) (τ : β ≃ γ) (p : GenArena α) :
    idxArenaEquiv (σ.trans τ) p = idxArenaEquiv τ (idxArenaEquiv σ p) := by
  induction p using Projectivization.ind with | h u hu
  simp only [idxArenaEquiv_mk]
  refine (Projectivization.mk_eq_mk_iff' ℂ _ _ _ _).mpr ⟨1, ?_⟩
  rw [one_smul]
  exact PiLp.ext fun _ => rfl

/-- The product of three rays, bracketed the other way. -/
theorem prodRay_prodAssoc (p : GenArena α) (q : GenArena β) (r : GenArena γ) :
    idxArenaEquiv (Equiv.prodAssoc α β γ) (prodRay (prodRay p q) r)
      = prodRay p (prodRay q r) := by
  induction p using Projectivization.ind with | h u hu
  induction q using Projectivization.ind with | h v hv
  induction r using Projectivization.ind with | h w hw
  simp only [prodRay_mk, idxArenaEquiv_mk]
  refine (Projectivization.mk_eq_mk_iff' ℂ _ _ _ _).mpr ⟨1, ?_⟩
  rw [one_smul]
  refine PiLp.ext fun t => ?_
  change u t.1 * (v t.2.1 * w t.2.2) = u t.1 * v t.2.1 * w t.2.2
  ring

/-- The relabelling that exchanges the first two of three. -/
def swapFront (α β γ : Type*) : α × (β × γ) ≃ β × (α × γ) where
  toFun s := (s.2.1, (s.1, s.2.2))
  invFun t := (t.2.1, (t.1, t.2.2))
  left_inv _ := rfl
  right_inv _ := rfl

theorem prodRay_swapFront (p : GenArena α) (q : GenArena β) (r : GenArena γ) :
    idxArenaEquiv (swapFront α β γ) (prodRay p (prodRay q r)) = prodRay q (prodRay p r) := by
  induction p using Projectivization.ind with | h u hu
  induction q using Projectivization.ind with | h v hv
  induction r using Projectivization.ind with | h w hw
  simp only [prodRay_mk, idxArenaEquiv_mk]
  refine (Projectivization.mk_eq_mk_iff' ℂ _ _ _ _).mpr ⟨1, ?_⟩
  rw [one_smul]
  refine PiLp.ext fun t => ?_
  change v t.1 * (u t.2.1 * w t.2.2) = u t.2.1 * (v t.1 * w t.2.2)
  ring

end Index

/-! ### The composite of `n` copies -/

section Chain

variable (ν : Type u)

/-- **The index of `n` copies of a system with index `ν`**: `ν × (ν × ⋯ × PUnit)`. -/
def CopiesIdx : ℕ → Type u
  | 0 => PUnit
  | n + 1 => ν × CopiesIdx n

instance instFintypeCopiesIdx [Fintype ν] : ∀ n, Fintype (CopiesIdx ν n)
  | 0 => inferInstanceAs (Fintype PUnit)
  | n + 1 => letI := instFintypeCopiesIdx n
    inferInstanceAs (Fintype (ν × CopiesIdx ν n))

instance instDecidableEqCopiesIdx [DecidableEq ν] : ∀ n, DecidableEq (CopiesIdx ν n)
  | 0 => inferInstanceAs (DecidableEq PUnit)
  | n + 1 => letI := instDecidableEqCopiesIdx n
    inferInstanceAs (DecidableEq (ν × CopiesIdx ν n))

instance instNonemptyCopiesIdx [Nonempty ν] : ∀ n, Nonempty (CopiesIdx ν n)
  | 0 => inferInstanceAs (Nonempty PUnit)
  | n + 1 => letI := instNonemptyCopiesIdx n
    inferInstanceAs (Nonempty (ν × CopiesIdx ν n))

variable {ν} [Fintype ν] [DecidableEq ν]

/-- **The matrix of `n` copies**: each copy has `H`, and there is no term between copies. -/
def copiesH (H : Matrix ν ν ℂ) : ∀ n, Matrix (CopiesIdx ν n) (CopiesIdx ν n) ℂ
  | 0 => 0
  | n + 1 => (compositeH H (copiesH H n) :
      Matrix (ν × CopiesIdx ν n) (ν × CopiesIdx ν n) ℂ)

omit [Fintype ν] in
theorem copiesH_isHermitian {H : Matrix ν ν ℂ} (hH : H.IsHermitian) :
    ∀ n, (copiesH H n).IsHermitian
  | 0 => Matrix.isHermitian_zero
  | n + 1 => compositeH_isHermitian hH (copiesH_isHermitian hH n)

/-- The ray of the composite of no copies. -/
def noCopyRay : GenArena PUnit.{u + 1} :=
  Projectivization.mk ℂ (WithLp.toLp 2 fun _ => (1 : ℂ))
    (fun h => one_ne_zero (congrFun (congrArg WithLp.ofLp h) PUnit.unit))

/-- The composite of no copies has one ray. -/
theorem eq_noCopyRay (r : GenArena PUnit.{u + 1}) : r = noCopyRay := by
  induction r using Projectivization.ind with | h w hw
  refine (Projectivization.mk_eq_mk_iff' ℂ _ _ _ _).mpr ⟨w PUnit.unit, ?_⟩
  refine PiLp.ext fun x => ?_
  cases x
  show w PUnit.unit * 1 = w PUnit.unit
  rw [mul_one]

/-- **The product ray of `n` rays.** -/
def copiesRay : ∀ n, (Fin n → GenArena ν) → GenArena (CopiesIdx ν n)
  | 0 => fun _ => noCopyRay
  | n + 1 => fun p => (prodRay (p 0) (copiesRay n (Fin.tail p)) :
      GenArena (ν × CopiesIdx ν n))

/-- ★★ **A product ray of `n` copies stays a product**, each copy moving by its own uncoupled
propagator. -/
theorem arenaKick_idxFreeU_copies {H : Matrix ν ν ℂ} (hH : H.IsHermitian) (t : ℝ) :
    ∀ (n : ℕ) (p : Fin n → GenArena ν),
      arenaKick (idxFreeU (copiesH_isHermitian hH n) t) (copiesRay n p)
        = copiesRay n fun i => arenaKick (idxFreeU hH t) (p i)
  | 0, _ => eq_noCopyRay _
  | n + 1, p => by
    show arenaKick (idxFreeU (compositeH_isHermitian hH (copiesH_isHermitian hH n)) t)
        (prodRay (p 0) (copiesRay n (Fin.tail p))) = _
    rw [arenaKick_idxFreeU_composite hH (copiesH_isHermitian hH n),
      arenaKick_idxFreeU_copies hH t n]
    rfl

variable (ν) in
/-- **The relabelling that brings copy `a` of `n + 1` to the front.** -/
def copiesExt : ∀ (n : ℕ), Fin (n + 1) → (ν × CopiesIdx ν n ≃ CopiesIdx ν (n + 1))
  | 0 => fun _ => Equiv.refl _
  | n + 1 => fun a => Fin.cases (Equiv.refl _)
      (fun a' => ((swapFront ν ν (CopiesIdx ν n)).trans
        (Equiv.prodCongr (Equiv.refl ν) (copiesExt n a')) :
          ν × (ν × CopiesIdx ν n) ≃ ν × CopiesIdx ν (n + 1))) a

omit [DecidableEq ν] in
/-- ★ Copy `a` and the product of the others, relabelled, is the product of all. -/
theorem copiesRay_ext : ∀ (n : ℕ) (a : Fin (n + 1)) (p : Fin (n + 1) → GenArena ν),
    idxArenaEquiv (copiesExt ν n a) (prodRay (p a) (copiesRay n (a.removeNth p)))
      = copiesRay (n + 1) p
  | 0, a, p => by
    obtain rfl : a = 0 := Fin.fin_one_eq_zero a
    exact idxArenaEquiv_refl _
  | n + 1, a, p => by
    refine Fin.cases ?_ (fun a' => ?_) a
    · have e : (0 : Fin (n + 2)).removeNth p = Fin.tail p := by
        funext i
        simp [Fin.removeNth, Fin.tail]
      rw [e]
      exact idxArenaEquiv_refl _
    · have e0 : a'.succ.removeNth p 0 = p 0 := by
        simp [Fin.removeNth]
      have e1 : Fin.tail (a'.succ.removeNth p) = a'.removeNth (Fin.tail p) := by
        funext i
        simp [Fin.removeNth, Fin.tail]
      have h := copiesRay_ext n a' (Fin.tail p)
      show idxArenaEquiv ((swapFront ν ν (CopiesIdx ν n)).trans
          (Equiv.prodCongr (Equiv.refl ν) (copiesExt ν n a')))
          (prodRay (p a'.succ) (prodRay (a'.succ.removeNth p 0)
            (copiesRay n (Fin.tail (a'.succ.removeNth p)))))
        = prodRay (p 0) (copiesRay (n + 1) (Fin.tail p))
      rw [idxArenaEquiv_trans, prodRay_swapFront, idxArenaEquiv_prodCongr_prodRay,
        idxArenaEquiv_refl, e0, e1]
      exact congrArg (prodRay (p 0)) h

variable (ν) in
/-- **The relabelling that brings copies `a` and `a.succAbove b` of `n + 2` to the front**, in
that order. -/
def copiesPairEquiv (n : ℕ) (a : Fin (n + 2)) (b : Fin (n + 1)) :
    (ν × ν) × CopiesIdx ν n ≃ CopiesIdx ν (n + 2) :=
  (Equiv.prodAssoc ν ν (CopiesIdx ν n)).trans
    (((Equiv.prodCongr (Equiv.refl ν) (copiesExt ν n b)).trans (copiesExt ν (n + 1) a) :
      ν × (ν × CopiesIdx ν n) ≃ CopiesIdx ν (n + 2)))

omit [DecidableEq ν] in
/-- ★ Two copies and the product of the others, relabelled, is the product of all. -/
theorem copiesRay_pair (n : ℕ) (a : Fin (n + 2)) (b : Fin (n + 1))
    (p : Fin (n + 2) → GenArena ν) :
    idxArenaEquiv (copiesPairEquiv ν n a b)
        (prodRay (prodRay (p a) (p (a.succAbove b)))
          (copiesRay n (b.removeNth (a.removeNth p))))
      = copiesRay (n + 2) p := by
  have h1 := copiesRay_ext n b (a.removeNth p)
  have h2 := copiesRay_ext (n + 1) a p
  rw [copiesPairEquiv, idxArenaEquiv_trans, prodRay_prodAssoc, idxArenaEquiv_trans,
    idxArenaEquiv_prodCongr_prodRay, idxArenaEquiv_refl]
  exact (congrArg (fun r => idxArenaEquiv (copiesExt ν (n + 1) a) (prodRay (p a) r)) h1).trans h2

/-- ★★★ **An observable of two copies, read in the composite of `n + 2`.** Along the uncoupled
orbit from a product ray its pointer's displacement is that for those two copies alone. -/
theorem freeShift_copies_pair {H : Matrix ν ν ℂ} (hH : H.IsHermitian)
    (G : Matrix (ν × ν) (ν × ν) ℂ) (z : ℝ) (n : ℕ) (a : Fin (n + 2)) (b : Fin (n + 1))
    (p : Fin (n + 2) → GenArena ν) (t : ℝ) :
    freeShift (copiesH_isHermitian hH (n + 2)) (pairObs (copiesPairEquiv ν n a b) G) z
        (copiesRay (n + 2) p) t
      = freeShift (compositeH_isHermitian hH hH) G z (prodRay (p a) (p (a.succAbove b))) t := by
  simp only [freeShift, arenaKick_idxFreeU_copies hH, arenaKick_idxFreeU_composite hH hH]
  exact congrArg (fun x => -2 * z * x) (intervalIntegral.integral_congr fun u _ =>
    arenaObs_pairObs_of_eq _ G
      (copiesRay_pair n a b fun i => arenaKick (idxFreeU hH u) (p i)))

end Chain

end CSD.RecordLayer
