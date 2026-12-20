/-
Copyright (c) 2026 Zayn Blore. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zayn Blore
-/
module

public import CsdLean4.RecordLayer.UnifiedHexaRun

/-!
# Three carriers, with an observable of any two of them

**Category:** 7-SigmaLayer (the record layer; the geometry half of records→spacetime).
BACKLOG #446 (towards #298; the cone route, one carrier read by two pointers). No new assumption.

In `sixCarrier_run` each pointer has its own carrier. Here three carriers form one composite,
with index `(ν₁ × ν₂) × ν₃`, and an observable `G` of the ordered pair `(ν_i, ν_j)` is read on
the composite as `pairObs σ G`: `G ⊗ 1` on `(ν_i × ν_j) × ν_k`, relabelled by the equivalence `σ`
with `(ν₁ × ν₂) × ν₃`. Along the uncoupled orbit of a product ray its accumulated expectation is
that of `G` along the orbit of the two carriers alone, so one carrier can enter the observables
of several pointers.

* `pairObs`, `pairObs_isHermitian`, `arenaObs_pairObs`;
* `pairEquiv12`, `pairEquiv21`, `pairEquiv13`, `pairEquiv31`, `pairEquiv23`, `pairEquiv32` —
  the six relabellings; `prodRay_pairEquiv12` … `prodRay_pairEquiv32` — each carries the
  product ray of the three carriers, in its order, to the product ray in the fixed order;
* `arenaKick_idxFreeU_three` — a product ray of three carriers stays a product;
* ★★ `freeShift_pair12` … `freeShift_pair32` — **the displacement of a pointer coupled to an
  observable of two of the three carriers is the displacement for those two carriers alone.**

## Exact scope

* **A product start and the uncoupled orbit only.** The statements are about `freeShift`, the
  displacement along the composite's uncoupled orbit from a product ray. They say nothing about
  a ray that is not a product, and nothing about a fibre where a profile does not vanish.
* **Any three carriers and any observables.** No clock, gate or lattice is used here.

References: `specs/BACKLOG.md` #446, #405; `specs/unified-record-spacetime-plan.md` (UA-18,
UD-170, UD-317, UD-344); `RecordLayer/UnifiedPentaRun.lean` (`freeShift`);
`RecordLayer/UnifiedCoincidenceFlow.lean` (`arenaKick_idxFreeU_composite`);
`RecordLayer/UnifiedTriCarrier.lean` (#405: gates between a messenger and one member of a
composite); `CV/ArenaIndexBridge.lean` (`idxArenaEquiv`, `arenaObs_reindex`);
`CV/ProductRay.lean` (`prodRay`, `prodRay_mk`, `arenaObs_kronecker_one`); `specs/future-work.md`.
-/

@[expose] public section

noncomputable section

open CSD.CV CSD.LF4 Projectivization Matrix.UnitaryGroup MeasureTheory NormedSpace Set
open scoped Manifold ContDiff Matrix Matrix.Norms.L2Operator LinearAlgebra.Projectivization
open scoped Topology Kronecker RealInnerProductSpace

namespace CSD.RecordLayer

/-! ### An observable of two carriers read on a relabelled composite -/

section PairObs

variable {ι κ μ T : Type*} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ] [Fintype μ]
  [DecidableEq μ] [Fintype T] [DecidableEq T]

/-- **An observable of two carriers read on a composite with a third**: `G ⊗ 1`, relabelled
by `σ`. -/
def pairObs (σ : (ι × κ) × μ ≃ T) (G : Matrix (ι × κ) (ι × κ) ℂ) : Matrix T T ℂ :=
  Matrix.reindex σ σ (G ⊗ₖ (1 : Matrix μ μ ℂ))

omit [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ] [Fintype μ] [Fintype T]
  [DecidableEq T] in
theorem pairObs_isHermitian (σ : (ι × κ) × μ ≃ T) {G : Matrix (ι × κ) (ι × κ) ℂ}
    (hG : G.IsHermitian) : (pairObs (μ := μ) σ G).IsHermitian :=
  (kronecker_isHermitian hG Matrix.isHermitian_one).reindex σ

omit [DecidableEq ι] [DecidableEq κ] [DecidableEq T] in
/-- On the relabelled product ray the observable reads the two carriers only. -/
theorem arenaObs_pairObs (σ : (ι × κ) × μ ≃ T) (G : Matrix (ι × κ) (ι × κ) ℂ)
    (p : GenArena ι) (q : GenArena κ) (r : GenArena μ) :
    arenaObs (pairObs σ G) (idxArenaEquiv σ (prodRay (prodRay p q) r))
      = arenaObs G (prodRay p q) := by
  rw [pairObs, arenaObs_reindex, arenaObs_kronecker_one]

omit [DecidableEq ι] [DecidableEq κ] [DecidableEq T] in
/-- The same, for a ray known to be the relabelled product ray. -/
theorem arenaObs_pairObs_of_eq (σ : (ι × κ) × μ ≃ T) (G : Matrix (ι × κ) (ι × κ) ℂ)
    {p : GenArena ι} {q : GenArena κ} {r : GenArena μ} {P : GenArena T}
    (h : idxArenaEquiv σ (prodRay (prodRay p q) r) = P) :
    arenaObs (pairObs σ G) P = arenaObs G (prodRay p q) := by
  rw [← h, arenaObs_pairObs]

end PairObs

/-! ### The six relabellings -/

section Equivs

variable (α β γ : Type*)

/-- The relabelling of `(α × β) × γ` as `(α × β) × γ`. -/
def pairEquiv12 : (α × β) × γ ≃ (α × β) × γ where
  toFun s := ((s.1.1, s.1.2), s.2)
  invFun t := ((t.1.1, t.1.2), t.2)
  left_inv _ := rfl
  right_inv _ := rfl

/-- The relabelling of `(β × α) × γ` as `(α × β) × γ`. -/
def pairEquiv21 : (β × α) × γ ≃ (α × β) × γ where
  toFun s := ((s.1.2, s.1.1), s.2)
  invFun t := ((t.1.2, t.1.1), t.2)
  left_inv _ := rfl
  right_inv _ := rfl

/-- The relabelling of `(α × γ) × β` as `(α × β) × γ`. -/
def pairEquiv13 : (α × γ) × β ≃ (α × β) × γ where
  toFun s := ((s.1.1, s.2), s.1.2)
  invFun t := ((t.1.1, t.2), t.1.2)
  left_inv _ := rfl
  right_inv _ := rfl

/-- The relabelling of `(γ × α) × β` as `(α × β) × γ`. -/
def pairEquiv31 : (γ × α) × β ≃ (α × β) × γ where
  toFun s := ((s.1.2, s.2), s.1.1)
  invFun t := ((t.2, t.1.1), t.1.2)
  left_inv _ := rfl
  right_inv _ := rfl

/-- The relabelling of `(β × γ) × α` as `(α × β) × γ`. -/
def pairEquiv23 : (β × γ) × α ≃ (α × β) × γ where
  toFun s := ((s.2, s.1.1), s.1.2)
  invFun t := ((t.1.2, t.2), t.1.1)
  left_inv _ := rfl
  right_inv _ := rfl

/-- The relabelling of `(γ × β) × α` as `(α × β) × γ`. -/
def pairEquiv32 : (γ × β) × α ≃ (α × β) × γ where
  toFun s := ((s.2, s.1.2), s.1.1)
  invFun t := ((t.2, t.1.2), t.1.1)
  left_inv _ := rfl
  right_inv _ := rfl

end Equivs

/-! ### The product ray of three carriers under the relabellings -/

section Rays

variable {α β γ : Type*} [Fintype α] [DecidableEq α] [Fintype β] [DecidableEq β] [Fintype γ]
  [DecidableEq γ]

omit [DecidableEq α] [DecidableEq β] [DecidableEq γ] in
theorem prodRay_pairEquiv12 (p₁ : GenArena α) (p₂ : GenArena β) (p₃ : GenArena γ) :
    idxArenaEquiv (pairEquiv12 α β γ) (prodRay (prodRay p₁ p₂) p₃)
      = prodRay (prodRay p₁ p₂) p₃ := by
  induction p₁ using Projectivization.ind with | h u hu
  induction p₂ using Projectivization.ind with | h v hv
  induction p₃ using Projectivization.ind with | h w hw
  simp only [prodRay_mk, idxArenaEquiv_mk]
  refine (Projectivization.mk_eq_mk_iff' ℂ _ _ _ _).mpr ⟨1, ?_⟩
  rw [one_smul]
  refine PiLp.ext fun t => ?_
  change u t.1.1 * v t.1.2 * w t.2 = u t.1.1 * v t.1.2 * w t.2
  ring

omit [DecidableEq α] [DecidableEq β] [DecidableEq γ] in
theorem prodRay_pairEquiv21 (p₁ : GenArena α) (p₂ : GenArena β) (p₃ : GenArena γ) :
    idxArenaEquiv (pairEquiv21 α β γ) (prodRay (prodRay p₂ p₁) p₃)
      = prodRay (prodRay p₁ p₂) p₃ := by
  induction p₁ using Projectivization.ind with | h u hu
  induction p₂ using Projectivization.ind with | h v hv
  induction p₃ using Projectivization.ind with | h w hw
  simp only [prodRay_mk, idxArenaEquiv_mk]
  refine (Projectivization.mk_eq_mk_iff' ℂ _ _ _ _).mpr ⟨1, ?_⟩
  rw [one_smul]
  refine PiLp.ext fun t => ?_
  change u t.1.1 * v t.1.2 * w t.2 = v t.1.2 * u t.1.1 * w t.2
  ring

omit [DecidableEq α] [DecidableEq β] [DecidableEq γ] in
theorem prodRay_pairEquiv13 (p₁ : GenArena α) (p₂ : GenArena β) (p₃ : GenArena γ) :
    idxArenaEquiv (pairEquiv13 α β γ) (prodRay (prodRay p₁ p₃) p₂)
      = prodRay (prodRay p₁ p₂) p₃ := by
  induction p₁ using Projectivization.ind with | h u hu
  induction p₂ using Projectivization.ind with | h v hv
  induction p₃ using Projectivization.ind with | h w hw
  simp only [prodRay_mk, idxArenaEquiv_mk]
  refine (Projectivization.mk_eq_mk_iff' ℂ _ _ _ _).mpr ⟨1, ?_⟩
  rw [one_smul]
  refine PiLp.ext fun t => ?_
  change u t.1.1 * v t.1.2 * w t.2 = u t.1.1 * w t.2 * v t.1.2
  ring

omit [DecidableEq α] [DecidableEq β] [DecidableEq γ] in
theorem prodRay_pairEquiv31 (p₁ : GenArena α) (p₂ : GenArena β) (p₃ : GenArena γ) :
    idxArenaEquiv (pairEquiv31 α β γ) (prodRay (prodRay p₃ p₁) p₂)
      = prodRay (prodRay p₁ p₂) p₃ := by
  induction p₁ using Projectivization.ind with | h u hu
  induction p₂ using Projectivization.ind with | h v hv
  induction p₃ using Projectivization.ind with | h w hw
  simp only [prodRay_mk, idxArenaEquiv_mk]
  refine (Projectivization.mk_eq_mk_iff' ℂ _ _ _ _).mpr ⟨1, ?_⟩
  rw [one_smul]
  refine PiLp.ext fun t => ?_
  change u t.1.1 * v t.1.2 * w t.2 = w t.2 * u t.1.1 * v t.1.2
  ring

omit [DecidableEq α] [DecidableEq β] [DecidableEq γ] in
theorem prodRay_pairEquiv23 (p₁ : GenArena α) (p₂ : GenArena β) (p₃ : GenArena γ) :
    idxArenaEquiv (pairEquiv23 α β γ) (prodRay (prodRay p₂ p₃) p₁)
      = prodRay (prodRay p₁ p₂) p₃ := by
  induction p₁ using Projectivization.ind with | h u hu
  induction p₂ using Projectivization.ind with | h v hv
  induction p₃ using Projectivization.ind with | h w hw
  simp only [prodRay_mk, idxArenaEquiv_mk]
  refine (Projectivization.mk_eq_mk_iff' ℂ _ _ _ _).mpr ⟨1, ?_⟩
  rw [one_smul]
  refine PiLp.ext fun t => ?_
  change u t.1.1 * v t.1.2 * w t.2 = v t.1.2 * w t.2 * u t.1.1
  ring

omit [DecidableEq α] [DecidableEq β] [DecidableEq γ] in
theorem prodRay_pairEquiv32 (p₁ : GenArena α) (p₂ : GenArena β) (p₃ : GenArena γ) :
    idxArenaEquiv (pairEquiv32 α β γ) (prodRay (prodRay p₃ p₂) p₁)
      = prodRay (prodRay p₁ p₂) p₃ := by
  induction p₁ using Projectivization.ind with | h u hu
  induction p₂ using Projectivization.ind with | h v hv
  induction p₃ using Projectivization.ind with | h w hw
  simp only [prodRay_mk, idxArenaEquiv_mk]
  refine (Projectivization.mk_eq_mk_iff' ℂ _ _ _ _).mpr ⟨1, ?_⟩
  rw [one_smul]
  refine PiLp.ext fun t => ?_
  change u t.1.1 * v t.1.2 * w t.2 = w t.2 * v t.1.2 * u t.1.1
  ring

end Rays

/-! ### Three carriers: the orbit and the displacements -/

section Three

variable {ν₁ ν₂ ν₃ : Type*} [Fintype ν₁] [DecidableEq ν₁] [Fintype ν₂] [DecidableEq ν₂]
  [Fintype ν₃] [DecidableEq ν₃]
  {H₁ : Matrix ν₁ ν₁ ℂ} {H₂ : Matrix ν₂ ν₂ ℂ} {H₃ : Matrix ν₃ ν₃ ℂ}

omit [Fintype ν₁] [Fintype ν₂] [Fintype ν₃] in
/-- The composite of three Hermitian matrices is Hermitian. -/
theorem compositeH_three_isHermitian (h₁ : H₁.IsHermitian) (h₂ : H₂.IsHermitian)
    (h₃ : H₃.IsHermitian) : (compositeH (compositeH H₁ H₂) H₃).IsHermitian :=
  compositeH_isHermitian (compositeH_isHermitian h₁ h₂) h₃

variable (h₁ : H₁.IsHermitian) (h₂ : H₂.IsHermitian) (h₃ : H₃.IsHermitian)

/-- In a composite of three carriers a product ray stays a product, each carrier moving by its
own uncoupled propagator. -/
theorem arenaKick_idxFreeU_three (t : ℝ) (p₁ : GenArena ν₁) (p₂ : GenArena ν₂)
    (p₃ : GenArena ν₃) :
    arenaKick (idxFreeU (compositeH_three_isHermitian h₁ h₂ h₃) t) (prodRay (prodRay p₁ p₂) p₃)
      = prodRay (prodRay (arenaKick (idxFreeU h₁ t) p₁) (arenaKick (idxFreeU h₂ t) p₂))
          (arenaKick (idxFreeU h₃ t) p₃) := by
  rw [arenaKick_idxFreeU_composite (compositeH_isHermitian h₁ h₂) h₃,
    arenaKick_idxFreeU_composite h₁ h₂]

variable (z : ℝ) (p₁ : GenArena ν₁) (p₂ : GenArena ν₂) (p₃ : GenArena ν₃) (t : ℝ)

/-- ★★ An observable of the first and second carriers, in that order: its pointer's
displacement is that for those two carriers alone. -/
theorem freeShift_pair12 (G : Matrix (ν₁ × ν₂) (ν₁ × ν₂) ℂ) :
    freeShift (compositeH_three_isHermitian h₁ h₂ h₃) (pairObs (pairEquiv12 ν₁ ν₂ ν₃) G) z
        (prodRay (prodRay p₁ p₂) p₃) t
      = freeShift (compositeH_isHermitian h₁ h₂) G z (prodRay p₁ p₂) t := by
  simp only [freeShift, arenaKick_idxFreeU_three h₁ h₂ h₃,
    arenaKick_idxFreeU_composite h₁ h₂]
  exact congrArg (fun x => -2 * z * x) (intervalIntegral.integral_congr fun u _ =>
    arenaObs_pairObs_of_eq _ G (prodRay_pairEquiv12 _ _ _))

/-- ★★ An observable of the second and first carriers, in that order: its pointer's
displacement is that for those two carriers alone. -/
theorem freeShift_pair21 (G : Matrix (ν₂ × ν₁) (ν₂ × ν₁) ℂ) :
    freeShift (compositeH_three_isHermitian h₁ h₂ h₃) (pairObs (pairEquiv21 ν₁ ν₂ ν₃) G) z
        (prodRay (prodRay p₁ p₂) p₃) t
      = freeShift (compositeH_isHermitian h₂ h₁) G z (prodRay p₂ p₁) t := by
  simp only [freeShift, arenaKick_idxFreeU_three h₁ h₂ h₃,
    arenaKick_idxFreeU_composite h₂ h₁]
  exact congrArg (fun x => -2 * z * x) (intervalIntegral.integral_congr fun u _ =>
    arenaObs_pairObs_of_eq _ G (prodRay_pairEquiv21 _ _ _))

/-- ★★ An observable of the first and third carriers, in that order: its pointer's
displacement is that for those two carriers alone. -/
theorem freeShift_pair13 (G : Matrix (ν₁ × ν₃) (ν₁ × ν₃) ℂ) :
    freeShift (compositeH_three_isHermitian h₁ h₂ h₃) (pairObs (pairEquiv13 ν₁ ν₂ ν₃) G) z
        (prodRay (prodRay p₁ p₂) p₃) t
      = freeShift (compositeH_isHermitian h₁ h₃) G z (prodRay p₁ p₃) t := by
  simp only [freeShift, arenaKick_idxFreeU_three h₁ h₂ h₃,
    arenaKick_idxFreeU_composite h₁ h₃]
  exact congrArg (fun x => -2 * z * x) (intervalIntegral.integral_congr fun u _ =>
    arenaObs_pairObs_of_eq _ G (prodRay_pairEquiv13 _ _ _))

/-- ★★ An observable of the third and first carriers, in that order: its pointer's
displacement is that for those two carriers alone. -/
theorem freeShift_pair31 (G : Matrix (ν₃ × ν₁) (ν₃ × ν₁) ℂ) :
    freeShift (compositeH_three_isHermitian h₁ h₂ h₃) (pairObs (pairEquiv31 ν₁ ν₂ ν₃) G) z
        (prodRay (prodRay p₁ p₂) p₃) t
      = freeShift (compositeH_isHermitian h₃ h₁) G z (prodRay p₃ p₁) t := by
  simp only [freeShift, arenaKick_idxFreeU_three h₁ h₂ h₃,
    arenaKick_idxFreeU_composite h₃ h₁]
  exact congrArg (fun x => -2 * z * x) (intervalIntegral.integral_congr fun u _ =>
    arenaObs_pairObs_of_eq _ G (prodRay_pairEquiv31 _ _ _))

/-- ★★ An observable of the second and third carriers, in that order: its pointer's
displacement is that for those two carriers alone. -/
theorem freeShift_pair23 (G : Matrix (ν₂ × ν₃) (ν₂ × ν₃) ℂ) :
    freeShift (compositeH_three_isHermitian h₁ h₂ h₃) (pairObs (pairEquiv23 ν₁ ν₂ ν₃) G) z
        (prodRay (prodRay p₁ p₂) p₃) t
      = freeShift (compositeH_isHermitian h₂ h₃) G z (prodRay p₂ p₃) t := by
  simp only [freeShift, arenaKick_idxFreeU_three h₁ h₂ h₃,
    arenaKick_idxFreeU_composite h₂ h₃]
  exact congrArg (fun x => -2 * z * x) (intervalIntegral.integral_congr fun u _ =>
    arenaObs_pairObs_of_eq _ G (prodRay_pairEquiv23 _ _ _))

/-- ★★ An observable of the third and second carriers, in that order: its pointer's
displacement is that for those two carriers alone. -/
theorem freeShift_pair32 (G : Matrix (ν₃ × ν₂) (ν₃ × ν₂) ℂ) :
    freeShift (compositeH_three_isHermitian h₁ h₂ h₃) (pairObs (pairEquiv32 ν₁ ν₂ ν₃) G) z
        (prodRay (prodRay p₁ p₂) p₃) t
      = freeShift (compositeH_isHermitian h₃ h₂) G z (prodRay p₃ p₂) t := by
  simp only [freeShift, arenaKick_idxFreeU_three h₁ h₂ h₃,
    arenaKick_idxFreeU_composite h₃ h₂]
  exact congrArg (fun x => -2 * z * x) (intervalIntegral.integral_congr fun u _ =>
    arenaObs_pairObs_of_eq _ G (prodRay_pairEquiv32 _ _ _))

end Three

end CSD.RecordLayer
