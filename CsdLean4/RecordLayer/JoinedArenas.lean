/-
Copyright (c) 2026 Zayn Blore. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zayn Blore
-/
module

public import CsdLean4.RecordLayer.StarCarrier

/-!
# Two arenas of gated pointers in one flow

**Category:** 7-SigmaLayer (the record layer; the geometry half of records→spacetime).
BACKLOG #447 (S8 of `specs/operational-spacetime-architecture.md`: one arena for the
conjuncts), towards #298 and #446. No new assumption.

Two carriers, each with its own gated pointers (`RecordLayer/TowerRun.lean`), are put in one
carrier with no term between them and all the pointers in one flow. From a prepared start, the
product of the two prepared rays with every pointer at `(1/12, 0)`, each pointer moves exactly
as in its own arena, so every tick count of either arena is a tick count of the joined one.

* `joinGate`, `joinStrength`, `joinGate_isHermitian` — the joined observables: those of the
  first arena on the first carrier, then those of the second on the second;
* `freeShift_one_kronecker` — an observable of the second carrier alone;
* `joinRun` — the joined run from the product of two rays;
* ★★ `joinRun_pointer_left`, `joinRun_pointer_right` — **each pointer of the joined run is at
  the angle it has in the run of its own arena, at every time**;
* ★★ `isTickCount_joinRun_left`, `isTickCount_joinRun_right` — **the tick counts are the
  same.**

## Exact scope

* **Prepared starts on the fibre where every profile vanishes**, and a product ray: there the
  pointers do not act back on the carriers. Nothing is said off that fibre; the back-action of
  all the pointers on both carriers would have to be bounded together.
* **No term between the two carriers.** Their matrices add.
* **Profiles `scaledTrainF c`**, one strength for each pointer, as in the arenas joined in this
  corpus.

References: `specs/BACKLOG.md` #447; `RecordLayer/StarCarrier.lean`
(`towerGatedRun_pointer_of_lift_eq_zero`, `freeShift_kronecker_one`,
`isTickCount_congr_proj`); `RecordLayer/TowerRun.lean` (`towerGatedRun`);
`RecordLayer/UnifiedCompositeCarrier.lean` (`compositeH`); `specs/future-work.md`.
-/

@[expose] public section

noncomputable section

open CSD.CV CSD.LF4 Projectivization Matrix.UnitaryGroup MeasureTheory NormedSpace Set
open scoped Manifold ContDiff Matrix Matrix.Norms.L2Operator LinearAlgebra.Projectivization
open scoped Topology Kronecker RealInnerProductSpace

namespace CSD.RecordLayer

section Join

variable {ν₁ ν₂ : Type*} [Fintype ν₁] [DecidableEq ν₁] [Fintype ν₂] [DecidableEq ν₂]

/-- **The observables of two arenas joined**: the first `n₁ + 1` are those of the first arena
on the first carrier, the rest those of the second arena on the second carrier. -/
def joinGate (G₁ : ℕ → Matrix ν₁ ν₁ ℂ) (G₂ : ℕ → Matrix ν₂ ν₂ ℂ) (n₁ : ℕ) (j : ℕ) :
    Matrix (ν₁ × ν₂) (ν₁ × ν₂) ℂ :=
  if j ≤ n₁ then G₁ j ⊗ₖ (1 : Matrix ν₂ ν₂ ℂ) else (1 : Matrix ν₁ ν₁ ℂ) ⊗ₖ G₂ (j - (n₁ + 1))

/-- **The strengths of two arenas joined.** -/
def joinStrength (c₁ c₂ : ℕ → ℝ) (n₁ : ℕ) (j : ℕ) : ℝ :=
  if j ≤ n₁ then c₁ j else c₂ (j - (n₁ + 1))

omit [Fintype ν₁] [Fintype ν₂] in
theorem joinGate_isHermitian {G₁ : ℕ → Matrix ν₁ ν₁ ℂ} {G₂ : ℕ → Matrix ν₂ ν₂ ℂ}
    (hG₁ : ∀ j, (G₁ j).IsHermitian) (hG₂ : ∀ j, (G₂ j).IsHermitian) (n₁ : ℕ) (j : ℕ) :
    (joinGate G₁ G₂ n₁ j).IsHermitian := by
  unfold joinGate
  split_ifs
  · exact kronecker_isHermitian (hG₁ j) Matrix.isHermitian_one
  · exact kronecker_isHermitian Matrix.isHermitian_one (hG₂ _)

/-- An observable of the second carrier alone, read on the composite: its pointer's
displacement is that for the second carrier alone. -/
theorem freeShift_one_kronecker {H₁ : Matrix ν₁ ν₁ ℂ} {H₂ : Matrix ν₂ ν₂ ℂ}
    (h₁ : H₁.IsHermitian) (h₂ : H₂.IsHermitian) (G : Matrix ν₂ ν₂ ℂ) (z : ℝ) (p : GenArena ν₁) (q : GenArena ν₂) (t : ℝ) :
    freeShift (compositeH_isHermitian h₁ h₂) ((1 : Matrix ν₁ ν₁ ℂ) ⊗ₖ G) z (prodRay p q) t
      = freeShift h₂ G z q t := by
  simp only [freeShift, arenaKick_idxFreeU_composite h₁ h₂, arenaObs_one_kronecker]

variable {N N₁ N₂ : ℕ} (e : ν₁ × ν₂ ≃ Fin (N + 1)) (e₁ : ν₁ ≃ Fin (N₁ + 1))
  (e₂ : ν₂ ≃ Fin (N₂ + 1)) (H₁ : Matrix ν₁ ν₁ ℂ) (H₂ : Matrix ν₂ ν₂ ℂ)
  (G₁ : ℕ → Matrix ν₁ ν₁ ℂ) (G₂ : ℕ → Matrix ν₂ ν₂ ℂ)
  (c₁ c₂ : ℕ → ℝ) (n₁ n₂ : ℕ)

/-- **The joined run**: the carrier of the two arenas with all their pointers, from the product
of two rays and every pointer at `(1/12, 0)`. -/
def joinRun (p : GenArena ν₁) (q : GenArena ν₂) (t : ℝ) : Tower N (n₁ + 1 + n₂) :=
  towerGatedRun e (compositeH H₁ H₂) (joinGate G₁ G₂ n₁)
    (f := fun j => scaledTrainF (joinStrength c₁ c₂ n₁ j))
    (fun j => scaledTrainF_periodic (joinStrength c₁ c₂ n₁ j))
    (fun j => contDiff_scaledTrainF (joinStrength c₁ c₂ n₁ j)) (n₁ + 1 + n₂) (prodRay p q)
    (fun _ => ((((1 / 12 : ℝ) : AddCircle (1 : ℝ))), (0 : AddCircle (1 : ℝ)))) t

/-- **The run of one arena** from a ray and every pointer at `(1/12, 0)`. -/
def soloRun {ν : Type*} [Fintype ν] {M : ℕ} (e : ν ≃ Fin (M + 1))
    (H : Matrix ν ν ℂ) (G : ℕ → Matrix ν ν ℂ) (c : ℕ → ℝ) (n : ℕ) (p : GenArena ν) (t : ℝ) :
    Tower M n :=
  towerGatedRun e H G (f := fun j => scaledTrainF (c j))
    (fun j => scaledTrainF_periodic (c j)) (fun j => contDiff_scaledTrainF (c j)) n p
    (fun _ => ((((1 / 12 : ℝ) : AddCircle (1 : ℝ))), (0 : AddCircle (1 : ℝ)))) t

/-- The pointers of the run of one arena from a prepared start. -/
theorem soloRun_pointer {ν : Type*} [Fintype ν] [DecidableEq ν] {M : ℕ} (e : ν ≃ Fin (M + 1))
    {H : Matrix ν ν ℂ} {G : ℕ → Matrix ν ν ℂ} (hH : H.IsHermitian)
    (hG : ∀ j, (G j).IsHermitian) (c : ℕ → ℝ) (n : ℕ) (p : GenArena ν) (t : ℝ)
    (j : Fin (n + 1)) :
    towerPointers M n (soloRun e H G c n p t) j
      = pshift (freeShift hH (G j) (-(c j)) p t)
          ((((1 / 12 : ℝ) : AddCircle (1 : ℝ))), (0 : AddCircle (1 : ℝ))) := by
  have h : towerPointers M n (soloRun e H G c n p t) j
      = pshift (freeShift hH (G j)
          ((scaledTrainF_periodic (c j)).deriv_periodic.lift (0 : AddCircle (1 : ℝ))) p t)
          ((((1 / 12 : ℝ) : AddCircle (1 : ℝ))), (0 : AddCircle (1 : ℝ))) :=
    towerGatedRun_pointer_of_lift_eq_zero e hH hG
      (fun j => scaledTrainF_periodic (c j)) (fun j => contDiff_scaledTrainF (c j)) n p
      (fun _ => ((((1 / 12 : ℝ) : AddCircle (1 : ℝ))), (0 : AddCircle (1 : ℝ))))
      (fun j => scaledTrainF_lift_zero (c j)) t j
  rw [h, scaledTrainF_deriv_lift_zero]

variable {H₁ H₂ G₁ G₂}

/-- The joined run is the run of the joined arena. -/
theorem joinRun_eq_soloRun (p : GenArena ν₁) (q : GenArena ν₂) (t : ℝ) :
    joinRun e H₁ H₂ G₁ G₂ c₁ c₂ n₁ n₂ p q t
      = soloRun e (compositeH H₁ H₂) (joinGate G₁ G₂ n₁) (joinStrength c₁ c₂ n₁)
          (n₁ + 1 + n₂) (prodRay p q) t := rfl

variable (h₁ : H₁.IsHermitian) (h₂ : H₂.IsHermitian) (hG₁ : ∀ j, (G₁ j).IsHermitian)
  (hG₂ : ∀ j, (G₂ j).IsHermitian)

include h₁ h₂ hG₁ hG₂

/-- ★★ **A pointer of the first arena, in the joined run**: at every time it is at the angle
it has in the run of the first arena alone. -/
theorem joinRun_pointer_left (p : GenArena ν₁) (q : GenArena ν₂) (t : ℝ) (j : Fin (n₁ + 1)) :
    towerPointers N (n₁ + 1 + n₂) (joinRun e H₁ H₂ G₁ G₂ c₁ c₂ n₁ n₂ p q t)
        ⟨j, by omega⟩
      = towerPointers N₁ n₁ (soloRun e₁ H₁ G₁ c₁ n₁ p t) j := by
  have hj : (j : ℕ) ≤ n₁ := by omega
  rw [joinRun_eq_soloRun, soloRun_pointer e (compositeH_isHermitian h₁ h₂)
    (joinGate_isHermitian hG₁ hG₂ n₁) _ _ _ t, soloRun_pointer e₁ h₁ hG₁ c₁ n₁ p t j]
  have eG : joinGate G₁ G₂ n₁ j = G₁ j ⊗ₖ (1 : Matrix ν₂ ν₂ ℂ) := by simp [joinGate, hj]
  have eC : joinStrength c₁ c₂ n₁ j = c₁ j := by simp [joinStrength, hj]
  show pshift (freeShift _ (joinGate G₁ G₂ n₁ j) (-(joinStrength c₁ c₂ n₁ j)) _ t) _ = _
  rw [eG, eC, freeShift_kronecker_one h₁ h₂]

/-- ★★ **A pointer of the second arena, in the joined run**: at every time it is at the angle
it has in the run of the second arena alone. -/
theorem joinRun_pointer_right (p : GenArena ν₁) (q : GenArena ν₂) (t : ℝ)
    (j : Fin (n₂ + 1)) :
    towerPointers N (n₁ + 1 + n₂) (joinRun e H₁ H₂ G₁ G₂ c₁ c₂ n₁ n₂ p q t)
        ⟨n₁ + 1 + j, by omega⟩
      = towerPointers N₂ n₂ (soloRun e₂ H₂ G₂ c₂ n₂ q t) j := by
  have hj : ¬ (n₁ + 1 + (j : ℕ) ≤ n₁) := by omega
  have hsub : n₁ + 1 + (j : ℕ) - (n₁ + 1) = j := by omega
  rw [joinRun_eq_soloRun, soloRun_pointer e (compositeH_isHermitian h₁ h₂)
    (joinGate_isHermitian hG₁ hG₂ n₁) _ _ _ t, soloRun_pointer e₂ h₂ hG₂ c₂ n₂ q t j]
  have eG : joinGate G₁ G₂ n₁ (n₁ + 1 + j) = (1 : Matrix ν₁ ν₁ ℂ) ⊗ₖ G₂ j := by
    simp [joinGate, hj, hsub]
  have eC : joinStrength c₁ c₂ n₁ (n₁ + 1 + j) = c₂ j := by simp [joinStrength, hj, hsub]
  show pshift (freeShift _ (joinGate G₁ G₂ n₁ (n₁ + 1 + j))
    (-(joinStrength c₁ c₂ n₁ (n₁ + 1 + j))) _ t) _ = _
  rw [eG, eC, freeShift_one_kronecker h₁ h₂]

/-- ★★ **The tick counts of a pointer of the first arena are its tick counts in the joined
run.** -/
theorem isTickCount_joinRun_left (p : GenArena ν₁) (q : GenArena ν₂) (j : Fin (n₁ + 1))
    (T : ℝ) (n : ℕ) :
    IsTickCount {x : Tower N₁ n₁ | towerPointers N₁ n₁ x j ∈ readyArc 2}
        {x : Tower N₁ n₁ | towerPointers N₁ n₁ x j ∈ displayArc}
        (soloRun e₁ H₁ G₁ c₁ n₁ p) T n
      ↔ IsTickCount
        {x : Tower N (n₁ + 1 + n₂) | towerPointers N (n₁ + 1 + n₂) x ⟨j, by omega⟩ ∈ readyArc 2}
        {x : Tower N (n₁ + 1 + n₂) | towerPointers N (n₁ + 1 + n₂) x ⟨j, by omega⟩ ∈ displayArc}
        (joinRun e H₁ H₂ G₁ G₂ c₁ c₂ n₁ n₂ p q) T n :=
  isTickCount_congr_proj (π₁ := fun x : Tower N₁ n₁ => towerPointers N₁ n₁ x j)
    (π₂ := fun x : Tower N (n₁ + 1 + n₂) => towerPointers N (n₁ + 1 + n₂) x ⟨j, by omega⟩)
    (fun s => (joinRun_pointer_left e e₁ c₁ c₂ n₁ n₂ h₁ h₂ hG₁ hG₂ p q s j).symm) T n

/-- ★★ **The tick counts of a pointer of the second arena are its tick counts in the joined
run.** -/
theorem isTickCount_joinRun_right (p : GenArena ν₁) (q : GenArena ν₂) (j : Fin (n₂ + 1))
    (T : ℝ) (n : ℕ) :
    IsTickCount {x : Tower N₂ n₂ | towerPointers N₂ n₂ x j ∈ readyArc 2}
        {x : Tower N₂ n₂ | towerPointers N₂ n₂ x j ∈ displayArc}
        (soloRun e₂ H₂ G₂ c₂ n₂ q) T n
      ↔ IsTickCount
        {x : Tower N (n₁ + 1 + n₂) |
          towerPointers N (n₁ + 1 + n₂) x ⟨n₁ + 1 + j, by omega⟩ ∈ readyArc 2}
        {x : Tower N (n₁ + 1 + n₂) |
          towerPointers N (n₁ + 1 + n₂) x ⟨n₁ + 1 + j, by omega⟩ ∈ displayArc}
        (joinRun e H₁ H₂ G₁ G₂ c₁ c₂ n₁ n₂ p q) T n :=
  isTickCount_congr_proj (π₁ := fun x : Tower N₂ n₂ => towerPointers N₂ n₂ x j)
    (π₂ := fun x : Tower N (n₁ + 1 + n₂) =>
      towerPointers N (n₁ + 1 + n₂) x ⟨n₁ + 1 + j, by omega⟩)
    (fun s => (joinRun_pointer_right e e₂ c₁ c₂ n₁ n₂ h₁ h₂ hG₁ hG₂ p q s j).symm) T n

end Join

end CSD.RecordLayer

end
