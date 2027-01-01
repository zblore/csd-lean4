/-
Copyright (c) 2026 Zayn Blore. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zayn Blore
-/
module

public import CsdLean4.RecordLayer.SixTrianglesOneFlow
public import CsdLean4.RecordLayer.BoostComposition

/-!
# The form of six triangles in a moving group's coordinates

**Category:** 7-SigmaLayer (the record layer; the geometry half of records→spacetime). The
author's programme "Emergence of Lorentzian Spacetime and Relativistic Causality from
Sigma" (2026-12-31), the open item 5 of `specs/lorentzian-causality-programme.md` §24.4,
taken on the author's word of 2027-01-01 ("Yes"); BACKLOG #449, #447. No new assumption.

**What was there.** The form read from the tick counts of six triangles is built and
tested in the lattice's coordinates, the flow time and the three axes
(`torus_family_six_triangles_one_flow`, `torus_family_six_triangles_tests`). For ideal
charts, the boosts themselves, the Minkowski square is one interval for every group
(`boostAtlas_hasInterval`, `RecordLayer/EffectiveMetric.lean`). A moving group's chart
from its receptions is the boost of the event (`reception_chart_boostD`), and along the
family the groups' fitted points tend to the boosted events
(`torus_two_groups_family_tendsto`). The form built from records had not been put in a
moving group's coordinates.

**What is here.**

* `formPull g M` — the form `g` in coordinates changed by the matrix `M`: `Mᵀ g M`;
  `form4_formPull` (it is `g` on the vectors `M w`), `formPull_symm`;
* `boost4 v` — the boost along the first axis as a `4 × 4` matrix; `abs_boost4_le`;
* ★★ `formPull_mink4_boost4` — the Minkowski entries are the same in the boosted
  coordinates;
* ★★ `abs_formPull_sub_le` — two forms within `ε` in every entry are within `16 Γ² ε` after
  a change of coordinates with entries at most `Γ`;
* ★★★ `form_near_mink4_in_moving_chart` — **a form within `ε` of the Minkowski entries in
  one frame is within `16 γ² ε` of them in the frame moving at `v`**, and for
  `16 γ² ε < 1/3` it has the signature `(1, 3)` there;
* ★★★ `torus_family_form_in_moving_chart` — **in the one flow of thirteen clocks and
  thirty-six pointers, the form of the eighteen readings, in the coordinates of the group
  moving at `3/5`, is within `47/(4 k)` of the Minkowski entries, and for `k ≥ 36` has the
  signature `(1, 3)`.**

## What this establishes

The form that the records give is Lorentzian for the moving group as for the resting one:
each group, in its own coordinates, finds the Minkowski entries within an error that falls
as `1/k`. The two groups reconstruct one geometry, not two.

## Exact scope

* **The moving group's coordinates are the boost of the lattice's.** That a moving group's
  fitted points are the boosted events is exact in kinematics (`reception_chart_boostD`)
  and holds within errors from the flow, in a limit
  (`torus_two_groups_family_tendsto`). The fitting error of the group's chart is not
  carried into the bound here, and the triangles' own events are not charted by a group in
  any flow.
* **The resting group's places are the fabric's** (UA-25); its coordinates are the
  lattice's, in which the form was built.
* **The bound is sixteen times `γ²` the resting one**: `47/(4 k)` against `47/(100 k)`. It
  is not sharp; the signature needs `k ≥ 36` here against `k ≥ 2` at rest.
* **A boost along the first axis.** Other directions and rotations are not written.
* **The readings are the same eighteen**: no moving clock reads anything new.

References: `specs/future-work.md` (records to spacetime); `specs/BACKLOG.md` #449, #447;
`specs/lorentzian-causality-programme.md` (§21, §24.4, §25, §26);
`specs/unified-record-spacetime-plan.md` (UA-25, UD-557, UD-565);
`RecordLayer/FormFromTriangles.lean` (`form4`, `mink4`, `gram6`, `gram6_symm`,
`form4_lorentzian_of_near`); `RecordLayer/SixTrianglesOneFlow.lean`
(`torus_family_six_triangles_one_flow`); `RecordLayer/LorentzKinematics.lean`
(`boostGamma`, `boostGamma_pos`, `boostGamma_sq_mul`); `RecordLayer/BoostComposition.lean`
(`one_le_boostGamma`); `RecordLayer/EffectiveMetric.lean`
(`boostAtlas_hasInterval`); `RecordLayer/ReceptionChart.lean` (`reception_chart_boostD`);
`RecordLayer/UnifiedTorusFamilyLimit.lean` (`torus_two_groups_family_tendsto`).
-/

@[expose] public section

noncomputable section

open CSD.CV CSD.LF4 Projectivization Matrix.UnitaryGroup MeasureTheory NormedSpace Set
open scoped Manifold ContDiff Matrix Matrix.Norms.L2Operator LinearAlgebra.Projectivization
open scoped Topology Kronecker RealInnerProductSpace

namespace CSD.RecordLayer

/-! ### A form in changed coordinates -/

/-- **The form `g` in coordinates changed by `M`**: the entries of `Mᵀ g M`. -/
def formPull (g M : Fin 4 → Fin 4 → ℝ) (i j : Fin 4) : ℝ := ∑ a, ∑ b, M a i * g a b * M b j

/-- It is the form `g` on the vectors `M w`. -/
theorem form4_formPull (g M : Fin 4 → Fin 4 → ℝ) (w w' : Fin 4 → ℝ) :
    form4 (formPull g M) w w'
      = form4 g (fun a => ∑ i, M a i * w i) (fun b => ∑ j, M b j * w' j) := by
  simp only [form4, formPull, Fin.sum_univ_four]
  ring

theorem formPull_symm {g : Fin 4 → Fin 4 → ℝ} (hsym : ∀ i j, g i j = g j i)
    (M : Fin 4 → Fin 4 → ℝ) (i j : Fin 4) : formPull g M i j = formPull g M j i := by
  unfold formPull
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => ?_
  rw [hsym b a]
  ring

/-- ★★ **Two forms within `ε` in every entry are within `16 Γ² ε` after a change of
coordinates with entries at most `Γ`.** -/
theorem abs_formPull_sub_le {g h M : Fin 4 → Fin 4 → ℝ} {ε Γ : ℝ}
    (hgh : ∀ a b, |g a b - h a b| ≤ ε) (hM : ∀ a i, |M a i| ≤ Γ) (i j : Fin 4) :
    |formPull g M i j - formPull h M i j| ≤ 16 * Γ ^ 2 * ε := by
  have hΓ : 0 ≤ Γ := (abs_nonneg _).trans (hM 0 0)
  have hε : 0 ≤ ε := (abs_nonneg _).trans (hgh 0 0)
  have e : formPull g M i j - formPull h M i j
      = ∑ a, ∑ b, M a i * (g a b - h a b) * M b j := by
    simp only [formPull, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => ?_
    ring
  rw [e]
  have hterm : ∀ a b, |M a i * (g a b - h a b) * M b j| ≤ Γ * ε * Γ := fun a b => by
    rw [abs_mul, abs_mul]
    exact mul_le_mul (mul_le_mul (hM a i) (hgh a b) (abs_nonneg _) hΓ) (hM b j)
      (abs_nonneg _) (by positivity)
  calc |∑ a, ∑ b, M a i * (g a b - h a b) * M b j|
      ≤ ∑ a, |∑ b, M a i * (g a b - h a b) * M b j| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ a : Fin 4, ∑ b : Fin 4, |M a i * (g a b - h a b) * M b j| :=
        Finset.sum_le_sum fun a _ => Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ _a : Fin 4, ∑ _b : Fin 4, Γ * ε * Γ :=
        Finset.sum_le_sum fun a _ => Finset.sum_le_sum fun b _ => hterm a b
    _ = 16 * Γ ^ 2 * ε := by
        simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
        push_cast
        ring

/-! ### The boost along the first axis -/

/-- **The boost at speed `v` along the first axis**, as a `4 × 4` matrix. -/
def boost4 (v : ℝ) (i j : Fin 4) : ℝ :=
  ![![boostGamma v, -(boostGamma v * v), 0, 0], ![-(boostGamma v * v), boostGamma v, 0, 0],
    ![0, 0, 1, 0], ![0, 0, 0, 1]] i j

theorem abs_boost4_le {v : ℝ} (hv : |v| < 1) (i j : Fin 4) : |boost4 v i j| ≤ boostGamma v := by
  have hg := boostGamma_pos hv
  have h1 := one_le_boostGamma hv
  have hgv : |boostGamma v * v| ≤ boostGamma v := by
    rw [abs_mul, abs_of_pos hg]
    nlinarith [abs_nonneg v]
  fin_cases i <;> fin_cases j <;>
    simp only [boost4, Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.cons_val, Fin.isValue, abs_neg, abs_zero, abs_one] <;>
    first
      | exact hgv
      | exact (abs_of_pos hg).le
      | exact hg.le
      | exact h1

/-- ★★ **The Minkowski entries are the same in the boosted coordinates.** -/
theorem formPull_mink4_boost4 {v : ℝ} (hv : |v| < 1) (i j : Fin 4) :
    formPull mink4 (boost4 v) i j = mink4 i j := by
  have h := boostGamma_sq_mul hv
  fin_cases i <;> fin_cases j <;>
    simp [formPull, mink4, boost4, Fin.sum_univ_four] <;>
    nlinarith

/-- ★★★ **A form near the Minkowski entries in one frame is near them in the frame moving
at `v`.** -/
theorem form_near_mink4_in_moving_chart {g : Fin 4 → Fin 4 → ℝ} {ε v : ℝ} (hv : |v| < 1)
    (hsym : ∀ i j, g i j = g j i) (h : ∀ i j, |g i j - mink4 i j| ≤ ε) :
    (∀ i j, |formPull g (boost4 v) i j - mink4 i j| ≤ 16 * boostGamma v ^ 2 * ε)
      ∧ (16 * boostGamma v ^ 2 * ε < 1 / 3 →
          0 < form4 (formPull g (boost4 v)) (Pi.single 0 1) (Pi.single 0 1)
          ∧ ∀ w : Fin 4 → ℝ, w ≠ 0 →
            form4 (formPull g (boost4 v)) w (Pi.single 0 1) = 0 →
            form4 (formPull g (boost4 v)) w w < 0) := by
  have hnear : ∀ i j, |formPull g (boost4 v) i j - mink4 i j| ≤ 16 * boostGamma v ^ 2 * ε :=
    fun i j => by
      have := abs_formPull_sub_le (M := boost4 v) h (abs_boost4_le hv) i j
      rwa [formPull_mink4_boost4 hv] at this
  exact ⟨hnear, fun hlt =>
    form4_lorentzian_of_near hlt (formPull_symm hsym _) hnear⟩

/-! ### The family's form in the moving group's coordinates -/

variable {L : ℕ} [NeZero L]

set_option maxHeartbeats 800000 in
/-- ★★★ **The form of the six triangles in the coordinates of the group moving at `3/5`.**
The family and the starts of `torus_family_six_triangles_one_flow`. In the one flow the
thirty-six pointers have tick counts whose form of eighteen readings, in the coordinates
boosted by `3/5` along the first axis, is within `47/(4 k)` of the Minkowski entries; for
`k ≥ 36` it is positive on the time axis and negative on every nonzero vector orthogonal to
it. -/
theorem torus_family_form_in_moving_chart {Q k : ℕ} (hk : 1 ≤ k) (hQ : 10 ^ 40 * k ^ 8 ≤ Q)
    (hL : L = 65536 * Q * k) {N : ℕ} (e : ThirteenIdx L ≃ Fin (N + 1))
    {tAp tCp tAq tBq tBs tCs : ℝ}
    (hAp : |tAp - 1000 * (Q : ℝ) * k| ≤ 1000 * Q * k / (4600 * k))
    (hCp : |tCp - 1000 * (Q : ℝ) * k| ≤ 1000 * Q * k / (4600 * k))
    (hAq : |tAq - 3560 * (Q : ℝ) * k| ≤ 3560 * Q * k / (35000 * k))
    (hBq : |tBq - 3560 * (Q : ℝ) * k| ≤ 3560 * Q * k / (35000 * k))
    (hBs : |tBs - 6120 * (Q : ℝ) * k| ≤ 6120 * Q * k / (32500 * k))
    (hCs : |tCs - 6120 * (Q : ℝ) * k| ≤ 6120 * Q * k / (32500 * k))
    (θ : ℕ → KTorus) (hθ : ∀ j, NearStart (1 / (2 * 10 ^ 12 * (k : ℝ) ^ 2)) (θ j))
    (V : Matrix.unitaryGroup (ThirteenIdx L) ℂ)
    (hV : ‖V.val - 1‖ ≤ 1 / (5 * 10 ^ 6 * (k : ℝ))) :
    ∃ N0 N1 N2 N3 N4 N5 : Fin 6 → ℕ,
      (∀ i : Fin 6,
        IsPtrCount (sixTrianglesRun hk hQ hL e V θ) ⟨6 * i + 0, by omega⟩ tAp (N0 i)
        ∧ IsPtrCount (sixTrianglesRun hk hQ hL e V θ) ⟨6 * i + 1, by omega⟩ tCp (N1 i)
        ∧ IsPtrCount (sixTrianglesRun hk hQ hL e V θ) ⟨6 * i + 2, by omega⟩ tAq (N2 i)
        ∧ IsPtrCount (sixTrianglesRun hk hQ hL e V θ) ⟨6 * i + 3, by omega⟩ tBq (N3 i)
        ∧ IsPtrCount (sixTrianglesRun hk hQ hL e V θ) ⟨6 * i + 4, by omega⟩ tBs (N4 i)
        ∧ IsPtrCount (sixTrianglesRun hk hQ hL e V θ) ⟨6 * i + 5, by omega⟩ tCs (N5 i))
      ∧ (∀ x y : Fin 4,
          |formPull (gram6
              (fun i => (N2 i : ℝ) * (2 * Real.pi / (16 / (Q : ℝ)))
                - (N0 i : ℝ) * (2 * Real.pi / (16 / (Q : ℝ))))
              (fun i => (N4 i : ℝ) * (2 * Real.pi / (16 / (Q : ℝ)))
                - (N3 i : ℝ) * (2 * Real.pi / (16 / (Q : ℝ))))
              (fun i => (N5 i : ℝ) * (2 * Real.pi / (16 / (Q : ℝ)))
                - (N1 i : ℝ) * (2 * Real.pi / (16 / (Q : ℝ))))
              (2560 * (Q : ℝ) * k)) (boost4 (3 / 5)) x y - mink4 x y| ≤ 47 / (4 * (k : ℝ)))
      ∧ (36 ≤ k →
          0 < form4 (formPull (gram6
              (fun i => (N2 i : ℝ) * (2 * Real.pi / (16 / (Q : ℝ)))
                - (N0 i : ℝ) * (2 * Real.pi / (16 / (Q : ℝ))))
              (fun i => (N4 i : ℝ) * (2 * Real.pi / (16 / (Q : ℝ)))
                - (N3 i : ℝ) * (2 * Real.pi / (16 / (Q : ℝ))))
              (fun i => (N5 i : ℝ) * (2 * Real.pi / (16 / (Q : ℝ)))
                - (N1 i : ℝ) * (2 * Real.pi / (16 / (Q : ℝ))))
              (2560 * (Q : ℝ) * k)) (boost4 (3 / 5))) (Pi.single 0 1) (Pi.single 0 1)
          ∧ ∀ w : Fin 4 → ℝ, w ≠ 0 →
            form4 (formPull (gram6
              (fun i => (N2 i : ℝ) * (2 * Real.pi / (16 / (Q : ℝ)))
                - (N0 i : ℝ) * (2 * Real.pi / (16 / (Q : ℝ))))
              (fun i => (N4 i : ℝ) * (2 * Real.pi / (16 / (Q : ℝ)))
                - (N3 i : ℝ) * (2 * Real.pi / (16 / (Q : ℝ))))
              (fun i => (N5 i : ℝ) * (2 * Real.pi / (16 / (Q : ℝ)))
                - (N1 i : ℝ) * (2 * Real.pi / (16 / (Q : ℝ))))
              (2560 * (Q : ℝ) * k)) (boost4 (3 / 5))) w (Pi.single 0 1) = 0 →
            form4 (formPull (gram6
              (fun i => (N2 i : ℝ) * (2 * Real.pi / (16 / (Q : ℝ)))
                - (N0 i : ℝ) * (2 * Real.pi / (16 / (Q : ℝ))))
              (fun i => (N4 i : ℝ) * (2 * Real.pi / (16 / (Q : ℝ)))
                - (N3 i : ℝ) * (2 * Real.pi / (16 / (Q : ℝ))))
              (fun i => (N5 i : ℝ) * (2 * Real.pi / (16 / (Q : ℝ)))
                - (N1 i : ℝ) * (2 * Real.pi / (16 / (Q : ℝ))))
              (2560 * (Q : ℝ) * k)) (boost4 (3 / 5))) w w < 0) := by
  have hk1 : (1 : ℝ) ≤ k := by exact_mod_cast hk
  have hk0 : (0 : ℝ) < k := by linarith
  have hv : |(3 / 5 : ℝ)| < 1 := by rw [abs_of_pos (by norm_num)]; norm_num
  obtain ⟨N0, N1, N2, N3, N4, N5, hc, hent, -, -⟩ :=
    torus_family_six_triangles_one_flow hk hQ hL e hAp hCp hAq hBq hBs hCs θ hθ V hV
  have hm := form_near_mink4_in_moving_chart hv (gram6_symm _ _ _ _) hent
  rw [boostGamma_three_fifths] at hm
  have eb : 16 * (5 / 4 : ℝ) ^ 2 * (47 / (100 * (k : ℝ))) = 47 / (4 * (k : ℝ)) := by
    field_simp
    ring
  rw [eb] at hm
  refine ⟨N0, N1, N2, N3, N4, N5, hc, hm.1, fun hk36 => hm.2 ?_⟩
  have hk36r : (36 : ℝ) ≤ k := by exact_mod_cast hk36
  rw [div_lt_iff₀ (by positivity)]
  linarith

end CSD.RecordLayer

end
