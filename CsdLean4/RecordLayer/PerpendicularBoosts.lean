/-
Copyright (c) 2026 Zayn Blore. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zayn Blore
-/
module

public import CsdLean4.RecordLayer.BoostRotation

/-!
# Two boosts along perpendicular lines do not compose to a boost

**Category:** 7-SigmaLayer (the record layer). The author's programme "Completion of emergent
spacetime and resolution of locality" (2026-12-27), SP4, task 10; BACKLOG #448 block (6),
item (h); `specs/operational-spacetime-architecture.md` §10. No new assumption.

`RecordLayer/BoostComposition.lean` shows that boosts along one line compose to a boost.
`RecordLayer/BoostRotation.lean` (UD-455) identifies the composite for the family's two
moving groups, both at `3/5`: a boost followed by a rotation of cosine `40/41`. Here the
qualitative half is proved for every pair of speeds: along two perpendicular lines the
composite is never a boost.

* `boostD_time_axis`, `boostD_boostD_time_axis`, `boostD_boostD_perp_fst` — the composite on
  the time axis, and its time component on one space vector;
* `boostGamma_eq_one_iff_of_mul` — `γ(u) γ(v) = 1` only for `u = v = 0`;
* ★★★ `boostD_perp_comp_ne_boost` — **for unit `n₁ ⊥ n₂` and speeds `0 < |u|, |v| < 1`, there
  are no unit `n` and speed `w` with `boostD n₂ v ∘ boostD n₁ u = boostD n w`.**

## Exact scope

* **That the composite is not a boost**, for all speeds. The rotation's angle is computed
  only for the family's pair (`boostD_crossE_boostD_fiveDir_neg`); the general angle is not.
* Kinematics, for any real inner product space; no arena.

References: `specs/future-work.md` (records to spacetime); `specs/BACKLOG.md` #448;
`specs/operational-spacetime-architecture.md` (§10);
`specs/unified-record-spacetime-plan.md` (UD-455, UD-510, UD-511);
`RecordLayer/BoostComposition.lean` (`boostD_boostD`, `one_le_boostGamma`);
`RecordLayer/LorentzKinematics.lean` (`boostD`, `boostGamma`, `boostGamma_sq_mul`);
`RecordLayer/BoostRotation.lean` (`boostD_crossE_boostD_fiveDir_neg`, `wigner_rotation_ne_id`).
-/

@[expose] public section

noncomputable section

open RealInnerProductSpace

namespace CSD.RecordLayer

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- A boost of the time axis. -/
theorem boostD_time_axis (n : E) (v : ℝ) :
    boostD n v ((1 : ℝ), (0 : E)) = (boostGamma v, (-(boostGamma v * v)) • n) := by
  simp [boostD]

/-- Two boosts along perpendicular lines, on the time axis. -/
theorem boostD_boostD_time_axis {n₁ n₂ : E} (h12 : ⟪n₁, n₂⟫ = 0) (u v : ℝ) :
    boostD n₂ v (boostD n₁ u ((1 : ℝ), (0 : E)))
      = (boostGamma v * boostGamma u,
        (-(boostGamma u * u)) • n₁ + (-(boostGamma v * v * boostGamma u)) • n₂) := by
  have h21 : ⟪n₂, n₁⟫ = 0 := by rw [real_inner_comm]; exact h12
  rw [boostD_time_axis]
  simp only [boostD, real_inner_smul_right, h21, mul_zero, sub_zero, zero_sub]

/-- The time component of the composite on the space vector `(γ_v v) n₁ − u n₂`. -/
theorem boostD_boostD_perp_fst {n₁ n₂ : E} (hn₁ : ‖n₁‖ = 1) (hn₂ : ‖n₂‖ = 1)
    (h12 : ⟪n₁, n₂⟫ = 0) (u v : ℝ) :
    (boostD n₂ v (boostD n₁ u ((0 : ℝ), (boostGamma v * v) • n₁ - u • n₂))).1
      = boostGamma v * u * v * (1 - boostGamma u * boostGamma v) := by
  have h21 : ⟪n₂, n₁⟫ = 0 := by rw [real_inner_comm]; exact h12
  have h11 : ⟪n₁, n₁⟫ = 1 := by rw [real_inner_self_eq_norm_sq, hn₁, one_pow]
  have h22 : ⟪n₂, n₂⟫ = 1 := by rw [real_inner_self_eq_norm_sq, hn₂, one_pow]
  simp only [boostD, inner_add_right, inner_sub_right, real_inner_smul_right, h11, h22, h12,
    h21]
  ring

theorem boostGamma_eq_one_iff_of_mul {u v : ℝ} (hu : |u| < 1) (hv : |v| < 1)
    (h : boostGamma u * boostGamma v = 1) : u = 0 := by
  have h1 := one_le_boostGamma hu
  have h2 := one_le_boostGamma hv
  have hγ : boostGamma u = 1 := by nlinarith
  have h3 := boostGamma_sq_mul hu
  rw [hγ] at h3
  have : u ^ 2 = 0 := by linarith
  exact pow_eq_zero_iff (two_ne_zero) |>.1 this

/-- ★★★ **Two boosts along perpendicular lines do not compose to a boost.** -/
theorem boostD_perp_comp_ne_boost {n₁ n₂ : E} (hn₁ : ‖n₁‖ = 1) (hn₂ : ‖n₂‖ = 1)
    (h12 : ⟪n₁, n₂⟫ = 0) {u v : ℝ} (hu : |u| < 1) (hv : |v| < 1) (hu0 : u ≠ 0) (hv0 : v ≠ 0) :
    ¬ ∃ (n : E) (w : ℝ), ∀ e : ℝ × E, boostD n₂ v (boostD n₁ u e) = boostD n w e := by
  rintro ⟨n, w, h⟩
  have h21 : ⟪n₂, n₁⟫ = 0 := by rw [real_inner_comm]; exact h12
  have h11 : ⟪n₁, n₁⟫ = 1 := by rw [real_inner_self_eq_norm_sq, hn₁, one_pow]
  have h22 : ⟪n₂, n₂⟫ = 1 := by rw [real_inner_self_eq_norm_sq, hn₂, one_pow]
  set m : E := (boostGamma v * v) • n₁ - u • n₂ with hm
  -- the space part of the time axis's image
  have a := congrArg Prod.snd (h ((1 : ℝ), (0 : E)))
  rw [boostD_boostD_time_axis h12, boostD_time_axis] at a
  -- so `(γ_w w) n` is perpendicular to `m`
  have hperp : ⟪(-(boostGamma w * w)) • n, m⟫ = 0 := by
    rw [← show (-(boostGamma u * u)) • n₁ + (-(boostGamma v * v * boostGamma u)) • n₂
        = (-(boostGamma w * w)) • n from a, hm]
    simp only [inner_add_left, inner_sub_right, real_inner_smul_left, real_inner_smul_right,
      h11, h22, h12, h21]
    ring
  -- the time component on `m`
  have b := congrArg Prod.fst (h ((0 : ℝ), m))
  rw [hm, boostD_boostD_perp_fst hn₁ hn₂ h12, ← hm] at b
  have hb : (boostD n w ((0 : ℝ), m)).1 = ⟪(-(boostGamma w * w)) • n, m⟫ := by
    simp only [boostD, real_inner_smul_left]
    ring
  rw [hb, hperp] at b
  have hγv := boostGamma_pos hv
  have h1 : 1 - boostGamma u * boostGamma v = 0 := by
    rcases mul_eq_zero.1 b with h' | h'
    · exact absurd h' (mul_ne_zero (mul_ne_zero hγv.ne' hu0) hv0)
    · exact h'
  exact hu0 (boostGamma_eq_one_iff_of_mul hu hv (by linarith))

end CSD.RecordLayer

end
