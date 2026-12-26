/-
Copyright (c) 2026 Zayn Blore. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zayn Blore
-/
module

public import CsdLean4.RecordLayer.ThreeGroupsFamily

/-!
# The composite of the two groups' boosts: a boost and a rotation

**Category:** 7-SigmaLayer (the record layer; the geometry half of records→spacetime).
BACKLOG #447, RS10, tasks 11 and 12, owed item (a) of block (24). No new assumption;
kinematics.

`torus_three_groups_family` (UD-448) carries the charts of the group moving along the first
axis to those of the group moving along the second by the inverse boost along the first axis
followed by the boost along the second, both at `3/5`. That composite was left as it is. Here
it is identified: it is the boost at the speed `3√41/25` along `(−5, 4, 0)/√41`, followed by
the rotation of the plane of the two axes whose cosine is `40/41` and whose sine is `−9/41`.

* `wigW`, `wigDir`, `wigSpeed`, `norm_wigDir`, `inner_wigDir`, `abs_wigSpeed_lt_one`,
  `boostGamma_wigSpeed` (`25/16`, the product of the two factors `5/4`);
* `rotXY`, `norm_rotXY` — the rotation of the first two coordinates, an isometry when
  `c² + s² = 1`;
* `boostD_fiveDir_neg_coords`, `boostD_crossE_coords`, `boostD_wig_coords` — the three boosts
  in coordinates;
* ★★★ `boostD_crossE_boostD_fiveDir_neg` — **the composite is the boost along `wigDir` at
  `wigSpeed` followed by `rotXY (40/41) (−9/41)` on the place; the time is the boost's**;
* ★★ `wigner_rotation_ne_id` — the rotation moves the first axis: the composite is not that
  boost alone.

## Exact scope

* **One pair of velocities**: `3/5` along the first axis and `3/5` along the second, the two
  moving groups of UD-448. The general composition law of two boosts along different lines is
  not stated.
* **The direction and the speed are those of the third group as the second group sees it**:
  velocity `(−3/5, 12/25, 0)`, of size `3√41/25`.
* Kinematics on `ℝ × ℝ³`: no flow, no count.

References: `specs/BACKLOG.md` #447; `specs/unified-record-spacetime-plan.md` (UD-432, UD-448,
UD-455); `RecordLayer/ThreeGroupsFamily.lean` (`three_groups_transverse`,
`torus_three_groups_family`); `RecordLayer/BoostComposition.lean` (`boostD_boostD`, the
collinear case); `RecordLayer/LorentzKinematics.lean` (`boostD`, `boostGamma`);
`specs/future-work.md`.
-/

@[expose] public section

noncomputable section

open RealInnerProductSpace

namespace CSD.RecordLayer

/-! ### The direction and the speed -/

/-- The direction of the composite's boost, not normalised: `(−5, 4, 0)`. -/
def wigW : EuclideanSpace ℝ (Fin 3) := WithLp.toLp 2 ![-5, 4, 0]

/-- The direction of the composite's boost: `(−5, 4, 0)/√41`. -/
def wigDir : EuclideanSpace ℝ (Fin 3) := (Real.sqrt 41)⁻¹ • wigW

/-- The speed of the composite's boost: `3√41/25`. -/
def wigSpeed : ℝ := 3 * Real.sqrt 41 / 25

theorem sqrt41_pos : 0 < Real.sqrt 41 := Real.sqrt_pos.2 (by norm_num)

theorem sqrt41_sq : Real.sqrt 41 ^ 2 = 41 := Real.sq_sqrt (by norm_num)

theorem norm_wigW : ‖wigW‖ = Real.sqrt 41 := by
  have h := norm_sub_sq_three wigW 0
  rw [sub_zero] at h
  have h2 : ‖wigW‖ ^ 2 = Real.sqrt 41 ^ 2 := by
    rw [h, sqrt41_sq]
    simp [wigW]
    norm_num
  exact (sq_eq_sq₀ (norm_nonneg _) sqrt41_pos.le).1 h2

theorem norm_wigDir : ‖wigDir‖ = 1 := by
  rw [wigDir, norm_smul, norm_inv, Real.norm_of_nonneg sqrt41_pos.le, norm_wigW]
  exact inv_mul_cancel₀ sqrt41_pos.ne'

theorem inner_wigDir (y : EuclideanSpace ℝ (Fin 3)) :
    ⟪wigDir, y⟫ = (Real.sqrt 41)⁻¹ * (-5 * y 0 + 4 * y 1) := by
  rw [wigDir, real_inner_smul_left]
  congr 1
  simp [wigW, PiLp.inner_apply, Fin.sum_univ_three]
  ring

theorem abs_wigSpeed_lt_one : |wigSpeed| < 1 := by
  have h7 : Real.sqrt 41 < 7 := by
    rw [Real.sqrt_lt' (by norm_num)]
    norm_num
  have h0 := sqrt41_pos
  rw [wigSpeed, abs_of_pos (by positivity)]
  linarith

theorem boostGamma_wigSpeed : boostGamma wigSpeed = 25 / 16 := by
  have e : (1 : ℝ) - wigSpeed ^ 2 = (16 / 25) ^ 2 := by
    rw [wigSpeed, div_pow, mul_pow, sqrt41_sq]
    norm_num
  rw [boostGamma, e, Real.sqrt_sq (by norm_num)]
  norm_num

/-! ### The rotation of the first two coordinates -/

/-- The rotation of the first two coordinates with cosine `c` and sine `s`. -/
def rotXY (c s : ℝ) (y : EuclideanSpace ℝ (Fin 3)) : EuclideanSpace ℝ (Fin 3) :=
  WithLp.toLp 2 ![c * y 0 - s * y 1, s * y 0 + c * y 1, y 2]

/-- The rotation keeps lengths. -/
theorem norm_rotXY {c s : ℝ} (h : c ^ 2 + s ^ 2 = 1) (y : EuclideanSpace ℝ (Fin 3)) :
    ‖rotXY c s y‖ = ‖y‖ := by
  have h1 := norm_sub_sq_three (rotXY c s y) 0
  have h2 := norm_sub_sq_three y 0
  rw [sub_zero] at h1 h2
  have e : ‖rotXY c s y‖ ^ 2 = ‖y‖ ^ 2 := by
    rw [h1, h2]
    simp [rotXY]
    linear_combination (y 0 ^ 2 + y 1 ^ 2) * h
  exact (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).1 e

/-! ### The three boosts in coordinates -/

theorem boostD_fiveDir_neg_coords (T : ℝ) (y : EuclideanSpace ℝ (Fin 3)) :
    boostD fiveDir (-(3 / 5)) (T, y)
      = (5 / 4 * T + 3 / 4 * y 0, y + (1 / 4 * y 0 + 3 / 4 * T) • fiveDir) := by
  have hi : ⟪fiveDir, y⟫ = y 0 := by simp [fiveDir, EuclideanSpace.inner_single_left]
  refine Prod.ext ?_ ?_
  · simp only [boostD, hi, boostGamma_neg, boostGamma_three_fifths]
    ring
  · simp only [boostD, hi, boostGamma_neg, boostGamma_three_fifths]
    congr 2
    ring

theorem boostD_crossE_coords (T : ℝ) (y : EuclideanSpace ℝ (Fin 3)) :
    boostD crossE (3 / 5) (T, y)
      = (5 / 4 * T - 3 / 4 * y 1, y + (1 / 4 * y 1 - 3 / 4 * T) • crossE) := by
  have hi : ⟪crossE, y⟫ = y 1 := by simp [crossE, EuclideanSpace.inner_single_left]
  refine Prod.ext ?_ ?_
  · simp only [boostD, hi, boostGamma_three_fifths]
    ring
  · simp only [boostD, hi, boostGamma_three_fifths]
    congr 2
    ring

theorem boostD_wig_coords (T : ℝ) (y : EuclideanSpace ℝ (Fin 3)) :
    boostD wigDir wigSpeed (T, y)
      = (25 / 16 * T + 15 / 16 * y 0 - 3 / 4 * y 1,
        y + (9 / 656 * (-5 * y 0 + 4 * y 1) - 3 / 16 * T) • wigW) := by
  have hs := sqrt41_pos
  have hss : Real.sqrt 41 * (Real.sqrt 41)⁻¹ = 1 := mul_inv_cancel₀ hs.ne'
  have hii : (Real.sqrt 41)⁻¹ * (Real.sqrt 41)⁻¹ = 1 / 41 := by
    rw [← mul_inv, ← sq, sqrt41_sq, one_div]
  have hγ := boostGamma_wigSpeed
  have hin := inner_wigDir y
  refine Prod.ext ?_ ?_
  · show boostGamma wigSpeed * (T - wigSpeed * ⟪wigDir, y⟫) = _
    rw [hγ, hin, wigSpeed]
    linear_combination (-(3 / 16 : ℝ) * (-5 * y 0 + 4 * y 1)) * hss
  · show y + ((boostGamma wigSpeed - 1) * ⟪wigDir, y⟫ - boostGamma wigSpeed * wigSpeed * T)
        • wigDir = _
    rw [hγ, hin, wigDir, smul_smul, wigSpeed]
    congr 2
    linear_combination (9 / 16 * (-5 * y 0 + 4 * y 1)) * hii - (3 / 16 * T) * hss

/-! ### The composite -/

/-- ★★★ **The composite of the two groups' boosts is a boost followed by a rotation.** The
inverse boost at `3/5` along the first axis followed by the boost at `3/5` along the second has
the time of the boost at `3√41/25` along `(−5, 4, 0)/√41`, and its place is that boost's place
turned by the rotation of the first two coordinates with cosine `40/41` and sine `−9/41`. -/
theorem boostD_crossE_boostD_fiveDir_neg (T : ℝ) (y : EuclideanSpace ℝ (Fin 3)) :
    boostD crossE (3 / 5) (boostD fiveDir (-(3 / 5)) (T, y))
      = ((boostD wigDir wigSpeed (T, y)).1,
        rotXY (40 / 41) (-(9 / 41)) (boostD wigDir wigSpeed (T, y)).2) := by
  rw [boostD_fiveDir_neg_coords, boostD_crossE_coords, boostD_wig_coords]
  refine Prod.ext ?_ ?_
  · simp [fiveDir]
    ring
  · ext k
    fin_cases k <;> (simp [rotXY, fiveDir, crossE, wigW]; try ring)

/-- ★★ **The rotation is not the identity**: it carries the first axis to
`(40/41, −9/41, 0)`. So the composite of the two boosts is not the boost alone. -/
theorem wigner_rotation_ne_id : rotXY (40 / 41) (-(9 / 41)) fiveDir ≠ fiveDir := by
  intro h
  have h1 := congrArg (fun v : EuclideanSpace ℝ (Fin 3) => v 0) h
  simp [rotXY, fiveDir] at h1
  norm_num at h1

end CSD.RecordLayer

end
