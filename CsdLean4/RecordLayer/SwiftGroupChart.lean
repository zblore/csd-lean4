/-
Copyright (c) 2026 Zayn Blore. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zayn Blore
-/
module

public import CsdLean4.RecordLayer.TwoSpeedsFamily

/-!
# The chart of a group of five clocks at four fifths of the lattice's speed

**Category:** 7-SigmaLayer (the record layer). BACKLOG #447, RS10, tasks 9, 11, 12 and 13, owed
item (c) of block (26): a group at another speed against the resting group; obligations UO-28,
UO-30, UO-31. No new assumption. Kinematics only: no flow in this file.

The moving groups built so far all move at `3/5` of the lattice's speed, and their charts go
through one theorem about one set of five places (`moving_chart_linear`, UD-342). A group at
`4/5` met by the family's four messengers rests, in its own frame, at five other places. Here
the chart at those places is proved linear in the readings' error, with explicit constants,
and compared with the charts of the resting group and of the group at `3/5`.

* `swiftPlaces`, `swiftDists` — the five places `1024 Q · (5, 0, 0)`, `(−20, 15, 0)`,
  `(−20, 0, 15)`, `(−10/3, 10, 5)`, `(15/2, 0, 0)` and their distances from the origin;
* ★★ `swift_receptions_core` — in coordinates: the differences of the five squared receptions
  are linear in the time and the place, with an explicit inverse;
* ★★★ `swift_chart_linear`, `swift_chart_linear_at` — **for readings within `e ≤ 52 Q` of
  `T₀` plus the five distances, every `(T, y)` that fits them within `e` has `‖y‖ ≤ 26 e` and
  `|T − T₀| ≤ 11 e`**;
* `boostGamma_four_fifths` (`5/3`), `velAdd_swift` (`velAdd (−3/5) (4/5) = 5/13`),
  `swiftEvent`, ★ `boostD_fiveDir_swift_second_event` — the second event in the group's frame:
  the time `3328 Q` and the place `1024 Q · (−5/4, 0, 0)`;
* ★★★ `swift_groups_charts_linear` — **for readings of both events within `e ≤ 24 Q` by the
  resting group, the group at `3/5` and the group at `4/5`: the boost at `4/5` carries the
  resting charts within `92 e` of the swift group's; the boost at `5/13` carries the charts of
  the group at `3/5` within `410 e` of the swift group's; the swift group's squared interval
  is within `465000 Q e` of the other moving group's and `969000 Q e` of the resting group's.**

## Exact scope

* **The constants `26` and `11` are not sharp.** They come from inverting the four linear
  equations given by the differences of the squared receptions and summing absolute values;
  the chart of the group at `3/5` has `18` and `6` by a first-order pass that is not repeated
  here.
* **The places are supplied** (the fabric's, the author's decision under UO-28): they are
  where clocks moving at `4/5` along the first axis, started at `1024 Q k · (5 n̂ − 12 e₁)`
  for the family's four directions `n̂` and at `Q k · (4608, 0, 0)`, rest in their own frame.
* **Three groups on one line.** The transformation between the two moving groups is a boost
  (`boostD_boostD`, UD-432), at `5/13`.
* Points that fit are supposed; that they exist is the dynamics' matter
  (`RecordLayer/SwiftGroupFamily.lean`).

References: `specs/future-work.md` (records to spacetime); `specs/BACKLOG.md` #447, #444;
`specs/unified-record-spacetime-plan.md` (UO-28, UO-30, UO-31, UD-342, UD-432, UD-443,
UD-448, UD-460, UD-464); `RecordLayer/ReceptionChartLinear.lean` (`moving_chart_linear`,
`two_groups_charts_linear`, `interval_near`); `RecordLayer/ReceptionChartFive.lean`
(`fivePlace`, `norm_sub_sq_three`); `RecordLayer/ReceptionChart.lean`
(`abs_sq_sub_sq_le_left`, `reception_stable`); `RecordLayer/ThreeGroupsFamily.lean`
(`three_groups_transverse`); `RecordLayer/TwoSpeedsFamily.lean`
(`opposite_groups_charts_linear`, the same comparison for the group at `−3/5`).
-/

@[expose] public section

noncomputable section

open CSD.CV CSD.LF4 Projectivization Matrix.UnitaryGroup MeasureTheory NormedSpace Set
open scoped Manifold ContDiff Matrix Matrix.Norms.L2Operator LinearAlgebra.Projectivization
open scoped Topology Kronecker RealInnerProductSpace

namespace CSD.RecordLayer

/-- **The swift group's five places**, in its own frame. -/
def swiftPlaces (Q : ℝ) : Fin 5 → EuclideanSpace ℝ (Fin 3) :=
  ![fivePlace Q 5 0 0, fivePlace Q (-20) 15 0, fivePlace Q (-20) 0 15,
    fivePlace Q (-10 / 3) 10 5, fivePlace Q (15 / 2) 0 0]

/-- Their distances from the event at the group's origin. -/
def swiftDists (Q : ℝ) : Fin 5 → ℝ :=
  ![1024 * Q * 5, 1024 * Q * 25, 1024 * Q * 25, 1024 * Q * (35 / 3), 1024 * Q * (15 / 2)]

set_option maxHeartbeats 1600000 in
/-- ★★ **The swift group's five receptions, in coordinates.** `n i` is the distance of
`(y₀, y₁, y₂)` from the place `i`, `Y` its length, `τ` the time. If each distance is within
`2 e` of the place's distance less `τ`, `e ≤ 52 Q`, then `Y ≤ 26 e` and `|τ| ≤ 11 e`. -/
theorem swift_receptions_core {Q τ y₀ y₁ y₂ Y e nA nB nC nD nE : ℝ} (hQ : 0 < Q)
    (he0 : 0 ≤ e) (he : e ≤ 52 * Q) (hY0 : 0 ≤ Y) (hYs : Y ≤ |y₀| + |y₁| + |y₂|)
    (hA0 : 0 ≤ nA) (hB0 : 0 ≤ nB) (hC0 : 0 ≤ nC) (hD0 : 0 ≤ nD) (hE0 : 0 ≤ nE)
    (hA2 : nA ^ 2 = (y₀ - 1024 * Q * 5) ^ 2 + y₁ ^ 2 + y₂ ^ 2)
    (hB2 : nB ^ 2 = (y₀ + 1024 * Q * 20) ^ 2 + (y₁ - 1024 * Q * 15) ^ 2 + y₂ ^ 2)
    (hC2 : nC ^ 2 = (y₀ + 1024 * Q * 20) ^ 2 + y₁ ^ 2 + (y₂ - 1024 * Q * 15) ^ 2)
    (hD2 : nD ^ 2 = (y₀ + 1024 * Q * (10 / 3)) ^ 2 + (y₁ - 1024 * Q * 10) ^ 2
      + (y₂ - 1024 * Q * 5) ^ 2)
    (hE2 : nE ^ 2 = (y₀ - 1024 * Q * (15 / 2)) ^ 2 + y₁ ^ 2 + y₂ ^ 2)
    (hAt : nA ≤ Y + 1024 * Q * 5) (hBt : nB ≤ Y + 1024 * Q * 25)
    (hCt : nC ≤ Y + 1024 * Q * 25) (hDt : nD ≤ Y + 1024 * Q * (35 / 3))
    (hEt : nE ≤ Y + 1024 * Q * (15 / 2))
    (hfA : |nA - (1024 * Q * 5 - τ)| ≤ 2 * e) (hfB : |nB - (1024 * Q * 25 - τ)| ≤ 2 * e)
    (hfC : |nC - (1024 * Q * 25 - τ)| ≤ 2 * e)
    (hfD : |nD - (1024 * Q * (35 / 3) - τ)| ≤ 2 * e)
    (hfE : |nE - (1024 * Q * (15 / 2) - τ)| ≤ 2 * e) :
    Y ≤ 26 * e ∧ |τ| ≤ 11 * e := by
  have sA := abs_le.1 (abs_sq_sub_sq_le_left hA0 hfA)
  have sB := abs_le.1 (abs_sq_sub_sq_le_left hB0 hfB)
  have sC := abs_le.1 (abs_sq_sub_sq_le_left hC0 hfC)
  have sD := abs_le.1 (abs_sq_sub_sq_le_left hD0 hfD)
  have sE := abs_le.1 (abs_sq_sub_sq_le_left hE0 hfE)
  rw [hA2] at sA
  rw [hB2] at sB
  rw [hC2] at sC
  rw [hD2] at sD
  rw [hE2] at sE
  have pA := mul_le_mul_of_nonneg_left hAt he0
  have pB := mul_le_mul_of_nonneg_left hBt he0
  have pC := mul_le_mul_of_nonneg_left hCt he0
  have pD := mul_le_mul_of_nonneg_left hDt he0
  have pE := mul_le_mul_of_nonneg_left hEt he0
  have bA : 2 * e * (2 * nA + 2 * e) ≤ 4 * (e * Y) + 4096 * 5 * (e * Q) + 4 * (e * e) := by
    linarith
  have bB : 2 * e * (2 * nB + 2 * e) ≤ 4 * (e * Y) + 4096 * 25 * (e * Q) + 4 * (e * e) := by
    linarith
  have bC : 2 * e * (2 * nC + 2 * e) ≤ 4 * (e * Y) + 4096 * 25 * (e * Q) + 4 * (e * e) := by
    linarith
  have bD : 2 * e * (2 * nD + 2 * e)
      ≤ 4 * (e * Y) + 4096 * (35 / 3) * (e * Q) + 4 * (e * e) := by
    linarith
  have bE : 2 * e * (2 * nE + 2 * e)
      ≤ 4 * (e * Y) + 4096 * (15 / 2) * (e * Q) + 4 * (e * e) := by
    linarith
  have hτ : 2048 * (Q * |τ|)
      ≤ 26 / 45 * (4 * (e * Y) + 4 * (e * e)) + 53248 / 3 * (e * Q) := by
    rcases abs_cases τ with ⟨h, -⟩ | ⟨h, -⟩ <;> rw [h] <;>
      linarith [sA.1, sA.2, sB.1, sB.2, sC.1, sC.2, sD.1, sD.2, sE.1, sE.2]
  have h0 : 2048 * (Q * |y₀|)
      ≤ 22 / 45 * (4 * (e * Y) + 4 * (e * e)) + 139264 / 9 * (e * Q) := by
    rcases abs_cases y₀ with ⟨h, -⟩ | ⟨h, -⟩ <;> rw [h] <;>
      linarith [sA.1, sA.2, sB.1, sB.2, sC.1, sC.2, sD.1, sD.2, sE.1, sE.2]
  have h1 : 2048 * (Q * |y₁|)
      ≤ 4 / 15 * (4 * (e * Y) + 4 * (e * e)) + 32768 / 3 * (e * Q) := by
    rcases abs_cases y₁ with ⟨h, -⟩ | ⟨h, -⟩ <;> rw [h] <;>
      linarith [sA.1, sA.2, sB.1, sB.2, sC.1, sC.2, sD.1, sD.2, sE.1, sE.2]
  have h2 : 2048 * (Q * |y₂|)
      ≤ 2 / 5 * (4 * (e * Y) + 4 * (e * e)) + 57344 / 3 * (e * Q) := by
    rcases abs_cases y₂ with ⟨h, -⟩ | ⟨h, -⟩ <;> rw [h] <;>
      linarith [sA.1, sA.2, sB.1, sB.2, sC.1, sC.2, sD.1, sD.2, sE.1, sE.2]
  have hQYs := mul_le_mul_of_nonneg_left hYs hQ.le
  have heY := mul_le_mul_of_nonneg_right he hY0
  have hee := mul_le_mul_of_nonneg_left he he0
  have heQ : 0 ≤ e * Q := mul_nonneg he0 hQ.le
  have hQY : Q * Y ≤ Q * (26 * e) := by linarith
  refine ⟨le_of_mul_le_mul_left hQY hQ, ?_⟩
  have hQτ : Q * |τ| ≤ Q * (11 * e) := by linarith
  exact le_of_mul_le_mul_left hQτ hQ

/-- ★★★ **The swift group's chart is linear in the error.** For readings within `e ≤ 52 Q` of
`T₀` plus the distances of the swift group's five places, every `(T, y)` that fits them within
`e` has `‖y‖ ≤ 26 e` and `|T − T₀| ≤ 11 e`. -/
theorem swift_chart_linear {Q T T₀ e : ℝ} {σ : Fin 5 → ℝ} {y : EuclideanSpace ℝ (Fin 3)}
    (hQ : 0 < Q) (he : e ≤ 52 * Q) (hσ : FiveReadingsNear σ (swiftDists Q) T₀ e)
    (hf : FitsFive (swiftPlaces Q) σ e T y) : ‖y‖ ≤ 26 * e ∧ |T - T₀| ≤ 11 * e := by
  have he0 : 0 ≤ e := (abs_nonneg _).trans (hσ 0)
  have hA := hf 0
  have hB := hf 1
  have hC := hf 2
  have hD := hf 3
  have hE := hf 4
  simp only [swiftPlaces, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
    Matrix.cons_val_three, Matrix.cons_val_four, Matrix.head_cons, Matrix.tail_cons]
    at hA hB hC hD hE
  have sA := hσ 0
  have sB := hσ 1
  have sC := hσ 2
  have sD := hσ 3
  have sE := hσ 4
  simp only [swiftDists, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
    Matrix.cons_val_three, Matrix.cons_val_four, Matrix.head_cons, Matrix.tail_cons]
    at sA sB sC sD sE
  have nA : ‖fivePlace Q 5 0 0‖ = 1024 * Q * 5 :=
    norm_fivePlace hQ.le (by norm_num) (by norm_num)
  have nB : ‖fivePlace Q (-20) 15 0‖ = 1024 * Q * 25 :=
    norm_fivePlace hQ.le (by norm_num) (by norm_num)
  have nC : ‖fivePlace Q (-20) 0 15‖ = 1024 * Q * 25 :=
    norm_fivePlace hQ.le (by norm_num) (by norm_num)
  have nD : ‖fivePlace Q (-10 / 3) 10 5‖ = 1024 * Q * (35 / 3) :=
    norm_fivePlace hQ.le (by norm_num) (by norm_num)
  have nE : ‖fivePlace Q (15 / 2) 0 0‖ = 1024 * Q * (15 / 2) :=
    norm_fivePlace hQ.le (by norm_num) (by norm_num)
  have fit : ∀ {n s d : ℝ}, |s - T₀ - d| ≤ e → |n - (s - T)| ≤ e →
      |n - (d - (T - T₀))| ≤ 2 * e := fun {n s d} h1 h2 => by
    have h3 := abs_sub_le n (s - T) (d - (T - T₀))
    have e1 : s - T - (d - (T - T₀)) = s - T₀ - d := by ring
    rw [e1] at h3
    linarith
  refine swift_receptions_core (y₀ := y 0) (y₁ := y 1) (y₂ := y 2) hQ he0 he (norm_nonneg y)
    (norm_le_sum_abs_three y) (norm_nonneg _) (norm_nonneg _) (norm_nonneg _) (norm_nonneg _)
    (norm_nonneg _) ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ (fit sA hA) (fit sB hB) (fit sC hC)
    (fit sD hD) (fit sE hE)
  · rw [norm_sub_sq_three, fivePlace_zero, fivePlace_one, fivePlace_two]
    ring
  · rw [norm_sub_sq_three, fivePlace_zero, fivePlace_one, fivePlace_two]
    ring
  · rw [norm_sub_sq_three, fivePlace_zero, fivePlace_one, fivePlace_two]
    ring
  · rw [norm_sub_sq_three, fivePlace_zero, fivePlace_one, fivePlace_two]
    ring
  · rw [norm_sub_sq_three, fivePlace_zero, fivePlace_one, fivePlace_two]
    ring
  · exact (norm_sub_le _ _).trans_eq (by rw [nA])
  · exact (norm_sub_le _ _).trans_eq (by rw [nB])
  · exact (norm_sub_le _ _).trans_eq (by rw [nC])
  · exact (norm_sub_le _ _).trans_eq (by rw [nD])
  · exact (norm_sub_le _ _).trans_eq (by rw [nE])

/-- The same about any place `P`. -/
theorem swift_chart_linear_at {Q T T₀ e : ℝ} {σ : Fin 5 → ℝ} {y P : EuclideanSpace ℝ (Fin 3)}
    (hQ : 0 < Q) (he : e ≤ 52 * Q) (hσ : FiveReadingsNear σ (swiftDists Q) T₀ e)
    (hf : FitsFive (fun i => P + swiftPlaces Q i) σ e T y) :
    ‖y - P‖ ≤ 26 * e ∧ |T - T₀| ≤ 11 * e := by
  refine swift_chart_linear hQ he hσ (fun i => ?_)
  have h1 : |‖y - (P + swiftPlaces Q i)‖ - (σ i - T)| ≤ e := hf i
  rwa [show y - (P + swiftPlaces Q i) = y - P - swiftPlaces Q i by abel] at h1

/-! ### The boost at `4/5` -/

theorem abs_four_fifths_lt_one : |(4 / 5 : ℝ)| < 1 := by
  rw [abs_of_pos (by norm_num)]
  norm_num

theorem boostGamma_four_fifths : boostGamma (4 / 5) = 5 / 3 := by
  rw [boostGamma, show (1 : ℝ) - (4 / 5) ^ 2 = (3 / 5) ^ 2 by norm_num,
    Real.sqrt_sq (by norm_num)]
  norm_num

theorem boostGamma_four_fifths_mul : boostGamma (4 / 5) * (1 + |(4 / 5 : ℝ)|) = 3 := by
  rw [boostGamma_four_fifths, abs_of_pos (by norm_num : (0 : ℝ) < 4 / 5)]
  norm_num

/-- The speed of the group at `4/5` seen from the group at `3/5`. -/
theorem velAdd_swift : velAdd (-(3 / 5)) (4 / 5) = 5 / 13 := by
  unfold velAdd
  norm_num

theorem boostD_fiveDir_swift_coords (T : ℝ) (y : EuclideanSpace ℝ (Fin 3)) :
    boostD fiveDir (4 / 5) (T, y)
      = (5 / 3 * T - 4 / 3 * y 0, y + (2 / 3 * y 0 - 4 / 3 * T) • fiveDir) := by
  have hi : ⟪fiveDir, y⟫ = y 0 := by simp [fiveDir, EuclideanSpace.inner_single_left]
  refine Prod.ext ?_ ?_
  · simp only [boostD, hi, boostGamma_four_fifths]
    ring
  · simp only [boostD, hi, boostGamma_four_fifths]
    congr 2
    ring

/-- The place of the second event in the swift group's frame. -/
def swiftEvent (Q : ℝ) : EuclideanSpace ℝ (Fin 3) := fivePlace Q (-5 / 4) 0 0

/-- ★ **The second event in the swift group's frame**: the boost by `4/5` along the first axis
carries the resting time `3840 Q` and place `1024 Q · (9/4, 0, 0)` to the time `3328 Q` and the
place `1024 Q · (−5/4, 0, 0)`. -/
theorem boostD_fiveDir_swift_second_event (Q : ℝ) :
    boostD fiveDir (4 / 5) (3840 * Q, fivePlace Q (9 / 4) 0 0) = (3328 * Q, swiftEvent Q) := by
  rw [boostD_fiveDir_swift_coords]
  refine Prod.ext ?_ ?_
  · simp [fivePlace]
    ring
  · ext k
    fin_cases k <;> (simp [fivePlace, fiveDir, swiftEvent]; try ring)

theorem norm_swiftEvent {Q : ℝ} (hQ : 0 ≤ Q) : ‖swiftEvent Q‖ = 1280 * Q := by
  rw [swiftEvent, norm_fivePlace hQ (by norm_num : (0 : ℝ) ≤ 5 / 4) (by norm_num)]
  ring

/-! ### Three groups on one line -/

set_option maxHeartbeats 1600000 in
/-- ★★★ **A group at `4/5`, a group at `3/5` and the resting group: charts of two events,
linear in the readings' error.** Let the readings of the first and second events be within
`e ≤ 24 Q` of: `0` and `3072 Q` plus its distances for the group moving at `3/5`; `0` and
`3840 Q` plus its distances for the resting group; `0` and `3328 Q` plus its distances for the
group moving at `4/5`. Then for every point fitting each set of readings: the swift group's
charts are within `26 e` in place and `11 e` in time of `(0, 0)` and of
`(3328 Q, 1024 Q · (−5/4, 0, 0))`; the boost at `4/5` of every resting chart point is within
`92 e` of every swift chart point; **the boost at `5/13` carries every chart point of the
group at `3/5` within `410 e` of every swift chart point**; and the swift group's squared
interval between the events is within `465000 Q e` of the other moving group's and
`969000 Q e` of the resting group's. -/
theorem swift_groups_charts_linear {Q e : ℝ} {σm₁ σm₂ σr₁ σr₂ σc₁ σc₂ : Fin 5 → ℝ}
    (hQ : 0 < Q) (he : e ≤ 24 * Q) (hm₁ : FiveReadingsNear σm₁ (movDists Q) 0 e)
    (hm₂ : FiveReadingsNear σm₂ (movDists Q) (3072 * Q) e)
    (hr₁ : FiveReadingsNear σr₁ (restDistsFirst Q) 0 e)
    (hr₂ : FiveReadingsNear σr₂ (restDistsSecond Q) (3840 * Q) e)
    (hc₁ : FiveReadingsNear σc₁ (swiftDists Q) 0 e)
    (hc₂ : FiveReadingsNear σc₂ (swiftDists Q) (3328 * Q) e)
    {T₁ T₂ T₁' T₂' T₁c T₂c : ℝ} {y₁ z₂ y₁' y₂' y₁c y₂c : EuclideanSpace ℝ (Fin 3)}
    (f₁ : FitsFive (restPlacesFirst Q) σr₁ e T₁ y₁)
    (f₂ : FitsFive (restPlacesSecond Q) σr₂ e T₂ z₂)
    (f₁' : FitsFive (movPlaces Q) σm₁ e T₁' y₁') (f₂' : FitsFive (movPlaces Q) σm₂ e T₂' y₂')
    (fc₁ : FitsFive (swiftPlaces Q) σc₁ e T₁c y₁c)
    (fc₂ : FitsFive (fun i => swiftEvent Q + swiftPlaces Q i) σc₂ e T₂c y₂c) :
    (‖y₁c‖ ≤ 26 * e ∧ |T₁c| ≤ 11 * e)
    ∧ (‖y₂c - swiftEvent Q‖ ≤ 26 * e ∧ |T₂c - 3328 * Q| ≤ 11 * e)
    ∧ ‖boostD fiveDir (4 / 5) (T₁, y₁) - (T₁c, y₁c)‖ ≤ 92 * e
    ∧ ‖boostD fiveDir (4 / 5) (T₂, fivePlace Q (9 / 4) 0 0 + z₂) - (T₂c, y₂c)‖ ≤ 92 * e
    ∧ ‖boostD fiveDir (5 / 13) (T₁', y₁') - (T₁c, y₁c)‖ ≤ 410 * e
    ∧ ‖boostD fiveDir (5 / 13) (T₂', y₂') - (T₂c, y₂c)‖ ≤ 410 * e
    ∧ |((T₂c - T₁c) ^ 2 - ‖y₂c - y₁c‖ ^ 2) - ((T₂' - T₁') ^ 2 - ‖y₂' - y₁'‖ ^ 2)|
        ≤ 465000 * Q * e
    ∧ |((T₂c - T₁c) ^ 2 - ‖y₂c - y₁c‖ ^ 2)
        - ((T₂ - T₁) ^ 2 - ‖fivePlace Q (9 / 4) 0 0 + z₂ - y₁‖ ^ 2)| ≤ 969000 * Q * e := by
  have he0 : 0 ≤ e := (abs_nonneg _).trans (hm₁ 0)
  have he52 : e ≤ 52 * Q := by linarith
  have hv := abs_three_fifths_lt_one
  have hv' := abs_neg_three_fifths_lt_one
  have hs := abs_four_fifths_lt_one
  obtain ⟨cm1', cm2', cr1', cr2', b1', b2', -, I'⟩ :=
    two_groups_charts_linear hQ he hm₁ hm₂ hr₁ hr₂
  obtain ⟨cr1y, cr1T⟩ := cr1' _ _ f₁
  obtain ⟨cr2y, cr2T⟩ := cr2' _ _ f₂
  obtain ⟨cm1y, cm1T⟩ := cm1' _ _ f₁'
  obtain ⟨cm2y, cm2T⟩ := cm2' _ _ f₂'
  obtain ⟨b1T, b1y⟩ := b1' _ _ _ _ f₁ f₁'
  obtain ⟨b2T, b2y, -⟩ := b2' _ _ _ _ f₂ f₂'
  have I := I' _ _ _ _ _ _ _ _ f₁ f₂ f₁' f₂'
  have cc1 := swift_chart_linear hQ he52 hc₁ fc₁
  rw [sub_zero] at cc1
  obtain ⟨cc1y, cc1T⟩ := cc1
  obtain ⟨cc2y, cc2T⟩ := swift_chart_linear_at hQ he52 hc₂ fc₂
  -- the boosts of the resting charts against the third group's
  have hAB₁ : ‖boostD fiveDir (3 / 5) (T₁, y₁) - (T₁', y₁')‖ ≤ 53 * e :=
    norm_pair_le (b1T.trans (by linarith)) b1y
  have hAB₂ : ‖boostD fiveDir (3 / 5) (T₂, fivePlace Q (9 / 4) 0 0 + z₂) - (T₂', y₂')‖
      ≤ 53 * e := norm_pair_le (b2T.trans (by linarith)) b2y
  have hAC₁ : ‖boostD fiveDir (4 / 5) (T₁, y₁) - (T₁c, y₁c)‖ ≤ 92 * e := by
    have nA : ‖((T₁, y₁) : ℝ × EuclideanSpace ℝ (Fin 3))‖ ≤ 22 * e :=
      norm_pair_le (cr1T.trans (by linarith)) cr1y
    have nC : ‖((T₁c, y₁c) : ℝ × EuclideanSpace ℝ (Fin 3))‖ ≤ 26 * e :=
      norm_pair_le (cc1T.trans (by linarith)) cc1y
    have k := norm_boostD_le norm_fiveDir hs (T₁, y₁)
    rw [boostGamma_four_fifths_mul] at k
    have := norm_sub_le (boostD fiveDir (4 / 5) (T₁, y₁)) (T₁c, y₁c)
    linarith
  have hAC₂ : ‖boostD fiveDir (4 / 5) (T₂, fivePlace Q (9 / 4) 0 0 + z₂) - (T₂c, y₂c)‖
      ≤ 92 * e := by
    have nA : ‖((T₂, fivePlace Q (9 / 4) 0 0 + z₂) : ℝ × EuclideanSpace ℝ (Fin 3))
        - (3840 * Q, fivePlace Q (9 / 4) 0 0)‖ ≤ 22 * e :=
      norm_pair_le (x := ((T₂, fivePlace Q (9 / 4) 0 0 + z₂) : ℝ × EuclideanSpace ℝ (Fin 3))
          - (3840 * Q, fivePlace Q (9 / 4) 0 0))
        (by
          show |T₂ - 3840 * Q| ≤ 22 * e
          linarith)
        (by
          show ‖fivePlace Q (9 / 4) 0 0 + z₂ - fivePlace Q (9 / 4) 0 0‖ ≤ 22 * e
          rw [add_sub_cancel_left]
          exact cr2y)
    have nC : ‖((3328 * Q, swiftEvent Q) : ℝ × EuclideanSpace ℝ (Fin 3)) - (T₂c, y₂c)‖
        ≤ 26 * e :=
      norm_pair_le (x := ((3328 * Q, swiftEvent Q) : ℝ × EuclideanSpace ℝ (Fin 3))
          - (T₂c, y₂c))
        (by
          show |3328 * Q - T₂c| ≤ 26 * e
          rw [abs_sub_comm]
          linarith)
        (by
          show ‖swiftEvent Q - y₂c‖ ≤ 26 * e
          rw [norm_sub_rev]
          exact cc2y)
    have eq : boostD fiveDir (4 / 5) (T₂, fivePlace Q (9 / 4) 0 0 + z₂) - (T₂c, y₂c)
        = boostD fiveDir (4 / 5) ((T₂, fivePlace Q (9 / 4) 0 0 + z₂)
            - (3840 * Q, fivePlace Q (9 / 4) 0 0))
          + ((3328 * Q, swiftEvent Q) - (T₂c, y₂c)) := by
      rw [boostD_sub, boostD_fiveDir_swift_second_event]
      abel
    have k := norm_boostD_le norm_fiveDir hs
      (((T₂, fivePlace Q (9 / 4) 0 0 + z₂) : ℝ × EuclideanSpace ℝ (Fin 3))
        - (3840 * Q, fivePlace Q (9 / 4) 0 0))
    rw [boostGamma_four_fifths_mul] at k
    rw [eq]
    refine (norm_add_le _ _).trans ?_
    linarith
  have t1 := three_groups_transverse norm_fiveDir norm_fiveDir hv hs hAB₁ hAC₁
  have t2 := three_groups_transverse norm_fiveDir norm_fiveDir hv hs hAB₂ hAC₂
  rw [boostGamma_four_fifths_mul, boostGamma_three_fifths_mul,
    boostD_boostD norm_fiveDir hv' hs, velAdd_swift] at t1 t2
  -- the intervals
  have hTc : |(T₂c - T₁c) - 3328 * Q| ≤ 22 * e := by
    have a1 := abs_le.1 cc1T
    have a2 := abs_le.1 cc2T
    rw [abs_le]
    constructor <;> linarith [a1.1, a1.2, a2.1, a2.2]
  have hyc : ‖(y₂c - y₁c) - swiftEvent Q‖ ≤ 52 * e := by
    rw [show y₂c - y₁c - swiftEvent Q = (y₂c - swiftEvent Q) - y₁c by abel]
    exact (norm_sub_le _ _).trans (by linarith)
  have iC := interval_near (A := 3328 * Q) (by positivity) hTc hyc
  have hTm : |(T₂' - T₁') - 3072 * Q| ≤ 12 * e := by
    have a1 := abs_le.1 cm1T
    have a2 := abs_le.1 cm2T
    rw [abs_le]
    constructor <;> linarith [a1.1, a1.2, a2.1, a2.2]
  have hym : ‖(y₂' - y₁') - 0‖ ≤ 36 * e := by
    rw [sub_zero]
    exact (norm_sub_le _ _).trans (by linarith)
  have iM := interval_near (A := 3072 * Q) (by positivity) hTm hym
  rw [norm_zero] at iM
  have hP := (norm_swiftEvent hQ.le).le
  have hP0 := norm_nonneg (swiftEvent Q)
  have key : (3328 * Q) ^ 2 - ‖swiftEvent Q‖ ^ 2 = (3072 * Q) ^ 2 - 0 ^ 2 := by
    rw [norm_swiftEvent hQ.le]
    ring
  rw [key] at iC
  have hee : e * e ≤ e * (24 * Q) := mul_le_mul_of_nonneg_left he he0
  have hQe : 0 ≤ Q * e := mul_nonneg hQ.le he0
  have hPe : e * ‖swiftEvent Q‖ ≤ e * (1280 * Q) := mul_le_mul_of_nonneg_left hP he0
  have iC' : |((T₂c - T₁c) ^ 2 - ‖y₂c - y₁c‖ ^ 2) - ((3072 * Q) ^ 2 - 0 ^ 2)|
      ≤ 356064 * Q * e := by
    refine iC.trans ?_
    nlinarith
  have iM' : |((T₂' - T₁') ^ 2 - ‖y₂' - y₁'‖ ^ 2) - ((3072 * Q) ^ 2 - 0 ^ 2)|
      ≤ 108288 * Q * e := by
    refine iM.trans ?_
    nlinarith
  have hCM : |((T₂c - T₁c) ^ 2 - ‖y₂c - y₁c‖ ^ 2) - ((T₂' - T₁') ^ 2 - ‖y₂' - y₁'‖ ^ 2)|
      ≤ 465000 * Q * e := by
    have a1 := abs_le.1 iC'
    have a2 := abs_le.1 iM'
    rw [abs_le]
    constructor <;> linarith [a1.1, a1.2, a2.1, a2.2]
  refine ⟨⟨cc1y, cc1T⟩, ⟨cc2y, cc2T⟩, hAC₁, hAC₂, t1.trans (by linarith),
    t2.trans (by linarith), hCM, ?_⟩
  have a1 := abs_le.1 hCM
  have a2 := abs_le.1 I
  rw [abs_le]
  constructor <;> linarith [a1.1, a1.2, a2.1, a2.2]

end CSD.RecordLayer

end
