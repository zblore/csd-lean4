/-
Copyright (c) 2026 Zayn Blore. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zayn Blore
-/
module

public import CsdLean4.RecordLayer.UnifiedTorusTwoEventsOneArena

/-!
# The charts are linear in the readings' error

**Category:** 7-SigmaLayer (the record layer). BACKLOG #444, thirty-first brick: the kinematic
half of obligation UO-31 (an effective flat spacetime along a family), for the two events and
the two groups of UD-334 to UD-341. Kinematics under UA-11; no new assumption; no arena.

The charts of UD-338 and UD-339 bound a fitting point by numbers fixed for one instance
(`537 Q`, `286 Q`, …). Here the same analysis is run for readings within any error
`e ≤ 24 Q` of the distances: one first-order pass, with the instance's bound as the a priori
bound, closes on itself and gives bounds **proportional to `e`**. Every comparison then
shrinks with `e`: the boost carries each group's chart into the other's within `34 e` in time
and `53 e` in place; the velocity read from the resting charts is within `e/(62 Q)` of `3/5`;
and the squared intervals between the two events, read by each group from its own charts with
no velocity, agree within `504000 Q e`, against their common value `3072² Q²`. The Galilean
change of frame stays `768 Q − 15 e` away.

* `FiveReadingsNear`, `FitsFive`, `movPlaces`, `movDists`, `restPlacesFirst`,
  `restDistsFirst`, `restPlacesSecond`, `restDistsSecond` — readings within `e` of a
  configuration's distances, and a point that fits them;
* ★★ `moving_chart_linear`, ★★ `rest_chart_linear_first`, ★★ `rest_chart_linear_second` —
  **each chart is within a constant times `e` of its event** (`18 e`/`6 e` and `22 e`/`9 e`);
* ★ `interval_near` — a squared interval from nearby differences;
* ★★★ `two_groups_charts_linear` — **for readings of both events by both groups within `e`:
  the four charts, the two boost comparisons, the Galilean gap, the velocity read and the
  agreement of the two groups' intervals, all with errors proportional to `e`.**

## Exact scope

* **Kinematics, conditional on the readings' error.** The theorem holds for readings within
  `e` of the distances; that the tick counts of a family of runs give readings with `e/Q` as
  small as wanted is the dynamical half of UO-31 and is not proved here. In the instance of
  UD-340 the readings are within `24 Q`, `52 Q` and `64 Q`, so only the resting charts' error
  is inside this theorem's range as it stands.
* **One configuration, rescaled by `Q`.** The places and events are those of UD-334 and
  UD-337; `e` is the only quantity that varies. The constants are not optimised.
* **The intervals use no velocity.** Each group reads the squared interval between the two
  events from its own two charts; their agreement is a test of the boost that does not
  supply it. The comparisons by the boost and the Galilean gap still use the supplied
  velocity `3/5`, and the places are the fabric's (the author's decision under UO-28).
* **No limit is taken.** The bounds are explicit and linear in `e`, so they go to zero with
  `e/Q`; which data converge along a family, on which domain, and what the limit keeps of the
  lattice (UO-31's three questions) are answered here only for these two events.

References: `specs/future-work.md` (records to spacetime); `specs/BACKLOG.md` #444;
`specs/unified-record-spacetime-plan.md` (UO-28, UO-30, UO-31, UD-338, UD-339, UD-341);
`RecordLayer/ReceptionChartFive.lean` (`four_receptions_first_order`,
`five_receptions_chart`); `RecordLayer/ReceptionChartRest.lean` (`rest_four_first_order`,
`rest_receptions_fit_first`, `rest_receptions_fit_second`, `boostD_fiveDir_chart_near`);
`RecordLayer/UnifiedTorusTwoEventsOneArena.lean` (`velocity_read_of_charts`).
-/

@[expose] public section

noncomputable section

open scoped RealInnerProductSpace

namespace CSD.RecordLayer

/-! ### Readings and fits of five clocks -/

/-- **Readings within `e` of `T₀` plus the distances `d`.** -/
def FiveReadingsNear (σ d : Fin 5 → ℝ) (T₀ e : ℝ) : Prop := ∀ i, |σ i - T₀ - d i| ≤ e

/-- **A point `(T, y)` fits the readings `σ` of clocks at `p` within `e`.** -/
def FitsFive (p : Fin 5 → EuclideanSpace ℝ (Fin 3)) (σ : Fin 5 → ℝ) (e T : ℝ)
    (y : EuclideanSpace ℝ (Fin 3)) : Prop :=
  ∀ i, |‖y - p i‖ - (σ i - T)| ≤ e

/-- The moving group's five places (UD-334). -/
def movPlaces (Q : ℝ) : Fin 5 → EuclideanSpace ℝ (Fin 3) :=
  ![fivePlace Q (15 / 2) 0 0, fivePlace Q (-45 / 4) 15 0, fivePlace Q (-45 / 4) 0 15,
    fivePlace Q (5 / 4) 10 5, fivePlace Q 10 0 0]

/-- Their distances from the event at the group's origin. -/
def movDists (Q : ℝ) : Fin 5 → ℝ :=
  ![1024 * Q * (15 / 2), 1024 * Q * (75 / 4), 1024 * Q * (75 / 4), 1024 * Q * (45 / 4),
    1024 * Q * 10]

/-- The resting group's places for the first event (UD-339). -/
def restPlacesFirst (Q : ℝ) : Fin 5 → EuclideanSpace ℝ (Fin 3) :=
  ![fivePlace Q 24 0 0, fivePlace Q 0 24 0, fivePlace Q 0 0 24, fivePlace Q 16 16 8,
    fivePlace Q 20 0 0]

/-- Their distances from the first event. -/
def restDistsFirst (Q : ℝ) : Fin 5 → ℝ :=
  ![1024 * Q * 24, 1024 * Q * 24, 1024 * Q * 24, 1024 * Q * 24, 1024 * Q * 20]

/-- The resting group's places for the second event, relative to the event (UD-339). -/
def restPlacesSecond (Q : ℝ) : Fin 5 → EuclideanSpace ℝ (Fin 3) :=
  ![fivePlace Q (81 / 4) 0 0, fivePlace Q 0 (81 / 4) 0, fivePlace Q 0 0 (81 / 4),
    fivePlace Q (27 / 2) (27 / 2) (27 / 4), fivePlace Q (65 / 4) 0 0]

/-- Their distances from the second event. -/
def restDistsSecond (Q : ℝ) : Fin 5 → ℝ :=
  ![1024 * Q * (81 / 4), 1024 * Q * (81 / 4), 1024 * Q * (81 / 4), 1024 * Q * (81 / 4),
    1024 * Q * (65 / 4)]

/-! ### Each chart is linear in the error -/

/-- ★★ **The moving group's chart is linear in the error.** For readings within `e ≤ 52 Q` of
`T₀` plus the distances of the moving group's five places, every `(T, y)` that fits them within
`e` has `‖y‖ ≤ 18 e` and `|T − T₀| ≤ 6 e`. -/
theorem moving_chart_linear {Q T T₀ e : ℝ} {σ : Fin 5 → ℝ} {y : EuclideanSpace ℝ (Fin 3)}
    (hQ : 0 < Q) (he : e ≤ 52 * Q) (hσ : FiveReadingsNear σ (movDists Q) T₀ e)
    (hf : FitsFive (movPlaces Q) σ e T y) :
    ‖y‖ ≤ 18 * e ∧ |T - T₀| ≤ 6 * e := by
  have he0 : 0 ≤ e := (abs_nonneg _).trans (hσ 0)
  have sh : ∀ s : ℝ, s - T = (s - T₀) - (T - T₀) := fun s => by ring
  have hA := hf 0
  have hB := hf 1
  have hC := hf 2
  have hD := hf 3
  have hE := hf 4
  simp only [movPlaces, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
    Matrix.cons_val_three, Matrix.cons_val_four] at hA hB hC hD hE
  have sA := hσ 0
  have sB := hσ 1
  have sC := hσ 2
  have sD := hσ 3
  have sE := hσ 4
  simp only [movDists, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
    Matrix.cons_val_three, Matrix.cons_val_four] at sA sB sC sD sE
  have crude := (five_receptions_chart (σA := σ 0 - T₀) (σB := σ 1 - T₀) (σC := σ 2 - T₀)
    (σD := σ 3 - T₀) (σE := σ 4 - T₀) hQ (sA.trans he) (sB.trans he) (sC.trans he)
    (sD.trans he) (sE.trans (by linarith))).2 (T - T₀) y
    (by rw [← sh]; exact hA.trans he) (by rw [← sh]; exact hB.trans he)
    (by rw [← sh]; exact hC.trans he) (by rw [← sh]; exact hD.trans he)
    (by rw [← sh]; exact hE.trans (by linarith))
  have hR := crude.1
  have hn := norm_nonneg y
  obtain ⟨t, a, b, c⟩ := four_receptions_first_order (T₀ := T₀) (e := e) (R := ‖y‖)
    (r := ‖y‖ / 25) hQ le_rfl (by linarith)
    (by nlinarith [mul_nonneg hn (by linarith : (0 : ℝ) ≤ 15360 * Q - 27 * ‖y‖)])
    sA sB sC sD hA hB hC hD
  have hs := norm_le_sum_abs_three y
  have hy : ‖y‖ ≤ 18 * e := by linarith
  exact ⟨hy, t.trans (by linarith)⟩

/-- ★★ **The resting group's chart of the first event is linear in the error.** For readings
within `e ≤ 24 Q`, every fitting `(T, z)` has `‖z‖ ≤ 22 e` and `|T − T₀| ≤ 9 e`. -/
theorem rest_chart_linear_first {Q T T₀ e : ℝ} {σ : Fin 5 → ℝ} {z : EuclideanSpace ℝ (Fin 3)}
    (hQ : 0 < Q) (he : e ≤ 24 * Q) (hσ : FiveReadingsNear σ (restDistsFirst Q) T₀ e)
    (hf : FitsFive (restPlacesFirst Q) σ e T z) :
    ‖z‖ ≤ 22 * e ∧ |T - T₀| ≤ 9 * e := by
  have he0 : 0 ≤ e := (abs_nonneg _).trans (hσ 0)
  have hA := hf 0
  have hB := hf 1
  have hC := hf 2
  have hD := hf 3
  have hE := hf 4
  simp only [restPlacesFirst, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
    Matrix.cons_val_three, Matrix.cons_val_four] at hA hB hC hD hE
  have sA := hσ 0
  have sB := hσ 1
  have sC := hσ 2
  have sD := hσ 3
  have sE := hσ 4
  simp only [restDistsFirst, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
    Matrix.cons_val_three, Matrix.cons_val_four] at sA sB sC sD sE
  have crude := rest_receptions_fit_first hQ (sA.trans he) (sB.trans he) (sC.trans he)
    (sD.trans he) (sE.trans he) (hA.trans he) (hB.trans he) (hC.trans he) (hD.trans he)
    (hE.trans he)
  have hR := crude.1
  have hn := norm_nonneg z
  obtain ⟨t, a, b, c⟩ := rest_four_first_order (D := 24) (M := 1024 * Q * 24) (R := ‖z‖)
    (r := ‖z‖ / 80) hQ (by norm_num) le_rfl le_rfl (by linarith)
    (by nlinarith [mul_nonneg hn (by linarith : (0 : ℝ) ≤ 49152 * Q - 82 * ‖z‖)])
    (by norm_num) (by norm_num) (by norm_num) sA sB sC sD hA hB hC hD
  have hs := norm_le_sum_abs_three z
  have hz : ‖z‖ ≤ 22 * e := by linarith
  exact ⟨hz, t.trans (by linarith)⟩

/-- ★★ **The resting group's chart of the second event is linear in the error.** In
coordinates relative to the event: for readings within `e ≤ 24 Q`, every fitting `(T, z)` has
`‖z‖ ≤ 22 e` and `|T − T₀| ≤ 9 e`. -/
theorem rest_chart_linear_second {Q T T₀ e : ℝ} {σ : Fin 5 → ℝ}
    {z : EuclideanSpace ℝ (Fin 3)} (hQ : 0 < Q) (he : e ≤ 24 * Q)
    (hσ : FiveReadingsNear σ (restDistsSecond Q) T₀ e)
    (hf : FitsFive (restPlacesSecond Q) σ e T z) :
    ‖z‖ ≤ 22 * e ∧ |T - T₀| ≤ 9 * e := by
  have he0 : 0 ≤ e := (abs_nonneg _).trans (hσ 0)
  have hA := hf 0
  have hB := hf 1
  have hC := hf 2
  have hD := hf 3
  have hE := hf 4
  simp only [restPlacesSecond, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
    Matrix.cons_val_three, Matrix.cons_val_four] at hA hB hC hD hE
  have sA := hσ 0
  have sB := hσ 1
  have sC := hσ 2
  have sD := hσ 3
  have sE := hσ 4
  simp only [restDistsSecond, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
    Matrix.cons_val_three, Matrix.cons_val_four] at sA sB sC sD sE
  have crude := rest_receptions_fit_second hQ (sA.trans he) (sB.trans he) (sC.trans he)
    (sD.trans he) (sE.trans he) (hA.trans he) (hB.trans he) (hC.trans he) (hD.trans he)
    (hE.trans he)
  have hR := crude.1
  have hn := norm_nonneg z
  obtain ⟨t, a, b, c⟩ := rest_four_first_order (D := 81 / 4) (M := 1024 * Q * (81 / 4))
    (R := ‖z‖) (r := ‖z‖ / 70) hQ (by norm_num) le_rfl le_rfl (by linarith)
    (by nlinarith [mul_nonneg hn (by linarith : (0 : ℝ) ≤ 41472 * Q - 72 * ‖z‖)])
    (by norm_num) (by norm_num) (by norm_num) sA sB sC sD hA hB hC hD
  have hs := norm_le_sum_abs_three z
  have hz : ‖z‖ ≤ 22 * e := by linarith
  exact ⟨hz, t.trans (by linarith)⟩

/-! ### The squared interval -/

/-- ★ **A squared interval from nearby differences.** If `ΔT` is within `a` of `A ≥ 0` and
`Δy` within `b` of `P`, then `ΔT² − ‖Δy‖²` is within `a (2A + a) + b (2‖P‖ + b)` of
`A² − ‖P‖²`. -/
theorem interval_near {ΔT A a b : ℝ} {Δy P : EuclideanSpace ℝ (Fin 3)} (hA : 0 ≤ A)
    (hT : |ΔT - A| ≤ a) (hy : ‖Δy - P‖ ≤ b) :
    |(ΔT ^ 2 - ‖Δy‖ ^ 2) - (A ^ 2 - ‖P‖ ^ 2)| ≤ a * (2 * A + a) + b * (2 * ‖P‖ + b) := by
  have hn : |‖Δy‖ - ‖P‖| ≤ b := (abs_norm_sub_norm_le Δy P).trans hy
  have hP := norm_nonneg P
  have hd := norm_nonneg Δy
  have aT := abs_le.1 hT
  have an := abs_le.1 hn
  have h1 : |ΔT ^ 2 - A ^ 2| ≤ a * (2 * A + a) := by
    rw [show ΔT ^ 2 - A ^ 2 = (ΔT - A) * (ΔT + A) by ring, abs_mul]
    have hs : |ΔT + A| ≤ 2 * A + a := abs_le.2 ⟨by linarith, by linarith⟩
    exact mul_le_mul hT hs (abs_nonneg _) ((abs_nonneg _).trans hT)
  have h2 : |‖Δy‖ ^ 2 - ‖P‖ ^ 2| ≤ b * (2 * ‖P‖ + b) := by
    rw [show ‖Δy‖ ^ 2 - ‖P‖ ^ 2 = (‖Δy‖ - ‖P‖) * (‖Δy‖ + ‖P‖) by ring, abs_mul]
    have hs : |‖Δy‖ + ‖P‖| ≤ 2 * ‖P‖ + b := abs_le.2 ⟨by linarith, by linarith⟩
    exact mul_le_mul hn hs (abs_nonneg _) ((abs_nonneg _).trans hn)
  calc |(ΔT ^ 2 - ‖Δy‖ ^ 2) - (A ^ 2 - ‖P‖ ^ 2)|
      = |(ΔT ^ 2 - A ^ 2) - (‖Δy‖ ^ 2 - ‖P‖ ^ 2)| := by ring_nf
    _ ≤ |ΔT ^ 2 - A ^ 2| + |‖Δy‖ ^ 2 - ‖P‖ ^ 2| := abs_sub _ _
    _ ≤ a * (2 * A + a) + b * (2 * ‖P‖ + b) := add_le_add h1 h2

/-! ### Both groups, both events -/

/-- ★★★ **The two groups' charts of the two events, linear in the readings' error.** Let the
moving group's readings of the first and second events be within `e` of `0` and `3072 Q` plus
its distances, and the resting group's within `e` of `0` and `3840 Q` plus its distances, with
`e ≤ 24 Q`. Then for every point fitting each set of readings:

* the moving charts are within `18 e` in place and `6 e` in time of `(0, 0)` and
  `(3072 Q, 0)`; the resting charts within `22 e` and `9 e` of `(0, 0)` and of
  `(3840 Q, 1024 Q · (9/4, 0, 0))` (the second in coordinates relative to that place);
* at each event the boost of every resting-chart point is within `34 e` in time and `53 e` in
  place of every moving-chart point;
* at the second event the Galilean image of every resting-chart point is at least
  `768 Q − 15 e` later than every moving-chart point;
* the velocity read from any resting-chart points of the two events is within `e/(62 Q)` of
  `3/5` along the first axis;
* the squared intervals between the two events read by the two groups, each from its own
  charts and with no velocity, differ by at most `504000 Q e`. -/
theorem two_groups_charts_linear {Q e : ℝ} {σm₁ σm₂ σr₁ σr₂ : Fin 5 → ℝ} (hQ : 0 < Q)
    (he : e ≤ 24 * Q) (hm₁ : FiveReadingsNear σm₁ (movDists Q) 0 e)
    (hm₂ : FiveReadingsNear σm₂ (movDists Q) (3072 * Q) e)
    (hr₁ : FiveReadingsNear σr₁ (restDistsFirst Q) 0 e)
    (hr₂ : FiveReadingsNear σr₂ (restDistsSecond Q) (3840 * Q) e) :
    (∀ T y, FitsFive (movPlaces Q) σm₁ e T y → ‖y‖ ≤ 18 * e ∧ |T| ≤ 6 * e)
    ∧ (∀ T y, FitsFive (movPlaces Q) σm₂ e T y →
        ‖y‖ ≤ 18 * e ∧ |T - 3072 * Q| ≤ 6 * e)
    ∧ (∀ T y, FitsFive (restPlacesFirst Q) σr₁ e T y → ‖y‖ ≤ 22 * e ∧ |T| ≤ 9 * e)
    ∧ (∀ T z, FitsFive (restPlacesSecond Q) σr₂ e T z →
        ‖z‖ ≤ 22 * e ∧ |T - 3840 * Q| ≤ 9 * e)
    ∧ (∀ T y T' y', FitsFive (restPlacesFirst Q) σr₁ e T y →
        FitsFive (movPlaces Q) σm₁ e T' y' →
        |(boostD fiveDir (3 / 5) (T, y)).1 - T'| ≤ 34 * e
          ∧ ‖(boostD fiveDir (3 / 5) (T, y)).2 - y'‖ ≤ 53 * e)
    ∧ (∀ T z T' y', FitsFive (restPlacesSecond Q) σr₂ e T z →
        FitsFive (movPlaces Q) σm₂ e T' y' →
        |(boostD fiveDir (3 / 5) (T, fivePlace Q (9 / 4) 0 0 + z)).1 - T'| ≤ 34 * e
          ∧ ‖(boostD fiveDir (3 / 5) (T, fivePlace Q (9 / 4) 0 0 + z)).2 - y'‖ ≤ 53 * e
          ∧ T' + (768 * Q - 15 * e)
            ≤ (galileoD fiveDir (3 / 5) (T, fivePlace Q (9 / 4) 0 0 + z)).1)
    ∧ (∀ T₁ y₁ T₂ z₂, FitsFive (restPlacesFirst Q) σr₁ e T₁ y₁ →
        FitsFive (restPlacesSecond Q) σr₂ e T₂ z₂ →
        ‖(T₂ - T₁)⁻¹ • (fivePlace Q (9 / 4) 0 0 + z₂ - y₁) - (3 / 5 : ℝ) • fiveDir‖
          ≤ e / (62 * Q))
    ∧ ∀ T₁ y₁ T₂ z₂ T₁' y₁' T₂' y₂', FitsFive (restPlacesFirst Q) σr₁ e T₁ y₁ →
        FitsFive (restPlacesSecond Q) σr₂ e T₂ z₂ →
        FitsFive (movPlaces Q) σm₁ e T₁' y₁' → FitsFive (movPlaces Q) σm₂ e T₂' y₂' →
        |((T₂ - T₁) ^ 2 - ‖fivePlace Q (9 / 4) 0 0 + z₂ - y₁‖ ^ 2)
          - ((T₂' - T₁') ^ 2 - ‖y₂' - y₁'‖ ^ 2)| ≤ 504000 * Q * e := by
  have he0 : 0 ≤ e := (abs_nonneg _).trans (hm₁ 0)
  have he52 : e ≤ 52 * Q := by linarith
  have cm₁ : ∀ T y, FitsFive (movPlaces Q) σm₁ e T y → ‖y‖ ≤ 18 * e ∧ |T| ≤ 6 * e :=
    fun T y h => by
      have := moving_chart_linear hQ he52 hm₁ h
      rwa [sub_zero] at this
  have cm₂ : ∀ T y, FitsFive (movPlaces Q) σm₂ e T y →
      ‖y‖ ≤ 18 * e ∧ |T - 3072 * Q| ≤ 6 * e := fun T y h => moving_chart_linear hQ he52 hm₂ h
  have cr₁ : ∀ T y, FitsFive (restPlacesFirst Q) σr₁ e T y →
      ‖y‖ ≤ 22 * e ∧ |T| ≤ 9 * e := fun T y h => by
    have := rest_chart_linear_first hQ he hr₁ h
    rwa [sub_zero] at this
  have cr₂ : ∀ T z, FitsFive (restPlacesSecond Q) σr₂ e T z →
      ‖z‖ ≤ 22 * e ∧ |T - 3840 * Q| ≤ 9 * e := fun T z h => rest_chart_linear_second hQ he hr₂ h
  have p0 : fivePlace Q (9 / 4) 0 0 - 0 = (3 / 5 * (3840 * Q - 0)) • fiveDir :=
    fivePlace_second_event Q
  have hb : boostD fiveDir (3 / 5) (3840 * Q, fivePlace Q (9 / 4) 0 0) = (3072 * Q, 0) := by
    rw [show (3840 * Q) = 1024 * Q * (15 / 4) by ring]
    exact boostD_second_event Q
  have np : ‖fivePlace Q (9 / 4) 0 0‖ = 2304 * Q := by
    rw [norm_fivePlace hQ.le (by norm_num : (0 : ℝ) ≤ 9 / 4) (by norm_num)]
    ring
  refine ⟨cm₁, cm₂, cr₁, cr₂, ?_, ?_, ?_, ?_⟩
  · intro T y T' y' fr fm
    obtain ⟨hy, hT⟩ := cr₁ T y fr
    obtain ⟨hy', hT'⟩ := cm₁ T' y' fm
    have hy0 : ‖y - 0‖ ≤ 22 * e := by rw [sub_zero]; exact hy
    have hT0 : |T - 0| ≤ 9 * e := by rw [sub_zero]; exact hT
    have hy0' : ‖y' - 0‖ ≤ 18 * e := by rw [sub_zero]; exact hy'
    have hT0' : |T' - 0| ≤ 6 * e := by rw [sub_zero]; exact hT'
    obtain ⟨c1, c2⟩ := boostD_fiveDir_chart_near boostD_fiveDir_zero hy0 hT0 hy0' hT0'
    exact ⟨c1.trans (by linarith), c2.trans (by linarith)⟩
  · intro T z T' y' fr fm
    obtain ⟨hz, hT⟩ := cr₂ T z fr
    obtain ⟨hy', hT'⟩ := cm₂ T' y' fm
    have hz0 : ‖fivePlace Q (9 / 4) 0 0 + z - fivePlace Q (9 / 4) 0 0‖ ≤ 22 * e := by
      rw [add_sub_cancel_left]; exact hz
    have hy0' : ‖y' - 0‖ ≤ 18 * e := by rw [sub_zero]; exact hy'
    obtain ⟨c1, c2⟩ := boostD_fiveDir_chart_near hb hz0 hT hy0' hT'
    have aT := abs_le.1 hT
    have aT' := abs_le.1 hT'
    refine ⟨c1.trans (by linarith), c2.trans (by linarith), ?_⟩
    show T' + (768 * Q - 15 * e) ≤ T
    linarith
  · intro T₁ y₁ T₂ z₂ f1 f2
    obtain ⟨hy₁, hT₁⟩ := cr₁ T₁ y₁ f1
    obtain ⟨hz₂, hT₂⟩ := cr₂ T₂ z₂ f2
    have hy₁' : ‖y₁ - 0‖ ≤ 22 * e := by rw [sub_zero]; exact hy₁
    have hT₁' : |T₁ - 0| ≤ 9 * e := by rw [sub_zero]; exact hT₁
    have hz₂' : ‖fivePlace Q (9 / 4) 0 0 + z₂ - fivePlace Q (9 / 4) 0 0‖ ≤ 22 * e := by
      rw [add_sub_cancel_left]; exact hz₂
    obtain ⟨-, v2⟩ := velocity_read_of_charts norm_fiveDir p0 hy₁' hT₁' hz₂' hT₂
      (by linarith)
    refine v2.trans ?_
    rw [abs_of_pos (by norm_num : (0 : ℝ) < 3 / 5),
      div_le_div_iff₀ (by linarith) (by linarith)]
    nlinarith [mul_nonneg he0 hQ.le, mul_nonneg he0 he0]
  · intro T₁ y₁ T₂ z₂ T₁' y₁' T₂' y₂' f1 f2 g1 g2
    obtain ⟨hy₁, hT₁⟩ := cr₁ T₁ y₁ f1
    obtain ⟨hz₂, hT₂⟩ := cr₂ T₂ z₂ f2
    obtain ⟨hy₁', hT₁'⟩ := cm₁ T₁' y₁' g1
    obtain ⟨hy₂', hT₂'⟩ := cm₂ T₂' y₂' g2
    have a1 := abs_le.1 hT₁
    have a2 := abs_le.1 hT₂
    have b1 := abs_le.1 hT₁'
    have b2 := abs_le.1 hT₂'
    -- the resting group's interval
    have iR := interval_near (A := 3840 * Q) (a := 18 * e) (b := 44 * e)
      (ΔT := T₂ - T₁) (Δy := fivePlace Q (9 / 4) 0 0 + z₂ - y₁) (P := fivePlace Q (9 / 4) 0 0)
      (by linarith) (abs_le.2 ⟨by linarith, by linarith⟩)
      (by
        rw [show fivePlace Q (9 / 4) 0 0 + z₂ - y₁ - fivePlace Q (9 / 4) 0 0 = z₂ - y₁ by abel]
        exact (norm_sub_le _ _).trans (by linarith))
    -- the moving group's interval
    have iM := interval_near (A := 3072 * Q) (a := 12 * e) (b := 36 * e)
      (ΔT := T₂' - T₁') (Δy := y₂' - y₁') (P := 0) (by linarith)
      (abs_le.2 ⟨by linarith, by linarith⟩)
      (by rw [sub_zero]; exact (norm_sub_le _ _).trans (by linarith))
    rw [np] at iR
    rw [norm_zero] at iM
    have key : (3840 * Q) ^ 2 - (2304 * Q) ^ 2 = (3072 * Q) ^ 2 - 0 ^ 2 := by ring
    have hsum := abs_sub_le ((T₂ - T₁) ^ 2 - ‖fivePlace Q (9 / 4) 0 0 + z₂ - y₁‖ ^ 2)
      ((3840 * Q) ^ 2 - (2304 * Q) ^ 2) ((T₂' - T₁') ^ 2 - ‖y₂' - y₁'‖ ^ 2)
    rw [key, abs_sub_comm ((3072 * Q) ^ 2 - 0 ^ 2)] at hsum
    rw [key] at iR
    have hee : e * e ≤ e * (24 * Q) := mul_le_mul_of_nonneg_left he he0
    refine (hsum.trans (add_le_add iR iM)).trans ?_
    nlinarith [mul_nonneg he0 hQ.le]

end CSD.RecordLayer

end
