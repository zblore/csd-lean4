/-
Copyright (c) 2026 Zayn Blore. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zayn Blore
-/
module

public import CsdLean4.RecordLayer.ReceptionChart

/-!
# The reception chart of five moving clocks, with numbers

**Category:** 7-SigmaLayer (the record layer). BACKLOG #444, twenty-second brick: the chart of
`RecordLayer/ReceptionChart.lean` (UD-323, UD-324) for five explicit observers, obligations
UO-29 and UO-30. Kinematics, no arena.

A group moves along the first axis at `3/5` of the speed of its messengers, which is `1`
here. Five of its observers are, at the common start, at `U · (6, 0, 0)`, `U · (−9, 15, 0)`,
`U · (−9, 0, 15)`, `U · (1, 10, 5)` and `U · (8, 0, 0)` of the resting frame, `U = 1024 Q`. A
messenger from the origin at the start reaches the first four at the resting time `15 U` and
the fifth at `20 U`. In the group's frame the observers rest at `U · (15/2, 0, 0)`,
`U · (−45/4, 15, 0)`, `U · (−45/4, 0, 15)`, `U · (5/4, 10, 5)`, `U · (10, 0, 0)`, and their
readings corrected for the common start are `U · 15/2`, `U · 75/4`, `U · 75/4`, `U · 45/4`,
`U · 10`: each is the observer's distance from the origin of the group's frame, which is the
boost of the event.

This file bounds every time and place that fit readings near those. The five reception
events are in general position, and the linear system that the differences of the squared
equations give is solved outright, so the geometry constant is explicit.

* `norm_sub_sq_three`, `norm_le_sum_abs_three`;
* ★★ `five_receptions_core` — the statement in coordinates;
* ★★★ `five_receptions_chart` — **if each corrected reading `σ i` is within `52 Q` of its
  value (`68 Q` for the fifth), then the origin fits the five readings within those
  tolerances, and every `(T, y)` that fits them within those tolerances has
  `‖y‖ ≤ 1536 Q` and `|T| ≤ 1741 Q`.** The observers are between `7680 Q` and `19200 Q` from
  the origin.
* `fiveDir`, `norm_fiveDir`, `inner_fiveDir_fivePlace`, `boostGamma_three_fifths`,
  ★★ `five_reception_frame`, `boostD_fiveDir_zero`, ★★★ `five_receptions_frame` (since
  UD-335) — **the places and readings above are the boost's**: from the starts in the resting
  frame and the resting arrival times, each reception is future null from the origin, the
  group-frame places are `comovingPlace` of the starts, the corrected readings are those of
  `boostD_started_worldline`, and the boosted event is the origin at the read distances.

## Exact scope

* **Kinematics with errors, no flow.** The readings `σ i` are real numbers with a hypothesis
  on each; that tick counts of a flow meet the hypotheses is not in this file.
* **The velocity `3/5`, the observers' places and the offsets are supplied**, as in UD-323:
  the places above are already those of the group's frame and the readings are already
  corrected.
* **The bound is not small**: about `8%` to `20%` of the observers' distances. It is what
  reading errors of `0.4%` give through this configuration; no better configuration is
  sought.
* **No estimator**: the statement is about every point that fits.
* **The places and readings of the group's frame are the boost's** (`five_receptions_frame`,
  since UD-335): computed from the starts in the resting frame, the arrival times and the
  velocity `3/5`, which are supplied.

References: `specs/BACKLOG.md` #444; `specs/unified-record-spacetime-plan.md` (UO-29, UO-30,
UD-323, UD-324, UD-329, UD-333); `RecordLayer/ReceptionChart.lean` (`reception_unique`,
`reception_stable`, `abs_sq_sub_sq_le_left`, `comovingPlace`, `boostD_started_worldline`);
`specs/future-work.md`.
-/

@[expose] public section

open RealInnerProductSpace

noncomputable section

namespace CSD.RecordLayer

/-- The squared distance of two points of three-dimensional space, in coordinates. -/
theorem norm_sub_sq_three (y q : EuclideanSpace ℝ (Fin 3)) :
    ‖y - q‖ ^ 2 = (y 0 - q 0) ^ 2 + (y 1 - q 1) ^ 2 + (y 2 - q 2) ^ 2 := by
  rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_three]
  simp only [PiLp.sub_apply, Real.norm_eq_abs, sq_abs]

/-- The length of a vector of three-dimensional space is at most the sum of the absolute
values of its coordinates. -/
theorem norm_le_sum_abs_three (y : EuclideanSpace ℝ (Fin 3)) :
    ‖y‖ ≤ |y 0| + |y 1| + |y 2| := by
  have h := norm_sub_sq_three y 0
  simp only [sub_zero, PiLp.zero_apply] at h
  refine abs_le_of_sq_le_sq' ?_ (by positivity) |>.2
  rw [h]
  nlinarith [abs_nonneg (y 0), abs_nonneg (y 1), abs_nonneg (y 2), sq_abs (y 0), sq_abs (y 1),
    sq_abs (y 2), mul_nonneg (abs_nonneg (y 0)) (abs_nonneg (y 1)),
    mul_nonneg (abs_nonneg (y 0)) (abs_nonneg (y 2)),
    mul_nonneg (abs_nonneg (y 1)) (abs_nonneg (y 2))]

set_option maxHeartbeats 1600000 in
/-- ★★ **The five receptions, in coordinates.** `a i` is the distance of `(y₀, y₁, y₂)` from
the observer `i`, `Y` its length. If the distances fit the readings `σ i` less `T` within
`52 Q` (`68 Q` for the fifth), and the readings are within the same of their values, then
`Y ≤ 1536 Q` and `|T| ≤ 1741 Q`. -/
theorem five_receptions_core {Q T y₀ y₁ y₂ Y aA aB aC aD aE σA σB σC σD σE : ℝ} (hQ : 0 < Q)
    (hYs : Y ≤ |y₀| + |y₁| + |y₂|)
    (hA0 : 0 ≤ aA) (hB0 : 0 ≤ aB) (hC0 : 0 ≤ aC) (hD0 : 0 ≤ aD) (hE0 : 0 ≤ aE)
    (hA2 : aA ^ 2 = (y₀ - 1024 * Q * (15 / 2)) ^ 2 + y₁ ^ 2 + y₂ ^ 2)
    (hB2 : aB ^ 2 = (y₀ + 1024 * Q * (45 / 4)) ^ 2 + (y₁ - 1024 * Q * 15) ^ 2 + y₂ ^ 2)
    (hC2 : aC ^ 2 = (y₀ + 1024 * Q * (45 / 4)) ^ 2 + y₁ ^ 2 + (y₂ - 1024 * Q * 15) ^ 2)
    (hD2 : aD ^ 2 = (y₀ - 1024 * Q * (5 / 4)) ^ 2 + (y₁ - 1024 * Q * 10) ^ 2
      + (y₂ - 1024 * Q * 5) ^ 2)
    (hE2 : aE ^ 2 = (y₀ - 1024 * Q * 10) ^ 2 + y₁ ^ 2 + y₂ ^ 2)
    (hAt : aA ≤ Y + 1024 * Q * (15 / 2)) (hBt : aB ≤ Y + 1024 * Q * (75 / 4))
    (hCt : aC ≤ Y + 1024 * Q * (75 / 4)) (hDt : aD ≤ Y + 1024 * Q * (45 / 4))
    (hEt : aE ≤ Y + 1024 * Q * 10)
    (hσA : |σA - 1024 * Q * (15 / 2)| ≤ 52 * Q) (hσB : |σB - 1024 * Q * (75 / 4)| ≤ 52 * Q)
    (hσC : |σC - 1024 * Q * (75 / 4)| ≤ 52 * Q) (hσD : |σD - 1024 * Q * (45 / 4)| ≤ 52 * Q)
    (hσE : |σE - 1024 * Q * 10| ≤ 68 * Q)
    (hfA : |aA - (σA - T)| ≤ 52 * Q) (hfB : |aB - (σB - T)| ≤ 52 * Q)
    (hfC : |aC - (σC - T)| ≤ 52 * Q) (hfD : |aD - (σD - T)| ≤ 52 * Q)
    (hfE : |aE - (σE - T)| ≤ 68 * Q) :
    Y ≤ 1536 * Q ∧ |T| ≤ 1741 * Q := by
  -- each distance against the exact reading less `T`
  have fit : ∀ {a σ s e : ℝ}, |σ - s| ≤ e → |a - (σ - T)| ≤ e → |a - (s - T)| ≤ 2 * e :=
    fun {a σ s e} h1 h2 => by
      have h3 := abs_sub_le a (σ - T) (s - T)
      have e1 : σ - T - (s - T) = σ - s := by ring
      rw [e1] at h3
      linarith
  have sA := abs_le.1 (abs_sq_sub_sq_le_left hA0 (fit hσA hfA))
  have sB := abs_le.1 (abs_sq_sub_sq_le_left hB0 (fit hσB hfB))
  have sC := abs_le.1 (abs_sq_sub_sq_le_left hC0 (fit hσC hfC))
  have sD := abs_le.1 (abs_sq_sub_sq_le_left hD0 (fit hσD hfD))
  have sE := abs_le.1 (abs_sq_sub_sq_le_left hE0 (fit hσE hfE))
  rw [hA2] at sA
  rw [hB2] at sB
  rw [hC2] at sC
  rw [hD2] at sD
  rw [hE2] at sE
  -- the budgets `β i = δ i (2 a i + δ i)`, bounded with the triangle inequality
  have bA : 2 * (52 * Q) * (2 * aA + 2 * (52 * Q))
      ≤ Q * (104 * (2 * Y + 15360 * Q + 104 * Q)) := by
    linarith [mul_le_mul_of_nonneg_left hAt hQ.le]
  have bB : 2 * (52 * Q) * (2 * aB + 2 * (52 * Q))
      ≤ Q * (104 * (2 * Y + 38400 * Q + 104 * Q)) := by
    linarith [mul_le_mul_of_nonneg_left hBt hQ.le]
  have bC : 2 * (52 * Q) * (2 * aC + 2 * (52 * Q))
      ≤ Q * (104 * (2 * Y + 38400 * Q + 104 * Q)) := by
    linarith [mul_le_mul_of_nonneg_left hCt hQ.le]
  have bD : 2 * (52 * Q) * (2 * aD + 2 * (52 * Q))
      ≤ Q * (104 * (2 * Y + 23040 * Q + 104 * Q)) := by
    linarith [mul_le_mul_of_nonneg_left hDt hQ.le]
  have bE : 2 * (68 * Q) * (2 * aE + 2 * (68 * Q))
      ≤ Q * (136 * (2 * Y + 20480 * Q + 136 * Q)) := by
    linarith [mul_le_mul_of_nonneg_left hEt hQ.le]
  -- the four differences, with `Q` cancelled
  have dB : |-(75 / 4) * y₀ + 15 * y₁ - 45 / 4 * T| * 2048
      ≤ 104 * (2 * Y + 38400 * Q + 104 * Q) + 104 * (2 * Y + 15360 * Q + 104 * Q) := by
    refine le_of_mul_le_mul_left ?_ hQ
    have e : Q * (|-(75 / 4) * y₀ + 15 * y₁ - 45 / 4 * T| * 2048)
        = |2 * (1024 * Q) * (-(75 / 4) * y₀ + 15 * y₁ - 45 / 4 * T)| := by
      rw [abs_mul, abs_of_pos (by positivity : (0 : ℝ) < 2 * (1024 * Q))]
      ring
    rw [e, abs_le]
    constructor <;> linarith [sA.1, sA.2, sB.1, sB.2, bA, bB]
  have dC : |-(75 / 4) * y₀ + 15 * y₂ - 45 / 4 * T| * 2048
      ≤ 104 * (2 * Y + 38400 * Q + 104 * Q) + 104 * (2 * Y + 15360 * Q + 104 * Q) := by
    refine le_of_mul_le_mul_left ?_ hQ
    have e : Q * (|-(75 / 4) * y₀ + 15 * y₂ - 45 / 4 * T| * 2048)
        = |2 * (1024 * Q) * (-(75 / 4) * y₀ + 15 * y₂ - 45 / 4 * T)| := by
      rw [abs_mul, abs_of_pos (by positivity : (0 : ℝ) < 2 * (1024 * Q))]
      ring
    rw [e, abs_le]
    constructor <;> linarith [sA.1, sA.2, sC.1, sC.2, bA, bC]
  have dD : |-(25 / 4) * y₀ + 10 * y₁ + 5 * y₂ - 15 / 4 * T| * 2048
      ≤ 104 * (2 * Y + 23040 * Q + 104 * Q) + 104 * (2 * Y + 15360 * Q + 104 * Q) := by
    refine le_of_mul_le_mul_left ?_ hQ
    have e : Q * (|-(25 / 4) * y₀ + 10 * y₁ + 5 * y₂ - 15 / 4 * T| * 2048)
        = |2 * (1024 * Q) * (-(25 / 4) * y₀ + 10 * y₁ + 5 * y₂ - 15 / 4 * T)| := by
      rw [abs_mul, abs_of_pos (by positivity : (0 : ℝ) < 2 * (1024 * Q))]
      ring
    rw [e, abs_le]
    constructor <;> linarith [sA.1, sA.2, sD.1, sD.2, bA, bD]
  have dE : |5 / 2 * y₀ - 5 / 2 * T| * 2048
      ≤ 136 * (2 * Y + 20480 * Q + 136 * Q) + 104 * (2 * Y + 15360 * Q + 104 * Q) := by
    refine le_of_mul_le_mul_left ?_ hQ
    have e : Q * (|5 / 2 * y₀ - 5 / 2 * T| * 2048)
        = |2 * (1024 * Q) * (5 / 2 * y₀ - 5 / 2 * T)| := by
      rw [abs_mul, abs_of_pos (by positivity : (0 : ℝ) < 2 * (1024 * Q))]
      ring
    rw [e, abs_le]
    constructor <;> linarith [sA.1, sA.2, sE.1, sE.2, bA, bE]
  have dB' := abs_le.1 (le_div_iff₀ (by norm_num : (0 : ℝ) < 2048) |>.2 dB)
  have dC' := abs_le.1 (le_div_iff₀ (by norm_num : (0 : ℝ) < 2048) |>.2 dC)
  have dD' := abs_le.1 (le_div_iff₀ (by norm_num : (0 : ℝ) < 2048) |>.2 dD)
  have dE' := abs_le.1 (le_div_iff₀ (by norm_num : (0 : ℝ) < 2048) |>.2 dE)
  -- the coordinates, from the solved system
  have h0 : |y₀| ≤ ((104 * (2 * Y + 38400 * Q + 104 * Q)
        + 104 * (2 * Y + 15360 * Q + 104 * Q)) * (3 / 2)
      + (104 * (2 * Y + 23040 * Q + 104 * Q) + 104 * (2 * Y + 15360 * Q + 104 * Q)) * (3 / 2)
      + (136 * (2 * Y + 20480 * Q + 136 * Q) + 104 * (2 * Y + 15360 * Q + 104 * Q)) * (9 / 2))
      / (30 * 2048) + 0 := by
    rw [abs_le]
    constructor <;> linarith [dB'.1, dB'.2, dC'.1, dC'.2, dD'.1, dD'.2, dE'.1, dE'.2]
  have h1 : |y₁| ≤ ((104 * (2 * Y + 38400 * Q + 104 * Q)
        + 104 * (2 * Y + 15360 * Q + 104 * Q))
      + (104 * (2 * Y + 23040 * Q + 104 * Q) + 104 * (2 * Y + 15360 * Q + 104 * Q)) * 3)
      / (30 * 2048) := by
    rw [abs_le]
    constructor <;> linarith [dC'.1, dC'.2, dD'.1, dD'.2]
  have h2 : |y₂| ≤ ((104 * (2 * Y + 38400 * Q + 104 * Q)
        + 104 * (2 * Y + 15360 * Q + 104 * Q)) * 3
      + (104 * (2 * Y + 23040 * Q + 104 * Q) + 104 * (2 * Y + 15360 * Q + 104 * Q)) * 3)
      / (30 * 2048) := by
    rw [abs_le]
    constructor <;> linarith [dB'.1, dB'.2, dC'.1, dC'.2, dD'.1, dD'.2]
  have hYb : Y ≤ 1536 * Q := by linarith
  refine ⟨hYb, ?_⟩
  rw [abs_le]
  have h0' := abs_le.1 h0
  constructor <;> linarith [dE'.1, dE'.2, h0'.1, h0'.2]

/-- A place of three-dimensional space, in units of `1024 Q`. -/
def fivePlace (Q a b c : ℝ) : EuclideanSpace ℝ (Fin 3) :=
  WithLp.toLp 2 (fun k : Fin 3 => 1024 * Q * (if k = 0 then a else if k = 1 then b else c))

theorem fivePlace_zero (Q a b c : ℝ) : fivePlace Q a b c 0 = 1024 * Q * a := by
  simp [fivePlace]

theorem fivePlace_one (Q a b c : ℝ) : fivePlace Q a b c 1 = 1024 * Q * b := by
  simp [fivePlace]

theorem fivePlace_two (Q a b c : ℝ) : fivePlace Q a b c 2 = 1024 * Q * c := by
  simp [fivePlace]

/-- The length of a place, when its coordinates have the length `s`. -/
theorem norm_fivePlace {Q a b c s : ℝ} (hQ : 0 ≤ Q) (hs : 0 ≤ s)
    (h : a ^ 2 + b ^ 2 + c ^ 2 = s ^ 2) : ‖fivePlace Q a b c‖ = 1024 * Q * s := by
  have h2 := norm_sub_sq_three (fivePlace Q a b c) 0
  simp only [sub_zero, PiLp.zero_apply, fivePlace_zero, fivePlace_one, fivePlace_two] at h2
  refine (sq_eq_sq₀ (norm_nonneg _) (by positivity)).1 ?_
  rw [h2]
  linear_combination (1024 * Q) ^ 2 * h

/-- ★★★ **The reception chart of five moving clocks.** Five observers of one group rest, in
the group's frame, at `1024 Q` times `(15/2, 0, 0)`, `(−45/4, 15, 0)`, `(−45/4, 0, 15)`,
`(5/4, 10, 5)`, `(10, 0, 0)`. If their corrected readings `σ` are within `52 Q` (`68 Q` for
the fifth) of `1024 Q` times `15/2`, `75/4`, `75/4`, `45/4`, `10`, then the origin, at the
time `0`, fits the five readings within those tolerances; and every time `T` and place `y`
that fit them within those tolerances have `‖y‖ ≤ 1536 Q` and `|T| ≤ 1741 Q`. -/
theorem five_receptions_chart {Q σA σB σC σD σE : ℝ} (hQ : 0 < Q)
    (hσA : |σA - 1024 * Q * (15 / 2)| ≤ 52 * Q) (hσB : |σB - 1024 * Q * (75 / 4)| ≤ 52 * Q)
    (hσC : |σC - 1024 * Q * (75 / 4)| ≤ 52 * Q) (hσD : |σD - 1024 * Q * (45 / 4)| ≤ 52 * Q)
    (hσE : |σE - 1024 * Q * 10| ≤ 68 * Q) :
    (|‖(0 : EuclideanSpace ℝ (Fin 3)) - fivePlace Q (15 / 2) 0 0‖ - (σA - 0)| ≤ 52 * Q
      ∧ |‖(0 : EuclideanSpace ℝ (Fin 3)) - fivePlace Q (-45 / 4) 15 0‖ - (σB - 0)| ≤ 52 * Q
      ∧ |‖(0 : EuclideanSpace ℝ (Fin 3)) - fivePlace Q (-45 / 4) 0 15‖ - (σC - 0)| ≤ 52 * Q
      ∧ |‖(0 : EuclideanSpace ℝ (Fin 3)) - fivePlace Q (5 / 4) 10 5‖ - (σD - 0)| ≤ 52 * Q
      ∧ |‖(0 : EuclideanSpace ℝ (Fin 3)) - fivePlace Q 10 0 0‖ - (σE - 0)| ≤ 68 * Q)
    ∧ ∀ (T : ℝ) (y : EuclideanSpace ℝ (Fin 3)),
        |‖y - fivePlace Q (15 / 2) 0 0‖ - (σA - T)| ≤ 52 * Q →
        |‖y - fivePlace Q (-45 / 4) 15 0‖ - (σB - T)| ≤ 52 * Q →
        |‖y - fivePlace Q (-45 / 4) 0 15‖ - (σC - T)| ≤ 52 * Q →
        |‖y - fivePlace Q (5 / 4) 10 5‖ - (σD - T)| ≤ 52 * Q →
        |‖y - fivePlace Q 10 0 0‖ - (σE - T)| ≤ 68 * Q →
        ‖y‖ ≤ 1536 * Q ∧ |T| ≤ 1741 * Q := by
  have nA : ‖fivePlace Q (15 / 2) 0 0‖ = 1024 * Q * (15 / 2) :=
    norm_fivePlace hQ.le (by norm_num) (by norm_num)
  have nB : ‖fivePlace Q (-45 / 4) 15 0‖ = 1024 * Q * (75 / 4) :=
    norm_fivePlace hQ.le (by norm_num) (by norm_num)
  have nC : ‖fivePlace Q (-45 / 4) 0 15‖ = 1024 * Q * (75 / 4) :=
    norm_fivePlace hQ.le (by norm_num) (by norm_num)
  have nD : ‖fivePlace Q (5 / 4) 10 5‖ = 1024 * Q * (45 / 4) :=
    norm_fivePlace hQ.le (by norm_num) (by norm_num)
  have nE : ‖fivePlace Q 10 0 0‖ = 1024 * Q * 10 :=
    norm_fivePlace hQ.le (by norm_num) (by norm_num)
  refine ⟨⟨?_, ?_, ?_, ?_, ?_⟩, fun T y hA hB hC hD hE => ?_⟩
  · rw [zero_sub, norm_neg, nA, sub_zero, abs_sub_comm]
    exact hσA
  · rw [zero_sub, norm_neg, nB, sub_zero, abs_sub_comm]
    exact hσB
  · rw [zero_sub, norm_neg, nC, sub_zero, abs_sub_comm]
    exact hσC
  · rw [zero_sub, norm_neg, nD, sub_zero, abs_sub_comm]
    exact hσD
  · rw [zero_sub, norm_neg, nE, sub_zero, abs_sub_comm]
    exact hσE
  · refine five_receptions_core (y₀ := y 0) (y₁ := y 1) (y₂ := y 2) hQ
      (norm_le_sum_abs_three y) (norm_nonneg _) (norm_nonneg _) (norm_nonneg _)
      (norm_nonneg _) (norm_nonneg _) ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ hσA hσB hσC hσD hσE hA hB
      hC hD hE
    · rw [norm_sub_sq_three, fivePlace_zero, fivePlace_one, fivePlace_two]
      ring
    · rw [norm_sub_sq_three, fivePlace_zero, fivePlace_one, fivePlace_two]
      ring
    · rw [norm_sub_sq_three, fivePlace_zero, fivePlace_one, fivePlace_two]
      ring
    · rw [norm_sub_sq_three, fivePlace_zero, fivePlace_one, fivePlace_two]
    · rw [norm_sub_sq_three, fivePlace_zero, fivePlace_one, fivePlace_two]
      ring
    · exact (norm_sub_le _ _).trans_eq (by rw [nA])
    · exact (norm_sub_le _ _).trans_eq (by rw [nB])
    · exact (norm_sub_le _ _).trans_eq (by rw [nC])
    · exact (norm_sub_le _ _).trans_eq (by rw [nD])
    · exact (norm_sub_le _ _).trans_eq (by rw [nE])

/-! ### The numbers of the group's frame from the boost -/

/-- The direction of motion: the first axis. -/
def fiveDir : EuclideanSpace ℝ (Fin 3) := EuclideanSpace.single 0 1

theorem norm_fiveDir : ‖fiveDir‖ = 1 := by
  simp [fiveDir]

theorem inner_fiveDir_fivePlace (Q a b c : ℝ) : ⟪fiveDir, fivePlace Q a b c⟫ = 1024 * Q * a := by
  simp [fiveDir, fivePlace, EuclideanSpace.inner_single_left]

/-- The Lorentz factor of the speed `3/5` is `5/4`. -/
theorem boostGamma_three_fifths : boostGamma (3 / 5) = 5 / 4 := by
  rw [boostGamma, show (1 : ℝ) - (3 / 5) ^ 2 = (4 / 5) ^ 2 by norm_num,
    Real.sqrt_sq (by norm_num)]
  norm_num

/-- ★★ **One reception, from the boost.** An observer of the group moving along the first
axis at `3/5` starts at `1024 Q · (a, b, c)` with the others. A messenger from the origin at
the start reaches it at the resting time `1024 Q · t` exactly when
`(a + 3t/5)² + b² + c² = t²`, `t ≥ 0`. Then the reception is future null from the origin; the
observer rests in the group's frame at `1024 Q · (5a/4, b, c)`; and its reading, corrected
for the common start, is `1024 Q · (4t/5 − 3a/4)`. -/
theorem five_reception_frame {Q a b c t : ℝ} (ht : 0 ≤ t) (hQ : 0 ≤ Q)
    (h : (a + 3 / 5 * t) ^ 2 + b ^ 2 + c ^ 2 = t ^ 2) :
    minkowskiSqD (((1024 * Q * t, fivePlace Q a b c + (3 / 5 * (1024 * Q * t)) • fiveDir)
        : ℝ × EuclideanSpace ℝ (Fin 3)) - 0) = 0
      ∧ 0 ≤ (((1024 * Q * t, fivePlace Q a b c + (3 / 5 * (1024 * Q * t)) • fiveDir)
        : ℝ × EuclideanSpace ℝ (Fin 3)) - 0).1
      ∧ comovingPlace fiveDir (3 / 5) (fivePlace Q a b c) = fivePlace Q (5 / 4 * a) b c
      ∧ 1024 * Q * t / boostGamma (3 / 5)
          - 3 / 5 * ⟪fiveDir, comovingPlace fiveDir (3 / 5) (fivePlace Q a b c)⟫
        = 1024 * Q * (4 / 5 * t - 3 / 4 * a) := by
  have hplace : comovingPlace fiveDir (3 / 5) (fivePlace Q a b c)
      = fivePlace Q (5 / 4 * a) b c := by
    rw [comovingPlace, inner_fiveDir_fivePlace, boostGamma_three_fifths]
    ext k
    fin_cases k <;> (simp [fivePlace, fiveDir]; try ring)
  refine ⟨?_, ?_, hplace, ?_⟩
  · rw [sub_zero, minkowskiSqD_eq]
    have h2 := norm_sub_sq_three (fivePlace Q a b c + (3 / 5 * (1024 * Q * t)) • fiveDir) 0
    rw [sub_zero] at h2
    dsimp only
    rw [h2]
    simp [fivePlace, fiveDir]
    linear_combination (-(1024 * Q) ^ 2) * h
  · rw [sub_zero]
    exact mul_nonneg (by positivity) ht
  · rw [hplace, inner_fiveDir_fivePlace, boostGamma_three_fifths]
    ring

/-- The boost of the common start is the common start. -/
theorem boostD_fiveDir_zero :
    boostD fiveDir (3 / 5) (0 : ℝ × EuclideanSpace ℝ (Fin 3)) = 0 := by
  simp [boostD]

/-- ★★★ **The five numbers of the chart are the boost's.** For the five observers of the
group moving at `3/5` along the first axis, started with the others at `1024 Q` times
`(6, 0, 0)`, `(−9, 15, 0)`, `(−9, 0, 15)`, `(1, 10, 5)`, `(8, 0, 0)`, and messengers from the
origin at the start reaching them at the resting times `1024 Q` times `15, 15, 15, 15, 20`:
each reception is future null from the origin; the observers rest in the group's frame at the
places of `five_receptions_chart`; their corrected readings are its values; and the boost of
the event is the origin, at the distance from each place that the reading less its time
gives (`reception_chart_boostD`). -/
theorem five_receptions_frame {Q : ℝ} (hQ : 0 ≤ Q) :
    comovingPlace fiveDir (3 / 5) (fivePlace Q 6 0 0) = fivePlace Q (15 / 2) 0 0
      ∧ comovingPlace fiveDir (3 / 5) (fivePlace Q (-9) 15 0) = fivePlace Q (-45 / 4) 15 0
      ∧ comovingPlace fiveDir (3 / 5) (fivePlace Q (-9) 0 15) = fivePlace Q (-45 / 4) 0 15
      ∧ comovingPlace fiveDir (3 / 5) (fivePlace Q 1 10 5) = fivePlace Q (5 / 4) 10 5
      ∧ comovingPlace fiveDir (3 / 5) (fivePlace Q 8 0 0) = fivePlace Q 10 0 0
      ∧ boostD fiveDir (3 / 5) 0 = 0
      ∧ ‖(boostD fiveDir (3 / 5) 0).2 - fivePlace Q (15 / 2) 0 0‖
          = 1024 * Q * (15 / 2) - (boostD fiveDir (3 / 5) 0).1
      ∧ ‖(boostD fiveDir (3 / 5) 0).2 - fivePlace Q (-45 / 4) 15 0‖
          = 1024 * Q * (75 / 4) - (boostD fiveDir (3 / 5) 0).1
      ∧ ‖(boostD fiveDir (3 / 5) 0).2 - fivePlace Q (-45 / 4) 0 15‖
          = 1024 * Q * (75 / 4) - (boostD fiveDir (3 / 5) 0).1
      ∧ ‖(boostD fiveDir (3 / 5) 0).2 - fivePlace Q (5 / 4) 10 5‖
          = 1024 * Q * (45 / 4) - (boostD fiveDir (3 / 5) 0).1
      ∧ ‖(boostD fiveDir (3 / 5) 0).2 - fivePlace Q 10 0 0‖
          = 1024 * Q * 10 - (boostD fiveDir (3 / 5) 0).1 := by
  have hn := norm_fiveDir
  have hv : |(3 / 5 : ℝ)| < 1 := by norm_num [abs_of_pos]
  obtain ⟨nA, fA, pA, rA⟩ := five_reception_frame (a := 6) (b := 0) (c := 0) (t := 15)
    (by norm_num) hQ (by norm_num)
  obtain ⟨nB, fB, pB, rB⟩ := five_reception_frame (a := -9) (b := 15) (c := 0) (t := 15)
    (by norm_num) hQ (by norm_num)
  obtain ⟨nC, fC, pC, rC⟩ := five_reception_frame (a := -9) (b := 0) (c := 15) (t := 15)
    (by norm_num) hQ (by norm_num)
  obtain ⟨nD, fD, pD, rD⟩ := five_reception_frame (a := 1) (b := 10) (c := 5) (t := 15)
    (by norm_num) hQ (by norm_num)
  obtain ⟨nE, fE, pE, rE⟩ := five_reception_frame (a := 8) (b := 0) (c := 0) (t := 20)
    (by norm_num) hQ (by norm_num)
  have rd : ∀ {a b c t : ℝ} {q : EuclideanSpace ℝ (Fin 3)} {r : ℝ},
      minkowskiSqD (((1024 * Q * t, fivePlace Q a b c + (3 / 5 * (1024 * Q * t)) • fiveDir)
        : ℝ × EuclideanSpace ℝ (Fin 3)) - 0) = 0 →
      0 ≤ (((1024 * Q * t, fivePlace Q a b c + (3 / 5 * (1024 * Q * t)) • fiveDir)
        : ℝ × EuclideanSpace ℝ (Fin 3)) - 0).1 →
      comovingPlace fiveDir (3 / 5) (fivePlace Q a b c) = q →
      1024 * Q * t / boostGamma (3 / 5)
          - 3 / 5 * ⟪fiveDir, comovingPlace fiveDir (3 / 5) (fivePlace Q a b c)⟫ = r →
      ‖(boostD fiveDir (3 / 5) 0).2 - q‖ = r - (boostD fiveDir (3 / 5) 0).1 :=
    fun hnull hfut hq hr => by
      have h := reception_boostD hn hv
        (boostD_started_worldline hn hv (fivePlace Q _ _ _) (1024 * Q * _)) hnull hfut
      rw [hr, hq] at h
      exact h
  have pA' : comovingPlace fiveDir (3 / 5) (fivePlace Q 6 0 0) = fivePlace Q (15 / 2) 0 0 :=
    pA.trans (by norm_num)
  have pB' : comovingPlace fiveDir (3 / 5) (fivePlace Q (-9) 15 0)
      = fivePlace Q (-45 / 4) 15 0 := pB.trans (by norm_num)
  have pC' : comovingPlace fiveDir (3 / 5) (fivePlace Q (-9) 0 15)
      = fivePlace Q (-45 / 4) 0 15 := pC.trans (by norm_num)
  have pD' : comovingPlace fiveDir (3 / 5) (fivePlace Q 1 10 5) = fivePlace Q (5 / 4) 10 5 :=
    pD.trans (by norm_num)
  have pE' : comovingPlace fiveDir (3 / 5) (fivePlace Q 8 0 0) = fivePlace Q 10 0 0 :=
    pE.trans (by norm_num)
  refine ⟨pA', pB', pC', pD', pE', boostD_fiveDir_zero, ?_, ?_, ?_, ?_, ?_⟩
  · exact (rd nA fA pA' rA).trans (by ring)
  · exact (rd nB fB pB' rB).trans (by ring)
  · exact (rd nC fC pC' rC).trans (by ring)
  · exact (rd nD fD pD' rD).trans (by ring)
  · exact (rd nE fE pE' rE).trans (by ring)

end CSD.RecordLayer
