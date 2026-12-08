/-
Copyright (c) 2026 Zayn Blore. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zayn Blore
-/
module

public import CsdLean4.RecordLayer.UnifiedTorusLaterEvent
public import CsdLean4.RecordLayer.UnifiedTorusMovingChart
public import CsdLean4.RecordLayer.UnifiedRingShift

/-!
# Two events, one boost: the moving group's charts of two events from tick counts

**Category:** 7-SigmaLayer (the record layer). BACKLOG #444, twenty-sixth brick: obligation
UO-30 in `3 + 1` (one transformation on more than one event), with UO-17 and UO-29; link L4
of `specs/unified-record-spacetime-plan.md` §9.1. No new assumption.

The five clocks of UD-334 chart two events from their tick counts. The first is the common
start at the origin (UD-334). The second is at the resting time `15/4` and the place
`(9/4, 0, 0)`, in units of `U = 1024 Q` sites with the messengers' speed `1`: five
messengers prepared elsewhere cross there, one toward each clock. The boost by `3/5` along the
first axis carries the first event to the origin and the second to the time `3` and the place
`0`. The clocks, their places and their offsets are the same for both events; only the counts
differ.

* `ringNear_iff_sub`, `ringNear_add_add`, `torusNear_add_add`, ★★ `gateOp_translate` — **the
  gate depends only on the difference of the two sites**, so a run with the messenger prepared
  at `s` and the clock at `c + s` is the run with the messenger at the origin and the clock at
  `c`;
* `five_receptions_core_later`, ★★ `five_receptions_chart_later` — the chart of
  `ReceptionChartFive.lean` with the tolerances `64 Q` and `76 Q`, about the event `(3U, 0)`;
* ★ `boostD_second_event` — **the boost of the second event is `(3U, 0)`**;
* `galileoD`, `galileoD_second_event` (since UD-338) — the Galilean change of frame, which
  carries the second event to `(15U/4, 0)`;
* `laterStart`, `movLaterStart`;
* ★★★ `torus_two_events_one_boost` — **the five clocks, with their messengers prepared at the
  starts of either event, have tick counts; for each event the boost of its resting time and
  place fits the corrected readings, and every time and place of the group's frame that fits
  them is near the boost: within `537 Q` and `264 Q` for the first event, `715 Q` and
  `362 Q` for the second (since UD-338; `1536 Q`, `1741 Q`, `1880 Q`, `1994 Q` before), and the
  Galilean image `(3840 Q, 0)` of the second event does not fit its readings.**

## Exact scope

* **The chart of the second event tells the boost from a Galilean change of frame, with the
  boost's corrections** (since UD-338). The Galilean frame gives the place `0` too and the
  time `15U/4 = 3840 Q`, `768 Q` from `3072 Q`, outside the time bound `362 Q`: so
  `(3840 Q, 0)` does not fit the corrected readings. The corrections, the offsets
  `(3/5) · q₀` of `movReading`, are the boost's and supplied; an observer who corrected the
  counts otherwise is not considered. The slowed count itself (UD-329 to UD-331) also tells
  the two apart. Until UD-338 the time bound was `1994 Q` and did not separate them. The
  bounds are not an improving family: one lattice, one set of tolerances.
* **The events are where five messenger packets cross**, prepared so, and their resting times
  and places are those of the preparation, supplied; the resting group does not chart them
  here.
* **Ten runs, five for each event.** The second event's messengers are prepared at
  `laterStart`, behind the first's; nothing joins the two sets of runs in one arena.
* **Supplied as in UD-334**: the velocity, the clocks' places in the group's frame, the common
  start, the rest tick and the speed. UO-17, UO-29 and UO-30 are not met.

References: `specs/BACKLOG.md` #444; `specs/unified-record-spacetime-plan.md` (UO-17, UO-29,
UO-30, UD-309, UD-334, UD-335, §9.1); `RecordLayer/UnifiedTorusLaterEvent.lean`;
`RecordLayer/UnifiedTorusMovingChart.lean` (`torus_moving_group_chart`, `movReading`);
`RecordLayer/ReceptionChartFive.lean` (`five_receptions_core`, `fivePlace`, `fiveDir`,
`boostGamma_three_fifths`); `RecordLayer/UnifiedRingShift.lean` (`cos_site_sub`);
`RecordLayer/UnifiedTorusGate.lean` (`torusNear`); `specs/future-work.md`.
-/

@[expose] public section

noncomputable section

open CSD.CV CSD.LF4 Projectivization Matrix.UnitaryGroup MeasureTheory NormedSpace Set
open scoped Manifold ContDiff Matrix Matrix.Norms.L2Operator LinearAlgebra.Projectivization
open scoped Topology Kronecker RealInnerProductSpace

namespace CSD.RecordLayer

/-! ### The gate depends on the difference of the sites -/

theorem ringNear_iff_sub {L : ℕ} [NeZero L] (w : ℝ) (k k' : ZMod L) :
    ringNear L w k k' ↔ Real.cos w ≤ Real.cos (2 * Real.pi * (k - k').val / L - 0) := by
  rw [ringNear, cos_site_sub, sub_zero]

theorem ringNear_add_add {L : ℕ} [NeZero L] (w : ℝ) (k k' h : ZMod L) :
    ringNear L w (k + h) (k' + h) ↔ ringNear L w k k' := by
  rw [ringNear_iff_sub, ringNear_iff_sub, add_sub_add_right_eq_sub]

theorem torusNear_add_add {ι : Type*} {L : ℕ} [NeZero L] (w : ι → ℝ) (x y h : ι → ZMod L) :
    torusNear L w (x + h) (y + h) ↔ torusNear L w x y :=
  forall_congr' fun i => ringNear_add_add (w i) (x i) (y i) (h i)

/-- ★★ **The gate depends only on the difference of the two sites.** A messenger whose
index `p` sits at `p.1 + s` and a device placed at `c'`, with `c' = c + s`: the gate is the
gate of a messenger at `p.1` and a device placed at `c`. -/
theorem gateOp_translate {ι S : Type*} [Fintype ι] [DecidableEq ι] [Fintype S] [DecidableEq S]
    {L : ℕ} [NeZero L] (w : ι → ℝ)
    (Y : Matrix (((ι → ZMod L) × S) × Fin 2) (((ι → ZMod L) × S) × Fin 2) ℂ)
    {c c' s : ι → ZMod L} (h : c' = c + s) :
    gateOp (fun p : (ι → ZMod L) × S => p.1 + s) (shiftedDeviceSiteD (S := S) c')
        (fun k k' => ¬ torusNear L w k k') Y
      = gateOp (Prod.fst : (ι → ZMod L) × S → ι → ZMod L) (shiftedDeviceSiteD (S := S) c)
        (fun k k' => ¬ torusNear L w k k') Y := by
  have hc : ∀ (p : (ι → ZMod L) × S) (q : ((ι → ZMod L) × S) × Fin 2),
      torusNear L w (p.1 + s) (shiftedDeviceSiteD c' q)
        ↔ torusNear L w p.1 (shiftedDeviceSiteD c q) := fun p q => by
    rw [shiftedDeviceSiteD, shiftedDeviceSiteD, h, ← add_assoc, torusNear_add_add]
  unfold gateOp coincProj
  congr 2
  funext pq
  simp only [hc]

set_option maxHeartbeats 1600000 in
/-- ★★ **The five receptions with wider tolerances**: `five_receptions_core` with the
tolerances `64 Q` (`76 Q` for the fifth); then `Y ≤ 1880 Q` and `|T| ≤ 1994 Q`. -/
theorem five_receptions_core_later {Q T y₀ y₁ y₂ Y aA aB aC aD aE σA σB σC σD σE : ℝ} (hQ : 0 < Q)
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
    (hσA : |σA - 1024 * Q * (15 / 2)| ≤ 64 * Q) (hσB : |σB - 1024 * Q * (75 / 4)| ≤ 64 * Q)
    (hσC : |σC - 1024 * Q * (75 / 4)| ≤ 64 * Q) (hσD : |σD - 1024 * Q * (45 / 4)| ≤ 64 * Q)
    (hσE : |σE - 1024 * Q * 10| ≤ 76 * Q)
    (hfA : |aA - (σA - T)| ≤ 64 * Q) (hfB : |aB - (σB - T)| ≤ 64 * Q)
    (hfC : |aC - (σC - T)| ≤ 64 * Q) (hfD : |aD - (σD - T)| ≤ 64 * Q)
    (hfE : |aE - (σE - T)| ≤ 76 * Q) :
    Y ≤ 1880 * Q ∧ |T| ≤ 1994 * Q := by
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
  have bA : 2 * (64 * Q) * (2 * aA + 2 * (64 * Q))
      ≤ Q * (128 * (2 * Y + 15360 * Q + 128 * Q)) := by
    linarith [mul_le_mul_of_nonneg_left hAt hQ.le]
  have bB : 2 * (64 * Q) * (2 * aB + 2 * (64 * Q))
      ≤ Q * (128 * (2 * Y + 38400 * Q + 128 * Q)) := by
    linarith [mul_le_mul_of_nonneg_left hBt hQ.le]
  have bC : 2 * (64 * Q) * (2 * aC + 2 * (64 * Q))
      ≤ Q * (128 * (2 * Y + 38400 * Q + 128 * Q)) := by
    linarith [mul_le_mul_of_nonneg_left hCt hQ.le]
  have bD : 2 * (64 * Q) * (2 * aD + 2 * (64 * Q))
      ≤ Q * (128 * (2 * Y + 23040 * Q + 128 * Q)) := by
    linarith [mul_le_mul_of_nonneg_left hDt hQ.le]
  have bE : 2 * (76 * Q) * (2 * aE + 2 * (76 * Q))
      ≤ Q * (152 * (2 * Y + 20480 * Q + 152 * Q)) := by
    linarith [mul_le_mul_of_nonneg_left hEt hQ.le]
  -- the four differences, with `Q` cancelled
  have dB : |-(75 / 4) * y₀ + 15 * y₁ - 45 / 4 * T| * 2048
      ≤ 128 * (2 * Y + 38400 * Q + 128 * Q) + 128 * (2 * Y + 15360 * Q + 128 * Q) := by
    refine le_of_mul_le_mul_left ?_ hQ
    have e : Q * (|-(75 / 4) * y₀ + 15 * y₁ - 45 / 4 * T| * 2048)
        = |2 * (1024 * Q) * (-(75 / 4) * y₀ + 15 * y₁ - 45 / 4 * T)| := by
      rw [abs_mul, abs_of_pos (by positivity : (0 : ℝ) < 2 * (1024 * Q))]
      ring
    rw [e, abs_le]
    constructor <;> linarith [sA.1, sA.2, sB.1, sB.2, bA, bB]
  have dC : |-(75 / 4) * y₀ + 15 * y₂ - 45 / 4 * T| * 2048
      ≤ 128 * (2 * Y + 38400 * Q + 128 * Q) + 128 * (2 * Y + 15360 * Q + 128 * Q) := by
    refine le_of_mul_le_mul_left ?_ hQ
    have e : Q * (|-(75 / 4) * y₀ + 15 * y₂ - 45 / 4 * T| * 2048)
        = |2 * (1024 * Q) * (-(75 / 4) * y₀ + 15 * y₂ - 45 / 4 * T)| := by
      rw [abs_mul, abs_of_pos (by positivity : (0 : ℝ) < 2 * (1024 * Q))]
      ring
    rw [e, abs_le]
    constructor <;> linarith [sA.1, sA.2, sC.1, sC.2, bA, bC]
  have dD : |-(25 / 4) * y₀ + 10 * y₁ + 5 * y₂ - 15 / 4 * T| * 2048
      ≤ 128 * (2 * Y + 23040 * Q + 128 * Q) + 128 * (2 * Y + 15360 * Q + 128 * Q) := by
    refine le_of_mul_le_mul_left ?_ hQ
    have e : Q * (|-(25 / 4) * y₀ + 10 * y₁ + 5 * y₂ - 15 / 4 * T| * 2048)
        = |2 * (1024 * Q) * (-(25 / 4) * y₀ + 10 * y₁ + 5 * y₂ - 15 / 4 * T)| := by
      rw [abs_mul, abs_of_pos (by positivity : (0 : ℝ) < 2 * (1024 * Q))]
      ring
    rw [e, abs_le]
    constructor <;> linarith [sA.1, sA.2, sD.1, sD.2, bA, bD]
  have dE : |5 / 2 * y₀ - 5 / 2 * T| * 2048
      ≤ 152 * (2 * Y + 20480 * Q + 152 * Q) + 128 * (2 * Y + 15360 * Q + 128 * Q) := by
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
  have h0 : |y₀| ≤ ((128 * (2 * Y + 38400 * Q + 128 * Q)
        + 128 * (2 * Y + 15360 * Q + 128 * Q)) * (3 / 2)
      + (128 * (2 * Y + 23040 * Q + 128 * Q) + 128 * (2 * Y + 15360 * Q + 128 * Q)) * (3 / 2)
      + (152 * (2 * Y + 20480 * Q + 152 * Q) + 128 * (2 * Y + 15360 * Q + 128 * Q)) * (9 / 2))
      / (30 * 2048) + 0 := by
    rw [abs_le]
    constructor <;> linarith [dB'.1, dB'.2, dC'.1, dC'.2, dD'.1, dD'.2, dE'.1, dE'.2]
  have h1 : |y₁| ≤ ((128 * (2 * Y + 38400 * Q + 128 * Q)
        + 128 * (2 * Y + 15360 * Q + 128 * Q))
      + (128 * (2 * Y + 23040 * Q + 128 * Q) + 128 * (2 * Y + 15360 * Q + 128 * Q)) * 3)
      / (30 * 2048) := by
    rw [abs_le]
    constructor <;> linarith [dC'.1, dC'.2, dD'.1, dD'.2]
  have h2 : |y₂| ≤ ((128 * (2 * Y + 38400 * Q + 128 * Q)
        + 128 * (2 * Y + 15360 * Q + 128 * Q)) * 3
      + (128 * (2 * Y + 23040 * Q + 128 * Q) + 128 * (2 * Y + 15360 * Q + 128 * Q)) * 3)
      / (30 * 2048) := by
    rw [abs_le]
    constructor <;> linarith [dB'.1, dB'.2, dC'.1, dC'.2, dD'.1, dD'.2]
  have hYb : Y ≤ 1880 * Q := by linarith
  refine ⟨hYb, ?_⟩
  rw [abs_le]
  have h0' := abs_le.1 h0
  constructor <;> linarith [dE'.1, dE'.2, h0'.1, h0'.2]


/-! ### The chart of the second event -/

/-- ★★ **The chart of the second event.** The five places of `five_receptions_chart`; if each
corrected reading less `3072 Q` is within `64 Q` (`76 Q` for the fifth) of its value there,
then `(3072 Q, 0)` fits the five readings within those tolerances, and every `(T, y)` that
fits them has `‖y‖ ≤ 715 Q` and `|T − 3072 Q| ≤ 362 Q` (`five_receptions_core_later` gives
`1880 Q` and `1994 Q`, and `five_receptions_sharpen_later` the rest). -/
theorem five_receptions_chart_later {Q σA σB σC σD σE : ℝ} (hQ : 0 < Q)
    (hσA : |σA - 3072 * Q - 1024 * Q * (15 / 2)| ≤ 64 * Q)
    (hσB : |σB - 3072 * Q - 1024 * Q * (75 / 4)| ≤ 64 * Q)
    (hσC : |σC - 3072 * Q - 1024 * Q * (75 / 4)| ≤ 64 * Q)
    (hσD : |σD - 3072 * Q - 1024 * Q * (45 / 4)| ≤ 64 * Q)
    (hσE : |σE - 3072 * Q - 1024 * Q * 10| ≤ 76 * Q) :
    (|‖(0 : EuclideanSpace ℝ (Fin 3)) - fivePlace Q (15 / 2) 0 0‖ - (σA - 3072 * Q)| ≤ 64 * Q
      ∧ |‖(0 : EuclideanSpace ℝ (Fin 3)) - fivePlace Q (-45 / 4) 15 0‖ - (σB - 3072 * Q)|
          ≤ 64 * Q
      ∧ |‖(0 : EuclideanSpace ℝ (Fin 3)) - fivePlace Q (-45 / 4) 0 15‖ - (σC - 3072 * Q)|
          ≤ 64 * Q
      ∧ |‖(0 : EuclideanSpace ℝ (Fin 3)) - fivePlace Q (5 / 4) 10 5‖ - (σD - 3072 * Q)|
          ≤ 64 * Q
      ∧ |‖(0 : EuclideanSpace ℝ (Fin 3)) - fivePlace Q 10 0 0‖ - (σE - 3072 * Q)| ≤ 76 * Q)
    ∧ ∀ (T : ℝ) (y : EuclideanSpace ℝ (Fin 3)),
        |‖y - fivePlace Q (15 / 2) 0 0‖ - (σA - T)| ≤ 64 * Q →
        |‖y - fivePlace Q (-45 / 4) 15 0‖ - (σB - T)| ≤ 64 * Q →
        |‖y - fivePlace Q (-45 / 4) 0 15‖ - (σC - T)| ≤ 64 * Q →
        |‖y - fivePlace Q (5 / 4) 10 5‖ - (σD - T)| ≤ 64 * Q →
        |‖y - fivePlace Q 10 0 0‖ - (σE - T)| ≤ 76 * Q →
        ‖y‖ ≤ 715 * Q ∧ |T - 3072 * Q| ≤ 362 * Q := by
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
  have sh : ∀ σ T : ℝ, σ - T = (σ - 3072 * Q) - (T - 3072 * Q) := fun σ T => by ring
  refine ⟨⟨?_, ?_, ?_, ?_, ?_⟩, fun T y hA hB hC hD hE => ?_⟩
  · rw [zero_sub, norm_neg, nA, abs_sub_comm]
    exact hσA
  · rw [zero_sub, norm_neg, nB, abs_sub_comm]
    exact hσB
  · rw [zero_sub, norm_neg, nC, abs_sub_comm]
    exact hσC
  · rw [zero_sub, norm_neg, nD, abs_sub_comm]
    exact hσD
  · rw [zero_sub, norm_neg, nE, abs_sub_comm]
    exact hσE
  · have hA' := hA
    have hB' := hB
    have hC' := hC
    have hD' := hD
    have hE' := hE
    rw [sh σA T] at hA'
    rw [sh σB T] at hB'
    rw [sh σC T] at hC'
    rw [sh σD T] at hD'
    rw [sh σE T] at hE'
    have hcrude : ‖y‖ ≤ 1880 * Q ∧ |T - 3072 * Q| ≤ 1994 * Q := by
      refine five_receptions_core_later (y₀ := y 0) (y₁ := y 1) (y₂ := y 2) hQ
        (norm_le_sum_abs_three y) (norm_nonneg _) (norm_nonneg _) (norm_nonneg _)
        (norm_nonneg _) (norm_nonneg _) ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ hσA hσB hσC hσD hσE hA' hB'
        hC' hD' hE'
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
    exact five_receptions_sharpen_later (T₀ := 3072 * Q) hQ hcrude.1 hσA hσB hσC hσD hA hB hC
      hD

/-- ★ **The boost of the second event.** In units where the messengers' speed is `1`, the
event at the resting time `1024 Q · 15/4` and the place `1024 Q · (9/4, 0, 0)` is carried by
the boost by `3/5` along the first axis to the time `1024 Q · 3` and the place `0`. -/
theorem boostD_second_event (Q : ℝ) :
    boostD fiveDir (3 / 5) (1024 * Q * (15 / 4), fivePlace Q (9 / 4) 0 0)
      = (3072 * Q, 0) := by
  have hn : ⟪fiveDir, fivePlace Q (9 / 4) 0 0⟫ = 1024 * Q * (9 / 4) :=
    inner_fiveDir_fivePlace Q _ _ _
  refine Prod.ext ?_ ?_
  · simp only [boostD, hn, boostGamma_three_fifths]
    ring
  · simp only [boostD, hn, boostGamma_three_fifths]
    ext k
    fin_cases k <;> (simp [fivePlace, fiveDir]; try ring)

/-- **The Galilean change of frame** by the velocity `v` along `n`: the time is kept and the
place moves back by `v t n`. The `3 + 1` form of `galileo` (`GalileanTransformation.lean`). -/
def galileoD (n : EuclideanSpace ℝ (Fin 3)) (v : ℝ) (e : ℝ × EuclideanSpace ℝ (Fin 3)) :
    ℝ × EuclideanSpace ℝ (Fin 3) :=
  (e.1, e.2 - (v * e.1) • n)

/-- The Galilean change of frame by `3/5` along the first axis carries the second event to the
time `1024 Q · 15/4 = 3840 Q` and the place `0`: the boost's place, `768 Q` later. -/
theorem galileoD_second_event (Q : ℝ) :
    galileoD fiveDir (3 / 5) (1024 * Q * (15 / 4), fivePlace Q (9 / 4) 0 0) = (3840 * Q, 0) := by
  refine Prod.ext ?_ ?_
  · simp only [galileoD]
    ring
  · simp only [galileoD]
    ext k
    fin_cases k <;> (simp [fivePlace, fiveDir]; try ring)

/-! ### The two events from tick counts -/

section Runs

variable {L : ℕ} [NeZero L] {a b : ℕ}

/-- Where the messenger `j` of the second event is prepared: behind the first event's by
`1/4 · recC j`, so that relative to it the clock starts at `recSiteLater`. -/
def laterStart (L Q : ℕ) (j : Fin 4) : Fin 3 → ZMod L := recSite L Q j - recSiteLater L Q j

/-- Where the fifth messenger of the second event is prepared. -/
def movLaterStart (L Q : ℕ) : Fin 3 → ZMod L := movSite L Q - movSiteLater L Q


set_option maxHeartbeats 1600000 in
/-- ★★★ **The moving group's chart of the second event, from tick counts.** The five clocks
of UD-334, at their places, with messengers prepared at `laterStart` and `movLaterStart` so
that they cross at the second event. For reading times `t' j` within `4800 Q/48000` of
`4800 Q` and `tE'` within `6080 Q/24000` of `6080 Q` there are tick counts `N j`, `NE`, each of
its own flow, whose corrected readings `movReading Q (N · 2π/(16/Q)) c₀`, with the same
offsets as for the first event, are fitted by the boost `(3072 Q, 0)` of the second event
within `64 Q` (`76 Q` for the fifth); every `T` and `y` that fit them have
`‖y‖ ≤ 715 Q` and `|T − 3072 Q| ≤ 362 Q`; and the Galilean image `(3840 Q, 0)` of the event
does not fit them. -/
theorem torus_second_event_chart {Q : ℕ} (hL : L = 65536 * Q) (hQ : 10 ^ 40 ≤ Q)
    (e₁ : (Fin 3 → ZMod L) × (Fin 2 × Fin 2) ≃ Fin (a + 1))
    (e₂ : ((Fin 3 → ZMod L) × (Fin 2 × Fin 2)) × Fin 2 ≃ Fin (b + 1)) (t' : Fin 4 → ℝ)
    (ht1 : ∀ j, 4800 * (Q : ℝ) - 4800 * Q / 48000 ≤ t' j)
    (ht2 : ∀ j, t' j ≤ 4800 * (Q : ℝ) + 4800 * Q / 48000) {tE' : ℝ}
    (htE1 : 6080 * (Q : ℝ) - 6080 * Q / 24000 ≤ tE')
    (htE2 : tE' ≤ 6080 * (Q : ℝ) + 6080 * Q / 24000) :
    ∃ (N : Fin 4 → ℕ) (NE : ℕ),
      (∀ j, IsTickCount {x : EchoSigma (a * (b + 1) + b) | x.2 ∈ readyArc 2}
        {x : EchoSigma (a * (b + 1) + b) | x.2 ∈ displayArc}
        (fun s => coincFlow e₁ e₂
          (latticeDiracHam (L := L) (fun i : Fin 3 => pauli 0 ⊗ₖ pauli i)
            (pauli 2 ⊗ₖ (1 : Matrix (Fin 2) (Fin 2) ℂ)) 2 fastMu)
          (deviceHamD (L := L) (fun i : Fin 3 => pauli 0 ⊗ₖ pauli i)
            (pauli 2 ⊗ₖ (1 : Matrix (Fin 2) (Fin 2) ℂ)) 2 movMu (movMu + 16 / (Q : ℝ))) 0
          (gateOp (fun p : (Fin 3 → ZMod L) × (Fin 2 × Fin 2) => p.1 + laterStart L Q j)
            (shiftedDeviceSiteD (S := Fin 2 × Fin 2) (recSite L Q j))
            (fun k k' => ¬ torusNear L (fun _ => Real.pi / 20000) k k')
            (levelSwap ((Fin 3 → ZMod L) × (Fin 2 × Fin 2))))
          trainF_periodic (scaledTrainF_periodic (16 / (10 * (Q : ℝ)))) contDiff_trainF
          (contDiff_scaledTrainF (16 / (10 * (Q : ℝ)))) s
          ((idxArenaEquiv (prodIdx e₁ e₂)
            (prodRay (Projectivization.mk ℂ _ (fastPacket_ne_zero hQ hL j))
              (Projectivization.mk ℂ _ (movDevice_ne_zero hQ hL))), arrivalFibre),
            ((((1 / 12 : ℝ) : CircleFibre)), (0 : AddCircle (1 : ℝ))))) (t' j) (N j))
      ∧ IsTickCount {x : EchoSigma (a * (b + 1) + b) | x.2 ∈ readyArc 2}
        {x : EchoSigma (a * (b + 1) + b) | x.2 ∈ displayArc}
        (fun s => coincFlow e₁ e₂
          (latticeDiracHam (L := L) (fun i : Fin 3 => pauli 0 ⊗ₖ pauli i)
            (pauli 2 ⊗ₖ (1 : Matrix (Fin 2) (Fin 2) ℂ)) 2 fastMu)
          (deviceHamD (L := L) (fun i : Fin 3 => pauli 0 ⊗ₖ pauli i)
            (pauli 2 ⊗ₖ (1 : Matrix (Fin 2) (Fin 2) ℂ)) 2 movMu (movMu + 16 / (Q : ℝ))) 0
          (gateOp (fun p : (Fin 3 → ZMod L) × (Fin 2 × Fin 2) => p.1 + movLaterStart L Q)
            (shiftedDeviceSiteD (S := Fin 2 × Fin 2) (movSite L Q))
            (fun k k' => ¬ torusNear L (fun _ => Real.pi / 20000) k k')
            (levelSwap ((Fin 3 → ZMod L) × (Fin 2 × Fin 2))))
          trainF_periodic (scaledTrainF_periodic (16 / (10 * (Q : ℝ)))) contDiff_trainF
          (contDiff_scaledTrainF (16 / (10 * (Q : ℝ)))) s
          ((idxArenaEquiv (prodIdx e₁ e₂)
            (prodRay (Projectivization.mk ℂ _ (fastPacket_ne_zero hQ hL 0))
              (Projectivization.mk ℂ _ (movDevice_ne_zero hQ hL))), arrivalFibre),
            ((((1 / 12 : ℝ) : CircleFibre)), (0 : AddCircle (1 : ℝ))))) tE' NE
      ∧ (|‖(0 : EuclideanSpace ℝ (Fin 3)) - fivePlace Q (15 / 2) 0 0‖
            - (movReading Q ((N 0 : ℝ) * (2 * Real.pi / (16 / (Q : ℝ)))) 6 - 3072 * Q)| ≤ 64 * Q
        ∧ |‖(0 : EuclideanSpace ℝ (Fin 3)) - fivePlace Q (-45 / 4) 15 0‖
            - (movReading Q ((N 1 : ℝ) * (2 * Real.pi / (16 / (Q : ℝ)))) (-9) - 3072 * Q)| ≤ 64 * Q
        ∧ |‖(0 : EuclideanSpace ℝ (Fin 3)) - fivePlace Q (-45 / 4) 0 15‖
            - (movReading Q ((N 2 : ℝ) * (2 * Real.pi / (16 / (Q : ℝ)))) (-9) - 3072 * Q)| ≤ 64 * Q
        ∧ |‖(0 : EuclideanSpace ℝ (Fin 3)) - fivePlace Q (5 / 4) 10 5‖
            - (movReading Q ((N 3 : ℝ) * (2 * Real.pi / (16 / (Q : ℝ)))) 1 - 3072 * Q)| ≤ 64 * Q
        ∧ |‖(0 : EuclideanSpace ℝ (Fin 3)) - fivePlace Q 10 0 0‖
            - (movReading Q ((NE : ℝ) * (2 * Real.pi / (16 / (Q : ℝ)))) 8 - 3072 * Q)| ≤ 76 * Q)
      ∧ (∀ (T : ℝ) (y : EuclideanSpace ℝ (Fin 3)),
        |‖y - fivePlace Q (15 / 2) 0 0‖
          - (movReading Q ((N 0 : ℝ) * (2 * Real.pi / (16 / (Q : ℝ)))) 6 - T)| ≤ 64 * Q →
        |‖y - fivePlace Q (-45 / 4) 15 0‖
          - (movReading Q ((N 1 : ℝ) * (2 * Real.pi / (16 / (Q : ℝ)))) (-9) - T)| ≤ 64 * Q →
        |‖y - fivePlace Q (-45 / 4) 0 15‖
          - (movReading Q ((N 2 : ℝ) * (2 * Real.pi / (16 / (Q : ℝ)))) (-9) - T)| ≤ 64 * Q →
        |‖y - fivePlace Q (5 / 4) 10 5‖
          - (movReading Q ((N 3 : ℝ) * (2 * Real.pi / (16 / (Q : ℝ)))) 1 - T)| ≤ 64 * Q →
        |‖y - fivePlace Q 10 0 0‖
          - (movReading Q ((NE : ℝ) * (2 * Real.pi / (16 / (Q : ℝ)))) 8 - T)| ≤ 76 * Q →
        ‖y‖ ≤ 715 * Q ∧ |T - 3072 * Q| ≤ 362 * Q)
      ∧ ¬ (|‖(0 : EuclideanSpace ℝ (Fin 3)) - fivePlace Q (15 / 2) 0 0‖
            - (movReading Q ((N 0 : ℝ) * (2 * Real.pi / (16 / (Q : ℝ)))) 6 - 3840 * Q)| ≤ 64 * Q
        ∧ |‖(0 : EuclideanSpace ℝ (Fin 3)) - fivePlace Q (-45 / 4) 15 0‖
            - (movReading Q ((N 1 : ℝ) * (2 * Real.pi / (16 / (Q : ℝ)))) (-9) - 3840 * Q)| ≤ 64 * Q
        ∧ |‖(0 : EuclideanSpace ℝ (Fin 3)) - fivePlace Q (-45 / 4) 0 15‖
            - (movReading Q ((N 2 : ℝ) * (2 * Real.pi / (16 / (Q : ℝ)))) (-9) - 3840 * Q)| ≤ 64 * Q
        ∧ |‖(0 : EuclideanSpace ℝ (Fin 3)) - fivePlace Q (5 / 4) 10 5‖
            - (movReading Q ((N 3 : ℝ) * (2 * Real.pi / (16 / (Q : ℝ)))) 1 - 3840 * Q)| ≤ 64 * Q
        ∧ |‖(0 : EuclideanSpace ℝ (Fin 3)) - fivePlace Q 10 0 0‖
            - (movReading Q ((NE : ℝ) * (2 * Real.pi / (16 / (Q : ℝ)))) 8 - 3840 * Q)| ≤ 76 * Q)
      := by
  have hQr : (10 ^ 40 : ℝ) ≤ Q := by exact_mod_cast hQ
  have hQ0 : (0 : ℝ) < Q := by linarith [show (0 : ℝ) < 10 ^ 40 by positivity]
  choose N hN hX using fun j =>
    torus_reception_clock_later (a := a) (b := b) hL hQ j e₁ e₂ (ht1 j) (ht2 j)
  obtain ⟨NE, hNE, hXE⟩ := torus_moving_clock_later (a := a) (b := b) hL hQ e₁ e₂ htE1 htE2
  have h0 := abs_le.1 (hX 0)
  have h1 := abs_le.1 (hX 1)
  have h2 := abs_le.1 (hX 2)
  have h3 := abs_le.1 (hX 3)
  have hE := abs_le.1 hXE
  have hσA : |movReading Q ((N 0 : ℝ) * (2 * Real.pi / (16 / (Q : ℝ)))) 6 - 3072 * Q
      - 1024 * Q * (15 / 2)| ≤ 64 * Q := by
    rw [movReading, abs_le]
    constructor <;> linarith [h0.1, h0.2]
  have hσB : |movReading Q ((N 1 : ℝ) * (2 * Real.pi / (16 / (Q : ℝ)))) (-9) - 3072 * Q
      - 1024 * Q * (75 / 4)| ≤ 64 * Q := by
    rw [movReading, abs_le]
    constructor <;> linarith [h1.1, h1.2]
  have hσC : |movReading Q ((N 2 : ℝ) * (2 * Real.pi / (16 / (Q : ℝ)))) (-9) - 3072 * Q
      - 1024 * Q * (75 / 4)| ≤ 64 * Q := by
    rw [movReading, abs_le]
    constructor <;> linarith [h2.1, h2.2]
  have hσD : |movReading Q ((N 3 : ℝ) * (2 * Real.pi / (16 / (Q : ℝ)))) 1 - 3072 * Q
      - 1024 * Q * (45 / 4)| ≤ 64 * Q := by
    rw [movReading, abs_le]
    constructor <;> linarith [h3.1, h3.2]
  have hσE : |movReading Q ((NE : ℝ) * (2 * Real.pi / (16 / (Q : ℝ)))) 8 - 3072 * Q
      - 1024 * Q * 10| ≤ 76 * Q := by
    rw [movReading, abs_le]
    constructor <;> linarith [hE.1, hE.2]
  obtain ⟨hfit, hchart⟩ := five_receptions_chart_later hQ0 hσA hσB hσC hσD hσE
  refine ⟨N, NE, fun j => ?_, ?_, hfit, hchart, ?_⟩
  rotate_left 2
  · rintro ⟨gA, gB, gC, gD, gE⟩
    have h := abs_le.1 (hchart (3840 * Q) 0 gA gB gC gD gE).2
    linarith [h.2]
  · rw [gateOp_translate _ _ (show recSite L Q j = recSiteLater L Q j + laterStart L Q j by
      simp [laterStart])]
    exact hN j
  · rw [gateOp_translate _ _ (show movSite L Q = movSiteLater L Q + movLaterStart L Q by
      simp [movLaterStart])]
    exact hNE

set_option maxHeartbeats 1600000 in
/-- ★★★ **Two events, one boost.** The boost by `3/5` along the first axis carries the first
event (the origin) to the origin and the second (the resting time `1024 Q · 15/4`, the place
`1024 Q · (9/4, 0, 0)`) to `(3072 Q, 0)`, where the Galilean change of frame gives
`(3840 Q, 0)`; and the five clocks of the moving group chart each
event from tick counts within bounds of its boost: `torus_moving_group_chart` for the first,
`torus_second_event_chart` for the second, with the same clocks, places and offsets; the
Galilean image of the second event does not fit its readings. -/
theorem torus_two_events_one_boost {Q : ℕ} (hL : L = 65536 * Q) (hQ : 10 ^ 40 ≤ Q)
    (e₁ : (Fin 3 → ZMod L) × (Fin 2 × Fin 2) ≃ Fin (a + 1))
    (e₂ : ((Fin 3 → ZMod L) × (Fin 2 × Fin 2)) × Fin 2 ≃ Fin (b + 1)) (t t' : Fin 4 → ℝ)
    (ht1 : ∀ j, 3840 * (Q : ℝ) - 3840 * Q / 32000 ≤ t j)
    (ht2 : ∀ j, t j ≤ 3840 * (Q : ℝ) + 3840 * Q / 32000) {tE : ℝ}
    (htE1 : 5120 * (Q : ℝ) - 5120 * Q / 20000 ≤ tE)
    (htE2 : tE ≤ 5120 * (Q : ℝ) + 5120 * Q / 20000)
    (ht1' : ∀ j, 4800 * (Q : ℝ) - 4800 * Q / 48000 ≤ t' j)
    (ht2' : ∀ j, t' j ≤ 4800 * (Q : ℝ) + 4800 * Q / 48000) {tE' : ℝ}
    (htE1' : 6080 * (Q : ℝ) - 6080 * Q / 24000 ≤ tE')
    (htE2' : tE' ≤ 6080 * (Q : ℝ) + 6080 * Q / 24000) :
    boostD fiveDir (3 / 5) 0 = 0
      ∧ boostD fiveDir (3 / 5) (1024 * (Q : ℝ) * (15 / 4), fivePlace (Q : ℝ) (9 / 4) 0 0)
        = (3072 * (Q : ℝ), 0)
      ∧ galileoD fiveDir (3 / 5) (1024 * (Q : ℝ) * (15 / 4), fivePlace (Q : ℝ) (9 / 4) 0 0)
        = (3840 * (Q : ℝ), 0)
      ∧ (∃ (N : Fin 4 → ℕ) (NE : ℕ),
      (∀ j, IsTickCount {x : EchoSigma (a * (b + 1) + b) | x.2 ∈ readyArc 2}
        {x : EchoSigma (a * (b + 1) + b) | x.2 ∈ displayArc}
        (fun s => coincFlow e₁ e₂
          (latticeDiracHam (L := L) (fun i : Fin 3 => pauli 0 ⊗ₖ pauli i)
            (pauli 2 ⊗ₖ (1 : Matrix (Fin 2) (Fin 2) ℂ)) 2 fastMu)
          (deviceHamD (L := L) (fun i : Fin 3 => pauli 0 ⊗ₖ pauli i)
            (pauli 2 ⊗ₖ (1 : Matrix (Fin 2) (Fin 2) ℂ)) 2 movMu (movMu + 16 / (Q : ℝ))) 0
          (gateOp (Prod.fst : (Fin 3 → ZMod L) × (Fin 2 × Fin 2) → Fin 3 → ZMod L)
            (shiftedDeviceSiteD (S := Fin 2 × Fin 2) (recSite L Q j))
            (fun k k' => ¬ torusNear L (fun _ => Real.pi / 20000) k k')
            (levelSwap ((Fin 3 → ZMod L) × (Fin 2 × Fin 2))))
          trainF_periodic (scaledTrainF_periodic (16 / (10 * (Q : ℝ)))) contDiff_trainF
          (contDiff_scaledTrainF (16 / (10 * (Q : ℝ)))) s
          ((idxArenaEquiv (prodIdx e₁ e₂)
            (prodRay (Projectivization.mk ℂ _ (fastPacket_ne_zero hQ hL j))
              (Projectivization.mk ℂ _ (movDevice_ne_zero hQ hL))), arrivalFibre),
            ((((1 / 12 : ℝ) : CircleFibre)), (0 : AddCircle (1 : ℝ))))) (t j) (N j))
      ∧ IsTickCount {x : EchoSigma (a * (b + 1) + b) | x.2 ∈ readyArc 2}
        {x : EchoSigma (a * (b + 1) + b) | x.2 ∈ displayArc}
        (fun s => coincFlow e₁ e₂
          (latticeDiracHam (L := L) (fun i : Fin 3 => pauli 0 ⊗ₖ pauli i)
            (pauli 2 ⊗ₖ (1 : Matrix (Fin 2) (Fin 2) ℂ)) 2 fastMu)
          (deviceHamD (L := L) (fun i : Fin 3 => pauli 0 ⊗ₖ pauli i)
            (pauli 2 ⊗ₖ (1 : Matrix (Fin 2) (Fin 2) ℂ)) 2 movMu (movMu + 16 / (Q : ℝ))) 0
          (gateOp (Prod.fst : (Fin 3 → ZMod L) × (Fin 2 × Fin 2) → Fin 3 → ZMod L)
            (shiftedDeviceSiteD (S := Fin 2 × Fin 2) (movSite L Q))
            (fun k k' => ¬ torusNear L (fun _ => Real.pi / 20000) k k')
            (levelSwap ((Fin 3 → ZMod L) × (Fin 2 × Fin 2))))
          trainF_periodic (scaledTrainF_periodic (16 / (10 * (Q : ℝ)))) contDiff_trainF
          (contDiff_scaledTrainF (16 / (10 * (Q : ℝ)))) s
          ((idxArenaEquiv (prodIdx e₁ e₂)
            (prodRay (Projectivization.mk ℂ _ (fastPacket_ne_zero hQ hL 0))
              (Projectivization.mk ℂ _ (movDevice_ne_zero hQ hL))), arrivalFibre),
            ((((1 / 12 : ℝ) : CircleFibre)), (0 : AddCircle (1 : ℝ))))) tE NE
      ∧ (|‖(0 : EuclideanSpace ℝ (Fin 3)) - fivePlace Q (15 / 2) 0 0‖
            - (movReading Q ((N 0 : ℝ) * (2 * Real.pi / (16 / (Q : ℝ)))) 6 - 0)| ≤ 52 * Q
        ∧ |‖(0 : EuclideanSpace ℝ (Fin 3)) - fivePlace Q (-45 / 4) 15 0‖
            - (movReading Q ((N 1 : ℝ) * (2 * Real.pi / (16 / (Q : ℝ)))) (-9) - 0)| ≤ 52 * Q
        ∧ |‖(0 : EuclideanSpace ℝ (Fin 3)) - fivePlace Q (-45 / 4) 0 15‖
            - (movReading Q ((N 2 : ℝ) * (2 * Real.pi / (16 / (Q : ℝ)))) (-9) - 0)| ≤ 52 * Q
        ∧ |‖(0 : EuclideanSpace ℝ (Fin 3)) - fivePlace Q (5 / 4) 10 5‖
            - (movReading Q ((N 3 : ℝ) * (2 * Real.pi / (16 / (Q : ℝ)))) 1 - 0)| ≤ 52 * Q
        ∧ |‖(0 : EuclideanSpace ℝ (Fin 3)) - fivePlace Q 10 0 0‖
            - (movReading Q ((NE : ℝ) * (2 * Real.pi / (16 / (Q : ℝ)))) 8 - 0)| ≤ 68 * Q)
      ∧ ∀ (T : ℝ) (y : EuclideanSpace ℝ (Fin 3)),
        |‖y - fivePlace Q (15 / 2) 0 0‖
          - (movReading Q ((N 0 : ℝ) * (2 * Real.pi / (16 / (Q : ℝ)))) 6 - T)| ≤ 52 * Q →
        |‖y - fivePlace Q (-45 / 4) 15 0‖
          - (movReading Q ((N 1 : ℝ) * (2 * Real.pi / (16 / (Q : ℝ)))) (-9) - T)| ≤ 52 * Q →
        |‖y - fivePlace Q (-45 / 4) 0 15‖
          - (movReading Q ((N 2 : ℝ) * (2 * Real.pi / (16 / (Q : ℝ)))) (-9) - T)| ≤ 52 * Q →
        |‖y - fivePlace Q (5 / 4) 10 5‖
          - (movReading Q ((N 3 : ℝ) * (2 * Real.pi / (16 / (Q : ℝ)))) 1 - T)| ≤ 52 * Q →
        |‖y - fivePlace Q 10 0 0‖
          - (movReading Q ((NE : ℝ) * (2 * Real.pi / (16 / (Q : ℝ)))) 8 - T)| ≤ 68 * Q →
        ‖y‖ ≤ 537 * Q ∧ |T| ≤ 264 * Q)
      ∧ (∃ (N : Fin 4 → ℕ) (NE : ℕ),
      (∀ j, IsTickCount {x : EchoSigma (a * (b + 1) + b) | x.2 ∈ readyArc 2}
        {x : EchoSigma (a * (b + 1) + b) | x.2 ∈ displayArc}
        (fun s => coincFlow e₁ e₂
          (latticeDiracHam (L := L) (fun i : Fin 3 => pauli 0 ⊗ₖ pauli i)
            (pauli 2 ⊗ₖ (1 : Matrix (Fin 2) (Fin 2) ℂ)) 2 fastMu)
          (deviceHamD (L := L) (fun i : Fin 3 => pauli 0 ⊗ₖ pauli i)
            (pauli 2 ⊗ₖ (1 : Matrix (Fin 2) (Fin 2) ℂ)) 2 movMu (movMu + 16 / (Q : ℝ))) 0
          (gateOp (fun p : (Fin 3 → ZMod L) × (Fin 2 × Fin 2) => p.1 + laterStart L Q j)
            (shiftedDeviceSiteD (S := Fin 2 × Fin 2) (recSite L Q j))
            (fun k k' => ¬ torusNear L (fun _ => Real.pi / 20000) k k')
            (levelSwap ((Fin 3 → ZMod L) × (Fin 2 × Fin 2))))
          trainF_periodic (scaledTrainF_periodic (16 / (10 * (Q : ℝ)))) contDiff_trainF
          (contDiff_scaledTrainF (16 / (10 * (Q : ℝ)))) s
          ((idxArenaEquiv (prodIdx e₁ e₂)
            (prodRay (Projectivization.mk ℂ _ (fastPacket_ne_zero hQ hL j))
              (Projectivization.mk ℂ _ (movDevice_ne_zero hQ hL))), arrivalFibre),
            ((((1 / 12 : ℝ) : CircleFibre)), (0 : AddCircle (1 : ℝ))))) (t' j) (N j))
      ∧ IsTickCount {x : EchoSigma (a * (b + 1) + b) | x.2 ∈ readyArc 2}
        {x : EchoSigma (a * (b + 1) + b) | x.2 ∈ displayArc}
        (fun s => coincFlow e₁ e₂
          (latticeDiracHam (L := L) (fun i : Fin 3 => pauli 0 ⊗ₖ pauli i)
            (pauli 2 ⊗ₖ (1 : Matrix (Fin 2) (Fin 2) ℂ)) 2 fastMu)
          (deviceHamD (L := L) (fun i : Fin 3 => pauli 0 ⊗ₖ pauli i)
            (pauli 2 ⊗ₖ (1 : Matrix (Fin 2) (Fin 2) ℂ)) 2 movMu (movMu + 16 / (Q : ℝ))) 0
          (gateOp (fun p : (Fin 3 → ZMod L) × (Fin 2 × Fin 2) => p.1 + movLaterStart L Q)
            (shiftedDeviceSiteD (S := Fin 2 × Fin 2) (movSite L Q))
            (fun k k' => ¬ torusNear L (fun _ => Real.pi / 20000) k k')
            (levelSwap ((Fin 3 → ZMod L) × (Fin 2 × Fin 2))))
          trainF_periodic (scaledTrainF_periodic (16 / (10 * (Q : ℝ)))) contDiff_trainF
          (contDiff_scaledTrainF (16 / (10 * (Q : ℝ)))) s
          ((idxArenaEquiv (prodIdx e₁ e₂)
            (prodRay (Projectivization.mk ℂ _ (fastPacket_ne_zero hQ hL 0))
              (Projectivization.mk ℂ _ (movDevice_ne_zero hQ hL))), arrivalFibre),
            ((((1 / 12 : ℝ) : CircleFibre)), (0 : AddCircle (1 : ℝ))))) tE' NE
      ∧ (|‖(0 : EuclideanSpace ℝ (Fin 3)) - fivePlace Q (15 / 2) 0 0‖
            - (movReading Q ((N 0 : ℝ) * (2 * Real.pi / (16 / (Q : ℝ)))) 6 - 3072 * Q)| ≤ 64 * Q
        ∧ |‖(0 : EuclideanSpace ℝ (Fin 3)) - fivePlace Q (-45 / 4) 15 0‖
            - (movReading Q ((N 1 : ℝ) * (2 * Real.pi / (16 / (Q : ℝ)))) (-9) - 3072 * Q)| ≤ 64 * Q
        ∧ |‖(0 : EuclideanSpace ℝ (Fin 3)) - fivePlace Q (-45 / 4) 0 15‖
            - (movReading Q ((N 2 : ℝ) * (2 * Real.pi / (16 / (Q : ℝ)))) (-9) - 3072 * Q)| ≤ 64 * Q
        ∧ |‖(0 : EuclideanSpace ℝ (Fin 3)) - fivePlace Q (5 / 4) 10 5‖
            - (movReading Q ((N 3 : ℝ) * (2 * Real.pi / (16 / (Q : ℝ)))) 1 - 3072 * Q)| ≤ 64 * Q
        ∧ |‖(0 : EuclideanSpace ℝ (Fin 3)) - fivePlace Q 10 0 0‖
            - (movReading Q ((NE : ℝ) * (2 * Real.pi / (16 / (Q : ℝ)))) 8 - 3072 * Q)| ≤ 76 * Q)
      ∧ (∀ (T : ℝ) (y : EuclideanSpace ℝ (Fin 3)),
        |‖y - fivePlace Q (15 / 2) 0 0‖
          - (movReading Q ((N 0 : ℝ) * (2 * Real.pi / (16 / (Q : ℝ)))) 6 - T)| ≤ 64 * Q →
        |‖y - fivePlace Q (-45 / 4) 15 0‖
          - (movReading Q ((N 1 : ℝ) * (2 * Real.pi / (16 / (Q : ℝ)))) (-9) - T)| ≤ 64 * Q →
        |‖y - fivePlace Q (-45 / 4) 0 15‖
          - (movReading Q ((N 2 : ℝ) * (2 * Real.pi / (16 / (Q : ℝ)))) (-9) - T)| ≤ 64 * Q →
        |‖y - fivePlace Q (5 / 4) 10 5‖
          - (movReading Q ((N 3 : ℝ) * (2 * Real.pi / (16 / (Q : ℝ)))) 1 - T)| ≤ 64 * Q →
        |‖y - fivePlace Q 10 0 0‖
          - (movReading Q ((NE : ℝ) * (2 * Real.pi / (16 / (Q : ℝ)))) 8 - T)| ≤ 76 * Q →
        ‖y‖ ≤ 715 * Q ∧ |T - 3072 * Q| ≤ 362 * Q)
      ∧ ¬ (|‖(0 : EuclideanSpace ℝ (Fin 3)) - fivePlace Q (15 / 2) 0 0‖
            - (movReading Q ((N 0 : ℝ) * (2 * Real.pi / (16 / (Q : ℝ)))) 6 - 3840 * Q)| ≤ 64 * Q
        ∧ |‖(0 : EuclideanSpace ℝ (Fin 3)) - fivePlace Q (-45 / 4) 15 0‖
            - (movReading Q ((N 1 : ℝ) * (2 * Real.pi / (16 / (Q : ℝ)))) (-9) - 3840 * Q)| ≤ 64 * Q
        ∧ |‖(0 : EuclideanSpace ℝ (Fin 3)) - fivePlace Q (-45 / 4) 0 15‖
            - (movReading Q ((N 2 : ℝ) * (2 * Real.pi / (16 / (Q : ℝ)))) (-9) - 3840 * Q)| ≤ 64 * Q
        ∧ |‖(0 : EuclideanSpace ℝ (Fin 3)) - fivePlace Q (5 / 4) 10 5‖
            - (movReading Q ((N 3 : ℝ) * (2 * Real.pi / (16 / (Q : ℝ)))) 1 - 3840 * Q)| ≤ 64 * Q
        ∧ |‖(0 : EuclideanSpace ℝ (Fin 3)) - fivePlace Q 10 0 0‖
            - (movReading Q ((NE : ℝ) * (2 * Real.pi / (16 / (Q : ℝ)))) 8 - 3840 * Q)| ≤ 76 * Q)) :=
  ⟨boostD_fiveDir_zero, boostD_second_event (Q : ℝ), galileoD_second_event (Q : ℝ),
    torus_moving_group_chart hL hQ e₁ e₂ t ht1 ht2 htE1 htE2,
    torus_second_event_chart hL hQ e₁ e₂ t' ht1' ht2' htE1' htE2'⟩

end Runs

end CSD.RecordLayer

end
