/-
Copyright (c) 2026 Zayn Blore. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zayn Blore
-/
module

public import CsdLean4.RecordLayer.ReceptionChartFive

/-!
# The resting group's reception chart of an event, with numbers

**Category:** 7-SigmaLayer (the record layer). BACKLOG #444, twenty-eighth brick: the chart
of `RecordLayer/ReceptionChart.lean` (UD-323) for five clocks at rest, obligations UO-29 and
UO-30. Kinematics, no arena.

Five clocks rest in the lattice's frame, four along the messengers' directions `(1, 0, 0)`,
`(0, 1, 0)`, `(0, 0, 1)`, `(2, 2, 1)/3` at one distance from the event and the fifth along the
first at a shorter one: `24576 Q` and `20480 Q` from the first event (the clocks of UD-321
and UD-331), `20736 Q` and `16640 Q` from the second (the place `1024 Q · (9/4, 0, 0)`). Their
readings are their counts times the rest tick, as lengths; the time of the event is not
supplied.

* `fivePlace_add`, `fivePlace_first_order_far`, ★★ `rest_four_first_order` — **the four
  first-order reception equations of the resting group solved outright**:
  `|T − T₀| ≤ 8 e + 5 r/2`, `|z₀|, |z₁| ≤ 6 e + 3 r/2`, `|z₂| ≤ 8 e + 2 r`;
* `rest_receptions_core_first`, `rest_receptions_core_second` — the squared equations, a first
  bound (`1105 Q`/`856 Q` and `1114 Q`/`769 Q`);
* ★★ `rest_receptions_fit_first`, ★★ `rest_receptions_fit_second` — three first-order passes;
* ★★★ `rest_receptions_chart` — **readings within `24 Q` of the distances from the origin: the
  origin at the time `0` fits them, and every `(T, y)` that fits them has `‖y‖ ≤ 286 Q`,
  `|T| ≤ 197 Q`**;
* ★★★ `rest_receptions_chart_later` — **the same about the second event: within `289 Q` of its
  place and `200 Q` of its time `3840 Q`**;
* `boostD_fiveDir_coords`, ★★ `boostD_fiveDir_chart_near` — **two charts near an event and
  near its boost are related by the boost**: the boost of a point within `R`, `τ` of the event
  is within `5τ/4 + 3R/4 + τ'` in time and `R + R/4 + 3τ/4 + R'` in place of any point within
  `R'`, `τ'` of the boosted event.

## Exact scope

* **Kinematics with errors, no flow.** The readings are real numbers with hypotheses; that
  tick counts meet them is `RecordLayer/UnifiedTorusRestCharts.lean`.
* **The places of the clocks are supplied**, and that the clocks were started together at the
  resting time `0`. The time of the event is read, not supplied.
* **The bound is about `1%` of the distances**, from reading errors of `24 Q`; the passes are
  not iterated to their limit.
* **No estimator**: the statement is about every point that fits.

References: `specs/BACKLOG.md` #444; `specs/unified-record-spacetime-plan.md` (UO-29, UO-30,
UD-321, UD-331, UD-338, UD-339); `RecordLayer/ReceptionChartFive.lean`
(`norm_sub_sub_first_order_mem`, `fivePlace`, `norm_le_of_abs_three`);
`RecordLayer/ReceptionChart.lean` (`abs_sq_sub_sq_le_left`); `specs/future-work.md`.
-/

@[expose] public section

open RealInnerProductSpace

noncomputable section

namespace CSD.RecordLayer

theorem fivePlace_add (Q a b c a' b' c' : ℝ) :
    fivePlace Q a b c + fivePlace Q a' b' c' = fivePlace Q (a + a') (b + b') (c + c') := by
  ext k
  fin_cases k <;> (simp [fivePlace]; ring)

/-- `fivePlace_first_order` for a place at least `M` away, `R < M`. -/
theorem fivePlace_first_order_far {Q a b c D M R r : ℝ} {y : EuclideanSpace ℝ (Fin 3)}
    (hQ : 0 < Q) (hD : 0 < D) (hn : a ^ 2 + b ^ 2 + c ^ 2 = D ^ 2) (hM : M ≤ 1024 * Q * D)
    (hyR : ‖y‖ ≤ R) (hR : R < M) (hr : R ^ 2 ≤ 2 * r * (M - R)) :
    0 ≤ ‖y - fivePlace Q a b c‖ - (1024 * Q * D - (a * y 0 + b * y 1 + c * y 2) / D)
      ∧ ‖y - fivePlace Q a b c‖ - (1024 * Q * D - (a * y 0 + b * y 1 + c * y 2) / D) ≤ r := by
  have hp : ‖fivePlace Q a b c‖ = 1024 * Q * D := norm_fivePlace hQ.le hD.le hn
  have hr0 : 0 ≤ r := by
    by_contra h
    replace h := lt_of_not_ge h
    nlinarith [sq_nonneg R, mul_pos (by linarith : (0 : ℝ) < -r) (by linarith : 0 < M - R)]
  have hr' : R ^ 2 ≤ 2 * r * (‖fivePlace Q a b c‖ - R) := by
    rw [hp]
    nlinarith [mul_le_mul_of_nonneg_left hM (by linarith : (0 : ℝ) ≤ 2 * r)]
  have h := norm_sub_sub_first_order_mem hyR (by rw [hp]; linarith) hr'
  have hi : ⟪fivePlace Q a b c, y⟫ / ‖fivePlace Q a b c‖ = (a * y 0 + b * y 1 + c * y 2) / D := by
    rw [inner_fivePlace, hp]
    field_simp
  rwa [hi, hp] at h

set_option maxHeartbeats 1600000 in
/-- ★★ **The resting group's four receptions to first order.** Four places at the distance
`1024 Q · D` from the event's place, along the axes and along `(2, 2, 1)/3`. If `‖z‖ ≤ R < M`,
`M ≤ 1024 Q · D`, `R² ≤ 2 r (M − R)`, each reading is within `e` of `T₀` plus the distance and
`(T, z)` fits the four within `e`, then `|T − T₀| ≤ 8 e + 5 r/2`, `|z₀|, |z₁| ≤ 6 e + 3 r/2`
and `|z₂| ≤ 8 e + 2 r`. -/
theorem rest_four_first_order {Q D T T₀ e M R r σA σB σC σD a b c : ℝ}
    {z : EuclideanSpace ℝ (Fin 3)} (hQ : 0 < Q) (hD : 0 < D) (hM : M ≤ 1024 * Q * D)
    (hyR : ‖z‖ ≤ R) (hR : R < M) (hr : R ^ 2 ≤ 2 * r * (M - R))
    (ha : a = 2 * D / 3) (hb : b = 2 * D / 3) (hc : c = D / 3)
    (hσA : |σA - T₀ - 1024 * Q * D| ≤ e) (hσB : |σB - T₀ - 1024 * Q * D| ≤ e)
    (hσC : |σC - T₀ - 1024 * Q * D| ≤ e) (hσD : |σD - T₀ - 1024 * Q * D| ≤ e)
    (hA : |‖z - fivePlace Q D 0 0‖ - (σA - T)| ≤ e)
    (hB : |‖z - fivePlace Q 0 D 0‖ - (σB - T)| ≤ e)
    (hC : |‖z - fivePlace Q 0 0 D‖ - (σC - T)| ≤ e)
    (hD' : |‖z - fivePlace Q a b c‖ - (σD - T)| ≤ e) :
    |T - T₀| ≤ 8 * e + 5 / 2 * r ∧ |z 0| ≤ 6 * e + 3 / 2 * r
      ∧ |z 1| ≤ 6 * e + 3 / 2 * r ∧ |z 2| ≤ 8 * e + 2 * r := by
  subst ha hb hc
  obtain ⟨lA, uA⟩ := fivePlace_first_order_far (a := D) (b := 0) (c := 0) (D := D) hQ hD
    (by ring) hM hyR hR hr
  obtain ⟨lB, uB⟩ := fivePlace_first_order_far (a := 0) (b := D) (c := 0) (D := D) hQ hD
    (by ring) hM hyR hR hr
  obtain ⟨lC, uC⟩ := fivePlace_first_order_far (a := 0) (b := 0) (c := D) (D := D) hQ hD
    (by ring) hM hyR hR hr
  obtain ⟨lD, uD⟩ := fivePlace_first_order_far (a := 2 * D / 3) (b := 2 * D / 3) (c := D / 3)
    (D := D) hQ hD (by ring) hM hyR hR hr
  have eA : (D * z 0 + 0 * z 1 + 0 * z 2) / D = z 0 := by
    field_simp
    ring
  have eB : (0 * z 0 + D * z 1 + 0 * z 2) / D = z 1 := by
    field_simp
    ring
  have eC : (0 * z 0 + 0 * z 1 + D * z 2) / D = z 2 := by
    field_simp
    ring
  have eD : (2 * D / 3 * z 0 + 2 * D / 3 * z 1 + D / 3 * z 2) / D
      = (2 * z 0 + 2 * z 1 + z 2) / 3 := by
    field_simp
  rw [eA] at lA uA
  rw [eB] at lB uB
  rw [eC] at lC uC
  rw [eD] at lD uD
  have sA := abs_le.1 hσA
  have sB := abs_le.1 hσB
  have sC := abs_le.1 hσC
  have sD := abs_le.1 hσD
  have fA := abs_le.1 hA
  have fB := abs_le.1 hB
  have fC := abs_le.1 hC
  have fD := abs_le.1 hD'
  refine ⟨abs_le.2 ⟨?_, ?_⟩, abs_le.2 ⟨?_, ?_⟩, abs_le.2 ⟨?_, ?_⟩, abs_le.2 ⟨?_, ?_⟩⟩ <;>
    linarith

set_option maxHeartbeats 1600000 in
/-- The five receptions of the resting group, squared and differenced: with the places
`24576 Q` (four) and `20480 Q` from the event, readings within `24 Q` of their distances, and a fit within `24 Q`, the
place is within `1105 Q` and the time within `856 Q`. -/
theorem rest_receptions_core_first {Q τ z₀ z₁ z₂ Y aA aB aC aD aF σA σB σC σD σF : ℝ}
    (hQ : 0 < Q) (hYs : Y ≤ |z₀| + |z₁| + |z₂|)
    (hA0 : 0 ≤ aA) (hB0 : 0 ≤ aB) (hC0 : 0 ≤ aC) (hD0 : 0 ≤ aD) (hF0 : 0 ≤ aF)
    (hA2 : aA ^ 2 = (z₀ - 1024 * Q * 24) ^ 2 + z₁ ^ 2 + z₂ ^ 2)
    (hB2 : aB ^ 2 = z₀ ^ 2 + (z₁ - 1024 * Q * 24) ^ 2 + z₂ ^ 2)
    (hC2 : aC ^ 2 = z₀ ^ 2 + z₁ ^ 2 + (z₂ - 1024 * Q * 24) ^ 2)
    (hD2 : aD ^ 2 = (z₀ - 1024 * Q * 16) ^ 2 + (z₁ - 1024 * Q * 16) ^ 2
      + (z₂ - 1024 * Q * 8) ^ 2)
    (hF2 : aF ^ 2 = (z₀ - 1024 * Q * 20) ^ 2 + z₁ ^ 2 + z₂ ^ 2)
    (hAt : aA ≤ Y + 1024 * Q * 24) (hBt : aB ≤ Y + 1024 * Q * 24)
    (hCt : aC ≤ Y + 1024 * Q * 24) (hDt : aD ≤ Y + 1024 * Q * 24)
    (hFt : aF ≤ Y + 1024 * Q * 20)
    (hσA : |σA - 1024 * Q * 24| ≤ 24 * Q) (hσB : |σB - 1024 * Q * 24| ≤ 24 * Q)
    (hσC : |σC - 1024 * Q * 24| ≤ 24 * Q) (hσD : |σD - 1024 * Q * 24| ≤ 24 * Q)
    (hσF : |σF - 1024 * Q * 20| ≤ 24 * Q)
    (hfA : |aA - (σA - τ)| ≤ 24 * Q) (hfB : |aB - (σB - τ)| ≤ 24 * Q)
    (hfC : |aC - (σC - τ)| ≤ 24 * Q) (hfD : |aD - (σD - τ)| ≤ 24 * Q)
    (hfF : |aF - (σF - τ)| ≤ 24 * Q) :
    Y ≤ 1105 * Q ∧ |τ| ≤ 856 * Q := by
  have fit : ∀ {a σ s e : ℝ}, |σ - s| ≤ e → |a - (σ - τ)| ≤ e → |a - (s - τ)| ≤ 2 * e :=
    fun {a σ s e} h1 h2 => by
      have h3 := abs_sub_le a (σ - τ) (s - τ)
      have e1 : σ - τ - (s - τ) = σ - s := by ring
      rw [e1] at h3
      linarith
  have sA := abs_le.1 (abs_sq_sub_sq_le_left hA0 (fit hσA hfA))
  have sB := abs_le.1 (abs_sq_sub_sq_le_left hB0 (fit hσB hfB))
  have sC := abs_le.1 (abs_sq_sub_sq_le_left hC0 (fit hσC hfC))
  have sD := abs_le.1 (abs_sq_sub_sq_le_left hD0 (fit hσD hfD))
  have sF := abs_le.1 (abs_sq_sub_sq_le_left hF0 (fit hσF hfF))
  rw [hA2] at sA
  rw [hB2] at sB
  rw [hC2] at sC
  rw [hD2] at sD
  rw [hF2] at sF
  have bA : 2 * (24 * Q) * (2 * aA + 2 * (24 * Q))
      ≤ Q * (48 * (2 * Y + 49152 * Q + 48 * Q)) := by
    linarith [mul_le_mul_of_nonneg_left hAt hQ.le]
  have bB : 2 * (24 * Q) * (2 * aB + 2 * (24 * Q))
      ≤ Q * (48 * (2 * Y + 49152 * Q + 48 * Q)) := by
    linarith [mul_le_mul_of_nonneg_left hBt hQ.le]
  have bC : 2 * (24 * Q) * (2 * aC + 2 * (24 * Q))
      ≤ Q * (48 * (2 * Y + 49152 * Q + 48 * Q)) := by
    linarith [mul_le_mul_of_nonneg_left hCt hQ.le]
  have bD : 2 * (24 * Q) * (2 * aD + 2 * (24 * Q))
      ≤ Q * (48 * (2 * Y + 49152 * Q + 48 * Q)) := by
    linarith [mul_le_mul_of_nonneg_left hDt hQ.le]
  have bF : 2 * (24 * Q) * (2 * aF + 2 * (24 * Q))
      ≤ Q * (48 * (2 * Y + 40960 * Q + 48 * Q)) := by
    linarith [mul_le_mul_of_nonneg_left hFt hQ.le]
  have dB : |24 * z₀ - 24 * z₁| * 2048 ≤ 192 * Y + 4723200 * Q := by
    refine le_of_mul_le_mul_left ?_ hQ
    have e : Q * (|24 * z₀ - 24 * z₁| * 2048)
        = |2 * (1024 * Q) * (24 * z₀ - 24 * z₁)| := by
      rw [abs_mul, abs_of_pos (by positivity : (0 : ℝ) < 2 * (1024 * Q))]
      ring
    rw [e, abs_le]
    constructor <;> linarith [sA.1, sA.2, sB.1, sB.2, bA, bB]
  have dC : |24 * z₀ - 24 * z₂| * 2048 ≤ 192 * Y + 4723200 * Q := by
    refine le_of_mul_le_mul_left ?_ hQ
    have e : Q * (|24 * z₀ - 24 * z₂| * 2048)
        = |2 * (1024 * Q) * (24 * z₀ - 24 * z₂)| := by
      rw [abs_mul, abs_of_pos (by positivity : (0 : ℝ) < 2 * (1024 * Q))]
      ring
    rw [e, abs_le]
    constructor <;> linarith [sA.1, sA.2, sC.1, sC.2, bA, bC]
  have dD : |8 * z₀ - 2 * 8 * z₁ - 8 * z₂| * 2048 ≤ 192 * Y + 4723200 * Q := by
    refine le_of_mul_le_mul_left ?_ hQ
    have e : Q * (|8 * z₀ - 2 * 8 * z₁ - 8 * z₂| * 2048)
        = |2 * (1024 * Q) * (8 * z₀ - 2 * 8 * z₁ - 8 * z₂)| := by
      rw [abs_mul, abs_of_pos (by positivity : (0 : ℝ) < 2 * (1024 * Q))]
      ring
    rw [e, abs_le]
    constructor <;> linarith [sA.1, sA.2, sD.1, sD.2, bA, bD]
  have dF : |4 * z₀ - 4 * τ| * 2048 ≤ 192 * Y + 4329984 * Q := by
    refine le_of_mul_le_mul_left ?_ hQ
    have e : Q * (|4 * z₀ - 4 * τ| * 2048)
        = |2 * (1024 * Q) * (4 * z₀ - 4 * τ)| := by
      rw [abs_mul, abs_of_pos (by positivity : (0 : ℝ) < 2 * (1024 * Q))]
      ring
    rw [e, abs_le]
    constructor <;> linarith [sA.1, sA.2, sF.1, sF.2, bA, bF]
  have dB' := abs_le.1 (le_div_iff₀ (by norm_num : (0 : ℝ) < 2048) |>.2 dB)
  have dC' := abs_le.1 (le_div_iff₀ (by norm_num : (0 : ℝ) < 2048) |>.2 dC)
  have dD' := abs_le.1 (le_div_iff₀ (by norm_num : (0 : ℝ) < 2048) |>.2 dD)
  have dF' := abs_le.1 (le_div_iff₀ (by norm_num : (0 : ℝ) < 2048) |>.2 dF)
  have h0 : |z₀| ≤ (3 / 256) * Y + (9225 / 32) * Q := by
    rw [abs_le]
    constructor <;> linarith [dB'.1, dB'.2, dC'.1, dC'.2, dD'.1, dD'.2]
  have h1 : |z₁| ≤ (1 / 64) * Y + (3075 / 8) * Q := by
    rw [abs_le]
    constructor <;> linarith [dB'.1, dB'.2, dC'.1, dC'.2, dD'.1, dD'.2]
  have h2 : |z₂| ≤ (1 / 64) * Y + (3075 / 8) * Q := by
    rw [abs_le]
    constructor <;> linarith [dB'.1, dB'.2, dC'.1, dC'.2, dD'.1, dD'.2]
  have hYb : Y ≤ 1105 * Q := by linarith
  refine ⟨hYb, ?_⟩
  rw [abs_le]
  have h0' := abs_le.1 h0
  constructor <;> linarith [dF'.1, dF'.2, h0'.1, h0'.2]

set_option maxHeartbeats 1600000 in
/-- The five receptions of the resting group, squared and differenced: with the places
`20736 Q` (four) and `16640 Q` from the event, readings within `24 Q` of their distances, and a fit within `24 Q`, the
place is within `1114 Q` and the time within `769 Q`. -/
theorem rest_receptions_core_second {Q τ z₀ z₁ z₂ Y aA aB aC aD aF σA σB σC σD σF : ℝ}
    (hQ : 0 < Q) (hYs : Y ≤ |z₀| + |z₁| + |z₂|)
    (hA0 : 0 ≤ aA) (hB0 : 0 ≤ aB) (hC0 : 0 ≤ aC) (hD0 : 0 ≤ aD) (hF0 : 0 ≤ aF)
    (hA2 : aA ^ 2 = (z₀ - 1024 * Q * (81 / 4)) ^ 2 + z₁ ^ 2 + z₂ ^ 2)
    (hB2 : aB ^ 2 = z₀ ^ 2 + (z₁ - 1024 * Q * (81 / 4)) ^ 2 + z₂ ^ 2)
    (hC2 : aC ^ 2 = z₀ ^ 2 + z₁ ^ 2 + (z₂ - 1024 * Q * (81 / 4)) ^ 2)
    (hD2 : aD ^ 2 = (z₀ - 1024 * Q * (27 / 2)) ^ 2 + (z₁ - 1024 * Q * (27 / 2)) ^ 2
      + (z₂ - 1024 * Q * (27 / 4)) ^ 2)
    (hF2 : aF ^ 2 = (z₀ - 1024 * Q * (65 / 4)) ^ 2 + z₁ ^ 2 + z₂ ^ 2)
    (hAt : aA ≤ Y + 1024 * Q * (81 / 4)) (hBt : aB ≤ Y + 1024 * Q * (81 / 4))
    (hCt : aC ≤ Y + 1024 * Q * (81 / 4)) (hDt : aD ≤ Y + 1024 * Q * (81 / 4))
    (hFt : aF ≤ Y + 1024 * Q * (65 / 4))
    (hσA : |σA - 1024 * Q * (81 / 4)| ≤ 24 * Q) (hσB : |σB - 1024 * Q * (81 / 4)| ≤ 24 * Q)
    (hσC : |σC - 1024 * Q * (81 / 4)| ≤ 24 * Q) (hσD : |σD - 1024 * Q * (81 / 4)| ≤ 24 * Q)
    (hσF : |σF - 1024 * Q * (65 / 4)| ≤ 24 * Q)
    (hfA : |aA - (σA - τ)| ≤ 24 * Q) (hfB : |aB - (σB - τ)| ≤ 24 * Q)
    (hfC : |aC - (σC - τ)| ≤ 24 * Q) (hfD : |aD - (σD - τ)| ≤ 24 * Q)
    (hfF : |aF - (σF - τ)| ≤ 24 * Q) :
    Y ≤ 1114 * Q ∧ |τ| ≤ 769 * Q := by
  have fit : ∀ {a σ s e : ℝ}, |σ - s| ≤ e → |a - (σ - τ)| ≤ e → |a - (s - τ)| ≤ 2 * e :=
    fun {a σ s e} h1 h2 => by
      have h3 := abs_sub_le a (σ - τ) (s - τ)
      have e1 : σ - τ - (s - τ) = σ - s := by ring
      rw [e1] at h3
      linarith
  have sA := abs_le.1 (abs_sq_sub_sq_le_left hA0 (fit hσA hfA))
  have sB := abs_le.1 (abs_sq_sub_sq_le_left hB0 (fit hσB hfB))
  have sC := abs_le.1 (abs_sq_sub_sq_le_left hC0 (fit hσC hfC))
  have sD := abs_le.1 (abs_sq_sub_sq_le_left hD0 (fit hσD hfD))
  have sF := abs_le.1 (abs_sq_sub_sq_le_left hF0 (fit hσF hfF))
  rw [hA2] at sA
  rw [hB2] at sB
  rw [hC2] at sC
  rw [hD2] at sD
  rw [hF2] at sF
  have bA : 2 * (24 * Q) * (2 * aA + 2 * (24 * Q))
      ≤ Q * (48 * (2 * Y + 41472 * Q + 48 * Q)) := by
    linarith [mul_le_mul_of_nonneg_left hAt hQ.le]
  have bB : 2 * (24 * Q) * (2 * aB + 2 * (24 * Q))
      ≤ Q * (48 * (2 * Y + 41472 * Q + 48 * Q)) := by
    linarith [mul_le_mul_of_nonneg_left hBt hQ.le]
  have bC : 2 * (24 * Q) * (2 * aC + 2 * (24 * Q))
      ≤ Q * (48 * (2 * Y + 41472 * Q + 48 * Q)) := by
    linarith [mul_le_mul_of_nonneg_left hCt hQ.le]
  have bD : 2 * (24 * Q) * (2 * aD + 2 * (24 * Q))
      ≤ Q * (48 * (2 * Y + 41472 * Q + 48 * Q)) := by
    linarith [mul_le_mul_of_nonneg_left hDt hQ.le]
  have bF : 2 * (24 * Q) * (2 * aF + 2 * (24 * Q))
      ≤ Q * (48 * (2 * Y + 33280 * Q + 48 * Q)) := by
    linarith [mul_le_mul_of_nonneg_left hFt hQ.le]
  have dB : |(81 / 4) * z₀ - (81 / 4) * z₁| * 2048 ≤ 192 * Y + 3985920 * Q := by
    refine le_of_mul_le_mul_left ?_ hQ
    have e : Q * (|(81 / 4) * z₀ - (81 / 4) * z₁| * 2048)
        = |2 * (1024 * Q) * ((81 / 4) * z₀ - (81 / 4) * z₁)| := by
      rw [abs_mul, abs_of_pos (by positivity : (0 : ℝ) < 2 * (1024 * Q))]
      ring
    rw [e, abs_le]
    constructor <;> linarith [sA.1, sA.2, sB.1, sB.2, bA, bB]
  have dC : |(81 / 4) * z₀ - (81 / 4) * z₂| * 2048 ≤ 192 * Y + 3985920 * Q := by
    refine le_of_mul_le_mul_left ?_ hQ
    have e : Q * (|(81 / 4) * z₀ - (81 / 4) * z₂| * 2048)
        = |2 * (1024 * Q) * ((81 / 4) * z₀ - (81 / 4) * z₂)| := by
      rw [abs_mul, abs_of_pos (by positivity : (0 : ℝ) < 2 * (1024 * Q))]
      ring
    rw [e, abs_le]
    constructor <;> linarith [sA.1, sA.2, sC.1, sC.2, bA, bC]
  have dD : |(27 / 4) * z₀ - 2 * (27 / 4) * z₁ - (27 / 4) * z₂| * 2048 ≤ 192 * Y + 3985920 * Q := by
    refine le_of_mul_le_mul_left ?_ hQ
    have e : Q * (|(27 / 4) * z₀ - 2 * (27 / 4) * z₁ - (27 / 4) * z₂| * 2048)
        = |2 * (1024 * Q) * ((27 / 4) * z₀ - 2 * (27 / 4) * z₁ - (27 / 4) * z₂)| := by
      rw [abs_mul, abs_of_pos (by positivity : (0 : ℝ) < 2 * (1024 * Q))]
      ring
    rw [e, abs_le]
    constructor <;> linarith [sA.1, sA.2, sD.1, sD.2, bA, bD]
  have dF : |4 * z₀ - 4 * τ| * 2048 ≤ 192 * Y + 3592704 * Q := by
    refine le_of_mul_le_mul_left ?_ hQ
    have e : Q * (|4 * z₀ - 4 * τ| * 2048)
        = |2 * (1024 * Q) * (4 * z₀ - 4 * τ)| := by
      rw [abs_mul, abs_of_pos (by positivity : (0 : ℝ) < 2 * (1024 * Q))]
      ring
    rw [e, abs_le]
    constructor <;> linarith [sA.1, sA.2, sF.1, sF.2, bA, bF]
  have dB' := abs_le.1 (le_div_iff₀ (by norm_num : (0 : ℝ) < 2048) |>.2 dB)
  have dC' := abs_le.1 (le_div_iff₀ (by norm_num : (0 : ℝ) < 2048) |>.2 dC)
  have dD' := abs_le.1 (le_div_iff₀ (by norm_num : (0 : ℝ) < 2048) |>.2 dD)
  have dF' := abs_le.1 (le_div_iff₀ (by norm_num : (0 : ℝ) < 2048) |>.2 dF)
  have h0 : |z₀| ≤ (1 / 72) * Y + (865 / 3) * Q := by
    rw [abs_le]
    constructor <;> linarith [dB'.1, dB'.2, dC'.1, dC'.2, dD'.1, dD'.2]
  have h1 : |z₁| ≤ (1 / 54) * Y + (3460 / 9) * Q := by
    rw [abs_le]
    constructor <;> linarith [dB'.1, dB'.2, dC'.1, dC'.2, dD'.1, dD'.2]
  have h2 : |z₂| ≤ (1 / 54) * Y + (3460 / 9) * Q := by
    rw [abs_le]
    constructor <;> linarith [dB'.1, dB'.2, dC'.1, dC'.2, dD'.1, dD'.2]
  have hYb : Y ≤ 1114 * Q := by linarith
  refine ⟨hYb, ?_⟩
  rw [abs_le]
  have h0' := abs_le.1 h0
  constructor <;> linarith [dF'.1, dF'.2, h0'.1, h0'.2]

set_option maxHeartbeats 1600000 in
/-- ★★ **The resting group's receptions about an event, the clocks `24576 Q` away**: the
crude bound of `rest_receptions_core_first` and three first-order passes. -/
theorem rest_receptions_fit_first {Q T T₀ σA σB σC σD σF : ℝ} {z : EuclideanSpace ℝ (Fin 3)}
    (hQ : 0 < Q)
    (hσA : |σA - T₀ - 1024 * Q * 24| ≤ 24 * Q)
    (hσB : |σB - T₀ - 1024 * Q * 24| ≤ 24 * Q)
    (hσC : |σC - T₀ - 1024 * Q * 24| ≤ 24 * Q)
    (hσD : |σD - T₀ - 1024 * Q * 24| ≤ 24 * Q)
    (hσF : |σF - T₀ - 1024 * Q * 20| ≤ 24 * Q)
    (hA : |‖z - fivePlace Q 24 0 0‖ - (σA - T)| ≤ 24 * Q)
    (hB : |‖z - fivePlace Q 0 24 0‖ - (σB - T)| ≤ 24 * Q)
    (hC : |‖z - fivePlace Q 0 0 24‖ - (σC - T)| ≤ 24 * Q)
    (hD : |‖z - fivePlace Q 16 16 8‖ - (σD - T)| ≤ 24 * Q)
    (hF : |‖z - fivePlace Q 20 0 0‖ - (σF - T)| ≤ 24 * Q) :
    ‖z‖ ≤ 286 * Q ∧ |T - T₀| ≤ 197 * Q := by
  have sh : ∀ σ : ℝ, σ - T = (σ - T₀) - (T - T₀) := fun σ => by ring
  have nA : ‖fivePlace Q 24 0 0‖ = 1024 * Q * 24 :=
    norm_fivePlace hQ.le (by norm_num) (by norm_num)
  have nB : ‖fivePlace Q 0 24 0‖ = 1024 * Q * 24 :=
    norm_fivePlace hQ.le (by norm_num) (by norm_num)
  have nC : ‖fivePlace Q 0 0 24‖ = 1024 * Q * 24 :=
    norm_fivePlace hQ.le (by norm_num) (by norm_num)
  have nD : ‖fivePlace Q 16 16 8‖ = 1024 * Q * 24 :=
    norm_fivePlace hQ.le (by norm_num) (by norm_num)
  have nF : ‖fivePlace Q 20 0 0‖ = 1024 * Q * 20 :=
    norm_fivePlace hQ.le (by norm_num) (by norm_num)
  have hy0 : ‖z‖ ≤ 1105 * Q := by
    refine (rest_receptions_core_first (z₀ := z 0) (z₁ := z 1) (z₂ := z 2) (τ := T - T₀)
      (aA := ‖z - fivePlace Q 24 0 0‖)
      (aB := ‖z - fivePlace Q 0 24 0‖)
      (aC := ‖z - fivePlace Q 0 0 24‖)
      (aD := ‖z - fivePlace Q 16 16 8‖)
      (aF := ‖z - fivePlace Q 20 0 0‖)
      (σA := σA - T₀) (σB := σB - T₀) (σC := σC - T₀) (σD := σD - T₀) (σF := σF - T₀) hQ
      (norm_le_sum_abs_three z) (norm_nonneg _) (norm_nonneg _) (norm_nonneg _)
      (norm_nonneg _) (norm_nonneg _) ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ hσA hσB hσC hσD hσF
      (by rwa [sh σA] at hA) (by rwa [sh σB] at hB) (by rwa [sh σC] at hC)
      (by rwa [sh σD] at hD) (by rwa [sh σF] at hF)).1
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
    · exact (norm_sub_le _ _).trans_eq (by rw [nF])
  obtain ⟨t0, a0, b0, c0⟩ := rest_four_first_order (D := 24) (r := 27 * Q) hQ
    (by norm_num) le_rfl hy0 (by linarith) (by nlinarith [sq_nonneg Q]) (by norm_num)
    (by norm_num) (by norm_num) hσA hσB hσC hσD hA hB hC hD
  have hy1 : ‖z‖ ≤ 359 * Q := norm_le_of_abs_three (b₀ := (369 / 2)) (b₁ := (369 / 2))
    (b₂ := 246) hQ.le (by norm_num) (a0.trans (by linarith))
    (b0.trans (by linarith)) (c0.trans (by linarith)) (by norm_num)
  obtain ⟨t1, a1, b1, c1⟩ := rest_four_first_order (D := 24) (r := 3 * Q) hQ
    (by norm_num) le_rfl hy1 (by linarith) (by nlinarith [sq_nonneg Q]) (by norm_num)
    (by norm_num) (by norm_num) hσA hσB hσC hσD hA hB hC hD
  have hy2 : ‖z‖ ≤ 289 * Q := norm_le_of_abs_three (b₀ := (297 / 2)) (b₁ := (297 / 2))
    (b₂ := 198) hQ.le (by norm_num) (a1.trans (by linarith))
    (b1.trans (by linarith)) (c1.trans (by linarith)) (by norm_num)
  obtain ⟨t2, a2, b2, c2⟩ := rest_four_first_order (D := 24) (r := 2 * Q) hQ
    (by norm_num) le_rfl hy2 (by linarith) (by nlinarith [sq_nonneg Q]) (by norm_num)
    (by norm_num) (by norm_num) hσA hσB hσC hσD hA hB hC hD
  have hy3 : ‖z‖ ≤ 286 * Q := norm_le_of_abs_three (b₀ := 147) (b₁ := 147)
    (b₂ := 196) hQ.le (by norm_num) (a2.trans (by linarith))
    (b2.trans (by linarith)) (c2.trans (by linarith)) (by norm_num)
  exact ⟨hy3, t2.trans (by linarith)⟩

set_option maxHeartbeats 1600000 in
/-- ★★ **The resting group's receptions about an event, the clocks `20736 Q` away**: the
crude bound of `rest_receptions_core_second` and three first-order passes. -/
theorem rest_receptions_fit_second {Q T T₀ σA σB σC σD σF : ℝ} {z : EuclideanSpace ℝ (Fin 3)}
    (hQ : 0 < Q)
    (hσA : |σA - T₀ - 1024 * Q * (81 / 4)| ≤ 24 * Q)
    (hσB : |σB - T₀ - 1024 * Q * (81 / 4)| ≤ 24 * Q)
    (hσC : |σC - T₀ - 1024 * Q * (81 / 4)| ≤ 24 * Q)
    (hσD : |σD - T₀ - 1024 * Q * (81 / 4)| ≤ 24 * Q)
    (hσF : |σF - T₀ - 1024 * Q * (65 / 4)| ≤ 24 * Q)
    (hA : |‖z - fivePlace Q (81 / 4) 0 0‖ - (σA - T)| ≤ 24 * Q)
    (hB : |‖z - fivePlace Q 0 (81 / 4) 0‖ - (σB - T)| ≤ 24 * Q)
    (hC : |‖z - fivePlace Q 0 0 (81 / 4)‖ - (σC - T)| ≤ 24 * Q)
    (hD : |‖z - fivePlace Q (27 / 2) (27 / 2) (27 / 4)‖ - (σD - T)| ≤ 24 * Q)
    (hF : |‖z - fivePlace Q (65 / 4) 0 0‖ - (σF - T)| ≤ 24 * Q) :
    ‖z‖ ≤ 289 * Q ∧ |T - T₀| ≤ 200 * Q := by
  have sh : ∀ σ : ℝ, σ - T = (σ - T₀) - (T - T₀) := fun σ => by ring
  have nA : ‖fivePlace Q (81 / 4) 0 0‖ = 1024 * Q * (81 / 4) :=
    norm_fivePlace hQ.le (by norm_num) (by norm_num)
  have nB : ‖fivePlace Q 0 (81 / 4) 0‖ = 1024 * Q * (81 / 4) :=
    norm_fivePlace hQ.le (by norm_num) (by norm_num)
  have nC : ‖fivePlace Q 0 0 (81 / 4)‖ = 1024 * Q * (81 / 4) :=
    norm_fivePlace hQ.le (by norm_num) (by norm_num)
  have nD : ‖fivePlace Q (27 / 2) (27 / 2) (27 / 4)‖ = 1024 * Q * (81 / 4) :=
    norm_fivePlace hQ.le (by norm_num) (by norm_num)
  have nF : ‖fivePlace Q (65 / 4) 0 0‖ = 1024 * Q * (65 / 4) :=
    norm_fivePlace hQ.le (by norm_num) (by norm_num)
  have hy0 : ‖z‖ ≤ 1114 * Q := by
    refine (rest_receptions_core_second (z₀ := z 0) (z₁ := z 1) (z₂ := z 2) (τ := T - T₀)
      (aA := ‖z - fivePlace Q (81 / 4) 0 0‖)
      (aB := ‖z - fivePlace Q 0 (81 / 4) 0‖)
      (aC := ‖z - fivePlace Q 0 0 (81 / 4)‖)
      (aD := ‖z - fivePlace Q (27 / 2) (27 / 2) (27 / 4)‖)
      (aF := ‖z - fivePlace Q (65 / 4) 0 0‖)
      (σA := σA - T₀) (σB := σB - T₀) (σC := σC - T₀) (σD := σD - T₀) (σF := σF - T₀) hQ
      (norm_le_sum_abs_three z) (norm_nonneg _) (norm_nonneg _) (norm_nonneg _)
      (norm_nonneg _) (norm_nonneg _) ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ hσA hσB hσC hσD hσF
      (by rwa [sh σA] at hA) (by rwa [sh σB] at hB) (by rwa [sh σC] at hC)
      (by rwa [sh σD] at hD) (by rwa [sh σF] at hF)).1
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
    · exact (norm_sub_le _ _).trans_eq (by rw [nF])
  obtain ⟨t0, a0, b0, c0⟩ := rest_four_first_order (D := (81 / 4)) (r := 32 * Q) hQ
    (by norm_num) le_rfl hy0 (by linarith) (by nlinarith [sq_nonneg Q]) (by norm_num)
    (by norm_num) (by norm_num) hσA hσB hσC hσD hA hB hC hD
  have hy1 : ‖z‖ ≤ 374 * Q := norm_le_of_abs_three (b₀ := 192) (b₁ := 192)
    (b₂ := 256) hQ.le (by norm_num) (a0.trans (by linarith))
    (b0.trans (by linarith)) (c0.trans (by linarith)) (by norm_num)
  obtain ⟨t1, a1, b1, c1⟩ := rest_four_first_order (D := (81 / 4)) (r := 4 * Q) hQ
    (by norm_num) le_rfl hy1 (by linarith) (by nlinarith [sq_nonneg Q]) (by norm_num)
    (by norm_num) (by norm_num) hσA hσB hσC hσD hA hB hC hD
  have hy2 : ‖z‖ ≤ 292 * Q := norm_le_of_abs_three (b₀ := 150) (b₁ := 150)
    (b₂ := 200) hQ.le (by norm_num) (a1.trans (by linarith))
    (b1.trans (by linarith)) (c1.trans (by linarith)) (by norm_num)
  obtain ⟨t2, a2, b2, c2⟩ := rest_four_first_order (D := (81 / 4)) (r := 3 * Q) hQ
    (by norm_num) le_rfl hy2 (by linarith) (by nlinarith [sq_nonneg Q]) (by norm_num)
    (by norm_num) (by norm_num) hσA hσB hσC hσD hA hB hC hD
  have hy3 : ‖z‖ ≤ 289 * Q := norm_le_of_abs_three (b₀ := (297 / 2)) (b₁ := (297 / 2))
    (b₂ := 198) hQ.le (by norm_num) (a2.trans (by linarith))
    (b2.trans (by linarith)) (c2.trans (by linarith)) (by norm_num)
  exact ⟨hy3, t2.trans (by linarith)⟩

/-! ### The charts in the resting frame -/

/-- ★★★ **The resting group's chart of the first event.** Five clocks at rest at `1024 Q`
times `(24, 0, 0)`, `(0, 24, 0)`, `(0, 0, 24)`, `(16, 16, 8)`, `(20, 0, 0)`. If their readings
are within `24 Q` of their distances from the origin, then the origin at the time `0` fits
them within `24 Q`, and every `(T, y)` that fits them has `‖y‖ ≤ 286 Q` and `|T| ≤ 197 Q`. -/
theorem rest_receptions_chart {Q σA σB σC σD σF : ℝ} (hQ : 0 < Q)
    (hσA : |σA - 1024 * Q * 24| ≤ 24 * Q) (hσB : |σB - 1024 * Q * 24| ≤ 24 * Q)
    (hσC : |σC - 1024 * Q * 24| ≤ 24 * Q) (hσD : |σD - 1024 * Q * 24| ≤ 24 * Q)
    (hσF : |σF - 1024 * Q * 20| ≤ 24 * Q) :
    (|‖(0 : EuclideanSpace ℝ (Fin 3)) - fivePlace Q 24 0 0‖ - (σA - 0)| ≤ 24 * Q
      ∧ |‖(0 : EuclideanSpace ℝ (Fin 3)) - fivePlace Q 0 24 0‖ - (σB - 0)| ≤ 24 * Q
      ∧ |‖(0 : EuclideanSpace ℝ (Fin 3)) - fivePlace Q 0 0 24‖ - (σC - 0)| ≤ 24 * Q
      ∧ |‖(0 : EuclideanSpace ℝ (Fin 3)) - fivePlace Q 16 16 8‖ - (σD - 0)| ≤ 24 * Q
      ∧ |‖(0 : EuclideanSpace ℝ (Fin 3)) - fivePlace Q 20 0 0‖ - (σF - 0)| ≤ 24 * Q)
    ∧ ∀ (T : ℝ) (y : EuclideanSpace ℝ (Fin 3)),
        |‖y - fivePlace Q 24 0 0‖ - (σA - T)| ≤ 24 * Q →
        |‖y - fivePlace Q 0 24 0‖ - (σB - T)| ≤ 24 * Q →
        |‖y - fivePlace Q 0 0 24‖ - (σC - T)| ≤ 24 * Q →
        |‖y - fivePlace Q 16 16 8‖ - (σD - T)| ≤ 24 * Q →
        |‖y - fivePlace Q 20 0 0‖ - (σF - T)| ≤ 24 * Q →
        ‖y‖ ≤ 286 * Q ∧ |T| ≤ 197 * Q := by
  have nA : ‖fivePlace Q 24 0 0‖ = 1024 * Q * 24 := norm_fivePlace hQ.le (by norm_num) (by norm_num)
  have nB : ‖fivePlace Q 0 24 0‖ = 1024 * Q * 24 := norm_fivePlace hQ.le (by norm_num) (by norm_num)
  have nC : ‖fivePlace Q 0 0 24‖ = 1024 * Q * 24 := norm_fivePlace hQ.le (by norm_num) (by norm_num)
  have nD : ‖fivePlace Q 16 16 8‖ = 1024 * Q * 24 :=
    norm_fivePlace hQ.le (by norm_num) (by norm_num)
  have nF : ‖fivePlace Q 20 0 0‖ = 1024 * Q * 20 := norm_fivePlace hQ.le (by norm_num) (by norm_num)
  refine ⟨⟨?_, ?_, ?_, ?_, ?_⟩, fun T y hA hB hC hD hF => ?_⟩
  · rw [zero_sub, norm_neg, nA, sub_zero, abs_sub_comm]
    exact hσA
  · rw [zero_sub, norm_neg, nB, sub_zero, abs_sub_comm]
    exact hσB
  · rw [zero_sub, norm_neg, nC, sub_zero, abs_sub_comm]
    exact hσC
  · rw [zero_sub, norm_neg, nD, sub_zero, abs_sub_comm]
    exact hσD
  · rw [zero_sub, norm_neg, nF, sub_zero, abs_sub_comm]
    exact hσF
  · obtain ⟨h1, h2⟩ := rest_receptions_fit_first (T₀ := 0) hQ (by rwa [sub_zero])
      (by rwa [sub_zero]) (by rwa [sub_zero]) (by rwa [sub_zero]) (by rwa [sub_zero]) hA hB hC
      hD hF
    exact ⟨h1, by rwa [sub_zero] at h2⟩

/-- ★★★ **The resting group's chart of the second event.** Five clocks at rest at `1024 Q`
times `(45/2, 0, 0)`, `(9/4, 81/4, 0)`, `(9/4, 0, 81/4)`, `(63/4, 27/2, 27/4)`, `(37/2, 0, 0)`:
`20736 Q` (the fifth `16640 Q`) from the place `1024 Q · (9/4, 0, 0)` of the second event. If
their readings less `3840 Q` are within `24 Q` of those distances, then the event
`(3840 Q, 1024 Q · (9/4, 0, 0))` fits them within `24 Q`, and every `(T, y)` that fits them
is within `289 Q` of its place and `200 Q` of its time. -/
theorem rest_receptions_chart_later {Q σA σB σC σD σF : ℝ} (hQ : 0 < Q)
    (hσA : |σA - 3840 * Q - 1024 * Q * (81 / 4)| ≤ 24 * Q)
    (hσB : |σB - 3840 * Q - 1024 * Q * (81 / 4)| ≤ 24 * Q)
    (hσC : |σC - 3840 * Q - 1024 * Q * (81 / 4)| ≤ 24 * Q)
    (hσD : |σD - 3840 * Q - 1024 * Q * (81 / 4)| ≤ 24 * Q)
    (hσF : |σF - 3840 * Q - 1024 * Q * (65 / 4)| ≤ 24 * Q) :
    (|‖fivePlace Q (9 / 4) 0 0 - fivePlace Q (45 / 2) 0 0‖ - (σA - 3840 * Q)| ≤ 24 * Q
      ∧ |‖fivePlace Q (9 / 4) 0 0 - fivePlace Q (9 / 4) (81 / 4) 0‖ - (σB - 3840 * Q)|
          ≤ 24 * Q
      ∧ |‖fivePlace Q (9 / 4) 0 0 - fivePlace Q (9 / 4) 0 (81 / 4)‖ - (σC - 3840 * Q)|
          ≤ 24 * Q
      ∧ |‖fivePlace Q (9 / 4) 0 0 - fivePlace Q (63 / 4) (27 / 2) (27 / 4)‖ - (σD - 3840 * Q)|
          ≤ 24 * Q
      ∧ |‖fivePlace Q (9 / 4) 0 0 - fivePlace Q (37 / 2) 0 0‖ - (σF - 3840 * Q)| ≤ 24 * Q)
    ∧ ∀ (T : ℝ) (y : EuclideanSpace ℝ (Fin 3)),
        |‖y - fivePlace Q (45 / 2) 0 0‖ - (σA - T)| ≤ 24 * Q →
        |‖y - fivePlace Q (9 / 4) (81 / 4) 0‖ - (σB - T)| ≤ 24 * Q →
        |‖y - fivePlace Q (9 / 4) 0 (81 / 4)‖ - (σC - T)| ≤ 24 * Q →
        |‖y - fivePlace Q (63 / 4) (27 / 2) (27 / 4)‖ - (σD - T)| ≤ 24 * Q →
        |‖y - fivePlace Q (37 / 2) 0 0‖ - (σF - T)| ≤ 24 * Q →
        ‖y - fivePlace Q (9 / 4) 0 0‖ ≤ 289 * Q ∧ |T - 3840 * Q| ≤ 200 * Q := by
  set E := fivePlace Q (9 / 4) 0 0 with hE
  have pA : E + fivePlace Q (81 / 4) 0 0 = fivePlace Q (45 / 2) 0 0 := by
    rw [hE, fivePlace_add]
    norm_num
  have pB : E + fivePlace Q 0 (81 / 4) 0 = fivePlace Q (9 / 4) (81 / 4) 0 := by
    rw [hE, fivePlace_add]
    norm_num
  have pC : E + fivePlace Q 0 0 (81 / 4) = fivePlace Q (9 / 4) 0 (81 / 4) := by
    rw [hE, fivePlace_add]
    norm_num
  have pD : E + fivePlace Q (27 / 2) (27 / 2) (27 / 4)
      = fivePlace Q (63 / 4) (27 / 2) (27 / 4) := by
    rw [hE, fivePlace_add]
    norm_num
  have pF : E + fivePlace Q (65 / 4) 0 0 = fivePlace Q (37 / 2) 0 0 := by
    rw [hE, fivePlace_add]
    norm_num
  have nA : ‖fivePlace Q (81 / 4) 0 0‖ = 1024 * Q * (81 / 4) :=
    norm_fivePlace hQ.le (by norm_num) (by norm_num)
  have nB : ‖fivePlace Q 0 (81 / 4) 0‖ = 1024 * Q * (81 / 4) :=
    norm_fivePlace hQ.le (by norm_num) (by norm_num)
  have nC : ‖fivePlace Q 0 0 (81 / 4)‖ = 1024 * Q * (81 / 4) :=
    norm_fivePlace hQ.le (by norm_num) (by norm_num)
  have nD : ‖fivePlace Q (27 / 2) (27 / 2) (27 / 4)‖ = 1024 * Q * (81 / 4) :=
    norm_fivePlace hQ.le (by norm_num) (by norm_num)
  have nF : ‖fivePlace Q (65 / 4) 0 0‖ = 1024 * Q * (65 / 4) :=
    norm_fivePlace hQ.le (by norm_num) (by norm_num)
  refine ⟨⟨?_, ?_, ?_, ?_, ?_⟩, fun T y hA hB hC hD hF => ?_⟩
  · rw [← pA, sub_add_cancel_left, norm_neg, nA, abs_sub_comm]
    exact hσA
  · rw [← pB, sub_add_cancel_left, norm_neg, nB, abs_sub_comm]
    exact hσB
  · rw [← pC, sub_add_cancel_left, norm_neg, nC, abs_sub_comm]
    exact hσC
  · rw [← pD, sub_add_cancel_left, norm_neg, nD, abs_sub_comm]
    exact hσD
  · rw [← pF, sub_add_cancel_left, norm_neg, nF, abs_sub_comm]
    exact hσF
  · rw [← pA, ← sub_sub] at hA
    rw [← pB, ← sub_sub] at hB
    rw [← pC, ← sub_sub] at hC
    rw [← pD, ← sub_sub] at hD
    rw [← pF, ← sub_sub] at hF
    exact rest_receptions_fit_second (z := y - E) (T₀ := 3840 * Q) hQ hσA hσB hσC hσD hσF hA
      hB hC hD hF

/-! ### The boost between the two groups' charts -/

/-- The boost by `3/5` along the first axis, in coordinates. -/
theorem boostD_fiveDir_coords (T : ℝ) (y : EuclideanSpace ℝ (Fin 3)) :
    (boostD fiveDir (3 / 5) (T, y)).1 = 5 / 4 * T - 3 / 4 * y 0
      ∧ (boostD fiveDir (3 / 5) (T, y)).2 = y + (1 / 4 * y 0 - 3 / 4 * T) • fiveDir := by
  have hi : ⟪fiveDir, y⟫ = y 0 := by simp [fiveDir, EuclideanSpace.inner_single_left]
  refine ⟨?_, ?_⟩
  · simp only [boostD, hi, boostGamma_three_fifths]
    ring
  · simp only [boostD, hi, boostGamma_three_fifths]
    congr 2
    ring

/-- ★★ **The two groups' charts of one event, related by the boost.** If `(T, y)` is within
`R` of the event `(T₀, p)` of the resting frame in place and `τ` in time, and `(T', y')` is
within `R'` and `τ'` of the boost `(T₀', p')` of that event, then the boost of `(T, y)` is
within `5τ/4 + 3R/4 + τ'` of `T'` and within `R + R/4 + 3τ/4 + R'` of `y'`. -/
theorem boostD_fiveDir_chart_near {T T₀ T' T₀' R τ R' τ' : ℝ}
    {y p y' p' : EuclideanSpace ℝ (Fin 3)}
    (hb : boostD fiveDir (3 / 5) (T₀, p) = (T₀', p'))
    (hy : ‖y - p‖ ≤ R) (hT : |T - T₀| ≤ τ) (hy' : ‖y' - p'‖ ≤ R') (hT' : |T' - T₀'| ≤ τ') :
    |(boostD fiveDir (3 / 5) (T, y)).1 - T'| ≤ 5 / 4 * τ + 3 / 4 * R + τ'
      ∧ ‖(boostD fiveDir (3 / 5) (T, y)).2 - y'‖ ≤ R + (1 / 4 * R + 3 / 4 * τ) + R' := by
  obtain ⟨b1, b2⟩ := boostD_fiveDir_coords T y
  obtain ⟨c1, c2⟩ := boostD_fiveDir_coords T₀ p
  rw [hb] at c1 c2
  simp only at c1 c2
  have h0 : |y 0 - p 0| ≤ R := by
    have hsq : (y 0 - p 0) ^ 2 ≤ ‖y - p‖ ^ 2 := by
      rw [norm_sub_sq_three]
      nlinarith [sq_nonneg (y 1 - p 1), sq_nonneg (y 2 - p 2)]
    exact (abs_le.2 (abs_le_of_sq_le_sq' hsq (norm_nonneg _))).trans hy
  have a0 := abs_le.1 h0
  have aT := abs_le.1 hT
  have aT' := abs_le.1 hT'
  refine ⟨?_, ?_⟩
  · rw [b1, abs_le]
    constructor <;> linarith
  · have hc : |(1 / 4 * y 0 - 3 / 4 * T) - (1 / 4 * p 0 - 3 / 4 * T₀)| ≤ 1 / 4 * R + 3 / 4 * τ := by
      rw [abs_le]
      constructor <;> linarith
    have e : (boostD fiveDir (3 / 5) (T, y)).2 - y'
        = (y - p) + (((1 / 4 * y 0 - 3 / 4 * T) - (1 / 4 * p 0 - 3 / 4 * T₀)) • fiveDir
          - (y' - p')) := by
      rw [b2, c2]
      module
    rw [e]
    have hs : ‖((1 / 4 * y 0 - 3 / 4 * T) - (1 / 4 * p 0 - 3 / 4 * T₀)) • fiveDir‖
        ≤ 1 / 4 * R + 3 / 4 * τ := by
      rw [norm_smul, norm_fiveDir, mul_one, Real.norm_eq_abs]
      exact hc
    calc _ ≤ ‖y - p‖ + ‖((1 / 4 * y 0 - 3 / 4 * T) - (1 / 4 * p 0 - 3 / 4 * T₀)) • fiveDir
            - (y' - p')‖ := norm_add_le _ _
      _ ≤ ‖y - p‖ + (‖((1 / 4 * y 0 - 3 / 4 * T) - (1 / 4 * p 0 - 3 / 4 * T₀)) • fiveDir‖
            + ‖y' - p'‖) := by gcongr; exact norm_sub_le _ _
      _ ≤ R + (1 / 4 * R + 3 / 4 * τ) + R' := by linarith

end CSD.RecordLayer
