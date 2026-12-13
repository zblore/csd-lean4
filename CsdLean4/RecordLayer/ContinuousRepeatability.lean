/-
Copyright (c) 2026 Zayn Blore. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zayn Blore
-/
module

public import CsdLean4.LF4.EchoLiouville
public import CsdLean4.RecordLayer.SharpenedNoGo
public import CsdLean4.RecordLayer.ShearDiscontinuity

/-!
# RecordLayer/ContinuousRepeatability: a continuous second response cannot repeat a first outcome

**Category:** 7-SigmaLayer (dynamical measurement). The author's programme of 2026-12-13
("Physical origin of quantum measurement"), Task 3.

A first measurement has a positive-outcome event `A` in a preparation space `X`. A fresh second
measurement answers "positive" with a probability `r x` that depends on the preparation point
`x`. *Exact repeatability* says `r` is `1` on `A` and `0` off it, almost everywhere.

## Main results

* ★★ `not_ae_eq_indicator_of_continuous` — on a preconnected space with a measure that charges
  every nonempty open set, no continuous `r` is almost everywhere the indicator of an event `A`
  with `A` and `Aᶜ` both of positive measure. `A` is not asked to be measurable, and the measure
  is not asked to be finite.
* `eq_zero_or_eq_one_of_ae_mul_eq_zero` — the step used: a continuous `r` with `r (1 - r) = 0`
  almost everywhere is constantly `0` or constantly `1`.
* ★ `sub_le_integral_disagreement` — the quantitative form on a line. For a `K`-Lipschitz
  response `r` and a threshold `t`, the disagreement integrated over the pointer positions
  within `d` of the threshold is at least `d - K d²`.
* `inv_le_integral_disagreement` — at `d = 1 / (2K)` that is `1 / (4K)`.
* `not_ae_eq_indicator_echo` — the first result on the arena `ℂℙᴺ × 𝕋²` with its Liouville
  volume `echoVolume`.

## Exact scope

The first result is a statement about a function `r` and an event `A`. It does not construct a
measurement, and it does not say that `r` arises from a flow; a response obtained from a
continuous flow and a continuous readout probability is one case. The hypothesis that fails for
the Dirac calibration is the full support: a point preparation charges no open set.

The quantitative result bounds an integral over pointer positions with Lebesgue measure. Dividing
by the length of a uniform preparation interval that contains `[t - d, t + d]` gives the
disagreement probability; that division is not carried out here. The bound is a lower bound and
is not claimed to be attained.

Relation to the trilemma of `MeasurementCapstone.lean` (seams, `ε`-Born, or Dirac calibration):
`posMeasure_noRecord_of_correlates` (`SharpenedNoGo.lean`) says a continuous propagator on an
open preconnected ready set leaves a no-record set of positive measure. The present result is the
same obstruction read on the second measurement: with a continuous response the repeat fails on
a set of positive measure. The two are proved separately; neither is derived from the other.

## References

`specs/BACKLOG.md` B5 and Q13; `specs/future-work.md`; `RecordLayer/SharpenedNoGo.lean`
(`posMeasure_noRecord_of_correlates`); `RecordLayer/MeasurementCapstone.lean`;
`LF4/EchoLiouville.lean` (`isOpenPosMeasure_echoVolume`).
-/

@[expose] public section

open MeasureTheory Set
open scoped NNReal

namespace CSD.RecordLayer

section General

variable {X : Type*} [TopologicalSpace X] [MeasurableSpace X] {μ : Measure X}

/-- A continuous `r` with `r (1 - r) = 0` almost everywhere, on a preconnected space whose measure
charges every nonempty open set, is constantly `0` or constantly `1`. -/
theorem eq_zero_or_eq_one_of_ae_mul_eq_zero [PreconnectedSpace X] [μ.IsOpenPosMeasure]
    {r : X → ℝ} (hr : Continuous r) (h : ∀ᵐ x ∂μ, r x * (1 - r x) = 0) :
    (∀ x, r x = 0) ∨ ∀ x, r x = 1 := by
  have hall : ∀ x, r x = 0 ∨ r x = 1 := by
    have he : (fun x => r x * (1 - r x)) = fun _ => (0 : ℝ) :=
      (Continuous.ae_eq_iff_eq (μ := μ) (hr.mul (continuous_const.sub hr))
        continuous_const).mp h
    intro x
    have hx := congrFun he x
    rcases mul_eq_zero.mp hx with h0 | h1
    · exact Or.inl h0
    · exact Or.inr (by linarith)
  by_contra hcon
  push Not at hcon
  obtain ⟨⟨a, ha⟩, ⟨b, hb⟩⟩ := hcon
  have ha1 : r a = 1 := (hall a).resolve_left ha
  have hb0 : r b = 0 := (hall b).resolve_right hb
  obtain ⟨c, hc⟩ : (1 / 2 : ℝ) ∈ range r :=
    intermediate_value_univ b a hr ⟨by rw [hb0]; norm_num, by rw [ha1]; norm_num⟩
  rcases hall c with h0 | h1
  · rw [h0] at hc
    norm_num at hc
  · rw [h1] at hc
    norm_num at hc

/-- ★★ **A continuous second response cannot repeat a first outcome.** On a preconnected
preparation space with a measure that charges every nonempty open set, let the first positive
outcome be an event `A` with `A` and `Aᶜ` of positive measure. Then no continuous `r` is almost
everywhere the indicator of `A`. -/
theorem not_ae_eq_indicator_of_continuous [PreconnectedSpace X] [μ.IsOpenPosMeasure]
    {A : Set X} (hA : μ A ≠ 0) (hAc : μ Aᶜ ≠ 0) {r : X → ℝ} (hr : Continuous r) :
    ¬ ∀ᵐ x ∂μ, r x = A.indicator (fun _ => (1 : ℝ)) x := by
  intro h
  have hmul : ∀ᵐ x ∂μ, r x * (1 - r x) = 0 := by
    filter_upwards [h] with x hx
    rw [hx]
    by_cases hxA : x ∈ A
    · simp [hxA]
    · simp [hxA]
  rcases eq_zero_or_eq_one_of_ae_mul_eq_zero hr hmul with h0 | h1
  · refine hA (measure_mono_null (fun x hxA => ?_) (ae_iff.mp h))
    show ¬ r x = A.indicator (fun _ => (1 : ℝ)) x
    rw [h0 x, indicator_of_mem hxA]
    norm_num
  · refine hAc (measure_mono_null (fun x hxA => ?_) (ae_iff.mp h))
    show ¬ r x = A.indicator (fun _ => (1 : ℝ)) x
    rw [h1 x, indicator_of_notMem hxA]
    norm_num

end General

/-! ### The quantitative form on a line -/

section Line

/-- ★ **The disagreement near a threshold.** A pointer position `t - u` below the threshold gave a
negative first outcome, and the second measurement disagrees with probability `r (t - u)`; a
position `t + u` above it gave a positive one, and the second disagrees with probability
`1 - r (t + u)`. For a `K`-Lipschitz `r` the two, integrated over `0 ≤ u ≤ d`, give at least
`d - K d²`. -/
theorem sub_le_integral_disagreement {r : ℝ → ℝ} {K : ℝ≥0} (hr : LipschitzWith K r) (t : ℝ)
    {d : ℝ} (hd : 0 ≤ d) :
    d - K * d ^ 2 ≤ ∫ u in (0 : ℝ)..d, (r (t - u) + (1 - r (t + u))) := by
  have hc := hr.continuous
  have hF : ∀ u ∈ uIcc (0 : ℝ) d,
      HasDerivAt (fun u : ℝ => u - K * u ^ 2) (1 - 2 * K * u) u := fun u _ => by
    have h := (hasDerivAt_id u).sub (((hasDerivAt_id u).pow 2).const_mul (K : ℝ))
    have h2 : HasDerivAt (fun u : ℝ => u - K * u ^ 2) _ u := h
    exact h2.congr_deriv (by simp only [id]; norm_num; ring)
  have hint : ∫ u in (0 : ℝ)..d, (1 - 2 * K * u) = d - K * d ^ 2 := by
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hF
      (Continuous.intervalIntegrable (by fun_prop) _ _)]
    simp
  rw [← hint]
  refine intervalIntegral.integral_mono_on hd (Continuous.intervalIntegrable (by fun_prop) _ _)
    (Continuous.intervalIntegrable (by fun_prop) _ _) fun u hu => ?_
  have h := hr.dist_le_mul (t + u) (t - u)
  rw [Real.dist_eq, Real.dist_eq, show t + u - (t - u) = 2 * u by ring,
    abs_of_nonneg (by linarith [hu.1] : (0 : ℝ) ≤ 2 * u)] at h
  have h' := (abs_le.mp h).2
  linarith

/-- At `d = 1 / (2K)` the disagreement integral is at least `1 / (4K)`. -/
theorem inv_le_integral_disagreement {r : ℝ → ℝ} {K : ℝ≥0} (hr : LipschitzWith K r) (t : ℝ)
    (hK : 0 < K) :
    1 / (4 * (K : ℝ))
      ≤ ∫ u in (0 : ℝ)..(1 / (2 * (K : ℝ))), (r (t - u) + (1 - r (t + u))) := by
  have hK' : (0 : ℝ) < K := by exact_mod_cast hK
  refine le_trans (le_of_eq ?_)
    (sub_le_integral_disagreement hr t (by positivity : (0 : ℝ) ≤ 1 / (2 * (K : ℝ))))
  field_simp
  ring

end Line

/-! ### On the arena -/

/-- The first result on the arena `ℂℙᴺ × 𝕋²` with its Liouville volume: no continuous response
on the arena repeats a first outcome whose event and complement both have positive volume. -/
theorem not_ae_eq_indicator_echo (N : ℕ) {A : Set (LF4.EchoSigma N)}
    (hA : LF4.echoVolume N A ≠ 0) (hAc : LF4.echoVolume N Aᶜ ≠ 0) {r : LF4.EchoSigma N → ℝ}
    (hr : Continuous r) :
    ¬ ∀ᵐ x ∂(LF4.echoVolume N), r x = A.indicator (fun _ => (1 : ℝ)) x :=
  not_ae_eq_indicator_of_continuous hA hAc hr

end CSD.RecordLayer

end
