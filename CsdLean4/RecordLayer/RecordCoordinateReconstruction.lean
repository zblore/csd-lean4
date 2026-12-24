/-
Copyright (c) 2026 Zayn Blore. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zayn Blore
-/
module

public import CsdLean4.RecordLayer.RecordEventIdentity

/-!
# Coordinates, velocity and the unit from records; one transformation tested on many events

**Category:** 7-SigmaLayer (the record layer). BACKLOG #447, RS8 ("Operational reconstruction of
coordinates"), tasks 5, 7, 11, 12, 14, 16 and the comparison of task 15, in `1 + 1`; obligations
UO-28, UO-30 and UO-31 at the level of records. No assumption of the plan is used: this module
has no arena.

`RecordLayer/RecordEventIdentity.lean` relates two observers' logs by a rescaling and a shift
of each of the two counts of a record. Here the scales are found from records, and what they
mean is derived.

* `fitScale`, `predictCount`, ★★ `predictCount_exact` — two events fix the map of a count, and
  it gives every other event;
* `relVelocity`, `tickRatio`, `abs_relVelocity_lt_one` — **the relative velocity `(a − b)/(a + b)`
  and the ratio of the ticks `√(a b)`**, functions of the two scales (tasks 5 and 7);
* ★★★ `chart_eq_lorentzBoost` — **the Lorentz form is derived**: the second observer's radar
  chart, in the first observer's ticks, is the boost of the first observer's radar chart by the
  velocity read. No velocity is supplied;
* ★★ `interval_related` — the interval between two events agrees once the ticks are compared;
* ★★★ `LogsRelated.fit_and_predict` — **fit on two events, predict the rest** (task 14): the
  transformation has four numbers (two scales, two shifts), an event gives two equations, so
  two events fix it and each further event is two tests;
* ★★ `LogsRelated.params_unique` — uniqueness (task 11);
* `latentScaleOut`, `latentScaleIn`, ★★★ `latent_null_related`,
  ★★★ `latent_velocity_and_ticks` — **the comparison** (task 15): for an observer at rest with
  tick `τ` and an observer of velocity `v` with tick `τ'`, the records are related as assumed,
  the velocity read is `v` and the tick ratio read is `τ/τ'`;
* ★★★ `abs_predictCount_sub_le` — **robustness** (task 12): with the first observer's counts
  read within `δ` and the second's within `δ'`, the predicted count of a third event is within
  `(2δ' + 2aδ)(1 + |û − û₁| / |û₂ − û₁|)` of its reading;
* ★★★ `abs_predictCount_sub_le_scaled`, ★★ `tendsto_scaled_relative_error` — **a family with
  vanishing relative error** (task 16): with the configuration scaled by `N` and the errors
  fixed, the prediction's error is bounded by a number that does not depend on `N`.

## Exact scope

* **`1 + 1`, inertial observers, signals of one speed in both directions.** The two scales `a`,
  `b` are what a boost and a change of tick do to the two counts; that is proved for the
  latent model and assumed (`LogsRelated`) otherwise.
* **The errors `δ`, `δ'` are hypotheses.** For a count of a clock of an arena they are what the
  arena proves (for the wall run, `RecordLayer/UnifiedRadarGeometry.lean`). No arena with
  three events read by two observers is in the corpus, so the scaling family here is a family
  of readings and not of flows.
* **The bound grows with `|û − û₁| / |û₂ − û₁|`**: a third event far outside the two fitting
  events is predicted less well. That is extrapolation and is not removable.
* **The signal's speed is the unit of length.**

References: `specs/BACKLOG.md` #447 (RS8), #443; `specs/unified-record-spacetime-plan.md` (UO-28,
UO-30, UO-31, §9.6); `RecordLayer/InternalObserver.lean` (`RadarRecord`, `latentRecord`);
`RecordLayer/RecordEventIdentity.lean` (`nullMap`, `LogsRelated`);
`RecordLayer/GalileanTransformation.lean` (`lorentzBoost`, `sqrt_one_sub_pos`);
`RecordLayer/UnifiedSharedGeometry.lean` (`sharedVelocity`, `sharedChart_iff`,
`lorentzBoost_sub_le_of_records`: the same reconstruction in chart coordinates with a common
origin); `RecordLayer/SharedObserverGeometry.lean`; `specs/future-work.md`.
-/

@[expose] public section

noncomputable section

open Filter Topology

namespace CSD.RecordLayer

/-! ### Fitting one count's map from two events, and predicting the rest -/

/-- The scale of one count's map, fitted from two events. -/
def fitScale (u₁ u₂ u₁' u₂' : ℝ) : ℝ := (u₂' - u₁') / (u₂ - u₁)

/-- **The other observer's count of a third event, predicted from two events.** -/
def predictCount (u₁ u₂ u₁' u₂' u : ℝ) : ℝ := u₁' + fitScale u₁ u₂ u₁' u₂' * (u - u₁)

theorem fitScale_exact {a c u₁ u₂ : ℝ} (h : u₁ ≠ u₂) :
    fitScale u₁ u₂ (a * u₁ + c) (a * u₂ + c) = a := by
  unfold fitScale
  have h' : u₂ - u₁ ≠ 0 := sub_ne_zero.2 (Ne.symm h)
  field_simp
  ring

/-- ★★ **Two events fix the map of a count, and it then gives every other event.** -/
theorem predictCount_exact {a c u₁ u₂ : ℝ} (h : u₁ ≠ u₂) (u : ℝ) :
    predictCount u₁ u₂ (a * u₁ + c) (a * u₂ + c) u = a * u + c := by
  rw [predictCount, fitScale_exact h]
  ring

/-! ### The velocity and the ratio of the ticks, from the two scales -/

/-- **The relative velocity read from the two scales.** -/
def relVelocity (a b : ℝ) : ℝ := (a - b) / (a + b)

/-- **The ratio of the two observers' ticks read from the two scales.** -/
def tickRatio (a b : ℝ) : ℝ := Real.sqrt (a * b)

theorem abs_relVelocity_lt_one {a b : ℝ} (ha : 0 < a) (hb : 0 < b) : |relVelocity a b| < 1 := by
  unfold relVelocity
  rw [abs_div, abs_of_pos (by linarith : 0 < a + b), div_lt_one (by linarith)]
  exact abs_lt.2 ⟨by linarith, by linarith⟩

theorem tickRatio_pos {a b : ℝ} (ha : 0 < a) (hb : 0 < b) : 0 < tickRatio a b :=
  Real.sqrt_pos.2 (mul_pos ha hb)

theorem tickRatio_sq {a b : ℝ} (ha : 0 < a) (hb : 0 < b) : tickRatio a b ^ 2 = a * b :=
  Real.sq_sqrt (mul_pos ha hb).le

theorem sqrt_one_sub_relVelocity_sq {a b : ℝ} (ha : 0 < a) (hb : 0 < b) :
    Real.sqrt (1 - relVelocity a b ^ 2 / 1 ^ 2) = 2 * tickRatio a b / (a + b) := by
  have hρ := tickRatio_pos ha hb
  have hab : (0 : ℝ) < a + b := by linarith
  have e : 1 - relVelocity a b ^ 2 / 1 ^ 2 = (2 * tickRatio a b / (a + b)) ^ 2 := by
    rw [div_pow, mul_pow, tickRatio_sq ha hb, relVelocity]
    field_simp
    ring
  rw [e]
  exact Real.sqrt_sq (by positivity)

/-- ★★★ **The Lorentz form, derived from the two scales.** If the other observer's two counts
of an event are `a` times the outgoing count and `b` times the incoming count, then its radar
chart, in the first observer's ticks, is the boost of the first observer's radar chart by the
velocity read from `a` and `b`. No velocity is supplied. -/
theorem chart_eq_lorentzBoost {a b : ℝ} (ha : 0 < a) (hb : 0 < b) {r r' : RadarRecord}
    (h : r'.null = nullMap a b 0 0 r.null) :
    (r'.time / tickRatio a b, r'.place / tickRatio a b)
      = lorentzBoost 1 (relVelocity a b) r.chart := by
  have hρ := tickRatio_pos ha hb
  have hab : (0 : ℝ) < a + b := by linarith
  have h1 : r'.null.1 = a * r.null.1 := by rw [h]; simp [nullMap]
  have h2 : r'.null.2 = b * r.null.2 := by rw [h]; simp [nullMap]
  unfold lorentzBoost
  rw [sqrt_one_sub_relVelocity_sq ha hb, RadarRecord.chart, RadarRecord.time_eq_null,
    RadarRecord.time_eq_null, RadarRecord.place, RadarRecord.place, h1, h2, relVelocity]
  refine Prod.ext ?_ ?_
  · show (a * r.null.1 + b * r.null.2) / 2 / tickRatio a b
      = ((r.null.1 + r.null.2) / 2 - (a - b) / (a + b) * ((r.null.2 - r.null.1) / 2) / 1 ^ 2)
        / (2 * tickRatio a b / (a + b))
    field_simp
    ring
  · show (b * r.null.2 - a * r.null.1) / 2 / tickRatio a b
      = ((r.null.2 - r.null.1) / 2 - (a - b) / (a + b) * ((r.null.1 + r.null.2) / 2))
        / (2 * tickRatio a b / (a + b))
    field_simp
    ring

/-- ★★ **The interval between two events is the same for both observers, once the ticks are
compared**: the product of the differences of the two counts is multiplied by `a b`, the square
of the tick ratio. -/
theorem interval_related {a b c d : ℝ} {r s r' s' : RadarRecord}
    (hr : r'.null = nullMap a b c d r.null) (hs : s'.null = nullMap a b c d s.null) :
    (s'.null.1 - r'.null.1) * (s'.null.2 - r'.null.2)
      = a * b * ((s.null.1 - r.null.1) * (s.null.2 - r.null.2)) := by
  rw [hr, hs]
  simp only [nullMap]
  ring

/-! ### Two logs: the transformation from two events, and every other event as a test -/

section Logs

variable {ι ι' : Type*} {a b c d : ℝ} {L : ObserverLog ι} {L' : ObserverLog ι'} {σ : ι ≃ ι'}

/-- ★★★ **Fit on two events, predict the rest.** From the two observers' records of two
events with different outgoing counts and different incoming counts: the fitted scales are
the scales, and the other observer's two counts of **every** event are the predicted ones. -/
theorem LogsRelated.fit_and_predict (h : LogsRelated a b c d L L' σ) {i₁ i₂ : ι}
    (hU : (L i₁).null.1 ≠ (L i₂).null.1) (hW : (L i₁).null.2 ≠ (L i₂).null.2) :
    fitScale (L i₁).null.1 (L i₂).null.1 (L' (σ i₁)).null.1 (L' (σ i₂)).null.1 = a
      ∧ fitScale (L i₁).null.2 (L i₂).null.2 (L' (σ i₁)).null.2 (L' (σ i₂)).null.2 = b
      ∧ ∀ j, (L' (σ j)).null
        = (predictCount (L i₁).null.1 (L i₂).null.1 (L' (σ i₁)).null.1 (L' (σ i₂)).null.1
            (L j).null.1,
          predictCount (L i₁).null.2 (L i₂).null.2 (L' (σ i₁)).null.2 (L' (σ i₂)).null.2
            (L j).null.2) := by
  have e1 : ∀ i, (L' (σ i)).null.1 = a * (L i).null.1 + c := fun i => by rw [h i]; rfl
  have e2 : ∀ i, (L' (σ i)).null.2 = b * (L i).null.2 + d := fun i => by rw [h i]; rfl
  refine ⟨by rw [e1, e1]; exact fitScale_exact hU, by rw [e2, e2]; exact fitScale_exact hW,
    fun j => Prod.ext ?_ ?_⟩
  · show (L' (σ j)).null.1 = predictCount _ _ _ _ _
    rw [e1 i₁, e1 i₂, predictCount_exact hU, e1 j]
  · show (L' (σ j)).null.2 = predictCount _ _ _ _ _
    rw [e2 i₁, e2 i₂, predictCount_exact hW, e2 j]

/-- ★★ **The transformation is unique**: two relations of the same logs through the same
matching, with two events of different outgoing and different incoming counts, have the same
scales and the same shifts. -/
theorem LogsRelated.params_unique {a₂ b₂ c₂ d₂ : ℝ} (h : LogsRelated a b c d L L' σ)
    (h₂ : LogsRelated a₂ b₂ c₂ d₂ L L' σ) {i₁ i₂ : ι} (hU : (L i₁).null.1 ≠ (L i₂).null.1)
    (hW : (L i₁).null.2 ≠ (L i₂).null.2) : a = a₂ ∧ b = b₂ ∧ c = c₂ ∧ d = d₂ := by
  obtain ⟨ha, hb, -⟩ := h.fit_and_predict hU hW
  obtain ⟨ha₂, hb₂, -⟩ := h₂.fit_and_predict hU hW
  have hab : a = a₂ := ha.symm.trans ha₂
  have hbb : b = b₂ := hb.symm.trans hb₂
  have e1 : (L' (σ i₁)).null.1 = a * (L i₁).null.1 + c := by rw [h i₁]; rfl
  have e1' : (L' (σ i₁)).null.1 = a₂ * (L i₁).null.1 + c₂ := by rw [h₂ i₁]; rfl
  have e2 : (L' (σ i₁)).null.2 = b * (L i₁).null.2 + d := by rw [h i₁]; rfl
  have e2' : (L' (σ i₁)).null.2 = b₂ * (L i₁).null.2 + d₂ := by rw [h₂ i₁]; rfl
  refine ⟨hab, hbb, ?_, ?_⟩
  · rw [← hab] at e1'
    linarith
  · rw [← hbb] at e2'
    linarith

end Logs

/-! ### The comparison: two inertial observers of latent events -/

/-- The first scale for a moving observer: `(1 + v)/√(1 − v²)` times the ratio of the ticks. -/
def latentScaleOut (v τ τ' : ℝ) : ℝ := (1 + v) / Real.sqrt (1 - v ^ 2 / 1 ^ 2) * (τ / τ')

/-- The second scale: `(1 − v)/√(1 − v²)` times the ratio of the ticks. -/
def latentScaleIn (v τ τ' : ℝ) : ℝ := (1 - v) / Real.sqrt (1 - v ^ 2 / 1 ^ 2) * (τ / τ')

/-- ★★★ **The comparison.** An observer at rest with tick `τ` and an observer of velocity `v`
with tick `τ'`, whose counts start at the latent event `o`, hold records of every latent event
`p` whose two counts are related by the two scales and two shifts. The latent coordinates
occur in this statement and its corollaries only. -/
theorem latent_null_related {v τ τ' : ℝ} (hv : |v| < 1) (hτ : τ ≠ 0) (o p : ℝ × ℝ) :
    (latentRecord τ' (lorentzBoost 1 v (p - o))).null
      = nullMap (latentScaleOut v τ τ') (latentScaleIn v τ τ')
          (-((1 + v) / Real.sqrt (1 - v ^ 2 / 1 ^ 2) * ((o.1 - o.2) / τ')))
          (-((1 - v) / Real.sqrt (1 - v ^ 2 / 1 ^ 2) * ((o.1 + o.2) / τ')))
          (latentRecord τ p).null := by
  have hs : Real.sqrt (1 - v ^ 2 / 1 ^ 2) ≠ 0 :=
    (sqrt_one_sub_pos (c := 1) (by simpa using hv)).ne'
  rw [latentRecord_null, latentRecord_null]
  unfold lorentzBoost nullMap latentScaleOut latentScaleIn
  simp only [Prod.fst_sub, Prod.snd_sub]
  obtain ⟨s, hsdef⟩ : ∃ s : ℝ, s = Real.sqrt (1 - v ^ 2 / 1 ^ 2) := ⟨_, rfl⟩
  rw [← hsdef] at hs ⊢
  rw [Prod.mk.injEq]
  constructor
  · field_simp
    ring
  · field_simp
    ring

/-- ★★★ **The velocity read from records is the velocity**, and **the tick ratio read from
records is the ratio of the ticks** (the comparison for tasks 5 and 7). -/
theorem latent_velocity_and_ticks {v τ τ' : ℝ} (hv : |v| < 1) (hτ : 0 < τ) (hτ' : 0 < τ') :
    relVelocity (latentScaleOut v τ τ') (latentScaleIn v τ τ') = v
      ∧ tickRatio (latentScaleOut v τ τ') (latentScaleIn v τ τ') = τ / τ' := by
  have hs := sqrt_one_sub_pos (c := 1) (v := v) (by simpa using hv)
  have hsq : Real.sqrt (1 - v ^ 2 / 1 ^ 2) ^ 2 = 1 - v ^ 2 := by
    rw [Real.sq_sqrt (by
      have := abs_lt.1 hv
      have : v ^ 2 < 1 := by nlinarith
      simp only [one_pow, div_one]
      linarith)]
    simp
  have hr : 0 < τ / τ' := div_pos hτ hτ'
  unfold relVelocity tickRatio latentScaleOut latentScaleIn
  obtain ⟨s, hsdef⟩ : ∃ s : ℝ, s = Real.sqrt (1 - v ^ 2 / 1 ^ 2) := ⟨_, rfl⟩
  obtain ⟨r, hrdef⟩ : ∃ r : ℝ, r = τ / τ' := ⟨_, rfl⟩
  rw [← hsdef] at hs hsq ⊢
  rw [← hrdef] at hr ⊢
  have hs0 : s ≠ 0 := hs.ne'
  constructor
  · field_simp
    ring
  · have e : (1 + v) / s * r * ((1 - v) / s * r) = r ^ 2 := by
      have h1 : (1 + v) * (1 - v) = s ^ 2 := by rw [hsq]; ring
      have e1 : (1 + v) / s * r * ((1 - v) / s * r) = (1 + v) * (1 - v) / s ^ 2 * r ^ 2 := by
        field_simp
      rw [e1, h1, div_self (pow_ne_zero 2 hs0), one_mul]
    rw [e]
    exact Real.sqrt_sq hr.le

/-! ### Robustness, and a family with vanishing relative error -/

/-- ★★★ **The prediction with errors.** The first observer's counts are read within `δ` and the
second's within `δ'` of counts that are related by `u ↦ a u + c`. Then the second observer's
count of a third event, predicted from the readings of two events, is within
`(2δ' + 2aδ)(1 + |û − û₁| / |û₂ − û₁|)` of its reading. -/
theorem abs_predictCount_sub_le {a c δ δ' u₁ u₂ u û₁ û₂ û v₁ v₂ v : ℝ} (ha : 0 ≤ a)
    (h1 : |û₁ - u₁| ≤ δ) (h2 : |û₂ - u₂| ≤ δ) (h3 : |û - u| ≤ δ)
    (k1 : |v₁ - (a * u₁ + c)| ≤ δ') (k2 : |v₂ - (a * u₂ + c)| ≤ δ')
    (k3 : |v - (a * u + c)| ≤ δ') (hne : û₁ ≠ û₂) :
    |predictCount û₁ û₂ v₁ v₂ û - v|
      ≤ (2 * δ' + 2 * a * δ) * (1 + |û - û₁| / |û₂ - û₁|) := by
  have hD : û₂ - û₁ ≠ 0 := sub_ne_zero.2 (Ne.symm hne)
  have hDpos : 0 < |û₂ - û₁| := abs_pos.2 hD
  -- the two error terms
  have hA : |(v₁ - (a * u₁ + c)) - (v - (a * u + c)) + a * ((û - u) - (û₁ - u₁))|
      ≤ 2 * δ' + 2 * a * δ := by
    have e1 := abs_add_le ((v₁ - (a * u₁ + c)) - (v - (a * u + c))) (a * ((û - u) - (û₁ - u₁)))
    have e2 := abs_sub (v₁ - (a * u₁ + c)) (v - (a * u + c))
    have e3 : |a * ((û - u) - (û₁ - u₁))| ≤ a * (2 * δ) := by
      rw [abs_mul, abs_of_nonneg ha]
      exact mul_le_mul_of_nonneg_left ((abs_sub _ _).trans (by linarith)) ha
    linarith
  have hB : |(v₂ - (a * u₂ + c)) - (v₁ - (a * u₁ + c)) - a * ((û₂ - u₂) - (û₁ - u₁))|
      ≤ 2 * δ' + 2 * a * δ := by
    have e1 := abs_sub ((v₂ - (a * u₂ + c)) - (v₁ - (a * u₁ + c))) (a * ((û₂ - u₂) - (û₁ - u₁)))
    have e2 := abs_sub (v₂ - (a * u₂ + c)) (v₁ - (a * u₁ + c))
    have e3 : |a * ((û₂ - u₂) - (û₁ - u₁))| ≤ a * (2 * δ) := by
      rw [abs_mul, abs_of_nonneg ha]
      exact mul_le_mul_of_nonneg_left ((abs_sub _ _).trans (by linarith)) ha
    linarith
  have key : predictCount û₁ û₂ v₁ v₂ û - v
      = ((v₁ - (a * u₁ + c)) - (v - (a * u + c)) + a * ((û - u) - (û₁ - u₁)))
        + ((v₂ - (a * u₂ + c)) - (v₁ - (a * u₁ + c)) - a * ((û₂ - u₂) - (û₁ - u₁)))
          * ((û - û₁) / (û₂ - û₁)) := by
    unfold predictCount fitScale
    field_simp
    ring
  rw [key]
  have hratio : |(û - û₁) / (û₂ - û₁)| = |û - û₁| / |û₂ - û₁| := abs_div _ _
  have hr0 : 0 ≤ |û - û₁| / |û₂ - û₁| := div_nonneg (abs_nonneg _) hDpos.le
  calc |((v₁ - (a * u₁ + c)) - (v - (a * u + c)) + a * ((û - u) - (û₁ - u₁)))
        + ((v₂ - (a * u₂ + c)) - (v₁ - (a * u₁ + c)) - a * ((û₂ - u₂) - (û₁ - u₁)))
          * ((û - û₁) / (û₂ - û₁))|
      ≤ |(v₁ - (a * u₁ + c)) - (v - (a * u + c)) + a * ((û - u) - (û₁ - u₁))|
        + |((v₂ - (a * u₂ + c)) - (v₁ - (a * u₁ + c)) - a * ((û₂ - u₂) - (û₁ - u₁)))
          * ((û - û₁) / (û₂ - û₁))| := abs_add_le _ _
    _ ≤ (2 * δ' + 2 * a * δ) + (2 * δ' + 2 * a * δ) * (|û - û₁| / |û₂ - û₁|) := by
        rw [abs_mul, hratio]
        exact add_le_add hA (mul_le_mul_of_nonneg_right hB hr0)
    _ = (2 * δ' + 2 * a * δ) * (1 + |û - û₁| / |û₂ - û₁|) := by ring

/-- ★★★ **A family with vanishing relative error.** The configuration is scaled by `N`: the
true counts are `N w₁`, `N w₂`, `N w` with `w₁ ≠ w₂`, and every reading is within `δ`
(first observer) or `δ'` (second) of its count. For `N |w₂ − w₁| ≥ 4δ` the prediction is
within the fixed number `(2δ' + 2aδ)(2 + 2|w − w₁| / |w₂ − w₁|)` of the reading, so the error
over the size `N` of the configuration tends to `0`. -/
theorem abs_predictCount_sub_le_scaled {a c δ δ' w₁ w₂ w N û₁ û₂ û v₁ v₂ v : ℝ} (ha : 0 ≤ a)
    (hδ : 0 ≤ δ) (hδ' : 0 ≤ δ') (hw : w₁ ≠ w₂) (hN : 4 * δ ≤ N * |w₂ - w₁|) (hN0 : 0 < N)
    (h1 : |û₁ - N * w₁| ≤ δ) (h2 : |û₂ - N * w₂| ≤ δ) (h3 : |û - N * w| ≤ δ)
    (k1 : |v₁ - (a * (N * w₁) + c)| ≤ δ') (k2 : |v₂ - (a * (N * w₂) + c)| ≤ δ')
    (k3 : |v - (a * (N * w) + c)| ≤ δ') :
    |predictCount û₁ û₂ v₁ v₂ û - v|
      ≤ (2 * δ' + 2 * a * δ) * (2 + 2 * |w - w₁| / |w₂ - w₁|) := by
  have hwpos : 0 < |w₂ - w₁| := abs_pos.2 (sub_ne_zero.2 (Ne.symm hw))
  have hgap : N * |w₂ - w₁| - 2 * δ ≤ |û₂ - û₁| := by
    have e : N * w₂ - N * w₁ = (û₂ - û₁) - ((û₂ - N * w₂) - (û₁ - N * w₁)) := by ring
    have e1 : |N * w₂ - N * w₁| = N * |w₂ - w₁| := by
      rw [← mul_sub, abs_mul, abs_of_pos hN0]
    have e2 := abs_sub (û₂ - û₁) ((û₂ - N * w₂) - (û₁ - N * w₁))
    have e3 := abs_sub (û₂ - N * w₂) (û₁ - N * w₁)
    rw [← e, e1] at e2
    linarith
  have hD : 0 < |û₂ - û₁| := by nlinarith
  have hne : û₁ ≠ û₂ := fun e => by
    rw [e, sub_self, abs_zero] at hD
    exact lt_irrefl _ hD
  have hnum : |û - û₁| ≤ N * |w - w₁| + 2 * δ := by
    have e : û - û₁ = (N * w - N * w₁) + ((û - N * w) - (û₁ - N * w₁)) := by ring
    have e1 : |N * w - N * w₁| = N * |w - w₁| := by
      rw [← mul_sub, abs_mul, abs_of_pos hN0]
    have e2 := abs_add_le (N * w - N * w₁) ((û - N * w) - (û₁ - N * w₁))
    have e3 := abs_sub (û - N * w) (û₁ - N * w₁)
    rw [← e, e1] at e2
    linarith
  have hratio : |û - û₁| / |û₂ - û₁| ≤ 1 + 2 * |w - w₁| / |w₂ - w₁| := by
    rw [div_le_iff₀ hD]
    have hx : 0 ≤ |w - w₁| := abs_nonneg _
    have hhalf : N * |w₂ - w₁| / 2 ≤ |û₂ - û₁| := by linarith
    have e : (1 + 2 * |w - w₁| / |w₂ - w₁|) * (N * |w₂ - w₁| / 2)
        = N * |w₂ - w₁| / 2 + N * |w - w₁| := by
      field_simp
    have hmono : (1 + 2 * |w - w₁| / |w₂ - w₁|) * (N * |w₂ - w₁| / 2)
        ≤ (1 + 2 * |w - w₁| / |w₂ - w₁|) * |û₂ - û₁| :=
      mul_le_mul_of_nonneg_left hhalf (by positivity)
    rw [e] at hmono
    linarith
  have hE : 0 ≤ 2 * δ' + 2 * a * δ := by positivity
  refine (abs_predictCount_sub_le ha h1 h2 h3 k1 k2 k3 hne).trans ?_
  have := mul_le_mul_of_nonneg_left hratio hE
  linarith

/-- ★★ The relative error of the family tends to `0`. -/
theorem tendsto_scaled_relative_error (C : ℝ) :
    Tendsto (fun N : ℕ => C / (N : ℝ)) atTop (𝓝 0) :=
  tendsto_const_div_atTop_nhds_zero_nat C

end CSD.RecordLayer

end
