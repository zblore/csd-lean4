/-
Copyright (c) 2026 Zayn Blore. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zayn Blore
-/
module

public import CsdLean4.RecordLayer.RecordCoordinateReconstruction

/-!
# Which signal is the right unit, and which observers have one transformation

**Category:** 7-SigmaLayer (the record layer). BACKLOG #447, RS8 ("Operational reconstruction of
coordinates"), the fourth item owed after the first landing: the limiting speed in place of the
signal's speed, and observers that are not inertial. Obligation UO-32 at the level of records.
No assumption of the plan is used: this module has no arena.

`RecordLayer/RecordCoordinateReconstruction.lean` takes the signal's speed as the unit and
assumes the observers inertial. Both are examined here, against a latent model that is used in
comparison only.

**A signal slower than the limiting speed.** The latent model: a medium in which signals have
the speed `u` in both directions; the limiting speed is `1`; a clock of velocity `v` in the
medium keeps the proper time of the limiting speed, `√(1 − v²)` of the medium's time.

* `mediumNull`, `mediumRecord`, ★ `mediumNull_worldline` — the two counts an observer of
  velocity `v` holds of an event, derived from where its line meets the two signals;
* ★★★ `medium_related` — **the two logs are still related by two scales**, for every signal
  speed. So the reconstruction of `RecordLayer/SharedObserverGeometry.lean` goes through with
  any signal, and gives a Lorentz geometry of invariant speed `u`;
* ★★ `medium_velocity` — the velocity read is `v/u`: the velocity in units of the signal;
* ★★★ `medium_scales_mul`, ★★★ `medium_tickRatio_eq_iff` — **the tick ratio read is the ratio of
  the ticks exactly when the signal has the limiting speed** (for `v ≠ 0`). Two clocks of one
  construction in relative motion are found to tick alike by the exchange of records if and
  only if the signal used is at the limiting speed. That is a test of the unit made of records.

**Observers that are not inertial.** For any two observers each count of one is an increasing
function of the same count of the other (`MonoRelated`), which gives identity and the causal
character of pairs (`RecordLayer/RecordEventIdentity.lean`). One transformation fitted on two
events needs more:

* `accelCount`, ★ `accelPoint_null` — a uniformly accelerated observer's outgoing count of an
  event with outgoing count `U < 0` at the inertial observer is `−log(−U)`;
* ★ `accelCount_strictMonoOn` — it is increasing, so identity and causal character hold;
* ★★★ `accelerated_not_affine` — **it is not one rescaling**: fitted on the events with `U = −1`
  and `U = −2`, the prediction for `U = −4` is `−3 log 2` and the count is `−2 log 2`;
* `accelRecord`, ★★★ `accelRecord_inverse`, ★★ `accelRecord_chart_injective`,
  ★★ `accelRecord_interval` — **the accelerated observer's chart**: its radar time `τ` and
  radar distance `ρ` of an event of its wedge satisfy `t = e^ρ sinh τ`, `x = e^ρ cosh τ`; two
  events with one chart are one event; and `x² − t² = e^{2ρ}`, so its chart shows the flat
  geometry times a factor that depends on the distance.

## Exact scope

* **`1 + 1`, comparison with a latent model.** The medium, the speed `u`, the velocity `v` and
  the limiting speed occur in the comparison theorems only.
* **The test needs clocks known to be of one construction.** Without that, the tick ratio read
  is a number with nothing to compare it to, and every signal gives a consistent geometry.
* **Nothing is said about which carrier of an arena is at the limiting speed**; that is UO-32
  on the arenas (`RecordLayer/TwoGroupsLimitingSpeed.lean`).
* **One accelerated observer**, of unit acceleration, and the events of its wedge. Its chart
  is compared with the latent coordinates; no second accelerated observer and no transformation
  between two such charts is treated.

References: `specs/BACKLOG.md` #447 (RS8); `specs/unified-record-spacetime-plan.md` (UO-28, UO-32,
§9.7); `RecordLayer/RecordCoordinateReconstruction.lean` (`relVelocity`, `tickRatio`,
`predictCount`); `RecordLayer/RecordEventIdentity.lean` (`MonoRelated.apply_eq_iff`,
`MonoRelated.interval_pos_iff`); `RecordLayer/TwoGroupsLimitingSpeed.lean`;
`specs/future-work.md`.
-/

@[expose] public section

noncomputable section

namespace CSD.RecordLayer

/-! ### A signal of any speed in a medium -/

/-- The two signal coordinates of an event in the medium, for signals of speed `u`. -/
def mediumNull (u : ℝ) (p : ℝ × ℝ) : ℝ × ℝ := (p.1 - p.2 / u, p.1 + p.2 / u)

/-- ★ **Where a moving clock meets the two signals.** The point of the line of velocity `v` at
the proper time `s` has the signal coordinates `s (1 − v/u)/√(1 − v²)` and
`s (1 + v/u)/√(1 − v²)`. -/
theorem mediumNull_worldline (u v s : ℝ) :
    mediumNull u (s / Real.sqrt (1 - v ^ 2), v * s / Real.sqrt (1 - v ^ 2))
      = (s * (1 - v / u) / Real.sqrt (1 - v ^ 2), s * (1 + v / u) / Real.sqrt (1 - v ^ 2)) := by
  unfold mediumNull
  refine Prod.ext ?_ ?_
  · show s / Real.sqrt (1 - v ^ 2) - v * s / Real.sqrt (1 - v ^ 2) / u = _
    ring
  · show s / Real.sqrt (1 - v ^ 2) + v * s / Real.sqrt (1 - v ^ 2) / u = _
    ring

/-- **The record that an observer of velocity `v` in the medium, with tick `τ'`, holds of the
event `p`**: its proper times, over the tick, at which its line meets the two signals through
`p` (by `mediumNull_worldline`). -/
def mediumRecord (u v τ' : ℝ) (p : ℝ × ℝ) : RadarRecord :=
  ⟨(mediumNull u p).1 * Real.sqrt (1 - v ^ 2) / ((1 - v / u) * τ'),
    (mediumNull u p).2 * Real.sqrt (1 - v ^ 2) / ((1 + v / u) * τ'), true⟩

/-- The first scale in the medium. -/
def mediumScaleOut (u v τ τ' : ℝ) : ℝ := τ / τ' * Real.sqrt (1 - v ^ 2) / (1 - v / u)

/-- The second scale in the medium. -/
def mediumScaleIn (u v τ τ' : ℝ) : ℝ := τ / τ' * Real.sqrt (1 - v ^ 2) / (1 + v / u)

/-- ★★★ **For every signal speed the two logs are related by two scales.** -/
theorem medium_related {u v τ τ' : ℝ} (hτ : τ ≠ 0) (hτ' : τ' ≠ 0) (h1 : 1 - v / u ≠ 0)
    (h2 : 1 + v / u ≠ 0) (p : ℝ × ℝ) :
    (mediumRecord u v τ' p).null
      = nullMap (mediumScaleOut u v τ τ') (mediumScaleIn u v τ τ') 0 0
        (mediumRecord u 0 τ p).null := by
  show ((mediumNull u p).1 * Real.sqrt (1 - v ^ 2) / ((1 - v / u) * τ'),
      (mediumNull u p).2 * Real.sqrt (1 - v ^ 2) / ((1 + v / u) * τ'))
    = (mediumScaleOut u v τ τ'
          * ((mediumNull u p).1 * Real.sqrt (1 - (0 : ℝ) ^ 2) / ((1 - 0 / u) * τ)) + 0,
        mediumScaleIn u v τ τ'
          * ((mediumNull u p).2 * Real.sqrt (1 - (0 : ℝ) ^ 2) / ((1 + 0 / u) * τ)) + 0)
  unfold mediumScaleOut mediumScaleIn
  rw [Prod.mk.injEq]
  constructor <;> simp <;> field_simp

/-- ★★ **The velocity read is the velocity in units of the signal.** -/
theorem medium_velocity {u v τ τ' : ℝ} (hτ : 0 < τ) (hτ' : 0 < τ') (hv : |v| < 1)
    (h1 : 0 < 1 - v / u) (h2 : 0 < 1 + v / u) :
    relVelocity (mediumScaleOut u v τ τ') (mediumScaleIn u v τ τ') = v / u := by
  have hs : 0 < Real.sqrt (1 - v ^ 2) := Real.sqrt_pos.2 (by nlinarith [sq_abs v, abs_nonneg v])
  unfold relVelocity mediumScaleOut mediumScaleIn
  obtain ⟨s, hsdef⟩ : ∃ s : ℝ, s = Real.sqrt (1 - v ^ 2) := ⟨_, rfl⟩
  obtain ⟨q, hqdef⟩ : ∃ q : ℝ, q = v / u := ⟨_, rfl⟩
  rw [← hsdef] at hs ⊢
  rw [← hqdef] at h1 h2 ⊢
  have h1' := h1.ne'
  have h2' := h2.ne'
  have hτ0 := hτ.ne'
  have hτ'0 := hτ'.ne'
  have hs0 := hs.ne'
  field_simp
  ring

/-- ★★★ **The product of the two scales**: the square of the ratio of the ticks, times
`(1 − v²)/(1 − v²/u²)`. -/
theorem medium_scales_mul {u v τ τ' : ℝ} (hτ' : τ' ≠ 0) (hv : |v| < 1) (h1 : 1 - v / u ≠ 0)
    (h2 : 1 + v / u ≠ 0) :
    mediumScaleOut u v τ τ' * mediumScaleIn u v τ τ'
      = (τ / τ') ^ 2 * ((1 - v ^ 2) / ((1 - v / u) * (1 + v / u))) := by
  have hsq : Real.sqrt (1 - v ^ 2) ^ 2 = 1 - v ^ 2 :=
    Real.sq_sqrt (by nlinarith [sq_abs v, abs_nonneg v])
  unfold mediumScaleOut mediumScaleIn
  obtain ⟨s, hsdef⟩ : ∃ s : ℝ, s = Real.sqrt (1 - v ^ 2) := ⟨_, rfl⟩
  rw [← hsdef] at hsq ⊢
  rw [← hsq]
  field_simp

/-- ★★★ **A test of the unit made of records.** For a moving observer (`v ≠ 0`) and a signal of
speed `0 < u`, with `|v| < u` and `|v| < 1`: the tick ratio read from the records is the ratio
of the ticks **if and only if** `u = 1`, the limiting speed. -/
theorem medium_tickRatio_eq_iff {u v τ τ' : ℝ} (hτ : 0 < τ) (hτ' : 0 < τ') (hu : 0 < u)
    (hv : |v| < 1) (hvu : |v| < u) (hv0 : v ≠ 0) :
    tickRatio (mediumScaleOut u v τ τ') (mediumScaleIn u v τ τ') = τ / τ' ↔ u = 1 := by
  have hr : 0 < τ / τ' := div_pos hτ hτ'
  have hq : |v / u| < 1 := by
    rw [abs_div, abs_of_pos hu, div_lt_one hu]
    exact hvu
  have hq' := abs_lt.1 hq
  have h1 : 0 < 1 - v / u := by linarith
  have h2 : 0 < 1 + v / u := by linarith
  have hprod := medium_scales_mul (τ := τ) hτ'.ne' hv h1.ne' h2.ne'
  have hv2 : 0 < 1 - v ^ 2 := by nlinarith [sq_abs v, abs_nonneg v]
  have hden : 0 < (1 - v / u) * (1 + v / u) := mul_pos h1 h2
  have hfac : 0 < (1 - v ^ 2) / ((1 - v / u) * (1 + v / u)) := div_pos hv2 hden
  have hpos : 0 ≤ mediumScaleOut u v τ τ' * mediumScaleIn u v τ τ' := by
    rw [hprod]
    positivity
  have hiff : tickRatio (mediumScaleOut u v τ τ') (mediumScaleIn u v τ τ') = τ / τ'
      ↔ mediumScaleOut u v τ τ' * mediumScaleIn u v τ τ' = (τ / τ') ^ 2 := by
    unfold tickRatio
    constructor
    · intro h
      rw [← h, Real.sq_sqrt hpos]
    · intro h
      rw [h, Real.sqrt_sq hr.le]
  rw [hiff, hprod]
  have hr2 : (τ / τ') ^ 2 ≠ 0 := pow_ne_zero 2 hr.ne'
  have hvsq : v ^ 2 ≠ 0 := pow_ne_zero 2 hv0
  constructor
  · intro h
    have h' : (1 - v ^ 2) / ((1 - v / u) * (1 + v / u)) = 1 := by
      have := mul_left_cancel₀ hr2 (h.trans (mul_one _).symm)
      exact this
    rw [div_eq_one_iff_eq hden.ne'] at h'
    have e : (1 - v / u) * (1 + v / u) = 1 - v ^ 2 / u ^ 2 := by
      field_simp
      ring
    rw [e] at h'
    have h3 : v ^ 2 / u ^ 2 = v ^ 2 := by linarith
    have h4 : u ^ 2 = 1 := by
      have hu2 : u ^ 2 ≠ 0 := pow_ne_zero 2 hu.ne'
      rw [div_eq_iff hu2] at h3
      have : v ^ 2 * 1 = v ^ 2 * u ^ 2 := by linarith
      exact (mul_left_cancel₀ hvsq this).symm
    nlinarith
  · rintro rfl
    have e : (1 - v ^ 2) / ((1 - v / 1) * (1 + v / 1)) = 1 := by
      rw [div_eq_one_iff_eq (by simpa using hden.ne')]
      ring
    rw [e, mul_one]

/-! ### A uniformly accelerated observer -/

/-- The point of the uniformly accelerated line at its proper time `s`: `(sinh s, cosh s)`. -/
def accelPoint (s : ℝ) : ℝ × ℝ := (Real.sinh s, Real.cosh s)

/-- ★ Its two signal coordinates are `−e^{−s}` and `e^{s}`. -/
theorem accelPoint_null (s : ℝ) :
    ((accelPoint s).1 - (accelPoint s).2, (accelPoint s).1 + (accelPoint s).2)
      = (-Real.exp (-s), Real.exp s) := by
  unfold accelPoint
  refine Prod.ext ?_ ?_
  · show Real.sinh s - Real.cosh s = -Real.exp (-s)
    rw [← Real.cosh_sub_sinh]
    ring
  · show Real.sinh s + Real.cosh s = Real.exp s
    rw [← Real.cosh_add_sinh]
    ring

/-- **The accelerated observer's outgoing count** of an event whose outgoing count at the
inertial observer is `U < 0`: the proper time `s` with `−e^{−s} = U`. -/
def accelCount (U : ℝ) : ℝ := -Real.log (-U)

theorem accelCount_spec {U : ℝ} (hU : U < 0) : -Real.exp (-(accelCount U)) = U := by
  unfold accelCount
  rw [neg_neg, Real.exp_log (by linarith)]
  ring

/-- ★ The accelerated observer's count is an increasing function of the inertial one's. -/
theorem accelCount_strictMonoOn : StrictMonoOn accelCount (Set.Iio 0) := fun U hU V hV hUV => by
  unfold accelCount
  have hU' : U < 0 := hU
  have hV' : V < 0 := hV
  have := Real.log_lt_log (by linarith : 0 < -V) (by linarith : -V < -U)
  linarith

/-- ★★★ **An accelerated observer's counts are not one rescaling of an inertial observer's.**
Fitted on the events with outgoing counts `−1` and `−2`, the prediction for `−4` is
`−3 log 2`; the count is `−2 log 2`. -/
theorem accelerated_not_affine :
    predictCount (-1) (-2) (accelCount (-1)) (accelCount (-2)) (-4) ≠ accelCount (-4) := by
  have hlog : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have h4 : Real.log 4 = 2 * Real.log 2 := by
    rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.log_pow]
    norm_num
  unfold predictCount fitScale accelCount
  rw [show -(-1 : ℝ) = 1 by norm_num, show -(-2 : ℝ) = 2 by norm_num,
    show -(-4 : ℝ) = 4 by norm_num, Real.log_one, h4]
  intro h
  have e : -(0 : ℝ) + (-Real.log 2 - -(0 : ℝ)) / (-2 - -1) * (-4 - -1) = -(3 * Real.log 2) := by
    ring
  rw [e] at h
  linarith

/-! ### The accelerated observer's chart -/

/-- **The record that the uniformly accelerated observer holds of the event whose two signal
coordinates at the inertial observer are `n = (U, W)`**, for `U < 0 < W`: its proper times at
which its line meets the two signals (`accelPoint_null`). -/
def accelRecord (n : ℝ × ℝ) : RadarRecord := ⟨-Real.log (-n.1), Real.log n.2, true⟩

/-- ★★★ **The accelerated observer's radar chart is a chart of its wedge.** For a latent event
`(t, x)` with `t − x < 0 < t + x`, its radar time `τ` and radar distance `ρ`, both functions
of its two counts, satisfy `t = e^ρ sinh τ` and `x = e^ρ cosh τ`. -/
theorem accelRecord_inverse {t x : ℝ} (hU : t - x < 0) (hW : 0 < t + x) :
    t = Real.exp (accelRecord (t - x, t + x)).dist
        * Real.sinh (accelRecord (t - x, t + x)).time
      ∧ x = Real.exp (accelRecord (t - x, t + x)).dist
        * Real.cosh (accelRecord (t - x, t + x)).time := by
  obtain ⟨d, hd⟩ : ∃ d : ℝ, d = (accelRecord (t - x, t + x)).dist := ⟨_, rfl⟩
  obtain ⟨s, hs⟩ : ∃ s : ℝ, s = (accelRecord (t - x, t + x)).time := ⟨_, rfl⟩
  have e1 : d + s = Real.log (t + x) := by
    rw [hd, hs]
    show (Real.log (t + x) - -Real.log (-(t - x))) / 2
      + (-Real.log (-(t - x)) + Real.log (t + x)) / 2 = _
    ring
  have e2 : d + -s = Real.log (-(t - x)) := by
    rw [hd, hs]
    show (Real.log (t + x) - -Real.log (-(t - x))) / 2
      + -((-Real.log (-(t - x)) + Real.log (t + x)) / 2) = _
    ring
  have h1 : Real.exp d * Real.exp s = t + x := by
    rw [← Real.exp_add, e1, Real.exp_log hW]
  have h2 : Real.exp d * Real.exp (-s) = -(t - x) := by
    rw [← Real.exp_add, e2, Real.exp_log (by linarith)]
  rw [← hd, ← hs, Real.sinh_eq, Real.cosh_eq]
  constructor <;> linarith

/-- ★★ **Two events of the wedge with the same accelerated chart are the same event.** -/
theorem accelRecord_chart_injective {t x t' x' : ℝ} (hU : t - x < 0) (hW : 0 < t + x)
    (hU' : t' - x' < 0) (hW' : 0 < t' + x')
    (h : (accelRecord (t - x, t + x)).time = (accelRecord (t' - x', t' + x')).time
      ∧ (accelRecord (t - x, t + x)).dist = (accelRecord (t' - x', t' + x')).dist) :
    t = t' ∧ x = x' := by
  obtain ⟨a1, a2⟩ := accelRecord_inverse hU hW
  obtain ⟨b1, b2⟩ := accelRecord_inverse hU' hW'
  rw [h.1, h.2] at a1 a2
  exact ⟨a1.trans b1.symm, a2.trans b2.symm⟩

/-- ★★ **The interval from the accelerated observer's origin of the wedge** is the exponential of
twice its radar distance: `x² − t² = e^{2ρ}`. In its chart the geometry is the flat one times
the factor `e^{2ρ}`. -/
theorem accelRecord_interval {t x : ℝ} (hU : t - x < 0) (hW : 0 < t + x) :
    x ^ 2 - t ^ 2 = Real.exp (2 * (accelRecord (t - x, t + x)).dist) := by
  have e : 2 * (accelRecord (t - x, t + x)).dist = Real.log (t + x) + Real.log (-(t - x)) := by
    show 2 * ((Real.log (t + x) - -Real.log (-(t - x))) / 2) = _
    ring
  rw [e, Real.exp_add, Real.exp_log hW, Real.exp_log (by linarith)]
  ring

end CSD.RecordLayer

end
