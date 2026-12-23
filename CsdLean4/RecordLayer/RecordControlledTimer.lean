/-
Copyright (c) 2026 Zayn Blore. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zayn Blore
-/
module

public import CsdLean4.RecordLayer.RecordTransmission
public import CsdLean4.RecordLayer.TickCountLaw

/-!
# The received record controls a later operation: a timer stopped by the detector's record

**Category:** 7-SigmaLayer (the record layer). BACKLOG #445, RS5 ("Operational information
transfer"), task 9, and item (a) of "Owed for RS5".

`RecordLayer/RecordTransmission.lean` shows a record arriving at the receiver's detector in
one of two runs and not in the other. The stamp of #437 is driven by the clock's quadrature
through a window of the detector's angle, and its bounds in the two runs overlap, so it does
not show that the record controls anything. Holding the stamp longer does not help on that
arena: the detector's pointer goes on turning while the return carrier is on the far half of
its ring, and the window opens again.

Here the third pointer is a **timer**: it is driven by the constant observable `1` through
the same window of the detector's angle, the term of UA-20 with the carrier's observable
replaced by `1`. While the detector rests the timer advances at a fixed rate; once the
detector has displayed, the drive is zero. Its drive has one sign, so its displacement only
grows and its count is given exactly by `isTickCount_pointer`.

## The general statements (any arena with a detector and a third pointer)

* `windowObs_nonneg`, ★ `monotone_stampShift_of_nonneg`, `stampShift_at_zero` — with a window
  and an observable that are not negative, the third pointer's displacement does not decrease,
  from every start whose profile slope is not negative;
* ★★ `timer_isTickCount` — the third pointer's count at `t`, from every such start, is
  `(tickIndices (1/6) (1/3) (rep z.2.1) (stampShift z t)).card`;
* `card_tickIndices_lt` — a displacement larger by `7/6` gives a larger count;
* ★ `timerShift_of_lift_eq_zero` — for the observable `1`, on the fibres where both profiles
  vanish, the displacement is `h₃'(ψ₂) ∫₀ᵗ w(r₀ + d(u)) du`, `d` the detector's displacement;
* `integral_le_sub_of_tail_zero`, `integral_eq_of_eq_one`;
* `timerStarts`, `isOpen_timerStarts`;
* ★★★ `timer_counts_lt` — two prepared starts whose timer displacements at `t` differ by at
  least `7/6 + 2η`: from every start of the open set `timerStarts` around the first and every
  start of the one around the second, the timer has counted `c` and `c'` at `t` with
  `c < c'`.

## The instance (the arena of `RecordLayer/RecordTransmission.lean`)

* `timerEventReadout` — the arena of `targetEventReadout` with the stamp replaced by the
  timer, of rate `k / (275 (m² + n²))` turns per unit of flow time;
* ★★★ `narrowMeeting_record_stops_timer` — **the received record controls the timer.** One
  energy, two preparations that differ only in the target's site. There are open sets `U`,
  `V` around the two prepared starts such that for every `z ∈ U`, `z' ∈ V`: a record arrives
  at the detector in the run from `z` and not in the run from `z'`, in the window
  `[t₀, t₁]` (`TickReadout.RecordArrives`), and at the common flow time `t₁` the timer has
  counted `c` in the run from `z` and `c'` in the run from `z'`, both recorded facts, with
  `c < c'`. In the run from `z` the detector has counted exactly `1` at every flow time of
  `[t₁, t₂]`, `t₂ = 1250 (m² + n²)(π/2 + 8/k) − θ`. From the two prepared starts themselves
  the timer has counted the same number at every flow time of `[0, t₀]`.

## Exact scope

* **At one flow time.** The two timer counts are ordered at `t₁` only. After `t₁` the timer
  is not described in either run.
* **The record keeps its value over `[t₁, t₂]`**, a stretch of `2500 (m² + n²) / k` of flow
  time: the detector's count is `1` there, not only "not `0`". After `t₂` the detector's
  pointer is not located; it goes on turning while the return carrier is on the far half of
  its ring.
* **Equal counts before `t₀` are for the two prepared starts only.** Two other starts of `U`
  and `V` differ in the timer's angle and in its profile slope, so their timers can show
  different counts at earlier times for that reason. What holds from every pair of starts is
  the order `c < c'` at `t₁`: the two turns lost in the first run exceed what the open sets
  allow (`1/100` of a turn in the displacement, `1/6` in the starting angle).
* **Why the counts differ.** At the prepared starts the detector's displacement in the first
  run is at least `9/25` at `t₁` and changes at the rate at most `k / (13750 (m² + n²))`, so
  the window is `0` over the last `550 (m² + n²) / k` of flow time before `t₁`. The timer
  loses two turns against the second run, where the window is `1` up to `t₁`. The open sets
  come from continuity of the flow in its start; their size is not bounded below.
* **The numbers `c`, `c'` are not computed**, only ordered. At the prepared starts the
  second is `⌈1/12 + (k / (275 (m² + n²))) t₁ − 1/3⌉`.
* **The timer reads the detector's angle and nothing else.** Its drive is
  `w(χ₁) h₃(ψ₂)`: a pointer coupled to a pointer. It is UA-20's term with the observable `1`;
  no assumption is added. The timer does not act back on the carriers on the fibre
  `h₃(ψ₂) = 0`; off it the detector's conserved angle moves and no flow is solved, as for
  the stamp of #437.
* **A timer, not a further measurement.** That the detector's record switches a second
  measurement of another system on or off is not shown.
* **Everything else as `narrowMeeting_record_transmission`**: supplied sites, flow time and
  window numbers (UA-7, UA-8, UA-12, UA-18, UA-20, UA-22); on UA-18 (c′), not confirmed by
  the author.

References: `specs/BACKLOG.md` #445 (RS5), #437, #441; `specs/unified-record-spacetime-plan.md`
(UA-18, UA-20, UA-22, UD-367, UD-368, UD-369); `RecordLayer/RecordTransmission.lean`
(`narrowMeeting_record_transmission`); `RecordLayer/DistinguishableArrival.lean`
(`TickReadout.RecordArrives`, `TickReadout.recordArrives_of_facts`);
`RecordLayer/TickCountLaw.lean` (`isTickCount_pointer`, `tickIndices`);
`RecordLayer/UnifiedReleasedStamp.lean` (`stampShift`, `stampShift_of_lift_eq_zero`,
`stampArrivalStarts_counts`, `stampZeroStarts_count`, `exists_mem_stampArrivalStarts`);
`RecordLayer/UnifiedReleasedNarrowMeeting.lean` (`released_narrowMeeting_shift_bounds`,
`released_narrowAway_shift_le`); `RecordLayer/OperationalInfluence.lean`
(`le_abs_gated_response`); `specs/future-work.md`.
-/

@[expose] public section

noncomputable section

open CSD.CV CSD.LF4 CSD.SigmaLayer Projectivization Matrix.UnitaryGroup MeasureTheory
open NormedSpace Set
open scoped Manifold ContDiff Matrix Matrix.Norms.L2Operator LinearAlgebra.Projectivization
open scoped Topology Kronecker

namespace CSD.RecordLayer

/-! ### Two integrals and a count -/

/-- A continuous function that is at most `1` and vanishes on `[t − Δ, t]` has an integral
over `[0, t]` of at most `t − Δ`. -/
theorem integral_le_sub_of_tail_zero {f : ℝ → ℝ} (hf : Continuous f) {t Δ : ℝ} (hΔ0 : 0 ≤ Δ)
    (hΔ : Δ ≤ t) (h1 : ∀ u, f u ≤ 1) (h0 : ∀ u, t - Δ ≤ u → u ≤ t → f u = 0) :
    ∫ u in (0 : ℝ)..t, f u ≤ t - Δ := by
  have hsplit := intervalIntegral.integral_add_adjacent_intervals
    (μ := volume) (hf.intervalIntegrable 0 (t - Δ)) (hf.intervalIntegrable (t - Δ) t)
  have hz : ∫ u in (t - Δ)..t, f u = 0 := by
    have e : ∫ u in (t - Δ)..t, f u = ∫ _u in (t - Δ)..t, (0 : ℝ) :=
      intervalIntegral.integral_congr fun u hu => by
        rw [Set.uIcc_of_le (by linarith)] at hu
        exact h0 u hu.1 hu.2
    rw [e, intervalIntegral.integral_const, smul_zero]
  have hle : ∫ u in (0 : ℝ)..(t - Δ), f u ≤ ∫ _u in (0 : ℝ)..(t - Δ), (1 : ℝ) :=
    intervalIntegral.integral_mono_on (by linarith) (hf.intervalIntegrable _ _)
      intervalIntegrable_const fun u _ => h1 u
  rw [intervalIntegral.integral_const, sub_zero, smul_eq_mul, mul_one] at hle
  linarith

/-- A function equal to `1` on `[0, t]` has the integral `t` over it. -/
theorem integral_eq_of_eq_one {f : ℝ → ℝ} {t : ℝ} (ht : 0 ≤ t)
    (h : ∀ u, 0 ≤ u → u ≤ t → f u = 1) : ∫ u in (0 : ℝ)..t, f u = t := by
  have e : ∫ u in (0 : ℝ)..t, f u = ∫ _u in (0 : ℝ)..t, (1 : ℝ) :=
    intervalIntegral.integral_congr fun u hu => by
      rw [Set.uIcc_of_le ht] at hu
      exact h u hu.1 hu.2
  rw [e, intervalIntegral.integral_const, sub_zero, smul_eq_mul, mul_one]

/-- **A displacement larger by `7/6` gives a larger count**, for two pointers that only
advance and start in the ready arc `(0, 1/6]`. -/
theorem card_tickIndices_lt {x x' D D' : ℝ} (hx : 0 < x) (hx1 : x ≤ 1 / 6) (hx' : 0 < x')
    (hx1' : x' ≤ 1 / 6) (hD : 0 ≤ D) (h : D + 7 / 6 ≤ D') :
    (tickIndices (1 / 6) (1 / 3) x D).card < (tickIndices (1 / 6) (1 / 3) x' D').card := by
  rw [card_tickIndices, card_tickIndices]
  have c0 : ⌈x - 1 / 6⌉ = 0 :=
    Int.ceil_eq_iff.2 ⟨by simp only [Int.cast_zero]; linarith,
      by simp only [Int.cast_zero]; linarith⟩
  have c0' : ⌈x' - 1 / 6⌉ = 0 :=
    Int.ceil_eq_iff.2 ⟨by simp only [Int.cast_zero]; linarith,
      by simp only [Int.cast_zero]; linarith⟩
  have hab : ⌈x + D - 1 / 3⌉ + 1 ≤ ⌈x' + D' - 1 / 3⌉ := by
    rw [← Int.ceil_add_one]
    exact Int.ceil_mono (by linarith)
  have hb : 0 < ⌈x' + D' - 1 / 3⌉ := Int.ceil_pos.2 (by linarith)
  rw [c0, c0', sub_zero, sub_zero]
  omega

/-! ### A third pointer driven with one sign -/

section Timer

variable {N : ℕ} {h₁ h₃ w : ℝ → ℝ} {H G₁ K : KSigma (N + 1) → ℝ}

/-- The third pointer's observable is not negative when the window and the arena's
observable are not. -/
theorem windowObs_nonneg (hw : Function.Periodic w 1) (hw0 : ∀ x, 0 ≤ w x)
    (hK0 : ∀ s, 0 ≤ K s) (y : EchoSigma N) : 0 ≤ windowObs K hw y := by
  obtain ⟨a, ha⟩ := QuotientAddGroup.mk_surjective y.2.1
  have hl : 0 ≤ torusWindow hw y.2 := by
    show 0 ≤ hw.lift y.2.1
    rw [← ha]
    exact hw0 a
  unfold windowObs
  exact mul_nonneg hl (hK0 _)

variable (hH : ContMDiff 𝓘(ℝ, ArenaModel N) 𝓘(ℝ, ℝ) ∞ H)
  (hG₁ : ContMDiff 𝓘(ℝ, ArenaModel N) 𝓘(ℝ, ℝ) ∞ G₁)
  (hK : ContMDiff 𝓘(ℝ, ArenaModel N) 𝓘(ℝ, ℝ) ∞ K)
  (hh₁ : Function.Periodic h₁ 1) (hch₁ : ContDiff ℝ ∞ h₁)
  (hh₃ : Function.Periodic h₃ 1) (hch₃ : ContDiff ℝ ∞ h₃)
  (hw : Function.Periodic w 1) (hcw : ContDiff ℝ ∞ w)

/-- The third pointer's displacement at the flow time `0` is `0`. -/
theorem stampShift_at_zero (z : TriSigma N) :
    stampShift hH hG₁ hK hh₁ hch₁ hh₃ hch₃ hw hcw z 0 = 0 := by
  unfold stampShift
  rw [intervalIntegral.integral_same, mul_zero]

/-- ★ **A pointer driven with one sign only advances.** With a window and an observable that
are not negative, from every start whose profile slope `h₃'(ψ₂)` is not negative, the third
pointer's displacement does not decrease in the flow time. -/
theorem monotone_stampShift_of_nonneg (hw0 : ∀ x, 0 ≤ w x) (hK0 : ∀ s, 0 ≤ K s)
    (z : TriSigma N) (hz : 0 ≤ hh₃.deriv_periodic.lift z.2.2) :
    Monotone fun t : ℝ => stampShift hH hG₁ hK hh₁ hch₁ hh₃ hch₃ hw hcw z t := by
  intro s t hst
  have hc : Continuous fun u : ℝ =>
      windowObs K hw (stampFlow hH hG₁ hK hh₁ hch₁ hh₃ hch₃ hw hcw u z).1 :=
    (continuous_stampIntegrand hH hG₁ hK hh₁ hch₁ hh₃ hch₃ hw hcw).comp
      (continuous_const.prodMk continuous_id)
  have hsub := intervalIntegral.integral_interval_sub_left (μ := volume)
    (hc.intervalIntegrable 0 t) (hc.intervalIntegrable 0 s)
  have hnn : 0 ≤ ∫ u in s..t,
      windowObs K hw (stampFlow hH hG₁ hK hh₁ hch₁ hh₃ hch₃ hw hcw u z).1 :=
    intervalIntegral.integral_nonneg hst fun u _ => windowObs_nonneg hw hw0 hK0 _
  rw [← hsub] at hnn
  have hmul := mul_nonneg hz hnn
  show stampShift hH hG₁ hK hh₁ hch₁ hh₃ hch₃ hw hcw z s
    ≤ stampShift hH hG₁ hK hh₁ hch₁ hh₃ hch₃ hw hcw z t
  unfold stampShift
  linarith [mul_sub (hh₃.deriv_periodic.lift z.2.2)
    (∫ u in (0 : ℝ)..t, windowObs K hw (stampFlow hH hG₁ hK hh₁ hch₁ hh₃ hch₃ hw hcw u z).1)
    (∫ u in (0 : ℝ)..s, windowObs K hw (stampFlow hH hG₁ hK hh₁ hch₁ hh₃ hch₃ hw hcw u z).1)]

/-- ★★ **The count of a pointer driven with one sign**, from every start whose profile slope
is not negative, at every flow time `t ≥ 0`: the number of integers `j` with
`rep z.2.1 ≤ 1/6 + j` and `1/3 + j < rep z.2.1 + D`, `D` the displacement at `t`. -/
theorem timer_isTickCount (hw0 : ∀ x, 0 ≤ w x) (hK0 : ∀ s, 0 ≤ K s)
    (z : TriSigma N) (hz : 0 ≤ hh₃.deriv_periodic.lift z.2.2) {t : ℝ} (ht : 0 ≤ t) :
    IsTickCount {y : TriSigma N | twoStepPointer 2 y ∈ readyArc 2}
      {y : TriSigma N | twoStepPointer 2 y ∈ displayArc}
      (fun s => stampFlow hH hG₁ hK hh₁ hch₁ hh₃ hch₃ hw hcw s z) t
      (tickIndices (1 / 6) (1 / 3) (rep z.2.1)
        (stampShift hH hG₁ hK hh₁ hch₁ hh₃ hch₃ hw hcw z t)).card :=
  isTickCount_pointer (π := twoStepPointer (N := N) 2) (q := z.2)
    (D := fun t => stampShift hH hG₁ hK hh₁ hch₁ hh₃ hch₃ hw hcw z t) ht
    (((continuous_stampShift hH hG₁ hK hh₁ hch₁ hh₃ hch₃ hw hcw).comp
      (continuous_const.prodMk continuous_id)).continuousOn)
    ((monotone_stampShift_of_nonneg hH hG₁ hK hh₁ hch₁ hh₃ hch₃ hw hcw hw0 hK0 z hz).monotoneOn _)
    (stampShift_at_zero hH hG₁ hK hh₁ hch₁ hh₃ hch₃ hw hcw z)
    (fun s _ _ => stampFlow_snd hH hG₁ hK hh₁ hch₁ hh₃ hch₃ hw hcw z s)

/-- ★ **The timer's displacement on the fibres where both profiles vanish.** For the
observable `1`, with the detector's angle at `r₀`: `h₃'(ψ₂) ∫₀ᵗ w(r₀ + d(u)) du`, `d` the
detector's displacement without the third pointer. -/
theorem timerShift_of_lift_eq_zero (hK1 : ∀ s, K s = 1) (s : KSigma (N + 1)) {χ ψ : KTorus}
    (h1 : hh₁.lift χ.2 = 0) (h3 : hh₃.lift ψ.2 = 0) {r₀ : ℝ}
    (hχ : χ.1 = (r₀ : AddCircle (1 : ℝ))) (t : ℝ) :
    stampShift hH hG₁ hK hh₁ hch₁ hh₃ hch₃ hw hcw ((s, χ), ψ) t
      = hh₃.deriv_periodic.lift ψ.2 * ∫ u in (0 : ℝ)..t,
          w (r₀ + stepShift hH hG₁ hh₁ hch₁ (s, χ) u) := by
  rw [stampShift_of_lift_eq_zero hH hG₁ hK hh₁ hch₁ hh₃ hch₃ hw hcw s h1 h3 t]
  refine congrArg (fun r : ℝ => hh₃.deriv_periodic.lift ψ.2 * r)
    (intervalIntegral.integral_congr fun u _ => ?_)
  show hw.lift (χ.1 + ((stepShift hH hG₁ hh₁ hch₁ (s, χ) u : ℝ) : AddCircle (1 : ℝ)))
    * K _ = _
  rw [hK1, mul_one, hχ, ← AddCircle.coe_add, Function.Periodic.lift_coe]

/-- **The timer starts around `z₀` for the flow time `t`**: the third pointer's displacement
at `t` within `η` of that of `z₀`, its profile slope positive, and its angle in the open arc
`(0, 1/6)`. -/
def timerStarts (z₀ : TriSigma N) (t η : ℝ) : Set (TriSigma N) :=
  {z | |stampShift hH hG₁ hK hh₁ hch₁ hh₃ hch₃ hw hcw z t
        - stampShift hH hG₁ hK hh₁ hch₁ hh₃ hch₃ hw hcw z₀ t| < η
    ∧ 0 < hh₃.deriv_periodic.lift z.2.2
    ∧ z.2.1 ∈ ((↑) : ℝ → AddCircle (1 : ℝ)) '' Ioo (0 : ℝ) (1 / 6)}

theorem isOpen_timerStarts (z₀ : TriSigma N) (t η : ℝ) :
    IsOpen (timerStarts hH hG₁ hK hh₁ hch₁ hh₃ hch₃ hw hcw z₀ t η) := by
  have hs : Continuous fun z : TriSigma N =>
      |stampShift hH hG₁ hK hh₁ hch₁ hh₃ hch₃ hw hcw z t
        - stampShift hH hG₁ hK hh₁ hch₁ hh₃ hch₃ hw hcw z₀ t| :=
    (((continuous_stampShift hH hG₁ hK hh₁ hch₁ hh₃ hch₃ hw hcw).comp
      (continuous_id.prodMk continuous_const)).sub continuous_const).abs
  have hl : Continuous fun z : TriSigma N => hh₃.deriv_periodic.lift z.2.2 :=
    (continuous_periodicLift _ (hch₃.continuous_deriv (by simp))).comp
      (continuous_snd.comp continuous_snd)
  exact (isOpen_lt hs continuous_const).and ((isOpen_lt continuous_const hl).and
    ((QuotientAddGroup.isOpenMap_coe _ isOpen_Ioo).preimage
      (continuous_fst.comp continuous_snd)))

/-- ★★★ **Two displacements apart give two different counts, from open sets of starts.** A
window and an observable that are not negative. If the third pointer's displacements at the
flow time `t ≥ 0` from `z_A` and from `z_B` differ by at least `7/6 + 2η`, then from every
timer start `z` around `z_A` and every timer start `z'` around `z_B` the third pointer has
counted `c` and `c'` at `t`, with `c < c'`. -/
theorem timer_counts_lt (hw0 : ∀ x, 0 ≤ w x) (hK0 : ∀ s, 0 ≤ K s)
    {zA zB z z' : TriSigma N} {t η : ℝ} (ht : 0 ≤ t)
    (hz : z ∈ timerStarts hH hG₁ hK hh₁ hch₁ hh₃ hch₃ hw hcw zA t η)
    (hz' : z' ∈ timerStarts hH hG₁ hK hh₁ hch₁ hh₃ hch₃ hw hcw zB t η)
    (hAB : stampShift hH hG₁ hK hh₁ hch₁ hh₃ hch₃ hw hcw zA t + 7 / 6 + 2 * η
      ≤ stampShift hH hG₁ hK hh₁ hch₁ hh₃ hch₃ hw hcw zB t) :
    ∃ c c' : ℕ,
      IsTickCount {y : TriSigma N | twoStepPointer 2 y ∈ readyArc 2}
          {y : TriSigma N | twoStepPointer 2 y ∈ displayArc}
          (fun s => stampFlow hH hG₁ hK hh₁ hch₁ hh₃ hch₃ hw hcw s z) t c
        ∧ IsTickCount {y : TriSigma N | twoStepPointer 2 y ∈ readyArc 2}
          {y : TriSigma N | twoStepPointer 2 y ∈ displayArc}
          (fun s => stampFlow hH hG₁ hK hh₁ hch₁ hh₃ hch₃ hw hcw s z') t c'
        ∧ c < c' := by
  obtain ⟨hd, hl, ha⟩ := hz
  obtain ⟨hd', hl', ha'⟩ := hz'
  obtain ⟨r0, r1⟩ := rep_of_mem_coe_Ioo le_rfl (by norm_num) ha
  obtain ⟨r0', r1'⟩ := rep_of_mem_coe_Ioo le_rfl (by norm_num) ha'
  have hD0 : 0 ≤ stampShift hH hG₁ hK hh₁ hch₁ hh₃ hch₃ hw hcw z t := by
    have hm := monotone_stampShift_of_nonneg hH hG₁ hK hh₁ hch₁ hh₃ hch₃ hw hcw hw0 hK0 z
      hl.le ht
    dsimp only at hm
    rwa [stampShift_at_zero] at hm
  have e1 := abs_lt.1 hd
  have e2 := abs_lt.1 hd'
  exact ⟨_, _, timer_isTickCount hH hG₁ hK hh₁ hch₁ hh₃ hch₃ hw hcw hw0 hK0 z hl.le ht,
    timer_isTickCount hH hG₁ hK hh₁ hch₁ hh₃ hch₃ hw hcw hw0 hK0 z' hl'.le ht,
    card_tickIndices_lt r0 r1.le r0' r1'.le hD0 (by linarith [e1.2, e2.1])⟩

end Timer

/-! ### The instance: the arrival's record stops a timer -/

section Instance

variable {N : ℕ}

set_option synthInstance.maxSize 1024 in
/-- **The tick readout of the arena of `targetEventReadout` with a timer in place of the
stamp.** Pointer `0` is the event's, pointer `1` the receiver's detector, pointer `2` the
timer: coupled to the constant observable `1` through the window
`arcWindow (1/6) (7/30) (1/6)` of the detector's angle, with the profile
`−(k / (275 (m² + n²))) trainF`, so that it advances at the rate `k / (275 (m² + n²))` while
the detector rests. -/
def timerEventReadout {J K : ℕ} (T : Matrix (ZMod (K + 1)) (ZMod (K + 1)) ℂ)
    (g : ℝ) (m k : ℕ) {n : ℕ} (hn : 0 < n)
    (hK : 640000 * n ^ 3 ≤ K + 1) (P : Matrix ((ZMod (J + 1) × Fin 2) × ZMod (J + 1)) ((ZMod (J
        + 1) × Fin 2) × ZMod (J + 1)) ℂ)
    (e : (((ZMod (J + 1) × Fin 2) × ZMod (J + 1)) × (ZMod (K + 1) × Fin 2)) × (ZMod (K + 1) × Fin 2)
      ≃ Fin (N + 1)) :=
  stampReadout
    (contMDiff_add_const_smul
      (contMDiff_coupledEnergy (Matrix.reindex e e (((eventTargetH J m g)
            ⊗ₖ (1 : Matrix (ZMod (K + 1) × Fin 2) (ZMod (K + 1) × Fin 2) ℂ)
          + (1 : Matrix ((ZMod (J + 1) × Fin 2) × ZMod (J + 1)) ((ZMod (J + 1) × Fin 2) × ZMod
              (J + 1)) ℂ)
            ⊗ₖ hopClockH T ((k : ℝ) / (250 * ((m : ℝ) ^ 2 + (n : ℝ) ^ 2))))
          ⊗ₖ (1 : Matrix (ZMod (K + 1) × Fin 2) (ZMod (K + 1) × Fin 2) ℂ)))
        (Matrix.reindex e e ((P
            ⊗ₖ (1 : Matrix (ZMod (K + 1) × Fin 2) (ZMod (K + 1) × Fin 2) ℂ))
          ⊗ₖ (1 : Matrix (ZMod (K + 1) × Fin 2) (ZMod (K + 1) × Fin 2) ℂ)))
        (scaledTrainF_periodic (1 / (15000 * ((m : ℝ) ^ 2 + (n : ℝ) ^ 2))))
        (contDiff_scaledTrainF (1 / (15000 * ((m : ℝ) ^ 2 + (n : ℝ) ^ 2)))))
      (contMDiff_controlObs (Matrix.reindex e e
        ((1 : Matrix (((ZMod (J + 1) × Fin 2) × ZMod (J + 1)) × (ZMod (K + 1) × Fin 2))
          (((ZMod (J + 1) × Fin 2) × ZMod (J + 1)) × (ZMod (K + 1) × Fin 2)) ℂ)
        ⊗ₖ (diracHam (L := K + 1) (fineHop n (K + 1)) 3
          - ((arenaObs (diracHam (L := K + 1) (fineHop n (K + 1)) 3)
            (chainRay (finePacket (L := K + 1) n 0) (finePacket_ne_zero hn hK)) : ℝ) : ℂ)
            • (1 : Matrix (ZMod (K + 1) × Fin 2) (ZMod (K + 1) × Fin 2) ℂ))))
        (gateWindow_periodic (1 / 6) ((m : ℝ) ^ 2 / (375 * (k : ℝ) * ((m : ℝ) ^ 2 + (n : ℝ) ^ 2)))
          ((m : ℝ) ^ 2 / (7 * (k : ℝ) * ((m : ℝ) ^ 2 + (n : ℝ) ^ 2))) (4 / 5))
        (contDiff_gateWindow (1 / 6) ((m : ℝ) ^ 2 / (375 * (k : ℝ) * ((m : ℝ) ^ 2 + (n : ℝ) ^ 2)))
          ((m : ℝ) ^ 2 / (7 * (k : ℝ) * ((m : ℝ) ^ 2 + (n : ℝ) ^ 2))) (4 / 5))) (1 : ℝ))
    (contMDiff_sectorEnergy (contMDiff_schrodingerHamiltonian (m := ∞)
      (Matrix.reindex e e (meetProj ((ZMod (J + 1) × Fin 2) × ZMod (J + 1)) K (14 / (k : ℝ))))))
    (contMDiff_const :
      ContMDiff 𝓘(ℝ, ArenaModel N) 𝓘(ℝ, ℝ) ∞ fun _ : KSigma (N + 1) => (1 : ℝ))
    (scaledTrainF_periodic ((k : ℝ) / (27500 * ((m : ℝ) ^ 2 + (n : ℝ) ^ 2))))
    (contDiff_scaledTrainF ((k : ℝ) / (27500 * ((m : ℝ) ^ 2 + (n : ℝ) ^ 2))))
    (scaledTrainF_periodic (-((k : ℝ) / (275 * ((m : ℝ) ^ 2 + (n : ℝ) ^ 2)))))
    (contDiff_scaledTrainF (-((k : ℝ) / (275 * ((m : ℝ) ^ 2 + (n : ℝ) ^ 2)))))
    (arcWindow_periodic (1 / 6) (7 / 30) (1 / 6)) (contDiff_arcWindow (1 / 6) (7 / 30) (1 / 6))

set_option synthInstance.maxSize 1024 in
set_option maxHeartbeats 800000 in
/-- ★★★ **The received record controls a later operation.** The arena of
`narrowMeeting_record_transmission` with the timer in place of the stamp, one energy, two
preparations that differ only in the target's site: `D₁` at the angle `π/2 + π/k`, and `D₂`
out of the event carrier's reach. There are open sets `U`, `V` of starts of the whole arena
around the two preparations such that, for every `z ∈ U` and `z' ∈ V`:

* a record arrives at the detector in the run from `z` and not in the run from `z'`, in the
  window `[1250 (m² + n²)(π/2 − 1/k) − θ, 1250 (m² + n²)(π/2 + 6/k) − θ]` of flow time;
* in the run from `z` the detector has counted exactly `1` at every flow time of
  `[1250 (m² + n²)(π/2 + 6/k) − θ, 1250 (m² + n²)(π/2 + 8/k) − θ]`;
* at the flow time `1250 (m² + n²)(π/2 + 6/k) − θ` the timer has counted `c` in the run from
  `z` and `c'` in the run from `z'`, both recorded facts, and `c < c'`.

From the two prepared starts the timer has counted one and the same number at every flow time
of `[0, 1250 (m² + n²)(π/2 − 1/k) − θ]`. -/
theorem narrowMeeting_record_stops_timer {J K D₁ D₂ m n k : ℕ}
    (hD₁ : ringAngle (J + 1) ((D₁ : ℕ) : ZMod (J + 1)) = Real.pi / 2 + Real.pi / (k : ℝ))
    {g : ℝ} (hg : |g| ≤ 2)
    {G : ℕ} (hK4 : K + 1 = 4 * G) {h : ℝ} (hh : |h| ≤ 2) (hk5 : 5 ≤ k) (hm : 0 < m)
    (hn : 0 < n) (hmk : 400 * k ^ 3 ≤ m) (hnk : 800 * k ^ 3 ≤ n)
    (hmn : 7 * (m ^ 2 + n ^ 2) ≤ 3 * k * n ^ 2) (hmn' : m ≤ n) (hJ : 640000 * m ^ 3 ≤ J + 1)
    (hK : 640000 * n ^ 3 ≤ K + 1) {θ : ℝ} (hθ0 : 0 ≤ θ)
    (hθ1 : θ ≤ 1250 * (m : ℝ) ^ 2 * (Real.pi / 2 - 1 / (k : ℝ)))
    (hDa : ringAngle (J + 1) ((D₂ : ℕ) : ZMod (J + 1)) + Real.pi / (k : ℝ) + 3 / (k : ℝ)
      ≤ 2 * Real.pi)
    (hDb : ((m : ℝ) ^ 2 + (n : ℝ) ^ 2) * (Real.pi / 2 + 6 / (k : ℝ))
      ≤ (m : ℝ) ^ 2 * (ringAngle (J + 1) ((D₂ : ℕ) : ZMod (J + 1)) - Real.pi / (k : ℝ)
        - 3 / (k : ℝ)))
    (hDc : ringAngle (J + 1) ((D₂ : ℕ) : ZMod (J + 1))
      ≤ 3 * Real.pi / 2 + Real.pi / (k : ℝ) + 3 / (k : ℝ))
    (e : (((ZMod (J + 1) × Fin 2) × ZMod (J + 1)) × (ZMod (K + 1) × Fin 2)) × (ZMod (K + 1) × Fin 2)
      ≃ Fin (N + 1)) :
    ∃ U V : Set (TriSigma N), IsOpen U ∧ IsOpen V
      ∧ (eventOneRunStart D₁ (oneSiteRay ((G : ℕ) : ZMod (K + 1))) hm hJ θ hn hK e) ∈ U
      ∧ (eventOneRunStart D₂ (oneSiteRay ((G : ℕ) : ZMod (K + 1))) hm hJ θ hn hK e) ∈ V
      ∧ (∀ t, 0 ≤ t → t ≤ (1250 * ((m : ℝ) ^ 2 + (n : ℝ) ^ 2) * (Real.pi / 2 - 1 / (k : ℝ)) - θ) →
        ∃ c : ℕ,
          (eventOneRunStart D₁ (oneSiteRay ((G : ℕ) : ZMod (K + 1))) hm hJ θ hn hK e)
            ∈ (timerEventReadout (ringHopH (K + 1) h) g m k hn hK
              (narrowMeetProj J (Real.pi / (k : ℝ))) e).semantics.event
              (TickReadout.startFact (2 : Fin 3) t c)
          ∧ (eventOneRunStart D₂ (oneSiteRay ((G : ℕ) : ZMod (K + 1))) hm hJ θ hn hK e)
            ∈ (timerEventReadout (ringHopH (K + 1) h) g m k hn hK
              (narrowMeetProj J (Real.pi / (k : ℝ))) e).semantics.event
              (TickReadout.startFact (2 : Fin 3) t c))
      ∧ ∀ z ∈ U, ∀ z' ∈ V,
        (timerEventReadout (ringHopH (K + 1) h) g m k hn hK
          (narrowMeetProj J (Real.pi / (k : ℝ))) e).RecordArrives (1 : Fin 3) z z'
          (1250 * ((m : ℝ) ^ 2 + (n : ℝ) ^ 2) * (Real.pi / 2 - 1 / (k : ℝ)) - θ)
          (1250 * ((m : ℝ) ^ 2 + (n : ℝ) ^ 2) * (Real.pi / 2 + 6 / (k : ℝ)) - θ)
        ∧ (∀ T, (1250 * ((m : ℝ) ^ 2 + (n : ℝ) ^ 2) * (Real.pi / 2 + 6 / (k : ℝ)) - θ) ≤ T →
          T ≤ (1250 * ((m : ℝ) ^ 2 + (n : ℝ) ^ 2) * (Real.pi / 2 + 8 / (k : ℝ)) - θ) →
          z ∈ (timerEventReadout (ringHopH (K + 1) h) g m k hn hK
            (narrowMeetProj J (Real.pi / (k : ℝ))) e).semantics.event
            (TickReadout.startFact (1 : Fin 3) T 1))
        ∧ ∃ c c' : ℕ,
          z ∈ (timerEventReadout (ringHopH (K + 1) h) g m k hn hK
            (narrowMeetProj J (Real.pi / (k : ℝ))) e).semantics.event
              (TickReadout.startFact (2 : Fin 3)
                (1250 * ((m : ℝ) ^ 2 + (n : ℝ) ^ 2) * (Real.pi / 2 + 6 / (k : ℝ)) - θ) c)
          ∧ z' ∈ (timerEventReadout (ringHopH (K + 1) h) g m k hn hK
            (narrowMeetProj J (Real.pi / (k : ℝ))) e).semantics.event
              (TickReadout.startFact (2 : Fin 3)
                (1250 * ((m : ℝ) ^ 2 + (n : ℝ) ^ 2) * (Real.pi / 2 + 6 / (k : ℝ)) - θ) c')
          ∧ c < c' := by
  have hk : 2 ≤ k := by omega
  have hkr : (2 : ℝ) ≤ k := by exact_mod_cast hk
  have hk0 : (0 : ℝ) < k := by linarith
  have hmr : (0 : ℝ) < m := by exact_mod_cast hm
  have hnr : (0 : ℝ) < n := by exact_mod_cast hn
  have ha : (0 : ℝ) < (m : ℝ) ^ 2 := by positivity
  have hb : (0 : ℝ) < (n : ℝ) ^ 2 := by positivity
  have hS : (0 : ℝ) < ((m : ℝ) ^ 2 + (n : ℝ) ^ 2) := by positivity
  have hk0' := hk0.ne'
  have hS' := hS.ne'
  have hmnr : 7 * ((m : ℝ) ^ 2 + (n : ℝ) ^ 2) ≤ 3 * (k : ℝ) * (n : ℝ) ^ 2 := by
    exact_mod_cast hmn
  obtain ⟨-, -, -, -, -, o6, o7, -, -, -, -, -, -, -⟩ :=
    releasedLate_times ha hb hkr hmnr
  have hT := ringHopH_isHermitian (K + 1) h
  have hta : 0 ≤ (1250 * ((m : ℝ) ^ 2 + (n : ℝ) ^ 2) * (Real.pi / 2 - 1 / (k : ℝ)) - θ) :=
    sub_nonneg.2 (hθ1.trans o6)
  have ht2 : 0 ≤ (1250 * ((m : ℝ) ^ 2 + (n : ℝ) ^ 2) * (Real.pi / 2 + 6 / (k : ℝ)) - θ) :=
    sub_nonneg.2 ((hθ1.trans o6).trans o7)
  have hab : (1250 * ((m : ℝ) ^ 2 + (n : ℝ) ^ 2) * (Real.pi / 2 - 1 / (k : ℝ)) - θ)
      ≤ (1250 * ((m : ℝ) ^ 2 + (n : ℝ) ^ 2) * (Real.pi / 2 + 6 / (k : ℝ)) - θ) :=
    sub_le_sub_right o7 θ
  have hΔ0 : (0 : ℝ) ≤ (550 * ((m : ℝ) ^ 2 + (n : ℝ) ^ 2) / (k : ℝ)) := by positivity
  have hΔt : (1250 * ((m : ℝ) ^ 2 + (n : ℝ) ^ 2) * (Real.pi / 2 - 1 / (k : ℝ)) - θ)
      ≤ (1250 * ((m : ℝ) ^ 2 + (n : ℝ) ^ 2) * (Real.pi / 2 + 6 / (k : ℝ)) - θ)
        - (550 * ((m : ℝ) ^ 2 + (n : ℝ) ^ 2) / (k : ℝ)) := by
    have e1 : (1250 * ((m : ℝ) ^ 2 + (n : ℝ) ^ 2) * (Real.pi / 2 + 6 / (k : ℝ)) - θ)
        - (550 * ((m : ℝ) ^ 2 + (n : ℝ) ^ 2) / (k : ℝ))
        - (1250 * ((m : ℝ) ^ 2 + (n : ℝ) ^ 2) * (Real.pi / 2 - 1 / (k : ℝ)) - θ)
        = 8200 * ((m : ℝ) ^ 2 + (n : ℝ) ^ 2) / (k : ℝ) := by
      field_simp
      ring
    have e2 : (0 : ℝ) ≤ 8200 * ((m : ℝ) ^ 2 + (n : ℝ) ^ 2) / (k : ℝ) := by positivity
    linarith
  have hHs := (contMDiff_add_const_smul
    (contMDiff_coupledEnergy (Matrix.reindex e e (((eventTargetH J m g)
          ⊗ₖ (1 : Matrix (ZMod (K + 1) × Fin 2) (ZMod (K + 1) × Fin 2) ℂ)
        + (1 : Matrix ((ZMod (J + 1) × Fin 2) × ZMod (J + 1)) ((ZMod (J + 1) × Fin 2) × ZMod
            (J + 1)) ℂ)
          ⊗ₖ hopClockH (ringHopH (K + 1) h) ((k : ℝ) / (250 * ((m : ℝ) ^ 2 + (n : ℝ) ^ 2))))
        ⊗ₖ (1 : Matrix (ZMod (K + 1) × Fin 2) (ZMod (K + 1) × Fin 2) ℂ)))
      (Matrix.reindex e e (((narrowMeetProj J (Real.pi / (k : ℝ)))
          ⊗ₖ (1 : Matrix (ZMod (K + 1) × Fin 2) (ZMod (K + 1) × Fin 2) ℂ))
        ⊗ₖ (1 : Matrix (ZMod (K + 1) × Fin 2) (ZMod (K + 1) × Fin 2) ℂ)))
      (scaledTrainF_periodic (1 / (15000 * ((m : ℝ) ^ 2 + (n : ℝ) ^ 2))))
      (contDiff_scaledTrainF (1 / (15000 * ((m : ℝ) ^ 2 + (n : ℝ) ^ 2)))))
    (contMDiff_controlObs (Matrix.reindex e e
      ((1 : Matrix (((ZMod (J + 1) × Fin 2) × ZMod (J + 1)) × (ZMod (K + 1) × Fin 2))
        (((ZMod (J + 1) × Fin 2) × ZMod (J + 1)) × (ZMod (K + 1) × Fin 2)) ℂ)
      ⊗ₖ (diracHam (L := K + 1) (fineHop n (K + 1)) 3
        - ((arenaObs (diracHam (L := K + 1) (fineHop n (K + 1)) 3)
          (chainRay (finePacket (L := K + 1) n 0) (finePacket_ne_zero hn hK)) : ℝ) : ℂ)
          • (1 : Matrix (ZMod (K + 1) × Fin 2) (ZMod (K + 1) × Fin 2) ℂ))))
      (gateWindow_periodic (1 / 6) ((m : ℝ) ^ 2 / (375 * (k : ℝ) * ((m : ℝ) ^ 2 + (n : ℝ) ^ 2)))
        ((m : ℝ) ^ 2 / (7 * (k : ℝ) * ((m : ℝ) ^ 2 + (n : ℝ) ^ 2))) (4 / 5))
      (contDiff_gateWindow (1 / 6) ((m : ℝ) ^ 2 / (375 * (k : ℝ) * ((m : ℝ) ^ 2 + (n : ℝ) ^ 2)))
        ((m : ℝ) ^ 2 / (7 * (k : ℝ) * ((m : ℝ) ^ 2 + (n : ℝ) ^ 2))) (4 / 5))) (1 : ℝ))
  have hGd :=
    (contMDiff_sectorEnergy (contMDiff_schrodingerHamiltonian (m := ∞)
      (Matrix.reindex e e (meetProj ((ZMod (J + 1) × Fin 2) × ZMod (J + 1)) K (14 / (k : ℝ))))))
  have hGd0 := releasedObs_nonpos e
    (M := (meetProj ((ZMod (J + 1) × Fin 2) × ZMod (J + 1)) K (14 / (k : ℝ))))
    fun p => arenaObs_coincProj_nonneg _ _ _ p
  have hGdb := abs_releasedObs_le_two e
    (M := (meetProj ((ZMod (J + 1) × Fin 2) × ZMod (J + 1)) K (14 / (k : ℝ))))
    (fun p => abs_arenaObs_coincProj_le_one _ _ _ p)
  have hKc : ContMDiff 𝓘(ℝ, ArenaModel N) 𝓘(ℝ, ℝ) ∞ fun _ : KSigma (N + 1) => (1 : ℝ) :=
    contMDiff_const
  have hhd := scaledTrainF_periodic ((k : ℝ) / (27500 * ((m : ℝ) ^ 2 + (n : ℝ) ^ 2)))
  have hcd := contDiff_scaledTrainF ((k : ℝ) / (27500 * ((m : ℝ) ^ 2 + (n : ℝ) ^ 2)))
  have hhc := scaledTrainF_periodic (-((k : ℝ) / (275 * ((m : ℝ) ^ 2 + (n : ℝ) ^ 2))))
  have hcc := contDiff_scaledTrainF (-((k : ℝ) / (275 * ((m : ℝ) ^ 2 + (n : ℝ) ^ 2))))
  have hw := arcWindow_periodic (1 / 6) (7 / 30) (1 / 6)
  have hcw := contDiff_arcWindow (1 / 6) (7 / 30) (1 / 6)
  have hw0 : ∀ x, 0 ≤ arcWindow (1 / 6) (7 / 30) (1 / 6) x := fun x =>
    arcWindow_nonneg _ _ _ _
  have hK0 : ∀ _s : KSigma (N + 1), (0 : ℝ) ≤ 1 := fun _ => zero_le_one
  have hneg : hhd.deriv_periodic.lift (0 : AddCircle (1 : ℝ)) < 0 := by
    rw [scaledTrainF_deriv_lift_zero]
    have hσ0 : (0 : ℝ) < (k : ℝ) / (27500 * ((m : ℝ) ^ 2 + (n : ℝ) ^ 2)) := by positivity
    linarith
  have habs : |hhd.deriv_periodic.lift (0 : AddCircle (1 : ℝ))|
      = (k : ℝ) / (27500 * ((m : ℝ) ^ 2 + (n : ℝ) ^ 2)) := by
    rw [scaledTrainF_deriv_lift_zero, abs_neg, abs_of_pos (by positivity)]
  have hlam : hhc.deriv_periodic.lift (0 : AddCircle (1 : ℝ))
      = ((k : ℝ) / (275 * ((m : ℝ) ^ 2 + (n : ℝ) ^ 2))) := by
    rw [scaledTrainF_deriv_lift_zero, neg_neg]
  have hlam0 : (0 : ℝ) < ((k : ℝ) / (275 * ((m : ℝ) ^ 2 + (n : ℝ) ^ 2))) := by positivity
  -- the run with the meeting
  obtain ⟨b1, b2, b3⟩ := released_narrowMeeting_shift_bounds (N := N) hD₁ hg hT
    (oneSiteRay ((G : ℕ) : ZMod (K + 1))) hk5 hm hn hmk hnk hmn hmn' hJ hK hθ0 hθ1 e
    (fun u hu0 hu => clockLocalised_ringHop hK4 (by omega) h
      (ringHop_run_le hk5 hmn' hnk hK hh hθ0) u hu0 hu)
  have hmonoA := monotoneOn_stepShift hHs hGd hhd hcd hGd0
    (eventClockStart D₁ (oneSiteRay ((G : ℕ) : ZMod (K + 1))) hm hJ θ hn hK e) hneg.le
    (1250 * ((m : ℝ) ^ 2 + (n : ℝ) ^ 2) * (Real.pi / 2 + 6 / (k : ℝ)) - θ)
  have gZ : ∀ u, (1250 * ((m : ℝ) ^ 2 + (n : ℝ) ^ 2) * (Real.pi / 2 + 6 / (k : ℝ)) - θ)
        - (550 * ((m : ℝ) ^ 2 + (n : ℝ) ^ 2) / (k : ℝ)) ≤ u →
      u ≤ (1250 * ((m : ℝ) ^ 2 + (n : ℝ) ^ 2) * (Real.pi / 2 + 6 / (k : ℝ)) - θ) →
      arcWindow (1 / 6) (7 / 30) (1 / 6)
        (1 / 12 + stepShift hHs hGd hhd hcd
          (eventClockStart D₁ (oneSiteRay ((G : ℕ) : ZMod (K + 1))) hm hJ θ hn hK e) u) = 0 :=
      fun u h1 h2 => by
    have hu0 : 0 ≤ u := (hta.trans hΔt).trans h1
    have e1 := abs_stepShift_sub_le hHs hGd hhd hcd hGdb
      (eventClockStart D₁ (oneSiteRay ((G : ℕ) : ZMod (K + 1))) hm hJ θ hn hK e) h2
    change _ ≤ |hhd.deriv_periodic.lift (0 : AddCircle (1 : ℝ))| * _ at e1
    rw [habs] at e1
    have e2 : (k : ℝ) / (27500 * ((m : ℝ) ^ 2 + (n : ℝ) ^ 2))
        * (2 * ((1250 * ((m : ℝ) ^ 2 + (n : ℝ) ^ 2) * (Real.pi / 2 + 6 / (k : ℝ)) - θ) - u))
        ≤ 1 / 25 := by
      have e21 : (k : ℝ) / (27500 * ((m : ℝ) ^ 2 + (n : ℝ) ^ 2))
          * (2 * (550 * ((m : ℝ) ^ 2 + (n : ℝ) ^ 2) / (k : ℝ))) = 1 / 25 := by
        field_simp
        ring
      rw [← e21]
      exact mul_le_mul_of_nonneg_left (by linarith) (by positivity)
    have e3 := (abs_le.1 e1).2
    have e4 := hmonoA ⟨hu0, h2⟩ ⟨ht2, le_rfl⟩ h2
    dsimp only at e4
    have hnn : 0 ≤ 1 / 12 + stepShift hHs hGd hhd hcd
        (eventClockStart D₁ (oneSiteRay ((G : ℕ) : ZMod (K + 1))) hm hJ θ hn hK e) u - 1 / 6 := by
      linarith
    exact arcWindow_eq_zero (by norm_num) (by norm_num) (by norm_num)
      (by rw [abs_of_nonneg hnn]; linarith) (by rw [abs_of_nonneg hnn]; linarith)
  have d0A := stepShift_zero hHs hGd hhd hcd
    (eventClockStart D₁ (oneSiteRay ((G : ℕ) : ZMod (K + 1))) hm hJ θ hn hK e)
  have gA1 : ∀ u, 0 ≤ u →
      u ≤ (1250 * ((m : ℝ) ^ 2 + (n : ℝ) ^ 2) * (Real.pi / 2 - 1 / (k : ℝ)) - θ) →
      arcWindow (1 / 6) (7 / 30) (1 / 6)
        (1 / 12 + stepShift hHs hGd hhd hcd
          (eventClockStart D₁ (oneSiteRay ((G : ℕ) : ZMod (K + 1))) hm hJ θ hn hK e) u) = 1 :=
      fun u h1 h2 => by
    have e1 := hmonoA ⟨le_rfl, h1.trans (h2.trans hab)⟩ ⟨h1, h2.trans hab⟩ h1
    have e2 := hmonoA ⟨h1, h2.trans hab⟩ ⟨hta, hab⟩ h2
    dsimp only at e1 e2
    rw [d0A] at e1
    exact arcWindow_eq_one (by norm_num) (by norm_num) (by norm_num)
      (by rw [abs_le]; constructor <;> linarith)
  have hcA : Continuous fun u : ℝ => arcWindow (1 / 6) (7 / 30) (1 / 6)
      (1 / 12 + stepShift hHs hGd hhd hcd
        (eventClockStart D₁ (oneSiteRay ((G : ℕ) : ZMod (K + 1))) hm hJ θ hn hK e) u) :=
    hcw.continuous.comp (continuous_const.add (continuous_stepShift_time hHs hGd hhd hcd
      (eventClockStart D₁ (oneSiteRay ((G : ℕ) : ZMod (K + 1))) hm hJ θ hn hK e)))
  have EA : ∀ t : ℝ, stampShift hHs hGd hKc hhd hcd hhc hcc hw hcw
        (eventOneRunStart D₁ (oneSiteRay ((G : ℕ) : ZMod (K + 1))) hm hJ θ hn hK e) t
      = hhc.deriv_periodic.lift (0 : AddCircle (1 : ℝ))
        * ∫ u in (0 : ℝ)..t,
          arcWindow (1 / 6) (7 / 30) (1 / 6)
            (1 / 12 + stepShift hHs hGd hhd hcd
              (eventClockStart D₁ (oneSiteRay ((G : ℕ) : ZMod (K + 1))) hm hJ θ hn hK e) u) :=
    fun t => timerShift_of_lift_eq_zero hHs hGd hKc hhd hcd hhc hcc hw hcw (fun _ => rfl)
      (eventClockStart D₁ (oneSiteRay ((G : ℕ) : ZMod (K + 1))) hm hJ θ hn hK e).1
      (χ := ((((1 / 12 : ℝ) : ℝ) : AddCircle (1 : ℝ)), (0 : AddCircle (1 : ℝ))))
      (ψ := ((((1 / 12 : ℝ) : ℝ) : AddCircle (1 : ℝ)), (0 : AddCircle (1 : ℝ))))
      (scaledTrainF_lift_zero _) (scaledTrainF_lift_zero _) (r₀ := 1 / 12) rfl t
  have hA : stampShift hHs hGd hKc hhd hcd hhc hcc hw hcw
        (eventOneRunStart D₁ (oneSiteRay ((G : ℕ) : ZMod (K + 1))) hm hJ θ hn hK e)
        (1250 * ((m : ℝ) ^ 2 + (n : ℝ) ^ 2) * (Real.pi / 2 + 6 / (k : ℝ)) - θ)
      ≤ ((k : ℝ) / (275 * ((m : ℝ) ^ 2 + (n : ℝ) ^ 2)))
        * ((1250 * ((m : ℝ) ^ 2 + (n : ℝ) ^ 2) * (Real.pi / 2 + 6 / (k : ℝ)) - θ)
          - (550 * ((m : ℝ) ^ 2 + (n : ℝ) ^ 2) / (k : ℝ))) := by
    rw [EA, hlam]
    exact mul_le_mul_of_nonneg_left (integral_le_sub_of_tail_zero hcA hΔ0
      (by linarith) (fun u => arcWindow_le_one _ _ _ _) gZ) hlam0.le
  obtain ⟨τ, bd, hτ1, hbd0, hbd2, hz1⟩ := exists_mem_stampArrivalStarts
    hHs hGd hKc hhd hcd hhc hcc hw hcw
    (eventClockStart D₁ (oneSiteRay ((G : ℕ) : ZMod (K + 1))) hm hJ θ hn hK e)
    (ψ := ((((1 / 12 : ℝ) : ℝ) : AddCircle (1 : ℝ)), (0 : AddCircle (1 : ℝ))))
    (scaledTrainF_lift_zero _) (r₀ := 1 / 12) ⟨by norm_num, by norm_num⟩ rfl hta hab hmonoA
    (lt_of_le_of_lt b1 (by norm_num)) (lt_of_lt_of_le (by norm_num) b2) (by linarith [b3])
  obtain ⟨m1, -, m3⟩ := releasedStamp_numbers θ ha hb hkr
  have hbc : (1250 * ((m : ℝ) ^ 2 + (n : ℝ) ^ 2) * (Real.pi / 2 + 6 / (k : ℝ)) - θ)
      ≤ (1250 * ((m : ℝ) ^ 2 + (n : ℝ) ^ 2) * (Real.pi / 2 + 8 / (k : ℝ)) - θ) :=
    sub_le_sub_right m3 θ
  have hmonoA2 := monotoneOn_stepShift hHs hGd hhd hcd hGd0
    (eventClockStart D₁ (oneSiteRay ((G : ℕ) : ZMod (K + 1))) hm hJ θ hn hK e) hneg.le
    (1250 * ((m : ℝ) ^ 2 + (n : ℝ) ^ 2) * (Real.pi / 2 + 8 / (k : ℝ)) - θ)
  have e12 := abs_stepShift_sub_le hHs hGd hhd hcd hGdb
    (eventClockStart D₁ (oneSiteRay ((G : ℕ) : ZMod (K + 1))) hm hJ θ hn hK e) hbc
  change _ ≤ |hhd.deriv_periodic.lift (0 : AddCircle (1 : ℝ))| * _ at e12
  rw [habs, m1] at e12
  have e12' := (abs_le.1 e12).2
  have e12m := hmonoA2 ⟨ht2, hbc⟩ ⟨ht2.trans hbc, le_rfl⟩ hbc
  dsimp only at e12m
  obtain ⟨τ', bd', hτ1', hbd0', hbd2', hz1'⟩ := exists_mem_stampArrivalStarts
    hHs hGd hKc hhd hcd hhc hcc hw hcw
    (eventClockStart D₁ (oneSiteRay ((G : ℕ) : ZMod (K + 1))) hm hJ θ hn hK e)
    (ψ := ((((1 / 12 : ℝ) : ℝ) : AddCircle (1 : ℝ)), (0 : AddCircle (1 : ℝ))))
    (scaledTrainF_lift_zero _) (r₀ := 1 / 12) ⟨by norm_num, by norm_num⟩ rfl hta
    (hab.trans hbc) hmonoA2
    (lt_of_le_of_lt b1 (by norm_num)) (by linarith) (by linarith)
  -- the run without it
  have d1 := released_narrowAway_shift_le (N := N) (D := D₂) hT
    (oneSiteRay ((G : ℕ) : ZMod (K + 1))) hk5 hm hn hnk hmk hg hJ hK hθ0 hθ1 hDa hDb hDc e
    (fun u hu0 hu => clockLocalised_ringHop hK4 (by omega) h
      (ringHop_run_le hk5 hmn' hnk hK hh hθ0) u hu0 hu)
  have hmonoB := monotoneOn_stepShift hHs hGd hhd hcd hGd0
    (eventClockStart D₂ (oneSiteRay ((G : ℕ) : ZMod (K + 1))) hm hJ θ hn hK e) hneg.le
    (1250 * ((m : ℝ) ^ 2 + (n : ℝ) ^ 2) * (Real.pi / 2 + 6 / (k : ℝ)) - θ)
  have d0B := stepShift_zero hHs hGd hhd hcd
    (eventClockStart D₂ (oneSiteRay ((G : ℕ) : ZMod (K + 1))) hm hJ θ hn hK e)
  have gA : ∀ u, 0 ≤ u →
      u ≤ (1250 * ((m : ℝ) ^ 2 + (n : ℝ) ^ 2) * (Real.pi / 2 + 6 / (k : ℝ)) - θ) →
      arcWindow (1 / 6) (7 / 30) (1 / 6)
        (1 / 12 + stepShift hHs hGd hhd hcd
          (eventClockStart D₂ (oneSiteRay ((G : ℕ) : ZMod (K + 1))) hm hJ θ hn hK e) u) = 1 :=
      fun u h1 h2 => by
    have e1 := hmonoB ⟨le_rfl, h1.trans h2⟩ ⟨h1, h2⟩ h1
    have e2 := hmonoB ⟨h1, h2⟩ ⟨h1.trans h2, le_rfl⟩ h2
    dsimp only at e1 e2
    rw [d0B] at e1
    exact arcWindow_eq_one (by norm_num) (by norm_num) (by norm_num)
      (by rw [abs_le]; constructor <;> linarith)
  have EB : ∀ t : ℝ, stampShift hHs hGd hKc hhd hcd hhc hcc hw hcw
        (eventOneRunStart D₂ (oneSiteRay ((G : ℕ) : ZMod (K + 1))) hm hJ θ hn hK e) t
      = hhc.deriv_periodic.lift (0 : AddCircle (1 : ℝ))
        * ∫ u in (0 : ℝ)..t,
          arcWindow (1 / 6) (7 / 30) (1 / 6)
            (1 / 12 + stepShift hHs hGd hhd hcd
              (eventClockStart D₂ (oneSiteRay ((G : ℕ) : ZMod (K + 1))) hm hJ θ hn hK e) u) :=
    fun t => timerShift_of_lift_eq_zero hHs hGd hKc hhd hcd hhc hcc hw hcw (fun _ => rfl)
      (eventClockStart D₂ (oneSiteRay ((G : ℕ) : ZMod (K + 1))) hm hJ θ hn hK e).1
      (χ := ((((1 / 12 : ℝ) : ℝ) : AddCircle (1 : ℝ)), (0 : AddCircle (1 : ℝ))))
      (ψ := ((((1 / 12 : ℝ) : ℝ) : AddCircle (1 : ℝ)), (0 : AddCircle (1 : ℝ))))
      (scaledTrainF_lift_zero _) (scaledTrainF_lift_zero _) (r₀ := 1 / 12) rfl t
  have hB : stampShift hHs hGd hKc hhd hcd hhc hcc hw hcw
        (eventOneRunStart D₂ (oneSiteRay ((G : ℕ) : ZMod (K + 1))) hm hJ θ hn hK e)
        (1250 * ((m : ℝ) ^ 2 + (n : ℝ) ^ 2) * (Real.pi / 2 + 6 / (k : ℝ)) - θ)
      = ((k : ℝ) / (275 * ((m : ℝ) ^ 2 + (n : ℝ) ^ 2)))
        * (1250 * ((m : ℝ) ^ 2 + (n : ℝ) ^ 2) * (Real.pi / 2 + 6 / (k : ℝ)) - θ) := by
    rw [EB, hlam, integral_eq_of_eq_one ht2 gA]
  have hz1B : (eventOneRunStart D₂ (oneSiteRay ((G : ℕ) : ZMod (K + 1))) hm hJ θ hn hK e)
      ∈ stampZeroStarts hHs hGd hKc hhd hcd hhc hcc hw hcw
        (1250 * ((m : ℝ) ^ 2 + (n : ℝ) ^ 2) * (Real.pi / 2 + 6 / (k : ℝ)) - θ) :=
    mem_stampZeroStarts_of_lift_eq_zero hHs hGd hKc hhd hcd hhc hcc hw hcw
      (eventClockStart D₂ (oneSiteRay ((G : ℕ) : ZMod (K + 1))) hm hJ θ hn hK e)
      (ψ := ((((1 / 12 : ℝ) : ℝ) : AddCircle (1 : ℝ)), (0 : AddCircle (1 : ℝ))))
      (scaledTrainF_lift_zero _) (r₀ := 1 / 12) ⟨by norm_num, by norm_num⟩ rfl hmonoB
      (lt_of_le_of_lt d1 (by norm_num))
  -- the two timers
  have hAB : stampShift hHs hGd hKc hhd hcd hhc hcc hw hcw
        (eventOneRunStart D₁ (oneSiteRay ((G : ℕ) : ZMod (K + 1))) hm hJ θ hn hK e)
        (1250 * ((m : ℝ) ^ 2 + (n : ℝ) ^ 2) * (Real.pi / 2 + 6 / (k : ℝ)) - θ)
        + 7 / 6 + 2 * (1 / 200)
      ≤ stampShift hHs hGd hKc hhd hcd hhc hcc hw hcw
        (eventOneRunStart D₂ (oneSiteRay ((G : ℕ) : ZMod (K + 1))) hm hJ θ hn hK e)
        (1250 * ((m : ℝ) ^ 2 + (n : ℝ) ^ 2) * (Real.pi / 2 + 6 / (k : ℝ)) - θ) := by
    have e1 : ((k : ℝ) / (275 * ((m : ℝ) ^ 2 + (n : ℝ) ^ 2)))
        * ((1250 * ((m : ℝ) ^ 2 + (n : ℝ) ^ 2) * (Real.pi / 2 + 6 / (k : ℝ)) - θ)
          - (550 * ((m : ℝ) ^ 2 + (n : ℝ) ^ 2) / (k : ℝ)))
        = ((k : ℝ) / (275 * ((m : ℝ) ^ 2 + (n : ℝ) ^ 2)))
          * (1250 * ((m : ℝ) ^ 2 + (n : ℝ) ^ 2) * (Real.pi / 2 + 6 / (k : ℝ)) - θ) - 2 := by
      field_simp
      ring
    rw [hB]
    linarith
  have hzA : (eventOneRunStart D₁ (oneSiteRay ((G : ℕ) : ZMod (K + 1))) hm hJ θ hn hK e)
      ∈ timerStarts hHs hGd hKc hhd hcd hhc hcc hw hcw
        (eventOneRunStart D₁ (oneSiteRay ((G : ℕ) : ZMod (K + 1))) hm hJ θ hn hK e)
        (1250 * ((m : ℝ) ^ 2 + (n : ℝ) ^ 2) * (Real.pi / 2 + 6 / (k : ℝ)) - θ) (1 / 200) :=
    ⟨by rw [sub_self, abs_zero]; norm_num,
      by
        show 0 < hhc.deriv_periodic.lift (0 : AddCircle (1 : ℝ))
        rw [hlam]
        exact hlam0,
      ⟨1 / 12, ⟨by norm_num, by norm_num⟩, rfl⟩⟩
  have hzB : (eventOneRunStart D₂ (oneSiteRay ((G : ℕ) : ZMod (K + 1))) hm hJ θ hn hK e)
      ∈ timerStarts hHs hGd hKc hhd hcd hhc hcc hw hcw
        (eventOneRunStart D₂ (oneSiteRay ((G : ℕ) : ZMod (K + 1))) hm hJ θ hn hK e)
        (1250 * ((m : ℝ) ^ 2 + (n : ℝ) ^ 2) * (Real.pi / 2 + 6 / (k : ℝ)) - θ) (1 / 200) :=
    ⟨by rw [sub_self, abs_zero]; norm_num,
      by
        show 0 < hhc.deriv_periodic.lift (0 : AddCircle (1 : ℝ))
        rw [hlam]
        exact hlam0,
      ⟨1 / 12, ⟨by norm_num, by norm_num⟩, rfl⟩⟩
  refine ⟨_, _, ((isOpen_stampArrivalStarts hHs hGd hKc hhd hcd hhc hcc hw hcw τ bd _).inter
      (isOpen_stampArrivalStarts hHs hGd hKc hhd hcd hhc hcc hw hcw τ' bd' _)).inter
      (isOpen_timerStarts hHs hGd hKc hhd hcd hhc hcc hw hcw _ _ _),
    (isOpen_stampZeroStarts hHs hGd hKc hhd hcd hhc hcc hw hcw _).inter
      (isOpen_timerStarts hHs hGd hKc hhd hcd hhc hcc hw hcw _ _ _),
    ⟨⟨hz1, hz1'⟩, hzA⟩, ⟨hz1B, hzB⟩, fun t ht htt => ?_, fun z hz z' hz' => ?_⟩
  · have sA : stampShift hHs hGd hKc hhd hcd hhc hcc hw hcw
          (eventOneRunStart D₁ (oneSiteRay ((G : ℕ) : ZMod (K + 1))) hm hJ θ hn hK e) t
        = ((k : ℝ) / (275 * ((m : ℝ) ^ 2 + (n : ℝ) ^ 2))) * t := by
      rw [EA, hlam, integral_eq_of_eq_one ht fun u h1 h2 => gA1 u h1 (h2.trans htt)]
    have sB : stampShift hHs hGd hKc hhd hcd hhc hcc hw hcw
          (eventOneRunStart D₂ (oneSiteRay ((G : ℕ) : ZMod (K + 1))) hm hJ θ hn hK e) t
        = ((k : ℝ) / (275 * ((m : ℝ) ^ 2 + (n : ℝ) ^ 2))) * t := by
      rw [EB, hlam, integral_eq_of_eq_one ht fun u h1 h2 => gA u h1 ((h2.trans htt).trans hab)]
    have hcA := timer_isTickCount hHs hGd hKc hhd hcd hhc hcc hw hcw hw0 hK0
      (eventOneRunStart D₁ (oneSiteRay ((G : ℕ) : ZMod (K + 1))) hm hJ θ hn hK e) hzA.2.1.le ht
    have hcB := timer_isTickCount hHs hGd hKc hhd hcd hhc hcc hw hcw hw0 hK0
      (eventOneRunStart D₂ (oneSiteRay ((G : ℕ) : ZMod (K + 1))) hm hJ θ hn hK e) hzB.2.1.le ht
    rw [sA] at hcA
    rw [sB] at hcB
    exact ⟨_, (TickReadout.mem_event_startFact _ _ _ _ _).2 hcA,
      (TickReadout.mem_event_startFact _ _ _ _ _).2 hcB⟩
  · obtain ⟨c0, c1⟩ := stampArrivalStarts_counts hHs hGd hKc hhd hcd hhc hcc hw hcw
      hτ1 hbd0 hbd2 hz.1.1
    obtain ⟨-, c2⟩ := stampArrivalStarts_counts hHs hGd hKc hhd hcd hhc hcc hw hcw
      hτ1' hbd0' hbd2' hz.1.2
    have c0' := stampZeroStarts_count hHs hGd hKc hhd hcd hhc hcc hw hcw hz'.1
    obtain ⟨c, c', hc, hc', hlt⟩ := timer_counts_lt hHs hGd hKc hhd hcd hhc hcc hw hcw hw0 hK0
      ht2 hz.2 hz'.2 hAB
    refine ⟨TickReadout.recordArrives_of_facts _ (1 : Fin 3) ht2 ?_ ?_ ?_,
      fun T hT1 hT2 => ?_, c, c', ?_, ?_, hlt⟩
    · exact (TickReadout.mem_event_startFact _ _ _ _ _).2 c0
    · exact (TickReadout.mem_event_startFact _ _ _ _ _).2 c1
    · exact (TickReadout.mem_event_startFact _ _ _ _ _).2 c0'
    · exact (TickReadout.mem_event_startFact _ _ _ _ _).2
        ⟨c1.1.mono_time hT1, fun h => c2.2 (h.mono_time hT2)⟩
    · exact (TickReadout.mem_event_startFact _ _ _ _ _).2 hc
    · exact (TickReadout.mem_event_startFact _ _ _ _ _).2 hc'

end Instance

end CSD.RecordLayer

end
