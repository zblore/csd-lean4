/-
Copyright (c) 2026 Zayn Blore. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zayn Blore
-/
module

public import CsdLean4.RecordLayer.UnifiedReleasedLocated

/-!
# The released return: a late event, and the count that waits for it

**Category:** 7-SigmaLayer (the record layer). BACKLOG #437 (obligation UO-26, the mechanism
of UA-22; link L2 of the skeleton, `specs/unified-record-spacetime-plan.md` §9.4, condition
R5; route (γ6b) of the task plans).

In `released_located_instance` (UD-283) the event happens early: its time is smaller than the
error of the count's time, and the reading "count `0`" is taken before the return carrier
could arrive even if it were released at the start. Here the event carrier is a fine packet
too, of its own index `m` on its own ring, read on the far half of that ring. Its occupancy
of that half is at most `1/(100k)` until `1250 m² (π/2 − 1/k)` and at least `1 − 1/(100k)`
from `1250 m² (π/2 + 1/k)`: the event has the time `625π m²` within the relative margin
`2/(πk)`. The return carrier is the fine packet of index `n`, with transit time `625π n²`.

* ★★★ `released_detector_late_records_of_occupancy` — the abstract statement with the first
  reading after the event's start: "count `0` at `t₁`" needs `c (t₁ − s₁) ≤ τ₁` and no longer
  `c t₁ ≤ τ₁`, where `s₁` is the time up to which the event's occupancy is small;
* `releasedLate_gate`, `releasedLate_detector`, `releasedLate_times` — the numbers: the
  window and the two rates, and the order of the times;
* ★★★ `released_late_instance` — for `k ≥ 2`, `m, n ≥ 100 k³` and
  `7 (m² + n²) ≤ 3 k n²` the detector counts `0` at the flow time
  `1250 (m² + n²)(π/2 − 1/k)` and `1` at `1250 (m² + n²)(π/2 + 6/k)`;
* ★★★ `released_late_idle_instance` — its control: with the event pointer coupled to nothing
  the detector counts `0` at the later time;
* ★★ `releasedLate_window` — both times are within the relative distance `4/k` of
  `625π (m² + n²)`, the event's time plus the return's transit time;
* ★★ `releasedLate_separated` — for `k ≥ 6`, if `m'² + n² ≥ 2 (m² + n²)` the time at which
  the run with the event index `m'` still counts `0` is later than the time at which the run
  with the index `m` counts `1`.

## Honest scope

⚠️ **The event is made late by its ring, not by where its carrier starts.** The event's time
`625π m²` is set by the index `m` of the event carrier's ring (its length and hop). Two
event times are two arenas. No theorem here moves the event inside one arena.

⚠️ **The prediction uses supplied numbers.** Both velocities are `4/5` (UA-8), both distances
are a quarter of a ring, and `c = 1` (UA-22). With another `c` the second term is divided by
`c`. By the test of UO-32 this is the arena's parameters restated and not a limiting speed.

⚠️ **A family of arenas, not one system.** Both rings, the two pointers' rates and the window
are fitted to `m`, `n` and `k`. The hypothesis `7 (m² + n²) ≤ 3 k n²` bounds the event's
time by about `0.43 k` transit times.

⚠️ **`δ` holds the gate's and the detector's reading times.** The window opens after the
event's occupancy has been high for `1250 m²/k`, and the detector needs the flow time
`5000 (m² + n²)/k` at full occupancy to count.

⚠️ **One fibre** (both second angles `0`, a null set), a product ray, the event's pointer a
gate that is not read, the event one carrier reaching a region and not the meeting of
UD-261. All times are flow times (UA-7): no clock at the receiver reads them (R7).

References: `specs/BACKLOG.md` #437; `specs/unified-record-spacetime-plan.md` (UA-8, UA-20,
UA-22, UO-26, UO-32, UD-108, UD-282, UD-283, UD-284; §9.4, R5);
`specs/unified-records-spacetime-task-plans.md` (§9, route (γ6b));
`RecordLayer/UnifiedReleasedLocated.lean` (`arenaObs_farHalf_finePacket_le`,
`le_arenaObs_farHalf_finePacket`, `released_located_instance`);
`RecordLayer/UnifiedReleasedInstance.lean` (`released_detector_records_of_occupancy`,
`released_detector_idle_record_of_occupancy`); `RecordLayer/UnifiedReleasedBounds.lean`
(`returnClock_le_of_obs_le`, `released_detector_records_of_shift`);
`RecordLayer/UnifiedFineTransit.lean` (`finePacket`); `RecordLayer/ArcWindow.lean`
(`gateWindow`); `specs/future-work.md`.
-/

@[expose] public section

noncomputable section

open CSD.CV CSD.LF4 CSD.SigmaLayer Projectivization Matrix.UnitaryGroup MeasureTheory
open NormedSpace Set
open scoped Manifold ContDiff Matrix Matrix.Norms.L2Operator LinearAlgebra.Projectivization
open scoped Topology Kronecker

namespace CSD.RecordLayer

/-! ### The first reading after the event's start -/

section Occupancy

variable {ι κ : Type*} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]
  {Ha P : Matrix ι ι ℂ} {HR : Matrix κ κ ℂ} {f b h : ℝ → ℝ} {N : ℕ}
  (e : ι × κ ≃ Fin (N + 1))

set_option synthInstance.maxSize 1024 in
/-- ★★★ **The arrival record of the released return, with the first reading after the
event's start.** The hypotheses of `released_detector_records_of_occupancy`, with
`c t₁ ≤ τ₁` replaced by `s₁ ≤ t₁` and `c (t₁ − s₁) ≤ τ₁`: the clock does not start before
the event's occupancy does, so the detector still counts `0` at a time `t₁` that is later
than `s₁` by up to the return carrier's quiet time. -/
theorem released_detector_late_records_of_occupancy (hHa : Ha.IsHermitian)
    (hP : P.IsHermitian) (hHR : HR.IsHermitian) (hf : Function.Periodic f 1)
    (hb : Function.Periodic b 1) (hh : Function.Periodic h 1) (hcf : ContDiff ℝ ∞ f)
    (hcb : ContDiff ℝ ∞ b) (hch : ContDiff ℝ ∞ h) (p₀ : CPN (N + 1)) {c : ℝ} (hc0 : 0 ≤ c)
    {Q : Matrix κ κ ℂ} (hQ0 : ∀ p : GenArena κ, 0 ≤ arenaObs Q p)
    (hQ1 : ∀ p : GenArena κ, arenaObs Q p ≤ 1) (pa : GenArena ι) (r : GenArena κ)
    {a₀ δ lo hi : ℝ} (hb0 : ∀ x, 0 ≤ b x) (hb1 : ∀ x, b x ≤ 1)
    (hbz : ∀ x, a₀ ≤ x → x ≤ a₀ + δ → b x = 0)
    (hbo : ∀ x, a₀ + lo ≤ x → x ≤ a₀ + hi → b x = 1) {φ : AddCircle (1 : ℝ)}
    (hκ : 0 ≤ -2 * hf.deriv_periodic.lift φ) {χ : KTorus} (hχ : χ ∈ readyArc 2)
    (h0 : hh.lift χ.2 = 0) (hρ : 0 ≤ -2 * hh.deriv_periodic.lift χ.2)
    {s₁ s₂ s₃ t₁ u₂ t τ₁ τ₂ τ₃ ε q ε' q' : ℝ} (hs₁ : 0 ≤ s₁) (hs₂ : 0 ≤ s₂)
    (hs₂₃ : s₂ ≤ s₃) (hs₃u : s₃ ≤ u₂) (hs₁u : s₁ ≤ u₂) (hs₁t : s₁ ≤ t₁) (ht₁t : t₁ ≤ t)
    (hu₂t : u₂ ≤ t)
    (hP0 : ∀ s, 0 ≤ s → s ≤ t →
      0 ≤ arenaObs P (arenaKick (idxCarrierU hHa hP hf φ s) pa))
    (hP1 : ∀ s, 0 ≤ s → s ≤ t →
      arenaObs P (arenaKick (idxCarrierU hHa hP hf φ s) pa) ≤ 1)
    (hPε : ∀ s, 0 ≤ s → s ≤ s₁ →
      arenaObs P (arenaKick (idxCarrierU hHa hP hf φ s) pa) ≤ ε)
    (hPq : ∀ s, s₂ ≤ s → s ≤ s₃ →
      q ≤ arenaObs P (arenaKick (idxCarrierU hHa hP hf φ s) pa))
    (hδ : -2 * hf.deriv_periodic.lift φ * (ε * s₁) ≤ δ)
    (hlo : lo ≤ -2 * hf.deriv_periodic.lift φ * (q * (s₃ - s₂)))
    (hhi : -2 * hf.deriv_periodic.lift φ * t ≤ hi)
    (hQε : ∀ τ, 0 ≤ τ → τ ≤ τ₁ → arenaObs Q (arenaKick (idxFreeU hHR τ) r) ≤ ε')
    (hQq : ∀ τ, τ₂ ≤ τ → τ ≤ τ₃ → q' ≤ arenaObs Q (arenaKick (idxFreeU hHR τ) r))
    (hτ₁ : c * (t₁ - s₁) ≤ τ₁) (hτ₂ : τ₂ ≤ c * (u₂ - s₃)) (hτ₃ : c * (t - s₁) ≤ τ₃)
    (hearly : -2 * hh.deriv_periodic.lift χ.2 * (ε' * t₁) ≤ 1 / 6)
    (hlate : 1 / 3 ≤ -2 * hh.deriv_periodic.lift χ.2 * (q' * (t - u₂)))
    (hmax : -2 * hh.deriv_periodic.lift χ.2 * (ε' * t₁ + (t - t₁)) ≤ 2 / 3) :
    (((idxArenaEquiv e (prodRay pa r), ((a₀ : AddCircle (1 : ℝ)), φ)), χ) :
        KSigma (N + 1) × KTorus)
      ∈ compatibleSet (releasedDetectorReadout e Ha P HR hf hb hh hcf hcb hch c Q r p₀).semantics
        [TickReadout.startFact true t₁ 0, TickReadout.startFact true t 1] := by
  have hbc : Continuous b := hcb.continuous
  have ht₁ : 0 ≤ t₁ := hs₁.trans hs₁t
  have ht : 0 ≤ t := ht₁.trans ht₁t
  have hu₂ : 0 ≤ u₂ := hs₁.trans hs₁u
  have hs₁t' : s₁ ≤ t := hs₁t.trans ht₁t
  have hε0 : 0 ≤ ε := (hP0 0 le_rfl ht).trans (hPε 0 le_rfl hs₁)
  have hτ₁0 : 0 ≤ τ₁ := (mul_nonneg hc0 (sub_nonneg.2 hs₁t)).trans hτ₁
  have hck1 : ∀ u, 0 ≤ u → u ≤ t₁ → 0 ≤ returnClock hHa hP hf b c pa a₀ φ u
      ∧ returnClock hHa hP hf b c pa a₀ φ u ≤ τ₁ := fun u hu0 hu1 => by
    refine ⟨returnClock_nonneg hHa hP hf hb0 hc0 pa a₀ φ hu0, ?_⟩
    rcases le_total u s₁ with hus | hsu
    · have hle := returnClock_le_of_obs_le hHa hP hf hκ hbc hb1 hc0 hbz (pa := pa) hu0
        (le_refl u) (fun s hs hsu => hP0 s hs (hsu.trans (hus.trans hs₁t')))
        (fun s hs hsu => hPε s hs (hsu.trans hus))
        ((mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hus hε0) hκ).trans hδ)
      rw [sub_self, mul_zero] at hle
      exact hle.trans hτ₁0
    · exact (returnClock_le_of_obs_le hHa hP hf hκ hbc hb1 hc0 hbz hs₁ hsu
        (fun s hs hss => hP0 s hs (hss.trans hs₁t')) hPε hδ).trans
        ((mul_le_mul_of_nonneg_left (by linarith) hc0).trans hτ₁)
  have e1 := returnDetectorShift_le_of_clock hHa hP hHR hf hh hbc c hQ1 pa r a₀ φ hρ ht₁
    le_rfl hck1 hQε
  rw [sub_self, add_zero] at e1
  have e2 := returnDetectorShift_le_of_clock hHa hP hHR hf hh hbc c hQ1 pa r a₀ φ hρ ht₁
    ht₁t hck1 hQε
  have hck2 : ∀ u, u₂ ≤ u → u ≤ t → τ₂ ≤ returnClock hHa hP hf b c pa a₀ φ u
      ∧ returnClock hHa hP hf b c pa a₀ φ u ≤ τ₃ := fun u hu2 hut => by
    constructor
    · refine hτ₂.trans ((mul_le_mul_of_nonneg_left (by linarith) hc0).trans
        (le_returnClock_of_dwell hHa hP hf hκ hbc hb0 hc0 hbo hs₂ hs₂₃ (hs₃u.trans hu2)
          (fun s hs hsu => hP0 s hs (hsu.trans hut))
          (fun s hs hsu => hP1 s hs (hsu.trans hut)) hPq hlo
          ((mul_le_mul_of_nonneg_left hut hκ).trans hhi)))
    · refine (returnClock_le_of_obs_le hHa hP hf hκ hbc hb1 hc0 hbz hs₁ (hs₁u.trans hu2)
        (fun s hs hss => hP0 s hs (hss.trans hs₁t')) hPε hδ).trans
        ((mul_le_mul_of_nonneg_left (by linarith) hc0).trans hτ₃)
  have e3 := le_returnDetectorShift_of_clock hHa hP hHR hf hh hbc c hQ0 pa r a₀ φ hρ hu₂
    hu₂t hck2 hQq
  exact released_detector_records_of_shift e hHa hP hHR hf hb hh hcf hcb hch p₀ c hQ0 pa r a₀
    φ hχ h0 hρ ht₁ ht (e1.trans hearly) (hlate.trans e3) (e2.trans hmax)

end Occupancy

/-! ### The numbers of the late event -/

/-- The window and the event pointer's rate `1/(7500 (a + b))`, for `a = m²`, `b = n²` and
the margin `1/κ`: the window `gateWindow (1/6) δ lo (4/5)` with `δ = a/(375 κ (a + b))` and
`lo = a/(7 κ (a + b))` is well formed, the pointer moves at most `δ` before the event's
start, at least `lo` during the dwell, and at most `4/5` up to the second reading. -/
theorem releasedLate_gate {a b κ : ℝ} (ha : 0 < a) (hb : 0 < b) (hκ : 2 ≤ κ) :
    0 ≤ a / (375 * κ * (a + b))
      ∧ a / (375 * κ * (a + b)) < a / (7 * κ * (a + b))
      ∧ a / (7 * κ * (a + b)) ≤ 4 / 5
      ∧ a / (7 * κ * (a + b)) + 4 / 5 ≤ 1
      ∧ 1 / (7500 * (a + b)) * (1 / (100 * κ) * (1250 * a * (Real.pi / 2 - 1 / κ)))
        ≤ a / (375 * κ * (a + b))
      ∧ a / (7 * κ * (a + b))
        ≤ 1 / (7500 * (a + b)) * ((1 - 1 / (100 * κ))
          * (1250 * a * (Real.pi / 2 + 2 / κ) - 1250 * a * (Real.pi / 2 + 1 / κ)))
      ∧ 1 / (7500 * (a + b)) * (1250 * (a + b) * (Real.pi / 2 + 6 / κ)) ≤ 4 / 5 := by
  have hk0 : 0 < κ := by linarith
  have hS : 0 < a + b := by linarith
  have hπ1 := Real.pi_gt_d2
  have hπ2 := Real.pi_lt_d2
  have hx0 : 0 < 1 / κ := by positivity
  have hx1 : 1 / κ ≤ 1 / 2 := one_div_le_one_div_of_le (by norm_num) hκ
  have h6x : 6 / κ = 6 * (1 / κ) := by ring
  have hk100 : 1 / (100 * κ) ≤ 1 / 200 :=
    one_div_le_one_div_of_le (by norm_num) (by linarith)
  have hk100' : 0 < 1 / (100 * κ) := by positivity
  have hy0 : 0 < a / (κ * (a + b)) := by positivity
  have hy1 : a / (κ * (a + b)) ≤ 1 / 2 := by
    rw [div_le_iff₀ (by positivity)]
    linarith [mul_le_mul_of_nonneg_right hκ hS.le]
  have ew1 : a / (375 * κ * (a + b)) = a / (κ * (a + b)) / 375 := by
    field_simp
  have ew2 : a / (7 * κ * (a + b)) = a / (κ * (a + b)) / 7 := by
    field_simp
  have g1 : 1 / (7500 * (a + b)) * (1 / (100 * κ) * (1250 * a * (Real.pi / 2 - 1 / κ)))
      = a / (κ * (a + b)) * ((Real.pi / 2 - 1 / κ) / 600) := by
    field_simp
    ring
  have g1' : (Real.pi / 2 - 1 / κ) / 600 ≤ 1 / 375 := by linarith
  have g2 : 1 / (7500 * (a + b)) * ((1 - 1 / (100 * κ))
      * (1250 * a * (Real.pi / 2 + 2 / κ) - 1250 * a * (Real.pi / 2 + 1 / κ)))
      = a / (κ * (a + b)) * ((1 - 1 / (100 * κ)) / 6) := by
    field_simp
    ring
  have g2' : (1 : ℝ) / 7 ≤ (1 - 1 / (100 * κ)) / 6 := by linarith
  have g3 : 1 / (7500 * (a + b)) * (1250 * (a + b) * (Real.pi / 2 + 6 / κ))
      = (Real.pi / 2 + 6 / κ) / 6 := by
    field_simp
    ring
  have m1 := mul_le_mul_of_nonneg_left g1' hy0.le
  have m2 := mul_le_mul_of_nonneg_left g2' hy0.le
  refine ⟨by positivity, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [ew1, ew2]
    linarith
  · rw [ew2]
    linarith
  · rw [ew2]
    linarith
  · rw [g1, ew1]
    linarith
  · rw [g2, ew2]
    linarith
  · rw [g3]
    linarith

/-- The detector's rate `κ/(13750 S)`, for `S = m² + n²` and the margin `1/κ`: the
displacement is at most `1/6` at the first reading, between `1/3` and `2/3` at the second,
and at most `1/6` at the second reading when the occupancy stays at most `1/(100κ)`. -/
theorem releasedLate_detector {S κ : ℝ} (hS : 0 < S) (hκ : 2 ≤ κ) :
    κ / (13750 * S) * (1 / (100 * κ) * (1250 * S * (Real.pi / 2 - 1 / κ))) ≤ 1 / 6
      ∧ 1 / 3 ≤ κ / (13750 * S) * ((1 - 1 / (100 * κ))
          * (1250 * S * (Real.pi / 2 + 6 / κ) - 1250 * S * (Real.pi / 2 + 2 / κ)))
      ∧ κ / (13750 * S) * (1 / (100 * κ) * (1250 * S * (Real.pi / 2 - 1 / κ))
          + (1250 * S * (Real.pi / 2 + 6 / κ) - 1250 * S * (Real.pi / 2 - 1 / κ))) ≤ 2 / 3
      ∧ κ / (13750 * S) * (1 / (100 * κ) * (1250 * S * (Real.pi / 2 + 6 / κ))) ≤ 1 / 6 := by
  have hk0 : 0 < κ := by linarith
  have hπ1 := Real.pi_gt_d2
  have hπ2 := Real.pi_lt_d2
  have hx0 : 0 < 1 / κ := by positivity
  have hx1 : 1 / κ ≤ 1 / 2 := one_div_le_one_div_of_le (by norm_num) hκ
  have h6x : 6 / κ = 6 * (1 / κ) := by ring
  have hk100 : 1 / (100 * κ) ≤ 1 / 200 :=
    one_div_le_one_div_of_le (by norm_num) (by linarith)
  have d1 : κ / (13750 * S) * (1 / (100 * κ) * (1250 * S * (Real.pi / 2 - 1 / κ)))
      = (Real.pi / 2 - 1 / κ) / 1100 := by
    field_simp
    ring
  have d2 : κ / (13750 * S) * ((1 - 1 / (100 * κ))
      * (1250 * S * (Real.pi / 2 + 6 / κ) - 1250 * S * (Real.pi / 2 + 2 / κ)))
      = 4 / 11 * (1 - 1 / (100 * κ)) := by
    field_simp
    ring
  have d3 : κ / (13750 * S) * (1 / (100 * κ) * (1250 * S * (Real.pi / 2 - 1 / κ))
      + (1250 * S * (Real.pi / 2 + 6 / κ) - 1250 * S * (Real.pi / 2 - 1 / κ)))
      = (Real.pi / 2 - 1 / κ) / 1100 + 7 / 11 := by
    field_simp
    ring
  have d4 : κ / (13750 * S) * (1 / (100 * κ) * (1250 * S * (Real.pi / 2 + 6 / κ)))
      = (Real.pi / 2 + 6 / κ) / 1100 := by
    field_simp
    ring
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [d1]
    linarith
  · rw [d2]
    linarith
  · rw [d3]
    linarith
  · rw [d4]
    linarith

/-- The order of the times, for `a = m²`, `b = n²`, the margin `1/κ` and
`7 (a + b) ≤ 3 κ b`. With `s₁ = 1250 a (π/2 − 1/κ)`, `s₂ = 1250 a (π/2 + 1/κ)`,
`s₃ = 1250 a (π/2 + 2/κ)`, `t₁ = 1250 (a + b)(π/2 − 1/κ)`, `u₂ = 1250 (a + b)(π/2 + 2/κ)`,
`t = 1250 (a + b)(π/2 + 6/κ)` and the return carrier's times `τ₁ = 1250 b (π/2 − 1/κ)`,
`τ₂ = 1250 b (π/2 + 1/κ)`, `τ₃ = 1250 b (3π/2 − 1/κ)`. -/
theorem releasedLate_times {a b κ : ℝ} (ha : 0 < a) (hb : 0 < b) (hκ : 2 ≤ κ)
    (h : 7 * (a + b) ≤ 3 * κ * b) :
    0 ≤ 1250 * a * (Real.pi / 2 - 1 / κ)
      ∧ 0 ≤ 1250 * a * (Real.pi / 2 + 1 / κ)
      ∧ 1250 * a * (Real.pi / 2 + 1 / κ) ≤ 1250 * a * (Real.pi / 2 + 2 / κ)
      ∧ 1250 * a * (Real.pi / 2 + 2 / κ) ≤ 1250 * (a + b) * (Real.pi / 2 + 2 / κ)
      ∧ 1250 * a * (Real.pi / 2 - 1 / κ) ≤ 1250 * (a + b) * (Real.pi / 2 + 2 / κ)
      ∧ 1250 * a * (Real.pi / 2 - 1 / κ) ≤ 1250 * (a + b) * (Real.pi / 2 - 1 / κ)
      ∧ 1250 * (a + b) * (Real.pi / 2 - 1 / κ) ≤ 1250 * (a + b) * (Real.pi / 2 + 6 / κ)
      ∧ 1250 * (a + b) * (Real.pi / 2 + 2 / κ) ≤ 1250 * (a + b) * (Real.pi / 2 + 6 / κ)
      ∧ 1250 * a * (Real.pi / 2 + 2 / κ) ≤ 1250 * a * (3 * Real.pi / 2 - 1 / κ)
      ∧ 1 * (1250 * (a + b) * (Real.pi / 2 - 1 / κ) - 1250 * a * (Real.pi / 2 - 1 / κ))
        ≤ 1250 * b * (Real.pi / 2 - 1 / κ)
      ∧ 1250 * b * (Real.pi / 2 + 1 / κ)
        ≤ 1 * (1250 * (a + b) * (Real.pi / 2 + 2 / κ) - 1250 * a * (Real.pi / 2 + 2 / κ))
      ∧ 1 * (1250 * (a + b) * (Real.pi / 2 + 6 / κ) - 1250 * a * (Real.pi / 2 - 1 / κ))
        ≤ 1250 * b * (3 * Real.pi / 2 - 1 / κ)
      ∧ 0 ≤ 1250 * b * (Real.pi / 2 - 1 / κ)
      ∧ 0 ≤ 1250 * (a + b) * (Real.pi / 2 + 6 / κ) := by
  have hk0 : 0 < κ := by linarith
  have hπ1 := Real.pi_gt_d2
  have hx0 : 0 < 1 / κ := by positivity
  have hx1 : 1 / κ ≤ 1 / 2 := one_div_le_one_div_of_le (by norm_num) hκ
  have h2x : 2 / κ = 2 * (1 / κ) := by ring
  have h6x : 6 / κ = 6 * (1 / κ) := by ring
  have hmx : 7 * (a * (1 / κ) + b * (1 / κ)) ≤ 3 * b := by
    have h1 := mul_le_mul_of_nonneg_right h hx0.le
    have e1 : 3 * κ * b * (1 / κ) = 3 * b := by
      field_simp
    rw [e1] at h1
    linarith
  rw [h2x, h6x]
  generalize 1 / κ = x at hx0 hx1 hmx ⊢
  have haπ1 : 3.14 * a < a * Real.pi := by nlinarith
  have hbπ1 : 3.14 * b < b * Real.pi := by nlinarith
  have hax0 : 0 < a * x := mul_pos ha hx0
  have hax1 : a * x ≤ a / 2 := by nlinarith
  have hbx0 : 0 < b * x := mul_pos hb hx0
  have hbx1 : b * x ≤ b / 2 := by nlinarith
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> nlinarith

/-! ### The late event -/

section Late

variable {N : ℕ}

set_option synthInstance.maxSize 1024 in
/-- ★★★ **The released return with a late event.** The event carrier is the fine packet of
index `m` on a ring of `J + 1 ≥ 640000 m³` sites, read on the far half of that ring; its
pointer has the profile `(1/(15000 (m² + n²))) · trainF` and starts at the angle `1/6` on the
fibre `0`. The window is
`gateWindow (1/6) (m²/(375 k (m² + n²))) (m²/(7 k (m² + n²))) (4/5)` and `c = 1`. The return
carrier is the fine packet of index `n` on a ring of `K + 1 ≥ 640000 n³` sites, with the
detector on the far half; the detector's profile is `(k/(27500 (m² + n²))) · trainF`. For
`k ≥ 2`, `m, n ≥ 100 k³` and `7 (m² + n²) ≤ 3 k n²` the start of the run is in the
compatible region of "the detector has counted `0` at the flow time
`1250 (m² + n²)(π/2 − 1/k)`" and "the detector has counted `1` at
`1250 (m² + n²)(π/2 + 6/k)`". -/
theorem released_late_instance {J K m n k : ℕ} (hk : 2 ≤ k) (hm : 0 < m) (hn : 0 < n)
    (hmk : 100 * k ^ 3 ≤ m) (hnk : 100 * k ^ 3 ≤ n)
    (hmn : 7 * (m ^ 2 + n ^ 2) ≤ 3 * k * n ^ 2) (hJ : 640000 * m ^ 3 ≤ J + 1)
    (hK : 640000 * n ^ 3 ≤ K + 1)
    (e : (ZMod (J + 1) × Fin 2) × (ZMod (K + 1) × Fin 2) ≃ Fin (N + 1))
    (p₀ : CPN (N + 1)) :
    (((idxArenaEquiv e (prodRay
          (chainRay (finePacket (L := J + 1) m 0) (finePacket_ne_zero hm hJ))
          (chainRay (finePacket (L := K + 1) n 0) (finePacket_ne_zero hn hK))),
        ((((1 / 6 : ℝ) : ℝ) : AddCircle (1 : ℝ)), (0 : AddCircle (1 : ℝ)))), arrivalFibre) :
        KSigma (N + 1) × KTorus)
      ∈ compatibleSet (releasedDetectorReadout e
          (diracHam (L := J + 1) (fineHop m (J + 1)) 3)
          (regionProj (farHalf (J + 1)))
          (diracHam (L := K + 1) (fineHop n (K + 1)) 3)
          (scaledTrainF_periodic (1 / (15000 * ((m : ℝ) ^ 2 + (n : ℝ) ^ 2))))
          (gateWindow_periodic (1 / 6)
            ((m : ℝ) ^ 2 / (375 * (k : ℝ) * ((m : ℝ) ^ 2 + (n : ℝ) ^ 2)))
            ((m : ℝ) ^ 2 / (7 * (k : ℝ) * ((m : ℝ) ^ 2 + (n : ℝ) ^ 2))) (4 / 5))
          (scaledTrainF_periodic ((k : ℝ) / (27500 * ((m : ℝ) ^ 2 + (n : ℝ) ^ 2))))
          (contDiff_scaledTrainF (1 / (15000 * ((m : ℝ) ^ 2 + (n : ℝ) ^ 2))))
          (contDiff_gateWindow (1 / 6)
            ((m : ℝ) ^ 2 / (375 * (k : ℝ) * ((m : ℝ) ^ 2 + (n : ℝ) ^ 2)))
            ((m : ℝ) ^ 2 / (7 * (k : ℝ) * ((m : ℝ) ^ 2 + (n : ℝ) ^ 2))) (4 / 5))
          (contDiff_scaledTrainF ((k : ℝ) / (27500 * ((m : ℝ) ^ 2 + (n : ℝ) ^ 2)))) 1
          (regionProj (farHalf (K + 1)))
          (chainRay (finePacket (L := K + 1) n 0) (finePacket_ne_zero hn hK)) p₀).semantics
        [TickReadout.startFact true
            (1250 * ((m : ℝ) ^ 2 + (n : ℝ) ^ 2) * (Real.pi / 2 - 1 / (k : ℝ))) 0,
          TickReadout.startFact true
            (1250 * ((m : ℝ) ^ 2 + (n : ℝ) ^ 2) * (Real.pi / 2 + 6 / (k : ℝ))) 1] := by
  have hkr : (2 : ℝ) ≤ k := by exact_mod_cast hk
  have hk0 : (0 : ℝ) < k := by linarith
  have hmr : (0 : ℝ) < m := by exact_mod_cast hm
  have hnr : (0 : ℝ) < n := by exact_mod_cast hn
  have ha : (0 : ℝ) < (m : ℝ) ^ 2 := by positivity
  have hb : (0 : ℝ) < (n : ℝ) ^ 2 := by positivity
  have hS : (0 : ℝ) < (m : ℝ) ^ 2 + (n : ℝ) ^ 2 := by positivity
  have hmnr : 7 * ((m : ℝ) ^ 2 + (n : ℝ) ^ 2) ≤ 3 * (k : ℝ) * (n : ℝ) ^ 2 := by
    exact_mod_cast hmn
  obtain ⟨w0, w1, w2, w3, g1, g2, g3⟩ := releasedLate_gate ha hb hkr
  obtain ⟨d1, d2, d3, -⟩ := releasedLate_detector hS hkr
  obtain ⟨o1, o2, o3, o4, o5, o6, o7, o8, o9, c1, c2, c3, -, -⟩ :=
    releasedLate_times ha hb hkr hmnr
  have hH := diracHam_isHermitian (L := J + 1) (fineHop m (J + 1)) 3
  have hHR := diracHam_isHermitian (L := K + 1) (fineHop n (K + 1)) 3
  have hPh : (regionProj (farHalf (J + 1))).IsHermitian := regionProj_isHermitian _
  have hκe : -2 * (scaledTrainF_periodic
      (1 / (15000 * ((m : ℝ) ^ 2 + (n : ℝ) ^ 2)))).deriv_periodic.lift
      (0 : AddCircle (1 : ℝ)) = 1 / (7500 * ((m : ℝ) ^ 2 + (n : ℝ) ^ 2)) := by
    rw [scaledTrainF_deriv_lift_zero]
    field_simp
    ring
  have hρe : -2 * (scaledTrainF_periodic
      ((k : ℝ) / (27500 * ((m : ℝ) ^ 2 + (n : ℝ) ^ 2)))).deriv_periodic.lift
      arrivalFibre.2 = (k : ℝ) / (13750 * ((m : ℝ) ^ 2 + (n : ℝ) ^ 2)) := by
    show -2 * (scaledTrainF_periodic
      ((k : ℝ) / (27500 * ((m : ℝ) ^ 2 + (n : ℝ) ^ 2)))).deriv_periodic.lift
      (0 : AddCircle (1 : ℝ)) = _
    rw [scaledTrainF_deriv_lift_zero]
    field_simp
    ring
  have hfree : ∀ s : ℝ, idxCarrierU hH hPh
      (scaledTrainF_periodic (1 / (15000 * ((m : ℝ) ^ 2 + (n : ℝ) ^ 2))))
      (0 : AddCircle (1 : ℝ)) s = idxFreeU hH s :=
    idxCarrierU_of_lift_eq_zero hH hPh _ (scaledTrainF_lift_zero _)
  refine released_detector_late_records_of_occupancy e hH hPh hHR _ _ _ _ _ _ p₀
    (c := 1) (by norm_num) (arenaObs_regionProj_nonneg _) (arenaObs_regionProj_le_one _) _ _
    (a₀ := 1 / 6) (δ := (m : ℝ) ^ 2 / (375 * (k : ℝ) * ((m : ℝ) ^ 2 + (n : ℝ) ^ 2)))
    (lo := (m : ℝ) ^ 2 / (7 * (k : ℝ) * ((m : ℝ) ^ 2 + (n : ℝ) ^ 2))) (hi := 4 / 5)
    (gateWindow_nonneg _ _ _ _) (gateWindow_le_one _ _ _ _)
    (fun x h1 h2 => gateWindow_eq_zero w0 w1 w2 w3 h1 h2)
    (fun x h1 h2 => gateWindow_eq_one w0 w1 w2 w3 h1 h2)
    (by rw [hκe]; positivity) arrivalFibre_mem_readyArc (scaledTrainF_lift_zero _)
    (by rw [hρe]; positivity)
    (s₁ := 1250 * (m : ℝ) ^ 2 * (Real.pi / 2 - 1 / (k : ℝ)))
    (s₂ := 1250 * (m : ℝ) ^ 2 * (Real.pi / 2 + 1 / (k : ℝ)))
    (s₃ := 1250 * (m : ℝ) ^ 2 * (Real.pi / 2 + 2 / (k : ℝ)))
    (t₁ := 1250 * ((m : ℝ) ^ 2 + (n : ℝ) ^ 2) * (Real.pi / 2 - 1 / (k : ℝ)))
    (u₂ := 1250 * ((m : ℝ) ^ 2 + (n : ℝ) ^ 2) * (Real.pi / 2 + 2 / (k : ℝ)))
    (t := 1250 * ((m : ℝ) ^ 2 + (n : ℝ) ^ 2) * (Real.pi / 2 + 6 / (k : ℝ)))
    (τ₁ := 1250 * (n : ℝ) ^ 2 * (Real.pi / 2 - 1 / (k : ℝ)))
    (τ₂ := 1250 * (n : ℝ) ^ 2 * (Real.pi / 2 + 1 / (k : ℝ)))
    (τ₃ := 1250 * (n : ℝ) ^ 2 * (3 * Real.pi / 2 - 1 / (k : ℝ)))
    (ε := 1 / (100 * (k : ℝ))) (q := 1 - 1 / (100 * (k : ℝ)))
    (ε' := 1 / (100 * (k : ℝ))) (q' := 1 - 1 / (100 * (k : ℝ)))
    o1 o2 o3 o4 o5 o6 o7 o8
    (fun s _ _ => arenaObs_regionProj_nonneg _ _)
    (fun s _ _ => arenaObs_regionProj_le_one _ _)
    (fun s hs hs1 => by
      rw [hfree]
      exact arenaObs_farHalf_finePacket_le hm hJ (by omega) hmk hs hs1)
    (fun s hs hs1 => by
      rw [hfree]
      exact le_arenaObs_farHalf_finePacket hm hJ (by omega) hmk hs (hs1.trans o9))
    (by rw [hκe]; exact g1) (by rw [hκe]; exact g2) (by rw [hκe]; exact g3)
    (fun τ hτ hτ1 => arenaObs_farHalf_finePacket_le hn hK (by omega) hnk hτ hτ1)
    (fun τ hτ hτ1 => le_arenaObs_farHalf_finePacket hn hK (by omega) hnk hτ hτ1)
    c1 c2 c3
    (by rw [hρe]; exact d1) (by rw [hρe]; exact d2) (by rw [hρe]; exact d3)

set_option synthInstance.maxSize 1024 in
/-- ★★★ **The control of `released_late_instance`.** The same carriers, window, constant and
profiles, with the event pointer coupled to nothing (`P = 0`). Then the start of the run is
in the compatible region of "the detector has counted `0` at the flow time
`1250 (m² + n²)(π/2 + 6/k)`". -/
theorem released_late_idle_instance {J K m n k : ℕ} (hk : 2 ≤ k) (hm : 0 < m) (hn : 0 < n)
    (hnk : 100 * k ^ 3 ≤ n) (hJ : 640000 * m ^ 3 ≤ J + 1) (hK : 640000 * n ^ 3 ≤ K + 1)
    (e : (ZMod (J + 1) × Fin 2) × (ZMod (K + 1) × Fin 2) ≃ Fin (N + 1))
    (p₀ : CPN (N + 1)) :
    (((idxArenaEquiv e (prodRay
          (chainRay (finePacket (L := J + 1) m 0) (finePacket_ne_zero hm hJ))
          (chainRay (finePacket (L := K + 1) n 0) (finePacket_ne_zero hn hK))),
        ((((1 / 6 : ℝ) : ℝ) : AddCircle (1 : ℝ)), (0 : AddCircle (1 : ℝ)))), arrivalFibre) :
        KSigma (N + 1) × KTorus)
      ∈ compatibleSet (releasedDetectorReadout e
          (diracHam (L := J + 1) (fineHop m (J + 1)) 3)
          (0 : Matrix (ZMod (J + 1) × Fin 2) (ZMod (J + 1) × Fin 2) ℂ)
          (diracHam (L := K + 1) (fineHop n (K + 1)) 3)
          (scaledTrainF_periodic (1 / (15000 * ((m : ℝ) ^ 2 + (n : ℝ) ^ 2))))
          (gateWindow_periodic (1 / 6)
            ((m : ℝ) ^ 2 / (375 * (k : ℝ) * ((m : ℝ) ^ 2 + (n : ℝ) ^ 2)))
            ((m : ℝ) ^ 2 / (7 * (k : ℝ) * ((m : ℝ) ^ 2 + (n : ℝ) ^ 2))) (4 / 5))
          (scaledTrainF_periodic ((k : ℝ) / (27500 * ((m : ℝ) ^ 2 + (n : ℝ) ^ 2))))
          (contDiff_scaledTrainF (1 / (15000 * ((m : ℝ) ^ 2 + (n : ℝ) ^ 2))))
          (contDiff_gateWindow (1 / 6)
            ((m : ℝ) ^ 2 / (375 * (k : ℝ) * ((m : ℝ) ^ 2 + (n : ℝ) ^ 2)))
            ((m : ℝ) ^ 2 / (7 * (k : ℝ) * ((m : ℝ) ^ 2 + (n : ℝ) ^ 2))) (4 / 5))
          (contDiff_scaledTrainF ((k : ℝ) / (27500 * ((m : ℝ) ^ 2 + (n : ℝ) ^ 2)))) 1
          (regionProj (farHalf (K + 1)))
          (chainRay (finePacket (L := K + 1) n 0) (finePacket_ne_zero hn hK)) p₀).semantics
        [TickReadout.startFact true
          (1250 * ((m : ℝ) ^ 2 + (n : ℝ) ^ 2) * (Real.pi / 2 + 6 / (k : ℝ))) 0] := by
  have hkr : (2 : ℝ) ≤ k := by exact_mod_cast hk
  have hk0 : (0 : ℝ) < k := by linarith
  have hmr : (0 : ℝ) < m := by exact_mod_cast hm
  have hnr : (0 : ℝ) < n := by exact_mod_cast hn
  have ha : (0 : ℝ) < (m : ℝ) ^ 2 := by positivity
  have hb : (0 : ℝ) < (n : ℝ) ^ 2 := by positivity
  have hS : (0 : ℝ) < (m : ℝ) ^ 2 + (n : ℝ) ^ 2 := by positivity
  have hπ1 := Real.pi_gt_d2
  have hx1 : (1 : ℝ) / (k : ℝ) ≤ 1 / 2 := one_div_le_one_div_of_le (by norm_num) hkr
  have hτ0 : 0 ≤ 1250 * (n : ℝ) ^ 2 * (Real.pi / 2 - 1 / (k : ℝ)) :=
    mul_nonneg (by positivity) (by linarith)
  have ht0 : 0 ≤ 1250 * ((m : ℝ) ^ 2 + (n : ℝ) ^ 2) * (Real.pi / 2 + 6 / (k : ℝ)) := by
    positivity
  obtain ⟨w0, w1, w2, w3, -, -, -⟩ := releasedLate_gate ha hb hkr
  obtain ⟨-, -, -, d4⟩ := releasedLate_detector hS hkr
  have hH := diracHam_isHermitian (L := J + 1) (fineHop m (J + 1)) 3
  have hHR := diracHam_isHermitian (L := K + 1) (fineHop n (K + 1)) 3
  have hκe : -2 * (scaledTrainF_periodic
      (1 / (15000 * ((m : ℝ) ^ 2 + (n : ℝ) ^ 2)))).deriv_periodic.lift
      (0 : AddCircle (1 : ℝ)) = 1 / (7500 * ((m : ℝ) ^ 2 + (n : ℝ) ^ 2)) := by
    rw [scaledTrainF_deriv_lift_zero]
    field_simp
    ring
  have hρe : -2 * (scaledTrainF_periodic
      ((k : ℝ) / (27500 * ((m : ℝ) ^ 2 + (n : ℝ) ^ 2)))).deriv_periodic.lift
      arrivalFibre.2 = (k : ℝ) / (13750 * ((m : ℝ) ^ 2 + (n : ℝ) ^ 2)) := by
    show -2 * (scaledTrainF_periodic
      ((k : ℝ) / (27500 * ((m : ℝ) ^ 2 + (n : ℝ) ^ 2)))).deriv_periodic.lift
      (0 : AddCircle (1 : ℝ)) = _
    rw [scaledTrainF_deriv_lift_zero]
    field_simp
    ring
  refine released_detector_idle_record_of_occupancy e hH Matrix.isHermitian_zero hHR _ _ _ _ _
    _ p₀ (c := 1) (by norm_num) (arenaObs_regionProj_nonneg _)
    (arenaObs_regionProj_le_one _) _ _ (a₀ := 1 / 6) (gateWindow_nonneg _ _ _ _)
    (gateWindow_le_one _ _ _ _) (gateWindow_eq_zero w0 w1 w2 w3 le_rfl (by linarith))
    (by rw [hκe]; positivity) arrivalFibre_mem_readyArc (scaledTrainF_lift_zero _)
    (by rw [hρe]; positivity)
    (t := 1250 * ((m : ℝ) ^ 2 + (n : ℝ) ^ 2) * (Real.pi / 2 + 6 / (k : ℝ)))
    (ε' := 1 / (100 * (k : ℝ))) ht0
    (fun s _ _ => arenaObs_zero' _)
    (arenaObs_farHalf_finePacket_le hn hK (by omega) hnk le_rfl hτ0)
    (by rw [hρe]; exact d4)

end Late

/-! ### The stated `δ`, and two event times -/

/-- ★★ **Both reading times are within the relative distance `4/k` of
`625π (m² + n²)`**, the event's time `625π m²` plus the return's transit time `625π n²`. -/
theorem releasedLate_window {m n k : ℕ} (hk : 2 ≤ k) :
    625 * Real.pi * ((m : ℝ) ^ 2 + (n : ℝ) ^ 2) * (1 - 4 * (1 / (k : ℝ)))
        ≤ 1250 * ((m : ℝ) ^ 2 + (n : ℝ) ^ 2) * (Real.pi / 2 - 1 / (k : ℝ))
      ∧ 1250 * ((m : ℝ) ^ 2 + (n : ℝ) ^ 2) * (Real.pi / 2 - 1 / (k : ℝ))
        ≤ 625 * Real.pi * ((m : ℝ) ^ 2 + (n : ℝ) ^ 2)
      ∧ 625 * Real.pi * ((m : ℝ) ^ 2 + (n : ℝ) ^ 2)
        ≤ 1250 * ((m : ℝ) ^ 2 + (n : ℝ) ^ 2) * (Real.pi / 2 + 6 / (k : ℝ))
      ∧ 1250 * ((m : ℝ) ^ 2 + (n : ℝ) ^ 2) * (Real.pi / 2 + 6 / (k : ℝ))
        ≤ 625 * Real.pi * ((m : ℝ) ^ 2 + (n : ℝ) ^ 2) * (1 + 4 * (1 / (k : ℝ))) := by
  have hkr : (2 : ℝ) ≤ k := by exact_mod_cast hk
  have hk0 : (0 : ℝ) < k := by linarith
  have hS : (0 : ℝ) ≤ (m : ℝ) ^ 2 + (n : ℝ) ^ 2 := by positivity
  have hπ1 := Real.pi_gt_d2
  have hx0 : (0 : ℝ) < 1 / (k : ℝ) := by positivity
  have h6x : (6 : ℝ) / (k : ℝ) = 6 * (1 / (k : ℝ)) := by ring
  rw [h6x]
  generalize (1 : ℝ) / (k : ℝ) = x at hx0 ⊢
  generalize (m : ℝ) ^ 2 + (n : ℝ) ^ 2 = S at hS ⊢
  have hb0 : 0 ≤ S * x := mul_nonneg hS hx0.le
  have hc1 : 3.14 * (S * x) ≤ S * x * Real.pi := by nlinarith
  refine ⟨?_, ?_, ?_, ?_⟩ <;> nlinarith

/-- ★★ **Two event times, two reading times.** For `k ≥ 6`: if
`m'² + n² ≥ 2 (m² + n²)`, the time at which the run with the event index `m'` still counts
`0` is not earlier than the time at which the run with the index `m` counts `1`. -/
theorem releasedLate_separated {m m' n k : ℕ} (hk : 6 ≤ k)
    (h : 2 * (m ^ 2 + n ^ 2) ≤ m' ^ 2 + n ^ 2) :
    1250 * ((m : ℝ) ^ 2 + (n : ℝ) ^ 2) * (Real.pi / 2 + 6 / (k : ℝ))
      ≤ 1250 * ((m' : ℝ) ^ 2 + (n : ℝ) ^ 2) * (Real.pi / 2 - 1 / (k : ℝ)) := by
  have hkr : (6 : ℝ) ≤ k := by exact_mod_cast hk
  have hk0 : (0 : ℝ) < k := by linarith
  have hS : (0 : ℝ) ≤ (m : ℝ) ^ 2 + (n : ℝ) ^ 2 := by positivity
  have hr : 2 * ((m : ℝ) ^ 2 + (n : ℝ) ^ 2) ≤ (m' : ℝ) ^ 2 + (n : ℝ) ^ 2 := by
    exact_mod_cast h
  have hπ1 := Real.pi_gt_d2
  have hx0 : (0 : ℝ) < 1 / (k : ℝ) := by positivity
  have hx1 : (1 : ℝ) / (k : ℝ) ≤ 1 / 6 := one_div_le_one_div_of_le (by norm_num) hkr
  have h6x : (6 : ℝ) / (k : ℝ) = 6 * (1 / (k : ℝ)) := by ring
  rw [h6x]
  generalize (1 : ℝ) / (k : ℝ) = x at hx0 hx1 ⊢
  generalize (m : ℝ) ^ 2 + (n : ℝ) ^ 2 = S at hS hr ⊢
  generalize (m' : ℝ) ^ 2 + (n : ℝ) ^ 2 = S' at hr ⊢
  have h1 : 0 ≤ Real.pi / 2 - x := by linarith
  have h2 := mul_le_mul_of_nonneg_right hr h1
  have h3 : S * (Real.pi / 2 + 6 * x) ≤ 2 * S * (Real.pi / 2 - x) := by nlinarith
  nlinarith

end CSD.RecordLayer

end
