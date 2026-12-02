/-
Copyright (c) 2026 Zayn Blore. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zayn Blore
-/
module

public import CsdLean4.RecordLayer.UnifiedReleasedClockStays

/-!
# The released return: two carriers that do not meet stop no clock

**Category:** 7-SigmaLayer (the record layer). BACKLOG #437 (obligation UO-26, the mechanism
of UA-22; link L2 of the skeleton, `specs/unified-record-spacetime-plan.md` §9.4, condition
R1; route (γ9c) of the task plans; contract UD-300; on UA-18 (c′)).

The control of UD-298 switches the event's term off: the event pointer is coupled to
nothing. Here the control has **the same arena and the same energy as the run that stops
the clock**. The event pointer is coupled to the meeting projector of the event carrier and
the target. Only the start differs: the target is on a site that the event carrier does not
come within a quarter turn of during the run. Then no meeting is recorded, the return
carrier is not released, the receiver's detector has counted `0`, and the clock runs on.

**How.** With the target on the site `D` the meeting projector reads the event carrier's
occupancy of the sites within `π/2` of `D` (`arenaObs_eventMeetProj_run_at`). While the
packet's predicted position is between a quarter turn and three quarters of a turn behind
the target, by the margin `2/k`, every site of that zone is at least `2/k` from it
(`cos_sub_le_of_cos_nonneg`) and the packet's bound gives an occupancy of at most `1/(960k)`
(`arenaObs_meetZone_finePacket_le`). The event pointer then moves by less than the shut
part of the window of UA-22 (`released_detector_quiet_shift_le`).

* ★★ `released_detector_quiet_shift_le` — a detector while the event's observable stays
  small;
* `cos_sub_le_of_cos_nonneg`, ★★ `regionWeight_fine_away` — the fine packet's weight on
  sites away from its predicted position;
* `ringAngle`, `meetZone`, ★★ `arenaObs_eventMeetProj_placed_at`,
  ★★ `arenaObs_eventMeetProj_run_at`, `arenaObs_regionProj_free_finePacket_at`,
  ★★★ `arenaObs_meetZone_finePacket_le` — the meeting with a target on any site;
* ★★ `released_noMeetingRegion_shift_le`, `released_noMeeting_shift_le`;
* ★★★ `released_noMeeting_open_starts`, ★★★ `released_noMeeting_measure_pos` — **two
  carriers that do not meet stop no clock**, for a clock that stays where it is;
* ★★★ `released_noMeeting_stayingClock_open_starts`,
  ★★★ `released_noMeeting_stayingClock_measure_pos` — the same with the clock of UD-299 and
  nothing assumed of it;
* `ringAngle_seven_eighths`, `noMeeting_hypotheses_of_seven_eighths` — the hypotheses on the
  target hold for a target at `7π/4`, equal carriers and `k ≥ 18`.

## Honest scope

⚠️ **The two runs do not share a start of the event carrier in general.** The meeting is a
quarter ring wide either side of the target, so the zone is half the ring, and for `m ≤ n`
the event carrier travels more than half a turn in the run of UD-298. It can stay out of a
zone only if it starts late enough: the hypotheses force
`θ ≥ 1250 m² (16/k) + 1250 (n² − m²)(π/2 + 6/k)`, and with `θ ≤ 1250 m² (π/2 − 1/k)` that
needs `n² < 2 m²` roughly. For such `θ`, `m`, `n` the arrival theorem of UD-298 and this
control hold for the same `θ`, with the target on the site `H` in the one and on `D` in
the other. For the rest of UD-298's range this module says nothing.

⚠️ **The times are those of the arrival run with the same `θ`**, not times read from this
run: nothing happens in it at those times.

⚠️ **No narrow meeting.** With a narrow zone the control would hold for every start of
UD-298 and a target a little to one side. That needs the narrow meeting at the sending end
(route (γ9b)), which is not built.

⚠️ **The event pointer does move**, by at most the shut part of the window. It is not read.

⚠️ **The hypotheses on the target are stated in its angle.** They are shown to hold in one
case (`noMeeting_hypotheses_of_seven_eighths`); the instance is not restated for it.

⚠️ **Everything else as UD-299**: on UA-18 (c′), not confirmed by the author; the target a
marked site with no dynamics; a count held on a short window in the arrival run; the clock's
rate does not depend on motion; flow times, the speeds and `c = 1` supplied.

References: `specs/BACKLOG.md` #437; `specs/unified-record-spacetime-plan.md` (UA-12,
UA-15, UA-18 (c) (c′) (e), UA-20, UA-22, UO-26, UD-298, UD-299, UD-300; §9.4, R1);
`specs/unified-records-spacetime-task-plans.md` (§9, route (γ9c));
`RecordLayer/UnifiedReleasedOpen.lean` (`released_detector_idle_shift_le`);
`RecordLayer/UnifiedReleasedBounds.lean` (`returnClock_le_of_obs_le`);
`RecordLayer/DiracArrival.lean` (`regionWeight_ringPacket_le`);
`RecordLayer/UnifiedFineTransit.lean` (`fine_budget`, `finePacket`);
`RecordLayer/DiracTiming.lean` (`cos_le_cos_of_abs`); `RecordLayer/UnifiedGateRegions.lean`
(`ringNear`); `RecordLayer/UnifiedReleasedMeetingEvent.lean` (`eventMeetProj`,
`released_meetingEvent_idle_open_starts`); `RecordLayer/UnifiedReleasedClockStays.lean`
(`clockLocalised_ringHop`, `ringHop_run_le`); `specs/future-work.md`.
-/

@[expose] public section

noncomputable section

open CSD.CV CSD.LF4 CSD.SigmaLayer Projectivization Matrix.UnitaryGroup MeasureTheory
open NormedSpace Set
open scoped Manifold ContDiff Matrix Matrix.Norms.L2Operator LinearAlgebra.Projectivization
open scoped Topology Kronecker

namespace CSD.RecordLayer

/-! ### A detector while the event's observable stays small -/

section Quiet

variable {ι κ : Type*} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]
  {Ha P : Matrix ι ι ℂ} {HR : Matrix κ κ ℂ} {f b h : ℝ → ℝ}

/-- ★★ **The detector's displacement while the event's observable stays small.** If along
the run up to `t` the event's observable reads between `0` and `ε`, and the window is shut
on `[a₀, a₀ + δ]` with `κ ε t ≤ δ`, the return carrier is not released and the detector's
displacement is at most `ρ ε' t`. With `ε = 0` this is `released_detector_idle_shift_le`. -/
theorem released_detector_quiet_shift_le (hHa : Ha.IsHermitian) (hP : P.IsHermitian)
    (hHR : HR.IsHermitian) (hf : Function.Periodic f 1) (hh : Function.Periodic h 1)
    (hbc : Continuous b) {c : ℝ} (hc0 : 0 ≤ c) {Q : Matrix κ κ ℂ}
    (hQ1 : ∀ p : GenArena κ, arenaObs Q p ≤ 1) (pa : GenArena ι) (r : GenArena κ) {a₀ δ : ℝ}
    (hb0 : ∀ x, 0 ≤ b x) (hb1 : ∀ x, b x ≤ 1) (hbz : ∀ x, a₀ ≤ x → x ≤ a₀ + δ → b x = 0)
    {φ : AddCircle (1 : ℝ)}
    (hκ : 0 ≤ -2 * hf.deriv_periodic.lift φ) {χ₂ : AddCircle (1 : ℝ)}
    (hρ : 0 ≤ -2 * hh.deriv_periodic.lift χ₂) {t ε ε' : ℝ} (ht : 0 ≤ t)
    (h0 : ∀ s, 0 ≤ s → s ≤ t →
      0 ≤ arenaObs P (arenaKick (idxCarrierU hHa hP hf φ s) pa))
    (hε : ∀ s, 0 ≤ s → s ≤ t →
      arenaObs P (arenaKick (idxCarrierU hHa hP hf φ s) pa) ≤ ε)
    (hδ : -2 * hf.deriv_periodic.lift φ * (ε * t) ≤ δ)
    (hQε : arenaObs Q (arenaKick (idxFreeU hHR 0) r) ≤ ε') :
    returnDetectorShift hHa hP hHR hf hh b c Q pa r a₀ φ χ₂ t
      ≤ -2 * hh.deriv_periodic.lift χ₂ * (ε' * t) := by
  have hε0 : 0 ≤ ε := (h0 0 le_rfl ht).trans (hε 0 le_rfl ht)
  have hck : ∀ u, 0 ≤ u → u ≤ t → 0 ≤ returnClock hHa hP hf b c pa a₀ φ u
      ∧ returnClock hHa hP hf b c pa a₀ φ u ≤ 0 := fun u hu0 hut => by
    refine ⟨returnClock_nonneg hHa hP hf hb0 hc0 pa a₀ φ hu0, ?_⟩
    have hle := returnClock_le_of_obs_le hHa hP hf hκ hbc hb1 hc0 hbz (ε := ε) hu0 le_rfl
      (fun s hs hsu => h0 s hs (hsu.trans hut))
      (fun s hs hsu => hε s hs (hsu.trans hut))
      ((mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hut hε0) hκ).trans hδ)
    rwa [sub_self, mul_zero] at hle
  have e1 := returnDetectorShift_le_of_clock hHa hP hHR hf hh hbc c hQ1 pa r a₀ φ hρ ht
    le_rfl hck (ε := ε') fun τ h0' h1' => by
      have hτ : τ = 0 := le_antisymm h1' h0'
      rw [hτ]
      exact hQε
  rwa [sub_self, add_zero] at e1

end Quiet

/-! ### The fine packet away from a set of sites -/

/-- If `cos x ≥ 0` for an `x` in `(−2π, 2π)`, and `y` is in `[−3π/2 + δ, −π/2 − δ]`, then
`cos (x − y) ≤ cos δ`: a point within a quarter turn of a centre is at least `δ` from a
point between a quarter turn and three quarters of a turn behind the centre. -/
theorem cos_sub_le_of_cos_nonneg {x y δ : ℝ} (hδ0 : 0 ≤ δ) (hx : 0 ≤ Real.cos x)
    (hx1 : -(2 * Real.pi) < x) (hx2 : x < 2 * Real.pi)
    (hy1 : -(3 * Real.pi / 2) + δ ≤ y) (hy2 : y ≤ -(Real.pi / 2) - δ) :
    Real.cos (x - y) ≤ Real.cos δ := by
  have hπ := Real.pi_pos
  rcases le_or_gt x (-(3 * Real.pi / 2)) with ha | ha
  · refine cos_le_cos_of_abs hδ0 ?_ ?_
    · rw [abs_of_nonpos (by linarith)]
      linarith
    · rw [abs_of_nonpos (by linarith)]
      linarith
  rcases lt_or_ge x (-(Real.pi / 2)) with hb | hb
  · exfalso
    have h1 := Real.cos_neg_of_pi_div_two_lt_of_lt (x := -x) (by linarith) (by linarith)
    rw [Real.cos_neg] at h1
    linarith
  rcases le_or_gt x (Real.pi / 2) with hc | hc
  · refine cos_le_cos_of_abs hδ0 ?_ ?_
    · rw [abs_of_nonneg (by linarith)]
      linarith
    · rw [abs_of_nonneg (by linarith)]
      linarith
  rcases lt_or_ge x (3 * Real.pi / 2) with hd | hd
  · exfalso
    have h1 := Real.cos_neg_of_pi_div_two_lt_of_lt (x := x) hc (by linarith)
    linarith
  · rw [← Real.cos_sub_two_pi]
    refine cos_le_cos_of_abs hδ0 ?_ ?_
    · rw [abs_of_nonneg (by linarith)]
      linarith
    · rw [abs_of_nonneg (by linarith)]
      linarith

section Away

variable {L : ℕ} [NeZero L] {n : ℕ} (hn : 0 < n) (hL : 640000 * n ^ 3 ≤ L)
include hn hL

/-- ★★ **The fine packet's weight on sites away from its predicted position.** If every site
of `B` is at cosine at most `cos δ` from the predicted angle `t/(1250 n²)`, for
`0 ≤ t ≤ 1875π n²`, the weight on `B` times `1 − cos δ` is at most `1/(6n)`. -/
theorem regionWeight_fine_away {B : Finset (ZMod L)} {δ t : ℝ} (ht0 : 0 ≤ t)
    (ht : t ≤ 1875 * Real.pi * (n : ℝ) ^ 2)
    (hB : ∀ k ∈ B, Real.cos (2 * Real.pi * (k.val : ℝ) / L - 1 / (1250 * (n : ℝ) ^ 2) * t)
      ≤ Real.cos δ) :
    regionWeight (finePacket (L := L) n t) B * (1 - Real.cos δ) ≤ 1 / (6 * (n : ℝ)) := by
  have hπ := Real.pi_pos
  have hr : (0 : ℝ) < n := by exact_mod_cast hn
  have hr2 : (0 : ℝ) < (n : ℝ) ^ 2 := pow_pos hr 2
  have h := regionWeight_ringPacket_le (L := L) (c := 1) (μ := 3)
    (ℓ := 2000 * Real.pi * (n : ℝ) ^ 2) (P := 4) (D := 1 / (125 * (n : ℝ))) (p₀ := 4)
    (by norm_num) (by norm_num) (by positivity) (by norm_num) (by positivity)
    (fine_win hn hL) (fine_spread hn) _ (fine_norm hn hL) (B := B)
    (γ := Real.cos δ) t
    (fun k hk => by
      rw [omega_fine hn]
      exact hB k hk)
  have hb := fine_budget hn hL ht0 ht
  unfold finePacket at hb h ⊢
  linarith

end Away

/-! ### The meeting with a target on any site -/

section Target

variable {J : ℕ}

/-- **The angle of a site of the ring.** -/
def ringAngle (L : ℕ) (s : ZMod L) : ℝ := 2 * Real.pi * (s.val : ℝ) / L

/-- **The meeting zone of a target**: the sites within the angle `π/2` of the site `D`. -/
def meetZone (J : ℕ) (D : ZMod (J + 1)) : Finset (ZMod (J + 1)) :=
  Finset.univ.filter fun s => ringNear (J + 1) (Real.pi / 2) s D

/-- ★★ **The meeting projector with the target on any site**, on a product ray: the event
carrier's occupancy of the target's meeting zone. -/
theorem arenaObs_eventMeetProj_placed_at (D : ZMod (J + 1))
    (pa : GenArena (ZMod (J + 1) × Fin 2)) :
    arenaObs (eventMeetProj J) (prodRay pa (oneSiteRay D))
      = arenaObs (regionProj (meetZone J D)) pa := by
  have hone : ∀ s' : ZMod (J + 1),
      arenaObs (siteSel (id : ZMod (J + 1) → ZMod (J + 1)) s') (oneSiteRay D)
        = if D = s' then 1 else 0 := fun s' => by
    have e2 : siteSel (id : ZMod (J + 1) → ZMod (J + 1)) s'
        = Matrix.diagonal fun c : ZMod (J + 1) => (((if c = s' then 1 else 0 : ℝ)) : ℂ) := by
      rw [siteSel]
      congr 1
      funext c
      simp only [id]
      split_ifs <;> simp
    rw [e2, arenaObs_diagonal_oneSiteRay]
  rw [eventMeetProj, arenaObs_coincProj_prodRay, meetZone,
    ← sum_ite_siteSel_eq (fun s => ringNear (J + 1) (Real.pi / 2) s D) pa]
  refine Finset.sum_congr rfl fun s _ => ?_
  rw [Finset.sum_eq_single D]
  · rw [hone]
    simp only [↓reduceIte, mul_one]
  · intro s' _ hs'
    rw [hone]
    have : ¬ D = s' := fun h => hs' h.symm
    simp [this]
  · simp

/-- ★★ **The meeting projector along the event carrier's free run**, the target at rest on
any site: the event carrier's occupancy of the target's meeting zone at that flow time. -/
theorem arenaObs_eventMeetProj_run_at (D : ZMod (J + 1))
    {He : Matrix (ZMod (J + 1) × Fin 2) (ZMod (J + 1) × Fin 2) ℂ} (hHe : He.IsHermitian)
    (s : ℝ) (pa : GenArena (ZMod (J + 1) × Fin 2)) :
    arenaObs (eventMeetProj J)
        (arenaKick (idxFreeU (kronecker_isHermitian hHe
          (Matrix.isHermitian_one : (1 : Matrix (ZMod (J + 1)) (ZMod (J + 1)) ℂ).IsHermitian)) s)
          (prodRay pa (oneSiteRay D)))
      = arenaObs (regionProj (meetZone J D)) (arenaKick (idxFreeU hHe s) pa) := by
  have hP : (0 : Matrix (ZMod (J + 1) × Fin 2) (ZMod (J + 1) × Fin 2) ℂ).IsHermitian :=
    Matrix.isHermitian_zero
  have e3 := arenaKick_idxCarrierU_kronecker_one_prodRay hHe hP (scaledTrainF_periodic 1)
    (0 : AddCircle (1 : ℝ)) s pa (oneSiteRay D)
  rw [idxCarrierU_of_lift_eq_zero _ _ _ (scaledTrainF_lift_zero 1),
    idxCarrierU_of_lift_eq_zero _ _ _ (scaledTrainF_lift_zero 1)] at e3
  rw [e3, arenaObs_eventMeetProj_placed_at]

variable {m k : ℕ}

/-- The free occupancy of any region by the advanced fine packet: the weight of the packet
at `θ + s`. -/
theorem arenaObs_regionProj_free_finePacket_at (hm : 0 < m) (hJ : 640000 * m ^ 3 ≤ J + 1)
    (A : Finset (ZMod (J + 1))) (θ s : ℝ) :
    arenaObs (regionProj A)
        (arenaKick (idxFreeU (diracHam_isHermitian (L := J + 1) (fineHop m (J + 1)) 3) s)
          (chainRay (finePacket (L := J + 1) m θ) (finePacket_ne_zero_at hm hJ θ)))
      = regionWeight (finePacket (L := J + 1) m (θ + s)) A := by
  rw [arenaObs_regionProj_free_chainRay, chainProp_finePacket_add, fine_chainInner hm hJ θ,
    Complex.one_re, div_one]

/-- ★★★ **While the event carrier is between a quarter turn and three quarters of a turn
behind the target, by the margin `2/k`, it is not in the meeting zone.** For `m ≥ 100 k³`,
`k ≥ 2` and the packet's own times `θ + τ ≥ 0` with
`1250 m² (α − 3π/2 + 2/k) ≤ θ + τ ≤ 1250 m² (α − π/2 − 2/k)`, `α` the target's angle: the
free occupancy of the meeting zone is at most `1/(960k)`. -/
theorem arenaObs_meetZone_finePacket_le (hm : 0 < m) (hJ : 640000 * m ^ 3 ≤ J + 1)
    (hk : 2 ≤ k) (hmk : 100 * k ^ 3 ≤ m) (D : ZMod (J + 1)) {θ τ : ℝ} (h0 : 0 ≤ θ + τ)
    (h1 : 1250 * (m : ℝ) ^ 2 * (ringAngle (J + 1) D - 3 * Real.pi / 2 + 2 / (k : ℝ)) ≤ θ + τ)
    (h2 : θ + τ ≤ 1250 * (m : ℝ) ^ 2 * (ringAngle (J + 1) D - Real.pi / 2 - 2 / (k : ℝ))) :
    arenaObs (regionProj (meetZone J D))
        (arenaKick (idxFreeU (diracHam_isHermitian (L := J + 1) (fineHop m (J + 1)) 3) τ)
          (chainRay (finePacket (L := J + 1) m θ) (finePacket_ne_zero_at hm hJ θ)))
      ≤ 1 / (960 * (k : ℝ)) := by
  have hkr : (2 : ℝ) ≤ k := by exact_mod_cast hk
  have hk0 : (0 : ℝ) < k := by linarith
  have hmr : (0 : ℝ) < m := by exact_mod_cast hm
  have hm2 : (0 : ℝ) < (m : ℝ) ^ 2 := pow_pos hmr 2
  have hmkr : 100 * (k : ℝ) ^ 3 ≤ m := by exact_mod_cast hmk
  have hπ := Real.pi_pos
  have hx0 : (0 : ℝ) ≤ 2 / (k : ℝ) := by positivity
  have hx1 : (2 : ℝ) / (k : ℝ) ≤ 1 := by
    rw [div_le_one hk0]
    exact hkr
  obtain ⟨g0, g1⟩ := siteAngle_mem D
  have hα1 : ringAngle (J + 1) D < 2 * Real.pi := g1
  have hα0 : 0 ≤ ringAngle (J + 1) D := g0
  rw [arenaObs_regionProj_free_finePacket_at hm hJ]
  have hw0 := regionWeight_nonneg (finePacket (L := J + 1) m (θ + τ)) (meetZone J D)
  have hp1 : ringAngle (J + 1) D - 3 * Real.pi / 2 + 2 / (k : ℝ)
      ≤ 1 / (1250 * (m : ℝ) ^ 2) * (θ + τ) := by
    rw [one_div, le_inv_mul_iff₀ (by positivity)]
    exact h1
  have hp2 : 1 / (1250 * (m : ℝ) ^ 2) * (θ + τ)
      ≤ ringAngle (J + 1) D - Real.pi / 2 - 2 / (k : ℝ) := by
    rw [one_div, inv_mul_le_iff₀ (by positivity)]
    exact h2
  have hbud : θ + τ ≤ 1875 * Real.pi * (m : ℝ) ^ 2 := by
    have : 1250 * (m : ℝ) ^ 2 * (ringAngle (J + 1) D - Real.pi / 2 - 2 / (k : ℝ))
        ≤ 1250 * (m : ℝ) ^ 2 * (3 * Real.pi / 2) :=
      mul_le_mul_of_nonneg_left (by linarith) (by positivity)
    linarith
  have key := regionWeight_fine_away (L := J + 1) hm hJ (B := meetZone J D)
    (δ := 2 / (k : ℝ)) h0 hbud (fun s hs => by
      have hs' : ringNear (J + 1) (Real.pi / 2) s D := (Finset.mem_filter.1 hs).2
      obtain ⟨q0, q1⟩ := siteAngle_mem s
      have hc : 0 ≤ Real.cos (2 * Real.pi * (s.val : ℝ) / (J + 1 : ℕ) - ringAngle (J + 1) D) := by
        have := hs'
        unfold ringNear at this
        rw [Real.cos_pi_div_two] at this
        exact this
      have e : 2 * Real.pi * (s.val : ℝ) / (J + 1 : ℕ) - 1 / (1250 * (m : ℝ) ^ 2) * (θ + τ)
          = (2 * Real.pi * (s.val : ℝ) / (J + 1 : ℕ) - ringAngle (J + 1) D)
            - (1 / (1250 * (m : ℝ) ^ 2) * (θ + τ) - ringAngle (J + 1) D) := by ring
      rw [e]
      exact cos_sub_le_of_cos_nonneg hx0 hc (by linarith) (by linarith) (by linarith)
        (by linarith))
  have hγ := two_fifths_sq_le_one_sub_cos hx0 hx1
  have hγe : 2 / 5 * (2 / (k : ℝ)) ^ 2 = 8 / (5 * (k : ℝ) ^ 2) := by
    field_simp
    ring
  rw [hγe] at hγ
  have hA : regionWeight (finePacket (L := J + 1) m (θ + τ)) (meetZone J D)
      * (8 / (5 * (k : ℝ) ^ 2)) ≤ 1 / (600 * (k : ℝ) ^ 3) := by
    have a1 := mul_le_mul_of_nonneg_left hγ hw0
    have a2 : (1 : ℝ) / (6 * (m : ℝ)) ≤ 1 / (600 * (k : ℝ) ^ 3) :=
      one_div_le_one_div_of_le (by positivity) (by linarith)
    linarith
  rw [le_div_iff₀ (by positivity)]
  have h5 := mul_le_mul_of_nonneg_right hA (by positivity : (0 : ℝ) ≤ 600 * (k : ℝ) ^ 3)
  have e1 : regionWeight (finePacket (L := J + 1) m (θ + τ)) (meetZone J D)
      * (8 / (5 * (k : ℝ) ^ 2)) * (600 * (k : ℝ) ^ 3)
      = regionWeight (finePacket (L := J + 1) m (θ + τ)) (meetZone J D) * (960 * (k : ℝ)) := by
    field_simp
    ring
  have e2 : (1 : ℝ) / (600 * (k : ℝ) ^ 3) * (600 * (k : ℝ) ^ 3) = 1 := by
    field_simp
  linarith

end Target

/-! ### The instance: two carriers that do not meet -/

section Instance

variable {N : ℕ}

/-- ★★ **The displacement of a detector on any observable when the carriers do not meet.**
The arena of UD-298 with the event pointer on the meeting projector and the target on a
site `D` whose angle `α` has `1250 m² (α − 3π/2 + 2/k) ≤ θ` and
`(m² + n²)(π/2 + 6/k) ≤ m² (α − π/2 − 2/k)`: through the whole run the event carrier is
between a quarter turn and three quarters of a turn behind the target. Then the return
carrier is not released, and the detector's displacement at the second reading time is at
most `ρ ε' t₂`. -/
theorem released_noMeetingRegion_shift_le {J K D m n k : ℕ} (hk : 2 ≤ k) (hm : 0 < m) (hn : 0 < n)
    (hmk : 100 * k ^ 3 ≤ m) (hJ : 640000 * m ^ 3 ≤ J + 1)
    (hK : 640000 * n ^ 3 ≤ K + 1) {θ : ℝ} (hθ0 : 0 ≤ θ)
    (hθ1 : θ ≤ 1250 * (m : ℝ) ^ 2 * (Real.pi / 2 - 1 / (k : ℝ)))
    (hD1 : 1250 * (m : ℝ) ^ 2 * (ringAngle (J + 1) ((D : ℕ) : ZMod (J + 1)) - 3 * Real.pi / 2
        + 2 / (k : ℝ)) ≤ θ)
    (hD2 : ((m : ℝ) ^ 2 + (n : ℝ) ^ 2) * (Real.pi / 2 + 6 / (k : ℝ))
      ≤ (m : ℝ) ^ 2 * (ringAngle (J + 1) ((D : ℕ) : ZMod (J + 1)) - Real.pi / 2
        - 2 / (k : ℝ)))
    {Q : Matrix (ZMod (K + 1) × Fin 2) (ZMod (K + 1) × Fin 2) ℂ}
    (hQ1 : ∀ p : GenArena (ZMod (K + 1) × Fin 2), arenaObs Q p ≤ 1) {ε' : ℝ}
    (hQε : arenaObs Q (arenaKick (idxFreeU
        (diracHam_isHermitian (L := K + 1) (fineHop n (K + 1)) 3) 0)
      (chainRay (finePacket (L := K + 1) n 0) (finePacket_ne_zero hn hK))) ≤ ε') :
    returnDetectorShift ((kronecker_isHermitian (diracHam_isHermitian (L := J + 1) (fineHop m (J
        + 1)) 3)
      (Matrix.isHermitian_one : (1 : Matrix (ZMod (J + 1)) (ZMod (J + 1)) ℂ).IsHermitian)))
        (eventMeetProj_isHermitian J :
          (eventMeetProj J).IsHermitian)
        (diracHam_isHermitian (L := K + 1) (fineHop n (K + 1)) 3)
        (scaledTrainF_periodic (1 / (15000 * ((m : ℝ) ^ 2 + (n : ℝ) ^ 2))))
        (scaledTrainF_periodic ((k : ℝ) / (27500 * ((m : ℝ) ^ 2 + (n : ℝ) ^ 2))))
        (gateWindow (1 / 6) ((m : ℝ) ^ 2 / (375 * (k : ℝ) * ((m : ℝ) ^ 2 + (n : ℝ) ^ 2)))
          ((m : ℝ) ^ 2 / (7 * (k : ℝ) * ((m : ℝ) ^ 2 + (n : ℝ) ^ 2))) (4 / 5)) 1
        Q
        (prodRay (chainRay (finePacket (L := J + 1) m θ) (finePacket_ne_zero_at hm hJ θ))
        (oneSiteRay ((D : ℕ) : ZMod (J + 1))))
        (chainRay (finePacket (L := K + 1) n 0) (finePacket_ne_zero hn hK)) (1 / 6)
        (0 : AddCircle (1 : ℝ)) (0 : AddCircle (1 : ℝ))
        (1250 * ((m : ℝ) ^ 2 + (n : ℝ) ^ 2) * (Real.pi / 2 + 6 / (k : ℝ)) - θ)
      ≤ ((k : ℝ) / (13750 * ((m : ℝ) ^ 2 + (n : ℝ) ^ 2))) * (ε' * (1250 * ((m : ℝ) ^ 2 +
          (n : ℝ) ^ 2) * (Real.pi / 2 + 6 / (k : ℝ)) - θ)) := by
  have hkr : (2 : ℝ) ≤ k := by exact_mod_cast hk
  have hk0 : (0 : ℝ) < k := by linarith
  have hmr : (0 : ℝ) < m := by exact_mod_cast hm
  have hnr : (0 : ℝ) < n := by exact_mod_cast hn
  have ha : (0 : ℝ) < (m : ℝ) ^ 2 := by positivity
  have hb : (0 : ℝ) < (n : ℝ) ^ 2 := by positivity
  have hS : (0 : ℝ) < (m : ℝ) ^ 2 + (n : ℝ) ^ 2 := by positivity
  have hε0 : (0 : ℝ) ≤ 1 / (100 * (k : ℝ)) := by positivity
  have hκ0 : (0 : ℝ) ≤ 1 / (7500 * ((m : ℝ) ^ 2 + (n : ℝ) ^ 2)) := by positivity
  have hρ0 : (0 : ℝ) ≤ (k : ℝ) / (13750 * ((m : ℝ) ^ 2 + (n : ℝ) ^ 2)) := by positivity
  have hH := (kronecker_isHermitian (diracHam_isHermitian (L := J + 1) (fineHop m (J + 1)) 3)
      (Matrix.isHermitian_one : (1 : Matrix (ZMod (J + 1)) (ZMod (J + 1)) ℂ).IsHermitian))
  have hHR := diracHam_isHermitian (L := K + 1) (fineHop n (K + 1)) 3
  have hκe : -2 * (scaledTrainF_periodic
      (1 / (15000 * ((m : ℝ) ^ 2 + (n : ℝ) ^ 2)))).deriv_periodic.lift
      (0 : AddCircle (1 : ℝ)) = 1 / (7500 * ((m : ℝ) ^ 2 + (n : ℝ) ^ 2)) := by
    rw [scaledTrainF_deriv_lift_zero]
    field_simp
    ring
  have hρe : -2 * (scaledTrainF_periodic
      ((k : ℝ) / (27500 * ((m : ℝ) ^ 2 + (n : ℝ) ^ 2)))).deriv_periodic.lift
      (0 : AddCircle (1 : ℝ)) = (k : ℝ) / (13750 * ((m : ℝ) ^ 2 + (n : ℝ) ^ 2)) := by
    rw [scaledTrainF_deriv_lift_zero]
    field_simp
    ring
  have hπ1 := Real.pi_gt_d2
  have hx1 : (1 : ℝ) / (k : ℝ) ≤ 1 / 2 := one_div_le_one_div_of_le (by norm_num) hkr
  have hτ0 : 0 ≤ 1250 * (n : ℝ) ^ 2 * (Real.pi / 2 - 1 / (k : ℝ)) :=
    mul_nonneg (by positivity) (by linarith)
  have hst : 1250 * (m : ℝ) ^ 2 * (Real.pi / 2 - 1 / (k : ℝ))
      ≤ 1250 * ((m : ℝ) ^ 2 + (n : ℝ) ^ 2) * (Real.pi / 2 + 6 / (k : ℝ)) :=
    mul_le_mul (by linarith)
      (by linarith [div_pos (by norm_num : (0 : ℝ) < 6) hk0, one_div_pos.2 hk0])
      (by linarith) (by positivity)
  obtain ⟨w0, w1, w2, w3, -, -, -⟩ := releasedLate_gate ha hb hkr
  have hPh := eventMeetProj_isHermitian J
  have hfree : ∀ s : ℝ, arenaObs (eventMeetProj J)
      (arenaKick (idxCarrierU hH hPh
        (scaledTrainF_periodic (1 / (15000 * ((m : ℝ) ^ 2 + (n : ℝ) ^ 2))))
        (0 : AddCircle (1 : ℝ)) s)
        (prodRay (chainRay (finePacket (L := J + 1) m θ) (finePacket_ne_zero_at hm hJ θ))
          (oneSiteRay ((D : ℕ) : ZMod (J + 1)))))
      = arenaObs (regionProj (meetZone J ((D : ℕ) : ZMod (J + 1))))
        (arenaKick (idxFreeU (diracHam_isHermitian (L := J + 1) (fineHop m (J + 1)) 3) s)
          (chainRay (finePacket (L := J + 1) m θ) (finePacket_ne_zero_at hm hJ θ))) :=
    fun s => by
      rw [idxCarrierU_of_lift_eq_zero _ _ _ (scaledTrainF_lift_zero _),
        arenaObs_eventMeetProj_run_at]
  have hobs0 : ∀ s, 0 ≤ s →
      s ≤ 1250 * ((m : ℝ) ^ 2 + (n : ℝ) ^ 2) * (Real.pi / 2 + 6 / (k : ℝ)) - θ →
      0 ≤ arenaObs (eventMeetProj J)
        (arenaKick (idxCarrierU hH hPh
          (scaledTrainF_periodic (1 / (15000 * ((m : ℝ) ^ 2 + (n : ℝ) ^ 2))))
          (0 : AddCircle (1 : ℝ)) s)
          (prodRay (chainRay (finePacket (L := J + 1) m θ) (finePacket_ne_zero_at hm hJ θ))
            (oneSiteRay ((D : ℕ) : ZMod (J + 1))))) := fun s _ _ => by
    rw [hfree]
    exact arenaObs_regionProj_nonneg _ _
  have hD2' := mul_le_mul_of_nonneg_left hD2 (by norm_num : (0 : ℝ) ≤ 1250)
  have hobsε : ∀ s, 0 ≤ s →
      s ≤ 1250 * ((m : ℝ) ^ 2 + (n : ℝ) ^ 2) * (Real.pi / 2 + 6 / (k : ℝ)) - θ →
      arenaObs (eventMeetProj J)
        (arenaKick (idxCarrierU hH hPh
          (scaledTrainF_periodic (1 / (15000 * ((m : ℝ) ^ 2 + (n : ℝ) ^ 2))))
          (0 : AddCircle (1 : ℝ)) s)
          (prodRay (chainRay (finePacket (L := J + 1) m θ) (finePacket_ne_zero_at hm hJ θ))
            (oneSiteRay ((D : ℕ) : ZMod (J + 1))))) ≤ 1 / (960 * (k : ℝ)) := fun s hs0 hs1 => by
    rw [hfree]
    exact arenaObs_meetZone_finePacket_le hm hJ hk hmk _ (add_nonneg hθ0 hs0)
      (hD1.trans (le_add_of_nonneg_right hs0)) (by linarith)
  have hwin : -2 * (scaledTrainF_periodic
      (1 / (15000 * ((m : ℝ) ^ 2 + (n : ℝ) ^ 2)))).deriv_periodic.lift
      (0 : AddCircle (1 : ℝ)) * (1 / (960 * (k : ℝ))
        * (1250 * ((m : ℝ) ^ 2 + (n : ℝ) ^ 2) * (Real.pi / 2 + 6 / (k : ℝ)) - θ))
      ≤ (m : ℝ) ^ 2 / (375 * (k : ℝ) * ((m : ℝ) ^ 2 + (n : ℝ) ^ 2)) := by
    obtain ⟨-, g1⟩ := siteAngle_mem ((D : ℕ) : ZMod (J + 1))
    have hα1 : ringAngle (J + 1) ((D : ℕ) : ZMod (J + 1)) < 2 * Real.pi := g1
    have hπ2 : Real.pi < 63 / 20 := by
      have := Real.pi_lt_d2
      norm_num at this ⊢
      linarith
    have h2k : (0 : ℝ) ≤ 2 / (k : ℝ) := by positivity
    have hX : 1250 * ((m : ℝ) ^ 2 + (n : ℝ) ^ 2) * (Real.pi / 2 + 6 / (k : ℝ)) - θ
        ≤ 5907 * (m : ℝ) ^ 2 := by
      have a2 : (m : ℝ) ^ 2 * (ringAngle (J + 1) ((D : ℕ) : ZMod (J + 1)) - Real.pi / 2
          - 2 / (k : ℝ)) ≤ (m : ℝ) ^ 2 * (189 / 40) :=
        mul_le_mul_of_nonneg_left (by linarith) ha.le
      linarith
    have e : 1 / (7500 * ((m : ℝ) ^ 2 + (n : ℝ) ^ 2)) * (1 / (960 * (k : ℝ))
        * (1250 * ((m : ℝ) ^ 2 + (n : ℝ) ^ 2) * (Real.pi / 2 + 6 / (k : ℝ)) - θ))
        = (1250 * ((m : ℝ) ^ 2 + (n : ℝ) ^ 2) * (Real.pi / 2 + 6 / (k : ℝ)) - θ)
          / (7200000 * (k : ℝ) * ((m : ℝ) ^ 2 + (n : ℝ) ^ 2)) := by
      field_simp
      ring
    rw [hκe, e, div_le_div_iff₀ (by positivity) (by positivity)]
    have h9 := mul_le_mul_of_nonneg_right hX
      (by positivity : (0 : ℝ) ≤ (k : ℝ) * ((m : ℝ) ^ 2 + (n : ℝ) ^ 2))
    nlinarith [mul_pos ha (mul_pos hk0 hS)]
  have b1 := released_detector_quiet_shift_le hH
    (eventMeetProj_isHermitian J :
      (eventMeetProj J).IsHermitian) hHR
    (scaledTrainF_periodic (1 / (15000 * ((m : ℝ) ^ 2 + (n : ℝ) ^ 2))))
    (scaledTrainF_periodic ((k : ℝ) / (27500 * ((m : ℝ) ^ 2 + (n : ℝ) ^ 2))))
    (contDiff_gateWindow (1 / 6) ((m : ℝ) ^ 2 / (375 * (k : ℝ) * ((m : ℝ) ^ 2 + (n : ℝ) ^ 2)))
      ((m : ℝ) ^ 2 / (7 * (k : ℝ) * ((m : ℝ) ^ 2 + (n : ℝ) ^ 2))) (4 / 5)).continuous
    (c := 1) (by norm_num) (Q := Q)
    hQ1
    (prodRay (chainRay (finePacket (L := J + 1) m θ) (finePacket_ne_zero_at hm hJ θ))
        (oneSiteRay ((D : ℕ) : ZMod (J + 1))))
    (chainRay (finePacket (L := K + 1) n 0) (finePacket_ne_zero hn hK))
    (a₀ := 1 / 6)
    (δ := (m : ℝ) ^ 2 / (375 * (k : ℝ) * ((m : ℝ) ^ 2 + (n : ℝ) ^ 2)))
    (gateWindow_nonneg _ _ _ _) (gateWindow_le_one _ _ _ _)
    (fun x hx0 hx1 => gateWindow_eq_zero w0 w1 w2 w3 hx0 hx1)
    (φ := 0) (by rw [hκe]; exact hκ0) (χ₂ := 0) (by rw [hρe]; exact hρ0)
    (t := 1250 * ((m : ℝ) ^ 2 + (n : ℝ) ^ 2) * (Real.pi / 2 + 6 / (k : ℝ)) - θ)
    (ε := 1 / (960 * (k : ℝ))) (ε' := ε') (sub_nonneg.2 (hθ1.trans hst))
    hobs0 hobsε hwin
    hQε
  rw [hρe] at b1
  exact b1

/-- **The displacement of the receiver's detector when the carriers do not meet**, the
event pointer on the meeting projector and the target out of the event carrier's reach: at
most `1/100` at the second reading time. -/
theorem released_noMeeting_shift_le {J K D m n k : ℕ}
    {T : Matrix (ZMod (K + 1)) (ZMod (K + 1)) ℂ} (hT : T.IsHermitian)
    (qs : GenArena (ZMod (K + 1))) (hk5 : 5 ≤ k) (hm : 0 < m)
    (hn : 0 < n) (hnk : 800 * k ^ 3 ≤ n) (hmk : 100 * k ^ 3 ≤ m)
    (hJ : 640000 * m ^ 3 ≤ J + 1)
    (hK : 640000 * n ^ 3 ≤ K + 1) {θ : ℝ} (hθ0 : 0 ≤ θ)
    (hθ1 : θ ≤ 1250 * (m : ℝ) ^ 2 * (Real.pi / 2 - 1 / (k : ℝ)))
    (hD1 : 1250 * (m : ℝ) ^ 2 * (ringAngle (J + 1) ((D : ℕ) : ZMod (J + 1)) - 3 * Real.pi / 2
        + 2 / (k : ℝ)) ≤ θ)
    (hD2 : ((m : ℝ) ^ 2 + (n : ℝ) ^ 2) * (Real.pi / 2 + 6 / (k : ℝ))
      ≤ (m : ℝ) ^ 2 * (ringAngle (J + 1) ((D : ℕ) : ZMod (J + 1)) - Real.pi / 2
        - 2 / (k : ℝ)))
    (e : (((ZMod (J + 1) × Fin 2) × ZMod (J + 1)) × (ZMod (K + 1) × Fin 2)) × (ZMod (K + 1) × Fin 2)
      ≃ Fin (N + 1))
    (hloc : ∀ u, 0 ≤ u → u ≤ (1250 * ((m : ℝ) ^ 2 + (n : ℝ) ^ 2) * (Real.pi / 2 + 6 / (k : ℝ))
        - θ) →
      1 - 1 / (200 * (k : ℝ)) ≤ ∑ s ∈ (aheadArc (K + 1) (Real.pi / 2 - 1 / (2 * (k : ℝ))) (1 /
          (k : ℝ))),
        arenaObs (siteSel (id : ZMod (K + 1) → ZMod (K + 1)) s)
          (arenaKick (idxFreeU hT u) qs)) :
    stepShift
        (contMDiff_add_const_smul
      (contMDiff_coupledEnergy (Matrix.reindex e e (((diracHam (L := J + 1) (fineHop m (J
          + 1)) 3 ⊗ₖ (1 : Matrix (ZMod (J + 1)) (ZMod (J + 1)) ℂ))
            ⊗ₖ (1 : Matrix (ZMod (K + 1) × Fin 2) (ZMod (K + 1) × Fin 2) ℂ)
          + (1 : Matrix ((ZMod (J + 1) × Fin 2) × ZMod (J + 1)) ((ZMod (J + 1) × Fin 2) × ZMod
              (J + 1)) ℂ)
            ⊗ₖ hopClockH T ((k : ℝ) / (250 * ((m : ℝ) ^ 2 + (n : ℝ) ^ 2))))
          ⊗ₖ (1 : Matrix (ZMod (K + 1) × Fin 2) (ZMod (K + 1) × Fin 2) ℂ)))
        (Matrix.reindex e e (((eventMeetProj J)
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
        (scaledTrainF_periodic ((k : ℝ) / (27500 * ((m : ℝ) ^ 2 + (n : ℝ) ^ 2))))
        (contDiff_scaledTrainF ((k : ℝ) / (27500 * ((m : ℝ) ^ 2 + (n : ℝ) ^ 2))))
        (eventClockStart D qs hm hJ θ hn hK e)
        (1250 * ((m : ℝ) ^ 2 + (n : ℝ) ^ 2) * (Real.pi / 2 + 6 / (k : ℝ)) - θ) ≤ 1 / 100 := by
  have hk : 2 ≤ k := by omega
  have hkr : (2 : ℝ) ≤ k := by exact_mod_cast hk
  have hk5r : (5 : ℝ) ≤ k := by exact_mod_cast hk5
  have hk0 : (0 : ℝ) < k := by linarith
  have hmr : (0 : ℝ) < m := by exact_mod_cast hm
  have hnr : (0 : ℝ) < n := by exact_mod_cast hn
  have ha : (0 : ℝ) < (m : ℝ) ^ 2 := by positivity
  have hb : (0 : ℝ) < (n : ℝ) ^ 2 := by positivity
  have hS : (0 : ℝ) < ((m : ℝ) ^ 2 + (n : ℝ) ^ 2) := by positivity
  have hε0 : (0 : ℝ) ≤ 1 / (100 * (k : ℝ)) := by positivity
  have hρ0 : (0 : ℝ) ≤ ((k : ℝ) / (13750 * ((m : ℝ) ^ 2 + (n : ℝ) ^ 2))) := by positivity
  have hπ0 := Real.pi_pos
  have hπ1 := Real.pi_gt_d2
  have hH' := (kronecker_isHermitian (diracHam_isHermitian (L := J + 1) (fineHop m (J + 1)) 3)
      (Matrix.isHermitian_one : (1 : Matrix (ZMod (J + 1)) (ZMod (J + 1)) ℂ).IsHermitian))
  have hHc := hopClockH_isHermitian hT
    ((k : ℝ) / (250 * ((m : ℝ) ^ 2 + (n : ℝ) ^ 2)))
  have hHR := diracHam_isHermitian (L := K + 1) (fineHop n (K + 1)) 3
  have hρe : -2 * (scaledTrainF_periodic ((k : ℝ) / (27500 * ((m : ℝ) ^ 2 +
      (n : ℝ) ^ 2)))).deriv_periodic.lift
      (0 : AddCircle (1 : ℝ)) = ((k : ℝ) / (13750 * ((m : ℝ) ^ 2 + (n : ℝ) ^ 2))) := by
    rw [scaledTrainF_deriv_lift_zero]
    field_simp
    ring
  have hε1 : (0 : ℝ) ≤ 1 - 1 / (200 * (k : ℝ)) := by
    have : (1 : ℝ) / (200 * (k : ℝ)) ≤ 1 / 1000 :=
      one_div_le_one_div_of_le (by norm_num) (by linarith)
    linarith
  have e100 : (1 : ℝ) / (100 * (k : ℝ)) = 1 / (200 * (k : ℝ)) + 1 / (200 * (k : ℝ)) := by
    field_simp
    ring
  have hGdb := abs_releasedObs_le_two e (M := (meetProj ((ZMod (J + 1) × Fin 2) × ZMod (J + 1)) K
      (14 / (k : ℝ))))
    (fun p => abs_arenaObs_coincProj_le_one _ _ _ p)
  have hPh : (eventMeetProj J).IsHermitian :=
    eventMeetProj_isHermitian J
  have hx1 : (1 : ℝ) / (k : ℝ) ≤ 1 / 2 := one_div_le_one_div_of_le (by norm_num) hkr
  have ht2 : 0 ≤ (1250 * ((m : ℝ) ^ 2 + (n : ℝ) ^ 2) * (Real.pi / 2 + 6 / (k : ℝ)) - θ) := by
    have h1 : 1250 * (m : ℝ) ^ 2 * (Real.pi / 2 - 1 / (k : ℝ))
        ≤ 1250 * ((m : ℝ) ^ 2 + (n : ℝ) ^ 2) * (Real.pi / 2 + 6 / (k : ℝ)) :=
      mul_le_mul (by linarith)
        (by linarith [div_pos (by norm_num : (0 : ℝ) < 6) hk0, one_div_pos.2 hk0])
        (by linarith) (by positivity)
    linarith
  obtain ⟨-, -, -, d4⟩ := releasedLate_detector_margin hS hkr
  have hsand : ∀ t, 0 ≤ t → t ≤ (1250 * ((m : ℝ) ^ 2 + (n : ℝ) ^ 2) * (Real.pi / 2 + 6 /
      (k : ℝ)) - θ) →
      (1 - 1 / (200 * (k : ℝ))) * returnDetectorShift hH' hPh hHR
          (scaledTrainF_periodic (1 / (15000 * ((m : ℝ) ^ 2 + (n : ℝ) ^ 2))))
              (scaledTrainF_periodic ((k : ℝ) / (27500 * ((m : ℝ) ^ 2 + (n : ℝ) ^ 2))))
          (gateWindow (1 / 6) ((m : ℝ) ^ 2 / (375 * (k : ℝ) * ((m : ℝ) ^ 2 + (n : ℝ) ^ 2)))
          ((m : ℝ) ^ 2 / (7 * (k : ℝ) * ((m : ℝ) ^ 2 + (n : ℝ) ^ 2))) (4 / 5)) 1
          (regionProj (aheadArc (K + 1) (Real.pi / 2 + 1 / (2 * (k : ℝ))) (13 / (k : ℝ))))
          (prodRay (chainRay (finePacket (L := J + 1) m θ) (finePacket_ne_zero_at hm hJ θ))
        (oneSiteRay ((D : ℕ) : ZMod (J + 1))))
          (chainRay (finePacket (L := K + 1) n 0) (finePacket_ne_zero hn hK)) (1 / 6)
          (0 : AddCircle (1 : ℝ)) (0 : AddCircle (1 : ℝ)) t
        ≤ stepShift
          (contMDiff_add_const_smul
        (contMDiff_coupledEnergy (Matrix.reindex e e (((diracHam (L := J + 1) (fineHop m (J
            + 1)) 3 ⊗ₖ (1 : Matrix (ZMod (J + 1)) (ZMod (J + 1)) ℂ))
              ⊗ₖ (1 : Matrix (ZMod (K + 1) × Fin 2) (ZMod (K + 1) × Fin 2) ℂ)
            + (1 : Matrix ((ZMod (J + 1) × Fin 2) × ZMod (J + 1)) ((ZMod (J + 1) × Fin 2) × ZMod
                (J + 1)) ℂ)
              ⊗ₖ hopClockH T ((k : ℝ) / (250 * ((m : ℝ) ^ 2 + (n : ℝ) ^ 2))))
            ⊗ₖ (1 : Matrix (ZMod (K + 1) × Fin 2) (ZMod (K + 1) × Fin 2) ℂ)))
          (Matrix.reindex e e (((eventMeetProj J)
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
          (scaledTrainF_periodic ((k : ℝ) / (27500 * ((m : ℝ) ^ 2 + (n : ℝ) ^ 2))))
          (contDiff_scaledTrainF ((k : ℝ) / (27500 * ((m : ℝ) ^ 2 + (n : ℝ) ^ 2))))
          (eventClockStart D qs hm hJ θ hn hK e)
          t
      ∧ stepShift
          (contMDiff_add_const_smul
        (contMDiff_coupledEnergy (Matrix.reindex e e (((diracHam (L := J + 1) (fineHop m (J
            + 1)) 3 ⊗ₖ (1 : Matrix (ZMod (J + 1)) (ZMod (J + 1)) ℂ))
              ⊗ₖ (1 : Matrix (ZMod (K + 1) × Fin 2) (ZMod (K + 1) × Fin 2) ℂ)
            + (1 : Matrix ((ZMod (J + 1) × Fin 2) × ZMod (J + 1)) ((ZMod (J + 1) × Fin 2) × ZMod
                (J + 1)) ℂ)
              ⊗ₖ hopClockH T ((k : ℝ) / (250 * ((m : ℝ) ^ 2 + (n : ℝ) ^ 2))))
            ⊗ₖ (1 : Matrix (ZMod (K + 1) × Fin 2) (ZMod (K + 1) × Fin 2) ℂ)))
          (Matrix.reindex e e (((eventMeetProj J)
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
          (scaledTrainF_periodic ((k : ℝ) / (27500 * ((m : ℝ) ^ 2 + (n : ℝ) ^ 2))))
          (contDiff_scaledTrainF ((k : ℝ) / (27500 * ((m : ℝ) ^ 2 + (n : ℝ) ^ 2))))
          (eventClockStart D qs hm hJ θ hn hK e)
          t
        ≤ returnDetectorShift hH' hPh hHR
          (scaledTrainF_periodic (1 / (15000 * ((m : ℝ) ^ 2 + (n : ℝ) ^ 2))))
              (scaledTrainF_periodic ((k : ℝ) / (27500 * ((m : ℝ) ^ 2 + (n : ℝ) ^ 2))))
          (gateWindow (1 / 6) ((m : ℝ) ^ 2 / (375 * (k : ℝ) * ((m : ℝ) ^ 2 + (n : ℝ) ^ 2)))
          ((m : ℝ) ^ 2 / (7 * (k : ℝ) * ((m : ℝ) ^ 2 + (n : ℝ) ^ 2))) (4 / 5)) 1
          (regionProj (aheadArc (K + 1) (Real.pi / 2 - 1 / (2 * (k : ℝ))) (15 / (k : ℝ))))
          (prodRay (chainRay (finePacket (L := J + 1) m θ) (finePacket_ne_zero_at hm hJ θ))
        (oneSiteRay ((D : ℕ) : ZMod (J + 1))))
          (chainRay (finePacket (L := K + 1) n 0) (finePacket_ne_zero hn hK)) (1 / 6)
          (0 : AddCircle (1 : ℝ)) (0 : AddCircle (1 : ℝ)) t
          + ((k : ℝ) / (13750 * ((m : ℝ) ^ 2 + (n : ℝ) ^ 2))) * (1 / (200 * (k : ℝ))
              * t) := fun t h0 h1 => by
    have h := stepShift_released_between e (kronecker_add_isHermitian hH' hHc)
      (kronecker_isHermitian hPh (Matrix.isHermitian_one :
        (1 : Matrix (ZMod (K + 1) × Fin 2) (ZMod (K + 1) × Fin 2) ℂ).IsHermitian)) hHR
      (scaledTrainF_periodic (1 / (15000 * ((m : ℝ) ^ 2 + (n : ℝ) ^ 2))))
      (gateWindow_periodic (1 / 6) ((m : ℝ) ^ 2 / (375 * (k : ℝ) * ((m : ℝ) ^ 2 + (n : ℝ) ^ 2)))
        ((m : ℝ) ^ 2 / (7 * (k : ℝ) * ((m : ℝ) ^ 2 + (n : ℝ) ^ 2))) (4 / 5))
      (scaledTrainF_periodic ((k : ℝ) / (27500 * ((m : ℝ) ^ 2 + (n : ℝ) ^ 2))))
          (contDiff_scaledTrainF _)
      (contDiff_gateWindow (1 / 6) ((m : ℝ) ^ 2 / (375 * (k : ℝ) * ((m : ℝ) ^ 2 + (n : ℝ) ^ 2)))
        ((m : ℝ) ^ 2 / (7 * (k : ℝ) * ((m : ℝ) ^ 2 + (n : ℝ) ^ 2))) (4 / 5))
      (contDiff_scaledTrainF ((k : ℝ) / (27500 * ((m : ℝ) ^ 2 + (n : ℝ) ^ 2)))) 1
      (meetProj ((ZMod (J + 1) × Fin 2) × ZMod (J + 1)) K (14 / (k : ℝ)))
      (regionProj (aheadArc (K + 1) (Real.pi / 2 + 1 / (2 * (k : ℝ))) (13 / (k : ℝ))))
      (regionProj (aheadArc (K + 1) (Real.pi / 2 - 1 / (2 * (k : ℝ))) (15 / (k : ℝ))))
      (prodRay (prodRay (chainRay (finePacket (L := J + 1) m θ) (finePacket_ne_zero_at hm hJ θ))
        (oneSiteRay ((D : ℕ) : ZMod (J + 1)))) (hopClockRay qs))
      (chainRay (finePacket (L := K + 1) n 0) (finePacket_ne_zero hn hK)) (1 / 6)
      (0 : AddCircle (1 : ℝ))
      ((((1 / 12 : ℝ) : ℝ) : AddCircle (1 : ℝ)), (0 : AddCircle (1 : ℝ)))
      (scaledTrainF_lift_zero _) (by rw [hρe]; exact hρ0)
      (ε := 1 / (200 * (k : ℝ)))
      (T := (1250 * ((m : ℝ) ^ 2 + (n : ℝ) ^ 2) * (Real.pi / 2 + 6 / (k : ℝ)) - θ))
      (fun u hu0 huT => by
        rw [arenaKick_idxCarrierU_kronecker_add_prodRay hH' hPh hHc, arenaKick_hopClockRay hT]
        exact arenaObs_meetProj_between (by omega) _ _ _ _ (hloc u hu0 huT)) h0 h1
    rw [returnDetectorShift_kronecker_add hH' hPh hHc hHR,
      returnDetectorShift_kronecker_add hH' hPh hHc hHR] at h
    rw [← hρe]
    exact h
  have u1 := released_noMeetingRegion_shift_le (D := D) hk hm hn hmk hJ hK hθ0 hθ1 hD1 hD2
    (Q := (regionProj (aheadArc (K + 1) (Real.pi / 2 - 1 / (2 * (k : ℝ))) (15 / (k : ℝ)))))
    (arenaObs_regionProj_le_one _) (ε' := 1 / (200 * (k : ℝ)))
    (arenaObs_outerArc_finePacket_le hn hK hk5 hnk le_rfl
      (mul_nonneg (by positivity) (by linarith)))
  have s1 := (hsand _ ht2 le_rfl).2
  have a1 : stepShift
        (contMDiff_add_const_smul
      (contMDiff_coupledEnergy (Matrix.reindex e e (((diracHam (L := J + 1) (fineHop m (J
          + 1)) 3 ⊗ₖ (1 : Matrix (ZMod (J + 1)) (ZMod (J + 1)) ℂ))
            ⊗ₖ (1 : Matrix (ZMod (K + 1) × Fin 2) (ZMod (K + 1) × Fin 2) ℂ)
          + (1 : Matrix ((ZMod (J + 1) × Fin 2) × ZMod (J + 1)) ((ZMod (J + 1) × Fin 2) × ZMod
              (J + 1)) ℂ)
            ⊗ₖ hopClockH T ((k : ℝ) / (250 * ((m : ℝ) ^ 2 + (n : ℝ) ^ 2))))
          ⊗ₖ (1 : Matrix (ZMod (K + 1) × Fin 2) (ZMod (K + 1) × Fin 2) ℂ)))
        (Matrix.reindex e e (((eventMeetProj J)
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
        (scaledTrainF_periodic ((k : ℝ) / (27500 * ((m : ℝ) ^ 2 + (n : ℝ) ^ 2))))
        (contDiff_scaledTrainF ((k : ℝ) / (27500 * ((m : ℝ) ^ 2 + (n : ℝ) ^ 2))))
        (eventClockStart D qs hm hJ θ hn hK e)
        (1250 * ((m : ℝ) ^ 2 + (n : ℝ) ^ 2) * (Real.pi / 2 + 6 / (k : ℝ)) - θ)
      ≤ ((k : ℝ) / (13750 * ((m : ℝ) ^ 2 + (n : ℝ) ^ 2))) * (1 / (100 * (k : ℝ)) * (1250 *
          ((m : ℝ) ^ 2 + (n : ℝ) ^ 2) * (Real.pi / 2 + 6 / (k : ℝ)) - θ)) := by
    have h := s1.trans (add_le_add u1 le_rfl)
    have e : ((k : ℝ) / (13750 * ((m : ℝ) ^ 2 + (n : ℝ) ^ 2))) * (1 / (100 * (k : ℝ)) * (1250 *
        ((m : ℝ) ^ 2 + (n : ℝ) ^ 2) * (Real.pi / 2 + 6 / (k : ℝ)) - θ))
        = ((k : ℝ) / (13750 * ((m : ℝ) ^ 2 + (n : ℝ) ^ 2))) * (1 / (200 * (k : ℝ)) * (1250 *
            ((m : ℝ) ^ 2 + (n : ℝ) ^ 2) * (Real.pi / 2 + 6 / (k : ℝ)) - θ))
          + ((k : ℝ) / (13750 * ((m : ℝ) ^ 2 + (n : ℝ) ^ 2))) * (1 / (200 * (k : ℝ)) * (1250 *
              ((m : ℝ) ^ 2 + (n : ℝ) ^ 2) * (Real.pi / 2 + 6 / (k : ℝ)) - θ)) := by
      rw [e100]
      ring
    rw [e]
    exact h
  exact a1.trans ((mul_le_mul_of_nonneg_left
    (mul_le_mul_of_nonneg_left (sub_le_self _ hθ0) hε0) hρ0).trans d4)

set_option synthInstance.maxSize 1024 in
/-- ★★★ **Two carriers that do not meet stop no clock, on an open set of starts.** The
arena and the energy of UD-298: the event pointer is coupled to the meeting projector of the
event carrier and the target. The target is on a site `D` out of the event carrier's reach
for the run: with `α` its angle, `1250 m² (α − 3π/2 + 2/k) ≤ θ` and
`(m² + n²)(π/2 + 6/k) ≤ m² (α − π/2 − 2/k)`. For `k ≥ 5`, `m ≥ 100 k³`, `n ≥ 800 k³` and a
clock that stays where it is: there is an open set of starts of the whole arena, containing
the prepared start, such that from each of its starts, at every flow time `t` of
`[0, 1250 (m² + n²)(π/2 + 6/k) − θ]`, there is a number `c` for which "the detector has
counted `0` at `1250 (m² + n²)(π/2 + 6/k) − θ`" and "the stamp has counted `c` at `t`" are
recorded facts of the one run, and `|2π c − R t| ≤ 2π`, `R = k/(250 (m² + n²))`. -/
theorem released_noMeeting_open_starts {J K D m n k : ℕ}
    {T : Matrix (ZMod (K + 1)) (ZMod (K + 1)) ℂ} (hT : T.IsHermitian)
    (qs : GenArena (ZMod (K + 1))) (hk5 : 5 ≤ k) (hm : 0 < m)
    (hn : 0 < n) (hnk : 800 * k ^ 3 ≤ n) (hmk : 100 * k ^ 3 ≤ m)
    (hmn : 7 * (m ^ 2 + n ^ 2) ≤ 3 * k * n ^ 2) (hJ : 640000 * m ^ 3 ≤ J + 1)
    (hK : 640000 * n ^ 3 ≤ K + 1) {θ : ℝ} (hθ0 : 0 ≤ θ)
    (hθ1 : θ ≤ 1250 * (m : ℝ) ^ 2 * (Real.pi / 2 - 1 / (k : ℝ)))
    (hD1 : 1250 * (m : ℝ) ^ 2 * (ringAngle (J + 1) ((D : ℕ) : ZMod (J + 1)) - 3 * Real.pi / 2
        + 2 / (k : ℝ)) ≤ θ)
    (hD2 : ((m : ℝ) ^ 2 + (n : ℝ) ^ 2) * (Real.pi / 2 + 6 / (k : ℝ))
      ≤ (m : ℝ) ^ 2 * (ringAngle (J + 1) ((D : ℕ) : ZMod (J + 1)) - Real.pi / 2
        - 2 / (k : ℝ)))
    (e : (((ZMod (J + 1) × Fin 2) × ZMod (J + 1)) × (ZMod (K + 1) × Fin 2)) × (ZMod (K + 1) × Fin 2)
      ≃ Fin (N + 1))
    (hloc : ∀ u, 0 ≤ u → u ≤ (1250 * ((m : ℝ) ^ 2 + (n : ℝ) ^ 2) * (Real.pi / 2 + 6 / (k : ℝ))
        - θ) →
      1 - 1 / (200 * (k : ℝ)) ≤ ∑ s ∈ (aheadArc (K + 1) (Real.pi / 2 - 1 / (2 * (k : ℝ))) (1 /
          (k : ℝ))),
        arenaObs (siteSel (id : ZMod (K + 1) → ZMod (K + 1)) s)
          (arenaKick (idxFreeU hT u) qs)) :
    ∃ U : Set (TriSigma N), IsOpen U
      ∧ (eventOneRunStart D qs hm hJ θ hn hK e) ∈ U
      ∧ ∀ z ∈ U,
        ∀ t, 0 ≤ t →
        t ≤ (1250 * ((m : ℝ) ^ 2 + (n : ℝ) ^ 2) * (Real.pi / 2 + 6 / (k : ℝ)) - θ) →
        ∃ c : ℕ, z ∈ compatibleSet (meetingEventReadout T m k hn hK
            (eventMeetProj J) e).semantics
              [TickReadout.startFact (1 : Fin 3)
                  (1250 * ((m : ℝ) ^ 2 + (n : ℝ) ^ 2) * (Real.pi / 2 + 6 / (k : ℝ)) - θ) 0,
                TickReadout.startFact (2 : Fin 3) t c]
          ∧ |(c : ℝ) * (2 * Real.pi)
              - ((k : ℝ) / (250 * ((m : ℝ) ^ 2 + (n : ℝ) ^ 2))) * t|
            ≤ 2 * Real.pi := by
  have hk : 2 ≤ k := by omega
  have hkr : (2 : ℝ) ≤ k := by exact_mod_cast hk
  have hk0 : (0 : ℝ) < k := by linarith
  have hmr : (0 : ℝ) < m := by exact_mod_cast hm
  have hnr : (0 : ℝ) < n := by exact_mod_cast hn
  have ha : (0 : ℝ) < (m : ℝ) ^ 2 := by positivity
  have hb : (0 : ℝ) < (n : ℝ) ^ 2 := by positivity
  have hS : (0 : ℝ) < ((m : ℝ) ^ 2 + (n : ℝ) ^ 2) := by positivity
  have hmnr : 7 * ((m : ℝ) ^ 2 + (n : ℝ) ^ 2) ≤ 3 * (k : ℝ) * (n : ℝ) ^ 2 := by
    exact_mod_cast hmn
  have hR : (0 : ℝ) < ((k : ℝ) / (250 * ((m : ℝ) ^ 2 + (n : ℝ) ^ 2))) := by positivity
  have hρ0 : (0 : ℝ) < ((k : ℝ) / (1000 * ((m : ℝ) ^ 2 + (n : ℝ) ^ 2))) := by positivity
  have hρe : -2 * (scaledTrainF_periodic
      ((k : ℝ) / (2000 * ((m : ℝ) ^ 2 + (n : ℝ) ^ 2)))).deriv_periodic.lift
      (0 : AddCircle (1 : ℝ)) = ((k : ℝ) / (1000 * ((m : ℝ) ^ 2 + (n : ℝ) ^ 2))) := by
    rw [scaledTrainF_deriv_lift_zero]
    field_simp
    ring
  obtain ⟨-, n2, -, -, -, n8⟩ := releasedReading_numbers ha hb hkr hmnr
  obtain ⟨-, -, -, -, -, o6, o7, -, -, -, -, -, -, -⟩ :=
    releasedLate_times ha hb hkr hmnr
  obtain ⟨m1, m2, m3⟩ := releasedStamp_numbers θ ha hb hkr
  have hπ0 := Real.pi_pos
  have hπ1 := Real.pi_gt_d2
  have hH' := (kronecker_isHermitian (diracHam_isHermitian (L := J + 1) (fineHop m (J + 1)) 3)
      (Matrix.isHermitian_one : (1 : Matrix (ZMod (J + 1)) (ZMod (J + 1)) ℂ).IsHermitian))
  have hPh : (eventMeetProj J).IsHermitian :=
    eventMeetProj_isHermitian J
  have hHc := hopClockH_isHermitian hT
    ((k : ℝ) / (250 * ((m : ℝ) ^ 2 + (n : ℝ) ^ 2)))
  have hHR := diracHam_isHermitian (L := K + 1) (fineHop n (K + 1)) 3
  have hta : 0 ≤ (1250 * ((m : ℝ) ^ 2 + (n : ℝ) ^ 2) * (Real.pi / 2 - 1 / (k : ℝ)) - θ) :=
    sub_nonneg.2 (hθ1.trans o6)
  have ht2 : 0 ≤ (1250 * ((m : ℝ) ^ 2 + (n : ℝ) ^ 2) * (Real.pi / 2 + 6 / (k : ℝ)) - θ) :=
    sub_nonneg.2 ((hθ1.trans o6).trans o7)
  have hab : (1250 * ((m : ℝ) ^ 2 + (n : ℝ) ^ 2) * (Real.pi / 2 - 1 / (k : ℝ)) - θ)
      ≤ (1250 * ((m : ℝ) ^ 2 + (n : ℝ) ^ 2) * (Real.pi / 2 + 6 / (k : ℝ)) - θ) :=
    sub_le_sub_right o7 θ
  have hHs := contMDiff_add_const_smul
      (contMDiff_coupledEnergy (Matrix.reindex e e (((diracHam (L := J + 1) (fineHop m (J
          + 1)) 3 ⊗ₖ (1 : Matrix (ZMod (J + 1)) (ZMod (J + 1)) ℂ))
            ⊗ₖ (1 : Matrix (ZMod (K + 1) × Fin 2) (ZMod (K + 1) × Fin 2) ℂ)
          + (1 : Matrix ((ZMod (J + 1) × Fin 2) × ZMod (J + 1)) ((ZMod (J + 1) × Fin 2) × ZMod
              (J + 1)) ℂ)
            ⊗ₖ hopClockH T ((k : ℝ) / (250 * ((m : ℝ) ^ 2 + (n : ℝ) ^ 2))))
          ⊗ₖ (1 : Matrix (ZMod (K + 1) × Fin 2) (ZMod (K + 1) × Fin 2) ℂ)))
        (Matrix.reindex e e (((eventMeetProj J)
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
          ((m : ℝ) ^ 2 / (7 * (k : ℝ) * ((m : ℝ) ^ 2 + (n : ℝ) ^ 2))) (4 / 5))) (1 : ℝ)
  have hGd :=
    (contMDiff_sectorEnergy (contMDiff_schrodingerHamiltonian (m := ∞)
      (Matrix.reindex e e (meetProj ((ZMod (J + 1) × Fin 2) × ZMod (J + 1)) K (14 / (k : ℝ))))))
  have hGd0 := releasedObs_nonpos e (M := (meetProj ((ZMod (J + 1) × Fin 2) × ZMod (J + 1)) K
      (14 / (k : ℝ))))
    fun p => arenaObs_coincProj_nonneg _ _ _ p
  have hGdb := abs_releasedObs_le_two e
    (M := (meetProj ((ZMod (J + 1) × Fin 2) × ZMod (J + 1)) K (14 / (k : ℝ))))
    (fun p => abs_arenaObs_coincProj_le_one _ _ _ p)
  have hKc :=
    (contMDiff_sectorEnergy (contMDiff_schrodingerHamiltonian (m := ∞)
      (Matrix.reindex e e (placedClockY ((ZMod (J + 1) × Fin 2) × ZMod (J + 1)) (ZMod (K + 1))
        (ZMod (K + 1) × Fin 2)))))
  have hKb := abs_releasedObs_le_two e
    (M := placedClockY ((ZMod (J + 1) × Fin 2) × ZMod (J + 1)) (ZMod (K + 1)) (ZMod (K
        + 1) × Fin 2))
    (fun p => abs_arenaObs_placedClockY_le_one p)
  have hhd := scaledTrainF_periodic ((k : ℝ) / (27500 * ((m : ℝ) ^ 2 + (n : ℝ) ^ 2)))
  have hcd := contDiff_scaledTrainF ((k : ℝ) / (27500 * ((m : ℝ) ^ 2 + (n : ℝ) ^ 2)))
  have hhc := scaledTrainF_periodic ((k : ℝ) / (2000 * ((m : ℝ) ^ 2 + (n : ℝ) ^ 2)))
  have hcc := contDiff_scaledTrainF ((k : ℝ) / (2000 * ((m : ℝ) ^ 2 + (n : ℝ) ^ 2)))
  have hw := arcWindow_periodic (1 / 6) (7 / 30) (1 / 6)
  have hcw := contDiff_arcWindow (1 / 6) (7 / 30) (1 / 6)
  have hWb := abs_windowObs_le_two hw
    (fun x => by
      rw [abs_of_nonneg (arcWindow_nonneg _ _ _ _)]
      exact arcWindow_le_one _ _ _ _) hKb
  have hσe : -2 * (scaledTrainF_periodic
      ((k : ℝ) / (27500 * ((m : ℝ) ^ 2 + (n : ℝ) ^ 2)))).deriv_periodic.lift
      (0 : AddCircle (1 : ℝ)) = (k : ℝ) / (13750 * ((m : ℝ) ^ 2 + (n : ℝ) ^ 2)) := by
    rw [scaledTrainF_deriv_lift_zero]
    field_simp
    ring
  have hneg : hhd.deriv_periodic.lift (0 : AddCircle (1 : ℝ)) < 0 := by
    have h := hσe
    have hσ0 : (0 : ℝ) < (k : ℝ) / (13750 * ((m : ℝ) ^ 2 + (n : ℝ) ^ 2)) := by positivity
    linarith
  have habs : |hhd.deriv_periodic.lift (0 : AddCircle (1 : ℝ))|
      = (k : ℝ) / (27500 * ((m : ℝ) ^ 2 + (n : ℝ) ^ 2)) := by
    rw [scaledTrainF_deriv_lift_zero, abs_neg, abs_of_pos (by positivity)]
  have hl' : hhc.deriv_periodic.lift (0 : AddCircle (1 : ℝ))
      = -(((k : ℝ) / (1000 * ((m : ℝ) ^ 2 + (n : ℝ) ^ 2))) / 2) := by
    have h := hρe
    linarith
  have d0 := stepShift_zero hHs hGd hhd hcd (eventClockStart D qs hm hJ θ hn hK e)
  have E3 : ∀ t : ℝ, stampShift hHs hGd hKc hhd hcd hhc hcc hw hcw
        (eventOneRunStart D qs hm hJ θ hn hK e) t
      = gatedSineShift ((k : ℝ) / (1000 * ((m : ℝ) ^ 2 + (n : ℝ) ^ 2)))
        ((k : ℝ) / (250 * ((m : ℝ) ^ 2 + (n : ℝ) ^ 2)))
        (fun u => 1 - arcWindow (1 / 6) (7 / 30) (1 / 6)
          (1 / 12 + stepShift hHs hGd hhd hcd (eventClockStart D qs hm hJ θ hn hK e) u)) t :=
    fun t => by
      have h := stampShift_released_sine e (kronecker_add_isHermitian hH' hHc)
        (kronecker_isHermitian hPh (Matrix.isHermitian_one :
          (1 : Matrix (ZMod (K + 1) × Fin 2) (ZMod (K + 1) × Fin 2) ℂ).IsHermitian))
        hHR
        (scaledTrainF_periodic (1 / (15000 * ((m : ℝ) ^ 2 + (n : ℝ) ^ 2))))
        (gateWindow_periodic (1 / 6) ((m : ℝ) ^ 2 / (375 * (k : ℝ) * ((m : ℝ) ^ 2 + (n : ℝ) ^ 2)))
          ((m : ℝ) ^ 2 / (7 * (k : ℝ) * ((m : ℝ) ^ 2 + (n : ℝ) ^ 2))) (4 / 5))
        hhd hhc hw (contDiff_scaledTrainF _) (contDiff_gateWindow _ _ _ _) hcd hcc hcw 1
        (meetProj ((ZMod (J + 1) × Fin 2) × ZMod (J + 1)) K (14 / (k : ℝ)))
        (placedClockY ((ZMod (J + 1) × Fin 2) × ZMod (J + 1)) (ZMod (K + 1)) (ZMod (K + 1) × Fin 2))
        (prodRay (prodRay (chainRay (finePacket (L := J + 1) m θ) (finePacket_ne_zero_at hm hJ θ))
        (oneSiteRay ((D : ℕ) : ZMod (J + 1))))
        (hopClockRay qs))
        (chainRay (finePacket (L := K + 1) n 0) (finePacket_ne_zero hn hK)) (1 / 6)
        (0 : AddCircle (1 : ℝ))
        (χ := ((((1 / 12 : ℝ) : ℝ) : AddCircle (1 : ℝ)), (0 : AddCircle (1 : ℝ))))
        (ψ := ((((1 / 12 : ℝ) : ℝ) : AddCircle (1 : ℝ)), (0 : AddCircle (1 : ℝ))))
        (scaledTrainF_lift_zero _) (scaledTrainF_lift_zero _)
        (R := ((k : ℝ) / (250 * ((m : ℝ) ^ 2 + (n : ℝ) ^ 2))))
        (fun u => arenaObs_hopClockY_run hH' hPh _ hT _ _ u _ _ _) (1 / 12) rfl t
      dsimp only at h
      rw [hρe] at h
      exact h
  have hWc : Continuous fun u : ℝ => 1 - arcWindow (1 / 6) (7 / 30) (1 / 6)
      (1 / 12 + stepShift hHs hGd hhd hcd (eventClockStart D qs hm hJ θ hn hK e) u) :=
    continuous_const.sub (hcw.continuous.comp
      (continuous_const.add
        (continuous_stepShift_time hHs hGd hhd hcd (eventClockStart D qs hm hJ θ hn hK e))))
  have d1 := released_noMeeting_shift_le (D := D) hT qs hk5 hm hn hnk hmk hJ hK hθ0 hθ1 hD1 hD2 e
    hloc
  have hmono := monotoneOn_stepShift hHs hGd hhd hcd hGd0
    (eventClockStart D qs hm hJ θ hn hK e) hneg.le
    (1250 * ((m : ℝ) ^ 2 + (n : ℝ) ^ 2) * (Real.pi / 2 + 6 / (k : ℝ)) - θ)
  have dm : ∀ a b : ℝ, 0 ≤ a → a ≤ b →
      b ≤ (1250 * ((m : ℝ) ^ 2 + (n : ℝ) ^ 2) * (Real.pi / 2 + 6 / (k : ℝ)) - θ) →
      stepShift hHs hGd hhd hcd (eventClockStart D qs hm hJ θ hn hK e) a
        ≤ stepShift hHs hGd hhd hcd (eventClockStart D qs hm hJ θ hn hK e) b := fun a b h1 h2 h3 =>
    hmono ⟨h1, h2.trans h3⟩ ⟨h1.trans h2, h3⟩ h2
  have dA : ∀ u, 0 ≤ u →
      u ≤ (1250 * ((m : ℝ) ^ 2 + (n : ℝ) ^ 2) * (Real.pi / 2 + 6 / (k : ℝ)) - θ) →
      0 ≤ stepShift hHs hGd hhd hcd (eventClockStart D qs hm hJ θ hn hK e) u
        ∧ stepShift hHs hGd hhd hcd (eventClockStart D qs hm hJ θ hn hK e) u ≤ 1 / 100 := by
    intro u h1 h2
    have e1 := dm 0 u le_rfl h1 h2
    rw [d0] at e1
    exact ⟨e1, (dm u _ h1 h2 le_rfl).trans d1⟩
  have gA : ∀ u, 0 ≤ u →
      u ≤ (1250 * ((m : ℝ) ^ 2 + (n : ℝ) ^ 2) * (Real.pi / 2 + 6 / (k : ℝ)) - θ) →
      arcWindow (1 / 6) (7 / 30) (1 / 6)
        (1 / 12 + stepShift hHs hGd hhd hcd (eventClockStart D qs hm hJ θ hn hK e) u) = 1 :=
    fun u h1 h2 => by
      obtain ⟨p, q⟩ := dA u h1 h2
      exact arcWindow_eq_one (by norm_num) (by norm_num) (by norm_num)
        (by rw [abs_le]; constructor <;> linarith)
  have hopen2 : ∀ t, 0 ≤ t →
      t ≤ (1250 * ((m : ℝ) ^ 2 + (n : ℝ) ^ 2) * (Real.pi / 2 + 6 / (k : ℝ)) - θ) →
      |stampShift hHs hGd hKc hhd hcd hhc hcc hw hcw (eventOneRunStart D qs hm hJ θ hn hK e) t
        - ((k : ℝ) / (1000 * ((m : ℝ) ^ 2 + (n : ℝ) ^ 2)))
          / ((k : ℝ) / (250 * ((m : ℝ) ^ 2 + (n : ℝ) ^ 2)))
          * (1 - Real.cos (((k : ℝ) / (250 * ((m : ℝ) ^ 2 + (n : ℝ) ^ 2))) * t))|
        ≤ 0 := fun t h1 h2 => by
    rw [E3 t]
    refine (abs_gatedSineShift_sub_swing_le hWc hR.ne' hρ0.le h1 (ε := 0)
      fun u hu0 hu1 => ?_).trans (by rw [zero_mul, mul_zero])
    rw [gA u hu0 (hu1.trans h2), sub_self]
    exact ⟨le_rfl, le_rfl⟩
  have hz1 : (eventOneRunStart D qs hm hJ θ hn hK e)
      ∈ stampZeroStarts hHs hGd hKc hhd hcd hhc hcc hw hcw
        (1250 * ((m : ℝ) ^ 2 + (n : ℝ) ^ 2) * (Real.pi / 2 + 6 / (k : ℝ)) - θ) :=
    mem_stampZeroStarts_of_lift_eq_zero hHs hGd hKc hhd hcd hhc hcc hw hcw
      (eventClockStart D qs hm hJ θ hn hK e)
      (ψ := ((((1 / 12 : ℝ) : ℝ) : AddCircle (1 : ℝ)), (0 : AddCircle (1 : ℝ))))
      (scaledTrainF_lift_zero _) (r₀ := 1 / 12) ⟨by norm_num, by norm_num⟩ rfl hmono
      (lt_of_le_of_lt d1 (by norm_num))
  have hz2 : (eventOneRunStart D qs hm hJ θ hn hK e)
      ∈ stampReadingStarts hHs hGd hKc hhd hcd hhc hcc hw hcw
        (eventOneRunStart D qs hm hJ θ hn hK e)
        (1250 * ((m : ℝ) ^ 2 + (n : ℝ) ^ 2) * (Real.pi / 2 + 6 / (k : ℝ)) - θ) (1 / 200)
        (101 / 100 * ((k : ℝ) / (1000 * ((m : ℝ) ^ 2 + (n : ℝ) ^ 2)))) (1 / 12) (1 / 200) :=
    mem_stampReadingStarts_self hHs hGd hKc hhd hcd hhc hcc hw hcw _ _ (by norm_num)
      (by
        show 2 * |hhc.deriv_periodic.lift (0 : AddCircle (1 : ℝ))| < _
        rw [hl', abs_neg, abs_of_pos (by positivity)]
        linarith)
      ⟨1 / 12, ⟨by norm_num, by norm_num⟩, rfl⟩
  refine ⟨_, (isOpen_stampZeroStarts hHs hGd hKc hhd hcd hhc hcc hw hcw _).inter
    (isOpen_stampReadingStarts hHs hGd hKc hhd hcd hhc hcc hw hcw _ _ _ _ _ _), ⟨hz1, hz2⟩,
    fun z hz => ?_⟩
  exact stamp_idle_reading hHs hGd hKc hhd hcd hhc hcc hw hcw hR
    (div_pos hρ0 hR) le_rfl (by norm_num : (0 : ℝ) ≤ 1 / 200)
    hopen2 hz.1 hz.2 (by norm_num) (by norm_num)
    (by rw [n2]; norm_num) (by rw [n2]; norm_num)

set_option synthInstance.maxSize 1024 in
/-- ★★★ **Two carriers that do not meet stop no clock, from a set of starts of positive
measure.** With the event pointer on the meeting projector and the target out of the event
carrier's reach: the set of starts from which the detector has counted `0` at
`1250 (m² + n²)(π/2 + 6/k) − θ` and, at every flow time `t` up to it, the stamp has counted
a `c` with `|2π c − R t| ≤ 2π`, as facts of the one run, has positive measure for the
measure of the dynamics. -/
theorem released_noMeeting_measure_pos {J K D m n k : ℕ}
    {T : Matrix (ZMod (K + 1)) (ZMod (K + 1)) ℂ} (hT : T.IsHermitian)
    (qs : GenArena (ZMod (K + 1))) (hk5 : 5 ≤ k) (hm : 0 < m)
    (hn : 0 < n) (hnk : 800 * k ^ 3 ≤ n) (hmk : 100 * k ^ 3 ≤ m)
    (hmn : 7 * (m ^ 2 + n ^ 2) ≤ 3 * k * n ^ 2) (hJ : 640000 * m ^ 3 ≤ J + 1)
    (hK : 640000 * n ^ 3 ≤ K + 1) {θ : ℝ} (hθ0 : 0 ≤ θ)
    (hθ1 : θ ≤ 1250 * (m : ℝ) ^ 2 * (Real.pi / 2 - 1 / (k : ℝ)))
    (hD1 : 1250 * (m : ℝ) ^ 2 * (ringAngle (J + 1) ((D : ℕ) : ZMod (J + 1)) - 3 * Real.pi / 2
        + 2 / (k : ℝ)) ≤ θ)
    (hD2 : ((m : ℝ) ^ 2 + (n : ℝ) ^ 2) * (Real.pi / 2 + 6 / (k : ℝ))
      ≤ (m : ℝ) ^ 2 * (ringAngle (J + 1) ((D : ℕ) : ZMod (J + 1)) - Real.pi / 2
        - 2 / (k : ℝ)))
    (e : (((ZMod (J + 1) × Fin 2) × ZMod (J + 1)) × (ZMod (K + 1) × Fin 2)) × (ZMod (K + 1) × Fin 2)
      ≃ Fin (N + 1))
    (hloc : ∀ u, 0 ≤ u → u ≤ (1250 * ((m : ℝ) ^ 2 + (n : ℝ) ^ 2) * (Real.pi / 2 + 6 / (k : ℝ))
        - θ) →
      1 - 1 / (200 * (k : ℝ)) ≤ ∑ s ∈ (aheadArc (K + 1) (Real.pi / 2 - 1 / (2 * (k : ℝ))) (1 /
          (k : ℝ))),
        arenaObs (siteSel (id : ZMod (K + 1) → ZMod (K + 1)) s)
          (arenaKick (idxFreeU hT u) qs)) :
    0 < ((echoVolume N).prod (volume : Measure KTorus))
      {z : TriSigma N |
        ∀ t, 0 ≤ t →
        t ≤ (1250 * ((m : ℝ) ^ 2 + (n : ℝ) ^ 2) * (Real.pi / 2 + 6 / (k : ℝ)) - θ) →
        ∃ c : ℕ, z ∈ compatibleSet (meetingEventReadout T m k hn hK
            (eventMeetProj J) e).semantics
              [TickReadout.startFact (1 : Fin 3)
                  (1250 * ((m : ℝ) ^ 2 + (n : ℝ) ^ 2) * (Real.pi / 2 + 6 / (k : ℝ)) - θ) 0,
                TickReadout.startFact (2 : Fin 3) t c]
          ∧ |(c : ℝ) * (2 * Real.pi)
              - ((k : ℝ) / (250 * ((m : ℝ) ^ 2 + (n : ℝ) ^ 2))) * t|
            ≤ 2 * Real.pi} := by
  obtain ⟨U, hU, hx, hsub⟩ :=
    released_noMeeting_open_starts (D := D) hT qs hk5 hm hn hnk hmk hmn hJ hK hθ0 hθ1
      hD1 hD2 e hloc
  have := isOpenPosMeasure_stampMeasure N
  exact (hU.measure_pos _ ⟨_, hx⟩).trans_le (measure_mono fun z hz' => hsub z hz')

set_option synthInstance.maxSize 1024 in
/-- ★★★ **Two carriers that do not meet stop no clock, with nothing assumed of the clock.**
The statement of `released_noMeeting_open_starts` for the clock of UD-299, which hops to its
neighbours with an amplitude `|h| ≤ 2` from the site `G` of its ring of `K + 1 = 4G` sites.
It takes `m ≤ n`. -/
theorem released_noMeeting_stayingClock_open_starts {J K D m n k : ℕ}
    {G : ℕ} (hK4 : K + 1 = 4 * G) {h : ℝ} (hh : |h| ≤ 2) (hk5 : 5 ≤ k) (hm : 0 < m)
    (hn : 0 < n) (hnk : 800 * k ^ 3 ≤ n) (hmk : 100 * k ^ 3 ≤ m) (hmn' : m ≤ n)
    (hmn : 7 * (m ^ 2 + n ^ 2) ≤ 3 * k * n ^ 2) (hJ : 640000 * m ^ 3 ≤ J + 1)
    (hK : 640000 * n ^ 3 ≤ K + 1) {θ : ℝ} (hθ0 : 0 ≤ θ)
    (hθ1 : θ ≤ 1250 * (m : ℝ) ^ 2 * (Real.pi / 2 - 1 / (k : ℝ)))
    (hD1 : 1250 * (m : ℝ) ^ 2 * (ringAngle (J + 1) ((D : ℕ) : ZMod (J + 1)) - 3 * Real.pi / 2
        + 2 / (k : ℝ)) ≤ θ)
    (hD2 : ((m : ℝ) ^ 2 + (n : ℝ) ^ 2) * (Real.pi / 2 + 6 / (k : ℝ))
      ≤ (m : ℝ) ^ 2 * (ringAngle (J + 1) ((D : ℕ) : ZMod (J + 1)) - Real.pi / 2
        - 2 / (k : ℝ)))
    (e : (((ZMod (J + 1) × Fin 2) × ZMod (J + 1)) × (ZMod (K + 1) × Fin 2)) × (ZMod (K + 1) × Fin 2)
      ≃ Fin (N + 1)) :
    ∃ U : Set (TriSigma N), IsOpen U
      ∧ (eventOneRunStart D (oneSiteRay ((G : ℕ) : ZMod (K + 1))) hm hJ θ hn hK e) ∈ U
      ∧ ∀ z ∈ U,
        ∀ t, 0 ≤ t →
        t ≤ (1250 * ((m : ℝ) ^ 2 + (n : ℝ) ^ 2) * (Real.pi / 2 + 6 / (k : ℝ)) - θ) →
        ∃ c : ℕ, z ∈ compatibleSet (meetingEventReadout (ringHopH (K + 1) h) m k hn hK
            (eventMeetProj J) e).semantics
              [TickReadout.startFact (1 : Fin 3)
                  (1250 * ((m : ℝ) ^ 2 + (n : ℝ) ^ 2) * (Real.pi / 2 + 6 / (k : ℝ)) - θ) 0,
                TickReadout.startFact (2 : Fin 3) t c]
          ∧ |(c : ℝ) * (2 * Real.pi)
              - ((k : ℝ) / (250 * ((m : ℝ) ^ 2 + (n : ℝ) ^ 2))) * t|
            ≤ 2 * Real.pi :=
  released_noMeeting_open_starts (D := D) (ringHopH_isHermitian (K
      + 1) h) _ hk5 hm hn hnk hmk hmn hJ hK hθ0 hθ1
    hD1 hD2 e
    (fun u hu0 hu => clockLocalised_ringHop hK4 (by omega) h
      (ringHop_run_le hk5 hmn' hnk hK hh hθ0) u hu0 hu)

set_option synthInstance.maxSize 1024 in
/-- ★★★ **Two carriers that do not meet stop no clock, from a set of starts of positive
measure, with nothing assumed of the clock.** The statement of
`released_noMeeting_measure_pos` for the clock of UD-299. It takes `m ≤ n`. -/
theorem released_noMeeting_stayingClock_measure_pos {J K D m n k : ℕ}
    {G : ℕ} (hK4 : K + 1 = 4 * G) {h : ℝ} (hh : |h| ≤ 2) (hk5 : 5 ≤ k) (hm : 0 < m)
    (hn : 0 < n) (hnk : 800 * k ^ 3 ≤ n) (hmk : 100 * k ^ 3 ≤ m) (hmn' : m ≤ n)
    (hmn : 7 * (m ^ 2 + n ^ 2) ≤ 3 * k * n ^ 2) (hJ : 640000 * m ^ 3 ≤ J + 1)
    (hK : 640000 * n ^ 3 ≤ K + 1) {θ : ℝ} (hθ0 : 0 ≤ θ)
    (hθ1 : θ ≤ 1250 * (m : ℝ) ^ 2 * (Real.pi / 2 - 1 / (k : ℝ)))
    (hD1 : 1250 * (m : ℝ) ^ 2 * (ringAngle (J + 1) ((D : ℕ) : ZMod (J + 1)) - 3 * Real.pi / 2
        + 2 / (k : ℝ)) ≤ θ)
    (hD2 : ((m : ℝ) ^ 2 + (n : ℝ) ^ 2) * (Real.pi / 2 + 6 / (k : ℝ))
      ≤ (m : ℝ) ^ 2 * (ringAngle (J + 1) ((D : ℕ) : ZMod (J + 1)) - Real.pi / 2
        - 2 / (k : ℝ)))
    (e : (((ZMod (J + 1) × Fin 2) × ZMod (J + 1)) × (ZMod (K + 1) × Fin 2)) × (ZMod (K + 1) × Fin 2)
      ≃ Fin (N + 1)) :
    0 < ((echoVolume N).prod (volume : Measure KTorus))
      {z : TriSigma N |
        ∀ t, 0 ≤ t →
        t ≤ (1250 * ((m : ℝ) ^ 2 + (n : ℝ) ^ 2) * (Real.pi / 2 + 6 / (k : ℝ)) - θ) →
        ∃ c : ℕ, z ∈ compatibleSet (meetingEventReadout (ringHopH (K + 1) h) m k hn hK
            (eventMeetProj J) e).semantics
              [TickReadout.startFact (1 : Fin 3)
                  (1250 * ((m : ℝ) ^ 2 + (n : ℝ) ^ 2) * (Real.pi / 2 + 6 / (k : ℝ)) - θ) 0,
                TickReadout.startFact (2 : Fin 3) t c]
          ∧ |(c : ℝ) * (2 * Real.pi)
              - ((k : ℝ) / (250 * ((m : ℝ) ^ 2 + (n : ℝ) ^ 2))) * t|
            ≤ 2 * Real.pi} :=
  released_noMeeting_measure_pos (D := D) (ringHopH_isHermitian (K + 1) h) (oneSiteRay
      ((G : ℕ) : ZMod (K + 1))) hk5 hm hn hnk hmk hmn hJ hK
    hθ0 hθ1 hD1 hD2 e
    (fun u hu0 hu => clockLocalised_ringHop hK4 (by omega) h
      (ringHop_run_le hk5 hmn' hnk hK hh hθ0) u hu0 hu)

end Instance

/-! ### The hypotheses on the target can be met -/

section Example

/-- On a ring of `8G` sites the site `7G` is at the angle `7π/4`. -/
theorem ringAngle_seven_eighths {J G : ℕ} (hJ8 : J + 1 = 8 * G) :
    ringAngle (J + 1) (((7 * G : ℕ) : ℕ) : ZMod (J + 1)) = 7 * Real.pi / 4 := by
  have hG : 0 < G := by omega
  have hG0 : (0 : ℝ) < G := by exact_mod_cast hG
  have hLr : ((J + 1 : ℕ) : ℝ) = 8 * G := by exact_mod_cast hJ8
  unfold ringAngle
  rw [ZMod.val_natCast_of_lt (by omega), hLr]
  push_cast
  field_simp
  ring

/-- **The two hypotheses on the target hold for a target at the angle `7π/4`**, with equal
carriers `m = n`, `k ≥ 18` and a start `θ ≥ 1250 m² (π/4 + 2/k)`. So the statements of this
module are not empty. -/
theorem noMeeting_hypotheses_of_seven_eighths {m k : ℕ} (hk : 18 ≤ k) {θ α : ℝ}
    (hα : α = 7 * Real.pi / 4)
    (hθ : 1250 * (m : ℝ) ^ 2 * (Real.pi / 4 + 2 / (k : ℝ)) ≤ θ) :
    1250 * (m : ℝ) ^ 2 * (α - 3 * Real.pi / 2 + 2 / (k : ℝ)) ≤ θ
      ∧ ((m : ℝ) ^ 2 + (m : ℝ) ^ 2) * (Real.pi / 2 + 6 / (k : ℝ))
        ≤ (m : ℝ) ^ 2 * (α - Real.pi / 2 - 2 / (k : ℝ)) := by
  have hkr : (18 : ℝ) ≤ k := by exact_mod_cast hk
  have hk0 : (0 : ℝ) < k := by linarith
  have hπ := Real.pi_gt_d2
  have hm2 : (0 : ℝ) ≤ (m : ℝ) ^ 2 := by positivity
  have h1k : (1 : ℝ) / (k : ℝ) ≤ 1 / 18 := one_div_le_one_div_of_le (by norm_num) hkr
  have e2 : (2 : ℝ) / (k : ℝ) = 2 * (1 / (k : ℝ)) := by ring
  have e6 : (6 : ℝ) / (k : ℝ) = 6 * (1 / (k : ℝ)) := by ring
  subst hα
  refine ⟨?_, ?_⟩
  · have e : 7 * Real.pi / 4 - 3 * Real.pi / 2 + 2 / (k : ℝ) = Real.pi / 4 + 2 / (k : ℝ) := by
      ring
    rw [e]
    exact hθ
  · have e : ((m : ℝ) ^ 2 + (m : ℝ) ^ 2) * (Real.pi / 2 + 6 / (k : ℝ))
        = (m : ℝ) ^ 2 * (Real.pi + 12 / (k : ℝ)) := by ring
    rw [e]
    refine mul_le_mul_of_nonneg_left ?_ hm2
    have e12 : (12 : ℝ) / (k : ℝ) = 12 * (1 / (k : ℝ)) := by ring
    rw [e12, e2]
    linarith

end Example

end CSD.RecordLayer

end
