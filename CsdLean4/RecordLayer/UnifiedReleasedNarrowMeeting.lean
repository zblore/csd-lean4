/-
Copyright (c) 2026 Zayn Blore. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zayn Blore
-/
module

public import CsdLean4.RecordLayer.UnifiedReleasedNoMeeting

/-!
# The released return: a narrow meeting with a target that moves

**Category:** 7-SigmaLayer (the record layer). BACKLOG #437 (obligation UO-26, the mechanism
of UA-22; link L2 of the skeleton, `specs/unified-record-spacetime-plan.md` §9.4, condition
R1; route (γ9b) of the task plans; contract UD-301; on UA-18 (c′)).

In UD-298 to UD-300 the event is a meeting of the event carrier with a target that is a
marked site with no energy, and the meeting is a quarter of the ring wide either side of
it. Here **the target has an energy and the meeting is narrow**. The target hops between
neighbouring sites of the ring with an amplitude `|g| ≤ 2`, as the clock of UD-299 does, and
the event pointer is coupled to the coincidence projector "the event carrier is within the
angle `π/k` of the target". The zone is the fraction `1/k` of the ring.

**How.** The event pointer's fibre is the one on which its profile vanishes, so the event
carrier and the target each run freely (`arenaKick_eventTargetH_prodRay`). The target's
defect from its own site drifts by at most its commutator with the hop
(`targetLocalised_ringHop`, the argument of UD-299 about any site), so the target stays
within a small angle `σ` of its site but for a small weight. Then the meeting projector
reads between the event carrier's occupancy of the zone narrowed by `σ` and of the zone
widened by `σ`, up to that weight (`le_arenaObs_narrowMeetProj`,
`arenaObs_narrowMeetProj_le`). The packet's bound gives both occupancies
(`arenaObs_ringZone_finePacket_mul_le`, `one_sub_arenaObs_ringZone_finePacket_mul_le`).
The meeting ends when the event carrier leaves the zone; the event pointer keeps its record,
because its drift is one-signed and the window of UA-22 stays open up to `4/5`.

* `cos_sub_le_of_cos_ge`, `cos_sub_le_of_cos_lt`, `le_of_mul_one_sub_cos_le`;
* `ringZone`, `siteAngle_add_one`, `ringDefectAt`, ★★ `norm_ringDefectAt_comm_ringHopH_le`,
  `arenaObs_ringDefectAt`, ★★★ `targetLocalised_ringHop`, `one_sub_targetZone_le` — a target
  that hops stays near its site, whichever site;
* `narrowMeetProj`, `narrowMeetProj_isHermitian`, `eventTargetH`,
  `eventTargetH_isHermitian`, ★★ `arenaKick_eventTargetH_prodRay`,
  `sum_siteSel_eq_regionProj`, ★★ `arenaObs_narrowMeetProj_le`,
  ★★ `le_arenaObs_narrowMeetProj`;
* ★★ `arenaObs_ringZone_finePacket_mul_le`,
  ★★ `one_sub_arenaObs_ringZone_finePacket_mul_le`, `targetZone_numbers`;
* ★★★ `arenaObs_narrowMeet_run_le`, ★★★ `le_arenaObs_narrowMeet_run`,
  ★★★ `arenaObs_narrowMeet_away_le` — the meeting's reading before, during, and with the
  target out of reach;
* `targetEventReadout`; ★★ `released_narrowRegion_shift_bounds`,
  ★★ `released_narrowMeeting_shift_bounds`;
* ★★★ `released_narrowMeeting_open_starts`, ★★★ `released_narrowMeeting_measure_pos`,
  ★★★ `released_narrowMeeting_stayingClock_open_starts`,
  ★★★ `released_narrowMeeting_stayingClock_measure_pos` — **a narrow meeting with a target
  that moves stops a clock's count at another place**;
* ★★ `released_narrowAwayRegion_shift_le`, `released_narrowAway_shift_le`,
  ★★★ `released_narrowAway_open_starts`, ★★★ `released_narrowAway_measure_pos`,
  ★★★ `released_narrowAway_stayingClock_open_starts`,
  ★★★ `released_narrowAway_stayingClock_measure_pos` — the control: the same energy, the
  target out of the event carrier's reach, for every start of the arrival run;
* `ringAngle_narrowTarget`, `ringAngle_three_quarters`,
  `narrowAway_hypotheses_of_three_quarters` — both targets exist on one ring.

## Honest scope

⚠️ **The target is heavy.** Its hop has `|g| ≤ 2`, the event carrier's at least `50m`. The
bound for its staying is first order, as in UD-299. It starts on one site; no target packet
is exhibited, and a target that travels is not treated.

⚠️ **Narrow is `1/k` of the ring, not a contact.** The zone has the half-width `π/k`. The
event carrier's packet is narrower still, so the zone is many packet widths across. The
contact term of UA-19 (UD-261) is not used.

⚠️ **The target's place is tied to the event carrier's start.** The target is on the site at
the angle `π/2 + π/k`, so that the zone begins where the far half began in UD-298 and every
time of UD-298 is unchanged. Other placements would need re-timed readings.

⚠️ **The meeting ends, and nothing is read from its end.** The event pointer is a gate and
is not read (option B).

⚠️ **The control covers every start, not every pair of carriers.** The event carrier must
not lap the ring during the run: the hypotheses force `(m² + n²)(π/2 + 6/k) ≤ 3π m²/2`,
which with `m ≤ n` needs `n² < 2 m²` roughly. The restriction of UD-300 to late starts is
gone; this one remains, and comes from the packet's budget (three quarters of a turn) as
well as from the ring being closed.

⚠️ **`m ≥ 400 k³`**, where UD-298 has `m ≥ 100 k³`.

⚠️ **Everything else as UD-299**: on UA-18 (c′), not confirmed by the author; a count held
on a short window; the clock's rate does not depend on motion; flow times, the speeds and
`c = 1` supplied.

References: `specs/BACKLOG.md` #437; `specs/unified-record-spacetime-plan.md` (UA-12,
UA-15, UA-18 (c) (c′) (e), UA-19, UA-20, UA-22, UO-26, UD-298, UD-299, UD-300, UD-301; §9.4,
R1); `specs/unified-records-spacetime-task-plans.md` (§9, route (γ9b));
`RecordLayer/UnifiedCoincidence.lean` (`coincProj`, `arenaObs_coincProj_prodRay`);
`RecordLayer/UnifiedGatedReading.lean` (`arenaObs_coincProj_prodRay_le_of_disjoint`,
`arenaObs_coincProj_add_not`); `RecordLayer/UnifiedGateRegions.lean` (`ringNear`,
`cos_add_le_cos_add`); `RecordLayer/UnifiedReleasedReading.lean`
(`arenaKick_idxCarrierU_kronecker_add_prodRay`); `RecordLayer/UnifiedReleasedClockStays.lean`
(`abs_arenaObs_free_sub_le`, `norm_diagonal_comm_ringHopH_le`, `ringHopH`,
`one_sub_div_le_sum_of_moment`); `RecordLayer/UnifiedReleasedNoMeeting.lean`
(`regionWeight_fine_away`, `released_detector_quiet_shift_le`, `ringAngle`);
`RecordLayer/UnifiedReleasedMeetingEvent.lean` (`released_meetingEvent_open_starts`,
`eventMeetProj`); `specs/future-work.md`.
-/

@[expose] public section

noncomputable section

open CSD.CV CSD.LF4 CSD.SigmaLayer Projectivization Matrix.UnitaryGroup MeasureTheory
open NormedSpace Set
open scoped Manifold ContDiff Matrix Matrix.Norms.L2Operator LinearAlgebra.Projectivization
open scoped Topology Kronecker

namespace CSD.RecordLayer

/-! ### Two cosine lemmas -/

/-- If `x` in `(−2π, 2π)` is within `W` of a centre (`cos W ≤ cos x`) and `y` is in
`[−2π + W + δ, −W − δ]`, then `cos (x − y) ≤ cos δ`: a point of a zone of half-width `W` is at
least `δ` from a point that is behind the zone by `δ` and ahead of its far end by `δ`. -/
theorem cos_sub_le_of_cos_ge {x y δ W : ℝ} (hδ0 : 0 ≤ δ) (hW0 : 0 ≤ W)
    (hx : Real.cos W ≤ Real.cos x) (hx1 : -(2 * Real.pi) < x) (hx2 : x < 2 * Real.pi)
    (hy1 : -(2 * Real.pi) + W + δ ≤ y) (hy2 : y ≤ -W - δ) :
    Real.cos (x - y) ≤ Real.cos δ := by
  have hπ := Real.pi_pos
  rcases le_or_gt x (-(2 * Real.pi) + W) with ha | ha
  · refine cos_le_cos_of_abs hδ0 ?_ ?_
    · rw [abs_of_nonpos (by linarith)]
      linarith
    · rw [abs_of_nonpos (by linarith)]
      linarith
  rcases lt_or_ge x (-W) with hb | hb
  · exfalso
    have h1 := cos_lt_cos_of_between hW0 (x := -x) (by linarith) (by linarith)
    rw [Real.cos_neg] at h1
    linarith
  rcases le_or_gt x W with hc | hc
  · refine cos_le_cos_of_abs hδ0 ?_ ?_
    · rw [abs_of_nonneg (by linarith)]
      linarith
    · rw [abs_of_nonneg (by linarith)]
      linarith
  rcases lt_or_ge x (2 * Real.pi - W) with hd | hd
  · exfalso
    have h1 := cos_lt_cos_of_between hW0 hc hd
    linarith
  · rw [← Real.cos_sub_two_pi]
    refine cos_le_cos_of_abs hδ0 ?_ ?_
    · rw [abs_of_nonneg (by linarith)]
      linarith
    · rw [abs_of_nonneg (by linarith)]
      linarith

/-- If `x` is farther than `W` from a centre (`cos x < cos W`) and `y` is within `W − δ` of
it, then `cos (x − y) ≤ cos δ`. -/
theorem cos_sub_le_of_cos_lt {x y δ W : ℝ} (hδ0 : 0 ≤ δ) (hδW : δ ≤ W) (hWπ : W ≤ Real.pi)
    (hx : Real.cos x < Real.cos W) (hy : |y| ≤ W - δ) :
    Real.cos (x - y) ≤ Real.cos δ := by
  by_contra hcon
  rw [not_le] at hcon
  have hy' : Real.cos (W - δ) ≤ Real.cos y := cos_le_cos_of_abs_le hy (by linarith)
  have h := cos_add_le_cos_add hδ0 (by linarith) (by linarith) hcon.le hy'
  rw [add_sub_cancel, sub_add_cancel] at h
  linarith

/-- A weight `x ≥ 0` with `x (1 − cos δ) ≤ c`, for `0 < δ ≤ 1`, is at most `5c/(2δ²)`. -/
theorem le_of_mul_one_sub_cos_le {x δ c : ℝ} (hx : 0 ≤ x) (hδ0 : 0 < δ) (hδ1 : δ ≤ 1)
    (h : x * (1 - Real.cos δ) ≤ c) : x ≤ 5 * c / (2 * δ ^ 2) := by
  have hγ := two_fifths_sq_le_one_sub_cos hδ0.le hδ1
  have a1 := mul_le_mul_of_nonneg_left hγ hx
  rw [le_div_iff₀ (by positivity)]
  nlinarith

/-! ### A target that hops stays near its site -/

section Target

variable {L : ℕ} [NeZero L]

/-- **The zone of half-width `w` about a site**: the sites within the angle `w` of `D`. -/
def ringZone (L : ℕ) [NeZero L] (w : ℝ) (D : ZMod L) : Finset (ZMod L) :=
  Finset.univ.filter fun s => ringNear L w s D

/-- A site's angle, one step on: it grows by `2π/L`, up to whole turns. -/
theorem siteAngle_add_one (s : ZMod L) :
    ∃ j : ℕ, 2 * Real.pi * ((s + 1).val : ℝ) / L
      = 2 * Real.pi * (s.val : ℝ) / L + 2 * Real.pi / L - (j : ℝ) * (2 * Real.pi) := by
  have hL0 : (L : ℝ) ≠ 0 := by exact_mod_cast NeZero.ne L
  have hv : (s + 1).val = (s.val + 1) % L := by
    rw [ZMod.val_add, ZMod.val_one_eq_one_mod, Nat.add_mod_mod]
  have hd := Nat.mod_add_div (s.val + 1) L
  have hr : (((s + 1).val : ℕ) : ℝ)
      = (s.val : ℝ) + 1 - L * (((s.val + 1) / L : ℕ) : ℝ) := by
    rw [hv]
    have h2 := congrArg (Nat.cast : ℕ → ℝ) hd
    push_cast at h2 ⊢
    linarith
  refine ⟨(s.val + 1) / L, ?_⟩
  rw [hr]
  field_simp

/-- **The defect of a ring from the angle `α`**: the diagonal observable `1 − cos` of the
distance of the site's angle from `α`. -/
def ringDefectAt (L : ℕ) (α : ℝ) : Matrix (ZMod L) (ZMod L) ℂ :=
  Matrix.diagonal fun s => ((1 - Real.cos (2 * Real.pi * (s.val : ℝ) / L - α) : ℝ) : ℂ)

/-- ★★ **The commutator of the defect from any angle with the hopping energy** has norm at
most `4π |h| / L`. -/
theorem norm_ringDefectAt_comm_ringHopH_le (α h : ℝ) :
    ‖ringDefectAt L α * ringHopH L h - ringHopH L h * ringDefectAt L α‖
      ≤ 4 * Real.pi * |h| / L := by
  have hLpos : (0 : ℝ) < L := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne L)
  have hπ := Real.pi_pos
  have hg0 : (0 : ℝ) ≤ 2 * Real.pi / L := by positivity
  have h1 := norm_diagonal_comm_ringHopH_le (L := L)
    (fun s => 1 - Real.cos (2 * Real.pi * (s.val : ℝ) / L - α)) hg0 (fun s => by
      obtain ⟨j, hj⟩ := siteAngle_add_one s
      rw [hj]
      have e0 : 2 * Real.pi * (s.val : ℝ) / L + 2 * Real.pi / L - (j : ℝ) * (2 * Real.pi) - α
          = (2 * Real.pi * (s.val : ℝ) / L + 2 * Real.pi / L - α)
            - (j : ℝ) * (2 * Real.pi) := by ring
      rw [e0, Real.cos_sub_nat_mul_two_pi]
      have h2 := Real.abs_sin_sub_sin_le
        (2 * Real.pi * (s.val : ℝ) / L + 2 * Real.pi / L - α + Real.pi / 2)
        (2 * Real.pi * (s.val : ℝ) / L - α + Real.pi / 2)
      rw [Real.sin_add_pi_div_two, Real.sin_add_pi_div_two] at h2
      have e1 : 2 * Real.pi * (s.val : ℝ) / L + 2 * Real.pi / L - α + Real.pi / 2
          - (2 * Real.pi * (s.val : ℝ) / L - α + Real.pi / 2) = 2 * Real.pi / L := by ring
      rw [e1, abs_of_nonneg hg0] at h2
      have e : 1 - Real.cos (2 * Real.pi * (s.val : ℝ) / L - α)
          - (1 - Real.cos (2 * Real.pi * (s.val : ℝ) / L + 2 * Real.pi / L - α))
          = Real.cos (2 * Real.pi * (s.val : ℝ) / L + 2 * Real.pi / L - α)
            - Real.cos (2 * Real.pi * (s.val : ℝ) / L - α) := by ring
      rw [e]
      exact h2) h
  have e2 : 2 * |h| * (2 * Real.pi / L) = 4 * Real.pi * |h| / L := by ring
  rw [e2] at h1
  exact h1

/-- The defect read on a ray: the weights times `1 − cos` of the distance from `α`. -/
theorem arenaObs_ringDefectAt (α : ℝ) (q : GenArena (ZMod L)) :
    arenaObs (ringDefectAt L α) q
      = ∑ s, (1 - Real.cos (2 * Real.pi * (s.val : ℝ) / L - α))
        * arenaObs (siteSel (id : ZMod L → ZMod L) s) q := by
  rw [ringDefectAt, arenaObs_diagonal_ofReal]
  refine Finset.sum_congr rfl fun s _ => ?_
  rw [arenaObs_siteSel]
  simp

/-- ★★★ **A target that hops to its neighbours stays near its site.** On a ring of `L`
sites, from any site `D`, under the hopping energy of amplitude `h`: up to the flow time
`τ` the weight on the sites within the angle `σ ≤ 1` of `D` is at least
`1 − 10π |h| τ/(σ² L)`. -/
theorem targetLocalised_ringHop (D : ZMod L) (h : ℝ) {σ τ : ℝ} (hσ0 : 0 < σ) (hσ1 : σ ≤ 1)
    (u : ℝ) (hu0 : 0 ≤ u) (hu : u ≤ τ) :
    1 - 10 * Real.pi * (|h| * τ) / (σ ^ 2 * L)
      ≤ ∑ s ∈ ringZone L σ D, arenaObs (siteSel (id : ZMod L → ZMod L) s)
          (arenaKick (idxFreeU (ringHopH_isHermitian L h) u) (oneSiteRay D)) := by
  have hLpos : (0 : ℝ) < L := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne L)
  have hπ := Real.pi_pos
  have hγ := two_fifths_sq_le_one_sub_cos hσ0.le hσ1
  have hγ0 : (0 : ℝ) < 2 / 5 * σ ^ 2 := by positivity
  have hc0 : (0 : ℝ) ≤ 4 * Real.pi * |h| / L := by positivity
  have h0 : arenaObs (ringDefectAt L (ringAngle L D)) (oneSiteRay D) = 0 := by
    rw [ringDefectAt, arenaObs_diagonal_oneSiteRay, ringAngle, sub_self, Real.cos_zero,
      sub_self]
  have hd := abs_arenaObs_free_sub_le (ringHopH_isHermitian L h)
    (ringDefectAt L (ringAngle L D)) hu0 (oneSiteRay D)
  have hd2 := (abs_le.1 hd).2
  have hn := norm_ringDefectAt_comm_ringHopH_le (L := L) (ringAngle L D) h
  have hM : arenaObs (ringDefectAt L (ringAngle L D))
      (arenaKick (idxFreeU (ringHopH_isHermitian L h) u) (oneSiteRay D))
      ≤ 4 * Real.pi * |h| / L * τ := by
    have a1 := mul_le_mul_of_nonneg_right hn hu0
    have a2 := mul_le_mul_of_nonneg_left hu hc0
    linarith
  rw [arenaObs_ringDefectAt] at hM
  have key := one_sub_div_le_sum_of_moment (C := ringZone L σ D)
    (fun s => arenaObs_siteSel_nonneg _ s
      (arenaKick (idxFreeU (ringHopH_isHermitian L h) u) (oneSiteRay D)))
    (sum_arenaObs_siteSel _ _)
    (fun s => sub_nonneg.2 (Real.cos_le_one _)) hγ0
    (fun s hs => by
      refine hγ.trans ?_
      have hs' : ¬ ringNear L σ s D := fun hc =>
        hs (Finset.mem_filter.2 ⟨Finset.mem_univ _, hc⟩)
      unfold ringNear at hs'
      rw [not_le] at hs'
      have e2 : ringAngle L D = 2 * Real.pi * (D.val : ℝ) / L := rfl
      rw [e2]
      linarith) hM
  have e : 4 * Real.pi * |h| / L * τ / (2 / 5 * σ ^ 2)
      = 10 * Real.pi * (|h| * τ) / (σ ^ 2 * L) := by
    field_simp
    ring
  rw [e] at key
  exact key

/-- The weight a hopping target has left its zone with, against a bound for the flow time:
for `|g| ≤ 2`, `s ≤ B` and `20π B ≤ η σ² L` it is at most `η`. -/
theorem one_sub_targetZone_le (D : ZMod L) {g σ η s B : ℝ} (hg : |g| ≤ 2) (hσ0 : 0 < σ)
    (hσ1 : σ ≤ 1) (hs0 : 0 ≤ s) (hsB : s ≤ B) (hη : 20 * Real.pi * B ≤ η * (σ ^ 2 * L)) :
    1 - ∑ s' ∈ ringZone L σ D, arenaObs (siteSel (id : ZMod L → ZMod L) s')
        (arenaKick (idxFreeU (ringHopH_isHermitian L g) s) (oneSiteRay D)) ≤ η := by
  have hLpos : (0 : ℝ) < L := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne L)
  have hπ := Real.pi_pos
  have h := targetLocalised_ringHop D g hσ0 hσ1 s hs0 le_rfl
  have hden : (0 : ℝ) < σ ^ 2 * L := by positivity
  have h2 : |g| * s ≤ 2 * B := mul_le_mul hg hsB hs0 (by norm_num)
  have h3 := mul_le_mul_of_nonneg_left h2 (by positivity : (0 : ℝ) ≤ 10 * Real.pi)
  have h4 : 10 * Real.pi * (|g| * s) / (σ ^ 2 * L) ≤ η := by
    rw [div_le_iff₀ hden]
    linarith
  linarith

end Target

/-! ### A narrow meeting with a target that has dynamics -/

section Meeting

variable {J : ℕ}

/-- **The meeting projector of half-width `w`**: the coincidence projector that is `1`
exactly where the event carrier's site is within the angle `w` of the target's site. With
`w = π/2` it is `eventMeetProj`. -/
def narrowMeetProj (J : ℕ) (w : ℝ) :
    Matrix ((ZMod (J + 1) × Fin 2) × ZMod (J + 1)) ((ZMod (J + 1) × Fin 2) × ZMod (J + 1)) ℂ :=
  coincProj (Prod.fst : ZMod (J + 1) × Fin 2 → ZMod (J + 1)) (id : ZMod (J + 1) → ZMod (J + 1))
    (ringNear (J + 1) w)

theorem narrowMeetProj_isHermitian (J : ℕ) (w : ℝ) : (narrowMeetProj J w).IsHermitian :=
  coincProj_isHermitian _ _ _

/-- **The energy of the event carrier and a target that hops**: the event carrier's Dirac
energy plus the target's hop between neighbouring sites, with the amplitude `g`. -/
def eventTargetH (J m : ℕ) (g : ℝ) :
    Matrix ((ZMod (J + 1) × Fin 2) × ZMod (J + 1)) ((ZMod (J + 1) × Fin 2) × ZMod (J + 1)) ℂ :=
  diracHam (L := J + 1) (fineHop m (J + 1)) 3 ⊗ₖ (1 : Matrix (ZMod (J + 1)) (ZMod (J + 1)) ℂ)
    + (1 : Matrix (ZMod (J + 1) × Fin 2) (ZMod (J + 1) × Fin 2) ℂ) ⊗ₖ ringHopH (J + 1) g

theorem eventTargetH_isHermitian (J m : ℕ) (g : ℝ) : (eventTargetH J m g).IsHermitian :=
  kronecker_add_isHermitian (diracHam_isHermitian (L := J + 1) (fineHop m (J + 1)) 3)
    (ringHopH_isHermitian (J + 1) g)

/-- ★★ **On a product ray the event carrier and the target each run freely.** -/
theorem arenaKick_eventTargetH_prodRay (m : ℕ) (g s : ℝ)
    (pa : GenArena (ZMod (J + 1) × Fin 2)) (qt : GenArena (ZMod (J + 1))) :
    arenaKick (idxFreeU (eventTargetH_isHermitian J m g) s) (prodRay pa qt)
      = prodRay
        (arenaKick (idxFreeU (diracHam_isHermitian (L := J + 1) (fineHop m (J + 1)) 3) s) pa)
        (arenaKick (idxFreeU (ringHopH_isHermitian (J + 1) g) s) qt) := by
  have hP : (0 : Matrix (ZMod (J + 1) × Fin 2) (ZMod (J + 1) × Fin 2) ℂ).IsHermitian :=
    Matrix.isHermitian_zero
  have e3 := arenaKick_idxCarrierU_kronecker_add_prodRay
    (diracHam_isHermitian (L := J + 1) (fineHop m (J + 1)) 3) hP
    (ringHopH_isHermitian (J + 1) g) (scaledTrainF_periodic 1)
    (0 : AddCircle (1 : ℝ)) s pa qt
  rw [idxCarrierU_of_lift_eq_zero _ _ _ (scaledTrainF_lift_zero 1),
    idxCarrierU_of_lift_eq_zero _ _ _ (scaledTrainF_lift_zero 1)] at e3
  exact e3

/-- The event carrier's weight on a set of sites is its occupancy of that set. -/
theorem sum_siteSel_eq_regionProj (A : Finset (ZMod (J + 1)))
    (pa : GenArena (ZMod (J + 1) × Fin 2)) :
    ∑ s ∈ A, arenaObs (siteSel (Prod.fst : ZMod (J + 1) × Fin 2 → ZMod (J + 1)) s) pa
      = arenaObs (regionProj A) pa := by
  rw [arenaObs_regionProj]
  exact Finset.sum_congr rfl fun k _ => rfl

/-- ★★ **The narrow meeting reads at most the event carrier's occupancy of a wider zone,
plus what the target has left its own zone with.** For `w + σ ≤ π`. -/
theorem arenaObs_narrowMeetProj_le {w σ : ℝ} (hw0 : 0 ≤ w) (hσ0 : 0 ≤ σ)
    (hwσ : w + σ ≤ Real.pi) (D : ZMod (J + 1)) (pa : GenArena (ZMod (J + 1) × Fin 2))
    (qt : GenArena (ZMod (J + 1))) :
    arenaObs (narrowMeetProj J w) (prodRay pa qt)
      ≤ arenaObs (regionProj (ringZone (J + 1) (w + σ) D)) pa
        + (1 - ∑ s ∈ ringZone (J + 1) σ D,
            arenaObs (siteSel (id : ZMod (J + 1) → ZMod (J + 1)) s) qt) := by
  have hdisj : ∀ s ∈ (ringZone (J + 1) (w + σ) D)ᶜ, ∀ s' ∈ ringZone (J + 1) σ D,
      ¬ ringNear (J + 1) w s s' := fun s hs s' hs' hr => by
    have hs1 : ¬ ringNear (J + 1) (w + σ) s D := fun hc =>
      (Finset.mem_compl.1 hs) (Finset.mem_filter.2 ⟨Finset.mem_univ _, hc⟩)
    have hs2 : ringNear (J + 1) σ s' D := (Finset.mem_filter.1 hs').2
    apply hs1
    unfold ringNear at hr hs2 ⊢
    have h2 := cos_add_le_cos_add hw0 hσ0 hwσ hr hs2
    convert h2 using 2
    ring
  have h := arenaObs_coincProj_prodRay_le_of_disjoint
    (Prod.fst : ZMod (J + 1) × Fin 2 → ZMod (J + 1)) (id : ZMod (J + 1) → ZMod (J + 1))
    (ringNear (J + 1) w) _ _ hdisj pa qt
  rw [sum_siteSel_eq_regionProj, arenaObs_regionProj_compl, sub_sub_cancel] at h
  exact h

/-- ★★ **The narrow meeting reads at least the event carrier's occupancy of a narrower
zone, less what the target has left its own zone with.** For `σ ≤ w ≤ π`. -/
theorem le_arenaObs_narrowMeetProj {w σ : ℝ} (hσ0 : 0 ≤ σ) (hσw : σ ≤ w)
    (hwπ : w ≤ Real.pi) (D : ZMod (J + 1)) (pa : GenArena (ZMod (J + 1) × Fin 2))
    (qt : GenArena (ZMod (J + 1))) :
    arenaObs (regionProj (ringZone (J + 1) (w - σ) D)) pa
        - (1 - ∑ s ∈ ringZone (J + 1) σ D,
            arenaObs (siteSel (id : ZMod (J + 1) → ZMod (J + 1)) s) qt)
      ≤ arenaObs (narrowMeetProj J w) (prodRay pa qt) := by
  have hadd := arenaObs_coincProj_add_not
    (Prod.fst : ZMod (J + 1) × Fin 2 → ZMod (J + 1)) (id : ZMod (J + 1) → ZMod (J + 1))
    (ringNear (J + 1) w) (prodRay pa qt)
  have hdisj : ∀ s ∈ ringZone (J + 1) (w - σ) D, ∀ s' ∈ ringZone (J + 1) σ D,
      ¬ ¬ ringNear (J + 1) w s s' := fun s hs s' hs' => by
    rw [not_not]
    have hs1 : ringNear (J + 1) (w - σ) s D := (Finset.mem_filter.1 hs).2
    have hs2 : ringNear (J + 1) σ s' D := (Finset.mem_filter.1 hs').2
    unfold ringNear at hs1 hs2 ⊢
    rw [← Real.cos_neg (2 * Real.pi * (s'.val : ℝ) / (J + 1 : ℕ)
      - 2 * Real.pi * (D.val : ℝ) / (J + 1 : ℕ)), neg_sub] at hs2
    have h2 := cos_add_le_cos_add (sub_nonneg.2 hσw) hσ0 (by linarith) hs1 hs2
    convert h2 using 2 <;> ring
  have h := arenaObs_coincProj_prodRay_le_of_disjoint
    (Prod.fst : ZMod (J + 1) × Fin 2 → ZMod (J + 1)) (id : ZMod (J + 1) → ZMod (J + 1))
    (fun x y => ¬ ringNear (J + 1) w x y) _ _ hdisj pa qt
  rw [sum_siteSel_eq_regionProj] at h
  unfold narrowMeetProj
  linarith

variable {m : ℕ}

/-- ★★ **The fine packet's occupancy of a zone it is away from.** For a zone of half-width
`W` about `D`, of angle `α`, and the packet's predicted position `p = (θ + τ)/(1250 m²)` with
`α − 2π + W + δ ≤ p ≤ α − W − δ` and `θ + τ` in `[0, 1875π m²]`: the free occupancy of the
zone times `1 − cos δ` is at most `1/(6m)`. -/
theorem arenaObs_ringZone_finePacket_mul_le (hm : 0 < m) (hJ : 640000 * m ^ 3 ≤ J + 1)
    (D : ZMod (J + 1)) {W δ θ τ : ℝ} (hδ0 : 0 ≤ δ) (hW0 : 0 ≤ W) (h0 : 0 ≤ θ + τ)
    (hbud : θ + τ ≤ 1875 * Real.pi * (m : ℝ) ^ 2)
    (h1 : ringAngle (J + 1) D - 2 * Real.pi + W + δ ≤ 1 / (1250 * (m : ℝ) ^ 2) * (θ + τ))
    (h2 : 1 / (1250 * (m : ℝ) ^ 2) * (θ + τ) ≤ ringAngle (J + 1) D - W - δ) :
    arenaObs (regionProj (ringZone (J + 1) W D))
        (arenaKick (idxFreeU (diracHam_isHermitian (L := J + 1) (fineHop m (J + 1)) 3) τ)
          (chainRay (finePacket (L := J + 1) m θ) (finePacket_ne_zero_at hm hJ θ)))
        * (1 - Real.cos δ)
      ≤ 1 / (6 * (m : ℝ)) := by
  rw [arenaObs_regionProj_free_finePacket_at hm hJ]
  exact regionWeight_fine_away (L := J + 1) hm hJ (B := ringZone (J + 1) W D) (δ := δ) h0 hbud
    (fun s hs => by
      have hs' : ringNear (J + 1) W s D := (Finset.mem_filter.1 hs).2
      obtain ⟨q0, q1⟩ := siteAngle_mem s
      obtain ⟨g0, g1⟩ := siteAngle_mem D
      have hα0 : 0 ≤ ringAngle (J + 1) D := g0
      have hα1 : ringAngle (J + 1) D < 2 * Real.pi := g1
      have hc : Real.cos W
          ≤ Real.cos (2 * Real.pi * (s.val : ℝ) / (J + 1 : ℕ) - ringAngle (J + 1) D) := by
        have := hs'
        unfold ringNear at this
        exact this
      have e : 2 * Real.pi * (s.val : ℝ) / (J + 1 : ℕ) - 1 / (1250 * (m : ℝ) ^ 2) * (θ + τ)
          = (2 * Real.pi * (s.val : ℝ) / (J + 1 : ℕ) - ringAngle (J + 1) D)
            - (1 / (1250 * (m : ℝ) ^ 2) * (θ + τ) - ringAngle (J + 1) D) := by ring
      rw [e]
      exact cos_sub_le_of_cos_ge hδ0 hW0 hc (by linarith) (by linarith) (by linarith)
        (by linarith))

/-- ★★ **The fine packet's occupancy of a zone it is inside.** For a zone of half-width `W`
about `D`, of angle `α`, and the packet's predicted position `p` with `|p − α| ≤ W − δ`: what
the free occupancy of the zone lacks from `1`, times `1 − cos δ`, is at most `1/(6m)`. -/
theorem one_sub_arenaObs_ringZone_finePacket_mul_le (hm : 0 < m)
    (hJ : 640000 * m ^ 3 ≤ J + 1) (D : ZMod (J + 1)) {W δ θ τ : ℝ} (hδ0 : 0 ≤ δ)
    (hδW : δ ≤ W) (hWπ : W ≤ Real.pi) (h0 : 0 ≤ θ + τ)
    (hbud : θ + τ ≤ 1875 * Real.pi * (m : ℝ) ^ 2)
    (h1 : |1 / (1250 * (m : ℝ) ^ 2) * (θ + τ) - ringAngle (J + 1) D| ≤ W - δ) :
    (1 - arenaObs (regionProj (ringZone (J + 1) W D))
        (arenaKick (idxFreeU (diracHam_isHermitian (L := J + 1) (fineHop m (J + 1)) 3) τ)
          (chainRay (finePacket (L := J + 1) m θ) (finePacket_ne_zero_at hm hJ θ))))
        * (1 - Real.cos δ)
      ≤ 1 / (6 * (m : ℝ)) := by
  rw [← arenaObs_regionProj_compl, arenaObs_regionProj_free_finePacket_at hm hJ]
  exact regionWeight_fine_away (L := J + 1) hm hJ (B := (ringZone (J + 1) W D)ᶜ) (δ := δ) h0
    hbud (fun s hs => by
      have hs' : ¬ ringNear (J + 1) W s D := fun hc =>
        Finset.mem_compl.1 hs (Finset.mem_filter.2 ⟨Finset.mem_univ _, hc⟩)
      have hc : Real.cos (2 * Real.pi * (s.val : ℝ) / (J + 1 : ℕ) - ringAngle (J + 1) D)
          < Real.cos W := by
        have := hs'
        unfold ringNear at this
        exact not_le.1 this
      have e : 2 * Real.pi * (s.val : ℝ) / (J + 1 : ℕ) - 1 / (1250 * (m : ℝ) ^ 2) * (θ + τ)
          = (2 * Real.pi * (s.val : ℝ) / (J + 1 : ℕ) - ringAngle (J + 1) D)
            - (1 / (1250 * (m : ℝ) ^ 2) * (θ + τ) - ringAngle (J + 1) D) := by ring
      rw [e]
      exact cos_sub_le_of_cos_lt hδ0 hδW hWπ hc h1)

end Meeting

/-! ### The narrow meeting's reading along the run -/

section Run

variable {J m k : ℕ}

/-- The ring against the run, for the target: with `m ≥ 400 k³` and a ring of at least
`640000 m³` sites, the two bounds `one_sub_targetZone_le` asks for, for the zone of
half-width `1/(2k)` up to the flow time `3250 m²` and for the zone of half-width `1/k` up to
`5907 m²`. -/
theorem targetZone_numbers (hm : 0 < m) (hJ : 640000 * m ^ 3 ≤ J + 1) (hk : 0 < k)
    (hmk : 400 * k ^ 3 ≤ m) :
    20 * Real.pi * (3250 * (m : ℝ) ^ 2)
        ≤ 1 / (200 * (k : ℝ)) * ((1 / (2 * (k : ℝ))) ^ 2 * ((J + 1 : ℕ) : ℝ))
      ∧ 20 * Real.pi * (5907 * (m : ℝ) ^ 2)
        ≤ 1 / (500 * (k : ℝ)) * ((1 / (k : ℝ)) ^ 2 * ((J + 1 : ℕ) : ℝ)) := by
  have hk0 : (0 : ℝ) < k := by exact_mod_cast hk
  have hmr : (0 : ℝ) < m := by exact_mod_cast hm
  have hmkr : 400 * (k : ℝ) ^ 3 ≤ m := by exact_mod_cast hmk
  have hLr : 640000 * (m : ℝ) ^ 3 ≤ ((J + 1 : ℕ) : ℝ) := by exact_mod_cast hJ
  have hπ := Real.pi_pos
  have hπ2 : Real.pi < 63 / 20 := by
    have := Real.pi_lt_d2
    norm_num at this ⊢
    linarith
  have c1 : (k : ℝ) ^ 3 * (m : ℝ) ^ 2 ≤ (m : ℝ) / 400 * (m : ℝ) ^ 2 :=
    mul_le_mul_of_nonneg_right (by linarith) (by positivity)
  have c2 : Real.pi * ((k : ℝ) ^ 3 * (m : ℝ) ^ 2) ≤ 63 / 20 * ((k : ℝ) ^ 3 * (m : ℝ) ^ 2) :=
    mul_le_mul_of_nonneg_right hπ2.le (by positivity)
  have e1 : 1 / (200 * (k : ℝ)) * ((1 / (2 * (k : ℝ))) ^ 2 * ((J + 1 : ℕ) : ℝ))
      = ((J + 1 : ℕ) : ℝ) / (800 * (k : ℝ) ^ 3) := by
    field_simp
    ring
  have e2 : 1 / (500 * (k : ℝ)) * ((1 / (k : ℝ)) ^ 2 * ((J + 1 : ℕ) : ℝ))
      = ((J + 1 : ℕ) : ℝ) / (500 * (k : ℝ) ^ 3) := by
    field_simp
  refine ⟨?_, ?_⟩
  · rw [e1, le_div_iff₀ (by positivity)]
    nlinarith
  · rw [e2, le_div_iff₀ (by positivity)]
    nlinarith

/-- ★★★ **Before the event carrier reaches the target, the narrow meeting reads little.**
The target hops with an amplitude `|g| ≤ 2` from a site at the angle `π/2 + π/k`; the
meeting has the half-width `π/k`. For `k ≥ 2`, `m ≥ 400 k³` and the packet's own times
`0 ≤ θ + s ≤ 1250 m² (π/2 − 1/k)`: along the free run of both, the meeting projector reads
at most `1/(100k)`. -/
theorem arenaObs_narrowMeet_run_le (hk : 2 ≤ k) (hm : 0 < m) (hJ : 640000 * m ^ 3 ≤ J + 1)
    (hmk : 400 * k ^ 3 ≤ m) {D : ZMod (J + 1)}
    (hD : ringAngle (J + 1) D = Real.pi / 2 + Real.pi / (k : ℝ)) {g : ℝ} (hg : |g| ≤ 2)
    {θ s : ℝ} (hθ0 : 0 ≤ θ) (hs0 : 0 ≤ s)
    (hs1 : θ + s ≤ 1250 * (m : ℝ) ^ 2 * (Real.pi / 2 - 1 / (k : ℝ))) :
    arenaObs (narrowMeetProj J (Real.pi / (k : ℝ)))
        (arenaKick (idxFreeU (eventTargetH_isHermitian J m g) s)
          (prodRay (chainRay (finePacket (L := J + 1) m θ) (finePacket_ne_zero_at hm hJ θ))
            (oneSiteRay D)))
      ≤ 1 / (100 * (k : ℝ)) := by
  have hkr : (2 : ℝ) ≤ k := by exact_mod_cast hk
  have hk0 : (0 : ℝ) < k := by linarith
  have hmr : (0 : ℝ) < m := by exact_mod_cast hm
  have hm2 : (0 : ℝ) < (m : ℝ) ^ 2 := pow_pos hmr 2
  have hmkr : 400 * (k : ℝ) ^ 3 ≤ m := by exact_mod_cast hmk
  have hπ := Real.pi_pos
  have hπ3 := Real.pi_gt_three
  have hπ2 : Real.pi < 63 / 20 := by
    have := Real.pi_lt_d2
    norm_num at this ⊢
    linarith
  have hx0 : (0 : ℝ) < 1 / (k : ℝ) := by positivity
  have hx1 : (1 : ℝ) / (k : ℝ) ≤ 1 / 2 := one_div_le_one_div_of_le (by norm_num) hkr
  have eσ : (1 : ℝ) / (2 * (k : ℝ)) = 1 / 2 * (1 / (k : ℝ)) := by field_simp
  have eπ : Real.pi / (k : ℝ) = Real.pi * (1 / (k : ℝ)) := by ring
  have hpx2 : Real.pi * (1 / (k : ℝ)) ≤ Real.pi * (1 / 2) :=
    mul_le_mul_of_nonneg_left hx1 hπ.le
  have hpx0 : 0 ≤ Real.pi * (1 / (k : ℝ)) := by positivity
  have hσ0 : (0 : ℝ) < 1 / (2 * (k : ℝ)) := by positivity
  have hσ1 : (1 : ℝ) / (2 * (k : ℝ)) ≤ 1 := by
    rw [eσ]
    linarith
  have h0 : 0 ≤ θ + s := add_nonneg hθ0 hs0
  have hpos : 1 / (1250 * (m : ℝ) ^ 2) * (θ + s) ≤ Real.pi / 2 - 1 / (k : ℝ) := by
    rw [one_div, inv_mul_le_iff₀ (by positivity)]
    exact hs1
  have hpos0 : 0 ≤ 1 / (1250 * (m : ℝ) ^ 2) * (θ + s) := mul_nonneg (by positivity) h0
  have hbud : θ + s ≤ 1875 * Real.pi * (m : ℝ) ^ 2 := by
    have a1 : 1250 * (m : ℝ) ^ 2 * (Real.pi / 2 - 1 / (k : ℝ))
        ≤ 1250 * (m : ℝ) ^ 2 * (3 * Real.pi / 2) :=
      mul_le_mul_of_nonneg_left (by linarith) (by positivity)
    linarith
  have hsB : s ≤ 3250 * (m : ℝ) ^ 2 := by
    have a1 : 1250 * (m : ℝ) ^ 2 * (Real.pi / 2 - 1 / (k : ℝ))
        ≤ 1250 * (m : ℝ) ^ 2 * (13 / 5) :=
      mul_le_mul_of_nonneg_left (by linarith) (by positivity)
    linarith
  rw [arenaKick_eventTargetH_prodRay]
  have hup := arenaObs_narrowMeetProj_le (J := J) (w := Real.pi / (k : ℝ))
    (σ := 1 / (2 * (k : ℝ))) (by positivity) hσ0.le (by rw [eπ, eσ]; linarith) D
    (arenaKick (idxFreeU (diracHam_isHermitian (L := J + 1) (fineHop m (J + 1)) 3) s)
      (chainRay (finePacket (L := J + 1) m θ) (finePacket_ne_zero_at hm hJ θ)))
    (arenaKick (idxFreeU (ringHopH_isHermitian (J + 1) g) s) (oneSiteRay D))
  have hpk := arenaObs_ringZone_finePacket_mul_le hm hJ D
    (W := Real.pi / (k : ℝ) + 1 / (2 * (k : ℝ))) (δ := 1 / (2 * (k : ℝ))) (θ := θ) (τ := s)
    hσ0.le (by positivity) h0 hbud (by rw [hD, eπ, eσ]; linarith) (by rw [hD, eσ]; linarith)
  have hocc := le_of_mul_one_sub_cos_le (arenaObs_regionProj_nonneg _ _) hσ0 hσ1 hpk
  have hnum : 5 * (1 / (6 * (m : ℝ))) / (2 * (1 / (2 * (k : ℝ))) ^ 2)
      ≤ 1 / (240 * (k : ℝ)) := by
    have e : 5 * (1 / (6 * (m : ℝ))) / (2 * (1 / (2 * (k : ℝ))) ^ 2)
        = 5 * (k : ℝ) ^ 2 / (3 * (m : ℝ)) := by
      field_simp
      ring
    rw [e, div_le_div_iff₀ (by positivity) (by positivity)]
    nlinarith
  have htg := one_sub_targetZone_le (L := J + 1) D hg hσ0 hσ1 hs0 hsB
    (targetZone_numbers hm hJ (by omega) hmk).1
  have e240 : (1 : ℝ) / (240 * (k : ℝ)) = 1 / 240 * (1 / (k : ℝ)) := by field_simp
  have e200 : (1 : ℝ) / (200 * (k : ℝ)) = 1 / 200 * (1 / (k : ℝ)) := by field_simp
  have e100 : (1 : ℝ) / (100 * (k : ℝ)) = 1 / 100 * (1 / (k : ℝ)) := by field_simp
  rw [e100]
  rw [e240] at hnum
  rw [e200] at htg
  linarith

/-- ★★★ **While the event carrier is at the target, the narrow meeting reads nearly `1`.**
The target and the meeting of `arenaObs_narrowMeet_run_le`. For `k ≥ 2`, `m ≥ 400 k³` and
the packet's own times `1250 m² (π/2 + 1/k) ≤ θ + s ≤ 1250 m² (π/2 + 2/k)`: along the free
run of both, the meeting projector reads at least `1 − 1/(100k)`. -/
theorem le_arenaObs_narrowMeet_run (hk : 2 ≤ k) (hm : 0 < m) (hJ : 640000 * m ^ 3 ≤ J + 1)
    (hmk : 400 * k ^ 3 ≤ m) {D : ZMod (J + 1)}
    (hD : ringAngle (J + 1) D = Real.pi / 2 + Real.pi / (k : ℝ)) {g : ℝ} (hg : |g| ≤ 2)
    {θ s : ℝ} (hθ0 : 0 ≤ θ) (hs0 : 0 ≤ s)
    (h1 : 1250 * (m : ℝ) ^ 2 * (Real.pi / 2 + 1 / (k : ℝ)) ≤ θ + s)
    (h2 : θ + s ≤ 1250 * (m : ℝ) ^ 2 * (Real.pi / 2 + 2 / (k : ℝ))) :
    1 - 1 / (100 * (k : ℝ))
      ≤ arenaObs (narrowMeetProj J (Real.pi / (k : ℝ)))
        (arenaKick (idxFreeU (eventTargetH_isHermitian J m g) s)
          (prodRay (chainRay (finePacket (L := J + 1) m θ) (finePacket_ne_zero_at hm hJ θ))
            (oneSiteRay D))) := by
  have hkr : (2 : ℝ) ≤ k := by exact_mod_cast hk
  have hk0 : (0 : ℝ) < k := by linarith
  have hmr : (0 : ℝ) < m := by exact_mod_cast hm
  have hm2 : (0 : ℝ) < (m : ℝ) ^ 2 := pow_pos hmr 2
  have hmkr : 400 * (k : ℝ) ^ 3 ≤ m := by exact_mod_cast hmk
  have hπ := Real.pi_pos
  have hπ3 := Real.pi_gt_three
  have hπ2 : Real.pi < 63 / 20 := by
    have := Real.pi_lt_d2
    norm_num at this ⊢
    linarith
  have hx0 : (0 : ℝ) < 1 / (k : ℝ) := by positivity
  have hx1 : (1 : ℝ) / (k : ℝ) ≤ 1 / 2 := one_div_le_one_div_of_le (by norm_num) hkr
  have eσ : (1 : ℝ) / (2 * (k : ℝ)) = 1 / 2 * (1 / (k : ℝ)) := by field_simp
  have eπ : Real.pi / (k : ℝ) = Real.pi * (1 / (k : ℝ)) := by ring
  have e2k : (2 : ℝ) / (k : ℝ) = 2 * (1 / (k : ℝ)) := by ring
  have hpx : 3 * (1 / (k : ℝ)) ≤ Real.pi * (1 / (k : ℝ)) :=
    mul_le_mul_of_nonneg_right hπ3.le hx0.le
  have hpx2 : Real.pi * (1 / (k : ℝ)) ≤ Real.pi * (1 / 2) :=
    mul_le_mul_of_nonneg_left hx1 hπ.le
  have hσ0 : (0 : ℝ) < 1 / (2 * (k : ℝ)) := by positivity
  have hσ1 : (1 : ℝ) / (2 * (k : ℝ)) ≤ 1 := by
    rw [eσ]
    linarith
  have h0 : 0 ≤ θ + s := add_nonneg hθ0 hs0
  have hposl : Real.pi / 2 + 1 / (k : ℝ) ≤ 1 / (1250 * (m : ℝ) ^ 2) * (θ + s) := by
    rw [div_mul_eq_mul_div, one_mul, le_div_iff₀ (by positivity)]
    linarith
  have hposu : 1 / (1250 * (m : ℝ) ^ 2) * (θ + s) ≤ Real.pi / 2 + 2 / (k : ℝ) := by
    rw [one_div, inv_mul_le_iff₀ (by positivity)]
    exact h2
  have hbud : θ + s ≤ 1875 * Real.pi * (m : ℝ) ^ 2 := by
    have a1 : 1250 * (m : ℝ) ^ 2 * (Real.pi / 2 + 2 / (k : ℝ))
        ≤ 1250 * (m : ℝ) ^ 2 * (3 * Real.pi / 2) :=
      mul_le_mul_of_nonneg_left (by rw [e2k]; linarith) (by positivity)
    linarith
  have hsB : s ≤ 3250 * (m : ℝ) ^ 2 := by
    have a1 : 1250 * (m : ℝ) ^ 2 * (Real.pi / 2 + 2 / (k : ℝ))
        ≤ 1250 * (m : ℝ) ^ 2 * (13 / 5) :=
      mul_le_mul_of_nonneg_left (by rw [e2k]; linarith) (by positivity)
    linarith
  rw [arenaKick_eventTargetH_prodRay]
  have hlo := le_arenaObs_narrowMeetProj (J := J) (w := Real.pi / (k : ℝ))
    (σ := 1 / (2 * (k : ℝ))) hσ0.le (by rw [eπ, eσ]; linarith) (by rw [eπ]; linarith) D
    (arenaKick (idxFreeU (diracHam_isHermitian (L := J + 1) (fineHop m (J + 1)) 3) s)
      (chainRay (finePacket (L := J + 1) m θ) (finePacket_ne_zero_at hm hJ θ)))
    (arenaKick (idxFreeU (ringHopH_isHermitian (J + 1) g) s) (oneSiteRay D))
  have hpk := one_sub_arenaObs_ringZone_finePacket_mul_le hm hJ D
    (W := Real.pi / (k : ℝ) - 1 / (2 * (k : ℝ))) (δ := 1 / (2 * (k : ℝ))) (θ := θ) (τ := s)
    hσ0.le (by rw [eπ, eσ]; linarith) (by rw [eπ, eσ]; linarith) h0 hbud
    (by
      rw [hD, abs_le, eπ, eσ]
      constructor <;> linarith)
  have hocc := le_of_mul_one_sub_cos_le (sub_nonneg.2 (arenaObs_regionProj_le_one _ _))
    hσ0 hσ1 hpk
  have hnum : 5 * (1 / (6 * (m : ℝ))) / (2 * (1 / (2 * (k : ℝ))) ^ 2)
      ≤ 1 / (240 * (k : ℝ)) := by
    have e : 5 * (1 / (6 * (m : ℝ))) / (2 * (1 / (2 * (k : ℝ))) ^ 2)
        = 5 * (k : ℝ) ^ 2 / (3 * (m : ℝ)) := by
      field_simp
      ring
    rw [e, div_le_div_iff₀ (by positivity) (by positivity)]
    nlinarith
  have htg := one_sub_targetZone_le (L := J + 1) D hg hσ0 hσ1 hs0 hsB
    (targetZone_numbers hm hJ (by omega) hmk).1
  have e240 : (1 : ℝ) / (240 * (k : ℝ)) = 1 / 240 * (1 / (k : ℝ)) := by field_simp
  have e200 : (1 : ℝ) / (200 * (k : ℝ)) = 1 / 200 * (1 / (k : ℝ)) := by field_simp
  have e100 : (1 : ℝ) / (100 * (k : ℝ)) = 1 / 100 * (1 / (k : ℝ)) := by field_simp
  rw [e100]
  rw [e240] at hnum
  rw [e200] at htg
  linarith

/-- ★★★ **A target out of the event carrier's reach: the narrow meeting reads little.** The
target hops with an amplitude `|g| ≤ 2` from any site `D`, of angle `α`; the meeting has the
half-width `π/k`. For `k ≥ 2`, `m ≥ 400 k³`, `α + π/k + 3/k ≤ 2π` and the packet's own
times `0 ≤ θ + s ≤ 1250 m² (α − π/k − 3/k)`, within `1875π m²`: along the free run of both,
the meeting projector reads at most `1/(320k)`. -/
theorem arenaObs_narrowMeet_away_le (hk : 2 ≤ k) (hm : 0 < m) (hJ : 640000 * m ^ 3 ≤ J + 1)
    (hmk : 400 * k ^ 3 ≤ m) (D : ZMod (J + 1)) {g : ℝ} (hg : |g| ≤ 2)
    {θ s : ℝ} (hθ0 : 0 ≤ θ) (hs0 : 0 ≤ s)
    (hbud : θ + s ≤ 1875 * Real.pi * (m : ℝ) ^ 2)
    (hDa : ringAngle (J + 1) D + Real.pi / (k : ℝ) + 3 / (k : ℝ) ≤ 2 * Real.pi)
    (hDb : θ + s ≤ 1250 * (m : ℝ) ^ 2
      * (ringAngle (J + 1) D - Real.pi / (k : ℝ) - 3 / (k : ℝ))) :
    arenaObs (narrowMeetProj J (Real.pi / (k : ℝ)))
        (arenaKick (idxFreeU (eventTargetH_isHermitian J m g) s)
          (prodRay (chainRay (finePacket (L := J + 1) m θ) (finePacket_ne_zero_at hm hJ θ))
            (oneSiteRay D)))
      ≤ 1 / (320 * (k : ℝ)) := by
  have hkr : (2 : ℝ) ≤ k := by exact_mod_cast hk
  have hk0 : (0 : ℝ) < k := by linarith
  have hmr : (0 : ℝ) < m := by exact_mod_cast hm
  have hm2 : (0 : ℝ) < (m : ℝ) ^ 2 := pow_pos hmr 2
  have hmkr : 400 * (k : ℝ) ^ 3 ≤ m := by exact_mod_cast hmk
  have hπ := Real.pi_pos
  have hπ3 := Real.pi_gt_three
  have hπ2 : Real.pi < 63 / 20 := by
    have := Real.pi_lt_d2
    norm_num at this ⊢
    linarith
  have hx0 : (0 : ℝ) < 1 / (k : ℝ) := by positivity
  have hx1 : (1 : ℝ) / (k : ℝ) ≤ 1 / 2 := one_div_le_one_div_of_le (by norm_num) hkr
  have eπ : Real.pi / (k : ℝ) = Real.pi * (1 / (k : ℝ)) := by ring
  have e2k : (2 : ℝ) / (k : ℝ) = 2 * (1 / (k : ℝ)) := by ring
  have e3k : (3 : ℝ) / (k : ℝ) = 3 * (1 / (k : ℝ)) := by ring
  have hpx2 : Real.pi * (1 / (k : ℝ)) ≤ Real.pi * (1 / 2) :=
    mul_le_mul_of_nonneg_left hx1 hπ.le
  have hδ0 : (0 : ℝ) < 2 / (k : ℝ) := by positivity
  have hδ1 : (2 : ℝ) / (k : ℝ) ≤ 1 := by
    rw [e2k]
    linarith
  have hσ1 : (1 : ℝ) / (k : ℝ) ≤ 1 := by linarith
  have h0 : 0 ≤ θ + s := add_nonneg hθ0 hs0
  have hpos : 1 / (1250 * (m : ℝ) ^ 2) * (θ + s)
      ≤ ringAngle (J + 1) D - Real.pi / (k : ℝ) - 3 / (k : ℝ) := by
    rw [one_div, inv_mul_le_iff₀ (by positivity)]
    exact hDb
  have hpos0 : 0 ≤ 1 / (1250 * (m : ℝ) ^ 2) * (θ + s) := mul_nonneg (by positivity) h0
  have hsB : s ≤ 5907 * (m : ℝ) ^ 2 := by
    have a1 : 1875 * Real.pi * (m : ℝ) ^ 2 ≤ 1875 * (63 / 20) * (m : ℝ) ^ 2 :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hπ2.le (by norm_num)) hm2.le
    linarith
  rw [arenaKick_eventTargetH_prodRay]
  have hup := arenaObs_narrowMeetProj_le (J := J) (w := Real.pi / (k : ℝ))
    (σ := 1 / (k : ℝ)) (by positivity) hx0.le (by rw [eπ]; linarith) D
    (arenaKick (idxFreeU (diracHam_isHermitian (L := J + 1) (fineHop m (J + 1)) 3) s)
      (chainRay (finePacket (L := J + 1) m θ) (finePacket_ne_zero_at hm hJ θ)))
    (arenaKick (idxFreeU (ringHopH_isHermitian (J + 1) g) s) (oneSiteRay D))
  have hpk := arenaObs_ringZone_finePacket_mul_le hm hJ D
    (W := Real.pi / (k : ℝ) + 1 / (k : ℝ)) (δ := 2 / (k : ℝ)) (θ := θ) (τ := s)
    hδ0.le (by positivity) h0 hbud (by rw [e2k]; linarith) (by rw [e2k]; linarith)
  have hocc := le_of_mul_one_sub_cos_le (arenaObs_regionProj_nonneg _ _) hδ0 hδ1 hpk
  have hnum : 5 * (1 / (6 * (m : ℝ))) / (2 * (2 / (k : ℝ)) ^ 2)
      ≤ 1 / (960 * (k : ℝ)) := by
    have e : 5 * (1 / (6 * (m : ℝ))) / (2 * (2 / (k : ℝ)) ^ 2)
        = 5 * (k : ℝ) ^ 2 / (48 * (m : ℝ)) := by
      field_simp
      ring
    rw [e, div_le_div_iff₀ (by positivity) (by positivity)]
    nlinarith
  have htg := one_sub_targetZone_le (L := J + 1) D hg hx0 hσ1 hs0 hsB
    (targetZone_numbers hm hJ (by omega) hmk).2
  have e960 : (1 : ℝ) / (960 * (k : ℝ)) = 1 / 960 * (1 / (k : ℝ)) := by field_simp
  have e500 : (1 : ℝ) / (500 * (k : ℝ)) = 1 / 500 * (1 / (k : ℝ)) := by field_simp
  have e320 : (1 : ℝ) / (320 * (k : ℝ)) = 1 / 320 * (1 / (k : ℝ)) := by field_simp
  rw [e320]
  rw [e960] at hnum
  rw [e500] at htg
  linarith

end Run

/-! ### The instance: a narrow meeting with a target that moves -/

section Instance

variable {N : ℕ}

/-- ★★ **The displacement of a detector on any observable of the return carrier, when the
event is a narrow meeting with a target that moves**, at the prepared start, on the fibres
`0`, for `m ≤ n`: the event carrier's packet and a target that hops from the site at the
angle `π/2 + π/k`, the event pointer on the meeting projector of half-width `π/k`. With the
hypotheses of `released_region_shift_bounds` on the observable, the same two bounds. -/
theorem released_narrowRegion_shift_bounds {J K D m n k : ℕ} (hD : ringAngle (J + 1)
    ((D : ℕ) : ZMod (J + 1)) = Real.pi / 2 + Real.pi / (k : ℝ))
    {g : ℝ} (hg : |g| ≤ 2)
    (hk : 2 ≤ k) (hm : 0 < m) (hn : 0 < n)
    (hmk : 400 * k ^ 3 ≤ m)
    (hmn : 7 * (m ^ 2 + n ^ 2) ≤ 3 * k * n ^ 2) (hmn' : m ≤ n) (hJ : 640000 * m ^ 3 ≤ J + 1)
    (hK : 640000 * n ^ 3 ≤ K + 1) {θ : ℝ} (hθ0 : 0 ≤ θ)
    (hθ1 : θ ≤ 1250 * (m : ℝ) ^ 2 * (Real.pi / 2 - 1 / (k : ℝ)))
    {Q : Matrix (ZMod (K + 1) × Fin 2) (ZMod (K + 1) × Fin 2) ℂ}
    (hQ0 : ∀ p : GenArena (ZMod (K + 1) × Fin 2), 0 ≤ arenaObs Q p)
    (hQ1 : ∀ p : GenArena (ZMod (K + 1) × Fin 2), arenaObs Q p ≤ 1) {ε' q' : ℝ}
    (hQε : ∀ τ, 0 ≤ τ → τ ≤ 1250 * (n : ℝ) ^ 2 * (Real.pi / 2 - 1 / (k : ℝ)) →
      arenaObs Q (arenaKick (idxFreeU (diracHam_isHermitian (L := K + 1) (fineHop n (K + 1)) 3) τ)
        (chainRay (finePacket (L := K + 1) n 0) (finePacket_ne_zero hn hK))) ≤ ε')
    (hQq : ∀ τ, 1250 * (n : ℝ) ^ 2 * (Real.pi / 2 + 1 / (k : ℝ)) ≤ τ →
      τ ≤ 1250 * (n : ℝ) ^ 2 * (Real.pi / 2 + 13 / (k : ℝ)) →
      q' ≤ arenaObs Q (arenaKick (idxFreeU (diracHam_isHermitian (L := K + 1) (fineHop n (K
          + 1)) 3) τ)
        (chainRay (finePacket (L := K + 1) n 0) (finePacket_ne_zero hn hK)))) :
    returnDetectorShift ((eventTargetH_isHermitian J m g))
        (narrowMeetProj_isHermitian J (Real.pi / (k : ℝ)))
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
        (1250 * ((m : ℝ) ^ 2 + (n : ℝ) ^ 2) * (Real.pi / 2 - 1 / (k : ℝ)) - θ)
        ≤ ((k : ℝ) / (13750 * ((m : ℝ) ^ 2 + (n : ℝ) ^ 2))) * (ε' * (1250 * ((m : ℝ) ^ 2 +
            (n : ℝ) ^ 2) * (Real.pi / 2 - 1 / (k : ℝ)) - θ))
      ∧ ((k : ℝ) / (13750 * ((m : ℝ) ^ 2 + (n : ℝ) ^ 2))) * (q' * (1250 * ((m : ℝ) ^ 2 +
          (n : ℝ) ^ 2) * (Real.pi / 2 + 6 / (k : ℝ))
          - 1250 * ((m : ℝ) ^ 2 + (n : ℝ) ^ 2) * (Real.pi / 2 + 2 / (k : ℝ))))
        ≤ returnDetectorShift ((eventTargetH_isHermitian J m g))
        (narrowMeetProj_isHermitian J (Real.pi / (k : ℝ)))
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
        (1250 * ((m : ℝ) ^ 2 + (n : ℝ) ^ 2) * (Real.pi / 2 + 6 / (k : ℝ)) - θ) := by
  have hkr : (2 : ℝ) ≤ k := by exact_mod_cast hk
  have hab' : (m : ℝ) ^ 2 ≤ (n : ℝ) ^ 2 := by
    have : (m : ℝ) ≤ n := by exact_mod_cast hmn'
    exact pow_le_pow_left₀ (by positivity) this 2
  have c3' : 1 * (1250 * ((m : ℝ) ^ 2 + (n : ℝ) ^ 2) * (Real.pi / 2 + 6 / (k : ℝ))
        - 1250 * (m : ℝ) ^ 2 * (Real.pi / 2 - 1 / (k : ℝ)))
      ≤ 1250 * (n : ℝ) ^ 2 * (Real.pi / 2 + 13 / (k : ℝ)) := by
    have hx0 : (0 : ℝ) < 1 / (k : ℝ) := by positivity
    have e6 : (6 : ℝ) / (k : ℝ) = 6 * (1 / (k : ℝ)) := by ring
    have e13 : (13 : ℝ) / (k : ℝ) = 13 * (1 / (k : ℝ)) := by ring
    rw [e6, e13]
    have hmul := mul_le_mul_of_nonneg_right hab' hx0.le
    nlinarith
  have hk0 : (0 : ℝ) < k := by linarith
  have hmr : (0 : ℝ) < m := by exact_mod_cast hm
  have hnr : (0 : ℝ) < n := by exact_mod_cast hn
  have ha : (0 : ℝ) < (m : ℝ) ^ 2 := by positivity
  have hb : (0 : ℝ) < (n : ℝ) ^ 2 := by positivity
  have hS : (0 : ℝ) < (m : ℝ) ^ 2 + (n : ℝ) ^ 2 := by positivity
  have hε0 : (0 : ℝ) ≤ 1 / (100 * (k : ℝ)) := by positivity
  have hκ0 : (0 : ℝ) ≤ 1 / (7500 * ((m : ℝ) ^ 2 + (n : ℝ) ^ 2)) := by positivity
  have hρ0 : (0 : ℝ) ≤ (k : ℝ) / (13750 * ((m : ℝ) ^ 2 + (n : ℝ) ^ 2)) := by positivity
  have hH := (eventTargetH_isHermitian J m g)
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
  have hmnr : 7 * ((m : ℝ) ^ 2 + (n : ℝ) ^ 2) ≤ 3 * (k : ℝ) * (n : ℝ) ^ 2 := by
    exact_mod_cast hmn
  obtain ⟨w0, w1, w2, w3, g1, g2, g3⟩ := releasedLate_gate ha hb hkr
  obtain ⟨o1, o2, o3, o4, o5, o6, o7, o8, o9, c1, c2, c3, -, -⟩ :=
    releasedLate_times ha hb hkr hmnr
  have h12 : 1250 * (m : ℝ) ^ 2 * (Real.pi / 2 - 1 / (k : ℝ))
      ≤ 1250 * (m : ℝ) ^ 2 * (Real.pi / 2 + 1 / (k : ℝ)) :=
    mul_le_mul_of_nonneg_left (by linarith [one_div_pos.2 hk0]) (by positivity)
  have hPh : (narrowMeetProj J (Real.pi / (k : ℝ))).IsHermitian := narrowMeetProj_isHermitian J
      (Real.pi / (k : ℝ))
  have hfree : ∀ s : ℝ, idxCarrierU hH hPh
      (scaledTrainF_periodic (1 / (15000 * ((m : ℝ) ^ 2 + (n : ℝ) ^ 2))))
      (0 : AddCircle (1 : ℝ)) s = idxFreeU hH s :=
    idxCarrierU_of_lift_eq_zero hH hPh _ (scaledTrainF_lift_zero _)
  obtain ⟨b1, b2, -⟩ := released_detector_late_shift_bounds hH hPh hHR
    (scaledTrainF_periodic (1 / (15000 * ((m : ℝ) ^ 2 + (n : ℝ) ^ 2))))
    (scaledTrainF_periodic ((k : ℝ) / (27500 * ((m : ℝ) ^ 2 + (n : ℝ) ^ 2))))
    (contDiff_gateWindow (1 / 6) ((m : ℝ) ^ 2 / (375 * (k : ℝ) * ((m : ℝ) ^ 2 + (n : ℝ) ^ 2)))
      ((m : ℝ) ^ 2 / (7 * (k : ℝ) * ((m : ℝ) ^ 2 + (n : ℝ) ^ 2))) (4 / 5)).continuous
    (c := 1) (by norm_num) (Q := Q)
    hQ0 hQ1
    (prodRay (chainRay (finePacket (L := J + 1) m θ) (finePacket_ne_zero_at hm hJ θ))
        (oneSiteRay ((D : ℕ) : ZMod (J + 1))))
    (chainRay (finePacket (L := K + 1) n 0) (finePacket_ne_zero hn hK))
    (a₀ := 1 / 6) (δ := ((m : ℝ) ^ 2 / (375 * (k : ℝ) * ((m : ℝ) ^ 2 + (n : ℝ) ^ 2))))
    (lo := ((m : ℝ) ^ 2 / (7 * (k : ℝ) * ((m : ℝ) ^ 2 + (n : ℝ) ^ 2)))) (hi := 4 / 5)
    (gateWindow_nonneg _ _ _ _) (gateWindow_le_one _ _ _ _)
    (fun x h1 h2 => gateWindow_eq_zero w0 w1 w2 w3 h1 h2)
    (fun x h1 h2 => gateWindow_eq_one w0 w1 w2 w3 h1 h2)
    (φ := 0) (by rw [hκe]; exact hκ0) (χ₂ := 0) (by rw [hρe]; exact hρ0)
    (s₁ := 1250 * (m : ℝ) ^ 2 * (Real.pi / 2 - 1 / (k : ℝ)) - θ)
    (s₂ := 1250 * (m : ℝ) ^ 2 * (Real.pi / 2 + 1 / (k : ℝ)) - θ)
    (s₃ := 1250 * (m : ℝ) ^ 2 * (Real.pi / 2 + 2 / (k : ℝ)) - θ)
    (t₁ := 1250 * ((m : ℝ) ^ 2 + (n : ℝ) ^ 2) * (Real.pi / 2 - 1 / (k : ℝ)) - θ)
    (u₂ := 1250 * ((m : ℝ) ^ 2 + (n : ℝ) ^ 2) * (Real.pi / 2 + 2 / (k : ℝ)) - θ)
    (t := 1250 * ((m : ℝ) ^ 2 + (n : ℝ) ^ 2) * (Real.pi / 2 + 6 / (k : ℝ)) - θ)
    (τ₁ := 1250 * (n : ℝ) ^ 2 * (Real.pi / 2 - 1 / (k : ℝ)))
    (τ₂ := 1250 * (n : ℝ) ^ 2 * (Real.pi / 2 + 1 / (k : ℝ)))
    (τ₃ := 1250 * (n : ℝ) ^ 2 * (Real.pi / 2 + 13 / (k : ℝ)))
    (ε := 1 / (100 * (k : ℝ))) (q := 1 - 1 / (100 * (k : ℝ)))
    (ε' := ε') (q' := q')
    (sub_nonneg.2 hθ1) (sub_nonneg.2 (hθ1.trans h12)) (sub_le_sub_right o3 θ)
    (sub_le_sub_right o4 θ) (sub_le_sub_right o5 θ) (sub_le_sub_right o6 θ)
    (sub_le_sub_right o7 θ) (sub_le_sub_right o8 θ)
    (fun s _ _ => arenaObs_coincProj_nonneg _ _ _ _)
    (fun s _ _ => (abs_le.1 (abs_arenaObs_coincProj_le_one _ _ _ _)).2)
    (fun s hs hs1 => by
      rw [hfree]
      exact arenaObs_narrowMeet_run_le hk hm hJ hmk hD hg hθ0 hs (by linarith))
    (fun s hs hs1 => by
      rw [hfree]
      exact le_arenaObs_narrowMeet_run hk hm hJ hmk hD hg hθ0
        ((sub_nonneg.2 (hθ1.trans h12)).trans hs) (by linarith) (by linarith))
    (by
      rw [hκe]
      exact (mul_le_mul_of_nonneg_left
        (mul_le_mul_of_nonneg_left (sub_le_self _ hθ0) hε0) hκ0).trans g1)
    (by rw [hκe, sub_sub_sub_cancel_right]; exact g2)
    (by rw [hκe]; exact (mul_le_mul_of_nonneg_left (sub_le_self _ hθ0) hκ0).trans g3)
    hQε hQq
    (by rw [sub_sub_sub_cancel_right]; exact c1)
    (by rw [sub_sub_sub_cancel_right]; exact c2)
    (by rw [sub_sub_sub_cancel_right]; exact c3')
  rw [hρe] at b1 b2
  rw [sub_sub_sub_cancel_right] at b2
  exact ⟨b1, b2⟩

/-- ★★ **The displacement of the receiver's detector when the event is a narrow meeting with
a target that moves**, with a clock that hops and stays where it is, at the prepared start:
at most `1/100` at the first reading time, between `9/25` and `2/3` at the second. -/
theorem released_narrowMeeting_shift_bounds {J K D m n k : ℕ}
    (hD : ringAngle (J + 1) ((D : ℕ) : ZMod (J + 1)) = Real.pi / 2 + Real.pi / (k : ℝ))
    {g : ℝ} (hg : |g| ≤ 2)
    {T : Matrix (ZMod (K + 1)) (ZMod (K + 1)) ℂ} (hT : T.IsHermitian)
    (qs : GenArena (ZMod (K + 1))) (hk5 : 5 ≤ k) (hm : 0 < m)
    (hn : 0 < n) (hmk : 400 * k ^ 3 ≤ m) (hnk : 800 * k ^ 3 ≤ n)
    (hmn : 7 * (m ^ 2 + n ^ 2) ≤ 3 * k * n ^ 2) (hmn' : m ≤ n) (hJ : 640000 * m ^ 3 ≤ J + 1)
    (hK : 640000 * n ^ 3 ≤ K + 1) {θ : ℝ} (hθ0 : 0 ≤ θ)
    (hθ1 : θ ≤ 1250 * (m : ℝ) ^ 2 * (Real.pi / 2 - 1 / (k : ℝ)))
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
      (contMDiff_coupledEnergy (Matrix.reindex e e (((eventTargetH J m g)
            ⊗ₖ (1 : Matrix (ZMod (K + 1) × Fin 2) (ZMod (K + 1) × Fin 2) ℂ)
          + (1 : Matrix ((ZMod (J + 1) × Fin 2) × ZMod (J + 1)) ((ZMod (J + 1) × Fin 2) × ZMod
              (J + 1)) ℂ)
            ⊗ₖ hopClockH T ((k : ℝ) / (250 * ((m : ℝ) ^ 2 + (n : ℝ) ^ 2))))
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
        (contMDiff_sectorEnergy (contMDiff_schrodingerHamiltonian (m := ∞)
      (Matrix.reindex e e (meetProj ((ZMod (J + 1) × Fin 2) × ZMod (J + 1)) K (14 / (k : ℝ))))))
        (scaledTrainF_periodic ((k : ℝ) / (27500 * ((m : ℝ) ^ 2 + (n : ℝ) ^ 2))))
        (contDiff_scaledTrainF ((k : ℝ) / (27500 * ((m : ℝ) ^ 2 + (n : ℝ) ^ 2))))
        (eventClockStart D qs hm hJ θ hn hK e)
        (1250 * ((m : ℝ) ^ 2 + (n : ℝ) ^ 2) * (Real.pi / 2 - 1 / (k : ℝ)) - θ) ≤ 1 / 100
      ∧ 9 / 25 ≤ stepShift
        (contMDiff_add_const_smul
      (contMDiff_coupledEnergy (Matrix.reindex e e (((eventTargetH J m g)
            ⊗ₖ (1 : Matrix (ZMod (K + 1) × Fin 2) (ZMod (K + 1) × Fin 2) ℂ)
          + (1 : Matrix ((ZMod (J + 1) × Fin 2) × ZMod (J + 1)) ((ZMod (J + 1) × Fin 2) × ZMod
              (J + 1)) ℂ)
            ⊗ₖ hopClockH T ((k : ℝ) / (250 * ((m : ℝ) ^ 2 + (n : ℝ) ^ 2))))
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
        (contMDiff_sectorEnergy (contMDiff_schrodingerHamiltonian (m := ∞)
      (Matrix.reindex e e (meetProj ((ZMod (J + 1) × Fin 2) × ZMod (J + 1)) K (14 / (k : ℝ))))))
        (scaledTrainF_periodic ((k : ℝ) / (27500 * ((m : ℝ) ^ 2 + (n : ℝ) ^ 2))))
        (contDiff_scaledTrainF ((k : ℝ) / (27500 * ((m : ℝ) ^ 2 + (n : ℝ) ^ 2))))
        (eventClockStart D qs hm hJ θ hn hK e)
        (1250 * ((m : ℝ) ^ 2 + (n : ℝ) ^ 2) * (Real.pi / 2 + 6 / (k : ℝ)) - θ)
      ∧ stepShift
        (contMDiff_add_const_smul
      (contMDiff_coupledEnergy (Matrix.reindex e e (((eventTargetH J m g)
            ⊗ₖ (1 : Matrix (ZMod (K + 1) × Fin 2) (ZMod (K + 1) × Fin 2) ℂ)
          + (1 : Matrix ((ZMod (J + 1) × Fin 2) × ZMod (J + 1)) ((ZMod (J + 1) × Fin 2) × ZMod
              (J + 1)) ℂ)
            ⊗ₖ hopClockH T ((k : ℝ) / (250 * ((m : ℝ) ^ 2 + (n : ℝ) ^ 2))))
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
        (contMDiff_sectorEnergy (contMDiff_schrodingerHamiltonian (m := ∞)
      (Matrix.reindex e e (meetProj ((ZMod (J + 1) × Fin 2) × ZMod (J + 1)) K (14 / (k : ℝ))))))
        (scaledTrainF_periodic ((k : ℝ) / (27500 * ((m : ℝ) ^ 2 + (n : ℝ) ^ 2))))
        (contDiff_scaledTrainF ((k : ℝ) / (27500 * ((m : ℝ) ^ 2 + (n : ℝ) ^ 2))))
        (eventClockStart D qs hm hJ θ hn hK e)
        (1250 * ((m : ℝ) ^ 2 + (n : ℝ) ^ 2) * (Real.pi / 2 + 6 / (k : ℝ)) - θ) ≤ 2 / 3 := by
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
  have hH' := (eventTargetH_isHermitian J m g)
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
  have hmnr : 7 * ((m : ℝ) ^ 2 + (n : ℝ) ^ 2) ≤ 3 * (k : ℝ) * (n : ℝ) ^ 2 := by
    exact_mod_cast hmn
  obtain ⟨-, -, -, -, -, o6, o7, -, -, -, -, -, -, -⟩ :=
    releasedLate_times ha hb hkr hmnr
  have hPh : (narrowMeetProj J (Real.pi / (k : ℝ))).IsHermitian :=
    narrowMeetProj_isHermitian J (Real.pi / (k : ℝ))
  have hta : 0 ≤ (1250 * ((m : ℝ) ^ 2 + (n : ℝ) ^ 2) * (Real.pi / 2 - 1 / (k : ℝ)) - θ) :=
    sub_nonneg.2 (hθ1.trans o6)
  have ht2 : 0 ≤ (1250 * ((m : ℝ) ^ 2 + (n : ℝ) ^ 2) * (Real.pi / 2 + 6 / (k : ℝ)) - θ) :=
    sub_nonneg.2 ((hθ1.trans o6).trans o7)
  have hab : (1250 * ((m : ℝ) ^ 2 + (n : ℝ) ^ 2) * (Real.pi / 2 - 1 / (k : ℝ)) - θ)
      ≤ (1250 * ((m : ℝ) ^ 2 + (n : ℝ) ^ 2) * (Real.pi / 2 + 6 / (k : ℝ)) - θ) :=
    sub_le_sub_right o7 θ
  have habs : |(scaledTrainF_periodic ((k : ℝ) / (27500 * ((m : ℝ) ^ 2 +
      (n : ℝ) ^ 2)))).deriv_periodic.lift (0 : AddCircle (1 : ℝ))|
      = (k : ℝ) / (27500 * ((m : ℝ) ^ 2 + (n : ℝ) ^ 2)) := by
    rw [scaledTrainF_deriv_lift_zero, abs_neg, abs_of_pos (by positivity)]
  obtain ⟨d1, -, -, -⟩ := releasedLate_detector_margin hS hkr
  obtain ⟨n1, n2⟩ := releasedMeetingHop_numbers θ hS hk5r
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
        (contMDiff_coupledEnergy (Matrix.reindex e e (((eventTargetH J m g)
              ⊗ₖ (1 : Matrix (ZMod (K + 1) × Fin 2) (ZMod (K + 1) × Fin 2) ℂ)
            + (1 : Matrix ((ZMod (J + 1) × Fin 2) × ZMod (J + 1)) ((ZMod (J + 1) × Fin 2) × ZMod
                (J + 1)) ℂ)
              ⊗ₖ hopClockH T ((k : ℝ) / (250 * ((m : ℝ) ^ 2 + (n : ℝ) ^ 2))))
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
          (contMDiff_sectorEnergy (contMDiff_schrodingerHamiltonian (m := ∞)
        (Matrix.reindex e e (meetProj ((ZMod (J + 1) × Fin 2) × ZMod (J + 1)) K (14 / (k : ℝ))))))
          (scaledTrainF_periodic ((k : ℝ) / (27500 * ((m : ℝ) ^ 2 + (n : ℝ) ^ 2))))
          (contDiff_scaledTrainF ((k : ℝ) / (27500 * ((m : ℝ) ^ 2 + (n : ℝ) ^ 2))))
          (eventClockStart D qs hm hJ θ hn hK e)
          t
      ∧ stepShift
          (contMDiff_add_const_smul
        (contMDiff_coupledEnergy (Matrix.reindex e e (((eventTargetH J m g)
              ⊗ₖ (1 : Matrix (ZMod (K + 1) × Fin 2) (ZMod (K + 1) × Fin 2) ℂ)
            + (1 : Matrix ((ZMod (J + 1) × Fin 2) × ZMod (J + 1)) ((ZMod (J + 1) × Fin 2) × ZMod
                (J + 1)) ℂ)
              ⊗ₖ hopClockH T ((k : ℝ) / (250 * ((m : ℝ) ^ 2 + (n : ℝ) ^ 2))))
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
  obtain ⟨u1, -⟩ := released_narrowRegion_shift_bounds hD hg hk hm hn hmk hmn hmn' hJ hK hθ0 hθ1
    (Q := (regionProj (aheadArc (K + 1) (Real.pi / 2 - 1 / (2 * (k : ℝ))) (15 / (k : ℝ)))))
    (arenaObs_regionProj_nonneg _) (arenaObs_regionProj_le_one _)
    (ε' := 1 / (200 * (k : ℝ))) (q' := 0)
    (fun τ h0 h1 => arenaObs_outerArc_finePacket_le hn hK hk5 hnk h0 h1)
    (fun τ _ _ => arenaObs_regionProj_nonneg _ _)
  obtain ⟨-, i2⟩ := released_narrowRegion_shift_bounds hD hg hk hm hn hmk hmn hmn' hJ hK hθ0 hθ1
    (Q := (regionProj (aheadArc (K + 1) (Real.pi / 2 + 1 / (2 * (k : ℝ))) (13 / (k : ℝ)))))
    (arenaObs_regionProj_nonneg _) (arenaObs_regionProj_le_one _)
    (ε' := 1) (q' := 1 - 1 / (200 * (k : ℝ)))
    (fun τ _ _ => arenaObs_regionProj_le_one _ _)
    (fun τ h0 h1 => le_arenaObs_innerArc_finePacket hn hK hk5 hnk h0 h1)
  have s1 := (hsand _ hta hab).2
  have s2 := (hsand _ ht2 le_rfl).1
  have a1 : stepShift
        (contMDiff_add_const_smul
      (contMDiff_coupledEnergy (Matrix.reindex e e (((eventTargetH J m g)
            ⊗ₖ (1 : Matrix (ZMod (K + 1) × Fin 2) (ZMod (K + 1) × Fin 2) ℂ)
          + (1 : Matrix ((ZMod (J + 1) × Fin 2) × ZMod (J + 1)) ((ZMod (J + 1) × Fin 2) × ZMod
              (J + 1)) ℂ)
            ⊗ₖ hopClockH T ((k : ℝ) / (250 * ((m : ℝ) ^ 2 + (n : ℝ) ^ 2))))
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
        (contMDiff_sectorEnergy (contMDiff_schrodingerHamiltonian (m := ∞)
      (Matrix.reindex e e (meetProj ((ZMod (J + 1) × Fin 2) × ZMod (J + 1)) K (14 / (k : ℝ))))))
        (scaledTrainF_periodic ((k : ℝ) / (27500 * ((m : ℝ) ^ 2 + (n : ℝ) ^ 2))))
        (contDiff_scaledTrainF ((k : ℝ) / (27500 * ((m : ℝ) ^ 2 + (n : ℝ) ^ 2))))
        (eventClockStart D qs hm hJ θ hn hK e)
        (1250 * ((m : ℝ) ^ 2 + (n : ℝ) ^ 2) * (Real.pi / 2 - 1 / (k : ℝ)) - θ)
      ≤ ((k : ℝ) / (13750 * ((m : ℝ) ^ 2 + (n : ℝ) ^ 2))) * (1 / (100 * (k : ℝ)) * (1250 *
          ((m : ℝ) ^ 2 + (n : ℝ) ^ 2) * (Real.pi / 2 - 1 / (k : ℝ)) - θ)) := by
    have h := s1.trans (add_le_add u1 le_rfl)
    have e : ((k : ℝ) / (13750 * ((m : ℝ) ^ 2 + (n : ℝ) ^ 2))) * (1 / (100 * (k : ℝ)) * (1250 *
        ((m : ℝ) ^ 2 + (n : ℝ) ^ 2) * (Real.pi / 2 - 1 / (k : ℝ)) - θ))
        = ((k : ℝ) / (13750 * ((m : ℝ) ^ 2 + (n : ℝ) ^ 2))) * (1 / (200 * (k : ℝ)) * (1250 *
            ((m : ℝ) ^ 2 + (n : ℝ) ^ 2) * (Real.pi / 2 - 1 / (k : ℝ)) - θ))
          + ((k : ℝ) / (13750 * ((m : ℝ) ^ 2 + (n : ℝ) ^ 2))) * (1 / (200 * (k : ℝ)) * (1250 *
              ((m : ℝ) ^ 2 + (n : ℝ) ^ 2) * (Real.pi / 2 - 1 / (k : ℝ)) - θ)) := by
      rw [e100]
      ring
    rw [e]
    exact h
  have b1 := a1.trans ((mul_le_mul_of_nonneg_left
    (mul_le_mul_of_nonneg_left (sub_le_self _ hθ0) hε0) hρ0).trans d1)
  have a2 := mul_le_mul_of_nonneg_left i2 hε1
  have e1 : |stepShift
        (contMDiff_add_const_smul
      (contMDiff_coupledEnergy (Matrix.reindex e e (((eventTargetH J m g)
            ⊗ₖ (1 : Matrix (ZMod (K + 1) × Fin 2) (ZMod (K + 1) × Fin 2) ℂ)
          + (1 : Matrix ((ZMod (J + 1) × Fin 2) × ZMod (J + 1)) ((ZMod (J + 1) × Fin 2) × ZMod
              (J + 1)) ℂ)
            ⊗ₖ hopClockH T ((k : ℝ) / (250 * ((m : ℝ) ^ 2 + (n : ℝ) ^ 2))))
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
        (contMDiff_sectorEnergy (contMDiff_schrodingerHamiltonian (m := ∞)
      (Matrix.reindex e e (meetProj ((ZMod (J + 1) × Fin 2) × ZMod (J + 1)) K (14 / (k : ℝ))))))
        (scaledTrainF_periodic ((k : ℝ) / (27500 * ((m : ℝ) ^ 2 + (n : ℝ) ^ 2))))
        (contDiff_scaledTrainF ((k : ℝ) / (27500 * ((m : ℝ) ^ 2 + (n : ℝ) ^ 2))))
        (eventClockStart D qs hm hJ θ hn hK e)
        (1250 * ((m : ℝ) ^ 2 + (n : ℝ) ^ 2) * (Real.pi / 2 + 6 / (k : ℝ)) - θ)
      - stepShift
        (contMDiff_add_const_smul
      (contMDiff_coupledEnergy (Matrix.reindex e e (((eventTargetH J m g)
            ⊗ₖ (1 : Matrix (ZMod (K + 1) × Fin 2) (ZMod (K + 1) × Fin 2) ℂ)
          + (1 : Matrix ((ZMod (J + 1) × Fin 2) × ZMod (J + 1)) ((ZMod (J + 1) × Fin 2) × ZMod
              (J + 1)) ℂ)
            ⊗ₖ hopClockH T ((k : ℝ) / (250 * ((m : ℝ) ^ 2 + (n : ℝ) ^ 2))))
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
        (contMDiff_sectorEnergy (contMDiff_schrodingerHamiltonian (m := ∞)
      (Matrix.reindex e e (meetProj ((ZMod (J + 1) × Fin 2) × ZMod (J + 1)) K (14 / (k : ℝ))))))
        (scaledTrainF_periodic ((k : ℝ) / (27500 * ((m : ℝ) ^ 2 + (n : ℝ) ^ 2))))
        (contDiff_scaledTrainF ((k : ℝ) / (27500 * ((m : ℝ) ^ 2 + (n : ℝ) ^ 2))))
        (eventClockStart D qs hm hJ θ hn hK e)
        (1250 * ((m : ℝ) ^ 2 + (n : ℝ) ^ 2) * (Real.pi / 2 - 1 / (k : ℝ)) - θ)|
      ≤ |(scaledTrainF_periodic ((k : ℝ) / (27500 * ((m : ℝ) ^ 2 +
          (n : ℝ) ^ 2)))).deriv_periodic.lift (0 : AddCircle (1 : ℝ))|
        * (2 * ((1250 * ((m : ℝ) ^ 2 + (n : ℝ) ^ 2) * (Real.pi / 2 + 6 / (k : ℝ)) - θ)
          - (1250 * ((m : ℝ) ^ 2 + (n : ℝ) ^ 2) * (Real.pi / 2 - 1 / (k : ℝ)) - θ))) :=
    abs_stepShift_sub_le _ _ _ _ hGdb (eventClockStart D qs hm hJ θ hn hK e) hab
  rw [habs, n2] at e1
  have e3 := (abs_le.1 e1).2
  exact ⟨b1, n1.trans (a2.trans s2), by linarith⟩

set_option synthInstance.maxSize 1024 in
/-- **The tick readout of the arena in which the target moves**: `meetingEventReadout` with
the energy of the event carrier and the target replaced by `eventTargetH J m g`, in which
the target hops between neighbouring sites with the amplitude `g`. Pointer `0` is the
event's, coupled to the observable `P` of the event carrier and the target; pointer `1` the
receiver's detector; pointer `2` the stamp's. -/
def targetEventReadout {J K : ℕ} (T : Matrix (ZMod (K + 1)) (ZMod (K + 1)) ℂ)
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
    (contMDiff_sectorEnergy (contMDiff_schrodingerHamiltonian (m := ∞)
      (Matrix.reindex e e (placedClockY ((ZMod (J + 1) × Fin 2) × ZMod (J + 1)) (ZMod (K + 1))
        (ZMod (K + 1) × Fin 2)))))
    (scaledTrainF_periodic ((k : ℝ) / (27500 * ((m : ℝ) ^ 2 + (n : ℝ) ^ 2))))
    (contDiff_scaledTrainF ((k : ℝ) / (27500 * ((m : ℝ) ^ 2 + (n : ℝ) ^ 2))))
    (scaledTrainF_periodic ((k : ℝ) / (2000 * ((m : ℝ) ^ 2 + (n : ℝ) ^ 2))))
    (contDiff_scaledTrainF ((k : ℝ) / (2000 * ((m : ℝ) ^ 2 + (n : ℝ) ^ 2))))
    (arcWindow_periodic (1 / 6) (7 / 30) (1 / 6)) (contDiff_arcWindow (1 / 6) (7 / 30) (1 / 6))

set_option synthInstance.maxSize 1024 in
/-- ★★★ **A narrow meeting with a target that moves stops a clock's count at another
place.** The event carrier's packet and a target that hops between neighbouring sites with
an amplitude `|g| ≤ 2`, started on the site at the angle `π/2 + π/k`; the event pointer is
coupled to the meeting projector "the event carrier is within the angle `π/k` of the
target". Its record releases the return carrier, whose arrival at the clock stops the stamp,
as in UD-298. For `k ≥ 5`, `m ≥ 400 k³`, `n ≥ 800 k³`, `m ≤ n`, a clock that stays where it
is, and every start `θ` of UD-289: there is an open set of starts of the whole arena,
containing the prepared start, such that from each of its starts, on whatever fibre, at
every flow time `t` of `[1250 (m² + n²)(π/2 + 6/k) − θ, 1250 (m² + n²)(π/2 + 8/k) − θ]`,
there is a number `c` for which the three facts "the detector has counted `0` at
`1250 (m² + n²)(π/2 − 1/k) − θ`", "the detector has counted `1` at
`1250 (m² + n²)(π/2 + 6/k) − θ`" and "the stamp has counted `c` at `t`" are recorded facts
of the one run, and `|2π c − R (625π (m² + n²) − θ)| ≤ 62π`, `R = k/(250 (m² + n²))`. -/
theorem released_narrowMeeting_open_starts {J K D m n k : ℕ}
    (hD : ringAngle (J + 1) ((D : ℕ) : ZMod (J + 1)) = Real.pi / 2 + Real.pi / (k : ℝ))
    {g : ℝ} (hg : |g| ≤ 2)
    {T : Matrix (ZMod (K + 1)) (ZMod (K + 1)) ℂ} (hT : T.IsHermitian)
    (qs : GenArena (ZMod (K + 1))) (hk5 : 5 ≤ k) (hm : 0 < m)
    (hn : 0 < n) (hmk : 400 * k ^ 3 ≤ m) (hnk : 800 * k ^ 3 ≤ n)
    (hmn : 7 * (m ^ 2 + n ^ 2) ≤ 3 * k * n ^ 2) (hmn' : m ≤ n) (hJ : 640000 * m ^ 3 ≤ J + 1)
    (hK : 640000 * n ^ 3 ≤ K + 1) {θ : ℝ} (hθ0 : 0 ≤ θ)
    (hθ1 : θ ≤ 1250 * (m : ℝ) ^ 2 * (Real.pi / 2 - 1 / (k : ℝ)))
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
        ∀ t, (1250 * ((m : ℝ) ^ 2 + (n : ℝ) ^ 2) * (Real.pi / 2 + 6 / (k : ℝ)) - θ) ≤ t →
        t ≤ (1250 * ((m : ℝ) ^ 2 + (n : ℝ) ^ 2) * (Real.pi / 2 + 8 / (k : ℝ)) - θ) →
        ∃ c : ℕ, z ∈ compatibleSet (targetEventReadout T g m k hn hK
            (narrowMeetProj J (Real.pi / (k : ℝ))) e).semantics
              [TickReadout.startFact (1 : Fin 3)
                  (1250 * ((m : ℝ) ^ 2 + (n : ℝ) ^ 2) * (Real.pi / 2 - 1 / (k : ℝ)) - θ) 0,
                TickReadout.startFact (1 : Fin 3)
                  (1250 * ((m : ℝ) ^ 2 + (n : ℝ) ^ 2) * (Real.pi / 2 + 6 / (k : ℝ)) - θ) 1,
                TickReadout.startFact (2 : Fin 3) t c]
          ∧ |(c : ℝ) * (2 * Real.pi)
              - ((k : ℝ) / (250 * ((m : ℝ) ^ 2 + (n : ℝ) ^ 2)))
                * (625 * Real.pi * ((m : ℝ) ^ 2 + (n : ℝ) ^ 2) - θ)|
            ≤ 62 * Real.pi := by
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
  have hH' := (eventTargetH_isHermitian J m g)
  have hPh : (narrowMeetProj J (Real.pi / (k : ℝ))).IsHermitian :=
    narrowMeetProj_isHermitian J (Real.pi / (k : ℝ))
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
      (contMDiff_coupledEnergy (Matrix.reindex e e (((eventTargetH J m g)
            ⊗ₖ (1 : Matrix (ZMod (K + 1) × Fin 2) (ZMod (K + 1) × Fin 2) ℂ)
          + (1 : Matrix ((ZMod (J + 1) × Fin 2) × ZMod (J + 1)) ((ZMod (J + 1) × Fin 2) × ZMod
              (J + 1)) ℂ)
            ⊗ₖ hopClockH T ((k : ℝ) / (250 * ((m : ℝ) ^ 2 + (n : ℝ) ^ 2))))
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
  obtain ⟨b1, b2, b3⟩ := released_narrowMeeting_shift_bounds hD hg hT qs hk5 hm hn hmk hnk hmn hmn'
      hJ hK hθ0 hθ1 e hloc
  have hbc : (1250 * ((m : ℝ) ^ 2 + (n : ℝ) ^ 2) * (Real.pi / 2 + 6 / (k : ℝ)) - θ)
      ≤ (1250 * ((m : ℝ) ^ 2 + (n : ℝ) ^ 2) * (Real.pi / 2 + 8 / (k : ℝ)) - θ) :=
    sub_le_sub_right m3 θ
  have hTAC : (1250 * ((m : ℝ) ^ 2 + (n : ℝ) ^ 2) * (Real.pi / 2 - 1 / (k : ℝ)) - θ)
      ≤ (1250 * ((m : ℝ) ^ 2 + (n : ℝ) ^ 2) * (Real.pi / 2 + 8 / (k : ℝ)) - θ) := hab.trans hbc
  have hmono := monotoneOn_stepShift hHs hGd hhd hcd hGd0
    (eventClockStart D qs hm hJ θ hn hK e) hneg.le
    (1250 * ((m : ℝ) ^ 2 + (n : ℝ) ^ 2) * (Real.pi / 2 + 8 / (k : ℝ)) - θ)
  have dm : ∀ a b : ℝ, 0 ≤ a → a ≤ b →
      b ≤ (1250 * ((m : ℝ) ^ 2 + (n : ℝ) ^ 2) * (Real.pi / 2 + 8 / (k : ℝ)) - θ) →
      stepShift hHs hGd hhd hcd (eventClockStart D qs hm hJ θ hn hK e) a
        ≤ stepShift hHs hGd hhd hcd (eventClockStart D qs hm hJ θ hn hK e) b := fun a b h1 h2 h3 =>
    hmono ⟨h1, h2.trans h3⟩ ⟨h1.trans h2, h3⟩ h2
  have dA : ∀ u, 0 ≤ u →
      u ≤ (1250 * ((m : ℝ) ^ 2 + (n : ℝ) ^ 2) * (Real.pi / 2 - 1 / (k : ℝ)) - θ) →
      0 ≤ stepShift hHs hGd hhd hcd (eventClockStart D qs hm hJ θ hn hK e) u
        ∧ stepShift hHs hGd hhd hcd (eventClockStart D qs hm hJ θ hn hK e) u ≤ 1 / 100 := by
    intro u h1 h2
    have e1 := dm 0 u le_rfl h1 (h2.trans hTAC)
    rw [d0] at e1
    exact ⟨e1, (dm u _ h1 h2 hTAC).trans b1⟩
  have dB : ∀ u, (1250 * ((m : ℝ) ^ 2 + (n : ℝ) ^ 2) * (Real.pi / 2 + 6 / (k : ℝ)) - θ) ≤ u →
      u ≤ (1250 * ((m : ℝ) ^ 2 + (n : ℝ) ^ 2) * (Real.pi / 2 + 8 / (k : ℝ)) - θ) →
      9 / 25 ≤ stepShift hHs hGd hhd hcd (eventClockStart D qs hm hJ θ hn hK e) u
        ∧ stepShift hHs hGd hhd hcd (eventClockStart D qs hm hJ θ hn hK e) u ≤ 17 / 20 := by
    intro u h1 h2
    have e1 : |stepShift hHs hGd hhd hcd (eventClockStart D qs hm hJ θ hn hK e) u
        - stepShift hHs hGd hhd hcd (eventClockStart D qs hm hJ θ hn hK e)
          (1250 * ((m : ℝ) ^ 2 + (n : ℝ) ^ 2) * (Real.pi / 2 + 6 / (k : ℝ)) - θ)|
        ≤ |hhd.deriv_periodic.lift (0 : AddCircle (1 : ℝ))|
          * (2 * (u - (1250 * ((m : ℝ) ^ 2 + (n : ℝ) ^ 2) * (Real.pi / 2 + 6 / (k : ℝ)) - θ))) :=
      abs_stepShift_sub_le hHs hGd hhd hcd hGdb (eventClockStart D qs hm hJ θ hn hK e) h1
    rw [habs] at e1
    have e2 : (k : ℝ) / (27500 * ((m : ℝ) ^ 2 + (n : ℝ) ^ 2))
        * (2 * (u - (1250 * ((m : ℝ) ^ 2 + (n : ℝ) ^ 2) * (Real.pi / 2 + 6 / (k : ℝ)) - θ)))
        ≤ 2 / 11 := by
      rw [← m1]
      exact mul_le_mul_of_nonneg_left (by linarith) (by positivity)
    have e3 := abs_le.1 e1
    have e4 := b3
    exact ⟨b2.trans (dm _ u ht2 h1 h2), by linarith [e3.2]⟩
  have gA : ∀ u, 0 ≤ u →
      u ≤ (1250 * ((m : ℝ) ^ 2 + (n : ℝ) ^ 2) * (Real.pi / 2 - 1 / (k : ℝ)) - θ) →
      arcWindow (1 / 6) (7 / 30) (1 / 6)
        (1 / 12 + stepShift hHs hGd hhd hcd (eventClockStart D qs hm hJ θ hn hK e) u) = 1 :=
    fun u h1 h2 => by
      obtain ⟨p, q⟩ := dA u h1 h2
      exact arcWindow_eq_one (by norm_num) (by norm_num) (by norm_num)
        (by rw [abs_le]; constructor <;> linarith)
  have gB : ∀ u, (1250 * ((m : ℝ) ^ 2 + (n : ℝ) ^ 2) * (Real.pi / 2 + 6 / (k : ℝ)) - θ) ≤ u →
      u ≤ (1250 * ((m : ℝ) ^ 2 + (n : ℝ) ^ 2) * (Real.pi / 2 + 8 / (k : ℝ)) - θ) →
      arcWindow (1 / 6) (7 / 30) (1 / 6)
        (1 / 12 + stepShift hHs hGd hhd hcd (eventClockStart D qs hm hJ θ hn hK e) u) = 0 :=
    fun u h1 h2 => by
      obtain ⟨p, q⟩ := dB u h1 h2
      have hnn : 0 ≤ 1 / 12
          + stepShift hHs hGd hhd hcd (eventClockStart D qs hm hJ θ hn hK e) u - 1 / 6 := by
        linarith
      exact arcWindow_eq_zero (by norm_num) (by norm_num) (by norm_num)
        (by rw [abs_of_nonneg hnn]; linarith) (by rw [abs_of_nonneg hnn]; linarith)
  have hopen2 : ∀ t, 0 ≤ t →
      t ≤ (1250 * ((m : ℝ) ^ 2 + (n : ℝ) ^ 2) * (Real.pi / 2 - 1 / (k : ℝ)) - θ) →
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
  have hclosed2 : ∀ s t,
      (1250 * ((m : ℝ) ^ 2 + (n : ℝ) ^ 2) * (Real.pi / 2 + 6 / (k : ℝ)) - θ) ≤ s →
      s ≤ t → t ≤ (1250 * ((m : ℝ) ^ 2 + (n : ℝ) ^ 2) * (Real.pi / 2 + 8 / (k : ℝ)) - θ) →
      |stampShift hHs hGd hKc hhd hcd hhc hcc hw hcw (eventOneRunStart D qs hm hJ θ hn hK e) t
        - stampShift hHs hGd hKc hhd hcd hhc hcc hw hcw (eventOneRunStart D qs hm hJ θ hn hK e) s|
        ≤ 0 := fun s t h1 h2 h3 => by
    rw [E3 t, E3 s]
    refine (abs_gatedSineShift_sub_le hWc hρ0.le h2 (C := 0)
      fun u hu1 hu2 => ?_).trans (by rw [zero_mul, mul_zero])
    rw [gB u (h1.trans hu1) (hu2.trans h3)]
    norm_num
  obtain ⟨τ, bd, hτ1, hbd0, hbd2, hz1⟩ := exists_mem_stampArrivalStarts hHs hGd hKc hhd hcd
    hhc hcc hw hcw (eventClockStart D qs hm hJ θ hn hK e)
    (ψ := ((((1 / 12 : ℝ) : ℝ) : AddCircle (1 : ℝ)), (0 : AddCircle (1 : ℝ))))
    (scaledTrainF_lift_zero _) (r₀ := 1 / 12) ⟨by norm_num, by norm_num⟩ rfl hta hab
    (hmono.mono (Icc_subset_Icc_right hbc))
    (lt_of_le_of_lt b1 (by norm_num))
    (lt_of_lt_of_le (by norm_num) b2)
    (by linarith [(dB _ le_rfl hbc).2])
  have hz2 : (eventOneRunStart D qs hm hJ θ hn hK e)
      ∈ stampReadingStarts hHs hGd hKc hhd hcd hhc hcc hw hcw
        (eventOneRunStart D qs hm hJ θ hn hK e)
        (1250 * ((m : ℝ) ^ 2 + (n : ℝ) ^ 2) * (Real.pi / 2 + 8 / (k : ℝ)) - θ) (1 / 200)
        (101 / 100 * ((k : ℝ) / (1000 * ((m : ℝ) ^ 2 + (n : ℝ) ^ 2)))) (1 / 12) (1 / 200) :=
    mem_stampReadingStarts_self hHs hGd hKc hhd hcd hhc hcc hw hcw _ _ (by norm_num)
      (by
        show 2 * |hhc.deriv_periodic.lift (0 : AddCircle (1 : ℝ))| < _
        rw [hl', abs_neg, abs_of_pos (by positivity)]
        linarith)
      ⟨1 / 12, ⟨by norm_num, by norm_num⟩, rfl⟩
  refine ⟨_, (isOpen_stampArrivalStarts hHs hGd hKc hhd hcd hhc hcc hw hcw τ bd _).inter
    (isOpen_stampReadingStarts hHs hGd hKc hhd hcd hhc hcc hw hcw _ _ _ _ _ _), ⟨hz1, hz2⟩,
    fun z hz => ?_⟩
  have hcount := stamp_arrival_reading hHs hGd hKc hhd hcd hhc hcc hw hcw hWb hR
    (div_pos hρ0 hR) le_rfl (by norm_num : (0 : ℝ) ≤ 1 / 200)
    hτ1 hbd0 hbd2 hta hab hbc hopen2 hclosed2 hz.1 hz.2 (by norm_num) (by norm_num)
    (by rw [n2]; norm_num) (by rw [n2]; norm_num) (by norm_num)
  intro t h1 h2
  obtain ⟨c, hc, hbd⟩ := hcount t h1 h2
  refine ⟨c, hc, ?_⟩
  have eR : ((k : ℝ) / (250 * ((m : ℝ) ^ 2 + (n : ℝ) ^ 2)))
      * (1250 * ((m : ℝ) ^ 2 + (n : ℝ) ^ 2) * (Real.pi / 2 - 1 / (k : ℝ)) - θ)
      = ((k : ℝ) / (250 * ((m : ℝ) ^ 2 + (n : ℝ) ^ 2)))
        * (625 * Real.pi * ((m : ℝ) ^ 2 + (n : ℝ) ^ 2) - θ) - 5 := by
    rw [mul_sub, n8]
    ring
  rw [m2, eR] at hbd
  have hA := abs_le.1 hbd
  rw [abs_le]
  constructor <;> linarith [hA.1, hA.2]

set_option synthInstance.maxSize 1024 in
/-- ★★★ **A narrow meeting with a target that moves stops a clock's count at another
place, from a set of starts of positive measure.** The set of starts from which the
receiver's detector has counted `0` and then `1` at the two flow times of UD-285 and, at
every flow time of `[1250 (m² + n²)(π/2 + 6/k) − θ, 1250 (m² + n²)(π/2 + 8/k) − θ]`, the
stamp has counted a `c` with `|2π c − R (625π (m² + n²) − θ)| ≤ 62π`, all as facts of the
one run, has positive measure for the measure of the dynamics. -/
theorem released_narrowMeeting_measure_pos {J K D m n k : ℕ}
    (hD : ringAngle (J + 1) ((D : ℕ) : ZMod (J + 1)) = Real.pi / 2 + Real.pi / (k : ℝ))
    {g : ℝ} (hg : |g| ≤ 2)
    {T : Matrix (ZMod (K + 1)) (ZMod (K + 1)) ℂ} (hT : T.IsHermitian)
    (qs : GenArena (ZMod (K + 1))) (hk5 : 5 ≤ k) (hm : 0 < m)
    (hn : 0 < n) (hmk : 400 * k ^ 3 ≤ m) (hnk : 800 * k ^ 3 ≤ n)
    (hmn : 7 * (m ^ 2 + n ^ 2) ≤ 3 * k * n ^ 2) (hmn' : m ≤ n) (hJ : 640000 * m ^ 3 ≤ J + 1)
    (hK : 640000 * n ^ 3 ≤ K + 1) {θ : ℝ} (hθ0 : 0 ≤ θ)
    (hθ1 : θ ≤ 1250 * (m : ℝ) ^ 2 * (Real.pi / 2 - 1 / (k : ℝ)))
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
        ∀ t, (1250 * ((m : ℝ) ^ 2 + (n : ℝ) ^ 2) * (Real.pi / 2 + 6 / (k : ℝ)) - θ) ≤ t →
        t ≤ (1250 * ((m : ℝ) ^ 2 + (n : ℝ) ^ 2) * (Real.pi / 2 + 8 / (k : ℝ)) - θ) →
        ∃ c : ℕ, z ∈ compatibleSet (targetEventReadout T g m k hn hK
            (narrowMeetProj J (Real.pi / (k : ℝ))) e).semantics
              [TickReadout.startFact (1 : Fin 3)
                  (1250 * ((m : ℝ) ^ 2 + (n : ℝ) ^ 2) * (Real.pi / 2 - 1 / (k : ℝ)) - θ) 0,
                TickReadout.startFact (1 : Fin 3)
                  (1250 * ((m : ℝ) ^ 2 + (n : ℝ) ^ 2) * (Real.pi / 2 + 6 / (k : ℝ)) - θ) 1,
                TickReadout.startFact (2 : Fin 3) t c]
          ∧ |(c : ℝ) * (2 * Real.pi)
              - ((k : ℝ) / (250 * ((m : ℝ) ^ 2 + (n : ℝ) ^ 2)))
                * (625 * Real.pi * ((m : ℝ) ^ 2 + (n : ℝ) ^ 2) - θ)|
            ≤ 62 * Real.pi} := by
  obtain ⟨U, hU, hx, hsub⟩ :=
    released_narrowMeeting_open_starts hD hg hT qs hk5 hm hn hmk hnk hmn hmn' hJ hK hθ0 hθ1 e hloc
  have := isOpenPosMeasure_stampMeasure N
  exact (hU.measure_pos _ ⟨_, hx⟩).trans_le (measure_mono fun z hz' => hsub z hz')

set_option synthInstance.maxSize 1024 in
/-- ★★★ **A narrow meeting with a target that moves stops the count of a clock that hops,
with nothing assumed of the clock or of the target.** The statement of
`released_narrowMeeting_open_starts` for the clock of UD-299, which hops to its neighbours
with an amplitude `|h| ≤ 2` from the site `G` of its ring of `K + 1 = 4G` sites. That the
clock stays and that the target stays are both proved. -/
theorem released_narrowMeeting_stayingClock_open_starts {J K D m n k : ℕ}
    (hD : ringAngle (J + 1) ((D : ℕ) : ZMod (J + 1)) = Real.pi / 2 + Real.pi / (k : ℝ))
    {g : ℝ} (hg : |g| ≤ 2)
    {G : ℕ} (hK4 : K + 1 = 4 * G) {h : ℝ} (hh : |h| ≤ 2) (hk5 : 5 ≤ k) (hm : 0 < m)
    (hn : 0 < n) (hmk : 400 * k ^ 3 ≤ m) (hnk : 800 * k ^ 3 ≤ n)
    (hmn : 7 * (m ^ 2 + n ^ 2) ≤ 3 * k * n ^ 2) (hmn' : m ≤ n) (hJ : 640000 * m ^ 3 ≤ J + 1)
    (hK : 640000 * n ^ 3 ≤ K + 1) {θ : ℝ} (hθ0 : 0 ≤ θ)
    (hθ1 : θ ≤ 1250 * (m : ℝ) ^ 2 * (Real.pi / 2 - 1 / (k : ℝ)))
    (e : (((ZMod (J + 1) × Fin 2) × ZMod (J + 1)) × (ZMod (K + 1) × Fin 2)) × (ZMod (K + 1) × Fin 2)
      ≃ Fin (N + 1)) :
    ∃ U : Set (TriSigma N), IsOpen U
      ∧ (eventOneRunStart D (oneSiteRay ((G : ℕ) : ZMod (K + 1))) hm hJ θ hn hK e) ∈ U
      ∧ ∀ z ∈ U,
        ∀ t, (1250 * ((m : ℝ) ^ 2 + (n : ℝ) ^ 2) * (Real.pi / 2 + 6 / (k : ℝ)) - θ) ≤ t →
        t ≤ (1250 * ((m : ℝ) ^ 2 + (n : ℝ) ^ 2) * (Real.pi / 2 + 8 / (k : ℝ)) - θ) →
        ∃ c : ℕ, z ∈ compatibleSet (targetEventReadout (ringHopH (K + 1) h) g m k hn hK
            (narrowMeetProj J (Real.pi / (k : ℝ))) e).semantics
              [TickReadout.startFact (1 : Fin 3)
                  (1250 * ((m : ℝ) ^ 2 + (n : ℝ) ^ 2) * (Real.pi / 2 - 1 / (k : ℝ)) - θ) 0,
                TickReadout.startFact (1 : Fin 3)
                  (1250 * ((m : ℝ) ^ 2 + (n : ℝ) ^ 2) * (Real.pi / 2 + 6 / (k : ℝ)) - θ) 1,
                TickReadout.startFact (2 : Fin 3) t c]
          ∧ |(c : ℝ) * (2 * Real.pi)
              - ((k : ℝ) / (250 * ((m : ℝ) ^ 2 + (n : ℝ) ^ 2)))
                * (625 * Real.pi * ((m : ℝ) ^ 2 + (n : ℝ) ^ 2) - θ)|
            ≤ 62 * Real.pi :=
  released_narrowMeeting_open_starts hD hg (ringHopH_isHermitian (K
      + 1) h) _ hk5 hm hn hmk hnk hmn hmn' hJ hK hθ0 hθ1 e
    (fun u hu0 hu => clockLocalised_ringHop hK4 (by omega) h
      (ringHop_run_le hk5 hmn' hnk hK hh hθ0) u hu0 hu)

set_option synthInstance.maxSize 1024 in
/-- ★★★ **The same from a set of starts of positive measure.** The statement of
`released_narrowMeeting_measure_pos` for the clock of UD-299. -/
theorem released_narrowMeeting_stayingClock_measure_pos {J K D m n k : ℕ}
    (hD : ringAngle (J + 1) ((D : ℕ) : ZMod (J + 1)) = Real.pi / 2 + Real.pi / (k : ℝ))
    {g : ℝ} (hg : |g| ≤ 2)
    {G : ℕ} (hK4 : K + 1 = 4 * G) {h : ℝ} (hh : |h| ≤ 2) (hk5 : 5 ≤ k) (hm : 0 < m)
    (hn : 0 < n) (hmk : 400 * k ^ 3 ≤ m) (hnk : 800 * k ^ 3 ≤ n)
    (hmn : 7 * (m ^ 2 + n ^ 2) ≤ 3 * k * n ^ 2) (hmn' : m ≤ n) (hJ : 640000 * m ^ 3 ≤ J + 1)
    (hK : 640000 * n ^ 3 ≤ K + 1) {θ : ℝ} (hθ0 : 0 ≤ θ)
    (hθ1 : θ ≤ 1250 * (m : ℝ) ^ 2 * (Real.pi / 2 - 1 / (k : ℝ)))
    (e : (((ZMod (J + 1) × Fin 2) × ZMod (J + 1)) × (ZMod (K + 1) × Fin 2)) × (ZMod (K + 1) × Fin 2)
      ≃ Fin (N + 1)) :
    0 < ((echoVolume N).prod (volume : Measure KTorus))
      {z : TriSigma N |
        ∀ t, (1250 * ((m : ℝ) ^ 2 + (n : ℝ) ^ 2) * (Real.pi / 2 + 6 / (k : ℝ)) - θ) ≤ t →
        t ≤ (1250 * ((m : ℝ) ^ 2 + (n : ℝ) ^ 2) * (Real.pi / 2 + 8 / (k : ℝ)) - θ) →
        ∃ c : ℕ, z ∈ compatibleSet (targetEventReadout (ringHopH (K + 1) h) g m k hn hK
            (narrowMeetProj J (Real.pi / (k : ℝ))) e).semantics
              [TickReadout.startFact (1 : Fin 3)
                  (1250 * ((m : ℝ) ^ 2 + (n : ℝ) ^ 2) * (Real.pi / 2 - 1 / (k : ℝ)) - θ) 0,
                TickReadout.startFact (1 : Fin 3)
                  (1250 * ((m : ℝ) ^ 2 + (n : ℝ) ^ 2) * (Real.pi / 2 + 6 / (k : ℝ)) - θ) 1,
                TickReadout.startFact (2 : Fin 3) t c]
          ∧ |(c : ℝ) * (2 * Real.pi)
              - ((k : ℝ) / (250 * ((m : ℝ) ^ 2 + (n : ℝ) ^ 2)))
                * (625 * Real.pi * ((m : ℝ) ^ 2 + (n : ℝ) ^ 2) - θ)|
            ≤ 62 * Real.pi} :=
  released_narrowMeeting_measure_pos hD hg (ringHopH_isHermitian (K + 1) h) (oneSiteRay
      ((G : ℕ) : ZMod (K + 1))) hk5 hm hn hmk hnk hmn hmn'
    hJ hK hθ0 hθ1 e
    (fun u hu0 hu => clockLocalised_ringHop hK4 (by omega) h
      (ringHop_run_le hk5 hmn' hnk hK hh hθ0) u hu0 hu)

/-- ★★ **The displacement of a detector on any observable with the target out of reach.**
The arena of `released_narrowRegion_shift_bounds`: the target hops, the event pointer is on
the meeting projector of half-width `π/k`. The target starts on a site `D` whose angle `α`
has `α + π/k + 3/k ≤ 2π`, `(m² + n²)(π/2 + 6/k) ≤ m² (α − π/k − 3/k)` and
`α ≤ 3π/2 + π/k + 3/k`: through the whole run the event carrier is behind the target's
zone. Then the return carrier is not released, and the detector's displacement at the
second reading time is at most `ρ ε' t₂`. -/
theorem released_narrowAwayRegion_shift_le {J K D m n k : ℕ} (hk : 2 ≤ k) (hm : 0 < m) (hn : 0 < n)
    (hmk : 400 * k ^ 3 ≤ m) {g : ℝ} (hg : |g| ≤ 2) (hJ : 640000 * m ^ 3 ≤ J + 1)
    (hK : 640000 * n ^ 3 ≤ K + 1) {θ : ℝ} (hθ0 : 0 ≤ θ)
    (hθ1 : θ ≤ 1250 * (m : ℝ) ^ 2 * (Real.pi / 2 - 1 / (k : ℝ)))
    (hDa : ringAngle (J + 1) ((D : ℕ) : ZMod (J + 1)) + Real.pi / (k : ℝ) + 3 / (k : ℝ)
      ≤ 2 * Real.pi)
    (hDb : ((m : ℝ) ^ 2 + (n : ℝ) ^ 2) * (Real.pi / 2 + 6 / (k : ℝ))
      ≤ (m : ℝ) ^ 2 * (ringAngle (J + 1) ((D : ℕ) : ZMod (J + 1)) - Real.pi / (k : ℝ)
        - 3 / (k : ℝ)))
    (hDc : ringAngle (J + 1) ((D : ℕ) : ZMod (J + 1))
      ≤ 3 * Real.pi / 2 + Real.pi / (k : ℝ) + 3 / (k : ℝ))
    {Q : Matrix (ZMod (K + 1) × Fin 2) (ZMod (K + 1) × Fin 2) ℂ}
    (hQ1 : ∀ p : GenArena (ZMod (K + 1) × Fin 2), arenaObs Q p ≤ 1) {ε' : ℝ}
    (hQε : arenaObs Q (arenaKick (idxFreeU
        (diracHam_isHermitian (L := K + 1) (fineHop n (K + 1)) 3) 0)
      (chainRay (finePacket (L := K + 1) n 0) (finePacket_ne_zero hn hK))) ≤ ε') :
    returnDetectorShift ((eventTargetH_isHermitian J m g))
        (narrowMeetProj_isHermitian J (Real.pi / (k : ℝ)) :
          (narrowMeetProj J (Real.pi / (k : ℝ))).IsHermitian)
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
  have hH := (eventTargetH_isHermitian J m g)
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
  have hPh := narrowMeetProj_isHermitian J (Real.pi / (k : ℝ))
  have hobs0 : ∀ s, 0 ≤ s →
      s ≤ 1250 * ((m : ℝ) ^ 2 + (n : ℝ) ^ 2) * (Real.pi / 2 + 6 / (k : ℝ)) - θ →
      0 ≤ arenaObs (narrowMeetProj J (Real.pi / (k : ℝ)))
        (arenaKick (idxCarrierU hH hPh
          (scaledTrainF_periodic (1 / (15000 * ((m : ℝ) ^ 2 + (n : ℝ) ^ 2))))
          (0 : AddCircle (1 : ℝ)) s)
          (prodRay (chainRay (finePacket (L := J + 1) m θ) (finePacket_ne_zero_at hm hJ θ))
            (oneSiteRay ((D : ℕ) : ZMod (J + 1))))) := fun s _ _ =>
    arenaObs_coincProj_nonneg _ _ _ _
  have hD2' := mul_le_mul_of_nonneg_left hDb (by norm_num : (0 : ℝ) ≤ 1250)
  have hDc' : 1250 * (m : ℝ) ^ 2 * (ringAngle (J + 1) ((D : ℕ) : ZMod (J + 1))
      - Real.pi / (k : ℝ) - 3 / (k : ℝ)) ≤ 1875 * Real.pi * (m : ℝ) ^ 2 := by
    have a1 : 1250 * (m : ℝ) ^ 2 * (ringAngle (J + 1) ((D : ℕ) : ZMod (J + 1))
        - Real.pi / (k : ℝ) - 3 / (k : ℝ)) ≤ 1250 * (m : ℝ) ^ 2 * (3 * Real.pi / 2) :=
      mul_le_mul_of_nonneg_left (by linarith) (by positivity)
    linarith
  have hobsε : ∀ s, 0 ≤ s →
      s ≤ 1250 * ((m : ℝ) ^ 2 + (n : ℝ) ^ 2) * (Real.pi / 2 + 6 / (k : ℝ)) - θ →
      arenaObs (narrowMeetProj J (Real.pi / (k : ℝ)))
        (arenaKick (idxCarrierU hH hPh
          (scaledTrainF_periodic (1 / (15000 * ((m : ℝ) ^ 2 + (n : ℝ) ^ 2))))
          (0 : AddCircle (1 : ℝ)) s)
          (prodRay (chainRay (finePacket (L := J + 1) m θ) (finePacket_ne_zero_at hm hJ θ))
            (oneSiteRay ((D : ℕ) : ZMod (J + 1))))) ≤ 1 / (320 * (k : ℝ)) := fun s hs0 hs1 => by
    rw [idxCarrierU_of_lift_eq_zero _ _ _ (scaledTrainF_lift_zero _)]
    exact arenaObs_narrowMeet_away_le hk hm hJ hmk _ hg hθ0 hs0 (by linarith) hDa
      (by linarith)
  have hwin : -2 * (scaledTrainF_periodic
      (1 / (15000 * ((m : ℝ) ^ 2 + (n : ℝ) ^ 2)))).deriv_periodic.lift
      (0 : AddCircle (1 : ℝ)) * (1 / (320 * (k : ℝ))
        * (1250 * ((m : ℝ) ^ 2 + (n : ℝ) ^ 2) * (Real.pi / 2 + 6 / (k : ℝ)) - θ))
      ≤ (m : ℝ) ^ 2 / (375 * (k : ℝ) * ((m : ℝ) ^ 2 + (n : ℝ) ^ 2)) := by
    have hπ2 : Real.pi < 63 / 20 := by
      have := Real.pi_lt_d2
      norm_num at this ⊢
      linarith
    have hX : 1250 * ((m : ℝ) ^ 2 + (n : ℝ) ^ 2) * (Real.pi / 2 + 6 / (k : ℝ)) - θ
        ≤ 5907 * (m : ℝ) ^ 2 := by
      have a2 : 1875 * Real.pi * (m : ℝ) ^ 2 ≤ 1875 * (63 / 20) * (m : ℝ) ^ 2 :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hπ2.le (by norm_num)) ha.le
      linarith
    have e : 1 / (7500 * ((m : ℝ) ^ 2 + (n : ℝ) ^ 2)) * (1 / (320 * (k : ℝ))
        * (1250 * ((m : ℝ) ^ 2 + (n : ℝ) ^ 2) * (Real.pi / 2 + 6 / (k : ℝ)) - θ))
        = (1250 * ((m : ℝ) ^ 2 + (n : ℝ) ^ 2) * (Real.pi / 2 + 6 / (k : ℝ)) - θ)
          / (2400000 * (k : ℝ) * ((m : ℝ) ^ 2 + (n : ℝ) ^ 2)) := by
      field_simp
      ring
    rw [hκe, e, div_le_div_iff₀ (by positivity) (by positivity)]
    have h9 := mul_le_mul_of_nonneg_right hX
      (by positivity : (0 : ℝ) ≤ (k : ℝ) * ((m : ℝ) ^ 2 + (n : ℝ) ^ 2))
    nlinarith [mul_pos ha (mul_pos hk0 hS)]
  have b1 := released_detector_quiet_shift_le hH
    (narrowMeetProj_isHermitian J (Real.pi / (k : ℝ)) :
      (narrowMeetProj J (Real.pi / (k : ℝ))).IsHermitian) hHR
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
    (ε := 1 / (320 * (k : ℝ))) (ε' := ε') (sub_nonneg.2 (hθ1.trans hst))
    hobs0 hobsε hwin
    hQε
  rw [hρe] at b1
  exact b1

/-- **The displacement of the receiver's detector with the target out of reach**, the event
pointer on the narrow meeting projector: at most `1/100` at the second reading time. -/
theorem released_narrowAway_shift_le {J K D m n k : ℕ}
    {T : Matrix (ZMod (K + 1)) (ZMod (K + 1)) ℂ} (hT : T.IsHermitian)
    (qs : GenArena (ZMod (K + 1))) (hk5 : 5 ≤ k) (hm : 0 < m)
    (hn : 0 < n) (hnk : 800 * k ^ 3 ≤ n) (hmk : 400 * k ^ 3 ≤ m) {g : ℝ} (hg : |g| ≤ 2)
    (hJ : 640000 * m ^ 3 ≤ J + 1)
    (hK : 640000 * n ^ 3 ≤ K + 1) {θ : ℝ} (hθ0 : 0 ≤ θ)
    (hθ1 : θ ≤ 1250 * (m : ℝ) ^ 2 * (Real.pi / 2 - 1 / (k : ℝ)))
    (hDa : ringAngle (J + 1) ((D : ℕ) : ZMod (J + 1)) + Real.pi / (k : ℝ) + 3 / (k : ℝ)
      ≤ 2 * Real.pi)
    (hDb : ((m : ℝ) ^ 2 + (n : ℝ) ^ 2) * (Real.pi / 2 + 6 / (k : ℝ))
      ≤ (m : ℝ) ^ 2 * (ringAngle (J + 1) ((D : ℕ) : ZMod (J + 1)) - Real.pi / (k : ℝ)
        - 3 / (k : ℝ)))
    (hDc : ringAngle (J + 1) ((D : ℕ) : ZMod (J + 1))
      ≤ 3 * Real.pi / 2 + Real.pi / (k : ℝ) + 3 / (k : ℝ))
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
      (contMDiff_coupledEnergy (Matrix.reindex e e (((eventTargetH J m g)
            ⊗ₖ (1 : Matrix (ZMod (K + 1) × Fin 2) (ZMod (K + 1) × Fin 2) ℂ)
          + (1 : Matrix ((ZMod (J + 1) × Fin 2) × ZMod (J + 1)) ((ZMod (J + 1) × Fin 2) × ZMod
              (J + 1)) ℂ)
            ⊗ₖ hopClockH T ((k : ℝ) / (250 * ((m : ℝ) ^ 2 + (n : ℝ) ^ 2))))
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
  have hH' := (eventTargetH_isHermitian J m g)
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
  have hPh : (narrowMeetProj J (Real.pi / (k : ℝ))).IsHermitian :=
    narrowMeetProj_isHermitian J (Real.pi / (k : ℝ))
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
        (contMDiff_coupledEnergy (Matrix.reindex e e (((eventTargetH J m g)
              ⊗ₖ (1 : Matrix (ZMod (K + 1) × Fin 2) (ZMod (K + 1) × Fin 2) ℂ)
            + (1 : Matrix ((ZMod (J + 1) × Fin 2) × ZMod (J + 1)) ((ZMod (J + 1) × Fin 2) × ZMod
                (J + 1)) ℂ)
              ⊗ₖ hopClockH T ((k : ℝ) / (250 * ((m : ℝ) ^ 2 + (n : ℝ) ^ 2))))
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
          (contMDiff_sectorEnergy (contMDiff_schrodingerHamiltonian (m := ∞)
        (Matrix.reindex e e (meetProj ((ZMod (J + 1) × Fin 2) × ZMod (J + 1)) K (14 / (k : ℝ))))))
          (scaledTrainF_periodic ((k : ℝ) / (27500 * ((m : ℝ) ^ 2 + (n : ℝ) ^ 2))))
          (contDiff_scaledTrainF ((k : ℝ) / (27500 * ((m : ℝ) ^ 2 + (n : ℝ) ^ 2))))
          (eventClockStart D qs hm hJ θ hn hK e)
          t
      ∧ stepShift
          (contMDiff_add_const_smul
        (contMDiff_coupledEnergy (Matrix.reindex e e (((eventTargetH J m g)
              ⊗ₖ (1 : Matrix (ZMod (K + 1) × Fin 2) (ZMod (K + 1) × Fin 2) ℂ)
            + (1 : Matrix ((ZMod (J + 1) × Fin 2) × ZMod (J + 1)) ((ZMod (J + 1) × Fin 2) × ZMod
                (J + 1)) ℂ)
              ⊗ₖ hopClockH T ((k : ℝ) / (250 * ((m : ℝ) ^ 2 + (n : ℝ) ^ 2))))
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
  have u1 := released_narrowAwayRegion_shift_le (D := D) hk hm hn hmk hg hJ hK hθ0 hθ1 hDa hDb hDc
    (Q := (regionProj (aheadArc (K + 1) (Real.pi / 2 - 1 / (2 * (k : ℝ))) (15 / (k : ℝ)))))
    (arenaObs_regionProj_le_one _) (ε' := 1 / (200 * (k : ℝ)))
    (arenaObs_outerArc_finePacket_le hn hK hk5 hnk le_rfl
      (mul_nonneg (by positivity) (by linarith)))
  have s1 := (hsand _ ht2 le_rfl).2
  have a1 : stepShift
        (contMDiff_add_const_smul
      (contMDiff_coupledEnergy (Matrix.reindex e e (((eventTargetH J m g)
            ⊗ₖ (1 : Matrix (ZMod (K + 1) × Fin 2) (ZMod (K + 1) × Fin 2) ℂ)
          + (1 : Matrix ((ZMod (J + 1) × Fin 2) × ZMod (J + 1)) ((ZMod (J + 1) × Fin 2) × ZMod
              (J + 1)) ℂ)
            ⊗ₖ hopClockH T ((k : ℝ) / (250 * ((m : ℝ) ^ 2 + (n : ℝ) ^ 2))))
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
/-- ★★★ **A target out of reach stops no clock, on an open set of starts.** The arena and
the energy of `released_narrowMeeting_open_starts`: the target hops with an amplitude
`|g| ≤ 2` and the event pointer is coupled to the meeting projector of half-width `π/k`.
The target starts on a site `D` out of the event carrier's reach for the run: with `α` its
angle, `α + π/k + 3/k ≤ 2π`, `(m² + n²)(π/2 + 6/k) ≤ m² (α − π/k − 3/k)` and
`α ≤ 3π/2 + π/k + 3/k`. For `k ≥ 5`, `m ≥ 400 k³`, `n ≥ 800 k³`, a clock that stays where it
is and every start `θ` of UD-289: there is an open set of starts of the whole arena,
containing the prepared start, such that from each of its starts, at every flow time `t` of
`[0, 1250 (m² + n²)(π/2 + 6/k) − θ]`, there is a number `c` for which "the detector has
counted `0` at `1250 (m² + n²)(π/2 + 6/k) − θ`" and "the stamp has counted `c` at `t`" are
recorded facts of the one run, and `|2π c − R t| ≤ 2π`, `R = k/(250 (m² + n²))`. -/
theorem released_narrowAway_open_starts {J K D m n k : ℕ}
    {T : Matrix (ZMod (K + 1)) (ZMod (K + 1)) ℂ} (hT : T.IsHermitian)
    (qs : GenArena (ZMod (K + 1))) (hk5 : 5 ≤ k) (hm : 0 < m)
    (hn : 0 < n) (hnk : 800 * k ^ 3 ≤ n) (hmk : 400 * k ^ 3 ≤ m) {g : ℝ} (hg : |g| ≤ 2)
    (hmn : 7 * (m ^ 2 + n ^ 2) ≤ 3 * k * n ^ 2) (hJ : 640000 * m ^ 3 ≤ J + 1)
    (hK : 640000 * n ^ 3 ≤ K + 1) {θ : ℝ} (hθ0 : 0 ≤ θ)
    (hθ1 : θ ≤ 1250 * (m : ℝ) ^ 2 * (Real.pi / 2 - 1 / (k : ℝ)))
    (hDa : ringAngle (J + 1) ((D : ℕ) : ZMod (J + 1)) + Real.pi / (k : ℝ) + 3 / (k : ℝ)
      ≤ 2 * Real.pi)
    (hDb : ((m : ℝ) ^ 2 + (n : ℝ) ^ 2) * (Real.pi / 2 + 6 / (k : ℝ))
      ≤ (m : ℝ) ^ 2 * (ringAngle (J + 1) ((D : ℕ) : ZMod (J + 1)) - Real.pi / (k : ℝ)
        - 3 / (k : ℝ)))
    (hDc : ringAngle (J + 1) ((D : ℕ) : ZMod (J + 1))
      ≤ 3 * Real.pi / 2 + Real.pi / (k : ℝ) + 3 / (k : ℝ))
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
        ∃ c : ℕ, z ∈ compatibleSet (targetEventReadout T g m k hn hK
            (narrowMeetProj J (Real.pi / (k : ℝ))) e).semantics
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
  have hH' := (eventTargetH_isHermitian J m g)
  have hPh : (narrowMeetProj J (Real.pi / (k : ℝ))).IsHermitian :=
    narrowMeetProj_isHermitian J (Real.pi / (k : ℝ))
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
      (contMDiff_coupledEnergy (Matrix.reindex e e (((eventTargetH J m g)
            ⊗ₖ (1 : Matrix (ZMod (K + 1) × Fin 2) (ZMod (K + 1) × Fin 2) ℂ)
          + (1 : Matrix ((ZMod (J + 1) × Fin 2) × ZMod (J + 1)) ((ZMod (J + 1) × Fin 2) × ZMod
              (J + 1)) ℂ)
            ⊗ₖ hopClockH T ((k : ℝ) / (250 * ((m : ℝ) ^ 2 + (n : ℝ) ^ 2))))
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
  have d1 := released_narrowAway_shift_le (D := D) hT qs hk5 hm hn hnk hmk hg hJ hK hθ0 hθ1 hDa hDb
    hDc e hloc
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
/-- ★★★ **A target out of reach stops no clock, from a set of starts of positive
measure.** With the event pointer on the narrow meeting projector and the target out of the
event carrier's reach: the set of starts from which the detector has counted `0` at
`1250 (m² + n²)(π/2 + 6/k) − θ` and, at every flow time `t` up to it, the stamp has counted
a `c` with `|2π c − R t| ≤ 2π`, as facts of the one run, has positive measure for the
measure of the dynamics. -/
theorem released_narrowAway_measure_pos {J K D m n k : ℕ}
    {T : Matrix (ZMod (K + 1)) (ZMod (K + 1)) ℂ} (hT : T.IsHermitian)
    (qs : GenArena (ZMod (K + 1))) (hk5 : 5 ≤ k) (hm : 0 < m)
    (hn : 0 < n) (hnk : 800 * k ^ 3 ≤ n) (hmk : 400 * k ^ 3 ≤ m) {g : ℝ} (hg : |g| ≤ 2)
    (hmn : 7 * (m ^ 2 + n ^ 2) ≤ 3 * k * n ^ 2) (hJ : 640000 * m ^ 3 ≤ J + 1)
    (hK : 640000 * n ^ 3 ≤ K + 1) {θ : ℝ} (hθ0 : 0 ≤ θ)
    (hθ1 : θ ≤ 1250 * (m : ℝ) ^ 2 * (Real.pi / 2 - 1 / (k : ℝ)))
    (hDa : ringAngle (J + 1) ((D : ℕ) : ZMod (J + 1)) + Real.pi / (k : ℝ) + 3 / (k : ℝ)
      ≤ 2 * Real.pi)
    (hDb : ((m : ℝ) ^ 2 + (n : ℝ) ^ 2) * (Real.pi / 2 + 6 / (k : ℝ))
      ≤ (m : ℝ) ^ 2 * (ringAngle (J + 1) ((D : ℕ) : ZMod (J + 1)) - Real.pi / (k : ℝ)
        - 3 / (k : ℝ)))
    (hDc : ringAngle (J + 1) ((D : ℕ) : ZMod (J + 1))
      ≤ 3 * Real.pi / 2 + Real.pi / (k : ℝ) + 3 / (k : ℝ))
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
        ∃ c : ℕ, z ∈ compatibleSet (targetEventReadout T g m k hn hK
            (narrowMeetProj J (Real.pi / (k : ℝ))) e).semantics
              [TickReadout.startFact (1 : Fin 3)
                  (1250 * ((m : ℝ) ^ 2 + (n : ℝ) ^ 2) * (Real.pi / 2 + 6 / (k : ℝ)) - θ) 0,
                TickReadout.startFact (2 : Fin 3) t c]
          ∧ |(c : ℝ) * (2 * Real.pi)
              - ((k : ℝ) / (250 * ((m : ℝ) ^ 2 + (n : ℝ) ^ 2))) * t|
            ≤ 2 * Real.pi} := by
  obtain ⟨U, hU, hx, hsub⟩ :=
    released_narrowAway_open_starts (D := D) hT qs hk5 hm hn hnk hmk hg hmn hJ hK hθ0
      hθ1 hDa hDb hDc e hloc
  have := isOpenPosMeasure_stampMeasure N
  exact (hU.measure_pos _ ⟨_, hx⟩).trans_le (measure_mono fun z hz' => hsub z hz')

set_option synthInstance.maxSize 1024 in
/-- ★★★ **A target out of reach stops no clock, with nothing assumed of the clock or of
the target.** The statement of `released_narrowAway_open_starts` for the clock of UD-299. It
takes `m ≤ n`. -/
theorem released_narrowAway_stayingClock_open_starts {J K D m n k : ℕ}
    {G : ℕ} (hK4 : K + 1 = 4 * G) {h : ℝ} (hh : |h| ≤ 2) (hk5 : 5 ≤ k) (hm : 0 < m)
    (hn : 0 < n) (hnk : 800 * k ^ 3 ≤ n) (hmk : 400 * k ^ 3 ≤ m) {g : ℝ} (hg : |g| ≤ 2)
    (hmn' : m ≤ n)
    (hmn : 7 * (m ^ 2 + n ^ 2) ≤ 3 * k * n ^ 2) (hJ : 640000 * m ^ 3 ≤ J + 1)
    (hK : 640000 * n ^ 3 ≤ K + 1) {θ : ℝ} (hθ0 : 0 ≤ θ)
    (hθ1 : θ ≤ 1250 * (m : ℝ) ^ 2 * (Real.pi / 2 - 1 / (k : ℝ)))
    (hDa : ringAngle (J + 1) ((D : ℕ) : ZMod (J + 1)) + Real.pi / (k : ℝ) + 3 / (k : ℝ)
      ≤ 2 * Real.pi)
    (hDb : ((m : ℝ) ^ 2 + (n : ℝ) ^ 2) * (Real.pi / 2 + 6 / (k : ℝ))
      ≤ (m : ℝ) ^ 2 * (ringAngle (J + 1) ((D : ℕ) : ZMod (J + 1)) - Real.pi / (k : ℝ)
        - 3 / (k : ℝ)))
    (hDc : ringAngle (J + 1) ((D : ℕ) : ZMod (J + 1))
      ≤ 3 * Real.pi / 2 + Real.pi / (k : ℝ) + 3 / (k : ℝ))
    (e : (((ZMod (J + 1) × Fin 2) × ZMod (J + 1)) × (ZMod (K + 1) × Fin 2)) × (ZMod (K + 1) × Fin 2)
      ≃ Fin (N + 1)) :
    ∃ U : Set (TriSigma N), IsOpen U
      ∧ (eventOneRunStart D (oneSiteRay ((G : ℕ) : ZMod (K + 1))) hm hJ θ hn hK e) ∈ U
      ∧ ∀ z ∈ U,
        ∀ t, 0 ≤ t →
        t ≤ (1250 * ((m : ℝ) ^ 2 + (n : ℝ) ^ 2) * (Real.pi / 2 + 6 / (k : ℝ)) - θ) →
        ∃ c : ℕ, z ∈ compatibleSet (targetEventReadout (ringHopH (K + 1) h) g m k hn hK
            (narrowMeetProj J (Real.pi / (k : ℝ))) e).semantics
              [TickReadout.startFact (1 : Fin 3)
                  (1250 * ((m : ℝ) ^ 2 + (n : ℝ) ^ 2) * (Real.pi / 2 + 6 / (k : ℝ)) - θ) 0,
                TickReadout.startFact (2 : Fin 3) t c]
          ∧ |(c : ℝ) * (2 * Real.pi)
              - ((k : ℝ) / (250 * ((m : ℝ) ^ 2 + (n : ℝ) ^ 2))) * t|
            ≤ 2 * Real.pi :=
  released_narrowAway_open_starts (D := D) (ringHopH_isHermitian (K
      + 1) h) _ hk5 hm hn hnk hmk hg hmn hJ hK hθ0 hθ1
    hDa hDb hDc e
    (fun u hu0 hu => clockLocalised_ringHop hK4 (by omega) h
      (ringHop_run_le hk5 hmn' hnk hK hh hθ0) u hu0 hu)

set_option synthInstance.maxSize 1024 in
/-- ★★★ **A target out of reach stops no clock, from a set of starts of positive
measure, with nothing assumed of the clock or of the target.** The statement of
`released_narrowAway_measure_pos` for the clock of UD-299. It takes `m ≤ n`. -/
theorem released_narrowAway_stayingClock_measure_pos {J K D m n k : ℕ}
    {G : ℕ} (hK4 : K + 1 = 4 * G) {h : ℝ} (hh : |h| ≤ 2) (hk5 : 5 ≤ k) (hm : 0 < m)
    (hn : 0 < n) (hnk : 800 * k ^ 3 ≤ n) (hmk : 400 * k ^ 3 ≤ m) {g : ℝ} (hg : |g| ≤ 2)
    (hmn' : m ≤ n)
    (hmn : 7 * (m ^ 2 + n ^ 2) ≤ 3 * k * n ^ 2) (hJ : 640000 * m ^ 3 ≤ J + 1)
    (hK : 640000 * n ^ 3 ≤ K + 1) {θ : ℝ} (hθ0 : 0 ≤ θ)
    (hθ1 : θ ≤ 1250 * (m : ℝ) ^ 2 * (Real.pi / 2 - 1 / (k : ℝ)))
    (hDa : ringAngle (J + 1) ((D : ℕ) : ZMod (J + 1)) + Real.pi / (k : ℝ) + 3 / (k : ℝ)
      ≤ 2 * Real.pi)
    (hDb : ((m : ℝ) ^ 2 + (n : ℝ) ^ 2) * (Real.pi / 2 + 6 / (k : ℝ))
      ≤ (m : ℝ) ^ 2 * (ringAngle (J + 1) ((D : ℕ) : ZMod (J + 1)) - Real.pi / (k : ℝ)
        - 3 / (k : ℝ)))
    (hDc : ringAngle (J + 1) ((D : ℕ) : ZMod (J + 1))
      ≤ 3 * Real.pi / 2 + Real.pi / (k : ℝ) + 3 / (k : ℝ))
    (e : (((ZMod (J + 1) × Fin 2) × ZMod (J + 1)) × (ZMod (K + 1) × Fin 2)) × (ZMod (K + 1) × Fin 2)
      ≃ Fin (N + 1)) :
    0 < ((echoVolume N).prod (volume : Measure KTorus))
      {z : TriSigma N |
        ∀ t, 0 ≤ t →
        t ≤ (1250 * ((m : ℝ) ^ 2 + (n : ℝ) ^ 2) * (Real.pi / 2 + 6 / (k : ℝ)) - θ) →
        ∃ c : ℕ, z ∈ compatibleSet (targetEventReadout (ringHopH (K + 1) h) g m k hn hK
            (narrowMeetProj J (Real.pi / (k : ℝ))) e).semantics
              [TickReadout.startFact (1 : Fin 3)
                  (1250 * ((m : ℝ) ^ 2 + (n : ℝ) ^ 2) * (Real.pi / 2 + 6 / (k : ℝ)) - θ) 0,
                TickReadout.startFact (2 : Fin 3) t c]
          ∧ |(c : ℝ) * (2 * Real.pi)
              - ((k : ℝ) / (250 * ((m : ℝ) ^ 2 + (n : ℝ) ^ 2))) * t|
            ≤ 2 * Real.pi} :=
  released_narrowAway_measure_pos (D := D) (ringHopH_isHermitian (K + 1) h) (oneSiteRay
      ((G : ℕ) : ZMod (K + 1))) hk5 hm hn hnk hmk hg hmn hJ hK
    hθ0 hθ1 hDa hDb hDc e
    (fun u hu0 hu => clockLocalised_ringHop hK4 (by omega) h
      (ringHop_run_le hk5 hmn' hnk hK hh hθ0) u hu0 hu)

end Instance

/-! ### The hypotheses on the two targets can be met -/

section Example

/-- On a ring of `4kG` sites the site `(k + 2) G` is at the angle `π/2 + π/k`: a target for
the meeting. -/
theorem ringAngle_narrowTarget {J G k : ℕ} (hk : 2 ≤ k) (hJ4 : J + 1 = 4 * k * G) :
    ringAngle (J + 1) ((((k + 2) * G : ℕ) : ℕ) : ZMod (J + 1))
      = Real.pi / 2 + Real.pi / (k : ℝ) := by
  have hG : 0 < G := Nat.pos_of_ne_zero (by
    rintro rfl
    simp at hJ4)
  have hk0 : (0 : ℝ) < k := by exact_mod_cast (by omega : 0 < k)
  have hG0 : (0 : ℝ) < G := by exact_mod_cast hG
  have hLr : ((J + 1 : ℕ) : ℝ) = 4 * k * G := by exact_mod_cast hJ4
  have hlt : (k + 2) * G < J + 1 := by
    rw [hJ4]
    exact mul_lt_mul_of_pos_right (by omega) hG
  unfold ringAngle
  rw [ZMod.val_natCast_of_lt hlt, hLr]
  push_cast
  field_simp
  ring

/-- On a ring of `4kG` sites the site `3kG` is at the angle `3π/2`. -/
theorem ringAngle_three_quarters {J G k : ℕ} (hk : 2 ≤ k) (hJ4 : J + 1 = 4 * k * G) :
    ringAngle (J + 1) (((3 * k * G : ℕ) : ℕ) : ZMod (J + 1)) = 3 * Real.pi / 2 := by
  have hG : 0 < G := Nat.pos_of_ne_zero (by
    rintro rfl
    simp at hJ4)
  have hk0 : (0 : ℝ) < k := by exact_mod_cast (by omega : 0 < k)
  have hG0 : (0 : ℝ) < G := by exact_mod_cast hG
  have hLr : ((J + 1 : ℕ) : ℝ) = 4 * k * G := by exact_mod_cast hJ4
  have hlt : 3 * k * G < J + 1 := by
    rw [hJ4]
    exact mul_lt_mul_of_pos_right (by omega) hG
  unfold ringAngle
  rw [ZMod.val_natCast_of_lt hlt, hLr]
  push_cast
  field_simp
  ring

/-- **The three hypotheses on a target out of reach hold for a target at the angle `3π/2`**,
with equal carriers `m = n` and `k ≥ 12`, for every start. So for these numbers the arrival
and the control hold on one ring, for the same starts. -/
theorem narrowAway_hypotheses_of_three_quarters {m k : ℕ} (hk : 12 ≤ k) {α : ℝ}
    (hα : α = 3 * Real.pi / 2) :
    α + Real.pi / (k : ℝ) + 3 / (k : ℝ) ≤ 2 * Real.pi
      ∧ ((m : ℝ) ^ 2 + (m : ℝ) ^ 2) * (Real.pi / 2 + 6 / (k : ℝ))
        ≤ (m : ℝ) ^ 2 * (α - Real.pi / (k : ℝ) - 3 / (k : ℝ))
      ∧ α ≤ 3 * Real.pi / 2 + Real.pi / (k : ℝ) + 3 / (k : ℝ) := by
  have hkr : (12 : ℝ) ≤ k := by exact_mod_cast hk
  have hk0 : (0 : ℝ) < k := by linarith
  have hπ := Real.pi_gt_d2
  have hπ2 : Real.pi < 63 / 20 := by
    have := Real.pi_lt_d2
    norm_num at this ⊢
    linarith
  have hm2 : (0 : ℝ) ≤ (m : ℝ) ^ 2 := by positivity
  have hx0 : (0 : ℝ) < 1 / (k : ℝ) := by positivity
  have h1k : (1 : ℝ) / (k : ℝ) ≤ 1 / 12 := one_div_le_one_div_of_le (by norm_num) hkr
  have eπ : Real.pi / (k : ℝ) = Real.pi * (1 / (k : ℝ)) := by ring
  have e3 : (3 : ℝ) / (k : ℝ) = 3 * (1 / (k : ℝ)) := by ring
  have e6 : (6 : ℝ) / (k : ℝ) = 6 * (1 / (k : ℝ)) := by ring
  have hpx : Real.pi * (1 / (k : ℝ)) ≤ 63 / 20 * (1 / (k : ℝ)) :=
    mul_le_mul_of_nonneg_right hπ2.le hx0.le
  have hpx0 : 0 ≤ Real.pi * (1 / (k : ℝ)) := by positivity
  subst hα
  rw [eπ, e3, e6]
  refine ⟨by linarith, ?_, by linarith⟩
  have e : ((m : ℝ) ^ 2 + (m : ℝ) ^ 2) * (Real.pi / 2 + 6 * (1 / (k : ℝ)))
      = (m : ℝ) ^ 2 * (Real.pi + 12 * (1 / (k : ℝ))) := by ring
  rw [e]
  exact mul_le_mul_of_nonneg_left (by linarith) hm2

end Example

end CSD.RecordLayer

end
