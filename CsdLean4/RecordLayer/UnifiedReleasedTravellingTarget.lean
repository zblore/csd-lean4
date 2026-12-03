/-
Copyright (c) 2026 Zayn Blore. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zayn Blore
-/
module

public import CsdLean4.RecordLayer.UnifiedReleasedNarrowMeeting

/-!
# The released return: a target that travels, and its speed from two stopped counts

**Category:** 7-SigmaLayer (the record layer). BACKLOG #437 (obligations UO-26 and UO-28; links
L2 and L3 of the skeleton, `specs/unified-record-spacetime-plan.md` §9.4, conditions R1 and R7;
route (γ8q) of the task plans, first part; contract UD-306; on UA-18 (c′)).

In UD-301 the target of the event carrier hops with a small amplitude and is shown to stay
on its site. Here **the target is a packet as light as a carrier and it travels**: the fine
packet of index `p` on the event carrier's ring, moving in the same sense at `m²/p²` of the
event carrier's speed. The event carrier catches it. Where and when depends on the target's
speed, and the count that the arrival's record stops says when.

**How.** The meeting projector names no site: it is "the event carrier is within the angle
`π/k` of the target" (`moverMeetProj`, the coincidence projector of UA-18 (c′)). On a product
ray it reads between the event carrier's occupancies of two arcs about any angle `β`, up to
the target's weight outside its own arc about `β` (`arenaObs_moverMeetProj_le`,
`le_arenaObs_moverMeetProj`). Take `β` the target packet's own centre at that flow time. The
event carrier's angle less the target's is then the angle of one carrier of the **closing
index** `A`, `1/A = 1/m² − 1/p²`, approaching a target at rest (`mover_relative_angle`). So
every time of UD-301 holds with `A` in place of `m²`, and the instance is UD-301's with the
energy, the projector, the target's ray and those times replaced.

* `ringArcAt`, `moverMeetProj`, `moverMeetProj_isHermitian`, `eventMoverH`,
  `eventMoverH_isHermitian`, ★★ `arenaKick_eventMoverH_prodRay`,
  ★★ `arenaObs_moverMeetProj_le`, ★★ `le_arenaObs_moverMeetProj`;
* ★★ `arenaObs_ringArcAt_finePacket_mul_le`,
  ★★ `one_sub_arenaObs_ringArcAt_finePacket_mul_le` — the fine packet's occupancy of an arc
  about any angle;
* `closingIndex`, `moverStart`, `closing_bounds`, `closingIndex_spec`,
  ★ `mover_relative_angle`, `mover_numbers`;
* ★★★ `arenaObs_moverMeet_run_le`, ★★★ `le_arenaObs_moverMeet_run` — the meeting's reading
  before the event carrier reaches the target, and while it is with it;
* `ringHop_run_le_real`, `moverClockStart`, `moverOneRunStart`, `moverEventReadout`;
  ★★ `released_moverRegion_shift_bounds`, ★★ `released_travellingTarget_shift_bounds`;
* ★★★ `released_travellingTarget_open_starts`, ★★★ `released_travellingTarget_measure_pos`,
  ★★★ `released_travellingTarget_stayingClock_open_starts`,
  ★★★ `released_travellingTarget_stayingClock_measure_pos` — UD-301 for the target that
  travels, the closing index a real number of the statement;
* `closingIndex_div_sq`, `abs_one_sub_inv_sub_le`, `abs_phase_diff_le`,
  ★★ `travellingTarget_velocity_read`, `travellingTarget_velocity_read_of_sep`,
  `travellingTarget_example`;
* ★★★ `released_travellingTarget_reading` — **the stopped count locates the meeting with a
  target that travels**: `|2π c − R (625π (A + n²) − (A/m²) θc)| ≤ 62π`, from an open set of
  starts of positive measure;
* ★★★ `released_travellingTarget_velocity_read` — **the target's speed over the event
  carrier's, from two stopped counts**: for two starts of one arena that differ by the
  advance `θ₂ − θ₁` of the event carrier, `|(c₁ − c₂) 2π − R (A/m²)(θ₂ − θ₁)| ≤ 124π`, and
  `1 − R (θ₂ − θ₁)/((c₁ − c₂) 2π)` is within `248π/(R (θ₂ − θ₁))` of `m²/p²`.

## Honest scope

⚠️ **This is not radar, and it does not replace the `3/5` of UD-303 and UD-304.** The return
carrier starts from one fixed place of its own ring whatever the place of the meeting, so
the stopped count is the meeting's time plus a constant. The reading is "a later emission is
met later by `1/(1 − v/u)`", `u` the event carrier's speed, and not a round trip from the
target. The speed is read as a fraction of the event carrier's speed, which is a number of
the arena and is not a limiting speed (UO-32).

⚠️ **The target has no clock.** It is a packet with a place and a speed. The clock whose
count is stopped is at rest at the receiver, and its rate does not depend on motion. UA-12's
device with momentum is not in this arena, and no dilation is stated.

⚠️ **Two runs, and the difference of the emissions is supplied.** The two counts are facts
of two runs of one arena from two sets of starts. `θ₂ − θ₁` is the difference of the event
carrier's prepared advances (UA-4), not a reading, and `R` is the clock's rate, a number of
the arena. Only `c₁` and `c₂` are read.

⚠️ **The preparation knows the closing index.** The pointers' strengths, the clock's rate
and the reading times are set with `A`, as UD-301 sets them with `m²`. So the experimenter
who reads at the stated times already has the target's speed; what the theorem adds is that
the two counts hold it.

⚠️ **`p ≥ 2m`**: the target moves at no more than a quarter of the event carrier's speed, so
that both packets stay within the three quarters of a turn their bounds cover. The target
travels up to `π/6` of the ring before the meeting.

⚠️ **The separation needs many ticks.** The second statement asks `R (θ₂ − θ₁) ≥ 248π`; the
widest difference of emissions gives less than `5πk/4`, so `k` is in the hundreds
(`travellingTarget_example`: `k ≥ 300` for the indices `6j`, `12j`, `7j`).

⚠️ **No control with this energy.** The run with the target out of reach (UD-301's control)
is not restated here.

⚠️ **Everything else as UD-301**: the meeting is `π/k` wide and not a contact; `m ≥ 400 k³`;
the event pointer is a gate and is not read; a count held on a short window; the open sets
have no size; positive measure is for the symplectic volume times Haar; flow times supplied.

No new assumption. The target is a second carrier of the event carrier's ring under UA-8 and
UA-17 (c), and the event pointer's term is UA-18 (c′), which the author has not confirmed. A
note under UA-18 (c′) records that the target is now a carrier, for the author to confirm or
strike.

References: `specs/BACKLOG.md` #437; `specs/unified-record-spacetime-plan.md` (UA-4, UA-8,
UA-12, UA-17, UA-18 (c′), UA-20, UA-22, UO-26, UO-28, UO-32, UD-298, UD-299, UD-301, UD-303,
UD-304, UD-305, UD-306; §9.4, R1, R7); `specs/unified-records-spacetime-task-plans.md` (§9,
routes (γ8q), (γ9b)); `RecordLayer/UnifiedCoincidence.lean` (`coincProj`);
`RecordLayer/UnifiedGatedReading.lean` (`arenaObs_coincProj_prodRay_le_of_disjoint`,
`arenaObs_coincProj_add_not`); `RecordLayer/UnifiedGateRegions.lean` (`ringNear`,
`cos_add_le_cos_add`); `RecordLayer/UnifiedReleasedNoMeeting.lean`
(`regionWeight_fine_away`, `arenaObs_regionProj_free_finePacket_at`);
`RecordLayer/UnifiedReleasedClockStays.lean` (`ringHop_run_le`, `clockLocalised_ringHop`);
`RecordLayer/UnifiedReleasedNarrowMeeting.lean` (`released_narrowMeeting_open_starts`,
`released_narrowRegion_shift_bounds`, `cos_sub_le_of_cos_ge`, `cos_sub_le_of_cos_lt`,
`le_of_mul_one_sub_cos_le`, `sum_siteSel_eq_regionProj`, `targetEventReadout`);
`RecordLayer/UnifiedRadarVelocity.lean` (`csd_operational_lorentz_velocity_read`, the wall
run's reading); `specs/future-work.md`.
-/

@[expose] public section

noncomputable section

open CSD.CV CSD.LF4 CSD.SigmaLayer Projectivization Matrix.UnitaryGroup MeasureTheory
open NormedSpace Set
open scoped Manifold ContDiff Matrix Matrix.Norms.L2Operator LinearAlgebra.Projectivization
open scoped Topology Kronecker

namespace CSD.RecordLayer

/-! ### A target that travels -/

section Mover

variable {J : ℕ}

/-- **The sites within the angle `w` of the angle `β`** on the ring of `L` sites. The centre
is any angle, not a site's. -/
def ringArcAt (L : ℕ) [NeZero L] (w β : ℝ) : Finset (ZMod L) :=
  Finset.univ.filter fun s => Real.cos w ≤ Real.cos (2 * Real.pi * (s.val : ℝ) / L - β)

/-- **The meeting projector of two Dirac carriers on one ring**: "the first is within the
angle `w` of the second". It is `coincProj` of UA-18 (c′) for `ringNear`, as `narrowMeetProj`
is, with a target that has the two components of a carrier. -/
def moverMeetProj (J : ℕ) (w : ℝ) :
    Matrix ((ZMod (J + 1) × Fin 2) × (ZMod (J + 1) × Fin 2))
      ((ZMod (J + 1) × Fin 2) × (ZMod (J + 1) × Fin 2)) ℂ :=
  coincProj (Prod.fst : ZMod (J + 1) × Fin 2 → ZMod (J + 1))
    (Prod.fst : ZMod (J + 1) × Fin 2 → ZMod (J + 1)) (ringNear (J + 1) w)

theorem moverMeetProj_isHermitian (J : ℕ) (w : ℝ) : (moverMeetProj J w).IsHermitian :=
  coincProj_isHermitian _ _ _

/-- **The energy of the event carrier and a target that travels**: two Dirac energies on one
ring, the event carrier's with the fine hop of index `m` and the target's with the fine hop of
index `p`. Nothing couples them. -/
def eventMoverH (J m p : ℕ) :
    Matrix ((ZMod (J + 1) × Fin 2) × (ZMod (J + 1) × Fin 2))
      ((ZMod (J + 1) × Fin 2) × (ZMod (J + 1) × Fin 2)) ℂ :=
  diracHam (L := J + 1) (fineHop m (J + 1)) 3
      ⊗ₖ (1 : Matrix (ZMod (J + 1) × Fin 2) (ZMod (J + 1) × Fin 2) ℂ)
    + (1 : Matrix (ZMod (J + 1) × Fin 2) (ZMod (J + 1) × Fin 2) ℂ)
      ⊗ₖ diracHam (L := J + 1) (fineHop p (J + 1)) 3

theorem eventMoverH_isHermitian (J m p : ℕ) : (eventMoverH J m p).IsHermitian :=
  kronecker_add_isHermitian (diracHam_isHermitian (L := J + 1) (fineHop m (J + 1)) 3)
    (diracHam_isHermitian (L := J + 1) (fineHop p (J + 1)) 3)

/-- ★★ **On a product ray the event carrier and the target each run freely.** -/
theorem arenaKick_eventMoverH_prodRay (m p : ℕ) (s : ℝ)
    (pa qt : GenArena (ZMod (J + 1) × Fin 2)) :
    arenaKick (idxFreeU (eventMoverH_isHermitian J m p) s) (prodRay pa qt)
      = prodRay
        (arenaKick (idxFreeU (diracHam_isHermitian (L := J + 1) (fineHop m (J + 1)) 3) s) pa)
        (arenaKick (idxFreeU (diracHam_isHermitian (L := J + 1) (fineHop p (J + 1)) 3) s) qt) := by
  have hP : (0 : Matrix (ZMod (J + 1) × Fin 2) (ZMod (J + 1) × Fin 2) ℂ).IsHermitian :=
    Matrix.isHermitian_zero
  have e3 := arenaKick_idxCarrierU_kronecker_add_prodRay
    (diracHam_isHermitian (L := J + 1) (fineHop m (J + 1)) 3) hP
    (diracHam_isHermitian (L := J + 1) (fineHop p (J + 1)) 3) (scaledTrainF_periodic 1)
    (0 : AddCircle (1 : ℝ)) s pa qt
  rw [idxCarrierU_of_lift_eq_zero _ _ _ (scaledTrainF_lift_zero 1),
    idxCarrierU_of_lift_eq_zero _ _ _ (scaledTrainF_lift_zero 1)] at e3
  exact e3

/-- ★★ **The meeting reads at most the first carrier's occupancy of a wider arc about any
angle `β`, plus what the second has outside its own arc about `β`.** For `w + σ ≤ π`. -/
theorem arenaObs_moverMeetProj_le {w σ : ℝ} (hw0 : 0 ≤ w) (hσ0 : 0 ≤ σ)
    (hwσ : w + σ ≤ Real.pi) (β : ℝ) (pa qt : GenArena (ZMod (J + 1) × Fin 2)) :
    arenaObs (moverMeetProj J w) (prodRay pa qt)
      ≤ arenaObs (regionProj (ringArcAt (J + 1) (w + σ) β)) pa
        + (1 - arenaObs (regionProj (ringArcAt (J + 1) σ β)) qt) := by
  have hdisj : ∀ s ∈ (ringArcAt (J + 1) (w + σ) β)ᶜ, ∀ s' ∈ ringArcAt (J + 1) σ β,
      ¬ ringNear (J + 1) w s s' := fun s hs s' hs' hr => by
    have hs1 : ¬ Real.cos (w + σ)
        ≤ Real.cos (2 * Real.pi * (s.val : ℝ) / (J + 1 : ℕ) - β) := fun hc =>
      (Finset.mem_compl.1 hs) (Finset.mem_filter.2 ⟨Finset.mem_univ _, hc⟩)
    have hs2 : Real.cos σ ≤ Real.cos (2 * Real.pi * (s'.val : ℝ) / (J + 1 : ℕ) - β) :=
      (Finset.mem_filter.1 hs').2
    apply hs1
    unfold ringNear at hr
    have h2 := cos_add_le_cos_add hw0 hσ0 hwσ hr hs2
    convert h2 using 2
    ring
  have h := arenaObs_coincProj_prodRay_le_of_disjoint
    (Prod.fst : ZMod (J + 1) × Fin 2 → ZMod (J + 1))
    (Prod.fst : ZMod (J + 1) × Fin 2 → ZMod (J + 1))
    (ringNear (J + 1) w) _ _ hdisj pa qt
  rw [sum_siteSel_eq_regionProj, sum_siteSel_eq_regionProj, arenaObs_regionProj_compl,
    sub_sub_cancel] at h
  exact h

/-- ★★ **The meeting reads at least the first carrier's occupancy of a narrower arc about
any angle `β`, less what the second has outside its own arc about `β`.** For `σ ≤ w ≤ π`. -/
theorem le_arenaObs_moverMeetProj {w σ : ℝ} (hσ0 : 0 ≤ σ) (hσw : σ ≤ w)
    (hwπ : w ≤ Real.pi) (β : ℝ) (pa qt : GenArena (ZMod (J + 1) × Fin 2)) :
    arenaObs (regionProj (ringArcAt (J + 1) (w - σ) β)) pa
        - (1 - arenaObs (regionProj (ringArcAt (J + 1) σ β)) qt)
      ≤ arenaObs (moverMeetProj J w) (prodRay pa qt) := by
  have hadd := arenaObs_coincProj_add_not
    (Prod.fst : ZMod (J + 1) × Fin 2 → ZMod (J + 1))
    (Prod.fst : ZMod (J + 1) × Fin 2 → ZMod (J + 1))
    (ringNear (J + 1) w) (prodRay pa qt)
  have hdisj : ∀ s ∈ ringArcAt (J + 1) (w - σ) β, ∀ s' ∈ ringArcAt (J + 1) σ β,
      ¬ ¬ ringNear (J + 1) w s s' := fun s hs s' hs' => by
    rw [not_not]
    have hs1 : Real.cos (w - σ) ≤ Real.cos (2 * Real.pi * (s.val : ℝ) / (J + 1 : ℕ) - β) :=
      (Finset.mem_filter.1 hs).2
    have hs2 : Real.cos σ ≤ Real.cos (2 * Real.pi * (s'.val : ℝ) / (J + 1 : ℕ) - β) :=
      (Finset.mem_filter.1 hs').2
    unfold ringNear
    rw [← Real.cos_neg (2 * Real.pi * (s'.val : ℝ) / (J + 1 : ℕ) - β), neg_sub] at hs2
    have h2 := cos_add_le_cos_add (sub_nonneg.2 hσw) hσ0 (by linarith) hs1 hs2
    convert h2 using 2 <;> ring
  have h := arenaObs_coincProj_prodRay_le_of_disjoint
    (Prod.fst : ZMod (J + 1) × Fin 2 → ZMod (J + 1))
    (Prod.fst : ZMod (J + 1) × Fin 2 → ZMod (J + 1))
    (fun x y => ¬ ringNear (J + 1) w x y) _ _ hdisj pa qt
  rw [sum_siteSel_eq_regionProj, sum_siteSel_eq_regionProj] at h
  unfold moverMeetProj
  linarith

variable {m : ℕ}

/-- ★★ **The fine packet's occupancy of an arc it is away from**, the arc about any angle
`β` of `[0, 2π)`: `arenaObs_ringZone_finePacket_mul_le` with the centre an angle. -/
theorem arenaObs_ringArcAt_finePacket_mul_le (hm : 0 < m) (hJ : 640000 * m ^ 3 ≤ J + 1)
    {W δ θ τ β : ℝ} (hδ0 : 0 ≤ δ) (hW0 : 0 ≤ W) (h0 : 0 ≤ θ + τ)
    (hbud : θ + τ ≤ 1875 * Real.pi * (m : ℝ) ^ 2) (hβ0 : 0 ≤ β) (hβ1 : β < 2 * Real.pi)
    (h1 : β - 2 * Real.pi + W + δ ≤ 1 / (1250 * (m : ℝ) ^ 2) * (θ + τ))
    (h2 : 1 / (1250 * (m : ℝ) ^ 2) * (θ + τ) ≤ β - W - δ) :
    arenaObs (regionProj (ringArcAt (J + 1) W β))
        (arenaKick (idxFreeU (diracHam_isHermitian (L := J + 1) (fineHop m (J + 1)) 3) τ)
          (chainRay (finePacket (L := J + 1) m θ) (finePacket_ne_zero_at hm hJ θ)))
        * (1 - Real.cos δ)
      ≤ 1 / (6 * (m : ℝ)) := by
  rw [arenaObs_regionProj_free_finePacket_at hm hJ]
  exact regionWeight_fine_away (L := J + 1) hm hJ (B := ringArcAt (J + 1) W β) (δ := δ) h0 hbud
    (fun s hs => by
      have hc : Real.cos W ≤ Real.cos (2 * Real.pi * (s.val : ℝ) / (J + 1 : ℕ) - β) :=
        (Finset.mem_filter.1 hs).2
      obtain ⟨q0, q1⟩ := siteAngle_mem s
      have e : 2 * Real.pi * (s.val : ℝ) / (J + 1 : ℕ) - 1 / (1250 * (m : ℝ) ^ 2) * (θ + τ)
          = (2 * Real.pi * (s.val : ℝ) / (J + 1 : ℕ) - β)
            - (1 / (1250 * (m : ℝ) ^ 2) * (θ + τ) - β) := by ring
      rw [e]
      exact cos_sub_le_of_cos_ge hδ0 hW0 hc (by linarith) (by linarith) (by linarith)
        (by linarith))

/-- ★★ **The fine packet's occupancy of an arc it is inside**, the arc about any angle `β`:
`one_sub_arenaObs_ringZone_finePacket_mul_le` with the centre an angle. -/
theorem one_sub_arenaObs_ringArcAt_finePacket_mul_le (hm : 0 < m)
    (hJ : 640000 * m ^ 3 ≤ J + 1) {W δ θ τ β : ℝ} (hδ0 : 0 ≤ δ)
    (hδW : δ ≤ W) (hWπ : W ≤ Real.pi) (h0 : 0 ≤ θ + τ)
    (hbud : θ + τ ≤ 1875 * Real.pi * (m : ℝ) ^ 2)
    (h1 : |1 / (1250 * (m : ℝ) ^ 2) * (θ + τ) - β| ≤ W - δ) :
    (1 - arenaObs (regionProj (ringArcAt (J + 1) W β))
        (arenaKick (idxFreeU (diracHam_isHermitian (L := J + 1) (fineHop m (J + 1)) 3) τ)
          (chainRay (finePacket (L := J + 1) m θ) (finePacket_ne_zero_at hm hJ θ))))
        * (1 - Real.cos δ)
      ≤ 1 / (6 * (m : ℝ)) := by
  rw [← arenaObs_regionProj_compl, arenaObs_regionProj_free_finePacket_at hm hJ]
  exact regionWeight_fine_away (L := J + 1) hm hJ (B := (ringArcAt (J + 1) W β)ᶜ) (δ := δ) h0
    hbud (fun s hs => by
      have hc : Real.cos (2 * Real.pi * (s.val : ℝ) / (J + 1 : ℕ) - β) < Real.cos W :=
        not_le.1 fun hc =>
          Finset.mem_compl.1 hs (Finset.mem_filter.2 ⟨Finset.mem_univ _, hc⟩)
      have e : 2 * Real.pi * (s.val : ℝ) / (J + 1 : ℕ) - 1 / (1250 * (m : ℝ) ^ 2) * (θ + τ)
          = (2 * Real.pi * (s.val : ℝ) / (J + 1 : ℕ) - β)
            - (1 / (1250 * (m : ℝ) ^ 2) * (θ + τ) - β) := by ring
      rw [e]
      exact cos_sub_le_of_cos_lt hδ0 hδW hWπ hc h1)

end Mover

/-! ### The closing motion -/

section Closing

/-- **The closing index** of a carrier of index `m` and a target of index `p > m`: the real
`A` with `1/A = 1/m² − 1/p²`. The carrier gains on the target at the angular speed
`1/(1250 A)`, as a carrier of index `√A` gains on a target at rest. -/
def closingIndex (m p : ℕ) : ℝ := (m : ℝ) ^ 2 * (p : ℝ) ^ 2 / ((p : ℝ) ^ 2 - (m : ℝ) ^ 2)

/-- **The target's start**: the packet's own time at which its centre is at the angle
`π/2 + π/k`, the place of the target of UD-301. -/
def moverStart (k p : ℕ) : ℝ := 1250 * (p : ℝ) ^ 2 * (Real.pi / 2 + Real.pi / (k : ℝ))

/-- The closing index between `a` and `4a/3`, for `b ≥ 4a`. -/
theorem closing_bounds {a b A : ℝ} (ha : 0 < a) (hab : 4 * a ≤ b) (hA : A * (b - a) = a * b) :
    a ≤ A ∧ A ≤ 4 / 3 * a := by
  have hba : 0 < b - a := by linarith
  constructor
  · by_contra h
    rw [not_le] at h
    nlinarith [mul_pos (sub_pos.2 h) hba]
  · by_contra h
    rw [not_le] at h
    nlinarith [mul_pos (sub_pos.2 h) hba, mul_le_mul_of_nonneg_left hab ha.le]

theorem closingIndex_spec {m p : ℕ} (hmp : m < p) :
    closingIndex m p * ((p : ℝ) ^ 2 - (m : ℝ) ^ 2) = (m : ℝ) ^ 2 * (p : ℝ) ^ 2 := by
  have h : (m : ℝ) < p := by exact_mod_cast hmp
  have h0 : (0 : ℝ) ≤ m := by positivity
  have hne : (p : ℝ) ^ 2 - (m : ℝ) ^ 2 ≠ 0 := by nlinarith
  unfold closingIndex
  field_simp

/-- ★ **The carrier's angle less the target's** along their free runs, the carrier advanced
by `θc` and the target started at `π/2 + π/k`: it is the angle of a carrier of the closing
index, advanced by `θ = (A/m²) θc`, less `π/2 + π/k`. -/
theorem mover_relative_angle {m p k : ℕ} (hm : 0 < m) (hp : 0 < p) {A θ θc : ℝ}
    (hA0 : 0 < A) (hA : A * ((p : ℝ) ^ 2 - (m : ℝ) ^ 2) = (m : ℝ) ^ 2 * (p : ℝ) ^ 2)
    (hθc : θ = A / (m : ℝ) ^ 2 * θc) (s : ℝ) :
    1 / (1250 * (m : ℝ) ^ 2) * (θc + s) - 1 / (1250 * (p : ℝ) ^ 2) * (moverStart k p + s)
      = 1 / (1250 * A) * (θ + s) - (Real.pi / 2 + Real.pi / (k : ℝ)) := by
  have hmr : (0 : ℝ) < m := by exact_mod_cast hm
  have hpr : (0 : ℝ) < p := by exact_mod_cast hp
  have hinv : 1 / A = 1 / (m : ℝ) ^ 2 - 1 / (p : ℝ) ^ 2 := by
    field_simp
    linarith
  have e1 : 1 / (1250 * A) * (θ + s) = θc / (1250 * (m : ℝ) ^ 2) + s / 1250 * (1 / A) := by
    rw [hθc]
    field_simp
  rw [e1, hinv]
  unfold moverStart
  field_simp
  ring

/-- **The budgets of the two packets up to the end of the meeting**, for `p ≥ 2m`. -/
theorem mover_numbers {m p k : ℕ} (hk : 2 ≤ k) (hm : 0 < m) (hmp : 2 * m ≤ p) {A θ θc s : ℝ}
    (hA : A * ((p : ℝ) ^ 2 - (m : ℝ) ^ 2) = (m : ℝ) ^ 2 * (p : ℝ) ^ 2)
    (hθc : θ = A / (m : ℝ) ^ 2 * θc) (hθc0 : 0 ≤ θc) (hs0 : 0 ≤ s)
    (hs : θ + s ≤ 1250 * A * (Real.pi / 2 + 2 / (k : ℝ))) :
    0 < A ∧ 0 ≤ θc + s ∧ θc + s ≤ 1875 * Real.pi * (m : ℝ) ^ 2
      ∧ 0 ≤ moverStart k p + s ∧ moverStart k p + s ≤ 1875 * Real.pi * (p : ℝ) ^ 2
      ∧ 0 ≤ 1 / (1250 * (p : ℝ) ^ 2) * (moverStart k p + s)
      ∧ 1 / (1250 * (p : ℝ) ^ 2) * (moverStart k p + s) < 2 * Real.pi
      ∧ 0 ≤ 1 / (1250 * A) * (θ + s) := by
  have hkr : (2 : ℝ) ≤ k := by exact_mod_cast hk
  have hk0 : (0 : ℝ) < k := by linarith
  have hmr : (0 : ℝ) < m := by exact_mod_cast hm
  have hmpr : 2 * (m : ℝ) ≤ p := by exact_mod_cast hmp
  have hpr : (0 : ℝ) < p := by linarith
  have ha : (0 : ℝ) < (m : ℝ) ^ 2 := by positivity
  have hb4 : 4 * (m : ℝ) ^ 2 ≤ (p : ℝ) ^ 2 := by nlinarith
  obtain ⟨hA1, hA2⟩ := closing_bounds ha hb4 hA
  have hA0 : 0 < A := by linarith
  have hπ := Real.pi_pos
  have hπ3 := Real.pi_gt_three
  have hx0 : (0 : ℝ) < 1 / (k : ℝ) := by positivity
  have hx1 : (1 : ℝ) / (k : ℝ) ≤ 1 / 2 := one_div_le_one_div_of_le (by norm_num) hkr
  have e2k : (2 : ℝ) / (k : ℝ) = 2 * (1 / (k : ℝ)) := by ring
  have eπk : Real.pi / (k : ℝ) = Real.pi * (1 / (k : ℝ)) := by ring
  have hπk : Real.pi * (1 / (k : ℝ)) ≤ Real.pi * (1 / 2) := mul_le_mul_of_nonneg_left hx1 hπ.le
  have hπk0 : 0 ≤ Real.pi * (1 / (k : ℝ)) := by positivity
  have hθ : θc ≤ θ := by
    rw [hθc]
    have h1 : 1 ≤ A / (m : ℝ) ^ 2 := by
      rw [le_div_iff₀ ha]
      linarith
    have := mul_le_mul_of_nonneg_right h1 hθc0
    linarith
  have hθ0 : 0 ≤ θ := hθc0.trans hθ
  have hs2 : θ + s ≤ 1875 * Real.pi * (m : ℝ) ^ 2 := by
    have a1 : 1250 * A * (Real.pi / 2 + 2 / (k : ℝ))
        ≤ 1250 * (4 / 3 * (m : ℝ) ^ 2) * (Real.pi / 2 + 1) := by
      rw [e2k]
      exact mul_le_mul (by linarith) (by linarith) (by positivity) (by positivity)
    nlinarith [mul_pos ha hπ, mul_le_mul_of_nonneg_left hπ3.le ha.le]
  have hM0 : 0 ≤ moverStart k p := by
    unfold moverStart
    positivity
  have hsm : s ≤ 1875 * Real.pi * (m : ℝ) ^ 2 := by linarith
  have hMs : moverStart k p + s ≤ 1875 * Real.pi * (p : ℝ) ^ 2 := by
    unfold moverStart
    rw [eπk]
    have a1 : 1250 * (p : ℝ) ^ 2 * (Real.pi / 2 + Real.pi * (1 / (k : ℝ)))
        ≤ 1250 * (p : ℝ) ^ 2 * Real.pi :=
      mul_le_mul_of_nonneg_left (by linarith) (by positivity)
    have a2 : 1875 * Real.pi * (m : ℝ) ^ 2 ≤ 1875 * Real.pi * ((p : ℝ) ^ 2 / 4) :=
      mul_le_mul_of_nonneg_left (by linarith) (by positivity)
    nlinarith [mul_pos hπ (pow_pos hpr 2)]
  refine ⟨hA0, by linarith, by linarith, by linarith, hMs,
    mul_nonneg (by positivity) (by linarith), ?_,
    mul_nonneg (one_div_nonneg.2 (by linarith)) (by linarith)⟩
  have hp2 : (0 : ℝ) < 1250 * (p : ℝ) ^ 2 := by positivity
  rw [one_div, inv_mul_lt_iff₀ hp2]
  have a3 : 1875 * Real.pi * (p : ℝ) ^ 2 < 1250 * (p : ℝ) ^ 2 * (2 * Real.pi) := by
    nlinarith [mul_pos hπ (pow_pos hpr 2)]
  linarith

end Closing

/-! ### The meeting's reading along the run -/

section MoverRun

variable {J m p k : ℕ}

/-- ★★★ **Before the event carrier reaches a target that travels, the meeting reads
little.** The target is the fine packet of index `p ≥ 2m`, started at the angle `π/2 + π/k`;
the event carrier is the fine packet of index `m ≥ 400 k³`, advanced by `θc`. With `A` the
closing index and `θ = (A/m²) θc`: at every flow time `s ≥ 0` with
`θ + s ≤ 1250 A (π/2 − 1/k)`, the meeting projector of half-width `π/k` reads at most
`1/(100k)`. -/
theorem arenaObs_moverMeet_run_le (hk : 2 ≤ k) (hm : 0 < m) (hp : 0 < p)
    (hJ : 640000 * m ^ 3 ≤ J + 1) (hJp : 640000 * p ^ 3 ≤ J + 1) (hmk : 400 * k ^ 3 ≤ m)
    (hmp : 2 * m ≤ p) {A θ θc : ℝ}
    (hA : A * ((p : ℝ) ^ 2 - (m : ℝ) ^ 2) = (m : ℝ) ^ 2 * (p : ℝ) ^ 2)
    (hθc : θ = A / (m : ℝ) ^ 2 * θc) (hθc0 : 0 ≤ θc) {s : ℝ} (hs0 : 0 ≤ s)
    (hs1 : θ + s ≤ 1250 * A * (Real.pi / 2 - 1 / (k : ℝ))) :
    arenaObs (moverMeetProj J (Real.pi / (k : ℝ)))
        (arenaKick (idxFreeU (eventMoverH_isHermitian J m p) s)
          (prodRay (chainRay (finePacket (L := J + 1) m θc) (finePacket_ne_zero_at hm hJ θc))
            (chainRay (finePacket (L := J + 1) p (moverStart k p))
              (finePacket_ne_zero_at hp hJp (moverStart k p)))))
      ≤ 1 / (100 * (k : ℝ)) := by
  have hkr : (2 : ℝ) ≤ k := by exact_mod_cast hk
  have hk0 : (0 : ℝ) < k := by linarith
  have hmr : (0 : ℝ) < m := by exact_mod_cast hm
  have hpr : (0 : ℝ) < p := by exact_mod_cast hp
  have hmkr : 400 * (k : ℝ) ^ 3 ≤ m := by exact_mod_cast hmk
  have hmpr : 2 * (m : ℝ) ≤ p := by exact_mod_cast hmp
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
  have hpx2 : Real.pi * (1 / (k : ℝ)) ≤ Real.pi * (1 / 2) :=
    mul_le_mul_of_nonneg_left hx1 hπ.le
  have hpx0 : 0 ≤ Real.pi * (1 / (k : ℝ)) := by positivity
  have ha : (0 : ℝ) < (m : ℝ) ^ 2 := by positivity
  have hb4 : 4 * (m : ℝ) ^ 2 ≤ (p : ℝ) ^ 2 := by nlinarith
  have hA1 := (closing_bounds ha hb4 hA).1
  obtain ⟨hA0, n1, n2, n3, n4, n5, n6, n7⟩ := mover_numbers hk hm hmp hA hθc hθc0 hs0
    (hs1.trans (mul_le_mul_of_nonneg_left (by rw [e2k]; linarith) (by linarith)))
  have hrel := mover_relative_angle (k := k) hm hp hA0 hA hθc s
  rw [eπ] at hrel
  have hup : 1 / (1250 * A) * (θ + s) ≤ Real.pi / 2 - 1 / (k : ℝ) := by
    rw [one_div, inv_mul_le_iff₀ (by positivity)]
    exact hs1
  set α := 1 / (1250 * (m : ℝ) ^ 2) * (θc + s) with hα
  set β := 1 / (1250 * (p : ℝ) ^ 2) * (moverStart k p + s) with hβ
  set X := 1 / (1250 * A) * (θ + s) with hX
  have hσ0 : (0 : ℝ) < 1 / (2 * (k : ℝ)) := by positivity
  have hσ1 : (1 : ℝ) / (2 * (k : ℝ)) ≤ 1 := by
    rw [eσ]
    linarith
  rw [arenaKick_eventMoverH_prodRay]
  have hmeet := arenaObs_moverMeetProj_le (J := J) (w := Real.pi / (k : ℝ))
    (σ := 1 / (2 * (k : ℝ))) (by positivity) hσ0.le (by rw [eπ, eσ]; linarith)
    β
    (arenaKick (idxFreeU (diracHam_isHermitian (L := J + 1) (fineHop m (J + 1)) 3) s)
      (chainRay (finePacket (L := J + 1) m θc) (finePacket_ne_zero_at hm hJ θc)))
    (arenaKick (idxFreeU (diracHam_isHermitian (L := J + 1) (fineHop p (J + 1)) 3) s)
      (chainRay (finePacket (L := J + 1) p (moverStart k p))
        (finePacket_ne_zero_at hp hJp (moverStart k p))))
  have hpk := arenaObs_ringArcAt_finePacket_mul_le hm hJ
    (W := Real.pi / (k : ℝ) + 1 / (2 * (k : ℝ))) (δ := 1 / (2 * (k : ℝ))) (θ := θc) (τ := s)
    (β := β)
    hσ0.le (by positivity) n1 n2 n5 n6
    (by rw [eπ, eσ]; linarith) (by rw [eπ, eσ]; linarith)
  have hocc := le_of_mul_one_sub_cos_le (arenaObs_regionProj_nonneg _ _) hσ0 hσ1 hpk
  have htg := one_sub_arenaObs_ringArcAt_finePacket_mul_le hp hJp
    (W := 1 / (2 * (k : ℝ))) (δ := 1 / (2 * (k : ℝ))) (θ := moverStart k p) (τ := s)
    (β := β)
    hσ0.le le_rfl (by rw [eσ]; linarith) n3 n4 (by rw [← hβ]; simp)
  have hout := le_of_mul_one_sub_cos_le
    (sub_nonneg.2 (arenaObs_regionProj_le_one _ _)) hσ0 hσ1 htg
  have hnum : ∀ q : ℝ, (m : ℝ) ≤ q → 5 * (1 / (6 * q)) / (2 * (1 / (2 * (k : ℝ))) ^ 2)
      ≤ 1 / (240 * (k : ℝ)) := fun q hq => by
    have hq0 : (0 : ℝ) < q := by linarith
    have e : 5 * (1 / (6 * q)) / (2 * (1 / (2 * (k : ℝ))) ^ 2)
        = 5 * (k : ℝ) ^ 2 / (3 * q) := by
      field_simp
      ring
    rw [e, div_le_div_iff₀ (by positivity) (by positivity)]
    nlinarith [hmkr, hq]
  have h1 := hnum m le_rfl
  have h2 := hnum p (by linarith)
  have e240 : (1 : ℝ) / (240 * (k : ℝ)) = 1 / 240 * (1 / (k : ℝ)) := by field_simp
  have e100 : (1 : ℝ) / (100 * (k : ℝ)) = 1 / 100 * (1 / (k : ℝ)) := by field_simp
  rw [e240] at h1 h2
  rw [e100]
  linarith

/-- ★★★ **While the event carrier is with a target that travels, the meeting reads nearly
`1`.** The arena of `arenaObs_moverMeet_run_le`; at every flow time `s ≥ 0` with
`1250 A (π/2 + 1/k) ≤ θ + s ≤ 1250 A (π/2 + 2/k)`, the meeting projector reads at least
`1 − 1/(100k)`. -/
theorem le_arenaObs_moverMeet_run (hk : 2 ≤ k) (hm : 0 < m) (hp : 0 < p)
    (hJ : 640000 * m ^ 3 ≤ J + 1) (hJp : 640000 * p ^ 3 ≤ J + 1) (hmk : 400 * k ^ 3 ≤ m)
    (hmp : 2 * m ≤ p) {A θ θc : ℝ}
    (hA : A * ((p : ℝ) ^ 2 - (m : ℝ) ^ 2) = (m : ℝ) ^ 2 * (p : ℝ) ^ 2)
    (hθc : θ = A / (m : ℝ) ^ 2 * θc) (hθc0 : 0 ≤ θc) {s : ℝ} (hs0 : 0 ≤ s)
    (h1 : 1250 * A * (Real.pi / 2 + 1 / (k : ℝ)) ≤ θ + s)
    (h2 : θ + s ≤ 1250 * A * (Real.pi / 2 + 2 / (k : ℝ))) :
    1 - 1 / (100 * (k : ℝ))
      ≤ arenaObs (moverMeetProj J (Real.pi / (k : ℝ)))
        (arenaKick (idxFreeU (eventMoverH_isHermitian J m p) s)
          (prodRay (chainRay (finePacket (L := J + 1) m θc) (finePacket_ne_zero_at hm hJ θc))
            (chainRay (finePacket (L := J + 1) p (moverStart k p))
              (finePacket_ne_zero_at hp hJp (moverStart k p))))) := by
  have hkr : (2 : ℝ) ≤ k := by exact_mod_cast hk
  have hk0 : (0 : ℝ) < k := by linarith
  have hmr : (0 : ℝ) < m := by exact_mod_cast hm
  have hpr : (0 : ℝ) < p := by exact_mod_cast hp
  have hmkr : 400 * (k : ℝ) ^ 3 ≤ m := by exact_mod_cast hmk
  have hmpr : 2 * (m : ℝ) ≤ p := by exact_mod_cast hmp
  have hπ := Real.pi_pos
  have hπ3 := Real.pi_gt_three
  have hx0 : (0 : ℝ) < 1 / (k : ℝ) := by positivity
  have hx1 : (1 : ℝ) / (k : ℝ) ≤ 1 / 2 := one_div_le_one_div_of_le (by norm_num) hkr
  have eσ : (1 : ℝ) / (2 * (k : ℝ)) = 1 / 2 * (1 / (k : ℝ)) := by field_simp
  have eπ : Real.pi / (k : ℝ) = Real.pi * (1 / (k : ℝ)) := by ring
  have e2k : (2 : ℝ) / (k : ℝ) = 2 * (1 / (k : ℝ)) := by ring
  have hpx2 : Real.pi * (1 / (k : ℝ)) ≤ Real.pi * (1 / 2) :=
    mul_le_mul_of_nonneg_left hx1 hπ.le
  have hpx0 : 0 ≤ Real.pi * (1 / (k : ℝ)) := by positivity
  have hpx3 : 3 * (1 / (k : ℝ)) ≤ Real.pi * (1 / (k : ℝ)) :=
    mul_le_mul_of_nonneg_right hπ3.le hx0.le
  obtain ⟨hA0, n1, n2, n3, n4, n5, n6, n7⟩ := mover_numbers hk hm hmp hA hθc hθc0 hs0 h2
  have hrel := mover_relative_angle (k := k) hm hp hA0 hA hθc s
  rw [eπ] at hrel
  have hlo : Real.pi / 2 + 1 / (k : ℝ) ≤ 1 / (1250 * A) * (θ + s) := by
    rw [show 1 / (1250 * A) * (θ + s) = (θ + s) / (1250 * A) by ring,
      le_div_iff₀ (by positivity)]
    linarith
  have hup : 1 / (1250 * A) * (θ + s) ≤ Real.pi / 2 + 2 / (k : ℝ) := by
    rw [show 1 / (1250 * A) * (θ + s) = (θ + s) / (1250 * A) by ring,
      div_le_iff₀ (by positivity)]
    linarith
  rw [e2k] at hup
  set α := 1 / (1250 * (m : ℝ) ^ 2) * (θc + s) with hα
  set β := 1 / (1250 * (p : ℝ) ^ 2) * (moverStart k p + s) with hβ
  set X := 1 / (1250 * A) * (θ + s) with hX
  have hσ0 : (0 : ℝ) < 1 / (2 * (k : ℝ)) := by positivity
  have hσ1 : (1 : ℝ) / (2 * (k : ℝ)) ≤ 1 := by
    rw [eσ]
    linarith
  rw [arenaKick_eventMoverH_prodRay]
  have hmeet := le_arenaObs_moverMeetProj (J := J) (w := Real.pi / (k : ℝ))
    (σ := 1 / (2 * (k : ℝ))) hσ0.le (by rw [eπ, eσ]; linarith) (by rw [eπ]; linarith)
    β
    (arenaKick (idxFreeU (diracHam_isHermitian (L := J + 1) (fineHop m (J + 1)) 3) s)
      (chainRay (finePacket (L := J + 1) m θc) (finePacket_ne_zero_at hm hJ θc)))
    (arenaKick (idxFreeU (diracHam_isHermitian (L := J + 1) (fineHop p (J + 1)) 3) s)
      (chainRay (finePacket (L := J + 1) p (moverStart k p))
        (finePacket_ne_zero_at hp hJp (moverStart k p))))
  have hpk := one_sub_arenaObs_ringArcAt_finePacket_mul_le hm hJ
    (W := Real.pi / (k : ℝ) - 1 / (2 * (k : ℝ))) (δ := 1 / (2 * (k : ℝ))) (θ := θc) (τ := s)
    (β := β)
    hσ0.le (by rw [eπ, eσ]; linarith) (by rw [eπ, eσ]; linarith) n1 n2
    (by
      rw [hrel, abs_le, eπ, eσ]
      constructor <;> linarith)
  have hocc := le_of_mul_one_sub_cos_le
    (sub_nonneg.2 (arenaObs_regionProj_le_one _ _)) hσ0 hσ1 hpk
  have htg := one_sub_arenaObs_ringArcAt_finePacket_mul_le hp hJp
    (W := 1 / (2 * (k : ℝ))) (δ := 1 / (2 * (k : ℝ))) (θ := moverStart k p) (τ := s)
    (β := β)
    hσ0.le le_rfl (by rw [eσ]; linarith) n3 n4 (by rw [← hβ]; simp)
  have hout := le_of_mul_one_sub_cos_le
    (sub_nonneg.2 (arenaObs_regionProj_le_one _ _)) hσ0 hσ1 htg
  have hnum : ∀ q : ℝ, (m : ℝ) ≤ q → 5 * (1 / (6 * q)) / (2 * (1 / (2 * (k : ℝ))) ^ 2)
      ≤ 1 / (240 * (k : ℝ)) := fun q hq => by
    have hq0 : (0 : ℝ) < q := by linarith
    have e : 5 * (1 / (6 * q)) / (2 * (1 / (2 * (k : ℝ))) ^ 2)
        = 5 * (k : ℝ) ^ 2 / (3 * q) := by
      field_simp
      ring
    rw [e, div_le_div_iff₀ (by positivity) (by positivity)]
    nlinarith [hmkr, hq]
  have g1 := hnum m le_rfl
  have g2 := hnum p (by linarith)
  have e240 : (1 : ℝ) / (240 * (k : ℝ)) = 1 / 240 * (1 / (k : ℝ)) := by field_simp
  have e100 : (1 : ℝ) / (100 * (k : ℝ)) = 1 / 100 * (1 / (k : ℝ)) := by field_simp
  rw [e240] at g1 g2
  rw [e100]
  linarith

end MoverRun

/-! ### The instance: a meeting with a target that travels -/

section MoverInstance

variable {N : ℕ}

/-- `ringHop_run_le` with the closing index in place of `m²`. -/
theorem ringHop_run_le_real {K n k : ℕ} {A : ℝ} (hk5 : 5 ≤ k) (hA0 : 0 < A)
    (hmn' : A ≤ (n : ℝ) ^ 2) (hnk : 800 * k ^ 3 ≤ n)
    (hK : 640000 * n ^ 3 ≤ K + 1) {h θ : ℝ} (hh : |h| ≤ 2) (hθ0 : 0 ≤ θ) :
    8000 * Real.pi * (k : ℝ) ^ 3 * (|h| * (1250 * (A + (n : ℝ) ^ 2)
        * (Real.pi / 2 + 6 / (k : ℝ)) - θ)) ≤ ((K + 1 : ℕ) : ℝ) := by
  have hk5r : (5 : ℝ) ≤ k := by exact_mod_cast hk5
  have hk0 : (0 : ℝ) < k := by linarith
  have hnkr : 800 * (k : ℝ) ^ 3 ≤ n := by exact_mod_cast hnk
  have hKr : 640000 * (n : ℝ) ^ 3 ≤ ((K + 1 : ℕ) : ℝ) := by exact_mod_cast hK
  have hπ := Real.pi_pos
  have hπ2 : Real.pi < 63 / 20 := by
    have := Real.pi_lt_d2
    norm_num at this ⊢
    linarith
  have h6 : (6 : ℝ) / (k : ℝ) ≤ 6 / 5 := div_le_div_of_nonneg_left (by norm_num) (by norm_num) hk5r
  have h60 : (0 : ℝ) ≤ 6 / (k : ℝ) := by positivity
  have hS : A + (n : ℝ) ^ 2 ≤ 2 * (n : ℝ) ^ 2 := by linarith
  have hn0 : (0 : ℝ) ≤ n := by positivity
  have hn2 : (0 : ℝ) ≤ (n : ℝ) ^ 2 := by positivity
  have hS0 : (0 : ℝ) ≤ A + (n : ℝ) ^ 2 := by positivity
  have hτ : 1250 * (A + (n : ℝ) ^ 2) * (Real.pi / 2 + 6 / (k : ℝ)) - θ
      ≤ 6950 * (n : ℝ) ^ 2 := by
    have a1 : (A + (n : ℝ) ^ 2) * (Real.pi / 2 + 6 / (k : ℝ))
        ≤ 2 * (n : ℝ) ^ 2 * (111 / 40) :=
      mul_le_mul hS (by linarith) (by positivity) (by positivity)
    linarith
  have hh0 := abs_nonneg h
  have hk3 : (0 : ℝ) ≤ (k : ℝ) ^ 3 := by positivity
  have b1 : |h| * (1250 * (A + (n : ℝ) ^ 2) * (Real.pi / 2 + 6 / (k : ℝ)) - θ)
      ≤ 2 * (6950 * (n : ℝ) ^ 2) := by
    rcases le_or_gt 0 (1250 * (A + (n : ℝ) ^ 2) * (Real.pi / 2 + 6 / (k : ℝ)) - θ)
      with hp | hp
    · exact mul_le_mul hh hτ hp (by norm_num)
    · have : |h| * (1250 * (A + (n : ℝ) ^ 2) * (Real.pi / 2 + 6 / (k : ℝ)) - θ) ≤ 0 :=
        mul_nonpos_of_nonneg_of_nonpos hh0 hp.le
      nlinarith
  have b2 : 8000 * Real.pi * (k : ℝ) ^ 3 * (|h| * (1250 * (A + (n : ℝ) ^ 2)
      * (Real.pi / 2 + 6 / (k : ℝ)) - θ))
      ≤ 8000 * (63 / 20) * (k : ℝ) ^ 3 * (2 * (6950 * (n : ℝ) ^ 2)) := by
    rcases le_or_gt 0 (|h| * (1250 * (A + (n : ℝ) ^ 2)
      * (Real.pi / 2 + 6 / (k : ℝ)) - θ)) with hp | hp
    · exact mul_le_mul (by nlinarith) b1 hp (by positivity)
    · have c1 : 8000 * Real.pi * (k : ℝ) ^ 3 * (|h| * (1250 * (A + (n : ℝ) ^ 2)
          * (Real.pi / 2 + 6 / (k : ℝ)) - θ)) ≤ 0 :=
        mul_nonpos_of_nonneg_of_nonpos (by positivity) hp.le
      have c2 : (0 : ℝ) ≤ 8000 * (63 / 20) * (k : ℝ) ^ 3 * (2 * (6950 * (n : ℝ) ^ 2)) := by
        positivity
      linarith
  have b3 : 8000 * (63 / 20) * (k : ℝ) ^ 3 * (2 * (6950 * (n : ℝ) ^ 2))
      ≤ 640000 * (n : ℝ) ^ 3 := by
    have c1 : (k : ℝ) ^ 3 * (n : ℝ) ^ 2 ≤ (n : ℝ) / 800 * (n : ℝ) ^ 2 :=
      mul_le_mul_of_nonneg_right (by linarith) hn2
    have c2 : (0 : ℝ) ≤ (n : ℝ) ^ 3 := by positivity
    nlinarith
  linarith

/-- **The prepared start of the arena with one added pointer, the event a meeting with a
target that travels**: the event packet advanced by `θc`, the target packet at the angle
`π/2 + π/k`, the clock with the site ray `qs`, the return packet, the event pointer at `1/6`
and the detector's pointer at `1/12`, both fibres `0`. -/
def moverClockStart {J K : ℕ} (k : ℕ) (qs : GenArena (ZMod (K + 1))) {m p n : ℕ} (hm : 0 < m)
    (hJ : 640000 * m ^ 3 ≤ J + 1) (θc : ℝ) (hp : 0 < p) (hJp : 640000 * p ^ 3 ≤ J + 1)
    (hn : 0 < n) (hK : 640000 * n ^ 3 ≤ K + 1)
    (e : (((ZMod (J + 1) × Fin 2) × (ZMod (J + 1) × Fin 2)) × (ZMod (K + 1) × Fin 2))
      × (ZMod (K + 1) × Fin 2) ≃ Fin (N + 1)) :
    KSigma (N + 1) × KTorus :=
  ((idxArenaEquiv e (prodRay
      (prodRay (prodRay (chainRay (finePacket (L := J + 1) m θc) (finePacket_ne_zero_at hm hJ θc))
        (chainRay (finePacket (L := J + 1) p (moverStart k p))
          (finePacket_ne_zero_at hp hJp (moverStart k p))))
      (hopClockRay qs))
      (chainRay (finePacket (L := K + 1) n 0) (finePacket_ne_zero hn hK))),
    ((((1 / 6 : ℝ) : ℝ) : AddCircle (1 : ℝ)), (0 : AddCircle (1 : ℝ)))),
    ((((1 / 12 : ℝ) : ℝ) : AddCircle (1 : ℝ)), (0 : AddCircle (1 : ℝ))))

/-- **The prepared start with the stamp**: as `moverClockStart`, the stamp's pointer at `1/12`
on the fibre `0`. -/
def moverOneRunStart {J K : ℕ} (k : ℕ) (qs : GenArena (ZMod (K + 1))) {m p n : ℕ} (hm : 0 < m)
    (hJ : 640000 * m ^ 3 ≤ J + 1) (θc : ℝ) (hp : 0 < p) (hJp : 640000 * p ^ 3 ≤ J + 1)
    (hn : 0 < n) (hK : 640000 * n ^ 3 ≤ K + 1)
    (e : (((ZMod (J + 1) × Fin 2) × (ZMod (J + 1) × Fin 2)) × (ZMod (K + 1) × Fin 2))
      × (ZMod (K + 1) × Fin 2) ≃ Fin (N + 1)) :
    TriSigma N :=
  (moverClockStart k qs hm hJ θc hp hJp hn hK e,
    ((((1 / 12 : ℝ) : ℝ) : AddCircle (1 : ℝ)), (0 : AddCircle (1 : ℝ))))

/-- ★★ **The displacement of a detector on any observable of the return carrier, when the
event is a meeting with a target that travels**, at the prepared start, on the fibres `0`,
for `A ≤ n²`: `released_narrowRegion_shift_bounds` with the target the fine packet of index
`p ≥ 2m` started at the angle `π/2 + π/k`, every time of the event taken with the closing
index `A` in place of `m²`, and `θ = (A/m²) θc` for the event carrier advanced by `θc`. -/
theorem released_moverRegion_shift_bounds {J K m p n k : ℕ} {A θc : ℝ}
    (hp : 0 < p) (hJp : 640000 * p ^ 3 ≤ J + 1) (hmp : 2 * m ≤ p)
    (hA : A * ((p : ℝ) ^ 2 - (m : ℝ) ^ 2) = (m : ℝ) ^ 2 * (p : ℝ) ^ 2) (hA0 : 0 < A)
    (hk : 2 ≤ k) (hm : 0 < m) (hn : 0 < n)
    (hmk : 400 * k ^ 3 ≤ m)
    (hmn : 7 * (A + (n : ℝ) ^ 2) ≤ 3 * (k : ℝ) * (n : ℝ) ^ 2)
    (hmn' : A ≤ (n : ℝ) ^ 2) (hJ : 640000 * m ^ 3 ≤ J + 1)
    (hK : 640000 * n ^ 3 ≤ K + 1) {θ : ℝ} (hθc : θ = A / (m : ℝ) ^ 2 * θc)
    (hθc0 : 0 ≤ θc) (hθ0 : 0 ≤ θ)
    (hθ1 : θ ≤ 1250 * A * (Real.pi / 2 - 1 / (k : ℝ)))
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
    returnDetectorShift ((eventMoverH_isHermitian J m p))
        (moverMeetProj_isHermitian J (Real.pi / (k : ℝ)))
        (diracHam_isHermitian (L := K + 1) (fineHop n (K + 1)) 3)
        (scaledTrainF_periodic (1 / (15000 * (A + (n : ℝ) ^ 2))))
        (scaledTrainF_periodic ((k : ℝ) / (27500 * (A + (n : ℝ) ^ 2))))
        (gateWindow (1 / 6) (A / (375 * (k : ℝ) * (A + (n : ℝ) ^ 2)))
          (A / (7 * (k : ℝ) * (A + (n : ℝ) ^ 2))) (4 / 5)) 1
        Q
        (prodRay (chainRay (finePacket (L := J + 1) m θc) (finePacket_ne_zero_at hm hJ θc))
        (chainRay (finePacket (L := J + 1) p (moverStart k p))
          (finePacket_ne_zero_at hp hJp (moverStart k p))))
        (chainRay (finePacket (L := K + 1) n 0) (finePacket_ne_zero hn hK)) (1 / 6)
        (0 : AddCircle (1 : ℝ)) (0 : AddCircle (1 : ℝ))
        (1250 * (A + (n : ℝ) ^ 2) * (Real.pi / 2 - 1 / (k : ℝ)) - θ)
        ≤ ((k : ℝ) / (13750 * (A + (n : ℝ) ^ 2))) * (ε' * (1250 * (A +
            (n : ℝ) ^ 2) * (Real.pi / 2 - 1 / (k : ℝ)) - θ))
      ∧ ((k : ℝ) / (13750 * (A + (n : ℝ) ^ 2))) * (q' * (1250 * (A +
          (n : ℝ) ^ 2) * (Real.pi / 2 + 6 / (k : ℝ))
          - 1250 * (A + (n : ℝ) ^ 2) * (Real.pi / 2 + 2 / (k : ℝ))))
        ≤ returnDetectorShift ((eventMoverH_isHermitian J m p))
        (moverMeetProj_isHermitian J (Real.pi / (k : ℝ)))
        (diracHam_isHermitian (L := K + 1) (fineHop n (K + 1)) 3)
        (scaledTrainF_periodic (1 / (15000 * (A + (n : ℝ) ^ 2))))
        (scaledTrainF_periodic ((k : ℝ) / (27500 * (A + (n : ℝ) ^ 2))))
        (gateWindow (1 / 6) (A / (375 * (k : ℝ) * (A + (n : ℝ) ^ 2)))
          (A / (7 * (k : ℝ) * (A + (n : ℝ) ^ 2))) (4 / 5)) 1
        Q
        (prodRay (chainRay (finePacket (L := J + 1) m θc) (finePacket_ne_zero_at hm hJ θc))
        (chainRay (finePacket (L := J + 1) p (moverStart k p))
          (finePacket_ne_zero_at hp hJp (moverStart k p))))
        (chainRay (finePacket (L := K + 1) n 0) (finePacket_ne_zero hn hK)) (1 / 6)
        (0 : AddCircle (1 : ℝ)) (0 : AddCircle (1 : ℝ))
        (1250 * (A + (n : ℝ) ^ 2) * (Real.pi / 2 + 6 / (k : ℝ)) - θ) := by
  have hkr : (2 : ℝ) ≤ k := by exact_mod_cast hk
  have hab' : A ≤ (n : ℝ) ^ 2 := hmn'
  have c3' : 1 * (1250 * (A + (n : ℝ) ^ 2) * (Real.pi / 2 + 6 / (k : ℝ))
        - 1250 * A * (Real.pi / 2 - 1 / (k : ℝ)))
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
  have ha : (0 : ℝ) < A := by positivity
  have hb : (0 : ℝ) < (n : ℝ) ^ 2 := by positivity
  have hS : (0 : ℝ) < A + (n : ℝ) ^ 2 := by positivity
  have hε0 : (0 : ℝ) ≤ 1 / (100 * (k : ℝ)) := by positivity
  have hκ0 : (0 : ℝ) ≤ 1 / (7500 * (A + (n : ℝ) ^ 2)) := by positivity
  have hρ0 : (0 : ℝ) ≤ (k : ℝ) / (13750 * (A + (n : ℝ) ^ 2)) := by positivity
  have hH := (eventMoverH_isHermitian J m p)
  have hHR := diracHam_isHermitian (L := K + 1) (fineHop n (K + 1)) 3
  have hκe : -2 * (scaledTrainF_periodic
      (1 / (15000 * (A + (n : ℝ) ^ 2)))).deriv_periodic.lift
      (0 : AddCircle (1 : ℝ)) = 1 / (7500 * (A + (n : ℝ) ^ 2)) := by
    rw [scaledTrainF_deriv_lift_zero]
    field_simp
    ring
  have hρe : -2 * (scaledTrainF_periodic
      ((k : ℝ) / (27500 * (A + (n : ℝ) ^ 2)))).deriv_periodic.lift
      (0 : AddCircle (1 : ℝ)) = (k : ℝ) / (13750 * (A + (n : ℝ) ^ 2)) := by
    rw [scaledTrainF_deriv_lift_zero]
    field_simp
    ring
  have hmnr : 7 * (A + (n : ℝ) ^ 2) ≤ 3 * (k : ℝ) * (n : ℝ) ^ 2 := by
    exact_mod_cast hmn
  obtain ⟨w0, w1, w2, w3, g1, g2, g3⟩ := releasedLate_gate ha hb hkr
  obtain ⟨o1, o2, o3, o4, o5, o6, o7, o8, o9, c1, c2, c3, -, -⟩ :=
    releasedLate_times ha hb hkr hmnr
  have h12 : 1250 * A * (Real.pi / 2 - 1 / (k : ℝ))
      ≤ 1250 * A * (Real.pi / 2 + 1 / (k : ℝ)) :=
    mul_le_mul_of_nonneg_left (by linarith [one_div_pos.2 hk0]) (by positivity)
  have hPh : (moverMeetProj J (Real.pi / (k : ℝ))).IsHermitian := moverMeetProj_isHermitian J
      (Real.pi / (k : ℝ))
  have hfree : ∀ s : ℝ, idxCarrierU hH hPh
      (scaledTrainF_periodic (1 / (15000 * (A + (n : ℝ) ^ 2))))
      (0 : AddCircle (1 : ℝ)) s = idxFreeU hH s :=
    idxCarrierU_of_lift_eq_zero hH hPh _ (scaledTrainF_lift_zero _)
  obtain ⟨b1, b2, -⟩ := released_detector_late_shift_bounds hH hPh hHR
    (scaledTrainF_periodic (1 / (15000 * (A + (n : ℝ) ^ 2))))
    (scaledTrainF_periodic ((k : ℝ) / (27500 * (A + (n : ℝ) ^ 2))))
    (contDiff_gateWindow (1 / 6) (A / (375 * (k : ℝ) * (A + (n : ℝ) ^ 2)))
      (A / (7 * (k : ℝ) * (A + (n : ℝ) ^ 2))) (4 / 5)).continuous
    (c := 1) (by norm_num) (Q := Q)
    hQ0 hQ1
    (prodRay (chainRay (finePacket (L := J + 1) m θc) (finePacket_ne_zero_at hm hJ θc))
        (chainRay (finePacket (L := J + 1) p (moverStart k p))
          (finePacket_ne_zero_at hp hJp (moverStart k p))))
    (chainRay (finePacket (L := K + 1) n 0) (finePacket_ne_zero hn hK))
    (a₀ := 1 / 6) (δ := (A / (375 * (k : ℝ) * (A + (n : ℝ) ^ 2))))
    (lo := (A / (7 * (k : ℝ) * (A + (n : ℝ) ^ 2)))) (hi := 4 / 5)
    (gateWindow_nonneg _ _ _ _) (gateWindow_le_one _ _ _ _)
    (fun x h1 h2 => gateWindow_eq_zero w0 w1 w2 w3 h1 h2)
    (fun x h1 h2 => gateWindow_eq_one w0 w1 w2 w3 h1 h2)
    (φ := 0) (by rw [hκe]; exact hκ0) (χ₂ := 0) (by rw [hρe]; exact hρ0)
    (s₁ := 1250 * A * (Real.pi / 2 - 1 / (k : ℝ)) - θ)
    (s₂ := 1250 * A * (Real.pi / 2 + 1 / (k : ℝ)) - θ)
    (s₃ := 1250 * A * (Real.pi / 2 + 2 / (k : ℝ)) - θ)
    (t₁ := 1250 * (A + (n : ℝ) ^ 2) * (Real.pi / 2 - 1 / (k : ℝ)) - θ)
    (u₂ := 1250 * (A + (n : ℝ) ^ 2) * (Real.pi / 2 + 2 / (k : ℝ)) - θ)
    (t := 1250 * (A + (n : ℝ) ^ 2) * (Real.pi / 2 + 6 / (k : ℝ)) - θ)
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
      exact arenaObs_moverMeet_run_le hk hm hp hJ hJp hmk hmp hA hθc hθc0 hs (by linarith))
    (fun s hs hs1 => by
      rw [hfree]
      exact le_arenaObs_moverMeet_run hk hm hp hJ hJp hmk hmp hA hθc hθc0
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

/-- ★★ **The displacement of the receiver's detector when the event is a meeting with a
target that travels**, with a clock that hops and stays where it is, at the prepared start:
at most `1/100` at the first reading time, between `9/25` and `2/3` at the second. -/
theorem released_travellingTarget_shift_bounds {J K m p n k : ℕ} {A θc : ℝ}
    (hp : 0 < p) (hJp : 640000 * p ^ 3 ≤ J + 1) (hmp : 2 * m ≤ p)
    (hA : A * ((p : ℝ) ^ 2 - (m : ℝ) ^ 2) = (m : ℝ) ^ 2 * (p : ℝ) ^ 2) (hA0 : 0 < A)
    {T : Matrix (ZMod (K + 1)) (ZMod (K + 1)) ℂ} (hT : T.IsHermitian)
    (qs : GenArena (ZMod (K + 1))) (hk5 : 5 ≤ k) (hm : 0 < m)
    (hn : 0 < n) (hmk : 400 * k ^ 3 ≤ m) (hnk : 800 * k ^ 3 ≤ n)
    (hmn : 7 * (A + (n : ℝ) ^ 2) ≤ 3 * (k : ℝ) * (n : ℝ) ^ 2)
    (hmn' : A ≤ (n : ℝ) ^ 2) (hJ : 640000 * m ^ 3 ≤ J + 1)
    (hK : 640000 * n ^ 3 ≤ K + 1) {θ : ℝ} (hθc : θ = A / (m : ℝ) ^ 2 * θc)
    (hθc0 : 0 ≤ θc) (hθ0 : 0 ≤ θ)
    (hθ1 : θ ≤ 1250 * A * (Real.pi / 2 - 1 / (k : ℝ)))
    (e : (((ZMod (J + 1) × Fin 2) × (ZMod (J + 1) × Fin 2)) × (ZMod (K + 1) × Fin 2)) × (ZMod (K +
        1) × Fin 2)
      ≃ Fin (N + 1))
    (hloc : ∀ u, 0 ≤ u → u ≤ (1250 * (A + (n : ℝ) ^ 2) * (Real.pi / 2 + 6 / (k : ℝ))
        - θ) →
      1 - 1 / (200 * (k : ℝ)) ≤ ∑ s ∈ (aheadArc (K + 1) (Real.pi / 2 - 1 / (2 * (k : ℝ))) (1 /
          (k : ℝ))),
        arenaObs (siteSel (id : ZMod (K + 1) → ZMod (K + 1)) s)
          (arenaKick (idxFreeU hT u) qs)) :
    stepShift
        (contMDiff_add_const_smul
      (contMDiff_coupledEnergy (Matrix.reindex e e (((eventMoverH J m p)
            ⊗ₖ (1 : Matrix (ZMod (K + 1) × Fin 2) (ZMod (K + 1) × Fin 2) ℂ)
          + (1 : Matrix ((ZMod (J + 1) × Fin 2) × (ZMod (J + 1) × Fin 2)) ((ZMod (J + 1) × Fin 2) ×
              (ZMod (J + 1) × Fin 2)) ℂ)
            ⊗ₖ hopClockH T ((k : ℝ) / (250 * (A + (n : ℝ) ^ 2))))
          ⊗ₖ (1 : Matrix (ZMod (K + 1) × Fin 2) (ZMod (K + 1) × Fin 2) ℂ)))
        (Matrix.reindex e e (((moverMeetProj J (Real.pi / (k : ℝ)))
            ⊗ₖ (1 : Matrix (ZMod (K + 1) × Fin 2) (ZMod (K + 1) × Fin 2) ℂ))
          ⊗ₖ (1 : Matrix (ZMod (K + 1) × Fin 2) (ZMod (K + 1) × Fin 2) ℂ)))
        (scaledTrainF_periodic (1 / (15000 * (A + (n : ℝ) ^ 2))))
        (contDiff_scaledTrainF (1 / (15000 * (A + (n : ℝ) ^ 2)))))
      (contMDiff_controlObs (Matrix.reindex e e
        ((1 : Matrix (((ZMod (J + 1) × Fin 2) × (ZMod (J + 1) × Fin 2)) × (ZMod (K + 1) × Fin 2))
          (((ZMod (J + 1) × Fin 2) × (ZMod (J + 1) × Fin 2)) × (ZMod (K + 1) × Fin 2)) ℂ)
        ⊗ₖ (diracHam (L := K + 1) (fineHop n (K + 1)) 3
          - ((arenaObs (diracHam (L := K + 1) (fineHop n (K + 1)) 3)
            (chainRay (finePacket (L := K + 1) n 0) (finePacket_ne_zero hn hK)) : ℝ) : ℂ)
            • (1 : Matrix (ZMod (K + 1) × Fin 2) (ZMod (K + 1) × Fin 2) ℂ))))
        (gateWindow_periodic (1 / 6) (A / (375 * (k : ℝ) * (A + (n : ℝ) ^ 2)))
          (A / (7 * (k : ℝ) * (A + (n : ℝ) ^ 2))) (4 / 5))
        (contDiff_gateWindow (1 / 6) (A / (375 * (k : ℝ) * (A + (n : ℝ) ^ 2)))
          (A / (7 * (k : ℝ) * (A + (n : ℝ) ^ 2))) (4 / 5))) (1 : ℝ))
        (contMDiff_sectorEnergy (contMDiff_schrodingerHamiltonian (m := ∞)
      (Matrix.reindex e e (meetProj ((ZMod (J + 1) × Fin 2) × (ZMod (J + 1) × Fin 2)) K (14 / (k :
          ℝ))))))
        (scaledTrainF_periodic ((k : ℝ) / (27500 * (A + (n : ℝ) ^ 2))))
        (contDiff_scaledTrainF ((k : ℝ) / (27500 * (A + (n : ℝ) ^ 2))))
        (moverClockStart k qs hm hJ θc hp hJp hn hK e)
        (1250 * (A + (n : ℝ) ^ 2) * (Real.pi / 2 - 1 / (k : ℝ)) - θ) ≤ 1 / 100
      ∧ 9 / 25 ≤ stepShift
        (contMDiff_add_const_smul
      (contMDiff_coupledEnergy (Matrix.reindex e e (((eventMoverH J m p)
            ⊗ₖ (1 : Matrix (ZMod (K + 1) × Fin 2) (ZMod (K + 1) × Fin 2) ℂ)
          + (1 : Matrix ((ZMod (J + 1) × Fin 2) × (ZMod (J + 1) × Fin 2)) ((ZMod (J + 1) × Fin 2) ×
              (ZMod (J + 1) × Fin 2)) ℂ)
            ⊗ₖ hopClockH T ((k : ℝ) / (250 * (A + (n : ℝ) ^ 2))))
          ⊗ₖ (1 : Matrix (ZMod (K + 1) × Fin 2) (ZMod (K + 1) × Fin 2) ℂ)))
        (Matrix.reindex e e (((moverMeetProj J (Real.pi / (k : ℝ)))
            ⊗ₖ (1 : Matrix (ZMod (K + 1) × Fin 2) (ZMod (K + 1) × Fin 2) ℂ))
          ⊗ₖ (1 : Matrix (ZMod (K + 1) × Fin 2) (ZMod (K + 1) × Fin 2) ℂ)))
        (scaledTrainF_periodic (1 / (15000 * (A + (n : ℝ) ^ 2))))
        (contDiff_scaledTrainF (1 / (15000 * (A + (n : ℝ) ^ 2)))))
      (contMDiff_controlObs (Matrix.reindex e e
        ((1 : Matrix (((ZMod (J + 1) × Fin 2) × (ZMod (J + 1) × Fin 2)) × (ZMod (K + 1) × Fin 2))
          (((ZMod (J + 1) × Fin 2) × (ZMod (J + 1) × Fin 2)) × (ZMod (K + 1) × Fin 2)) ℂ)
        ⊗ₖ (diracHam (L := K + 1) (fineHop n (K + 1)) 3
          - ((arenaObs (diracHam (L := K + 1) (fineHop n (K + 1)) 3)
            (chainRay (finePacket (L := K + 1) n 0) (finePacket_ne_zero hn hK)) : ℝ) : ℂ)
            • (1 : Matrix (ZMod (K + 1) × Fin 2) (ZMod (K + 1) × Fin 2) ℂ))))
        (gateWindow_periodic (1 / 6) (A / (375 * (k : ℝ) * (A + (n : ℝ) ^ 2)))
          (A / (7 * (k : ℝ) * (A + (n : ℝ) ^ 2))) (4 / 5))
        (contDiff_gateWindow (1 / 6) (A / (375 * (k : ℝ) * (A + (n : ℝ) ^ 2)))
          (A / (7 * (k : ℝ) * (A + (n : ℝ) ^ 2))) (4 / 5))) (1 : ℝ))
        (contMDiff_sectorEnergy (contMDiff_schrodingerHamiltonian (m := ∞)
      (Matrix.reindex e e (meetProj ((ZMod (J + 1) × Fin 2) × (ZMod (J + 1) × Fin 2)) K (14 / (k :
          ℝ))))))
        (scaledTrainF_periodic ((k : ℝ) / (27500 * (A + (n : ℝ) ^ 2))))
        (contDiff_scaledTrainF ((k : ℝ) / (27500 * (A + (n : ℝ) ^ 2))))
        (moverClockStart k qs hm hJ θc hp hJp hn hK e)
        (1250 * (A + (n : ℝ) ^ 2) * (Real.pi / 2 + 6 / (k : ℝ)) - θ)
      ∧ stepShift
        (contMDiff_add_const_smul
      (contMDiff_coupledEnergy (Matrix.reindex e e (((eventMoverH J m p)
            ⊗ₖ (1 : Matrix (ZMod (K + 1) × Fin 2) (ZMod (K + 1) × Fin 2) ℂ)
          + (1 : Matrix ((ZMod (J + 1) × Fin 2) × (ZMod (J + 1) × Fin 2)) ((ZMod (J + 1) × Fin 2) ×
              (ZMod (J + 1) × Fin 2)) ℂ)
            ⊗ₖ hopClockH T ((k : ℝ) / (250 * (A + (n : ℝ) ^ 2))))
          ⊗ₖ (1 : Matrix (ZMod (K + 1) × Fin 2) (ZMod (K + 1) × Fin 2) ℂ)))
        (Matrix.reindex e e (((moverMeetProj J (Real.pi / (k : ℝ)))
            ⊗ₖ (1 : Matrix (ZMod (K + 1) × Fin 2) (ZMod (K + 1) × Fin 2) ℂ))
          ⊗ₖ (1 : Matrix (ZMod (K + 1) × Fin 2) (ZMod (K + 1) × Fin 2) ℂ)))
        (scaledTrainF_periodic (1 / (15000 * (A + (n : ℝ) ^ 2))))
        (contDiff_scaledTrainF (1 / (15000 * (A + (n : ℝ) ^ 2)))))
      (contMDiff_controlObs (Matrix.reindex e e
        ((1 : Matrix (((ZMod (J + 1) × Fin 2) × (ZMod (J + 1) × Fin 2)) × (ZMod (K + 1) × Fin 2))
          (((ZMod (J + 1) × Fin 2) × (ZMod (J + 1) × Fin 2)) × (ZMod (K + 1) × Fin 2)) ℂ)
        ⊗ₖ (diracHam (L := K + 1) (fineHop n (K + 1)) 3
          - ((arenaObs (diracHam (L := K + 1) (fineHop n (K + 1)) 3)
            (chainRay (finePacket (L := K + 1) n 0) (finePacket_ne_zero hn hK)) : ℝ) : ℂ)
            • (1 : Matrix (ZMod (K + 1) × Fin 2) (ZMod (K + 1) × Fin 2) ℂ))))
        (gateWindow_periodic (1 / 6) (A / (375 * (k : ℝ) * (A + (n : ℝ) ^ 2)))
          (A / (7 * (k : ℝ) * (A + (n : ℝ) ^ 2))) (4 / 5))
        (contDiff_gateWindow (1 / 6) (A / (375 * (k : ℝ) * (A + (n : ℝ) ^ 2)))
          (A / (7 * (k : ℝ) * (A + (n : ℝ) ^ 2))) (4 / 5))) (1 : ℝ))
        (contMDiff_sectorEnergy (contMDiff_schrodingerHamiltonian (m := ∞)
      (Matrix.reindex e e (meetProj ((ZMod (J + 1) × Fin 2) × (ZMod (J + 1) × Fin 2)) K (14 / (k :
          ℝ))))))
        (scaledTrainF_periodic ((k : ℝ) / (27500 * (A + (n : ℝ) ^ 2))))
        (contDiff_scaledTrainF ((k : ℝ) / (27500 * (A + (n : ℝ) ^ 2))))
        (moverClockStart k qs hm hJ θc hp hJp hn hK e)
        (1250 * (A + (n : ℝ) ^ 2) * (Real.pi / 2 + 6 / (k : ℝ)) - θ) ≤ 2 / 3 := by
  have hk : 2 ≤ k := by omega
  have hkr : (2 : ℝ) ≤ k := by exact_mod_cast hk
  have hk5r : (5 : ℝ) ≤ k := by exact_mod_cast hk5
  have hk0 : (0 : ℝ) < k := by linarith
  have hmr : (0 : ℝ) < m := by exact_mod_cast hm
  have hnr : (0 : ℝ) < n := by exact_mod_cast hn
  have ha : (0 : ℝ) < A := by positivity
  have hb : (0 : ℝ) < (n : ℝ) ^ 2 := by positivity
  have hS : (0 : ℝ) < (A + (n : ℝ) ^ 2) := by positivity
  have hε0 : (0 : ℝ) ≤ 1 / (100 * (k : ℝ)) := by positivity
  have hρ0 : (0 : ℝ) ≤ ((k : ℝ) / (13750 * (A + (n : ℝ) ^ 2))) := by positivity
  have hπ0 := Real.pi_pos
  have hπ1 := Real.pi_gt_d2
  have hH' := (eventMoverH_isHermitian J m p)
  have hHc := hopClockH_isHermitian hT
    ((k : ℝ) / (250 * (A + (n : ℝ) ^ 2)))
  have hHR := diracHam_isHermitian (L := K + 1) (fineHop n (K + 1)) 3
  have hρe : -2 * (scaledTrainF_periodic ((k : ℝ) / (27500 * (A +
      (n : ℝ) ^ 2)))).deriv_periodic.lift
      (0 : AddCircle (1 : ℝ)) = ((k : ℝ) / (13750 * (A + (n : ℝ) ^ 2))) := by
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
  have hGdb := abs_releasedObs_le_two e (M := (meetProj ((ZMod (J + 1) × Fin 2) × (ZMod (J + 1) ×
      Fin 2)) K
      (14 / (k : ℝ))))
    (fun p => abs_arenaObs_coincProj_le_one _ _ _ p)
  have hmnr : 7 * (A + (n : ℝ) ^ 2) ≤ 3 * (k : ℝ) * (n : ℝ) ^ 2 := by
    exact_mod_cast hmn
  obtain ⟨-, -, -, -, -, o6, o7, -, -, -, -, -, -, -⟩ :=
    releasedLate_times ha hb hkr hmnr
  have hPh : (moverMeetProj J (Real.pi / (k : ℝ))).IsHermitian :=
    moverMeetProj_isHermitian J (Real.pi / (k : ℝ))
  have hta : 0 ≤ (1250 * (A + (n : ℝ) ^ 2) * (Real.pi / 2 - 1 / (k : ℝ)) - θ) :=
    sub_nonneg.2 (hθ1.trans o6)
  have ht2 : 0 ≤ (1250 * (A + (n : ℝ) ^ 2) * (Real.pi / 2 + 6 / (k : ℝ)) - θ) :=
    sub_nonneg.2 ((hθ1.trans o6).trans o7)
  have hab : (1250 * (A + (n : ℝ) ^ 2) * (Real.pi / 2 - 1 / (k : ℝ)) - θ)
      ≤ (1250 * (A + (n : ℝ) ^ 2) * (Real.pi / 2 + 6 / (k : ℝ)) - θ) :=
    sub_le_sub_right o7 θ
  have habs : |(scaledTrainF_periodic ((k : ℝ) / (27500 * (A +
      (n : ℝ) ^ 2)))).deriv_periodic.lift (0 : AddCircle (1 : ℝ))|
      = (k : ℝ) / (27500 * (A + (n : ℝ) ^ 2)) := by
    rw [scaledTrainF_deriv_lift_zero, abs_neg, abs_of_pos (by positivity)]
  obtain ⟨d1, -, -, -⟩ := releasedLate_detector_margin hS hkr
  obtain ⟨n1, n2⟩ := releasedMeetingHop_numbers θ hS hk5r
  have hsand : ∀ t, 0 ≤ t → t ≤ (1250 * (A + (n : ℝ) ^ 2) * (Real.pi / 2 + 6 /
      (k : ℝ)) - θ) →
      (1 - 1 / (200 * (k : ℝ))) * returnDetectorShift hH' hPh hHR
          (scaledTrainF_periodic (1 / (15000 * (A + (n : ℝ) ^ 2))))
              (scaledTrainF_periodic ((k : ℝ) / (27500 * (A + (n : ℝ) ^ 2))))
          (gateWindow (1 / 6) (A / (375 * (k : ℝ) * (A + (n : ℝ) ^ 2)))
          (A / (7 * (k : ℝ) * (A + (n : ℝ) ^ 2))) (4 / 5)) 1
          (regionProj (aheadArc (K + 1) (Real.pi / 2 + 1 / (2 * (k : ℝ))) (13 / (k : ℝ))))
          (prodRay (chainRay (finePacket (L := J + 1) m θc) (finePacket_ne_zero_at hm hJ θc))
        (chainRay (finePacket (L := J + 1) p (moverStart k p))
          (finePacket_ne_zero_at hp hJp (moverStart k p))))
          (chainRay (finePacket (L := K + 1) n 0) (finePacket_ne_zero hn hK)) (1 / 6)
          (0 : AddCircle (1 : ℝ)) (0 : AddCircle (1 : ℝ)) t
        ≤ stepShift
          (contMDiff_add_const_smul
        (contMDiff_coupledEnergy (Matrix.reindex e e (((eventMoverH J m p)
              ⊗ₖ (1 : Matrix (ZMod (K + 1) × Fin 2) (ZMod (K + 1) × Fin 2) ℂ)
            + (1 : Matrix ((ZMod (J + 1) × Fin 2) × (ZMod (J + 1) × Fin 2)) ((ZMod (J + 1) × Fin 2)
                × (ZMod (J + 1) × Fin 2)) ℂ)
              ⊗ₖ hopClockH T ((k : ℝ) / (250 * (A + (n : ℝ) ^ 2))))
            ⊗ₖ (1 : Matrix (ZMod (K + 1) × Fin 2) (ZMod (K + 1) × Fin 2) ℂ)))
          (Matrix.reindex e e (((moverMeetProj J (Real.pi / (k : ℝ)))
              ⊗ₖ (1 : Matrix (ZMod (K + 1) × Fin 2) (ZMod (K + 1) × Fin 2) ℂ))
            ⊗ₖ (1 : Matrix (ZMod (K + 1) × Fin 2) (ZMod (K + 1) × Fin 2) ℂ)))
          (scaledTrainF_periodic (1 / (15000 * (A + (n : ℝ) ^ 2))))
          (contDiff_scaledTrainF (1 / (15000 * (A + (n : ℝ) ^ 2)))))
        (contMDiff_controlObs (Matrix.reindex e e
          ((1 : Matrix (((ZMod (J + 1) × Fin 2) × (ZMod (J + 1) × Fin 2)) × (ZMod (K + 1) × Fin 2))
            (((ZMod (J + 1) × Fin 2) × (ZMod (J + 1) × Fin 2)) × (ZMod (K + 1) × Fin 2)) ℂ)
          ⊗ₖ (diracHam (L := K + 1) (fineHop n (K + 1)) 3
            - ((arenaObs (diracHam (L := K + 1) (fineHop n (K + 1)) 3)
              (chainRay (finePacket (L := K + 1) n 0) (finePacket_ne_zero hn hK)) : ℝ) : ℂ)
              • (1 : Matrix (ZMod (K + 1) × Fin 2) (ZMod (K + 1) × Fin 2) ℂ))))
          (gateWindow_periodic (1 / 6) (A / (375 * (k : ℝ) * (A + (n : ℝ) ^ 2)))
            (A / (7 * (k : ℝ) * (A + (n : ℝ) ^ 2))) (4 / 5))
          (contDiff_gateWindow (1 / 6) (A / (375 * (k : ℝ) * (A + (n : ℝ) ^ 2)))
            (A / (7 * (k : ℝ) * (A + (n : ℝ) ^ 2))) (4 / 5))) (1 : ℝ))
          (contMDiff_sectorEnergy (contMDiff_schrodingerHamiltonian (m := ∞)
        (Matrix.reindex e e (meetProj ((ZMod (J + 1) × Fin 2) × (ZMod (J + 1) × Fin 2)) K (14 / (k
            : ℝ))))))
          (scaledTrainF_periodic ((k : ℝ) / (27500 * (A + (n : ℝ) ^ 2))))
          (contDiff_scaledTrainF ((k : ℝ) / (27500 * (A + (n : ℝ) ^ 2))))
          (moverClockStart k qs hm hJ θc hp hJp hn hK e)
          t
      ∧ stepShift
          (contMDiff_add_const_smul
        (contMDiff_coupledEnergy (Matrix.reindex e e (((eventMoverH J m p)
              ⊗ₖ (1 : Matrix (ZMod (K + 1) × Fin 2) (ZMod (K + 1) × Fin 2) ℂ)
            + (1 : Matrix ((ZMod (J + 1) × Fin 2) × (ZMod (J + 1) × Fin 2)) ((ZMod (J + 1) × Fin 2)
                × (ZMod (J + 1) × Fin 2)) ℂ)
              ⊗ₖ hopClockH T ((k : ℝ) / (250 * (A + (n : ℝ) ^ 2))))
            ⊗ₖ (1 : Matrix (ZMod (K + 1) × Fin 2) (ZMod (K + 1) × Fin 2) ℂ)))
          (Matrix.reindex e e (((moverMeetProj J (Real.pi / (k : ℝ)))
              ⊗ₖ (1 : Matrix (ZMod (K + 1) × Fin 2) (ZMod (K + 1) × Fin 2) ℂ))
            ⊗ₖ (1 : Matrix (ZMod (K + 1) × Fin 2) (ZMod (K + 1) × Fin 2) ℂ)))
          (scaledTrainF_periodic (1 / (15000 * (A + (n : ℝ) ^ 2))))
          (contDiff_scaledTrainF (1 / (15000 * (A + (n : ℝ) ^ 2)))))
        (contMDiff_controlObs (Matrix.reindex e e
          ((1 : Matrix (((ZMod (J + 1) × Fin 2) × (ZMod (J + 1) × Fin 2)) × (ZMod (K + 1) × Fin 2))
            (((ZMod (J + 1) × Fin 2) × (ZMod (J + 1) × Fin 2)) × (ZMod (K + 1) × Fin 2)) ℂ)
          ⊗ₖ (diracHam (L := K + 1) (fineHop n (K + 1)) 3
            - ((arenaObs (diracHam (L := K + 1) (fineHop n (K + 1)) 3)
              (chainRay (finePacket (L := K + 1) n 0) (finePacket_ne_zero hn hK)) : ℝ) : ℂ)
              • (1 : Matrix (ZMod (K + 1) × Fin 2) (ZMod (K + 1) × Fin 2) ℂ))))
          (gateWindow_periodic (1 / 6) (A / (375 * (k : ℝ) * (A + (n : ℝ) ^ 2)))
            (A / (7 * (k : ℝ) * (A + (n : ℝ) ^ 2))) (4 / 5))
          (contDiff_gateWindow (1 / 6) (A / (375 * (k : ℝ) * (A + (n : ℝ) ^ 2)))
            (A / (7 * (k : ℝ) * (A + (n : ℝ) ^ 2))) (4 / 5))) (1 : ℝ))
          (contMDiff_sectorEnergy (contMDiff_schrodingerHamiltonian (m := ∞)
        (Matrix.reindex e e (meetProj ((ZMod (J + 1) × Fin 2) × (ZMod (J + 1) × Fin 2)) K (14 / (k
            : ℝ))))))
          (scaledTrainF_periodic ((k : ℝ) / (27500 * (A + (n : ℝ) ^ 2))))
          (contDiff_scaledTrainF ((k : ℝ) / (27500 * (A + (n : ℝ) ^ 2))))
          (moverClockStart k qs hm hJ θc hp hJp hn hK e)
          t
        ≤ returnDetectorShift hH' hPh hHR
          (scaledTrainF_periodic (1 / (15000 * (A + (n : ℝ) ^ 2))))
              (scaledTrainF_periodic ((k : ℝ) / (27500 * (A + (n : ℝ) ^ 2))))
          (gateWindow (1 / 6) (A / (375 * (k : ℝ) * (A + (n : ℝ) ^ 2)))
          (A / (7 * (k : ℝ) * (A + (n : ℝ) ^ 2))) (4 / 5)) 1
          (regionProj (aheadArc (K + 1) (Real.pi / 2 - 1 / (2 * (k : ℝ))) (15 / (k : ℝ))))
          (prodRay (chainRay (finePacket (L := J + 1) m θc) (finePacket_ne_zero_at hm hJ θc))
        (chainRay (finePacket (L := J + 1) p (moverStart k p))
          (finePacket_ne_zero_at hp hJp (moverStart k p))))
          (chainRay (finePacket (L := K + 1) n 0) (finePacket_ne_zero hn hK)) (1 / 6)
          (0 : AddCircle (1 : ℝ)) (0 : AddCircle (1 : ℝ)) t
          + ((k : ℝ) / (13750 * (A + (n : ℝ) ^ 2))) * (1 / (200 * (k : ℝ))
              * t) := fun t h0 h1 => by
    have h := stepShift_released_between e (kronecker_add_isHermitian hH' hHc)
      (kronecker_isHermitian hPh (Matrix.isHermitian_one :
        (1 : Matrix (ZMod (K + 1) × Fin 2) (ZMod (K + 1) × Fin 2) ℂ).IsHermitian)) hHR
      (scaledTrainF_periodic (1 / (15000 * (A + (n : ℝ) ^ 2))))
      (gateWindow_periodic (1 / 6) (A / (375 * (k : ℝ) * (A + (n : ℝ) ^ 2)))
        (A / (7 * (k : ℝ) * (A + (n : ℝ) ^ 2))) (4 / 5))
      (scaledTrainF_periodic ((k : ℝ) / (27500 * (A + (n : ℝ) ^ 2))))
          (contDiff_scaledTrainF _)
      (contDiff_gateWindow (1 / 6) (A / (375 * (k : ℝ) * (A + (n : ℝ) ^ 2)))
        (A / (7 * (k : ℝ) * (A + (n : ℝ) ^ 2))) (4 / 5))
      (contDiff_scaledTrainF ((k : ℝ) / (27500 * (A + (n : ℝ) ^ 2)))) 1
      (meetProj ((ZMod (J + 1) × Fin 2) × (ZMod (J + 1) × Fin 2)) K (14 / (k : ℝ)))
      (regionProj (aheadArc (K + 1) (Real.pi / 2 + 1 / (2 * (k : ℝ))) (13 / (k : ℝ))))
      (regionProj (aheadArc (K + 1) (Real.pi / 2 - 1 / (2 * (k : ℝ))) (15 / (k : ℝ))))
      (prodRay (prodRay (chainRay (finePacket (L := J + 1) m θc) (finePacket_ne_zero_at hm hJ θc))
        (chainRay (finePacket (L := J + 1) p (moverStart k p))
          (finePacket_ne_zero_at hp hJp (moverStart k p)))) (hopClockRay qs))
      (chainRay (finePacket (L := K + 1) n 0) (finePacket_ne_zero hn hK)) (1 / 6)
      (0 : AddCircle (1 : ℝ))
      ((((1 / 12 : ℝ) : ℝ) : AddCircle (1 : ℝ)), (0 : AddCircle (1 : ℝ)))
      (scaledTrainF_lift_zero _) (by rw [hρe]; exact hρ0)
      (ε := 1 / (200 * (k : ℝ)))
      (T := (1250 * (A + (n : ℝ) ^ 2) * (Real.pi / 2 + 6 / (k : ℝ)) - θ))
      (fun u hu0 huT => by
        rw [arenaKick_idxCarrierU_kronecker_add_prodRay hH' hPh hHc, arenaKick_hopClockRay hT]
        exact arenaObs_meetProj_between (by omega) _ _ _ _ (hloc u hu0 huT)) h0 h1
    rw [returnDetectorShift_kronecker_add hH' hPh hHc hHR,
      returnDetectorShift_kronecker_add hH' hPh hHc hHR] at h
    rw [← hρe]
    exact h
  obtain ⟨u1, -⟩ := released_moverRegion_shift_bounds hp hJp hmp hA hA0 hk hm hn hmk hmn hmn' hJ hK
      hθc hθc0 hθ0 hθ1
    (Q := (regionProj (aheadArc (K + 1) (Real.pi / 2 - 1 / (2 * (k : ℝ))) (15 / (k : ℝ)))))
    (arenaObs_regionProj_nonneg _) (arenaObs_regionProj_le_one _)
    (ε' := 1 / (200 * (k : ℝ))) (q' := 0)
    (fun τ h0 h1 => arenaObs_outerArc_finePacket_le hn hK hk5 hnk h0 h1)
    (fun τ _ _ => arenaObs_regionProj_nonneg _ _)
  obtain ⟨-, i2⟩ := released_moverRegion_shift_bounds hp hJp hmp hA hA0 hk hm hn hmk hmn hmn' hJ hK
      hθc hθc0 hθ0 hθ1
    (Q := (regionProj (aheadArc (K + 1) (Real.pi / 2 + 1 / (2 * (k : ℝ))) (13 / (k : ℝ)))))
    (arenaObs_regionProj_nonneg _) (arenaObs_regionProj_le_one _)
    (ε' := 1) (q' := 1 - 1 / (200 * (k : ℝ)))
    (fun τ _ _ => arenaObs_regionProj_le_one _ _)
    (fun τ h0 h1 => le_arenaObs_innerArc_finePacket hn hK hk5 hnk h0 h1)
  have s1 := (hsand _ hta hab).2
  have s2 := (hsand _ ht2 le_rfl).1
  have a1 : stepShift
        (contMDiff_add_const_smul
      (contMDiff_coupledEnergy (Matrix.reindex e e (((eventMoverH J m p)
            ⊗ₖ (1 : Matrix (ZMod (K + 1) × Fin 2) (ZMod (K + 1) × Fin 2) ℂ)
          + (1 : Matrix ((ZMod (J + 1) × Fin 2) × (ZMod (J + 1) × Fin 2)) ((ZMod (J + 1) × Fin 2) ×
              (ZMod (J + 1) × Fin 2)) ℂ)
            ⊗ₖ hopClockH T ((k : ℝ) / (250 * (A + (n : ℝ) ^ 2))))
          ⊗ₖ (1 : Matrix (ZMod (K + 1) × Fin 2) (ZMod (K + 1) × Fin 2) ℂ)))
        (Matrix.reindex e e (((moverMeetProj J (Real.pi / (k : ℝ)))
            ⊗ₖ (1 : Matrix (ZMod (K + 1) × Fin 2) (ZMod (K + 1) × Fin 2) ℂ))
          ⊗ₖ (1 : Matrix (ZMod (K + 1) × Fin 2) (ZMod (K + 1) × Fin 2) ℂ)))
        (scaledTrainF_periodic (1 / (15000 * (A + (n : ℝ) ^ 2))))
        (contDiff_scaledTrainF (1 / (15000 * (A + (n : ℝ) ^ 2)))))
      (contMDiff_controlObs (Matrix.reindex e e
        ((1 : Matrix (((ZMod (J + 1) × Fin 2) × (ZMod (J + 1) × Fin 2)) × (ZMod (K + 1) × Fin 2))
          (((ZMod (J + 1) × Fin 2) × (ZMod (J + 1) × Fin 2)) × (ZMod (K + 1) × Fin 2)) ℂ)
        ⊗ₖ (diracHam (L := K + 1) (fineHop n (K + 1)) 3
          - ((arenaObs (diracHam (L := K + 1) (fineHop n (K + 1)) 3)
            (chainRay (finePacket (L := K + 1) n 0) (finePacket_ne_zero hn hK)) : ℝ) : ℂ)
            • (1 : Matrix (ZMod (K + 1) × Fin 2) (ZMod (K + 1) × Fin 2) ℂ))))
        (gateWindow_periodic (1 / 6) (A / (375 * (k : ℝ) * (A + (n : ℝ) ^ 2)))
          (A / (7 * (k : ℝ) * (A + (n : ℝ) ^ 2))) (4 / 5))
        (contDiff_gateWindow (1 / 6) (A / (375 * (k : ℝ) * (A + (n : ℝ) ^ 2)))
          (A / (7 * (k : ℝ) * (A + (n : ℝ) ^ 2))) (4 / 5))) (1 : ℝ))
        (contMDiff_sectorEnergy (contMDiff_schrodingerHamiltonian (m := ∞)
      (Matrix.reindex e e (meetProj ((ZMod (J + 1) × Fin 2) × (ZMod (J + 1) × Fin 2)) K (14 / (k :
          ℝ))))))
        (scaledTrainF_periodic ((k : ℝ) / (27500 * (A + (n : ℝ) ^ 2))))
        (contDiff_scaledTrainF ((k : ℝ) / (27500 * (A + (n : ℝ) ^ 2))))
        (moverClockStart k qs hm hJ θc hp hJp hn hK e)
        (1250 * (A + (n : ℝ) ^ 2) * (Real.pi / 2 - 1 / (k : ℝ)) - θ)
      ≤ ((k : ℝ) / (13750 * (A + (n : ℝ) ^ 2))) * (1 / (100 * (k : ℝ)) * (1250 *
          (A + (n : ℝ) ^ 2) * (Real.pi / 2 - 1 / (k : ℝ)) - θ)) := by
    have h := s1.trans (add_le_add u1 le_rfl)
    have e : ((k : ℝ) / (13750 * (A + (n : ℝ) ^ 2))) * (1 / (100 * (k : ℝ)) * (1250 *
        (A + (n : ℝ) ^ 2) * (Real.pi / 2 - 1 / (k : ℝ)) - θ))
        = ((k : ℝ) / (13750 * (A + (n : ℝ) ^ 2))) * (1 / (200 * (k : ℝ)) * (1250 *
            (A + (n : ℝ) ^ 2) * (Real.pi / 2 - 1 / (k : ℝ)) - θ))
          + ((k : ℝ) / (13750 * (A + (n : ℝ) ^ 2))) * (1 / (200 * (k : ℝ)) * (1250 *
              (A + (n : ℝ) ^ 2) * (Real.pi / 2 - 1 / (k : ℝ)) - θ)) := by
      rw [e100]
      ring
    rw [e]
    exact h
  have b1 := a1.trans ((mul_le_mul_of_nonneg_left
    (mul_le_mul_of_nonneg_left (sub_le_self _ hθ0) hε0) hρ0).trans d1)
  have a2 := mul_le_mul_of_nonneg_left i2 hε1
  have e1 : |stepShift
        (contMDiff_add_const_smul
      (contMDiff_coupledEnergy (Matrix.reindex e e (((eventMoverH J m p)
            ⊗ₖ (1 : Matrix (ZMod (K + 1) × Fin 2) (ZMod (K + 1) × Fin 2) ℂ)
          + (1 : Matrix ((ZMod (J + 1) × Fin 2) × (ZMod (J + 1) × Fin 2)) ((ZMod (J + 1) × Fin 2) ×
              (ZMod (J + 1) × Fin 2)) ℂ)
            ⊗ₖ hopClockH T ((k : ℝ) / (250 * (A + (n : ℝ) ^ 2))))
          ⊗ₖ (1 : Matrix (ZMod (K + 1) × Fin 2) (ZMod (K + 1) × Fin 2) ℂ)))
        (Matrix.reindex e e (((moverMeetProj J (Real.pi / (k : ℝ)))
            ⊗ₖ (1 : Matrix (ZMod (K + 1) × Fin 2) (ZMod (K + 1) × Fin 2) ℂ))
          ⊗ₖ (1 : Matrix (ZMod (K + 1) × Fin 2) (ZMod (K + 1) × Fin 2) ℂ)))
        (scaledTrainF_periodic (1 / (15000 * (A + (n : ℝ) ^ 2))))
        (contDiff_scaledTrainF (1 / (15000 * (A + (n : ℝ) ^ 2)))))
      (contMDiff_controlObs (Matrix.reindex e e
        ((1 : Matrix (((ZMod (J + 1) × Fin 2) × (ZMod (J + 1) × Fin 2)) × (ZMod (K + 1) × Fin 2))
          (((ZMod (J + 1) × Fin 2) × (ZMod (J + 1) × Fin 2)) × (ZMod (K + 1) × Fin 2)) ℂ)
        ⊗ₖ (diracHam (L := K + 1) (fineHop n (K + 1)) 3
          - ((arenaObs (diracHam (L := K + 1) (fineHop n (K + 1)) 3)
            (chainRay (finePacket (L := K + 1) n 0) (finePacket_ne_zero hn hK)) : ℝ) : ℂ)
            • (1 : Matrix (ZMod (K + 1) × Fin 2) (ZMod (K + 1) × Fin 2) ℂ))))
        (gateWindow_periodic (1 / 6) (A / (375 * (k : ℝ) * (A + (n : ℝ) ^ 2)))
          (A / (7 * (k : ℝ) * (A + (n : ℝ) ^ 2))) (4 / 5))
        (contDiff_gateWindow (1 / 6) (A / (375 * (k : ℝ) * (A + (n : ℝ) ^ 2)))
          (A / (7 * (k : ℝ) * (A + (n : ℝ) ^ 2))) (4 / 5))) (1 : ℝ))
        (contMDiff_sectorEnergy (contMDiff_schrodingerHamiltonian (m := ∞)
      (Matrix.reindex e e (meetProj ((ZMod (J + 1) × Fin 2) × (ZMod (J + 1) × Fin 2)) K (14 / (k :
          ℝ))))))
        (scaledTrainF_periodic ((k : ℝ) / (27500 * (A + (n : ℝ) ^ 2))))
        (contDiff_scaledTrainF ((k : ℝ) / (27500 * (A + (n : ℝ) ^ 2))))
        (moverClockStart k qs hm hJ θc hp hJp hn hK e)
        (1250 * (A + (n : ℝ) ^ 2) * (Real.pi / 2 + 6 / (k : ℝ)) - θ)
      - stepShift
        (contMDiff_add_const_smul
      (contMDiff_coupledEnergy (Matrix.reindex e e (((eventMoverH J m p)
            ⊗ₖ (1 : Matrix (ZMod (K + 1) × Fin 2) (ZMod (K + 1) × Fin 2) ℂ)
          + (1 : Matrix ((ZMod (J + 1) × Fin 2) × (ZMod (J + 1) × Fin 2)) ((ZMod (J + 1) × Fin 2) ×
              (ZMod (J + 1) × Fin 2)) ℂ)
            ⊗ₖ hopClockH T ((k : ℝ) / (250 * (A + (n : ℝ) ^ 2))))
          ⊗ₖ (1 : Matrix (ZMod (K + 1) × Fin 2) (ZMod (K + 1) × Fin 2) ℂ)))
        (Matrix.reindex e e (((moverMeetProj J (Real.pi / (k : ℝ)))
            ⊗ₖ (1 : Matrix (ZMod (K + 1) × Fin 2) (ZMod (K + 1) × Fin 2) ℂ))
          ⊗ₖ (1 : Matrix (ZMod (K + 1) × Fin 2) (ZMod (K + 1) × Fin 2) ℂ)))
        (scaledTrainF_periodic (1 / (15000 * (A + (n : ℝ) ^ 2))))
        (contDiff_scaledTrainF (1 / (15000 * (A + (n : ℝ) ^ 2)))))
      (contMDiff_controlObs (Matrix.reindex e e
        ((1 : Matrix (((ZMod (J + 1) × Fin 2) × (ZMod (J + 1) × Fin 2)) × (ZMod (K + 1) × Fin 2))
          (((ZMod (J + 1) × Fin 2) × (ZMod (J + 1) × Fin 2)) × (ZMod (K + 1) × Fin 2)) ℂ)
        ⊗ₖ (diracHam (L := K + 1) (fineHop n (K + 1)) 3
          - ((arenaObs (diracHam (L := K + 1) (fineHop n (K + 1)) 3)
            (chainRay (finePacket (L := K + 1) n 0) (finePacket_ne_zero hn hK)) : ℝ) : ℂ)
            • (1 : Matrix (ZMod (K + 1) × Fin 2) (ZMod (K + 1) × Fin 2) ℂ))))
        (gateWindow_periodic (1 / 6) (A / (375 * (k : ℝ) * (A + (n : ℝ) ^ 2)))
          (A / (7 * (k : ℝ) * (A + (n : ℝ) ^ 2))) (4 / 5))
        (contDiff_gateWindow (1 / 6) (A / (375 * (k : ℝ) * (A + (n : ℝ) ^ 2)))
          (A / (7 * (k : ℝ) * (A + (n : ℝ) ^ 2))) (4 / 5))) (1 : ℝ))
        (contMDiff_sectorEnergy (contMDiff_schrodingerHamiltonian (m := ∞)
      (Matrix.reindex e e (meetProj ((ZMod (J + 1) × Fin 2) × (ZMod (J + 1) × Fin 2)) K (14 / (k :
          ℝ))))))
        (scaledTrainF_periodic ((k : ℝ) / (27500 * (A + (n : ℝ) ^ 2))))
        (contDiff_scaledTrainF ((k : ℝ) / (27500 * (A + (n : ℝ) ^ 2))))
        (moverClockStart k qs hm hJ θc hp hJp hn hK e)
        (1250 * (A + (n : ℝ) ^ 2) * (Real.pi / 2 - 1 / (k : ℝ)) - θ)|
      ≤ |(scaledTrainF_periodic ((k : ℝ) / (27500 * (A +
          (n : ℝ) ^ 2)))).deriv_periodic.lift (0 : AddCircle (1 : ℝ))|
        * (2 * ((1250 * (A + (n : ℝ) ^ 2) * (Real.pi / 2 + 6 / (k : ℝ)) - θ)
          - (1250 * (A + (n : ℝ) ^ 2) * (Real.pi / 2 - 1 / (k : ℝ)) - θ))) :=
    abs_stepShift_sub_le _ _ _ _ hGdb (moverClockStart k qs hm hJ θc hp hJp hn hK e) hab
  rw [habs, n2] at e1
  have e3 := (abs_le.1 e1).2
  exact ⟨b1, n1.trans (a2.trans s2), by linarith⟩

set_option synthInstance.maxSize 1024 in
/-- **The tick readout of the arena in which the target travels**: `targetEventReadout` with
the energy of the event carrier and the target replaced by `eventMoverH J m p` and every
strength taken with the real `A` (the closing index) in place of `m²`. Pointer `0` is the
event's, coupled to the observable `P` of the event carrier and the target; pointer `1` the
receiver's detector; pointer `2` the stamp's. -/
def moverEventReadout {J K : ℕ} (T : Matrix (ZMod (K + 1)) (ZMod (K + 1)) ℂ)
    (A : ℝ) (m p k : ℕ) {n : ℕ} (hn : 0 < n)
    (hK : 640000 * n ^ 3 ≤ K + 1) (P : Matrix ((ZMod (J + 1) × Fin 2) × (ZMod (J + 1) × Fin 2))
        ((ZMod (J + 1) × Fin 2) × (ZMod (J + 1) × Fin 2)) ℂ)
    (e : (((ZMod (J + 1) × Fin 2) × (ZMod (J + 1) × Fin 2)) × (ZMod (K + 1) × Fin 2)) × (ZMod (K +
        1) × Fin 2)
      ≃ Fin (N + 1)) :=
  stampReadout
    (contMDiff_add_const_smul
      (contMDiff_coupledEnergy (Matrix.reindex e e (((eventMoverH J m p)
            ⊗ₖ (1 : Matrix (ZMod (K + 1) × Fin 2) (ZMod (K + 1) × Fin 2) ℂ)
          + (1 : Matrix ((ZMod (J + 1) × Fin 2) × (ZMod (J + 1) × Fin 2)) ((ZMod (J + 1) × Fin 2) ×
              (ZMod (J + 1) × Fin 2)) ℂ)
            ⊗ₖ hopClockH T ((k : ℝ) / (250 * (A + (n : ℝ) ^ 2))))
          ⊗ₖ (1 : Matrix (ZMod (K + 1) × Fin 2) (ZMod (K + 1) × Fin 2) ℂ)))
        (Matrix.reindex e e ((P
            ⊗ₖ (1 : Matrix (ZMod (K + 1) × Fin 2) (ZMod (K + 1) × Fin 2) ℂ))
          ⊗ₖ (1 : Matrix (ZMod (K + 1) × Fin 2) (ZMod (K + 1) × Fin 2) ℂ)))
        (scaledTrainF_periodic (1 / (15000 * (A + (n : ℝ) ^ 2))))
        (contDiff_scaledTrainF (1 / (15000 * (A + (n : ℝ) ^ 2)))))
      (contMDiff_controlObs (Matrix.reindex e e
        ((1 : Matrix (((ZMod (J + 1) × Fin 2) × (ZMod (J + 1) × Fin 2)) × (ZMod (K + 1) × Fin 2))
          (((ZMod (J + 1) × Fin 2) × (ZMod (J + 1) × Fin 2)) × (ZMod (K + 1) × Fin 2)) ℂ)
        ⊗ₖ (diracHam (L := K + 1) (fineHop n (K + 1)) 3
          - ((arenaObs (diracHam (L := K + 1) (fineHop n (K + 1)) 3)
            (chainRay (finePacket (L := K + 1) n 0) (finePacket_ne_zero hn hK)) : ℝ) : ℂ)
            • (1 : Matrix (ZMod (K + 1) × Fin 2) (ZMod (K + 1) × Fin 2) ℂ))))
        (gateWindow_periodic (1 / 6) (A / (375 * (k : ℝ) * (A + (n : ℝ) ^ 2)))
          (A / (7 * (k : ℝ) * (A + (n : ℝ) ^ 2))) (4 / 5))
        (contDiff_gateWindow (1 / 6) (A / (375 * (k : ℝ) * (A + (n : ℝ) ^ 2)))
          (A / (7 * (k : ℝ) * (A + (n : ℝ) ^ 2))) (4 / 5))) (1 : ℝ))
    (contMDiff_sectorEnergy (contMDiff_schrodingerHamiltonian (m := ∞)
      (Matrix.reindex e e (meetProj ((ZMod (J + 1) × Fin 2) × (ZMod (J + 1) × Fin 2)) K (14 / (k :
          ℝ))))))
    (contMDiff_sectorEnergy (contMDiff_schrodingerHamiltonian (m := ∞)
      (Matrix.reindex e e (placedClockY ((ZMod (J + 1) × Fin 2) × (ZMod (J + 1) × Fin 2)) (ZMod (K
          + 1))
        (ZMod (K + 1) × Fin 2)))))
    (scaledTrainF_periodic ((k : ℝ) / (27500 * (A + (n : ℝ) ^ 2))))
    (contDiff_scaledTrainF ((k : ℝ) / (27500 * (A + (n : ℝ) ^ 2))))
    (scaledTrainF_periodic ((k : ℝ) / (2000 * (A + (n : ℝ) ^ 2))))
    (contDiff_scaledTrainF ((k : ℝ) / (2000 * (A + (n : ℝ) ^ 2))))
    (arcWindow_periodic (1 / 6) (7 / 30) (1 / 6)) (contDiff_arcWindow (1 / 6) (7 / 30) (1 / 6))

set_option synthInstance.maxSize 1024 in
/-- ★★★ **A meeting with a target that travels stops a clock's count at another place.**
The event carrier's packet of index `m`, advanced by `θc`, and a target that is the fine
packet of index `p ≥ 2m`, started at the angle `π/2 + π/k`; the event pointer is coupled to
the meeting projector "the event carrier is within the angle `π/k` of the target". Its record
releases the return carrier, whose arrival at the clock stops the stamp, as in UD-301. With
`A` the closing index (`A (p² − m²) = m² p²`) and `θ = (A/m²) θc`: for `k ≥ 5`,
`m ≥ 400 k³`, `n ≥ 800 k³`, `A ≤ n²`, a clock that stays where it is, and
`0 ≤ θ ≤ 1250 A (π/2 − 1/k)`, there is an open set of starts of the whole arena, containing
the prepared start, such that from each of its starts, on whatever fibre, at every flow time
`t` of `[1250 (A + n²)(π/2 + 6/k) − θ, 1250 (A + n²)(π/2 + 8/k) − θ]`, there is a number `c`
for which the three facts "the detector has counted `0` at `1250 (A + n²)(π/2 − 1/k) − θ`",
"the detector has counted `1` at `1250 (A + n²)(π/2 + 6/k) − θ`" and "the stamp has counted
`c` at `t`" are recorded facts of the one run, and `|2π c − R (625π (A + n²) − θ)| ≤ 62π`,
`R = k/(250 (A + n²))`. -/
theorem released_travellingTarget_open_starts {J K m p n k : ℕ} {A θc : ℝ}
    (hp : 0 < p) (hJp : 640000 * p ^ 3 ≤ J + 1) (hmp : 2 * m ≤ p)
    (hA : A * ((p : ℝ) ^ 2 - (m : ℝ) ^ 2) = (m : ℝ) ^ 2 * (p : ℝ) ^ 2) (hA0 : 0 < A)
    {T : Matrix (ZMod (K + 1)) (ZMod (K + 1)) ℂ} (hT : T.IsHermitian)
    (qs : GenArena (ZMod (K + 1))) (hk5 : 5 ≤ k) (hm : 0 < m)
    (hn : 0 < n) (hmk : 400 * k ^ 3 ≤ m) (hnk : 800 * k ^ 3 ≤ n)
    (hmn : 7 * (A + (n : ℝ) ^ 2) ≤ 3 * (k : ℝ) * (n : ℝ) ^ 2)
    (hmn' : A ≤ (n : ℝ) ^ 2) (hJ : 640000 * m ^ 3 ≤ J + 1)
    (hK : 640000 * n ^ 3 ≤ K + 1) {θ : ℝ} (hθc : θ = A / (m : ℝ) ^ 2 * θc)
    (hθc0 : 0 ≤ θc) (hθ0 : 0 ≤ θ)
    (hθ1 : θ ≤ 1250 * A * (Real.pi / 2 - 1 / (k : ℝ)))
    (e : (((ZMod (J + 1) × Fin 2) × (ZMod (J + 1) × Fin 2)) × (ZMod (K + 1) × Fin 2)) × (ZMod (K +
        1) × Fin 2)
      ≃ Fin (N + 1))
    (hloc : ∀ u, 0 ≤ u → u ≤ (1250 * (A + (n : ℝ) ^ 2) * (Real.pi / 2 + 6 / (k : ℝ))
        - θ) →
      1 - 1 / (200 * (k : ℝ)) ≤ ∑ s ∈ (aheadArc (K + 1) (Real.pi / 2 - 1 / (2 * (k : ℝ))) (1 /
          (k : ℝ))),
        arenaObs (siteSel (id : ZMod (K + 1) → ZMod (K + 1)) s)
          (arenaKick (idxFreeU hT u) qs)) :
    ∃ U : Set (TriSigma N), IsOpen U
      ∧ (moverOneRunStart k qs hm hJ θc hp hJp hn hK e) ∈ U
      ∧ ∀ z ∈ U,
        ∀ t, (1250 * (A + (n : ℝ) ^ 2) * (Real.pi / 2 + 6 / (k : ℝ)) - θ) ≤ t →
        t ≤ (1250 * (A + (n : ℝ) ^ 2) * (Real.pi / 2 + 8 / (k : ℝ)) - θ) →
        ∃ c : ℕ, z ∈ compatibleSet (moverEventReadout T A m p k hn hK
            (moverMeetProj J (Real.pi / (k : ℝ))) e).semantics
              [TickReadout.startFact (1 : Fin 3)
                  (1250 * (A + (n : ℝ) ^ 2) * (Real.pi / 2 - 1 / (k : ℝ)) - θ) 0,
                TickReadout.startFact (1 : Fin 3)
                  (1250 * (A + (n : ℝ) ^ 2) * (Real.pi / 2 + 6 / (k : ℝ)) - θ) 1,
                TickReadout.startFact (2 : Fin 3) t c]
          ∧ |(c : ℝ) * (2 * Real.pi)
              - ((k : ℝ) / (250 * (A + (n : ℝ) ^ 2)))
                * (625 * Real.pi * (A + (n : ℝ) ^ 2) - θ)|
            ≤ 62 * Real.pi := by
  have hk : 2 ≤ k := by omega
  have hkr : (2 : ℝ) ≤ k := by exact_mod_cast hk
  have hk0 : (0 : ℝ) < k := by linarith
  have hmr : (0 : ℝ) < m := by exact_mod_cast hm
  have hnr : (0 : ℝ) < n := by exact_mod_cast hn
  have ha : (0 : ℝ) < A := by positivity
  have hb : (0 : ℝ) < (n : ℝ) ^ 2 := by positivity
  have hS : (0 : ℝ) < (A + (n : ℝ) ^ 2) := by positivity
  have hmnr : 7 * (A + (n : ℝ) ^ 2) ≤ 3 * (k : ℝ) * (n : ℝ) ^ 2 := by
    exact_mod_cast hmn
  have hR : (0 : ℝ) < ((k : ℝ) / (250 * (A + (n : ℝ) ^ 2))) := by positivity
  have hρ0 : (0 : ℝ) < ((k : ℝ) / (1000 * (A + (n : ℝ) ^ 2))) := by positivity
  have hρe : -2 * (scaledTrainF_periodic
      ((k : ℝ) / (2000 * (A + (n : ℝ) ^ 2)))).deriv_periodic.lift
      (0 : AddCircle (1 : ℝ)) = ((k : ℝ) / (1000 * (A + (n : ℝ) ^ 2))) := by
    rw [scaledTrainF_deriv_lift_zero]
    field_simp
    ring
  obtain ⟨-, n2, -, -, -, n8⟩ := releasedReading_numbers ha hb hkr hmnr
  obtain ⟨-, -, -, -, -, o6, o7, -, -, -, -, -, -, -⟩ :=
    releasedLate_times ha hb hkr hmnr
  obtain ⟨m1, m2, m3⟩ := releasedStamp_numbers θ ha hb hkr
  have hπ0 := Real.pi_pos
  have hπ1 := Real.pi_gt_d2
  have hH' := (eventMoverH_isHermitian J m p)
  have hPh : (moverMeetProj J (Real.pi / (k : ℝ))).IsHermitian :=
    moverMeetProj_isHermitian J (Real.pi / (k : ℝ))
  have hHc := hopClockH_isHermitian hT
    ((k : ℝ) / (250 * (A + (n : ℝ) ^ 2)))
  have hHR := diracHam_isHermitian (L := K + 1) (fineHop n (K + 1)) 3
  have hta : 0 ≤ (1250 * (A + (n : ℝ) ^ 2) * (Real.pi / 2 - 1 / (k : ℝ)) - θ) :=
    sub_nonneg.2 (hθ1.trans o6)
  have ht2 : 0 ≤ (1250 * (A + (n : ℝ) ^ 2) * (Real.pi / 2 + 6 / (k : ℝ)) - θ) :=
    sub_nonneg.2 ((hθ1.trans o6).trans o7)
  have hab : (1250 * (A + (n : ℝ) ^ 2) * (Real.pi / 2 - 1 / (k : ℝ)) - θ)
      ≤ (1250 * (A + (n : ℝ) ^ 2) * (Real.pi / 2 + 6 / (k : ℝ)) - θ) :=
    sub_le_sub_right o7 θ
  have hHs := contMDiff_add_const_smul
      (contMDiff_coupledEnergy (Matrix.reindex e e (((eventMoverH J m p)
            ⊗ₖ (1 : Matrix (ZMod (K + 1) × Fin 2) (ZMod (K + 1) × Fin 2) ℂ)
          + (1 : Matrix ((ZMod (J + 1) × Fin 2) × (ZMod (J + 1) × Fin 2)) ((ZMod (J + 1) × Fin 2) ×
              (ZMod (J + 1) × Fin 2)) ℂ)
            ⊗ₖ hopClockH T ((k : ℝ) / (250 * (A + (n : ℝ) ^ 2))))
          ⊗ₖ (1 : Matrix (ZMod (K + 1) × Fin 2) (ZMod (K + 1) × Fin 2) ℂ)))
        (Matrix.reindex e e (((moverMeetProj J (Real.pi / (k : ℝ)))
            ⊗ₖ (1 : Matrix (ZMod (K + 1) × Fin 2) (ZMod (K + 1) × Fin 2) ℂ))
          ⊗ₖ (1 : Matrix (ZMod (K + 1) × Fin 2) (ZMod (K + 1) × Fin 2) ℂ)))
        (scaledTrainF_periodic (1 / (15000 * (A + (n : ℝ) ^ 2))))
        (contDiff_scaledTrainF (1 / (15000 * (A + (n : ℝ) ^ 2)))))
      (contMDiff_controlObs (Matrix.reindex e e
        ((1 : Matrix (((ZMod (J + 1) × Fin 2) × (ZMod (J + 1) × Fin 2)) × (ZMod (K + 1) × Fin 2))
          (((ZMod (J + 1) × Fin 2) × (ZMod (J + 1) × Fin 2)) × (ZMod (K + 1) × Fin 2)) ℂ)
        ⊗ₖ (diracHam (L := K + 1) (fineHop n (K + 1)) 3
          - ((arenaObs (diracHam (L := K + 1) (fineHop n (K + 1)) 3)
            (chainRay (finePacket (L := K + 1) n 0) (finePacket_ne_zero hn hK)) : ℝ) : ℂ)
            • (1 : Matrix (ZMod (K + 1) × Fin 2) (ZMod (K + 1) × Fin 2) ℂ))))
        (gateWindow_periodic (1 / 6) (A / (375 * (k : ℝ) * (A + (n : ℝ) ^ 2)))
          (A / (7 * (k : ℝ) * (A + (n : ℝ) ^ 2))) (4 / 5))
        (contDiff_gateWindow (1 / 6) (A / (375 * (k : ℝ) * (A + (n : ℝ) ^ 2)))
          (A / (7 * (k : ℝ) * (A + (n : ℝ) ^ 2))) (4 / 5))) (1 : ℝ)
  have hGd :=
    (contMDiff_sectorEnergy (contMDiff_schrodingerHamiltonian (m := ∞)
      (Matrix.reindex e e (meetProj ((ZMod (J + 1) × Fin 2) × (ZMod (J + 1) × Fin 2)) K (14 / (k :
          ℝ))))))
  have hGd0 := releasedObs_nonpos e (M := (meetProj ((ZMod (J + 1) × Fin 2) × (ZMod (J + 1) × Fin
      2)) K
      (14 / (k : ℝ))))
    fun p => arenaObs_coincProj_nonneg _ _ _ p
  have hGdb := abs_releasedObs_le_two e
    (M := (meetProj ((ZMod (J + 1) × Fin 2) × (ZMod (J + 1) × Fin 2)) K (14 / (k : ℝ))))
    (fun p => abs_arenaObs_coincProj_le_one _ _ _ p)
  have hKc :=
    (contMDiff_sectorEnergy (contMDiff_schrodingerHamiltonian (m := ∞)
      (Matrix.reindex e e (placedClockY ((ZMod (J + 1) × Fin 2) × (ZMod (J + 1) × Fin 2)) (ZMod (K
          + 1))
        (ZMod (K + 1) × Fin 2)))))
  have hKb := abs_releasedObs_le_two e
    (M := placedClockY ((ZMod (J + 1) × Fin 2) × (ZMod (J + 1) × Fin 2)) (ZMod (K + 1)) (ZMod (K
        + 1) × Fin 2))
    (fun p => abs_arenaObs_placedClockY_le_one p)
  have hhd := scaledTrainF_periodic ((k : ℝ) / (27500 * (A + (n : ℝ) ^ 2)))
  have hcd := contDiff_scaledTrainF ((k : ℝ) / (27500 * (A + (n : ℝ) ^ 2)))
  have hhc := scaledTrainF_periodic ((k : ℝ) / (2000 * (A + (n : ℝ) ^ 2)))
  have hcc := contDiff_scaledTrainF ((k : ℝ) / (2000 * (A + (n : ℝ) ^ 2)))
  have hw := arcWindow_periodic (1 / 6) (7 / 30) (1 / 6)
  have hcw := contDiff_arcWindow (1 / 6) (7 / 30) (1 / 6)
  have hWb := abs_windowObs_le_two hw
    (fun x => by
      rw [abs_of_nonneg (arcWindow_nonneg _ _ _ _)]
      exact arcWindow_le_one _ _ _ _) hKb
  have hσe : -2 * (scaledTrainF_periodic
      ((k : ℝ) / (27500 * (A + (n : ℝ) ^ 2)))).deriv_periodic.lift
      (0 : AddCircle (1 : ℝ)) = (k : ℝ) / (13750 * (A + (n : ℝ) ^ 2)) := by
    rw [scaledTrainF_deriv_lift_zero]
    field_simp
    ring
  have hneg : hhd.deriv_periodic.lift (0 : AddCircle (1 : ℝ)) < 0 := by
    have h := hσe
    have hσ0 : (0 : ℝ) < (k : ℝ) / (13750 * (A + (n : ℝ) ^ 2)) := by positivity
    linarith
  have habs : |hhd.deriv_periodic.lift (0 : AddCircle (1 : ℝ))|
      = (k : ℝ) / (27500 * (A + (n : ℝ) ^ 2)) := by
    rw [scaledTrainF_deriv_lift_zero, abs_neg, abs_of_pos (by positivity)]
  have hl' : hhc.deriv_periodic.lift (0 : AddCircle (1 : ℝ))
      = -(((k : ℝ) / (1000 * (A + (n : ℝ) ^ 2))) / 2) := by
    have h := hρe
    linarith
  have d0 := stepShift_zero hHs hGd hhd hcd (moverClockStart k qs hm hJ θc hp hJp hn hK e)
  have E3 : ∀ t : ℝ, stampShift hHs hGd hKc hhd hcd hhc hcc hw hcw
        (moverOneRunStart k qs hm hJ θc hp hJp hn hK e) t
      = gatedSineShift ((k : ℝ) / (1000 * (A + (n : ℝ) ^ 2)))
        ((k : ℝ) / (250 * (A + (n : ℝ) ^ 2)))
        (fun u => 1 - arcWindow (1 / 6) (7 / 30) (1 / 6)
          (1 / 12 + stepShift hHs hGd hhd hcd (moverClockStart k qs hm hJ θc hp hJp hn hK e) u)) t
              :=
    fun t => by
      have h := stampShift_released_sine e (kronecker_add_isHermitian hH' hHc)
        (kronecker_isHermitian hPh (Matrix.isHermitian_one :
          (1 : Matrix (ZMod (K + 1) × Fin 2) (ZMod (K + 1) × Fin 2) ℂ).IsHermitian))
        hHR
        (scaledTrainF_periodic (1 / (15000 * (A + (n : ℝ) ^ 2))))
        (gateWindow_periodic (1 / 6) (A / (375 * (k : ℝ) * (A + (n : ℝ) ^ 2)))
          (A / (7 * (k : ℝ) * (A + (n : ℝ) ^ 2))) (4 / 5))
        hhd hhc hw (contDiff_scaledTrainF _) (contDiff_gateWindow _ _ _ _) hcd hcc hcw 1
        (meetProj ((ZMod (J + 1) × Fin 2) × (ZMod (J + 1) × Fin 2)) K (14 / (k : ℝ)))
        (placedClockY ((ZMod (J + 1) × Fin 2) × (ZMod (J + 1) × Fin 2)) (ZMod (K + 1)) (ZMod (K +
            1) × Fin 2))
        (prodRay (prodRay (chainRay (finePacket (L := J + 1) m θc) (finePacket_ne_zero_at hm hJ θc))
        (chainRay (finePacket (L := J + 1) p (moverStart k p))
          (finePacket_ne_zero_at hp hJp (moverStart k p))))
        (hopClockRay qs))
        (chainRay (finePacket (L := K + 1) n 0) (finePacket_ne_zero hn hK)) (1 / 6)
        (0 : AddCircle (1 : ℝ))
        (χ := ((((1 / 12 : ℝ) : ℝ) : AddCircle (1 : ℝ)), (0 : AddCircle (1 : ℝ))))
        (ψ := ((((1 / 12 : ℝ) : ℝ) : AddCircle (1 : ℝ)), (0 : AddCircle (1 : ℝ))))
        (scaledTrainF_lift_zero _) (scaledTrainF_lift_zero _)
        (R := ((k : ℝ) / (250 * (A + (n : ℝ) ^ 2))))
        (fun u => arenaObs_hopClockY_run hH' hPh _ hT _ _ u _ _ _) (1 / 12) rfl t
      dsimp only at h
      rw [hρe] at h
      exact h
  have hWc : Continuous fun u : ℝ => 1 - arcWindow (1 / 6) (7 / 30) (1 / 6)
      (1 / 12 + stepShift hHs hGd hhd hcd (moverClockStart k qs hm hJ θc hp hJp hn hK e) u) :=
    continuous_const.sub (hcw.continuous.comp
      (continuous_const.add
        (continuous_stepShift_time hHs hGd hhd hcd (moverClockStart k qs hm hJ θc hp hJp hn hK e))))
  obtain ⟨b1, b2, b3⟩ := released_travellingTarget_shift_bounds hp hJp hmp hA hA0 hT qs hk5 hm hn
      hmk hnk hmn hmn'
      hJ hK hθc hθc0 hθ0 hθ1 e hloc
  have hbc : (1250 * (A + (n : ℝ) ^ 2) * (Real.pi / 2 + 6 / (k : ℝ)) - θ)
      ≤ (1250 * (A + (n : ℝ) ^ 2) * (Real.pi / 2 + 8 / (k : ℝ)) - θ) :=
    sub_le_sub_right m3 θ
  have hTAC : (1250 * (A + (n : ℝ) ^ 2) * (Real.pi / 2 - 1 / (k : ℝ)) - θ)
      ≤ (1250 * (A + (n : ℝ) ^ 2) * (Real.pi / 2 + 8 / (k : ℝ)) - θ) := hab.trans hbc
  have hmono := monotoneOn_stepShift hHs hGd hhd hcd hGd0
    (moverClockStart k qs hm hJ θc hp hJp hn hK e) hneg.le
    (1250 * (A + (n : ℝ) ^ 2) * (Real.pi / 2 + 8 / (k : ℝ)) - θ)
  have dm : ∀ a b : ℝ, 0 ≤ a → a ≤ b →
      b ≤ (1250 * (A + (n : ℝ) ^ 2) * (Real.pi / 2 + 8 / (k : ℝ)) - θ) →
      stepShift hHs hGd hhd hcd (moverClockStart k qs hm hJ θc hp hJp hn hK e) a
        ≤ stepShift hHs hGd hhd hcd (moverClockStart k qs hm hJ θc hp hJp hn hK e) b := fun a b h1
            h2 h3 =>
    hmono ⟨h1, h2.trans h3⟩ ⟨h1.trans h2, h3⟩ h2
  have dA : ∀ u, 0 ≤ u →
      u ≤ (1250 * (A + (n : ℝ) ^ 2) * (Real.pi / 2 - 1 / (k : ℝ)) - θ) →
      0 ≤ stepShift hHs hGd hhd hcd (moverClockStart k qs hm hJ θc hp hJp hn hK e) u
        ∧ stepShift hHs hGd hhd hcd (moverClockStart k qs hm hJ θc hp hJp hn hK e) u ≤ 1 / 100 := by
    intro u h1 h2
    have e1 := dm 0 u le_rfl h1 (h2.trans hTAC)
    rw [d0] at e1
    exact ⟨e1, (dm u _ h1 h2 hTAC).trans b1⟩
  have dB : ∀ u, (1250 * (A + (n : ℝ) ^ 2) * (Real.pi / 2 + 6 / (k : ℝ)) - θ) ≤ u →
      u ≤ (1250 * (A + (n : ℝ) ^ 2) * (Real.pi / 2 + 8 / (k : ℝ)) - θ) →
      9 / 25 ≤ stepShift hHs hGd hhd hcd (moverClockStart k qs hm hJ θc hp hJp hn hK e) u
        ∧ stepShift hHs hGd hhd hcd (moverClockStart k qs hm hJ θc hp hJp hn hK e) u ≤ 17 / 20 := by
    intro u h1 h2
    have e1 : |stepShift hHs hGd hhd hcd (moverClockStart k qs hm hJ θc hp hJp hn hK e) u
        - stepShift hHs hGd hhd hcd (moverClockStart k qs hm hJ θc hp hJp hn hK e)
          (1250 * (A + (n : ℝ) ^ 2) * (Real.pi / 2 + 6 / (k : ℝ)) - θ)|
        ≤ |hhd.deriv_periodic.lift (0 : AddCircle (1 : ℝ))|
          * (2 * (u - (1250 * (A + (n : ℝ) ^ 2) * (Real.pi / 2 + 6 / (k : ℝ)) - θ))) :=
      abs_stepShift_sub_le hHs hGd hhd hcd hGdb (moverClockStart k qs hm hJ θc hp hJp hn hK e) h1
    rw [habs] at e1
    have e2 : (k : ℝ) / (27500 * (A + (n : ℝ) ^ 2))
        * (2 * (u - (1250 * (A + (n : ℝ) ^ 2) * (Real.pi / 2 + 6 / (k : ℝ)) - θ)))
        ≤ 2 / 11 := by
      rw [← m1]
      exact mul_le_mul_of_nonneg_left (by linarith) (by positivity)
    have e3 := abs_le.1 e1
    have e4 := b3
    exact ⟨b2.trans (dm _ u ht2 h1 h2), by linarith [e3.2]⟩
  have gA : ∀ u, 0 ≤ u →
      u ≤ (1250 * (A + (n : ℝ) ^ 2) * (Real.pi / 2 - 1 / (k : ℝ)) - θ) →
      arcWindow (1 / 6) (7 / 30) (1 / 6)
        (1 / 12 + stepShift hHs hGd hhd hcd (moverClockStart k qs hm hJ θc hp hJp hn hK e) u) = 1 :=
    fun u h1 h2 => by
      obtain ⟨p, q⟩ := dA u h1 h2
      exact arcWindow_eq_one (by norm_num) (by norm_num) (by norm_num)
        (by rw [abs_le]; constructor <;> linarith)
  have gB : ∀ u, (1250 * (A + (n : ℝ) ^ 2) * (Real.pi / 2 + 6 / (k : ℝ)) - θ) ≤ u →
      u ≤ (1250 * (A + (n : ℝ) ^ 2) * (Real.pi / 2 + 8 / (k : ℝ)) - θ) →
      arcWindow (1 / 6) (7 / 30) (1 / 6)
        (1 / 12 + stepShift hHs hGd hhd hcd (moverClockStart k qs hm hJ θc hp hJp hn hK e) u) = 0 :=
    fun u h1 h2 => by
      obtain ⟨p, q⟩ := dB u h1 h2
      have hnn : 0 ≤ 1 / 12
          + stepShift hHs hGd hhd hcd (moverClockStart k qs hm hJ θc hp hJp hn hK e) u - 1 / 6 := by
        linarith
      exact arcWindow_eq_zero (by norm_num) (by norm_num) (by norm_num)
        (by rw [abs_of_nonneg hnn]; linarith) (by rw [abs_of_nonneg hnn]; linarith)
  have hopen2 : ∀ t, 0 ≤ t →
      t ≤ (1250 * (A + (n : ℝ) ^ 2) * (Real.pi / 2 - 1 / (k : ℝ)) - θ) →
      |stampShift hHs hGd hKc hhd hcd hhc hcc hw hcw (moverOneRunStart k qs hm hJ θc hp hJp hn hK
          e) t
        - ((k : ℝ) / (1000 * (A + (n : ℝ) ^ 2)))
          / ((k : ℝ) / (250 * (A + (n : ℝ) ^ 2)))
          * (1 - Real.cos (((k : ℝ) / (250 * (A + (n : ℝ) ^ 2))) * t))|
        ≤ 0 := fun t h1 h2 => by
    rw [E3 t]
    refine (abs_gatedSineShift_sub_swing_le hWc hR.ne' hρ0.le h1 (ε := 0)
      fun u hu0 hu1 => ?_).trans (by rw [zero_mul, mul_zero])
    rw [gA u hu0 (hu1.trans h2), sub_self]
    exact ⟨le_rfl, le_rfl⟩
  have hclosed2 : ∀ s t,
      (1250 * (A + (n : ℝ) ^ 2) * (Real.pi / 2 + 6 / (k : ℝ)) - θ) ≤ s →
      s ≤ t → t ≤ (1250 * (A + (n : ℝ) ^ 2) * (Real.pi / 2 + 8 / (k : ℝ)) - θ) →
      |stampShift hHs hGd hKc hhd hcd hhc hcc hw hcw (moverOneRunStart k qs hm hJ θc hp hJp hn hK
          e) t
        - stampShift hHs hGd hKc hhd hcd hhc hcc hw hcw (moverOneRunStart k qs hm hJ θc hp hJp hn
            hK e) s|
        ≤ 0 := fun s t h1 h2 h3 => by
    rw [E3 t, E3 s]
    refine (abs_gatedSineShift_sub_le hWc hρ0.le h2 (C := 0)
      fun u hu1 hu2 => ?_).trans (by rw [zero_mul, mul_zero])
    rw [gB u (h1.trans hu1) (hu2.trans h3)]
    norm_num
  obtain ⟨τ, bd, hτ1, hbd0, hbd2, hz1⟩ := exists_mem_stampArrivalStarts hHs hGd hKc hhd hcd
    hhc hcc hw hcw (moverClockStart k qs hm hJ θc hp hJp hn hK e)
    (ψ := ((((1 / 12 : ℝ) : ℝ) : AddCircle (1 : ℝ)), (0 : AddCircle (1 : ℝ))))
    (scaledTrainF_lift_zero _) (r₀ := 1 / 12) ⟨by norm_num, by norm_num⟩ rfl hta hab
    (hmono.mono (Icc_subset_Icc_right hbc))
    (lt_of_le_of_lt b1 (by norm_num))
    (lt_of_lt_of_le (by norm_num) b2)
    (by linarith [(dB _ le_rfl hbc).2])
  have hz2 : (moverOneRunStart k qs hm hJ θc hp hJp hn hK e)
      ∈ stampReadingStarts hHs hGd hKc hhd hcd hhc hcc hw hcw
        (moverOneRunStart k qs hm hJ θc hp hJp hn hK e)
        (1250 * (A + (n : ℝ) ^ 2) * (Real.pi / 2 + 8 / (k : ℝ)) - θ) (1 / 200)
        (101 / 100 * ((k : ℝ) / (1000 * (A + (n : ℝ) ^ 2)))) (1 / 12) (1 / 200) :=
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
  have eR : ((k : ℝ) / (250 * (A + (n : ℝ) ^ 2)))
      * (1250 * (A + (n : ℝ) ^ 2) * (Real.pi / 2 - 1 / (k : ℝ)) - θ)
      = ((k : ℝ) / (250 * (A + (n : ℝ) ^ 2)))
        * (625 * Real.pi * (A + (n : ℝ) ^ 2) - θ) - 5 := by
    rw [mul_sub, n8]
    ring
  rw [m2, eR] at hbd
  have hA := abs_le.1 hbd
  rw [abs_le]
  constructor <;> linarith [hA.1, hA.2]

set_option synthInstance.maxSize 1024 in
/-- ★★★ **The same from a set of starts of positive measure**, for the measure of the
dynamics: the set of starts from which the detector has counted `0` and then `1` and the
stamp a `c` with `|2π c − R (625π (A + n²) − θ)| ≤ 62π`, as facts of the one run. -/
theorem released_travellingTarget_measure_pos {J K m p n k : ℕ} {A θc : ℝ}
    (hp : 0 < p) (hJp : 640000 * p ^ 3 ≤ J + 1) (hmp : 2 * m ≤ p)
    (hA : A * ((p : ℝ) ^ 2 - (m : ℝ) ^ 2) = (m : ℝ) ^ 2 * (p : ℝ) ^ 2) (hA0 : 0 < A)
    {T : Matrix (ZMod (K + 1)) (ZMod (K + 1)) ℂ} (hT : T.IsHermitian)
    (qs : GenArena (ZMod (K + 1))) (hk5 : 5 ≤ k) (hm : 0 < m)
    (hn : 0 < n) (hmk : 400 * k ^ 3 ≤ m) (hnk : 800 * k ^ 3 ≤ n)
    (hmn : 7 * (A + (n : ℝ) ^ 2) ≤ 3 * (k : ℝ) * (n : ℝ) ^ 2)
    (hmn' : A ≤ (n : ℝ) ^ 2) (hJ : 640000 * m ^ 3 ≤ J + 1)
    (hK : 640000 * n ^ 3 ≤ K + 1) {θ : ℝ} (hθc : θ = A / (m : ℝ) ^ 2 * θc)
    (hθc0 : 0 ≤ θc) (hθ0 : 0 ≤ θ)
    (hθ1 : θ ≤ 1250 * A * (Real.pi / 2 - 1 / (k : ℝ)))
    (e : (((ZMod (J + 1) × Fin 2) × (ZMod (J + 1) × Fin 2)) × (ZMod (K + 1) × Fin 2)) × (ZMod (K +
        1) × Fin 2)
      ≃ Fin (N + 1))
    (hloc : ∀ u, 0 ≤ u → u ≤ (1250 * (A + (n : ℝ) ^ 2) * (Real.pi / 2 + 6 / (k : ℝ))
        - θ) →
      1 - 1 / (200 * (k : ℝ)) ≤ ∑ s ∈ (aheadArc (K + 1) (Real.pi / 2 - 1 / (2 * (k : ℝ))) (1 /
          (k : ℝ))),
        arenaObs (siteSel (id : ZMod (K + 1) → ZMod (K + 1)) s)
          (arenaKick (idxFreeU hT u) qs)) :
    0 < ((echoVolume N).prod (volume : Measure KTorus))
      {z : TriSigma N |
        ∀ t, (1250 * (A + (n : ℝ) ^ 2) * (Real.pi / 2 + 6 / (k : ℝ)) - θ) ≤ t →
        t ≤ (1250 * (A + (n : ℝ) ^ 2) * (Real.pi / 2 + 8 / (k : ℝ)) - θ) →
        ∃ c : ℕ, z ∈ compatibleSet (moverEventReadout T A m p k hn hK
            (moverMeetProj J (Real.pi / (k : ℝ))) e).semantics
              [TickReadout.startFact (1 : Fin 3)
                  (1250 * (A + (n : ℝ) ^ 2) * (Real.pi / 2 - 1 / (k : ℝ)) - θ) 0,
                TickReadout.startFact (1 : Fin 3)
                  (1250 * (A + (n : ℝ) ^ 2) * (Real.pi / 2 + 6 / (k : ℝ)) - θ) 1,
                TickReadout.startFact (2 : Fin 3) t c]
          ∧ |(c : ℝ) * (2 * Real.pi)
              - ((k : ℝ) / (250 * (A + (n : ℝ) ^ 2)))
                * (625 * Real.pi * (A + (n : ℝ) ^ 2) - θ)|
            ≤ 62 * Real.pi} := by
  obtain ⟨U, hU, hx, hsub⟩ :=
    released_travellingTarget_open_starts hp hJp hmp hA hA0 hT qs hk5 hm hn hmk hnk hmn hmn' hJ hK
        hθc hθc0 hθ0 hθ1 e hloc
  have := isOpenPosMeasure_stampMeasure N
  exact (hU.measure_pos _ ⟨_, hx⟩).trans_le (measure_mono fun z hz' => hsub z hz')

set_option synthInstance.maxSize 1024 in
/-- ★★★ **A meeting with a target that travels stops the count of a clock that hops, with
nothing assumed of the clock.** The statement of `released_travellingTarget_open_starts` for
the clock of UD-299, which hops to its neighbours with an amplitude `|h| ≤ 2` from the site
`G` of its ring of `K + 1 = 4G` sites. -/
theorem released_travellingTarget_stayingClock_open_starts {J K m p n k : ℕ} {A θc : ℝ}
    (hp : 0 < p) (hJp : 640000 * p ^ 3 ≤ J + 1) (hmp : 2 * m ≤ p)
    (hA : A * ((p : ℝ) ^ 2 - (m : ℝ) ^ 2) = (m : ℝ) ^ 2 * (p : ℝ) ^ 2) (hA0 : 0 < A)
    {G : ℕ} (hK4 : K + 1 = 4 * G) {h : ℝ} (hh : |h| ≤ 2) (hk5 : 5 ≤ k) (hm : 0 < m)
    (hn : 0 < n) (hmk : 400 * k ^ 3 ≤ m) (hnk : 800 * k ^ 3 ≤ n)
    (hmn : 7 * (A + (n : ℝ) ^ 2) ≤ 3 * (k : ℝ) * (n : ℝ) ^ 2)
    (hmn' : A ≤ (n : ℝ) ^ 2) (hJ : 640000 * m ^ 3 ≤ J + 1)
    (hK : 640000 * n ^ 3 ≤ K + 1) {θ : ℝ} (hθc : θ = A / (m : ℝ) ^ 2 * θc)
    (hθc0 : 0 ≤ θc) (hθ0 : 0 ≤ θ)
    (hθ1 : θ ≤ 1250 * A * (Real.pi / 2 - 1 / (k : ℝ)))
    (e : (((ZMod (J + 1) × Fin 2) × (ZMod (J + 1) × Fin 2)) × (ZMod (K + 1) × Fin 2)) × (ZMod (K +
        1) × Fin 2)
      ≃ Fin (N + 1)) :
    ∃ U : Set (TriSigma N), IsOpen U
      ∧ (moverOneRunStart k (oneSiteRay ((G : ℕ) : ZMod (K + 1))) hm hJ θc hp hJp hn hK e) ∈ U
      ∧ ∀ z ∈ U,
        ∀ t, (1250 * (A + (n : ℝ) ^ 2) * (Real.pi / 2 + 6 / (k : ℝ)) - θ) ≤ t →
        t ≤ (1250 * (A + (n : ℝ) ^ 2) * (Real.pi / 2 + 8 / (k : ℝ)) - θ) →
        ∃ c : ℕ, z ∈ compatibleSet (moverEventReadout (ringHopH (K + 1) h) A m p k hn hK
            (moverMeetProj J (Real.pi / (k : ℝ))) e).semantics
              [TickReadout.startFact (1 : Fin 3)
                  (1250 * (A + (n : ℝ) ^ 2) * (Real.pi / 2 - 1 / (k : ℝ)) - θ) 0,
                TickReadout.startFact (1 : Fin 3)
                  (1250 * (A + (n : ℝ) ^ 2) * (Real.pi / 2 + 6 / (k : ℝ)) - θ) 1,
                TickReadout.startFact (2 : Fin 3) t c]
          ∧ |(c : ℝ) * (2 * Real.pi)
              - ((k : ℝ) / (250 * (A + (n : ℝ) ^ 2)))
                * (625 * Real.pi * (A + (n : ℝ) ^ 2) - θ)|
            ≤ 62 * Real.pi :=
  released_travellingTarget_open_starts hp hJp hmp hA hA0 (ringHopH_isHermitian (K
      + 1) h) _ hk5 hm hn hmk hnk hmn hmn' hJ hK hθc hθc0 hθ0 hθ1 e
    (fun u hu0 hu => clockLocalised_ringHop hK4 (by omega) h
      (ringHop_run_le_real hk5 hA0 hmn' hnk hK hh hθ0) u hu0 hu)

set_option synthInstance.maxSize 1024 in
/-- ★★★ **The same from a set of starts of positive measure.** The statement of
`released_travellingTarget_measure_pos` for the clock of UD-299. -/
theorem released_travellingTarget_stayingClock_measure_pos {J K m p n k : ℕ} {A θc : ℝ}
    (hp : 0 < p) (hJp : 640000 * p ^ 3 ≤ J + 1) (hmp : 2 * m ≤ p)
    (hA : A * ((p : ℝ) ^ 2 - (m : ℝ) ^ 2) = (m : ℝ) ^ 2 * (p : ℝ) ^ 2) (hA0 : 0 < A)
    {G : ℕ} (hK4 : K + 1 = 4 * G) {h : ℝ} (hh : |h| ≤ 2) (hk5 : 5 ≤ k) (hm : 0 < m)
    (hn : 0 < n) (hmk : 400 * k ^ 3 ≤ m) (hnk : 800 * k ^ 3 ≤ n)
    (hmn : 7 * (A + (n : ℝ) ^ 2) ≤ 3 * (k : ℝ) * (n : ℝ) ^ 2)
    (hmn' : A ≤ (n : ℝ) ^ 2) (hJ : 640000 * m ^ 3 ≤ J + 1)
    (hK : 640000 * n ^ 3 ≤ K + 1) {θ : ℝ} (hθc : θ = A / (m : ℝ) ^ 2 * θc)
    (hθc0 : 0 ≤ θc) (hθ0 : 0 ≤ θ)
    (hθ1 : θ ≤ 1250 * A * (Real.pi / 2 - 1 / (k : ℝ)))
    (e : (((ZMod (J + 1) × Fin 2) × (ZMod (J + 1) × Fin 2)) × (ZMod (K + 1) × Fin 2)) × (ZMod (K +
        1) × Fin 2)
      ≃ Fin (N + 1)) :
    0 < ((echoVolume N).prod (volume : Measure KTorus))
      {z : TriSigma N |
        ∀ t, (1250 * (A + (n : ℝ) ^ 2) * (Real.pi / 2 + 6 / (k : ℝ)) - θ) ≤ t →
        t ≤ (1250 * (A + (n : ℝ) ^ 2) * (Real.pi / 2 + 8 / (k : ℝ)) - θ) →
        ∃ c : ℕ, z ∈ compatibleSet (moverEventReadout (ringHopH (K + 1) h) A m p k hn hK
            (moverMeetProj J (Real.pi / (k : ℝ))) e).semantics
              [TickReadout.startFact (1 : Fin 3)
                  (1250 * (A + (n : ℝ) ^ 2) * (Real.pi / 2 - 1 / (k : ℝ)) - θ) 0,
                TickReadout.startFact (1 : Fin 3)
                  (1250 * (A + (n : ℝ) ^ 2) * (Real.pi / 2 + 6 / (k : ℝ)) - θ) 1,
                TickReadout.startFact (2 : Fin 3) t c]
          ∧ |(c : ℝ) * (2 * Real.pi)
              - ((k : ℝ) / (250 * (A + (n : ℝ) ^ 2)))
                * (625 * Real.pi * (A + (n : ℝ) ^ 2) - θ)|
            ≤ 62 * Real.pi} :=
  released_travellingTarget_measure_pos hp hJp hmp hA hA0 (ringHopH_isHermitian (K + 1) h)
      (oneSiteRay
      ((G : ℕ) : ZMod (K + 1))) hk5 hm hn hmk hnk hmn hmn'
    hJ hK hθc hθc0 hθ0 hθ1 e
    (fun u hu0 hu => clockLocalised_ringHop hK4 (by omega) h
      (ringHop_run_le_real hk5 hA0 hmn' hnk hK hh hθ0) u hu0 hu)

end MoverInstance

/-! ### The reading, and the velocity from two emissions -/

section Reading

/-- `closingIndex m p / m² = 1/(1 − m²/p²)`: the closing index over the carrier's is the
factor by which a later emission delays the meeting. -/
theorem closingIndex_div_sq {m p : ℕ} (hm : 0 < m) (hmp : m < p) :
    closingIndex m p / (m : ℝ) ^ 2 = 1 / (1 - (m : ℝ) ^ 2 / (p : ℝ) ^ 2) := by
  have hmr : (0 : ℝ) < m := by exact_mod_cast hm
  have h : (m : ℝ) < p := by exact_mod_cast hmp
  have hpr : (0 : ℝ) < p := by linarith
  have hne : (p : ℝ) ^ 2 - (m : ℝ) ^ 2 ≠ 0 := by nlinarith
  have e : 1 - (m : ℝ) ^ 2 / (p : ℝ) ^ 2 = ((p : ℝ) ^ 2 - (m : ℝ) ^ 2) / (p : ℝ) ^ 2 := by
    field_simp
  rw [e, one_div_div]
  unfold closingIndex
  field_simp

/-- If `x` is within `ε ≤ 1/2` of `1/(1 − β)`, `0 ≤ β < 1`, then `1 − 1/x` is within `2ε` of
`β`. -/
theorem abs_one_sub_inv_sub_le {x β ε : ℝ} (hβ0 : 0 ≤ β) (hβ1 : β < 1)
    (hx : |x - 1 / (1 - β)| ≤ ε) (hε : ε ≤ 1 / 2) : |(1 - 1 / x) - β| ≤ 2 * ε := by
  have h1 : 0 < 1 - β := by linarith
  have hq : 1 ≤ 1 / (1 - β) := by
    rw [le_div_iff₀ h1]
    linarith
  obtain ⟨l, u⟩ := abs_le.1 hx
  have hxpos : 0 < x := by linarith
  have e : (1 - 1 / x) - β = (x - 1 / (1 - β)) * ((1 - β) / x) := by
    field_simp
    ring
  have h2 : |(1 - β) / x| ≤ 2 := by
    rw [abs_of_nonneg (div_nonneg h1.le hxpos.le), div_le_iff₀ hxpos]
    linarith
  rw [e, abs_mul]
  calc |x - 1 / (1 - β)| * |(1 - β) / x| ≤ ε * 2 :=
        mul_le_mul hx h2 (abs_nonneg _) ((abs_nonneg _).trans hx)
    _ = 2 * ε := by ring

/-- ★★ **The target's speed over the carrier's, from two counts.** If the difference of two
phases `(c₁ − c₂) 2π` is within `E` of `R (A/m²) Δ`, with `A` the closing index, `Δ > 0` the
difference of the two emissions and `E ≤ R Δ/2`, then `1 − R Δ/((c₁ − c₂) 2π)` is within
`2E/(R Δ)` of `m²/p²`, the target's angular speed over the carrier's. -/
theorem travellingTarget_velocity_read {m p : ℕ} (hm : 0 < m) (hmp : m < p)
    {c₁ c₂ R Δ E : ℝ} (hR : 0 < R) (hΔ : 0 < Δ)
    (hc : |(c₁ - c₂) * (2 * Real.pi) - R * (closingIndex m p / (m : ℝ) ^ 2 * Δ)| ≤ E)
    (hE : E ≤ R * Δ / 2) :
    |(1 - R * Δ / ((c₁ - c₂) * (2 * Real.pi))) - (m : ℝ) ^ 2 / (p : ℝ) ^ 2|
      ≤ 2 * (E / (R * Δ)) := by
  have hRΔ : 0 < R * Δ := mul_pos hR hΔ
  have hmr : (0 : ℝ) < m := by exact_mod_cast hm
  have h : (m : ℝ) < p := by exact_mod_cast hmp
  have hpr : (0 : ℝ) < p := by linarith
  have hm0 : (m : ℝ) ^ 2 ≠ 0 := by positivity
  have hβ0 : 0 ≤ (m : ℝ) ^ 2 / (p : ℝ) ^ 2 := by positivity
  have hβ1 : (m : ℝ) ^ 2 / (p : ℝ) ^ 2 < 1 := by
    rw [div_lt_one (by positivity)]
    nlinarith
  have hx : |(c₁ - c₂) * (2 * Real.pi) / (R * Δ) - 1 / (1 - (m : ℝ) ^ 2 / (p : ℝ) ^ 2)|
      ≤ E / (R * Δ) := by
    rw [← closingIndex_div_sq hm hmp]
    have e : (c₁ - c₂) * (2 * Real.pi) / (R * Δ) - closingIndex m p / (m : ℝ) ^ 2
        = ((c₁ - c₂) * (2 * Real.pi) - R * (closingIndex m p / (m : ℝ) ^ 2 * Δ)) / (R * Δ) := by
      field_simp
    rw [e, abs_div, abs_of_pos hRΔ]
    gcongr
  have hε : E / (R * Δ) ≤ 1 / 2 := by
    rw [div_le_iff₀ hRΔ]
    linarith
  have := abs_one_sub_inv_sub_le hβ0 hβ1 hx hε
  rwa [one_div_div] at this

/-- Two phases against two emissions: if `c₁ 2π` is within `E` of `R (T − q θ₁)` and `c₂ 2π`
within `E` of `R (T − q θ₂)`, then `(c₁ − c₂) 2π` is within `2E` of `R q (θ₂ − θ₁)`. -/
theorem abs_phase_diff_le {c₁ c₂ R T q θ₁ θ₂ E : ℝ}
    (h₁ : |c₁ * (2 * Real.pi) - R * (T - q * θ₁)| ≤ E)
    (h₂ : |c₂ * (2 * Real.pi) - R * (T - q * θ₂)| ≤ E) :
    |(c₁ - c₂) * (2 * Real.pi) - R * (q * (θ₂ - θ₁))| ≤ 2 * E := by
  have ee : (c₁ - c₂) * (2 * Real.pi) - R * (q * (θ₂ - θ₁))
      = (c₁ * (2 * Real.pi) - R * (T - q * θ₁)) - (c₂ * (2 * Real.pi) - R * (T - q * θ₂)) := by
    ring
  obtain ⟨l1, u1⟩ := abs_le.1 h₁
  obtain ⟨l2, u2⟩ := abs_le.1 h₂
  rw [ee, abs_le]
  constructor <;> linarith

/-- `travellingTarget_velocity_read` at the error `124π`, the separation `R Δ ≥ 248π` giving
`Δ > 0`. -/
theorem travellingTarget_velocity_read_of_sep {m p : ℕ} (hm : 0 < m) (hmp : m < p)
    {c₁ c₂ R Δ : ℝ} (hR : 0 < R)
    (hc : |(c₁ - c₂) * (2 * Real.pi) - R * (closingIndex m p / (m : ℝ) ^ 2 * Δ)|
      ≤ 124 * Real.pi)
    (hsep : 248 * Real.pi ≤ R * Δ) :
    |(1 - R * Δ / ((c₁ - c₂) * (2 * Real.pi))) - (m : ℝ) ^ 2 / (p : ℝ) ^ 2|
      ≤ 248 * Real.pi / (R * Δ) := by
  have hπ := Real.pi_pos
  have hΔ : 0 < Δ := by
    by_contra hcon
    rw [not_lt] at hcon
    have := mul_nonpos_of_nonneg_of_nonpos hR.le hcon
    linarith
  have hv := travellingTarget_velocity_read hm hmp hR hΔ hc (by linarith)
  have e2 : 2 * (124 * Real.pi / (R * Δ)) = 248 * Real.pi / (R * Δ) := by ring
  rw [e2] at hv
  exact hv

/-- **An example of the sizes**: indices `6j`, `12j`, `7j` for the event carrier, the target
and the return carrier. The closing index is `48 j²`, below `(7j)²`, and for `k ≥ 300` the
clock's phase over the widest difference of emissions is at least `248π`. -/
theorem travellingTarget_example {k j : ℕ} (hk : 300 ≤ k) (hj : 0 < j) :
    closingIndex (6 * j) (12 * j) = 48 * (j : ℝ) ^ 2
      ∧ closingIndex (6 * j) (12 * j) ≤ ((7 * j : ℕ) : ℝ) ^ 2
      ∧ 248 * Real.pi ≤ (k : ℝ) / (250 * (closingIndex (6 * j) (12 * j)
            + ((7 * j : ℕ) : ℝ) ^ 2))
          * (1250 * ((6 * j : ℕ) : ℝ) ^ 2 * (Real.pi / 2 - 1 / (k : ℝ)) - 0) := by
  have hkr : (300 : ℝ) ≤ k := by exact_mod_cast hk
  have hk0 : (0 : ℝ) < k := by linarith
  have hjr : (0 : ℝ) < j := by exact_mod_cast hj
  have hπ := Real.pi_pos
  have hπ3 := Real.pi_gt_three
  have hA : closingIndex (6 * j) (12 * j) = 48 * (j : ℝ) ^ 2 := by
    unfold closingIndex
    push_cast
    field_simp
    ring
  refine ⟨hA, ?_, ?_⟩
  · rw [hA]
    push_cast
    nlinarith [sq_nonneg (j : ℝ)]
  · rw [hA]
    push_cast
    have e : (k : ℝ) / (250 * (48 * (j : ℝ) ^ 2 + (7 * (j : ℝ)) ^ 2))
        * (1250 * (6 * (j : ℝ)) ^ 2 * (Real.pi / 2 - 1 / (k : ℝ)) - 0)
        = 180 / 97 * ((k : ℝ) * Real.pi / 2 - 1) := by
      field_simp
      ring
    rw [e]
    nlinarith [mul_le_mul_of_nonneg_right hkr hπ.le]

end Reading

/-! ### The capstones -/

section Capstone

variable {N : ℕ}

set_option synthInstance.maxSize 1024 in
/-- ★★★ **A meeting with a target that travels stops a clock's count, and the count locates
the meeting.** The event carrier is the fine packet of index `m`, advanced by `θc`; the
target is the fine packet of index `p ≥ 2m` on the same ring, started at the angle
`π/2 + π/k`, so it moves on at `m²/p²` of the carrier's speed; the event pointer is coupled
to "the event carrier is within the angle `π/k` of the target"; the clock hops and stays, as
in UD-301. With `A = closingIndex m p`, `A ≤ n²`, `k ≥ 5`, `m ≥ 400 k³`, `n ≥ 800 k³` and
`0 ≤ θc ≤ 1250 m² (π/2 − 1/k)`: there is an open set of starts of the whole arena, of
positive measure, containing the prepared start, from each of which the detector has counted
`0` and then `1` and the stamp a `c` with `|2π c − R (625π (A + n²) − (A/m²) θc)| ≤ 62π`,
`R = k/(250 (A + n²))`, as recorded facts of the one run. -/
theorem released_travellingTarget_reading {J K m p n k : ℕ}
    (hp : 0 < p) (hJp : 640000 * p ^ 3 ≤ J + 1) (hmp : 2 * m ≤ p)
    {G : ℕ} (hK4 : K + 1 = 4 * G) {h : ℝ} (hh : |h| ≤ 2) (hk5 : 5 ≤ k) (hm : 0 < m)
    (hn : 0 < n) (hmk : 400 * k ^ 3 ≤ m) (hnk : 800 * k ^ 3 ≤ n)
    (hAn : closingIndex m p ≤ (n : ℝ) ^ 2) (hJ : 640000 * m ^ 3 ≤ J + 1)
    (hK : 640000 * n ^ 3 ≤ K + 1) {θc : ℝ} (hθc0 : 0 ≤ θc)
    (hθc1 : θc ≤ 1250 * (m : ℝ) ^ 2 * (Real.pi / 2 - 1 / (k : ℝ)))
    (e : (((ZMod (J + 1) × Fin 2) × (ZMod (J + 1) × Fin 2)) × (ZMod (K + 1) × Fin 2))
      × (ZMod (K + 1) × Fin 2) ≃ Fin (N + 1)) :
    ∃ U : Set (TriSigma N), IsOpen U
      ∧ (moverOneRunStart k (oneSiteRay ((G : ℕ) : ZMod (K + 1))) hm hJ θc hp hJp hn hK e) ∈ U
      ∧ 0 < ((echoVolume N).prod (volume : Measure KTorus)) U
      ∧ ∀ z ∈ U,
        ∀ t, (1250 * (closingIndex m p + (n : ℝ) ^ 2) * (Real.pi / 2 + 6 / (k : ℝ)) - (closingIndex
            m p / (m : ℝ) ^ 2 * θc)) ≤ t →
        t ≤ (1250 * (closingIndex m p + (n : ℝ) ^ 2) * (Real.pi / 2 + 8 / (k : ℝ)) - (closingIndex
            m p / (m : ℝ) ^ 2 * θc)) →
        ∃ c : ℕ, z ∈ compatibleSet (moverEventReadout (ringHopH (K + 1) h) (closingIndex m p) m p k
            hn hK
            (moverMeetProj J (Real.pi / (k : ℝ))) e).semantics
              [TickReadout.startFact (1 : Fin 3)
                  (1250 * (closingIndex m p + (n : ℝ) ^ 2) * (Real.pi / 2 - 1 / (k : ℝ)) -
                      (closingIndex m p / (m : ℝ) ^ 2 * θc)) 0,
                TickReadout.startFact (1 : Fin 3)
                  (1250 * (closingIndex m p + (n : ℝ) ^ 2) * (Real.pi / 2 + 6 / (k : ℝ)) -
                      (closingIndex m p / (m : ℝ) ^ 2 * θc)) 1,
                TickReadout.startFact (2 : Fin 3) t c]
          ∧ |(c : ℝ) * (2 * Real.pi)
              - ((k : ℝ) / (250 * (closingIndex m p + (n : ℝ) ^ 2)))
                * (625 * Real.pi * (closingIndex m p + (n : ℝ) ^ 2) - (closingIndex m p / (m : ℝ) ^
                    2 * θc))|
            ≤ 62 * Real.pi := by
  have hmlt : m < p := by omega
  have hA := closingIndex_spec hmlt
  have hmr : (0 : ℝ) < m := by exact_mod_cast hm
  have hmpr : 2 * (m : ℝ) ≤ p := by exact_mod_cast hmp
  have hk5r : (5 : ℝ) ≤ k := by exact_mod_cast hk5
  have ha : (0 : ℝ) < (m : ℝ) ^ 2 := by positivity
  have hb4 : 4 * (m : ℝ) ^ 2 ≤ (p : ℝ) ^ 2 := by nlinarith
  obtain ⟨hA1, -⟩ := closing_bounds ha hb4 hA
  have hA0 : 0 < closingIndex m p := by linarith
  have hn2 : (0 : ℝ) ≤ (n : ℝ) ^ 2 := by positivity
  have hmn : 7 * (closingIndex m p + (n : ℝ) ^ 2) ≤ 3 * (k : ℝ) * (n : ℝ) ^ 2 := by
    have := mul_le_mul_of_nonneg_right hk5r hn2
    linarith
  have hq0 : 0 ≤ closingIndex m p / (m : ℝ) ^ 2 := div_nonneg hA0.le ha.le
  have hθ0 : 0 ≤ closingIndex m p / (m : ℝ) ^ 2 * θc := mul_nonneg hq0 hθc0
  have hθ1 : closingIndex m p / (m : ℝ) ^ 2 * θc
      ≤ 1250 * closingIndex m p * (Real.pi / 2 - 1 / (k : ℝ)) := by
    have e : closingIndex m p / (m : ℝ) ^ 2
        * (1250 * (m : ℝ) ^ 2 * (Real.pi / 2 - 1 / (k : ℝ)))
        = 1250 * closingIndex m p * (Real.pi / 2 - 1 / (k : ℝ)) := by
      field_simp
    rw [← e]
    exact mul_le_mul_of_nonneg_left hθc1 hq0
  obtain ⟨U, hU, hx, hsub⟩ := released_travellingTarget_stayingClock_open_starts (N := N)
    hp hJp hmp hA hA0 hK4 hh hk5 hm hn hmk hnk hmn hAn hJ hK rfl hθc0 hθ0 hθ1 e
  have := isOpenPosMeasure_stampMeasure N
  exact ⟨U, hU, hx, hU.measure_pos _ ⟨_, hx⟩, hsub⟩

set_option synthInstance.maxSize 1024 in
/-- ★★★ **The target's speed from two stopped counts.** The arena of
`released_travellingTarget_reading`, started twice: the event carrier advanced by `θ₁` and by
`θ₂ ≥ θ₁`, nothing else changed. There are two open sets of starts, each of positive measure
and containing its prepared start, such that for every start of the first and every start of
the second the two runs hold their recorded facts with stamp counts `c₁`, `c₂`, and

* `|(c₁ − c₂) 2π − R (A/m²)(θ₂ − θ₁)| ≤ 124π`: an emission later by `Δ` stops the clock later
  by `Δ/(1 − m²/p²)`, because the target has moved on;
* if `R (θ₂ − θ₁) ≥ 248π`, the number `1 − R (θ₂ − θ₁)/((c₁ − c₂) 2π)`, a function of the two
  counts, the clock's rate and the difference of the emissions, is within
  `248π/(R (θ₂ − θ₁))` of `m²/p²`, the target's speed over the event carrier's. -/
theorem released_travellingTarget_velocity_read {J K m p n k : ℕ}
    (hp : 0 < p) (hJp : 640000 * p ^ 3 ≤ J + 1) (hmp : 2 * m ≤ p)
    {G : ℕ} (hK4 : K + 1 = 4 * G) {h : ℝ} (hh : |h| ≤ 2) (hk5 : 5 ≤ k) (hm : 0 < m)
    (hn : 0 < n) (hmk : 400 * k ^ 3 ≤ m) (hnk : 800 * k ^ 3 ≤ n)
    (hAn : closingIndex m p ≤ (n : ℝ) ^ 2) (hJ : 640000 * m ^ 3 ≤ J + 1)
    (hK : 640000 * n ^ 3 ≤ K + 1) {θ₁ θ₂ : ℝ} (h1 : 0 ≤ θ₁)
    (h12 : θ₁ ≤ θ₂) (h2 : θ₂ ≤ 1250 * (m : ℝ) ^ 2 * (Real.pi / 2 - 1 / (k : ℝ)))
    (e : (((ZMod (J + 1) × Fin 2) × (ZMod (J + 1) × Fin 2)) × (ZMod (K + 1) × Fin 2))
      × (ZMod (K + 1) × Fin 2) ≃ Fin (N + 1)) :
    ∃ U₁ U₂ : Set (TriSigma N), IsOpen U₁ ∧ IsOpen U₂
      ∧ (moverOneRunStart k (oneSiteRay ((G : ℕ) : ZMod (K + 1))) hm hJ θ₁ hp hJp hn hK e) ∈ U₁
      ∧ (moverOneRunStart k (oneSiteRay ((G : ℕ) : ZMod (K + 1))) hm hJ θ₂ hp hJp hn hK e) ∈ U₂
      ∧ 0 < ((echoVolume N).prod (volume : Measure KTorus)) U₁
      ∧ 0 < ((echoVolume N).prod (volume : Measure KTorus)) U₂
      ∧ ∀ z₁ ∈ U₁, ∀ z₂ ∈ U₂, ∀ t₁ t₂,
        (1250 * (closingIndex m p + (n : ℝ) ^ 2) * (Real.pi / 2 + 6 / (k : ℝ)) - (closingIndex m p
            / (m : ℝ) ^ 2 * θ₁)) ≤ t₁ →
        t₁ ≤ (1250 * (closingIndex m p + (n : ℝ) ^ 2) * (Real.pi / 2 + 8 / (k : ℝ)) - (closingIndex
            m p / (m : ℝ) ^ 2 * θ₁)) →
        (1250 * (closingIndex m p + (n : ℝ) ^ 2) * (Real.pi / 2 + 6 / (k : ℝ)) - (closingIndex m p
            / (m : ℝ) ^ 2 * θ₂)) ≤ t₂ →
        t₂ ≤ (1250 * (closingIndex m p + (n : ℝ) ^ 2) * (Real.pi / 2 + 8 / (k : ℝ)) - (closingIndex
            m p / (m : ℝ) ^ 2 * θ₂)) →
        ∃ c₁ c₂ : ℕ, z₁ ∈ compatibleSet (moverEventReadout (ringHopH (K + 1) h) (closingIndex m p)
            m p k hn hK
            (moverMeetProj J (Real.pi / (k : ℝ))) e).semantics
              [TickReadout.startFact (1 : Fin 3)
                  (1250 * (closingIndex m p + (n : ℝ) ^ 2) * (Real.pi / 2 - 1 / (k : ℝ)) -
                      (closingIndex m p / (m : ℝ) ^ 2 * θ₁)) 0,
                TickReadout.startFact (1 : Fin 3)
                  (1250 * (closingIndex m p + (n : ℝ) ^ 2) * (Real.pi / 2 + 6 / (k : ℝ)) -
                      (closingIndex m p / (m : ℝ) ^ 2 * θ₁)) 1,
                TickReadout.startFact (2 : Fin 3) t₁ c₁]
          ∧ z₂ ∈ compatibleSet (moverEventReadout (ringHopH (K + 1) h) (closingIndex m p) m p k hn
              hK
            (moverMeetProj J (Real.pi / (k : ℝ))) e).semantics
              [TickReadout.startFact (1 : Fin 3)
                  (1250 * (closingIndex m p + (n : ℝ) ^ 2) * (Real.pi / 2 - 1 / (k : ℝ)) -
                      (closingIndex m p / (m : ℝ) ^ 2 * θ₂)) 0,
                TickReadout.startFact (1 : Fin 3)
                  (1250 * (closingIndex m p + (n : ℝ) ^ 2) * (Real.pi / 2 + 6 / (k : ℝ)) -
                      (closingIndex m p / (m : ℝ) ^ 2 * θ₂)) 1,
                TickReadout.startFact (2 : Fin 3) t₂ c₂]
          ∧ |((c₁ : ℝ) - c₂) * (2 * Real.pi)
              - ((k : ℝ) / (250 * (closingIndex m p + (n : ℝ) ^ 2)))
                * (closingIndex m p / (m : ℝ) ^ 2 * (θ₂ - θ₁))| ≤ 124 * Real.pi
          ∧ (248 * Real.pi ≤ ((k : ℝ) / (250 * (closingIndex m p + (n : ℝ) ^ 2))) * (θ₂ - θ₁) →
            |(1 - ((k : ℝ) / (250 * (closingIndex m p + (n : ℝ) ^ 2))) * (θ₂ - θ₁)
                / (((c₁ : ℝ) - c₂) * (2 * Real.pi))) - (m : ℝ) ^ 2 / (p : ℝ) ^ 2|
              ≤ 248 * Real.pi / (((k : ℝ) / (250 * (closingIndex m p + (n : ℝ) ^ 2))) * (θ₂ - θ₁)))
                  := by
  obtain ⟨U₁, hU₁, hx₁, hpos₁, hs₁⟩ := released_travellingTarget_reading (N := N)
    hp hJp hmp hK4 hh hk5 hm hn hmk hnk hAn hJ hK h1 (h12.trans h2) e
  obtain ⟨U₂, hU₂, hx₂, hpos₂, hs₂⟩ := released_travellingTarget_reading (N := N)
    hp hJp hmp hK4 hh hk5 hm hn hmk hnk hAn hJ hK (h1.trans h12) h2 e
  refine ⟨U₁, U₂, hU₁, hU₂, hx₁, hx₂, hpos₁, hpos₂,
    fun z₁ hz₁ z₂ hz₂ t₁ t₂ a1 a2 b1 b2 => ?_⟩
  obtain ⟨c₁, f₁, e₁⟩ := hs₁ z₁ hz₁ t₁ a1 a2
  obtain ⟨c₂, f₂, e₂⟩ := hs₂ z₂ hz₂ t₂ b1 b2
  have hmlt : m < p := by omega
  have hmr : (0 : ℝ) < m := by exact_mod_cast hm
  have hmpr : 2 * (m : ℝ) ≤ p := by exact_mod_cast hmp
  have ha : (0 : ℝ) < (m : ℝ) ^ 2 := by positivity
  have hb4 : 4 * (m : ℝ) ^ 2 ≤ (p : ℝ) ^ 2 := by nlinarith
  obtain ⟨hA1, -⟩ := closing_bounds ha hb4 (closingIndex_spec hmlt)
  have hk0 : (0 : ℝ) < k := by
    have : (5 : ℝ) ≤ k := by exact_mod_cast hk5
    linarith
  have hn2 : (0 : ℝ) ≤ (n : ℝ) ^ 2 := by positivity
  have hR0 : (0 : ℝ) < (k : ℝ) / (250 * (closingIndex m p + (n : ℝ) ^ 2)) :=
    div_pos hk0 (by linarith)
  have key := (abs_phase_diff_le e₁ e₂).trans_eq (by ring : 2 * (62 * Real.pi) = 124 * Real.pi)
  exact ⟨c₁, c₂, f₁, f₂, key,
    fun hsep => travellingTarget_velocity_read_of_sep hm hmlt hR0 key hsep⟩

end Capstone

end CSD.RecordLayer

end
