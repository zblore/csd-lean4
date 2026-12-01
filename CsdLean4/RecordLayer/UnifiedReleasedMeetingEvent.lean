/-
Copyright (c) 2026 Zayn Blore. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zayn Blore
-/
module

public import CsdLean4.RecordLayer.UnifiedReleasedMeetingHop

/-!
# The released return: the event is a meeting

**Category:** 7-SigmaLayer (the record layer). BACKLOG #437 (obligation UO-26, the mechanism
of UA-22; link L2 of the skeleton, `specs/unified-record-spacetime-plan.md` §9.4, conditions
R1 and R7; route (γ9a) of the task plans; contract UD-298; on UA-18 (c′)).

In UD-282 to UD-297 the event is "the event carrier is on the far half of its ring": the
event pointer is coupled to a region projector, which names sites. Here the event is a
**meeting**. A second carrier, the target, sits on one site of the event carrier's ring,
and the event pointer is coupled to the coincidence projector "the event carrier is within
the angle `π/2` of the target". The pointer's record releases the return carrier
(UA-22), and the return carrier's arrival at the clock stops the stamp, as in UD-297. So
the run reads: two carriers meet at one place, and the count of a clock at another place is
stopped the travel time later. Neither end's term names a site.

* `eventMeetProj`, `eventMeetProj_isHermitian` — the meeting projector of the event carrier
  and the target;
* ★★ `arenaObs_eventMeetProj_placed`, ★★ `arenaObs_eventMeetProj_run` — with the target on
  the site `H` of a ring of `2H` sites, on a product ray and along the event carrier's free
  run, it reads the event carrier's occupancy of the far half;
* `eventClockStart`, `eventOneRunStart`, `meetingEventReadout`;
* ★★ `released_eventRegion_shift_bounds`, `released_eventRegion_idle_shift_le`,
  ★★ `released_meetingEvent_shift_bounds`, `released_meetingEvent_idle_shift_le` — the
  displacement bounds of UD-297 for this arena;
* ★★★ `released_meetingEvent_open_starts`, ★★★ `released_meetingEvent_measure_pos` — **a
  meeting at one place stops a clock's count at another**, from an open set of starts of
  positive measure;
* ★★★ `released_meetingEvent_idle_open_starts`, ★★★ `released_meetingEvent_idle_measure_pos`
  — the control: the event pointer coupled to nothing.

## Honest scope

⚠️ **The target is a marked site, not a carrier with dynamics.** It has one site index, no
levels and no Hamiltonian, and it is prepared on the site `H`. So at the prepared start the
meeting projector reads exactly what the far half's projector read (`arenaObs_eventMeetProj_run`),
and every number of UD-297 is unchanged. What is new is the energy: the event's term is a
coincidence of two carriers, and on the open set of starts the target need not be exactly on
its site. A target that moves is not treated.

⚠️ **The meeting is wide.** "Within the angle `π/2`" is a quarter of the ring either side of
the target, as wide as the far half. It is not a contact. UD-261's meeting, the contact
term of UA-19, is a different term and is not used here.

⚠️ **The control switches the event's term off.** It is `P = 0`, not a run in which the two
carriers fail to meet. A control with the target elsewhere is not stated.

⚠️ **The event pointer is not read**, as before: it is a gate. The event's own count is
not among the recorded facts (option B).

⚠️ **On UA-18 (c′)**, at both ends now, which the author has not confirmed.

⚠️ **Everything else as UD-297**: that the clock stays is a hypothesis (proved for a weak
hop); `m ≤ n`, `n ≥ 800 k³`; a stopped count, fixed late and held on a short window; the
clock's rate does not depend on motion; the measure the symplectic volume times Haar; flow
times, the speeds and `c = 1` supplied.

References: `specs/BACKLOG.md` #437; `specs/unified-record-spacetime-plan.md` (UA-5, UA-12,
UA-15, UA-17, UA-18 (c) (c′) (e), UA-19, UA-20, UA-22, UO-26, UD-261, UD-282, UD-284,
UD-296, UD-297, UD-298; §9.4, R1, R7); `specs/unified-records-spacetime-task-plans.md` (§9,
route (γ9a)); `RecordLayer/UnifiedCoincidence.lean` (`coincProj`,
`arenaObs_coincProj_prodRay`); `RecordLayer/UnifiedGateRegions.lean` (`ringNear`);
`RecordLayer/UnifiedReleasedPlacedClock.lean` (`ringNear_half_iff_mem_farHalf`,
`oneSiteRay`); `RecordLayer/UnifiedReleasedCarrier.lean`
(`arenaKick_idxCarrierU_kronecker_one_prodRay`); `RecordLayer/UnifiedReleasedShifted.lean`
(`arenaObs_farHalf_finePacket_at_le`, `le_arenaObs_farHalf_finePacket_at`);
`RecordLayer/UnifiedReleasedMeetingHop.lean` (`released_region_shift_bounds`,
`released_meetingHop_open_starts`, `stepShift_released_between`); `specs/future-work.md`.
-/

@[expose] public section

noncomputable section

open CSD.CV CSD.LF4 CSD.SigmaLayer Projectivization Matrix.UnitaryGroup MeasureTheory
open NormedSpace Set
open scoped Manifold ContDiff Matrix Matrix.Norms.L2Operator LinearAlgebra.Projectivization
open scoped Topology Kronecker

namespace CSD.RecordLayer

/-! ### The meeting of the event carrier and a target -/

section EventMeet

variable {J : ℕ}

/-- **The meeting projector of the event carrier and a target on its ring**: the coincidence
projector that is `1` exactly where the event carrier's site is within the angle `π/2` of
the target's site. -/
def eventMeetProj (J : ℕ) :
    Matrix ((ZMod (J + 1) × Fin 2) × ZMod (J + 1)) ((ZMod (J + 1) × Fin 2) × ZMod (J + 1)) ℂ :=
  coincProj (Prod.fst : ZMod (J + 1) × Fin 2 → ZMod (J + 1)) (id : ZMod (J + 1) → ZMod (J + 1))
    (ringNear (J + 1) (Real.pi / 2))

theorem eventMeetProj_isHermitian (J : ℕ) : (eventMeetProj J).IsHermitian :=
  coincProj_isHermitian _ _ _

/-- ★★ **The meeting projector with the target on the site `H` of a ring of `2H` sites**, on a
product ray: the event carrier's occupancy of the far half. -/
theorem arenaObs_eventMeetProj_placed {H : ℕ} (h64 : 640000 ≤ J + 1) (hL : J + 1 = 2 * H)
    (pa : GenArena (ZMod (J + 1) × Fin 2)) :
    arenaObs (eventMeetProj J) (prodRay pa (oneSiteRay ((H : ℕ) : ZMod (J + 1))))
      = arenaObs (regionProj (farHalf (J + 1))) pa := by
  have hone : ∀ s' : ZMod (J + 1),
      arenaObs (siteSel (id : ZMod (J + 1) → ZMod (J + 1)) s')
          (oneSiteRay ((H : ℕ) : ZMod (J + 1)))
        = if ((H : ℕ) : ZMod (J + 1)) = s' then 1 else 0 := fun s' => by
    have e2 : siteSel (id : ZMod (J + 1) → ZMod (J + 1)) s'
        = Matrix.diagonal fun c : ZMod (J + 1) => (((if c = s' then 1 else 0 : ℝ)) : ℂ) := by
      rw [siteSel]
      congr 1
      funext c
      simp only [id]
      split_ifs <;> simp
    rw [e2, arenaObs_diagonal_oneSiteRay]
  have hfar : farHalf (J + 1)
      = Finset.univ.filter
        fun s => ringNear (J + 1) (Real.pi / 2) s ((H : ℕ) : ZMod (J + 1)) := by
    ext k
    exact ⟨fun h => Finset.mem_filter.2 ⟨Finset.mem_univ _,
        (ringNear_half_iff_mem_farHalf h64 hL k).2 h⟩,
      fun h => (ringNear_half_iff_mem_farHalf h64 hL k).1 (Finset.mem_filter.1 h).2⟩
  rw [eventMeetProj, arenaObs_coincProj_prodRay, hfar,
    ← sum_ite_siteSel_eq (fun s => ringNear (J + 1) (Real.pi / 2) s ((H : ℕ) : ZMod (J + 1)))
      pa]
  refine Finset.sum_congr rfl fun s _ => ?_
  rw [Finset.sum_eq_single ((H : ℕ) : ZMod (J + 1))]
  · rw [hone]
    simp only [↓reduceIte, mul_one]
  · intro s' _ hs'
    rw [hone]
    have : ¬ ((H : ℕ) : ZMod (J + 1)) = s' := fun h => hs' h.symm
    simp [this]
  · simp

/-- ★★ **The meeting projector along the event carrier's free run**, the target at rest on
the site `H`: the event carrier's occupancy of the far half at that flow time. -/
theorem arenaObs_eventMeetProj_run {H : ℕ} (h64 : 640000 ≤ J + 1) (hL : J + 1 = 2 * H)
    {He : Matrix (ZMod (J + 1) × Fin 2) (ZMod (J + 1) × Fin 2) ℂ} (hHe : He.IsHermitian)
    (s : ℝ) (pa : GenArena (ZMod (J + 1) × Fin 2)) :
    arenaObs (eventMeetProj J)
        (arenaKick (idxFreeU (kronecker_isHermitian hHe
          (Matrix.isHermitian_one : (1 : Matrix (ZMod (J + 1)) (ZMod (J + 1)) ℂ).IsHermitian)) s)
          (prodRay pa (oneSiteRay ((H : ℕ) : ZMod (J + 1)))))
      = arenaObs (regionProj (farHalf (J + 1))) (arenaKick (idxFreeU hHe s) pa) := by
  have hP : (0 : Matrix (ZMod (J + 1) × Fin 2) (ZMod (J + 1) × Fin 2) ℂ).IsHermitian :=
    Matrix.isHermitian_zero
  have e3 := arenaKick_idxCarrierU_kronecker_one_prodRay hHe hP (scaledTrainF_periodic 1)
    (0 : AddCircle (1 : ℝ)) s pa (oneSiteRay ((H : ℕ) : ZMod (J + 1)))
  rw [idxCarrierU_of_lift_eq_zero _ _ _ (scaledTrainF_lift_zero 1),
    idxCarrierU_of_lift_eq_zero _ _ _ (scaledTrainF_lift_zero 1)] at e3
  rw [e3, arenaObs_eventMeetProj_placed h64 hL]

end EventMeet

/-! ### The instance: a meeting stops a clock's count at a distance -/

section Instance

variable {N : ℕ}

/-- **The prepared start of the arena with one added pointer, the event a meeting**: the
event packet at `θ` with the target on the site `H`, the clock with the site ray `qs`, the
return packet, the event pointer at `1/6` and the detector's pointer at `1/12`, both fibres
`0`. -/
def eventClockStart {J K : ℕ} (H : ℕ) (qs : GenArena (ZMod (K + 1))) {m n : ℕ} (hm : 0 < m)
    (hJ : 640000 * m ^ 3 ≤ J + 1) (θ : ℝ) (hn : 0 < n) (hK : 640000 * n ^ 3 ≤ K + 1)
    (e : (((ZMod (J + 1) × Fin 2) × ZMod (J + 1)) × (ZMod (K + 1) × Fin 2))
      × (ZMod (K + 1) × Fin 2) ≃ Fin (N + 1)) :
    KSigma (N + 1) × KTorus :=
  ((idxArenaEquiv e (prodRay
      (prodRay (prodRay (chainRay (finePacket (L := J + 1) m θ) (finePacket_ne_zero_at hm hJ θ))
        (oneSiteRay ((H : ℕ) : ZMod (J + 1))))
      (hopClockRay qs))
      (chainRay (finePacket (L := K + 1) n 0) (finePacket_ne_zero hn hK))),
    ((((1 / 6 : ℝ) : ℝ) : AddCircle (1 : ℝ)), (0 : AddCircle (1 : ℝ)))),
    ((((1 / 12 : ℝ) : ℝ) : AddCircle (1 : ℝ)), (0 : AddCircle (1 : ℝ))))

/-- **The prepared start with the stamp**: as `eventClockStart`, the stamp's pointer at `1/12`
on the fibre `0`. -/
def eventOneRunStart {J K : ℕ} (H : ℕ) (qs : GenArena (ZMod (K + 1))) {m n : ℕ} (hm : 0 < m)
    (hJ : 640000 * m ^ 3 ≤ J + 1) (θ : ℝ) (hn : 0 < n) (hK : 640000 * n ^ 3 ≤ K + 1)
    (e : (((ZMod (J + 1) × Fin 2) × ZMod (J + 1)) × (ZMod (K + 1) × Fin 2))
      × (ZMod (K + 1) × Fin 2) ≃ Fin (N + 1)) :
    TriSigma N :=
  (eventClockStart H qs hm hJ θ hn hK e,
    ((((1 / 12 : ℝ) : ℝ) : AddCircle (1 : ℝ)), (0 : AddCircle (1 : ℝ))))

/-- ★★ **The displacement of a detector on any observable of the return carrier, when the
event is a meeting**, at the prepared start, on the fibres `0`, for `m ≤ n`: the event
carrier's packet and a target on the site `H` of its ring of `2H` sites, the event pointer
on the meeting projector. With the hypotheses of `released_region_shift_bounds` on the
observable, the same two bounds. -/
theorem released_eventRegion_shift_bounds {J K H m n k : ℕ} (hJ2 : J + 1 = 2 * H)
    (hk : 2 ≤ k) (hm : 0 < m) (hn : 0 < n)
    (hmk : 100 * k ^ 3 ≤ m)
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
    returnDetectorShift ((kronecker_isHermitian (diracHam_isHermitian (L := J + 1) (fineHop m (J
        + 1)) 3)
      (Matrix.isHermitian_one : (1 : Matrix (ZMod (J + 1)) (ZMod (J + 1)) ℂ).IsHermitian)))
        (eventMeetProj_isHermitian J)
        (diracHam_isHermitian (L := K + 1) (fineHop n (K + 1)) 3)
        (scaledTrainF_periodic (1 / (15000 * ((m : ℝ) ^ 2 + (n : ℝ) ^ 2))))
        (scaledTrainF_periodic ((k : ℝ) / (27500 * ((m : ℝ) ^ 2 + (n : ℝ) ^ 2))))
        (gateWindow (1 / 6) ((m : ℝ) ^ 2 / (375 * (k : ℝ) * ((m : ℝ) ^ 2 + (n : ℝ) ^ 2)))
          ((m : ℝ) ^ 2 / (7 * (k : ℝ) * ((m : ℝ) ^ 2 + (n : ℝ) ^ 2))) (4 / 5)) 1
        Q
        (prodRay (chainRay (finePacket (L := J + 1) m θ) (finePacket_ne_zero_at hm hJ θ))
        (oneSiteRay ((H : ℕ) : ZMod (J + 1))))
        (chainRay (finePacket (L := K + 1) n 0) (finePacket_ne_zero hn hK)) (1 / 6)
        (0 : AddCircle (1 : ℝ)) (0 : AddCircle (1 : ℝ))
        (1250 * ((m : ℝ) ^ 2 + (n : ℝ) ^ 2) * (Real.pi / 2 - 1 / (k : ℝ)) - θ)
        ≤ ((k : ℝ) / (13750 * ((m : ℝ) ^ 2 + (n : ℝ) ^ 2))) * (ε' * (1250 * ((m : ℝ) ^ 2 +
            (n : ℝ) ^ 2) * (Real.pi / 2 - 1 / (k : ℝ)) - θ))
      ∧ ((k : ℝ) / (13750 * ((m : ℝ) ^ 2 + (n : ℝ) ^ 2))) * (q' * (1250 * ((m : ℝ) ^ 2 +
          (n : ℝ) ^ 2) * (Real.pi / 2 + 6 / (k : ℝ))
          - 1250 * ((m : ℝ) ^ 2 + (n : ℝ) ^ 2) * (Real.pi / 2 + 2 / (k : ℝ))))
        ≤ returnDetectorShift ((kronecker_isHermitian (diracHam_isHermitian (L := J + 1)
            (fineHop m (J + 1)) 3)
      (Matrix.isHermitian_one : (1 : Matrix (ZMod (J + 1)) (ZMod (J + 1)) ℂ).IsHermitian)))
        (eventMeetProj_isHermitian J)
        (diracHam_isHermitian (L := K + 1) (fineHop n (K + 1)) 3)
        (scaledTrainF_periodic (1 / (15000 * ((m : ℝ) ^ 2 + (n : ℝ) ^ 2))))
        (scaledTrainF_periodic ((k : ℝ) / (27500 * ((m : ℝ) ^ 2 + (n : ℝ) ^ 2))))
        (gateWindow (1 / 6) ((m : ℝ) ^ 2 / (375 * (k : ℝ) * ((m : ℝ) ^ 2 + (n : ℝ) ^ 2)))
          ((m : ℝ) ^ 2 / (7 * (k : ℝ) * ((m : ℝ) ^ 2 + (n : ℝ) ^ 2))) (4 / 5)) 1
        Q
        (prodRay (chainRay (finePacket (L := J + 1) m θ) (finePacket_ne_zero_at hm hJ θ))
        (oneSiteRay ((H : ℕ) : ZMod (J + 1))))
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
  have hmnr : 7 * ((m : ℝ) ^ 2 + (n : ℝ) ^ 2) ≤ 3 * (k : ℝ) * (n : ℝ) ^ 2 := by
    exact_mod_cast hmn
  obtain ⟨w0, w1, w2, w3, g1, g2, g3⟩ := releasedLate_gate ha hb hkr
  obtain ⟨o1, o2, o3, o4, o5, o6, o7, o8, o9, c1, c2, c3, -, -⟩ :=
    releasedLate_times ha hb hkr hmnr
  have h12 : 1250 * (m : ℝ) ^ 2 * (Real.pi / 2 - 1 / (k : ℝ))
      ≤ 1250 * (m : ℝ) ^ 2 * (Real.pi / 2 + 1 / (k : ℝ)) :=
    mul_le_mul_of_nonneg_left (by linarith [one_div_pos.2 hk0]) (by positivity)
  have hPh : (eventMeetProj J).IsHermitian := eventMeetProj_isHermitian J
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
        (oneSiteRay ((H : ℕ) : ZMod (J + 1))))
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
      rw [hfree, arenaObs_eventMeetProj_run (fine_sites hm hJ) hJ2]
      exact arenaObs_farHalf_finePacket_at_le hm hJ (by omega) hmk hθ0 hs (by linarith))
    (fun s hs hs1 => by
      rw [hfree, arenaObs_eventMeetProj_run (fine_sites hm hJ) hJ2]
      exact le_arenaObs_farHalf_finePacket_at hm hJ (by omega) hmk (by linarith)
        (by linarith))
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

/-- **The displacement of a detector on any observable in the control**, with the target
beside the event carrier and the event pointer coupled to nothing: at most `ρ ε' t₂` at the
second reading time. -/
theorem released_eventRegion_idle_shift_le {J K H m n k : ℕ} (hk : 2 ≤ k) (hm : 0 < m) (hn : 0 < n)
    (hJ : 640000 * m ^ 3 ≤ J + 1)
    (hK : 640000 * n ^ 3 ≤ K + 1) {θ : ℝ}
    (hθ1 : θ ≤ 1250 * (m : ℝ) ^ 2 * (Real.pi / 2 - 1 / (k : ℝ)))
    {Q : Matrix (ZMod (K + 1) × Fin 2) (ZMod (K + 1) × Fin 2) ℂ}
    (hQ1 : ∀ p : GenArena (ZMod (K + 1) × Fin 2), arenaObs Q p ≤ 1) {ε' : ℝ}
    (hQε : arenaObs Q (arenaKick (idxFreeU
        (diracHam_isHermitian (L := K + 1) (fineHop n (K + 1)) 3) 0)
      (chainRay (finePacket (L := K + 1) n 0) (finePacket_ne_zero hn hK))) ≤ ε') :
    returnDetectorShift ((kronecker_isHermitian (diracHam_isHermitian (L := J + 1) (fineHop m (J
        + 1)) 3)
      (Matrix.isHermitian_one : (1 : Matrix (ZMod (J + 1)) (ZMod (J + 1)) ℂ).IsHermitian)))
        (Matrix.isHermitian_zero :
          (0 : Matrix ((ZMod (J + 1) × Fin 2) × ZMod (J + 1)) ((ZMod (J + 1) × Fin 2) × ZMod (J
              + 1)) ℂ).IsHermitian)
        (diracHam_isHermitian (L := K + 1) (fineHop n (K + 1)) 3)
        (scaledTrainF_periodic (1 / (15000 * ((m : ℝ) ^ 2 + (n : ℝ) ^ 2))))
        (scaledTrainF_periodic ((k : ℝ) / (27500 * ((m : ℝ) ^ 2 + (n : ℝ) ^ 2))))
        (gateWindow (1 / 6) ((m : ℝ) ^ 2 / (375 * (k : ℝ) * ((m : ℝ) ^ 2 + (n : ℝ) ^ 2)))
          ((m : ℝ) ^ 2 / (7 * (k : ℝ) * ((m : ℝ) ^ 2 + (n : ℝ) ^ 2))) (4 / 5)) 1
        Q
        (prodRay (chainRay (finePacket (L := J + 1) m θ) (finePacket_ne_zero_at hm hJ θ))
        (oneSiteRay ((H : ℕ) : ZMod (J + 1))))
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
  have b1 := released_detector_idle_shift_le hH
    (Matrix.isHermitian_zero :
      (0 : Matrix ((ZMod (J + 1) × Fin 2) × ZMod (J + 1)) ((ZMod (J + 1) × Fin 2) × ZMod (J
          + 1)) ℂ).IsHermitian) hHR
    (scaledTrainF_periodic (1 / (15000 * ((m : ℝ) ^ 2 + (n : ℝ) ^ 2))))
    (scaledTrainF_periodic ((k : ℝ) / (27500 * ((m : ℝ) ^ 2 + (n : ℝ) ^ 2))))
    (contDiff_gateWindow (1 / 6) ((m : ℝ) ^ 2 / (375 * (k : ℝ) * ((m : ℝ) ^ 2 + (n : ℝ) ^ 2)))
      ((m : ℝ) ^ 2 / (7 * (k : ℝ) * ((m : ℝ) ^ 2 + (n : ℝ) ^ 2))) (4 / 5)).continuous
    (c := 1) (by norm_num) (Q := Q)
    hQ1
    (prodRay (chainRay (finePacket (L := J + 1) m θ) (finePacket_ne_zero_at hm hJ θ))
        (oneSiteRay ((H : ℕ) : ZMod (J + 1))))
    (chainRay (finePacket (L := K + 1) n 0) (finePacket_ne_zero hn hK))
    (a₀ := 1 / 6) (gateWindow_nonneg _ _ _ _) (gateWindow_le_one _ _ _ _)
    (gateWindow_eq_zero w0 w1 w2 w3 le_rfl (by linarith))
    (φ := 0) (by rw [hκe]; exact hκ0) (χ₂ := 0) (by rw [hρe]; exact hρ0)
    (t := 1250 * ((m : ℝ) ^ 2 + (n : ℝ) ^ 2) * (Real.pi / 2 + 6 / (k : ℝ)) - θ)
    (ε' := ε') (sub_nonneg.2 (hθ1.trans hst))
    (fun s _ _ => arenaObs_zero' _)
    hQε
  rw [hρe] at b1
  exact b1

/-- ★★ **The displacement of the receiver's detector when the event is a meeting**, with a
clock that hops and stays where it is, at the prepared start: at most `1/100` at the first
reading time, between `9/25` and `2/3` at the second. -/
theorem released_meetingEvent_shift_bounds {J K H m n k : ℕ}
    (hJ2 : J + 1 = 2 * H)
    {T : Matrix (ZMod (K + 1)) (ZMod (K + 1)) ℂ} (hT : T.IsHermitian)
    (qs : GenArena (ZMod (K + 1))) (hk5 : 5 ≤ k) (hm : 0 < m)
    (hn : 0 < n) (hmk : 100 * k ^ 3 ≤ m) (hnk : 800 * k ^ 3 ≤ n)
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
        (eventClockStart H qs hm hJ θ hn hK e)
        (1250 * ((m : ℝ) ^ 2 + (n : ℝ) ^ 2) * (Real.pi / 2 - 1 / (k : ℝ)) - θ) ≤ 1 / 100
      ∧ 9 / 25 ≤ stepShift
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
        (eventClockStart H qs hm hJ θ hn hK e)
        (1250 * ((m : ℝ) ^ 2 + (n : ℝ) ^ 2) * (Real.pi / 2 + 6 / (k : ℝ)) - θ)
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
        (eventClockStart H qs hm hJ θ hn hK e)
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
  have hmnr : 7 * ((m : ℝ) ^ 2 + (n : ℝ) ^ 2) ≤ 3 * (k : ℝ) * (n : ℝ) ^ 2 := by
    exact_mod_cast hmn
  obtain ⟨-, -, -, -, -, o6, o7, -, -, -, -, -, -, -⟩ :=
    releasedLate_times ha hb hkr hmnr
  have hPh : (eventMeetProj J).IsHermitian :=
    eventMeetProj_isHermitian J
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
        (oneSiteRay ((H : ℕ) : ZMod (J + 1))))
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
          (eventClockStart H qs hm hJ θ hn hK e)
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
          (eventClockStart H qs hm hJ θ hn hK e)
          t
        ≤ returnDetectorShift hH' hPh hHR
          (scaledTrainF_periodic (1 / (15000 * ((m : ℝ) ^ 2 + (n : ℝ) ^ 2))))
              (scaledTrainF_periodic ((k : ℝ) / (27500 * ((m : ℝ) ^ 2 + (n : ℝ) ^ 2))))
          (gateWindow (1 / 6) ((m : ℝ) ^ 2 / (375 * (k : ℝ) * ((m : ℝ) ^ 2 + (n : ℝ) ^ 2)))
          ((m : ℝ) ^ 2 / (7 * (k : ℝ) * ((m : ℝ) ^ 2 + (n : ℝ) ^ 2))) (4 / 5)) 1
          (regionProj (aheadArc (K + 1) (Real.pi / 2 - 1 / (2 * (k : ℝ))) (15 / (k : ℝ))))
          (prodRay (chainRay (finePacket (L := J + 1) m θ) (finePacket_ne_zero_at hm hJ θ))
        (oneSiteRay ((H : ℕ) : ZMod (J + 1))))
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
        (oneSiteRay ((H : ℕ) : ZMod (J + 1)))) (hopClockRay qs))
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
  obtain ⟨u1, -⟩ := released_eventRegion_shift_bounds hJ2 hk hm hn hmk hmn hmn' hJ hK hθ0 hθ1
    (Q := (regionProj (aheadArc (K + 1) (Real.pi / 2 - 1 / (2 * (k : ℝ))) (15 / (k : ℝ)))))
    (arenaObs_regionProj_nonneg _) (arenaObs_regionProj_le_one _)
    (ε' := 1 / (200 * (k : ℝ))) (q' := 0)
    (fun τ h0 h1 => arenaObs_outerArc_finePacket_le hn hK hk5 hnk h0 h1)
    (fun τ _ _ => arenaObs_regionProj_nonneg _ _)
  obtain ⟨-, i2⟩ := released_eventRegion_shift_bounds hJ2 hk hm hn hmk hmn hmn' hJ hK hθ0 hθ1
    (Q := (regionProj (aheadArc (K + 1) (Real.pi / 2 + 1 / (2 * (k : ℝ))) (13 / (k : ℝ)))))
    (arenaObs_regionProj_nonneg _) (arenaObs_regionProj_le_one _)
    (ε' := 1) (q' := 1 - 1 / (200 * (k : ℝ)))
    (fun τ _ _ => arenaObs_regionProj_le_one _ _)
    (fun τ h0 h1 => le_arenaObs_innerArc_finePacket hn hK hk5 hnk h0 h1)
  have s1 := (hsand _ hta hab).2
  have s2 := (hsand _ ht2 le_rfl).1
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
        (eventClockStart H qs hm hJ θ hn hK e)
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
        (eventClockStart H qs hm hJ θ hn hK e)
        (1250 * ((m : ℝ) ^ 2 + (n : ℝ) ^ 2) * (Real.pi / 2 + 6 / (k : ℝ)) - θ)
      - stepShift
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
        (eventClockStart H qs hm hJ θ hn hK e)
        (1250 * ((m : ℝ) ^ 2 + (n : ℝ) ^ 2) * (Real.pi / 2 - 1 / (k : ℝ)) - θ)|
      ≤ |(scaledTrainF_periodic ((k : ℝ) / (27500 * ((m : ℝ) ^ 2 +
          (n : ℝ) ^ 2)))).deriv_periodic.lift (0 : AddCircle (1 : ℝ))|
        * (2 * ((1250 * ((m : ℝ) ^ 2 + (n : ℝ) ^ 2) * (Real.pi / 2 + 6 / (k : ℝ)) - θ)
          - (1250 * ((m : ℝ) ^ 2 + (n : ℝ) ^ 2) * (Real.pi / 2 - 1 / (k : ℝ)) - θ))) :=
    abs_stepShift_sub_le _ _ _ _ hGdb (eventClockStart H qs hm hJ θ hn hK e) hab
  rw [habs, n2] at e1
  have e3 := (abs_le.1 e1).2
  exact ⟨b1, n1.trans (a2.trans s2), by linarith⟩

/-- **The displacement of the receiver's detector in the control**, with the target beside
the event carrier and the event pointer coupled to nothing: at most `1/100` at the second
reading time. -/
theorem released_meetingEvent_idle_shift_le {J K H m n k : ℕ}
    {T : Matrix (ZMod (K + 1)) (ZMod (K + 1)) ℂ} (hT : T.IsHermitian)
    (qs : GenArena (ZMod (K + 1))) (hk5 : 5 ≤ k) (hm : 0 < m)
    (hn : 0 < n) (hnk : 800 * k ^ 3 ≤ n)
    (hJ : 640000 * m ^ 3 ≤ J + 1)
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
      (contMDiff_coupledEnergy (Matrix.reindex e e (((diracHam (L := J + 1) (fineHop m (J
          + 1)) 3 ⊗ₖ (1 : Matrix (ZMod (J + 1)) (ZMod (J + 1)) ℂ))
            ⊗ₖ (1 : Matrix (ZMod (K + 1) × Fin 2) (ZMod (K + 1) × Fin 2) ℂ)
          + (1 : Matrix ((ZMod (J + 1) × Fin 2) × ZMod (J + 1)) ((ZMod (J + 1) × Fin 2) × ZMod
              (J + 1)) ℂ)
            ⊗ₖ hopClockH T ((k : ℝ) / (250 * ((m : ℝ) ^ 2 + (n : ℝ) ^ 2))))
          ⊗ₖ (1 : Matrix (ZMod (K + 1) × Fin 2) (ZMod (K + 1) × Fin 2) ℂ)))
        (Matrix.reindex e e (((0 : Matrix ((ZMod (J + 1) × Fin 2) × ZMod (J + 1)) ((ZMod (J
            + 1) × Fin 2) × ZMod (J + 1)) ℂ)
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
        (eventClockStart H qs hm hJ θ hn hK e)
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
  have hPh : (0 : Matrix ((ZMod (J + 1) × Fin 2) × ZMod (J + 1)) ((ZMod (J + 1) × Fin 2) × ZMod
      (J + 1)) ℂ).IsHermitian :=
    Matrix.isHermitian_zero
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
        (oneSiteRay ((H : ℕ) : ZMod (J + 1))))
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
          (Matrix.reindex e e (((0 : Matrix ((ZMod (J + 1) × Fin 2) × ZMod (J + 1)) ((ZMod (J
              + 1) × Fin 2) × ZMod (J + 1)) ℂ)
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
          (eventClockStart H qs hm hJ θ hn hK e)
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
          (Matrix.reindex e e (((0 : Matrix ((ZMod (J + 1) × Fin 2) × ZMod (J + 1)) ((ZMod (J
              + 1) × Fin 2) × ZMod (J + 1)) ℂ)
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
          (eventClockStart H qs hm hJ θ hn hK e)
          t
        ≤ returnDetectorShift hH' hPh hHR
          (scaledTrainF_periodic (1 / (15000 * ((m : ℝ) ^ 2 + (n : ℝ) ^ 2))))
              (scaledTrainF_periodic ((k : ℝ) / (27500 * ((m : ℝ) ^ 2 + (n : ℝ) ^ 2))))
          (gateWindow (1 / 6) ((m : ℝ) ^ 2 / (375 * (k : ℝ) * ((m : ℝ) ^ 2 + (n : ℝ) ^ 2)))
          ((m : ℝ) ^ 2 / (7 * (k : ℝ) * ((m : ℝ) ^ 2 + (n : ℝ) ^ 2))) (4 / 5)) 1
          (regionProj (aheadArc (K + 1) (Real.pi / 2 - 1 / (2 * (k : ℝ))) (15 / (k : ℝ))))
          (prodRay (chainRay (finePacket (L := J + 1) m θ) (finePacket_ne_zero_at hm hJ θ))
        (oneSiteRay ((H : ℕ) : ZMod (J + 1))))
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
        (oneSiteRay ((H : ℕ) : ZMod (J + 1)))) (hopClockRay qs))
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
  have u1 := released_eventRegion_idle_shift_le (H := H) hk hm hn hJ hK hθ1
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
        (Matrix.reindex e e (((0 : Matrix ((ZMod (J + 1) × Fin 2) × ZMod (J + 1)) ((ZMod (J
            + 1) × Fin 2) × ZMod (J + 1)) ℂ)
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
        (eventClockStart H qs hm hJ θ hn hK e)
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
/-- **The tick readout of the arena in which the event is a meeting**: the event carrier
with a target beside it, the clock with the hop `T`, the return carrier. Pointer `0` is the
event's, coupled to the observable `P` of the event carrier and the target (the meeting
projector, or `0` in the control); pointer `1` the receiver's detector, coupled to the
coincidence projector of the clock's site and the return carrier's site; pointer `2` the
stamp's, coupled to the clock's quadrature through a window of the detector's angle. -/
def meetingEventReadout {J K : ℕ} (T : Matrix (ZMod (K + 1)) (ZMod (K + 1)) ℂ)
    (m k : ℕ) {n : ℕ} (hn : 0 < n)
    (hK : 640000 * n ^ 3 ≤ K + 1) (P : Matrix ((ZMod (J + 1) × Fin 2) × ZMod (J + 1)) ((ZMod (J
        + 1) × Fin 2) × ZMod (J + 1)) ℂ)
    (e : (((ZMod (J + 1) × Fin 2) × ZMod (J + 1)) × (ZMod (K + 1) × Fin 2)) × (ZMod (K + 1) × Fin 2)
      ≃ Fin (N + 1)) :=
  stampReadout
    (contMDiff_add_const_smul
      (contMDiff_coupledEnergy (Matrix.reindex e e (((diracHam (L := J + 1) (fineHop m (J
          + 1)) 3 ⊗ₖ (1 : Matrix (ZMod (J + 1)) (ZMod (J + 1)) ℂ))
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
/-- ★★★ **A meeting at one place stops a clock's count at another.** The event carrier's
packet and a target on the site `H` of its ring of `J + 1 = 2H` sites; the event pointer is
coupled to the meeting projector "the event carrier is within the angle `π/2` of the
target". Its record releases the return carrier, whose arrival at the clock stops the
stamp, as in UD-297. For `k ≥ 5`, `m ≥ 100 k³`, `n ≥ 800 k³`, `m ≤ n`, a clock that stays
where it is, and every start `θ` of UD-289: there is an open set of starts of the whole
arena, containing the prepared start, such that from each of its starts, on whatever
fibre, at every flow time `t` of
`[1250 (m² + n²)(π/2 + 6/k) − θ, 1250 (m² + n²)(π/2 + 8/k) − θ]`, there is a number `c` for
which the three facts "the detector has counted `0` at `1250 (m² + n²)(π/2 − 1/k) − θ`",
"the detector has counted `1` at `1250 (m² + n²)(π/2 + 6/k) − θ`" and "the stamp has
counted `c` at `t`" are recorded facts of the one run, and
`|2π c − R (625π (m² + n²) − θ)| ≤ 62π`, `R = k/(250 (m² + n²))`. -/
theorem released_meetingEvent_open_starts {J K H m n k : ℕ}
    (hJ2 : J + 1 = 2 * H)
    {T : Matrix (ZMod (K + 1)) (ZMod (K + 1)) ℂ} (hT : T.IsHermitian)
    (qs : GenArena (ZMod (K + 1))) (hk5 : 5 ≤ k) (hm : 0 < m)
    (hn : 0 < n) (hmk : 100 * k ^ 3 ≤ m) (hnk : 800 * k ^ 3 ≤ n)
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
      ∧ (eventOneRunStart H qs hm hJ θ hn hK e) ∈ U
      ∧ ∀ z ∈ U,
        ∀ t, (1250 * ((m : ℝ) ^ 2 + (n : ℝ) ^ 2) * (Real.pi / 2 + 6 / (k : ℝ)) - θ) ≤ t →
        t ≤ (1250 * ((m : ℝ) ^ 2 + (n : ℝ) ^ 2) * (Real.pi / 2 + 8 / (k : ℝ)) - θ) →
        ∃ c : ℕ, z ∈ compatibleSet (meetingEventReadout T m k hn hK
            (eventMeetProj J) e).semantics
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
  have d0 := stepShift_zero hHs hGd hhd hcd (eventClockStart H qs hm hJ θ hn hK e)
  have E3 : ∀ t : ℝ, stampShift hHs hGd hKc hhd hcd hhc hcc hw hcw
        (eventOneRunStart H qs hm hJ θ hn hK e) t
      = gatedSineShift ((k : ℝ) / (1000 * ((m : ℝ) ^ 2 + (n : ℝ) ^ 2)))
        ((k : ℝ) / (250 * ((m : ℝ) ^ 2 + (n : ℝ) ^ 2)))
        (fun u => 1 - arcWindow (1 / 6) (7 / 30) (1 / 6)
          (1 / 12 + stepShift hHs hGd hhd hcd (eventClockStart H qs hm hJ θ hn hK e) u)) t :=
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
        (oneSiteRay ((H : ℕ) : ZMod (J + 1))))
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
      (1 / 12 + stepShift hHs hGd hhd hcd (eventClockStart H qs hm hJ θ hn hK e) u) :=
    continuous_const.sub (hcw.continuous.comp
      (continuous_const.add
        (continuous_stepShift_time hHs hGd hhd hcd (eventClockStart H qs hm hJ θ hn hK e))))
  obtain ⟨b1, b2, b3⟩ := released_meetingEvent_shift_bounds hJ2 hT qs hk5 hm hn hmk hnk hmn hmn'
      hJ hK hθ0 hθ1 e hloc
  have hbc : (1250 * ((m : ℝ) ^ 2 + (n : ℝ) ^ 2) * (Real.pi / 2 + 6 / (k : ℝ)) - θ)
      ≤ (1250 * ((m : ℝ) ^ 2 + (n : ℝ) ^ 2) * (Real.pi / 2 + 8 / (k : ℝ)) - θ) :=
    sub_le_sub_right m3 θ
  have hTAC : (1250 * ((m : ℝ) ^ 2 + (n : ℝ) ^ 2) * (Real.pi / 2 - 1 / (k : ℝ)) - θ)
      ≤ (1250 * ((m : ℝ) ^ 2 + (n : ℝ) ^ 2) * (Real.pi / 2 + 8 / (k : ℝ)) - θ) := hab.trans hbc
  have hmono := monotoneOn_stepShift hHs hGd hhd hcd hGd0
    (eventClockStart H qs hm hJ θ hn hK e) hneg.le
    (1250 * ((m : ℝ) ^ 2 + (n : ℝ) ^ 2) * (Real.pi / 2 + 8 / (k : ℝ)) - θ)
  have dm : ∀ a b : ℝ, 0 ≤ a → a ≤ b →
      b ≤ (1250 * ((m : ℝ) ^ 2 + (n : ℝ) ^ 2) * (Real.pi / 2 + 8 / (k : ℝ)) - θ) →
      stepShift hHs hGd hhd hcd (eventClockStart H qs hm hJ θ hn hK e) a
        ≤ stepShift hHs hGd hhd hcd (eventClockStart H qs hm hJ θ hn hK e) b := fun a b h1 h2 h3 =>
    hmono ⟨h1, h2.trans h3⟩ ⟨h1.trans h2, h3⟩ h2
  have dA : ∀ u, 0 ≤ u →
      u ≤ (1250 * ((m : ℝ) ^ 2 + (n : ℝ) ^ 2) * (Real.pi / 2 - 1 / (k : ℝ)) - θ) →
      0 ≤ stepShift hHs hGd hhd hcd (eventClockStart H qs hm hJ θ hn hK e) u
        ∧ stepShift hHs hGd hhd hcd (eventClockStart H qs hm hJ θ hn hK e) u ≤ 1 / 100 := by
    intro u h1 h2
    have e1 := dm 0 u le_rfl h1 (h2.trans hTAC)
    rw [d0] at e1
    exact ⟨e1, (dm u _ h1 h2 hTAC).trans b1⟩
  have dB : ∀ u, (1250 * ((m : ℝ) ^ 2 + (n : ℝ) ^ 2) * (Real.pi / 2 + 6 / (k : ℝ)) - θ) ≤ u →
      u ≤ (1250 * ((m : ℝ) ^ 2 + (n : ℝ) ^ 2) * (Real.pi / 2 + 8 / (k : ℝ)) - θ) →
      9 / 25 ≤ stepShift hHs hGd hhd hcd (eventClockStart H qs hm hJ θ hn hK e) u
        ∧ stepShift hHs hGd hhd hcd (eventClockStart H qs hm hJ θ hn hK e) u ≤ 17 / 20 := by
    intro u h1 h2
    have e1 : |stepShift hHs hGd hhd hcd (eventClockStart H qs hm hJ θ hn hK e) u
        - stepShift hHs hGd hhd hcd (eventClockStart H qs hm hJ θ hn hK e)
          (1250 * ((m : ℝ) ^ 2 + (n : ℝ) ^ 2) * (Real.pi / 2 + 6 / (k : ℝ)) - θ)|
        ≤ |hhd.deriv_periodic.lift (0 : AddCircle (1 : ℝ))|
          * (2 * (u - (1250 * ((m : ℝ) ^ 2 + (n : ℝ) ^ 2) * (Real.pi / 2 + 6 / (k : ℝ)) - θ))) :=
      abs_stepShift_sub_le hHs hGd hhd hcd hGdb (eventClockStart H qs hm hJ θ hn hK e) h1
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
        (1 / 12 + stepShift hHs hGd hhd hcd (eventClockStart H qs hm hJ θ hn hK e) u) = 1 :=
    fun u h1 h2 => by
      obtain ⟨p, q⟩ := dA u h1 h2
      exact arcWindow_eq_one (by norm_num) (by norm_num) (by norm_num)
        (by rw [abs_le]; constructor <;> linarith)
  have gB : ∀ u, (1250 * ((m : ℝ) ^ 2 + (n : ℝ) ^ 2) * (Real.pi / 2 + 6 / (k : ℝ)) - θ) ≤ u →
      u ≤ (1250 * ((m : ℝ) ^ 2 + (n : ℝ) ^ 2) * (Real.pi / 2 + 8 / (k : ℝ)) - θ) →
      arcWindow (1 / 6) (7 / 30) (1 / 6)
        (1 / 12 + stepShift hHs hGd hhd hcd (eventClockStart H qs hm hJ θ hn hK e) u) = 0 :=
    fun u h1 h2 => by
      obtain ⟨p, q⟩ := dB u h1 h2
      have hnn : 0 ≤ 1 / 12
          + stepShift hHs hGd hhd hcd (eventClockStart H qs hm hJ θ hn hK e) u - 1 / 6 := by
        linarith
      exact arcWindow_eq_zero (by norm_num) (by norm_num) (by norm_num)
        (by rw [abs_of_nonneg hnn]; linarith) (by rw [abs_of_nonneg hnn]; linarith)
  have hopen2 : ∀ t, 0 ≤ t →
      t ≤ (1250 * ((m : ℝ) ^ 2 + (n : ℝ) ^ 2) * (Real.pi / 2 - 1 / (k : ℝ)) - θ) →
      |stampShift hHs hGd hKc hhd hcd hhc hcc hw hcw (eventOneRunStart H qs hm hJ θ hn hK e) t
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
      |stampShift hHs hGd hKc hhd hcd hhc hcc hw hcw (eventOneRunStart H qs hm hJ θ hn hK e) t
        - stampShift hHs hGd hKc hhd hcd hhc hcc hw hcw (eventOneRunStart H qs hm hJ θ hn hK e) s|
        ≤ 0 := fun s t h1 h2 h3 => by
    rw [E3 t, E3 s]
    refine (abs_gatedSineShift_sub_le hWc hρ0.le h2 (C := 0)
      fun u hu1 hu2 => ?_).trans (by rw [zero_mul, mul_zero])
    rw [gB u (h1.trans hu1) (hu2.trans h3)]
    norm_num
  obtain ⟨τ, bd, hτ1, hbd0, hbd2, hz1⟩ := exists_mem_stampArrivalStarts hHs hGd hKc hhd hcd
    hhc hcc hw hcw (eventClockStart H qs hm hJ θ hn hK e)
    (ψ := ((((1 / 12 : ℝ) : ℝ) : AddCircle (1 : ℝ)), (0 : AddCircle (1 : ℝ))))
    (scaledTrainF_lift_zero _) (r₀ := 1 / 12) ⟨by norm_num, by norm_num⟩ rfl hta hab
    (hmono.mono (Icc_subset_Icc_right hbc))
    (lt_of_le_of_lt b1 (by norm_num))
    (lt_of_lt_of_le (by norm_num) b2)
    (by linarith [(dB _ le_rfl hbc).2])
  have hz2 : (eventOneRunStart H qs hm hJ θ hn hK e)
      ∈ stampReadingStarts hHs hGd hKc hhd hcd hhc hcc hw hcw
        (eventOneRunStart H qs hm hJ θ hn hK e)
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
/-- ★★★ **The control, on an open set of starts.** The same arena with the event pointer
coupled to nothing (`P = 0`): no meeting is recorded, and there is an open set of starts,
containing the prepared start, such that from each of its starts, at every flow time `t`
of `[0, 1250 (m² + n²)(π/2 + 6/k) − θ]`, there is a number `c` for which "the detector has
counted `0` at `1250 (m² + n²)(π/2 + 6/k) − θ`" and "the stamp has counted `c` at `t`" are
recorded facts of the one run, and `|2π c − R t| ≤ 2π`. -/
theorem released_meetingEvent_idle_open_starts {J K H m n k : ℕ}
    {T : Matrix (ZMod (K + 1)) (ZMod (K + 1)) ℂ} (hT : T.IsHermitian)
    (qs : GenArena (ZMod (K + 1))) (hk5 : 5 ≤ k) (hm : 0 < m)
    (hn : 0 < n) (hnk : 800 * k ^ 3 ≤ n)
    (hmn : 7 * (m ^ 2 + n ^ 2) ≤ 3 * k * n ^ 2) (hJ : 640000 * m ^ 3 ≤ J + 1)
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
      ∧ (eventOneRunStart H qs hm hJ θ hn hK e) ∈ U
      ∧ ∀ z ∈ U,
        ∀ t, 0 ≤ t →
        t ≤ (1250 * ((m : ℝ) ^ 2 + (n : ℝ) ^ 2) * (Real.pi / 2 + 6 / (k : ℝ)) - θ) →
        ∃ c : ℕ, z ∈ compatibleSet (meetingEventReadout T m k hn hK
            (0 : Matrix ((ZMod (J + 1) × Fin 2) × ZMod (J + 1)) ((ZMod (J + 1) × Fin 2) × ZMod
                (J + 1)) ℂ) e).semantics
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
  have hPh : (0 : Matrix ((ZMod (J + 1) × Fin 2) × ZMod (J + 1)) ((ZMod (J + 1) × Fin 2) × ZMod
      (J + 1)) ℂ).IsHermitian :=
    Matrix.isHermitian_zero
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
        (Matrix.reindex e e (((0 : Matrix ((ZMod (J + 1) × Fin 2) × ZMod (J + 1)) ((ZMod (J
            + 1) × Fin 2) × ZMod (J + 1)) ℂ)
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
  have d0 := stepShift_zero hHs hGd hhd hcd (eventClockStart H qs hm hJ θ hn hK e)
  have E3 : ∀ t : ℝ, stampShift hHs hGd hKc hhd hcd hhc hcc hw hcw
        (eventOneRunStart H qs hm hJ θ hn hK e) t
      = gatedSineShift ((k : ℝ) / (1000 * ((m : ℝ) ^ 2 + (n : ℝ) ^ 2)))
        ((k : ℝ) / (250 * ((m : ℝ) ^ 2 + (n : ℝ) ^ 2)))
        (fun u => 1 - arcWindow (1 / 6) (7 / 30) (1 / 6)
          (1 / 12 + stepShift hHs hGd hhd hcd (eventClockStart H qs hm hJ θ hn hK e) u)) t :=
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
        (oneSiteRay ((H : ℕ) : ZMod (J + 1))))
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
      (1 / 12 + stepShift hHs hGd hhd hcd (eventClockStart H qs hm hJ θ hn hK e) u) :=
    continuous_const.sub (hcw.continuous.comp
      (continuous_const.add
        (continuous_stepShift_time hHs hGd hhd hcd (eventClockStart H qs hm hJ θ hn hK e))))
  have d1 := released_meetingEvent_idle_shift_le (H := H) hT qs hk5 hm hn hnk hJ hK hθ0 hθ1 e hloc
  have hmono := monotoneOn_stepShift hHs hGd hhd hcd hGd0
    (eventClockStart H qs hm hJ θ hn hK e) hneg.le
    (1250 * ((m : ℝ) ^ 2 + (n : ℝ) ^ 2) * (Real.pi / 2 + 6 / (k : ℝ)) - θ)
  have dm : ∀ a b : ℝ, 0 ≤ a → a ≤ b →
      b ≤ (1250 * ((m : ℝ) ^ 2 + (n : ℝ) ^ 2) * (Real.pi / 2 + 6 / (k : ℝ)) - θ) →
      stepShift hHs hGd hhd hcd (eventClockStart H qs hm hJ θ hn hK e) a
        ≤ stepShift hHs hGd hhd hcd (eventClockStart H qs hm hJ θ hn hK e) b := fun a b h1 h2 h3 =>
    hmono ⟨h1, h2.trans h3⟩ ⟨h1.trans h2, h3⟩ h2
  have dA : ∀ u, 0 ≤ u →
      u ≤ (1250 * ((m : ℝ) ^ 2 + (n : ℝ) ^ 2) * (Real.pi / 2 + 6 / (k : ℝ)) - θ) →
      0 ≤ stepShift hHs hGd hhd hcd (eventClockStart H qs hm hJ θ hn hK e) u
        ∧ stepShift hHs hGd hhd hcd (eventClockStart H qs hm hJ θ hn hK e) u ≤ 1 / 100 := by
    intro u h1 h2
    have e1 := dm 0 u le_rfl h1 h2
    rw [d0] at e1
    exact ⟨e1, (dm u _ h1 h2 le_rfl).trans d1⟩
  have gA : ∀ u, 0 ≤ u →
      u ≤ (1250 * ((m : ℝ) ^ 2 + (n : ℝ) ^ 2) * (Real.pi / 2 + 6 / (k : ℝ)) - θ) →
      arcWindow (1 / 6) (7 / 30) (1 / 6)
        (1 / 12 + stepShift hHs hGd hhd hcd (eventClockStart H qs hm hJ θ hn hK e) u) = 1 :=
    fun u h1 h2 => by
      obtain ⟨p, q⟩ := dA u h1 h2
      exact arcWindow_eq_one (by norm_num) (by norm_num) (by norm_num)
        (by rw [abs_le]; constructor <;> linarith)
  have hopen2 : ∀ t, 0 ≤ t →
      t ≤ (1250 * ((m : ℝ) ^ 2 + (n : ℝ) ^ 2) * (Real.pi / 2 + 6 / (k : ℝ)) - θ) →
      |stampShift hHs hGd hKc hhd hcd hhc hcc hw hcw (eventOneRunStart H qs hm hJ θ hn hK e) t
        - ((k : ℝ) / (1000 * ((m : ℝ) ^ 2 + (n : ℝ) ^ 2)))
          / ((k : ℝ) / (250 * ((m : ℝ) ^ 2 + (n : ℝ) ^ 2)))
          * (1 - Real.cos (((k : ℝ) / (250 * ((m : ℝ) ^ 2 + (n : ℝ) ^ 2))) * t))|
        ≤ 0 := fun t h1 h2 => by
    rw [E3 t]
    refine (abs_gatedSineShift_sub_swing_le hWc hR.ne' hρ0.le h1 (ε := 0)
      fun u hu0 hu1 => ?_).trans (by rw [zero_mul, mul_zero])
    rw [gA u hu0 (hu1.trans h2), sub_self]
    exact ⟨le_rfl, le_rfl⟩
  have hz1 : (eventOneRunStart H qs hm hJ θ hn hK e)
      ∈ stampZeroStarts hHs hGd hKc hhd hcd hhc hcc hw hcw
        (1250 * ((m : ℝ) ^ 2 + (n : ℝ) ^ 2) * (Real.pi / 2 + 6 / (k : ℝ)) - θ) :=
    mem_stampZeroStarts_of_lift_eq_zero hHs hGd hKc hhd hcd hhc hcc hw hcw
      (eventClockStart H qs hm hJ θ hn hK e)
      (ψ := ((((1 / 12 : ℝ) : ℝ) : AddCircle (1 : ℝ)), (0 : AddCircle (1 : ℝ))))
      (scaledTrainF_lift_zero _) (r₀ := 1 / 12) ⟨by norm_num, by norm_num⟩ rfl hmono
      (lt_of_le_of_lt d1 (by norm_num))
  have hz2 : (eventOneRunStart H qs hm hJ θ hn hK e)
      ∈ stampReadingStarts hHs hGd hKc hhd hcd hhc hcc hw hcw
        (eventOneRunStart H qs hm hJ θ hn hK e)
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
/-- ★★★ **A meeting at one place stops a clock's count at another, from a set of starts of
positive measure.** With the event a meeting: the set of starts of the whole arena from
which the receiver's detector has counted `0` and then `1` at the two flow times of UD-285
and, at every flow time of
`[1250 (m² + n²)(π/2 + 6/k) − θ, 1250 (m² + n²)(π/2 + 8/k) − θ]`, the stamp has counted a `c`
with `|2π c − R (625π (m² + n²) − θ)| ≤ 62π`, all as facts of the one run, has positive
measure for the measure of the dynamics. -/
theorem released_meetingEvent_measure_pos {J K H m n k : ℕ}
    (hJ2 : J + 1 = 2 * H)
    {T : Matrix (ZMod (K + 1)) (ZMod (K + 1)) ℂ} (hT : T.IsHermitian)
    (qs : GenArena (ZMod (K + 1))) (hk5 : 5 ≤ k) (hm : 0 < m)
    (hn : 0 < n) (hmk : 100 * k ^ 3 ≤ m) (hnk : 800 * k ^ 3 ≤ n)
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
        ∃ c : ℕ, z ∈ compatibleSet (meetingEventReadout T m k hn hK
            (eventMeetProj J) e).semantics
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
    released_meetingEvent_open_starts hJ2 hT qs hk5 hm hn hmk hnk hmn hmn' hJ hK hθ0 hθ1 e hloc
  have := isOpenPosMeasure_stampMeasure N
  exact (hU.measure_pos _ ⟨_, hx⟩).trans_le (measure_mono fun z hz' => hsub z hz')

set_option synthInstance.maxSize 1024 in
/-- ★★★ **The control, from a set of starts of positive measure.** With the event pointer
coupled to nothing: the set of starts from which the detector has counted `0` at
`1250 (m² + n²)(π/2 + 6/k) − θ` and, at every flow time `t` up to it, the stamp has counted
a `c` with `|2π c − R t| ≤ 2π`, as facts of the one run, has positive measure for the
measure of the dynamics. -/
theorem released_meetingEvent_idle_measure_pos {J K H m n k : ℕ}
    {T : Matrix (ZMod (K + 1)) (ZMod (K + 1)) ℂ} (hT : T.IsHermitian)
    (qs : GenArena (ZMod (K + 1))) (hk5 : 5 ≤ k) (hm : 0 < m)
    (hn : 0 < n) (hnk : 800 * k ^ 3 ≤ n)
    (hmn : 7 * (m ^ 2 + n ^ 2) ≤ 3 * k * n ^ 2) (hJ : 640000 * m ^ 3 ≤ J + 1)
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
        ∀ t, 0 ≤ t →
        t ≤ (1250 * ((m : ℝ) ^ 2 + (n : ℝ) ^ 2) * (Real.pi / 2 + 6 / (k : ℝ)) - θ) →
        ∃ c : ℕ, z ∈ compatibleSet (meetingEventReadout T m k hn hK
            (0 : Matrix ((ZMod (J + 1) × Fin 2) × ZMod (J + 1)) ((ZMod (J + 1) × Fin 2) × ZMod
                (J + 1)) ℂ) e).semantics
              [TickReadout.startFact (1 : Fin 3)
                  (1250 * ((m : ℝ) ^ 2 + (n : ℝ) ^ 2) * (Real.pi / 2 + 6 / (k : ℝ)) - θ) 0,
                TickReadout.startFact (2 : Fin 3) t c]
          ∧ |(c : ℝ) * (2 * Real.pi)
              - ((k : ℝ) / (250 * ((m : ℝ) ^ 2 + (n : ℝ) ^ 2))) * t|
            ≤ 2 * Real.pi} := by
  obtain ⟨U, hU, hx, hsub⟩ :=
    released_meetingEvent_idle_open_starts (H := H) hT qs hk5 hm hn hnk hmn hJ hK hθ0 hθ1 e hloc
  have := isOpenPosMeasure_stampMeasure N
  exact (hU.measure_pos _ ⟨_, hx⟩).trans_le (measure_mono fun z hz' => hsub z hz')

end Instance

end CSD.RecordLayer

end
