/-
Copyright (c) 2026 Zayn Blore. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zayn Blore
-/
module

public import CsdLean4.RecordLayer.DistinguishableArrival
public import CsdLean4.RecordLayer.UnifiedReleasedNarrowMeeting

/-!
# Record transmission: a change at the source makes a record at the receiver

**Category:** 7-SigmaLayer (the record layer). BACKLOG #445, RS5 ("Operational information
transfer"), tasks 1, 2, 3, 7, 8, 9 (in part) and 10, on the arenas of #437.

The arenas of #437 have an event carrier and a target on one ring, a return carrier and a
clock on another, an event pointer coupled to "the event carrier is near the target", a
detector pointer at the clock, and a stamp driven by the clock through a window of the
detector's angle. #437 proves a run with a meeting and two controls, each as its own theorem.
This module joins them into statements about **two preparations under one energy**.

**The two preparations** (tasks 1 and 2). They are `eventOneRunStart D₁ …` and
`eventOneRunStart D₂ …`: the same event packet, clock, return packet and three pointer
angles; the target is on the site `D₁` in one and on `D₂` in the other. The readout and the
energy are one term (`targetEventReadout …`), the same for both.

**The record** (tasks 3, 7, 8). `TickReadout.RecordArrives` of
`RecordLayer/DistinguishableArrival.lean`, for the detector's pointer, between every start of
an open set around the first preparation and every start of an open set around the second.

* ★★★ `narrowMeeting_record_transmission`: **the transmission.** The target at the angle
  `π/2 + π/k` in the first preparation and out of the event carrier's reach in the second,
  the meeting narrow (`π/k`), the target and the clock hopping. With
  `t₀ = 1250 (m² + n²)(π/2 − 1/k) − θ` and `t₁ = 1250 (m² + n²)(π/2 + 6/k) − θ`:
  at `t₁` the detector has counted `1` in the first run and `0` in the second, and neither
  fact holds of the other run; up to `t₀` both have counted `0`; from `t₁` on the first has
  not counted `0`; the earliest flow time at which the two counts are not equal is in
  `[t₀, t₁]`. In the first run the stamp's count at every time of `[t₁, t₂]` is within `62π`
  of the phase `R (625π (m² + n²) − θ)`; in the second the stamp's count at `t₁` is within
  `2π` of the phase `R t₁`.
* ★★★ `meeting_record_both_controls`: **both controls** (task 10), for the wide meeting with
  a marked target. From one prepared start with the target on the site `H`: the record
  arrives. With the event pointer coupled to nothing (`P = 0`) and the same start: the
  detector has counted `0` at `t₁`. With the coupling kept and the target on a site `D` out of
  reach: the detector has counted `0` at `t₁`, and `RecordArrives` holds between the first and
  this run.

## Exact scope

* **The margin is an open set of starts, not a number.** Both runs hold from every start of an
  open set around the prepared one (of positive measure, as #437 proves for each). Its size is
  not bounded below.
* **The transmission time is a window of flow time from the preparation.** The two
  preparations differ from the flow time `0`. The window `[t₀, t₁]` has the width
  `8750 (m² + n²) / k` about `625π (m² + n²) − θ`, the event carrier's time to the target
  plus the return carrier's transit. The meeting itself is not a recorded fact (the event
  pointer is a gate and is not read), so no time "from the meeting" is stated.
* **Persistence is that of a history.** From `t₁` on the first run's count is not `0` at any
  time. Whether the detector's pointer stays displayed is not stated. For the second run
  nothing is said after `t₁`: on a ring the event carrier comes round to the target.
* **The stamp does not yet separate the two runs** (task 9 in part). The stamp is the
  operation that the detector's record controls. The first run's stamp is within `62π` of
  `R (625π (m² + n²) − θ)` and the second's at `t₁` within `2π` of `R t₁`, which is that phase
  plus `30`. The two intervals overlap, so these bounds do not show different counts at a
  common time. The stamp would have to be held about `16000π (m² + n²) / k` longer.
  `le_abs_gated_response` of `RecordLayer/OperationalInfluence.lean` gives the separation for
  any window-coupled second pointer whose driving observable has one sign; the stamp's
  driving observable is a clock quadrature, which has not.
* **What a record does control here is at the source.** The event pointer's record of the
  meeting releases the return carrier (UA-22), and the detector's count `1` against `0` is
  the proved consequence.
* **The first control changes the energy** (`P = 0`); it cannot do otherwise. The second
  keeps it.
* **In the wide statement the two runs share a start only for late starts**: the hypotheses on
  `D` force `θ` large (see `noMeeting_hypotheses_of_seven_eighths`). The narrow statement
  holds for every start of the arrival run, with `n² < 2 m²` roughly.
* **Supplied structure** (task 11). The rings' sites and their angles, the flow time, the
  carriers' speeds and the window numbers are supplied (UA-7, UA-8, UA-12, UA-18, UA-20,
  UA-22). The definition `RecordArrives` uses none of them: it needs a dynamics, a readout
  and two starts.
* **Everything else as UD-299 to UD-301**: on UA-18 (c′), not confirmed by the author.

References: `specs/BACKLOG.md` #445 (RS5), #437; `specs/unified-record-spacetime-plan.md`
(UA-7, UA-8, UA-12, UA-18, UA-20, UA-22, UO-26, UD-298, UD-299, UD-300, UD-301);
`RecordLayer/DistinguishableArrival.lean` (`TickReadout.RecordArrives`,
`TickReadout.recordArrives_of_facts`); `RecordLayer/UnifiedReleasedNarrowMeeting.lean`
(`released_narrowMeeting_stayingClock_open_starts`,
`released_narrowAway_stayingClock_open_starts`, `narrowAway_hypotheses_of_three_quarters`,
`ringAngle_narrowTarget`); `RecordLayer/UnifiedReleasedMeetingEvent.lean`
(`released_meetingEvent_open_starts`, `released_meetingEvent_idle_open_starts`);
`RecordLayer/UnifiedReleasedNoMeeting.lean` (`released_noMeeting_open_starts`);
`RecordLayer/OperationalInfluence.lean` (`le_abs_gated_response`); `specs/future-work.md`.
-/

@[expose] public section

noncomputable section

open CSD.CV CSD.LF4 CSD.SigmaLayer Projectivization Matrix.UnitaryGroup MeasureTheory
open NormedSpace Set
open scoped Manifold ContDiff Matrix Matrix.Norms.L2Operator LinearAlgebra.Projectivization
open scoped Topology Kronecker

namespace CSD.RecordLayer

section Transmission

variable {N : ℕ}

/-- The two reading times of the arrival run are in order, and the later of the detector's
two readings is not negative. -/
theorem transmission_times {m n k : ℕ} {θ : ℝ}
    (hθ1 : θ ≤ 1250 * (m : ℝ) ^ 2 * (Real.pi / 2 - 1 / (k : ℝ))) :
    0 ≤ 1250 * ((m : ℝ) ^ 2 + (n : ℝ) ^ 2) * (Real.pi / 2 + 6 / (k : ℝ)) - θ
      ∧ 1250 * ((m : ℝ) ^ 2 + (n : ℝ) ^ 2) * (Real.pi / 2 + 6 / (k : ℝ)) - θ
        ≤ 1250 * ((m : ℝ) ^ 2 + (n : ℝ) ^ 2) * (Real.pi / 2 + 8 / (k : ℝ)) - θ := by
  have hπ := Real.pi_pos
  have a1 : 0 ≤ (m : ℝ) ^ 2 * (1 / (k : ℝ)) := by positivity
  have a2 : 0 ≤ (n : ℝ) ^ 2 * Real.pi := by positivity
  have a3 : 0 ≤ ((m : ℝ) ^ 2 + (n : ℝ) ^ 2) * (6 / (k : ℝ)) := by positivity
  have hS : 0 ≤ 1250 * ((m : ℝ) ^ 2 + (n : ℝ) ^ 2) := by positivity
  have h68 : (6 : ℝ) / (k : ℝ) ≤ 8 / (k : ℝ) :=
    div_le_div_of_nonneg_right (by norm_num) (Nat.cast_nonneg k)
  have h2 := mul_le_mul_of_nonneg_left
    (by linarith : Real.pi / 2 + 6 / (k : ℝ) ≤ Real.pi / 2 + 8 / (k : ℝ)) hS
  refine ⟨?_, by linarith⟩
  have e1 : 1250 * (m : ℝ) ^ 2 * (Real.pi / 2 - 1 / (k : ℝ))
      = 625 * ((m : ℝ) ^ 2 * Real.pi) - 1250 * ((m : ℝ) ^ 2 * (1 / (k : ℝ))) := by ring
  have e2 : 1250 * ((m : ℝ) ^ 2 + (n : ℝ) ^ 2) * (Real.pi / 2 + 6 / (k : ℝ))
      = 625 * ((m : ℝ) ^ 2 * Real.pi) + 625 * ((n : ℝ) ^ 2 * Real.pi)
        + 1250 * (((m : ℝ) ^ 2 + (n : ℝ) ^ 2) * (6 / (k : ℝ))) := by ring
  rw [e1] at hθ1
  rw [e2]
  linarith

set_option synthInstance.maxSize 1024 in
/-- ★★★ **A change at the source makes a record at the receiver.** One arena and one energy:
the event pointer coupled to the narrow meeting of the event carrier and a target that hops,
the detector at a clock that hops, the stamp. Two preparations that differ only in the
target's site: `D₁` at the angle `π/2 + π/k`, and `D₂` out of the event carrier's reach. Then
there are open sets `U`, `V` of starts of the whole arena around the two preparations such
that, for every `z ∈ U` and `z' ∈ V`:

* a record arrives at the detector in the run from `z` and not in the run from `z'`, in the
  window `[1250 (m² + n²)(π/2 − 1/k) − θ, 1250 (m² + n²)(π/2 + 6/k) − θ]` of flow time
  (`TickReadout.RecordArrives`);
* in the run from `z`, at every flow time `t` of
  `[1250 (m² + n²)(π/2 + 6/k) − θ, 1250 (m² + n²)(π/2 + 8/k) − θ]`, the stamp has counted a
  `c` with `|2π c − R (625π (m² + n²) − θ)| ≤ 62π`, `R = k / (250 (m² + n²))`;
* in the run from `z'`, at `1250 (m² + n²)(π/2 + 6/k) − θ`, the stamp has counted a `c` with
  `|2π c − R t| ≤ 2π` for that time `t`. -/
theorem narrowMeeting_record_transmission {J K D₁ D₂ m n k : ℕ}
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
      ∧ ∀ z ∈ U, ∀ z' ∈ V,
        (targetEventReadout (ringHopH (K + 1) h) g m k hn hK
            (narrowMeetProj J (Real.pi / (k : ℝ))) e).RecordArrives (1 : Fin 3) z z'
          (1250 * ((m : ℝ) ^ 2 + (n : ℝ) ^ 2) * (Real.pi / 2 - 1 / (k : ℝ)) - θ)
          (1250 * ((m : ℝ) ^ 2 + (n : ℝ) ^ 2) * (Real.pi / 2 + 6 / (k : ℝ)) - θ)
        ∧ (∀ t, (1250 * ((m : ℝ) ^ 2 + (n : ℝ) ^ 2) * (Real.pi / 2 + 6 / (k : ℝ)) - θ) ≤ t →
          t ≤ (1250 * ((m : ℝ) ^ 2 + (n : ℝ) ^ 2) * (Real.pi / 2 + 8 / (k : ℝ)) - θ) →
          ∃ c : ℕ, z ∈ (targetEventReadout (ringHopH (K + 1) h) g m k hn hK
              (narrowMeetProj J (Real.pi / (k : ℝ))) e).semantics.event
                (TickReadout.startFact (2 : Fin 3) t c)
            ∧ |(c : ℝ) * (2 * Real.pi)
                - ((k : ℝ) / (250 * ((m : ℝ) ^ 2 + (n : ℝ) ^ 2)))
                  * (625 * Real.pi * ((m : ℝ) ^ 2 + (n : ℝ) ^ 2) - θ)|
              ≤ 62 * Real.pi)
        ∧ ∃ c : ℕ, z' ∈ (targetEventReadout (ringHopH (K + 1) h) g m k hn hK
              (narrowMeetProj J (Real.pi / (k : ℝ))) e).semantics.event
                (TickReadout.startFact (2 : Fin 3)
                  (1250 * ((m : ℝ) ^ 2 + (n : ℝ) ^ 2) * (Real.pi / 2 + 6 / (k : ℝ)) - θ) c)
            ∧ |(c : ℝ) * (2 * Real.pi)
                - ((k : ℝ) / (250 * ((m : ℝ) ^ 2 + (n : ℝ) ^ 2)))
                  * (1250 * ((m : ℝ) ^ 2 + (n : ℝ) ^ 2) * (Real.pi / 2 + 6 / (k : ℝ)) - θ)|
              ≤ 2 * Real.pi := by
  obtain ⟨U, hU, hxU, hsubU⟩ := released_narrowMeeting_stayingClock_open_starts (N := N)
    hD₁ hg hK4 hh hk5 hm hn hmk hnk hmn hmn' hJ hK hθ0 hθ1 e
  obtain ⟨V, hV, hxV, hsubV⟩ := released_narrowAway_stayingClock_open_starts (N := N)
    (D := D₂) hK4 hh hk5 hm hn hnk hmk hg hmn' hmn hJ hK hθ0 hθ1 hDa hDb hDc e
  obtain ⟨ht1, ht12⟩ := transmission_times (m := m) (n := n) (k := k) hθ1
  refine ⟨U, V, hU, hV, hxU, hxV, fun z hz z' hz' => ?_⟩
  obtain ⟨c, hc, -⟩ := hsubU z hz _ le_rfl ht12
  obtain ⟨c', hc', hb'⟩ := hsubV z' hz' _ ht1 le_rfl
  rw [mem_compatibleSet] at hc hc'
  refine ⟨TickReadout.recordArrives_of_facts _ (1 : Fin 3) ht1
    (hc _ List.mem_cons_self) (hc _ (List.mem_cons_of_mem _ List.mem_cons_self))
    (hc' _ List.mem_cons_self), fun t h1 h2 => ?_,
    c', hc' _ (List.mem_cons_of_mem _ List.mem_cons_self), hb'⟩
  obtain ⟨c₂, hc₂, hb₂⟩ := hsubU z hz t h1 h2
  exact ⟨c₂, (mem_compatibleSet _ _ _).1 hc₂ _
    (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)), hb₂⟩

set_option synthInstance.maxSize 1024 in
/-- ★★★ **Both controls.** The wide meeting with a marked target, a clock that stays where it
is. From an open set `U` around the prepared start with the target on the site `H` the record
arrives at the detector. Remove the interaction: with the event pointer coupled to nothing,
from an open set `W` around the same prepared start the detector has counted `0` at the later
reading time. Keep the interaction and prevent the encounter: with the target on a site `D`
out of the event carrier's reach, from an open set `V` around that start the detector has
counted `0` at that time, under the energy of the first run, so that
`TickReadout.RecordArrives` holds between every start of `U` and every start of `V`. -/
theorem meeting_record_both_controls {J K H D m n k : ℕ}
    (hJ2 : J + 1 = 2 * H)
    {T : Matrix (ZMod (K + 1)) (ZMod (K + 1)) ℂ} (hT : T.IsHermitian)
    (qs : GenArena (ZMod (K + 1))) (hk5 : 5 ≤ k) (hm : 0 < m)
    (hn : 0 < n) (hmk : 100 * k ^ 3 ≤ m) (hnk : 800 * k ^ 3 ≤ n)
    (hmn : 7 * (m ^ 2 + n ^ 2) ≤ 3 * k * n ^ 2) (hmn' : m ≤ n) (hJ : 640000 * m ^ 3 ≤ J + 1)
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
    ∃ U V W : Set (TriSigma N), IsOpen U ∧ IsOpen V ∧ IsOpen W
      ∧ (eventOneRunStart H qs hm hJ θ hn hK e) ∈ U
      ∧ (eventOneRunStart D qs hm hJ θ hn hK e) ∈ V
      ∧ (eventOneRunStart H qs hm hJ θ hn hK e) ∈ W
      ∧ (∀ z ∈ U, ∀ z' ∈ V,
        (meetingEventReadout T m k hn hK (eventMeetProj J) e).RecordArrives (1 : Fin 3) z z'
          (1250 * ((m : ℝ) ^ 2 + (n : ℝ) ^ 2) * (Real.pi / 2 - 1 / (k : ℝ)) - θ)
          (1250 * ((m : ℝ) ^ 2 + (n : ℝ) ^ 2) * (Real.pi / 2 + 6 / (k : ℝ)) - θ))
      ∧ ∀ z'' ∈ W, z'' ∈ (meetingEventReadout T m k hn hK
          (0 : Matrix ((ZMod (J + 1) × Fin 2) × ZMod (J + 1)) ((ZMod (J + 1) × Fin 2) × ZMod
              (J + 1)) ℂ) e).semantics.event
            (TickReadout.startFact (1 : Fin 3)
              (1250 * ((m : ℝ) ^ 2 + (n : ℝ) ^ 2) * (Real.pi / 2 + 6 / (k : ℝ)) - θ) 0) := by
  obtain ⟨U, hU, hxU, hsubU⟩ := released_meetingEvent_open_starts (N := N) hJ2 hT qs hk5 hm hn
    hmk hnk hmn hmn' hJ hK hθ0 hθ1 e hloc
  obtain ⟨V, hV, hxV, hsubV⟩ := released_noMeeting_open_starts (N := N) (D := D) hT qs hk5 hm
    hn hnk hmk hmn hJ hK hθ0 hθ1 hD1 hD2 e hloc
  obtain ⟨W, hW, hxW, hsubW⟩ := released_meetingEvent_idle_open_starts (N := N) (H := H) hT qs
    hk5 hm hn hnk hmn hJ hK hθ0 hθ1 e hloc
  obtain ⟨ht1, ht12⟩ := transmission_times (m := m) (n := n) (k := k) hθ1
  refine ⟨U, V, W, hU, hV, hW, hxU, hxV, hxW, fun z hz z' hz' => ?_, fun z'' hz'' => ?_⟩
  · obtain ⟨c, hc, -⟩ := hsubU z hz _ le_rfl ht12
    obtain ⟨c', hc', -⟩ := hsubV z' hz' _ ht1 le_rfl
    rw [mem_compatibleSet] at hc hc'
    exact TickReadout.recordArrives_of_facts _ (1 : Fin 3) ht1
      (hc _ List.mem_cons_self) (hc _ (List.mem_cons_of_mem _ List.mem_cons_self))
      (hc' _ List.mem_cons_self)
  · obtain ⟨c'', hc'', -⟩ := hsubW z'' hz'' _ ht1 le_rfl
    exact (mem_compatibleSet _ _ _).1 hc'' _ List.mem_cons_self

end Transmission

end CSD.RecordLayer

end
