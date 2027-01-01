/-
Copyright (c) 2026 Zayn Blore. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zayn Blore
-/
module

public import CsdLean4.RecordLayer.InternalObserver
public import CsdLean4.RecordLayer.RecordCoordinateReconstruction
public import CsdLean4.RecordLayer.ClockCalibration
public import CsdLean4.RecordLayer.UnifiedRadarVelocity
public import CsdLean4.RecordLayer.UnifiedTorusChartInstance
public import CsdLean4.RecordLayer.ThreeGroupsFamily
public import CsdLean4.RecordLayer.SwiftGroupFamily
public import CsdLean4.RecordLayer.BoostComposition
public import CsdLean4.RecordLayer.UnifiedTorusFamilyLimit
public import CsdLean4.RecordLayer.MetricConditions
public import CsdLean4.RecordLayer.UniformStrengthScaling
public import CsdLean4.RecordLayer.FamilyFittingPoints
public import CsdLean4.RecordLayer.FamilyEventIdentity
public import CsdLean4.RecordLayer.FamilyStoppedReadings
public import CsdLean4.RecordLayer.FabricSynchronisation

/-!
# Internally reconstructed spacetime: what observers recover from their own records

**Category:** 7-SigmaLayer (the record layer). The author's programme "Completion of emergent
spacetime and resolution of locality" (2026-12-27), SP2; the survey is
`specs/operational-spacetime-architecture.md` §10. No new assumption.

An assembly. Every conjunct is the statement of a theorem already in the corpus, taken as it
stands (`type_of%`) and closed by that theorem; nothing is a hypothesis and nothing new is
proved here. The list says which task of the programme each one answers.

**The places of a group are the fabric's** (UA-25; the author, 2026-12-29: "fabric's"). They
are not recovered from signals between members; task 6 of SP2 is met by the comparison of
conjunct 3 only.

1. Tasks 2, 8: an observer's radar records give a chart for every synchronisation convention
   `ε`, all with the same information (`chartEps_eq_iff_chart`,
   `RecordLayer/InternalObserver.lean`).
2. Task 8: the convention is a freedom; out and back together do not depend on it
   (`eps_out_add_back`, `RecordLayer/InternalObserver.lean`).
3. Tasks 6, 16: the comparison with the latent coordinates, as a theorem apart
   (`latentRecord_chart`, `RecordLayer/InternalObserver.lean`).
4. Task 7: the second observer's chart is the Lorentz boost of the first, derived
   (`chart_eq_lorentzBoost`, `RecordLayer/RecordCoordinateReconstruction.lean`).
5. Tasks 12, 13: fit on two events, predict the rest (`fit_and_predict`,
   `RecordLayer/RecordCoordinateReconstruction.lean`).
6. Task 12: the fitted parameters are unique (`params_unique`,
   `RecordLayer/RecordCoordinateReconstruction.lean`).
7. Task 15: the prediction's error from the counts' errors (`abs_predictCount_sub_le`,
   `RecordLayer/RecordCoordinateReconstruction.lean`).
8. Task 5: the interval agrees once the ticks are compared (`interval_related`,
   `RecordLayer/RecordCoordinateReconstruction.lean`).
9. Task 5: two clocks at one place agree within their ticks (`colocated_agreement`,
   `RecordLayer/ClockCalibration.lean`).
10. Task 7: the relative velocity read from radar counts, on the wall run
   (`csd_operational_lorentz_velocity_read`, `RecordLayer/UnifiedRadarVelocity.lean`).
11. Task 9: four resting clocks locate an event of the three-dimensional lattice
   (`torus_resting_chart_instance`, `RecordLayer/UnifiedTorusChartInstance.lean`).
12. Tasks 11, 14: three groups of five clocks, two events, charts that agree through the boosts,
   from the flow (`torus_three_groups_family`, `RecordLayer/ThreeGroupsFamily.lean`).
13. Task 14: with the group at four fifths of the lattice's speed (`torus_swift_groups_family`,
   `RecordLayer/SwiftGroupFamily.lean`).
14. Task 14: three groups on one line are consistent within their errors
   (`three_groups_consistent`, `RecordLayer/BoostComposition.lean`).
15. Tasks 7, 15: along the family the charts tend to the events, the read velocity to `3/5`, the
   interval to one value for both groups (`torus_two_groups_family_tendsto`,
   `RecordLayer/UnifiedTorusFamilyLimit.lean`).
16. Task 17: too few events do not fix a transition (`transition_not_unique`,
   `RecordLayer/MetricConditions.lean`).
17. Task 17: one uniform scale of all strengths is not recovered (`hasTicks_time_scale`,
   `RecordLayer/UniformStrengthScaling.lean`).
18. Task 11: points that fit the family's readings exist, for each of the four charts
    (`torus_family_fitting_points`, `RecordLayer/FamilyFittingPoints.lean`).
19. Task 4: which chart point is of which event, for the family's two groups, from the flow
    (`torus_family_event_identity`, `RecordLayer/FamilyEventIdentity.lean`).
20. Task 3: each of the family's twenty readings stopped by the record of its messenger's
    arrival, the stopped counts giving the same four groups of readings within `52 Q`
    (`torus_family_stopped_readings`, `RecordLayer/FamilyStoppedReadings.lean`).
21. Task 8: the moving group's counts read the messenger's speed `1` with the Lorentz
    offsets and `5/8` without them, from the flow: the one-way reading holds the
    synchronisation (`torus_moving_group_raw_counts`,
    `RecordLayer/FabricSynchronisation.lean`).

## What is not in the theorem

* **Conjunct 20's stopped counts are stated on a short stretch of flow time** after each
  arrival (task 3): the record stops the count and is itself a recorded fact of the run, and
  the detector pointer is not bounded after the stretch. The twenty arenas of conjunct 20 have
  three pointers each and are not those of conjuncts 12 to 15, whose windows are in the flow
  time (UA-7); both give `FamilyReadingsNear`, from which the family's charts follow.
* Conjuncts 1 to 10 are on the radar arenas and the wall runs; 11 to 15 and 18 to 20 on the
  torus family. They are not one arena.
* The dimension `3 + 1` is the lattice's; it is not reconstructed (task 10).

References: `specs/future-work.md` (records to spacetime); `specs/BACKLOG.md` #448, #447;
`specs/operational-spacetime-architecture.md` (§10);
`specs/unified-record-spacetime-plan.md` (UA-25, UD-508, UD-509, UD-510, UD-522);
`RecordLayer/OperationalSpacetimeFromSigma.lean` (`operationalSpacetime_from_sigma`).
-/

@[expose] public section

noncomputable section

namespace CSD.RecordLayer

/-- ★★★ Internally reconstructed spacetime: what observers recover from their own records. Each
conjunct is the statement of the theorem named in the header,
taken as it stands. -/
theorem internal_spacetime_reconstruction :
    (type_of% @RadarRecord.chartEps_eq_iff_chart)
    ∧ (type_of% @RadarRecord.eps_out_add_back)
    ∧ (type_of% @latentRecord_chart)
    ∧ (type_of% @chart_eq_lorentzBoost)
    ∧ (type_of% @LogsRelated.fit_and_predict)
    ∧ (type_of% @LogsRelated.params_unique)
    ∧ (type_of% @abs_predictCount_sub_le)
    ∧ (type_of% @interval_related)
    ∧ (type_of% @colocated_agreement)
    ∧ (type_of% @csd_operational_lorentz_velocity_read)
    ∧ (type_of% @torus_resting_chart_instance)
    ∧ (type_of% @torus_three_groups_family)
    ∧ (type_of% @torus_swift_groups_family)
    ∧ (type_of% @three_groups_consistent)
    ∧ (type_of% @torus_two_groups_family_tendsto)
    ∧ (type_of% @SpacetimeAtlas.transition_not_unique)
    ∧ (type_of% @hasTicks_time_scale)
    ∧ (type_of% @torus_family_fitting_points)
    ∧ (type_of% @torus_family_event_identity)
    ∧ (type_of% @torus_family_stopped_readings)
    ∧ (type_of% @torus_moving_group_raw_counts) :=
  ⟨@RadarRecord.chartEps_eq_iff_chart,
    @RadarRecord.eps_out_add_back,
    @latentRecord_chart,
    @chart_eq_lorentzBoost,
    @LogsRelated.fit_and_predict,
    @LogsRelated.params_unique,
    @abs_predictCount_sub_le,
    @interval_related,
    @colocated_agreement,
    @csd_operational_lorentz_velocity_read,
    @torus_resting_chart_instance,
    @torus_three_groups_family,
    @torus_swift_groups_family,
    @three_groups_consistent,
    @torus_two_groups_family_tendsto,
    @SpacetimeAtlas.transition_not_unique,
    @hasTicks_time_scale,
    @torus_family_fitting_points,
    @torus_family_event_identity,
    @torus_family_stopped_readings,
    @torus_moving_group_raw_counts⟩

end CSD.RecordLayer

end
