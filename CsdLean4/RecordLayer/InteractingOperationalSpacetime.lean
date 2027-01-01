/-
Copyright (c) 2026 Zayn Blore. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zayn Blore
-/
module

public import CsdLean4.RecordLayer.MetricAndSpeedOneArena
public import CsdLean4.RecordLayer.FormTestsSixTriangles
public import CsdLean4.RecordLayer.FormInMovingChart
public import CsdLean4.RecordLayer.TorusOneArenaOpenStarts
public import CsdLean4.RecordLayer.TriangleOpenPreparation
public import CsdLean4.RecordLayer.TorusRecordStopsClock
public import CsdLean4.RecordLayer.TorusRecordControlledTimer
public import CsdLean4.RecordLayer.PerturbedClockErrorGrows
public import CsdLean4.RecordLayer.TorusOneArenaLimit
public import CsdLean4.RecordLayer.WeightedTransfer
public import CsdLean4.RecordLayer.SameRecordsMetricAndSpeed
public import CsdLean4.RecordLayer.SharedClockOpenStarts
public import CsdLean4.RecordLayer.SharedClockStoppedReading

/-!
# One interacting arena: the metric, the limiting speed and the records under one energy

**Category:** 7-SigmaLayer (the record layer). The author's programme "Completion of emergent
spacetime and resolution of locality" (2026-12-27), SP3; the survey is
`specs/operational-spacetime-architecture.md` §10. No new assumption.

An assembly. Every conjunct is the statement of a theorem already in the corpus, taken as it
stands (`type_of%`) and closed by that theorem; nothing is a hypothesis and nothing new is
proved here. The list says which task of the programme each one answers.

1. Tasks 4 to 6: thirteen clocks, the messenger, nine more clocks, forty-six pointers, one
   energy; the form of the six triangles and the rate of the messengers, as facts of the same
   runs (`torus_metric_and_speed_one_arena`, `RecordLayer/MetricAndSpeedOneArena.lean`).
2. Tasks 7, 8: the record at the detector and both groups' clocks in one flow, from starts of
   non-zero volume (`torus_record_and_two_groups_open_starts`,
   `RecordLayer/TorusOneArenaOpenStarts.lean`).
3. Task 8: the starts of the triangle's run have non-zero measure (`hexaMuL_placedStartSet_pos`,
   `RecordLayer/TriangleOpenPreparation.lean`).
4. Task 7: a record that switches a clock's reading off, one energy (`torus_record_stops_clock`,
   `RecordLayer/TorusRecordStopsClock.lean`).
5. Task 7: a record that controls a later interaction, with its control
   (`torus_meeting_record_stops_timer`, `RecordLayer/TorusRecordControlledTimer.lean`).
6. Tasks 9, 10: at a fixed pointer offset the reading's error grows in proportion to the run, so
   the tolerances must shrink (`tickClock_six_pointers_error_grows`,
   `RecordLayer/PerturbedClockErrorGrows.lean`).
7. Task 9: the one arena's readings of the rate tend to `2J` (`torus_one_arena_rates_tendsto`,
   `RecordLayer/TorusOneArenaLimit.lean`).
8. Task 12: for this carrier the commutator with a far observable is bounded at the records' own
   speed (SP0.6 for the same energy) (`norm_commutator_torus_axis_le`,
   `RecordLayer/WeightedTransfer.lean`).
9. Task 5: one set of twenty tick counts gives both groups' reading of the limiting speed, the
   four charts, and the interval on which the two groups agree
   (`torus_family_same_records_interval_and_speed`,
   `RecordLayer/SameRecordsMetricAndSpeed.lean`).

10. Task 5: one arena of forty-seven pointers in which one clock, the first triangle's
    outgoing clock, is read by two of the triangle's pointers and by the messenger's; from
    prepared starts (`torus_shared_clock_one_arena`, `RecordLayer/SharedClockArena.lean`).
11. Tasks 5, 8: the record at the detector and both groups' readings of the rate in that
    arena, from starts of non-zero volume (`torus_shared_clock_speed_open_starts`,
    `RecordLayer/SharedClockOpenStarts.lean`).
12. Tasks 5, 8: the form of the six triangles and the shared clock's reading at the
    messenger's passage in that arena, from starts of non-zero volume
    (`torus_shared_clock_open_starts`, `RecordLayer/SharedClockOpenStarts.lean`).
13. Task 7: that arena with a detector pointer and a reading pointer stopped by the
    detector's record, one energy with a term between the two pointers; from the prepared
    start (`torus_shared_clock_stopped_reading`,
    `RecordLayer/SharedClockStoppedReading.lean`).
14. Tasks 5, 9: in the one flow of thirteen clocks and thirty-six pointers the eighteen
    readings pass the eight tests that the form of six triangles leaves over: a fit of
    ten numbers to eighteen readings that could fail (`torus_family_six_triangles_tests`,
    `RecordLayer/FormTestsSixTriangles.lean`; the failing readings are
    `formTest_detects`).
15. Tasks 5, 9: the same form in the coordinates of the group moving at `3/5` is within
    `47/(4 k)` of the Minkowski entries, of signature `(1, 3)` for `k ≥ 36`
    (`torus_family_form_in_moving_chart`, `RecordLayer/FormInMovingChart.lean`).

## What is not in the theorem

* **One clock is shared, not all** (task 5, conjuncts 10 to 12): the second reading that
  gives the rate is of a clock of the limiting-speed half. The thirteen clocks of the
  triangles are placed `10592 Q k` sites along the first axis, a supplied displacement that
  puts the outgoing clock on the messenger's path. Conjunct 1, kept, is the arena in which no
  clock is shared.
* **The starts of conjuncts 11 and 12 shrink with `k`** (`1/(10⁹ k)` in the ray,
  `1/(10¹⁵ k²)` in the pointers): non-zero volume at each `k`, not robustness uniform in
  `k` (task 8).
* **Conjunct 13 is from the prepared start on the fibre**, a null set, and joins one
  record-stopped reading. The meeting of two clocks with its control (conjunct 5) stays on
  its own arena (task 7).
* Task 11 (another apparatus architecture) is not addressed. Task 13 (the non-flat
  configuration) is `nonzero_holonomy_from_records`
  (`RecordLayer/NonzeroHolonomyFromRecords.lean`), on its own arenas.

References: `specs/future-work.md` (records to spacetime); `specs/BACKLOG.md` #448, #447;
`specs/operational-spacetime-architecture.md` (§10);
`specs/unified-record-spacetime-plan.md` (UA-25, UD-508, UD-509, UD-510, UD-531 to UD-535);
`RecordLayer/OperationalSpacetimeFromSigma.lean` (`operationalSpacetime_from_sigma`).
-/

@[expose] public section

noncomputable section

namespace CSD.RecordLayer

/-- ★★★ One interacting arena: the metric, the limiting speed and the records under one energy.
Each conjunct is the statement of the theorem named in the header,
taken as it stands. -/
theorem interacting_operationalSpacetime_from_sigma :
    (type_of% @torus_metric_and_speed_one_arena)
    ∧ (type_of% @torus_record_and_two_groups_open_starts)
    ∧ (type_of% @hexaMuL_placedStartSet_pos)
    ∧ (type_of% @torus_record_stops_clock)
    ∧ (type_of% @torus_meeting_record_stops_timer)
    ∧ (type_of% @tickClock_six_pointers_error_grows)
    ∧ (type_of% @torus_one_arena_rates_tendsto)
    ∧ (type_of% @norm_commutator_torus_axis_le)
    ∧ (type_of% @torus_family_same_records_interval_and_speed)
    ∧ (type_of% @torus_shared_clock_one_arena)
    ∧ (type_of% @torus_shared_clock_speed_open_starts)
    ∧ (type_of% @torus_shared_clock_open_starts)
    ∧ (type_of% @torus_shared_clock_stopped_reading)
    ∧ (type_of% @torus_family_six_triangles_tests)
    ∧ (type_of% @torus_family_form_in_moving_chart) :=
  ⟨@torus_metric_and_speed_one_arena,
    @torus_record_and_two_groups_open_starts,
    @hexaMuL_placedStartSet_pos,
    @torus_record_stops_clock,
    @torus_meeting_record_stops_timer,
    @tickClock_six_pointers_error_grows,
    @torus_one_arena_rates_tendsto,
    @norm_commutator_torus_axis_le,
    @torus_family_same_records_interval_and_speed,
    @torus_shared_clock_one_arena,
    @torus_shared_clock_speed_open_starts,
    @torus_shared_clock_open_starts,
    @torus_shared_clock_stopped_reading,
    @torus_family_six_triangles_tests,
    @torus_family_form_in_moving_chart⟩

end CSD.RecordLayer

end
