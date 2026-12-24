/-
Copyright (c) 2026 Zayn Blore. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zayn Blore
-/
module

public import CsdLean4.RecordLayer.TriangleOpenPreparation
public import CsdLean4.RecordLayer.SixTrianglesOneFlow
public import CsdLean4.RecordLayer.MeetingOperationalEvent
public import CsdLean4.RecordLayer.UnifiedTorusFamilyLimit
public import CsdLean4.RecordLayer.TwoGroupsLimitingSpeed
public import CsdLean4.RecordLayer.TorusRecordControlledTimer
public import CsdLean4.RecordLayer.TorusRemoteRecordSpeed
public import CsdLean4.RecordLayer.TorusConeRecord
public import CsdLean4.RecordLayer.TorusOneArenaRecord
public import CsdLean4.RecordLayer.TorusOneArenaOpenStarts
public import CsdLean4.RecordLayer.TorusOneArenaLimit
public import CsdLean4.RecordLayer.TorusRecordStopsClock
public import CsdLean4.RecordLayer.PerturbedClockErrorGrows
public import CsdLean4.RecordLayer.MetricAndSpeedOneArena

/-!
# Operational spacetime from Σ: what the torus family's flows establish

**Category:** 7-SigmaLayer (the record layer; the integration of records→spacetime).
BACKLOG #447, step S8 of `specs/operational-spacetime-architecture.md`. No new assumption.

One theorem, `operationalSpacetime_from_sigma`, for the common family of the architecture
note (§2): the three-dimensional torus `(ZMod L)³`, `L = 65536 Q k`, with the lattice Dirac
carrier of hop `2` and the two-level clocks `deviceHamD`, index `k ≥ 1`, `Q ≥ 10⁴⁰ k⁸`. It is a
conjunction. Each conjunct is the statement of a theorem proved elsewhere on that family and is
closed by that theorem; nothing is a structure field and no conjunct is a hypothesis.

## The conjuncts, against the nodes of the architecture note

For every member `(Q, k)` of the family:

1. **N1, N6, N8 (formation, clocks, separation), with F7.** From the three placed clocks' ray
   turned by any unitary within `1/(5 · 10⁶ k)` of the identity and every six pointer angles
   within `1/(2 · 10¹¹ k²)` of `(1/12, 0)`, in the one flow of the three clocks with their six
   gated pointers acting back on them: the six pointers have tick counts at the reading times;
   the three readings are within `12 Q`, `13 Q`, `16 Q` of the proper times of the three sides
   of the triangle of events; the resting clock's reading exceeds the sum of the other two by
   at least `1024 Q k − 41 Q` (`torus_family_triangle_robust`).
2. **N1 (measure).** Those starts are a set of non-zero measure of the arena, for
   `μ_FS ⊗ vol⁶` (`hexaMuL_placedStartSet_pos`).
3. **N5 (events).** The meeting of the out clock and the returning clock is an operational
   event of the arena with its meeting pointer: a count of at least `1` is formed from every
   meeting start near the prepared one and is not realised from the starts whose clocks pass
   three sites aside (`torus_out_back_meeting_operationalEvent`).
4. **N9 (metric).** In one flow of thirteen clocks and thirty-six pointers, from starts near
   the prepared one: the symmetric form on `3 + 1` dimensions fixed by the readings of six
   triangles is within `47/(100 k)` of the Minkowski form in every entry, the six resting
   readings agree within `42 Q`, and for `k ≥ 2` the form has signature `(1, 3)`
   (`torus_family_six_triangles_one_flow`).
5. **N7 (coordinates).** The twenty tick counts of the two groups of five clocks at the two
   events exist, and their readings are within `52 Q` of the configuration's distances
   (`torus_family_counts_readings`).

6. **N4, N10 (the messengers' speed, read by both groups).** There are tick counts of the
   twenty flows such that each group's two clocks on the axis of the relative motion give the
   messengers' speed between them as `1`: within `1/(38 k)` for the resting group and
   `1/(23 k)` for the moving group, at both events (`torus_two_groups_read_limiting_speed`).
7. **N2, N3 (a record that controls a later interaction, with its control).** The out clock
   and the returning clock with a meeting pointer and a timer driven through a window of the
   meeting pointer's angle, one energy. From open sets of starts around the two preparations
   "the clocks meet" and "the returning clock three units aside": a record arrives at the
   meeting pointer in the first run only, and at one common flow time the timer has counted
   less in the first run than in the second (`torus_meeting_record_stops_timer`).
8. **N4, N10 (one pair of events at the messengers' speed, read by both groups).** With a
   resting clock and a moving clock added where the messenger along the axis is at the flow
   time `5760 Q k`: both groups read the speed between that point and the point of their
   fifth clocks, within `1/(23 k)` and `1/(11 k)` of `1`, and the boost carries one group's
   times and places of the two events to the other's (`torus_two_groups_read_same_pair`).
9. **N3, N4 (a remote record at the cone's rate).** A one-level detector at `4 τ Q k` sites
   from the origin, a pointer on "the messenger is near the detector", and two preparations,
   the messenger aimed at the detector and a messenger sent along another axis. The first
   flow time `t_d` at which the two runs' pointer displacements differ by `1/4` is within
   `[T − T/(5900 k), T + T/(46000 k)]`, `T = τ Q k`, and `|4 τ Q k / t_d − 2 · 2| ≤ 1/(1000 k)`:
   distance over the record's time is the rate `2J` of conjuncts 15 and 16
   (`torus_family_record_at_cone_rate`).
10. **N4, N10 (one pair of events off the axis of the motion, read by both groups at the
   cone's rate).** For the messenger sent across the motion and two clocks of each group on
   its path: the resting group's distance over its elapsed clock time is within `4/(23 k)` of
   `2 · 2`, the moving group's within `4/(29 k)`, and the boost carries one group's times and
   places of the two events to the other's (`torus_two_groups_read_transverse_pair`).
11. **N3, N4 (the record of a confined messenger: not before the cone, and then it is
   there).** A one-level detector `24576 Q k` sites from the origin, a detector pointer and a
   timer, one energy; `t₀ = (6144 Q k − Q)(1 − 1/(1000 k))`,
   `t₁ = 6144 Q k + (384/2875) Q + (192/14375) Q`. For every vector inside the source box,
   whatever it is, "the detector pointer has counted `0` at `t₀`" is a recorded fact of its
   run. The distance over `t₀`, and over `t₁`, is within `1/(200 k)` of `2 · 2`. And from open
   sets of starts around the family's messenger cut down to the box and around the messenger
   sent along the second axis, a record arrives at the detector pointer in the first run
   only, in `[t₀, t₁]`, and the timer has counted less in the first run
   (`torus_confined_messenger_record`).
12. **N1, N3, N4, N10 (the record and both groups' clocks in one flow, from starts of
   non-zero volume).** One arena: the messenger, five resting clocks, four moving clocks, ten
   pointers, one energy. With `t₀`, `t₁` of conjunct 11, and `U₀`, `U₁` the starts with the
   carrier's ray turned within `1/(10⁹ k)` from the prepared ray with the family's messenger
   along the first axis, along the second, and every pointer within `1/(10¹⁵ k²)` of
   `(1/12, 0)`: `U₀` and `U₁` have non-zero symplectic volume; for every vector inside the
   source box, from every such start around its prepared ray, "the detector pointer has
   counted `0` at `t₀`" is a recorded fact; for every `z ∈ U₀` and `z' ∈ U₁` a record arrives
   at the detector pointer in the run from `z` and not in the run from `z'`, in `[t₀, t₁]`; in
   the run from `z` the two groups' clocks on the messenger's path have tick counts that are
   recorded facts of that run, giving distance over elapsed clock time within `4/(23 k)` (the
   resting pair), `4/(235 k)` (the resting clock at the detector) and `4/(11 k)` (the moving
   pair) of `2 · 2`; in the run from `z'` the clocks across the motion give it within
   `4/(23 k)` and `4/(29 k)` (`torus_record_and_two_groups_open_starts`).
13. **N2, N3 (a record that switches a clock's reading off).** The messenger with a
   two-level clock of rate `50/Q`, the detector pointer of conjunct 11 and a third pointer
   that reads the clock's quadrature through a window of the detector pointer's angle; one
   energy. There are open sets of starts around the preparations with the family's messenger
   along the first axis and along the second such that: from the first, "the detector pointer
   counted `0` at `t₀`", "it counted `1` at `t₁`" and "the third pointer counted `n` at `t`"
   are recorded facts of the one run for every `t` in `[6144 Q k + (384/2875) Q, t₁]`, and
   `24576 Q k` over `n` ticks of the clock is within `4/(235 k)` of `2 · 2`; from the second,
   the detector pointer has counted `0` at `t₁` and the third pointer's count follows the
   flow time within one tick up to `t₁` (`torus_record_stops_clock`).
14. **N3, N4, N8, N9, N10 (the metric and the limiting speed in one flow).** One arena: the
   thirteen clocks of the six triangles, the messenger, five resting and four moving clocks,
   forty-six pointers, one energy. From the prepared start with the family's messenger along
   the first axis: the thirty-six pointers of the six triangles have tick counts that are
   recorded facts, the form of their readings is within `47/(100 k)` of the Minkowski form in
   every entry and of signature `(1, 3)` for `k ≥ 2`; a record arrives at the detector pointer
   in that run and not in the run with the messenger along the second axis, in `[t₀, t₁]`; and
   the clocks on the messengers' paths have tick counts, recorded facts of the same two runs,
   giving the rate within `4/(11 k)` of `2 · 2` along the motion and `4/(23 k)` across it
   (`torus_metric_and_speed_one_arena`).
15. **N4 (the cone along an axis).** For the family's carrier (hop `2`, any rest energy), the
   amplitude to move a coordinate from ring distance `d₀` to `d₁` in the flow time `t` is at
   most `exp(−λ (d₁ − d₀) + 4 sinh(λ) t)` for every `λ ≥ 0`: the rate `2J = 4` sites per unit
   time along each axis (`torus_family_axis_cone`).
16. **N4 (the cone in every direction).** The same for every direction `n` with `n_i ≥ 0`,
   `Σ_i n_i² ≤ 1`: the amplitude is at most
   `exp(−λ (Σ_i n_i dist(q_i) − Σ_i n_i dist(p_i)) + 4 sinh(λ) t)`. The cone is round, of
   radius `2J t` (`torus_family_round_cone`).

17. **N1, F7 (why the sets of starts shrink).** A tick clock of any rate `R` with six
   pointers on its quadrature, in one flow, all six started at `(1/12, x)`, `|x| < 1/100`: at
   every flow time `T` the first pointer has a count whose reading exceeds `T` by at least
   `((6/10) trainF x)² T − 2π/R` and at most `2 ((6/10) trainF x)² T + 2π/R`. At a fixed
   offset the error grows in proportion to the run
   (`tickClock_six_pointers_error_grows`).

Along any sequence of members with `k ≥ 3` and `k → ∞`:

18. **N10, N11 (agreement, limit).** There are tick counts of every run such that, for any
   points fitting the readings: each group's chart of each event tends to the event in the
   unit `Q k`; the boost of velocity `3/5` carries the resting group's chart points to the
   moving group's, at both events; the velocity read from the resting charts tends to `3/5`;
   and the squared interval between the two events read by each group tends to `3072²` for
   both (`torus_two_groups_family_tendsto`).

19. **N4, N10, N11 (the readings of the rate tend to `2J`; `k ≥ 1` suffices).** The detector's
    distance over
   either end of the record's window tends to `2 · 2`; and from any starts in the sets of
   conjunct 12 there are tick counts, recorded facts of the runs, whose readings of the rate
   tend to `2 · 2`: the resting pair, the resting clock at the detector and the moving pair
   along the motion, the resting pair and the moving pair across it
   (`torus_one_arena_rates_tendsto`).

## What is not in the theorem, and why

* **N2, N3 beyond conjuncts 7 and 13.** In 7 and 11 the record stops a timer; in 13 it
  switches off the reading of a clock, and the count that stays reads the record's time. A
  record that starts a measurement, or releases a carrier (UA-22 (a) to (c)), is proved on
  the rings of #437 and the towers of #445, not here. In 7 the two preparations differ in
  where the returning clock is placed.
* **N4 (a limiting speed from the dynamics): what the conjuncts do not say.** Conjuncts 15
  and 16 are the cone, one rate `2J` in every direction, as a bound on amplitudes between
  sites. Conjunct 11 puts the two halves in one statement: no preparation confined to the
  source box is recorded before `t₀`, by the cone; the cut messenger is recorded by `t₁`, by the
  family's packet estimate; both times are at the rate `2J` within `1/(200 k)`. Its first part
  is a fact of one prepared start for each vector, on the fibre; its last part is on open sets.
  It is for one distance, `24576 Q k`, along the first axis. Conjunct 9 is the earlier form,
  with the packet's lower bound and an earliest distinguishing time. Conjuncts 6, 8 and 10 are
  one-way speeds between two placed and synchronised clocks of each group, the places the
  fabric's; in 8 and 10 both groups read the same two events, each reception in its own flow.
  Conjunct 12 has the record and those receptions as facts of one run of one arena, from
  starts of non-zero volume; there the record's lower end for the family's messenger is
  the packet's estimate, and the clocks read two points of the path before the detector.
  The messenger in the direction `(2, 2, 1)/3` has one clock of each group.
* **A region of starts that does not shrink is not possible at an error fixed in ticks.**
  Conjunct 17 is the reason, for a clock alone: at a fixed pointer offset the reading's error
  grows in proportion to the run, so the offsets must fall at least as `1/√T`, and for that
  clock they need not fall faster. The sets of conjuncts 1, 4 and 12 fall as `k⁻²` for the
  pointers, which suffices; that this rate is needed is not shown, and the orbit of a moving
  clock with the pointers' terms is not solved.
* **One arena.** Conjunct 12 is one arena for the record of 11 (without its timer) and the
  clocks of 8 and 10, with one resting clock at the detector. Conjunct 14 joins the six
  triangles of 4 to it, from prepared starts on the fibre; no clock is read by both halves.
  The arenas of 7, 11 and 13 have a term between pointers, which the joined energy has not.
      Conjuncts 1, 3, 4, 5, 7, 11 and 13
  stay on their own arenas over the same lattice and carriers: three clocks with six pointers;
  two clocks with a meeting pointer; thirteen clocks with thirty-six pointers; twenty flows of
  a messenger and a device; two clocks with a meeting pointer and a timer; a messenger with a
  detector pointer and a timer; a messenger with a clock, a detector pointer and a reading
  pointer. They are not joined to conjunct 12's flow.
* **Conjuncts 5, 6, 8, 9, 10, 14 and 18 are on the fibre where the pointer profiles vanish**, a
  null set. Conjuncts 1, 3, 4, 7, 12, 13 and the last part of 11 are not; the sets of starts of 1,
  4 and 12 shrink with `k`.
* **Points that fit are supposed in conjunct 18**: it holds for every sequence of fitting
  points; that one exists for each member is not shown.

## The register of what is supplied (node N12)

Assumed and used: UA-1 (the arena), UA-4 (preparations, arcs, windows), UA-7 (reading windows
located in the flow time), UA-8 (the carrier's dispersion; Posit 11 stands behind it and is
not discharged), UA-12 (the two-level clock), UA-18 (the gates, with (c′) for the meeting
pointer), UA-20 (the window of a pointer's angle, conjuncts 7, 11, 13), UA-22 (d) (the stamp on a
clock's quadrature, conjunct 13). Not used: UA-2, UA-3, UA-5, UA-6, UA-10, UA-22 (a) to (c),
UA-24; no weight or statistic
enters. Supplied and not read from records: the rest tick `2π/(16/Q)`; the velocity `3/5` in
the boost comparison; the clocks' places and offsets (the fabric's, by the author's decision
of 2026-12-09); the reading windows; the events `p`, `q`, `s` of conjunct 1, which enter only
as what the readings are compared with.

## Exact scope

* **An integration, not a new estimate.** Every conjunct is the cited theorem's statement
  with its hypotheses bound by `∀`; the proof applies the theorem.
* **Not the theorem of the architecture note's §6.** Of its eight conjuncts this closes the
  first, the second for a timer, the fourth, fifth, sixth and, in the limit and for two events,
  the seventh and eighth; of the third (the limiting speed) it has the upper half in every
  direction, a record that no confined preparation makes before the cone's time and that the
  cut messenger makes just after it, and the rate read by both groups for one pair of events
  along the motion and one across it.

References: `specs/operational-spacetime-architecture.md` (§1 to §7; N1 to N12, F1 to F7, S1 to
S8); `specs/BACKLOG.md` #447, #298, #444, #445, #446; `specs/unified-record-spacetime-plan.md`
(UA-1, UA-4, UA-7, UA-8, UA-12, UA-18, UO-19, UO-32, UD-343 to UD-347, UD-371);
`RecordLayer/TriangleOpenPreparation.lean` (`torus_family_triangle_robust`,
`hexaMuL_placedStartSet_pos`); `RecordLayer/MeetingOperationalEvent.lean`
(`torus_out_back_meeting_operationalEvent`); `RecordLayer/SixTrianglesOneFlow.lean`
(`torus_family_six_triangles_one_flow`); `RecordLayer/UnifiedTorusFamilyLimit.lean`
(`torus_family_counts_readings`, `torus_two_groups_family_tendsto`);
`RecordLayer/TwoGroupsLimitingSpeed.lean` (`torus_two_groups_read_limiting_speed`,
`torus_two_groups_read_same_pair`, `torus_two_groups_read_transverse_pair`,
`torus_family_axis_cone`, `torus_family_round_cone`); `RecordLayer/TorusRoundCone.lean`;
`RecordLayer/TorusRemoteRecordSpeed.lean` (`torus_family_record_at_cone_rate`);
`RecordLayer/TorusConeRecord.lean` (`torus_confined_messenger_record`);
`RecordLayer/TorusOneArenaRecord.lean` (`torus_record_and_two_groups_one_flow`);
`RecordLayer/TorusOneArenaOpenStarts.lean` (`torus_record_and_two_groups_open_starts`);
`RecordLayer/TorusOneArenaLimit.lean` (`torus_one_arena_rates_tendsto`);
`RecordLayer/TorusRecordStopsClock.lean` (`torus_record_stops_clock`);
`RecordLayer/PerturbedClockErrorGrows.lean` (`tickClock_six_pointers_error_grows`);
`RecordLayer/MetricAndSpeedOneArena.lean` (`torus_metric_and_speed_one_arena`);
`RecordLayer/JoinedArenas.lean`;
`RecordLayer/TorusReceptionHistory.lean`;
`RecordLayer/StarCarrier.lean`;
`RecordLayer/TorusRecordControlledTimer.lean` (`torus_meeting_record_stops_timer`);
`specs/future-work.md`.
-/

@[expose] public section

noncomputable section

open CSD.SigmaLayer
open CSD.CV CSD.LF4 Projectivization Matrix.UnitaryGroup MeasureTheory NormedSpace Set Filter
open scoped Manifold ContDiff Matrix Matrix.Norms.L2Operator LinearAlgebra.Projectivization
open scoped Topology Kronecker RealInnerProductSpace

namespace CSD.RecordLayer

set_option maxHeartbeats 1600000 in
set_option synthInstance.maxSize 4096 in
/-- ★★★ **Operational spacetime from Σ, on the torus family.** For every member `(Q, k)` of the
family (`k ≥ 1`, `Q ≥ 10⁴⁰ k⁸`, `L = 65536 Q k`): the triangle of three clocks from an open set
of starts with the pointers acting back; those starts have non-zero measure; the meeting of
two clocks is an operational event with its control; the form of six triangles in one flow is
within `47/(100 k)` of the Minkowski form, of signature `(1, 3)` for `k ≥ 2`; the two groups'
twenty counts give readings within `52 Q`; each group reads the messengers' speed between
two of its clocks within `1/(23 k)` of `1`; in every direction the carrier's amplitudes obey
the cone of rate `2J`. Along any sequence with `k ≥ 3`, `k → ∞`: the two
groups' charts tend to the events, the boost of velocity `3/5` carries one group's charts to
the other's, and both read the squared interval `3072²`.

The record of the meeting of two clocks stops a timer, against the run in which they pass.
A record at a distance is made at the cone's rate `2J` within `1/(1000 k)`, and both groups read
that rate for one pair of events across the motion. No preparation confined to the source box
is recorded at the detector before the cone's time, and the cut messenger is recorded just
after it. In one flow of the messenger with nine clocks and ten pointers, from starts of non-zero
volume, the record and both groups' readings of the rate are facts of the same runs.

Each conjunct is the statement of the theorem named in the module's header. Of the limiting
speed (UO-32) it has only the parts named above. -/

theorem operationalSpacetime_from_sigma :
    (∀ {L : ℕ} [NeZero L] {Q k : ℕ} (hk : 1 ≤ k) (hQ : 10 ^ 40 * k ^ 8 ≤ Q)
        (hL : L = 65536 * Q * k),
      (∀ {m : ℕ} (e : ThreeIdx L ≃ Fin (m + 1)) {tAp tCp tAq tBq tBs tCs : ℝ} (_hAp : |tAp - 1000 *
          (Q : ℝ) * k| ≤ 1000 * Q * k / (4600 * k)) (_hCp : |tCp - 1000 * (Q : ℝ) * k| ≤ 1000 * Q *
          k / (4600 * k)) (_hAq : |tAq - 3560 * (Q : ℝ) * k| ≤ 3560 * Q * k / (35000 * k)) (_hBq :
          |tBq - 3560 * (Q : ℝ) * k| ≤ 3560 * Q * k / (35000 * k)) (_hBs : |tBs - 6120 * (Q : ℝ) *
          k| ≤ 6120 * Q * k / (32500 * k)) (_hCs : |tCs - 6120 * (Q : ℝ) * k| ≤ 6120 * Q * k /
          (32500 * k)) {n : EuclideanSpace ℝ (Fin 3)} (_hn : ‖n‖ = 1) {p q s : ℝ × EuclideanSpace ℝ
          (Fin 3)} (_hpq : q - p = (2560 * (Q : ℝ) * k, (2560 * (Q : ℝ) * k) • ((3 / 5 : ℝ) • n)))
          (_hqs : s - q = (2560 * (Q : ℝ) * k, (2560 * (Q : ℝ) * k) • (-((3 / 5 : ℝ) • n)))) {θ ψ χ
          ξ ζ η : KTorus} (_hθ : NearStart (1 / (2 * 10 ^ 11 * (k : ℝ) ^ 2)) θ) (_hψ : NearStart (1
          / (2 * 10 ^ 11 * (k : ℝ) ^ 2)) ψ) (_hχ : NearStart (1 / (2 * 10 ^ 11 * (k : ℝ) ^ 2)) χ)
          (_hξ : NearStart (1 / (2 * 10 ^ 11 * (k : ℝ) ^ 2)) ξ) (_hζ : NearStart (1 / (2 * 10 ^ 11
          * (k : ℝ) ^ 2)) ζ) (_hη : NearStart (1 / (2 * 10 ^ 11 * (k : ℝ) ^ 2)) η) (V :
          Matrix.unitaryGroup (ThreeIdx L) ℂ) (_hV : ‖V.val - 1‖ ≤ 1 / (5 * 10 ^ 6 * (k : ℝ))),
    ∃ NAp NCp NAq NBq NBs NCs : ℕ,
      IsTickCount {x : HexaSigma m | x.1.1.1.1.1.2 ∈ readyArc 2}
          {x : HexaSigma m | x.1.1.1.1.1.2 ∈ displayArc}
              (placedClocksRunFrom L Q k e (arenaKick V (placedTriple hk hQ hL)) θ ψ χ ξ ζ η)
                tAp NAp
      ∧ IsTickCount {x : HexaSigma m | x.1.1.1.1.2 ∈ readyArc 2}
          {x : HexaSigma m | x.1.1.1.1.2 ∈ displayArc}
              (placedClocksRunFrom L Q k e (arenaKick V (placedTriple hk hQ hL)) θ ψ χ ξ ζ η)
                tCp NCp
      ∧ IsTickCount {x : HexaSigma m | x.1.1.1.2 ∈ readyArc 2}
          {x : HexaSigma m | x.1.1.1.2 ∈ displayArc}
              (placedClocksRunFrom L Q k e (arenaKick V (placedTriple hk hQ hL)) θ ψ χ ξ ζ η)
                tAq NAq
      ∧ IsTickCount {x : HexaSigma m | x.1.1.2 ∈ readyArc 2}
          {x : HexaSigma m | x.1.1.2 ∈ displayArc}
              (placedClocksRunFrom L Q k e (arenaKick V (placedTriple hk hQ hL)) θ ψ χ ξ ζ η)
                tBq NBq
      ∧ IsTickCount {x : HexaSigma m | x.1.2 ∈ readyArc 2}
          {x : HexaSigma m | x.1.2 ∈ displayArc}
            (placedClocksRunFrom L Q k e (arenaKick V (placedTriple hk hQ hL)) θ ψ χ ξ ζ η)
            tBs NBs
      ∧ IsTickCount {x : HexaSigma m | x.2 ∈ readyArc 2}
          {x : HexaSigma m | x.2 ∈ displayArc}
            (placedClocksRunFrom L Q k e (arenaKick V (placedTriple hk hQ hL)) θ ψ χ ξ ζ η)
            tCs NCs
      ∧ (|((NAq : ℝ) * (2 * Real.pi / (16 / (Q : ℝ))) - (NAp : ℝ) * (2 * Real.pi / (16 / (Q : ℝ))))
            - properTime (q - p)| ≤ (12 : ℝ) * Q)
      ∧ (|((NBs : ℝ) * (2 * Real.pi / (16 / (Q : ℝ))) - (NBq : ℝ) * (2 * Real.pi / (16 / (Q : ℝ))))
            - properTime (s - q)| ≤ (13 : ℝ) * Q)
      ∧ (|((NCs : ℝ) * (2 * Real.pi / (16 / (Q : ℝ))) - (NCp : ℝ) * (2 * Real.pi / (16 / (Q : ℝ))))
            - properTime (s - p)| ≤ (16 : ℝ) * Q)
      ∧ (1024 * (Q : ℝ) * k - 41 * Q
          ≤ ((NCs : ℝ) * (2 * Real.pi / (16 / (Q : ℝ)))
              - (NCp : ℝ) * (2 * Real.pi / (16 / (Q : ℝ))))
            - ((NAq : ℝ) * (2 * Real.pi / (16 / (Q : ℝ)))
              - (NAp : ℝ) * (2 * Real.pi / (16 / (Q : ℝ))))
            - ((NBs : ℝ) * (2 * Real.pi / (16 / (Q : ℝ)))
              - (NBq : ℝ) * (2 * Real.pi / (16 / (Q : ℝ))))))
      ∧ (∀ {n : ℕ} (e : ThreeIdx L ≃ Fin (n + 1)) (p₀ : CPN (n + 1)) {r ρ : ℝ} (_hr : 0 < r) (_hρ :
          0 < ρ),
    0 < hexaMuL p₀ (placedStartSet hk hQ hL e r ρ))
      ∧ (∀ {N : ℕ} (e : MeetIdx L ≃ Fin (N + 1)) (V V' : Matrix.unitaryGroup (MeetIdx L) ℂ) (_hV :
          ‖V.val - 1‖ ≤ 1 / (4000 * Real.sqrt k)) (_hV' : ‖V'.val - 1‖ ≤ 1 / (4000 * Real.sqrt k))
          (θ θ' : ℕ → KTorus) (_hθ : NearStart (1 / (10 ^ 8 * (k : ℝ) * Real.sqrt k)) (θ 0)) (_hθ'
          : NearStart (1 / (10 ^ 8 * (k : ℝ) * Real.sqrt k)) (θ' 0)) {t₁ : ℝ} (_h1 : 2561 * (Q : ℝ)
          * k ≤ t₁) (_h2 : t₁ ≤ 4500 * (Q : ℝ) * k),
    ∃ m : ℕ, 1 ≤ m ∧ ∃ E : (meetReadout L Q k e).toApparatus.OperationalEvent
        (meetStart e (outBackRay hk hQ hL ![12288, 0, 0]) V θ),
      E.fact = ⟨((0 : Fin 1), 2000 * (Q : ℝ) * k), m, t₁⟩ ∧ E.before = 2000 * (Q : ℝ) * k
        ∧ E.control = meetStart e (outBackRay hk hQ hL ![12288, 3, 0]) V' θ')
      ∧ (∀ {N : ℕ} (e : ThirteenIdx L ≃ Fin (N + 1)) {tAp tCp tAq tBq tBs tCs : ℝ} (_hAp : |tAp -
          1000 * (Q : ℝ) * k| ≤ 1000 * Q * k / (4600 * k)) (_hCp : |tCp - 1000 * (Q : ℝ) * k| ≤
          1000 * Q * k / (4600 * k)) (_hAq : |tAq - 3560 * (Q : ℝ) * k| ≤ 3560 * Q * k / (35000 *
          k)) (_hBq : |tBq - 3560 * (Q : ℝ) * k| ≤ 3560 * Q * k / (35000 * k)) (_hBs : |tBs - 6120
          * (Q : ℝ) * k| ≤ 6120 * Q * k / (32500 * k)) (_hCs : |tCs - 6120 * (Q : ℝ) * k| ≤ 6120 *
          Q * k / (32500 * k)) (θ : ℕ → KTorus) (_hθ : ∀ j, NearStart (1 / (2 * 10 ^ 12 * (k : ℝ) ^
          2)) (θ j)) (V : Matrix.unitaryGroup (ThirteenIdx L) ℂ) (_hV : ‖V.val - 1‖ ≤ 1 / (5 * 10 ^
          6 * (k : ℝ))),
    ∃ N0 N1 N2 N3 N4 N5 : Fin 6 → ℕ,
      (∀ i : Fin 6,
        IsPtrCount (sixTrianglesRun hk hQ hL e V θ) ⟨6 * i + 0, by omega⟩ tAp (N0 i)
        ∧ IsPtrCount (sixTrianglesRun hk hQ hL e V θ) ⟨6 * i + 1, by omega⟩ tCp (N1 i)
        ∧ IsPtrCount (sixTrianglesRun hk hQ hL e V θ) ⟨6 * i + 2, by omega⟩ tAq (N2 i)
        ∧ IsPtrCount (sixTrianglesRun hk hQ hL e V θ) ⟨6 * i + 3, by omega⟩ tBq (N3 i)
        ∧ IsPtrCount (sixTrianglesRun hk hQ hL e V θ) ⟨6 * i + 4, by omega⟩ tBs (N4 i)
        ∧ IsPtrCount (sixTrianglesRun hk hQ hL e V θ) ⟨6 * i + 5, by omega⟩ tCs (N5 i))
      ∧ (∀ x y : Fin 4,
          |gram6
              (fun i => (N2 i : ℝ) * (2 * Real.pi / (16 / (Q : ℝ)))
                - (N0 i : ℝ) * (2 * Real.pi / (16 / (Q : ℝ))))
              (fun i => (N4 i : ℝ) * (2 * Real.pi / (16 / (Q : ℝ)))
                - (N3 i : ℝ) * (2 * Real.pi / (16 / (Q : ℝ))))
              (fun i => (N5 i : ℝ) * (2 * Real.pi / (16 / (Q : ℝ)))
                - (N1 i : ℝ) * (2 * Real.pi / (16 / (Q : ℝ))))
              (2560 * (Q : ℝ) * k) x y - mink4 x y| ≤ 47 / (100 * (k : ℝ)))
      ∧ (∀ i i' : Fin 6,
          |((N5 i : ℝ) * (2 * Real.pi / (16 / (Q : ℝ)))
              - (N1 i : ℝ) * (2 * Real.pi / (16 / (Q : ℝ))))
            - ((N5 i' : ℝ) * (2 * Real.pi / (16 / (Q : ℝ)))
              - (N1 i' : ℝ) * (2 * Real.pi / (16 / (Q : ℝ))))| ≤ (42 : ℝ) * Q)
      ∧ (2 ≤ k →
          0 < form4 (gram6
              (fun i => (N2 i : ℝ) * (2 * Real.pi / (16 / (Q : ℝ)))
                - (N0 i : ℝ) * (2 * Real.pi / (16 / (Q : ℝ))))
              (fun i => (N4 i : ℝ) * (2 * Real.pi / (16 / (Q : ℝ)))
                - (N3 i : ℝ) * (2 * Real.pi / (16 / (Q : ℝ))))
              (fun i => (N5 i : ℝ) * (2 * Real.pi / (16 / (Q : ℝ)))
                - (N1 i : ℝ) * (2 * Real.pi / (16 / (Q : ℝ))))
              (2560 * (Q : ℝ) * k)) (Pi.single 0 1) (Pi.single 0 1)
          ∧ ∀ w : Fin 4 → ℝ, w ≠ 0 →
            form4 (gram6
              (fun i => (N2 i : ℝ) * (2 * Real.pi / (16 / (Q : ℝ)))
                - (N0 i : ℝ) * (2 * Real.pi / (16 / (Q : ℝ))))
              (fun i => (N4 i : ℝ) * (2 * Real.pi / (16 / (Q : ℝ)))
                - (N3 i : ℝ) * (2 * Real.pi / (16 / (Q : ℝ))))
              (fun i => (N5 i : ℝ) * (2 * Real.pi / (16 / (Q : ℝ)))
                - (N1 i : ℝ) * (2 * Real.pi / (16 / (Q : ℝ))))
              (2560 * (Q : ℝ) * k)) w (Pi.single 0 1) = 0 →
            form4 (gram6
              (fun i => (N2 i : ℝ) * (2 * Real.pi / (16 / (Q : ℝ)))
                - (N0 i : ℝ) * (2 * Real.pi / (16 / (Q : ℝ))))
              (fun i => (N4 i : ℝ) * (2 * Real.pi / (16 / (Q : ℝ)))
                - (N3 i : ℝ) * (2 * Real.pi / (16 / (Q : ℝ))))
              (fun i => (N5 i : ℝ) * (2 * Real.pi / (16 / (Q : ℝ)))
                - (N1 i : ℝ) * (2 * Real.pi / (16 / (Q : ℝ))))
              (2560 * (Q : ℝ) * k)) w w < 0))
      ∧ (∀ {a b : ℕ} (e₁ : (Fin 3 → ZMod L) × (Fin 2 × Fin 2) ≃ Fin (a + 1)) (e₂ : ((Fin 3 → ZMod
          L) × (Fin 2 × Fin 2)) × Fin 2 ≃ Fin (b + 1)) {t₁ t₂ s₁ s₂ : Fin 4 → ℝ} {tE₁ tE₂ sF₁ sF₂ :
          ℝ} (_hw : FamilyWindows Q k t₁ t₂ s₁ s₂ tE₁ tE₂ sF₁ sF₂),
    ∃ (N₁ N₂ M₁ M₂ : Fin 4 → ℕ) (NE₁ NE₂ MF₁ MF₂ : ℕ),
      FamilyTickCounts hk hQ hL e₁ e₂ t₁ t₂ s₁ s₂ tE₁ tE₂ sF₁ sF₂ N₁ N₂ M₁ M₂ NE₁ NE₂ MF₁ MF₂
      ∧ FamilyReadingsNear Q k N₁ N₂ M₁ M₂ NE₁ NE₂ MF₁ MF₂)
      ∧ (∀ {a b : ℕ} (e₁ : (Fin 3 → ZMod L) × (Fin 2 × Fin 2) ≃ Fin (a + 1)) (e₂ : ((Fin 3 → ZMod
          L) × (Fin 2 × Fin 2)) × Fin 2 ≃ Fin (b + 1)) {t₁ t₂ s₁ s₂ : Fin 4 → ℝ} {tE₁ tE₂ sF₁ sF₂ :
          ℝ} (_hw : FamilyWindows Q k t₁ t₂ s₁ s₂ tE₁ tE₂ sF₁ sF₂),
    ∃ (N₁ N₂ M₁ M₂ : Fin 4 → ℕ) (NE₁ NE₂ MF₁ MF₂ : ℕ),
      FamilyTickCounts hk hQ hL e₁ e₂ t₁ t₂ s₁ s₂ tE₁ tE₂ sF₁ sF₂ N₁ N₂ M₁ M₂ NE₁ NE₂ MF₁ MF₂
      ∧ |4096 * (Q : ℝ) * k / (famRestReadings Q M₁ MF₁ 0 - famRestReadings Q M₁ MF₁ 4) - 1|
          ≤ 1 / (38 * (k : ℝ))
      ∧ |4096 * (Q : ℝ) * k / (famRestReadings Q M₂ MF₂ 0 - famRestReadings Q M₂ MF₂ 4) - 1|
          ≤ 1 / (38 * (k : ℝ))
      ∧ |2560 * (Q : ℝ) * k / (famMovReadings Q k N₁ NE₁ 4 - famMovReadings Q k N₁ NE₁ 0) - 1|
          ≤ 1 / (23 * (k : ℝ))
      ∧ |2560 * (Q : ℝ) * k / (famMovReadings Q k N₂ NE₂ 4 - famMovReadings Q k N₂ NE₂ 0) - 1|
          ≤ 1 / (23 * (k : ℝ)))
      ∧ (∀ {N : ℕ} (e : MeetIdx L ≃ Fin (N + 1)),
    ∃ U V : Set (TriSigma N), IsOpen U ∧ IsOpen V
      ∧ (torusTimerStart e (outBackRay hk hQ hL ![12288, 0, 0])) ∈ U
      ∧ (torusTimerStart e (outBackRay hk hQ hL ![12288, 3, 0])) ∈ V
      ∧ ∀ z ∈ U, ∀ z' ∈ V,
        (torusTimerReadout L Q k e).RecordArrives (1 : Fin 3) z z'
          (2560 * (Q : ℝ) * k - 32 / 55 * Q)
          (2560 * (Q : ℝ) * k + 32 / 305 * Q + 16 / 1525 * Q)
        ∧ ∃ c c' : ℕ,
          z ∈ (torusTimerReadout L Q k e).semantics.event
              (TickReadout.startFact (2 : Fin 3)
                (2560 * (Q : ℝ) * k + 32 / 305 * Q + 16 / 1525 * Q) c)
          ∧ z' ∈ (torusTimerReadout L Q k e).semantics.event
              (TickReadout.startFact (2 : Fin 3)
                (2560 * (Q : ℝ) * k + 32 / 305 * Q + 16 / 1525 * Q) c')
          ∧ c < c')
      ∧ (∀ {a b : ℕ} (e₁ : (Fin 3 → ZMod L) × (Fin 2 × Fin 2) ≃ Fin (a + 1)) (e₂ : ((Fin 3 → ZMod
          L) × (Fin 2 × Fin 2)) × Fin 2 ≃ Fin (b + 1)) {t₁ t₂ s₁ s₂ : Fin 4 → ℝ} {tE₁ tE₂ sF₁ sF₂ :
          ℝ} (_hw : FamilyWindows Q k t₁ t₂ s₁ s₂ tE₁ tE₂ sF₁ sF₂) {tG tH : ℝ} (_htG1 : ((5760 : ℕ)
          : ℝ) * Q * k - ((5760 : ℕ) : ℝ) * Q * k / (46000 * k) ≤ tG) (_htG2 : tG ≤ ((5760 : ℕ) :
          ℝ) * Q * k + ((5760 : ℕ) : ℝ) * Q * k / (46000 * k)) (_htH1 : ((5760 : ℕ) : ℝ) * Q * k -
          ((5760 : ℕ) : ℝ) * Q * k / (((32000 : ℕ) : ℝ) * k) ≤ tH) (_htH2 : tH ≤ ((5760 : ℕ) : ℝ) *
          Q * k
      + ((5760 : ℕ) : ℝ) * Q * k / (((32000 : ℕ) : ℝ) * k)),
    ∃ (N₁ N₂ M₁ M₂ : Fin 4 → ℕ) (NE₁ NE₂ MF₁ MF₂ MG NH : ℕ),
      FamilyTickCounts hk hQ hL e₁ e₂ t₁ t₂ s₁ s₂ tE₁ tE₂ sF₁ sF₂ N₁ N₂ M₁ M₂ NE₁ NE₂ MF₁ MF₂
      ∧ IsTickCount {x : EchoSigma (a * (1 + 1) + 1) | x.2 ∈ readyArc 2}
          {x : EchoSigma (a * (1 + 1) + 1) | x.2 ∈ displayArc}
          (fun s => coincFlow e₁ (Equiv.refl (Fin 2))
            (latticeDiracHam (L := L) (fun i : Fin 3 => pauli 0 ⊗ₖ pauli i)
              (pauli 2 ⊗ₖ (1 : Matrix (Fin 2) (Fin 2) ℂ)) 2 (famMu k))
            (tickClockH (50 / (Q : ℝ))) 0
            (gateOp (Prod.fst : (Fin 3 → ZMod L) × (Fin 2 × Fin 2) → Fin 3 → ZMod L)
              (fun _ : Fin 2 => famSite L Q k (![23040, 0, 0] : Fin 3 → ℕ))
              (fun k' k'' => ¬ torusNear L (fun _ => Real.pi / (20000 * k)) k' k'') tickClockY)
            trainF_periodic (scaledTrainF_periodic (50 / (8 * (Q : ℝ)))) contDiff_trainF
            (contDiff_scaledTrainF (50 / (8 * (Q : ℝ)))) s
            ((idxArenaEquiv (prodIdx e₁ (Equiv.refl (Fin 2)))
              (prodRay (Projectivization.mk ℂ _ (famPacket_ne_zero hk hQ hL 0))
                (Projectivization.mk ℂ tickClockVec tickClockVec_ne_zero)), arrivalFibre),
              ((((1 / 12 : ℝ) : CircleFibre)), (0 : AddCircle (1 : ℝ)))))
          tG MG
      ∧ IsTickCount {x : EchoSigma (a * (b + 1) + b) | x.2 ∈ readyArc 2}
          {x : EchoSigma (a * (b + 1) + b) | x.2 ∈ displayArc}
          (fun s => coincFlow e₁ e₂
            (latticeDiracHam (L := L) (fun i : Fin 3 => pauli 0 ⊗ₖ pauli i)
              (pauli 2 ⊗ₖ (1 : Matrix (Fin 2) (Fin 2) ℂ)) 2 (famMu k))
            (deviceHamD (L := L) (fun i : Fin 3 => pauli 0 ⊗ₖ pauli i)
              (pauli 2 ⊗ₖ (1 : Matrix (Fin 2) (Fin 2) ℂ)) 2 (famMovMu k)
              (famMovMu k + 16 / (Q : ℝ))) 0
            (gateOp (Prod.fst : (Fin 3 → ZMod L) × (Fin 2 × Fin 2) → Fin 3 → ZMod L)
              (shiftedDeviceSiteD (S := Fin 2 × Fin 2)
                (famMovSite L Q k (![9216, 0, 0] : Fin 3 → ℤ)))
              (fun k' k'' => ¬ torusNear L (fun _ => Real.pi / (20000 * k)) k' k'')
              (levelSwap ((Fin 3 → ZMod L) × (Fin 2 × Fin 2))))
            trainF_periodic (scaledTrainF_periodic (16 / (10 * (Q : ℝ)))) contDiff_trainF
            (contDiff_scaledTrainF (16 / (10 * (Q : ℝ)))) s
            ((idxArenaEquiv (prodIdx e₁ e₂)
              (prodRay (Projectivization.mk ℂ _ (famPacket_ne_zero hk hQ hL 0))
                (Projectivization.mk ℂ _ (famMovDevice_ne_zero hk hQ hL))), arrivalFibre),
              ((((1 / 12 : ℝ) : CircleFibre)), (0 : AddCircle (1 : ℝ)))))
          tH NH
      ∧ |2560 * (Q : ℝ) * k / (restReading Q MG - famRestReadings Q M₁ MF₁ 4) - 1|
          ≤ 1 / (23 * (k : ℝ))
      ∧ |1280 * (Q : ℝ) * k
            / (movReading ((Q : ℝ) * k) ((NH : ℝ) * (2 * Real.pi / (16 / (Q : ℝ)))) 9
              - famMovReadings Q k N₁ NE₁ 4) - 1|
          ≤ 1 / (11 * (k : ℝ))
      ∧ boostD fiveDir (3 / 5) (1024 * ((Q : ℝ) * k) * 20, fivePlace ((Q : ℝ) * k) 20 0 0)
          = (1024 * ((Q : ℝ) * k) * (20 / 2), fivePlace ((Q : ℝ) * k) (20 / 2) 0 0)
      ∧ boostD fiveDir (3 / 5)
            (1024 * ((Q : ℝ) * k) * (45 / 2), fivePlace ((Q : ℝ) * k) (45 / 2) 0 0)
          = (1024 * ((Q : ℝ) * k) * (45 / 2 / 2), fivePlace ((Q : ℝ) * k) (45 / 2 / 2) 0 0))
      ∧ (∀ {τ : ℕ} (j j' : Fin 4) (sv : Fin 3 → ℕ) (_hsv : ∀ l, 3 * sv l = 4 * τ * isoDir j l) (_hτ
          : τ ≤ 6144) (i₀ : Fin 3) (_hi₀ : 12288 ≤ τ * isoDir j i₀) (_hj' : isoDir j' i₀ = 0) (q :
          GenArena (Fin 1)),
    (τ : ℝ) * Q * k - (τ : ℝ) * Q * k / (5900 * k)
        ≤ detectTime (famRecordResponse hk hQ hL sv (5750 / ((τ : ℝ) * Q)) q j j') (1 / 4)
      ∧ detectTime (famRecordResponse hk hQ hL sv (5750 / ((τ : ℝ) * Q)) q j j') (1 / 4)
        ≤ (τ : ℝ) * Q * k + (τ : ℝ) * Q * k / (46000 * k)
      ∧ |4 * (τ : ℝ) * Q * k
            / detectTime (famRecordResponse hk hQ hL sv (5750 / ((τ : ℝ) * Q)) q j j') (1 / 4)
          - 2 * 2| ≤ 1 / (1000 * (k : ℝ)))
      ∧ (∀ {a b : ℕ} (e₁ : (Fin 3 → ZMod L) × (Fin 2 × Fin 2) ≃ Fin (a + 1)) (e₂ : ((Fin 3 → ZMod
          L) × (Fin 2 × Fin 2)) × Fin 2 ≃ Fin (b + 1)) {tA tB sA sB : ℝ} (_htA1 : ((5120 : ℕ) : ℝ)
          * Q * k - ((5120 : ℕ) : ℝ) * Q * k / (46000 * k) ≤ tA) (_htA2 : tA ≤ ((5120 : ℕ) : ℝ) * Q
          * k + ((5120 : ℕ) : ℝ) * Q * k / (46000 * k)) (_htB1 : ((5760 : ℕ) : ℝ) * Q * k - ((5760
          : ℕ) : ℝ) * Q * k / (46000 * k) ≤ tB) (_htB2 : tB ≤ ((5760 : ℕ) : ℝ) * Q * k + ((5760 :
          ℕ) : ℝ) * Q * k / (46000 * k)) (_hsA1 : ((5120 : ℕ) : ℝ) * Q * k - ((5120 : ℕ) : ℝ) * Q *
          k / (((64000 : ℕ) : ℝ) * k) ≤ sA) (_hsA2 : sA ≤ ((5120 : ℕ) : ℝ) * Q * k
      + ((5120 : ℕ) : ℝ) * Q * k / (((64000 : ℕ) : ℝ) * k)) (_hsB1 : ((5760 : ℕ) : ℝ) * Q * k -
          ((5760 : ℕ) : ℝ) * Q * k / (((64000 : ℕ) : ℝ) * k) ≤ sB) (_hsB2 : sB ≤ ((5760 : ℕ) : ℝ) *
          Q * k
      + ((5760 : ℕ) : ℝ) * Q * k / (((64000 : ℕ) : ℝ) * k)),
    ∃ MA MB NA NB : ℕ,
      IsTickCount {x : EchoSigma (a * (1 + 1) + 1) | x.2 ∈ readyArc 2}
          {x : EchoSigma (a * (1 + 1) + 1) | x.2 ∈ displayArc}
          (fun s => coincFlow e₁ (Equiv.refl (Fin 2))
            (latticeDiracHam (L := L) (fun i : Fin 3 => pauli 0 ⊗ₖ pauli i)
              (pauli 2 ⊗ₖ (1 : Matrix (Fin 2) (Fin 2) ℂ)) 2 (famMu k))
            (tickClockH (50 / (Q : ℝ))) 0
            (gateOp (Prod.fst : (Fin 3 → ZMod L) × (Fin 2 × Fin 2) → Fin 3 → ZMod L)
              (fun _ : Fin 2 => famSite L Q k (![0, 20480, 0] : Fin 3 → ℕ))
              (fun k' k'' => ¬ torusNear L (fun _ => Real.pi / (20000 * k)) k' k'') tickClockY)
            trainF_periodic (scaledTrainF_periodic (50 / (8 * (Q : ℝ)))) contDiff_trainF
            (contDiff_scaledTrainF (50 / (8 * (Q : ℝ)))) s
            ((idxArenaEquiv (prodIdx e₁ (Equiv.refl (Fin 2)))
              (prodRay (Projectivization.mk ℂ _ (famPacket_ne_zero hk hQ hL 1))
                (Projectivization.mk ℂ tickClockVec tickClockVec_ne_zero)), arrivalFibre),
              ((((1 / 12 : ℝ) : CircleFibre)), (0 : AddCircle (1 : ℝ)))))
          tA MA
      ∧ IsTickCount {x : EchoSigma (a * (1 + 1) + 1) | x.2 ∈ readyArc 2}
          {x : EchoSigma (a * (1 + 1) + 1) | x.2 ∈ displayArc}
          (fun s => coincFlow e₁ (Equiv.refl (Fin 2))
            (latticeDiracHam (L := L) (fun i : Fin 3 => pauli 0 ⊗ₖ pauli i)
              (pauli 2 ⊗ₖ (1 : Matrix (Fin 2) (Fin 2) ℂ)) 2 (famMu k))
            (tickClockH (50 / (Q : ℝ))) 0
            (gateOp (Prod.fst : (Fin 3 → ZMod L) × (Fin 2 × Fin 2) → Fin 3 → ZMod L)
              (fun _ : Fin 2 => famSite L Q k (![0, 23040, 0] : Fin 3 → ℕ))
              (fun k' k'' => ¬ torusNear L (fun _ => Real.pi / (20000 * k)) k' k'') tickClockY)
            trainF_periodic (scaledTrainF_periodic (50 / (8 * (Q : ℝ)))) contDiff_trainF
            (contDiff_scaledTrainF (50 / (8 * (Q : ℝ)))) s
            ((idxArenaEquiv (prodIdx e₁ (Equiv.refl (Fin 2)))
              (prodRay (Projectivization.mk ℂ _ (famPacket_ne_zero hk hQ hL 1))
                (Projectivization.mk ℂ tickClockVec tickClockVec_ne_zero)), arrivalFibre),
              ((((1 / 12 : ℝ) : CircleFibre)), (0 : AddCircle (1 : ℝ)))))
          tB MB
      ∧ IsTickCount {x : EchoSigma (a * (b + 1) + b) | x.2 ∈ readyArc 2}
          {x : EchoSigma (a * (b + 1) + b) | x.2 ∈ displayArc}
          (fun s => coincFlow e₁ e₂
            (latticeDiracHam (L := L) (fun i : Fin 3 => pauli 0 ⊗ₖ pauli i)
              (pauli 2 ⊗ₖ (1 : Matrix (Fin 2) (Fin 2) ℂ)) 2 (famMu k))
            (deviceHamD (L := L) (fun i : Fin 3 => pauli 0 ⊗ₖ pauli i)
              (pauli 2 ⊗ₖ (1 : Matrix (Fin 2) (Fin 2) ℂ)) 2 (famMovMu k)
              (famMovMu k + 16 / (Q : ℝ))) 0
            (gateOp (Prod.fst : (Fin 3 → ZMod L) × (Fin 2 × Fin 2) → Fin 3 → ZMod L)
              (shiftedDeviceSiteD (S := Fin 2 × Fin 2)
                (famMovSite L Q k (![-12288, 20480, 0] : Fin 3 → ℤ)))
              (fun k' k'' => ¬ torusNear L (fun _ => Real.pi / (20000 * k)) k' k'')
              (levelSwap ((Fin 3 → ZMod L) × (Fin 2 × Fin 2))))
            trainF_periodic (scaledTrainF_periodic (16 / (10 * (Q : ℝ)))) contDiff_trainF
            (contDiff_scaledTrainF (16 / (10 * (Q : ℝ)))) s
            ((idxArenaEquiv (prodIdx e₁ e₂)
              (prodRay (Projectivization.mk ℂ _ (famPacket_ne_zero hk hQ hL 1))
                (Projectivization.mk ℂ _ (famMovDevice_ne_zero hk hQ hL))), arrivalFibre),
              ((((1 / 12 : ℝ) : CircleFibre)), (0 : AddCircle (1 : ℝ)))))
          sA NA
      ∧ IsTickCount {x : EchoSigma (a * (b + 1) + b) | x.2 ∈ readyArc 2}
          {x : EchoSigma (a * (b + 1) + b) | x.2 ∈ displayArc}
          (fun s => coincFlow e₁ e₂
            (latticeDiracHam (L := L) (fun i : Fin 3 => pauli 0 ⊗ₖ pauli i)
              (pauli 2 ⊗ₖ (1 : Matrix (Fin 2) (Fin 2) ℂ)) 2 (famMu k))
            (deviceHamD (L := L) (fun i : Fin 3 => pauli 0 ⊗ₖ pauli i)
              (pauli 2 ⊗ₖ (1 : Matrix (Fin 2) (Fin 2) ℂ)) 2 (famMovMu k)
              (famMovMu k + 16 / (Q : ℝ))) 0
            (gateOp (Prod.fst : (Fin 3 → ZMod L) × (Fin 2 × Fin 2) → Fin 3 → ZMod L)
              (shiftedDeviceSiteD (S := Fin 2 × Fin 2)
                (famMovSite L Q k (![-13824, 23040, 0] : Fin 3 → ℤ)))
              (fun k' k'' => ¬ torusNear L (fun _ => Real.pi / (20000 * k)) k' k'')
              (levelSwap ((Fin 3 → ZMod L) × (Fin 2 × Fin 2))))
            trainF_periodic (scaledTrainF_periodic (16 / (10 * (Q : ℝ)))) contDiff_trainF
            (contDiff_scaledTrainF (16 / (10 * (Q : ℝ)))) s
            ((idxArenaEquiv (prodIdx e₁ e₂)
              (prodRay (Projectivization.mk ℂ _ (famPacket_ne_zero hk hQ hL 1))
                (Projectivization.mk ℂ _ (famMovDevice_ne_zero hk hQ hL))), arrivalFibre),
              ((((1 / 12 : ℝ) : CircleFibre)), (0 : AddCircle (1 : ℝ)))))
          sB NB
      ∧ |2560 * (Q : ℝ) * k
            / ((MB : ℝ) * (2 * Real.pi / (50 / (Q : ℝ)))
              - (MA : ℝ) * (2 * Real.pi / (50 / (Q : ℝ)))) - 2 * 2|
          ≤ 4 / (23 * (k : ℝ))
      ∧ |3200 * (Q : ℝ) * k
            / ((movReading ((Q : ℝ) * k) ((NB : ℝ) * (2 * Real.pi / (16 / (Q : ℝ)))) (-(27 / 2))
              - movReading ((Q : ℝ) * k) ((NA : ℝ) * (2 * Real.pi / (16 / (Q : ℝ)))) (-12))
                / 4) - 2 * 2|
          ≤ 4 / (29 * (k : ℝ))
      ∧ boostD fiveDir (3 / 5) (1024 * ((Q : ℝ) * k) * 20, fivePlace ((Q : ℝ) * k) 0 20 0)
          = (1024 * ((Q : ℝ) * k) * (5 / 4 * 20),
              fivePlace ((Q : ℝ) * k) (-(3 / 4 * 20)) 20 0)
      ∧ boostD fiveDir (3 / 5)
            (1024 * ((Q : ℝ) * k) * (45 / 2), fivePlace ((Q : ℝ) * k) 0 (45 / 2) 0)
          = (1024 * ((Q : ℝ) * k) * (5 / 4 * (45 / 2)),
              fivePlace ((Q : ℝ) * k) (-(3 / 4 * (45 / 2))) (45 / 2) 0)
      ∧ ‖fivePlace ((Q : ℝ) * k) 0 (45 / 2) 0 - fivePlace ((Q : ℝ) * k) 0 20 0‖
          = 1024 * ((Q : ℝ) * k) * (5 / 2)
      ∧ ‖fivePlace ((Q : ℝ) * k) (-(3 / 4 * (45 / 2))) (45 / 2) 0
            - fivePlace ((Q : ℝ) * k) (-(3 / 4 * 20)) 20 0‖
          = 1024 * ((Q : ℝ) * k) * (25 / 8))
      ∧ (∀ {N : ℕ} (e : DetIdx L ≃ Fin (N + 1)) (q : GenArena (Fin 1)),
    (∀ (v : EuclideanSpace ℂ ((Fin 3 → ZMod L) × (Fin 2 × Fin 2))) (hv : v ≠ 0),
        Matrix.toEuclideanLin (famSrcProj L k) v = v →
        coneStart e (prodRay (Projectivization.mk ℂ v hv) q)
          ∈ (coneReadout L Q k e).semantics.event
            (TickReadout.startFact (1 : Fin 3)
              ((6144 * (Q : ℝ) * k - Q) * (1 - 1 / (1000 * k))) 0))
      ∧ |24576 * (Q : ℝ) * k / ((6144 * (Q : ℝ) * k - Q) * (1 - 1 / (1000 * k))) - 2 * 2| ≤ 1 /
          (200 * (k : ℝ))
      ∧ |24576 * (Q : ℝ) * k / (6144 * (Q : ℝ) * k + 384 / 2875 * Q + 192 / 14375 * Q) - 2 * 2| ≤ 1
          / (200 * (k : ℝ))
      ∧ ∃ U V : Set (TriSigma N), IsOpen U ∧ IsOpen V
        ∧ (coneStart e (prodRay (Projectivization.mk ℂ (famCutVec L Q k 0) (famCutVec_ne_zero hk hQ
            hL 0)) q)) ∈ U
        ∧ (coneStart e (prodRay (Projectivization.mk ℂ (famVec L Q k 1) (famVec_ne_zero hk hQ hL
            1)) q)) ∈ V
        ∧ ∀ z ∈ U, ∀ z' ∈ V,
          (coneReadout L Q k e).RecordArrives (1 : Fin 3) z z'
            ((6144 * (Q : ℝ) * k - Q) * (1 - 1 / (1000 * k)))
            (6144 * (Q : ℝ) * k + 384 / 2875 * Q + 192 / 14375 * Q)
          ∧ ∃ c c' : ℕ,
            z ∈ (coneReadout L Q k e).semantics.event
                (TickReadout.startFact (2 : Fin 3)
                  (6144 * (Q : ℝ) * k + 384 / 2875 * Q + 192 / 14375 * Q) c)
            ∧ z' ∈ (coneReadout L Q k e).semantics.event
                (TickReadout.startFact (2 : Fin 3)
                  (6144 * (Q : ℝ) * k + 384 / 2875 * Q + 192 / 14375 * Q) c')
            ∧ c < c')
      ∧ (∀ {N : ℕ} (e : OneIdx L ≃ Fin (N + 1)) (q : GenArena (Fin 1)),
    (0 < towerVolume N 9 (turnedStartSet e (oneRay hk hQ hL q
          (Projectivization.mk ℂ (famVec L Q k 0) (famVec_ne_zero hk hQ hL 0))) 9
          (1 / (10 ^ 9 * (k : ℝ))) (1 / (10 ^ 15 * (k : ℝ) ^ 2)))
        ∧ 0 < towerVolume N 9 (turnedStartSet e (oneRay hk hQ hL q
          (Projectivization.mk ℂ (famVec L Q k 1) (famVec_ne_zero hk hQ hL 1))) 9
          (1 / (10 ^ 9 * (k : ℝ))) (1 / (10 ^ 15 * (k : ℝ) ^ 2))))
      ∧ (∀ (v : EuclideanSpace ℂ (MsgIdx L)) (hv : v ≠ 0),
        Matrix.toEuclideanLin (famSrcProj L k) v = v →
        ∀ z ∈ turnedStartSet e (oneRay hk hQ hL q (Projectivization.mk ℂ v hv)) 9
            (1 / (10 ^ 9 * (k : ℝ))) (1 / (10 ^ 15 * (k : ℝ) ^ 2)),
          z ∈ (oneReadout L Q k e).semantics.event
            (TickReadout.startFact (0 : Fin 10)
              ((6144 * (Q : ℝ) * k - Q) * (1 - 1 / (1000 * k))) 0))
      ∧ (∀ z ∈ turnedStartSet e (oneRay hk hQ hL q
            (Projectivization.mk ℂ (famVec L Q k 0) (famVec_ne_zero hk hQ hL 0))) 9
            (1 / (10 ^ 9 * (k : ℝ))) (1 / (10 ^ 15 * (k : ℝ) ^ 2)),
          ∀ z' ∈ turnedStartSet e (oneRay hk hQ hL q
            (Projectivization.mk ℂ (famVec L Q k 1) (famVec_ne_zero hk hQ hL 1))) 9
            (1 / (10 ^ 9 * (k : ℝ))) (1 / (10 ^ 15 * (k : ℝ) ^ 2)),
          (oneReadout L Q k e).RecordArrives (0 : Fin 10) z z'
            ((6144 * (Q : ℝ) * k - Q) * (1 - 1 / (1000 * k)))
            (6144 * (Q : ℝ) * k + 384 / 2875 * Q + 192 / 14375 * Q))
      ∧ (∀ z ∈ turnedStartSet e (oneRay hk hQ hL q
            (Projectivization.mk ℂ (famVec L Q k 0) (famVec_ne_zero hk hQ hL 0))) 9
            (1 / (10 ^ 9 * (k : ℝ))) (1 / (10 ^ 15 * (k : ℝ) ^ 2)),
          ∀ {tA tB tD sA sB : ℝ},
          ((5120 : ℕ) : ℝ) * Q * k - ((5120 : ℕ) : ℝ) * Q * k / (46000 * k) ≤ tA →
          tA ≤ ((5120 : ℕ) : ℝ) * Q * k + ((5120 : ℕ) : ℝ) * Q * k / (46000 * k) →
          ((5760 : ℕ) : ℝ) * Q * k - ((5760 : ℕ) : ℝ) * Q * k / (46000 * k) ≤ tB →
          tB ≤ ((5760 : ℕ) : ℝ) * Q * k + ((5760 : ℕ) : ℝ) * Q * k / (46000 * k) →
          ((6144 : ℕ) : ℝ) * Q * k - ((6144 : ℕ) : ℝ) * Q * k / (46000 * k) ≤ tD →
          tD ≤ ((6144 : ℕ) : ℝ) * Q * k + ((6144 : ℕ) : ℝ) * Q * k / (46000 * k) →
          ((5120 : ℕ) : ℝ) * Q * k - ((5120 : ℕ) : ℝ) * Q * k / (((32000 : ℕ) : ℝ) * k) ≤ sA →
          sA ≤ ((5120 : ℕ) : ℝ) * Q * k + ((5120 : ℕ) : ℝ) * Q * k / (((32000 : ℕ) : ℝ) * k) →
          ((5760 : ℕ) : ℝ) * Q * k - ((5760 : ℕ) : ℝ) * Q * k / (((32000 : ℕ) : ℝ) * k) ≤ sB →
          sB ≤ ((5760 : ℕ) : ℝ) * Q * k + ((5760 : ℕ) : ℝ) * Q * k / (((32000 : ℕ) : ℝ) * k) →
          ∃ MA MB MD NA NB : ℕ,
            z ∈ (oneReadout L Q k e).semantics.event (TickReadout.startFact (1 : Fin 10) tA MA)
            ∧ z ∈ (oneReadout L Q k e).semantics.event
                (TickReadout.startFact (2 : Fin 10) tB MB)
            ∧ z ∈ (oneReadout L Q k e).semantics.event
                (TickReadout.startFact (3 : Fin 10) tD MD)
            ∧ z ∈ (oneReadout L Q k e).semantics.event
                (TickReadout.startFact (6 : Fin 10) sA NA)
            ∧ z ∈ (oneReadout L Q k e).semantics.event
                (TickReadout.startFact (7 : Fin 10) sB NB)
            ∧ |2560 * (Q : ℝ) * k
                  / ((MB : ℝ) * (2 * Real.pi / (50 / (Q : ℝ)))
                    - (MA : ℝ) * (2 * Real.pi / (50 / (Q : ℝ)))) - 2 * 2|
                ≤ 4 / (23 * (k : ℝ))
            ∧ |24576 * (Q : ℝ) * k / ((MD : ℝ) * (2 * Real.pi / (50 / (Q : ℝ)))) - 2 * 2|
                ≤ 4 / (235 * (k : ℝ))
            ∧ |1280 * (Q : ℝ) * k
                  / ((movReading ((Q : ℝ) * k) ((NB : ℝ) * (2 * Real.pi / (16 / (Q : ℝ)))) 9
                    - movReading ((Q : ℝ) * k) ((NA : ℝ) * (2 * Real.pi / (16 / (Q : ℝ)))) 8)
                      / 4) - 2 * 2|
                ≤ 4 / (11 * (k : ℝ)))
      ∧ (∀ z' ∈ turnedStartSet e (oneRay hk hQ hL q
            (Projectivization.mk ℂ (famVec L Q k 1) (famVec_ne_zero hk hQ hL 1))) 9
            (1 / (10 ^ 9 * (k : ℝ))) (1 / (10 ^ 15 * (k : ℝ) ^ 2)),
          ∀ {tA tB sA sB : ℝ},
          ((5120 : ℕ) : ℝ) * Q * k - ((5120 : ℕ) : ℝ) * Q * k / (46000 * k) ≤ tA →
          tA ≤ ((5120 : ℕ) : ℝ) * Q * k + ((5120 : ℕ) : ℝ) * Q * k / (46000 * k) →
          ((5760 : ℕ) : ℝ) * Q * k - ((5760 : ℕ) : ℝ) * Q * k / (46000 * k) ≤ tB →
          tB ≤ ((5760 : ℕ) : ℝ) * Q * k + ((5760 : ℕ) : ℝ) * Q * k / (46000 * k) →
          ((5120 : ℕ) : ℝ) * Q * k - ((5120 : ℕ) : ℝ) * Q * k / (((64000 : ℕ) : ℝ) * k) ≤ sA →
          sA ≤ ((5120 : ℕ) : ℝ) * Q * k + ((5120 : ℕ) : ℝ) * Q * k / (((64000 : ℕ) : ℝ) * k) →
          ((5760 : ℕ) : ℝ) * Q * k - ((5760 : ℕ) : ℝ) * Q * k / (((64000 : ℕ) : ℝ) * k) ≤ sB →
          sB ≤ ((5760 : ℕ) : ℝ) * Q * k + ((5760 : ℕ) : ℝ) * Q * k / (((64000 : ℕ) : ℝ) * k) →
          ∃ MA MB NA NB : ℕ,
            z' ∈ (oneReadout L Q k e).semantics.event
                (TickReadout.startFact (4 : Fin 10) tA MA)
            ∧ z' ∈ (oneReadout L Q k e).semantics.event
                (TickReadout.startFact (5 : Fin 10) tB MB)
            ∧ z' ∈ (oneReadout L Q k e).semantics.event
                (TickReadout.startFact (8 : Fin 10) sA NA)
            ∧ z' ∈ (oneReadout L Q k e).semantics.event
                (TickReadout.startFact (9 : Fin 10) sB NB)
            ∧ |2560 * (Q : ℝ) * k
                  / ((MB : ℝ) * (2 * Real.pi / (50 / (Q : ℝ)))
                    - (MA : ℝ) * (2 * Real.pi / (50 / (Q : ℝ)))) - 2 * 2|
                ≤ 4 / (23 * (k : ℝ))
            ∧ |3200 * (Q : ℝ) * k
                  / ((movReading ((Q : ℝ) * k) ((NB : ℝ) * (2 * Real.pi / (16 / (Q : ℝ))))
                      (-(27 / 2))
                    - movReading ((Q : ℝ) * k) ((NA : ℝ) * (2 * Real.pi / (16 / (Q : ℝ))))
                      (-12)) / 4) - 2 * 2|
                ≤ 4 / (29 * (k : ℝ))))
      ∧ (∀ {N : ℕ} (e : ClkIdx L ≃ Fin (N + 1)),
    ∃ U V : Set (TriSigma N), IsOpen U ∧ IsOpen V
      ∧ clkStart e (prodRay (Projectivization.mk ℂ (famVec L Q k 0) (famVec_ne_zero hk hQ hL 0))
          tickRay) ∈ U
      ∧ clkStart e (prodRay (Projectivization.mk ℂ (famVec L Q k 1) (famVec_ne_zero hk hQ hL 1))
          tickRay) ∈ V
      ∧ (∀ z ∈ U, ∀ t, 6144 * (Q : ℝ) * k + 384 / 2875 * Q ≤ t →
          t ≤ 6144 * (Q : ℝ) * k + 384 / 2875 * Q + 192 / 14375 * Q → ∃ n : ℕ,
          z ∈ compatibleSet (clkReadout L Q k e).semantics
              [TickReadout.startFact (1 : Fin 3)
                  ((6144 * (Q : ℝ) * k - Q) * (1 - 1 / (1000 * k))) 0,
                TickReadout.startFact (1 : Fin 3)
                  (6144 * (Q : ℝ) * k + 384 / 2875 * Q + 192 / 14375 * Q) 1,
                TickReadout.startFact (2 : Fin 3) t n]
            ∧ |24576 * (Q : ℝ) * k / ((n : ℝ) * (2 * Real.pi / (50 / (Q : ℝ)))) - 2 * 2|
                ≤ 4 / (235 * (k : ℝ)))
      ∧ ∀ z' ∈ V, ∀ t, 0 ≤ t →
          t ≤ 6144 * (Q : ℝ) * k + 384 / 2875 * Q + 192 / 14375 * Q → ∃ n : ℕ,
          z' ∈ compatibleSet (clkReadout L Q k e).semantics
              [TickReadout.startFact (1 : Fin 3)
                  (6144 * (Q : ℝ) * k + 384 / 2875 * Q + 192 / 14375 * Q) 0,
                TickReadout.startFact (2 : Fin 3) t n]
            ∧ |(n : ℝ) * (2 * Real.pi) - 50 / (Q : ℝ) * t| ≤ 2 * Real.pi)
      ∧ (∀ {N : ℕ} (e : GrandIdx L ≃ Fin (N + 1)) (q : GenArena (Fin 1)),
    (∀ {tAp tCp tAq tBq tBs tCs : ℝ},
        |tAp - 1000 * (Q : ℝ) * k| ≤ 1000 * Q * k / (4600 * k) →
        |tCp - 1000 * (Q : ℝ) * k| ≤ 1000 * Q * k / (4600 * k) →
        |tAq - 3560 * (Q : ℝ) * k| ≤ 3560 * Q * k / (35000 * k) →
        |tBq - 3560 * (Q : ℝ) * k| ≤ 3560 * Q * k / (35000 * k) →
        |tBs - 6120 * (Q : ℝ) * k| ≤ 6120 * Q * k / (32500 * k) →
        |tCs - 6120 * (Q : ℝ) * k| ≤ 6120 * Q * k / (32500 * k) →
          ∃ N0 N1 N2 N3 N4 N5 : Fin 6 → ℕ,
            (∀ i : Fin 6,
              grandStart hk hQ hL e q
                      (Projectivization.mk ℂ (famVec L Q k 0) (famVec_ne_zero hk hQ hL 0))
                  ∈ (grandReadout L Q k e).semantics.event (TickReadout.startFact
                    (⟨6 * i + 0, by omega⟩ : Fin (35 + 1 + 9 + 1)) tAp (N0 i))
              ∧ grandStart hk hQ hL e q
                      (Projectivization.mk ℂ (famVec L Q k 0) (famVec_ne_zero hk hQ hL 0))
                  ∈ (grandReadout L Q k e).semantics.event (TickReadout.startFact
                    (⟨6 * i + 1, by omega⟩ : Fin (35 + 1 + 9 + 1)) tCp (N1 i))
              ∧ grandStart hk hQ hL e q
                      (Projectivization.mk ℂ (famVec L Q k 0) (famVec_ne_zero hk hQ hL 0))
                  ∈ (grandReadout L Q k e).semantics.event (TickReadout.startFact
                    (⟨6 * i + 2, by omega⟩ : Fin (35 + 1 + 9 + 1)) tAq (N2 i))
              ∧ grandStart hk hQ hL e q
                      (Projectivization.mk ℂ (famVec L Q k 0) (famVec_ne_zero hk hQ hL 0))
                  ∈ (grandReadout L Q k e).semantics.event (TickReadout.startFact
                    (⟨6 * i + 3, by omega⟩ : Fin (35 + 1 + 9 + 1)) tBq (N3 i))
              ∧ grandStart hk hQ hL e q
                      (Projectivization.mk ℂ (famVec L Q k 0) (famVec_ne_zero hk hQ hL 0))
                  ∈ (grandReadout L Q k e).semantics.event (TickReadout.startFact
                    (⟨6 * i + 4, by omega⟩ : Fin (35 + 1 + 9 + 1)) tBs (N4 i))
              ∧ grandStart hk hQ hL e q
                      (Projectivization.mk ℂ (famVec L Q k 0) (famVec_ne_zero hk hQ hL 0))
                  ∈ (grandReadout L Q k e).semantics.event (TickReadout.startFact
                    (⟨6 * i + 5, by omega⟩ : Fin (35 + 1 + 9 + 1)) tCs (N5 i)))
            ∧ (∀ x y : Fin 4,
                |gram6
                    (fun i => (N2 i : ℝ) * (2 * Real.pi / (16 / (Q : ℝ)))
                      - (N0 i : ℝ) * (2 * Real.pi / (16 / (Q : ℝ))))
                    (fun i => (N4 i : ℝ) * (2 * Real.pi / (16 / (Q : ℝ)))
                      - (N3 i : ℝ) * (2 * Real.pi / (16 / (Q : ℝ))))
                    (fun i => (N5 i : ℝ) * (2 * Real.pi / (16 / (Q : ℝ)))
                      - (N1 i : ℝ) * (2 * Real.pi / (16 / (Q : ℝ))))
                    (2560 * (Q : ℝ) * k) x y - mink4 x y| ≤ 47 / (100 * (k : ℝ)))
            ∧ (∀ i i' : Fin 6,
                |((N5 i : ℝ) * (2 * Real.pi / (16 / (Q : ℝ)))
                    - (N1 i : ℝ) * (2 * Real.pi / (16 / (Q : ℝ))))
                  - ((N5 i' : ℝ) * (2 * Real.pi / (16 / (Q : ℝ)))
                    - (N1 i' : ℝ) * (2 * Real.pi / (16 / (Q : ℝ))))| ≤ (42 : ℝ) * Q)
            ∧ (2 ≤ k →
                0 < form4 (gram6
                    (fun i => (N2 i : ℝ) * (2 * Real.pi / (16 / (Q : ℝ)))
                      - (N0 i : ℝ) * (2 * Real.pi / (16 / (Q : ℝ))))
                    (fun i => (N4 i : ℝ) * (2 * Real.pi / (16 / (Q : ℝ)))
                      - (N3 i : ℝ) * (2 * Real.pi / (16 / (Q : ℝ))))
                    (fun i => (N5 i : ℝ) * (2 * Real.pi / (16 / (Q : ℝ)))
                      - (N1 i : ℝ) * (2 * Real.pi / (16 / (Q : ℝ))))
                    (2560 * (Q : ℝ) * k)) (Pi.single 0 1) (Pi.single 0 1)
                ∧ ∀ w : Fin 4 → ℝ, w ≠ 0 →
                  form4 (gram6
                    (fun i => (N2 i : ℝ) * (2 * Real.pi / (16 / (Q : ℝ)))
                      - (N0 i : ℝ) * (2 * Real.pi / (16 / (Q : ℝ))))
                    (fun i => (N4 i : ℝ) * (2 * Real.pi / (16 / (Q : ℝ)))
                      - (N3 i : ℝ) * (2 * Real.pi / (16 / (Q : ℝ))))
                    (fun i => (N5 i : ℝ) * (2 * Real.pi / (16 / (Q : ℝ)))
                      - (N1 i : ℝ) * (2 * Real.pi / (16 / (Q : ℝ))))
                    (2560 * (Q : ℝ) * k)) w (Pi.single 0 1) = 0 →
                  form4 (gram6
                    (fun i => (N2 i : ℝ) * (2 * Real.pi / (16 / (Q : ℝ)))
                      - (N0 i : ℝ) * (2 * Real.pi / (16 / (Q : ℝ))))
                    (fun i => (N4 i : ℝ) * (2 * Real.pi / (16 / (Q : ℝ)))
                      - (N3 i : ℝ) * (2 * Real.pi / (16 / (Q : ℝ))))
                    (fun i => (N5 i : ℝ) * (2 * Real.pi / (16 / (Q : ℝ)))
                      - (N1 i : ℝ) * (2 * Real.pi / (16 / (Q : ℝ))))
                    (2560 * (Q : ℝ) * k)) w w < 0))
      ∧ (grandReadout L Q k e).RecordArrives (⟨35 + 1 + 0, by omega⟩ : Fin (35 + 1 + 9 + 1))
          (grandStart hk hQ hL e q
            (Projectivization.mk ℂ (famVec L Q k 0) (famVec_ne_zero hk hQ hL 0)))
          (grandStart hk hQ hL e q
            (Projectivization.mk ℂ (famVec L Q k 1) (famVec_ne_zero hk hQ hL 1)))
          ((6144 * (Q : ℝ) * k - Q) * (1 - 1 / (1000 * k)))
          (6144 * (Q : ℝ) * k + 384 / 2875 * Q + 192 / 14375 * Q)
      ∧ (∀ {tA tB tD sA sB : ℝ},
          ((5120 : ℕ) : ℝ) * Q * k - ((5120 : ℕ) : ℝ) * Q * k / (46000 * k) ≤ tA →
          tA ≤ ((5120 : ℕ) : ℝ) * Q * k + ((5120 : ℕ) : ℝ) * Q * k / (46000 * k) →
          ((5760 : ℕ) : ℝ) * Q * k - ((5760 : ℕ) : ℝ) * Q * k / (46000 * k) ≤ tB →
          tB ≤ ((5760 : ℕ) : ℝ) * Q * k + ((5760 : ℕ) : ℝ) * Q * k / (46000 * k) →
          ((6144 : ℕ) : ℝ) * Q * k - ((6144 : ℕ) : ℝ) * Q * k / (46000 * k) ≤ tD →
          tD ≤ ((6144 : ℕ) : ℝ) * Q * k + ((6144 : ℕ) : ℝ) * Q * k / (46000 * k) →
          ((5120 : ℕ) : ℝ) * Q * k - ((5120 : ℕ) : ℝ) * Q * k / (((32000 : ℕ) : ℝ) * k) ≤ sA →
          sA ≤ ((5120 : ℕ) : ℝ) * Q * k + ((5120 : ℕ) : ℝ) * Q * k / (((32000 : ℕ) : ℝ) * k) →
          ((5760 : ℕ) : ℝ) * Q * k - ((5760 : ℕ) : ℝ) * Q * k / (((32000 : ℕ) : ℝ) * k) ≤ sB →
          sB ≤ ((5760 : ℕ) : ℝ) * Q * k + ((5760 : ℕ) : ℝ) * Q * k / (((32000 : ℕ) : ℝ) * k) →
          ∃ MA MB MD NA NB : ℕ,
            grandStart hk hQ hL e q
                (Projectivization.mk ℂ (famVec L Q k 0) (famVec_ne_zero hk hQ hL 0))
              ∈ (grandReadout L Q k e).semantics.event (TickReadout.startFact (⟨35 + 1 + 1, by
                  omega⟩ : Fin (35 + 1 + 9 + 1)) tA MA)
            ∧ grandStart hk hQ hL e q
                (Projectivization.mk ℂ (famVec L Q k 0) (famVec_ne_zero hk hQ hL 0))
              ∈ (grandReadout L Q k e).semantics.event (TickReadout.startFact (⟨35 + 1 + 2, by
                  omega⟩ : Fin (35 + 1 + 9 + 1)) tB MB)
            ∧ grandStart hk hQ hL e q
                (Projectivization.mk ℂ (famVec L Q k 0) (famVec_ne_zero hk hQ hL 0))
              ∈ (grandReadout L Q k e).semantics.event (TickReadout.startFact (⟨35 + 1 + 3, by
                  omega⟩ : Fin (35 + 1 + 9 + 1)) tD MD)
            ∧ grandStart hk hQ hL e q
                (Projectivization.mk ℂ (famVec L Q k 0) (famVec_ne_zero hk hQ hL 0))
              ∈ (grandReadout L Q k e).semantics.event (TickReadout.startFact (⟨35 + 1 + 6, by
                  omega⟩ : Fin (35 + 1 + 9 + 1)) sA NA)
            ∧ grandStart hk hQ hL e q
                (Projectivization.mk ℂ (famVec L Q k 0) (famVec_ne_zero hk hQ hL 0))
              ∈ (grandReadout L Q k e).semantics.event (TickReadout.startFact (⟨35 + 1 + 7, by
                  omega⟩ : Fin (35 + 1 + 9 + 1)) sB NB)
            ∧ |2560 * (Q : ℝ) * k
                  / ((MB : ℝ) * (2 * Real.pi / (50 / (Q : ℝ)))
                    - (MA : ℝ) * (2 * Real.pi / (50 / (Q : ℝ)))) - 2 * 2|
                ≤ 4 / (23 * (k : ℝ))
            ∧ |24576 * (Q : ℝ) * k / ((MD : ℝ) * (2 * Real.pi / (50 / (Q : ℝ)))) - 2 * 2|
                ≤ 4 / (235 * (k : ℝ))
            ∧ |1280 * (Q : ℝ) * k
                  / ((movReading ((Q : ℝ) * k) ((NB : ℝ) * (2 * Real.pi / (16 / (Q : ℝ)))) 9
                    - movReading ((Q : ℝ) * k) ((NA : ℝ) * (2 * Real.pi / (16 / (Q : ℝ)))) 8)
                      / 4) - 2 * 2|
                ≤ 4 / (11 * (k : ℝ)))
      ∧ (∀ {tA tB sA sB : ℝ},
          ((5120 : ℕ) : ℝ) * Q * k - ((5120 : ℕ) : ℝ) * Q * k / (46000 * k) ≤ tA →
          tA ≤ ((5120 : ℕ) : ℝ) * Q * k + ((5120 : ℕ) : ℝ) * Q * k / (46000 * k) →
          ((5760 : ℕ) : ℝ) * Q * k - ((5760 : ℕ) : ℝ) * Q * k / (46000 * k) ≤ tB →
          tB ≤ ((5760 : ℕ) : ℝ) * Q * k + ((5760 : ℕ) : ℝ) * Q * k / (46000 * k) →
          ((5120 : ℕ) : ℝ) * Q * k - ((5120 : ℕ) : ℝ) * Q * k / (((64000 : ℕ) : ℝ) * k) ≤ sA →
          sA ≤ ((5120 : ℕ) : ℝ) * Q * k + ((5120 : ℕ) : ℝ) * Q * k / (((64000 : ℕ) : ℝ) * k) →
          ((5760 : ℕ) : ℝ) * Q * k - ((5760 : ℕ) : ℝ) * Q * k / (((64000 : ℕ) : ℝ) * k) ≤ sB →
          sB ≤ ((5760 : ℕ) : ℝ) * Q * k + ((5760 : ℕ) : ℝ) * Q * k / (((64000 : ℕ) : ℝ) * k) →
          ∃ MA MB NA NB : ℕ,
            grandStart hk hQ hL e q
                (Projectivization.mk ℂ (famVec L Q k 1) (famVec_ne_zero hk hQ hL 1))
              ∈ (grandReadout L Q k e).semantics.event (TickReadout.startFact (⟨35 + 1 + 4, by
                  omega⟩ : Fin (35 + 1 + 9 + 1)) tA MA)
            ∧ grandStart hk hQ hL e q
                (Projectivization.mk ℂ (famVec L Q k 1) (famVec_ne_zero hk hQ hL 1))
              ∈ (grandReadout L Q k e).semantics.event (TickReadout.startFact (⟨35 + 1 + 5, by
                  omega⟩ : Fin (35 + 1 + 9 + 1)) tB MB)
            ∧ grandStart hk hQ hL e q
                (Projectivization.mk ℂ (famVec L Q k 1) (famVec_ne_zero hk hQ hL 1))
              ∈ (grandReadout L Q k e).semantics.event (TickReadout.startFact (⟨35 + 1 + 8, by
                  omega⟩ : Fin (35 + 1 + 9 + 1)) sA NA)
            ∧ grandStart hk hQ hL e q
                (Projectivization.mk ℂ (famVec L Q k 1) (famVec_ne_zero hk hQ hL 1))
              ∈ (grandReadout L Q k e).semantics.event (TickReadout.startFact (⟨35 + 1 + 9, by
                  omega⟩ : Fin (35 + 1 + 9 + 1)) sB NB)
            ∧ |2560 * (Q : ℝ) * k
                  / ((MB : ℝ) * (2 * Real.pi / (50 / (Q : ℝ)))
                    - (MA : ℝ) * (2 * Real.pi / (50 / (Q : ℝ)))) - 2 * 2|
                ≤ 4 / (23 * (k : ℝ))
            ∧ |3200 * (Q : ℝ) * k
                  / ((movReading ((Q : ℝ) * k) ((NB : ℝ) * (2 * Real.pi / (16 / (Q : ℝ))))
                      (-(27 / 2))
                    - movReading ((Q : ℝ) * k) ((NA : ℝ) * (2 * Real.pi / (16 / (Q : ℝ))))
                      (-12)) / 4) - 2 * 2|
                ≤ 4 / (29 * (k : ℝ))))
      ∧ (∀ (μ : ℝ) (i₀ : Fin 3) {lam : ℝ} (_hlam : 0 ≤ lam) {t : ℝ} (_ht : 0 ≤ t) (q p : (Fin 3 →
          ZMod L) × (Fin 2 × Fin 2)),
    ‖(exp (t • ((-Complex.I) • latticeDiracHam (L := L) (fun i : Fin 3 => pauli 0 ⊗ₖ pauli i)
          (pauli 2 ⊗ₖ (1 : Matrix (Fin 2) (Fin 2) ℂ)) 2 μ)) :
        Matrix ((Fin 3 → ZMod L) × (Fin 2 × Fin 2)) ((Fin 3 → ZMod L) × (Fin 2 × Fin 2)) ℂ)
          q p‖
      ≤ Real.exp (-lam * (ringDist0 L (q.1 i₀) - ringDist0 L (p.1 i₀))
          + 4 * Real.sinh lam * t))
      ∧ (∀ (μ : ℝ) {n : Fin 3 → ℝ} (_hn : ∀ i, 0 ≤ n i) (_hn1 : ∑ i, n i ^ 2 ≤ 1) {lam : ℝ} (_hlam
          : 0 ≤ lam) {t : ℝ} (_ht : 0 ≤ t) (q p : (Fin 3 → ZMod L) × (Fin 2 × Fin 2)),
    ‖(exp (t • ((-Complex.I) • latticeDiracHam (L := L) (fun i : Fin 3 => pauli 0 ⊗ₖ pauli i)
          (pauli 2 ⊗ₖ (1 : Matrix (Fin 2) (Fin 2) ℂ)) 2 μ)) :
        Matrix ((Fin 3 → ZMod L) × (Fin 2 × Fin 2)) ((Fin 3 → ZMod L) × (Fin 2 × Fin 2)) ℂ)
          q p‖
      ≤ Real.exp (-lam * (coordWeight L n q.1 - coordWeight L n p.1)
          + 4 * Real.sinh lam * t))
      ∧ (∀ {R : ℝ} (_hR : 0 < R) {x : ℝ} (_hx : |x| < 1 / 100) {T : ℝ} (_hT : 0 ≤ T),
    ∃ N : ℕ, IsTickCount {y : HexaSigma 1 | y.1.1.1.1.1.2 ∈ readyArc 2}
          {y : HexaSigma 1 | y.1.1.1.1.1.2 ∈ displayArc}
          (tickSix R ((((1 / 12 : ℝ) : CircleFibre)), ((x : ℝ) : AddCircle (1 : ℝ)))
            ((((1 / 12 : ℝ) : CircleFibre)), ((x : ℝ) : AddCircle (1 : ℝ)))
            ((((1 / 12 : ℝ) : CircleFibre)), ((x : ℝ) : AddCircle (1 : ℝ)))
            ((((1 / 12 : ℝ) : CircleFibre)), ((x : ℝ) : AddCircle (1 : ℝ)))
            ((((1 / 12 : ℝ) : CircleFibre)), ((x : ℝ) : AddCircle (1 : ℝ)))
            ((((1 / 12 : ℝ) : CircleFibre)), ((x : ℝ) : AddCircle (1 : ℝ)))) T N
      ∧ (6 / 10 * trainF x) ^ 2 * T - 2 * Real.pi / R ≤ (N : ℝ) * (2 * Real.pi / R) - T
      ∧ (N : ℝ) * (2 * Real.pi / R) - T
          ≤ 2 * Real.pi / R + 2 * (6 / 10 * trainF x) ^ 2 * T))
    ∧ (∀ {L a b Q k : ℕ → ℕ} [∀ n, NeZero (L n)] (hk3 : ∀ n, 3 ≤ k n) (_hk : Tendsto k atTop atTop)
        (hQ : ∀ n, 10 ^ 40 * k n ^ 8 ≤ Q n) (hL : ∀ n, L n = 65536 * Q n * k n) (e₁ : ∀ n, (Fin 3 →
        ZMod (L n)) × (Fin 2 × Fin 2) ≃ Fin (a n + 1)) (e₂ : ∀ n, ((Fin 3 → ZMod (L n)) × (Fin 2 ×
        Fin 2)) × Fin 2 ≃ Fin (b n + 1)) {t₁ t₂ s₁ s₂ : ℕ → Fin 4 → ℝ} {tE₁ tE₂ sF₁ sF₂ : ℕ → ℝ}
        (_hw : ∀ n, FamilyWindows (Q n) (k n) (t₁ n) (t₂ n) (s₁ n) (s₂ n) (tE₁ n) (tE₂ n) (sF₁ n)
      (sF₂ n)),
    ∃ (N₁ N₂ M₁ M₂ : ℕ → Fin 4 → ℕ) (NE₁ NE₂ MF₁ MF₂ : ℕ → ℕ),
      (∀ n, FamilyTickCounts (le_trans (by norm_num) (hk3 n)) (hQ n) (hL n) (e₁ n) (e₂ n)
        (t₁ n) (t₂ n) (s₁ n) (s₂ n) (tE₁ n) (tE₂ n) (sF₁ n) (sF₂ n)
        (N₁ n) (N₂ n) (M₁ n) (M₂ n) (NE₁ n) (NE₂ n) (MF₁ n) (MF₂ n))
      ∧ ∀ {T₁ T₂ T₁' T₂' : ℕ → ℝ} {y₁ z₂ y₁' y₂' : ℕ → EuclideanSpace ℝ (Fin 3)},
        (∀ n, FitsFive (restPlacesFirst ((Q n : ℝ) * k n)) (famRestReadings (Q n) (M₁ n) (MF₁ n))
            (52 * Q n)
          (T₁ n) (y₁ n)) →
        (∀ n, FitsFive (restPlacesSecond ((Q n : ℝ) * k n)) (famRestReadings (Q n) (M₂ n) (MF₂ n))
          (52 * Q n) (T₂ n) (z₂ n)) →
        (∀ n, FitsFive (movPlaces ((Q n : ℝ) * k n)) (famMovReadings (Q n) (k n) (N₁ n) (NE₁ n)) (52
            * Q n)
          (T₁' n) (y₁' n)) →
        (∀ n, FitsFive (movPlaces ((Q n : ℝ) * k n)) (famMovReadings (Q n) (k n) (N₂ n) (NE₂ n)) (52
            * Q n)
          (T₂' n) (y₂' n)) →
        TwoGroupsLimits Q k T₁ T₂ T₁' T₂' y₁ z₂ y₁' y₂')
    ∧ (∀ {L Q k N : ℕ → ℕ} [∀ n, NeZero (L n)] (hk1 : ∀ n, 1 ≤ k n) (_hk : Tendsto k atTop atTop)
        (hQ : ∀ n, 10 ^ 40 * k n ^ 8 ≤ Q n) (hL : ∀ n, L n = 65536 * Q n * k n) (e : ∀ n, OneIdx (L
        n) ≃ Fin (N n + 1)) (q : ℕ → GenArena (Fin 1)),
    Tendsto (fun n => 24576 * (Q n : ℝ) * (k n : ℝ)
          / ((6144 * (Q n : ℝ) * (k n : ℝ) - (Q n : ℝ)) * (1 - 1 / (1000 * (k n : ℝ))))) atTop (𝓝
              (2 * 2))
      ∧ Tendsto (fun n => 24576 * (Q n : ℝ) * (k n : ℝ)
          / (6144 * (Q n : ℝ) * (k n : ℝ) + 384 / 2875 * (Q n : ℝ) + 192 / 14375 * (Q n : ℝ)))
          atTop (𝓝 (2 * 2))
      ∧ (∀ (z : ∀ n, Tower (N n) 9), (∀ n, z n ∈ turnedStartSet (e n) (oneRay (hk1 n) (hQ n) (hL n)
          (q n)
            (Projectivization.mk ℂ (famVec (L n) (Q n) (k n) 0)
              (famVec_ne_zero (hk1 n) (hQ n) (hL n) 0))) 9
            (1 / (10 ^ 9 * (k n : ℝ))) (1 / (10 ^ 15 * (k n : ℝ) ^ 2))) →
          ∀ {tA tB tD sA sB : ℕ → ℝ},
          (∀ n, ((5120 : ℕ) : ℝ) * (Q n : ℝ) * (k n : ℝ) - ((5120 : ℕ) : ℝ) * (Q n : ℝ) * (k n : ℝ)
              / (46000 * (k n : ℝ)) ≤ tA n) →
          (∀ n, tA n ≤ ((5120 : ℕ) : ℝ) * (Q n : ℝ) * (k n : ℝ) + ((5120 : ℕ) : ℝ) * (Q n : ℝ) * (k
              n : ℝ) / (46000 * (k n : ℝ))) →
          (∀ n, ((5760 : ℕ) : ℝ) * (Q n : ℝ) * (k n : ℝ) - ((5760 : ℕ) : ℝ) * (Q n : ℝ) * (k n : ℝ)
              / (46000 * (k n : ℝ)) ≤ tB n) →
          (∀ n, tB n ≤ ((5760 : ℕ) : ℝ) * (Q n : ℝ) * (k n : ℝ) + ((5760 : ℕ) : ℝ) * (Q n : ℝ) * (k
              n : ℝ) / (46000 * (k n : ℝ))) →
          (∀ n, ((6144 : ℕ) : ℝ) * (Q n : ℝ) * (k n : ℝ) - ((6144 : ℕ) : ℝ) * (Q n : ℝ) * (k n : ℝ)
              / (46000 * (k n : ℝ)) ≤ tD n) →
          (∀ n, tD n ≤ ((6144 : ℕ) : ℝ) * (Q n : ℝ) * (k n : ℝ) + ((6144 : ℕ) : ℝ) * (Q n : ℝ) * (k
              n : ℝ) / (46000 * (k n : ℝ))) →
          (∀ n, ((5120 : ℕ) : ℝ) * (Q n : ℝ) * (k n : ℝ) - ((5120 : ℕ) : ℝ) * (Q n : ℝ) * (k n : ℝ)
              / (((32000 : ℕ) : ℝ) * (k n : ℝ)) ≤ sA n) →
          (∀ n, sA n ≤ ((5120 : ℕ) : ℝ) * (Q n : ℝ) * (k n : ℝ) + ((5120 : ℕ) : ℝ) * (Q n : ℝ) * (k
              n : ℝ) / (((32000 : ℕ) : ℝ) * (k n : ℝ))) →
          (∀ n, ((5760 : ℕ) : ℝ) * (Q n : ℝ) * (k n : ℝ) - ((5760 : ℕ) : ℝ) * (Q n : ℝ) * (k n : ℝ)
              / (((32000 : ℕ) : ℝ) * (k n : ℝ)) ≤ sB n) →
          (∀ n, sB n ≤ ((5760 : ℕ) : ℝ) * (Q n : ℝ) * (k n : ℝ) + ((5760 : ℕ) : ℝ) * (Q n : ℝ) * (k
              n : ℝ) / (((32000 : ℕ) : ℝ) * (k n : ℝ))) →
          ∃ MA MB MD NA NB : ℕ → ℕ,
            (∀ n, z n ∈ (oneReadout (L n) (Q n) (k n) (e n)).semantics.event
                (TickReadout.startFact (1 : Fin 10) (tA n) (MA n))
              ∧ z n ∈ (oneReadout (L n) (Q n) (k n) (e n)).semantics.event
                (TickReadout.startFact (2 : Fin 10) (tB n) (MB n))
              ∧ z n ∈ (oneReadout (L n) (Q n) (k n) (e n)).semantics.event
                (TickReadout.startFact (3 : Fin 10) (tD n) (MD n))
              ∧ z n ∈ (oneReadout (L n) (Q n) (k n) (e n)).semantics.event
                (TickReadout.startFact (6 : Fin 10) (sA n) (NA n))
              ∧ z n ∈ (oneReadout (L n) (Q n) (k n) (e n)).semantics.event
                (TickReadout.startFact (7 : Fin 10) (sB n) (NB n)))
            ∧ Tendsto (fun n => 2560 * (Q n : ℝ) * (k n : ℝ)
                / ((MB n : ℝ) * (2 * Real.pi / (50 / (Q n : ℝ))) - (MA n : ℝ) * (2 * Real.pi / (50
                    / (Q n : ℝ)))))
              atTop (𝓝 (2 * 2))
            ∧ Tendsto (fun n => 24576 * (Q n : ℝ) * (k n : ℝ) / ((MD n : ℝ) * (2 * Real.pi / (50 /
                (Q n : ℝ)))))
              atTop (𝓝 (2 * 2))
            ∧ Tendsto (fun n => 1280 * (Q n : ℝ) * (k n : ℝ)
                / ((movReading ((Q n : ℝ) * (k n : ℝ)) ((NB n : ℝ) * (2 * Real.pi / (16 / (Q n :
                    ℝ)))) 9
                  - movReading ((Q n : ℝ) * (k n : ℝ)) ((NA n : ℝ) * (2 * Real.pi / (16 / (Q n :
                      ℝ)))) 8) / 4))
              atTop (𝓝 (2 * 2)))
      ∧ (∀ (z' : ∀ n, Tower (N n) 9), (∀ n, z' n ∈ turnedStartSet (e n) (oneRay (hk1 n) (hQ n) (hL
          n) (q n)
            (Projectivization.mk ℂ (famVec (L n) (Q n) (k n) 1)
              (famVec_ne_zero (hk1 n) (hQ n) (hL n) 1))) 9
            (1 / (10 ^ 9 * (k n : ℝ))) (1 / (10 ^ 15 * (k n : ℝ) ^ 2))) →
          ∀ {tA tB sA sB : ℕ → ℝ},
          (∀ n, ((5120 : ℕ) : ℝ) * (Q n : ℝ) * (k n : ℝ) - ((5120 : ℕ) : ℝ) * (Q n : ℝ) * (k n : ℝ)
              / (46000 * (k n : ℝ)) ≤ tA n) →
          (∀ n, tA n ≤ ((5120 : ℕ) : ℝ) * (Q n : ℝ) * (k n : ℝ) + ((5120 : ℕ) : ℝ) * (Q n : ℝ) * (k
              n : ℝ) / (46000 * (k n : ℝ))) →
          (∀ n, ((5760 : ℕ) : ℝ) * (Q n : ℝ) * (k n : ℝ) - ((5760 : ℕ) : ℝ) * (Q n : ℝ) * (k n : ℝ)
              / (46000 * (k n : ℝ)) ≤ tB n) →
          (∀ n, tB n ≤ ((5760 : ℕ) : ℝ) * (Q n : ℝ) * (k n : ℝ) + ((5760 : ℕ) : ℝ) * (Q n : ℝ) * (k
              n : ℝ) / (46000 * (k n : ℝ))) →
          (∀ n, ((5120 : ℕ) : ℝ) * (Q n : ℝ) * (k n : ℝ) - ((5120 : ℕ) : ℝ) * (Q n : ℝ) * (k n : ℝ)
              / (((64000 : ℕ) : ℝ) * (k n : ℝ)) ≤ sA n) →
          (∀ n, sA n ≤ ((5120 : ℕ) : ℝ) * (Q n : ℝ) * (k n : ℝ) + ((5120 : ℕ) : ℝ) * (Q n : ℝ) * (k
              n : ℝ) / (((64000 : ℕ) : ℝ) * (k n : ℝ))) →
          (∀ n, ((5760 : ℕ) : ℝ) * (Q n : ℝ) * (k n : ℝ) - ((5760 : ℕ) : ℝ) * (Q n : ℝ) * (k n : ℝ)
              / (((64000 : ℕ) : ℝ) * (k n : ℝ)) ≤ sB n) →
          (∀ n, sB n ≤ ((5760 : ℕ) : ℝ) * (Q n : ℝ) * (k n : ℝ) + ((5760 : ℕ) : ℝ) * (Q n : ℝ) * (k
              n : ℝ) / (((64000 : ℕ) : ℝ) * (k n : ℝ))) →
          ∃ MA MB NA NB : ℕ → ℕ,
            (∀ n, z' n ∈ (oneReadout (L n) (Q n) (k n) (e n)).semantics.event
                (TickReadout.startFact (4 : Fin 10) (tA n) (MA n))
              ∧ z' n ∈ (oneReadout (L n) (Q n) (k n) (e n)).semantics.event
                (TickReadout.startFact (5 : Fin 10) (tB n) (MB n))
              ∧ z' n ∈ (oneReadout (L n) (Q n) (k n) (e n)).semantics.event
                (TickReadout.startFact (8 : Fin 10) (sA n) (NA n))
              ∧ z' n ∈ (oneReadout (L n) (Q n) (k n) (e n)).semantics.event
                (TickReadout.startFact (9 : Fin 10) (sB n) (NB n)))
            ∧ Tendsto (fun n => 2560 * (Q n : ℝ) * (k n : ℝ)
                / ((MB n : ℝ) * (2 * Real.pi / (50 / (Q n : ℝ))) - (MA n : ℝ) * (2 * Real.pi / (50
                    / (Q n : ℝ)))))
              atTop (𝓝 (2 * 2))
            ∧ Tendsto (fun n => 3200 * (Q n : ℝ) * (k n : ℝ)
                / ((movReading ((Q n : ℝ) * (k n : ℝ)) ((NB n : ℝ) * (2 * Real.pi / (16 / (Q n :
                    ℝ)))) (-(27 / 2))
                  - movReading ((Q n : ℝ) * (k n : ℝ)) ((NA n : ℝ) * (2 * Real.pi / (16 / (Q n :
                      ℝ)))) (-12)) / 4))
              atTop (𝓝 (2 * 2)))) :=
  ⟨fun {L} [NeZero L] {_ _} hk hQ hL =>
    ⟨torus_family_triangle_robust hk hQ hL,
    hexaMuL_placedStartSet_pos hk hQ hL,
    torus_out_back_meeting_operationalEvent hk hQ hL,
    torus_family_six_triangles_one_flow hk hQ hL,
    torus_family_counts_readings hk hQ hL,
    torus_two_groups_read_limiting_speed hk hQ hL,
    torus_meeting_record_stops_timer hk hQ hL,
    torus_two_groups_read_same_pair hk hQ hL,
    torus_family_record_at_cone_rate hk hQ hL,
    torus_two_groups_read_transverse_pair hk hQ hL,
    torus_confined_messenger_record hk hQ hL,
    torus_record_and_two_groups_open_starts hk hQ hL,
    torus_record_stops_clock hk hQ hL,
    torus_metric_and_speed_one_arena hk hQ hL,
    torus_family_axis_cone,
    torus_family_round_cone,
    tickClock_six_pointers_error_grows⟩,
  torus_two_groups_family_tendsto,
  torus_one_arena_rates_tendsto⟩

end CSD.RecordLayer

end
