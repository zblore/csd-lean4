# Plans for the outstanding tasks of "Unified records, quantum measurement and emergent spacetime"

Written 2026-11-19 at the author's request ("plans in place for all the outstanding tasks at
a minimum"). The plan of twelve tasks is the author's, of 2026-11-18; its obligations are
UO-17, UO-19, UO-25 and UO-26 of [`unified-record-spacetime-plan.md`](unified-record-spacetime-plan.md).
This note says, for each task that is not finished, what is in hand, the theorems that are
to be proved in order, where a decision of the author is needed, and where the honest
outcome may be an obstruction. It claims nothing. A theorem named here in italics does not
exist; a name in code type does.

Prices are the usual letters and are not estimates of time.

## 0. Where the plan stands

| Task | State | Register |
|---|---|---|
| 1. Tick counts as recorded facts | done | UD-208 |
| 2. A preparation of non-zero measure | done, counts not named | UD-213 to UD-215, UD-218, UD-219 |
| 3. Macroscopic projection | projection and the radar's cell done; stability owed | UD-223, UD-225 |
| 4. Causal bridge | four bricks (BACKLOG #442); the demonstrated influence moved to the caused return | UD-239, UD-248 to UD-250 |
| 5. Recursive physical apparatus | started (BACKLOG #440): the obstruction for a pointer-held record, the controlled step of UA-20, the order of two displays | UD-227, UD-233, UD-241 |
| 6. Born bridge or obstruction | the mean tick count (BACKLOG #441); its parts (b) and (c) withdrawn by the author | UD-228, UD-229 |
| 7. Dynamical Born selection | not started; exploratory | UO-20 |
| 8. Packets in `d` dimensions | done for `μ > 0` and a flat window; clock and `μ = 0` owed | UD-209, UD-210, UD-217, UD-220 to UD-222 |
| 9. Detectors and the cone in `d` dimensions | nine bricks (BACKLOG #297); an instance where the cone bound binds is owed | UD-230, UD-231, UD-234, UD-242 to UD-247 |
| 10. `2 + 1` radar | not started | — |
| 11. `3 + 1` radar | not started | UO-17 |
| 12. Capstone | not started | UO-19 |
| The caused return (choice (c)) | items (1) and (2) done for a transponder at rest, with level energies `E₀`, `E₁`; item (3) in part, with one instance (`E₀ = E₁`) | UA-19, UD-211, UD-212, UD-216, UD-224, UD-226, UD-236, UD-240, UD-251 to UD-308; UA-21, UA-22 |

Safeguards of the plan, which every item below keeps: a record event is not a persistent
register; conditioning on a history is not an interaction; positive measure in a fibre is
not positive measure in the arena; the Born weights of a `globalBasin` are not the
probabilities of a threshold click; a causal order read off an assumed graph does not derive
the graph; the length of a causal chain is not a Lorentzian metric; Posit 11 remains; an
operational time does not derive the flow parameter; a conditional theorem that compiles
does not discharge a posit.

## 1. Task 3 — the macroscopic projection: what is left

In hand: `TickReadout.tickMacro`, `TickReadout.compatibleSet_eq_preimage_singleton`,
`csd_radar_macrostate`. The author's five requirements and their state:

1. Measurability — done (`TickReadout.measurable_tickCode`).
2. Factorisation of the record events — done (`TickReadout.countEvent_eq_preimage`).
3. Record probabilities under the pushforward — done 2026-11-19:
   `TickReadout.map_tickMacro_singleton`, the pushed-forward measure of a string is the arena
   measure of the history's compatible region.
4. A quantitative stability statement — owed. **Corrected 2026-11-19**: the first plan
   (the count is a function of the history, so the string is constant on the start set) is
   not available. A gated history fixes the count only within
   `3 v (t_b − t_a) + 7/2` ticks (`IsGatedHistory.exists_count`): between the end of the
   swing and the closing of the gate the pointer drifts at a bounded rate, not a known one.
   Two starts with the same history can have different counts. What can be proved:
   * A count is bounded by the run's duration — done 2026-11-19 for any history:
     `HasTicks.mul_le`, `IsTickCount.le_div` (`n d ≤ K T`). For the radar — done 2026-11-19
     (`RecordLayer/PointerCountCap.lean`, UD-232): `wallCount_le`, a count at `T` is at most
     `12 max(|g_A|, |g_B|) T` from every start.
   * One history's share — done 2026-11-19: `wall_exists_history_measure_ge`, for any set `S`
     of starts there are five counts at most `B` whose history's compatible region holds at
     least `1 / (B + 1)^5` of the measure of `S`. That those counts satisfy
     `RadarCountBounds` on the start set of UD-219 — done 2026-11-19
     (`RecordLayer/RadarHistoryShare.lean`, UD-237): `csd_radar_history_share`, by
     uniqueness of a count. Owed: the reading windows in `t ≥ 0`; the start set's measure.
   * A sharper history that does fix the count (the drift's rate known between `t_a` and
     `t_b`) would give constancy; whether the family's runs have it is to be examined, not
     assumed. (M–L)
   * Stability under the flow, in the sense of `RecordLayer/MacrostateStability.lean`
     (`recordMacro_sigmaShift`): by `fiveCoupledFlow_shiftPenta` turning a pointer's
     starting angle turns its angle at every time, so its count can change; no stability
     under that turn is to be claimed. A reading is fixed during its window (UA-18 (e)),
     and that is the statement available. (M)
5. Dependence on a declared context — done by construction: the family of readings is an
   argument of `TickReadout.tickMacro`.

The cell does split in general; the statements are about a finite set of cells.

## 2. Task 4 — the causal bridge

Target: a module for the radar's causal relations (the plan's `UnifiedRadarCausalBridge`).
Reuse: `CV/RecordCausalOrder.lean` (`RecordEvent`, `CausalPrecedes`,
`isPartialOrder_causalPrecedes`), `CV/RecordInfluence.lean` (`Influences`, `Spacelike`,
`not_influences_of_spacelike`), `CV/CausalDistance.lean` (`causalDist`),
`RecordLayer/UnifiedCausalOrder.lean` (the cone bound for the coupled generators).

**Decided 2026-11-19 (the author): the events keep their real flow times; the graph relation
is stated for them directly, with no map to whole periods.** First brick done 2026-11-19
(`RecordLayer/FlowEventCone.lean`, UD-239, BACKLOG #442): `FlowEvent`, `HopSeparated`,
`FlowEvent.PermittedWithin`, `FlowEvent.kick_response_le`. `RecordEvent` (whole periods) is
not used for the radar.
Second brick done 2026-11-20 (`RecordLayer/UnifiedRadarEvents.lean`, UD-248): the five
readings as `FlowEvent`s on the ring (`radarEvent`), the order of their window openings
(`radarEventTime_le`), the far-wall readings permitted to each other
(`radarEvent_permitted_farWall`), the emission `d` hops from the relay
(`radar_emission_hopSeparated_relay`). **The time of an event is its window's opening, not
its end as item 1 below says**: with the ends the emission would not precede the relay.
Third brick done 2026-11-20 (`RecordLayer/UnifiedRadarEventMacrostate.lean`, UD-249):
`csd_radar_macrostate_events`, the plan's *radar_macrostate_causal*: the five events are the
five coordinates of the macrostate of Task 3.
Fourth brick done 2026-11-23 (`RecordLayer/UnifiedMessengerInfluence.lean`, UD-250):
`messenger_influence_eq`, `messenger_influence_dwell`. **Item 2 below is not met as written**:
what is proved is a difference of displacements, and by hand arithmetic the effect in the
family is about `2.4 · 10⁻⁵` of a turn, so no count is expected to differ. The relay's
count is the clock's count at a flow time fixed by the kinematics.
**Decided 2026-11-23 (the author): *relay_count_depends_on_messenger* is retired.** A reading
in a window fixed in flow time leans on the flow parameter, which is not a record (UA-7). A
demonstrated influence is a record that the messenger's arrival causes: the caused return
(§9, BACKLOG #437). Item 2 below is kept as written, as the record of what was asked.

The three notions the author asks to be kept apart, and what is to be proved for each:

1. *Permitted by the graph.* *radarEvent*: each of the five readings as a `RecordEvent`: the
   region is the set of sites its gate reads at the window, the time is the window's end.
   *radarEvents_causalPrecedes*: emission precedes relay precedes return, and the two
   meeting readings are related as the graph allows, from the gate times of UD-196 and the
   hop of the chain. This is a statement about the graph and the times; it derives neither.
   (M)
2. *Demonstrated under a non-zero coupling.* The corpus shows a remote kick is felt only at
   distance one (UD-82, UD-83). For the radar the demonstration is the experiment itself:
   *relay_count_depends_on_messenger*: with the messenger removed (its amplitude set to
   zero in the prepared ray) the relay reading's count differs from the count with it, by
   the gated history. That is influence carried by the flow over the whole chain. (M–L;
   needs the histories without a messenger, which is a new but simpler run)
3. *The order of the flow parameter.* *radar_windows_ordered*: the reading windows are
   ordered in flow time. Stated separately so that it is not mistaken for (1) or (2). (S)

Then *radar_macrostate_causal*: the five events of (1) are the five coordinates of the
macrostate of Task 3. (S)

Not to be done: assigning an interval to a pair of records. `causalDist` counts links; it
is not a metric and the bridge does not make it one.

Possible failure: (2) may only be provable as "the two runs differ by at least so much in
displacement", not as a difference of counts, if the margins do not separate them.

## 3. Task 5 — a record that controls a second apparatus

The obstacle is already a theorem. On every arena built so far no pointer's moving angle is
in the energy, so the flow commutes with turning a pointer
(`hamiltonianFlow_stepEnergy_shiftMoving`, `clockMessengerFlow_shiftPointers`; UO-24,
UD-106, UD-107). A second apparatus therefore cannot depend on what a pointer displays.

**Recommended by the charter (2026-11-19, on the author's "recommend CSD aligned
solutions"; the author has not yet confirmed it).** In CSD a record is the ontic selection
in the fibre: here, a pointer's moving angle having crossed its arcs. A carrier's level is
part of the base ray and is not a record. So "information established by one apparatus
controls a subsequent interaction" means that a pointer's moving angle enters the energy
of what follows. That is UO-24 and Route C below. It is the faithful reading; it is also a
term of a new kind, so it needs the author's word and a clause before any theorem.

Three routes:

* **Route B: the obstruction on the five-pointer arena — done 2026-11-19.**
  `fiveCoupledFlow_shiftPenta` (`LF4/PentaPointerInert.lean`, UD-227): the flow commutes
  with turning each of the five pointers, so nothing on the arena of UA-18 depends on a
  record held by a pointer.
* **Route C: a pointer whose moving angle acts back (UO-24).** The faithful route. Plan:
  a clause for a step whose observable is multiplied by a profile of an earlier pointer's
  moving angle; *controlledStepFlow* solved as a skew product in the other order (the
  earlier pointer first); a two-stage run in which the second pointer ticks only when the
  first has displayed; the two facts as a record history with `HistoryPreparation.appendFact`.
  The symplectic form and Liouville's theorem are not at risk (the energy is still a
  function on the same arena); what changes is that the earlier pointer's conserved angle
  is no longer conserved. (L)
* **Route A: carrier-mediated succession.** The transponder of UA-19: the contact term
  changes its level, and a pointer gated by the projector on the second level ticks only
  after. This is two apparatus reading one carrier in turn. It is to be stated as
  succession through the carrier and not as record control. (L; shares its hard step with
  the caused return)

Route C's first theorem is done (2026-11-19, `LF4/ControlledStep.lean`, UD-233):
`hamiltonianFlow_controlledEnergy_of_lift_eq_zero`, `controlled_pointer_fixed_of_window_eq_zero`,
`map_hamiltonianFlow_controlledEnergy`. The order of the two displays is done (2026-11-19,
`RecordLayer/ControlledOrder.lean`, UD-241): `controlled_display_after_first`, the first
half of the theorem named below. Next: the two-stage run as records. The first
pointer's tick record on its own arena is in hand (UD-58 onward); wanted is
*controlled_second_ticks_after_first*: with the window `b` supported in the displaying arc,
the second pointer has no tick before the first pointer's first display, and has one after
the first has stayed displayed for long enough; then the two facts as a record history.

Route C's term is admitted as UA-20 of the contract (2026-11-19, on "Continue all of
them"; to be struck if that was not meant). Its first theorem is the controlled step's
flow, an instance of `hamiltonianFlow_stepEnergy` once the observable `b(θ₁) K` is shown
smooth on the arena with one pointer.

## 4. Task 6 — the Born bridge or its obstruction

What must not be confused: `globalBasin` events carry Born weights for a supplied rate field
(`RecordLayer/GlobalBasin.lean`); a threshold click of a drift coupling does not
(`RecordLayer/DiracPointerClick.lean`, gate A, UD-50 to UD-52).

For the tick records of Task 1 the quantity is, for a prepared carrier ray `ψ` and the
pointer angles distributed by Haar measure in a declared set, the probability that pointer
`i` shows the count `N` at `T`.

1. The exact law of a count — done 2026-11-19 for a pointer that only advances:
   `isTickCount_pointer` (the count is the number of integers `k` with `rep q ≤ 1/6 + k` and
   `1/3 + k < rep q + D(T)`), and `integral_card_tickIndices_pointer` (its mean over the
   starting angle is `D(T) − 1/6`). **This changes the expected conclusion.** The click
   probability saturates because it asks only whether the count is at least one; the mean
   count does not saturate. It is linear in the displacement with a dead zone of one gap.
2. *pointer_displacement_monotone*: for a pointer coupled to a positive observable `G` with a
   strength of one sign, on the fibre where the profile vanishes, the displacement is
   `2 |z| ∫₀ᵀ ⟨G⟩` along the free orbit: continuous, non-decreasing, zero at zero. From the
   flow's formula (`pentaRun_fibre`) and `0 ≤ ⟨G⟩`. (M)
3. *mean_tick_count_eq*: with 1 and 2, the mean count is `2 |z| ∫₀ᵀ ⟨G⟩ − 1/6`. For a
   projector `G = Π_i` and a preparation whose weight `w = ⟨Π_i⟩` is constant over the
   window, that is `2 |z| w T − 1/6`: the mean tick rate is the Born weight, within
   `1/(6 · 2|z| T)` in relative terms. This is the conditional bridge, and its assumptions
   are: a positive observable; a stationary weight; the pointer's start uniform; the fibre
   where the profile vanishes. (M)
4. What is to be stated beside it, so that it is not over-read:
   * the count's distribution is two adjacent values, and a single run's count is not the
     weight;
   * for a weight that varies over the window the mean count is the accumulated weight,
     which is not `|⟨i|ψ⟩|²` at any one time (*mean_tick_count_not_instantaneous*, by two
     preparations with the same weight at `T` and different accumulations);
   * the click law of UD-50 is the statement about `count ≥ 1` and saturates: both are
     true;
   * this is not the cell law. Posit 1 asks that the *rates* that allocate cells are
     generators; here a rate is `2 |z| ⟨G⟩`, a moment-map coordinate by construction of the
     coupling. UO-20 is unchanged. (M)

**Author's instruction, 2026-11-19.** The Born weight is already proven
(`csd_nstep_born`, `RecordLayer/NStepChain.lean`; the `globalBasin` weights) and is not to
be re-derived. Items 2 and 3 as written build a weight from a pointer's displacement, which
is that re-derivation. They are withdrawn until restated as a relation between the tick
statistic of item 1 and the weights those theorems already give. Item 1 stands as the law
of a count given a displacement.

Acceptance as the author wrote it: a conditional bridge with every assumption stated, or an
obstruction. After item 1 the expectation is a conditional bridge for the mean count of
a pointer coupled to a projector, with the obstructions of item 4 stated beside it.

## 5. Task 7 — dynamical Born selection (UO-20), exploratory

In hand: `torusGenerated_eq_momentMap` (generation forces the moment map),
`rate_field_not_forced_by_torus_symmetry` (invariance does not). Open: whether the
interaction that writes a record forces `IsTorusGenerated`.

Plan, each step ending in a theorem or a counterexample:

1. *drift_rate_field*: the rate field that the drift coupling of UA-5 defines (the pointer's
   rate as a function of the base point) and whether it is generated in the sense of
   `IsGeneratedRateField`. For a projector `Π` the rate is `2 g ⟨Π⟩`, which is the moment
   map coordinate of the phase rotation generated by `Π`: so the *rate* is torus-generated
   while the *click probability* is not Born (Task 6). State both. (M)
2. *selection_or_no_go*: either the generator condition follows for every coupling of the
   form "profile times a Hermitian observable", or a coupling of that form with a rate
   field that is not generated. (M–L)
3. If neither closes: the physical assumption that is needed, named, with a proof that
   without it the conclusion fails (the necessity the author asks for).

This must not block workstream S, and nothing in §§6 to 8 depends on it.

## 6. Task 8 — what is left of packets

* The two-level clock, first part — done 2026-11-19 (`CV/DiracClockPacketD.lean`, UD-235):
  `levelCoherenceD_rate`, `hasDerivAt_devicePacketD`, `deviceCoherenceD_devicePacketD`. Left:
  *levelClockRateD_dilation* (the splitting at `k₀` against the rest splitting over the
  Lorentz factor of `groupVelD`), the error from the window's width, the normalised device.
* The two-level clock, second part — done 2026-11-19 (`CV/DiracClockDilationD.lean`, UD-238):
  `levelClockRateD_dilation`, `sq_div_latticeED`, `levelCoherenceD_rate_width`. Left: the
  lattice term `(Σ s_i⁴)/((2J)² E²)` against a spacing; the normalised device.
* **The two-level clock on a packet.** The carrier with two levels of different mass on the
  torus: `deviceHam` with the `d`-dimensional Hamiltonian in each block; the clock overlap
  rotating at the difference of the two bands' energies at the centre of the window, as
  `clockOverlap_rate` on the ring. *deviceHamD*, *clockOverlapD_rate*. (M)
* **`μ = 0`.** The energy is `|s|`, not differentiable at `s = 0`, and the `1/μ` bounds of
  UD-209 and UD-221 do not apply. For a window that stays away from zero momentum
  (`|s| ≥ s₀ > 0` on the window) the same proofs go through with `s₀` in place of `μ`:
  *abs_groupVelD_sub_le_massless*, *re_spinOverlapD_succ_ge_massless* (the spinor norm is
  `2 E²` and the alignment defect is `(2π |J| / (L s₀))²`). The ring's
  `dirac_massless_limit` is the template. Nothing is to be claimed for a window containing
  zero momentum. (M)
* **A family of lattices.** Done 2026-11-19 for the drift rate:
  `tendsto_two_pi_div_mul_windowStepErrD`. A limit of the whole bound, with the window
  re-chosen at each `L`, is not stated.

## 7. Task 9 — detectors and the cone on the torus

In hand: `RecordLayer/ChainCone.lean` (`SiteSupp`, `grow`, `growIter`,
`norm_commutator_chain_le`, `chain_record_kick_order`) for ring sites;
`RecordLayer/UnifiedCausalOrder.lean` for the coupled generators; `regionWeightD` and the
moving box for the torus.

Items 1 and 2 are done (2026-11-19, `RecordLayer/GraphCone.lean`, UD-230):
`norm_commutator_graph_le`, `hopsG_latticeDiracHam`, `norm_commutator_latticeDirac_le`. The
ring's theorems were not re-proved from the general ones; `HopsOne.hopsG` and `coe_growIter`
show they are the ring's case.

Items 3 and 4 are done in part (2026-11-19, `RecordLayer/GraphDetector.lean`, UD-231):
`graphDetector_not_displayed`, `torusDetector_not_displayed` (no display before the growth
reaches the carrier), `graphDetector_displayed` (display from a hypothesis on the occupancy).
The packet's box weight is joined to the arena's observable (2026-11-19,
`RecordLayer/TorusDetector.lean`, UD-234): `arenaObs_siteSetProj_packetD`,
`torusDetector_displayed_flatPacket`. Arrival and display in one run, and a `TickReadout` for
the arena, are done in conditional form (2026-11-20, `RecordLayer/TorusArrival.lean`, UD-242):
`torusDetector_arrival_flatPacket`, `arenaReadout`, `graphDetector_arrival_records`. An
instance with numbers is done (2026-11-20, `RecordLayer/TorusArrivalInstance.lean`, UD-243):
`torusDetector_arrival_instance`, two dimensions, `L = 8M`, `M ≥ 4·10⁶`. The pointer's
profile and the Clifford family are exhibited (2026-11-20,
`RecordLayer/TorusArrivalExhibit.lean`, UD-244): `torusDetector_arrival_exhibited`. A
detector given in advance is done (2026-11-20, `RecordLayer/TorusArrivalBox.lean`, UD-245):
`torusDetector_arrival_box`, the fixed box of arcs `arrivalBox`. On every fibre the detector
is not displayed before `4M/9` (2026-11-20, `RecordLayer/TorusRateBound.lean`, UD-246), by
the pointer's rate. The bound against the graph distance holds for a packet with a term for
its tail (2026-11-20, `RecordLayer/GraphConeTail.lean`, UD-247):
`torusDetector_not_displayed_flatPacket_tail`. Left: an instance with a pointer fast against
the transit time, in which that bound and the display hold in one statement.

1. **The cone for any nearest-neighbour graph.** *SiteSuppG*, *growG*, *growIterG* for a site
   map into any finite type with an adjacency relation, and *norm_commutator_graph_le* with
   the same factorial bound. The ring's statements become instances (rule of two); the
   existing names are kept as corollaries, not duplicated. (M)
2. **The torus instance.** Adjacency "differ by one on one axis"; `latticeDiracHam` hops one
   (`latticeDiracHam_apply_eq_zero`). *latticeDiracHam_cone*. (S after 1)
3. **A region detector on the torus as a tick readout.** A pointer coupled to the projector
   on a box of sites; its record through `TickReadout` (Task 1's interface), so that it
   enters the record histories with no new semantics. *boxDetector_record*: the pointer
   displays once the packet's box (UD-221) has been inside the detector's box for long
   enough, and not before it arrives, with the times from the group velocity. (M–L)
4. **Record timing against the cone.** *boxDetector_not_before_cone*: no record before the
   graph distance over the hop rate allows. (M)

Acceptance: a two-dimensional carrier and detector whose record is a `RecordedFact`.

## 8. Tasks 10 and 11 — radar in `2 + 1` and `3 + 1`

Decided by the author (2026-11-18): M7 is marked on the three statements S1 to S3 of
[`unified-m7-feasibility.md`](unified-m7-feasibility.md); the moving group's chart needs the
caused return (§9).

Order, following the note's §8, with what each needs:

1. **Clocks on the torus**, at rest and moving in any direction: Task 8's clock on a packet
   and the tick readout. (M–L)
2. **Box gates for two carriers separating at an angle.** The coincidence of two moving
   boxes; open while they overlap, closed after. *boxGate_open*, *boxGate_closed*, with the
   weights from UD-221 for each carrier. This is the note's second risk and the first
   place a real obstruction could appear. (M)
3. **S2: a moving observer's count is its proper time**, for motion in any direction.
   Reuse `properTime_worldline`. (M)
4. **S1: a resting group's chart in `2 + 1`** (three observers) and `3 + 1` (four): `d + 1`
   messengers from one place, each observer's count at arrival, `trilateration_stable`.
   This is Task 10's and Task 11's first conjunct for a resting group. (M each)
5. **The mirror of one axis and the wall in four components**, then **S3: a moving
   observer's radar from a wall** with `radar_boostD`. (M, M)
6. **`m` pointers and `m` carriers on one arena**, and the open set of angles for them. (M–L)
7. **The moving group's chart from records** — only after §9 gives a return from a point
   event. Then the author's Task 11 conjuncts: a common event reconstructed, two groups
   with Lorentz-related coordinates, their intervals, a scaling family, and the anisotropy
   of UD-207 kept explicit. (L)

UO-17 is to be closed only with item 7 and an independent audit, as the author wrote.
Items 1 to 6 give Task 10 and Task 11 for what records give on the frozen arena.

## 9. The caused return (UO-26), items (2) to (5)

In hand: `transponder_launch_le_coincidence` (nothing before the meeting),
`Matrix.norm_exp_neg_I_add_sub_mul_sub_duhamelFirst_le_orbit` (first order, remainder small
before the meeting).

1. *coincidence_weight_of_boxes*: for a product of two packets, `‖P e^{−isH₀} X‖` is at most
   the square root of the weight of each packet outside its box plus an indicator that the
   two boxes are within the gate's relation. So the integrand of item (1) is zero until the
   boxes meet, up to the tails of UD-221. This makes "before the meeting" a statement
   about times. (M)
   Done in part 2026-11-19 (`RecordLayer/CoincidenceBoxes.lean`, UD-236):
   `sum_norm_sq_coincProj_mulVec_prod_le`, the bound at one time for one product vector, with
   the tails as `regionWeightD` of the complements on tori. The composite's free orbit of
   a product is the product of orbits — done 2026-11-19 (`RecordLayer/CoincidenceOrbit.lean`,
   UD-240): `sum_norm_sq_coincProj_freeOrbit_prod_le`. The passage under the integral and
   the moving boxes are done (2026-11-23, `RecordLayer/TransponderLaunchState.lean`, UD-251):
   `transponder_launch_vec_le`, `transponder_launch_flatPacket_le`. A transponder at rest
   meets its hypotheses (2026-11-23, `RecordLayer/TransponderAtRest.lean`, UD-252):
   `transponder_launch_flatPacket_resting_le`. Item 1 is done.
2. *launch_first_order*: the first-order term for the contact term and a product of
   packets, evaluated: its norm squared is `g²` times the square of the time the boxes
   overlap times the overlap weight, to leading order, with the remainder of UD-216. This
   is item (2): a signal does leave, with its weight. (M–L)
   Done in part 2026-11-23 (`RecordLayer/TransponderFirstOrder.lean`, UD-253):
   `transponder_first_order`, `transponder_launch_ge`, for contact from the flow time `0`
   and a transponder whose two levels have the same Hamiltonian, as a statement about a
   matrix `X`. "Apart, then in contact" in one run is done (2026-11-23,
   `RecordLayer/TransponderMeeting.lean`, UD-254): `transponder_launch_meeting_ge`, the
   leading term `|g| (t − t₁)` for every `0 ≤ t₁ ≤ t`. The integrals are bounded for the
   flat packet and a transponder at rest (2026-11-23,
   `RecordLayer/TransponderMeetingPacket.lean`, UD-255):
   `transponder_launch_flatPacket_meeting_ge`. The same bound for the part in the second
   level (2026-11-23, `RecordLayer/TransponderSecondLevel.lean`, UD-256):
   `transponder_second_level_flatPacket_meeting_ge`. Item 2 is done to first order, with an
   instance in numbers (2026-11-23, `RecordLayer/TransponderInstance.lean`, UD-257):
   `transponder_second_level_instance`, amplitude at least `(3/100) |g| M` for
   `|g| M ≤ 1/100`. Left: levels of different energy.
   Beyond first order (2026-11-23, `RecordLayer/TransponderRabi.lean`, UD-258):
   `transponder_rabi_flatPacket_ge`, amplitude at least `|sin (g t)| − |g| √(tail) t` while
   wholly in contact from the flow time `0`. This is the two-level estimate item 4 below
   names as its first route.
   For a run that starts apart (2026-11-24, `RecordLayer/TransponderRabiMeeting.lean`,
   UD-259): `transponder_rabi_flatPacket_meeting_ge`, amplitude at least
   `|sin (g (t − t₂))|` less `|g|` times the tails and the time of partial contact. Left: a
   geometry in which that time is short against the dwell.
   Levels of different energy, in contact from the flow time `0` (2026-11-25,
   `RecordLayer/TransponderDetuned.lean`, UD-262): `transponder_detuned_flatPacket`, the
   amplitude is `(|g|/Ω) |sin (Ω t)|` within the tail term, `Ω² = g² + ((E₁ − E₀)/2)²`,
   so the detuning caps it at `|g|/Ω`. The run that starts apart (2026-11-25,
   `RecordLayer/TransponderDetunedMeeting.lean`, UD-263):
   `transponder_detuned_flatPacket_meeting`, two-sided, and `transponder_meeting_record`
   is restated on it. Left: an instance for `E₀ ≠ E₁`.
3. *launch_place_and_time*: the launched part is supported, up to tails, in the box where
   the meeting took place and is launched during the overlap. Its later motion is the free
   motion of the second level, at that level's group velocity. (M)
   The place is done, exactly, for a transponder that does not hop (2026-11-25,
   `RecordLayer/TransponderPlace.lean`, UD-264): `transponder_site_conserved`. The same
   theorem is an obstruction: such a transponder's second level never leaves
   (`transponder_distant_reading_idle`), so the "later motion" needs a band for the second
   level. That band and the transponder's window of momenta are the author's choice
   (UA-19 (a), (d)) and need a clause; with them the level swap does not commute with the
   transponder's Hamiltonian, and items 1 and 2 have to be redone for the new energy.
   The clause is UA-21 (2026-11-26). Its free motion and item 1 are done
   (`RecordLayer/TransponderBand.lean`, UD-265): `transponder_band_swapped_moves`,
   `transponder_band_launch_le`. Next, in order: (a) *band_launch_first_order*, the
   first-order term while wholly in contact, as an integral over launch times of the
   packet moved by the time since its launch; (b) *band_launch_weight_ge*, its norm from
   below when the detunings `(E(k) − E₀)/2` over the window are small against the inverse
   of the time of contact; (c) *band_launch_in_region*, its weight outside a region that
   holds the moving box for every launch time; (d) the reading by a pointer on that
   region, with the control of UD-264's kind.
   Step (a) is replaced (2026-11-26, `RecordLayer/TransponderBandRabi.lean`, UD-266): with
   the swap ungated each mode turns exactly, `exp_bandContact_mulVec_inLevel_zero`. Now
   owed in its place: (a') the gated term against the ungated one for this transponder,
   the error being the weight of the reference orbit outside contact; (b') the weight of
   the launched sum from the modes' orthogonality, with `(g/Ω_m)² sin² (Ω_m s)` bounded
   below over the window.
   (a') is done as a comparison (2026-11-26, `RecordLayer/TransponderBandGate.lean`,
   UD-267): `norm_exp_gated_sub_ungated_mul_le`, for any transponder Hamiltonian. Owed
   to evaluate it: (a'') the ungated orbit of a product as the product of the
   messenger's free orbit and the transponder's solved orbit; (a''') the weight of the
   transponder's solved orbit outside a box, where the amplitudes are modulated mode by
   mode and the flat-packet tail does not apply as it stands.
   (a''') is met for a short contact without modes (2026-11-26,
   `RecordLayer/TransponderBandFlat.lean`, UD-268): the banded transponder is the
   two-level one within `(|g|/Ω) ‖(H₁ − E 1) χ‖ s`, and (a'') is
   `sum_norm_sq_exp_compositeH_sub_prod` with `exp_compositeH_mulVec_prod`. Next: join
   them under UD-267's integral for the flat messenger packet (the reference orbit is
   UD-262's, so UD-263's bounds are the model); then `‖(H₁ − E 1) χ‖` for a flat packet
   from the window's energies; then the free motion after the contact.
   The join is done for an abstract messenger (2026-11-26,
   `RecordLayer/TransponderBandContact.lean`, UD-269):
   `transponder_band_contact_second_level`. Next, against R1 to R7 of the contract's
   §9.4: (i) the flat Dirac packet and its moving box for the hypotheses on the
   messenger, and `‖(H₁ − E 1) χ‖` from the window; (ii) the run that starts apart, in
   two stages; (iii) after the contact, the launched part as `χ` in the second level
   within `κ t`, then `transponder_band_swapped_moves` to a receiver's region (R1, R5);
   (iv) the receiver's pointer, with both controls (R2 to R4, R7).
   A second route, UA-22 (2026-11-26): the record of the meeting releases a carrier.
   In order: (α) on the one-pointer arena, the Hamiltonian flow of
   `coupledEnergy + c · controlObs` for an observable commuting with the other two
   matrices, at points where its expectation vanishes: the earlier flow times
   `e^{−i c B(t) K}`; (β) the return carrier at rest before the event pointer's window
   and a free packet with the clock `c B(t)` after; (γ) its arrival record at a
   detector at a distance from UD-242 to UD-245, with the control "no meeting, no
   display, no return"; (δ) a bound off `⟨K⟩ = 0`.
   Sized on 2026-11-26 by reading `LF4/ArenaCoupledFlow.lean`: (α) follows the pattern of
   `hamiltonianFlow_coupledEnergy` (a field shown Hamiltonian, a closed-form curve shown
   to be its integral curve, uniqueness on the compact arena). Two parts are new. The
   field of `b(θ₁) · (−2⟨C⟩)`, which is `isHamiltonianVectorField_coupledTerm` with the
   other torus coordinate. And the crux: the derivative on `ℂℙᴺ` of
   `t ↦ U_M(t) U_C(c B(t)) • x`, a commuting pair with a clock that is not linear;
   `isMIntegralCurve_schrodingerUnitary_smul` is for one matrix and the clock `t`, and is
   proved in a chart. Size L. No obstruction found; nothing written.
   The crux is done (2026-11-26, `ProjectiveSpaceUnitaryCurve.lean`, UD-270):
   `hasMFDerivAt_unitaryCurve_smul`, for any curve of unitaries. Left for (α): the
   matrix derivative of `U_M(t) U_C(c B(t))`; that `⟨B⟩` and `⟨C⟩` do not see a
   commuting unitary; the field of `b(θ₁) · (−2⟨C⟩)`; the curve and uniqueness.
   (α) is done (2026-11-26, `LF4/ReleasedFlow.lean`, UD-271): `hamiltonianFlow_released`.
   Next is (β), in two parts. (β1) The composite: carriers `a` (messenger and
   transponder) and a return carrier `R`, `A = H_a ⊗ 1`, `B = P ⊗ 1`,
   `C = 1 ⊗ (H_R − Ē)`, reindexed to `Fin (N + 1)`; the commutations and `⟨C⟩ = 0` for a
   product ray with `⟨H_R⟩ = Ē`; the ray of the flow as the product of the earlier orbit
   of `a` and `exp(−iκ(t)(H_R − Ē))` on `R`. (β2) For `R` the flat Dirac packet: its
   weight in a region at the clock `κ(t)`, so at rest while `κ = 0` and in the moving
   box of UD-221 after. Then (γ), (δ) as listed.
   (β1) is done (2026-11-27, `RecordLayer/UnifiedReleasedCarrier.lean`, UD-272):
   `hamiltonianFlow_released_composite`. Next (β2): `K = H_R − Ē` for the lattice Dirac
   `H_R`, where `exp(−iκK)` is `exp(−iκH_R)` up to a phase that a ray does not see; a
   packet with `⟨H_R⟩ = Ē`; its weight in a set of sites at the clock `κ(t)`.
   (β2) is done (2026-11-27, `RecordLayer/UnifiedReleasedReturn.lean`, UD-273), with
   `Ē` the mean energy of whatever ray is prepared. Next (γ), in three parts. (γ1) The
   clock: `κ(t) = 0` while the pointer's angle stays where `b` vanishes, and
   `κ(t) ≥ c (t − t₀)` from a time `t₀` after which it stays where `b = 1`; both from
   the pointer's displacement, with UD-260's bounds for the meeting record. (γ2) The
   next pointer: `hamiltonianFlow_controlledEnergy` over this base, its displacement
   `g'(ψ₂) ∫ b(θ₁)(−2⟨1 ⊗ K⟩)`, which is zero here since `⟨K⟩ = 0`: so the pointer that
   releases does not itself record, and the arrival needs a detector pointer of its
   own. (γ3) That detector: a third pointer on the return carrier's sites, by the step
   theorem, with the counts of UD-242 and the control "no meeting, clock `0`, no
   arrival".
   (γ1) is done (2026-11-27, `RecordLayer/UnifiedReleasedClock.lean`, UD-274). For
   (γ3) the detector cannot be added by `hamiltonianFlow_stepEnergy` and read on a
   fibre where its profile vanishes without first knowing the base's flow with the
   release, which is UD-273; so (γ3) is: the step over that base on the fibres
   `h(χ₂) = 0`, the detector's displacement as `h'(χ₂) ∫ (−2⟨1 ⊗ Q⟩)` along UD-273's
   orbit, which by `arenaObs_return_packet_siteSet` is the packet's weight on the
   detector's sites at the clock; then the tick readout on the third torus.
   The first part of (γ3) is done (2026-11-27,
   `RecordLayer/UnifiedReleasedDetector.lean`, UD-275). Left: (γ3b) bounds on
   `returnDetectorShift` from the return carrier's occupancy of `Q` along the clock
   (at most `ε` while the clock is below `τ₁`, at least `q` while it is in
   `[τ₂, τ₃]`), with UD-274 for the clock; (γ3c) a tick readout on the detector's
   torus for the step arena and the counts as recorded facts, as UD-242 has them on
   the one-pointer arena; (γ3d) the same with the pointer that carries the release as
   a torus (`hamiltonianFlow_controlledEnergy`).
   (γ3b) is done (2026-11-27, `RecordLayer/UnifiedReleasedArrival.lean`, UD-276), with
   the clock named `returnClock`. For (γ3c): the detector's angle after the flow is
   `χ₁ + returnDetectorShift`, so a readout that ticks at a threshold `θ` on the third
   torus reads `0` while `ρ ε t₁ < θ` and at least `1` once `ρ q' (t − u₂) ≥ θ` and the
   displacement is below one turn (`ρ t < 1`); the control reads `0` throughout by
   UD-275. The readout must be put on the step arena `KSigma × KTorus`, where UD-242's
   is on `KSigma`.
   (γ3c) is done (2026-11-27, `RecordLayer/UnifiedReleasedRecord.lean`, UD-277). Left:
   (γ3d) the release pointer as a torus; (γ4) the event pointer's count along the same
   flow (`stepPointer false`, displacement `idxPointerShift`, by `isTickCount_pointer`)
   so that the meeting's record and the arrival's are one history; (γ5) an instance:
   the meeting-record instance of UD-261 for the earlier carriers, a flat Dirac packet
   for the return carrier with `arenaObs_return_packet_siteSet`, and numbers for the
   seven inequalities.
   (γ4) is done (2026-11-27, `RecordLayer/UnifiedReleasedHistory.lean`, UD-278). The
   instance (γ5) now has ten inequalities to meet together: three for the event's
   pointer, two for the window (`lo`, `hi`), two for the clock (`τ₂`, `τ₃`), three for
   the detector. Note `κ₀ t ≤ hi` with `κ₀ tₑ ≤ 2/3` and `tₑ ≤ t`: the window must stay
   open for the whole stretch from the display arc on, so `hi ≥ κ₀ t`.
   (γ5a) is done (2026-11-27, `RecordLayer/UnifiedReleasedBounds.lean`, UD-279). By
   hand, with UD-245's packet for both carriers (out of the box to `M/4`, in on
   `[M, 2M]`, tail `1/10`), return ring `M₂`, `T = M₂/c`: clock in
   `[c (u − 2M), c (u − M/4)]`; early stage to `t₁ = T/4 + M/4`, dwell on
   `[T + 2M, 2T + M/4]`; the detector needs `1.8 (T − 1.75M) ≥ 1.775 T + 0.025 M`, so
   `T ≥ 127 M`. E.g. `T = 160M`, `t₁ = 40M`, `u₂ = 162M`, `t = 320M`,
   `ρ = 1/(426.5 M)`, `κ₀ = 1/(400M)`, `δ = 1/16000`, `lo = 9/4000`, `hi = 4/5`. Left:
   (γ5b) a smooth periodic window, `0` on an arc and `1` on an arc, e.g.
   `smoothTransition` of an affine function of `cos (2π (x − x₀))` with the two
   plateaus from the monotonicity of `cos` on `[0, π]`; (γ5c) the occupancy bounds of
   UD-245 as lemmas (`≤ 1/10` to `M/4`, `≥ 9/10` on `[M, 2M]`, in `[0, 1]` always) for
   a carrier of the composite; (γ5d) the numbers. Open for the author: whether the
   event's pointer may be a gate that is not read, or the four-fact history must be
   instantiated (then a second pointer on the event, or a long-dwelling event
   carrier).
   (γ5b) is done (2026-11-27, `RecordLayer/ArcWindow.lean`, UD-280): `gateWindow`.
   With the numbers above `lo + hi = 9/4000 + 4/5 ≤ 1` holds.
   (γ5c) is done (2026-11-28, `RecordLayer/PacketOccupancy.lean`, UD-281):
   `arenaObs_siteSetProj_nonneg`, `arenaObs_siteSetProj_le_one` at every ray;
   `arenaObs_arrivalBox_le`, `le_arenaObs_arrivalBox` for the packet of UD-245.
   (γ5d) is done (2026-11-28, `RecordLayer/UnifiedReleasedInstance.lean`, UD-282), with
   one ring size `M` for both carriers, `c = 1/160`, `t₁ = 40M`, `u₂ = 162M`,
   `t = 320M`, rates `1/(400M)` and `2/(853M)`, the window above, and the control with
   `P = 0`. Left on this route: (γ3d) the release pointer as a torus; the event's own
   count in the instance (the author's open choice); R5, the time located; the
   instance on fibres of positive measure.
   (γ6), R5 in a first form, is done (2026-11-28,
   `RecordLayer/UnifiedReleasedLocated.lean`, UD-283): the return carrier is the fine
   packet of UD-108, margin `1/k`, tail `1/(100k)`, `n ≥ 100 k³`, `M k ≤ n²`,
   `c = 1`, gate rate `1/(6000 n²)`, detector rate `k/(10000 n²)`, reading time
   `3750 n²/k`; the readings are at `1250 n² (π/2 − 1/k)` and
   `2M + 1250 n² (π/2 + 4/k)`. Left of R5: (γ6b) an event carrier with a sharp
   arrival (the fine packet as the event carrier too), so that the event's time is
   resolved and can be late; then the readings as functions of it.
   (γ6b) is done (2026-11-29, `RecordLayer/UnifiedReleasedLate.lean`, UD-284): event
   carrier the fine packet of index `m`, `s₁ = 1250 m² (π/2 − 1/k)`, dwell
   `1250 m²/k`, gate rate `1/(7500 (m² + n²))`, detector rate
   `k/(13750 (m² + n²))`, reading time `5000 (m² + n²)/k`, `7 (m² + n²) ≤ 3 k n²`;
   the first reading uses the clock bound `c (u − s₁)` and not `c u`. Left of R5:
   (γ6c) an event moved inside one arena (a packet started at another site, or a
   window that delays the gate), so that two event times are one system.
   (γ6c) is done (2026-11-29, `RecordLayer/UnifiedReleasedShifted.lean`, UD-285): the
   event carrier starts on `finePacket m θ`, `0 ≤ θ ≤ 1250 m² (π/2 − 1/k)`, every
   time of UD-284 moved by `−θ`, the numbers reused from `releasedLate_gate`,
   `releasedLate_detector`, `releasedLate_times`. R5 is closed on one fibre.
   (γ7), the event pointer's fibres, is done (2026-11-29,
   `RecordLayer/UnifiedReleasedFibres.lean`, UD-286): `|f(φ)| · 1150000 k (m² + n²) < 1`,
   rate within 1%, occupancies `1/(50k)` and `1 − 1/(50k)`, shut stretch
   `m²/(150 k (m² + n²))`. Left: (γ7b) the detector off the fibre `χ₂ = 0`. It needs
   (1) the propagator of `u ↦ c · b(a(u)) · H_R + η Q` as the solution of a linear
   matrix equation with continuous coefficients, (2) its unitarity, (3) the Duhamel
   bound `‖U_η(t) − U_0(t)‖ ≤ |η| ‖Q‖ t`, (4) the identification of the arena flow of
   `hamiltonianFlow_stepEnergy` with it, as `hamiltonianFlow_released_detector` does
   at `η = 0`.
   R3 was reached without (γ7b) (2026-11-29, `RecordLayer/UnifiedReleasedOpen.lean`,
   UD-287): `hamiltonianFlow_stepEnergy` gives the added pointer's angle at every
   start, `continuous_integralFlow` gives continuity in the start, and the prepared
   start has displacement `≤ 1/100` and in `[9/25, 2/3]`, strictly inside `< 1/6` and
   `(1/3, 1)`. (γ7b) is still what a size for the open set and R2 need.
   (γ7b) is done in a first part without the propagator (2026-12-03, UD-307,
   `RecordLayer/UnifiedReleasedNotBefore.lean`): while the event pointer's angle is
   where the window vanishes, the energy on a fibre `χ₂` is the coupled energy of
   `H_a ⊗ 1 + 1 ⊗ η Q` (`releasedEnergy_eq_coupledEnergy_of_shut`), so
   `IsSymplectic.hamiltonianFlow_eq_of_eqOn_isOpen` gives the run from
   `hamiltonianFlow_coupledEnergy_reindex`, and `⟨Q⟩` is conserved by `η Q`. That the
   angle stays there on every fibre `φ` is `arenaObs_idem_idxCarrierU_le`, from the
   Duhamel bound on one vector. Left: (γ7c) the run after the window opens. There the
   return carrier obeys `i ψ' = (c b(a(u)) (H_R − E) + η Q) ψ` with `a(u)` whatever the
   flow makes it, and the event pointer's conserved angle moves at the rate
   `c b'(a) (−2⟨H_R − E⟩)`. Wanted: (1) the derivative of an expectation along the
   arena's flow (the Poisson bracket of `ProjectiveSpacePoissonBracket.lean` with a
   time-dependent observable), (2) from it the state bound of
   `Matrix.norm_exp_smul_apply_sub_le` for a generator with a continuous scalar
   coefficient, compared with the free state at the clock `∫ c b`, (3) a bound on the
   drift of the conserved angle from `|⟨H_R − E⟩| ≤ 2 |η| ‖[Q, H_R]‖ u`-type
   estimates. Then R2 up to the transit, and a size for R3. (γ7d) other rays and
   other angles of the event pointer.
   (γ7c) is done for R2 (2026-12-05, UD-308,
   `RecordLayer/UnifiedReleasedTransit.lean`), by (1) and a different (2): the
   derivative of an expectation along the arena's flow
   (`hasDerivAt_arenaObs_releasedFibre`), then the projector of the return carrier's
   free run at the clock `τ = ∫ c b` as an observable that changes in time. Its
   derivative in `τ` cancels the released term's commutator, so `G = 1 − ⟨|r_τ⟩⟨r_τ|⟩`
   changes only through `η Q`, at second order, and
   `⟨1 ⊗ Q⟩(t) ≤ (√G(0) + (1 + |η| t) √ε)²` (`arenaObs_detector_releasedFibre_le`). Step
   (3) was not needed: the window enters through `0 ≤ b ≤ 1` only, so the drift of the
   conserved angle is not bounded and not used. The price is `n ≥ 100 k⁹`. Left of
   (γ7c): a size for R3, which does need the event pointer's run after the window opens
   (a lower bound on the clock `τ`, so step (3) or a substitute).
   (γ8), R7 on one fibre, is done (2026-11-30,
   `RecordLayer/UnifiedReleasedReading.lean`, UD-288): clock in the event slot
   (`H_a ⊗ 1 + 1 ⊗ H_c`), pointer on `(1 ⊗ Y) ⊗ (1 − Q)`, `gated_pointer_count` of
   UD-147 applied to `stepShift`; `R = k/(250 S)`, `ρ = k/(1000 S)`, amplitude `1/4`,
   start angle `1/12`, `δ = 1/50` (control `3/50`), window
   `[1250 S (π/2 + 2/k) − θ, 1250 m² (π/2 − 1/k) + 1250 n² (3π/2 − 1/k) − θ]`.
   Left: (γ8b) the clock as a carrier at the receiver (UA-12's device with a
   coincidence gate, UA-18 (c)); (γ8c) the detector and the clock's pointer in one
   run, which needs a second step of `LF4/PointerStep.lean` over this arena; (γ8d)
   the reading on the open set of UD-287.
   (γ8b) is done in a first form (2026-11-30,
   `RecordLayer/UnifiedReleasedPlacedClock.lean`, UD-289): clock index
   `ZMod (K+1) × Fin 2`, Hamiltonian `1 ⊗ diag(0, R)`, on the site `H` of a ring of
   `2H` sites; gate `gateOpL` over `coincProj` for `farFromClock`; the count theorems
   made general in the gate (`released_obs_gated_count`). Left of (γ8b): a clock
   packet with a hop (then the gate needs the return packet's weight on arcs, not
   only on the far half), and a gate narrower than a quarter of the ring.
   (γ8d) is done (2026-11-30, `RecordLayer/UnifiedReleasedReadingOpen.lean`,
   UD-290), for the arena of UD-289 and not on the open set of UD-287, which is a
   set of starts of another arena: `stepTubeStarts` (the starts whose pointer's
   displacement stays within `η` of one run's over `[0, T]`, open by
   `IsCompact.eventually_forall_of_forall_eventually`), the travel bound
   `abs_stepShift_sub_le` from `|G| ≤ 2`, which for `placedGate` is its operator
   norm, and `step_gated_count_of_tube` over `gated_pointer_count`. The same three
   steps would serve any gate of operator norm at most `1`. Left: a size for the
   set (route (γ7b), the propagator off the fibre).
   (γ8c) is done (2026-11-30, `RecordLayer/UnifiedReleasedOneRun.lean`, UD-291):
   `twoStepFlow` on `TriSigma`, the step of `LF4/PointerStep.lean` over
   `stepEnergy H G₁ h₁` with `baseObs G₂`; `stepEnergy_add_smul_baseObs` turns the
   base flow of the second step into a one-pointer flow for `H + c G₂`, so
   `stepPointer_flow` gives the first added pointer at every start. The detector
   is the first added pointer (`isTickCount_pointer` takes any projection), the
   clock's pointer the second (`gated_pointer_count` wants the last factor). The
   prepared start's bounds are those of UD-287 and UD-290, through
   `twoStepInnerShift_of_lift_eq_zero`, `twoStepOuterShift_of_lift_eq_zero` and
   `returnDetectorShift_kronecker_add`. Left of R7: (γ8e) a count written by the
   arrival, i.e. a pointer that reads the clock's pointer when the detector's
   count changes. The present couplings read the carriers only, and by UD-106
   turning a pointer changes nothing else in the run, so (γ8e) needs a pointer's
   moving angle in the energy (the controlled step of UA-20,
   `LF4/ControlledStep.lean`, UD-233) or the composite carrier of UA-17.
   (γ8e) is done on the fibres (2026-11-30, `RecordLayer/UnifiedReleasedStamp.lean`,
   `LF4/EchoLiouville.lean`, UD-292): `stampFlow` is the step of
   `LF4/PointerStep.lean` over `stepEnergy H G₁ h₁` with the observable
   `windowObs K hw = w(χ₁) K`. Its base flows are not of the step form, so the
   measure hypothesis of `map_hamiltonianFlow_stepEnergy` is met by Liouville for
   the symplectic volume `echoVolume`, an instance of
   `IsSymplectic.map_hamiltonianFlow_topFormMeasure_wedgePow`. The stamp is a second
   counter of the clock (the quadrature `placedClockY`), stopped by the window; it
   does not read the clock's pointer of UD-291. At the prepared start
   `stampShift_released_sine` gives `gatedSineShift` with the gate
   `1 − w(1/12 + d(u))`, and the detector's bounds of UD-287 with
   `monotoneOn_stepShift` and `abs_stepShift_sub_le` put the window at `1` up to the
   first reading and at `0` from the second for the flow time `2500 (m² + n²)/k`.
   (γ8f) is done as an open set of starts (2026-12-01, UD-293), not by a
   perturbation bound: `stampArrivalStarts` and `stampZeroStarts` are restated in
   the detector's angle along the run of the whole arena, open by
   `isOpen_stampDetectorTube`; `stampArrivalStarts_counts` reads the two counts off
   the definition of `HasTicks`; `exists_mem_stampArrivalStarts` puts a fibre start
   in the set by the intermediate value theorem. No bound in `|h₃(ψ₂)|` and no size
   for the set; a perturbation estimate for the base flows of
   `H + G₁ h₁ + c w(χ₁) K` would give both and is not built.
   (γ8g) is done in its weaker form (2026-12-01, UD-294): `echoVolume` charges
   every nonempty open set (`isOpenPosMeasure_echoVolume`). The chart computation
   is `wedgePow_echoModelForm_echoBasis`, by the pullback of `fsModelForm_eq_comp`
   and the generic step `wedgePow_prodSum_areaForm_basis`
   (`Geometry/Manifold/WedgePowTorusStep.lean`) over
   `isWeightedPairTuple_prodTorusBasis`; open-positivity is the generic
   `isOpenPosMeasure_topFormMeasure`. With it `released_stamp_measure_pos` and its
   control. Left: (γ8h) `echoVolume` as a multiple of `μ_FS ⊗ vol ⊗ vol`, by the
   invariance argument of `arenaVolume_eq_smul_kMuL` one torus up, and its mass;
   this would put UD-294 and UD-291 under one measure.
   (γ8i), the narrow gate and the hopping clock, is done (2026-12-01, UD-295,
   `RecordLayer/UnifiedReleasedNarrowGate.lean`). The arc `aheadArc (K+1) (π/2) (14/k)`
   begins where the far half begins, so only the lower bound on the occupancy is new
   (`regionWeight_fine_arc`, from `regionWeight_ringPacket_le` on the arc's
   complement); the upper bounds come from the far half by
   `arenaObs_regionProj_mono`. `released_arc_shift_bounds` is
   `released_detector_late_shift_bounds` with `τ₃ = 1250 n² (π/2 + 13/k)`, which the
   crude bound on the released clock reaches when `m ≤ n`. The clock is
   `hopClockH T R = T ⊗ 1 + 1 ⊗ diag(0, R)`; `arenaKick_hopClockRay` splits its run.
   (γ8j) is done for a clock on one site (2026-12-01, UD-296,
   `RecordLayer/UnifiedReleasedMeetingGate.lean`, on UA-18 (c′)): `meetProj` is
   `coincProj` for `aheadRel`; `arenaObs_coincProj_placed` reduces it to the arc of
   UD-295 at the prepared start, `stepShift_released_reads` gives the displacement,
   and `stampShift_released_sine` was generalised to any detector observable. The
   instance is the stamp's with the detector's matrix replaced.
   (γ8j′) is done under a hypothesis (2026-12-01, UD-297,
   `RecordLayer/UnifiedReleasedMeetingHop.lean`): `arenaObs_coincProj_hop` writes the
   coincidence as `Σ c(s) · W_s`; `sum_mul_between` and `arenaObs_meetProj_between`
   put it between the inner arc and the outer arc when the clock keeps weight
   `1 − ε` within `1/(2k)` of `π/2`; `stepShift_released_between` carries that to the
   displacement; `released_region_shift_bounds` is `released_detector_late_shift_bounds`
   for any observable. `clockLocalised_weakHop` discharges the hypothesis by
   `Matrix.norm_exp_smul_neg_I_sub_le`.
   (γ8j″) is done for a hop between neighbours (2026-12-02, UD-299,
   `RecordLayer/UnifiedReleasedClockStays.lean`): the defect `1 − sin` of the site's
   angle drifts by at most its commutator with the energy times the flow time
   (`abs_arenaObs_free_sub_le`, from `norm_heisenbergFlow_sub_le_of_commutator_le`
   with `S' = 0`); the commutator is `4π |h|/L` (`norm_ringDefect_comm_ringHopH_le`);
   Chebyshev gives the weight (`one_sub_div_le_sum_of_moment`). The instance is
   UD-298's with `hloc` discharged.
   Left: (γ8j‴) a second-order bound or a packet at rest, for a clock as light as
   the carriers (the first-order bound wastes a factor `k²` and all of the
   packet's stillness). (γ8k) a clock whose rate depends on its motion
   (UA-12's device in place of the two levels beside the sites) is done for the
   device in one momentum (2026-12-02, UD-302,
   `RecordLayer/UnifiedReleasedMovingClock.lean`). `stamp_arrival_reading` holds
   for any rate `R` and any swing `A` in `[13/100, 37/100]`, so UD-295's instance is
   restated for any clock whose quadrature reads `q sin(R u)`
   (`released_anyClock_open_starts`: the text of `released_narrow_open_starts` with
   the clock's energy, ray, rate and amplitude made arguments, the count bound
   stated as `|2π c − R t_a| ≤ 61π`). The device in one momentum is such a clock by
   `deviceCoherence_single` of #271 (`arenaObs_quadrature_deviceModeRay_run`); the
   amplitude is the cosine between the two levels' spinors (`levelAlign_mem`, from
   `level_align`). Two rays give two ordered counts when the phases differ by more
   than `122π` (`released_anyClock_slower_counts_less`); the example is the 3-4-5
   triangle (`movingClock_rates`) with `k ≥ 700` (`movingClock_separation`). Left:
   (γ8l) a device packet, with a place and a momentum: the quadrature is a sine
   within `|t| c D` (`dirac_device`), so the count theorem needs a version with an
   error in the sine, and the packet must stay in the gate of UD-297 while it
   moves, or the gate must follow it; (γ8m) two clocks in one run.
   (γ8l) is not the route (the author, 2026-12-02: "the geometry joins them"; the
   plan's §9). (γ8n) is done in its first form (2026-12-02, UD-303,
   `RecordLayer/UnifiedReleasedDilation.lean`): `abs_phase_sub_dilated_le` removes
   the flow time from two count bounds, `abs_clockRate_div_sub_le` with
   `div_dispE_eq_sqrt` gives the rate over the splitting, and
   `lorentzBoost_worldline` names the factor as the boost's time component; the
   capstone takes `released_narrowMeeting_stayingClock_open_starts` and
   `released_anyClock_open_starts` at the same sizes. Left: (γ8m) both counts in
   one run (one arena with the placed clock and the device, two stamps); (γ8o) the
   velocity as a reading, which is UO-28.
   (γ8m) is done on UD-295's arena (2026-12-03, UD-304,
   `RecordLayer/UnifiedReleasedTwoStamps.lean`): the second stamp is one more step
   of `LF4/PointerStep.lean` over the arena with one stamp; under its conserved
   angle the rest is a one-stamp flow for a shifted energy
   (`stampEnergy_add_smul_secondWindowObs`), which gives both pointers' motion at
   every start and the measure; on the zero fibres each stamp's displacement is its
   single-stamp one, so `stampShift_released_scaledSine` and
   `exists_mem_stampArrivalStarts` are used as they stand
   (`twoStamp_open_starts_of_prepared`). Two clocks side by side are one clock with
   two observables (`arenaKick_idxFreeU_composite`). Left: (γ8p) the same on
   UD-301's arena (the instance of `released_narrowMeeting_open_starts` with a
   spectator device and a second stamp); (γ8o) the velocity as a reading.
   (γ8o) is done for the wall run (2026-12-03, UD-305,
   `RecordLayer/UnifiedRadarVelocity.lean`): the five counts of UD-201 hold the
   moving clock's radar of the rest clock at the meeting and at the relay event, so
   `movingEvent` is a radar pair on the rest clock's worldline and its ratio is the
   velocity; `radarVelocity_sub_le` and `boost_radarVelocity_sub_le` are the two
   kinematic steps, and the capstone takes `csd_operational_lorentz_from_records`,
   `radar_rest_time_ge` and `radar_interval_error_le`. On the released return it
   is not done and cannot be with the device in one momentum mode: (γ8q) a clock
   with a place that moves, on the released arena, read by radar at two events.
   (γ8q) is done in a first part (2026-12-03, UD-306,
   `RecordLayer/UnifiedReleasedTravellingTarget.lean`): the thing with a place that
   moves is the target, a fine packet of index `p ≥ 2m`. The coincidence projector
   names no site, so its bounds hold about any angle (`arenaObs_moverMeetProj_le`,
   `le_arenaObs_moverMeetProj`, with `ringArcAt`); taken about the target's own centre,
   the relative angle is that of a carrier of the closing index `A`,
   `1/A = 1/m² − 1/p²` (`mover_relative_angle`), and UD-301's instance is restated with
   `A` a real number in place of `m²` (the number lemmas were already over reals). Two
   starts that differ by the event carrier's advance give two counts whose difference
   holds `1/(1 − m²/p²)`. Left: (γ8r) a return that starts where the meeting is (a
   return carrier that rides with the target until released needs an energy
   `H_slow + b (H_fast − H_slow)`, which is not the released flow of UD-271), so that
   the round trip is timed; (γ8s) both emissions in one run (two event carriers, two
   returns, two stamps of one clock: the released flow with two windows); (γ8t) a
   clock on the target (the hop clock rides a fine packet with no change of rate; a
   rate that depends on motion needs UA-12's device as a packet, whose two levels'
   quadrature is a sine only within `|t| c D`, and a signal at the device's own `c`);
   (γ8u) the control with this energy.
   (γ9a), the event as a meeting, is done for a target at rest (2026-12-01, UD-298,
   `RecordLayer/UnifiedReleasedMeetingEvent.lean`): `eventMeetProj` is `coincProj`
   for `ringNear (π/2)`; `arenaObs_eventMeetProj_run` reduces it to the far half
   along the event carrier's free run (the prepared start is on the fibre where the
   event pointer's profile vanishes, so the carrier runs freely). The instance is
   UD-297's with the event's index, Hamiltonian, observable and ray replaced.
   Left: (γ9b) a target with dynamics and a narrow meeting: the event carrier's
   occupancy of an arc about a target packet, which needs the bounds of UD-295 at
   the sending end and re-timed readings (the meeting then ends); (γ9c), a control
   with both carriers present that do not meet, is done for late starts (2026-12-02,
   UD-300, `RecordLayer/UnifiedReleasedNoMeeting.lean`): the target on a site `D`,
   the zone's occupancy at most `1/(960k)` while the packet is a quarter to three
   quarters of a turn behind it (`regionWeight_fine_away` with
   `cos_sub_le_of_cos_nonneg`), and `released_detector_quiet_shift_le` (the idle
   lemma with `ε > 0`: the pointer stays in the shut part of the window). The
   instance is UD-298's control with `0` replaced by `eventMeetProj J`. The zone is
   half the ring, so the sweep `(m² + n²)(π/2 + 6/k)/m²` must fit in the other half:
   late starts and `n² < 2 m²`. (γ9b) is done for a heavy target (2026-12-02, UD-301,
   `RecordLayer/UnifiedReleasedNarrowMeeting.lean`): the energy `eventTargetH` (the
   target hops, `|g| ≤ 2`), the projector `narrowMeetProj J (π/k)`. The target's
   defect from its own site drifts by its commutator with the hop
   (`targetLocalised_ringHop`); on a product ray the projector reads between the
   occupancies of the zone narrowed and widened by the target's spread
   (`le_arenaObs_narrowMeetProj`, `arenaObs_narrowMeetProj_le`); the packet's bound
   gives both (`regionWeight_fine_away` with `cos_sub_le_of_cos_ge` and
   `cos_sub_le_of_cos_lt`). The readings are not re-timed: with the target at
   `π/2 + π/k` the zone begins where the far half began, and
   `released_detector_late_shift_bounds` asks nothing of the observable after `s₃`,
   so the end of the meeting costs nothing. The instance is UD-298's text with the
   energy, the projector and the two readings replaced. The restriction to late
   starts goes; `n² < 2 m²` stays (the packet's budget is three quarters of a turn
   and the ring is closed). Left: (γ9d) a light target or one that travels, a
   contact, and a control when the event carrier laps the ring.
   What (c) and (d) have to deliver for the chart is R1 to R7 of the contract's §9.4
   (2026-11-26): the time located within the reading time, both controls, and for
   `d ≥ 2` a return that reaches `d + 1` receivers in general position.
4. *echo_gate_reading*: a gate between the second level and an observer's clock, with a
   budget for a weight of order `g²`: the present gates need nearly full weight, so this
   needs either a strength that makes the launched weight of order one (beyond first
   order: a two-level Rabi estimate for the pair, exact when the two packets sit still) or
   a reading theorem for small weight. This is the first risk of UA-19 and the step most
   likely to change the plan. (L)
5. *radar_from_echo*: the radar identities of `RecordLayer/RadarTrilateration.lean` for a
   moving observer from the two readings. (M after 4)
6. The same on one arena: the contact term is the pointer's action on the fibres where its
   profile does not vanish, and the pointer also moves there. (L)

**Decided by the author, 2026-11-25: the echo's record is written by accumulated
displacement.** This replaces a recommendation of 2026-11-19 that stood here and was
wrong. It said a weak signal writes a record on a set of fibres whose measure is
proportional to its weight, and called the click law linear below its cut-off. Below the
cut-off the click probability is `0` (`diracClickProb_eq_zero_of_weight_le`); it is the
pointer's displacement that is linear in the weight. A detector that clicks with
probability proportional to a weight would also put the Born weights inside the
apparatus, which the programme does not do. The reading that stands: a record is a fact
held by the pointer's angle, fixed by the start of the run; the pointer's displacement is
its rate times the accumulated occupancy of what it reads, so a small occupancy that
lasts carries it across its arcs. Step 4 is then a statement in two runs: with the
contact term the count is `0` before the meeting and at least `1` after, and without it
the count is `0`. Done in part 2026-11-25 (`RecordLayer/TransponderReading.lean`,
UD-260): `transponder_meeting_record`, `transponder_reading_control`. The hypotheses ask
the signal's square times the reading time to be at least twice the leakage's square
times the time before the meeting; the geometry of UD-257 does not meet this, and a
wider contact region does (2026-11-25, `RecordLayer/TransponderReadingInstance.lean`,
UD-261): `transponder_meeting_record_instance`, `transponder_reading_control_instance`.
What that leaves: a pointer that reads the launched part at a distance, which waits for
step 3; an amplitude of order one; a positive measure of fibres.

## 10. Task 12 — the capstone

One theorem on one arena, with seven conjuncts. For each, the theorem that would supply it
and what stands between:

| Conjunct | Supplied by | Gap |
|---|---|---|
| 1. Records on trajectories of the flow | `wallRunRay_eq_flow`, UD-208 | none in `1 + 1` |
| 2. A realised outcome is a record | `TickReadout.model`, `establishedFact_eq_some_iff` | none in `1 + 1` |
| 3. Recursion | `HistoryPreparation.appendFact`, UD-219 | the physical recursion is Task 5 |
| 4. Macroscopic description | `csd_radar_macrostate` | stability (§1) |
| 5. Causal structure | Task 4 | first brick (UD-239): events at flow times and the bound; the radar's events are open |
| 6. Operational geometry in `3 + 1` | Tasks 10, 11 | the arena of UD-219 is `1 + 1` |
| 7. Born statistics | Task 6 | conditional at best |

The honest shape today is a capstone in `1 + 1` on the walled chain's arena with conjuncts
1, 2, 4 and the `1 + 1` Lorentz statement, conjunct 3 as history concatenation, and 5 and 7
named as open. It should be written only when Task 4 has landed, and re-stated in `3 + 1`
when Task 11 has. A capstone that conjoins witnesses from different arenas is not to be
written.

## 11. Order of work

Critical path for workstream R: §1 item 4 (names the cell and the counts) → §2 → §4 → §3
Route B → §10 in `1 + 1`.

Critical path for workstream S: §6 clock on a packet → §7 items 1 to 3 → §8 items 1 to 4 →
§8 items 5, 6.

The caused return (§9) runs beside both and joins at §8 item 7 and §3 Route A.

Items that can each be done now with nothing in front of them: §1 item 4; §2
items 1 and 3; §3 Route B; §4 item 1; §6 (all three); §7 item 1; §9 item 1.

## 12. What would count as failure, by task

* Task 3: the string is not constant on the start set, and no finite description of its
  cells there is found.
* Task 4: the demonstrated influence cannot be separated from the permitted one by any
  theorem (only bounds from above exist).
* Task 5: Route A's second stage cannot be read (the launched weight is too small for any
  gate), and Route C is not admitted. Then the result is Route B's obstruction.
* Task 6: neither the obstruction nor the conditional bridge can be stated exactly.
* Task 9: the box detector's record cannot be timed against the group velocity.
* Tasks 10, 11: the box gate for carriers separating at an angle cannot be shown open and
  then closed with nearly full weight.
* The caused return: no reading of the launched level within any budget.

Each of these is to be reported with the inequality that fails.

References: [`unified-record-spacetime-plan.md`](unified-record-spacetime-plan.md) (UA-18,
UA-19, UO-17, UO-19, UO-20, UO-24, UO-25, UO-26, UD-50 to UD-52, UD-82, UD-83, UD-106, UD-107,
UD-196, UD-207 to UD-226); [`unified-m7-feasibility.md`](unified-m7-feasibility.md);
[`beyond-1p1-scoping.md`](beyond-1p1-scoping.md); `specs/BACKLOG.md` #296, #297, #298, #437,
~~#438~~, #439; `specs/future-work.md`.
