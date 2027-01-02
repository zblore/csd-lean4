# Operational spacetime from Σ: the dependency architecture

**Purpose.** The author's final integration objective (2026-12-20): one theorem,
`operationalSpacetime_from_sigma`, in a module `OperationalSpacetimeFromSigma` of the record
layer (a first form exists since 2026-12-23: the conjuncts that are held on the family, see §7, S8),
that says how much of operational spacetime follows from the physical dynamics on `Σ`, for one
family of deterministic local Hamiltonian systems. This note is the dependency architecture asked
for first. It contains no Lean and adds no assumption. It fixes the family, the twelve nodes, what
each node consumes, what is held today and on which arena, which wanted implications are false as
stated and what replaces them, and the order of building.

The canonical queue entry is BACKLOG #447; the state of each work package is kept there, and this
note is its architecture. The registers of
[`unified-record-spacetime-plan.md`](unified-record-spacetime-plan.md) stay the contract: `UA-n` assumed, `UD-n` derived, `UO-n` owed. This note cites them and does not renumber
them. Its node labels `N1`–`N12`, edge labels and `F1`–`F7` are local to this note.

---

## 1. The rules the final theorem must meet

1. **One family.** The theorem quantifies over the members of one explicitly defined family of
   models. Each member is a definition: an arena (a projective base times pointer tori), its
   symplectic form and measure, one energy function, and a set of starts. Nothing about a member
   is a hypothesis of the theorem except the index's range.
2. **Conclusions are statements about the flow.** Every conjunct is about
   `hamiltonianFlow` of the member's energy, or about functions of tick counts of that flow. A
   conjunct about a definition that the flow does not produce is not allowed (plan §1, third
   rule).
3. **No conclusion as a field.** No structure whose fields are the twelve properties. The theorem
   is a conjunction, and each conjunct is closed by a named theorem proved elsewhere on the same
   family. A hypothesis that has the form of a conjunct is a defect.
4. **The lattice's own description appears only in comparisons.** Coordinates are functions of
   counts; the model's sites and flow times may be what a computed coordinate is compared with,
   never what it is computed from (plan §9.6, item 6).
5. **What is still supplied is in the statement.** The register of node `N12` is a conjunct-free
   part of the docstring and a list of the `UA` entries the proof uses, checked by the axiom and
   assumption audits; it is not prose elsewhere.
6. **A false implication is replaced, not weakened silently.** §4 lists the ones found. Each is
   replaced by a counterexample that exists in the corpus, or by the theorem with the added
   hypothesis named.

---

## 2. The common family

**The torus family of UD-343 to UD-347** (proposed 2026-12-20 and confirmed by the author the same
day), index `(Q, k)` with `k ≥ 1` and `Q ≥ 10⁴⁰ k⁸`.

* Lattice: the three-dimensional torus `(ZMod L)³`, `L = 65536 Q k`.
* Carriers: the lattice Dirac field with hop `J = 2` (UA-8); clocks are the two-level device
  `deviceHamD` with rest energies `famMovMu k` and `famMovMu k + 16/Q` (UA-12); messengers are
  packets of the same field.
* Arena: the projective space of the composite carrier times `n` pointer tori, built by the
  pointer step (`LF4/PointerStep.lean`; six pointers in `LF4/HexaCoupledFlow.lean`), with the
  product symplectic form and the measure `μ_FS ⊗ vol^n`.
* Energy: `−2⟨H_free⟩ − 2 Σ_i f_i(θ_{i,2}) ⟨G_i⟩`, each `G_i` a gate between two carriers times a
  level swap (UA-18).
* Limit: `k → ∞`; the unit is `Q k` sites; errors are fixed multiples of `Q`.

**Why this family.** It is the only one in the corpus that has, together: three space
dimensions; clocks at more than one velocity; two groups of observers; more than one event;
events that are meetings of clocks; an instantiated limit (`torus_two_groups_family_tendsto`);
and the comparison carriers of UO-18 on the same lattice.

**What it lacks today, against the other arenas.**

| Property | Held on | Missing on the torus family |
|---|---|---|
| Statements on open sets of starts of non-zero measure | wall run (`wallRunAt_orbit`, UD-219); released return (`released_oneRun_measure_pos`, `released_meetingEvent_measure_pos`) | every torus theorem is on the fibre where the profiles vanish, a null set |
| A return caused by the event, with the no-meeting control | released return, a ring (`released_notBefore`, `released_meetingEvent_measure_pos` and its idle twin; UA-22) | no released term on the torus |
| A record that controls a later interaction | tower arenas of #445 (`fixedChain_eq_chainOnTower`); `hamiltonianFlow_controlledEnergy` (UA-20) | not on the torus |
| A velocity read from counts, tight | wall run (`csd_operational_lorentz_velocity_read`, within `107/k`) | read within `1/4` only (`torus_two_events_one_arena`) |

Each row is an edge of §5 marked **transport**: the result exists, and what is owed is the same
statement on the common family, or a theorem identifying the other arena's flow with a
restriction of the family's.

---

## 3. The twelve nodes

For each node: the statement the final theorem needs (shape, not wording); what it consumes;
what is held; what is owed.

### N1 — Record formation and persistence

* **Shape.** For every member and every start in a stated set of non-zero measure, each pointer
  has a tick count at each reading time (`IsTickCount`), the count is a number of passages of the
  orbit from the ready arc to the display arc, and the count is unchanged over a stated window
  after the gate closes.
* **Consumes.** UA-4 (ready and display arcs), UA-12, UA-18; the flow's closed form.
* **Held.** Formation, on the fibre: `torus_family_triangle_placed_clocks` (six counts, one
  flow), `torus_two_events_one_arena` (twenty counts). Formation on non-zero measure: wall run
  and released return only. A gated count stops when its gate closes: the gated counts of
  `torus_family_meeting_count`.
* **The interface, since 2026-12-20 (RS1).** `RecordApparatus` of
  `RecordLayer/PhysicalRecordArchitecture.lean`: formation, persistence, realised histories,
  operational events and dependencies are defined once, every tick readout maps into it, and the
  binary detector of #445 and the wall run's radar history are instances.
  Since 2026-12-21 the arena of a carrier with any number of gated pointers is an instance
  (`towerDynamics`, `towerReadout`), and the meeting of two clocks is an operational event of it
  (`torus_out_back_meeting_operationalEvent`).
* **Owed.** (a) The torus counts on a set of fibres of non-zero measure: the gates acting back on
  the clocks, with the back-action as an error. (b) Persistence as a theorem with a horizon; see
  F4. *(c), done 2026-12-20:* the six-pointer arena is a `ConstraintDynamics` with a tick readout
  and the triangle's counts are a realised history (`torus_family_triangle_record_history`).

### N2 — Autonomous interaction histories controlled by existing records

* **Shape.** One energy fixed in advance, with no parameter changed during the run, such that a
  pointer's record at an earlier stage determines whether a later interaction takes place.
* **Consumes.** N1; UA-20 or UA-22.
* **Held.** `hamiltonianFlow_controlledEnergy` (a pointer that reads an earlier pointer);
  `hamiltonianFlow_released` and the released family (a return released by the record of the
  event); `fixedChain_eq_chainOnTower` (a chain with energies fixed in advance). No-goes:
  `no_pointer_readout_of_outcome`, `no_fresh_pointer_of_equiv`.
* **Owed.** The released term on the torus family (transport); see F3.

### N3 — Operationally distinguishable information transmission

* **Shape.** Two preparations that differ only at one place. A remote record's count is equal for
  both up to a stated time and differs after a stated later time.
* **Consumes.** N1, N2.
* **Held.** Released return with its idle twin on sets of non-zero measure
  (`released_meetingEvent_measure_pos`, `released_meetingEvent_idle_measure_pos`,
  `released_notBefore`); `transponder_reading_control_instance` (one fibre).
* **Owed.** The pair on the torus family (transport with N2).

### N4 — A limiting attainable speed from the dynamics

* **Shape.** A number `c_Σ` computed from the energy such that (a) no remote record distinguishes
  two local preparations before distance over `c_Σ`, within an error that tends to zero along the
  family, and (b) records do distinguish them at times tending to that bound.
* **Consumes.** N3; the carrier's band.
* **Held.** Upper bounds at the rate `2‖H‖`, not computed and not attained
  (`norm_commutator_latticeDirac_le`, UD-230, UD-231, UD-247). Packets at the band velocity,
  within `148/(10⁷ k²)` of `2J` (`abs_groupVelD_fam_sub_le`).
* **Owed.** UO-32 whole. See F1: the candidate is `c_Σ = 2J`, the supremum of the band's group
  velocities, and (a) needs a bound at that rate, which the operator-norm bound is not.

### N5 — Causally generated physical events

* **Shape.** An event is a fact of the flow: a gate between two carriers closes, and the counts
  gated on it stop. With the partner absent the counts do not stop.
* **Consumes.** N1, N3.
* **Held.** Meetings of clocks as events: `torus_family_triangle_placed_clocks` (three events,
  each the meeting of two of three clocks). The control (no meeting, no stop) on the released
  arena only.
  Since 2026-12-21, on the torus: `torus_out_back_meeting_operationalEvent` (two clocks placed in
  the start, one gate with no offset, one pointer; a count of at least `1` over a window is
  formed from every meeting start of a set of non-zero volume and is not realised from the
  starts whose clocks pass at a distance). The radii of the starts shrink with `k`:
  for the ray as `1/√k`, from both sides (`out_back_passing_turned_count`: a turn within
  `2/(25 √k)` gives the passing start a tick), so this record is not uniformly robust in `k`.
* **Owed.** The no-meeting control for the torus gates. *Finding of 2026-12-20:* it is not a short
  theorem, and the meeting's record does not persist. The gate is "the two clocks are not near"
  times the level swap, so a pointer counts while the clocks are apart and stops only while
  they are near; when they have passed each other it counts again. The count of a meeting is
  therefore read inside the reading window, of half-width `T/(W k)`: between about `0.10 Q` and
  `0.22 Q` for the three events, against a tick of about `0.39 Q` and reading errors of `10 Q`
  to `14 Q`. In that window the count with the partner placed away can differ by about one
  tick at most, which is inside the readings' errors, so no reading there tells the two starts
  apart. A distinguishable
  consequence needs a reading after the window, which needs a pointer that stays stopped: a
  latch. The corpus has two, each on another arena: the controlled step (UA-20) and the
  release by a record (UA-22). *Second finding, the same day:* that holds for the clock's reading at
  the meeting. The fact that a meeting took place needs no latch: a pointer on the projector
  "the two carriers are near" alone (UA-18 (c′)) only advances, so its count is `0` until the
  meeting and at least `1` at every later time (`torus_two_box_meeting_record`,
  `RecordLayer/TorusMeetingRecord.lean`); a start whose boxes stay apart has the count `0`. With
  values for the triangle's out and returning clocks: `torus_out_back_meeting_record`
  (`RecordLayer/TorusFamilyMeetingRecord.lean`), and the control with values, the returning clock
  `3 Q k` sites aside, count `0` up to `7000 Q k` (`torus_out_back_no_meeting_record`). *Done
  2026-12-21:* one arena with one energy for both starts, the clocks placed in the start (see
  Held). Still owed: the meeting pointer beside a triangle's reading pointers in one flow.

### N6 — Internal observers with physical clocks

* **Shape.** An observer is a carrier of the family with a two-level clock and pointers; its
  reading is a count times the rest tick; a moving clock's reading is slowed by the factor of its
  velocity, as a theorem about counts.
* **Consumes.** N1; UA-12.
* **Held.** `torus_moving_clock_instance`, `torus_family_meeting_count` (rate between `4/5` and
  `1`), the triangle.
* **Since 2026-12-21:** a clock along `d/3` for every integer `d` of length `3` (thirty
  directions) at the same speed, with its rate and velocity, and the triangle read by six gates
  in every such direction (`torus_family_triangle_dir`,
  `RecordLayer/TriangleVelocityFamily.lean`).
* **Since 2026-12-22:** a second speed, `5/13` of the lattice's with rate `12/13`, for `Q`
  divisible by `3`, in thirty directions, read by the same detector
  (`torus_family_triangle_speed`, `RecordLayer/TriangleSecondSpeed.lean`); six runs.
* **Owed.** The second speed in one flow from an open set of starts; a clock faster than `3/5`
  (the reading theorem takes rates between `4/5` and `1` only; for every `Q` the rational rates
  on the lattice are only `1` and `4/5`). The six
  directions `(3,0,0)`, `(0,3,0)`, `(0,0,3)`, `(2,2,1)`, `(2,1,2)`, `(1,2,2)` fix a `3 + 1` form
  with no other speed, and that form is within `21/(50 k)` of the Minkowski one, of signature
  `(1, 3)` for `k ≥ 2` (`torus_family_form_of_six_triangles`,
  `RecordLayer/ClockReadingSixTriangles.lean`; thirty-six separate runs). In one flow of
  thirteen clocks and thirty-six pointers, from starts of non-zero volume, the form is within
  `47/(100 k)` of the Minkowski one (`torus_family_six_triangles_one_flow`,
  `RecordLayer/SixTrianglesOneFlow.lean`). The rest tick is supplied (N12).

### N7 — Coordinates from admissible record data

* **Shape.** Coordinates of events are named functions of counts. The theorem compares them with
  the model's sites and flow times.
* **Consumes.** N5, N6.
* **Held.** Two routes. *Charts:* `torus_two_events_one_arena`, `torus_two_groups_family` (five
  clocks a group; places and offsets from the fabric, by the author's decision of 2026-12-09).
  *Meetings:* `event_of_properTimes`, `torus_family_triangle_event_from_counts` (time and
  distance of an event from three readings, no signal).
* **Owed.** See F5. The direction of an event (a fourth clock off the line); which readings
  belong to one event (UO-27).

### N8 — An operational time-separation function

* **Shape.** A function `τ_rec` of pairs of events, defined from counts on a stated domain of
  pairs, with: superadditivity along three events, as a theorem about counts; and its value
  within a stated error of a reference.
* **Consumes.** N6, N7.
* **Held.** Three values of it: the triangle's three readings, with the reverse triangle
  inequality strict by `1024 Q k − 35 Q` (`torus_family_triangle_placed_clocks`,
  `twin_readings_gap`).
* **Owed.** A domain larger than three pairs: clocks at a finite set of velocities spanning
  directions (N6's owed item), so that `τ_rec` is defined on a finite net of the cone.

### N9 — A Lorentzian metric induced by that separation

* **Shape.** From `τ_rec` on its finite domain, with its errors: a symmetric bilinear form of
  signature `(1, d)` such that `τ_rec² ` is within a stated error of the form on every pair of the
  domain, and any two such forms are within a stated distance of each other.
* **Consumes.** N8.
* **Held.** The exact theorem: `hyperbolicNorm_lorentzian`, `eventSeparation_lorentzian`,
  `properTime_lorentzian`. Errors for the hypotheses: `abs_polDefect_le_of_near`.
* **Held since 2026-12-20 (BACKLOG #447, work package 1), in a plane.** The form of finitely many
  readings (`recForm`), its distance from a given form (`abs_recForm_sub_le`), the signature in a
  plane from the measured gap (`recForm_two_lorentzian`) and the degenerate form of additive
  readings (`recForm_two_degenerate_of_add`); on the family, `torus_family_triangle_form`.
* **Owed.** The signature in `3 + 1` from readings (it needs the net of N8); a reading outside
  the net as a test of the form. See F2.

### N10 — Agreement of independent observers

* **Shape.** Two groups in relative motion. One transformation carries one group's coordinates of
  every common event to the other's within stated errors; the two groups' intervals agree within
  stated errors; the order of timelike-separated events agrees.
* **Consumes.** N7, N9.
* **Held.** `torus_two_groups_family` (two events, two groups, `k ≥ 3`); the Galilean change of
  frame is excluded at the second event (`torus_two_groups_second_event`); order from counts
  (`readings_order_iff`, no arena).
* **Owed.** More events than fix the transformation (UO-30); the read velocity in place of the
  supplied one (UO-28); the order statement on the family.

### N11 — Finite-resolution errors and a limiting regime

* **Shape.** Every error of N1–N10 is an explicit function of `(Q, k)`; relative to the
  configuration each tends to zero as `k → ∞`.
* **Consumes.** All of the above.
* **Held.** `torus_two_groups_family_tendsto`; the triangle's bounds are fixed multiples of `Q`
  against lengths growing as `Q k`.
* **Owed.** The same for the nodes still owed; `k = 1, 2` for the two groups.

### N12 — The register of what remains assumed

* **Shape.** The list of `UA` entries the proof uses, and of the quantities of the statement
  that are supplied and not read.
* **Held as a list today.** Used: UA-1 (the arena), UA-4 (preparations, arcs, windows), UA-7
  (reading windows in the flow time), UA-8 (the carrier's dispersion), UA-12 (the clock), UA-18
  (the gates); with N2 and N3, UA-20 or UA-22. Not used: UA-2, UA-3, UA-5, UA-6, UA-10, UA-24
  (no weight or statistic enters; every statement holds at each point named). Posit 11 of
  [`POSITS.md`](POSITS.md) (the Lorentzian kinematics of the carriers) stands behind UA-8 and is
  not discharged by anything here: the records reproduce that kinematics. Supplied and not
  read: the rest tick; the velocity in the boost comparison; the clocks' places and offsets (the
  fabric's, by decision); the reading windows.

---

## 4. Implications that are false as stated, and their replacements

| | Wanted | Why false | Replacement |
|---|---|---|---|
| **F1** | The dynamics on `Σ` has a limiting speed. | Three reasons. On a finite lattice the weight outside any cone is not zero (a factorial tail). The proved bound's rate `2‖H‖` is not the speed of anything. And the surface does not fix it: the Schrödinger carrier on the same arena has no dilation and its readings are rejected (`torus_schr_route_rejected`). | A two-sided theorem for the Dirac carrier with `c_Σ = 2J`: a bound at every rate above `2J` with an error that tends to zero along the family, and packets within `148/(10⁷ k²)` of it. The added physical hypothesis is UA-8's dispersion, and the comparison theorems of UO-18 are the statement that it is needed. |
| **F2** | A time separation from records induces a Lorentzian metric. | The exact theorem needs a separation on a whole cone, exactly homogeneous, translation invariant, strictly hyperbolic. Without strictness the form is degenerate (`elapsed_fails_only_strict`). On a cone that is not round no separation vanishes on the boundary (`diamond_no_polarizable_null_boundary`). Records give finitely many values with errors. | A stability theorem on a finite net: values within `δ` of a separation meeting the conditions give a form within `C δ` of its form, with `C` from the net. Strictness is then a measured gap (the triangle's `1024 Q k − 35 Q`), not a hypothesis. |
| **F3** | Existing records control later interactions, autonomously. | A pointer alone cannot tell a single outcome for every carrier (`no_pointer_readout_of_outcome`), and no invertible pointer map gives a fresh pointer (`no_fresh_pointer_of_equiv`). | Control by a record of a named kind: a gated count read by a second pointer (UA-20), or a release by the record of the event (UA-22), each one energy fixed in advance. |
| **F4** | Records persist. | The flow preserves a finite measure on a compact arena, so no state is held for all time; a tick is erased within a turn. | Persistence over a stated horizon: a stopped count is unchanged while its gate stays closed, with the horizon a function of `(Q, k)` that grows along the family. |
| **F5** | Coordinates are reconstructed exclusively from record data. | A count becomes a time through a unit; three readings do not give a direction (`event_of_properTimes` gives time and distance only); each count is read in a window located in the flow time (UA-7); by the author's decision the clocks' places are the fabric's. | Coordinates are functions of counts and of a stated finite list of supplied quantities (N12), and the theorem compares them with the model's own. |
| **F6** | Observers agree because the geometry is Lorentzian. | Agreement on one event does not separate a boost from a Galilean change of frame (the bounds before UD-338). | Agreement on at least two events, where the Galilean image does not fit the readings (`torus_two_groups_second_event`). |
| **F7** | The results hold for the family's dynamics. | On the torus every theorem was on the fibre where the pointer profiles vanish: a null set, on which the gates do not act back on the carriers. | N1 (a): the same counts on a set of non-zero measure, with the back-action bounded. Since 2026-12-20 the triangle holds on an open set of the six pointers' angles (`torus_family_triangle_robust`), whose radius falls as `k⁻²`, and since 2026-12-21 from rays within `1/(5 · 10⁶ k)` of the product ray: a set of non-zero measure of the arena at each member, shrinking along the family, which the final theorem has to state. *2026-12-22, for the meeting record:* the largest radius of rays is `c/√k`, `1/4000 ≤ c < 2/25` (`RecordLayer/ProjectorAmplitude.lean`, `out_back_passing_turned_count`); a radius independent of `k` is false for a pointer that adds the weight inside a gate over a run of length proportional to `k`. |

---

## 5. The dependency graph

```
UA-1, UA-8, UA-12, UA-18 (the family, §2)
        │
        ▼
   N1 formation ──(F7: off the fibre)──► N1 on non-zero measure
        │                                      │
        ├──► N6 clocks ──────────────┐         │
        │                            │         │
        ├──► N2 control (transport) ─┤         │
        │         │                  │         │
        │         ▼                  │         │
        │    N3 transmission ──► N4 limiting speed (UO-32, F1)
        │         │                  │
        ▼         ▼                  │
   N5 events ◄────┘                  │
        │                            │
        ▼                            ▼
   N7 coordinates ◄──────────── (c_Σ as the unit of length)
        │
        ├──► N8 separation ──► N9 metric (F2: stability)
        │                          │
        ▼                          ▼
   N10 agreement ◄─────────────────┘
        │
        ▼
   N11 errors and limit ──► N12 register ──► operationalSpacetime_from_sigma
```

**Edges, with their state.**

| Edge | Says | State |
|---|---|---|
| N1 → N6 | a clock's reading is a count of the flow | held on the fibre |
| N1 → N5 | an event is a gate's closing in the flow | held on the fibre; control owed |
| N1 → N2 | a record enters a later term of the one energy | transport (tower, ring → torus) |
| N2 → N3 | the controlled term launches a carrier a remote pointer reads | transport |
| N3 → N4 | earliest distinguishing time over distance | owed (UO-32) |
| N4 → N7 | the limiting speed is the unit that turns times into lengths | owed; today the literal `1` |
| N5, N6 → N7 | coordinates of meetings from counts | held (two routes) |
| N7 → N8 | readings as values of one function of pairs of events | three values held; domain owed |
| N8 → N9 | separation to form | exact held; stability owed |
| N7, N9 → N10 | one transformation, equal intervals | two events held; more owed |
| all → N11 | errors in `(Q, k)`, limit | held where the nodes are held |

---

## 6. The final theorem, in shape

For every `k ≥ k₀` and `Q ≥ 10⁴⁰ k⁸`, for the member `M(Q, k)` of the family (a definition), and
for every start in the set `S(Q, k)` (a definition, of non-zero measure once F7 is met):

1. the pointers have tick counts at the stated reading times, unchanged over the horizon
   `h(Q, k)` (N1);
2. the counts of the controlled pointers are those of a meeting when the partner is present and
   zero when it is not, up to a stated time (N2, N3, N5);
3. no count differs between the two preparations before distance over `2J`, within `ε₄(Q, k)`,
   and one does after distance over `2J` plus `η₄(Q, k)` (N4);
4. the named functions of counts are within `ε₇(Q, k)` of the model's times and distances (N6,
   N7);
5. the readings between the events of the stated net are superadditive, with the measured gaps
   (N8);
6. there is a symmetric form of signature `(1, 3)` within `ε₉(Q, k)` of the readings' squares on
   the net, and every such form is within `ε₉'(Q, k)` of the Minkowski form in the unit `2J`
   (N9);
7. the two groups' coordinates of every event of the net are carried to each other by one boost
   within `ε₁₀(Q, k)`, and their intervals agree within `ε₁₀'(Q, k)` (N10);
8. every `ε` over `Q k` tends to zero as `k → ∞` (N11).

The docstring carries N12. Conjuncts 1, 4, 5 and the two-event case of 7 and 8 can be closed
today on the fibre. Conjuncts 2 and 3 cannot be closed on this family today. Conjunct 6 needs the
stability theorem.

---

## 7. Order of building

Each step is a theorem or a counterexample; none is a structure or a restatement.

1. **S1 — N9's stability theorem** (pure mathematics; no arena). *Done 2026-12-20 for a finite
   net, with the signature in a plane* (`RecordLayer/FormFromReadings.lean`,
   `RecordLayer/ClockReadingTriangleForm.lean`). The signature in `3 + 1` waits for S2's net.
2. **S2 — N8's net**: clocks at velocities off the axis with values, enough to span; the
   readings between the net's events as counts of one flow.
3. **S3 — N5's control on the torus**: merged into S5 (the finding under N5: the meeting's
   count is held only while the clocks are near, so the control needs a latch).
4. **S4 — F7**: the torus counts on a set of fibres of non-zero measure. *First brick
   2026-12-20:* the six-pointer run on any fibre and the drift of its pointers
   (`RecordLayer/TriangleFibreDrift.lean`: `hexaRun_fibre`, `abs_freeShift_fibreH6_sub_le`). The
   *Done 2026-12-20 for the pointers' angles:* `torus_family_triangle_robust`
   (`RecordLayer/TriangleOpenPreparation.lean`): the triangle from every six pointer angles within
   `1/(2 · 10¹¹ k²)` of the start, with the pointers acting back on the clocks. The region is open
   and of non-zero volume at each member and shrinks as `k⁻²`: not uniform. A region that does
   not shrink needs the perturbed clock's rate computed and not bounded. *Since 2026-12-21* the
   clocks' ray varies too, within `1/(5 · 10⁶ k)` of the product ray in the operator norm, and
   the starts are a set of non-zero measure of the arena (`hexaMuL_placedStartSet_pos`).
5. **S5 — N2, N3 by transport**: the released term on the torus family, with its idle twin.
6. **S6 — N4**: a propagation bound at every rate above `2J` for the lattice Dirac carrier, with
   the error along the family; then the earliest distinguishing time of S5 against it.
7. **S7 — N10 beyond two events**, with the velocity read.
8. **S8 — the module** `OperationalSpacetimeFromSigma.lean`: the family's definitions and the
   theorem, consuming S1–S7; then the independent review of UO-19. *First form 2026-12-23* (`RecordLayer/OperationalSpacetimeFromSigma.lean`, UD-371): a conjunction of the theorems held on the family, for conjuncts 1, 4, 5, 6 of §6 and, in the limit and for two events, 7 and 8. Conjunct 2 is there since 2026-12-23 for a timer stopped by the record of a meeting (`torus_meeting_record_stops_timer`); the released term on the torus (UA-22) is still owed. Of conjunct 3 the theorem has, since 2026-12-23, the upper half in every direction (`torus_family_round_cone`: the cone is round, of radius `2J t`) and the messengers' speed read by each group between two of its clocks (`torus_two_groups_read_limiting_speed`); the lower half as a remote record on the family is there since 2026-12-23 (`torus_family_record_at_cone_rate`: distance over the record's time within `1/(1000 k)` of `2J`), and both groups read `2J` for one pair of events across the motion (`torus_two_groups_read_transverse_pair`); since 2026-12-24 the record's lower time bound is the cone's, for every preparation confined to a box, and the record is a recorded fact of an open set of starts (`torus_confined_messenger_record`); the record and both groups' clocks are facts of one run of one arena, from a prepared start on the fibre (`torus_record_and_two_groups_one_flow`) and from starts of non-zero volume (`torus_record_and_two_groups_open_starts`); joined with the six triangles in one flow, on the fibre (`torus_metric_and_speed_one_arena`).

S1 to S3 do not depend on one another. S6 is the step whose truth is least certain: if no bound
at the rate `2J` holds with an error that tends to zero along this family, conjunct 3 is replaced
by the bound that does hold and the gap is stated.

---

## 8. RS11: from the flat construction to a test for curvature

Added 2026-12-26. This section is the dependency architecture of RS11 (effective curvature and
gravitational preparation). Its node labels `C1`–`C14` follow RS11's fourteen tasks and are
local to this note. Nothing here is a claim about gravity. The flat construction of §§2–7 is
what exists; this section says what each further step needs and what the first two bricks give.

### 8.1 What "curved" has to mean here

The flat construction gives each observer group a chart of the events it reads, and relates
two groups' charts by a boost within stated errors (`N7`, `N9`, `N10`). A test for curvature
cannot be a property of one chart, and it cannot be a property of how one quantity varies from
place to place. It has to be a comparison carried around a **closed chain of overlapping
charts** that comes back changed, by more than the charts' errors, and in a way that no
change of the groups' units, axes or origins removes. That is the holonomy of `C5`–`C6`.

### 8.2 The nodes

| Node | Task | What it is | Needs | State |
|---|---|---|---|---|
| `C1` | 1 | A member of the family whose couplings, rest energies or hopping strengths depend on the site | a definition of the family with site-dependent parameters; the packet and tail estimates redone without translation invariance (every `flatTailD` bound uses it) | **not built**; the corpus's family is homogeneous |
| `C2` | 2 | Clock rate and signal speed as functions of the local configuration | `C1`; the rate is known as a function of the clock's momentum and rest energy (`famMovRate_mem`, `swiftRate_mem`, `levelClockRateD_mem`), the speed as a function of `J` (`torus_family_round_cone`), both for constant parameters | **not built** for varying parameters |
| `C3` | 3 | What is physical and what is a convention | the algebra of `C5` | **built**: `chainProd_gauge_closed_eq_one_iff`, `recordHolonomy_rechart`, `rate_chain_closed` (a field of rates is a choice of units place by place) |
| `C4` | 4 | Overlapping local charts | each group's chart (`N7`); overlaps with at least two separated events | **built as kinematics**: `OperationalAtlas`, `recordRatio`, `Separated`; the flat family's charts are not yet packaged as an atlas |
| `C5` | 5 | The comparison carried around a closed chain | `C4` | **built**: `chainProd`, `chainEnd`, `ChainAdj`, `chainProd_coboundary`, `coboundary_of_triangles` |
| `C6` | 6 | Holonomy read from records | `C4`, `C5` | **built in two dimensions, exact charts**: `recordHolonomy`, `recordRatio_of_transition`, `recordHolonomy_eq_one_of_flat`, `not_flat_of_recordHolonomy` |
| `C7` | 7 | A holonomy other than `1` from local dynamics | `C1`, `C2`, `C6`, and a configuration of Σ that is not homogeneous | **an example of the geometry is built** (`cone_recordHolonomy`, `cone_not_flat`); **no dynamics produces it**. In the homogeneous family every closed chain has holonomy `1` because all charts are boosts of one chart (`three_groups_consistent`, `boostD_boostD`) |
| `C8` | 8 | An effective metric field | `C4` with errors; an interval in every chart (`N9`); agreement on overlaps to second order | **not built**; `N9` gives one interval for the flat family |
| `C9` | 9 | A connection and a curvature tensor | `C6` in space-time with the Lorentz group; holonomy of small closed chains proportional to the enclosed area; errors below that | **not built**; the group algebra is `RecordLayer/RecordHolonomy.lean` |
| `C10` | 10 | One geometry for every carrier species | `C6` for two species; in the flat family the two architectures and the law classes agree on one interval (UD-441, UD-454) | **not built** beyond flatness |
| `C11` | 11 | The equivalence principle | `C10`; in addition: local charts in which every species' free motion is straight to first order at one event | **not built** |
| `C12` | 12 | The four notions kept apart | §8.3 | **stated**; `rate_chain_closed` is the formal part |
| `C13` | 13 | Where energy and momentum enter | §8.4 | **stated**; nothing built |
| `C14` | 14 | Reuse of the symplectic and geometric infrastructure | §8.5 | **stated** |

### 8.3 Four notions that are not one (`C12`)

1. **Effective curved propagation.** Signals and clocks whose speed and rate depend on the
   place (`C1`, `C2`). By `rate_chain_closed` a rate that depends on the place only has no
   holonomy: it cannot be told from units chosen place by place. This is not curvature.
2. **A universal metric geometry.** One metric field and its connection that every clock and
   every carrier species follows (`C8`, `C9`, `C10`). Its test is a holonomy other than `1`
   that is the same for every species.
3. **A dynamically generated geometry.** The metric of (2) determined by the configuration
   of Σ through the dynamics (`C7`), not supplied.
4. **Einstein's dynamics.** A specific law relating the curvature of (3) to energy and
   momentum. It needs everything above and `C13`. Nothing in the corpus bears on it.

Each is strictly more than the one before. The corpus has none of them; it has the flat case
of (2) for a stated class of observers and the test that would distinguish (2) from (1).

### 8.4 Where energy and momentum would enter (`C13`)

A dynamical geometry theorem needs, in order: a local energy and momentum of the carriers as
functions on the arena (the energy function exists globally, `N1`; a local density does not);
their conservation as a local law (the flow conserves the total energy; no continuity
equation is proved); a rule by which the local configuration changes the comparisons of
`C2`; and only then a relation between the holonomy of small closed chains and the enclosed
energy and momentum. The contracted Bianchi identity is what would make such a relation
consistent with conservation; it is a property of `C9`, not an extra assumption.

### 8.5 Two curvatures that must not be confused (`C14`)

The arena is a product of complex projective spaces and tori with its symplectic form and the
Fubini–Study geometry; that geometry is curved, and the corpus has its form, its volume and
phases on it (`Mathlib/Geometry/Manifold/Instances`, `Mathlib/Analysis/InnerProductSpace/GeometricPhase.lean`).
It is the geometry of the space of states. The curvature of §8.1 is a property of the
comparisons between charts of events. They live on different spaces and neither implies the
other: the flat construction of §§2–7 sits on the curved arena. What can be reused from the
state-space side is the flow, the measure and the product structure; what cannot be reused is
any curvature or holonomy computed there. The new modules use no manifold structure at all.

### 8.6 The dependency list for a future gravitational derivation

In order, each depending on those before: `C1` (inhomogeneous members) → `C2` (local rates
and speeds) → `C4` with errors and in space-time (an atlas from the family's charts) → `C6`
for the Lorentz group → `C7` (a configuration with holonomy, from the flow) → `C8`, `C9`
(metric, connection, curvature from small chains) → `C10`, `C11` (every species) → `C13`
(local energy and momentum and their conservation) → a field equation. The first step whose
truth is not known is `C7`.

### 8.7 The bricks

* `RecordLayer/RecordHolonomy.lean` (UD-472): `C3`, `C5`, and the formal part of `C12`.
* `RecordLayer/LocalOperationalChart.lean` (UD-473): `C4`, `C6` in two dimensions, and the
  controlled example of `C7`'s geometry: `n` sheets joined around a point, each chart exact,
  every overlap a rotation, holonomy `ωⁿ` once around; not flat when `ωⁿ ≠ 1`, flat when
  `ω = 1`. With wedges of angle `α` this is the cone of total angle `n α`.

The modules `RecordLayer/EffectiveMetric.lean` and `RecordLayer/OperationalCurvature.lean` are
the first bricks of `C8` and `C9` (§8.8).

### 8.8 State after the second pass (2026-12-26)

* `C1`, `C2`: a common factor on every strength is a change of the unit of time
  (`RecordLayer/UniformStrengthScaling.lean`, UD-475); a change on a set of sites acts
  outside it only within its cone (`abs_arenaObs_flow_sub_flow_graph_le`, #439). A member
  with site-dependent parameters and proved clock rates is still not built.
* `C4`, `C6`, `C8`: space-time charts, transitions fixed by records, the flatness test for
  linear maps and with errors, the flat family as a flat atlas with one interval
  (`RecordLayer/EffectiveMetric.lean`, UD-474). A metric that varies from chart to chart is
  not built.
* `C7`: a square lattice with a disclination is locally the flat lattice in every chart and
  has the holonomy `iⁿ` (`RecordLayer/ConeLattice.lean`, UD-477). No flow is run on it.
* `C9`, `C10`, `C11`: the holonomy of a closed chain is the ordered product of its fan's
  triangles; species that agree chart by chart have equal holonomies, and two that do not
  are exhibited (`RecordLayer/OperationalCurvature.lean`, UD-476). No area law, no
  equivalence principle.
* `C13`: the local balance of energy (`RecordLayer/LocalEnergyBalance.lean`, UD-478). No
  local momentum.

### 8.9 State after the third pass (2026-12-26)

* `C1`, `C2`: a member with a site-dependent rest energy; inside a region of constant rest
  energy the carrier's readings are the homogeneous member's until the cone from the
  boundary arrives (`RecordLayer/SiteDependentMass.lean`, UD-479).
* `C4`, `C6`: **a finding.** Two events do not fix the map between two charts
  (`twoEvent_transitions`, UD-481). The family's groups share two events, so its fitted
  charts carry no readable holonomy; five events in general position are needed.
* `C7`: a scalar carrier is run on a finite lattice with a disclination; its flow has the
  cone in the radial direction with the seams in place
  (`RecordLayer/DisclinationLattice.lean`, UD-480). No clock or chart on it yet.
* `C8`, `C9`, `C10`: a metric field when transitions scale the form by the charts' units;
  the area law for equal triangles; species need one limiting speed
  (`RecordLayer/MetricConditions.lean`, UD-481).
* `C13`: the shift of the homogeneous lattice is conserved
  (`RecordLayer/LatticeMomentum.lean`, UD-482). No momentum density.

### 8.10 State after the fourth pass (2026-12-27): the chain is connected for the flat family

* `C4`, `C6`: transitions are determined by records within their errors, and a product of
  fitted transitions is close to the product of any ideal ones
  (`RecordLayer/RecordedHolonomy.lean`, UD-483). **For the family, with five events read by
  three groups, every triple of linear maps fitted to the recorded separations has a product
  within `2715/k` of the identity** (`torus_recorded_holonomy`, UD-484). So the chain
  flow → counts → readings → chart points → fitted transitions → holonomy holds end to end
  for the flat family. The further events' chart coordinates are supplied.
* `C1`, `C2`, `C13`: any local change of the matrix, a pointer's displacement under it, and
  the rate at which a site-dependent rest energy changes the shift
  (`RecordLayer/InhomogeneousMember.lean`, UD-485).
* `C7`, `C9`: a clock carried on the disclinated lattice keeps its own rate; the curvature
  is the rate of the holonomy with respect to the area (`RecordLayer/DisclinationClock.lean`,
  UD-486).
* **What is still missing** is the same chain on a configuration that is not flat: `C7` from
  the flow.

### 8.11 The transfer (2026-12-27)

`C7` by transfer, in four steps. The first is built.

1. **Built.** Two systems that share a region's model evolve the region's observables alike
   up to the propagation bounds (`RecordLayer/RegionTransfer.lean`, UD-489); a chart of the
   disclinated lattice is a piece of the flat lattice, and a scalar carrier observed inside
   a chart evolves as on the flat piece (`RecordLayer/DisclinationTransfer.lean`, UD-490).
2. The spinor carrier's matrix on a disclinated lattice, with the quarter turn of the
   spinor across the seam, agreeing with the family's on each chart.
3. The transfer for two carriers and for a pointer's displacement, and with it the
   family's readings inside each chart.
4. The transitions between the charts read from records, and the holonomy `iⁿ` from them.

**State after UD-491, UD-492 (2026-12-27).** Step 2 is built for a kernel covariant under
the quarter turn, with a two-component instance (`RecordLayer/ConeSpinorLattice.lean`);
the family's four-component kernel is not shown covariant. Step 3's transfer is built for
any system against its compression to a region, product indices included, at every time up
to the latest; arena points and pointer displacements on two index sets are not. Step 4 is
built from supplied chart readings, for three quadrants
(`RecordLayer/ConeRecordedHolonomy.lean`). The open link is the chart readings from a flow
on the disclinated lattice.

**The check, and the remedy (UD-503, 2026-12-28).** The family's carrier has `J = 2`, its
runs last up to `6144 Qk` and its torus has side `65536 Qk`: a run crosses `24576 Qk`
sites, half the torus is `32768 Qk`. The factor `x^d/d!` of UD-489 needs a distance
several times the run's and is of no use. `RecordLayer/WeightedTransfer.lean` rebuilds the
transfer on the weighted propagator of UD-408, whose speed is the records' own up to a
factor `sinh λ/λ`: the gap need only exceed the distance records travel. Steps 2 to 4 are
to be redone on this estimate: the box in the torus (six faces), the disclinated lattice's
weighted bound, the composite energy, then the readings.

**The box (UD-504).** `torus_box_transfer` (`RecordLayer/TorusBoxTransfer.lean`): the
carrier cut down to a box of half-side `ρ` evolves an observable within `r_X` of the centre
as the carrier on the torus does, up to `12‖D‖‖H‖ e^{−λ(ρ−1−r_X) + 2|J| sinh(λ) t} t`. Next:
the same box as a piece of a chart of the disclinated lattice.

**Any system that contains the box (UD-505).** `norm_compress_sub_weighted_le`
(`RecordLayer/WeightedRegionTransfer.lean`): a system whose energy differs from the box's
model only beyond the box's faces evolves the box's observables as the model does, and the
only propagation estimate used is the model's; the box cut out of the torus inherits the
torus's (`norm_weighted_cut_exp_le`). So no estimate on the disclinated lattice itself is
needed. What remains is construction: that lattice in three dimensions, a box inside one
of its charts, and the entry-by-entry agreement of its energy with the torus's there.

**The lattice (UD-506).** `RecordLayer/CliffordTurn.lean`: for any Clifford family the turn
`W = (1 + α₀α₁)/√2` carries `α₀ ↦ −α₁`, `α₁ ↦ α₀` and fixes `α₂`, `β`; the carrier's kernel is
covariant; `coneDiracMat` is the family's carrier on the disclinated lattice times a ring,
Hermitian and flat in every chart with the spinor turned on the second quadrant. Steps 1
to 3 of SP1 (the carrier, its turn across the seam, Hermiticity and chart compatibility)
are done. Next: a box inside a chart, and the agreement with the torus's energy on it.

**The entries agree (UD-507).** `latticeDiracHam_torusOf`
(`RecordLayer/FlatKernelTorus.lean`): between two plane points that do not wrap around the
torus, the torus's carrier is the flat kernel of their difference. What is left for one
carrier is assembly: the box with its two embeddings, the pieces by hop axis, and the two
transfers (UD-504, UD-505) composed.

**The comparison (UD-516).** `RecordLayer/WeightedTwoSystems.lean`: the block of a system on
a region inherits the system's weighted bound, so the box cut out of the torus has the
torus's; and two systems that contain one region's model are compared through it
(`norm_compress_two_systems_weighted_le`). What is left for one carrier is the disclinated
lattice's side of that theorem's hypotheses: its far pieces and their supports.

**Locality of the curved carrier (UD-517).** `hopsG_coneDiracMat`
(`RecordLayer/ConeDiracHops.lean`): a nonzero entry of the family's carrier on the
disclinated lattice joins one plane site or two neighbours, the seams included. So the
propagation bounds (#439, UD-499) hold there, which is task 15 of SP1 for the carrier, and
the support of what a cut removes can be located.

**One carrier compared (UD-518, UD-519).** `chart_box_transfer`
(`RecordLayer/ChartBoxTransfer.lean`): the family's carrier on the disclinated lattice,
observed in a box that lies in one chart across a seam, evolves every observable of the
box as the family's carrier on the torus does, up to
`8‖D‖(‖H_cone‖ + ‖H_torus‖) e^{−λ(ρ−1−r_X) + 2|J| sinh(λ) t} t`; the spinor's turn is in the
embedding. This closes the comparison for one carrier. It gives no clock reading on the
disclinated lattice: a reading is a tick count of a pointer gated on two carriers and a
device, and the comparison for that composite energy, on arena points, is the next step.

**SP1 closed for resting clocks (UD-523 to UD-530, 2026-12-29).** A resting clock is a
two-level system with no place of its own on the lattice; its gate with a messenger is the
messenger's detector on the clock's sites. So the composite comparison reduces to one
carrier's, and `cone_obs_of_torus_obs` (`RecordLayer/ChartPreparation.lean`) carries a
torus estimate of that detector to the disclinated lattice for a preparation cut to a
chart's box. Three things had to be found on the way. (1) The family's runs cross
`16384 Q k` sites or more, and a box of a chart must be narrower than half the torus
(`32768 Q k`): in the later of two charts that share a quadrant the messenger moves away
from the seam, and no box holds the run. Runs a third as long are estimated afresh
(`torus_family_short_obs`). (2) The torus's packet starts at the origin; a chart's point is
elsewhere, so the run is moved by the lattice's shift (`arenaObs_run_moved`, UD-487). (3)
The transfer's factor `‖H_cone‖ + ‖H_torus‖` needed a bound in the lattice's size; a crude
one is enough against the exponential. `nonzero_holonomy_from_records`
(`RecordLayer/NonzeroHolonomyFromRecords.lean`): twenty-four stopped readings on the lattice
with three quadrants give positions of two events in each shared quadrant, in both charts,
within `22 Q`; every three linear maps fitting them have a composite more than `1/2` from the
identity. `flat_control_from_records`: with four quadrants, within `1/2` of it.
`RecordLayer/HolonomyControls.lean`: change of frames (conjugation), the spinor's turn
(`W⁴ = −1`, invisible on rays) against the plane's, the composites as powers of the quarter
turn (curvature at the apex only; no small holonomies), the radial cone for the family's
carrier. **Register:** the readings, their records and the conclusion are derived; the
lattice with its defect, its size, the chart coordinates of clocks and events, the
messengers' directions and the emission time are supplied. It is a holonomy read from
records on a constructed geometry.

## 9. Locality: the notions, and where the corpus stands (2026-12-27)

The author's programme "Completion of emergent spacetime and resolution of locality"
(BACKLOG #448), part SP0.1. Twelve notions that the word "local" covers. They are not
one, and the answer to "is CSD local" is a row of this table, not a word. Registers:
[A] assumed, [C] constructed, [D] derived, [E] empirical identification.

| # | Notion | Statement | In the corpus | Status |
|---|---|---|---|---|
| L1 | Ontological locality | every element of reality belongs to a place | `Σ` for a pair is one projective space; no place structure on it | **not held**, by the starting point |
| L2 | Ontological separability | the state of a pair is a pair of states | no product structure on the pair's `Σ`; `singletContextualModel_not_product` | **violated** [D] |
| L3 | Interaction locality | each term of the energy acts on one place or on neighbours | the wings' operations are a product of two (`localMeasurementChain_factorises`); the two-wing graph has no edge between the wings (`CV/TwoWingCone.lean`) | held by the constructions [C] |
| L4 | Graph locality | a disturbance spreads along the graph of the energy at a bounded rate | the propagation bounds of #439 (`RecordLayer/GraphCone.lean`), `RecordLayer/UniversalRecordSpeed.lean` | **proved** [D], for the lattices |
| L5 | Operational locality | a distinguishable record cannot be made far away sooner than the bound allows | `RecordLayer/OperationalInfluence.lean`, `RecordLayer/RecordSpeedResources.lean` | proved [D], for the source-to-detector runs; not for the Bell apparatus |
| L6 | Measurement independence | the measure on the states does not depend on the settings | one preparation volume for every pair of settings | **assumed** [A] |
| L7 | Parameter independence | a wing's outcome does not depend on the remote setting | at the level of the statistics: holds (L10). At the level of the single state: fails (`singletContextualModel_locality`) | **statistics: proved; single state: violated** [D], for the constructed model |
| L8 | Outcome independence | given the state, the wings' outcomes are independent | `outcome_independent`: true of every deterministic model | **proved** [D], trivially |
| L9 | Bell local causality | `P(s,t ∣ a,b,λ) = P(s ∣ a,λ) P(t ∣ b,λ)` | `bellFactorisable_iff_responseLocal`; `ResponseLocal.not_reproducesSingletAtCHSH` | **violated** [D], for the constructed model |
| L10 | Operational no-signalling | a wing's statistics do not depend on the remote setting | `singletContextualModel_no_signalling`; `localDeisolation_no_signalling_A`, `_B`; `partyFlow_noSignal_of_partyPoint` | **proved** [D], under L6; one measurement on each wing only |
| L11 | Relativistic microcausality | observables at spacelike separation commute | nothing beyond L4; no limit taken | **undecided** |
| L12 | Locality in the reconstructed metric | L5 and L10 stated with the distances and cones read from records | the Bell experiment is not in the spacetime arena | **undecided** |

**L4, L5 and L11 after UD-499** (`RecordLayer/EmergentMicrocausality.lean`). Outside the
cone `d ≥ 2e²‖S‖t` the commutator of an evolved observable with a far one, and the response
of any expectation to any far operation, are at most `2e^{−d}` times the norms; at a fixed
time the bound tends to `0` with the distance. This is finite-resolution causal locality.
It is not L11: the influence is bounded, not shown to vanish; the cone is the bound's,
wider than the records' cone; and the lattice has a rest frame. L11 and L12 stay undecided.
*Since UD-560 (2027-01-01, `RecordLayer/SharpConeAtTolerance.lean`):* on the torus the
commutator outside every faster cone of the speed `2|J|` falls below any tolerance after a
flow time that does not depend on the lattice, and that speed is the rate at which the
family's records arrive. The rest frame remains, so L11 holds in the lattice's frame
only; L12 stays undecided.

**Three distances** (UD-500, `RecordLayer/OnticInteractionDistance.lean`). `dΣ` is the
number of steps in the graph of the energy's nonzero entries. It bounds influence (L4)
and it shows a hidden connection at first order in time (`shortcut_detectable`), so
operational locality is inherited from it. It does not see strengths
(`interactionAdj_smul`), and the strengths set the speeds; so `dΣ` does not fix `dR`, the
distance read from records, nor `dM`. An entangled pair is not an edge of this graph: its
one record against both (UA-26) is a property of the state, not a connection of the energy.

**Implications proved** (`RecordLayer/LocalityClassification.lean`, UD-493), for a
deterministic model: L8 always; local responses ⟺ L7 for the single state ⟺ L9; local
responses with L6 ⟹ L10; local responses with L6 ⟹ Bell's bound.

**Implications that are false**, each with its counterexample: L10 ⟹ L7 for the single
state (`exists_noSignalling_not_onticParamIndep`); Bell's bound without L6
(`exists_responseLocal_settingDependent_singlet`); L8 and L6 ⟹ L10
(`exists_deterministic_signalling`).

**The classification (UD-501, `csd_locality_classification`,
`RecordLayer/LocalityCapstone.lean`).** Of the programme's four possibilities: **A,
Bell-nonlocal and operationally causal**, with **C**'s qualification for two regions of
one lattice (no signalling there is up to an influence exponentially small in the
distance, not exact). Kept: one deterministic trajectory, nonseparable states, the Bell
correlations, local measurement interactions, measurement independence (assumed),
operational no-signalling. Failing: parameter independence at the level of the single
state, at the reading of the one record against both entities (UA-26), with no edge of
the energy between the wings. Not in the theorem: the apparatuses in the spacetime arena
(SP0.3), L11, L12, and an attainable limiting speed. The paragraphs below are the steps
that led here.

**Is the failure of L7 for the single state a problem?** (UD-502.) Not for any record, and
it is forced. It would become a signal only through knowledge of the fibre point
(`cdfSingletModel_signals_of_dirac`): L10 rests on the Haar law of the fibre point. Whether
any admissible operation can prepare or learn the fibre point is open; the isolated flow
does not touch it.

**The position so far.** For the constructed singlet model the classification is the
programme's **A**: Bell-nonlocal (L7 fails for the single state, L9 fails) and
operationally causal (L10 holds). Three things keep this from being the answer for CSD.

1. **The model's outcome maps are constructed, not produced.** They are cut out of `Σ` by
   volume, pair of settings by pair. The measurement flow with local interactions gives,
   for each pair of settings, the right volumes from a different prepared state; it does
   not yet give one outcome map on one shared state for every pair of settings. Until it
   does, where the dependence on the remote setting enters the dynamics is not known
   (SP0.3, SP0.4).
   *Partly closed by UD-494* (`RecordLayer/BellLocalityBoundary.lean`,
   `localChain_bell_locality`): with the outcomes read from the context-fixed basins after
   the local chain, on the shared space of fibre points with the one Haar measure, the
   table holds, there is no signalling, and L7 fails for the single state. The interaction
   is a product of wing-local maps (L3 holds) and the measure does not depend on the
   settings (L6 holds); the dependence on the remote setting enters at the reading of the
   record, through L2: the basins' arcs are set by the weights of a joint ray that has no
   part belonging to one wing. Still open: one flow on `Σ` with the setting mechanisms in
   the state, and which wing's record changes, where, and on what volume.
   *Which wing* (UD-495, `RecordLayer/OnticInfluence.lean`): with the arcs in the order
   that keeps wing A's outcomes together, A's record does not change with B's setting and
   B's record changes with A's setting on an arc of length `(a·b − a'·b)/4`; in the other
   order the roles are exchanged. Both orders give the same table, so no record tells them
   apart. **By UA-26 (the author, 2026-12-27) there is one record against both entities, not
   two**; the two wings' outcomes are two readings of it, and the order of the arcs is the
   order in which the record is formed (`cdfReadout_singlet_eq_seqReadout`, UD-496). The
   reading that changes with the other wing's setting is that of the wing measured second;
   the statistics never change. The author's second sentence (2026-12-27): the order is
   irrelevant; the second measurement reads its outcome from the record. That holds for
   everything a record can show. The two orders of the arcs still assign different single
   outcomes at some states (`cdfReadout_ne_cdfReadoutSwap`, UD-497); that compares one
   state under the other order of measurement, which no single trajectory realises. The
   rule is one rule: whichever is measured first forms the record and the other reads it
   (UD-496). "First" is first along the trajectory on `Σ`, not in any observer's time.
2. **L5, L11 and L12 are not established for the Bell apparatus.** The propagation bounds
   are proved for the lattice carriers; the Bell construction lives on a different arena.
3. **L10 beyond one measurement on each wing** (UD-498,
   `RecordLayer/AdaptiveNoSignalling.lean`): for every state of a composite, no operation
   on the other factor, no sequence of them (adaptive ones and ancillas included) and no
   energy there changes any expectation on this factor; an exchange coupling between the
   factors does. Conditioning on an outcome is selection among runs and is not excluded.
   Owed: the same for the basins' weights after a sequence, and for two regions of one
   lattice, where a coupling exists and only the propagation bound holds (SP0.6).

**SP0.3 after UD-537** (`RecordLayer/BellApparatusInArena.lean`,
`bell_experiment_in_one_model`). The two-wing strand (BACKLOG #131) already had the Bell
experiment on one dynamical model: the chain a product of wing maps, the records as events
of `Σ` with CHSH `−2√2`, the marginals independent of the other setting, the record's
persistence, the modes spacelike in the interaction's graph. Missing were the settings as
part of the state and a distance between the wings. A setting is a register and the energy
is block diagonal in it: one fixed energy, whose flow is block by block the flow of that
setting's interaction and leaves the register alone (`heisenbergFlow_setting`,
`heisenbergFlow_setting_register`). With two wings and two registers, wing A's observables
do not see wing B's interactions or register (`heisenbergFlow_two_wings_settings`): L3 and
L10 with the settings inside the dynamics. For two regions of one carrier the same is a
bound (`abs_freeShift_two_settings_sub_le`): L5 for an apparatus with a setting. Not
closed: L11 and L12 (the bound's cone, the graph's distance, no limit); the singlet chain
as the time-`1` map of such an energy; a Bell record formed on the lattice.

## 10. The programme of BACKLOG #448 against what the corpus already has (2026-12-29)

Made at the author's prompt ("a lot of this is already proved"). **Basis: the modules' own
summaries and the header of `operationalSpacetime_from_sigma`; the statements were not
re-read in full.** Each line names where a task is already met, and what is left.

### SP2, internally reconstructed spacetime: mostly present, not assembled

| Tasks | Already in the corpus | Left |
|---|---|---|
| 1 audit of what is supplied | the register N12 in the capstone's header | restate it quantity by quantity |
| 2 what an internal observer holds | `RecordLayer/InternalObserver.lean` | nothing for radar records |
| 3 record-triggered readings | conjuncts 7 and 13 of the capstone; the released return (UO-26); **for the family's twenty readings: `torus_family_stopped_readings` (UD-520 to UD-522)** | the stopped count is stated on a short stretch after each arrival; the messenger's departure is not estimated |
| 4 event identity | UD-310 to UD-312 (UO-27) | on the torus family |
| 5 clock calibration by comparison | `RecordLayer/ClockCalibration.lean` | on the torus family |
| 6 positions from exchanged information | `RecordLayer/EchoRadar.lean`, `latentRecord_chart` | **a decision**: on the family the places are the fabric's (UA-25, the author 2026-12-09 and 2026-12-25), not radar between members |
| 7 velocities | `csd_operational_lorentz_velocity_read` (UO-28), conjunct 18 | velocity read, not supplied, on the torus family's charts |
| 8 synchronisation and its freedom | `chartEps_eq_iff_chart`, `eps_out_add_back` | nothing |
| 9, 10 directions, dimension | `torus_resting_chart_instance`, the six triangles (signature `(1, 3)`) | the dimension `3 + 1` is the form's, supplied; the signature is derived |
| 11 charts made dynamically | `moving_chart_linear`, the groups of five clocks | "points that fit are supposed" (conjunct 18) |
| 12, 13 fit on some events, predict others | `LogsRelated.fit_and_predict`, `wall_family_joined` | on the torus family |
| 14 three groups | `torus_three_groups_family`, the swift group | nothing |
| 15 explicit uncertainty | `abs_predictCount_sub_le` and every reading's error | nothing |
| 16 latent coordinates only in comparisons | `latent_velocity_and_ticks` | check for the family |
| 17 what cannot be recovered | the `ε` of synchronisation, one uniform scale (UD-475), `transition_not_unique` | one statement collecting them |

Left for SP2: the capstone `internal_spacetime_reconstruction` on the torus family
consuming these; existence of fitting points; the velocity read on the family; task 6's
decision.

### SP3, one interacting arena: the join exists, three gaps are named in the capstone

Present: conjuncts 12 and 14 (`torus_record_and_two_groups_open_starts`,
`torus_metric_and_speed_one_arena`: thirteen clocks, the messenger, nine more clocks,
forty-six pointers, one energy); conjunct 17 on why the sets of starts shrink; the capstone's
paragraph "One arena", which is the dependency map of tasks 1 to 3. Left, as that paragraph
says: no clock is read by both halves (task 5); conjunct 14 is on the fibre, a null set
(task 8); the arenas with a term between pointers (records that control: conjuncts 7, 11,
13) are not joined (task 7). New: task 11 (another architecture), task 12 (SP0's
classification for this energy; clause 7 of `csd_locality_classification` applies to its
carrier), task 13 (SP1).

### SP4, universality: most single statements exist

| Tasks | Already in the corpus | Left |
|---|---|---|
| 1, 2 admissible species, several carriers | `RecordLayer/ObserverUniversality.lean` (`two_clocks_one_displacement`, `clock_rate_tendsto_lorentz`) | messengers of several species |
| 3 independent speeds | `cone_species_not_similar`, `phase_and_flowTime_readings_differ` | nothing as a counterexample |
| 4 does the common structure synchronise speeds | — | open; the counterexamples suggest not without an assumption |
| 5 fastest rate over all modes | conjuncts 11, 15, 16 (every preparation in the source box; the round cone) | collective modes of several carriers |
| 6 clocks and messengers, one metric | conjunct 14 | a common record (SP3) |
| 7 other detector laws | `RecordLayer/GainDetector.lean`, `RecordLayer/PointerCalibration.lean` | for the family |
| 8 arbitrary directions | `torus_family_round_cone`, `torus_family_triangle_dir`, `clock_reading_interval` | messengers off the axes have one clock a group |
| 9 general relative velocities | `RecordLayer/FamilyDeviceCount.lean`, the groups at `±3/5` and `4/5` | a family in the velocity |
| 10 non-collinear boosts, composition | `boostD_boostD` (one line), `three_groups_transverse` (two lines) | the rotation that two non-collinear boosts leave |
| 11 to 13 preferred frame, anisotropy | `RecordLayer/LatticeDirectionDetect.lean` (detectable at finite momentum, not in the limit), `dirac_lattice_corrections` | nothing |
| 14 minimum assumptions for one cone | — | to state |
| 15 the electromagnetic sector | — | a dependency list only |

### SP5, curvature from the energy distribution: mostly new

Present: `RecordLayer/LocalEnergyBalance.lean` (tasks 1, 2 for one carrier),
`RecordLayer/LatticeMomentum.lean` and `hasDerivAt_shift_varMass` (task 4),
`RecordLayer/SiteDependentMass.lean` (clock rates under a site-dependent rest energy: a
changed coefficient, which the programme rules out as insufficient). Absent: a mechanism by
which matter changes the rates of its neighbours under one fixed law (tasks 6 to 18). The
corpus has no such coupling; adding one is a new physical assumption and is the author's
decision.

**Decided 2026-12-30 (UA-27), and built in that form (UD-538 to UD-540).** The author: the
fabric has properties which set the curve, as it has a speed of information transfer, and
these are assumptions. So no term between carriers is added; the fabric's local properties
are supplied. `fabricH` (`RecordLayer/FabricProfileRecords.lean`) is the family's messenger
matrix with its part inside a far region multiplied by `c`. The comparison of
`RecordLayer/InhomogeneousMember.lean` uses `‖H‖` for the speed and is not small on the
family's torus at the times of its records, so the comparison is made through the state
(`norm_exp_sub_exp_mul_le`, `RecordLayer/PlaceReadsLocalLaw.lean`): a preparation inside the
source box does not reach the far region before `6200 Q k`, by the weighted cone with the
hop's own speed (`fab_cone_le`). `fabric_two_places_records`: two messengers that both obey
`fabricH`, one at the origin and one at the antipode, each with the family's detector; from
starts of non-zero volume the near detector has counted `0` at `T₀` and `1` at `T₁`, the far
one `0` at `T₀/c` and `1` at `T₁/c`. `fabric_profile_read_by_records`
(`RecordLayer/FabricProfileGeometry.lean`) states this with the cone for a change elsewhere,
the force, the energy balance, the unit of time and the two statements on holonomy as one
conjunction. **The acceptance criterion of SP5 is not met**: the profile is supplied, and the
programme's name `energy_configuration_induces_curvature` is not used. Not done: the link
from matter to the profile; anything beyond a rate (the two places differ by a rate, which has
no holonomy); the transition between the plateaus; several species in one profile; a moving
source.

### The three assemblies (UD-508 to UD-510, 2026-12-29)

`internal_spacetime_reconstruction`, `interacting_operationalSpacetime_from_sigma` and
`universal_operational_causal_cone` each state the theorems named above as one conjunction.
They prove nothing new and do not meet the three acceptance criteria by themselves: the
"Left" entries of the tables stand, and BACKLOG #448 block (6) lists them as (a) to (i).
The places of a group are the fabric's (the author, 2026-12-29).

Two of SP4's gaps closed the same day. `boostD_perp_comp_ne_boost`
(`RecordLayer/PerpendicularBoosts.lean`, UD-511): boosts along perpendicular lines never
compose to a boost; for the family's pair the rotation was already computed (UD-455,
`RecordLayer/BoostRotation.lean`). `heisenbergFlow_scaled_species` (`RecordLayer/SpeciesCone.lean`, UD-512): a
carrier with strengths scaled by `c` is the other at the time `c t`, so a shared cone is an
assumption on the hops.

**SP2's last owed item (UD-520 to UD-522, 2026-12-29).** `record_stops_reading`
(`RecordLayer/RecordStoppedReading.lean`) is UD-390's proof with the clock taken out: a
detector pointer whose observable has small expectation up to `t_a` and large on a window,
and a reading pointer through a window of the detector pointer's angle. The detector pointer
starts at `4/25` in place of `1/12`, which lets the lead before an arrival be about seven
times the arrival's window; the family's resting clocks need `7.8`. The moving clocks of
UD-344 have a lead over window of about twenty, because one lead and one window serve all
four; each is given its own, on the axis where it starts farthest, and the ratio falls to
about six. `torus_family_stopped_readings` (`RecordLayer/FamilyStoppedReadings.lean`): the
twenty stopped counts give `FamilyReadingsNear` within the same `52 Q`, so the family's
charts, fitting points, velocity, interval and limits hold for readings that records have
stopped. Not done: an estimate after the messenger has left, which would let the stopped
count be read at any later time.

**SP3's three owed items (UD-531 to UD-535, 2026-12-30).** (d) *A clock read by both
halves.* On the fibre a pointer's angle depends on its own observable along the carrier's
uncoupled orbit, and that orbit is a product: so a gate between the messenger and one of the
triangles' clocks costs no estimate, only the relabelling that brings those two systems to
the front (`freeShift_cross_copy`, `RecordLayer/SharedClockArena.lean`). Which clock: the
messenger from the origin overtakes no outgoing clock of `sixClockRays`, so the thirteen
clocks are placed `10592 Q k` sites along the first axis; the triangles' gates compare two
clocks' sites and do not see that. The first triangle's outgoing clock then starts at
`8192 Q k`, where the limiting-speed half had a moving clock of its own, and the messenger's
gate with it, with no offset, has the displacement of `torus_family_moving_count`
(`torus_shared_clock_one_arena`). (e) *Starts of non-zero volume.* The two bounds of the
back-action in the corpus (ten pointers, thirty-six pointers) use the carrier only through
its matrix, its observables' norms and its pointers' strengths; stated once for fifty
pointers (`tower_drift`, `RecordLayer/TowerOpenStarts.lean`) they give the forty-seven
(`torus_shared_clock_speed_open_starts`, `torus_shared_clock_open_starts`,
`RecordLayer/SharedClockOpenStarts.lean`). The turning unitary is any unitary of the whole
carrier: product rays alone would be a null set. (f) *A term between pointers.* The tower of
gated pointers with one more torus is again a tower, with the energy
`stopTowerEnergy` = all-coupled + `w(χ₁) (−2⟨M⟩) h₃(ψ₂)`; on the fibre the reading pointer's
displacement is the formula of `record_stops_reading`, read along the whole carrier's
uncoupled orbit (`RecordLayer/TowerStoppedReading.lean`), so the stopped reading of the first
resting clock is a fact of the run with all forty-seven pointers
(`torus_shared_clock_stopped_reading`, `RecordLayer/SharedClockStoppedReading.lean`). Not
done: that last arena off the fibre, where the detector pointer's conserved angle moves; the
meeting of two clocks with its control; more than one shared clock.

**SP4's owed item (g) (UD-536, 2026-12-30).** The pieces were in the corpus, each on its own
arena: the rate is the hop's for every rest energy (`norm_weighted_torus_propagator_le`), and
the species with hop and rest energy multiplied by `c` runs `c` times faster
(`exp_scaled_species`). `torus_three_species_one_arena`
(`RecordLayer/TwoSpeciesOneArena.lean`) puts three messengers with three detector pointers in
one flow, from starts of non-zero volume, by `tower_det_count_open`: the family's messenger
and one of any other rest energy are not recorded at the detector before one time, and the
messenger with the hop `2c`, `c ≥ 2`, is recorded before it. A common cone for all species is
the assumption that their hops are equal. Not done: a term between the carriers (collective
modes).

### SP1: what the survey adds

`abs_freeShift_localChange_sub_le` (UD-485) already carries a pointer's reading through a
local change of the energy, with the factor of UD-489. The weighted form of that one lemma
is what task 4 needs for pointers; the composite's weighted propagator is the open estimate.

## 11. SP6: the integrated theorem and its audit (2026-12-30)

[`RecordLayer/EmergentPhysicalSpacetime.lean`](../CsdLean4/RecordLayer/EmergentPhysicalSpacetime.lean),
`emergent_physical_spacetime_from_sigma` (UD-541): the conjunction of eight theorems, each
taken as it stands. Nothing new is proved in it. It is not a statement about one model, nor
about one family (§11.10). The entries below were corrected after the independent review
(§11.9).

The programme asks, for each principal result, for seven things. They are given below in a
fixed order: **statement**, **reading**, **assumptions consumed**, **supplied target**,
**witness**, **strongest counterexample**, **obligation**. "Supplied target" answers: is the
quantity the result reads already put in by a definition or a hypothesis? The assumptions
listed are the principal ones named in the modules' headers and in the register; they are
not a mechanical trace of every definition used.

### 11.1 `operationalSpacetime_from_sigma` (before the programme; headings 1, 2, 4, 7)

* **Statement.** For every `k ≥ 1`, `Q ≥ 10⁴⁰ k⁸`, `L = 65536 Q k`: nineteen clauses on the
  torus `(ZMod L)³` with the lattice Dirac carrier of hop `2`. Tick counts of gated pointers
  exist at the reading times and are within `12 Q` to `16 Q` of the proper times of the sides
  of a triangle of events; those starts have non-zero measure; the form fixed by six
  triangles' readings is within `47/(100 k)` of the Minkowski form in every entry and has
  signature `(1, 3)` for `k ≥ 2`; a detector at `24576 Q k` sites has counted `0` at
  `t₀ = (6144 Q k − Q)(1 − 1/(1000 k))` for every vector inside the source box (at its
  prepared start), and has a record by `t₁` for the cut messenger.
* **Reading.** Clocks and detectors that are part of one flow form records whose values obey
  the Minkowski relations within stated errors, given the supplied synchronisation, and a
  confined preparation is not recorded at a time about `7 Q` before the cone's time.
* **Assumptions consumed.** UA-1, UA-2 (arena and measure), UA-7 (the flow parameter), UA-8
  (the lattice Dirac law), UA-12, UA-16, UA-17 (clocks on the carrier), UA-25 (places).
* **Supplied target.** Yes, in several places. The events' coordinates are hypotheses, and
  the proper times the readings are compared with are computed from them. The form `gram6`
  is built from the readings with the supplied leg duration `2560 Q k` and the supplied
  speed `3/5`, in the basis of the flow time and the lattice axes, and its signature
  follows from its nearness to the Minkowski form. `restReading` and `movReading` have the
  factor `4` (the hop's speed) in their definitions, and `movReading` subtracts the offsets
  of the Lorentz synchronisation at `3/5`: without them the same counts give `2.5`, not
  `4` (proved 2027-01-01, `torus_moving_group_raw_counts`, UD-552). The clauses "the boost carries one group's times and places to the other's" are
  identities between real expressions; no record is in them. Behind all of it: the lattice
  Dirac law (UA-8), whose dispersion is the relativistic one, is supplied.
* **Witness.** The family itself, every `(Q, k)` in the stated range; starts of non-zero
  `μ_FS ⊗ vol` measure.
* **Strongest counterexample.** `axis_face_same_rate_different_speed` and
  `dirac_lattice_corrections`: off the long-wave window the lattice's directions differ, so
  the cone is round only within the family's errors. `tickClock_six_pointers_error_grows`:
  the reading error grows with the pointers' perturbation. The interval between `t₀` and
  the cone's time `6144 Q k` is not covered. No relation of causal order between records is
  a clause.
* **Obligation.** UO-32: the records' cone as the bound's cone in a limit. A form in
  internally reconstructed coordinates. A synchronisation obtained from records. The errors
  are per `(Q, k)`, `Q ≥ 10⁴⁰ k⁸`; the sets of starts shrink with `k`.

### 11.2 `bell_experiment_in_one_model` with `csd_locality_classification` (SP0; heading 3)

* **Statement.** Thirteen clauses. No response-local measurable model on any probability
  space has the singlet's table at the CHSH settings. The model read after the local chain
  has the singlet's table for every context, does not signal, and is not parameter
  independent for the single state. No list of unitaries on one factor changes any
  expectation on the other, for every state (unitaries of the form `1 ⊗ V` and observables
  `A ⊗ 1` only). On a lattice, outside the cone
  `d ≥ 2e²‖S‖t`, the commutator is at most `2e^{−d}` times the norms. The energy is block
  diagonal in a setting register, which is a constant of the motion. CHSH on the record
  events is `−2√2`.
* **Reading.** Classification A: the records are Bell-nonlocal and operationally causal. The
  record at a fixed state depends on the far setting; the volumes and the expectations a
  unitary on the other factor can change do not. A measurement on the other wing is not
  among the operations covered.
* **Assumptions consumed.** UA-1, UA-2, UA-26.
* **Supplied target.** Yes, for the weights: the basins' arcs are set by the weights of the
  joint ray, which depends on both settings, so `−2√2` is the quantum value carried by the
  volumes; the basin rule is used, not derived. No-signalling for unitaries is the tensor
  product, supplied. What is not supplied is the classification (which notions hold and
  fail).
* **Witness.** `localChainModel` on `KTorus` with Haar measure; `cdfSingletModel`. The
  clauses are on four models (a register energy, a carrier on a graph, the
  sixteen-dimensional two-wing arena, the torus): the theorem's name says "one model" and
  that is not met.
* **Strongest counterexample.** `cdfSingletModel_signals_of_dirac`: with the fibre point
  known the same rule signals. No-signalling rests on the Haar law of the fibre point.
  `cdfReadout_ne_cdfReadoutSwap`: the two orders of forming the record give different single
  outcomes at some states.
* **Obligation.** L11 and L12 (a limit; undecided). Whether each record's fibre point is new:
  `RecordLayer/FibrePointKnowledge.lean` (UD-542, 2026-12-31) shows that a record does tell
  the arc of the fibre point, that the rule signals if the same coordinate is read again,
  and that it does not if the fibre point is independent of the earlier records. LC1
  (UD-545, `RecordLayer/PreparationIndependence.lean`): the exact condition is on the
  conditional law of the fibre point given the history; independence is sufficient and
  more than is needed. The singlet chain as the time-`1` map of a
  block-diagonal energy; a Bell record formed on the lattice.

### 11.3 `nonzero_holonomy_from_records` and `flat_control_from_records` (SP1; heading 8)

* **Statement.** `k ≥ 5`, `Q ≥ 10⁴⁰ k⁸`. On the lattice with a disclination of three
  quadrants times a ring, there are twenty-four open sets of starts around the prepared
  ones such that the runs' facts are recorded, and every three linear maps fitting the
  positions read in the earlier charts to those read in the later charts within `η ≤ Q k`
  have a composite more than `1/2` from the identity. With four quadrants and four maps:
  within `1/2` of it.
* **Reading.** Each run, inside one chart, reads one distance of `8192 Q k` within `22 Q`.
  The positions fitted are the supplied chart coordinates corrected by those readings.
* **Assumptions consumed.** UA-1, UA-2, UA-8, UA-18, UA-20, UA-22, UA-25, and the
  disclinated lattice with its atlas.
* **Supplied target.** Yes, decisively. `coordReading` is the supplied chart coordinate plus
  `8192 Q k` less the reading; the earlier chart's coordinate is the quarter turn of the
  later's by definition (`holoEventIn`), and `flatCoord_overlap` is `rfl`. The turn is the
  atlas's; the records confirm one distance in each run.
* **Witness.** The three-quadrant lattice, each `(Q, k)`; the four-quadrant lattice.
* **Strongest counterexample.** `cone_three_holonomy_far` needs only three maps near the
  quarter turn, so three of the flat lattice's four transitions also compose to a map more
  than `1/2` from the identity: the two theorems differ in how many transitions close the
  loop, which is the lattice's construction. No run crosses a chart boundary or goes round
  the apex. The fit is through two events for a map of the plane, so it cannot fail.
  `rate_chain_closed`: a field of rates has no holonomy, so this is not §11.7's geometry.
* **Obligation.** A holonomy read by carrying a carrier, a frame or a clock round the
  defect. More events than the fit needs. A curvature that comes from the dynamics. Moving
  clocks on the defect lattice; a density of defects; the twenty-four arenas joined.

### 11.4 `internal_spacetime_reconstruction` (SP2; heading 6)

* **Statement.** Twenty-one clauses: a radar record's chart is the Lorentz boost's; two logs
  that are related have a fit, which predicts counts within a bound, and its parameters are
  unique; points fitting the family's twenty readings exist; each reading is of a named
  event; each of the twenty clocks is read by a pointer that a detector pointer switches
  off, the stopped counts within `52 Q`. Clause 21 (UD-552,
  `RecordLayer/FabricSynchronisation.lean`): the moving group's counts read the speed
  `1` with the Lorentz offsets and `5/8` without them.
* **Reading.** From their own counts, observers of the family recover coordinates that are
  related by a boost, and the readings are stopped by records, not by the flow parameter.
* **Assumptions consumed.** UA-1, UA-2, UA-8, UA-11 (the radar idealisations), UA-18,
  UA-25.
* **Supplied target.** Yes. The clocks' places in each group's own frame are the fabric's
  (UA-25, the author's decision), the readings hold the speed `4` and the synchronisation
  offsets, and the boost's speed `3/5` is supplied. `chart_eq_lorentzBoost` assumes that the
  two null coordinates are scaled independently, which is the statement that both observers
  share the null lines.
* **Witness.** The torus family's two groups of five clocks; the radar arenas. The fitting
  point is the event itself. Uniqueness of the fit is in the conjunction only in the limit
  `k → ∞` and for exact radar logs in `1 + 1` dimensions.
* **Strongest counterexample.** `SpacetimeAtlas.transition_not_unique`: the transition
  between charts is not fixed by the records alone. `hasTicks_time_scale`: the unit of time
  is not fixed.
* **Obligation.** The twenty arenas are not one. The dimension is the lattice's. The stopped
  count is stated on a short stretch after each arrival.

### 11.5 `interacting_operationalSpacetime_from_sigma` (SP3; headings 1, 7)

* **Statement.** Fifteen clauses on arenas with one energy (the fourteenth, UD-557: the
  eighteen readings of the six triangles pass the eight tests their form leaves over;
  the fifteenth, UD-565: the same form in the moving group's coordinates is within
  `47/(4 k)` of the Minkowski entries): the metric and the speed in
  one arena; the record and both groups' rates from open starts of non-zero volume; a record
  that stops a clock; forty-seven pointers with one clock read by three of them; one
  stopped reading with forty-nine pointers.
* **Reading.** The metric, the limiting speed and the records are facts of the same runs of
  one energy, for one shared clock.
* **Assumptions consumed.** As §11.1, with UA-20 (a pointer that reads a pointer).
* **Supplied target.** The shared clock's displacement of `10592 Q k` sites is supplied.
* **Witness.** The joined arena, each `(Q, k)`; non-zero volume at each `k`.
* **Strongest counterexample.** `torus_metric_and_speed_one_arena` is at the one prepared
  start. "Joined" is a sum of energies with no term between the halves. The stopped reading
  holds on the fibre only: off it the
  detector pointer's conserved angle moves, and no open set of starts is proved.
* **Obligation.** The stopped reading from starts of non-zero volume; the meeting of two
  clocks joined; more than one shared clock.

### 11.6 `universal_operational_causal_cone` (SP4; headings 4, 5)

* **Statement.** Forty-seven clauses (44 to 47 are LC2's: the other side's detector leaves the observer's pointer; `n` runs have one accessible law; the same coordinate read twice signals; `n` remote operations outside the cone cost `n` tails): the family's cone is round within its errors; the
  weighted propagator bound; clock rates within a bound of the Lorentz rate, with the limit;
  both groups read the limiting speed along and across the motion; boosts compose; three
  messengers in one flow, where the same hop with any rest energy is not recorded before
  the one cone's time and the hop multiplied by `c` is recorded `c` times sooner. Clauses
  20 to 23 (UD-544, 2026-12-31, `RecordLayer/RecordConeOrder.lean`): the cone's order on
  events is a partial order with the reverse triangle inequality for proper time; on the
  torus a reading that moves by more than `4 ‖D‖ e^{−λ m}` under a kick has its
  displacement in the future cone opened by the margin `m`, at the speed
  `2|J| sinh λ / λ`; a pointer's displacement does not tell the kick at a resolution
  before the cone reaches it. Clauses 24 to 26 (UD-546, 2026-12-31,
  `RecordLayer/RecordToRecordCone.lean`): the same for two settings of a remote
  apparatus; in the record network, one pointer's record only after the cone of
  another's has reached it, given a hypothesis on the released carrier. Clauses 27 and
  28 (UD-547, `RecordLayer/RecordNetworkOnLattice.lean`): with the lattice Dirac field
  as that network's carrier the hypothesis is a theorem, and `B`'s record is in the
  future cone of `A`'s. Clause 29: the theorem of BACKLOG #437 (every fibre, any start)
  with the torus as the return carrier. Clause 30 (UD-548,
  `RecordLayer/TwoParticleLatticeWings.lean`): two particles on the torus, any joint ray:
  one wing's reading against the other wing's setting, outside the cone. Clause 31
  (UD-549, `RecordLayer/BellRecordAtTwoSites.lean`): the singlet placed at two sites
  has the singlet's weights and CHSH value there, and the bound of clause 30 holds for
  that ray; the weights are of the ray before the flow. Clause 32 (UD-550,
  `RecordLayer/BellRecordAfterFlow.lean`): after the pair's free flow the weights are
  read, up to the tail, by the carried readings cut to two regions. Clause 33 (UD-551,
  `RecordLayer/ConeLawClassification.lean`): the supplied law is a Clifford family
  exactly when its symbol has the mass shell, so the law is equivalent to the shell
  and is not derived. Clause 34 (UD-553, `RecordLayer/ConeLawForcing.lean`): with two
  internal components, a first-order law carried to its negative has one shell. Clause
  35 (UD-554, `RecordLayer/ConeLawDoubling.lean`): with four, doubled levels and trace
  zero give it, and the family has both. Clause 36 (UD-555,
  `RecordLayer/ConeLawFirstOrder.lean`): given a shell, first order is the clock's
  dilation law. Clause 37 (UD-556): under UA-29 (b) and UA-30 a first-order law on four
  components has one shell. Clauses 38 and 39 (UD-558,
  `RecordLayer/CommonSpeedForcing.lean`): one form for two carriers is one shell for
  their law taken whole, and a doubling that exchanges two carriers forces one speed.
  Clauses 40 and 41 (UD-560, `RecordLayer/SharpConeAtTolerance.lean`): the commutator
  outside every faster cone is below any tolerance after a flow time that does not
  depend on the lattice, and the record's window is the cone's at every tolerance.
  Clauses 42 and 43 (UD-563, `RecordLayer/ConeOrderBoostInvariant.lean`): the cone's
  order is the same in every boosted frame, and a response above the tail puts the
  displacement in the future cone in every boosted frame.
* **Reading.** Clocks, messengers and directions on the one carrier share one cone. Species
  with different hops do not (`cone_species_not_similar`); for clocks of different hops,
  `two_clocks_one_displacement` holds with each clock's lengths in units of its own hop. A reading's dependence on a kick, above an
  explicit tail, implies the cone's order: one half of an order.
* **Assumptions consumed.** UA-8, UA-12, UA-17, UA-25.
* **Supplied target.** Yes: the limiting speed is the hop. A common cone for all species is
  the assumption that their hops are equal.
* **Witness.** The family; the three-species arena. The clock-rate clauses are conditional
  on the count following the level phase; no flow is attached to them in those statements.
* **Strongest counterexample.** In the theorem: `cone_species_not_similar`,
  `torus_three_species_one_arena` (a different hop gives a different cone),
  `phase_and_flowTime_readings_differ`, `boostD_perp_comp_ne_boost`.
* **Obligation.** Why hops would be equal. Collective modes of several carriers (needs a
  term between carriers). The electromagnetic dependency list. For the other rest energy
  only the upper bound is shown: no packet of it is shown to arrive. For the order: the
  relation `HeldBy` between two apparatuses' records placed on the torus; the converse
  (arrival inside the cone) beyond particular preparations; a count in place of a
  displacement at a resolution; the tail removed in a limit (UO-32).

### 11.7 `fabric_profile_read_by_records` (SP5; heading 9, not met)

* **Statement.** Eleven clauses. For `1 ≤ c ≤ 12`: one lattice whose matrix is the family's
  near the origin and `c` times it in a far region; two messengers; from starts of non-zero
  volume the near detector has counted `0` at `T₀` and `1` at `T₁`, the far detector `0` at
  `T₀/c` and `1` at `T₁/c`, and `T₁/c < T₀` for `c ≥ 2`.
* **Reading.** The same experiment at two places of one fabric gives records at times in
  the ratio of the fabric's local factor.
* **Assumptions consumed.** UA-27, with UA-1, UA-2, UA-8.
* **Supplied target.** Yes, wholly. The factor `c` is in the matrix and in the far
  detector's strength, and comes back as `T/c` in the flow parameter.
* **Witness.** `fabricH L Q k c`, each `(Q, k)` and `c`.
* **Strongest counterexample.** No clock is in the arena: the two times are flow times, and
  a far clock scaled with the fabric would count the same ticks to the arrival as the near
  one. No record compares the two places. The programme's own criterion: a changed
  coefficient alone is insufficient. `rate_chain_closed`: the two places differ by a rate, which has no
  holonomy. `isTickCount_time_scale`: one factor everywhere is a change of unit.
* **Obligation.** The link from matter to the profile (deferred with the field equations).
  Relative acceleration, tides, bending. Several species in one profile. A moving source.

### 11.8 The eleven headings

1. Record formation: established on the family (§11.1, §11.5); non-zero volume for some
   clauses, open sets or single starts for others.
2. Causal relations between records: an event with its control, a remote record at the
   cone's rate, a time before which there is no record (§11.1). The cone's order on events
   is a partial order, and a reading that depends on a kick above an explicit tail is
   after it in that order (§11.6, UD-544). One record after another, in the cone, is
   proved in the record network under a hypothesis on the released carrier (UD-546),
   and on the lattice with that hypothesis proved (UD-547): a record that depends on an
   earlier one through the carrier is in its future cone.
3. Nonlocality and intervention locality: classified (§11.2); L11, L12 undecided; not one
   model.
4. An attainable limiting speed: a bound and an arrival (§11.1, §11.6); the speed is the
   hop, supplied, and the moving group's reading uses a supplied synchronisation.
5. A shared cone: for one carrier; for species, only with equal hops (§11.6).
6. Internal coordinates: fitting points exist, with places and synchronisation supplied
   (§11.4).
7. A Lorentzian form from records: within `47/(100 k)`, in the latent basis, with supplied
   duration and speed (§11.1, §11.5).
8. Identifiable curvature: the atlas of a constructed defect, with one distance per chart
   confirmed by records (§11.3). Not a derived curvature, and not a transport round the
   defect.
9. Curvature depending on the energy distribution: **not established** (§11.7).
10. Approximations and limits: errors explicit in `Q` and `k`; limits in `k`; no continuum
    limit; `Q ≥ 10⁴⁰ k⁸`.
11. Remaining assumptions: UA-1 to UA-27, the principal ones under each result above.

### 11.9 The independent review

Carried out 2026-12-30 by a separate reviewer with read access only, briefed to find where
a statement proves less than its header or name says, and given the files, not the audit
above. Its citations were checked against the source before being used here: the
definitions `coordReading`, `holoEventIn`, `flatCoord_overlap`, `gram6`, `restReading`,
`movReading`, the hypotheses of `clock_rate_tendsto_lorentz`, and the bounds on `k` were read
and are as it reports. It found no hypothesis in the integrated theorem and no vacuous
conjunct. Its findings, in its order of severity, with what was done:

1. **The holonomy is the atlas's, not the records'.** Accepted; §11.3 and the module's
   heading 8 reworded.
2. **The Lorentzian form is in latent coordinates with supplied duration and speed.**
   Accepted; §11.1 and heading 7 reworded.
3. **"No operation on one wing changes any expectation on the other" was too strong.**
   Accepted: unitaries `1 ⊗ V` only, and the same theorem proves the record at a fixed
   state depends on the far setting.
4. **The moving group's reading of the limiting speed uses a supplied synchronisation.**
   Accepted; heading 4 reworded.
5. **"The fit is unique up to the transition" had no conjunct behind it.** Accepted; the
   sentence is removed.
6. **The fabric's profile is "read" only in the flow parameter.** Accepted; §11.7 and
   heading 9 reworded.
7. **"The same family of carriers" and the bounds on `k` were wrong.** Accepted; the
   module's scope section rewritten.
8. **`bell_experiment_in_one_model` is not one model.** Accepted and recorded in §11.2. The
   theorem's name is unchanged; its own header already lists the separate models.
9. **"Nothing confined is recorded before the cone's time" was too strong.** Accepted: one
   detector, the time `t₀`, about `7 Q` early.
10. **`clock_rate_tendsto_lorentz` is a conditional limit, not a limit in `k`.** Accepted.
11. **No causal order on records is proved.** Accepted; stated under heading 2. Answered in
    part on 2026-12-31 (UD-544): dependence of a reading on a kick implies the cone's
    order, with a tail and a margin.

What the reviewer says a hostile reader would call put in by hand, beyond the above: the
Lorentz form is in the energy (the lattice Dirac law with its Clifford matrices); every
reading window is placed in the flow parameter (UA-7); the Bell value is the Born weights
through the basins; the scale `Q ≥ 10⁴⁰ k⁸` and the shrinking sets of starts say nothing
about robustness at a fixed tolerance; two of the fits cannot fail. Each is now in the
module's list of what is supplied or in the entries above. The reviewer did not read in full
the statements of `torus_shared_clock_one_arena`, `torus_shared_clock_speed_open_starts`,
`torus_shared_clock_stopped_reading`, `place_shift_window`, `two_clocks_one_displacement`,
`clock_reading_interval`, `lorentzian_null_boundary_round` and `torus_family_triangle_dir`;
those are not reviewed. **Read in full on 2026-12-31 for the LC0 audit**
([`lorentzian-causality-programme.md`](lorentzian-causality-programme.md) §5): none is
vacuous; the metric clauses of `torus_shared_clock_one_arena` are at the two prepared
starts only; `place_shift_window` has the fabric's factor as a hypothesis;
`two_clocks_one_displacement` measures each clock's displacement in units of its own
hop, so clocks of different hops do not share a cone in one set of units;
`torus_family_triangle_dir` takes the events' displacements as hypotheses with a free
direction.

### 11.10 What the integrated theorem does not say

* That one flow has all the properties. The Bell experiment, the disclinated lattice and
  the fabric with a profile are separate arenas from the joined arena of §11.5, and the
  radar records and wall runs are separate from the torus.
* That spacetime is derived without relativistic input. The energy is the lattice Dirac
  law; what is shown is that records formed under it are consistent with the Minkowski
  relations within stated errors, with the places and the synchronisation supplied.
* Anything about Einstein's field equations. The programme forbids that work until the
  author has reviewed this section.

References: `specs/BACKLOG.md` #298, #444, #445, #446;
[`unified-record-spacetime-plan.md`](unified-record-spacetime-plan.md) (§1, §9, UO-18, UO-19,
UO-26 to UO-32); [`unified-m7-feasibility.md`](unified-m7-feasibility.md);
[`future-work.md`](future-work.md).
