# The Lorentzian Causality programme (LC): specification and the LC0 audit

**Status:** the author's programme "Emergence of Lorentzian Spacetime and Relativistic
Causality from Sigma" (given 2026-12-31). BACKLOG #449. It follows the programme of
BACKLOG #448 (SP0 to SP6), whose integrated theorem is
`emergent_physical_spacetime_from_sigma`
([`RecordLayer/EmergentPhysicalSpacetime.lean`](../CsdLean4/RecordLayer/EmergentPhysicalSpacetime.lean))
and whose audit is [`operational-spacetime-architecture.md`](operational-spacetime-architecture.md)
§11. This file holds the programme's terms (§1), the LC0 audit (§2 to §7) and the
cross-reference to the backlog (§8). LC0 adds no Lean and no physical model.

## 1. The programme

### 1.1 Objective

Determine whether the fundamental dynamics of `Σ` can support a regime in which:

1. physical reality consists of definite evolving configurations;
2. composite systems have nonseparable physical structure able to reproduce Bell
   correlations;
3. physical records emerge from the underlying dynamics;
4. operational observers cannot use that nonseparability to communicate outside the
   emergent causal cone;
5. a universal limiting speed of controllable information transfer emerges from the
   properties of `Σ`;
6. physical observers reconstruct compatible Lorentzian spacetime geometry from their own
   records;
7. these properties coexist in a common dynamical model.

### 1.2 Rules (the author's, condensed)

* Keep apart: fundamental physical assumptions, mathematical definitions, derived results,
  conditional theorems, explicit constructions, counterexamples, physical interpretations,
  outstanding empirical requirements.
* No hypothesis that contains the desired conclusion without naming it. In particular, not
  silently assumed: Lorentz invariance; a universal limiting speed; a common propagation
  coefficient; Minkowski geometry; statistical independence of successive preparations;
  operational no-signalling; a preferred synchronisation convention; the continuum limit.
  Existing assumptions may be used for conditional results and stay visible.
* `Σ` may be nonseparable. Bell locality is not imposed. Ontological dependence,
  statistical correlation, controllable causal influence and information transfer are kept
  apart.
* A negative theorem, an obstruction or a counterexample is a successful result.
* The author's decisions stand (UA-23, UA-25, UA-26, UA-27, UA-28; since 2027-01-01 also
  UA-29, UA-30 and UA-31, §20 and §26) unless a mathematical
  contradiction requires otherwise. Posit 1 and UO-20 keep their status. The closed
  composite Born-law programme is not reopened.
* Lean 4, the repository's Mathlib; no `sorry`, no `admit`, no new axioms; reuse existing
  declarations; concrete nonempty witnesses; regression tests for failed stronger claims;
  extend the existing arena in preference to disconnected models; existing results intact;
  builds and guards run; backlog, architecture and assumption records updated.
* For every proposed theorem, attempt a counterexample first.
* Every task reports: (1) question, (2) existing results, (3) proposed statements, (4) proof
  or counterexample, (5) Lean declarations, (6) assumptions consumed, (7) what it
  establishes physically, (8) what remains, (9) recommended next action.
* An objective is not complete because a theorem of that name exists.
* Not during this programme: Einstein's field equations, gravitational dynamics,
  cosmology, quantum gravity.

### 1.3 Tasks

LC0 (the audit, §2 to §7) and LC1 (independence of the incoming pair, §9) have been given
and done. Item M2 of §7 was then taken on the author's word "continue" (§10), and after it the
first step of M1 (§11), its first statement for a pair (§12) and the Bell record's
weights at two sites (§13) and after the flow (§14); then item M3 at the symbol (§15), item M4 (§16), the search of M3 (§17, §18, §19), the two assumptions it led to (§20), item M5 (§21), the search for the common speed
(§22) and item M6 (§23). The state after all of these is §24. §25 works through
the open items of §24.4, each surveyed first. §26 records the author's decisions
on items 1 and 5 and does item 5. §27 has two wing detectors. §28 formalises "First order is
defined by what was first" in both readings. §29 has the flow that prepares the pair (M7 (b)). §30 places it on
the lattice and lists the chain of M1 as it stands. §31 makes that chain the
time-1 map of one energy. LC2 (a framework for operational no-signalling) was then given and is §32. §33 joins its classes to the cone. §7 proposes an order for what follows; the author sets the tasks.

## 2. LC0: the question and the method

**Question.** Starting from `emergent_physical_spacetime_from_sigma`, what does each
supporting statement rest on, and what is the least further mathematics a credible claim of
emergence needs?

**Method.** The eight conjuncts were followed to their own statements and to the
definitions the earlier review found decisive (`gram6`, `restReading`, `movReading`,
`coordReading`, `holoEventIn`, `clockVel`, `cdfSingletModel`, `fabricH`). The eight
declarations the independent review did not read in full were read in full for this audit
(§5). Architecture §11 and its eleven accepted findings are taken as read and are not
repeated; this file adds to them. Nothing in Lean changes except the wording of one
header (§6); no declaration is added or altered.

**Classes.** A: derived from the established fundamental assumptions. B: derived
conditionally on further physical assumptions. C: shown by a particular constructed
example. D: supplied through definitions or preparation choices. E: open. F: disproved in
the proposed generality.

## 3. The dependency map

For each component: the strongest existing result, its class, what it consumes, and what is
supplied. Module names are under `CsdLean4/RecordLayer/` unless a folder is given.

| # | Component | Strongest existing result | Class | Rests on / supplied |
|---|---|---|---|---|
| 1 | Ontic dynamics | One time-independent energy on `ℂℙᴺ × tori` generates a flow that preserves the symplectic volume; a run is one trajectory (`RecordNet.dynamics`, the tower arenas, `ClockedProtocol.lean`). | D, with A for its consequences | UA-1 (arena), UA-5, UA-8 (the energies are chosen). Definiteness and determinism hold by construction. |
| 2 | Composite nonseparability | No response-local measurable model has the singlet's table (`bell_experiment_in_one_model`, clause 1): A, a theorem of mathematics. A model that has it: `localChainModel`, `cdfSingletModel`: C. | A and C | UA-26 (one record against both). The basins' arcs are set by the joint ray's weights, which depend on both settings: this is where the nonseparability is put (D). |
| 3 | Preparation measures | `μ_FS` is the only `U(N)`-invariant probability measure on the base; the product `δ ⊗ Haar` is the disintegration of the ontic measure; the isolated flow leaves the fibre's law alone (`epistemicMeasure_equivariant`). | A given UA-2 | UA-2, UA-3. Independence of a new pair's fibre point from the apparatus: UA-28, assumed (B for what follows from it). |
| 4 | Measurement settings | A setting register that is a constant of the motion of a block-diagonal energy (`heisenbergFlow_setting`, `BellApparatusInArena.lean`): C. Elsewhere settings are parameters of the rule: D. Settings chosen from the apparatus's earlier state: allowed in `no_signalling_of_pairs_fibre_point`, B. | C, D, B | The setting is not produced by a mechanism in the same flow as the Bell record. |
| 5 | Outcome selection | The record is the basin of (ray, fibre point); basin volumes are the Born weights. | D | Posit 1, UO-20 (status kept). UA-24 for the smooth detector's calibration. The CHSH value `−2√2` is the Born weights carried by the volumes. |
| 6 | Persistent records | Tick counts of gated pointers exist as facts of a run at stated reading times; a record stops a clock's reading; forty-seven pointers on one energy. | C | Non-zero volume of starts for the rates and the arrival (`torus_shared_clock_speed_open_starts`); the prepared start alone for the metric clauses; the fibre alone for the stopped reading. |
| 7 | No-signalling | (a) Unitaries `1 ⊗ V` change no expectation of `A ⊗ 1`: A given the tensor structure (UA-9). (b) The record rule does not signal under the Haar law: A for `cdfSingletModel`. (c) With a used apparatus: B, under UA-28 (`no_signalling_of_pairs_fibre_point`). (d) "No operation learns the fibre point": **F** (`cdfSingletModel_signals_of_prior_record`, `cdfSingletModel_signals_of_dirac`). | A, B, F | Not covered: a measurement on the other wing as the operation, in a flow (E). |
| 8 | Spatial propagation | `‖e^{λw} e^{−itH} e^{−λw}‖ ≤ e^{2|J| sinh(λ) t}` for the lattice Dirac energy of any Clifford family, any rest energy, every direction (`norm_weighted_torus_propagator_le_sqrt`). | B (on UA-8) | A bound. Arrival is C: the family's cut packet is recorded by `t₁`; for another rest energy only the bound is shown. |
| 9 | Causal ordering | The cone's order is a partial order: A (mathematics). A reading's dependence on a kick above a tail implies that order (`mem_futureCone_of_response`): B (on UA-8). An order between recorded events from the energy (`RecordNet.network_order`): C, with no places. | A, B, C; E for the rest | The order of flow times is supplied (UA-7): D. Open: `HeldBy` placed on the torus; the converse; the sharp cone (UO-32, L11, L12). |
| 10 | Clock construction | A two-level clock on the carrier whose count follows the level phase within stated errors (`torus_family_triangle_dir`, the family's clocks): C. Its rate is the Lorentz rate within a bound, given that the count follows the phase (`clock_rate_sub_lorentz_le`, `clock_reading_interval`): B. | C, B | The Lorentz rate is the lattice Dirac dispersion `√(μ² + …)`, supplied with UA-8 (D). Clock velocities (`3/5`) are prepared. |
| 11 | Synchronisation | None derived. The resting group's clocks start at flow time `0`; the moving group's readings subtract the Lorentz offsets at `3/5` (`movReading`). *Corrected 2027-01-01 (§16):* the audit missed that the freedom `ε` and the round trip's independence of it were already proved (`chartEps_eq_iff_chart`, `eps_out_add_back`), and that a moving clock's round trip is read in a flow (`torus_moving_radar_one_run`). | D; A for the freedom | UA-25. A synchronisation from records: excluded as the source by UA-25; a comparison only. |
| 12 | Coordinate reconstruction | Points fitting the family's twenty readings exist (`torus_family_fitting_points`): C, the fitting point being the event. A radar record's chart is the boost's (`chart_eq_lorentzBoost`): B, in `1 + 1`, on UA-11. | C, B | Places are the fabric's (UA-25): D. The fit is unique only in a limit and for exact logs. Transition not fixed by records (`transition_not_unique`, `MetricConditions.lean`). |
| 13 | Lorentzian metric reconstruction | The cone theorem (`hyperbolicNorm_lorentzian`, `lorentzian_null_boundary_round`): A as mathematics; its hypotheses are the content. The form from six triangles' counts is within `47/(100k)` of the Minkowski form: C. | A (mathematics), C | In the latent basis, with the supplied leg duration and speed: D. A form in reconstructed coordinates: E. |
| 14 | Lorentz transformations | Boosts along a line compose, perpendicular boosts do not compose to a boost: A (identities, no record). Two groups' readings related by the boost at `3/5`: C. | A, C | The boost's speed is supplied; the moving group's readings hold the offsets: D. A boost obtained from two groups' records with no supplied speed: E. |
| 15 | Universal propagation speed | For one hop `J`, every rest energy and Clifford family has the rate `2|J|`: B (on UA-8). Across species with different hops: **F** (`cone_species_not_similar`; `torus_three_species_one_arena`: the hop times `c` is recorded `c` times sooner). | B, F | The speed is the hop, supplied. Why hops would be equal: E. |
| 16 | Continuum limits | None. Errors are explicit at each `(Q, k)` with `Q ≥ 10⁴⁰ k⁸`; `clock_rate_tendsto_lorentz` is a conditional limit; the sets of starts shrink with `k`. | E | UO-32. |

**Coexistence (objective 7): E.** The Bell record is on a register arena and the two-wing
arena of `LF6`; the metric, the speed and the shared clock are on the joined torus arena;
the defect and the fabric profile are on their own lattices; the radar charts are on the
radar arenas. No flow has a Bell record, a clock and a messenger together.

## 4. The points the programme asks to be examined

* **The lattice Dirac energy and its Clifford structure.** Supplied (UA-8). It carries the
  relativistic dispersion, so the clocks' Lorentz rates (10), the round cone at long waves
  (8) and the Minkowski relations of the counts (13) are consequences of a law chosen with
  that shape. Not established: which features of the law are needed. No classification of
  the lattice energies that give these consequences exists in the corpus.
* **The common hopping coefficient.** One `J` serves all axes (isotropy is put in) and all
  the family's carriers. With unequal hops the cones differ (15, F); with equal hops the
  bound's cone is one. Equal hops are an assumption.
* **Prepared clock velocities.** `3/5` of the lattice speed, along an axis or along
  `(±2, ±2, ±1)/3` and its permutations (`torus_family_triangle_dir`). No other speed
  enters a metric clause.
* **Supplied chart positions and event coordinates.** The triangle's events are hypotheses
  (`hpq`, `hqs`), with a free unit vector `n` that is not tied to the lattice direction
  `d` (§5, item 8). The proper times the counts are compared with are computed from those
  hypotheses.
* **Reading windows in flow time.** Every reading time is a window of the flow parameter
  (UA-7), except the readings stopped by a detector's record (SP2 (b), SP3 (f)), which hold
  on the fibre.
* **Lorentz synchronisation offsets.** In `movReading`'s definition, with the speed `4`.
* **The Born-weighted basin construction.** Component 5: supplied.
* **Independence of incoming fibre coordinates.** UA-28: assumed. Sufficient for
  no-signalling with a used apparatus; not shown necessary (§6).
* **Separate arenas.** The paragraph on coexistence above; architecture §11.10.
* **Bounds against arrivals.** 8 and 9: the cone is a bound for every preparation and an
  arrival for one. `t₀` is about `7 Q` before the cone's time; the interval between is not
  covered.
* **UO-32, L11, L12.** Open. What exists is a bound with an exponential tail
  (`norm_commutator_le_exp_neg`, `abs_arenaObs_kick_sub_outside_cone`); no statement
  removes the tail in a limit, and none identifies the records' cone with the bound's.
  *Corrected 2027-01-01 (§23):* the last two clauses were wrong.
  `torus_confined_messenger_record` (UD-384) has the record's window with both ends at
  the cone's rate and a lower end for every confined preparation, and
  `torus_one_arena_rates_tendsto` the limit; on a ring the tail falls as `exp(−κ t)`
  outside every faster cone (`abs_arenaObs_dirac_kick_sub_le_of_outside`).

## 5. The eight declarations not read by the independent review

Each statement was read in full. None has a hidden hypothesis that makes it vacuous. What
each proves, against its name:

1. `torus_shared_clock_one_arena` (`SharedClockArena.lean`). Five clauses, all **at the two
   prepared starts** (`shStart … (famVec L Q k 0)` and `… 1`), not on a set of starts. The
   reading times are windows of the flow parameter. The form is `gram6` with the supplied
   `2560 Q k`. The speed clauses compare supplied distances (`2560`, `24576`, `1280`,
   `3200` times `Q k`) over counted times with `2 · 2`, and the moving group's use
   `movReading` with supplied offsets (`9`, `8`, `−27/2`, `−12`). The shared clock's clause
   is one more pointer's count used in the same formula with the offset `8`. Class C, with
   the supplied parts of class D. "Shared" means read by three pointers; it is one clock.
2. `torus_shared_clock_speed_open_starts` (`SharedClockOpenStarts.lean`). The start sets
   have non-zero tower volume, with tolerances `1/(10⁹ k)` and `1/(10¹⁵ k²)` that shrink
   with `k`: positivity, no lower bound on the fraction. The count `0` at `t₀` holds for
   every vector in the range of the source projector. The rates as in item 1. The metric
   clauses are not in it. Class C.
3. `torus_shared_clock_stopped_reading` (`SharedClockStoppedReading.lean`). Clause 1 is an
   `iff` between two ways of writing a tick count and carries no physics. Clause 2 is at
   the one prepared start, on the fibre: the reading is within `30 Q` of `4 T`, the `4`
   being in `restReading`. Class C.
4. `place_shift_window` (`PlaceReadsLocalLaw.lean`). A conditional transfer statement: its
   hypothesis `hε` is that `K`'s propagator at `s/c` is close to `H`'s at `s` on the moved
   subspace. The conclusion, a pointer displaced at `u/c`, restates that scaling for a
   pointer of strength scaled by `c`. Its title, "a place reads its local law", is stronger
   than this: the factor `c` enters as a hypothesis and leaves as `u/c`. Class B, with the
   target supplied.
5. `two_clocks_one_displacement` (`ObserverUniversality.lean`). Conditional on each count
   being within `B` of its level phase (no flow in the statement) and on **both**
   `q − p = (t, t · clockVel J μ₀ k)` and `q − p = (t, t · clockVel J′ μ₀′ k′)`.
   `clockVel` is the group velocity divided by the clock's own lattice speed `2J`. So for
   `J ≠ J′` the common displacement is common only after each clock's lengths are divided
   by its own speed: the two clocks do not then share a cone in one set of units. The
   statement is about the dispersion relation's form; it is not evidence of a universal
   speed. Class B; the earlier audit's "two clocks with different hops read one
   displacement" needs this qualification.
6. `clock_reading_interval` (`ClockReadingAnySpeed.lean`). Conditional on the count
   following the level phase. The conclusion is the identity
   `(level splitting) · t = (μ₁ − μ₀) · proper time` of the lattice Dirac dispersion, with
   errors. Class B; the Lorentzian content is the dispersion's (D).
7. `lorentzian_null_boundary_round` (`GeneralConeRigidity.lean`). Mathematics, in every
   dimension, no record in it. Its hypotheses (positive polarizability, strict
   hyperbolicity, vanishing on the boundary) are the content: positive polarizability is
   the parallelogram-type identity that makes a form exist. Class A as mathematics; as
   physics it is conditional on a separation with those properties, which no record
   statement supplies exactly.
8. `torus_family_triangle_dir` (`TriangleVelocityFamily.lean`). Existence of six tick
   counts (`IsMeetCount`) at reading times in windows of the flow parameter, with readings
   within `15 Q`, `16 Q`, `19 Q` of the proper times of displacements **given as
   hypotheses** with a free unit vector `n`; `n` is not related to `d` in the statement.
   The directions are the integer vectors of squared length `9` with some entry of size at
   least `2`. Class C, the events' coordinates of class D.

**Consequence for the audit.** Architecture §11.6 says clocks, messengers and directions
"share one cone". Item 5 shows that for clocks of different hops the sharing is in units
scaled by each hop. §11.6 is otherwise unchanged by these readings.

## 6. The equivalence language in `FibrePointKnowledge.lean`

The header said: "No-signalling for a later record is equivalent, in these models, to the
fibre point of that record being new." The formal results are:

* **Sufficiency, general.** If the fibre point is independent of the earlier records (a
  product law) and the rule does not signal under its law, no event of the earlier records
  gives a signal (`no_signalling_of_new_fibre_point`; with the rule and settings depending
  on the apparatus, `no_signalling_of_pairs_fibre_point`).
* **One failure, particular.** For `cdfSingletModel`, the law after one earlier record on
  the same coordinate signals (`cdfSingletModel_signals_of_prior_record`).

No necessity is proved, and necessity is false as stated. What no-signalling on every
event of the earlier records needs is that the conditional law of the fibre point, given
the earlier records, does not signal for almost every value of those records. Independence
is one way to have that; a conditional law that varies with the earlier records and does
not signal for any of them is another. So "equivalent" claimed more than was proved. The
header is corrected with this audit (sufficiency, one counterexample, no equivalence), and
its sentence "each record is formed on a fibre point that no earlier record has read" is
replaced, since the author's decision of 2026-12-31 is that repeat readings of one system
are related. The characterisation by conditional laws is not in Lean; it is item M7 below.

## 7. The minimum remaining mathematics for a credible claim of emergence

In order of how much the claim depends on each. "Credible" here means: a hostile reader
cannot point to the conclusion among the hypotheses without that hypothesis being named as
an assumption about `Σ`.

* **M1. One flow (objective 7).** A Bell pair, two apparatuses with their setting
  mechanisms, clocks and a messenger on the torus, one energy. At least: a Bell record
  formed at two separated sites of the lattice, with the no-signalling and cone statements
  for that flow. Without it the seven objectives are shown on different arenas.
* **M2. No-signalling for records, in the flow (done in part, §10).** (a) The other wing's operation taken as
  a measurement with a record, not only a unitary. (b) The relation between two
  apparatuses' records (`HeldBy`) placed on the torus, with "dependence implies the cone's
  order" for it. Component 7 (E part) and component 9.
* **M3. The assumption behind the cone, named and made minimal (objectives 5, 6).** A
  classification: which lattice energies on the torus have a round cone and Lorentz clock
  rates at long waves. Expected shape: isotropy of the hop, one hop for all carriers, and a
  first-order (Clifford) law are each needed, with a counterexample when each is dropped.
  The outcome is either a mechanism or, more likely, the explicit fundamental assumption
  that replaces "Lorentz invariance is supplied by UA-8". Component 15's F stands as the
  obstruction for unequal hops. **Done at the symbol (§15, 2027-01-01):** isotropy of
  the hop turned out not to be needed; the named assumption is first order plus one
  energy magnitude for all internal states, which is the mass shell.
* **M4. Synchronisation from records (objective 6).** A procedure inside the flow (a
  slowly carried clock, or messengers out and back with recorded times), the offsets it
  gives, and the moving group's reading of the speed with those offsets. With it, the test
  that only convention-free quantities (round-trip times) are claimed. **Done as far as
  UA-25 allows (§16, 2027-01-01):** most of it was in the corpus; the one-way reading is
  now proved to hold the synchronisation.
* **M5. The form in reconstructed coordinates, from a fit that can fail.** More events
  than the fit has parameters; the form in the coordinates the observers fit; signature
  from the records.
* **M6. The sharp cone and a limit (UO-32, L11, L12; component 16).** A statement at a
  fixed tolerance in which the tail and the margin go to zero against the scale, and the
  records' cone is the bound's.
* **M7. Independence of the incoming fibre point (UA-28).** ~~(a) The characterisation of
  §6 in Lean, with a regression test.~~ **Done in LC1 (§9).** (b) Whether the dynamics
  gives the independence: answered in LC1 at the level of laws and maps (it follows from
  an initial product law and from the history not reading the coordinate, both assumed);
  still owed is a flow of the corpus that prepares a pair from an unread coordinate.
  **Done in the sense available (§25.4, §29, 2027-01-01):** a flow of one energy prepares
  the singlet from a product ray, and a coordinate no flow has touched keeps its product
  law with a used apparatus. Kept, not produced.
* **Not on this list, by the author's rules:** outcome selection (component 5; Posit 1 and
  UO-20 keep their status); the fabric's profile and matter (UA-27; no field equations).

**A proposed order of LC tasks** (the author sets them): M7 (a) first, since it is small
and makes §6 a theorem; then M2 (b) and M2 (a); then M1, which the two before it prepare;
then M3; then M4 and M5 together; M6 last.

## 8. Cross-reference

(The report of LC1 is §9, after this section.)

* BACKLOG #449: this programme. #448: SP0 to SP6, its residues, and the author's review of
  architecture §11 (2026-12-31). #447: the integration row and the holonomy's history.
  #446: the cone route. #445: the measurement programme (the reused pointer, UA-24).
* [`operational-spacetime-architecture.md`](operational-spacetime-architecture.md): §9
  (locality, the twelve notions), §10 (the survey of SP2 to SP5), §11 (the audit and the
  independent review).
* [`unified-record-spacetime-plan.md`](unified-record-spacetime-plan.md): UA-1 to UA-31;
  UD-493 to UD-544 for the SP programme; UO-20, UO-32.
* Lean: `RecordLayer/EmergentPhysicalSpacetime.lean`, `LocalityCapstone.lean`,
  `BellApparatusInArena.lean`, `FibrePointKnowledge.lean`, `RecordConeOrder.lean`,
  `UniversalCausalCone.lean`, `InternalSpacetimeReconstruction.lean`,
  `InteractingOperationalSpacetime.lean`, `NonzeroHolonomyFromRecords.lean`,
  `FabricProfileGeometry.lean`, `OperationalSpacetimeFromSigma.lean`.

## 9. LC1: independence of the incoming pair from the apparatus's history (2026-12-31)

Lean: [`RecordLayer/PreparationIndependence.lean`](../CsdLean4/RecordLayer/PreparationIndependence.lean)
(UD-545). No new assumption.

**1. Question.** Where does the statistical independence of an incoming pair's fibre point
from the apparatus's history come from, is it needed for no-signalling, and how much of it?

**2. Existing results.** `no_signalling_of_new_fibre_point` and
`no_signalling_of_pairs_fibre_point` (independence is sufficient);
`cdfSingletModel_signals_of_prior_record` (one dependent law signals);
`epistemicMeasure_equivariant` (the isolated flow keeps the fibre's law);
`volume_chainHistory` (new pointers: a product law); `resetHistory_yesCount`,
`ReusedPointer.lean` (one pointer reused: runs related). UA-2, UA-26, UA-28.

**3 to 5. Statements, proofs, declarations**, by the task's ten points.

1. *State spaces.* `Ω` holds the source's non-fibre state, the apparatus, the accessible
   environment, the earlier records and the setting devices; records and settings are
   functions of `Ω`. `Λ` holds the incoming pair's fibre point. No further structure on `Ω`
   is used, so the theorems hold however it is divided.
2. *Independence.* `PrepIndependent π`: every rectangle's weight times the total is the
   product of its sides' weights. `prepIndependent_prod`, `PrepIndependent.eq_prod`. The
   conditional form: the joint law is `ν ⊗ₘ κ`, and independence is a constant `κ`.
3. *What follows from the dynamics.* `prepared_pair_independent_of_history`: a product law
   stays a product law if the history moves by a map of the history alone and the fibre
   point by a map, possibly depending on the history, that preserves the fibre's law.
   What must be assumed: the product law at one time, and that the history's motion does
   not read the coordinate.
4. *An isolated source and apparatus.* The case of point 3 with the fibre's map independent
   of the history. Independence is preserved exactly.
5. *Mixing and coarse-graining.* Exact, not approximate:
   `turned_fibre_independent_of_history` (an invariant law turned by a history-dependent
   amount) and `refreshed_fibre_independent_of_read_coordinate` (a read coordinate plus an
   unread invariant one is independent of the history and of the read coordinate). No
   approximate statement from a mixing rate is derived; `signalling_advantage_le_preparation_error`
   is what would turn one into a bound.
6. *Invertible dynamics keeps the information.* `fibre_function_of_history_zero_one`: a
   fibre point that is a function of the complete history and independent of it is fixed.
   So a read coordinate is made new only by a coordinate the history does not hold, and the
   dependence then sits in the pair (read coordinate, unread coordinate), which is not lost.
7. *Is independence necessary?* No. `cdfSingletModel_noSignalling_window`: the singlet's
   rule does not signal under the volume on any window `(c, 1 − c]`, `c ≤ 1/2`.
   `correlated_preparation_no_signalling`: a preparation that is not independent and gives
   no signal on any event of the earlier record, for all settings.
8. *The weakest sufficient condition.* `conditional_fibre_law_no_signalling`: almost every
   conditional law does not signal for the rule in force. `history_rect_eq_iff_conditional`:
   for fixed outcome events this is also necessary.
9. *Stability.* `signalling_advantage_le_preparation_error`: within `ε` of a law that does
   not tell `A` from `A'` gives weights of `E × A` and `E × A'` within `2 ε ν(E)`.
10. *The same-coordinate counterexample as a preparation.* `reusedLaw`,
    `reused_fibre_signalling_obstruction`: the diagonal law is a legitimate joint law, the
    conditioning event is the earlier record of wing A, and the signal is the earlier one.
    It is admissible as mathematics. Physically it requires the new pair to carry the
    coordinate the earlier pair carried; UA-28 excludes that, and nothing in the corpus
    builds it.

**Counterexamples attempted first.** For "independence is necessary": found (point 7). For
"a product law is preserved by any measure-preserving joint flow": false in general, since
a flow that lets the history read the coordinate creates dependence; the hypothesis that
the history's map is of the history alone is what excludes it, and point 6 is the limit.

**6. Assumptions consumed.** UA-2 (the fibre's invariant law), UA-26 (the record rule of
the singlet). UA-28 is examined, not used, except where its theorem is quoted in the
assembly.

**7. What it establishes.** No-signalling with earlier records is a property of the
conditional law of the incoming fibre point, and is exactly that almost every conditional
law does not signal. Independence gives it and is more than it. A small departure costs at
most twice its size. Independence, once present, survives every motion that does not let
the history read the coordinate, including turning the coordinate by what the history
knows. A coordinate the history has read cannot be made independent again by the history's
own dynamics.

**The status of UA-28.**

* Derived under existing assumptions: **no**. It follows from two further statements: one
  product law between the history and the coordinate the pair will carry, and the history
  not reading that coordinate before the measurement.
* Sufficient as an additional principle: **yes**.
* Stronger than necessary: **yes** (points 7 and 8).
* Insufficient: **no**, for the rules treated.
* Inconsistent with an existing construction: **no**. The reset and reused pointers reuse
  the apparatus's coordinate on successive carriers, with no second wing; UA-28 is about
  the pair's.

**8. What remains.** A flow of the corpus that prepares a pair from a coordinate the
apparatus has not read (M7 (b)). Which conditional laws keep the singlet's table as well as
no-signalling. A stability bound in total variation integrated over the history. An
approximate independence from a mixing rate. One exceptional null set for all settings.

**9. Recommended next action.** M2 of §7: no-signalling when the other wing's operation is
a measurement, and the relation between two apparatuses' records placed on the torus. No
change to the later tasks is required by LC1; it removes M7 (a) from the list and reduces
M7 (b) to the construction of one flow.

## 10. Item M2: a remote apparatus's setting, and one record after another (2026-12-31)

Lean: [`RecordLayer/RecordToRecordCone.lean`](../CsdLean4/RecordLayer/RecordToRecordCone.lean)
(UD-546); clauses 24 to 26 of `universal_operational_causal_cone`. No new assumption.

**1. Question.** (a) Is the cone respected when the remote operation is an apparatus with a
setting, and not a kick? (b) Is one apparatus's record inside the cone of the record of the
apparatus it depends on?

**2. Existing results.** `abs_arenaObs_kick_sub_torus_le` (UD-544: a kick, round, at the
records' speed); `abs_freeShift_two_settings_sub_le` (two settings, with the factorial bound,
of no use at the family's sizes); `arenaObs_remote_operation` (exact, for two factors with
no coupling); `RecordNet.heldBy_A_B`, `RecordNet.network_order` (an order of records from
the energy, with no places).

**3 to 5. Statements, proofs, declarations.**

* (a) `norm_heisenbergFlow_remote_term_torus_le`, `abs_arenaObs_two_settings_torus_le`,
  `abs_arenaObs_two_settings_outside_cone`, `abs_integral_two_settings_outside_cone`: an
  apparatus near `c` is a Hermitian term `W` of the energy on the sites within `ρ` of `c`;
  a reading at `x` after the time `t` is the same for two settings `W`, `W'` within
  `2 ‖D‖ (‖W‖ + ‖W'‖) e^{−λ m} t` outside the cone by `m`.
* (b) `RecordNet.clock_mem_Icc`, `RecordNet.abs_shift_le_of_not_reached`,
  `RecordNet.not_display_B_before_cone`, `RecordNet.record_B_inside_cone_of_A`: in the
  record network, `A`'s display opens a window through which the carrier is released at the
  rate `c b`; if the released carrier has not reached `B`'s detector up to the clock `τ₀`,
  then `B` displays at `t` only if `τ₀ < c b_max (t − s)` for every `s` before which `A` had
  not displayed.

**Counterexample attempted first.** For (a): a term `W` of unbounded norm defeats any bound
of this kind, which is why `‖W‖` is in it. For (b): without the hypothesis on the released
carrier `B` can display at once (a start with the carrier already at the detector); the
corpus has that remark for `HeldBy` (`RecordEventDependence.lean`, scope). The hypothesis
is therefore needed and is stated.

**6. Assumptions consumed.** UA-8 for (a). UA-20, UA-22 (a pointer read by a pointer; the
release) for (b). UA-7 throughout.

**7. What it establishes.** The other wing's operation can be the coupling of an apparatus
at any setting: outside the cone, up to the tail, a reading here does not tell the settings
apart. And a record that depends on another record through a released carrier lies in the
other's cone, in the corpus's own network of records.

**8. What remains.** For (b) on the torus: the network's carrier is indexed by
`Fin (N + 1)`, and the bound that would supply the hypothesis is on the lattice's index;
the identification is not made in Lean. A pointer off the fibre (a term of the energy that
depends on time). The converse of both. The tail (M6).

**9. Recommended next action.** M1 of §7: one flow with a Bell record, clocks and a
messenger on the torus. The identification owed in point 8 belongs to it, since it is the
same step of putting the network's carrier on the lattice.

## 11. The first step of M1: the record network's carrier on the lattice (2026-12-31)

Lean: [`RecordLayer/RecordNetworkOnLattice.lean`](../CsdLean4/RecordLayer/RecordNetworkOnLattice.lean)
(UD-547); clauses 27 and 28 of `universal_operational_causal_cone`. No new assumption.

**1. Question.** §10 left the cone of one record around another resting on a hypothesis
about the released carrier. Is that hypothesis a theorem when the network's carrier is the
lattice Dirac field?

**2. Existing results.** `RecordNet.not_display_B_before_cone` (UD-546);
`norm_weighted_torus_propagator_le_sqrt`; `projAmp_le_norm_of_fixed`;
`expectation_reindex_eq`, `arenaKick_reindex`, `reindex_exp_smul` (relabelling an index).

**3 to 5. Statements, proofs, declarations.** `released_reading_reindex`
(the network's reading on a relabelled carrier is the lattice's reading);
`norm_siteSetProj_propagator_round_le` and `arenaObs_detector_confined_le` (a carrier
confined within `ρ` of `c` reads at most the cone's tail squared at `x`); `latticeNet`,
`diracNet` (the network on a given carrier); `diracNet_not_display_B_outside_cone` and
`diracNet_record_B_in_cone_of_A`: if `B` displays at `t`, the displacement
`(v_λ κ (t − s) + ρ + m, x − c)` is in the future cone, for every `s` before which `A` had
not displayed.

**Counterexample attempted first.** With a carrier that is not confined the statement is
false (`B` can display at once), so confinement is a hypothesis. With a release stronger
than the window's height times `κ` allows there is no such bound, which is why `κ` is in
the cone's speed.

**6. Assumptions consumed.** UA-8 (the lattice Dirac energy), UA-20, UA-22 (the pointer
read by a pointer and the release), UA-7.

**7. What it establishes.** In one flow of one energy, on the lattice, a record that
depends on an earlier record through the carrier lies in the future cone of that earlier
record. This is the first statement in the corpus that places the order of two records of
the flow in the cone's order with places.

**Done before (noticed after landing).** The argument is that of BACKLOG #437:
`RecordLayer/UnifiedReleasedNotBefore.lean` (UD-307) and
`RecordLayer/UnifiedReleasedTransit.lean` prove "the detector has counted `0` up to the
event's time plus the return's transit" on rings, on every fibre and from any start, with
an event pointer that measures its carrier and a prepared packet as the instance. The
`diracNet` theorems are that argument on the fibres only. What §10 and §11 add is the
torus in every direction and the conclusion as cone membership.
`abs_stepShift_released_torus_le` (clause 29) is the earlier general theorem with the
torus as its return carrier: every fibre, any start, no weakening. The corpus should have
been searched before §10 was built; the item M2 (b) of §7 was mostly present.

**8. What remains.** A start with all the hypotheses (a confined vector that reads `0` on
the lattice energy) is not exhibited for the `diracNet` theorems; the every-fibre theorem
does not need one. The cone's speed carries the supplied `κ`. `A` is
driven by the identity and is not a measurement of the carrier. No Bell pair, clock or
second wing is in this flow: that is the rest of M1. The converse (arrival) and the tail.

**9. Recommended next action.** For the torus, the bounds on the released clock
(`releasedFibreClock_mem`) and a prepared event carrier, so that
`abs_stepShift_released_torus_le` has an instance as `released_notBefore_transit` has on
rings. Then a second detector and the two-wing apparatus on the same carrier, which is M1
proper.

## 12. Item M1, first statement: a pair on the torus and the other wing's setting (2026-12-31)

Lean: [`RecordLayer/TwoParticleLatticeWings.lean`](../CsdLean4/RecordLayer/TwoParticleLatticeWings.lean)
(UD-548); clause 30 of `universal_operational_causal_cone`. No new assumption.

**Survey first.** The corpus's Bell record (`LF6/TwoWingBell.lean`, `LF6/TwoWingRecord.lean`)
is on a sixteen-dimensional arena; its two wings are joined by a graph put in by hand with
no edge between them (`CV/TwoWingCone.lean`), so no-signalling there is exact and there are
no places. No module has a pair of particles on a lattice. So this is new.

**1. Question.** With an entangled pair on the lattice, does wing A's reading depend on wing
B's setting outside the cone?

**2. Existing results.** `norm_heisenbergFlow_remote_term_torus_le` (one carrier);
`heisenbergFlow_local_sum`, `heisenbergFlow_kronecker_one` (two factors).

**3 to 5.** `twoBody X = X ⊗ 1 + 1 ⊗ X`; `heisenbergFlow_twoBody` (the pair's flow of a
one-particle observable is the one-particle flow of it);
`abs_arenaObs_pair_two_settings_torus_le` and
`abs_arenaObs_pair_two_settings_outside_cone`: for every joint ray, the reading
`D ⊗ 1 + 1 ⊗ D` at `x` is the same for two settings of an apparatus near `c` within
`4 ‖D‖ (‖V‖ + ‖V'‖) e^{−λ m} t` outside the cone by `m`.

**Counterexample attempted first.** Is the statement exact, as on the sixteen-dimensional
arena? No: the apparatus acts on whichever particle is at its place, so the particle wing A
reads is affected if it is there. Exactness would need an apparatus that acts on one named
particle, which is not a place. So the bound, not an identity, is the right statement.

**6. Assumptions consumed.** UA-8, UA-7. UA-26 is not used: no record is formed.

**7. What it establishes.** An entangled pair on the lattice gives no faster channel than a
single carrier: the bound does not see the joint ray.

**8. What remains for M1.** The Bell record itself on the lattice: the singlet in the
internal space with the particles at two separated sites, the four joint weights read at
those sites, the CHSH value there. Coincidence readings. A clock and a messenger in the
same flow. The apparatus off the fibre.

**9. Recommended next action.** The Bell record's weights at two sites (a statement about a
ray, no dynamics), then its flow to the detectors.

## 13. Item M1, second statement: the Bell record at two sites (2027-01-01)

Lean: [`RecordLayer/BellRecordAtTwoSites.lean`](../CsdLean4/RecordLayer/BellRecordAtTwoSites.lean)
(UD-549); clause 31 of `universal_operational_causal_cone`. No new assumption.

**Survey first.** The singlet's four weights are computed on the four-dimensional spin space
(`singlet_jointSpinProj_expectation`) and its CHSH value for the record on the
sixteen-dimensional arena (`LF6/TwoWingBell.lean`). `arenaObs_mk_isometry`
(`RecordLayer/ConeStateTransfer.lean`) reads a ray placed through an isometry. Nothing
places the singlet at sites, so the placement is new and the weights are reused.

**1. Question.** Is there a ray of the pair on the torus whose coincidence readings at two
sites are the singlet's four weights, so that the CHSH violation and the cone bound of §12
are statements about one ray of one arena?

**2. Existing results.** `singlet_jointSpinProj_expectation`, `marginal_a_eq_half`,
`marginal_b_eq_half`, `chsh_singlet_at_optimal_angles`, `chsh_classical_bound_violated`;
`arenaObs_mk_isometry`; `abs_arenaObs_pair_two_settings_outside_cone` (§12).

**3 to 5.** `atSite x A` (an internal matrix on a site); `pairPlace xA xB` (an isometry of
the internal pair into the pair of carriers) and `placedPair`;
`arenaObs_coincidence_placedPair` (the coincidence at the two sites reads `A ⊗ B` on the
internal ray); `arenaObs_twoBody_placedPair` (the one-particle reading of §12 reads `A ⊗ 1`,
sites different); `bell_weights_at_two_sites` (`P_st a b s t`); `bell_wing_weight_at_site`
(`1/2`); `chsh_lattice_eq_neg_two_sqrt_two`, `bellClassicalBound_lt_abs_chsh_lattice`;
`bell_pair_on_torus` (the weights, the CHSH value and the cone bound for the placed
singlet on the torus).

**Counterexample attempted first.** Does the one-particle reading at `xA` give wing A's
weight for any two sites? No: with both particles on one site it reads both wings, and the
singlet's value is `1`, not `1/2` (`bell_wing_weight_same_site`). So the sites must differ,
and that is a hypothesis. Does a coincidence reading need the particles' labels? No: with
the labels exchanged it reads `0` when the sites differ (`arenaObs_swapped_placedPair`), so
a reading blind to the labels gives the same weights.

**6. Assumptions consumed.** None for the weights (they are the QM calculation for a ray).
UA-8 and UA-7 for the cone conjunct. UA-26 is not used: no record is formed by a flow.

**7. What it establishes.** On one arena, the torus with two carriers, one ray has both
properties: its coincidence statistics at two sites violate the CHSH bound of every local
hidden-variable model, and no setting of an apparatus outside the cone changes what the
other wing reads of it, up to the tail. Objectives (2) and (4) of §1 are there statements
about the same ray.

**8. What remains.** The two properties are at two times: the weights before the flow, the
bound after it. The flow that carries the two particles apart to two detectors, with the
weights read there, is not proved, and the lattice Dirac flow spreads each particle. The
readings are expectations of a ray; the record of an outcome formed by a flow (UA-26, one
record against both entities) is not on this arena. Coincidence readings after a flow; a
clock and a messenger in the same flow; the apparatus off the fibre.

**9. Recommended next action.** The weights after the free flow. The pair's flow is the
product of the two one-particle flows, and the lattice Dirac energy mixes the internal
index with the place, so the weights are not carried unchanged. The next statement to test
is a bound: the coincidence of two regions that hold the two packets at time `t`, against
the singlet's weights, with the packets' leak as the error. Attempt the counterexample
first: the Dirac energy turns the internal index as the particle moves, so the weights read
at `t` may be those of turned settings.

## 14. Item M1, third statement: the Bell record after the flow (2027-01-01)

Lean: [`RecordLayer/BellRecordAfterFlow.lean`](../CsdLean4/RecordLayer/BellRecordAfterFlow.lean)
(UD-550); clause 32 of `universal_operational_causal_cone`. No new assumption.

**Survey first.** `norm_siteSetProj_propagator_round_le` (UD-547) bounds the propagator
from the sites near one place to one site; `kronU` and `exp_smul_kronecker_one` give the
product of two propagators; `norm_le_one_of_isHermitian_idem` the norm of a projector.
Nothing reads a pair's coincidence after a flow on the lattice.

**1. Question.** After the pair has flowed for a time `t`, which readings carry the
singlet's four weights, and are they readings of two regions?

**2. Existing results.** `bell_weights_at_two_sites` (§13); `arenaObs_kick_conj`;
`norm_siteSetProj_propagator_round_le`; `idxFreeU`.

**3 to 5.** `exp_smul_twoBody` (the pair's propagator is `W ⊗ W`);
`arenaObs_flowed_coincidence` (the carried readings `W A Wᴴ`, `W B Wᴴ` give after the flow
exactly the coincidence `A ⊗ B` gave before it); `norm_sub_compress_le` (cutting a carried
reading to a region costs twice the propagator's norm from the site to the region's
complement); `norm_far_propagator_site_le` (that norm on the torus:
`N exp(−λ r + 2|J| sinh(λ) t)`); `abs_arenaObs_flowed_coincidence_torus_le`;
`siteSuppG_compress` (the cut readings are supported in the regions);
`bell_weights_after_flow` (the singlet's four weights, within `4 N exp(−λ r + 2|J| sinh(λ) t)`).

**Counterexample attempted first.** Do the spin projectors on the two starting sites give
the weights at `t`? Not in general: the particle has left the site. Do the spin projectors
on two regions? The lattice Dirac energy turns the internal index as the particle moves
and does so differently for different momenta, so there is no reason for it; I did not
exhibit a failing case, and the statement is left undecided. With the mass term alone
(`J = 0`) the turn is the same rotation on both particles and the singlet is unchanged, so
that case is no counterexample. The statement proved is for the carried readings.

**6. Assumptions consumed.** UA-8 (the lattice Dirac energy), UA-7. UA-26 is not used.

**7. What it establishes.** The Bell correlations are not lost when the pair flows: at the
time `t` there are readings supported in two regions around the two starting sites whose
coincidence statistics are the singlet's up to the cone's tail. The regions' radius need
only exceed `v_λ t` by a margin. With §12 and §13: on one arena the same ray has the Bell
weights before and after the flow, and no apparatus setting outside the cone changes the
other wing's reading.

**8. What remains.** The readings at `t` are defined through the flow, not given in
advance as a detector's: a detector that realises them, or a proof that a fixed detector
reads weights of turned settings, is owed. The tail's factor `N`. A CHSH value at `t`. The
flow with an apparatus term. The record of an outcome formed by a flow on this arena. A
clock and a messenger in the same flow.

**9. Recommended next action.** Decide the undecided statement in one dimension: for the
two-component lattice Dirac energy compute the carried projector `W (P_x ⊗ Π) Wᴴ` at small
`t` and see whether its cut to a region is a spin projector of a turned setting plus a
term that vanishes with the hop. That settles whether a fixed detector suffices.

## 15. Item M3 at the symbol: which first-order laws have one cone (2027-01-01)

Lean: [`RecordLayer/ConeLawClassification.lean`](../CsdLean4/RecordLayer/ConeLawClassification.lean)
(UD-551); clause 33 of `universal_operational_causal_cone`. No new assumption.

**Survey first.** The corpus has one direction (`cliffordSymbol_mul_self`: Clifford gives
the mass shell) and two of the three counterexamples §7 expected: unequal hops for two
carriers (`exp_scaled_species`, `torus_three_species_one_arena`) and a second-order law
(`schr_clock_count`: its clock is not dilated). It has the lattice's own preferred
directions at short waves (`massless_anisotropy`). It has no converse, and no law with an
unequal hop along the axes.

**1. Question.** What, exactly, does the supplied law assume? Which laws of first order in
the hop have one cone?

**2. Existing results.** `IsCliffordFamily`, `cliffordSymbol`, `cliffordSymbol_mul_self`.

**3 to 5.** `SingleShell A` (the square of the symbol `Σ_a x_a A_a` is a multiple of the
identity at every `x`: one energy magnitude for all internal states);
`singleShell_iff_exists_cliffordForm` (this holds exactly when
`A_a A_b + A_b A_a = 2 g_ab · 1` for some form `g`); `CliffordForm.form_nonneg`,
`CliffordForm.form_eq_zero_iff`, `sum_norm_sq_of_mul_self` (for Hermitian matrices the form
is a sum of squares of linear functions of `x` and vanishes exactly where the symbol does);
`isCliffordFamily_iff_mass_shell` (the corpus's family is Clifford exactly when the shell
is `μ² + Σ_i s_i²`); `anisotropic_mass_shell`; `not_singleShell_twoSpeeds`;
`linSymbol_repeated_degenerate`.

**Counterexample attempted first, and it succeeded against §7.** §7 expected isotropy of
the hop to be needed, "with a counterexample when it is dropped". It is not needed: with a
hop `c_i` along each axis the shell is `μ² + Σ_i (c_i s_i)²`, which is the isotropic shell
at the rescaled momentum. A cone that is an ellipsoid in the lattice's coordinates is round
in coordinates an internal observer has equal right to. More generally every form of
Hermitian matrices is a sum of squares of linear functions. So the expected shape of M3 is
corrected: isotropy is a choice of coordinates, not an assumption. What can fail is
non-degeneracy, and that is a linear relation among the matrices.

**6. Assumptions consumed.** None. The result is about UA-8.

**7. What it establishes.** The assumption behind the cone, named:

1. *First order in the hop.* Needed: the second-order law has no dilation (existing).
2. *One energy magnitude for all internal states at each momentum.* Needed: with two
   internal speeds there is no single shell. Given 1, it is equivalent to the Clifford
   relations, and it is the mass shell itself. **This hypothesis contains the conclusion.**
3. *No direction without propagation.* Equivalent to linear independence of the matrices.
4. *One form for all carriers.* Needed: two hops give two cones (existing).

Isotropy of the hop is not on the list. None of 1 to 4 is derived from `Σ`; each is
supplied, and UA-8 is their conjunction with the unit form. Objective (5) of §1, a
universal limiting speed "from `Σ`'s properties", is therefore not met: the speed is the
law's, and the law is an assumption. This is the negative result the programme's rules
allow for, and it is the present verdict on objective (5).

**8. What remains.** The classification is of symbols. Owed: the lattice statement for a
general form (the cone bound and the clock rate with `g` in place of the unit form); laws
of higher order in the hop, beyond the one counterexample; whether any property of `Σ`
already in the account (the symplectic structure, the unitary class of Posit 6, locality
of the hop) forces 1 or 2. The last is the only route by which objective (5) could become
a derivation, and nothing in the corpus points to it.

**9. Recommended next action.** Ask the author whether 1 and 2 are to stand as the named
fundamental assumption (a restatement of UA-8, no new content), or whether a search for a
property of `Σ` that forces them is wanted. Independently of that answer, M4
(synchronisation from records) does not depend on M3 and can proceed.

## 16. Item M4: synchronisation, and what the counts read without it (2027-01-01)

Lean: [`RecordLayer/FabricSynchronisation.lean`](../CsdLean4/RecordLayer/FabricSynchronisation.lean)
(UD-552); clause 21 of `internal_spacetime_reconstruction`. No new assumption.

**Survey first** (the author, 2027-01-01: "always check the repo before beginning new
work"). Most of M4 as §7 wrote it was already proved, and §3's row 11 under-reported it:

* the synchronisation `ε` of a radar observer is a freedom, every `ε` gives a chart with the
  same information, and out and back together do not depend on it
  (`chartEps_eq_iff_chart`, `chartEps_eq_chart_shear`, `eps_out_add_back`,
  `RecordLayer/InternalObserver.lean`);
* the offset of a moving group's clock that was started in the resting frame is
  `v ⟪n, q⟫`, computed and not exchanged (`boostD_started_worldline`,
  `RecordLayer/ReceptionChart.lean`);
* a moving clock reads an event by its own round trip, in one flow with the group's five
  receptions, and the two charts agree within their errors (`torus_moving_radar_one_run`);
* a moving clock against the resting clock it passes, at one place and one time
  (`torus_moving_clock_passes_resting`);
* in the control with no cone, simultaneity is not a convention (`half_anisotropy`,
  `RecordLayer/SignalCone.lean`).

And §7's wording, "synchronisation from records ... messengers out and back", is against
UA-25, which this programme keeps: the clocks of a group are set by the fabric, and no
signal between members sets them. So what M4 can ask is which claims hold the
synchronisation and which do not. One thing was missing: the architecture's sentence
"without the offsets the same counts give `2.5`, not `4`" had no theorem.

**1. Question.** Is the moving group's reading of the limiting speed a fact of its counts?

**2. Existing results.** Those above; `torus_two_groups_read_limiting_speed`,
`torus_family_counts_readings`, `movReading`.

**3 to 5.** `groupReading v κ τ x = τ + (v − κ) x`; `groupReading_out`,
`groupReading_back`; `groupReading_round_trip` (`2 d` for every `κ`);
`groupReading_out_eq_back_iff` (`κ = v`); `groupEps`, `groupReading_out_eq_eps` (the
correction `κ` is the `ε` of `chartEps`: the fabric's start is `ε = (1 + v)/2`, the Lorentz
offsets `ε = 1/2`); `torus_moving_group_raw_counts` (from the flow, the same counts read
`1` within `1/(23 k)` with the offsets and `5/8` within `1/(60 k)` without them).

**Counterexample attempted first.** The claim tested was "the moving group reads the speed
`1` from its counts". It fails as stated: the counts alone read `5/8`, and the flow
theorem proves it for every member of the family. What survives is the round trip on one
clock, which no correction changes.

**6. Assumptions consumed.** UA-25 (the fabric's start and places), UA-8, UA-18, UA-7.

**7. What it establishes.** For objective (6): two groups' reconstructions are compatible
through a boost given the choice `ε = 1/2` in each group. That choice is a convention and
is now named as one with a theorem behind it. The claims that do not hold it are the round
trip on one clock, two clocks read at one place, and the relative velocity; the corpus has
each of these from a flow. The one-way speed `1` between two clocks of the moving group is
not among them.

**8. What remains.** The flow statement is one way, along the axis, at one event. The
moving group's round trip between its own two clocks is not read in the flow of
`torus_moving_group_raw_counts`. A comparison in which each clock's offset is measured by
a round trip inside the flow, against the fabric's, is not built; UA-25 makes it a
comparison and not a source.

**9. Recommended next action.** M5, the form in reconstructed coordinates from a fit that
can fail; survey first, since `fit_and_predict`, `params_unique`,
`torus_family_fitting_points` and the ether-readings rejection
(`RecordLayer/UnifiedTorusFamilyEther.lean`) already cover part of it.

## 17. The search of M3: what forces one shell (2027-01-01)

(Wording corrected the same day; see the paragraph "A correction" below.)

Lean: [`RecordLayer/ConeLawForcing.lean`](../CsdLean4/RecordLayer/ConeLawForcing.lean)
(UD-553); clause 34 of `universal_operational_causal_cone`. No new assumption. The author's
answer to §15's question (2027-01-01): search.

**Survey first.** Previous work on "which assumptions force the geometry" is milestone M8
and obligation UO-18 of the plan (UD-348 to UD-366, UD-429 to UD-471): comparisons in which
the observers' five-clock check rejects the ether world, the emission world, the
one-component carrier's own counts, the identity coupling and laws that are not odd. They
reject alternatives; they do not say what gives the shell. No module has a statement about
internal dimension, trace, or a symmetry of the law.

**1. Question.** Is there a property simpler than the mass shell, and not containing it,
from which the shell follows?

**2. Existing results.** `singleShell_iff_exists_cliffordForm` (§15);
`lattice_schr_clock`, `schr_clock_count` (the one-component carrier).

**3 to 5. The candidates tested.**

* *C1: the properties of `Σ` already in the account* (a flow of the unitary class, a
  Hermitian energy, a hop to nearest neighbours, the same at every site). **Fails.** The
  comparison carrier of UD-350 has every one of them (`latticeSchrHam_isHermitian`,
  `latticeSchrHam_apply_eq_zero`) and its clock is not dilated (`lattice_schr_clock`). So
  nothing now in the account forces the law. This is read off existing theorems.
* *C2: two reflections of a first-order law, kept apart.* (a) *No preferred direction*:
  an invertible `P` carries `H(x)` to the symbol with the hop's variables reversed and
  the rest kept. `trace_eq_zero_of_reflection`: the matrices of the reversed variables
  have trace zero; `trace_linSymbol_of_reflection`: the symbol's trace does not depend on
  them. (b) *Carried to its negative*: `P` carries `H(x)` to `H(−x)`, the rest energy
  reversed too. `trace_eq_zero_of_inversion`: every matrix has trace zero.
* *C3: one internal component.* `eq_zero_of_reflection_one`: with C2 (a) the law has no
  first-order term in the hop. A one-component carrier cannot propagate at first order,
  which is why the comparison carrier is of second order.
* *C4: two internal components.* `mul_self_of_trace_eq_zero_two`,
  `shell_about_level_two`: **a Hermitian law has one shell about a level, half its
  trace.** With C2 (a) the hop does not move the level, so it is an offset of the energy
  and not a second speed. With C2 (b) the level is zero
  (`singleShell_of_inversion_two`). No Clifford relation is assumed.
  `trace_eq_zero_or_scalar_of_mul_self` is the converse.
* *C5: four internal components.* **Fails**: `not_singleShell_fourSpeeds` is Hermitian, of
  first order in one hop variable, of trace zero, carried to its negative
  (`fourSpeeds_inversion`, so with no preferred direction), and has two internal speeds.

**A correction made the same day.** The first version of this section and of the module
called the hypothesis `P H(x) P⁻¹ = H(−x)` "no preferred direction". It reverses every
variable of the law, the rest energy among them, so for a law with a rest energy it is
the statement that the law is carried to its negative. The reversal of the hop's
variables alone is C2 (a), and its consequence for two components is the shell about a
level, not the shell at zero. The wording and the theorems now keep the two apart.

**Counterexample attempted first.** For C4 I looked for a two-component law of trace zero
with two energy magnitudes; there is none, because a `2 × 2` matrix of trace zero has
eigenvalues `±e`. For the same claim with four components the counterexample exists and is
C5. So the statement is true exactly in the smallest internal space.

**6. Assumptions consumed.** None.

**7. What it establishes.** A partial positive answer. In the smallest internal space in
which a first-order law can propagate, the mass shell is not a separate assumption: with
first order and no preferred direction there is one shell about a level the hop does not
move, and neither hypothesis contains the shell. The list of §15 becomes, for two
components: (1) first order in the hop; (2') two internal components; (2'') no preferred
direction; (3) no direction without propagation; (4) one form for all carriers. For four components, which the corpus's family in three dimensions
with a rest energy has, (2) stays as it was: the Clifford relations are supplied.

**8. What remains.** None of (1), (2'), (2'') is derived from `Σ`; C1 shows the account as
it stands cannot give them. First order is the hard one: nothing found forces it, and the
second-order carrier satisfies everything else. Not examined: whether a flow with an exact
cone (no tail) is possible for the account's energies and what it would force; rotations
beyond the inversion; four components with a further symmetry that would remove C5; that a
shell is quadratic near its least value.

**9. Recommended next action.** Two candidates for the next search step, in this order.
(a) Four components: find the symmetry that excludes C5 (the two speeds are two blocks; a
symmetry mixing the blocks would force one speed) and test whether it gives the Clifford
relations. (b) First order: test whether the requirement that a moving clock's count
depends on its motion at all (a fact of records, UD-353 against `lattice_dirac_d`) forces
a term of first order. After these, M5.

## 18. The search of M3, second step: four components (2027-01-01)

Lean: [`RecordLayer/ConeLawDoubling.lean`](../CsdLean4/RecordLayer/ConeLawDoubling.lean)
(UD-554); clause 35 of `universal_operational_causal_cone`. No new assumption.

**Survey first.** Nothing in the corpus is about an anti-linear symmetry of the law or
about doubled levels: the modules that mention anti-unitary maps are those of Wigner's
theorem on the arena (`LF4/KahlerWignerLift.lean` and the staged
`Projectivization/Wigner*.lean`), which concern symmetries of rays and not the law.
`RecordLayer/CliffordTurn.lean` has the spinor's turn under a quarter turn of the plane,
for a Clifford family already given.

**1. Question.** §17 left four components open: trace zero and a reflection do not give
one shell there. Is there a further property, not containing the shell, that does?

**2. Existing results.** `not_singleShell_fourSpeeds`, `trace_eq_zero_of_inversion` (§17);
`cliffordThree`.

**3 to 5. The candidates tested.**

* *D1: covariance under rotations, the internal space irreducible.* **Fails, on paper
  only.** The spin-`3/2` matrices are covariant under every rotation, irreducible, Hermitian
  and of trace zero, and `x · J` has the magnitudes `|x|/2` and `3|x|/2`. Not put in Lean.
* *D2: every level doubled.* The matrices commute with the anti-linear map "conjugate, then
  `J`", `J = σ_z ⊗ iσ_y`, whose square is `−1`. `mul_self_of_doubled`: **a Hermitian doubled
  matrix of trace zero squares to a multiple of the identity.** `singleShell_of_doubled`:
  so a first-order law with doubled matrices of trace zero has one shell.
* *D2 on the corpus's family.* `cliffordThree_isDoubled`, `cliffordThree_trace`,
  `cliffordThree_singleShell`: the family has both properties, so the hypotheses are not
  empty and the family's shell follows from them.
* *D3: doubling without trace zero.* **Fails**: `not_singleShell_doubledLevels`.

**Counterexample attempted first.** For D2 I looked for a Hermitian doubled `4 × 4` matrix
of trace zero with two magnitudes. The commutation forces the form
`[[a, Q], [Q†, b]]` with `a`, `b` real and `Q` a quaternion, and trace zero forces
`b = −a`; its square is `(a² + |Q|²) · 1`. So there is none, and the proof is that
computation. For the spin-`3/2` matrices no such anti-linear map exists, which is
consistent.

**6. Assumptions consumed.** None.

**7. What it establishes.** For four components: first order, every level doubled at each
momentum, and trace zero give the mass shell, and the corpus's own law is an instance. So
in the two cases the corpus uses (two components in one or two dimensions, four in three)
the shell is a consequence of properties that do not contain it:

| internal components | what gives one shell |
|---|---|
| 1 | nothing: no first-order law with no preferred direction exists |
| 2 | first order; trace zero (from a reflection) |
| 4 | first order; trace zero; every level doubled |

**8. What remains.** None of these is derived from `Σ`. First order is untouched by both
steps. The doubling is proved in one form; that every anti-linear symmetry of square `−1`
is that form in another basis is not proved. D1 is on paper. Why the internal space has
two or four components is not asked. That a shell is quadratic near its least value is
not proved.

**9. Recommended next action.** The remaining search step is first order: test whether
the requirement that a moving clock's count depends on its motion at all forces a term of
first order in the hop. Survey first: `lattice_schr_clock`, `schr_clock_count`,
`lattice_dirac_d`, `lattice_dilation_defect_d` and UD-353 to UD-356 are the previous work.

## 19. The search of M3, third step: first order (2027-01-01)

Lean: [`RecordLayer/ConeLawFirstOrder.lean`](../CsdLean4/RecordLayer/ConeLawFirstOrder.lean)
(UD-555); clause 36 of `universal_operational_causal_cone`. No new assumption.

**Survey first.** Previous work on a clock's rate against its motion: for the lattice Dirac
law, the exact defect of the dilation factor read from the group velocity
(`lattice_dilation_defect`, `lattice_dilation_defect_d`, `sq_div_latticeED`) and the count's
rate within a bound of the Lorentz factor (`clock_rate_sub_lorentz_le`); for the
one-component carrier, a clock that is not slowed (`lattice_schr_clock`, `schr_clock_count`,
UD-353 to UD-356). Each is for one law. No statement says which laws have the dilation law.

**1. Question.** §17 and §18 give one shell and leave "first order in the hop" a
hypothesis. Does the fact that a moving clock is slowed force it?

**2. Existing results.** Those above; `mul_self_of_trace_eq_zero_two` (§17).

**3 to 5. The candidates tested.**

* *E1: "a moving clock's count depends on its motion at all".* **Too weak.** It excludes
  every law whose hop acts alike on the clock's two levels
  (`level_energies_of_common_hop`: their energies then differ by the rest difference at
  every momentum), so every one-component hop. It does not give first order: with two
  components any hop that does not commute with the rest matrix makes the rate depend on
  the momentum (`mul_self_add_rest_two` gives the shell `μ² + μ tr(K β) + n`).
* *E2: the dilation law.* On a shell `E² = μ² + n(k)` a clock has the velocity
  `v = n'/(2E)` (`hasDerivAt_shellEnergy`). `dilation_law_iff`: **`E² (1 − v²/c²) = μ²` at a
  momentum exactly when `n'² = 4 c² n` there.** `first_order_of_dilation_law`,
  `dilation_law_of_first_order`: so the law holds for the shell exactly when the square
  root of `n` has slope `±c`, which is first order with the speed `c`.
* *E2 on the lattice.* `lattice_dilation_law_iff`: `n = (2J sin k)²` obeys it exactly only
  where `sin k = 0`. Elsewhere it holds within the defect already in the corpus.

**Counterexample attempted first.** For E1: a two-component law of second order whose
clock is slowed. `K = cos k · σ_x` with the rest matrix `σ_z` has `E² = μ² + cos² k` (by
`mul_self_add_rest_two`; the instance itself is not in Lean): the
rate depends on the momentum and the hop has no term of first order at `k = 0`. It is the
Dirac law with the momentum's origin moved to `π/2`, which shows that "first order" has to
mean a statement about `n`, not about the hop's form at one chosen origin. Hence E2.

**6. Assumptions consumed.** None.

**7. What it establishes, and the result of the search.** Given a shell, first order is
equivalent to the dilation law for clocks. That law relates two things observers record, a
clock's rate and its velocity, and it **contains the Lorentz kinematics of clocks**; it is
named here as doing so. So the three steps leave the assumption behind the cone in this
form:

| what was assumed (§15) | what it is reduced to | contains the conclusion? |
|---|---|---|
| one energy magnitude for all internal states | two components and trace zero, or four components, trace zero and doubled levels (§17, §18) | no |
| first order in the hop | the dilation law for clocks (§19) | yes, for clocks |
| no direction without propagation | linear independence of the matrices (§15) | no |
| one form for all carriers | not reduced (`exp_scaled_species`) | yes, it is the common speed |

**No property of `Σ` was found that forces the law.** The properties of `Σ` in the account
are satisfied by the one-component carrier (§17, C1). The mass shell was reduced to
symmetries of the law that do not contain it. First order and the common speed were not:
each is equivalent to, or is, a kinematic fact. Objective (5) of §1 is therefore not met by
a derivation, and the search has said exactly where it is not.

**8. What remains.** The statements are at the symbol and in one momentum variable. That
`n'² = 4 c² n` on an interval gives `√n = c |k − k₀|` is not proved. The symmetries of §17
and §18 are not shown to be properties of `Σ`; whether the author's `Σ` has them is a
question about the fabric, not about the corpus. Why two or four components.

**9. Recommended next action.** The search has reached what it can at the symbol. Two
things are the author's: whether the reflection and the doubling are to be stated as
properties of `Σ` (they would be new assumptions with UA numbers), and whether the common
speed of all carriers is to be searched in the same way. Independently, M5.

## 20. UA-29 and UA-30: the reflection and the doubling as properties of `Σ`'s law (2027-01-01)

The author's answer to the first question of §19: yes. They are UA-29 (two clauses: no
preferred direction; carried to its negative) and UA-30 (every level doubled) of
[`unified-record-spacetime-plan.md`](unified-record-spacetime-plan.md). Both are hypotheses
of theorems, and no axiom is added.

**Checked before stating them.** That they are not empty, and that the corpus's own law
has them: `cliffordThree_reflection`, `cliffordThree_inversion`, `cliffordThree_isDoubled`
(UD-554, UD-556). No earlier assumption of the plan is about a symmetry of the law.

**What changes.** The dependency map of §3, row 15 and the list of §15: the mass shell is
a theorem under UA-29 (b) for two components and under UA-29 (b) with UA-30 for four
(`singleShell_of_inversion_two`, `singleShell_of_inversion_doubled`; clauses 34 and 37).
UA-8 keeps the hop to nearest neighbours, first order, the number of components and one
form for all carriers. Objective (5) is still not met: the speed is the law's, and first
order and the common form are supplied.

**What does not change.** Nothing is derived from `Σ`: two assumptions that contain the
conclusion less than UA-8 did have taken the place of part of it. The statements are at
the symbol.

## 21. Item M5: a fit that can fail (2027-01-01)

Lean: [`RecordLayer/FormTestsSixTriangles.lean`](../CsdLean4/RecordLayer/FormTestsSixTriangles.lean)
(UD-557); clause 14 of `interacting_operationalSpacetime_from_sigma`. No new assumption.

**Survey first.** What §7 asked of M5 is partly in the corpus:

* *A fit on fewer events than are read, tested on the rest*: in `1 + 1`, two observers'
  logs, fit on two events and predict every other, with the parameters unique and the
  prediction's error bounded (`fit_and_predict`, `params_unique`,
  `abs_predictCount_sub_le`, `RecordLayer/RecordCoordinateReconstruction.lean`). Readings,
  not flows.
* *A check the route can fail*: the five-clock check rejects the ether world, the emission
  world, the one-component carrier's counts and laws that are not odd (UD-348 to UD-366).
* *The form and its signature from records*: `record_gram_lorentzian` (a plane),
  `torus_family_form_of_six_triangles`, `torus_family_six_triangles_one_flow` (`3 + 1`).
* *How many events fix a transition*: `transition_not_unique`, `transition_unique`.

And the corpus names what it left: the form of six triangles uses ten combinations of
eighteen readings, and "those eight agreements are tests of the form. They are not stated
here" (`FormFromTriangles.lean`, `ClockReadingSixTriangles.lean`). So the `3 + 1` form was
a fit with nothing it could fail. That is the gap taken here.

**1. Question.** Do the family's eighteen readings pass the eight tests the form leaves
over, and can readings fail them?

**2. Existing results.** `triangle_form_entries`, `tri_entries_near`, `gram6`;
`six_triangles_dir`.

**3 to 5.** `formTestTT`, `formTestTN` (the eight tests); `formTests_of_bilinear` (every
symmetric bilinear form passes all eight exactly, whatever the form);
`abs_formTestTT_le`, `abs_formTestTN_le` (readings within `δ` of the Minkowski values
pass within stated bounds); `formTest_detects` (readings whose form has the Minkowski time
row and whose sixth test is `3/20`); `torus_family_six_triangles_tests` (in the one flow
the readings pass: the five within `17/(1000 k)`, the three within `3/(40 k)`).

**Counterexample attempted first.** Is the test empty, passed by any readings? No:
`formTest_detects`. The form's entries do not use the oblique triangles' time–space
readings, so a form built from such readings looks the same and only the test shows the
difference. Is the test a test of the Minkowski form? No: `formTests_of_bilinear` holds
for every form, so passing says "these readings are those of one quadratic form", not
which.

**6. Assumptions consumed.** UA-8, UA-18, UA-25 (the directions and places), UA-7.

**7. What it establishes.** For objective (6): the `3 + 1` form read from records is now a
fit that is tested, by eight combinations that do not use the unit of time, and the
family's readings pass them in one flow with errors falling as `1/k`.

**8. What remains.** Four limits, stated in the module. (a) The family passes as a
consequence of each reading being near its Minkowski value; no reading passes the tests
that was not already known to be near. (b) The space part of the form is not tested: six
entries, six combinations; a seventh direction would test it. (c) The coordinates are the
latent ones, the flow time and the lattice axes with the supplied speed `3/5`: "the form
in the coordinates the observers fit" is not done. (d) The failing readings are not those
of a flow.

**Added the same day (UD-559): the test of the space part.** `formTestSpace`: the space
entry of a triangle in the direction `(2, 2, −1)/3` less the value the form of the six
gives there (`gram6_seventh`). Every symmetric bilinear form passes it exactly
(`formTestSpace_of_bilinear`); readings can fail it (`formTestSpace_detects`); the
family's triangle in that direction passes within `5/(8 k)`
(`torus_family_seventh_direction_test`). It is forty-two separate runs, not the one
flow, and the bound is weak against entries of size `1`. So (b) of item 8 is done for
one further direction.

**9. Recommended next action.** (b) was the cheap one and is done above. (c) is the substantial one and
needs the author's view, since by UA-25 places are the fabric's and not fitted. After M5,
M6 (the sharp cone).

## 22. The search extended: what forces one speed for two carriers (2027-01-01)

Lean: [`RecordLayer/CommonSpeedForcing.lean`](../CsdLean4/RecordLayer/CommonSpeedForcing.lean)
(UD-558); clauses 38 and 39 of `universal_operational_causal_cone`. No new assumption. The
author's answer to §19's second question: "Yes search".

**Survey first.** Previous work is on the obstruction only: `exp_scaled_species` (a hop
multiplied by `c` gives the cone scaled), `torus_three_species_one_arena` (three species,
two cones, in one flow), `cone_species_not_similar`, `minkowskiSqC_boostD_ne` (the boosts
of one limiting speed do not keep another's interval), and the rate `2|J|` for every rest
energy at one hop (`norm_weighted_torus_propagator_le`). Nothing says what would make two
speeds equal.

**1. Question.** Is there a property, not itself the common speed, from which two carriers
have one speed?

**2. Existing results.** `singleShell_iff_exists_cliffordForm` (§15); `IsDoubled`,
`mul_self_of_doubled` (§18); those above.

**3 to 5. The candidates tested.**

* *H1: the properties of `Σ` in the account.* **Fail**: two carriers with two hops satisfy
  them all and have two cones (`exp_scaled_species`, existing).
* *H2: one shell for the law taken whole.* `singleShell_blockLaw_iff`: two carriers with no
  term between them, as one law, have one shell exactly when each has a shell and the two
  are the same. **An equivalence**: it says what "one form for all carriers" is, and does
  not reduce it.
* *H3: a doubling that exchanges the two carriers.* `weylPair_isDoubledBy_iff`: two
  two-component carriers of opposite handedness with speeds `c₁`, `c₂` are doubled by
  `σ_x ⊗ iσ_y` exactly when `c₁ = c₂`; `weylPair_singleShell_iff`: they have one shell
  exactly when `c₁² = c₂²`. So here UA-30 gives the common speed.
* *H4: two different species.* **Nothing found.** A map exchanging two carriers makes them
  alike in all the law has, so it cannot relate a carrier to one with another rest energy.

**Counterexample attempted first.** For H3: two halves with different speeds that are
still doubled by the exchange. There is none: the commutation at one entry is `c₁ = c₂`.
For H2 read as a reduction: it is not one, and is recorded as an equivalence.

**6. Assumptions consumed.** None.

**7. What it establishes.** Two parts of the common speed are now apart. *Within one
doubled carrier*, its two halves have one speed by UA-30: for the corpus's four-component
family this is why one speed serves both handednesses. *Between different species*, the
common speed is one shell for the law of all the species together, and nothing found
forces it. The table of §19 keeps its last row with this precision: "one form for all
carriers" is reduced for the halves of one carrier, and is not reduced between species.

**8. What remains.** Between species: whether a term joining two carriers (an exchange of
one into the other) forces their speeds equal is not examined; the corpus has no such
term (UA-17 has none between the messenger and the clock). The two forms of the doubling
map are not related by a proved change of basis.

**9. Recommended next action.** The search at the symbol is complete as far as the
author's two questions go. Next, the owed test of the space part of the form (a seventh
direction, §21), then M6.

## 23. Item M6: the sharp cone at a fixed tolerance (2027-01-01)

Lean: [`RecordLayer/SharpConeAtTolerance.lean`](../CsdLean4/RecordLayer/SharpConeAtTolerance.lean)
(UD-560); clauses 40 and 41 of `universal_operational_causal_cone`. No new assumption.

**Survey first, and a correction of §4.** §4 said of UO-32, L11 and L12 that "no statement
removes the tail in a limit, and none identifies the records' cone with the bound's". Both
clauses were wrong, and are corrected there. The corpus had:

* `torus_confined_messenger_record` (UD-384): on the torus family, no preparation confined
  to the source box is recorded at the detector before `t₀`, for every such preparation;
  the family's messenger is recorded by `t₁` from open sets of starts; and the detector's
  distance over `t₀` and over `t₁` is within `1/(200 k)` of the cone's rate. The module's
  header says "obligation UO-32, both halves in one statement";
* `torus_one_arena_rates_tendsto`: the readings of the rate tend to `2J`;
* on a ring, `abs_arenaObs_dirac_kick_sub_le_of_outside`: outside every cone of speed
  `2|J| + ε` the response is at most a constant times `exp(−κ t)`;
* on the torus, round, a tail `exp(−λ m)` for a margin `m` at a fixed `λ`
  (`abs_arenaObs_kick_sub_outside_cone`, `norm_commutator_torus_dir_le`, UD-544).

The plan's own text of UO-32 still read "Not met; no Lean statement"; a dated note is added
there. What was missing: the round statement on the torus with the tail falling in the
flow time; any statement with the tolerance chosen first; the record statement at a
tolerance.

**1. Question.** At a tolerance fixed in advance, does the influence outside the cone fall
below it as the scale grows, and is the records' cone the bound's?

**2. Existing results.** Those above; `coneRate`, `two_mul_sinh_coneRate_le`.

**3 to 5.** `abs_arenaObs_kick_sub_torus_outside_faster` (round, on the torus: the
response at distance at least `(2|J| + ε) u + ρ` is at most `4 ‖D‖ exp(−κ u)`);
`norm_commutator_torus_outside_faster`; `microTime`,
`norm_commutator_torus_le_of_microTime_le` (for every `η > 0`, once the flow time is at
least `microTime J ε η` the commutator at a separation of at least `(2|J| + ε) u` is at
most `η ‖D‖ ‖B‖`; the time depends on `J`, `ε`, `η` only);
`torus_record_cone_at_tolerance` (for every `ε > 0` there is `k₀` beyond which both ends of
the record's window are within `ε` of `2J`).

**Counterexample attempted first.** Can the statement be made on the cone itself,
`ε = 0`? No: the decay rate `κ = coneRate J ε · ε/2` tends to zero with `ε`, and on the
cone the family's messenger arrives (`torus_confined_messenger_record`, part 3), so a
reading there does depend on the preparation. (That the commutator itself is large on the
cone is not proved.) The statement is for every faster cone.

**6. Assumptions consumed.** UA-8, UA-7; for the record statement UA-18, UA-20.

**7. What it establishes.** L11 in the sense available on a lattice: at a separation that
outruns the cone by any fixed fraction, the commutator falls below any chosen tolerance
after a flow time that does not depend on the lattice's size, its Clifford family or the
rest energy. The cone is that of the speed `2|J|`, and it is the cone at which records
arrive. Objective (4) of §1 holds in that form for the lattice's frame.

**8. What remains.** The arrival in every direction (the record's lower end is round; the
arrival is along an axis). Observers in relative motion: the lattice has a rest frame, and
the commutator statement is in it. L12, locality stated with the distances read from
records, is not touched. The commutator at a tolerance is along one direction.

**9. Recommended next action.** Of the items of §7, M1 to M7 now each have a report. What
is open across them is collected in §24, to be written next as the programme's state.

## 24. The programme's state after M1 to M7 (2027-01-01)

A summary of §9 to §23, with no new result. "Established" means a theorem of the corpus
with the scope its own section states; the section is the authority, this table is an
index to it.

### 24.1 Against the seven objectives of §1

| # | Objective | Established | Not established |
|---|---|---|---|
| 1 | Definite evolving configurations | One flow of one energy on the arena; a run is one trajectory (as in §3, row 1; not revisited). | Nothing new in this programme. |
| 2 | Nonseparable composites with Bell correlations | On the torus with two carriers: the placed singlet has the singlet's four weights and the CHSH value `−2√2` at two sites (§13); after the pair's free flow the weights are read, within the cone's tail, by the carried readings cut to two regions (§14). | A fixed detector that reads them after the flow (undecided). The record of an outcome formed by a flow on this arena. |
| 3 | Records from the dynamics | The corpus's records of clocks and messengers (#447), and one record in the cone of another with the lattice field as carrier (§10, §11). | A record of a Bell outcome on the pair's arena; a clock and a messenger in the same flow as the pair. |
| 4 | No communication outside the cone | For every joint ray of the pair, one wing's reading does not depend on the other wing's setting outside the cone, up to the tail (§12, §13). The commutator outside every faster cone is below any tolerance after a flow time that does not depend on the lattice (§23). With a used apparatus, no signal under UA-28 (§9). | UA-28 is assumed, not derived from a flow. The other wing's operation as a measurement with a record. The lattice's rest frame: nothing for observers in relative motion. |
| 5 | A universal limiting speed from `Σ` (*since §26: assumed of the fabric as UA-31, by the author's decision*) | What the law assumes, exactly (§15). The mass shell from UA-29 and UA-30, which do not contain it (§17, §18, §20). Within one doubled carrier, one speed for its two halves (§22). | **Not met.** First order in the hop is equivalent to the clock's dilation law (§19); one form for different species is one shell for the law taken whole and nothing forces it (§22); the properties of `Σ` in the account force none of it. |
| 6 | Observers reconstruct compatible Lorentzian geometry | What was already in #447 and #448. The form of six triangles is now a tested fit: eight tests of the time row and one of the space part (§21). The moving group's one-way reading is shown to hold the synchronisation, and the round trip not to (§16). | The form in coordinates the observers fit (the author: not sure; not started). The synchronisation `ε = 1/2` is a convention. The seventh direction in the one flow. |
| 7 | Coexistence in one model | The Bell weights and the cone bound for one ray of one arena (§13); the metric, the speed and the records in one flow (#447). | One flow with the Bell pair, its records, a clock and a messenger. The pair's arena and the metric's arena are still two. |

### 24.2 The assumptions, after this programme

* UA-8 (the supplied law) keeps: the hop to nearest neighbours; first order in the hop; the
  number of internal components; one form for all carriers.
* UA-29 (no preferred direction; carried to its negative) and UA-30 (every level doubled)
  are new, by the author's decision (§20). With them the mass shell is a theorem for two
  and for four components.
* UA-25 (the fabric sets a group's clocks and places) and UA-28 (the unknown microstate
  comes with the pair) are unchanged. UA-28 is sufficient, not necessary, and not derived
  (§9).
* No axiom was added. Posit 1 and UO-20 keep their status.

### 24.3 Corrections this programme made to the audit of §3 and §4

The audit under-reported the corpus three times, each found by a survey before the work:
M2 (b) repeated a stronger theorem of #437 (§11); row 11 missed the synchronisation
freedom and the moving clock's round trip (§16); the line on UO-32 missed that both halves
were in one statement for the family's records (§23). So §3 and §4 are a first map and not
a list of what is missing: each item needs its own survey.

### 24.4 What is open, in order of how much the claim depends on it

1. **First order, and one form between species** (objective 5). Each is a kinematic fact
   or an equivalence; no property of `Σ` found forces it. This is the programme's main
   negative result.
2. **One flow with the pair, its records, a clock and a messenger** (objectives 3 and 7).
3. **A record of a Bell outcome formed by a flow on the pair's arena**, and a fixed
   detector after the flow (objective 2).
4. **Observers in relative motion** for the no-signalling and commutator statements
   (objective 4); L12.
5. **The form in coordinates the observers fit** (objective 6); the author has not decided.
6. **UA-28 from a flow**: a preparation of a pair from a coordinate the apparatus has not
   read (M7 (b)).

## 25. Working through the open items of §24.4, each surveyed first (2027-01-01)

The author's instruction: "Work through them check if they already exist in the repo."
Each item below says what the repo already had, and only then what was added.

### 25.1 Item 3: a record of a Bell outcome formed by a flow, on the pair's arena

Lean: [`RecordLayer/BellOutcomeRecordOnLattice.lean`](../CsdLean4/RecordLayer/BellOutcomeRecordOnLattice.lean)
(UD-561). Assumption UA-24; no new assumption.

**Already in the repo.** The machinery, whole: the measurement programme's smooth binary
detector (`binaryMeasurement_ramp`, #445) forms a `Yes`/`No` record by the flow of one
energy on any arena `ℂℙᴺ × 𝕋²`, for any Hermitian projector, with the `Yes` volume equal
to the projector's expectation; and the bridges from an arena over any finite index
(`expectation_reindex_eq`, `idxArenaEquiv`). A Bell record formed by a flow also exists, on
the sixteen-dimensional arena (`toReal_measure_preimage_wingEvent_eq_P_st`,
`LF6/TwoWingRecord.lean`). **Not in the repo:** the detector on a pair of carriers with
places.

**Added.** `volume_binaryYes_of_ray` (the detector on any index);
`bell_outcome_record_at_two_sites` (the coincidence detector of the outcome `(s, t)` at the
two sites carries into `Yes` the fraction `P_st a b s t` of the ready pointers);
`bell_outcome_record_after_flow` (after the pair's free flow, the detector of the carried
coincidence gives the same fraction).

**Counterexample attempted first.** Can the detector after the flow be the one confined to
two regions (§14)? Not with this theorem: the cut of a projector to a region is not a
projector, and the detector's theorem is for projectors. So the detector after the flow is
the carried projector, which is fixed before the run and is within the tail of the
confined one.

**What it establishes.** Objective (2) with objective (3), on the pair's arena: a Bell
outcome has a record formed by a flow, and the volume of the starts that give it is the
singlet's weight, before and after the pair's flow. The record is one pointer's for the
coincidence of both particles, as UA-26 has it.

**What remains.** The weight is UA-24's calibration. One detector per outcome. The
detector is coupled to both sites at once; two wing detectors, each with its own record,
and one wing's statistics under the other's setting with records, are not on this arena.
The pair's flow and the detector's are two flows in turn.

### 25.2 Item 2: one flow with the pair, a pointer that reads it, and the clocks and messenger

Lean: [`RecordLayer/BellPairJoinedArena.lean`](../CsdLean4/RecordLayer/BellPairJoinedArena.lean)
(UD-562). No new assumption.

**Already in the repo.** The joining, whole: `RecordLayer/JoinedArenas.lean` puts any two
carriers with their gated pointers in one carrier with no term between them and one flow,
and proves each pointer moves as in its own arena and each tick count is kept
(`joinRun_pointer_left`, `joinRun_pointer_right`, `isTickCount_joinRun_left`,
`isTickCount_joinRun_right`). #447 used it for the metric's arena and the messenger's
(`torus_metric_and_speed_one_arena`). **Not in the repo:** the pair as one of the two
arenas.

**Added.** `freeShift_of_commute` (a gate that commutes with the carrier's energy is read
at a constant rate); `bell_pointer_in_joined_flow` (in the joined flow the pair's pointer,
gated by a Bell coincidence, is displaced by `2 c t · P_st a b s t`, whatever the second
arena); `tickCount_kept_beside_bell_pair` (every tick count of the second arena is a tick
count of the joined flow).

**Counterexample attempted first.** Does the pointer turn at the weight for the lattice
Dirac energy? No: that energy does not commute with the coincidence projector, the
particles leave their sites, and the displacement is the integral of a weight that
changes. The statement is therefore for pair energies that commute with the gate.

**What it establishes.** Objective (7) in the sense #447 used for its own joined arena:
one energy and one flow with the entangled pair, a pointer reading a Bell weight, and any
arena of gated pointers with all its counts.

**What remains.** The pair does not move in the sense the gate reads. The pointer reads a
rate and not one outcome; the outcome's detector (§25.1) is a different kind of flow and is
not joined. A product ray between the pair and the rest, on the fibre where the profiles
vanish, with no term between them. The corpus's forty-six pointers are not written in as
the second arena.

### 25.3 Item 4: observers in relative motion

Lean: [`RecordLayer/ConeOrderBoostInvariant.lean`](../CsdLean4/RecordLayer/ConeOrderBoostInvariant.lean)
(UD-563); clause 42 of `universal_operational_causal_cone`. No new assumption.

**Already in the repo.** Every boost keeps the Minkowski square (`minkowskiSqD_boostD`); an
event later than another by at least their distance is later after every boost
(`timelike_order_boostD`); two spacelike events are reversed in time by some boost
(`exists_boostD_reverses_spacelike`); a boost is undone by the opposite one
(`boostD_neg_boostD`); a boost keeps a future null displacement (`null_future_boostD`).
**Not in the repo:** that the cone's order, the relation the record theorems conclude, is
the same after a boost.

**Added.** `boostD_mem_futureCone_iff`, `coneBefore_boostD_iff` (the cone's order holds
between two events exactly when it holds between their boosts); `spacelike_boostD_iff`;
`response_in_cone_every_frame` (the conclusion of `mem_futureCone_of_response` in every
boosted frame).

**What it establishes.** "Outside the cone" in the lattice's theorems names a set of pairs
of events that does not depend on the observer's motion.

**What remains.** This is kinematics of the lattice's coordinates. No moving observer's
apparatus, setting or record is in it; the tail and the margin of the bounds keep the
lattice's frame. L12, locality with distances read from records, is not proved. So item 4
is met for the order and open for the dynamics.

### 25.4 Item 6: UA-28 from a flow

Lean: [`RecordLayer/PreparationAfterDetector.lean`](../CsdLean4/RecordLayer/PreparationAfterDetector.lean)
(UD-564). UA-28 is examined, not changed.

**Already in the repo.** LC1's general statement, for any measurable map of the history
(`prepared_pair_independent_of_history`, §9), with no flow of the corpus put in; that the
detector's flow preserves the arena's volume (`measurePreserving_binaryFlow`, #445); and,
for the apparatus's own pointer, that two runs with a new pointer have a product law and
with the reset pointer do not (`joint_law_new_pointer`, #445). **Not in the repo:** the
instance with a flow of the corpus as the history.

**Added.** `fibre_independent_after_history`; `fibre_independent_after_binaryFlow` (after
the detector's flow, for any projector and flow time, the apparatus's state and a
coordinate the flow has not touched keep their product law);
`prepIndependent_after_binaryFlow`.

**What it establishes.** UA-28's premise is kept by a flow of the corpus.

**What remains.** Kept, not produced: the product law at the start is assumed, and that a
new pair's coordinate is one the apparatus's flow does not touch is what UA-28 says. No
flow of the corpus prepares a pair. So M7 (b) is met in the weak sense only.

### 25.5 Item 1: first order, and one form between species

**Already in the repo.** The search of §17 to §22 (UD-551 to UD-558), and before it the
comparisons of M8 and UO-18 (UD-348 to UD-366), in which the observers' five-clock check
rejects the one-component carrier, the ether and emission worlds, the identity coupling
and laws that are not odd. Nothing else in the repo bears on it.

**Added.** Nothing. The search reduced the mass shell to UA-29 and UA-30 and found first
order equivalent to the clock's dilation law and the common form equivalent to one shell
for the law taken whole. No further candidate is known to me; a new one would have to be a
property of `Σ` not yet in the account.

### 25.6 Item 5: the form in coordinates the observers fit

**Already in the repo.** Points that fit the family's readings exist for each chart
(`torus_family_fitting_points`); in `1 + 1` a fit on two events predicts the rest
(`fit_and_predict`, `params_unique`); a radar record's chart is the boost's
(`chart_eq_lorentzBoost`); how many events fix a transition (`transition_unique`,
`transition_not_unique`); the form of six triangles, in the latent coordinates, now tested
(§21). **Not in the repo:** the form built in coordinates fitted from the records.

**Added.** Nothing. By UA-25 a group's places are the fabric's and are not fitted, and the
author, asked on 2027-01-01, was not sure whether this is wanted. Not started.

### 25.7 The six items after this pass

| item of §24.4 | already in the repo | added | state |
|---|---|---|---|
| 1 first order; one form between species | the search (§17 to §22); M8's comparisons | nothing | open; needs a new property of `Σ` |
| 2 one flow with the pair, a reading of it, clocks and a messenger | the joining of arenas (#447) | the pair as one of the two (UD-562) | met on the fibre for a pair energy that commutes with the gate; the pointer reads a rate |
| 3 a Bell outcome's record from a flow | the binary detector (#445) | its instance on the pair's arena, before and after the pair's flow (UD-561) | met with UA-24; one detector per outcome, coupled to both sites |
| 4 observers in relative motion | boosts and time order (#447) | the cone's order under boosts (UD-563) | met for the order; open for the dynamics and L12 |
| 5 the form in fitted coordinates | fitting points, the tested form | nothing | not started; the author undecided |
| 6 UA-28 from a flow | LC1's general statement; the detector's flow | the instance (UD-564) | kept by a flow, not produced |

## 26. The author's decisions of 2027-01-01 on items 1 and 5, and item 5 (2027-01-01)

Asked the two questions of §25.7, the author answered: "1. Yes 2. First order is defined by
what was first. Common speed is intrinsic to the fabric then continue. Always check the
repo for previous work".

### 26.1 The common speed: UA-31

"Common speed is intrinsic to the fabric" is recorded as UA-31 of the plan: all carriers of
`Σ` have one form. It is an assumption that contains the conclusion it is used for, a
universal limiting speed, and it is named as doing so. Its Lean form is the hypothesis of
`singleShell_blockLaw_iff`. The obstruction theorems for two hops stand as the description
of what fails without it. Objective (5) of §1 is therefore, by the author's decision,
assumed of the fabric and not derived; §24.1's entry reads "not met by a derivation;
assumed as UA-31".

### 26.2 First order: recorded, one question asked

"First order is defined by what was first" is recorded in the plan under UA-8 as said. It
is not turned into a statement yet. Two readings are open, both mine: (i) first order is
the law's first term when it is written out in the hop, so it is a definition; (ii) order
in time is fixed by which record was first. The author has been asked which.
*Answered the same day: "Both". Both are formalised in §28.*

### 26.3 Item 5: the form in a moving group's coordinates

Lean: [`RecordLayer/FormInMovingChart.lean`](../CsdLean4/RecordLayer/FormInMovingChart.lean)
(UD-565); clause 15 of `interacting_operationalSpacetime_from_sigma`. No new assumption.

**Already in the repo.** For ideal charts, the boosts themselves, the Minkowski square is
one interval for all groups (`boostAtlas_hasInterval`). A moving group's chart from its
receptions is the boost of the event (`reception_chart_boostD`), and along the family the
groups' fitted points tend to the boosted events (`torus_two_groups_family_tendsto`). The
form built from records is in the lattice's coordinates (§21). Helpers
`one_le_boostGamma`, `boostGamma_three_fifths`. **Not in the repo:** the record-built form
in a moving group's coordinates.

**Added.** `formPull`, `boost4`; `formPull_mink4_boost4`; `abs_formPull_sub_le`;
`form_near_mink4_in_moving_chart` (a form within `ε` of the Minkowski entries in one frame
is within `16 γ² ε` of them in the frame moving at `v`);
`torus_family_form_in_moving_chart` (in the one flow, the form in the coordinates of the
group moving at `3/5` is within `47/(4 k)` of the Minkowski entries, with the signature
`(1, 3)` for `k ≥ 36`).

**Counterexample attempted first.** Could the form fail to be Lorentzian for the moving
group while being so at rest? Only through the error: the Minkowski entries are exactly
the same in boosted coordinates, so the moving group's form differs from them by the
resting error enlarged by at most `16 γ²`. At `3/5` that is a factor `25`, which is why
the signature needs `k ≥ 36` here and `k ≥ 2` at rest. There is no obstruction, only a
weaker bound.

**What it establishes.** Objective (6): the two groups, each in its own coordinates, find
one Lorentzian form from the same records, within errors that fall as `1/k`.

**What remains.** The moving group's coordinates are taken as the boost of the lattice's;
the group's own fitting error is not carried into the bound, and no flow has the
triangles' events charted by a group. One boost, along the first axis. By UA-25 the
resting group's places are the fabric's, so for it there is nothing to fit.

## 27. Two wing detectors, each with its own record (2027-01-01)

Lean: [`RecordLayer/TwoWingDetectors.lean`](../CsdLean4/RecordLayer/TwoWingDetectors.lean)
(UD-566). Assumption UA-24; no new assumption.

**Already in the repo.** No operation of the form `1 ⊗ V` changes an expectation of `A ⊗ 1`
(`arenaObs_remote_operation`): expectations, with no record. The detector of #445 conserves
the expectation of its own projector (`expectation_binaryFlow`) and of every Hermitian
matrix that commutes with it (`expectation_binaryFlow_of_commute`, #445; I wrote this
lemma again before the build showed it was there, and removed mine). Two runs on one system
with a new pointer have a product law (`joint_law_new_pointer`). The coincidence
detector's record has the singlet's weight (§25.1). **Not in the repo:** a detector on each
wing of a pair, run in turn.

**1. Question.** With a detector on each wing, each with its own pointer, does wing B's
setting change wing A's record statistics, and are the two records correlated as the
singlet's are?

**3 to 5.** `volume_binaryYes_after_commuting_detector`
(a second detector after a first that commutes with it reads its own expectation at the
carrier before the first ran); `pairWingA_record_after_pairWingB` (wing A's `Yes` volume is half
the ready volume after wing B's detector, at any setting, time and pointer start);
`pairWingA_record_same_for_every_pairWingB_pointer`; `half_ne_two_mul_P_st`.

**Counterexample attempted first.** The claim tested was "two wing detectors, each with a
record, reproduce the singlet's table". It fails: wing A's record does not depend on wing
B's pointer at all, so the joint law of the two records is a product, and the singlet's is
not unless `a·b = 0`. The detector moves the carrier by a unitary that commutes with its
projector and selects no branch; the correlation is not carried by two such pointers.

**7. What it establishes.** Two things, and they pull apart. Operational no-signalling
holds for records, not only for expectations: nothing done at wing B changes what wing A's
pointer shows, in volume. And the singlet's correlations are not in two separate records;
they are in the one record of the coincidence (§25.1). That is UA-26, the author's
statement that measuring one of an entangled pair forms one record against both, here
borne out by a theorem on the lattice pair: two records of this kind cannot do it.

**8. What remains.** The statement is for the detectors of #445. A detector that left the
carrier in the eigenstate it recorded would correlate two records, and whether such a
detector can be a flow of the arena is the question of outcome selection, which this
programme leaves with Posit 1 and UO-20. The joint volume is not computed. The wings are
the index's two factors.

## 28. "First order is defined by what was first", in both readings (2027-01-01)

Lean: [`RecordLayer/WhatWasFirst.lean`](../CsdLean4/RecordLayer/WhatWasFirst.lean) (UD-567).
No new assumption: both readings are definitions. The author's answer to §26.2: "Both".

### 28.1 The first reading: first order is the law's first term

**Already in the repo.** The lattice law's symbol at the angles `k` is
`cliffordSymbol α β (sinS J k) μ` (`latticeDiracHam_mulVec_spinorWave`); `|sin x − x| ≤
|x|³/4` (`abs_sin_sub_le_cube`); the one-component band `2J (1 − cos θ)` (`schrBand`) with
velocity `2J sin θ` (`hasDerivAt_schrBand`). **Not in the repo:** what the law's first term
is, and that the law is that term up to a stated order.

**Added.** `firstTermD` (`Σ_i 2J k_i α_i + μ β`); `norm_latticeSymbol_sub_firstTermD_le`
(the law differs from its first term by at most `Σ_i (|J|/2) |k_i|³ ‖α_i‖` for `|k_i| ≤ 1`);
`firstTermD_mul_self` (the first term has the mass shell exactly, for a Clifford family);
`abs_schrBand_le` (a one-component hop has no first term: its band is at most `|J| θ²`).

**What it establishes.** "First order in the hop" is not an assumption beside the law: it
is the law's first term, and every law written out in the hop has one. UA-8's remainder
loses that item. What is left is that the first term does not vanish; for one internal
component it does vanish, by `abs_schrBand_le` and, at the symbol, by
`eq_zero_of_reflection_one` (§17).

### 28.2 The second reading: order in time is fixed by which record was first

**Already in the repo.** Most of it. The order of two pointers' first displays is derived
from the relation "held by", with no time order put in (`HeldBy.exists_lt_firstDisplay`,
`HeldBy.firstDisplay_lt`); the relation has no cycles and is a strict partial order
(`not_transGen_feeds_self`, `isStrictOrder_feeds`); a tick count is unchanged by an
increasing relabelling of the flow parameter (`isTickCount_comp_orderIso`). **Not in the
repo:** that the order of two first displays is unchanged by such a relabelling.

**Added.** `firstTime`, `RecordFirst`; `firstTime_comp_orderIso`;
`recordFirst_comp_orderIso` (which of two records was first is the same for every
increasing relabelling of the flow parameter); `TickReadout.HeldBy.recordFirst`.

**What it establishes.** The order of records is a fact of the run and the readout. The
flow parameter labels the run and its values are not used by the order. So "earlier" can
mean "recorded first", which is the author's sentence.

**What remains.** The corpus's reading windows are still stated in the flow parameter
(UA-7). The order is for records that occur. The first term is written for the lattice
Dirac law, not for a general hop.

### 28.3 The list of §19, after §20, §26 and §28

| what was assumed (§15) | now |
|---|---|
| one energy magnitude for all internal states | a theorem under UA-29 (b) for two components and with UA-30 for four |
| first order in the hop | a definition: the law's first term (§28.1) |
| no direction without propagation | the first term does not vanish: still supplied |
| one form for all carriers | UA-31, the author's: intrinsic to the fabric |

## 29. Item M7 (b): a flow that prepares the pair (2027-01-01)

Lean: [`RecordLayer/PairPreparationFlow.lean`](../CsdLean4/RecordLayer/PairPreparationFlow.lean)
(UD-568). UA-28 is examined, not changed; no new assumption.

**Already in the repo.** A circuit of two gates that carries `|00⟩` to the Bell state
`|Φ⁺⟩` (`qmBellPrep_yields_phiplus`): gates, not a flow, and not the singlet. The singlet
as a given ray. For repeated runs on one system, one new pointer for each run gives a
product joint law (`volume_chainHistory`, #445). That a coordinate a detector's flow has
not touched keeps its product law with the apparatus (§25.4). **Not in the repo:** a flow
of one energy that makes the singlet from a product ray.

**1. Question.** Is there a flow of one energy that prepares the pair, and does the pair
so prepared meet UA-28's premise with an apparatus that has been used?

**3 to 5.** `prepK`, `prepP`, `prepH` (`i` times the rotation between the product states
`(0, 1)` and `(1, 0)`; Hermitian); `exp_smul_prepK`
(`exp(t K) = 1 + (cos t − 1) P + sin t · K`); `prepFlow_product_to_singlet` (the flow for
the time `π/4` carries the product ray of `(0, 1)` to the singlet's ray);
`prepared_pair_independent_of_used_apparatus`.

**Counterexample attempted first.** Can a flow with no term between the two particles
prepare the singlet from a product ray? No: such a flow is a product of two one-particle
flows and carries product rays to product rays (`arenaKick_idxFreeU_composite`). So the
preparing energy has to join the two particles, and `prepH` does.

**7. What it establishes.** M7 (b) in the sense available: the pair is prepared by a flow
of one energy; that flow reads no fibre coordinate; so a coordinate the apparatus's
history has not read is independent of the apparatus after both, which is UA-28's premise.

**8. What remains.** The independence is kept, not produced: the product law at the start
is assumed, and that the pair's fibre point is an untouched coordinate is what UA-28 says.
The preparing energy is on the internal pair; on the lattice it would be placed at the
site where the two particles meet, and that is not proved. After the preparation the two
particles are at one place; carrying them apart is the free flow of §14.

## 30. Item M1: the pair prepared at a site of the lattice, and the chain so far (2027-01-01)

Lean: [`RecordLayer/PairPreparationOnLattice.lean`](../CsdLean4/RecordLayer/PairPreparationOnLattice.lean)
(UD-569). No new assumption.

**Already in the repo.** The lemma the step needs, whole: the exponential of a matrix
embedded by an isometry is the embedded exponential plus the identity off the image
(`exp_conj_isometry`, `RecordLayer/RegionTransfer.lean`, #447). The placement `pairPlace`
and the preparing flow on the internal pair (§13, §29). **Not in the repo:** the placed
ray under the placed energy, and the preparing energy on the lattice.

**Added.** `arenaKick_idxFreeU_placed` (a ray placed through an isometry flows, under the
placed energy, as the placed flow); `latticePrepH`; `placed_apply_eq_zero_of_left`,
`placed_apply_eq_zero_of_right` (the energy has no entry where the two particles are not
both on the site); `prepFlow_on_lattice` (its flow for the time `π/4` carries the product
ray with both particles on `x` to the singlet placed on `x`).

**The chain of M1 on the pair of carriers, as it now stands.** Each step is a theorem; the
steps are flows in turn, not one energy.

1. *Preparation*: a product ray with both particles on a site → the singlet on that site
   (`prepFlow_on_lattice`).
2. *Weights at the sites*: the singlet's four weights and the CHSH value `−2√2`
   (`bell_weights_at_two_sites`, `chsh_lattice_eq_neg_two_sqrt_two`), for any two sites,
   these two equal.
3. *The pair's free flow*: the weights are read after it by the carried readings, and
   within the cone's tail by readings cut to regions (`arenaObs_flowed_coincidence`,
   `bell_weights_after_flow`).
4. *A record of the outcome*: the coincidence detector's `Yes` volume is the weight, before
   and after the flow (`bell_outcome_record_at_two_sites`,
   `bell_outcome_record_after_flow`).
5. *No signalling*: for expectations against a remote setting, with the cone's tail
   (`abs_arenaObs_pair_two_settings_outside_cone`); for records of two wing detectors,
   exactly (`pairWingA_record_after_pairWingB`).
6. *Beside the clocks and the messenger*: the pair's pointer in one flow with any arena of
   gated pointers, every count kept (`bell_pointer_in_joined_flow`,
   `tickCount_kept_beside_bell_pair`).

**What remains for M1.** One energy for the whole chain in place of flows in turn. The
pair moving while its pointer reads it in the joined flow (step 6 is for a pair energy
that commutes with the gate). Two particles that are not told apart by a label. The
preparing energy from the carriers' own law.

## 31. Item M1: the chain as the time-1 map of one energy (2027-01-02)

Lean: [`RecordLayer/PairChainOneEnergy.lean`](../CsdLean4/RecordLayer/PairChainOneEnergy.lean)
(UD-570). No new assumption.

**Already in the repo.** Three stages on one clock torus as the time-`1` map of one energy
(`seqFlow_one`, `RecordLayer/ClockedProtocol.lean`, #445); the detector's energy bounded at
a ready pointer (`detectorEnergy_bounds`); a relabelled ray's flow as the Schrödinger flow
(`idxArenaEquiv_kick_free`); the carrier's flow as a flow of the arena
(`hamiltonianFlow_sectorEnergy_schrodinger`). **Not in the repo:** the clock applied to
carrier stages followed by a detector, and to the pair.

**Added.** `pairChainFlow`, `pairChainFlow_one` (two carrier energies and a detector on one clock);
`arenaObs_latticePrepH_product` (the preparing energy reads `0` on the product ray, so its
stage meets the budget with `M = 0`); `pair_chain_one_energy` (steps 1, 3 and 4 of §30's
chain are the time-`1` map of one energy fixed in advance); `pair_chain_record_volume` (the
`Yes` volume of that one flow is `⟨P⟩` on the flowed singlet).

**Scope.** The budget `|b₀| + 32 t |⟨H₂⟩| < 1/16`, with `⟨H₂⟩` read on the singlet at the
site, restricts the level `H₂` is measured from and not its flow of rays. The clock starts
at `σ₁ = 0` exactly. The three terms are windowed: at most one is on at a time. One
detector and one projector, fixed in advance.

**What remains for M1.** Clock starts on arcs of positive volume (the design exists:
`RecordLayer/AutonomousRecordNetwork.lean`). The three terms on at once with no windows.
The pair moving under its pointer in the joined flow beside the clocks. Particles without
a label. The preparing energy from the carriers' own law.

## 32. LC2: a framework for operational no-signalling (2027-01-02)

Lean: [`RecordLayer/NoSignallingFramework.lean`](../CsdLean4/RecordLayer/NoSignallingFramework.lean),
[`RecordLayer/LocalInterventionsOnArena.lean`](../CsdLean4/RecordLayer/LocalInterventionsOnArena.lean),
[`RecordLayer/RepeatedBellRuns.lean`](../CsdLean4/RecordLayer/RepeatedBellRuns.lean)
(UD-571). No new assumption. Three clauses added to `universal_operational_causal_cone`
(44 to 46).

### 32.1 Scientific question

For which interventions of one side is every event the other side can access unchanged,
before communication arrives; does that survive sequences, adaptive choices and memory;
and where does it fail.

### 32.2 Existing results (surveyed first)

* Remote unitaries on a composite, as quantum statements: `Empirical/QM/NoCommunication.lean`,
  `RecordLayer/LocalLuders.lean`, `SigmaLayer/TensorSector.lean`. **Not used here** as a
  substitute: they are about density matrices, not about the corpus's flows and records.
* One operation before one reading, in the corpus's flows:
  `expectation_binaryFlow_of_commute`, `volume_binaryYes_after_commuting_detector`,
  `pairWingA_record_after_pairWingB`, `expectation_conserved_iff_commute`.
* One record after an arbitrary history, as a statement of laws (LC1, §9):
  `no_signalling_of_pairs_fibre_point`, `conditional_fibre_law_no_signalling`,
  `history_rect_eq_iff_conditional`.
* The rule that signals when its coordinate is known: `cdfSingletModel_signals_of_prior_record`.
* **Not in the repo:** a class of interventions closed under sequence and choice; the
  observer's information as an object; a statement for `n` runs; a composition theorem
  for laws.

### 32.3 Statements

**The information available to an observer** is a function of the microstate: a *view*
`v : X → V` for the pointwise theory, an *accessible history* `acc : H → HA` for the runs.

**The four kinds of probability.**

| kind | here | status |
|---|---|---|
| unconditional local marginal | an event of `v`, or of `acc`, alone | unchanged (theorems below) |
| conditioned on locally available information | an event of the accessible history with earlier records in it | unchanged (`history_conditioned_no_signalling`) |
| conditioned on information held remotely | an event that uses the other side's record | **changes** with the other side's setting (`remote_conditioning_depends_on_setting`); not a signal until that record arrives |
| postselection requiring classical communication | the same event once the record has arrived | **a signal if the same fibre coordinate is then read again** (`memory_correlations_signalling_counterexample`); not one with a new coordinate (`adaptive_protocol_no_signalling`, in which the other side's strategy may use everything) |

**The criterion**, in the form asked: for two allowed remote protocols `B`, `B'` and every
accessible event `E`, the probability of `E` is the same. Pointwise form: the view is the
same point (`adaptive_protocol_view_eq`), for every law. Law form: `NoSignalLaw μ h B B'`,
and for runs `runLaw … (acc ⁻¹' E)` equal.

**The hierarchy.**

| # | intervention | CSD implementation | class | theorem |
|---|---|---|---|---|
| 1 | local unitary | the carrier's flow by an energy of `𝓑` | remote | `isRemoteFor_remoteUnitary` |
| 2 | local apparatus coupling | the binary detector's flow, projector in `𝓑`, any time | remote | `isRemoteFor_remoteDetector` |
| 3 | measurement, outcome discarded | the same flow; the pointer is in `y` and not used | remote | the same |
| 4 | measurement, record retained | the same flow; the pointer stays in `y`, may be copied | remote | the same, `isRemoteFor_remoteMemory` |
| 5 | ancillary systems | a factor of the carrier's index, coupled by matrices of `𝓑` | remote | `kron_left_mem_localAlg` with `β := β × γ` |
| 6 | preparation and reset | any map of the other side's registers; a carrier factor renewed by exchange with an ancilla | remote | `isRemoteFor_remoteMemory`, item 1 |
| 7 | sequential operations | composition, iteration, `n` stages | closed | `IsRemoteFor.comp`, `.iterate`, `adaptive_protocol_view_eq` |
| 8 | adaptive settings | a remote map chosen by any function of the microstate; a local one by a function of the view | closed | `isRemoteFor_adaptive`, `isLocalFor_adaptive` |
| 9 | shared classical randomness | a coordinate both read and neither changes | closed | `isRemoteFor_shared`, `isLocalFor_shared` |
| 10 | repeated Bell experiments | `n` runs, a new fibre point each, memory on both sides | one law | `adaptive_protocol_no_signalling` |

### 32.4 Proof or counterexample

Each theorem was tried against a counterexample first; three survived as regressions.

* *A local choice may read anything?* No: `not_isLocalFor_of_reads_remote`.
* *No-signalling of laws composes?* Not without measure preservation:
  `composition_needs_measure_preservation`. With it: `no_signalling_closed_under_composition`.
  The corpus's flows preserve the arena's volume (`arenaVolume_map_binaryFlow`).
* *Single-run no-signalling extends to many runs with memory?* Yes for memory of records,
  pointers and registers on either side (`adaptive_protocol_no_signalling`,
  `lab_protocol_pointer_eq`). **No for memory of the fibre point**
  (`memory_correlations_signalling_counterexample`).

The arena's proof is one step: a matrix of the observer's, conjugated by a flow of the
observer's, is still the observer's (`conj_mem_localAlg`), and a matrix of the observer's
keeps its weight under a flow of the other side's.

### 32.5 Lean declarations

As listed in UD-571. Targets named by the task:
`local_instrument_preserves_remote_records` (arena),
`adaptive_protocol_no_signalling` (runs; pointwise form `adaptive_protocol_view_eq`),
`history_conditioned_no_signalling`, `no_signalling_closed_under_composition`,
`memory_correlations_signalling_counterexample`.

### 32.6 Assumptions consumed

* Pointwise theory and the arena: none. No law of the microstate is used.
* Runs: **UA-28**, as the product `ρ.prod μ` in `run_step_no_signalling`, and that the
  rule does not signal under the fibre point's law (for the singlet's rule a theorem:
  `cdfSingletModel_noSignalling_window`).
* The bridge to quantum instruments: a trace-preserving map on the other side's factor
  corresponds here to a flow of `𝓑` on that factor with an ancilla and registers, with the
  registers not read. The correspondence is not proved as a theorem about channels; what
  is proved is that every map of that form is remote.

### 32.7 What it establishes

The largest class supported: everything generated, by sequence and by choice from any
function of the microstate, from the carrier's flows by energies of `𝓑`, binary detectors
with projectors of `𝓑` on any pointer, and arbitrary maps of the other side's registers;
against local maps generated, by sequence and choice from the view, from the observer's
flows, detectors and pointer maps. For these, no-signalling holds for each microstate.
For records formed against both entities it holds for laws, run by run, under UA-28.

### 32.8 What remains, and what is excluded

Excluded, with the reason:

1. **A coupling outside `𝓑`** (a matrix that does not commute with the observer's): it is
   an action on the observer's side.
2. **A local choice that reads the other side's registers**: communication.
3. **A reset of a carrier factor to a fixed ray**: for an entangled ray no ray with that
   factor fixed has the other factor's weights (stated, not proved in Lean); the related
   no-go for a pointer is `RecordLayer/FreshPointer.lean` (`no_fresh_pointer_of_equiv`).
4. **A second reading of the same fibre coordinate after its record has been
   communicated**: signals.
5. **Detectors other than the smooth binary one**: not treated.

Remaining: the timing ("before ordinary causal communication can arrive") is carried by
which registers are in the view, not by the cone of the lattice; joining the classes to
the cone's tail (`abs_arenaObs_pair_two_settings_outside_cone`) is not done. The runs'
theorem for the coincidence detector's flow in place of the abstract rule. The channel
correspondence as a theorem.

### 32.9 Recommended next action

Join the classes to the cone: `𝓑` as the matrices supported outside the observer's
region at the time of reading, with the tail as the error.

## 33. LC2, item 9 of §32: the classes joined to the cone (2027-01-02)

Lean: [`RecordLayer/RemoteProtocolOutsideCone.lean`](../CsdLean4/RecordLayer/RemoteProtocolOutsideCone.lean)
(UD-572). No new assumption. Clause 47 of `universal_operational_causal_cone`.

**Already in the repo.** One kick that is the identity off sites within `ρ` of `c`, before
the flow: the reading at `x` a time `u` later moves by at most
`4‖D‖ exp(−λ(dist(c,x) − ρ) + 2|J| sinh(λ) u)` (`abs_arenaObs_kick_sub_torus_le`).
**Not in the repo:** closure of the kicks; operations at several times; which flows are
kicks of this kind.

**Counterexample tried first.** *Is the class closed with no cost?* At one time, yes
(`IdOffG.mul`). At different times, no: a kick followed by the flow and another kick is
not the identity off the sites, since the flow spreads the first. So the statement for
several times is a sum of tails, one for each time.

**Added.**

* `IdOffG.mul`, `idOffG_exp_of_siteSuppG`, `idOffG_idxFreeU_of_siteSuppG`: sequences at
  one time, and flows of energies supported on the sites, are in the class.
  `arenaKick_shifted_energy_eq`: the same for such an energy minus a constant, which is
  the form of the binary detector's motion of the carrier.
* `abs_reading_runProtocol_sub_le` (framework): errors add along a protocol.
* `abs_arenaObs_remote_protocol_sub_le`: `n` operations at any times, chosen in any way,
  each at most `T` before the reading: at most `n` tails.
  `abs_arenaObs_remote_protocol_sub_le_of_margin`: with the margin `m`, `n · 4‖D‖ e^{−λm}`.

**What this changes in §32.** The criterion now has its clause on time: for two allowed
remote protocols on sites within `ρ` of `c`, and a reading at `x`, the readings differ by
at most `2n` tails as long as `x` is outside the cone from `c` over the time `T`. The
classes of §32 defined by commutation give an identity; the classes defined by distance
give this bound.

**Scope.** An error, not an identity. Linear in the number of operation times. The
reading is an expectation on the carrier; the observer's own detector flow between the
operations is not in the statement. The lattice Dirac law on the torus.

**What remains of §32.8.** The runs' theorem for the coincidence detector's flow in place
of the abstract rule. The channel correspondence as a theorem. Here: the observer's
detector flow between the operations; whether the sum of tails can be one tail.

References: `specs/BACKLOG.md` #445 to #449; [`future-work.md`](future-work.md);
[`CSD-CHARTER.md`](CSD-CHARTER.md).
