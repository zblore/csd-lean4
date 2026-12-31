/-
Copyright (c) 2026 Zayn Blore. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zayn Blore
-/
module

public import CsdLean4.RecordLayer.OperationalSpacetimeFromSigma
public import CsdLean4.RecordLayer.BellApparatusInArena
public import CsdLean4.RecordLayer.NonzeroHolonomyFromRecords
public import CsdLean4.RecordLayer.InternalSpacetimeReconstruction
public import CsdLean4.RecordLayer.InteractingOperationalSpacetime
public import CsdLean4.RecordLayer.UniversalCausalCone
public import CsdLean4.RecordLayer.FabricProfileGeometry

/-!
# SP6: the integration of the programme's results

**Category:** 7-SigmaLayer (the record layer). The author's programme "Completion of emergent
spacetime and resolution of locality" (2026-12-27), SP6; BACKLOG #448;
`specs/operational-spacetime-architecture.md` §11 (the audit, result by result). No new
assumption.

One theorem, `emergent_physical_spacetime_from_sigma`: the conjunction of the capstones of
SP0 to SP5 and of the capstone that preceded the programme. Each conjunct is the statement of
an existing theorem as it stands (`type_of%`) and is closed by that theorem; nothing is a
hypothesis and nothing new is proved in this file.

* ★★★ `emergent_physical_spacetime_from_sigma`:
  1. `operationalSpacetime_from_sigma` — the torus family's flows (BACKLOG #447, S8);
  2. `bell_experiment_in_one_model` — SP0; its last conjunct is `csd_locality_classification`;
  3. `nonzero_holonomy_from_records` — SP1;
  4. `flat_control_from_records` — SP1's control;
  5. `internal_spacetime_reconstruction` — SP2;
  6. `interacting_operationalSpacetime_from_sigma` — SP3;
  7. `universal_operational_causal_cone` — SP4;
  8. `fabric_profile_read_by_records` — SP5, in the form decided under UA-27.

## The programme's eleven headings, against the conjuncts

The wording below was corrected after the independent review of 2026-12-30 (architecture
§11.9), which found several sentences of the first draft stronger than the statements.

1. **Autonomous record formation.** Conjunct 1 (its clauses 1, 2, 12): tick counts and
   detector records formed by one fixed energy from starts of non-zero volume. Its clauses 7
   and 11 (a record that controls a later interaction; the confined messenger) give open
   sets around the prepared starts, with no volume stated. Conjunct 6: the joined arena.
2. **Operational causal relations between records.** Conjunct 1 (clauses 3, 9, 11): the
   meeting as an event with its control; a remote record at the cone's rate; a time `t₀`
   before which a confined preparation is not recorded. Conjunct 7 (clauses 20 to 23,
   `RecordLayer/RecordConeOrder.lean`): the cone's order on events is a partial order, and a
   reading that depends on a kick above an explicit tail is after it in that order. **One
   half of an order, and arrival inside the cone is not general.** Clauses 24 to 26
   (`RecordLayer/RecordToRecordCone.lean`): the same for every setting of a remote
   apparatus, and, in the record network, one pointer's record only after the cone of
   another's has reached it, given that the released carrier has not reached the detector
   earlier. Clauses 27 and 28 (`RecordLayer/RecordNetworkOnLattice.lean`): with the
   lattice Dirac field as the network's carrier that condition is a theorem, and a
   record of `B` is in the future cone of `A`'s record, at the lattice's speed times the
   supplied strength of the release.
3. **Nonlocality and intervention locality.** Conjunct 2: the CHSH value of the record
   events is `−2√2` (the weights of the basins are the Born weights of the prepared ray, so
   this value is the quantum one, carried by the volumes); no unitary of the form `1 ⊗ V`
   changes the expectation of `A ⊗ 1`, and the record volumes do not signal; the record at a
   fixed state does depend on the far setting (parameter independence fails); on a lattice
   the response to a far operation is small outside the bound's cone. Classification A, with
   C's qualification for regions of one lattice. **Not decided:** L11 and L12. Conjunct 2 is
   a collection of statements on four models (a register energy, a carrier on a graph, the
   sixteen-dimensional two-wing arena where the records are, the torus), not one flow.
4. **An attainable limiting speed.** Conjuncts 1 and 7: for one detector `24576 Q k` sites
   along the first axis, no confined preparation has a count at
   `t₀ = (6144 Q k − Q)(1 − 1/(1000 k))`, about `7 Q` before the cone's time `6144 Q k`, and
   the cut messenger is recorded by `t₁` just after it. Both groups read the rate; the
   moving group's reading has the offsets of the Lorentz synchronisation at speed `3/5` in
   its definition (`movReading`), and both readings have the factor `4` (the hop's speed) in
   theirs. That the records' cone is the bound's cone in a limit (UO-32) is not proved.
5. **A cone shared across mechanisms.** Conjunct 7: clocks, messengers and directions on the
   one carrier share the bound's cone; the clock statements (`clock_rate_sub_lorentz_le`)
   are conditional on the count following the level phase. **Species with different hops do
   not share it** (`torus_three_species_one_arena`, `cone_species_not_similar`), so a cone
   common to all species is the assumption that their hops are equal.
6. **Internally reconstructed coordinates.** Conjunct 5: points fitting the family's
   readings exist (the witness is the event itself), each reading is of a named event, and
   the readings are stopped by records. Uniqueness of the fitted point is in the conjunction
   only in the limit `k → ∞` and, separately, for exact radar logs in `1 + 1` dimensions
   (`LogsRelated.params_unique`). The clocks' places, in each group's own frame, are the
   fabric's (UA-25); they are not obtained from exchanged signals.
7. **A Lorentzian form from records.** Conjunct 1 (clause 4) and conjunct 6: the form
   `gram6`, built from six triangles' clock readings with the supplied leg duration
   `2560 Q k` and the supplied speed `3/5`, in the basis of the flow time and the lattice
   axes, has every entry within `47/(100 k)` of the Minkowski form's; its signature `(1, 3)`
   for `k ≥ 2` follows from that nearness. It is not a form in reconstructed coordinates.
8. **Operationally identifiable curvature.** Conjuncts 3 and 4. On the lattice with a
   disclination of three quadrants, twenty-four runs, each inside one chart, read one
   distance each within `22 Q`; the positions fitted are the supplied chart coordinates
   corrected by those readings, and the charts' transitions are quarter turns by the
   lattice's construction (`flatCoord_overlap`, by `rfl`). Three such transitions compose to
   a map more than `1/2` from the identity; on the flat lattice the loop closes after four,
   within `1/2` of it. **The turn is the atlas's. No carrier, frame or clock is carried
   round the defect. This is not a curvature derived from dynamics.**
9. **Dependence of curvature on the energy distribution.** **Not established.** In conjunct
   8 the far region's energy and the far detector's strength are multiplied by a supplied
   factor `c` (UA-27), and the far detector's record forms at the flow time `T/c`. The two
   times are in the flow parameter; no clock is in the arena and no record compares the two
   places. The two places differ by a rate, and a field of rates has no holonomy
   (`rate_chain_closed`). No theorem says that matter produces the profile. No declaration
   of the corpus has the programme's name `energy_configuration_induces_curvature`.
10. **Controlled approximations and limits.** The torus readings carry explicit errors in
    `Q` and `k`. Limits in `k`: `torus_two_groups_family_tendsto` (conjunct 5),
    `torus_one_arena_rates_tendsto` (conjunct 6). `clock_rate_tendsto_lorentz` (conjunct 7)
    is a conditional limit along sequences whose errors are assumed to tend to `0`. No
    continuum limit of the lattice is taken. Every torus statement needs `Q ≥ 10⁴⁰ k⁸`, and
    the sets of starts shrink with `k`.
11. **Remaining assumptions.** UA-1 to UA-27 of `specs/unified-record-spacetime-plan.md`;
    the principal ones are listed result by result in the audit (architecture §11). None is
    a hypothesis of this theorem: they are in the definitions of the arenas.

## Exact scope

* **Not one model, and not one family.** Conjuncts 1, 6, 8 and parts of 5 and 7 are on the
  torus `(ZMod L)³`, `L = 65536 Q k`, hop `2`, in many arenas. Conjunct 2's records are on a
  sixteen-dimensional arena. Clauses 1 to 10 of conjunct 5 are radar records in `1 + 1`
  dimensions and the wall runs. Conjunct 7 has clocks of any hop and rest energy and species
  of hop `2c`. Conjuncts 3 and 4 are on the disclinated lattice. The theorem does not say
  that one flow has these properties.
* **Bounds differ.** `k ≥ 1`, `2`, `3` or `5` by clause (conjuncts 3 and 4 need `k ≥ 5`);
  `k ≥ 1000` for the wall run's velocity (a different `k`); `L ≥ 10¹⁹` for
  `dirac_lattice_corrections`; `1 ≤ c ≤ 12` or `2 ≤ c ≤ 12` for the factors.
* **What is supplied.** The lattice, its size and the lattice Dirac form of the energy with
  its Clifford matrices, whose dispersion is the relativistic one: the time dilation and the
  round cone come from it. The hop, and the factor `4` in the readings. The speed `3/5`, the
  moving group's synchronisation offsets and places. The rest ticks. The windows of flow
  time at which readings are taken (UA-7). The preparations and detector strengths. The
  rule that outcomes are the basins of the prepared ray. The atlas of the disclinated
  lattice. The profile of conjunct 8 and the far detector's strength.
* **Not in the theorem.** Einstein's field equations, and any link from matter to geometry.
  The programme forbids that work until the author has reviewed this position.

References: `specs/future-work.md` (records to spacetime); `specs/BACKLOG.md` #448, #447;
`specs/operational-spacetime-architecture.md` (§9 to §11);
`specs/unified-record-spacetime-plan.md` (UA-1 to UA-27, UD-541);
`RecordLayer/OperationalSpacetimeFromSigma.lean`; `RecordLayer/LocalityCapstone.lean`;
`RecordLayer/BellApparatusInArena.lean`; `RecordLayer/NonzeroHolonomyFromRecords.lean`;
`RecordLayer/InternalSpacetimeReconstruction.lean`;
`RecordLayer/InteractingOperationalSpacetime.lean`; `RecordLayer/UniversalCausalCone.lean`;
`RecordLayer/FabricProfileGeometry.lean`.
-/

@[expose] public section

noncomputable section

namespace CSD.RecordLayer

/-- ★★★ **SP6: the programme's results, in one statement.** See the module's header for the
conjuncts, for the eleven headings, and for what is not in the theorem. -/
theorem emergent_physical_spacetime_from_sigma :
    (type_of% @operationalSpacetime_from_sigma)
    ∧ (type_of% @bell_experiment_in_one_model)
    ∧ (type_of% @nonzero_holonomy_from_records)
    ∧ (type_of% @flat_control_from_records)
    ∧ (type_of% @internal_spacetime_reconstruction)
    ∧ (type_of% @interacting_operationalSpacetime_from_sigma)
    ∧ (type_of% @universal_operational_causal_cone)
    ∧ (type_of% @fabric_profile_read_by_records) :=
  ⟨@operationalSpacetime_from_sigma,
    @bell_experiment_in_one_model,
    @nonzero_holonomy_from_records,
    @flat_control_from_records,
    @internal_spacetime_reconstruction,
    @interacting_operationalSpacetime_from_sigma,
    @universal_operational_causal_cone,
    @fabric_profile_read_by_records⟩

end CSD.RecordLayer

end
