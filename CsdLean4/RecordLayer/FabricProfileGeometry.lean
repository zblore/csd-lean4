/-
Copyright (c) 2026 Zayn Blore. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zayn Blore
-/
module

public import CsdLean4.RecordLayer.FabricProfileRecords
public import CsdLean4.RecordLayer.InhomogeneousMember
public import CsdLean4.RecordLayer.LocalEnergyBalance
public import CsdLean4.RecordLayer.NonzeroHolonomyFromRecords

/-!
# SP5: the fabric's profile, read by records

**Category:** 7-SigmaLayer (the record layer). The author's programme "Completion of emergent
spacetime and resolution of locality" (2026-12-27), SP5; BACKLOG #448;
`specs/operational-spacetime-architecture.md` §10. Under UA-27 (the author, 2026-12-30): the
fabric's local properties are supplied properties of `Σ`.

The programme's target for SP5 is named `energy_configuration_induces_curvature`. That name is
not used here, because what is proved is not that statement: the profile is supplied, and no
theorem says that matter produces it. The theorem below states, as one conjunction of the
corpus's own theorems, what a supplied profile does to records. Each conjunct is the statement
of an existing theorem as it stands (`type_of%`) and is closed by that theorem; nothing is a
hypothesis and nothing new is proved in this file.

* ★★★ `fabric_profile_read_by_records`:
  1. `fabric_two_places_records` — two places of one fabric, the same experiment, records at
     `T` and at `T/c`;
  2. `fabricH_one` — with the factor `1` the fabric is the family's (the control);
  3. `place_shift_window` — the general statement behind 1, for any member whose propagator
     at `s/c` is the reference's at `s` on the preparation;
  4. `abs_arenaObs_localChange_sub_le`, 5. `abs_freeShift_localChange_sub_le` — a change of the
     fabric on a set of sites reaches a reading elsewhere no faster than the cone;
  6. `hasDerivAt_shift_varMass` — the force on momentum where the rest energy varies;
  7. `hasDerivAt_localEnergy` — the local energy changes by the currents into the site;
  8. `isTickCount_time_scale` — one factor everywhere is a change of the unit of time;
  9. `rate_chain_closed` — a field of rates has no holonomy;
  10. `nonzero_holonomy_from_records` — the holonomy the corpus does read, from a defect of
      the fabric (SP1);
  11. `torus_three_species_one_arena` — species with different hops read different cones.

## Exact scope

* **What SP5 asked and what this answers.** SP5 asks whether varying the physical energy
  distribution varies the reconstructed geometry, under one fixed law. Conjunct 1 varies the
  fabric's matrix from place to place and reads the difference by records; the matrix is the
  local energy, so the local energy does differ between the two places. But the difference
  is put into the law's coefficients, which the programme's acceptance criterion rules out as
  insufficient. The author's decision of 2026-12-30 is that this is the form the fabric's
  properties take at this stage. **The link from matter to the profile is not proved and is
  deferred to the field-equation stage.**
* **By task.** 1, 2, 4 (one carrier's local energy, its balance, the force): conjuncts 6, 7.
  6, 7, 11, 12 first item (two preparations, clock rates and signal times, read at both):
  conjunct 1, with two places of one fabric in the place of two preparations. 13 (not
  removable by units): one unit of time for the whole fabric cannot remove conjunct 1 when
  `c ≠ 1`; a unit chosen place by place can (conjunct 9), and the holonomy that no such choice
  removes is conjunct 10's, from a defect. 16 (changes propagate causally): conjuncts 4, 5.
  **Not done:** 3 (the energy of devices and pointers in the balance), 5 (stress), 8 to 10 (a
  mechanism from matter), 12 beyond rates (relative acceleration, tides), 14 (several species
  in the one profile), 15 (a moving source), 17, 18.

References: `specs/future-work.md` (records to spacetime); `specs/BACKLOG.md` #448, #447;
`specs/operational-spacetime-architecture.md` (§10);
`specs/unified-record-spacetime-plan.md` (UA-27, UD-538 to UD-540);
`RecordLayer/FabricProfileRecords.lean`; `RecordLayer/PlaceReadsLocalLaw.lean`;
`RecordLayer/InhomogeneousMember.lean`; `RecordLayer/LocalEnergyBalance.lean`;
`RecordLayer/UniformStrengthScaling.lean`; `RecordLayer/RecordHolonomy.lean`;
`RecordLayer/NonzeroHolonomyFromRecords.lean`; `RecordLayer/TwoSpeciesOneArena.lean`.
-/

@[expose] public section

noncomputable section

namespace CSD.RecordLayer

/-- ★★★ **SP5: the fabric's profile, read by records.** See the module's header for the
conjuncts and for what is not in the theorem. -/
theorem fabric_profile_read_by_records :
    (type_of% @fabric_two_places_records)
    ∧ (type_of% @fabricH_one)
    ∧ (type_of% @place_shift_window)
    ∧ (type_of% @abs_arenaObs_localChange_sub_le)
    ∧ (type_of% @abs_freeShift_localChange_sub_le)
    ∧ (type_of% @hasDerivAt_shift_varMass)
    ∧ (type_of% @hasDerivAt_localEnergy)
    ∧ (type_of% @isTickCount_time_scale)
    ∧ (type_of% @rate_chain_closed)
    ∧ (type_of% @nonzero_holonomy_from_records)
    ∧ (type_of% @torus_three_species_one_arena) :=
  ⟨@fabric_two_places_records,
    @fabricH_one,
    @place_shift_window,
    @abs_arenaObs_localChange_sub_le,
    @abs_freeShift_localChange_sub_le,
    @hasDerivAt_shift_varMass,
    @hasDerivAt_localEnergy,
    @isTickCount_time_scale,
    @rate_chain_closed,
    @nonzero_holonomy_from_records,
    @torus_three_species_one_arena⟩

end CSD.RecordLayer

end
