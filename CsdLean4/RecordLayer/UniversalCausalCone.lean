/-
Copyright (c) 2026 Zayn Blore. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zayn Blore
-/
module

public import CsdLean4.RecordLayer.TwoGroupsLimitingSpeed
public import CsdLean4.RecordLayer.UniversalRecordSpeed
public import CsdLean4.RecordLayer.ObserverUniversality
public import CsdLean4.RecordLayer.OperationalCurvature
public import CsdLean4.RecordLayer.TriangleVelocityFamily
public import CsdLean4.RecordLayer.ClockReadingAnySpeed
public import CsdLean4.RecordLayer.BoostComposition
public import CsdLean4.RecordLayer.ThreeGroupsFamily
public import CsdLean4.RecordLayer.LatticeDirectionDetect
public import CsdLean4.RecordLayer.DiracLatticeCorrections
public import CsdLean4.RecordLayer.GeneralConeRigidity
public import CsdLean4.RecordLayer.TwoSpeciesOneArena
public import CsdLean4.RecordLayer.PerpendicularBoosts
public import CsdLean4.RecordLayer.RecordConeOrder
public import CsdLean4.RecordLayer.RecordToRecordCone
public import CsdLean4.RecordLayer.RecordNetworkOnLattice
public import CsdLean4.RecordLayer.TwoParticleLatticeWings
public import CsdLean4.RecordLayer.BellRecordAtTwoSites
public import CsdLean4.RecordLayer.BellRecordAfterFlow
public import CsdLean4.RecordLayer.ConeLawClassification
public import CsdLean4.RecordLayer.ConeLawForcing
public import CsdLean4.RecordLayer.ConeLawDoubling
public import CsdLean4.RecordLayer.ConeLawFirstOrder
public import CsdLean4.RecordLayer.CommonSpeedForcing
public import CsdLean4.RecordLayer.SharpConeAtTolerance
public import CsdLean4.RecordLayer.ConeOrderBoostInvariant
public import CsdLean4.RecordLayer.LocalInterventionsOnArena
public import CsdLean4.RecordLayer.RepeatedBellRuns
public import CsdLean4.RecordLayer.RemoteProtocolOutsideCone

/-!
# A common causal cone: what is shared by clocks, messengers and directions, and what is not

**Category:** 7-SigmaLayer (the record layer). The author's programme "Completion of emergent
spacetime and resolution of locality" (2026-12-27), SP4; the survey is
`specs/operational-spacetime-architecture.md` §10. No new assumption.

An assembly. Every conjunct is the statement of a theorem already in the corpus, taken as it
stands (`type_of%`) and closed by that theorem; nothing is a hypothesis and nothing new is
proved here. The list says which task of the programme each one answers.

1. Tasks 5, 8: the cone is round, of radius `2J t`, in every direction, for every preparation
   (`torus_family_round_cone`, `RecordLayer/TwoGroupsLimitingSpeed.lean`).
2. Tasks 1, 14: for every Clifford family, whatever its internal space and rest energy, the rate
   is fixed by the hop `J` alone (`norm_weighted_torus_propagator_le`,
   `RecordLayer/UniversalRecordSpeed.lean`).
3. Tasks 2, 6: two clocks with different hops, rest energies and momenta read one displacement
   (`two_clocks_one_displacement`, `RecordLayer/ObserverUniversality.lean`).
4. Task 6: every clock of the class reads the Lorentz rate within an explicit error
   (`clock_rate_sub_lorentz_le`, `RecordLayer/ObserverUniversality.lean`).
5. Task 6: and tends to it (`clock_rate_tendsto_lorentz`,
   `RecordLayer/ObserverUniversality.lean`).
6. Task 3: a clock that counts the flow time reads another geometry
   (`phase_and_flowTime_readings_differ`, `RecordLayer/ObserverUniversality.lean`).
7. Task 3: two species need not share a geometry (`cone_species_not_similar`,
   `RecordLayer/OperationalCurvature.lean`).
8. Task 8: the triangle with clocks moving along any lattice direction
   (`torus_family_triangle_dir`, `RecordLayer/TriangleVelocityFamily.lean`).
9. Tasks 8, 9: a clock at any momentum, in any direction, reads the interval of its displacement
   (`clock_reading_interval`, `RecordLayer/ClockReadingAnySpeed.lean`).
10. Tasks 6, 9: both groups read the messengers' speed as the same
   (`torus_two_groups_read_limiting_speed`, `RecordLayer/TwoGroupsLimitingSpeed.lean`).
11. Task 8: and across the motion (`torus_two_groups_read_transverse_pair`,
   `RecordLayer/TwoGroupsLimitingSpeed.lean`).
12. Task 10: boosts along one line compose (`boostD_boostD`,
   `RecordLayer/BoostComposition.lean`).
13. Task 10: three groups on two lines are consistent (`three_groups_transverse`,
   `RecordLayer/ThreeGroupsFamily.lean`).
14. Tasks 11, 12: the lattice's axes show in the clocks' rates at a finite momentum
   (`axis_face_same_rate_different_speed`, `RecordLayer/LatticeDirectionDetect.lean`).
15. Tasks 12, 13: the lattice's corrections against the records' resolution
   (`dirac_lattice_corrections`, `RecordLayer/DiracLatticeCorrections.lean`).
16. Task 14: a Lorentzian separation that vanishes on the boundary has the round cone
   (`lorentzian_null_boundary_round`, `RecordLayer/GeneralConeRigidity.lean`).

17. Tasks 2, 3, 4: messengers of three species in one arena, each with a detector pointer:
   two of one hop and different rest energies are not recorded before one cone's time, and
   one with the hop multiplied by `c` is recorded `c` times sooner, before that time
   (`torus_three_species_one_arena`, `RecordLayer/TwoSpeciesOneArena.lean`).
18. Task 4: the species with hop and rest energy multiplied by `c` has, at `t`, the evolved
   observables of the other at `c t` (`heisenbergFlow_scaled_species`,
   `RecordLayer/SpeciesCone.lean`).
19. Task 10: two perpendicular boosts do not compose to a boost
   (`boostD_perp_comp_ne_boost`, `RecordLayer/PerpendicularBoosts.lean`).
20. Task 7: the cone's order on events is a partial order (`isPartialOrder_coneBefore`,
   `RecordLayer/RecordConeOrder.lean`).
21. Task 7: along that order the proper times add to at most the proper time of the whole
   (`properTime_add_le_of_coneBefore`, `RecordLayer/RecordConeOrder.lean`).
22. Task 7: a reading on the torus that moves by more than the tail `4 ‖D‖ e^{−λ m}` under a
   kick is after the kick in the cone's order, with the cone opened by the margin
   (`mem_futureCone_of_response`, `RecordLayer/RecordConeOrder.lean`).
23. Task 7: a pointer's displacement does not tell the kick, at a resolution, before the cone
   reaches it (`le_detectTime_torus_kick`, `RecordLayer/RecordConeOrder.lean`).
24. Task 7: outside the cone by a margin, a reading on the torus is the same for every
   setting of a remote apparatus, up to the tail
   (`abs_arenaObs_two_settings_outside_cone`, `RecordLayer/RecordToRecordCone.lean`).
25. Task 7: in the record network, pointer `B` has no record before the cone of pointer
   `A`'s record reaches it (`RecordNet.not_display_B_before_cone`,
   `RecordLayer/RecordToRecordCone.lean`).
26. Task 7: and if `B` displays, the released carrier's clock since `A`'s record exceeds
   the bound (`RecordNet.record_B_inside_cone_of_A`,
   `RecordLayer/RecordToRecordCone.lean`).
27. Task 7: the record network with the lattice Dirac field as its carrier: `B` has no
   record outside the cone of `A`'s record (`diracNet_not_display_B_outside_cone`,
   `RecordLayer/RecordNetworkOnLattice.lean`).
28. Task 7: and if `B` displays, its event is in the future cone of `A`'s
   (`diracNet_record_B_in_cone_of_A`, `RecordLayer/RecordNetworkOnLattice.lean`).
29. Task 7: on every fibre and from any start, with an event pointer that measures its own
   carrier: the detector's displacement while the released lattice carrier is outside its
   cone (`abs_stepShift_released_torus_le`, `RecordLayer/RecordNetworkOnLattice.lean`; the
   theorem of BACKLOG #437 with the torus as the return carrier).
30. Tasks 4, 7: two particles on the torus, any joint ray: outside the cone by a margin, one
   wing's reading is the same for every setting of the other wing's apparatus, up to the
   tail (`abs_arenaObs_pair_two_settings_outside_cone`,
   `RecordLayer/TwoParticleLatticeWings.lean`).
31. Tasks 2, 4, 7: the singlet placed at two sites of the torus has the singlet's four
   joint weights and the CHSH value `−2√2` there, and after a flow time wing A's reading
   of that ray is the same for two settings of an apparatus outside the cone, up to the
   tail (`bell_pair_on_torus`, `RecordLayer/BellRecordAtTwoSites.lean`). The weights are
   of the placed ray before the flow.
32. Tasks 2, 7: after the pair's free flow the singlet's four weights are read, within
   the cone's tail times the number of sites, by the carried spin projectors cut to two
   regions around the two starting sites (`bell_weights_after_flow`,
   `RecordLayer/BellRecordAfterFlow.lean`).
33. Tasks 3, 14: what the cone's law assumes. Hermitian `α_i`, `β` are a Clifford family
   exactly when the symbol squares to `(μ² + Σ_i s_i²) · 1` at every `s`, `μ`
   (`isCliffordFamily_iff_mass_shell`, `RecordLayer/ConeLawClassification.lean`): the
   supplied law is equivalent to the mass shell, and is not derived.
34. Tasks 3, 14: with two internal components, a Hermitian law of first order that some
   invertible matrix carries to its negative has one shell; no Clifford relation is
   assumed (`singleShell_of_inversion_two`, `RecordLayer/ConeLawForcing.lean`). With
   four components the same properties do not give it (`not_singleShell_fourSpeeds`).
35. Tasks 3, 14: with four internal components, a Hermitian law of first order whose
   matrices are doubled and of trace zero has one shell (`singleShell_of_doubled`,
   `RecordLayer/ConeLawDoubling.lean`); the corpus's family has both properties
   (`cliffordThree_isDoubled`, `cliffordThree_trace`).
36. Tasks 3, 14: a shell `E² = μ² + n(k)` whose clocks obey the dilation law
   `E² (1 − v²/c²) = μ²` at a momentum has `n'² = 4 c² n` there: it is of first order
   (`first_order_of_dilation_law`, `RecordLayer/ConeLawFirstOrder.lean`). The dilation
   law is a relation between records and contains the kinematics of clocks.
37. Tasks 3, 14: with four components, a Hermitian first-order law that is carried to its
   negative and has doubled levels (UA-29 (b), UA-30) has one shell
   (`singleShell_of_inversion_doubled`, `RecordLayer/ConeLawDoubling.lean`).
38. Tasks 3, 14: two carriers with no term between them, as one law: the whole has one
   shell exactly when each has a shell and the two are the same
   (`singleShell_blockLaw_iff`, `RecordLayer/CommonSpeedForcing.lean`). One form for all
   carriers is one shell for the law taken whole.
39. Tasks 3, 14: two two-component carriers of opposite handedness are doubled by the map
   that exchanges them exactly when their speeds are equal (`weylPair_isDoubledBy_iff`).
40. Tasks 4, 7: the commutator at a tolerance: after a flow time that depends on the hop,
   the excess of speed and the tolerance only, the commutator at a separation of at least
   `(2|J| + ε) u` is below the tolerance, on every torus
   (`norm_commutator_torus_le_of_microTime_le`, `RecordLayer/SharpConeAtTolerance.lean`).
41. Tasks 4, 7: the record's cone at a tolerance: along the family both ends of the
   record's window are within any chosen `ε` of the rate `2J`
   (`torus_record_cone_at_tolerance`).
42. Tasks 4, 14: the cone's order is the same in every boosted frame
   (`coneBefore_boostD_iff`, `RecordLayer/ConeOrderBoostInvariant.lean`). Kinematics of the
   latent coordinates.
43. Tasks 4, 14: a response above the tail puts the displacement in the future cone in
   every boosted frame (`response_in_cone_every_frame`).
44. LC2: a detector on the other side, with any projector the other side may couple,
   leaves the observer's pointer at the same point
   (`local_instrument_preserves_remote_records`,
   `RecordLayer/LocalInterventionsOnArena.lean`).
45. LC2: over any number of runs with a new fibre point each, adaptive strategies and
   memory on both sides, the accessible history has one law
   (`adaptive_protocol_no_signalling`, `RecordLayer/NoSignallingFramework.lean`).
46. LC2, the regression: the singlet's rule does not signal in one run and does when
   the same coordinate is read in a second
   (`memory_correlations_signalling_counterexample`,
   `RecordLayer/RepeatedBellRuns.lean`).
47. LC2 joined to distance: `n` remote operations on sites within `ρ` of `c`, at any
   times during the flow and chosen in any way, move a reading at `x` by at most `n`
   tails (`abs_arenaObs_remote_protocol_sub_le`,
   `RecordLayer/RemoteProtocolOutsideCone.lean`).

## What is not in the theorem

* **Collective modes** of several carriers (task 5): the three messengers of conjunct 17
  have no term between them.
* **A common cone is an assumption on the hops** (task 4), not a consequence of the common
  lattice: conjunct 2 says the rate is the hop's, and conjuncts 17 and 18 show a species with
  another hop recorded outside the first cone. For the species of hop `2` and another rest
  energy, conjunct 17 is the cone's upper bound only; no packet of it is shown to arrive.
* **The electromagnetic sector** (task 15): nothing.
* The conjuncts are on several arenas.

References: `specs/future-work.md` (records to spacetime); `specs/BACKLOG.md` #448, #447;
`specs/operational-spacetime-architecture.md` (§10);
`specs/unified-record-spacetime-plan.md` (UA-25, UA-29, UA-30, UD-508 to UD-512, UD-536, UD-544, UD-546, UD-547, UD-548,
UD-549, UD-550, UD-551, UD-553, UD-554,
UD-555, UD-556, UD-558, UD-560, UD-563);
`RecordLayer/OperationalSpacetimeFromSigma.lean` (`operationalSpacetime_from_sigma`).
-/

@[expose] public section

noncomputable section

namespace CSD.RecordLayer

/-- ★★★ A common causal cone: what is shared by clocks, messengers and directions, and what is
not. Each conjunct is the statement of the theorem named in the header,
taken as it stands. -/
theorem universal_operational_causal_cone :
    (type_of% @torus_family_round_cone)
    ∧ (type_of% @norm_weighted_torus_propagator_le)
    ∧ (type_of% @two_clocks_one_displacement)
    ∧ (type_of% @clock_rate_sub_lorentz_le)
    ∧ (type_of% @clock_rate_tendsto_lorentz)
    ∧ (type_of% @phase_and_flowTime_readings_differ)
    ∧ (type_of% @cone_species_not_similar)
    ∧ (type_of% @torus_family_triangle_dir)
    ∧ (type_of% @clock_reading_interval)
    ∧ (type_of% @torus_two_groups_read_limiting_speed)
    ∧ (type_of% @torus_two_groups_read_transverse_pair)
    ∧ (type_of% @boostD_boostD)
    ∧ (type_of% @three_groups_transverse)
    ∧ (type_of% @axis_face_same_rate_different_speed)
    ∧ (type_of% @dirac_lattice_corrections)
    ∧ (type_of% @lorentzian_null_boundary_round)
    ∧ (type_of% @torus_three_species_one_arena)
    ∧ (type_of% @heisenbergFlow_scaled_species)
    ∧ (type_of% @boostD_perp_comp_ne_boost)
    ∧ (type_of% @isPartialOrder_coneBefore)
    ∧ (type_of% @properTime_add_le_of_coneBefore)
    ∧ (type_of% @mem_futureCone_of_response)
    ∧ (type_of% @le_detectTime_torus_kick)
    ∧ (type_of% @abs_arenaObs_two_settings_outside_cone)
    ∧ (type_of% @RecordNet.not_display_B_before_cone)
    ∧ (type_of% @RecordNet.record_B_inside_cone_of_A)
    ∧ (type_of% @diracNet_not_display_B_outside_cone)
    ∧ (type_of% @diracNet_record_B_in_cone_of_A)
    ∧ (type_of% @abs_stepShift_released_torus_le)
    ∧ (type_of% @abs_arenaObs_pair_two_settings_outside_cone)
    ∧ (type_of% @bell_pair_on_torus)
    ∧ (type_of% @bell_weights_after_flow)
    ∧ (type_of% @isCliffordFamily_iff_mass_shell)
    ∧ (type_of% @singleShell_of_inversion_two)
    ∧ (type_of% @singleShell_of_doubled)
    ∧ (type_of% @first_order_of_dilation_law)
    ∧ (type_of% @singleShell_of_inversion_doubled)
    ∧ (type_of% @singleShell_blockLaw_iff)
    ∧ (type_of% @weylPair_isDoubledBy_iff)
    ∧ (type_of% @norm_commutator_torus_le_of_microTime_le)
    ∧ (type_of% @torus_record_cone_at_tolerance)
    ∧ (type_of% @coneBefore_boostD_iff)
    ∧ (type_of% @response_in_cone_every_frame)
    ∧ (type_of% @local_instrument_preserves_remote_records)
    ∧ (type_of% @adaptive_protocol_no_signalling)
    ∧ (type_of% @memory_correlations_signalling_counterexample)
    ∧ (type_of% @abs_arenaObs_remote_protocol_sub_le) :=
  ⟨@torus_family_round_cone,
    @norm_weighted_torus_propagator_le,
    @two_clocks_one_displacement,
    @clock_rate_sub_lorentz_le,
    @clock_rate_tendsto_lorentz,
    @phase_and_flowTime_readings_differ,
    @cone_species_not_similar,
    @torus_family_triangle_dir,
    @clock_reading_interval,
    @torus_two_groups_read_limiting_speed,
    @torus_two_groups_read_transverse_pair,
    @boostD_boostD,
    @three_groups_transverse,
    @axis_face_same_rate_different_speed,
    @dirac_lattice_corrections,
    @lorentzian_null_boundary_round,
    @torus_three_species_one_arena,
    @heisenbergFlow_scaled_species,
    @boostD_perp_comp_ne_boost,
    @isPartialOrder_coneBefore,
    @properTime_add_le_of_coneBefore,
    @mem_futureCone_of_response,
    @le_detectTime_torus_kick,
    @abs_arenaObs_two_settings_outside_cone,
    @RecordNet.not_display_B_before_cone,
    @RecordNet.record_B_inside_cone_of_A,
    @diracNet_not_display_B_outside_cone,
    @diracNet_record_B_in_cone_of_A,
    @abs_stepShift_released_torus_le,
    @abs_arenaObs_pair_two_settings_outside_cone,
    @bell_pair_on_torus,
    @bell_weights_after_flow,
    @isCliffordFamily_iff_mass_shell,
    @singleShell_of_inversion_two,
    @singleShell_of_doubled,
    @first_order_of_dilation_law,
    @singleShell_of_inversion_doubled,
    @singleShell_blockLaw_iff,
    @weylPair_isDoubledBy_iff,
    @norm_commutator_torus_le_of_microTime_le,
    @torus_record_cone_at_tolerance,
    @coneBefore_boostD_iff,
    @response_in_cone_every_frame,
    @local_instrument_preserves_remote_records,
    @adaptive_protocol_no_signalling,
    @memory_correlations_signalling_counterexample,
    @abs_arenaObs_remote_protocol_sub_le⟩

end CSD.RecordLayer

end
