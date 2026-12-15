/-
Copyright (c) 2026 Zayn Blore. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zayn Blore
-/
module

public import CsdLean4.RecordLayer.OutcomeJointLaw
public import CsdLean4.Thermo.SectorRestriction

/-!
# RecordLayer/FirstLink: the registers of the first run

**TERM-SCOPE(Hamiltonian)** — this module uses the *restricted* sense of "Hamiltonian";
`specs/TERMS.md` records what is backed and what is not.

**Category:** 7-SigmaLayer (dynamical measurement). The author's programme of 2026-12-13
("Physical origin of quantum measurement"), Task 5, the first link of the chain. BACKLOG #445.

The chain of `RegisterChain.lean` starts from a carrier whose two registers hold `1` and `0`.
This module asks where that start can come from. It gives two answers.

**The chain does not make its registers.** For any carrier, calibrated or not, a run outside its
corridor permutes the weights of the three factors: after `Yes` the measured factor and the
register of `1` exchange their weights, after `No` the measured factor and the register of `0`
do. So the weights that the roles name never change along the chain, and the carrier is
calibrated at the end exactly when it was calibrated at the start.

**No volume-preserving map makes them from a set of starts of positive volume.** A carrier whose
factor holds `1` exactly lies in a proper linear subspace, and the rays of a proper subspace
have Fubini–Study volume `0`. So for every map of the arena that preserves the arena volume
and is almost everywhere measurable, the starts whose carrier is left with a register holding
exactly `1`, or exactly `0`, have volume `0`. The flow of every smooth energy on the arena is
such a map (it is continuous and preserves the volume), and so are the detector, the exchanges,
the protocol, the reset and their compositions.

## Main results

* `weights_repeatProtocol_yes`, `weights_repeatProtocol_no` — a run permutes the three weights,
  on any carrier.
* `ChainHolds`, ★★ `chainHolds_registerChain` — the weights that the roles name are constant
  along the chain.
* ★★ `chainCalibrated_registerChain_iff` — the chain ends calibrated exactly when it started
  calibrated.
* `supportSubmodule`, `rep_mem_supportSubmodule_of_expectation_eq_one`,
  `rep_mem_supportSubmodule_compl_of_expectation_eq_zero` — holding `1` or `0` exactly puts the
  vector in a coordinate subspace.
* `arenaVolume_preimage_null` — an almost everywhere measurable map that preserves the arena
  volume pulls null sets back to null sets.
* ★★★ `arenaVolume_holdsOne_after_null`, `arenaVolume_holdsZero_after_null` — after any
  volume-preserving map the starts whose carrier holds exactly `1` (exactly `0`) on a diagonal
  projector that is not the identity (not zero) have volume `0`.
* ★★ `measurePreserving_arena_hamiltonianFlow`, `measurePreserving_binaryFlow`,
  `measurePreserving_exchangeFlow`, `measurePreserving_repeatProtocol`,
  `measurePreserving_pointerReset` — the flows of the corpus are measure preserving.
* ★★★ `arenaVolume_register_after_null`, `arenaVolume_register_after_hamiltonianFlow_null`,
  `arenaVolume_chainCalibrated_after_measurePreserving_null` — so none of them, and no energy on
  the arena, prepares a register on positive volume.
* ★★★ `arenaVolume_chainCalibrated_after_null`, `arenaVolume_chainCalibrated_null` — for the
  system with two registers: the calibrated starts of the chain have volume `0`, before and
  after any volume-preserving map.

## Exact scope

* The second answer is about exact calibration. A register that holds `1 − δ` and `δ` is not
  excluded on positive volume; the volume of such carriers and the repeat failure they cause
  are not computed here.
* It follows that the hypotheses of `measurement_chain` and of
  `repeatableBinaryMeasurement_threeQubit` are met on a set of carriers of volume `0`. Those
  theorems are statements at such carriers; they are not statements about a set of carriers of
  positive volume.
* The first answer needs each run outside its corridor. The second needs that the map
  preserves the arena volume and is almost everywhere measurable. It is a statement about maps
  of one arena: a map that does not preserve the volume (one that discards part of the arena,
  or a selection of starts by a record) is not covered, and neither is the chain as a map of
  the carrier with several pointer fibres, one per run. Selection by `n` records is in
  `RecordLayer/RecordSelectedRegister.lean`.
* Diagonal projectors only.
* The detector's calibration (UA-24) is assumed throughout. The weight is not derived.

## References

`RecordLayer/RegisterFromRecord.lean` (`expectation_bitProj_repeatProtocol_yes`,
`expectation_bitProj_repeatProtocol_no`); `RecordLayer/RegisterChain.lean` (`registerChain`,
`ChainCalibrated`); `Thermo/SectorRestriction.lean` (`kMuL_sector_eq_zero`);
`Mathlib/LinearAlgebra/Projectivization/FubiniStudyLebesgue.lean` (`fsMeasure_subspaceRays`);
`LF4/ArenaVolume.lean` (`arenaVolume_eq_ofReal_smul_kMuL`); `LF4/ArenaSymplectic.lean`
(`arenaVolume_map_hamiltonianFlow`); `RecordLayer/BinaryMeasurementTradeoff.lean`
(`continuous_repeatProtocol`);
`specs/unified-record-spacetime-plan.md` (UA-24); `specs/BACKLOG.md` #445; `specs/future-work.md`.
-/

@[expose] public section

noncomputable section

open Projectivization MeasureTheory Set Filter CSD.LF4 Matrix.UnitaryGroup
open scoped Manifold ContDiff LinearAlgebra.Projectivization Matrix.Norms.L2Operator Topology
open scoped Matrix

namespace CSD.RecordLayer

/-! ### A run permutes the weights -/

section General

variable {N : ℕ} {σ : Equiv.Perm (Fin (N + 1))} {A B C : Finset (Fin (N + 1))}

/-- After `Yes`, on any carrier, the measured factor and the register of `1` have exchanged
their weights and the third weight is unchanged. -/
theorem weights_repeatProtocol_yes (hσ : ∀ i, σ (σ i) = i)
    (hAB : ∀ i, σ i ∈ A ↔ i ∈ B) (hC : ∀ i, σ i ∈ C ↔ i ∈ C)
    {Sn : Matrix (Fin (N + 1)) (Fin (N + 1)) ℂ} (hSn : Sn.IsHermitian) {L ε : ℝ}
    (hL : L < 1 / 8) (hε0 : 0 < ε) (hε : ε < L) (x : CPN (N + 1)) (q : KTorus)
    (hq : rep (binaryFlow (bitProj A) rampF_periodic contDiff_rampF L (x, q)).2.1
      ∈ Ioc (3 * L + ε) (4 * L)) :
    expectation (bitProj A) (repeatProtocol (bitProj A) (σ.permMatrix ℂ) Sn L ε (x, q)).1
        = expectation (bitProj B) x
    ∧ expectation (bitProj B) (repeatProtocol (bitProj A) (σ.permMatrix ℂ) Sn L ε (x, q)).1
        = expectation (bitProj A) x
    ∧ expectation (bitProj C) (repeatProtocol (bitProj A) (σ.permMatrix ℂ) Sn L ε (x, q)).1
        = expectation (bitProj C) x := by
  have hBA : ∀ i, σ i ∈ B ↔ i ∈ A := fun i => by rw [← hAB (σ i), hσ]
  exact ⟨expectation_bitProj_repeatProtocol_yes hσ A hAB hSn hL hε0 hε x q hq,
    expectation_bitProj_repeatProtocol_yes hσ A hBA hSn hL hε0 hε x q hq,
    expectation_bitProj_repeatProtocol_yes hσ A hC hSn hL hε0 hε x q hq⟩

/-- After `No`, on any carrier, the measured factor and the register of `0` have exchanged
their weights and the third weight is unchanged. -/
theorem weights_repeatProtocol_no (hσ : ∀ i, σ (σ i) = i)
    (hAC : ∀ i, σ i ∈ A ↔ i ∈ C) (hB : ∀ i, σ i ∈ B ↔ i ∈ B)
    {Sy : Matrix (Fin (N + 1)) (Fin (N + 1)) ℂ} (hSy : Sy.IsHermitian) {L ε : ℝ}
    (hL : L < 1 / 8) (hε0 : 0 < ε) (hε : ε < L) (x : CPN (N + 1)) (q : KTorus)
    (hq : rep (binaryFlow (bitProj A) rampF_periodic contDiff_rampF L (x, q)).2.1
      ∈ Ioc (2 * L) (3 * L - ε)) :
    expectation (bitProj A) (repeatProtocol (bitProj A) Sy (σ.permMatrix ℂ) L ε (x, q)).1
        = expectation (bitProj C) x
    ∧ expectation (bitProj B) (repeatProtocol (bitProj A) Sy (σ.permMatrix ℂ) L ε (x, q)).1
        = expectation (bitProj B) x
    ∧ expectation (bitProj C) (repeatProtocol (bitProj A) Sy (σ.permMatrix ℂ) L ε (x, q)).1
        = expectation (bitProj A) x := by
  have hCA : ∀ i, σ i ∈ C ↔ i ∈ A := fun i => by rw [← hAC (σ i), hσ]
  exact ⟨expectation_bitProj_repeatProtocol_no hσ A hAC hSy hL hε0 hε x q hq,
    expectation_bitProj_repeatProtocol_no hσ A hB hSy hL hε0 hε x q hq,
    expectation_bitProj_repeatProtocol_no hσ A hCA hSy hL hε0 hε x q hq⟩

end General

/-! ### The weights that the roles name are constant along the chain -/

/-- The carrier of the state holds the weight `w j` on the factor of role `j`. -/
def ChainHolds (w : Fin 3 → ℝ) (s : ChainState) : Prop :=
  expectation (bitProj (factorYes (s.1 0))) s.2 = w 0
    ∧ expectation (bitProj (factorYes (s.1 1))) s.2 = w 1
    ∧ expectation (bitProj (factorYes (s.1 2))) s.2 = w 2

theorem chainCalibrated_iff_chainHolds (p : ℝ) (s : ChainState) :
    ChainCalibrated p s ↔ ChainHolds ![p, 1, 0] s := Iff.rfl

section Chain

variable {L ε : ℝ} {w : Fin 3 → ℝ}

/-- One run outside its corridor keeps the weights that the roles name, on any carrier. -/
theorem chainHolds_chainStep (hL : L < 1 / 8) (hε0 : 0 < ε) (hε : ε < L) (s : ChainState)
    (q : KTorus) (h : ChainHolds w s)
    (hq : chainPointer L s q ∈ Ioc (3 * L + ε) (4 * L)
      ∨ chainPointer L s q ∈ Ioc (2 * L) (3 * L - ε)) :
    ChainHolds w (chainStep L ε s q) := by
  have h01 : s.1 1 ≠ s.1 0 := s.1.injective.ne (by decide)
  have h02 : s.1 2 ≠ s.1 0 := s.1.injective.ne (by decide)
  have h12 : s.1 1 ≠ s.1 2 := s.1.injective.ne (by decide)
  obtain ⟨w0, w1, w2⟩ := h
  rcases hq with hy | hn
  · have hr0 : (s.1 * Equiv.swap 0 1 : Equiv.Perm (Fin 3)) 0 = s.1 1 := by simp
    have hr1 : (s.1 * Equiv.swap 0 1 : Equiv.Perm (Fin 3)) 1 = s.1 0 := by simp
    have hr2 : (s.1 * Equiv.swap 0 1 : Equiv.Perm (Fin 3)) 2 = s.1 2 := by
      rw [Equiv.Perm.mul_apply, Equiv.swap_apply_of_ne_of_ne (by decide) (by decide)]
    obtain ⟨e0, e1, e2⟩ := weights_repeatProtocol_yes (factorSwap_factorSwap (s.1 0) (s.1 1))
      (factorSwap_mem_factorYes _ _) (factorSwap_mem_factorYes_of_ne _ _ _ h02 h12.symm)
      (permMatrix_isHermitian (factorSwap_factorSwap (s.1 0) (s.1 2))) hL hε0 hε s.2 q hy
    unfold ChainHolds chainStep
    simp only [hy, ↓reduceIte, hr0, hr1, hr2]
    exact ⟨e1.trans w0, e0.trans w1, e2.trans w2⟩
  · have hny : chainPointer L s q ∉ Ioc (3 * L + ε) (4 * L) := fun hy => by
      have := hy.1
      have := hn.2
      linarith
    have hr0 : (s.1 * Equiv.swap 0 2 : Equiv.Perm (Fin 3)) 0 = s.1 2 := by simp
    have hr2 : (s.1 * Equiv.swap 0 2 : Equiv.Perm (Fin 3)) 2 = s.1 0 := by simp
    have hr1 : (s.1 * Equiv.swap 0 2 : Equiv.Perm (Fin 3)) 1 = s.1 1 := by
      rw [Equiv.Perm.mul_apply, Equiv.swap_apply_of_ne_of_ne (by decide) (by decide)]
    obtain ⟨e0, e1, e2⟩ := weights_repeatProtocol_no (factorSwap_factorSwap (s.1 0) (s.1 2))
      (factorSwap_mem_factorYes _ _) (factorSwap_mem_factorYes_of_ne _ _ _ h01 h12)
      (permMatrix_isHermitian (factorSwap_factorSwap (s.1 0) (s.1 1))) hL hε0 hε s.2 q hn
    unfold ChainHolds chainStep
    simp only [hny, ↓reduceIte, hr0, hr1, hr2]
    exact ⟨e2.trans w0, e1.trans w1, e0.trans w2⟩

/-- ★★ **The weights that the roles name are constant along the chain**, for any starting
carrier: after any list of runs, each outside its corridor, the measured factor, the register of
`1` and the register of `0` hold the weights they held at the start. -/
theorem chainHolds_registerChain (hL : L < 1 / 8) (hε0 : 0 < ε) (hε : ε < L)
    (qs : List KTorus) (s : ChainState) (h : ChainHolds w s) (hout : chainOutside L ε s qs) :
    ChainHolds w (registerChain L ε s qs) := by
  induction qs generalizing s with
  | nil => exact h
  | cons q qs ih =>
    exact ih (chainStep L ε s q) (chainHolds_chainStep hL hε0 hε s q h hout.1) hout.2

/-- ★★ **The chain does not make its registers.** After any list of runs, each outside its
corridor, the carrier is calibrated exactly when it was calibrated at the start. -/
theorem chainCalibrated_registerChain_iff {p : ℝ} (hL : L < 1 / 8) (hε0 : 0 < ε) (hε : ε < L)
    (qs : List KTorus) (s : ChainState) (hout : chainOutside L ε s qs) :
    ChainCalibrated p (registerChain L ε s qs) ↔ ChainCalibrated p s := by
  have h := chainHolds_registerChain (w := ![expectation (bitProj (factorYes (s.1 0))) s.2,
    expectation (bitProj (factorYes (s.1 1))) s.2,
    expectation (bitProj (factorYes (s.1 2))) s.2]) hL hε0 hε qs s ⟨rfl, rfl, rfl⟩ hout
  obtain ⟨h0, h1, h2⟩ := h
  constructor
  · rintro ⟨c0, c1, c2⟩
    exact ⟨h0.symm.trans c0, h1.symm.trans c1, h2.symm.trans c2⟩
  · rintro ⟨c0, c1, c2⟩
    exact ⟨h0.trans c0, h1.trans c1, h2.trans c2⟩

end Chain

/-! ### Holding `1` or `0` exactly is a zero-volume condition -/

section Null

variable {N : ℕ} {A : Finset (Fin (N + 1))}

/-- The vectors supported on the indices of `A`. -/
def supportSubmodule (A : Finset (Fin (N + 1))) :
    Submodule ℂ (EuclideanSpace ℂ (Fin (N + 1))) where
  carrier := {v | ∀ i, i ∉ A → v i = 0}
  add_mem' := fun ha hb i hi => by rw [PiLp.add_apply, ha i hi, hb i hi, add_zero]
  zero_mem' := fun _ _ => rfl
  smul_mem' := fun c v hv i hi => by rw [PiLp.smul_apply, hv i hi, smul_zero]

theorem supportSubmodule_ne_top (hA : A ≠ Finset.univ) : supportSubmodule A ≠ ⊤ := by
  intro h
  obtain ⟨i, hi⟩ : ∃ i, i ∉ A := by
    by_contra hc
    push Not at hc
    exact hA (Finset.eq_univ_iff_forall.2 hc)
  have hmem : EuclideanSpace.single i (1 : ℂ) ∈ supportSubmodule A := h ▸ Submodule.mem_top
  have h1 := hmem i hi
  simp at h1

theorem compl_ne_univ_of_nonempty (hA : A.Nonempty) : Aᶜ ≠ Finset.univ := by
  intro h
  obtain ⟨i, hi⟩ := hA
  have hmem := Finset.mem_univ i
  rw [← h, Finset.mem_compl] at hmem
  exact hmem hi

/-- The expectation of a diagonal projector, on the representative of the ray. -/
theorem expectation_bitProj_rep (A : Finset (Fin (N + 1))) (x : CPN (N + 1)) :
    expectation (bitProj A) x
      = (∑ i, if i ∈ A then ‖x.rep i‖ ^ 2 else 0) / ‖x.rep‖ ^ 2 := by
  have h := expectation_bitProj_mk A x.rep x.rep_nonzero
  rwa [Projectivization.mk_rep] at h

/-- A carrier that holds `1` exactly on `A` is supported on `A`. -/
theorem rep_mem_supportSubmodule_of_expectation_eq_one {x : CPN (N + 1)}
    (h : expectation (bitProj A) x = 1) : x.rep ∈ supportSubmodule A := by
  rw [expectation_bitProj_rep] at h
  have hn : (0 : ℝ) < ‖x.rep‖ ^ 2 := by
    have := norm_pos_iff.2 x.rep_nonzero
    positivity
  rw [div_eq_one_iff_eq hn.ne', EuclideanSpace.norm_sq_eq] at h
  intro i hi
  have hle : ∀ j ∈ Finset.univ, (if j ∈ A then ‖x.rep j‖ ^ 2 else 0) ≤ ‖x.rep j‖ ^ 2 := by
    intro j _
    split_ifs
    exacts [le_rfl, by positivity]
  have hi' := (Finset.sum_eq_sum_iff_of_le hle).1 h i (Finset.mem_univ i)
  simp only [hi, ↓reduceIte] at hi'
  exact norm_eq_zero.1 ((pow_eq_zero_iff two_ne_zero).1 hi'.symm)

/-- A carrier that holds `0` exactly on `A` is supported off `A`. -/
theorem rep_mem_supportSubmodule_compl_of_expectation_eq_zero {x : CPN (N + 1)}
    (h : expectation (bitProj A) x = 0) : x.rep ∈ supportSubmodule Aᶜ := by
  rw [expectation_bitProj_rep] at h
  have hn : (0 : ℝ) < ‖x.rep‖ ^ 2 := by
    have := norm_pos_iff.2 x.rep_nonzero
    positivity
  rw [div_eq_zero_iff, or_iff_left hn.ne'] at h
  intro i hi
  have hiA : i ∈ A := by
    by_contra hc
    exact hi (Finset.mem_compl.2 hc)
  have hnn : ∀ j ∈ Finset.univ, (0 : ℝ) ≤ if j ∈ A then ‖x.rep j‖ ^ 2 else 0 := by
    intro j _
    split_ifs
    exacts [by positivity, le_rfl]
  have hi' := (Finset.sum_eq_zero_iff_of_nonneg hnn).1 h i (Finset.mem_univ i)
  simp only [hiA, ↓reduceIte] at hi'
  exact norm_eq_zero.1 ((pow_eq_zero_iff two_ne_zero).1 hi')

/-- The carriers in a proper subspace have arena volume `0`, whatever the pointer. -/
theorem arenaVolume_fst_subspaceRays {R : Submodule ℂ (EuclideanSpace ℂ (Fin (N + 1)))}
    (hR : R ≠ ⊤) : arenaVolume N (Prod.fst ⁻¹' subspaceRays R) = 0 := by
  obtain ⟨p₀⟩ : Nonempty (CPN (N + 1)) := inferInstance
  rw [arenaVolume_eq_ofReal_smul_kMuL N p₀, Measure.smul_apply,
    CSD.Thermo.kMuL_sector_eq_zero p₀ hR, smul_zero]

variable {Φ : KSigma (N + 1) → KSigma (N + 1)}

/-- An almost everywhere measurable map that preserves the arena volume pulls null sets back to
null sets. -/
theorem arenaVolume_preimage_null (hae : AEMeasurable Φ (arenaVolume N))
    (hΦ : Measure.map Φ (arenaVolume N) = arenaVolume N)
    {Z : Set (KSigma (N + 1))} (hZm : MeasurableSet Z) (hZ : arenaVolume N Z = 0) :
    arenaVolume N (Φ ⁻¹' Z) = 0 := by
  rw [← Measure.map_apply_of_aemeasurable hae hZm, hΦ]
  exact hZ

/-- ★★★ **No volume-preserving map leaves a register holding exactly `1` on positive volume.**
For a diagonal projector that is not the identity, the starts whose carrier holds `1` exactly
after the map have arena volume `0`. -/
theorem arenaVolume_holdsOne_after_null (hae : AEMeasurable Φ (arenaVolume N))
    (hΦ : Measure.map Φ (arenaVolume N) = arenaVolume N)
    (hA : A ≠ Finset.univ) :
    arenaVolume N {z | expectation (bitProj A) (Φ z).1 = 1} = 0 :=
  measure_mono_null (fun _ hz => rep_mem_supportSubmodule_of_expectation_eq_one hz)
    (arenaVolume_preimage_null hae hΦ (measurable_fst (measurableSet_subspaceRays _))
      (arenaVolume_fst_subspaceRays (supportSubmodule_ne_top hA)))

/-- ★★★ **No volume-preserving map leaves a register holding exactly `0` on positive volume.**
For a diagonal projector that is not zero, the starts whose carrier holds `0` exactly after the
map have arena volume `0`. -/
theorem arenaVolume_holdsZero_after_null (hae : AEMeasurable Φ (arenaVolume N))
    (hΦ : Measure.map Φ (arenaVolume N) = arenaVolume N)
    (hA : A.Nonempty) :
    arenaVolume N {z | expectation (bitProj A) (Φ z).1 = 0} = 0 :=
  measure_mono_null (fun _ hz => rep_mem_supportSubmodule_compl_of_expectation_eq_zero hz)
    (arenaVolume_preimage_null hae hΦ (measurable_fst (measurableSet_subspaceRays _))
      (arenaVolume_fst_subspaceRays (supportSubmodule_ne_top (compl_ne_univ_of_nonempty hA))))

end Null

/-! ### The flows of the corpus -/

section Flows

variable {N : ℕ} {A : Finset (Fin (N + 1))}

/-- ★★ **The flow of every smooth energy on the arena is measure preserving**: it is continuous,
so measurable, and it preserves the arena volume. -/
theorem measurePreserving_arena_hamiltonianFlow {H : KSigma (N + 1) → ℝ}
    (hH : ContMDiff 𝓘(ℝ, ArenaModel N) 𝓘(ℝ, ℝ) ∞ H) (t : ℝ) :
    MeasurePreserving ((arenaForm_isSymplectic N).hamiltonianFlow hH t) (arenaVolume N)
      (arenaVolume N) :=
  ⟨((arenaForm_isSymplectic N).continuous_hamiltonianFlow hH t).measurable,
    arenaVolume_map_hamiltonianFlow hH t⟩

/-- The detector's flow is measure preserving. -/
theorem measurePreserving_binaryFlow (P : Matrix (Fin (N + 1)) (Fin (N + 1)) ℂ) {f : ℝ → ℝ}
    (hf : Function.Periodic f 1) (hc : ContDiff ℝ ∞ f) (t : ℝ) :
    MeasurePreserving (binaryFlow P hf hc t) (arenaVolume N) (arenaVolume N) :=
  ⟨(continuous_binaryFlow hf hc t).measurable, arenaVolume_map_binaryFlow hf hc t⟩

/-- The exchange's flow is measure preserving. -/
theorem measurePreserving_exchangeFlow {g : ℝ → ℝ} (S : Matrix (Fin (N + 1)) (Fin (N + 1)) ℂ)
    (hg : Function.Periodic g 1) (hc : ContDiff ℝ ∞ g) (t : ℝ) :
    MeasurePreserving (exchangeFlow S hg hc t) (arenaVolume N) (arenaVolume N) :=
  ⟨(continuous_exchangeFlow S hg hc t).measurable, arenaVolume_map_exchangeFlow S hg hc t⟩

/-- The protocol is measure preserving. -/
theorem measurePreserving_repeatProtocol (P Sy Sn : Matrix (Fin (N + 1)) (Fin (N + 1)) ℂ)
    (L ε : ℝ) : MeasurePreserving (repeatProtocol P Sy Sn L ε) (arenaVolume N) (arenaVolume N) :=
  ⟨(continuous_repeatProtocol P Sy Sn L ε).measurable, arenaVolume_map_repeatProtocol P Sy Sn L ε⟩

/-- The reset is measure preserving. -/
theorem measurePreserving_pointerReset (P : Matrix (Fin (N + 1)) (Fin (N + 1)) ℂ) (L : ℝ) :
    MeasurePreserving (pointerReset P L) (arenaVolume N) (arenaVolume N) :=
  measurePreserving_binaryFlow P rampF_periodic contDiff_rampF (-L)

variable {Φ : KSigma (N + 1) → KSigma (N + 1)}

/-- ★★★ **No measure-preserving map of the arena leaves a register holding exactly `1` or
exactly `0` on positive volume.** This covers the flow of every smooth energy on the arena, the
detector, the exchanges, the protocol, the reset, and every composition of them
(`MeasurePreserving.comp`). -/
theorem arenaVolume_register_after_null
    (hΦ : MeasurePreserving Φ (arenaVolume N) (arenaVolume N)) :
    (A ≠ Finset.univ → arenaVolume N {z | expectation (bitProj A) (Φ z).1 = 1} = 0)
    ∧ (A.Nonempty → arenaVolume N {z | expectation (bitProj A) (Φ z).1 = 0} = 0) :=
  ⟨arenaVolume_holdsOne_after_null hΦ.measurable.aemeasurable hΦ.map_eq,
    arenaVolume_holdsZero_after_null hΦ.measurable.aemeasurable hΦ.map_eq⟩

/-- ★★★ **No energy on the arena prepares a register on positive volume.** For the flow of every
smooth energy and every time, the starts whose carrier is left holding exactly `1` on a diagonal
projector that is not the identity have arena volume `0`, and likewise exactly `0` on one that
is not zero. -/
theorem arenaVolume_register_after_hamiltonianFlow_null {H : KSigma (N + 1) → ℝ}
    (hH : ContMDiff 𝓘(ℝ, ArenaModel N) 𝓘(ℝ, ℝ) ∞ H) (t : ℝ) :
    (A ≠ Finset.univ → arenaVolume N
      {z | expectation (bitProj A) ((arenaForm_isSymplectic N).hamiltonianFlow hH t z).1 = 1}
        = 0)
    ∧ (A.Nonempty → arenaVolume N
      {z | expectation (bitProj A) ((arenaForm_isSymplectic N).hamiltonianFlow hH t z).1 = 0}
        = 0) :=
  arenaVolume_register_after_null (measurePreserving_arena_hamiltonianFlow hH t)

end Flows

/-! ### The system with two registers -/

theorem zero_notMem_factorYes : ∀ a : Fin 3, (0 : Fin (7 + 1)) ∉ factorYes a := by decide

theorem factorYes_ne_univ (a : Fin 3) : factorYes a ≠ Finset.univ := fun h =>
  zero_notMem_factorYes a (h ▸ Finset.mem_univ _)

/-- ★★★ **The calibrated starts of the chain have volume `0` after any volume-preserving map.**
For every almost everywhere measurable map of the arena that preserves its volume, every role
assignment and every weight `p`, the starts whose carrier is left calibrated have arena
volume `0`. -/
theorem arenaVolume_chainCalibrated_after_null {Φ : KSigma (7 + 1) → KSigma (7 + 1)}
    (hae : AEMeasurable Φ (arenaVolume 7)) (hΦ : Measure.map Φ (arenaVolume 7) = arenaVolume 7)
    (p : ℝ) (r : Equiv.Perm (Fin 3)) :
    arenaVolume 7 {z | ChainCalibrated p (r, (Φ z).1)} = 0 := by
  have h1 : arenaVolume 7 {z | expectation (bitProj (factorYes (r 1))) (Φ z).1 = 1} = 0 :=
    arenaVolume_holdsOne_after_null (N := 7) (A := factorYes (r 1)) hae hΦ
      (factorYes_ne_univ (r 1))
  refine measure_mono_null (fun z hz => ?_) h1
  exact hz.2.1

/-- ★★★ **The calibrated carriers have volume `0`.** The hypotheses of the chain are met on a
set of carriers of arena volume `0`. -/
theorem arenaVolume_chainCalibrated_null (p : ℝ) (r : Equiv.Perm (Fin 3)) :
    arenaVolume 7 {z | ChainCalibrated p (r, z.1)} = 0 :=
  arenaVolume_chainCalibrated_after_null (Φ := id) aemeasurable_id Measure.map_id p r

/-- ★★★ **The protocol and the reset do not calibrate the chain on positive volume**, and
neither does any measure-preserving map of the arena: the starts whose carrier is left
calibrated have arena volume `0`. -/
theorem arenaVolume_chainCalibrated_after_measurePreserving_null
    {Φ : KSigma (7 + 1) → KSigma (7 + 1)}
    (hΦ : MeasurePreserving Φ (arenaVolume 7) (arenaVolume 7)) (p : ℝ)
    (r : Equiv.Perm (Fin 3)) : arenaVolume 7 {z | ChainCalibrated p (r, (Φ z).1)} = 0 :=
  arenaVolume_chainCalibrated_after_null hΦ.measurable.aemeasurable hΦ.map_eq p r

end CSD.RecordLayer

end
