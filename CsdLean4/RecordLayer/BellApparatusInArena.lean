/-
Copyright (c) 2026 Zayn Blore. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zayn Blore
-/
module

public import CsdLean4.RecordLayer.LocalityCapstone
public import CsdLean4.RecordLayer.InhomogeneousMember
public import CsdLean4.RecordLayer.TwoWingStability
public import CsdLean4.RecordLayer.WeightedTransfer
public import CsdLean4.LF6.TwoWingBell
public import CsdLean4.CV.TwoWingCone

/-!
# The Bell experiment in one dynamical model: settings in the state, wings in the arena

**Category:** 7-SigmaLayer (the record layer). The author's programme "Completion of emergent
spacetime and resolution of locality" (2026-12-27), SP0.3;
`specs/operational-spacetime-architecture.md` §9 (L3, L5, L6, L10, L12). No new assumption.

`csd_locality_classification` (`RecordLayer/LocalityCapstone.lean`) left SP0.3 open in two
places: no single flow carried the settings in its state, and the wings were not placed in an
arena with a distance. Most of what SP0.3 asks is in the corpus, in the two-wing strand
(BACKLOG #131) and in the lattice bounds; what was missing is short and is proved here.

**Settings in the state.** A setting mechanism is a register `σ` beside the apparatus `ν`,
and the energy is block diagonal in the register: `settingH K`, the interaction `K s` when
the register reads `s`. This is one fixed energy; the setting is a coordinate of the state.

* `settingH`, `settingH_isHermitian`;
* ★★★ `heisenbergFlow_setting` — **the flow of the one energy is, block by block, the flow
  of the interaction of that block's setting**;
* ★★ `heisenbergFlow_setting_single` — an observable "the register reads `s` and `A`" evolves
  by `K s` alone;
* ★★ `heisenbergFlow_setting_register` — **the register's reading is a constant of the
  motion**: nothing in the flow changes a setting;
* `heisenbergFlow_kronecker_one`;
* ★★★ `heisenbergFlow_two_wings_settings` — **two wings, each with its apparatus and its
  setting register, one energy that is the sum of the two wings' block-diagonal energies:
  every observable of wing A, its register included, evolves by wing A's interaction at wing
  A's setting, whatever wing B's interactions and whatever wing B's register reads.**

**Wings in an arena with a distance.** On a carrier that hops along a graph the two wings are
two regions and the energy joins them, so the statement is a bound.

* ★★★ `abs_freeShift_two_settings_sub_le` — **a pointer on wing A's region is displaced, for
  two settings of an apparatus on wing B's region (two local changes of the energy there), by
  amounts that differ by at most `2 |z| t · 2 (2‖H‖t)^d/d! · ‖G‖ (‖W‖ + ‖W'‖) t`** when `d`
  steps of the graph from wing A's region miss wing B's.

**The assembly.**

* ★★★ `bell_experiment_in_one_model` — the statements above with those already in the
  corpus: the local chain is a product of two wing maps; the records of the two wings, as
  events of `Σ` after the flow from the prepared ray, have the CHSH value `−2√2`, above the
  local bound; one wing's record weights do not depend on the other's setting; the two-wing
  record persists under drift; the two wings' modes are spacelike in the graph of the
  interaction; no sequence of operations on the other side changes an expectation; on the
  torus lattice the commutator with a far observable is bounded at the records' own speed;
  and the classification.

## Exact scope

* **`settingH` is any family of interactions indexed by a register.** That the family is the
  corpus's singlet chain (`LF6.localDeisolationV` at each pair of axes) is an instance of the
  two-wing theorem, by the factorisation that is conjunct 5; the chain's unitary is not
  re-derived as the time-`1` map of a block-diagonal energy here.
* **The register is read in its basis.** A register in a superposition of settings is a
  state of the composite like any other; the block statements then hold block by block.
  How a register comes to read `s` (the choice of setting) is not modelled: it is a start,
  and measurement independence is the assumption that its law is independent of the fibre
  point (L6).
* **The arena's distance is the graph's**, with the cone of the bound (`2‖H‖`), not the
  records' cone, and no limit is taken: this is L5 for the apparatus, not L11. L12, the same
  with distances read from records, is not claimed; on the torus the records' speed is in
  conjunct 12 for the carrier, not yet for an apparatus with a setting.
* **No record is formed on the lattice here.** The Bell records (conjuncts 6 to 9) are on the
  dilated arena of the two-wing strand; the lattice statement is for pointers' displacements.

References: `specs/future-work.md` (records to spacetime); `specs/BACKLOG.md` #448, #131;
`specs/operational-spacetime-architecture.md` (§9);
`specs/unified-record-spacetime-plan.md` (UA-26, UD-485, UD-493 to UD-503, UD-537);
`RecordLayer/AdaptiveNoSignalling.lean` (`heisenbergFlow_local_sum`,
`arenaObs_remote_sequence`); `RecordLayer/InhomogeneousMember.lean`
(`abs_freeShift_localChange_sub_le`); `RecordLayer/LatticeMomentum.lean`
(`heisenbergFlow_eq_self_of_commute`); `CV/ProductRay.lean` (`exp_smul_kronecker_one`);
`LF6/LocalDeisolationFlow.lean` (`localDeisolation_factorises`); `LF6/TwoWingBell.lean`
(`chsh_preparedRecord_eq_neg_two_sqrt_two`); `LF6/TwoWingRecord.lean`
(`toReal_measure_preimage_wingAEvent_eq_of_setting`); `RecordLayer/TwoWingStability.lean`
(`measure_drift_wingCode_ne_le`); `CV/TwoWingCone.lean` (`spacelike_twoWing`);
`RecordLayer/WeightedTransfer.lean` (`norm_commutator_torus_axis_le`).
-/

@[expose] public section

noncomputable section

open CSD.CV CSD.LF6 NormedSpace
open scoped Matrix Matrix.Norms.L2Operator Kronecker

namespace CSD.RecordLayer

/-! ### Settings in the state -/

section Setting

variable {ν σ : Type*} [DecidableEq σ]

/-- **The energy with the setting in the state**: block diagonal in the register, the
interaction `K s` on the block where the register reads `s`. -/
def settingH (K : σ → Matrix ν ν ℂ) : Matrix (ν × σ) (ν × σ) ℂ := Matrix.blockDiagonal K

theorem settingH_isHermitian {K : σ → Matrix ν ν ℂ} (hK : ∀ s, (K s).IsHermitian) :
    (settingH K).IsHermitian := by
  unfold settingH
  rw [Matrix.IsHermitian, Matrix.blockDiagonal_conjTranspose]
  exact congrArg Matrix.blockDiagonal (funext hK)

variable [Fintype ν] [DecidableEq ν] [Fintype σ]

omit [DecidableEq σ] in
/-- The exponential of a family of matrices is the family of exponentials. -/
theorem pi_matrix_exp_apply (x : σ → Matrix ν ν ℂ) (s : σ) : exp x s = exp (x s) :=
  map_exp_of_mem_ball (𝕂 := ℂ) (Pi.evalRingHom (fun _ : σ => Matrix ν ν ℂ) s)
    (continuous_apply s) x (by
      rw [expSeries_radius_eq_top]
      exact edist_lt_top _ _)

/-- ★★★ **The flow of the one energy, block by block.** For generators `S s` and observables
`D s` indexed by the register, the Heisenberg flow of the block-diagonal generator carries the
block-diagonal observable to the block-diagonal of the flows. -/
theorem heisenbergFlow_setting (S D : σ → Matrix ν ν ℂ) (t : ℝ) :
    heisenbergFlow (Matrix.blockDiagonal S) t (Matrix.blockDiagonal D)
      = Matrix.blockDiagonal fun s => heisenbergFlow (S s) t (D s) := by
  unfold heisenbergFlow
  rw [← Matrix.blockDiagonal_smul, ← Matrix.blockDiagonal_smul, Matrix.exp_blockDiagonal,
    Matrix.exp_blockDiagonal, ← Matrix.blockDiagonal_mul, ← Matrix.blockDiagonal_mul]
  congr 1
  funext s
  rw [pi_matrix_exp_apply, pi_matrix_exp_apply]
  rfl

/-- ★★ **With the register reading `s`, the apparatus runs by the interaction of `s`.** -/
theorem heisenbergFlow_setting_single (S : σ → Matrix ν ν ℂ) (s : σ) (A : Matrix ν ν ℂ)
    (t : ℝ) :
    heisenbergFlow (Matrix.blockDiagonal S) t (Matrix.blockDiagonal (Pi.single s A))
      = Matrix.blockDiagonal (Pi.single s (heisenbergFlow (S s) t A)) := by
  rw [heisenbergFlow_setting]
  congr 1
  funext s'
  by_cases h : s' = s
  · subst h
    simp
  · simp [h, heisenbergFlow]

/-- ★★ **The register's reading is a constant of the motion.** An observable of the register
alone, `c s` on the block `s`, is not moved by the flow. -/
theorem heisenbergFlow_setting_register (S : σ → Matrix ν ν ℂ) (c : σ → ℂ) (t : ℝ) :
    heisenbergFlow (Matrix.blockDiagonal S) t
        (Matrix.blockDiagonal fun s => c s • (1 : Matrix ν ν ℂ))
      = Matrix.blockDiagonal fun s => c s • (1 : Matrix ν ν ℂ) := by
  rw [heisenbergFlow_setting]
  congr 1
  funext s
  exact heisenbergFlow_eq_self_of_commute (by rw [smul_mul_assoc, mul_smul_comm, one_mul,
    mul_one]) t

end Setting

/-! ### Two wings, each with its setting -/

section Wings

variable {α β : Type*} [Fintype α] [DecidableEq α] [Fintype β] [DecidableEq β]

/-- The flow of a generator of one side, on an observable of that side. -/
theorem heisenbergFlow_kronecker_one (X A : Matrix α α ℂ) (t : ℝ) :
    heisenbergFlow (X ⊗ₖ (1 : Matrix β β ℂ)) t (A ⊗ₖ (1 : Matrix β β ℂ))
      = heisenbergFlow X t A ⊗ₖ (1 : Matrix β β ℂ) := by
  unfold heisenbergFlow
  rw [exp_smul_kronecker_one, exp_smul_kronecker_one, ← Matrix.mul_kronecker_mul,
    ← Matrix.mul_kronecker_mul, one_mul, one_mul]

variable {νA νB σA σB : Type*} [Fintype νA] [DecidableEq νA] [Fintype νB] [DecidableEq νB]
  [Fintype σA] [DecidableEq σA] [Fintype σB] [DecidableEq σB]

/-- ★★★ **Two wings with their settings in the state, one energy.** Wing A is an apparatus
`νA` with a register `σA`, wing B an apparatus `νB` with a register `σB`; the generator is the
sum of the two wings' block-diagonal generators. Every observable of wing A that is block
diagonal in its register evolves, block by block, by wing A's generator at wing A's setting.
Wing B's generators and wing B's register do not enter. -/
theorem heisenbergFlow_two_wings_settings (SA DA : σA → Matrix νA νA ℂ)
    (SB : σB → Matrix νB νB ℂ) (t : ℝ) :
    heisenbergFlow
        (Matrix.blockDiagonal SA ⊗ₖ (1 : Matrix (νB × σB) (νB × σB) ℂ)
          + (1 : Matrix (νA × σA) (νA × σA) ℂ) ⊗ₖ Matrix.blockDiagonal SB) t
        (Matrix.blockDiagonal DA ⊗ₖ (1 : Matrix (νB × σB) (νB × σB) ℂ))
      = (Matrix.blockDiagonal fun a => heisenbergFlow (SA a) t (DA a))
          ⊗ₖ (1 : Matrix (νB × σB) (νB × σB) ℂ) := by
  rw [heisenbergFlow_local_sum, heisenbergFlow_kronecker_one, heisenbergFlow_setting]

end Wings

/-! ### Two wings as two regions of a carrier that hops along a graph -/

section Regions

variable {V n : Type*} [Fintype n] [DecidableEq n] [Nonempty n] {adj : V → V → Prop}
  {σ : n → V} {H W W' : Matrix n n ℂ}

/-- ★★★ **A pointer on one region, for two settings of an apparatus on another.** `H` hops
along the graph; `W` and `W'` are two Hermitian changes of the energy on the sites `Y` (the
other wing's apparatus at two settings); `G` is an observable on `X` whose cone of `d` steps
misses `Y`. A pointer coupled to `G` is displaced, up to `t`, by amounts that differ between
the two settings by at most `2 |z| t · 2 (2‖H‖t)^d/d! · ‖G‖ (‖W‖ + ‖W'‖) t`. -/
theorem abs_freeShift_two_settings_sub_le (hH : H.IsHermitian) (hW : W.IsHermitian)
    (hW' : W'.IsHermitian) (hhop : HopsG adj σ H) {X Y : Set V} {G : Matrix n n ℂ}
    (hG : SiteSuppG σ X G) (hWY : SiteSuppG σ Y W) (hWY' : SiteSuppG σ Y W') {d : ℕ}
    (hcone : Disjoint (growIterG adj X d) Y) (z : ℝ) {t : ℝ} (ht : 0 ≤ t) (p : GenArena n) :
    |freeShift (hH.add hW) G z p t - freeShift (hH.add hW') G z p t|
      ≤ 2 * |z| * t * (2 * ((2 * ‖H‖ * t) ^ d / d.factorial) * ‖G‖ * (‖W‖ + ‖W'‖) * t) := by
  have h1 := abs_le.1 (abs_freeShift_localChange_sub_le hH hW hhop hG hWY hcone z ht p)
  have h2 := abs_le.1 (abs_freeShift_localChange_sub_le hH hW' hhop hG hWY' hcone z ht p)
  have e : 2 * |z| * t * (2 * ((2 * ‖H‖ * t) ^ d / d.factorial) * ‖G‖ * (‖W‖ + ‖W'‖) * t)
      = 2 * |z| * t * (2 * ((2 * ‖H‖ * t) ^ d / d.factorial) * ‖G‖ * ‖W‖ * t)
        + 2 * |z| * t * (2 * ((2 * ‖H‖ * t) ^ d / d.factorial) * ‖G‖ * ‖W'‖ * t) := by ring
  rw [e, abs_le]
  constructor <;> linarith [h1.1, h1.2, h2.1, h2.2]

end Regions

/-! ### The assembly -/

/-- ★★★ **The Bell experiment in one dynamical model.** Each conjunct is the statement of the
theorem named in the header, taken as it stands. -/
theorem bell_experiment_in_one_model :
    (type_of% @heisenbergFlow_setting)
    ∧ (type_of% @heisenbergFlow_setting_register)
    ∧ (type_of% @heisenbergFlow_two_wings_settings)
    ∧ (type_of% @abs_freeShift_two_settings_sub_le)
    ∧ (type_of% @localDeisolation_factorises)
    ∧ (type_of% @chsh_preparedRecord_eq_neg_two_sqrt_two)
    ∧ (type_of% @bellClassicalBound_lt_abs_chsh_preparedRecord)
    ∧ (type_of% @toReal_measure_preimage_wingAEvent_eq_of_setting)
    ∧ (type_of% @measure_drift_wingCode_ne_le)
    ∧ (type_of% @spacelike_twoWing)
    ∧ (type_of% @arenaObs_remote_sequence)
    ∧ (type_of% @norm_commutator_torus_axis_le)
    ∧ (type_of% @csd_locality_classification) :=
  ⟨@heisenbergFlow_setting,
    @heisenbergFlow_setting_register,
    @heisenbergFlow_two_wings_settings,
    @abs_freeShift_two_settings_sub_le,
    @localDeisolation_factorises,
    @chsh_preparedRecord_eq_neg_two_sqrt_two,
    @bellClassicalBound_lt_abs_chsh_preparedRecord,
    @toReal_measure_preimage_wingAEvent_eq_of_setting,
    @measure_drift_wingCode_ne_le,
    @spacelike_twoWing,
    @arenaObs_remote_sequence,
    @norm_commutator_torus_axis_le,
    @csd_locality_classification⟩

end CSD.RecordLayer

end
