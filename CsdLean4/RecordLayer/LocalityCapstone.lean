/-
Copyright (c) 2026 Zayn Blore. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zayn Blore
-/
module

public import CsdLean4.RecordLayer.OnticInfluence
public import CsdLean4.RecordLayer.AdaptiveNoSignalling
public import CsdLean4.RecordLayer.EmergentMicrocausality
public import CsdLean4.RecordLayer.OnticInteractionDistance

/-!
# Where nonlocality resides in CSD: the classification

**Category:** 7-SigmaLayer (the record layer). The author's programme "Completion of emergent
spacetime and resolution of locality" (2026-12-27), SP0.7;
`specs/operational-spacetime-architecture.md` §9. No new assumption beyond UA-26.

One theorem that consumes the results of SP0.1 to SP0.6. Nothing in it is a hypothesis: the
model is concrete (`localChainModel`, the outcomes read after the corpus's local chain on
the sixteen-dimensional dilated arena), and the general clauses are quantified over every
model, state, energy and operation.

* `localChainVec`, `localChainVec_ne_zero`, `localChainModel` — the concrete model;
* ★★★ `csd_locality_classification` — eight clauses:
  1. **Bell's bound** holds for every model with local responses and one measure;
  2. **outcome independence** holds for every deterministic model;
  3. **the model read after the local chain**, with one measure on the underlying states,
     has the singlet's table at every pair of settings, does not signal, and **fails
     parameter independence for the single state** (so fails Bell's factorisation);
  4. **the reading that depends on the other setting**: for the arcs in the order that keeps
     wing A's outcomes together, wing A's reading does not change with wing B's setting,
     and that order is the one record formed with wing A's measurement first (UA-26);
  5. **no signalling from any operation on the other factor**, in any state, for any
     sequence of operations;
  6. **a coupling between the factors does change a local observable**;
  7. **on a lattice** the commutator with a far observable is at most `2 e^{−d}` times the
     norms outside the cone `d ≥ 2 e² ‖S‖ t`;
  8. **two sites influence one another at first order exactly when the energy joins them.**

## The classification

Of the programme's four possibilities the result is **A, Bell-nonlocal and operationally
causal**, with the qualification of **C** for regions of one lattice:

* deterministic evolution, one trajectory: kept;
* nonseparable states: kept (one record against both, UA-26);
* Bell correlations: reproduced (clause 3);
* measurement independence: kept, and assumed, not derived (one preparation volume);
* local measurement interactions: kept (the chain is a product of wing-local maps);
* operational no-signalling: proved, exactly for two factors (clause 5) and up to an
  exponentially small influence for two regions of a lattice (clause 7);
* what fails: parameter independence at the level of the single state (clause 3), at the
  reading of the one record, not through any interaction between the wings (clause 8: the
  energy has no such edge).

## What is not in the theorem (the open obligations of SP0)

* **SP0.3 proper** is `bell_experiment_in_one_model`
  (`RecordLayer/BellApparatusInArena.lean`): one energy with the settings in the state, two
  wings each with its register, and two regions of a carrier that hops along a graph. Clause
  3 here stays about rays supplied as the vectors of
  `LF6.localDeisolation_pointer_volume_local`; the chain is not re-derived there as the
  time-`1` map of a block-diagonal energy.
* **Relativistic microcausality and locality in the reconstructed metric** (L11, L12) are
  undecided: clause 7's cone is the bound's, not the records' (UO-32).
* **An attainable limiting speed and independent setting choices** are not clauses here;
  the first is N4 of the architecture, the second is assumed with measurement independence.
* Clause 4 is on the real fibre coordinate; that `localChainModel` is that model for its
  reindexing is not proved.

References: `specs/future-work.md` (records to spacetime); `specs/BACKLOG.md` #448;
`specs/operational-spacetime-architecture.md` (§9);
`specs/unified-record-spacetime-plan.md` (UA-26, UD-493 to UD-501);
`RecordLayer/LocalityClassification.lean`, `RecordLayer/BellLocalityBoundary.lean`,
`RecordLayer/OnticInfluence.lean`, `RecordLayer/AdaptiveNoSignalling.lean`,
`RecordLayer/EmergentMicrocausality.lean`, `RecordLayer/OnticInteractionDistance.lean`.
-/

@[expose] public section

noncomputable section

open MeasureTheory Matrix
open CSD.CV CSD.LF3 CSD.LF4 CSD.LF6 CSD.Empirical
open scoped Kronecker Matrix.Norms.L2Operator

namespace CSD.RecordLayer

/-- The dilated vector after the local chain, for a pair of settings, on `Fin 16`. -/
def localChainVec (C : MeasurementContext) : EuclideanSpace ℂ (Fin (15 + 1)) :=
  LinearIsometryEquiv.piLpCongrLeft 2 ℂ ℂ (finProdFinEquiv : Fin 4 × Fin 4 ≃ Fin (15 + 1))
    (Matrix.toEuclideanLin localDeisolationV (localNudgeVec C.a C.b))

theorem localChainVec_ne_zero (C : MeasurementContext) : localChainVec C ≠ 0 := by
  unfold localChainVec
  rw [Ne, LinearIsometryEquiv.map_eq_zero_iff]
  exact toEuclideanLin_localDeisolationV_ne_zero _ (localNudgeVec_ne_zero C.a C.b)

/-- **The outcomes read after the local chain**, on the fibre points. -/
def localChainModel : SharedContextOutcomeMaps KTorus :=
  basinModel (fun C => Projectivization.mk ℂ (localChainVec C) (localChainVec_ne_zero C))
    (finProdFinEquiv : Fin 4 × Fin 4 ≃ Fin (15 + 1))

/-- ★★★ **Where nonlocality resides in CSD.** -/
theorem csd_locality_classification :
    -- 1. Bell's bound
    (∀ (Λ : Type) [MeasurableSpace Λ] (μ : Measure Λ) [IsProbabilityMeasure μ]
        (S : SharedContextOutcomeMaps Λ), ResponseLocal S →
        MeasurableSharedContextOutcomeMaps S → ¬ ReproducesSingletAtCHSH μ S)
    -- 2. outcome independence
    ∧ (∀ (Λ : Type) (S : SharedContextOutcomeMaps Λ) (C : MeasurementContext) (l : Λ)
        (s t : Sign), (if S.F C l = (s, t) then (1 : ℝ) else 0)
          = (if (S.F C l).1 = s then 1 else 0) * (if (S.F C l).2 = t then 1 else 0))
    -- 3. the model read after the local chain
    ∧ ((∀ C, ReproducesSingletTableAt (volume : Measure KTorus) localChainModel C)
        ∧ OperationalNoSignalling (volume : Measure KTorus) localChainModel
        ∧ ¬ OnticParamIndep localChainModel ∧ ¬ BellFactorisable localChainModel)
    -- 4. which reading depends on the other setting
    ∧ (OnticParamIndepA cdfSingletModel
        ∧ ∀ (a b : DetectorSetting) (u : ℝ),
          cdfSingletModel.F ⟨a, b⟩ u = seqReadout a b u)
    -- 5. no signalling from any operation on the other factor
    ∧ (∀ (α β : Type) [Fintype α] [DecidableEq α] [Fintype β] [DecidableEq β]
        (A : Matrix α α ℂ) (l : List (Matrix.unitaryGroup (α × β) ℂ)),
        (∀ U ∈ l, ∃ V : Matrix β β ℂ, U.val = (1 : Matrix α α ℂ) ⊗ₖ V) →
        ∀ p : GenArena (α × β),
          arenaObs (A ⊗ₖ (1 : Matrix β β ℂ)) (l.foldr arenaKick p)
            = arenaObs (A ⊗ₖ (1 : Matrix β β ℂ)) p)
    -- 6. a coupling does change a local observable
    ∧ (∃ (U : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ) (A : Matrix (Fin 2) (Fin 2) ℂ),
        Uᴴ * U = 1 ∧ Uᴴ * (A ⊗ₖ (1 : Matrix (Fin 2) (Fin 2) ℂ)) * U
          ≠ A ⊗ₖ (1 : Matrix (Fin 2) (Fin 2) ℂ))
    -- 7. on a lattice
    ∧ (∀ (n V : Type) [Fintype n] [DecidableEq n] [Nonempty n] (adj : V → V → Prop)
        (σ : n → V) (S : Matrix n n ℂ), Sᴴ = -S → HopsG adj σ S →
        ∀ (X Y : Set V) (A B : Matrix n n ℂ), SiteSuppG σ X A → SiteSuppG σ Y B →
        ∀ (d : ℕ), Disjoint (growIterG adj X d) Y → ∀ t : ℝ, 0 ≤ t →
        2 * ‖S‖ * t * Real.exp 2 ≤ d →
          ‖heisenbergFlow S t A * B - B * heisenbergFlow S t A‖
            ≤ 2 * Real.exp (-(d : ℝ)) * ‖A‖ * ‖B‖)
    -- 8. first-order influence is adjacency
    ∧ (∀ (n : Type) [Fintype n] [DecidableEq n] (S : Matrix n n ℂ) (x y : n), x ≠ y →
        (firstOrder S x y = 0 ↔ S x y = 0 ∧ S y x = 0)) := by
  refine ⟨fun Λ _ μ _ S h hS => h.not_reproducesSingletAtCHSH hS μ,
    fun Λ S C l s t => outcome_independent S C l s t, ?_,
    ⟨cdfSingletModel_onticParamIndepA, fun a b u => cdfReadout_singlet_eq_seqReadout a b u⟩,
    fun α β _ _ _ _ A l hl p => arenaObs_remote_sequence A l hl p,
    exists_coupling_changes_local_observable,
    fun n V _ _ _ adj σ S hS hhop X Y A B hA hB d hcone t ht hfar =>
      norm_commutator_le_exp_neg hS hhop hA hB hcone ht hfar,
    fun n _ _ S x y hxy => firstOrder_eq_zero_iff S hxy⟩
  have h := localChain_bell_locality (M := 15) finProdFinEquiv localChainVec
    (fun _ => rfl) localChainVec_ne_zero
  exact ⟨h.1, h.2.1, h.2.2.1, h.2.2.2.2⟩

end CSD.RecordLayer

end
