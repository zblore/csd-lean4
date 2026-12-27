/-
Copyright (c) 2026 Zayn Blore. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zayn Blore
-/
module

public import CsdLean4.RecordLayer.UnifiedCausalArrival
public import CsdLean4.RecordLayer.LatticeMomentum

/-!
# No signalling from any operation on the other side: sequences, adaptive steps, ancillas

**Category:** 7-SigmaLayer (the record layer). The author's programme "Completion of emergent
spacetime and resolution of locality" (2026-12-27), SP0.5;
`specs/operational-spacetime-architecture.md` §9 (L10). No new assumption.

The corpus's no-signalling theorems (L10) are for one measurement on each wing of the
singlet. Here the statement is for any state of a composite `α × β` and any operation on
the `β` side. The `β` side holds whatever is there: the remote entity, its apparatus, its
registers, its ancillas, and the mechanism that selects its setting. A measurement made
there, a second one after it, and one chosen according to the record of the first, are all
operations on `β`.

* `kronecker_one_mul_one_kronecker_comm` — `(A ⊗ 1)(1 ⊗ V) = (1 ⊗ V)(A ⊗ 1)`;
* ★★★ `arenaObs_remote_operation` — **no operation on the other side changes any
  expectation on this side**: for every arena point `p`, every observable `A ⊗ 1` and every
  unitary of the form `1 ⊗ V`, the expectation of `A ⊗ 1` after the operation is the
  expectation before;
* ★★★ `arenaObs_remote_sequence` — **nor does any sequence of them**, whatever the order
  and however each was chosen;
* ★★ `heisenbergFlow_remote_generator` — the same for a flow: under an energy `1 ⊗ K` the
  observable `A ⊗ 1` does not move, for all time;
* ★★ `heisenbergFlow_local_sum` — with both sides running, `A ⊗ 1` under `H_A ⊗ 1 + 1 ⊗ K`
  evolves as under `H_A ⊗ 1` alone: nothing on this side depends on `K`;
* ★★★ `exists_coupling_changes_local_observable` — **the hypothesis cannot be dropped**: a
  unitary that couples the two sides (the exchange of two two-level systems) changes an
  observable of the form `A ⊗ 1`.

## What this establishes for SP0.5

Changing a local setting, a local sequence of measurements or a local adaptive strategy
(each is a choice of `V`, or of `K`):

1. can change the single underlying record that the other side reads (UD-494 to UD-497);
2. **cannot** change any expectation of the other side's observables, hence no outcome
   weight there, in any state of the pair, entangled or not;
3. hence cannot send a message, and cannot change what a later apparatus on the other side
   does on average, so long as the energy has no term coupling the two sides.

Conditioning on this side's outcome does change the other side's conditional weights
(`P(t ∣ s) = (1 − s t a·b)/2` for the singlet). That is selection among runs by a record
that has to be carried to the other side; it is not an operation of the form `1 ⊗ V`, and
the theorem says nothing against it.

## Exact scope

* **Expectations on the arena**, which are the weights of records by the corpus's volume
  theorems; the statement is for the statistics, not for the single state.
* **The two sides are two factors of the index.** For entities on a lattice the factors are
  two regions and a coupling between them exists (the hop along the lattice); there the
  statement holds up to the propagation bound, not exactly (SP0.6).
* An operation is a unitary or a flow. A measurement is an operation with its pointer in
  `β`. Discarding a system is not modelled separately.

References: `specs/future-work.md` (records to spacetime); `specs/BACKLOG.md` #448;
`specs/operational-spacetime-architecture.md` (§9);
`specs/unified-record-spacetime-plan.md` (UA-26, UD-494, UD-498);
`RecordLayer/UnifiedCausalArrival.lean` (`arenaObs_kick_of_commute`);
`RecordLayer/LatticeMomentum.lean` (`heisenbergFlow_eq_self_of_commute`);
`CV/ArenaBridge.lean` (`arenaObs`, `arenaKick`); `CV/LiebRobinson.lean` (`heisenbergFlow`).
-/

@[expose] public section

noncomputable section

open CSD.CV Matrix
open scoped Kronecker Matrix.Norms.L2Operator

namespace CSD.RecordLayer

variable {α β : Type*} [Fintype α] [DecidableEq α] [Fintype β] [DecidableEq β]

theorem kronecker_one_mul_one_kronecker_comm (A : Matrix α α ℂ) (V : Matrix β β ℂ) :
    (A ⊗ₖ (1 : Matrix β β ℂ)) * ((1 : Matrix α α ℂ) ⊗ₖ V)
      = ((1 : Matrix α α ℂ) ⊗ₖ V) * (A ⊗ₖ (1 : Matrix β β ℂ)) := by
  rw [← Matrix.mul_kronecker_mul, ← Matrix.mul_kronecker_mul, Matrix.mul_one, Matrix.one_mul,
    Matrix.mul_one, Matrix.one_mul]

/-- ★★★ **No operation on the other side changes any expectation on this side.** -/
theorem arenaObs_remote_operation (A : Matrix α α ℂ) {U : Matrix.unitaryGroup (α × β) ℂ}
    {V : Matrix β β ℂ} (hU : U.val = (1 : Matrix α α ℂ) ⊗ₖ V) (p : GenArena (α × β)) :
    arenaObs (A ⊗ₖ (1 : Matrix β β ℂ)) (arenaKick U p)
      = arenaObs (A ⊗ₖ (1 : Matrix β β ℂ)) p :=
  arenaObs_kick_of_commute (by rw [hU]; exact kronecker_one_mul_one_kronecker_comm A V) p

/-- ★★★ **Nor does any sequence of them.** -/
theorem arenaObs_remote_sequence (A : Matrix α α ℂ) (l : List (Matrix.unitaryGroup (α × β) ℂ))
    (hl : ∀ U ∈ l, ∃ V : Matrix β β ℂ, U.val = (1 : Matrix α α ℂ) ⊗ₖ V)
    (p : GenArena (α × β)) :
    arenaObs (A ⊗ₖ (1 : Matrix β β ℂ)) (l.foldr arenaKick p)
      = arenaObs (A ⊗ₖ (1 : Matrix β β ℂ)) p := by
  induction l with
  | nil => rfl
  | cons U l ih =>
    obtain ⟨V, hV⟩ := hl U (List.mem_cons_self)
    rw [List.foldr_cons, arenaObs_remote_operation A hV]
    exact ih fun W hW => hl W (List.mem_cons_of_mem _ hW)

/-- ★★ Under an energy on the other side alone, an observable of this side does not move. -/
theorem heisenbergFlow_remote_generator (A : Matrix α α ℂ) (K : Matrix β β ℂ) (t : ℝ) :
    heisenbergFlow ((1 : Matrix α α ℂ) ⊗ₖ K) t (A ⊗ₖ (1 : Matrix β β ℂ))
      = A ⊗ₖ (1 : Matrix β β ℂ) :=
  heisenbergFlow_eq_self_of_commute (kronecker_one_mul_one_kronecker_comm A K) t

/-- ★★ **With both sides running, this side does not depend on the other side's energy.** -/
theorem heisenbergFlow_local_sum (HA A : Matrix α α ℂ) (K : Matrix β β ℂ) (t : ℝ) :
    heisenbergFlow (HA ⊗ₖ (1 : Matrix β β ℂ) + (1 : Matrix α α ℂ) ⊗ₖ K) t
        (A ⊗ₖ (1 : Matrix β β ℂ))
      = heisenbergFlow (HA ⊗ₖ (1 : Matrix β β ℂ)) t (A ⊗ₖ (1 : Matrix β β ℂ)) := by
  have hc : Commute (HA ⊗ₖ (1 : Matrix β β ℂ)) ((1 : Matrix α α ℂ) ⊗ₖ K) :=
    kronecker_one_mul_one_kronecker_comm HA K
  have hA : Commute (A ⊗ₖ (1 : Matrix β β ℂ)) ((1 : Matrix α α ℂ) ⊗ₖ K) :=
    kronecker_one_mul_one_kronecker_comm A K
  have hpos : NormedSpace.exp (t • (HA ⊗ₖ (1 : Matrix β β ℂ) + (1 : Matrix α α ℂ) ⊗ₖ K))
      = NormedSpace.exp (t • (HA ⊗ₖ (1 : Matrix β β ℂ)))
        * NormedSpace.exp (t • ((1 : Matrix α α ℂ) ⊗ₖ K)) := by
    rw [smul_add]
    exact Matrix.exp_add_of_commute _ _ ((hc.smul_left t).smul_right t)
  have hneg : NormedSpace.exp ((-t) • (HA ⊗ₖ (1 : Matrix β β ℂ) + (1 : Matrix α α ℂ) ⊗ₖ K))
      = NormedSpace.exp ((-t) • ((1 : Matrix α α ℂ) ⊗ₖ K))
        * NormedSpace.exp ((-t) • (HA ⊗ₖ (1 : Matrix β β ℂ))) := by
    rw [smul_add, add_comm]
    exact Matrix.exp_add_of_commute _ _ ((hc.symm.smul_left (-t)).smul_right (-t))
  have e : heisenbergFlow (HA ⊗ₖ (1 : Matrix β β ℂ) + (1 : Matrix α α ℂ) ⊗ₖ K) t
        (A ⊗ₖ (1 : Matrix β β ℂ))
      = heisenbergFlow ((1 : Matrix α α ℂ) ⊗ₖ K) t
        (heisenbergFlow (HA ⊗ₖ (1 : Matrix β β ℂ)) t (A ⊗ₖ (1 : Matrix β β ℂ))) := by
    simp only [heisenbergFlow]
    rw [hpos, hneg]
    simp only [Matrix.mul_assoc]
  rw [e]
  refine heisenbergFlow_eq_self_of_commute ?_ t
  have c1 : Commute (NormedSpace.exp ((-t) • (HA ⊗ₖ (1 : Matrix β β ℂ))))
      ((1 : Matrix α α ℂ) ⊗ₖ K) := (hc.smul_left (-t)).exp_left
  have c2 : Commute (NormedSpace.exp (t • (HA ⊗ₖ (1 : Matrix β β ℂ))))
      ((1 : Matrix α α ℂ) ⊗ₖ K) := (hc.smul_left t).exp_left
  exact ((c1.mul_left hA).mul_left c2).eq

/-- The exchange of two two-level systems. -/
def exchangeTwo : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ :=
  Matrix.of fun p q => if p.1 = q.2 ∧ p.2 = q.1 then 1 else 0

/-- ★★★ **The hypothesis cannot be dropped**: a unitary that couples the two sides changes an
observable of the form `A ⊗ 1`. -/
theorem exists_coupling_changes_local_observable :
    ∃ (U : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ) (A : Matrix (Fin 2) (Fin 2) ℂ),
      Uᴴ * U = 1 ∧ Uᴴ * (A ⊗ₖ (1 : Matrix (Fin 2) (Fin 2) ℂ)) * U
        ≠ A ⊗ₖ (1 : Matrix (Fin 2) (Fin 2) ℂ) := by
  refine ⟨exchangeTwo, !![1, 0; 0, 0], ?_, fun h => ?_⟩
  · ext ⟨i, j⟩ ⟨k, l⟩
    fin_cases i <;> fin_cases j <;> fin_cases k <;> fin_cases l <;>
      simp [exchangeTwo, Matrix.mul_apply, Fintype.sum_prod_type, Fin.sum_univ_two,
        Matrix.conjTranspose_apply]
  · have h1 := congrFun (congrFun h (0, 1)) (0, 1)
    simp [exchangeTwo, Matrix.mul_apply, Fintype.sum_prod_type, Fin.sum_univ_two,
      Matrix.conjTranspose_apply, Matrix.kroneckerMap_apply, Matrix.one_apply] at h1

end CSD.RecordLayer

end
