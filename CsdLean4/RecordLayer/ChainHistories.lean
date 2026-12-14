/-
Copyright (c) 2026 Zayn Blore. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zayn Blore
-/
module

public import CsdLean4.RecordLayer.NearCalibratedChain

/-!
# RecordLayer/ChainHistories: the joint law of `n` runs with new pointers

**Category:** 7-SigmaLayer (dynamical measurement). The author's programme of 2026-12-13
("Physical origin of quantum measurement"), Task 5, the joint law of `n` outcomes. BACKLOG #445.

A history of `n` runs of the chain of `RegisterChain.lean` is a list of `n` pointer pairs, one
new pointer per run, and a list of `n` outcomes. The history is *realised* when every pointer
starts ready, every run is outside its corridor, and run `i` has the outcome `b i`.

**The realised histories are a product set.** The weight of the measured factor is the same at
every link (`chainHolds_registerChain`), so whether run `i` says `Yes` outside the corridor is a
condition on the pointer `i` alone, with the same threshold at every link.

**So the joint law is a product.** The volume of the lists of pointers realising the outcomes
`b` is the product over the runs of `(L w − ε) / 32` for a `Yes` and `(L (1 − w) − ε) / 32` for
a `No`, where `w` is the weight of the measured factor at the start.

**The lists with every run outside its corridor** have volume `((L − 2ε) / 32)ⁿ`, the fraction
`(1 − 2ε / L)ⁿ` of the `n` ready pointer pairs.

## Main results

* `branchSet`, `volume_branchSet` — the pointer pairs of one outcome outside the corridor, for
  a measured weight `e`, and their volume.
* `chainBranch`, `chainBranch_eq` — the same set at a state of the chain.
* `chainHistory`, ★★ `chainHistory_iff` — a history is realised exactly when each pointer lies
  in the branch set of its outcome.
* `chainOutside_ofFn` — a realised history meets the hypothesis `chainOutside` of the chain
  theorems.
* ★★★ `volume_chainHistory` — the joint law of `n` outcomes is a product.
* ★★★ `volume_chainOutReady` — the lists with every run outside its corridor have volume
  `((L − 2ε) / 32)ⁿ`.
* `joint_law_n_runs`, `volume_outside_n_runs` — the same from the starting carrier of the
  system with two registers.

## Exact scope

* New pointers only: one pointer pair per run, none reset. The reset pointer's joint law is
  given for two runs in `OutcomeJointLaw.lean` and is not a product.
* The volumes are of lists of pointer pairs at a fixed starting carrier, in the product Haar
  volume. The carrier is not averaged.
* The corridor must fit inside each branch: `ε ≤ L w` and `ε ≤ L (1 − w)`.
* The histories with a run in its corridor are not described; their volume is the rest,
  `(L / 32)ⁿ − ((L − 2ε) / 32)ⁿ`, by subtraction only.
* The start may be any carrier holding the weight `w` on the measured factor; the registers
  need not be calibrated for these volumes.
* The detector's calibration (UA-24) is assumed throughout. The weight is not derived.

## References

`RecordLayer/RegisterChain.lean` (`chainStep`, `chainOutside`, `registerChain`);
`RecordLayer/FirstLink.lean` (`ChainHolds`, `chainHolds_chainStep`);
`RecordLayer/OutcomeJointLaw.lean` (`binaryYesOutSet_eq`, `binaryNoOutSet_eq`,
`joint_law_new_pointer`); `specs/unified-record-spacetime-plan.md` (UA-24);
`specs/BACKLOG.md` #445; `specs/future-work.md`.
-/

@[expose] public section

noncomputable section

open Projectivization MeasureTheory Set Filter CSD.LF4
open scoped Manifold ContDiff LinearAlgebra.Projectivization Matrix.Norms.L2Operator Topology
open scoped Matrix ENNReal

namespace CSD.RecordLayer

/-! ### One outcome outside the corridor -/

/-- The ready pointer pairs of one outcome outside the corridor, when the measured factor holds
the weight `e`: `Yes` is `θ₁ ∈ (L (1 − e) + ε, L]`, `No` is `θ₁ ∈ (0, L (1 − e) − ε]`. -/
def branchSet (L ε e : ℝ) (b : Bool) : Set KTorus :=
  cond b ((rep ⁻¹' Ioc (L * (1 - e) + ε) L) ×ˢ (rep ⁻¹' Ioc (0 : ℝ) (1 / 32)))
    ((rep ⁻¹' Ioc 0 (L * (1 - e) - ε)) ×ˢ (rep ⁻¹' Ioc (0 : ℝ) (1 / 32)))

theorem measurableSet_branchSet (L ε e : ℝ) (b : Bool) : MeasurableSet (branchSet L ε e b) := by
  cases b
  · exact (measurable_rep measurableSet_Ioc).prod (measurable_rep measurableSet_Ioc)
  · exact (measurable_rep measurableSet_Ioc).prod (measurable_rep measurableSet_Ioc)

/-- The volume of one outcome outside the corridor. -/
theorem volume_branchSet {L ε e : ℝ} (hL : L ≤ 1) (hε : 0 ≤ ε)
    (he0 : ε ≤ L * e) (he1 : ε ≤ L * (1 - e)) (b : Bool) :
    volume (branchSet L ε e b)
      = ENNReal.ofReal (cond b ((L * e - ε) / 32) ((L * (1 - e) - ε) / 32)) := by
  cases b
  · show volume ((rep ⁻¹' Ioc 0 (L * (1 - e) - ε)) ×ˢ (rep ⁻¹' Ioc (0 : ℝ) (1 / 32)))
      = ENNReal.ofReal ((L * (1 - e) - ε) / 32)
    rw [Measure.volume_eq_prod, Measure.prod_prod,
      volume_repPreimage le_rfl (by linarith) (by nlinarith),
      volume_repPreimage le_rfl (by norm_num) (by norm_num), ← ENNReal.ofReal_mul (by linarith)]
    congr 1
    ring
  · show volume ((rep ⁻¹' Ioc (L * (1 - e) + ε) L) ×ˢ (rep ⁻¹' Ioc (0 : ℝ) (1 / 32)))
      = ENNReal.ofReal ((L * e - ε) / 32)
    rw [Measure.volume_eq_prod, Measure.prod_prod,
      volume_repPreimage (by linarith) (by linarith) hL,
      volume_repPreimage le_rfl (by norm_num) (by norm_num), ← ENNReal.ofReal_mul (by linarith)]
    congr 1
    ring

/-- The two outcomes outside the corridor together have volume `(L − 2ε) / 32`. -/
theorem volume_branchSet_union {L ε e : ℝ} (hL : L ≤ 1) (hε : 0 < ε)
    (he0 : ε ≤ L * e) (he1 : ε ≤ L * (1 - e)) :
    volume (branchSet L ε e true ∪ branchSet L ε e false)
      = ENNReal.ofReal ((L - 2 * ε) / 32) := by
  have hdisj : Disjoint (branchSet L ε e true) (branchSet L ε e false) :=
    Set.disjoint_left.2 fun q hy hn => by
      have h1 : L * (1 - e) + ε < rep q.1 := hy.1.1
      have h2 : rep q.1 ≤ L * (1 - e) - ε := hn.1.2
      linarith
  rw [measure_union hdisj (measurableSet_branchSet L ε e false),
    volume_branchSet hL hε.le he0 he1 true, volume_branchSet hL hε.le he0 he1 false,
    ← ENNReal.ofReal_add (by simp only [Bool.cond_true]; linarith)
      (by simp only [Bool.cond_false]; linarith)]
  congr 1
  simp only [Bool.cond_true, Bool.cond_false]
  ring

/-! ### Histories of the chain -/

/-- The ready pointer pairs for which the run from the state `s` has the outcome `b` outside
its corridor. -/
def chainBranch (L ε : ℝ) (s : ChainState) (b : Bool) : Set KTorus :=
  cond b (binaryYesOutSet (bitProj (factorYes (s.1 0))) L ε s.2)
    (binaryNoOutSet (bitProj (factorYes (s.1 0))) L ε s.2)

section Chain

variable {L ε : ℝ} {w : Fin 3 → ℝ}

/-- At a state whose measured factor holds `w 0`, the branch sets are those of the weight
`w 0`. -/
theorem chainBranch_eq (hL0 : 0 < L) (hL : L < 1 / 4) (hε : 0 ≤ ε) (s : ChainState)
    (h : ChainHolds w s) (b : Bool) : chainBranch L ε s b = branchSet L ε (w 0) b := by
  cases b
  · show binaryNoOutSet (bitProj (factorYes (s.1 0))) L ε s.2 = _
    rw [binaryNoOutSet_eq (bitProj_isHermitian _) (bitProj_mul_self _) hL0 hL hε, h.1]
    rfl
  · show binaryYesOutSet (bitProj (factorYes (s.1 0))) L ε s.2 = _
    rw [binaryYesOutSet_eq (bitProj_isHermitian _) (bitProj_mul_self _) hL0 hL hε, h.1]
    rfl

/-- **A realised history**: from the state `s`, the pointers `f` give the outcomes `b`, each
pointer ready and each run outside its corridor. -/
def chainHistory (L ε : ℝ) : (n : ℕ) → ChainState → (Fin n → KTorus) → (Fin n → Bool) → Prop
  | 0, _, _, _ => True
  | n + 1, s, f, b => f 0 ∈ chainBranch L ε s (b 0)
      ∧ chainHistory L ε n (chainStep L ε s (f 0)) (Fin.tail f) (Fin.tail b)

/-- A pointer in a branch set gives a run outside its corridor. -/
theorem chainPointer_of_mem_chainBranch {s : ChainState} {q : KTorus} {b : Bool}
    (h : q ∈ chainBranch L ε s b) :
    chainPointer L s q ∈ Ioc (3 * L + ε) (4 * L)
      ∨ chainPointer L s q ∈ Ioc (2 * L) (3 * L - ε) := by
  cases b
  · exact Or.inr (show q ∈ binaryNoOutSet (bitProj (factorYes (s.1 0))) L ε s.2 from h).2
  · exact Or.inl (show q ∈ binaryYesOutSet (bitProj (factorYes (s.1 0))) L ε s.2 from h).2

/-- ★★ **The realised histories are a product set.** From a state whose measured factor holds
`w 0`, the pointers `f` realise the outcomes `b` exactly when each pointer lies in the branch
set of its outcome for the weight `w 0`. -/
theorem chainHistory_iff (hL0 : 0 < L) (hL : L < 1 / 8) (hε0 : 0 < ε) (hε : ε < L) :
    ∀ (n : ℕ) (s : ChainState) (f : Fin n → KTorus) (b : Fin n → Bool), ChainHolds w s →
      (chainHistory L ε n s f b ↔ ∀ i, f i ∈ branchSet L ε (w 0) (b i)) := by
  intro n
  induction n with
  | zero => exact fun _ _ _ _ => ⟨fun _ i => i.elim0, fun _ => trivial⟩
  | succ n ih =>
    intro s f b h
    show (f 0 ∈ chainBranch L ε s (b 0)
      ∧ chainHistory L ε n (chainStep L ε s (f 0)) (Fin.tail f) (Fin.tail b)) ↔ _
    rw [Fin.forall_fin_succ, ← chainBranch_eq hL0 (by linarith) hε0.le s h (b 0)]
    refine and_congr_right fun h0 => ?_
    exact ih _ _ _ (chainHolds_chainStep hL hε0 hε s (f 0) h
      (chainPointer_of_mem_chainBranch h0))

/-- A realised history meets the hypothesis of the chain theorems: every run of the list is
outside its corridor. -/
theorem chainOutside_ofFn : ∀ (n : ℕ) (s : ChainState) (f : Fin n → KTorus) (b : Fin n → Bool),
    chainHistory L ε n s f b → chainOutside L ε s (List.ofFn f) := by
  intro n
  induction n with
  | zero => exact fun _ _ _ _ => by rw [List.ofFn_zero]; trivial
  | succ n ih =>
    intro s f b h
    rw [List.ofFn_succ]
    exact ⟨chainPointer_of_mem_chainBranch h.1, ih _ _ _ h.2⟩

/-- ★★★ **The joint law of `n` outcomes with new pointers is a product.** From a state whose
measured factor holds `w 0`, the lists of pointers that realise the outcomes `b` have volume the
product over the runs of `(L w₀ − ε) / 32` for a `Yes` and `(L (1 − w₀) − ε) / 32` for a `No`. -/
theorem volume_chainHistory (hL0 : 0 < L) (hL : L < 1 / 8) (hε0 : 0 < ε) (hε : ε < L)
    (n : ℕ) (s : ChainState) (h : ChainHolds w s) (he0 : ε ≤ L * w 0)
    (he1 : ε ≤ L * (1 - w 0)) (b : Fin n → Bool) :
    volume {f : Fin n → KTorus | chainHistory L ε n s f b}
      = ∏ i, ENNReal.ofReal (cond (b i) ((L * w 0 - ε) / 32) ((L * (1 - w 0) - ε) / 32)) := by
  have hset : {f : Fin n → KTorus | chainHistory L ε n s f b}
      = Set.pi univ fun i => branchSet L ε (w 0) (b i) := by
    ext f
    rw [Set.mem_univ_pi]
    exact chainHistory_iff hL0 hL hε0 hε n s f b h
  rw [hset, volume_pi_pi]
  exact Finset.prod_congr rfl fun i _ =>
    volume_branchSet (by linarith) hε0.le he0 he1 (b i)

/-- ★★★ **The lists with every run outside its corridor** have volume `((L − 2ε) / 32)ⁿ`: the
fraction `(1 − 2ε / L)ⁿ` of the lists of `n` ready pointer pairs. -/
theorem volume_chainOutReady (hL0 : 0 < L) (hL : L < 1 / 8) (hε0 : 0 < ε) (hε : ε < L)
    (n : ℕ) (s : ChainState) (h : ChainHolds w s) (he0 : ε ≤ L * w 0)
    (he1 : ε ≤ L * (1 - w 0)) :
    volume {f : Fin n → KTorus | ∃ b, chainHistory L ε n s f b}
      = ENNReal.ofReal ((L - 2 * ε) / 32) ^ n := by
  have hset : {f : Fin n → KTorus | ∃ b, chainHistory L ε n s f b}
      = Set.pi univ fun _ : Fin n => branchSet L ε (w 0) true ∪ branchSet L ε (w 0) false := by
    ext f
    rw [Set.mem_univ_pi]
    constructor
    · rintro ⟨b, hb⟩ i
      have hi := (chainHistory_iff hL0 hL hε0 hε n s f b h).1 hb i
      cases hbi : b i <;> rw [hbi] at hi
      · exact Or.inr hi
      · exact Or.inl hi
    · intro hf
      have hex : ∀ i, ∃ c : Bool, f i ∈ branchSet L ε (w 0) c := fun i =>
        (hf i).elim (fun hy => ⟨true, hy⟩) fun hn => ⟨false, hn⟩
      choose b hb using hex
      exact ⟨b, (chainHistory_iff hL0 hL hε0 hε n s f b h).2 hb⟩
  rw [hset, volume_pi_pi, Finset.prod_const, Finset.card_univ, Fintype.card_fin,
    volume_branchSet_union (by linarith) hε0 he0 he1]

end Chain

/-! ### The system with two registers -/

section ThreeQubit

variable {p L ε : ℝ}

/-- ★★★ **The joint law of `n` runs** from `(√(1−p)|0⟩ + √p|1⟩) ⊗ |1⟩ ⊗ |0⟩`, one new pointer
per run: the lists of pointers that realise the outcomes `b` have volume the product over the
runs of `(L p − ε) / 32` for a `Yes` and `(L (1 − p) − ε) / 32` for a `No`. -/
theorem joint_law_n_runs (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (hL0 : 0 < L) (hL : L < 1 / 8)
    (hε0 : 0 < ε) (hε : ε < L) (he0 : ε ≤ L * p) (he1 : ε ≤ L * (1 - p)) (n : ℕ)
    (b : Fin n → Bool) :
    volume {f : Fin n → KTorus |
        chainHistory L ε n ((1 : Equiv.Perm (Fin 3)), regRay hp0 hp1) f b}
      = ∏ i, ENNReal.ofReal (cond (b i) ((L * p - ε) / 32) ((L * (1 - p) - ε) / 32)) :=
  volume_chainHistory (w := ![p, 1, 0]) hL0 hL hε0 hε n _ (chainCalibrated_regRay hp0 hp1)
    he0 he1 b

/-- ★★★ **The histories of `n` runs outside their corridors** from the same start have volume
`((L − 2ε) / 32)ⁿ`. -/
theorem volume_outside_n_runs (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (hL0 : 0 < L) (hL : L < 1 / 8)
    (hε0 : 0 < ε) (hε : ε < L) (he0 : ε ≤ L * p) (he1 : ε ≤ L * (1 - p)) (n : ℕ) :
    volume {f : Fin n → KTorus |
        ∃ b, chainHistory L ε n ((1 : Equiv.Perm (Fin 3)), regRay hp0 hp1) f b}
      = ENNReal.ofReal ((L - 2 * ε) / 32) ^ n :=
  volume_chainOutReady (w := ![p, 1, 0]) hL0 hL hε0 hε n _ (chainCalibrated_regRay hp0 hp1)
    he0 he1

end ThreeQubit

end CSD.RecordLayer

end
