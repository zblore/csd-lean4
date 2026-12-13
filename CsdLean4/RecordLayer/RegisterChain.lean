/-
Copyright (c) 2026 Zayn Blore. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zayn Blore
-/
module

public import CsdLean4.RecordLayer.RegisterFromRecord

/-!
# RecordLayer/RegisterChain: the chain of measurements as one statement

**TERM-SCOPE(Hamiltonian)** — this module uses the *restricted* sense of "Hamiltonian";
`specs/TERMS.md` records what is backed and what is not.

**Category:** 7-SigmaLayer (dynamical measurement). The author's programme of 2026-12-13
("Physical origin of quantum measurement"), Task 5, the chain. BACKLOG #445.

`RegisterFromRecord.lean` proves that the first run leaves the carrier calibrated for a second
run. This module proves the same for every later run, as one statement.

Index `ℂ⁸` by `4s + 2y + n`. The three factors are numbered `0` (`s`), `1` (`y`), `2` (`n`). A
*role assignment* is a permutation `r` of the three numbers: the factor `r 0` is measured, the
factor `r 1` is the register of `1` and the factor `r 2` is the register of `0`. The carrier
*holds the weights* for `r` when the three factors have expectations `p`, `1` and `0` in that
order.

One run takes a state (role assignment and carrier) and a pointer fibre. It applies the protocol
with the roles `r`, and it updates the roles from the pointer: after `Yes` the measured factor
and the register of `1` change places, otherwise the measured factor and the register of `0`
change places.

## Main results

* `HoldsWeights`, `holdsWeights_repeatProtocol_yes`, `holdsWeights_repeatProtocol_no` — the
  step on any carrier `ℂℙᴺ`, for diagonal projectors and index exchanges.
* `factorYes`, `factorSwap` — the three factors of `ℂ⁸` and their exchanges.
* `chainStep`, `registerChain`, `chainOutside` — one run, a list of runs, and the condition that
  each run's first pointer is outside its corridor.
* ★★ `chainCalibrated_registerChain` — if the carrier holds the weights at the start and every run
  is outside its corridor, the carrier holds the weights at the end.
* ★★★ `measurement_chain` — from the starting carrier of `RepeatableBinaryInstance.lean`, after
  any list of runs outside their corridors, the three factors hold `p`, `1` and `0`, the next
  measurement has first `Yes` fraction `p`, and its repeat fails on a set of volume at most
  `2ε / 32`.

## Exact scope

* **Each run uses a new pointer fibre.** The list of fibres is an input. No pointer is reset, so
  a chain of `n` runs consumes `n` ready pointer pairs. No register on the carrier is consumed.
* **The roles are updated by the record, outside the dynamics.** `chainStep` reads the first
  pointer and chooses which factor the next run measures. The chain is a composition of one flow
  per run, chosen by the previous record. It is not one flow.
* The condition `chainOutside` is a hypothesis on the whole list. Nothing is claimed for a list
  with a run in its corridor, and the volume of the lists that satisfy it is not computed here.
* `measurement_chain` gives the `Yes` fraction of the next run over a new fibre, for each fixed
  history. It does not give the joint law of the outcomes of several runs.
* The first run still starts from registers prepared by hand (`regRay`).
* The statements are expectations of diagonal projectors. They do not identify the final vector.
* The detector's calibration (UA-24) is assumed throughout. The weight is not derived.

## References

`RecordLayer/RegisterFromRecord.lean` (`expectation_bitProj_repeatProtocol_yes`,
`expectation_bitProj_repeatProtocol_no`); `RecordLayer/RepeatableBinaryInstance.lean`
(`regRay`, `bitProj`); `RecordLayer/BinaryMeasurementTradeoff.lean` (`volume_repeatFailure_le`);
`RecordLayer/BinaryPreparationGap.lean` (`binaryYesSet`);
`specs/unified-record-spacetime-plan.md` (UA-24); `specs/BACKLOG.md` #445; `specs/future-work.md`.
-/

@[expose] public section

noncomputable section

open Projectivization MeasureTheory Set Filter CSD.LF4
open scoped Manifold ContDiff LinearAlgebra.Projectivization Matrix.Norms.L2Operator Topology
open scoped Matrix

namespace CSD.RecordLayer

/-! ### The step on any carrier -/

section General

variable {N : ℕ} {σ : Equiv.Perm (Fin (N + 1))} {p : ℝ} {A B C : Finset (Fin (N + 1))}

/-- The carrier holds the weight `p` on `A`, the value `1` on `B` and the value `0` on `C`. -/
def HoldsWeights (p : ℝ) (A B C : Finset (Fin (N + 1))) (x : CPN (N + 1)) : Prop :=
  expectation (bitProj A) x = p ∧ expectation (bitProj B) x = 1
    ∧ expectation (bitProj C) x = 0

/-- After `Yes`, the measured factor and the register of `1` have changed places. -/
theorem holdsWeights_repeatProtocol_yes (hσ : ∀ i, σ (σ i) = i)
    (hAB : ∀ i, σ i ∈ A ↔ i ∈ B) (hC : ∀ i, σ i ∈ C ↔ i ∈ C)
    {Sn : Matrix (Fin (N + 1)) (Fin (N + 1)) ℂ} (hSn : Sn.IsHermitian) {L ε : ℝ}
    (hL : L < 1 / 8) (hε0 : 0 < ε) (hε : ε < L) (x : CPN (N + 1)) (q : KTorus)
    (hq : rep (binaryFlow (bitProj A) rampF_periodic contDiff_rampF L (x, q)).2.1
      ∈ Ioc (3 * L + ε) (4 * L)) (h : HoldsWeights p A B C x) :
    HoldsWeights p B A C (repeatProtocol (bitProj A) (σ.permMatrix ℂ) Sn L ε (x, q)).1 := by
  have hBA : ∀ i, σ i ∈ B ↔ i ∈ A := fun i => by rw [← hAB (σ i), hσ]
  refine ⟨?_, ?_, ?_⟩
  · rw [expectation_bitProj_repeatProtocol_yes hσ A hBA hSn hL hε0 hε x q hq]
    exact h.1
  · rw [expectation_bitProj_repeatProtocol_yes hσ A hAB hSn hL hε0 hε x q hq]
    exact h.2.1
  · rw [expectation_bitProj_repeatProtocol_yes hσ A hC hSn hL hε0 hε x q hq]
    exact h.2.2

/-- After `No`, the measured factor and the register of `0` have changed places. -/
theorem holdsWeights_repeatProtocol_no (hσ : ∀ i, σ (σ i) = i)
    (hAC : ∀ i, σ i ∈ A ↔ i ∈ C) (hB : ∀ i, σ i ∈ B ↔ i ∈ B)
    {Sy : Matrix (Fin (N + 1)) (Fin (N + 1)) ℂ} (hSy : Sy.IsHermitian) {L ε : ℝ}
    (hL : L < 1 / 8) (hε0 : 0 < ε) (hε : ε < L) (x : CPN (N + 1)) (q : KTorus)
    (hq : rep (binaryFlow (bitProj A) rampF_periodic contDiff_rampF L (x, q)).2.1
      ∈ Ioc (2 * L) (3 * L - ε)) (h : HoldsWeights p A B C x) :
    HoldsWeights p C B A (repeatProtocol (bitProj A) Sy (σ.permMatrix ℂ) L ε (x, q)).1 := by
  have hCA : ∀ i, σ i ∈ C ↔ i ∈ A := fun i => by rw [← hAC (σ i), hσ]
  refine ⟨?_, ?_, ?_⟩
  · rw [expectation_bitProj_repeatProtocol_no hσ A hCA hSy hL hε0 hε x q hq]
    exact h.1
  · rw [expectation_bitProj_repeatProtocol_no hσ A hB hSy hL hε0 hε x q hq]
    exact h.2.1
  · rw [expectation_bitProj_repeatProtocol_no hσ A hAC hSy hL hε0 hε x q hq]
    exact h.2.2

end General

/-! ### The three factors of `ℂ⁸` -/

/-- The indices on which the factor `a` holds `1`: `0` is `s`, `1` is `y`, `2` is `n`. -/
def factorYes : Fin 3 → Finset (Fin (7 + 1)) := ![sysYes, regYYes, regNYes]

/-- The exchange of the factors `a` and `b`, on the indices. -/
def factorSwap (a b : Fin 3) : Equiv.Perm (Fin (7 + 1)) :=
  ![![1, swapSY, swapSN], ![swapSY, 1, swapYN], ![swapSN, swapYN, 1]] a b

theorem factorSwap_factorSwap :
    ∀ (a b : Fin 3) (i : Fin (7 + 1)), factorSwap a b (factorSwap a b i) = i := by decide

theorem factorSwap_mem_factorYes :
    ∀ (a b : Fin 3) (i : Fin (7 + 1)), factorSwap a b i ∈ factorYes a ↔ i ∈ factorYes b := by
  decide

theorem factorSwap_mem_factorYes_of_ne : ∀ (a b c : Fin 3), c ≠ a → c ≠ b →
    ∀ i : Fin (7 + 1), factorSwap a b i ∈ factorYes c ↔ i ∈ factorYes c := by decide

/-! ### The chain -/

/-- A state of the chain: the role assignment and the carrier. The factor `r 0` is measured,
`r 1` is the register of `1`, `r 2` is the register of `0`. -/
abbrev ChainState : Type := Equiv.Perm (Fin 3) × CPN (7 + 1)

/-- The carrier of the state holds the weights `p`, `1`, `0` on the factors that its roles
name. -/
def ChainCalibrated (p : ℝ) (s : ChainState) : Prop :=
  HoldsWeights p (factorYes (s.1 0)) (factorYes (s.1 1)) (factorYes (s.1 2)) s.2

/-- The first pointer of the run from the state `s` with the pointer fibre `q`. -/
def chainPointer (L : ℝ) (s : ChainState) (q : KTorus) : ℝ :=
  rep (binaryFlow (bitProj (factorYes (s.1 0))) rampF_periodic contDiff_rampF L (s.2, q)).2.1

open Classical in
/-- One run: the protocol with the roles of `s`, and the roles updated from the first pointer.
After `Yes` the measured factor and the register of `1` change places. Otherwise the measured
factor and the register of `0` change places. -/
def chainStep (L ε : ℝ) (s : ChainState) (q : KTorus) : ChainState :=
  (if chainPointer L s q ∈ Ioc (3 * L + ε) (4 * L) then s.1 * Equiv.swap 0 1
    else s.1 * Equiv.swap 0 2,
   (repeatProtocol (bitProj (factorYes (s.1 0))) ((factorSwap (s.1 0) (s.1 1)).permMatrix ℂ)
      ((factorSwap (s.1 0) (s.1 2)).permMatrix ℂ) L ε (s.2, q)).1)

/-- The state after a list of runs, one pointer fibre per run. -/
def registerChain (L ε : ℝ) (s : ChainState) (qs : List KTorus) : ChainState :=
  qs.foldl (chainStep L ε) s

/-- Every run of the list has its first pointer outside the corridor. -/
def chainOutside (L ε : ℝ) : ChainState → List KTorus → Prop
  | _, [] => True
  | s, q :: qs =>
    (chainPointer L s q ∈ Ioc (3 * L + ε) (4 * L) ∨ chainPointer L s q ∈ Ioc (2 * L) (3 * L - ε))
      ∧ chainOutside L ε (chainStep L ε s q) qs

section Chain

variable {p L ε : ℝ}

/-- One run outside its corridor keeps the carrier calibrated, for the updated roles. -/
theorem chainCalibrated_chainStep (hL : L < 1 / 8) (hε0 : 0 < ε) (hε : ε < L) (s : ChainState)
    (q : KTorus) (h : ChainCalibrated p s)
    (hq : chainPointer L s q ∈ Ioc (3 * L + ε) (4 * L)
      ∨ chainPointer L s q ∈ Ioc (2 * L) (3 * L - ε)) :
    ChainCalibrated p (chainStep L ε s q) := by
  have h01 : s.1 1 ≠ s.1 0 := s.1.injective.ne (by decide)
  have h02 : s.1 2 ≠ s.1 0 := s.1.injective.ne (by decide)
  have h12 : s.1 1 ≠ s.1 2 := s.1.injective.ne (by decide)
  rcases hq with hy | hn
  · have hr0 : (s.1 * Equiv.swap 0 1 : Equiv.Perm (Fin 3)) 0 = s.1 1 := by simp
    have hr1 : (s.1 * Equiv.swap 0 1 : Equiv.Perm (Fin 3)) 1 = s.1 0 := by simp
    have hr2 : (s.1 * Equiv.swap 0 1 : Equiv.Perm (Fin 3)) 2 = s.1 2 := by
      rw [Equiv.Perm.mul_apply, Equiv.swap_apply_of_ne_of_ne (by decide) (by decide)]
    unfold ChainCalibrated chainStep
    simp only [hy, ↓reduceIte, hr0, hr1, hr2]
    exact holdsWeights_repeatProtocol_yes (factorSwap_factorSwap _ _)
      (factorSwap_mem_factorYes _ _) (factorSwap_mem_factorYes_of_ne _ _ _ h02 h12.symm)
      (permMatrix_isHermitian (factorSwap_factorSwap _ _)) hL hε0 hε s.2 q hy h
  · have hny : chainPointer L s q ∉ Ioc (3 * L + ε) (4 * L) := fun hy => by
      have := hy.1
      have := hn.2
      linarith
    have hr0 : (s.1 * Equiv.swap 0 2 : Equiv.Perm (Fin 3)) 0 = s.1 2 := by simp
    have hr2 : (s.1 * Equiv.swap 0 2 : Equiv.Perm (Fin 3)) 2 = s.1 0 := by simp
    have hr1 : (s.1 * Equiv.swap 0 2 : Equiv.Perm (Fin 3)) 1 = s.1 1 := by
      rw [Equiv.Perm.mul_apply, Equiv.swap_apply_of_ne_of_ne (by decide) (by decide)]
    unfold ChainCalibrated chainStep
    simp only [hny, ↓reduceIte, hr0, hr1, hr2]
    exact holdsWeights_repeatProtocol_no (factorSwap_factorSwap _ _)
      (factorSwap_mem_factorYes _ _) (factorSwap_mem_factorYes_of_ne _ _ _ h01 h12)
      (permMatrix_isHermitian (factorSwap_factorSwap _ _)) hL hε0 hε s.2 q hn h

/-- ★★ **The chain keeps the carrier calibrated.** If the carrier holds the weights at the start
and every run of the list is outside its corridor, the carrier holds the weights at the end, for
the roles that the records give. -/
theorem chainCalibrated_registerChain (hL : L < 1 / 8) (hε0 : 0 < ε) (hε : ε < L)
    (qs : List KTorus) (s : ChainState) (h : ChainCalibrated p s)
    (hout : chainOutside L ε s qs) : ChainCalibrated p (registerChain L ε s qs) := by
  induction qs generalizing s with
  | nil => exact h
  | cons q qs ih =>
    exact ih (chainStep L ε s q) (chainCalibrated_chainStep hL hε0 hε s q h hout.1) hout.2

/-- On a calibrated state the next measurement has first `Yes` fraction `p`, and its repeat
fails on a set of volume at most `2ε / 32`. -/
theorem chainCalibrated_next (hL0 : 0 < L) (hL : L < 1 / 8) (hε0 : 0 < ε) (hε : ε < L)
    (s : ChainState) (h : ChainCalibrated p s) :
    volume (binaryYesSet (bitProj (factorYes (s.1 0))) L s.2)
      = ENNReal.ofReal p * volume (binaryReady L)
    ∧ volume (repeatFailure (bitProj (factorYes (s.1 0)))
        ((factorSwap (s.1 0) (s.1 1)).permMatrix ℂ) ((factorSwap (s.1 0) (s.1 2)).permMatrix ℂ)
        L ε s.2) ≤ ENNReal.ofReal (2 * ε) * ENNReal.ofReal (1 / 32) := by
  have h01 : s.1 1 ≠ s.1 0 := s.1.injective.ne (by decide)
  have h02 : s.1 2 ≠ s.1 0 := s.1.injective.ne (by decide)
  have h12 : s.1 1 ≠ s.1 2 := s.1.injective.ne (by decide)
  have hP := bitProj_isHermitian (factorYes (s.1 0))
  have hPP := bitProj_mul_self (factorYes (s.1 0))
  obtain ⟨h1, h2, h3⟩ := h
  refine ⟨?_, ?_⟩
  · have hv := volume_binaryYes hP hPP rampF_periodic contDiff_rampF rampF_hramp hL0
      (by linarith : L < 1 / 4) s.2
    rw [h1] at hv
    exact hv
  · have hy := permMatrix_mul_bitProj_mul (factorSwap_factorSwap (s.1 0) (s.1 1))
      (factorSwap_mem_factorYes (s.1 0) (s.1 1))
    have hn := permMatrix_mul_bitProj_mul (factorSwap_factorSwap (s.1 0) (s.1 2))
      (factorSwap_mem_factorYes (s.1 0) (s.1 2))
    exact volume_repeatFailure_le hP hPP (permMatrix_isHermitian (factorSwap_factorSwap _ _))
      (permMatrix_mul_self (factorSwap_factorSwap _ _))
      (permMatrix_isHermitian (factorSwap_factorSwap _ _))
      (permMatrix_mul_self (factorSwap_factorSwap _ _))
      (by rw [hy]; exact bitProj_mul_comm _ _) (by rw [hn]; exact bitProj_mul_comm _ _)
      hL0 hL hε0 hε _ (by rw [hy]; exact h2) (by rw [hn]; exact h3)

/-- The starting carrier of `RepeatableBinaryInstance.lean` is calibrated for the roles
`s`, `y`, `n`. -/
theorem chainCalibrated_regRay (hp0 : 0 ≤ p) (hp1 : p ≤ 1) :
    ChainCalibrated p ((1 : Equiv.Perm (Fin 3)), regRay hp0 hp1) :=
  ⟨expectation_sysYes_regRay hp0 hp1, expectation_regYYes_regRay hp0 hp1,
    expectation_regNYes_regRay hp0 hp1⟩

/-- ★★★ **The chain of measurements.** Start at `(√(1−p)|0⟩ + √p|1⟩) ⊗ |1⟩ ⊗ |0⟩` with the roles
`s`, `y`, `n`. After any list of runs, each outside its corridor, the three factors hold `p`, `1`
and `0` for the roles that the records give, the next measurement has first `Yes` fraction `p`,
and its repeat fails on a set of volume at most `2ε / 32`. No register is prepared after the
start. Each run uses a new pointer fibre. -/
theorem measurement_chain (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (hL0 : 0 < L) (hL : L < 1 / 8)
    (hε0 : 0 < ε) (hε : ε < L) (qs : List KTorus)
    (hout : chainOutside L ε ((1 : Equiv.Perm (Fin 3)), regRay hp0 hp1) qs) :
    ChainCalibrated p (registerChain L ε ((1 : Equiv.Perm (Fin 3)), regRay hp0 hp1) qs)
    ∧ volume (binaryYesSet
        (bitProj (factorYes ((registerChain L ε (1, regRay hp0 hp1) qs).1 0))) L
        (registerChain L ε (1, regRay hp0 hp1) qs).2)
      = ENNReal.ofReal p * volume (binaryReady L)
    ∧ volume (repeatFailure
        (bitProj (factorYes ((registerChain L ε (1, regRay hp0 hp1) qs).1 0)))
        ((factorSwap ((registerChain L ε (1, regRay hp0 hp1) qs).1 0)
          ((registerChain L ε (1, regRay hp0 hp1) qs).1 1)).permMatrix ℂ)
        ((factorSwap ((registerChain L ε (1, regRay hp0 hp1) qs).1 0)
          ((registerChain L ε (1, regRay hp0 hp1) qs).1 2)).permMatrix ℂ)
        L ε (registerChain L ε (1, regRay hp0 hp1) qs).2)
      ≤ ENNReal.ofReal (2 * ε) * ENNReal.ofReal (1 / 32) := by
  have hc := chainCalibrated_registerChain hL hε0 hε qs _ (chainCalibrated_regRay hp0 hp1) hout
  exact ⟨hc, chainCalibrated_next hL0 hL hε0 hε _ hc⟩

end Chain

end CSD.RecordLayer

end
