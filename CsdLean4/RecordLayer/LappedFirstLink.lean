/-
Copyright (c) 2026 Zayn Blore. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zayn Blore
-/
module

public import CsdLean4.RecordLayer.ClockedFirstLink

/-!
# RecordLayer/LappedFirstLink: the first link as one energy, the detector's duration free

**TERM-SCOPE(Hamiltonian)** — this module uses the *restricted* sense of "Hamiltonian";
`specs/TERMS.md` records what is backed and what is not.

**Category:** 7-SigmaLayer (dynamical measurement). The author's programme of 2026-12-13
("Physical origin of quantum measurement"), Task 5, the first link joined to the chain.
BACKLOG #445.

In `ClockedFirstLink.lean` the `n + 1` selecting runs followed by `m` chain runs are the
time-`1` map of one energy, with the exchanges lapped on the inner clock and the detectors
placed directly on the outer clock. A detector placed directly needs
`|β₀| + 6 K L (3/32) < 1/16` with `K = n + 1 + 3m`, so its duration `L` had to be below
`1 / (9 K)`.

Here the detectors are lapped on the inner clock too (`lappedStfFlow`). The budget of the outer
clock then no longer contains `L`: a detector needs only `|b₀| + (3/2) L / l < 1/16` on the
inner clock. So the duration of the detector is free of the number of runs. What depends on the
number of runs is the start of the inner clock: `|β₀| + 6 K l |b₀| < 1/16`.

## Main results

* `lappedStfFlow` — the selection and the chain on two clocks, every stage lapped.
* ★★★ `lappedStfFlow_one` — the time-`1` map of the one energy is the selection followed by
  the chain with fixed energies, under `|b₀| + 32 π / l < 1/16`,
  `|b₀| + 16 (L / l) (3/32) < 1/16` and `|β₀| + 6 K l |b₀| < 1/16`.
* ★★★ `lappedStfFlow_one_zero` — with both clocks' second angles at `0` and `l = 1700` laps:
  for every `n`, every `m` and every duration `0 ≤ L ≤ 1`.
* `lappedFirstLinkFlow`, ★★★ `lappedFirstLinkFlow_one`, ★★★ `lappedFirstLinkFlow_one_zero`
  — the three-qubit first link.
* ★★★ `lappedFirstLinkFlow_one_repeat`, ★★★ `lappedFirstLinkFlow_one_repeat_zero` — with
  the repeat bound `δ` at the next link.

## Exact scope

* **Proved.** One number of laps, `1700`, serves every `n`, every `m` and every `L ∈ [0, 1]`
  when the clocks' second angles start at `0`. For other starts the budgets above are
  sufficient.
* **What shrinks instead.** The starts of the inner clock that meet the budget have
  `|b₀| < 1 / (96 K l)`: the width falls as `1 / K`. Whether that is necessary is not proved.
  The start `b₀ = 0` alone is a set of volume `0`.
* **The energy is not the one of `ClockedFirstLink.lean`**: the detector stages are lap
  machines here. The energy still depends on `n` and `m`, through the `n + 1 + 3m` windows of
  the outer clock.
* **The time-`1` map.** In the next lap of the outer clock everything runs again.
* **Every pointer's second angle is ready**, `θ₂ ∈ (0, 1/32]`.
* **The repeat bound is for selected starts whose chain runs are all outside their
  corridors**, and it needs `L < 1/8` (from `selectedOutside_fixed_repeat`), not from a clock.
* The detector's calibration (UA-24) is assumed in the repeat bound. The weight is not derived.
* Diagonal projectors, the system with two registers on `ℂ⁸`, in the three-qubit theorems.

## References

`RecordLayer/ClockedFirstLink.lean` (`stfStage`, `stfDur`, `stfLapped`, `seqStateK_stfStage`,
`abs_stfStage_ex_le`, `abs_stfStage_det_le`, `ready2_towerAppend`, `firstLinkFlow_one`);
`RecordLayer/LappedChain.lean` (the model `lappedChainFlow_one`);
`RecordLayer/ClockedSequence.lean` (`machineFlow`, `machineFlow_one`);
`RecordLayer/SelectThenFixedChain.lean` (`fixedAfter`, `selectThenFixedChain`,
`selectedOutside_fixed_repeat`); `RecordLayer/SelectThenChainOutside.lean`
(`selectedOutside`); `specs/unified-record-spacetime-plan.md` (UA-24);
`specs/BACKLOG.md` #445; `specs/future-work.md`.
-/

@[expose] public section

noncomputable section

open Projectivization MeasureTheory Set Filter CSD.LF4 DifferentialForm
open scoped Manifold ContDiff LinearAlgebra.Projectivization Matrix.Norms.L2Operator Topology
open scoped Matrix ENNReal

namespace CSD.RecordLayer

section Stages

variable {N : ℕ} (n : ℕ) (Q : Matrix (Fin (N + 1)) (Fin (N + 1)) ℂ) (r₀ : Equiv.Perm (Fin 3))
  (FP FSy FSn : Equiv.Perm (Fin 3) → Matrix (Fin (N + 1)) (Fin (N + 1)) ℂ) (L ε : ℝ)

/-- **The selection and the chain on two clocks, every stage lapped**: the flow, on the arena
`Tower N (n + m)` with an inner clock and an outer clock, of the one energy that puts the
`n + 1 + 3m` stages on the outer clock, each of them lapped `l` times on the inner clock. -/
def lappedStfFlow (m l : ℕ) (t : ℝ) :
    (Tower N (n + m) × KTorus) × KTorus → (Tower N (n + m) × KTorus) × KTorus :=
  machineFlow (towerForm_isSymplectic N (n + m)) (n + 1 + 3 * m)
    (contMDiff_stfStage n Q r₀ FP FSy FSn L ε m) (stfDur n L) (fun _ => true) l t

variable {n Q r₀ FP FSy FSn L ε}

/-- ★★★ **The selection and the chain as one energy, with the detector's duration free.**
From a start whose pointers all have their second angle ready, an inner clock at `τ₁ = 1/4` and
an outer clock at `σ₁ = 0`, with `K = n + 1 + 3m` and the budgets `|b₀| + 32 π / l < 1/16`,
`|b₀| + 16 (L / l) (3/32) < 1/16` and `|β₀| + 6 K l |b₀| < 1/16`: after the time `1` the arena
is where the selecting runs and then the `m` chain runs take it, and both clocks are exactly
where they started. No budget ties `L` to `n` or `m`. -/
theorem lappedStfFlow_one (hQ : Q.IsHermitian) (hQQ : Q * Q = Q)
    (hP : ∀ r, (FP r).IsHermitian) (hPP : ∀ r, FP r * FP r = FP r)
    (hSy : ∀ r, (FSy r).IsHermitian) (hSyy : ∀ r, FSy r * FSy r = 1)
    (hSn : ∀ r, (FSn r).IsHermitian) (hSnn : ∀ r, FSn r * FSn r = 1) (m : ℕ)
    (z : Tower N (n + m)) (hz : Ready2 (n + m) z) (hL : 0 ≤ L) {l : ℕ} (hl : l ≠ 0)
    {b₀ β₀ : ℝ} (hb : |b₀| + 32 * (Real.pi / l) < 1 / 16)
    (hdet : |b₀| + 16 * (L / l) * (3 / 32) < 1 / 16)
    (hβ : |β₀| + 6 * ((n + 1 + 3 * m : ℕ) : ℝ) * l * |b₀| < 1 / 16) :
    lappedStfFlow n Q r₀ FP FSy FSn L ε m l 1
        ((z, (((1 / 4 : ℝ) : AddCircle (1 : ℝ)), (b₀ : AddCircle (1 : ℝ)))),
          (((0 : ℝ) : AddCircle (1 : ℝ)), (β₀ : AddCircle (1 : ℝ))))
      = ((fixedAfter n r₀ FP FSy FSn L ε (selectTower Q L n) m z,
          (((1 / 4 : ℝ) : AddCircle (1 : ℝ)), (b₀ : AddCircle (1 : ℝ)))),
          (((0 : ℝ) : AddCircle (1 : ℝ)), (β₀ : AddCircle (1 : ℝ)))) := by
  have hπl : 0 ≤ Real.pi / l := div_nonneg Real.pi_pos.le (Nat.cast_nonneg l)
  have h := machineFlow_one (towerForm_isSymplectic N (n + m)) (K := n + 1 + 3 * m) (by omega)
    (contMDiff_stfStage n Q r₀ FP FSy FSn L ε m) (d := stfDur n L)
    (lapped := fun _ => true) hl (M := fun _ => 0)
    (B := fun i => if stfLapped n i then 2 else 3 / 32) z
    (b₀ := b₀) (β₀ := β₀) (by linarith [abs_nonneg b₀])
    (fun i _ hlp => by simp at hlp)
    (fun i hi _ => by
      cases hlp : stfLapped n i
      · rw [stfDur_of_not_lapped n L hlp]
        simp only [Bool.false_eq_true, ↓reduceIte]
        exact ⟨abs_stfStage_det_le hQ hQQ hP hPP m z hz i hi hlp, hdet, hL⟩
      · rw [stfDur_of_lapped n L hlp]
        simp only [↓reduceIte]
        exact ⟨abs_stfStage_ex_le hSy hSyy hSn hSnn m i hi hlp _, by linarith,
          Real.pi_pos.le⟩)
    hβ
  rw [seqStateK_stfStage] at h
  exact h

/-- ★★★ **One number of laps for every number of runs and every duration.** With both clocks'
second angles at `0` and `1700` laps of the inner clock per stage: for every `n`, every `m` and
every `0 ≤ L ≤ 1`, the time-`1` map of the one energy is the selection followed by the chain. -/
theorem lappedStfFlow_one_zero (hQ : Q.IsHermitian) (hQQ : Q * Q = Q)
    (hP : ∀ r, (FP r).IsHermitian) (hPP : ∀ r, FP r * FP r = FP r)
    (hSy : ∀ r, (FSy r).IsHermitian) (hSyy : ∀ r, FSy r * FSy r = 1)
    (hSn : ∀ r, (FSn r).IsHermitian) (hSnn : ∀ r, FSn r * FSn r = 1) (m : ℕ)
    (z : Tower N (n + m)) (hz : Ready2 (n + m) z) (hL : 0 ≤ L) (hL1 : L ≤ 1) :
    lappedStfFlow n Q r₀ FP FSy FSn L ε m 1700 1
        ((z, (((1 / 4 : ℝ) : AddCircle (1 : ℝ)), ((0 : ℝ) : AddCircle (1 : ℝ)))),
          (((0 : ℝ) : AddCircle (1 : ℝ)), ((0 : ℝ) : AddCircle (1 : ℝ))))
      = ((fixedAfter n r₀ FP FSy FSn L ε (selectTower Q L n) m z,
          (((1 / 4 : ℝ) : AddCircle (1 : ℝ)), ((0 : ℝ) : AddCircle (1 : ℝ)))),
          (((0 : ℝ) : AddCircle (1 : ℝ)), ((0 : ℝ) : AddCircle (1 : ℝ)))) := by
  have hπ := Real.pi_lt_d2
  refine lappedStfFlow_one hQ hQQ hP hPP hSy hSyy hSn hSnn m z hz hL (by norm_num) ?_ ?_ ?_
  · rw [abs_zero, zero_add]
    norm_num
    linarith
  · rw [abs_zero, zero_add]
    norm_num
    linarith
  · rw [abs_zero, mul_zero, zero_add]
    norm_num

end Stages

/-! ### The three-qubit first link -/

section FirstLink

variable {L ε δ : ℝ}

/-- **The first link on two clocks, every stage lapped**: the one energy for the selecting runs
of "the register `y` holds `1` and the register `n` holds `0`" followed by `m` chain runs with
fixed energies. -/
def lappedFirstLinkFlow (L ε : ℝ) (n m l : ℕ) (t : ℝ) :
    (Tower 7 (n + m) × KTorus) × KTorus → (Tower 7 (n + m) × KTorus) × KTorus :=
  lappedStfFlow n (bitProj (regYYes \ regNYes)) (1 : Equiv.Perm (Fin 3)) chainFP chainFSy
    chainFSn L ε m l t

/-- ★★★ **The selection and the chain after it are the time-`1` map of one energy, with the
detector's duration free of the number of runs.** -/
theorem lappedFirstLinkFlow_one (ε : ℝ) (n m : ℕ) (z : Tower 7 (n + m))
    (hz : Ready2 (n + m) z) (hL : 0 ≤ L) {l : ℕ} (hl : l ≠ 0) {b₀ β₀ : ℝ}
    (hb : |b₀| + 32 * (Real.pi / l) < 1 / 16)
    (hdet : |b₀| + 16 * (L / l) * (3 / 32) < 1 / 16)
    (hβ : |β₀| + 6 * ((n + 1 + 3 * m : ℕ) : ℝ) * l * |b₀| < 1 / 16) :
    lappedFirstLinkFlow L ε n m l 1
        ((z, (((1 / 4 : ℝ) : AddCircle (1 : ℝ)), (b₀ : AddCircle (1 : ℝ)))),
          (((0 : ℝ) : AddCircle (1 : ℝ)), (β₀ : AddCircle (1 : ℝ))))
      = ((selectThenFixedChain L ε n m z,
          (((1 / 4 : ℝ) : AddCircle (1 : ℝ)), (b₀ : AddCircle (1 : ℝ)))),
          (((0 : ℝ) : AddCircle (1 : ℝ)), (β₀ : AddCircle (1 : ℝ)))) :=
  lappedStfFlow_one (bitProj_isHermitian _) (bitProj_mul_self _) chainFP_isHermitian
    (fun _ => bitProj_mul_self _) chainFSy_isHermitian
    (fun _ => permMatrix_mul_self (factorSwap_factorSwap _ _)) chainFSn_isHermitian
    (fun _ => permMatrix_mul_self (factorSwap_factorSwap _ _)) m z hz hL hl hb hdet hβ

/-- ★★★ **The three-qubit first link of any length, with a detector of any duration up to
`1`**: with both clocks' second angles at `0` and `1700` laps per stage, the time-`1` map of
the one energy is the selection followed by the chain. -/
theorem lappedFirstLinkFlow_one_zero (ε : ℝ) (n m : ℕ) (z : Tower 7 (n + m))
    (hz : Ready2 (n + m) z) (hL : 0 ≤ L) (hL1 : L ≤ 1) :
    lappedFirstLinkFlow L ε n m 1700 1
        ((z, (((1 / 4 : ℝ) : AddCircle (1 : ℝ)), ((0 : ℝ) : AddCircle (1 : ℝ)))),
          (((0 : ℝ) : AddCircle (1 : ℝ)), ((0 : ℝ) : AddCircle (1 : ℝ))))
      = ((selectThenFixedChain L ε n m z,
          (((1 / 4 : ℝ) : AddCircle (1 : ℝ)), ((0 : ℝ) : AddCircle (1 : ℝ)))),
          (((0 : ℝ) : AddCircle (1 : ℝ)), ((0 : ℝ) : AddCircle (1 : ℝ)))) :=
  lappedStfFlow_one_zero (bitProj_isHermitian _) (bitProj_mul_self _) chainFP_isHermitian
    (fun _ => bitProj_mul_self _) chainFSy_isHermitian
    (fun _ => permMatrix_mul_self (factorSwap_factorSwap _ _)) chainFSn_isHermitian
    (fun _ => permMatrix_mul_self (factorSwap_factorSwap _ _)) m z hz hL hL1

/-- A selected start whose chain runs are outside their corridors has every pointer's second
angle ready. -/
theorem ready2_of_mem_selectedOutside {s : Set (CPN (7 + 1))} (n m : ℕ) (z : Tower 7 n)
    (qs : ℕ → KTorus) (hw : towerAppend z qs m ∈ selectedOutside L ε n m s) :
    Ready2 (n + m) (towerAppend z qs m) := by
  obtain ⟨hsel, b, hb'⟩ := hw
  rw [towerRestrict_towerAppend] at hsel hb'
  have hf : (fun j : Fin m => towerPointers 7 (n + m) (towerAppend z qs m)
      ⟨n + 1 + j, by omega⟩) = fun j : Fin m => qs j :=
    funext fun j => towerPointers_towerAppend z qs m j j.2
  rw [hf] at hb'
  have hst := chainHistory_states m _ qs b hb'
  have hz : Ready2 n z := ready2_of_pointers n z fun i => (hsel.2 i).1.2
  exact ready2_towerAppend hz qs m fun k hk =>
    ((mem_chainBranch_iff _ _ _).1 (hst ⟨k, hk⟩)).1.2

/-- ★★★ **The first link as one energy with every stage lapped, with the repeat bound.** Take
a selected start whose carrier has weight at least `1 − δ` on "the register `y` holds `1` and
the register `n` holds `0`" and whose `m` chain runs are all outside their corridors, and
clocks within the budgets. Then the time-`1` map of the one energy takes the arena to a point
whose carrier is the chain's carrier, both clocks are exactly where they started, and the
repeat of the next measurement contradicts its first outcome on a fraction at most `δ` of the
ready pointers. No budget ties `L` to `n` or `m`. -/
theorem lappedFirstLinkFlow_one_repeat (hL0 : 0 < L) (hL : L < 1 / 8) (hε0 : 0 < ε)
    (hε : ε < L) (n m : ℕ) (z : Tower 7 n) (qs : ℕ → KTorus)
    (hw : towerAppend z qs m ∈ selectedOutside L ε n m
      {x | 1 - δ ≤ expectation (bitProj (regYYes \ regNYes)) x})
    {l : ℕ} (hl : l ≠ 0) {b₀ β₀ : ℝ} (hb : |b₀| + 32 * (Real.pi / l) < 1 / 16)
    (hdet : |b₀| + 16 * (L / l) * (3 / 32) < 1 / 16)
    (hβ : |β₀| + 6 * ((n + 1 + 3 * m : ℕ) : ℝ) * l * |b₀| < 1 / 16) :
    lappedFirstLinkFlow L ε n m l 1
        ((towerAppend z qs m, (((1 / 4 : ℝ) : AddCircle (1 : ℝ)), (b₀ : AddCircle (1 : ℝ)))),
          (((0 : ℝ) : AddCircle (1 : ℝ)), (β₀ : AddCircle (1 : ℝ))))
      = ((selectThenFixedChain L ε n m (towerAppend z qs m),
          (((1 / 4 : ℝ) : AddCircle (1 : ℝ)), (b₀ : AddCircle (1 : ℝ)))),
          (((0 : ℝ) : AddCircle (1 : ℝ)), (β₀ : AddCircle (1 : ℝ))))
    ∧ towerCarrier 7 (n + m) (selectThenFixedChain L ε n m (towerAppend z qs m))
      = (chainStates L ε ((1 : Equiv.Perm (Fin 3)),
          towerCarrier 7 n (selectTower (bitProj (regYYes \ regNYes)) L n z)) qs m).2
    ∧ ChainRepeatBound L ε δ (chainStates L ε ((1 : Equiv.Perm (Fin 3)),
        towerCarrier 7 n (selectTower (bitProj (regYYes \ regNYes)) L n z)) qs m) :=
  ⟨lappedFirstLinkFlow_one ε n m _ (ready2_of_mem_selectedOutside n m z qs hw) hL0.le hl hb
      hdet hβ,
    selectedOutside_fixed_repeat hL0 hL hε0 hε n m z qs hw⟩

/-- ★★★ **The repeat bound with one number of laps for every number of runs.** With both
clocks' second angles at `0` and `1700` laps per stage, for every `n`, every `m` and every
`0 < L < 1/8`. -/
theorem lappedFirstLinkFlow_one_repeat_zero (hL0 : 0 < L) (hL : L < 1 / 8) (hε0 : 0 < ε)
    (hε : ε < L) (n m : ℕ) (z : Tower 7 n) (qs : ℕ → KTorus)
    (hw : towerAppend z qs m ∈ selectedOutside L ε n m
      {x | 1 - δ ≤ expectation (bitProj (regYYes \ regNYes)) x}) :
    lappedFirstLinkFlow L ε n m 1700 1
        ((towerAppend z qs m,
            (((1 / 4 : ℝ) : AddCircle (1 : ℝ)), ((0 : ℝ) : AddCircle (1 : ℝ)))),
          (((0 : ℝ) : AddCircle (1 : ℝ)), ((0 : ℝ) : AddCircle (1 : ℝ))))
      = ((selectThenFixedChain L ε n m (towerAppend z qs m),
          (((1 / 4 : ℝ) : AddCircle (1 : ℝ)), ((0 : ℝ) : AddCircle (1 : ℝ)))),
          (((0 : ℝ) : AddCircle (1 : ℝ)), ((0 : ℝ) : AddCircle (1 : ℝ))))
    ∧ towerCarrier 7 (n + m) (selectThenFixedChain L ε n m (towerAppend z qs m))
      = (chainStates L ε ((1 : Equiv.Perm (Fin 3)),
          towerCarrier 7 n (selectTower (bitProj (regYYes \ regNYes)) L n z)) qs m).2
    ∧ ChainRepeatBound L ε δ (chainStates L ε ((1 : Equiv.Perm (Fin 3)),
        towerCarrier 7 n (selectTower (bitProj (regYYes \ regNYes)) L n z)) qs m) :=
  ⟨lappedFirstLinkFlow_one_zero ε n m _ (ready2_of_mem_selectedOutside n m z qs hw) hL0.le
      (by linarith),
    selectedOutside_fixed_repeat hL0 hL hε0 hε n m z qs hw⟩

end FirstLink

end CSD.RecordLayer

end
