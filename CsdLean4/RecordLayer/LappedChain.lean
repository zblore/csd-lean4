/-
Copyright (c) 2026 Zayn Blore. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zayn Blore
-/
module

public import CsdLean4.RecordLayer.ClockedChain

/-!
# RecordLayer/LappedChain: the detector's duration need not shrink with the number of runs

**TERM-SCOPE(Hamiltonian)** — this module uses the *restricted* sense of "Hamiltonian";
`specs/TERMS.md` records what is backed and what is not.

**Category:** 7-SigmaLayer (dynamical measurement). The author's programme of 2026-12-13
("Physical origin of quantum measurement"), Task 4, the protocol as one energy. BACKLOG #445.

In `ClockedChain.lean` the chain of `n + 1` runs is the time-`1` map of one energy, with the
exchanges lapped on the inner clock and the detectors placed directly on the outer clock. A
detector placed directly needs `|β₀| + 6 K L (3/32) < 1/16` with `K = 3 (n + 1)`, so its
duration `L` had to be below `1 / (27 (n + 1))`.

Here the detectors are lapped on the inner clock too (`lappedChainFlow`). The budget of the
outer clock then no longer contains `L`: the detector needs only
`|b₀| + (3/2) L / m < 1/16` on the inner clock. So the duration of the detector is free of the
number of runs. What depends on the number of runs is the start of the inner clock: its second
angle must satisfy `|β₀| + 18 (n + 1) m |b₀| < 1/16`.

## Main results

* `lappedChainFlow` — the chain on two clocks, every stage lapped on the inner clock.
* ★★★ `lappedChainFlow_one` — the time-`1` map of the one energy is the chain, under
  `|b₀| + 32 π / m < 1/16`, `|b₀| + 16 (L / m) (3/32) < 1/16` and
  `|β₀| + 6 K m |b₀| < 1/16`.
* ★★★ `lappedChainFlow_one_zero` — with both clocks' second angles at `0` and `m = 1700`
  laps: for every number of runs and every duration `0 ≤ L ≤ 1`, the time-`1` map is the chain.
* `fixedLappedChainFlow_one`, `fixedLappedChainFlow_one_zero` — the three-qubit chain.

## Exact scope

* **Proved.** One number of laps, `1700`, serves every `n` and every `L ∈ [0, 1]` when the
  clocks' second angles start at `0`. For other starts the budgets above are sufficient.
* **What shrinks instead.** The set of starts of the inner clock that meet the budget has
  `|b₀| < 1 / (288 (n + 1) m)`: its width falls as `1 / (n + 1)`. Whether that is necessary is
  not proved. The start `b₀ = 0` alone is a set of volume `0`.
* **The energy is not the one of `ClockedChain.lean`**: the detector stages are lap machines
  here. The energy still depends on `n`, through the `3 (n + 1)` windows of the outer clock.
* Every pointer's second angle is ready, as before. The chain is the one with fixed energies
  (`ctrlChain`). The time-`1` map only: in the next lap of the outer clock the chain runs again.
* The detector's calibration (UA-24) is not used in this module. The weight is not derived.

## References

`RecordLayer/ClockedChain.lean` (`chainStage`, `chainDur`, `chainFlow_one`,
`abs_chainStage_le`, `abs_chainStage_det_le`, `Ready2`);
`RecordLayer/ClockedSequence.lean` (`machineFlow`, `machineFlow_one`);
`RecordLayer/RecordControlledChain.lean` (`ctrlChain`, `fixedChain`);
`specs/unified-record-spacetime-plan.md` (UA-24); `specs/BACKLOG.md` #445;
`specs/future-work.md`.
-/

@[expose] public section

noncomputable section

open Projectivization MeasureTheory Set Filter CSD.LF4 DifferentialForm
open scoped Manifold ContDiff LinearAlgebra.Projectivization Matrix.Norms.L2Operator Topology
open scoped Matrix ENNReal

namespace CSD.RecordLayer

section Chain

variable {N : ℕ} (r₀ : Equiv.Perm (Fin 3))
  (FP FSy FSn : Equiv.Perm (Fin 3) → Matrix (Fin (N + 1)) (Fin (N + 1)) ℂ) (L ε : ℝ)

/-- **The chain on two clocks, every stage lapped**: the flow, on the arena with `n + 1` tori,
an inner clock and an outer clock, of the one energy that puts the `3 (n + 1)` stages on the
outer clock, each of them lapped `m` times on the inner clock. -/
def lappedChainFlow (n m : ℕ) (t : ℝ) :
    (Tower N n × KTorus) × KTorus → (Tower N n × KTorus) × KTorus :=
  machineFlow (towerForm_isSymplectic N n) (3 * (n + 1))
    (contMDiff_chainStage r₀ FP FSy FSn L ε n) (chainDur L) (fun _ => true) m t

variable {r₀ FP FSy FSn L ε}

/-- ★★★ **The chain of `n + 1` runs as one energy, with the detector's duration free.** From a
start whose pointers all have their second angle ready, an inner clock at `τ₁ = 1/4` and an
outer clock at `σ₁ = 0`, with `K = 3 (n + 1)` and the budgets `|b₀| + 32 π / m < 1/16`,
`|b₀| + 16 (L / m) (3/32) < 1/16` and `|β₀| + 6 K m |b₀| < 1/16`: after the time `1` the arena
is at the chain with fixed energies, and both clocks are exactly where they started. No budget
ties `L` to `n`. -/
theorem lappedChainFlow_one (hP : ∀ r, (FP r).IsHermitian) (hPP : ∀ r, FP r * FP r = FP r)
    (hSy : ∀ r, (FSy r).IsHermitian) (hSyy : ∀ r, FSy r * FSy r = 1)
    (hSn : ∀ r, (FSn r).IsHermitian) (hSnn : ∀ r, FSn r * FSn r = 1) (n : ℕ)
    (z : Tower N n) (hz : Ready2 n z) (hL : 0 ≤ L) {m : ℕ} (hm : m ≠ 0) {b₀ β₀ : ℝ}
    (hb : |b₀| + 32 * (Real.pi / m) < 1 / 16)
    (hdet : |b₀| + 16 * (L / m) * (3 / 32) < 1 / 16)
    (hβ : |β₀| + 6 * ((3 * (n + 1) : ℕ) : ℝ) * m * |b₀| < 1 / 16) :
    lappedChainFlow r₀ FP FSy FSn L ε n m 1
        ((z, (((1 / 4 : ℝ) : AddCircle (1 : ℝ)), (b₀ : AddCircle (1 : ℝ)))),
          (((0 : ℝ) : AddCircle (1 : ℝ)), (β₀ : AddCircle (1 : ℝ))))
      = ((ctrlChain r₀ FP FSy FSn L ε n z,
          (((1 / 4 : ℝ) : AddCircle (1 : ℝ)), (b₀ : AddCircle (1 : ℝ)))),
          (((0 : ℝ) : AddCircle (1 : ℝ)), (β₀ : AddCircle (1 : ℝ)))) := by
  have hπm : 0 ≤ Real.pi / m := div_nonneg Real.pi_pos.le (Nat.cast_nonneg m)
  have h := machineFlow_one (towerForm_isSymplectic N n) (K := 3 * (n + 1)) (by omega)
    (contMDiff_chainStage r₀ FP FSy FSn L ε n) (d := chainDur L)
    (lapped := fun _ => true) hm (M := fun _ => 0)
    (B := fun i => if i % 3 = 0 then 3 / 32 else 2) z
    (b₀ := b₀) (β₀ := β₀) (by linarith [abs_nonneg b₀])
    (fun i _ hl => by simp at hl)
    (fun i hi _ => by
      by_cases hi3 : i % 3 = 0
      · rw [chainDur_of_mod hi3]
        simp only [hi3, ↓reduceIte]
        exact ⟨abs_chainStage_det_le hP hPP n z hz i hi hi3, hdet, hL⟩
      · rw [chainDur_of_not_mod hi3]
        simp only [hi3, ↓reduceIte]
        exact ⟨abs_chainStage_le hSy hSyy hSn hSnn n i hi3 _, by linarith, Real.pi_pos.le⟩)
    hβ
  rw [seqStateK_chainStage] at h
  exact h

/-- ★★★ **One number of laps for every number of runs and every duration.** With both clocks'
second angles at `0` and `1700` laps of the inner clock per stage: for every `n` and every
`0 ≤ L ≤ 1`, the time-`1` map of the one energy is the chain of `n + 1` runs. -/
theorem lappedChainFlow_one_zero (hP : ∀ r, (FP r).IsHermitian)
    (hPP : ∀ r, FP r * FP r = FP r)
    (hSy : ∀ r, (FSy r).IsHermitian) (hSyy : ∀ r, FSy r * FSy r = 1)
    (hSn : ∀ r, (FSn r).IsHermitian) (hSnn : ∀ r, FSn r * FSn r = 1) (n : ℕ)
    (z : Tower N n) (hz : Ready2 n z) (hL : 0 ≤ L) (hL1 : L ≤ 1) :
    lappedChainFlow r₀ FP FSy FSn L ε n 1700 1
        ((z, (((1 / 4 : ℝ) : AddCircle (1 : ℝ)), ((0 : ℝ) : AddCircle (1 : ℝ)))),
          (((0 : ℝ) : AddCircle (1 : ℝ)), ((0 : ℝ) : AddCircle (1 : ℝ))))
      = ((ctrlChain r₀ FP FSy FSn L ε n z,
          (((1 / 4 : ℝ) : AddCircle (1 : ℝ)), ((0 : ℝ) : AddCircle (1 : ℝ)))),
          (((0 : ℝ) : AddCircle (1 : ℝ)), ((0 : ℝ) : AddCircle (1 : ℝ)))) := by
  have hπ := Real.pi_lt_d2
  refine lappedChainFlow_one hP hPP hSy hSyy hSn hSnn n z hz hL (by norm_num) ?_ ?_ ?_
  · rw [abs_zero, zero_add]
    norm_num
    linarith
  · rw [abs_zero, zero_add]
    norm_num
    linarith
  · rw [abs_zero, mul_zero, zero_add]
    norm_num

end Chain

/-! ### The three-qubit chain -/

/-- **The three-qubit chain, every stage lapped, is the time-`1` map of one energy**, with no
budget tying the detector's duration to the number of runs. -/
theorem fixedLappedChainFlow_one (r₀ : Equiv.Perm (Fin 3)) {L : ℝ} (ε : ℝ) (n : ℕ)
    (z : Tower 7 n) (hz : Ready2 n z) (hL : 0 ≤ L) {m : ℕ} (hm : m ≠ 0) {b₀ β₀ : ℝ}
    (hb : |b₀| + 32 * (Real.pi / m) < 1 / 16)
    (hdet : |b₀| + 16 * (L / m) * (3 / 32) < 1 / 16)
    (hβ : |β₀| + 6 * ((3 * (n + 1) : ℕ) : ℝ) * m * |b₀| < 1 / 16) :
    lappedChainFlow r₀ chainFP chainFSy chainFSn L ε n m 1
        ((z, (((1 / 4 : ℝ) : AddCircle (1 : ℝ)), (b₀ : AddCircle (1 : ℝ)))),
          (((0 : ℝ) : AddCircle (1 : ℝ)), (β₀ : AddCircle (1 : ℝ))))
      = ((fixedChain r₀ L ε n z,
          (((1 / 4 : ℝ) : AddCircle (1 : ℝ)), (b₀ : AddCircle (1 : ℝ)))),
          (((0 : ℝ) : AddCircle (1 : ℝ)), (β₀ : AddCircle (1 : ℝ)))) :=
  lappedChainFlow_one chainFP_isHermitian (fun _ => bitProj_mul_self _) chainFSy_isHermitian
    (fun _ => permMatrix_mul_self (factorSwap_factorSwap _ _)) chainFSn_isHermitian
    (fun _ => permMatrix_mul_self (factorSwap_factorSwap _ _)) n z hz hL hm hb hdet hβ

/-- ★★★ **The three-qubit chain of any length, with a detector of any duration up to `1`**:
with both clocks' second angles at `0` and `1700` laps per stage, the time-`1` map of the one
energy is the chain. -/
theorem fixedLappedChainFlow_one_zero (r₀ : Equiv.Perm (Fin 3)) {L : ℝ} (ε : ℝ) (n : ℕ)
    (z : Tower 7 n) (hz : Ready2 n z) (hL : 0 ≤ L) (hL1 : L ≤ 1) :
    lappedChainFlow r₀ chainFP chainFSy chainFSn L ε n 1700 1
        ((z, (((1 / 4 : ℝ) : AddCircle (1 : ℝ)), ((0 : ℝ) : AddCircle (1 : ℝ)))),
          (((0 : ℝ) : AddCircle (1 : ℝ)), ((0 : ℝ) : AddCircle (1 : ℝ))))
      = ((fixedChain r₀ L ε n z,
          (((1 / 4 : ℝ) : AddCircle (1 : ℝ)), ((0 : ℝ) : AddCircle (1 : ℝ)))),
          (((0 : ℝ) : AddCircle (1 : ℝ)), ((0 : ℝ) : AddCircle (1 : ℝ)))) :=
  lappedChainFlow_one_zero chainFP_isHermitian (fun _ => bitProj_mul_self _)
    chainFSy_isHermitian (fun _ => permMatrix_mul_self (factorSwap_factorSwap _ _))
    chainFSn_isHermitian (fun _ => permMatrix_mul_self (factorSwap_factorSwap _ _)) n z hz hL
    hL1

end CSD.RecordLayer

end
