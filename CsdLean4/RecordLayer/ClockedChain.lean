/-
Copyright (c) 2026 Zayn Blore. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zayn Blore
-/
module

public import CsdLean4.RecordLayer.ClockedSequence
public import CsdLean4.RecordLayer.RecordControlledChain

/-!
# RecordLayer/ClockedChain: the chain of `n + 1` runs as one energy

**TERM-SCOPE(Hamiltonian)** — this module uses the *restricted* sense of "Hamiltonian";
`specs/TERMS.md` records what is backed and what is not.

**Category:** 7-SigmaLayer (dynamical measurement). The author's programme of 2026-12-13
("Physical origin of quantum measurement"), Task 4, the protocol as one energy. BACKLOG #445.

`RecordControlledChain.lean` gives the chain of `n + 1` runs on the arena with `n + 1` tori as
`3 (n + 1)` flows in sequence, whose energies are fixed in advance and whose switching is done
from outside. Here the switching is inside: the whole chain is the time-`1` map of one energy
that does not depend on time, on the arena with two more tori, an inner clock and an outer
clock.

* `chainStage` lists the `3 (n + 1)` energies on the arena with `n + 1` tori: the detector and
  the two exchanges of each run, those of the earlier runs not depending on the later tori.
  Their flows in order, for the durations `L, π, π, L, π, π, …`, are the chain
  (`seqStateK_chainStage`).
* Every exchange energy is at most `2` in size everywhere (`abs_chainStage_le`). Every detector
  energy is at most `3/32` in size where its stage begins, when every pointer's second angle is
  ready (`abs_chainStage_det_le`).
* So `machineFlow_one` applies, with the exchanges lapped on the inner clock: the time-`1` map
  of the one energy is the chain, and both clocks are back exactly where they started
  (`chainFlow_one`, and `fixedChainFlow_one` for the three-qubit chain).

## Main results

* `chainStage`, `contMDiff_chainStage`, `chainDur`.
* `seqStateK_chainStage_fst`, ★★ `seqStateK_chainStage` — the stages are the chain.
* `roleEnergy_mem_Icc`, `abs_chainStage_le`, `Ready2`, `abs_chainStage_det_le`.
* `chainFlow`, ★★★ `chainFlow_one`, ★★★ `fixedChainFlow_one`.

## Exact scope

* **The time-`1` map.** In the next lap of the outer clock the chain runs again; by
  `tower_ae_eq_of_eventually_eq` no energy of the arena could stop it for good.
* **Budgets, with `K = 3 (n + 1)` stages.** `|b₀| + 32 π / m < 1/16` for the inner clock;
  `|β₀| + 6 K m |b₀| < 1/16` and `|β₀| + 6 K L (3/32) < 1/16` for the outer clock. So `L` must
  be below `1 / (27 (n + 1))`: the duration of the detector shrinks as the chain grows, because
  a window that is `K` times narrower is `K` times higher. `LappedChain.lean` removes this by
  lapping the detectors too; the start of the inner clock then carries the dependence on `n`.
* **Every pointer's second angle is ready**, `θ₂ ∈ (0, 1/32]`. First angles and the carrier are
  not restricted here.
* **This is the chain with fixed energies**, `ctrlChain`. It is the chain whose energies are
  chosen by the records only from starts whose runs are outside their corridors
  (`fixedChain_eq_chainOnTower`); nothing is added about the corridors.
* The clocks' starts are given by real lifts of their angles. The starts that meet the budgets
  have positive volume; that volume is not computed.
* The detector's calibration (UA-24) is not used in this module. The weight is not derived.

## References

`RecordLayer/ClockedSequence.lean` (`seqStateK`, `machineFlow`, `machineFlow_one`);
`RecordLayer/RecordControlledChain.lean` (`ctrlChain`, `ctrlRun`, `ctrlDetEnergy`,
`ctrlExEnergy`, `roleEnergy`, `fixedChain`); `LF4/PointerTower.lean` (`Tower`, `towerForm`,
`hamiltonianFlow_fstEnergy`); `RecordLayer/ClockedDetector.lean` (`detectorEnergy_bounds`);
`RecordLayer/ClockedExchange.lean` (`abs_exchangeEnergy_le`, `exchangeQ_mul_self`);
`RecordLayer/LapCounter.lean` (`tower_ae_eq_of_eventually_eq`);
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

/-! ### The stages of the chain -/

/-- **The `3 (n + 1)` energies of the chain**, on the arena with `n + 1` tori: stages
`3k, 3k + 1, 3k + 2` are the detector and the two exchanges of run `k`. -/
def chainStage : ∀ n, ℕ → Tower N n → ℝ
  | 0, i, z =>
    if i = 0 then coupledEnergy 0 (binaryB (FP r₀)) rampF_periodic (z : KSigma (N + 1))
    else if i = 1 then
      coupledEnergyFst 0 (exchangeQ (FSy r₀)) (yesP L ε) (z : KSigma (N + 1))
    else coupledEnergyFst 0 (exchangeQ (FSn r₀)) (noP L ε) (z : KSigma (N + 1))
  | n + 1, i, z =>
    if i < 3 * (n + 1) then chainStage n i (z : Tower N n × KTorus).1
    else if i = 3 * (n + 1) then
      ctrlDetEnergy r₀ L ε (fun r => binaryB (FP r)) rampF_periodic n z
    else if i = 3 * (n + 1) + 1 then
      ctrlExEnergy r₀ L ε (fun r => exchangeQ (FSy r)) (yesP L ε) n z
    else ctrlExEnergy r₀ L ε (fun r => exchangeQ (FSn r)) (noP L ε) n z

theorem chainStage_zero_zero :
    chainStage r₀ FP FSy FSn L ε 0 0
      = (coupledEnergy 0 (binaryB (FP r₀)) rampF_periodic : KSigma (N + 1) → ℝ) := by
  funext z
  simp [chainStage]

theorem chainStage_zero_one :
    chainStage r₀ FP FSy FSn L ε 0 1
      = (coupledEnergyFst 0 (exchangeQ (FSy r₀)) (yesP L ε) : KSigma (N + 1) → ℝ) := by
  funext z
  simp [chainStage]

theorem chainStage_zero_of_ge {i : ℕ} (h : 2 ≤ i) :
    chainStage r₀ FP FSy FSn L ε 0 i
      = (coupledEnergyFst 0 (exchangeQ (FSn r₀)) (noP L ε) : KSigma (N + 1) → ℝ) := by
  funext z
  have h0 : i ≠ 0 := by omega
  have h1 : i ≠ 1 := by omega
  simp [chainStage, h0, h1]

theorem chainStage_succ_of_lt (n : ℕ) {i : ℕ} (h : i < 3 * (n + 1)) :
    chainStage r₀ FP FSy FSn L ε (n + 1) i
      = fun z : Tower N n × KTorus => chainStage r₀ FP FSy FSn L ε n i z.1 := by
  funext z
  simp [chainStage, h]

theorem chainStage_succ_det (n : ℕ) :
    chainStage r₀ FP FSy FSn L ε (n + 1) (3 * (n + 1))
      = ctrlDetEnergy r₀ L ε (fun r => binaryB (FP r)) rampF_periodic n := by
  funext z
  simp [chainStage]

theorem chainStage_succ_yes (n : ℕ) :
    chainStage r₀ FP FSy FSn L ε (n + 1) (3 * (n + 1) + 1)
      = ctrlExEnergy r₀ L ε (fun r => exchangeQ (FSy r)) (yesP L ε) n := by
  funext z
  simp [chainStage]

theorem chainStage_succ_of_ge (n : ℕ) {i : ℕ} (h : 3 * (n + 1) + 2 ≤ i) :
    chainStage r₀ FP FSy FSn L ε (n + 1) i
      = ctrlExEnergy r₀ L ε (fun r => exchangeQ (FSn r)) (noP L ε) n := by
  funext z
  have h0 : ¬ i < 3 * (n + 1) := by omega
  have h1 : i ≠ 3 * (n + 1) := by omega
  have h2 : i ≠ 3 * (n + 1) + 1 := by omega
  simp [chainStage, h0, h1, h2]

theorem contMDiff_chainStage : ∀ (n i : ℕ),
    ContMDiff 𝓘(ℝ, TModel N n) 𝓘(ℝ, ℝ) ∞ (chainStage r₀ FP FSy FSn L ε n i)
  | 0, i => by
    by_cases h0 : i = 0
    · subst h0
      rw [chainStage_zero_zero]
      exact contMDiff_coupledEnergy 0 _ rampF_periodic contDiff_rampF
    by_cases h1 : i = 1
    · subst h1
      rw [chainStage_zero_one]
      exact contMDiff_coupledEnergyFst 0 _ (yesP L ε) (contDiff_exchangeCtrl _ _)
    · rw [chainStage_zero_of_ge r₀ FP FSy FSn L ε (by omega : 2 ≤ i)]
      exact contMDiff_coupledEnergyFst 0 _ (noP L ε) (contDiff_exchangeCtrlNeg _ _)
  | n + 1, i => by
    by_cases h0 : i < 3 * (n + 1)
    · rw [chainStage_succ_of_lt r₀ FP FSy FSn L ε n h0]
      exact contMDiff_fstEnergy (contMDiff_chainStage n i)
    by_cases h1 : i = 3 * (n + 1)
    · subst h1
      rw [chainStage_succ_det]
      exact contMDiff_ctrlDetEnergy r₀ L ε _ rampF_periodic contDiff_rampF n
    by_cases h2 : i = 3 * (n + 1) + 1
    · subst h2
      rw [chainStage_succ_yes]
      exact contMDiff_ctrlExEnergy r₀ L ε _ (yesP L ε) (contDiff_exchangeCtrl _ _) n
    · rw [chainStage_succ_of_ge r₀ FP FSy FSn L ε n (by omega)]
      exact contMDiff_ctrlExEnergy r₀ L ε _ (noP L ε) (contDiff_exchangeCtrlNeg _ _) n

/-- The duration of stage `i`: `L` for a detector, `π` for an exchange. -/
def chainDur (L : ℝ) (i : ℕ) : ℝ := if i % 3 = 0 then L else Real.pi

theorem chainDur_of_mod {L : ℝ} {i : ℕ} (h : i % 3 = 0) : chainDur L i = L := by
  simp [chainDur, h]

theorem chainDur_of_not_mod {L : ℝ} {i : ℕ} (h : i % 3 ≠ 0) : chainDur L i = Real.pi := by
  simp [chainDur, h]

/-- The stages of the earlier runs do not see the newest torus. -/
theorem seqStateK_chainStage_fst (n : ℕ) (z : Tower N (n + 1)) :
    ∀ j ≤ 3 * (n + 1),
      seqStateK (towerForm_isSymplectic N (n + 1)) (contMDiff_chainStage r₀ FP FSy FSn L ε (n + 1))
          (chainDur L) z j
        = ((seqStateK (towerForm_isSymplectic N n) (contMDiff_chainStage r₀ FP FSy FSn L ε n)
            (chainDur L) (z : Tower N n × KTorus).1 j, (z : Tower N n × KTorus).2) :
          Tower N n × KTorus)
  | 0, _ => rfl
  | j + 1, hj => by
    have hjl : j < 3 * (n + 1) := hj
    have ih := seqStateK_chainStage_fst n z j hjl.le
    show (towerForm_isSymplectic N (n + 1)).hamiltonianFlow
        (contMDiff_chainStage r₀ FP FSy FSn L ε (n + 1) j) (chainDur L j)
        (seqStateK (towerForm_isSymplectic N (n + 1))
          (contMDiff_chainStage r₀ FP FSy FSn L ε (n + 1)) (chainDur L) z j)
      = (((towerForm_isSymplectic N n).hamiltonianFlow
          (contMDiff_chainStage r₀ FP FSy FSn L ε n j) (chainDur L j)
          (seqStateK (towerForm_isSymplectic N n) (contMDiff_chainStage r₀ FP FSy FSn L ε n)
            (chainDur L) (z : Tower N n × KTorus).1 j), (z : Tower N n × KTorus).2) :
        Tower N n × KTorus)
    rw [ih, hamiltonianFlow_congr (towerForm_isSymplectic N (n + 1))
      (chainStage_succ_of_lt r₀ FP FSy FSn L ε n hjl)
      (contMDiff_chainStage r₀ FP FSy FSn L ε (n + 1) j)
      (contMDiff_fstEnergy (contMDiff_chainStage r₀ FP FSy FSn L ε n j))]
    exact hamiltonianFlow_fstEnergy (towerForm_isSymplectic N n)
      (contMDiff_chainStage r₀ FP FSy FSn L ε n j) (chainDur L j) _ _

/-- ★★ **The stages in order are the chain.** The flows of the `3 (n + 1)` energies, for the
durations `L, π, π, …`, compose to the chain with fixed energies. -/
theorem seqStateK_chainStage : ∀ (n : ℕ) (z : Tower N n),
    seqStateK (towerForm_isSymplectic N n) (contMDiff_chainStage r₀ FP FSy FSn L ε n)
        (chainDur L) z (3 * (n + 1))
      = ctrlChain r₀ FP FSy FSn L ε n z
  | 0, z => by
    show (towerForm_isSymplectic N 0).hamiltonianFlow
        (contMDiff_chainStage r₀ FP FSy FSn L ε 0 2) (chainDur L 2)
        ((towerForm_isSymplectic N 0).hamiltonianFlow
          (contMDiff_chainStage r₀ FP FSy FSn L ε 0 1) (chainDur L 1)
          ((towerForm_isSymplectic N 0).hamiltonianFlow
            (contMDiff_chainStage r₀ FP FSy FSn L ε 0 0) (chainDur L 0) z))
      = repeatProtocol (FP r₀) (FSy r₀) (FSn r₀) L ε z
    rw [hamiltonianFlow_congr (towerForm_isSymplectic N 0)
        (chainStage_zero_of_ge r₀ FP FSy FSn L ε le_rfl)
        (contMDiff_chainStage r₀ FP FSy FSn L ε 0 2)
        (contMDiff_coupledEnergyFst 0 _ (noP L ε) (contDiff_exchangeCtrlNeg _ _)),
      hamiltonianFlow_congr (towerForm_isSymplectic N 0)
        (chainStage_zero_one r₀ FP FSy FSn L ε)
        (contMDiff_chainStage r₀ FP FSy FSn L ε 0 1)
        (contMDiff_coupledEnergyFst 0 _ (yesP L ε) (contDiff_exchangeCtrl _ _)),
      hamiltonianFlow_congr (towerForm_isSymplectic N 0)
        (chainStage_zero_zero r₀ FP FSy FSn L ε)
        (contMDiff_chainStage r₀ FP FSy FSn L ε 0 0)
        (contMDiff_coupledEnergy 0 _ rampF_periodic contDiff_rampF),
      chainDur_of_not_mod (by norm_num : 2 % 3 ≠ 0),
      chainDur_of_not_mod (by norm_num : 1 % 3 ≠ 0),
      chainDur_of_mod (by norm_num : 0 % 3 = 0)]
    rfl
  | n + 1, z => by
    have ih := seqStateK_chainStage n (z : Tower N n × KTorus).1
    have hpre := seqStateK_chainStage_fst r₀ FP FSy FSn L ε n z (3 * (n + 1)) le_rfl
    show (towerForm_isSymplectic N (n + 1)).hamiltonianFlow
        (contMDiff_chainStage r₀ FP FSy FSn L ε (n + 1) (3 * (n + 1) + 2))
        (chainDur L (3 * (n + 1) + 2))
        ((towerForm_isSymplectic N (n + 1)).hamiltonianFlow
          (contMDiff_chainStage r₀ FP FSy FSn L ε (n + 1) (3 * (n + 1) + 1))
          (chainDur L (3 * (n + 1) + 1))
          ((towerForm_isSymplectic N (n + 1)).hamiltonianFlow
            (contMDiff_chainStage r₀ FP FSy FSn L ε (n + 1) (3 * (n + 1)))
            (chainDur L (3 * (n + 1)))
            (seqStateK (towerForm_isSymplectic N (n + 1))
              (contMDiff_chainStage r₀ FP FSy FSn L ε (n + 1)) (chainDur L) z
              (3 * (n + 1)))))
      = ctrlRun r₀ FP FSy FSn L ε n
        ((ctrlChain r₀ FP FSy FSn L ε n (z : Tower N n × KTorus).1,
          (z : Tower N n × KTorus).2) : Tower N n × KTorus)
    rw [hpre, ih, hamiltonianFlow_congr (towerForm_isSymplectic N (n + 1))
        (chainStage_succ_of_ge r₀ FP FSy FSn L ε n le_rfl)
        (contMDiff_chainStage r₀ FP FSy FSn L ε (n + 1) (3 * (n + 1) + 2))
        (contMDiff_ctrlExEnergy r₀ L ε _ (noP L ε) (contDiff_exchangeCtrlNeg _ _) n),
      hamiltonianFlow_congr (towerForm_isSymplectic N (n + 1))
        (chainStage_succ_yes r₀ FP FSy FSn L ε n)
        (contMDiff_chainStage r₀ FP FSy FSn L ε (n + 1) (3 * (n + 1) + 1))
        (contMDiff_ctrlExEnergy r₀ L ε _ (yesP L ε) (contDiff_exchangeCtrl _ _) n),
      hamiltonianFlow_congr (towerForm_isSymplectic N (n + 1))
        (chainStage_succ_det r₀ FP FSy FSn L ε n)
        (contMDiff_chainStage r₀ FP FSy FSn L ε (n + 1) (3 * (n + 1)))
        (contMDiff_ctrlDetEnergy r₀ L ε _ rampF_periodic contDiff_rampF n),
      chainDur_of_not_mod (by omega : (3 * (n + 1) + 2) % 3 ≠ 0),
      chainDur_of_not_mod (by omega : (3 * (n + 1) + 1) % 3 ≠ 0),
      chainDur_of_mod (by omega : (3 * (n + 1)) % 3 = 0)]
    rfl

/-! ### The sizes of the stage energies -/

variable {r₀ FP FSy FSn L ε}

theorem torusWindow_yesP_mem (θ : KTorus) : torusWindow (yesP L ε) θ ∈ Icc (0 : ℝ) 1 := by
  show (yesP L ε).lift θ.1 ∈ Icc (0 : ℝ) 1
  rw [lift_eq_rep]
  exact exchangeCtrl_mem_Icc _ _ _

theorem torusWindow_noP_eq (θ : KTorus) :
    torusWindow (noP L ε) θ = 1 - torusWindow (yesP L ε) θ :=
  noP_lift θ.1

/-- A mixture of two numbers of an interval, with weights `w` and `1 − w`, is in the
interval. -/
theorem mix_mem_Icc {a b w lo hi : ℝ} (ha : a ∈ Icc lo hi) (hb : b ∈ Icc lo hi)
    (hw : w ∈ Icc (0 : ℝ) 1) : a * w + b * (1 - w) ∈ Icc lo hi := by
  obtain ⟨ha0, ha1⟩ := ha
  obtain ⟨hb0, hb1⟩ := hb
  obtain ⟨hw0, hw1⟩ := hw
  constructor
  · nlinarith [mul_nonneg (sub_nonneg.2 ha0) hw0, mul_nonneg (sub_nonneg.2 hb0) (sub_nonneg.2 hw1)]
  · nlinarith [mul_nonneg (sub_nonneg.2 ha1) hw0, mul_nonneg (sub_nonneg.2 hb1) (sub_nonneg.2 hw1)]

/-- **The energy that the records choose is in every interval that holds the carrier energies
of all role assignments.** -/
theorem roleEnergy_mem_Icc {lo hi : ℝ} : ∀ (n : ℕ)
    (F : Equiv.Perm (Fin 3) → Matrix (Fin (N + 1)) (Fin (N + 1)) ℂ),
    (∀ r x, schrodingerHamiltonian (F r) x ∈ Icc lo hi) →
    ∀ z : Tower N n, roleEnergy r₀ L ε n F z ∈ Icc lo hi
  | 0, F, hF, z => by
    show schrodingerHamiltonian (F (r₀ * Equiv.swap 0 1)) (z : KSigma (N + 1)).1
          * torusWindow (yesP L ε) (z : KSigma (N + 1)).2
        + schrodingerHamiltonian (F (r₀ * Equiv.swap 0 2)) (z : KSigma (N + 1)).1
          * torusWindow (noP L ε) (z : KSigma (N + 1)).2 ∈ Icc lo hi
    rw [torusWindow_noP_eq]
    exact mix_mem_Icc (hF _ _) (hF _ _) (torusWindow_yesP_mem _)
  | n + 1, F, hF, z => by
    show roleEnergy r₀ L ε n (fun r => F (r * Equiv.swap 0 1)) (z : Tower N n × KTorus).1
          * torusWindow (yesP L ε) (z : Tower N n × KTorus).2
        + roleEnergy r₀ L ε n (fun r => F (r * Equiv.swap 0 2)) (z : Tower N n × KTorus).1
          * torusWindow (noP L ε) (z : Tower N n × KTorus).2 ∈ Icc lo hi
    rw [torusWindow_noP_eq]
    exact mix_mem_Icc (roleEnergy_mem_Icc n _ (fun r x => hF _ x) _)
      (roleEnergy_mem_Icc n _ (fun r x => hF _ x) _) (torusWindow_yesP_mem _)

theorem carrierEnergy_zero (n : ℕ) (z : Tower N n) :
    carrierEnergy (0 : Matrix (Fin (N + 1)) (Fin (N + 1)) ℂ) n z = 0 :=
  schrodingerHamiltonian_zero_matrix _

/-- The carrier energy of an exchange's generator is between `−2` and `0`. -/
theorem schrodingerHamiltonian_exchangeQ_mem {S : Matrix (Fin (N + 1)) (Fin (N + 1)) ℂ}
    (hS : S.IsHermitian) (hSS : S * S = 1) (x : CPN (N + 1)) :
    schrodingerHamiltonian (exchangeQ S) x ∈ Icc (-2 : ℝ) 0 := by
  have he0 := expectation_nonneg_of_idempotent (exchangeQ_isHermitian hS)
    (exchangeQ_mul_self hSS) x
  have he1 := expectation_le_one_of_idempotent (exchangeQ_isHermitian hS)
    (exchangeQ_mul_self hSS) x
  show -2 * expectation (exchangeQ S) x ∈ Icc (-2 : ℝ) 0
  constructor <;> linarith

/-- An exchange energy that the records choose is at most `2` in size, everywhere. -/
theorem abs_ctrlExEnergy_le {FS : Equiv.Perm (Fin 3) → Matrix (Fin (N + 1)) (Fin (N + 1)) ℂ}
    (hS : ∀ r, (FS r).IsHermitian) (hSS : ∀ r, FS r * FS r = 1) {g : ℝ → ℝ}
    (hg : Function.Periodic g 1) (hg01 : ∀ x, g x ∈ Icc (0 : ℝ) 1) (n : ℕ)
    (z : Tower N (n + 1)) :
    |ctrlExEnergy r₀ L ε (fun r => exchangeQ (FS r)) hg n z| ≤ 2 := by
  have hρ := roleEnergy_mem_Icc (r₀ := r₀) (L := L) (ε := ε) n (fun r => exchangeQ (FS r))
    (fun r x => schrodingerHamiltonian_exchangeQ_mem (hS r) (hSS r) x)
    (z : Tower N n × KTorus).1
  have hw : torusWindow hg (z : Tower N n × KTorus).2 ∈ Icc (0 : ℝ) 1 := by
    show hg.lift (z : Tower N n × KTorus).2.1 ∈ Icc (0 : ℝ) 1
    rw [lift_eq_rep]
    exact hg01 _
  show |carrierEnergy 0 n (z : Tower N n × KTorus).1
      + roleEnergy r₀ L ε n (fun r => exchangeQ (FS r)) (z : Tower N n × KTorus).1
        * torusWindow hg (z : Tower N n × KTorus).2| ≤ 2
  rw [carrierEnergy_zero, zero_add]
  obtain ⟨h1, h2⟩ := hρ
  obtain ⟨h3, h4⟩ := hw
  exact abs_le.mpr ⟨by nlinarith, by nlinarith⟩

/-- **Every exchange energy of the chain is at most `2` in size, everywhere.** -/
theorem abs_chainStage_le (hSy : ∀ r, (FSy r).IsHermitian) (hSyy : ∀ r, FSy r * FSy r = 1)
    (hSn : ∀ r, (FSn r).IsHermitian) (hSnn : ∀ r, FSn r * FSn r = 1) :
    ∀ (n i : ℕ), i % 3 ≠ 0 → ∀ z : Tower N n, |chainStage r₀ FP FSy FSn L ε n i z| ≤ 2
  | 0, i, hi, z => by
    by_cases h1 : i = 1
    · subst h1
      rw [chainStage_zero_one]
      exact abs_exchangeEnergy_le (hSy r₀) (hSyy r₀) (yesP L ε)
        (exchangeCtrl_mem_Icc _ _) (z : KSigma (N + 1))
    · rw [chainStage_zero_of_ge r₀ FP FSy FSn L ε (by omega : 2 ≤ i)]
      exact abs_exchangeEnergy_le (hSn r₀) (hSnn r₀) (noP L ε)
        (exchangeCtrlNeg_mem_Icc _ _) (z : KSigma (N + 1))
  | n + 1, i, hi, z => by
    by_cases h1 : i < 3 * (n + 1)
    · rw [chainStage_succ_of_lt r₀ FP FSy FSn L ε n h1]
      exact abs_chainStage_le hSy hSyy hSn hSnn n i hi _
    by_cases h2 : i = 3 * (n + 1) + 1
    · subst h2
      rw [chainStage_succ_yes]
      exact abs_ctrlExEnergy_le hSy hSyy (yesP L ε) (exchangeCtrl_mem_Icc _ _) n z
    · rw [chainStage_succ_of_ge r₀ FP FSy FSn L ε n (by omega)]
      exact abs_ctrlExEnergy_le hSn hSnn (noP L ε) (exchangeCtrlNeg_mem_Icc _ _) n z

/-- Every pointer's second angle is ready. -/
def Ready2 : ∀ n, Tower N n → Prop
  | 0, z => rep (z : KSigma (N + 1)).2.2 ∈ Ioc (0 : ℝ) (1 / 32)
  | n + 1, z => Ready2 n (z : Tower N n × KTorus).1
      ∧ rep (z : Tower N n × KTorus).2.2 ∈ Ioc (0 : ℝ) (1 / 32)

/-- A detector energy that the records choose is at most `3/32` in size where the newest
pointer's second angle is ready. -/
theorem abs_ctrlDetEnergy_le (hP : ∀ r, (FP r).IsHermitian) (hPP : ∀ r, FP r * FP r = FP r)
    (n : ℕ) (z : Tower N (n + 1))
    (hz : rep (z : Tower N n × KTorus).2.2 ∈ Ioc (0 : ℝ) (1 / 32)) :
    |ctrlDetEnergy r₀ L ε (fun r => binaryB (FP r)) rampF_periodic n z| ≤ 3 / 32 := by
  have hρ := roleEnergy_mem_Icc (r₀ := r₀) (L := L) (ε := ε) (lo := 2) (hi := 3) n
    (fun r => binaryB (FP r))
    (fun r x => by
      rw [schrodingerHamiltonian_binaryB]
      have h0 := expectation_nonneg_of_idempotent (hP r) (hPP r) x
      have h1 := expectation_le_one_of_idempotent (hP r) (hPP r) x
      constructor <;> linarith)
    (z : Tower N n × KTorus).1
  have hlift : torusPotential rampF_periodic (z : Tower N n × KTorus).2
      = rep (z : Tower N n × KTorus).2.2 := by
    show rampF_periodic.lift (z : Tower N n × KTorus).2.2 = _
    rw [lift_eq_rep]
    exact rampF_eq_self (by rw [abs_of_pos hz.1]; linarith [hz.2])
  show |carrierEnergy 0 n (z : Tower N n × KTorus).1
      + roleEnergy r₀ L ε n (fun r => binaryB (FP r)) (z : Tower N n × KTorus).1
        * torusPotential rampF_periodic (z : Tower N n × KTorus).2| ≤ 3 / 32
  rw [carrierEnergy_zero, zero_add, hlift]
  obtain ⟨h1, h2⟩ := hρ
  obtain ⟨h3, h4⟩ := hz
  exact abs_le.mpr ⟨by nlinarith, by nlinarith⟩

/-- **Every detector energy of the chain is at most `3/32` in size where its stage begins**,
when every pointer's second angle is ready. -/
theorem abs_chainStage_det_le (hP : ∀ r, (FP r).IsHermitian) (hPP : ∀ r, FP r * FP r = FP r) :
    ∀ (n : ℕ) (z : Tower N n), Ready2 n z → ∀ i < 3 * (n + 1), i % 3 = 0 →
      |chainStage r₀ FP FSy FSn L ε n i
        (seqStateK (towerForm_isSymplectic N n) (contMDiff_chainStage r₀ FP FSy FSn L ε n)
          (chainDur L) z i)| ≤ 3 / 32
  | 0, z, hz, i, hi, hi3 => by
    obtain rfl : i = 0 := by omega
    obtain ⟨h0, h1⟩ := detectorEnergy_bounds (hP r₀) (hPP r₀) (z : KSigma (N + 1)).1
      (θ := (z : KSigma (N + 1)).2) hz
    show |chainStage r₀ FP FSy FSn L ε 0 0 z| ≤ 3 / 32
    rw [chainStage_zero_zero]
    have h0' : 0 ≤ coupledEnergy 0 (binaryB (FP r₀)) rampF_periodic (z : KSigma (N + 1)) := h0
    exact abs_le.mpr ⟨by linarith, h1⟩
  | n + 1, z, hz, i, hi, hi3 => by
    by_cases hlt : i < 3 * (n + 1)
    · rw [seqStateK_chainStage_fst r₀ FP FSy FSn L ε n z i hlt.le,
        chainStage_succ_of_lt r₀ FP FSy FSn L ε n hlt]
      exact abs_chainStage_det_le hP hPP n _ hz.1 i hlt hi3
    · obtain rfl : i = 3 * (n + 1) := by omega
      rw [seqStateK_chainStage_fst r₀ FP FSy FSn L ε n z (3 * (n + 1)) le_rfl,
        chainStage_succ_det]
      exact abs_ctrlDetEnergy_le hP hPP n _ hz.2

/-! ### The chain as one energy -/

variable (r₀ FP FSy FSn L ε)

/-- **The chain on two clocks**: the flow, on the arena with `n + 1` tori, an inner clock and
an outer clock, of the one energy that puts the `3 (n + 1)` stages on the outer clock, the
exchanges lapped `m` times on the inner clock. -/
def chainFlow (n m : ℕ) (t : ℝ) :
    (Tower N n × KTorus) × KTorus → (Tower N n × KTorus) × KTorus :=
  machineFlow (towerForm_isSymplectic N n) (3 * (n + 1))
    (contMDiff_chainStage r₀ FP FSy FSn L ε n) (chainDur L) (fun i => decide (i % 3 ≠ 0)) m t

variable {r₀ FP FSy FSn L ε}

/-- ★★★ **The chain of `n + 1` runs is the time-`1` map of one energy.** From a start whose
pointers all have their second angle ready, an inner clock at `τ₁ = 1/4` and an outer clock at
`σ₁ = 0`, with `K = 3 (n + 1)` and the budgets `|b₀| + 32 π / m < 1/16`,
`|β₀| + 6 K L (3/32) < 1/16` and `|β₀| + 6 K m |b₀| < 1/16`: after the time `1` the arena is at
the chain with fixed energies, and both clocks are exactly where they started. -/
theorem chainFlow_one (hP : ∀ r, (FP r).IsHermitian) (hPP : ∀ r, FP r * FP r = FP r)
    (hSy : ∀ r, (FSy r).IsHermitian) (hSyy : ∀ r, FSy r * FSy r = 1)
    (hSn : ∀ r, (FSn r).IsHermitian) (hSnn : ∀ r, FSn r * FSn r = 1) (n : ℕ)
    (z : Tower N n) (hz : Ready2 n z) (hL : 0 ≤ L) {m : ℕ} (hm : m ≠ 0) {b₀ β₀ : ℝ}
    (hb : |b₀| + 32 * (Real.pi / m) < 1 / 16)
    (hβ1 : |β₀| + 6 * ((3 * (n + 1) : ℕ) : ℝ) * L * (3 / 32) < 1 / 16)
    (hβ2 : |β₀| + 6 * ((3 * (n + 1) : ℕ) : ℝ) * m * |b₀| < 1 / 16) :
    chainFlow r₀ FP FSy FSn L ε n m 1
        ((z, (((1 / 4 : ℝ) : AddCircle (1 : ℝ)), (b₀ : AddCircle (1 : ℝ)))),
          (((0 : ℝ) : AddCircle (1 : ℝ)), (β₀ : AddCircle (1 : ℝ))))
      = ((ctrlChain r₀ FP FSy FSn L ε n z,
          (((1 / 4 : ℝ) : AddCircle (1 : ℝ)), (b₀ : AddCircle (1 : ℝ)))),
          (((0 : ℝ) : AddCircle (1 : ℝ)), (β₀ : AddCircle (1 : ℝ)))) := by
  have hπm : 0 ≤ Real.pi / m := div_nonneg Real.pi_pos.le (Nat.cast_nonneg m)
  have h := machineFlow_one (towerForm_isSymplectic N n) (K := 3 * (n + 1)) (by omega)
    (contMDiff_chainStage r₀ FP FSy FSn L ε n) (d := chainDur L)
    (lapped := fun i => decide (i % 3 ≠ 0)) hm (M := fun _ => 3 / 32) (B := fun _ => 2) z
    (b₀ := b₀) (β₀ := β₀) (by linarith)
    (fun i hi hl => by
      have hi3 : i % 3 = 0 := by simpa using hl
      rw [chainDur_of_mod hi3]
      exact ⟨abs_chainStage_det_le hP hPP n z hz i hi hi3, hβ1, hL⟩)
    (fun i hi hl => by
      have hi3 : i % 3 ≠ 0 := by simpa using hl
      rw [chainDur_of_not_mod hi3]
      exact ⟨abs_chainStage_le hSy hSyy hSn hSnn n i hi3 _, by linarith, Real.pi_pos.le⟩)
    hβ2
  rw [seqStateK_chainStage] at h
  exact h

end Chain

/-! ### The three-qubit chain -/

/-- ★★★ **The three-qubit chain with fixed energies is the time-`1` map of one energy**, on
the arena with `n + 1` pointer tori and two clock tori. -/
theorem fixedChainFlow_one (r₀ : Equiv.Perm (Fin 3)) {L : ℝ} (ε : ℝ) (n : ℕ) (z : Tower 7 n)
    (hz : Ready2 n z) (hL : 0 ≤ L) {m : ℕ} (hm : m ≠ 0) {b₀ β₀ : ℝ}
    (hb : |b₀| + 32 * (Real.pi / m) < 1 / 16)
    (hβ1 : |β₀| + 6 * ((3 * (n + 1) : ℕ) : ℝ) * L * (3 / 32) < 1 / 16)
    (hβ2 : |β₀| + 6 * ((3 * (n + 1) : ℕ) : ℝ) * m * |b₀| < 1 / 16) :
    chainFlow r₀ chainFP chainFSy chainFSn L ε n m 1
        ((z, (((1 / 4 : ℝ) : AddCircle (1 : ℝ)), (b₀ : AddCircle (1 : ℝ)))),
          (((0 : ℝ) : AddCircle (1 : ℝ)), (β₀ : AddCircle (1 : ℝ))))
      = ((fixedChain r₀ L ε n z,
          (((1 / 4 : ℝ) : AddCircle (1 : ℝ)), (b₀ : AddCircle (1 : ℝ)))),
          (((0 : ℝ) : AddCircle (1 : ℝ)), (β₀ : AddCircle (1 : ℝ)))) :=
  chainFlow_one chainFP_isHermitian (fun _ => bitProj_mul_self _) chainFSy_isHermitian
    (fun _ => permMatrix_mul_self (factorSwap_factorSwap _ _)) chainFSn_isHermitian
    (fun _ => permMatrix_mul_self (factorSwap_factorSwap _ _)) n z hz hL hm hb hβ1 hβ2

end CSD.RecordLayer

end
