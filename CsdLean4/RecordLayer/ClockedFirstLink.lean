/-
Copyright (c) 2026 Zayn Blore. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zayn Blore
-/
module

public import CsdLean4.RecordLayer.ClockedSelection
public import CsdLean4.RecordLayer.SelectThenFixedChain

/-!
# RecordLayer/ClockedFirstLink: the selection and the chain after it as one energy

**TERM-SCOPE(Hamiltonian)** — this module uses the *restricted* sense of "Hamiltonian";
`specs/TERMS.md` records what is backed and what is not.

**Category:** 7-SigmaLayer (dynamical measurement). The author's programme of 2026-12-13
("Physical origin of quantum measurement"), Task 5, the first link joined to the chain.
BACKLOG #445.

`SelectThenFixedChain.lean` gives the `n + 1` selecting runs followed by `m` chain runs with
energies fixed in advance as `n + 1 + 3m` flows of the arena `Tower N (n + m)` in sequence,
switched from outside. Here the switching is inside: the whole map is the time-`1` map of one
energy that does not depend on time, on the arena with two more tori, an inner clock and an
outer clock.

* `stfStage` lists the `n + 1 + 3m` energies: the `n + 1` detectors of the selection, then the
  detector and the two exchanges of each chain run. Their flows in order, for the durations
  `L, …, L, L, π, π, L, π, π, …`, are the selection followed by the chain
  (`seqStateK_stfStage`).
* Every exchange energy is at most `2` in size everywhere (`abs_stfStage_ex_le`). Every
  detector energy is at most `3/32` in size where its stage begins, when every pointer's second
  angle is ready (`abs_stfStage_det_le`).
* So `machineFlow_one` applies, with the exchanges lapped on the inner clock
  (`stfFlow_one`, and `firstLinkFlow_one` for the three-qubit system).
* From a selected start whose chain runs are all outside their corridors, the time-`1` map of
  the one energy ends at the chain's carrier with the repeat bound `δ` at the next link
  (`firstLinkFlow_one_repeat`).

## Main results

* `seqStateK_congr_dur`, `tailRoleEnergy_mem_Icc`, `abs_tailExEnergy_le`,
  `abs_tailDetEnergy_le`.
* `stfStage`, `contMDiff_stfStage`, `stfLapped`, `stfDur`, `seqStateK_stfStage_fst`,
  ★★ `seqStateK_stfStage`.
* `abs_stfStage_ex_le`, `abs_stfStage_det_le`, `ready2_towerAppend`.
* `stfFlow`, ★★★ `stfFlow_one`, `firstLinkFlow`, ★★★ `firstLinkFlow_one`,
  ★★★ `firstLinkFlow_one_repeat`.

## Exact scope

* **The time-`1` map.** In the next lap of the outer clock everything runs again; by
  `tower_ae_eq_of_eventually_eq` no energy of the arena could stop it for good.
* **Budgets, with `K = n + 1 + 3m` stages and `l` laps of the inner clock.**
  `|b₀| + 32 π / l < 1/16` for the inner clock; `|β₀| + 6 K l |b₀| < 1/16` and
  `|β₀| + 6 K L (3/32) < 1/16` for the outer clock. So `L` must be below `1 / (9 K)`: the
  duration of the detector shrinks as the number of runs grows. The detectors are not lapped
  here; `RecordLayer/LappedFirstLink.lean` laps them and frees `L`.
* **Every pointer's second angle is ready**, `θ₂ ∈ (0, 1/32]`.
* **The repeat bound is for selected starts whose chain runs are all outside their
  corridors.** Inside a corridor the one energy still has a time-`1` map, equal to the map with
  fixed energies, and nothing is proved about it.
* The clocks' starts are given by real lifts of their angles. The starts that meet the budgets
  have positive volume; that volume is not computed.
* The detector's calibration (UA-24) is assumed in the repeat bound. The weight is not derived.
* Diagonal projectors, the system with two registers on `ℂ⁸`, in the last two theorems.

## References

`RecordLayer/ClockedSequence.lean` (`seqStateK`, `machineFlow`, `machineFlow_one`);
`RecordLayer/ClockedSelection.lean` (`selStage`, `seqStateK_selStage`, `abs_selStage_le`,
`ready2_of_pointers`); `RecordLayer/SelectThenFixedChain.lean` (`tailRoleEnergy`,
`tailDetEnergy`, `tailExEnergy`, `tailRun`, `fixedAfter`, `selectThenFixedChain`,
`selectedOutside_fixed_repeat`); `RecordLayer/ClockedChain.lean` (`Ready2`, `mix_mem_Icc`,
the model `chainFlow_one`); `RecordLayer/SelectThenChainOutside.lean` (`selectedOutside`);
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

section Stages

variable {N : ℕ}

/-- The state after `j` stages depends on the first `j` durations only. -/
theorem seqStateK_congr_dur {k : ℕ} {G : ℕ → Tower N k → ℝ}
    (hG : ∀ j, ContMDiff 𝓘(ℝ, TModel N k) 𝓘(ℝ, ℝ) ∞ (G j)) {d d' : ℕ → ℝ} (s : Tower N k) :
    ∀ j, (∀ i < j, d i = d' i) →
      seqStateK (towerForm_isSymplectic N k) hG d s j
        = seqStateK (towerForm_isSymplectic N k) hG d' s j
  | 0, _ => rfl
  | j + 1, h => by
    show (towerForm_isSymplectic N k).hamiltonianFlow (hG j) (d j)
        (seqStateK (towerForm_isSymplectic N k) hG d s j)
      = (towerForm_isSymplectic N k).hamiltonianFlow (hG j) (d' j)
        (seqStateK (towerForm_isSymplectic N k) hG d' s j)
    rw [seqStateK_congr_dur hG s j fun i hi => h i (Nat.lt_succ_of_lt hi),
      h j (Nat.lt_succ_self j)]

variable (n : ℕ) (Q : Matrix (Fin (N + 1)) (Fin (N + 1)) ℂ) (r₀ : Equiv.Perm (Fin 3))
  (FP FSy FSn : Equiv.Perm (Fin 3) → Matrix (Fin (N + 1)) (Fin (N + 1)) ℂ) (L ε : ℝ)

/-! ### The sizes of the energies that the last records choose -/

/-- The energy that the last records choose is in every interval that holds the carrier
energies of all role assignments. -/
theorem tailRoleEnergy_mem_Icc {lo hi : ℝ} : ∀ (m : ℕ)
    (F : Equiv.Perm (Fin 3) → Matrix (Fin (N + 1)) (Fin (N + 1)) ℂ),
    (∀ r x, schrodingerHamiltonian (F r) x ∈ Icc lo hi) →
    ∀ z : Tower N (n + m), tailRoleEnergy n r₀ L ε m F z ∈ Icc lo hi
  | 0, F, hF, z => hF r₀ (towerCarrier N n z)
  | m + 1, F, hF, z => by
    show tailRoleEnergy n r₀ L ε m (fun r => F (r * Equiv.swap 0 1))
            (z : Tower N (n + m) × KTorus).1
          * torusWindow (yesP L ε) (z : Tower N (n + m) × KTorus).2
        + tailRoleEnergy n r₀ L ε m (fun r => F (r * Equiv.swap 0 2))
            (z : Tower N (n + m) × KTorus).1
          * torusWindow (noP L ε) (z : Tower N (n + m) × KTorus).2 ∈ Icc lo hi
    rw [torusWindow_noP_eq]
    exact mix_mem_Icc (tailRoleEnergy_mem_Icc m _ (fun r x => hF _ x) _)
      (tailRoleEnergy_mem_Icc m _ (fun r x => hF _ x) _) (torusWindow_yesP_mem _)

/-- An exchange energy that the last records choose is at most `2` in size, everywhere. -/
theorem abs_tailExEnergy_le {FS : Equiv.Perm (Fin 3) → Matrix (Fin (N + 1)) (Fin (N + 1)) ℂ}
    (hS : ∀ r, (FS r).IsHermitian) (hSS : ∀ r, FS r * FS r = 1) {g : ℝ → ℝ}
    (hg : Function.Periodic g 1) (hg01 : ∀ x, g x ∈ Icc (0 : ℝ) 1) (m : ℕ)
    (z : Tower N (n + m + 1)) :
    |tailExEnergy n r₀ L ε (fun r => exchangeQ (FS r)) hg m z| ≤ 2 := by
  have hρ := tailRoleEnergy_mem_Icc n r₀ L ε m (fun r => exchangeQ (FS r))
    (fun r x => schrodingerHamiltonian_exchangeQ_mem (hS r) (hSS r) x)
    (z : Tower N (n + m) × KTorus).1
  have hw : torusWindow hg (z : Tower N (n + m) × KTorus).2 ∈ Icc (0 : ℝ) 1 := by
    show hg.lift (z : Tower N (n + m) × KTorus).2.1 ∈ Icc (0 : ℝ) 1
    rw [lift_eq_rep]
    exact hg01 _
  show |carrierEnergy 0 (n + m) (z : Tower N (n + m) × KTorus).1
      + tailRoleEnergy n r₀ L ε m (fun r => exchangeQ (FS r)) (z : Tower N (n + m) × KTorus).1
        * torusWindow hg (z : Tower N (n + m) × KTorus).2| ≤ 2
  rw [carrierEnergy_zero, zero_add]
  obtain ⟨h1, h2⟩ := hρ
  obtain ⟨h3, h4⟩ := hw
  exact abs_le.mpr ⟨by nlinarith, by nlinarith⟩

/-- A detector energy that the last records choose is at most `3/32` in size where the newest
pointer's second angle is ready. -/
theorem abs_tailDetEnergy_le (hP : ∀ r, (FP r).IsHermitian) (hPP : ∀ r, FP r * FP r = FP r)
    (m : ℕ) (z : Tower N (n + m + 1))
    (hz : rep (z : Tower N (n + m) × KTorus).2.2 ∈ Ioc (0 : ℝ) (1 / 32)) :
    |tailDetEnergy n r₀ L ε (fun r => binaryB (FP r)) rampF_periodic m z| ≤ 3 / 32 := by
  have hρ := tailRoleEnergy_mem_Icc n r₀ L ε (lo := 2) (hi := 3) m
    (fun r => binaryB (FP r))
    (fun r x => by
      rw [schrodingerHamiltonian_binaryB]
      have h0 := expectation_nonneg_of_idempotent (hP r) (hPP r) x
      have h1 := expectation_le_one_of_idempotent (hP r) (hPP r) x
      constructor <;> linarith)
    (z : Tower N (n + m) × KTorus).1
  have hlift : torusPotential rampF_periodic (z : Tower N (n + m) × KTorus).2
      = rep (z : Tower N (n + m) × KTorus).2.2 := by
    show rampF_periodic.lift (z : Tower N (n + m) × KTorus).2.2 = _
    rw [lift_eq_rep]
    exact rampF_eq_self (by rw [abs_of_pos hz.1]; linarith [hz.2])
  show |carrierEnergy 0 (n + m) (z : Tower N (n + m) × KTorus).1
      + tailRoleEnergy n r₀ L ε m (fun r => binaryB (FP r)) (z : Tower N (n + m) × KTorus).1
        * torusPotential rampF_periodic (z : Tower N (n + m) × KTorus).2| ≤ 3 / 32
  rw [carrierEnergy_zero, zero_add, hlift]
  obtain ⟨h1, h2⟩ := hρ
  obtain ⟨h3, h4⟩ := hz
  exact abs_le.mpr ⟨by nlinarith, by nlinarith⟩

/-! ### The stages -/

/-- **The `n + 1 + 3m` energies** on the arena `Tower N (n + m)`: the `n + 1` detectors of the
selection, then for the chain run `k` the stages `n + 1 + 3k`, `+ 1`, `+ 2` are its detector
and its two exchanges. -/
def stfStage : ∀ m, ℕ → Tower N (n + m) → ℝ
  | 0, i, z => selStage Q n i z
  | m + 1, i, z =>
    if i < n + 1 + 3 * m then stfStage m i (z : Tower N (n + m) × KTorus).1
    else if i = n + 1 + 3 * m then
      tailDetEnergy n r₀ L ε (fun r => binaryB (FP r)) rampF_periodic m z
    else if i = n + 1 + 3 * m + 1 then
      tailExEnergy n r₀ L ε (fun r => exchangeQ (FSy r)) (yesP L ε) m z
    else tailExEnergy n r₀ L ε (fun r => exchangeQ (FSn r)) (noP L ε) m z

theorem stfStage_succ_of_lt (m : ℕ) {i : ℕ} (h : i < n + 1 + 3 * m) :
    stfStage n Q r₀ FP FSy FSn L ε (m + 1) i
      = fun z : Tower N (n + m) × KTorus => stfStage n Q r₀ FP FSy FSn L ε m i z.1 := by
  funext z
  simp [stfStage, h]

theorem stfStage_succ_det (m : ℕ) :
    stfStage n Q r₀ FP FSy FSn L ε (m + 1) (n + 1 + 3 * m)
      = tailDetEnergy n r₀ L ε (fun r => binaryB (FP r)) rampF_periodic m := by
  funext z
  simp [stfStage]

theorem stfStage_succ_yes (m : ℕ) :
    stfStage n Q r₀ FP FSy FSn L ε (m + 1) (n + 1 + 3 * m + 1)
      = tailExEnergy n r₀ L ε (fun r => exchangeQ (FSy r)) (yesP L ε) m := by
  funext z
  simp [stfStage]

theorem stfStage_succ_of_ge (m : ℕ) {i : ℕ} (h : n + 1 + 3 * m + 2 ≤ i) :
    stfStage n Q r₀ FP FSy FSn L ε (m + 1) i
      = tailExEnergy n r₀ L ε (fun r => exchangeQ (FSn r)) (noP L ε) m := by
  funext z
  have h0 : ¬ i < n + 1 + 3 * m := by omega
  have h1 : i ≠ n + 1 + 3 * m := by omega
  have h2 : i ≠ n + 1 + 3 * m + 1 := by omega
  simp [stfStage, h0, h1, h2]

theorem contMDiff_stfStage : ∀ (m i : ℕ),
    ContMDiff 𝓘(ℝ, TModel N (n + m)) 𝓘(ℝ, ℝ) ∞ (stfStage n Q r₀ FP FSy FSn L ε m i)
  | 0, i => contMDiff_selStage Q n i
  | m + 1, i => by
    by_cases h0 : i < n + 1 + 3 * m
    · rw [stfStage_succ_of_lt n Q r₀ FP FSy FSn L ε m h0]
      exact contMDiff_fstEnergy (contMDiff_stfStage m i)
    by_cases h1 : i = n + 1 + 3 * m
    · subst h1
      rw [stfStage_succ_det]
      exact contMDiff_tailDetEnergy n r₀ L ε _ rampF_periodic contDiff_rampF m
    by_cases h2 : i = n + 1 + 3 * m + 1
    · subst h2
      rw [stfStage_succ_yes]
      exact contMDiff_tailExEnergy n r₀ L ε _ (yesP L ε) (contDiff_exchangeCtrl _ _) m
    · rw [stfStage_succ_of_ge n Q r₀ FP FSy FSn L ε m (by omega)]
      exact contMDiff_tailExEnergy n r₀ L ε _ (noP L ε) (contDiff_exchangeCtrlNeg _ _) m

/-- Stage `i` is an exchange: it is after the selection and not the first of its run. -/
def stfLapped (i : ℕ) : Bool := decide (n + 1 ≤ i ∧ (i - (n + 1)) % 3 ≠ 0)

/-- The duration of stage `i`: `π` for an exchange, `L` for a detector. -/
def stfDur (i : ℕ) : ℝ := if stfLapped n i then Real.pi else L

theorem stfDur_of_lapped {i : ℕ} (h : stfLapped n i = true) : stfDur n L i = Real.pi := by
  simp [stfDur, h]

theorem stfDur_of_not_lapped {i : ℕ} (h : stfLapped n i = false) : stfDur n L i = L := by
  simp [stfDur, h]

/-- The stages of the selection and of the earlier chain runs do not see the newest torus. -/
theorem seqStateK_stfStage_fst (m : ℕ) (z : Tower N (n + m + 1)) :
    ∀ j ≤ n + 1 + 3 * m,
      seqStateK (towerForm_isSymplectic N (n + m + 1))
          (contMDiff_stfStage n Q r₀ FP FSy FSn L ε (m + 1)) (stfDur n L) z j
        = ((seqStateK (towerForm_isSymplectic N (n + m))
            (contMDiff_stfStage n Q r₀ FP FSy FSn L ε m) (stfDur n L)
            (z : Tower N (n + m) × KTorus).1 j, (z : Tower N (n + m) × KTorus).2) :
          Tower N (n + m) × KTorus)
  | 0, _ => rfl
  | j + 1, hj => by
    have hjl : j < n + 1 + 3 * m := hj
    have ih := seqStateK_stfStage_fst m z j hjl.le
    show (towerForm_isSymplectic N (n + m + 1)).hamiltonianFlow
        (contMDiff_stfStage n Q r₀ FP FSy FSn L ε (m + 1) j) (stfDur n L j)
        (seqStateK (towerForm_isSymplectic N (n + m + 1))
          (contMDiff_stfStage n Q r₀ FP FSy FSn L ε (m + 1)) (stfDur n L) z j)
      = (((towerForm_isSymplectic N (n + m)).hamiltonianFlow
          (contMDiff_stfStage n Q r₀ FP FSy FSn L ε m j) (stfDur n L j)
          (seqStateK (towerForm_isSymplectic N (n + m))
            (contMDiff_stfStage n Q r₀ FP FSy FSn L ε m) (stfDur n L)
            (z : Tower N (n + m) × KTorus).1 j), (z : Tower N (n + m) × KTorus).2) :
        Tower N (n + m) × KTorus)
    rw [ih, hamiltonianFlow_congr (towerForm_isSymplectic N (n + m + 1))
      (stfStage_succ_of_lt n Q r₀ FP FSy FSn L ε m hjl)
      (contMDiff_stfStage n Q r₀ FP FSy FSn L ε (m + 1) j)
      (contMDiff_fstEnergy (contMDiff_stfStage n Q r₀ FP FSy FSn L ε m j))]
    exact hamiltonianFlow_fstEnergy (towerForm_isSymplectic N (n + m))
      (contMDiff_stfStage n Q r₀ FP FSy FSn L ε m j) (stfDur n L j) _ _

/-- The state of the selection's stages, with the durations of this module. -/
theorem seqStateK_stfStage_zero (z : Tower N n) {i : ℕ} (hi : i ≤ n + 1) :
    seqStateK (towerForm_isSymplectic N (n + 0))
        (contMDiff_stfStage n Q r₀ FP FSy FSn L ε 0) (stfDur n L) z i
      = seqStateK (towerForm_isSymplectic N n) (contMDiff_selStage Q n) (fun _ => L) z i :=
  seqStateK_congr_dur (contMDiff_selStage Q n) z i fun k hk =>
    stfDur_of_not_lapped n L (decide_eq_false (by omega))

/-- ★★ **The stages in order are the selection followed by the chain with fixed energies.** -/
theorem seqStateK_stfStage : ∀ (m : ℕ) (z : Tower N (n + m)),
    seqStateK (towerForm_isSymplectic N (n + m))
        (contMDiff_stfStage n Q r₀ FP FSy FSn L ε m) (stfDur n L) z (n + 1 + 3 * m)
      = fixedAfter n r₀ FP FSy FSn L ε (selectTower Q L n) m z
  | 0, z => by
    have h := seqStateK_stfStage_zero n Q r₀ FP FSy FSn L ε z (i := n + 1) le_rfl
    rw [seqStateK_selStage] at h
    exact h
  | m + 1, z => by
    have ih := seqStateK_stfStage m (z : Tower N (n + m) × KTorus).1
    have hpre := seqStateK_stfStage_fst n Q r₀ FP FSy FSn L ε m z (n + 1 + 3 * m) le_rfl
    show (towerForm_isSymplectic N (n + m + 1)).hamiltonianFlow
        (contMDiff_stfStage n Q r₀ FP FSy FSn L ε (m + 1) (n + 1 + 3 * m + 2))
        (stfDur n L (n + 1 + 3 * m + 2))
        ((towerForm_isSymplectic N (n + m + 1)).hamiltonianFlow
          (contMDiff_stfStage n Q r₀ FP FSy FSn L ε (m + 1) (n + 1 + 3 * m + 1))
          (stfDur n L (n + 1 + 3 * m + 1))
          ((towerForm_isSymplectic N (n + m + 1)).hamiltonianFlow
            (contMDiff_stfStage n Q r₀ FP FSy FSn L ε (m + 1) (n + 1 + 3 * m))
            (stfDur n L (n + 1 + 3 * m))
            (seqStateK (towerForm_isSymplectic N (n + m + 1))
              (contMDiff_stfStage n Q r₀ FP FSy FSn L ε (m + 1)) (stfDur n L) z
              (n + 1 + 3 * m))))
      = tailRun n r₀ FP FSy FSn L ε m
        ((fixedAfter n r₀ FP FSy FSn L ε (selectTower Q L n) m
            (z : Tower N (n + m) × KTorus).1,
          (z : Tower N (n + m) × KTorus).2) : Tower N (n + m) × KTorus)
    rw [hpre, ih, hamiltonianFlow_congr (towerForm_isSymplectic N (n + m + 1))
        (stfStage_succ_of_ge n Q r₀ FP FSy FSn L ε m le_rfl)
        (contMDiff_stfStage n Q r₀ FP FSy FSn L ε (m + 1) (n + 1 + 3 * m + 2))
        (contMDiff_tailExEnergy n r₀ L ε _ (noP L ε) (contDiff_exchangeCtrlNeg _ _) m),
      hamiltonianFlow_congr (towerForm_isSymplectic N (n + m + 1))
        (stfStage_succ_yes n Q r₀ FP FSy FSn L ε m)
        (contMDiff_stfStage n Q r₀ FP FSy FSn L ε (m + 1) (n + 1 + 3 * m + 1))
        (contMDiff_tailExEnergy n r₀ L ε _ (yesP L ε) (contDiff_exchangeCtrl _ _) m),
      hamiltonianFlow_congr (towerForm_isSymplectic N (n + m + 1))
        (stfStage_succ_det n Q r₀ FP FSy FSn L ε m)
        (contMDiff_stfStage n Q r₀ FP FSy FSn L ε (m + 1) (n + 1 + 3 * m))
        (contMDiff_tailDetEnergy n r₀ L ε _ rampF_periodic contDiff_rampF m),
      stfDur_of_lapped n L (i := n + 1 + 3 * m + 2) (decide_eq_true (by omega)),
      stfDur_of_lapped n L (i := n + 1 + 3 * m + 1) (decide_eq_true (by omega)),
      stfDur_of_not_lapped n L (i := n + 1 + 3 * m) (decide_eq_false (by omega))]
    rfl

/-! ### The sizes of the stage energies -/

variable {n Q r₀ FP FSy FSn L ε}

/-- **Every exchange energy is at most `2` in size, everywhere.** -/
theorem abs_stfStage_ex_le (hSy : ∀ r, (FSy r).IsHermitian) (hSyy : ∀ r, FSy r * FSy r = 1)
    (hSn : ∀ r, (FSn r).IsHermitian) (hSnn : ∀ r, FSn r * FSn r = 1) :
    ∀ (m i : ℕ), i < n + 1 + 3 * m → stfLapped n i = true →
      ∀ z : Tower N (n + m), |stfStage n Q r₀ FP FSy FSn L ε m i z| ≤ 2
  | 0, i, hi, hl, _ => by
    have := of_decide_eq_true hl
    omega
  | m + 1, i, hi, hl, z => by
    have hc := of_decide_eq_true hl
    by_cases h1 : i < n + 1 + 3 * m
    · rw [stfStage_succ_of_lt n Q r₀ FP FSy FSn L ε m h1]
      exact abs_stfStage_ex_le hSy hSyy hSn hSnn m i h1 hl _
    by_cases h2 : i = n + 1 + 3 * m + 1
    · subst h2
      rw [stfStage_succ_yes]
      exact abs_tailExEnergy_le n r₀ L ε hSy hSyy (yesP L ε) (exchangeCtrl_mem_Icc _ _) m z
    · rw [stfStage_succ_of_ge n Q r₀ FP FSy FSn L ε m (by omega)]
      exact abs_tailExEnergy_le n r₀ L ε hSn hSnn (noP L ε) (exchangeCtrlNeg_mem_Icc _ _) m z

/-- **Every detector energy is at most `3/32` in size where its stage begins**, when every
pointer's second angle is ready. -/
theorem abs_stfStage_det_le (hQ : Q.IsHermitian) (hQQ : Q * Q = Q)
    (hP : ∀ r, (FP r).IsHermitian) (hPP : ∀ r, FP r * FP r = FP r) :
    ∀ (m : ℕ) (z : Tower N (n + m)), Ready2 (n + m) z → ∀ i < n + 1 + 3 * m,
      stfLapped n i = false →
      |stfStage n Q r₀ FP FSy FSn L ε m i
        (seqStateK (towerForm_isSymplectic N (n + m))
          (contMDiff_stfStage n Q r₀ FP FSy FSn L ε m) (stfDur n L) z i)| ≤ 3 / 32
  | 0, z, hz, i, hi, _ => by
    have hi' : i < n + 1 := by omega
    rw [seqStateK_stfStage_zero n Q r₀ FP FSy FSn L ε z hi'.le]
    exact abs_selStage_le hQ hQQ n z hz i hi'
  | m + 1, z, hz, i, hi, hl => by
    have hc := of_decide_eq_false hl
    by_cases hlt : i < n + 1 + 3 * m
    · rw [seqStateK_stfStage_fst n Q r₀ FP FSy FSn L ε m z i hlt.le,
        stfStage_succ_of_lt n Q r₀ FP FSy FSn L ε m hlt]
      exact abs_stfStage_det_le hQ hQQ hP hPP m _ hz.1 i hlt hl
    · obtain rfl : i = n + 1 + 3 * m := by omega
      rw [seqStateK_stfStage_fst n Q r₀ FP FSy FSn L ε m z (n + 1 + 3 * m) le_rfl,
        stfStage_succ_det]
      exact abs_tailDetEnergy_le n r₀ FP L ε hP hPP m _ hz.2

/-- An appended start is ready when its first part and the appended pointers are. -/
theorem ready2_towerAppend {z : Tower N n} (hz : Ready2 n z) (qs : ℕ → KTorus) :
    ∀ m, (∀ k < m, rep (qs k).2 ∈ Ioc (0 : ℝ) (1 / 32)) →
      Ready2 (n + m) (towerAppend z qs m)
  | 0, _ => hz
  | m + 1, h =>
    ⟨ready2_towerAppend hz qs m fun k hk => h k (Nat.lt_succ_of_lt hk),
      h m (Nat.lt_succ_self m)⟩

/-! ### The selection and the chain as one energy -/

variable (n Q r₀ FP FSy FSn L ε)

/-- **The selection and the chain on two clocks**: the flow, on the arena `Tower N (n + m)`
with an inner clock and an outer clock, of the one energy that puts the `n + 1 + 3m` stages on
the outer clock, the exchanges lapped `l` times on the inner clock. -/
def stfFlow (m l : ℕ) (t : ℝ) :
    (Tower N (n + m) × KTorus) × KTorus → (Tower N (n + m) × KTorus) × KTorus :=
  machineFlow (towerForm_isSymplectic N (n + m)) (n + 1 + 3 * m)
    (contMDiff_stfStage n Q r₀ FP FSy FSn L ε m) (stfDur n L) (stfLapped n) l t

variable {n Q r₀ FP FSy FSn L ε}

/-- ★★★ **The selecting runs followed by the chain with fixed energies are the time-`1` map of
one energy.** From a start whose pointers all have their second angle ready, an inner clock at
`τ₁ = 1/4` and an outer clock at `σ₁ = 0`, with `K = n + 1 + 3m` and the budgets
`|b₀| + 32 π / l < 1/16`, `|β₀| + 6 K L (3/32) < 1/16` and `|β₀| + 6 K l |b₀| < 1/16`: after
the time `1` the arena is where the selecting runs and then the `m` chain runs take it, and
both clocks are exactly where they started. -/
theorem stfFlow_one (hQ : Q.IsHermitian) (hQQ : Q * Q = Q)
    (hP : ∀ r, (FP r).IsHermitian) (hPP : ∀ r, FP r * FP r = FP r)
    (hSy : ∀ r, (FSy r).IsHermitian) (hSyy : ∀ r, FSy r * FSy r = 1)
    (hSn : ∀ r, (FSn r).IsHermitian) (hSnn : ∀ r, FSn r * FSn r = 1) (m : ℕ)
    (z : Tower N (n + m)) (hz : Ready2 (n + m) z) (hL : 0 ≤ L) {l : ℕ} (hl : l ≠ 0)
    {b₀ β₀ : ℝ} (hb : |b₀| + 32 * (Real.pi / l) < 1 / 16)
    (hβ1 : |β₀| + 6 * ((n + 1 + 3 * m : ℕ) : ℝ) * L * (3 / 32) < 1 / 16)
    (hβ2 : |β₀| + 6 * ((n + 1 + 3 * m : ℕ) : ℝ) * l * |b₀| < 1 / 16) :
    stfFlow n Q r₀ FP FSy FSn L ε m l 1
        ((z, (((1 / 4 : ℝ) : AddCircle (1 : ℝ)), (b₀ : AddCircle (1 : ℝ)))),
          (((0 : ℝ) : AddCircle (1 : ℝ)), (β₀ : AddCircle (1 : ℝ))))
      = ((fixedAfter n r₀ FP FSy FSn L ε (selectTower Q L n) m z,
          (((1 / 4 : ℝ) : AddCircle (1 : ℝ)), (b₀ : AddCircle (1 : ℝ)))),
          (((0 : ℝ) : AddCircle (1 : ℝ)), (β₀ : AddCircle (1 : ℝ)))) := by
  have hπl : 0 ≤ Real.pi / l := div_nonneg Real.pi_pos.le (Nat.cast_nonneg l)
  have h := machineFlow_one (towerForm_isSymplectic N (n + m)) (K := n + 1 + 3 * m) (by omega)
    (contMDiff_stfStage n Q r₀ FP FSy FSn L ε m) (d := stfDur n L)
    (lapped := stfLapped n) hl (M := fun _ => 3 / 32) (B := fun _ => 2) z
    (b₀ := b₀) (β₀ := β₀) (by linarith)
    (fun i hi hlp => by
      rw [stfDur_of_not_lapped n L hlp]
      exact ⟨abs_stfStage_det_le hQ hQQ hP hPP m z hz i hi hlp, hβ1, hL⟩)
    (fun i hi hlp => by
      rw [stfDur_of_lapped n L hlp]
      exact ⟨abs_stfStage_ex_le hSy hSyy hSn hSnn m i hi hlp _, by linarith,
        Real.pi_pos.le⟩)
    hβ2
  rw [seqStateK_stfStage] at h
  exact h

end Stages

/-! ### The three-qubit first link -/

section FirstLink

variable {L ε δ : ℝ}

/-- **The first link on two clocks**: the one energy for the selecting runs of "the register
`y` holds `1` and the register `n` holds `0`" followed by `m` chain runs with fixed energies. -/
def firstLinkFlow (L ε : ℝ) (n m l : ℕ) (t : ℝ) :
    (Tower 7 (n + m) × KTorus) × KTorus → (Tower 7 (n + m) × KTorus) × KTorus :=
  stfFlow n (bitProj (regYYes \ regNYes)) (1 : Equiv.Perm (Fin 3)) chainFP chainFSy chainFSn
    L ε m l t

/-- ★★★ **The selection and the chain after it are the time-`1` map of one energy**, on the
arena with `n + m + 1` pointer tori and two clock tori. -/
theorem firstLinkFlow_one (ε : ℝ) (n m : ℕ) (z : Tower 7 (n + m)) (hz : Ready2 (n + m) z)
    (hL : 0 ≤ L) {l : ℕ} (hl : l ≠ 0) {b₀ β₀ : ℝ}
    (hb : |b₀| + 32 * (Real.pi / l) < 1 / 16)
    (hβ1 : |β₀| + 6 * ((n + 1 + 3 * m : ℕ) : ℝ) * L * (3 / 32) < 1 / 16)
    (hβ2 : |β₀| + 6 * ((n + 1 + 3 * m : ℕ) : ℝ) * l * |b₀| < 1 / 16) :
    firstLinkFlow L ε n m l 1
        ((z, (((1 / 4 : ℝ) : AddCircle (1 : ℝ)), (b₀ : AddCircle (1 : ℝ)))),
          (((0 : ℝ) : AddCircle (1 : ℝ)), (β₀ : AddCircle (1 : ℝ))))
      = ((selectThenFixedChain L ε n m z,
          (((1 / 4 : ℝ) : AddCircle (1 : ℝ)), (b₀ : AddCircle (1 : ℝ)))),
          (((0 : ℝ) : AddCircle (1 : ℝ)), (β₀ : AddCircle (1 : ℝ)))) :=
  stfFlow_one (bitProj_isHermitian _) (bitProj_mul_self _) chainFP_isHermitian
    (fun _ => bitProj_mul_self _) chainFSy_isHermitian
    (fun _ => permMatrix_mul_self (factorSwap_factorSwap _ _)) chainFSn_isHermitian
    (fun _ => permMatrix_mul_self (factorSwap_factorSwap _ _)) m z hz hL hl hb hβ1 hβ2

/-- ★★★ **The first link as one energy, with the repeat bound.** Take a selected start whose
carrier has weight at least `1 − δ` on "the register `y` holds `1` and the register `n` holds
`0`" and whose `m` chain runs are all outside their corridors, and clocks within the budgets.
Then the time-`1` map of the one energy takes the arena to a point whose carrier is the
chain's carrier, both clocks are exactly where they started, and the repeat of the next
measurement contradicts its first outcome on a fraction at most `δ` of the ready pointers. -/
theorem firstLinkFlow_one_repeat (hL0 : 0 < L) (hL : L < 1 / 8) (hε0 : 0 < ε) (hε : ε < L)
    (n m : ℕ) (z : Tower 7 n) (qs : ℕ → KTorus)
    (hw : towerAppend z qs m ∈ selectedOutside L ε n m
      {x | 1 - δ ≤ expectation (bitProj (regYYes \ regNYes)) x})
    {l : ℕ} (hl : l ≠ 0) {b₀ β₀ : ℝ} (hb : |b₀| + 32 * (Real.pi / l) < 1 / 16)
    (hβ1 : |β₀| + 6 * ((n + 1 + 3 * m : ℕ) : ℝ) * L * (3 / 32) < 1 / 16)
    (hβ2 : |β₀| + 6 * ((n + 1 + 3 * m : ℕ) : ℝ) * l * |b₀| < 1 / 16) :
    firstLinkFlow L ε n m l 1
        ((towerAppend z qs m, (((1 / 4 : ℝ) : AddCircle (1 : ℝ)), (b₀ : AddCircle (1 : ℝ)))),
          (((0 : ℝ) : AddCircle (1 : ℝ)), (β₀ : AddCircle (1 : ℝ))))
      = ((selectThenFixedChain L ε n m (towerAppend z qs m),
          (((1 / 4 : ℝ) : AddCircle (1 : ℝ)), (b₀ : AddCircle (1 : ℝ)))),
          (((0 : ℝ) : AddCircle (1 : ℝ)), (β₀ : AddCircle (1 : ℝ))))
    ∧ towerCarrier 7 (n + m) (selectThenFixedChain L ε n m (towerAppend z qs m))
      = (chainStates L ε ((1 : Equiv.Perm (Fin 3)),
          towerCarrier 7 n (selectTower (bitProj (regYYes \ regNYes)) L n z)) qs m).2
    ∧ ChainRepeatBound L ε δ (chainStates L ε ((1 : Equiv.Perm (Fin 3)),
        towerCarrier 7 n (selectTower (bitProj (regYYes \ regNYes)) L n z)) qs m) := by
  have hrep := selectedOutside_fixed_repeat hL0 hL hε0 hε n m z qs hw
  obtain ⟨hsel, b, hb'⟩ := hw
  rw [towerRestrict_towerAppend] at hsel hb'
  have hf : (fun j : Fin m => towerPointers 7 (n + m) (towerAppend z qs m)
      ⟨n + 1 + j, by omega⟩) = fun j : Fin m => qs j :=
    funext fun j => towerPointers_towerAppend z qs m j j.2
  rw [hf] at hb'
  have hst := chainHistory_states m _ qs b hb'
  have hz : Ready2 n z := ready2_of_pointers n z fun i => (hsel.2 i).1.2
  have hready : Ready2 (n + m) (towerAppend z qs m) :=
    ready2_towerAppend hz qs m fun k hk =>
      ((mem_chainBranch_iff _ _ _).1 (hst ⟨k, hk⟩)).1.2
  exact ⟨firstLinkFlow_one ε n m _ hready hL0.le hl hb hβ1 hβ2, hrep⟩

end FirstLink

end CSD.RecordLayer

end
