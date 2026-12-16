/-
Copyright (c) 2026 Zayn Blore. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zayn Blore
-/
module

public import CsdLean4.RecordLayer.ClockedChain
public import CsdLean4.RecordLayer.SelectingTowerVolume

/-!
# RecordLayer/ClockedSelection: the selecting runs as one energy

**TERM-SCOPE(Hamiltonian)** — this module uses the *restricted* sense of "Hamiltonian";
`specs/TERMS.md` records what is backed and what is not.

**Category:** 7-SigmaLayer (dynamical measurement). The author's programme of 2026-12-13
("Physical origin of quantum measurement"), Task 5, the first link. BACKLOG #445.

`SelectingTower.lean` gives the `n + 1` selecting runs on the arena with `n + 1` tori as
`n + 1` flows in sequence, switched from outside. Here the switching is inside: the selecting
runs are the time-`1` map of one energy that does not depend on time, on the arena with one
more torus, a clock.

* `selStage` lists the `n + 1` energies: stage `k` is the detector of `Q` coupled to the torus
  `k`. Their flows in order, each for the duration `L`, are the selecting runs
  (`seqStateK_selStage`).
* Every one of them is at most `3/32` in size where its stage begins, when every pointer's
  second angle is ready (`abs_selStage_le`).
* So `seqFlowK_one` applies: the time-`1` map of the one energy is the selecting runs, and the
  clock is back exactly where it started (`selectFlow_one`).
* From a selected start, the time-`1` map of the one energy leaves a record of `Yes` on every
  torus (`selectFlow_one_selected`).

## Main results

* `selStage`, `contMDiff_selStage`, `seqStateK_selStage_fst`, ★★ `seqStateK_selStage`.
* `abs_towerDetEnergy_le`, `abs_selStage_le`, `ready2_of_pointers`.
* `selectFlow`, ★★★ `selectFlow_one`, ★★★ `selectFlow_one_selected`.

## Exact scope

* **The time-`1` map.** In the next lap of the clock the selecting runs act again; by
  `tower_ae_eq_of_eventually_eq` no energy of the arena could stop them for good.
* **Budget.** `|b₀| + 6 (n + 1) L (3/32) < 1/16` for the clock. So `L` must be below
  `1 / (9 (n + 1))`: the duration of the detector shrinks as the number of selecting runs
  grows. Lapping the detectors on a second clock, as `LappedChain.lean` does for the chain, is
  not done here.
* **Every pointer's second angle is ready**, `θ₂ ∈ (0, 1/32]`. A selected start has this.
* The clock's start is given by a real lift `b₀` of its angle. The starts that meet the budget
  have positive volume; that volume is not computed.
* The chain after the selection is put on clocks with it in
  `RecordLayer/ClockedFirstLink.lean`.
* The detector's calibration (UA-24) is not used in `selectFlow_one`. The weight is not
  derived.

## References

`RecordLayer/ClockedSequence.lean` (`seqStateK`, `seqFlowK`, `seqFlowK_one`);
`RecordLayer/ClockedChain.lean` (`Ready2`, `carrierEnergy_zero`, the model `chainFlow_one`);
`RecordLayer/SelectingTower.lean` (`selectTower`, `selectTower_records_iff`);
`RecordLayer/SelectingTowerVolume.lean` (`selectedTower`); `RecordLayer/ClockedDetector.lean`
(`detectorEnergy_bounds`); `LF4/PointerTower.lean` (`Tower`, `towerCoupledEnergy`,
`hamiltonianFlow_fstEnergy`); `RecordLayer/LapCounter.lean` (`tower_ae_eq_of_eventually_eq`);
`specs/unified-record-spacetime-plan.md` (UA-24); `specs/BACKLOG.md` #445;
`specs/future-work.md`.
-/

@[expose] public section

noncomputable section

open Projectivization MeasureTheory Set Filter CSD.LF4 DifferentialForm
open scoped Manifold ContDiff LinearAlgebra.Projectivization Matrix.Norms.L2Operator Topology
open scoped Matrix ENNReal

namespace CSD.RecordLayer

section Selection

variable {N : ℕ} (Q : Matrix (Fin (N + 1)) (Fin (N + 1)) ℂ) (L : ℝ)

/-! ### The stages of the selection -/

/-- **The `n + 1` energies of the selecting runs**, on the arena with `n + 1` tori: stage `k`
is the detector of `Q` coupled to the torus `k`. -/
def selStage : ∀ n, ℕ → Tower N n → ℝ
  | 0, _, z => coupledEnergy 0 (binaryB Q) rampF_periodic (z : KSigma (N + 1))
  | n + 1, i, z =>
    if i < n + 1 then selStage n i (z : Tower N n × KTorus).1
    else towerCoupledEnergy 0 (binaryB Q) rampF_periodic n z

theorem selStage_zero (i : ℕ) :
    selStage Q 0 i = (coupledEnergy 0 (binaryB Q) rampF_periodic : KSigma (N + 1) → ℝ) := by
  funext z
  rfl

theorem selStage_succ_of_lt (n : ℕ) {i : ℕ} (h : i < n + 1) :
    selStage Q (n + 1) i = fun z : Tower N n × KTorus => selStage Q n i z.1 := by
  funext z
  simp [selStage, h]

theorem selStage_succ_of_ge (n : ℕ) {i : ℕ} (h : n + 1 ≤ i) :
    selStage Q (n + 1) i = towerCoupledEnergy 0 (binaryB Q) rampF_periodic n := by
  funext z
  simp [selStage, Nat.not_lt.2 h]

theorem contMDiff_selStage : ∀ (n i : ℕ),
    ContMDiff 𝓘(ℝ, TModel N n) 𝓘(ℝ, ℝ) ∞ (selStage Q n i)
  | 0, i => by
    rw [selStage_zero]
    exact contMDiff_coupledEnergy 0 _ rampF_periodic contDiff_rampF
  | n + 1, i => by
    by_cases h : i < n + 1
    · rw [selStage_succ_of_lt Q n h]
      exact contMDiff_fstEnergy (contMDiff_selStage n i)
    · rw [selStage_succ_of_ge Q n (Nat.not_lt.1 h)]
      exact contMDiff_towerCoupledEnergy 0 _ rampF_periodic contDiff_rampF n

/-- The stages of the earlier runs do not see the newest torus. -/
theorem seqStateK_selStage_fst (n : ℕ) (z : Tower N (n + 1)) :
    ∀ j ≤ n + 1,
      seqStateK (towerForm_isSymplectic N (n + 1)) (contMDiff_selStage Q (n + 1))
          (fun _ => L) z j
        = ((seqStateK (towerForm_isSymplectic N n) (contMDiff_selStage Q n)
            (fun _ => L) (z : Tower N n × KTorus).1 j, (z : Tower N n × KTorus).2) :
          Tower N n × KTorus)
  | 0, _ => rfl
  | j + 1, hj => by
    have hjl : j < n + 1 := hj
    have ih := seqStateK_selStage_fst n z j hjl.le
    show (towerForm_isSymplectic N (n + 1)).hamiltonianFlow
        (contMDiff_selStage Q (n + 1) j) L
        (seqStateK (towerForm_isSymplectic N (n + 1)) (contMDiff_selStage Q (n + 1))
          (fun _ => L) z j)
      = (((towerForm_isSymplectic N n).hamiltonianFlow (contMDiff_selStage Q n j) L
          (seqStateK (towerForm_isSymplectic N n) (contMDiff_selStage Q n)
            (fun _ => L) (z : Tower N n × KTorus).1 j), (z : Tower N n × KTorus).2) :
        Tower N n × KTorus)
    rw [ih, hamiltonianFlow_congr (towerForm_isSymplectic N (n + 1))
      (selStage_succ_of_lt Q n hjl) (contMDiff_selStage Q (n + 1) j)
      (contMDiff_fstEnergy (contMDiff_selStage Q n j))]
    exact hamiltonianFlow_fstEnergy (towerForm_isSymplectic N n)
      (contMDiff_selStage Q n j) L _ _

/-- ★★ **The stages in order are the selecting runs.** -/
theorem seqStateK_selStage : ∀ (n : ℕ) (z : Tower N n),
    seqStateK (towerForm_isSymplectic N n) (contMDiff_selStage Q n) (fun _ => L) z (n + 1)
      = selectTower Q L n z
  | 0, z => by
    show (towerForm_isSymplectic N 0).hamiltonianFlow (contMDiff_selStage Q 0 0) L z
      = binaryFlow Q rampF_periodic contDiff_rampF L z
    rw [hamiltonianFlow_congr (towerForm_isSymplectic N 0) (selStage_zero Q 0)
      (contMDiff_selStage Q 0 0)
      (contMDiff_coupledEnergy 0 _ rampF_periodic contDiff_rampF)]
    rfl
  | n + 1, z => by
    have ih := seqStateK_selStage n (z : Tower N n × KTorus).1
    have hpre := seqStateK_selStage_fst Q L n z (n + 1) le_rfl
    show (towerForm_isSymplectic N (n + 1)).hamiltonianFlow
        (contMDiff_selStage Q (n + 1) (n + 1)) L
        (seqStateK (towerForm_isSymplectic N (n + 1)) (contMDiff_selStage Q (n + 1))
          (fun _ => L) z (n + 1))
      = towerDetector Q n L
        ((selectTower Q L n (z : Tower N n × KTorus).1, (z : Tower N n × KTorus).2) :
          Tower N n × KTorus)
    rw [hpre, ih, hamiltonianFlow_congr (towerForm_isSymplectic N (n + 1))
      (selStage_succ_of_ge Q n le_rfl) (contMDiff_selStage Q (n + 1) (n + 1))
      (contMDiff_towerCoupledEnergy 0 _ rampF_periodic contDiff_rampF n)]
    rfl

/-! ### The sizes of the stage energies -/

variable {Q L}

/-- The detector coupled to the newest torus is at most `3/32` in size where that torus's
second angle is ready. -/
theorem abs_towerDetEnergy_le (hQ : Q.IsHermitian) (hQQ : Q * Q = Q) (n : ℕ)
    (z : Tower N (n + 1)) (hz : rep (z : Tower N n × KTorus).2.2 ∈ Ioc (0 : ℝ) (1 / 32)) :
    |towerCoupledEnergy 0 (binaryB Q) rampF_periodic n z| ≤ 3 / 32 := by
  have hρ : carrierEnergy (binaryB Q) n (z : Tower N n × KTorus).1 ∈ Icc (2 : ℝ) 3 := by
    show schrodingerHamiltonian (binaryB Q) (towerCarrier N n (z : Tower N n × KTorus).1)
      ∈ Icc (2 : ℝ) 3
    rw [schrodingerHamiltonian_binaryB]
    have h0 := expectation_nonneg_of_idempotent hQ hQQ
      (towerCarrier N n (z : Tower N n × KTorus).1)
    have h1 := expectation_le_one_of_idempotent hQ hQQ
      (towerCarrier N n (z : Tower N n × KTorus).1)
    constructor <;> linarith
  have hlift : torusPotential rampF_periodic (z : Tower N n × KTorus).2
      = rep (z : Tower N n × KTorus).2.2 := by
    show rampF_periodic.lift (z : Tower N n × KTorus).2.2 = _
    rw [lift_eq_rep]
    exact rampF_eq_self (by rw [abs_of_pos hz.1]; linarith [hz.2])
  show |carrierEnergy 0 n (z : Tower N n × KTorus).1
      + carrierEnergy (binaryB Q) n (z : Tower N n × KTorus).1
        * torusPotential rampF_periodic (z : Tower N n × KTorus).2| ≤ 3 / 32
  rw [carrierEnergy_zero, zero_add, hlift]
  obtain ⟨h1, h2⟩ := hρ
  obtain ⟨h3, h4⟩ := hz
  exact abs_le.mpr ⟨by nlinarith, by nlinarith⟩

/-- **Every energy of the selection is at most `3/32` in size where its stage begins**, when
every pointer's second angle is ready. -/
theorem abs_selStage_le (hQ : Q.IsHermitian) (hQQ : Q * Q = Q) :
    ∀ (n : ℕ) (z : Tower N n), Ready2 n z → ∀ i < n + 1,
      |selStage Q n i
        (seqStateK (towerForm_isSymplectic N n) (contMDiff_selStage Q n) (fun _ => L) z i)|
        ≤ 3 / 32
  | 0, z, hz, i, hi => by
    obtain rfl : i = 0 := by omega
    obtain ⟨h0, h1⟩ := detectorEnergy_bounds hQ hQQ (z : KSigma (N + 1)).1
      (θ := (z : KSigma (N + 1)).2) hz
    show |selStage Q 0 0 z| ≤ 3 / 32
    rw [selStage_zero]
    have h0' : 0 ≤ coupledEnergy 0 (binaryB Q) rampF_periodic (z : KSigma (N + 1)) := h0
    exact abs_le.mpr ⟨by linarith, h1⟩
  | n + 1, z, hz, i, hi => by
    by_cases hlt : i < n + 1
    · rw [seqStateK_selStage_fst Q L n z i hlt.le, selStage_succ_of_lt Q n hlt]
      exact abs_selStage_le hQ hQQ n _ hz.1 i hlt
    · obtain rfl : i = n + 1 := by omega
      rw [seqStateK_selStage_fst Q L n z (n + 1) le_rfl, selStage_succ_of_ge Q n le_rfl]
      exact abs_towerDetEnergy_le hQ hQQ n _ hz.2

/-- If every pointer's second angle is ready, the start is ready. -/
theorem ready2_of_pointers : ∀ (n : ℕ) (z : Tower N n),
    (∀ i, rep (towerPointers N n z i).2 ∈ Ioc (0 : ℝ) (1 / 32)) → Ready2 n z
  | 0, _, h => h 0
  | n + 1, z, h => by
    obtain ⟨s, ψ⟩ : Tower N n × KTorus := z
    refine ⟨ready2_of_pointers n s fun i => ?_, ?_⟩
    · have hi := h i.castSucc
      rw [towerPointers_succ_castSucc] at hi
      exact hi
    · have hl := h (Fin.last (n + 1))
      rw [towerPointers_succ_last] at hl
      exact hl

/-! ### The selection as one energy -/

variable (Q L)

/-- **The selecting runs on a clock**: the flow, on the arena with `n + 1` tori and one clock
torus, of the one energy that puts the `n + 1` detectors on the clock. -/
def selectFlow (n : ℕ) (t : ℝ) : Tower N n × KTorus → Tower N n × KTorus :=
  seqFlowK (towerForm_isSymplectic N n) (n + 1) (contMDiff_selStage Q n) (fun _ => L) t

variable {Q L}

/-- ★★★ **The `n + 1` selecting runs are the time-`1` map of one energy.** From a start whose
pointers all have their second angle ready and a clock at `τ₁ = 0`, with the budget
`|b₀| + 6 (n + 1) L (3/32) < 1/16`: after the time `1` the arena is where the selecting runs
take it, and the clock is exactly where it started. -/
theorem selectFlow_one (hQ : Q.IsHermitian) (hQQ : Q * Q = Q) (n : ℕ) (z : Tower N n)
    (hz : Ready2 n z) (hL : 0 ≤ L) {b₀ : ℝ}
    (hb : |b₀| + 6 * ((n + 1 : ℕ) : ℝ) * L * (3 / 32) < 1 / 16) :
    selectFlow Q L n 1 (z, (((0 : ℝ) : AddCircle (1 : ℝ)), (b₀ : AddCircle (1 : ℝ))))
      = (selectTower Q L n z, (((0 : ℝ) : AddCircle (1 : ℝ)), (b₀ : AddCircle (1 : ℝ)))) := by
  have h := seqFlowK_one (towerForm_isSymplectic N n) (K := n + 1) (Nat.succ_pos n)
    (contMDiff_selStage Q n) (L := fun _ => L) (M := fun _ => 3 / 32) z (b₀ := b₀)
    (fun _ _ => hL) (fun i hi => abs_selStage_le hQ hQQ n z hz i hi) (fun _ _ => hb)
  rw [seqStateK_selStage] at h
  exact h

/-- ★★★ **From a selected start, the time-`1` map of the one energy writes `Yes` on every
torus.** The arena ends where the selecting runs take it, every torus holds a record of `Yes`,
and the clock is exactly where it started. -/
theorem selectFlow_one_selected (hQ : Q.IsHermitian) (hQQ : Q * Q = Q) (hL0 : 0 < L)
    (hL : L < 1 / 4) (n : ℕ) (D : Set (CPN (N + 1))) (z : Tower N n)
    (hz : z ∈ selectedTower Q L n D) {b₀ : ℝ}
    (hb : |b₀| + 6 * ((n + 1 : ℕ) : ℝ) * L * (3 / 32) < 1 / 16) :
    selectFlow Q L n 1 (z, (((0 : ℝ) : AddCircle (1 : ℝ)), (b₀ : AddCircle (1 : ℝ))))
        = (selectTower Q L n z, (((0 : ℝ) : AddCircle (1 : ℝ)), (b₀ : AddCircle (1 : ℝ))))
      ∧ ∀ i, rep (towerPointers N n (selectTower Q L n z) i).1 ∈ Ioc (3 * L) (4 * L) := by
  have hrec := (selectTower_records_iff hQ hQQ hL0 hL n z).2 hz.2
  refine ⟨selectFlow_one hQ hQQ n z (ready2_of_pointers n z fun i => ?_) hL0.le hb,
    fun i => (hrec i).2⟩
  exact (hrec i).1.2

end Selection

end CSD.RecordLayer

end
