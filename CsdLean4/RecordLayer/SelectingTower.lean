/-
Copyright (c) 2026 Zayn Blore. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zayn Blore
-/
module

public import CsdLean4.RecordLayer.TowerChain
public import CsdLean4.RecordLayer.RecordSelectedChain
public import CsdLean4.LF4.TowerVolume

/-!
# RecordLayer/SelectingTower: the selecting runs as one composition of flows on one arena

**TERM-SCOPE(Hamiltonian)** — this module uses the *restricted* sense of "Hamiltonian";
`specs/TERMS.md` records what is backed and what is not.

**Category:** 7-SigmaLayer (dynamical measurement). The author's programme of 2026-12-13
("Physical origin of quantum measurement"), Task 5, the first link. BACKLOG #445.

`RecordSelectedRegister.lean` selects a carrier by `n` records of `Yes` and counts the runs as
`n` independent ready pointers against one carrier. Here the runs are composed on the one arena
`Tower N n` of `LF4/PointerTower.lean`: the carrier and `n + 1` pointer tori. Run `k` is the
flow of the detector of `Q` coupled to the torus `k` only (`selectTower`). Each run moves the
carrier, and the next run reads the carrier that the earlier runs left.

Three things are proved.

* The composed runs are a finite composition of Hamiltonian flows of the one arena, and
  preserve its symplectic volume.
* They keep the carrier's weight `⟨Q⟩`.
* A start has every torus ready and ends with a record of `Yes` on every torus exactly when
  every torus started in the `Yes` set of the starting carrier. This is the condition that
  defines `allYesStarts`. So counting the runs as independent pointers against the starting
  carrier gives the right set of starts.

## Main results

* `towerDetector_apply`, `selectTower`, `selectTower_succ`.
* ★★ `isFlowComposite_selectTower`, `measurePreserving_selectTower`.
* ★★ `expectation_towerCarrier_selectTower` — the weight `⟨Q⟩` of the carrier is kept.
* ★★★ `selectTower_records_iff` — all tori ready and all records `Yes` at the end, if and only
  if every torus started in the `Yes` set of the starting carrier.
* ★★ `towerCarrier_selectTower_mem_chainGood` — for the system with two registers, a start
  whose carrier has weight at least `1 − δ` on "`y` holds `1` and `n` holds `0`" ends on a
  carrier that is good for the chain.

## Exact scope

* The detectors are switched from outside, one after the other: `n + 1` flows in sequence, not
  one energy.
* No volume of the selected starts is computed on this arena. The volume in
  `RecordSelectedRegister.lean` is for the product of `μ_FS` and the pointers' Haar volumes;
  it is not restated here for the symplectic volume of `Tower N n`.
* The chain that follows the selection is not composed with it on one arena here.
* The detector's calibration (UA-24) is assumed. The weight is not derived.

## References

`LF4/PointerTower.lean` (`Tower`, `towerPointers`, `towerCarrier`, `IsFlowComposite`,
`hamiltonianFlow_towerCoupled`); `LF4/TowerVolume.lean`
(`IsFlowComposite.measurePreserving_towerVolume`); `RecordLayer/TowerChain.lean`
(`towerDetector`); `RecordLayer/HamiltonianBinaryMeasurement.lean` (`binaryFlow`,
`expectation_binaryFlow`); `RecordLayer/RecordSelectedRegister.lean` (`allYesStarts`);
`RecordLayer/RecordSelectedChain.lean` (`chainGoodCarriers`);
`specs/unified-record-spacetime-plan.md` (UA-24); `specs/BACKLOG.md` #445; `specs/future-work.md`.
-/

@[expose] public section

noncomputable section

open Projectivization MeasureTheory Set Filter CSD.LF4 DifferentialForm
open scoped Manifold ContDiff LinearAlgebra.Projectivization Matrix.Norms.L2Operator Topology
open scoped Matrix ENNReal

namespace CSD.RecordLayer

section General

variable {N : ℕ} {Q : Matrix (Fin (N + 1)) (Fin (N + 1)) ℂ} {L : ℝ}

/-- The detector coupled to the newest torus is the detector of the arena with one torus on the
carrier and that torus. Every other torus is left alone. -/
theorem towerDetector_apply (hQ : Q.IsHermitian) (L : ℝ) (n : ℕ) (s : Tower N n) (ψ : KTorus) :
    towerDetector Q n L ((s, ψ) : Tower N n × KTorus)
      = ((setCarrier N n
            (binaryFlow Q rampF_periodic contDiff_rampF L (towerCarrier N n s, ψ)).1 s,
          (binaryFlow Q rampF_periodic contDiff_rampF L (towerCarrier N n s, ψ)).2) :
          Tower N n × KTorus) := by
  unfold towerDetector
  rw [hamiltonianFlow_towerCoupled Matrix.isHermitian_zero (binaryB_isHermitian hQ)
    rampF_periodic contDiff_rampF L n s ψ]
  rfl

/-- **The selecting runs on the arena with `n + 1` tori**: run `k` is the detector of `Q`
coupled to the torus `k`, for the time `L`. -/
def selectTower (Q : Matrix (Fin (N + 1)) (Fin (N + 1)) ℂ) (L : ℝ) : ∀ n, Tower N n → Tower N n
  | 0 => binaryFlow Q rampF_periodic contDiff_rampF L
  | n + 1 => fun z =>
    towerDetector Q n L
      ((selectTower Q L n (z : Tower N n × KTorus).1, (z : Tower N n × KTorus).2) :
        Tower N n × KTorus)

/-- The last selecting run acts on the carrier that the earlier runs left and on the newest
torus, and moves no older torus. -/
theorem selectTower_succ (hQ : Q.IsHermitian) (L : ℝ) (n : ℕ) (s : Tower N n) (ψ : KTorus) :
    selectTower Q L (n + 1) ((s, ψ) : Tower N n × KTorus)
      = ((setCarrier N n (binaryFlow Q rampF_periodic contDiff_rampF L
            (towerCarrier N n (selectTower Q L n s), ψ)).1 (selectTower Q L n s),
          (binaryFlow Q rampF_periodic contDiff_rampF L
            (towerCarrier N n (selectTower Q L n s), ψ)).2) : Tower N n × KTorus) :=
  towerDetector_apply hQ L n (selectTower Q L n s) ψ

/-- ★★ **The selecting runs are a finite composition of Hamiltonian flows of the one arena.** -/
theorem isFlowComposite_selectTower (Q : Matrix (Fin (N + 1)) (Fin (N + 1)) ℂ) (L : ℝ) :
    ∀ n, IsFlowComposite (towerForm_isSymplectic N n) (selectTower Q L n)
  | 0 => by
    have h := IsFlowComposite.flow (hβ := arenaForm_isSymplectic N)
      (contMDiff_coupledEnergy 0 (binaryB Q) rampF_periodic contDiff_rampF) L
      IsFlowComposite.id
    exact h
  | n + 1 => by
    have hrun : IsFlowComposite (towerForm_isSymplectic N (n + 1)) (towerDetector Q n L) := by
      have h := IsFlowComposite.flow (hβ := towerForm_isSymplectic N (n + 1))
        (contMDiff_towerCoupledEnergy 0 (binaryB Q) rampF_periodic contDiff_rampF n) L
        IsFlowComposite.id
      exact h
    have hlift : IsFlowComposite (towerForm_isSymplectic N (n + 1))
        (Prod.map (selectTower Q L n) (id : KTorus → KTorus)) :=
      (isFlowComposite_selectTower Q L n).prodMap
    exact hrun.comp hlift

/-- The selecting runs preserve the symplectic volume of the arena with `n + 1` tori. -/
theorem measurePreserving_selectTower (Q : Matrix (Fin (N + 1)) (Fin (N + 1)) ℂ) (L : ℝ)
    (n : ℕ) : MeasurePreserving (selectTower Q L n) (towerVolume N n) (towerVolume N n) :=
  (isFlowComposite_selectTower Q L n).measurePreserving_towerVolume

/-- ★★ **The selecting runs keep the carrier's weight `⟨Q⟩`.** -/
theorem expectation_towerCarrier_selectTower (hQ : Q.IsHermitian) (L : ℝ) :
    ∀ (n : ℕ) (z : Tower N n),
      expectation Q (towerCarrier N n (selectTower Q L n z))
        = expectation Q (towerCarrier N n z)
  | 0, z => expectation_binaryFlow hQ rampF_periodic contDiff_rampF L
      (z : KSigma (N + 1)).1 (z : KSigma (N + 1)).2
  | n + 1, z => by
    obtain ⟨s, ψ⟩ : Tower N n × KTorus := z
    rw [selectTower_succ hQ]
    show expectation Q (towerCarrier N n (setCarrier N n _ _)) = expectation Q (towerCarrier N n s)
    rw [towerCarrier_setCarrier, expectation_binaryFlow hQ,
      expectation_towerCarrier_selectTower hQ L n s]

/-- The `Yes` set of the detector depends on the carrier only through its weight `⟨Q⟩`. -/
theorem binaryYesSet_congr (hQ : Q.IsHermitian) (hQQ : Q * Q = Q) (hL0 : 0 < L)
    (hL : L < 1 / 4) {x y : CPN (N + 1)} (h : expectation Q x = expectation Q y) :
    binaryYesSet Q L x = binaryYesSet Q L y := by
  rw [binaryYesSet_eq hQ hQQ hL0 hL, binaryYesSet_eq hQ hQQ hL0 hL, h]

theorem towerPointers_succ_castSucc (n : ℕ) (s : Tower N n) (ψ : KTorus) (i : Fin (n + 1)) :
    towerPointers N (n + 1) ((s, ψ) : Tower N n × KTorus) i.castSucc = towerPointers N n s i :=
  Fin.snoc_castSucc (α := fun _ => KTorus) _ _ i

theorem towerPointers_succ_last (n : ℕ) (s : Tower N n) (ψ : KTorus) :
    towerPointers N (n + 1) ((s, ψ) : Tower N n × KTorus) (Fin.last (n + 1)) = ψ :=
  Fin.snoc_last (α := fun _ => KTorus) _ _

theorem towerPointers_selectTower_castSucc (hQ : Q.IsHermitian) (L : ℝ) (n : ℕ) (s : Tower N n)
    (ψ : KTorus) (i : Fin (n + 1)) :
    towerPointers N (n + 1) (selectTower Q L (n + 1) ((s, ψ) : Tower N n × KTorus)) i.castSucc
      = towerPointers N n (selectTower Q L n s) i := by
  rw [selectTower_succ hQ, towerPointers_succ_castSucc, towerPointers_setCarrier]

theorem towerPointers_selectTower_last (hQ : Q.IsHermitian) (L : ℝ) (n : ℕ) (s : Tower N n)
    (ψ : KTorus) :
    towerPointers N (n + 1) (selectTower Q L (n + 1) ((s, ψ) : Tower N n × KTorus))
        (Fin.last (n + 1))
      = (binaryFlow Q rampF_periodic contDiff_rampF L
          (towerCarrier N n (selectTower Q L n s), ψ)).2 := by
  rw [selectTower_succ hQ, towerPointers_succ_last]

/-- ★★★ **The records of the composed selecting runs.** A start of the arena with `n + 1` tori
has every torus ready and ends, after the `n + 1` runs, with a record of `Yes` on every torus,
if and only if every torus started in the `Yes` set of the starting carrier. -/
theorem selectTower_records_iff (hQ : Q.IsHermitian) (hQQ : Q * Q = Q) (hL0 : 0 < L)
    (hL : L < 1 / 4) : ∀ (n : ℕ) (z : Tower N n),
    (∀ i, towerPointers N n z i ∈ binaryReady L
        ∧ rep (towerPointers N n (selectTower Q L n z) i).1 ∈ Ioc (3 * L) (4 * L))
      ↔ ∀ i, towerPointers N n z i ∈ binaryYesSet Q L (towerCarrier N n z)
  | 0, _ => Iff.rfl
  | n + 1, z => by
    obtain ⟨s, ψ⟩ : Tower N n × KTorus := z
    have ih := selectTower_records_iff hQ hQQ hL0 hL n s
    have hY : binaryYesSet Q L (towerCarrier N n (selectTower Q L n s))
        = binaryYesSet Q L (towerCarrier N n s) :=
      binaryYesSet_congr hQ hQQ hL0 hL (expectation_towerCarrier_selectTower hQ L n s)
    refine ⟨fun h i => ?_, fun h i => ?_⟩
    · show towerPointers N (n + 1) ((s, ψ) : Tower N n × KTorus) i
        ∈ binaryYesSet Q L (towerCarrier N n s)
      refine Fin.lastCases ?_ (fun j => ?_) i
      · have h' := h (Fin.last (n + 1))
        rw [towerPointers_selectTower_last hQ, towerPointers_succ_last] at h'
        rw [towerPointers_succ_last, ← hY]
        exact h'
      · rw [towerPointers_succ_castSucc]
        refine ih.1 (fun k => ?_) j
        have h' := h k.castSucc
        rw [towerPointers_selectTower_castSucc hQ, towerPointers_succ_castSucc] at h'
        exact h'
    · have h' : ∀ k, towerPointers N (n + 1) ((s, ψ) : Tower N n × KTorus) k
          ∈ binaryYesSet Q L (towerCarrier N n s) := h
      refine Fin.lastCases ?_ (fun j => ?_) i
      · have hl := h' (Fin.last (n + 1))
        rw [towerPointers_succ_last, ← hY] at hl
        rw [towerPointers_selectTower_last hQ, towerPointers_succ_last]
        exact hl
      · rw [towerPointers_selectTower_castSucc hQ, towerPointers_succ_castSucc]
        refine ih.2 (fun k => ?_) j
        have hk := h' k.castSucc
        rw [towerPointers_succ_castSucc] at hk
        exact hk

end General

section ThreeQubit

variable {L ε δ : ℝ}

/-- ★★ **The carrier that the selecting runs leave is good for the chain**, when the starting
carrier has weight at least `1 − δ` on "the register `y` holds `1` and the register `n` holds
`0`". -/
theorem towerCarrier_selectTower_mem_chainGood (hL0 : 0 < L) (hL : L < 1 / 8) (hε0 : 0 < ε)
    (hε : ε < L) (n : ℕ) (z : Tower 7 n)
    (hz : 1 - δ ≤ expectation (bitProj (regYYes \ regNYes)) (towerCarrier 7 n z)) :
    towerCarrier 7 n (selectTower (bitProj (regYYes \ regNYes)) L n z)
      ∈ chainGoodCarriers L ε δ := by
  refine nearSet_subset_chainGoodCarriers hL0 hL hε0 hε
    (weight_sdiff_subset_nearSet regYYes regNYes δ ?_)
  show 1 - δ ≤ expectation (bitProj (regYYes \ regNYes))
    (towerCarrier 7 n (selectTower (bitProj (regYYes \ regNYes)) L n z))
  rw [expectation_towerCarrier_selectTower (bitProj_isHermitian _)]
  exact hz

end ThreeQubit

end CSD.RecordLayer

end
