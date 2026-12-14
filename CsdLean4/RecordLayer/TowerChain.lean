/-
Copyright (c) 2026 Zayn Blore. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zayn Blore
-/
module

public import CsdLean4.RecordLayer.ClockedDetector
public import CsdLean4.LF4.PointerTower

/-!
# RecordLayer/TowerChain: the chain of runs on one arena with one pointer torus per run

**TERM-SCOPE(Hamiltonian)** — this module uses the *restricted* sense of "Hamiltonian";
`specs/TERMS.md` records what is backed and what is not.

**Category:** 7-SigmaLayer (dynamical measurement). The author's programme of 2026-12-13
("Physical origin of quantum measurement"), Task 4, the chain on one arena. BACKLOG #445.

The chain of `RegisterChain.lean` gives every run a new pointer "on a new copy of the arena",
and carries only the carrier from run to run. `TwoPointerRepeat.lean` put two pointers on one
arena for one repeat. Here all `n + 1` runs are on the one arena `Tower N n` of
`LF4/PointerTower.lean`: the carrier and `n + 1` pointer tori.

Run `k` is three flows of three energies of that arena, each coupling the carrier to the torus
`k` only: the detector, then the two exchanges controlled by that torus's record angle
(`towerRun`). `towerChain` runs them in order.

* Every run acts on the carrier and its own torus exactly as the protocol of the arena with one
  torus, and leaves every other torus alone (`towerRun_apply`, `towerChain_succ`).
* The whole chain is a finite composition of Hamiltonian flows of the one arena
  (`isFlowComposite_towerChain`).
* At the end all `n + 1` records are held together: torus `k` holds what run `k` wrote, and no
  later run has moved it (`towerPointers_towerChain_last`,
  `towerPointers_towerChain_castSucc`).
* **The bridge to the chain.** With the three-qubit carrier and the roles of
  `RegisterChain.lean`, the carrier at the end is the chain's carrier
  (`towerCarrier_chainOnTower`), and the record angle on torus `k` is the chain's `k`-th first
  pointer (`rep_towerPointers_chainOnTower`). So the statements of `RegisterChain.lean`,
  `NearCalibratedChain.lean` and `ChainHistories.lean` about lists of new pointers are
  statements about the tori of one arena.

## Main results

* `towerDetector`, `towerExchange`, `towerRun`, ★★★ `towerRun_apply`.
* `towerChain`, ★★ `towerChain_succ`, `towerCarrier_towerChain_succ`.
* ★★★ `isFlowComposite_towerChain`.
* ★★ `towerPointers_towerChain_last`, `towerPointers_towerChain_castSucc`.
* `chainStates`, `towerStart`, `chainOnTower`, ★★★ `towerCarrier_chainOnTower`,
  ★★★ `rep_towerPointers_chainOnTower`.

## Exact scope

* **The energies are switched from outside, and in the chain they are chosen from the earlier
  records.** `towerChain` takes the projector and the two exchanges of each run as given. In
  `chainOnTower` they are the ones `RegisterChain.lean` uses, which depend on the roles, and the
  roles depend on the earlier outcomes. No energy here reads an earlier torus to choose the
  observable of a later run; a detector controlled by an earlier record is not built.
* Not one energy: `3 (n + 1)` flows in sequence.
* No volume on the arena with more than two tori, so no measure statement here. The joint law
  of `ChainHistories.lean` is still the product Haar volume of the pointer pairs at a fixed
  carrier.
* Calibration and near calibration of the registers are hypotheses of the earlier modules, as
  before. The detector's calibration (UA-24) is assumed. The weight is not derived.

## References

`LF4/PointerTower.lean` (`Tower`, `towerForm_isSymplectic`, `hamiltonianFlow_towerCoupled`,
`hamiltonianFlow_towerCoupledFst`, `IsFlowComposite`);
`RecordLayer/RepeatableBinaryMeasurement.lean` (`repeatProtocol`, `repeatProtocol_pointer`);
`RecordLayer/RegisterChain.lean` (`ChainState`, `chainStep`, `chainPointer`);
`RecordLayer/TwoPointerRepeat.lean`; `specs/unified-record-spacetime-plan.md` (UA-24);
`specs/BACKLOG.md` #445; `specs/future-work.md`.
-/

@[expose] public section

noncomputable section

open Projectivization MeasureTheory Set Filter CSD.LF4 DifferentialForm
open scoped Manifold ContDiff LinearAlgebra.Projectivization Matrix.Norms.L2Operator Topology
open scoped Matrix ENNReal

namespace CSD.RecordLayer

section Run

variable {N : ℕ} {g : ℝ → ℝ}

/-- **The detector coupled to the newest torus**: the flow of `(2 + ⟨P⟩) f(ψ₂)`. -/
def towerDetector (P : Matrix (Fin (N + 1)) (Fin (N + 1)) ℂ) (n : ℕ) (t : ℝ) :
    Tower N (n + 1) → Tower N (n + 1) :=
  (towerForm_isSymplectic N (n + 1)).hamiltonianFlow
    (contMDiff_towerCoupledEnergy 0 (binaryB P) rampF_periodic contDiff_rampF n) t

/-- **The exchange controlled by the newest torus**: the flow of `−2⟨Q⟩ g(ψ₁)`. -/
def towerExchange (S : Matrix (Fin (N + 1)) (Fin (N + 1)) ℂ) (hg : Function.Periodic g 1)
    (hc : ContDiff ℝ ∞ g) (n : ℕ) (t : ℝ) : Tower N (n + 1) → Tower N (n + 1) :=
  (towerForm_isSymplectic N (n + 1)).hamiltonianFlow
    (contMDiff_towerCoupledEnergyFst 0 (exchangeQ S) hg hc n) t

/-- **One run on the newest torus**: the detector for the time `L`, then the two exchanges. -/
def towerRun (P Sy Sn : Matrix (Fin (N + 1)) (Fin (N + 1)) ℂ) (L ε : ℝ) (n : ℕ)
    (z : Tower N (n + 1)) : Tower N (n + 1) :=
  towerExchange Sn (exchangeCtrlNeg_periodic (3 * L - ε / 2) (3 * L + ε / 2))
    (contDiff_exchangeCtrlNeg _ _) n Real.pi
    (towerExchange Sy (exchangeCtrl_periodic (3 * L - ε / 2) (3 * L + ε / 2))
      (contDiff_exchangeCtrl _ _) n Real.pi
      (towerDetector P n L z))

variable {P Sy Sn : Matrix (Fin (N + 1)) (Fin (N + 1)) ℂ}

/-- ★★★ **A run on the newest torus is the protocol of the arena with one torus.** On the
carrier and the newest torus it is `repeatProtocol`; every other torus is left alone. -/
theorem towerRun_apply (hP : P.IsHermitian) (hSy : Sy.IsHermitian) (hSn : Sn.IsHermitian)
    (L ε : ℝ) (n : ℕ) (s : Tower N n) (ψ : KTorus) :
    towerRun P Sy Sn L ε n ((s, ψ) : Tower N n × KTorus)
      = ((setCarrier N n (repeatProtocol P Sy Sn L ε (towerCarrier N n s, ψ)).1 s,
          (repeatProtocol P Sy Sn L ε (towerCarrier N n s, ψ)).2) : Tower N n × KTorus) := by
  unfold towerRun towerExchange towerDetector
  rw [hamiltonianFlow_towerCoupled Matrix.isHermitian_zero (binaryB_isHermitian hP)
      rampF_periodic contDiff_rampF L n s ψ,
    hamiltonianFlow_towerCoupledFst Matrix.isHermitian_zero (exchangeQ_isHermitian hSy)
      (exchangeCtrl_periodic (3 * L - ε / 2) (3 * L + ε / 2)) (contDiff_exchangeCtrl _ _)
      Real.pi n,
    hamiltonianFlow_towerCoupledFst Matrix.isHermitian_zero (exchangeQ_isHermitian hSn)
      (exchangeCtrlNeg_periodic (3 * L - ε / 2) (3 * L + ε / 2))
      (contDiff_exchangeCtrlNeg _ _) Real.pi n]
  simp only [towerCarrier_setCarrier, setCarrier_setCarrier, Prod.mk.eta]
  rfl

end Run

/-! ### The chain of runs -/

section Chain

variable {N : ℕ}

/-- **The chain of `n + 1` runs on the arena with `n + 1` tori.** Run `k` uses the projector
`P k` and the exchanges `Sy k`, `Sn k`, and is coupled to the torus `k`. -/
def towerChain (P Sy Sn : ℕ → Matrix (Fin (N + 1)) (Fin (N + 1)) ℂ) (L ε : ℝ) :
    ∀ n, Tower N n → Tower N n
  | 0 => repeatProtocol (P 0) (Sy 0) (Sn 0) L ε
  | n + 1 => fun z =>
    towerRun (P (n + 1)) (Sy (n + 1)) (Sn (n + 1)) L ε n
      ((towerChain P Sy Sn L ε n (z : Tower N n × KTorus).1, (z : Tower N n × KTorus).2) :
        Tower N n × KTorus)

variable {P Sy Sn : ℕ → Matrix (Fin (N + 1)) (Fin (N + 1)) ℂ}

/-- ★★ **The last run of the chain.** After the first `n + 1` runs have acted on the older
tori, the run `n + 1` acts on the carrier they left and on the newest torus as the protocol of
the arena with one torus, and moves no older torus. -/
theorem towerChain_succ (hP : ∀ k, (P k).IsHermitian) (hSy : ∀ k, (Sy k).IsHermitian)
    (hSn : ∀ k, (Sn k).IsHermitian) (L ε : ℝ) (n : ℕ) (s : Tower N n) (ψ : KTorus) :
    towerChain P Sy Sn L ε (n + 1) ((s, ψ) : Tower N n × KTorus)
      = ((setCarrier N n (repeatProtocol (P (n + 1)) (Sy (n + 1)) (Sn (n + 1)) L ε
            (towerCarrier N n (towerChain P Sy Sn L ε n s), ψ)).1
            (towerChain P Sy Sn L ε n s),
          (repeatProtocol (P (n + 1)) (Sy (n + 1)) (Sn (n + 1)) L ε
            (towerCarrier N n (towerChain P Sy Sn L ε n s), ψ)).2) : Tower N n × KTorus) :=
  towerRun_apply (hP (n + 1)) (hSy (n + 1)) (hSn (n + 1)) L ε n
    (towerChain P Sy Sn L ε n s) ψ

/-- The carrier after the last run. -/
theorem towerCarrier_towerChain_succ (hP : ∀ k, (P k).IsHermitian)
    (hSy : ∀ k, (Sy k).IsHermitian) (hSn : ∀ k, (Sn k).IsHermitian) (L ε : ℝ) (n : ℕ)
    (s : Tower N n) (ψ : KTorus) :
    towerCarrier N (n + 1) (towerChain P Sy Sn L ε (n + 1) ((s, ψ) : Tower N n × KTorus))
      = (repeatProtocol (P (n + 1)) (Sy (n + 1)) (Sn (n + 1)) L ε
          (towerCarrier N n (towerChain P Sy Sn L ε n s), ψ)).1 := by
  rw [towerChain_succ hP hSy hSn]
  exact towerCarrier_setCarrier N n _ _

/-- ★★ **The newest torus holds what the last run wrote.** -/
theorem towerPointers_towerChain_last (hP : ∀ k, (P k).IsHermitian)
    (hSy : ∀ k, (Sy k).IsHermitian) (hSn : ∀ k, (Sn k).IsHermitian) (L ε : ℝ) (n : ℕ)
    (s : Tower N n) (ψ : KTorus) :
    towerPointers N (n + 1) (towerChain P Sy Sn L ε (n + 1) ((s, ψ) : Tower N n × KTorus))
        (Fin.last (n + 1))
      = (repeatProtocol (P (n + 1)) (Sy (n + 1)) (Sn (n + 1)) L ε
          (towerCarrier N n (towerChain P Sy Sn L ε n s), ψ)).2 := by
  rw [towerChain_succ hP hSy hSn]
  exact Fin.snoc_last (α := fun _ => KTorus) _ _

/-- ★★ **The last run moves no older torus.** Every older torus holds, after the last run, what
it held before it. -/
theorem towerPointers_towerChain_castSucc (hP : ∀ k, (P k).IsHermitian)
    (hSy : ∀ k, (Sy k).IsHermitian) (hSn : ∀ k, (Sn k).IsHermitian) (L ε : ℝ) (n : ℕ)
    (s : Tower N n) (ψ : KTorus) (i : Fin (n + 1)) :
    towerPointers N (n + 1) (towerChain P Sy Sn L ε (n + 1) ((s, ψ) : Tower N n × KTorus))
        i.castSucc
      = towerPointers N n (towerChain P Sy Sn L ε n s) i := by
  rw [towerChain_succ hP hSy hSn]
  have h : towerPointers N (n + 1)
      ((setCarrier N n (repeatProtocol (P (n + 1)) (Sy (n + 1)) (Sn (n + 1)) L ε
            (towerCarrier N n (towerChain P Sy Sn L ε n s), ψ)).1
            (towerChain P Sy Sn L ε n s),
          (repeatProtocol (P (n + 1)) (Sy (n + 1)) (Sn (n + 1)) L ε
            (towerCarrier N n (towerChain P Sy Sn L ε n s), ψ)).2) : Tower N n × KTorus)
        i.castSucc
      = towerPointers N n (setCarrier N n (repeatProtocol (P (n + 1)) (Sy (n + 1))
          (Sn (n + 1)) L ε (towerCarrier N n (towerChain P Sy Sn L ε n s), ψ)).1
          (towerChain P Sy Sn L ε n s)) i :=
    Fin.snoc_castSucc (α := fun _ => KTorus) _ _ i
  rw [h, towerPointers_setCarrier]

/-- ★★★ **The whole chain is a finite composition of Hamiltonian flows of the one arena.** -/
theorem isFlowComposite_towerChain (P Sy Sn : ℕ → Matrix (Fin (N + 1)) (Fin (N + 1)) ℂ)
    (L ε : ℝ) : ∀ n, IsFlowComposite (towerForm_isSymplectic N n) (towerChain P Sy Sn L ε n)
  | 0 => by
    have h := IsFlowComposite.flow (hβ := arenaForm_isSymplectic N)
      (contMDiff_coupledEnergyFst 0 (exchangeQ (Sn 0))
        (exchangeCtrlNeg_periodic (3 * L - ε / 2) (3 * L + ε / 2))
        (contDiff_exchangeCtrlNeg _ _)) Real.pi
      (IsFlowComposite.flow
        (contMDiff_coupledEnergyFst 0 (exchangeQ (Sy 0))
          (exchangeCtrl_periodic (3 * L - ε / 2) (3 * L + ε / 2))
          (contDiff_exchangeCtrl _ _)) Real.pi
        (IsFlowComposite.flow
          (contMDiff_coupledEnergy 0 (binaryB (P 0)) rampF_periodic contDiff_rampF) L
          IsFlowComposite.id))
    exact h
  | n + 1 => by
    have hrun : IsFlowComposite (towerForm_isSymplectic N (n + 1))
        (towerRun (P (n + 1)) (Sy (n + 1)) (Sn (n + 1)) L ε n) := by
      have h := IsFlowComposite.flow (hβ := towerForm_isSymplectic N (n + 1))
        (contMDiff_towerCoupledEnergyFst 0 (exchangeQ (Sn (n + 1)))
          (exchangeCtrlNeg_periodic (3 * L - ε / 2) (3 * L + ε / 2))
          (contDiff_exchangeCtrlNeg _ _) n) Real.pi
        (IsFlowComposite.flow
          (contMDiff_towerCoupledEnergyFst 0 (exchangeQ (Sy (n + 1)))
            (exchangeCtrl_periodic (3 * L - ε / 2) (3 * L + ε / 2))
            (contDiff_exchangeCtrl _ _) n) Real.pi
          (IsFlowComposite.flow
            (contMDiff_towerCoupledEnergy 0 (binaryB (P (n + 1))) rampF_periodic
              contDiff_rampF n) L
            IsFlowComposite.id))
      exact h
    have hlift : IsFlowComposite (towerForm_isSymplectic N (n + 1))
        (Prod.map (towerChain P Sy Sn L ε n) (id : KTorus → KTorus)) :=
      (isFlowComposite_towerChain P Sy Sn L ε n).prodMap
    exact hrun.comp hlift

end Chain

/-! ### The bridge to the chain of `RegisterChain.lean` -/

section Bridge

/-- The states of the chain: the state before run `k`, from the start `s` with the pointer pair
`qs k` given to run `k`. -/
def chainStates (L ε : ℝ) (s : ChainState) (qs : ℕ → KTorus) : ℕ → ChainState
  | 0 => s
  | k + 1 => chainStep L ε (chainStates L ε s qs k) (qs k)

/-- The start on the arena with `n + 1` tori: the carrier `x` and the pointer pairs
`qs 0, …, qs n`. -/
def towerStart (x : CPN (7 + 1)) (qs : ℕ → KTorus) : ∀ n, Tower 7 n
  | 0 => ((x, qs 0) : KSigma (7 + 1))
  | n + 1 => ((towerStart x qs n, qs (n + 1)) : Tower 7 n × KTorus)

/-- **The chain of `RegisterChain.lean` on the arena with `n + 1` tori**: run `k` measures the
factor that the roles before run `k` name, and exchanges it with the two registers they name. -/
def chainOnTower (L ε : ℝ) (s : ChainState) (qs : ℕ → KTorus) (n : ℕ) : Tower 7 n → Tower 7 n :=
  towerChain (fun k => bitProj (factorYes ((chainStates L ε s qs k).1 0)))
    (fun k => (factorSwap ((chainStates L ε s qs k).1 0)
      ((chainStates L ε s qs k).1 1)).permMatrix ℂ)
    (fun k => (factorSwap ((chainStates L ε s qs k).1 0)
      ((chainStates L ε s qs k).1 2)).permMatrix ℂ) L ε n

variable {L ε : ℝ}

/-- ★★★ **The carrier at the end is the chain's carrier.** -/
theorem towerCarrier_chainOnTower (s : ChainState) (qs : ℕ → KTorus) : ∀ n,
    towerCarrier 7 n (chainOnTower L ε s qs n (towerStart s.2 qs n))
      = (chainStates L ε s qs (n + 1)).2
  | 0 => rfl
  | n + 1 => by
    have ih := towerCarrier_chainOnTower s qs n
    unfold chainOnTower at ih ⊢
    rw [show towerStart s.2 qs (n + 1)
        = ((towerStart s.2 qs n, qs (n + 1)) : Tower 7 n × KTorus) from rfl,
      towerCarrier_towerChain_succ (fun _ => bitProj_isHermitian _)
        (fun _ => permMatrix_isHermitian (factorSwap_factorSwap _ _))
        (fun _ => permMatrix_isHermitian (factorSwap_factorSwap _ _)), ih]
    rfl

/-- ★★★ **Torus `k` holds the chain's `k`-th record.** After all `n + 1` runs, the record angle
of the torus `k` of the one arena is the first pointer of run `k` of the chain, for every
`k ≤ n`. -/
theorem rep_towerPointers_chainOnTower (s : ChainState) (qs : ℕ → KTorus) :
    ∀ (n : ℕ) (i : Fin (n + 1)),
    rep (towerPointers 7 n (chainOnTower L ε s qs n (towerStart s.2 qs n)) i).1
      = chainPointer L (chainStates L ε s qs i) (qs i)
  | 0, i => by
    obtain rfl : i = 0 := Fin.fin_one_eq_zero (i : Fin 1)
    show rep (repeatProtocol _ _ _ L ε (s.2, qs 0)).2.1 = _
    rw [repeatProtocol_pointer (permMatrix_isHermitian (factorSwap_factorSwap _ _))
      (permMatrix_isHermitian (factorSwap_factorSwap _ _))]
    rfl
  | n + 1, i => by
    have hc := towerCarrier_chainOnTower (L := L) (ε := ε) s qs n
    refine Fin.lastCases ?_ (fun j => ?_) i
    · unfold chainOnTower at hc ⊢
      rw [show towerStart s.2 qs (n + 1)
          = ((towerStart s.2 qs n, qs (n + 1)) : Tower 7 n × KTorus) from rfl,
        towerPointers_towerChain_last (fun _ => bitProj_isHermitian _)
          (fun _ => permMatrix_isHermitian (factorSwap_factorSwap _ _))
          (fun _ => permMatrix_isHermitian (factorSwap_factorSwap _ _)), hc,
        repeatProtocol_pointer (permMatrix_isHermitian (factorSwap_factorSwap _ _))
          (permMatrix_isHermitian (factorSwap_factorSwap _ _))]
      rfl
    · have ih := rep_towerPointers_chainOnTower s qs n j
      unfold chainOnTower at ih ⊢
      rw [show towerStart s.2 qs (n + 1)
          = ((towerStart s.2 qs n, qs (n + 1)) : Tower 7 n × KTorus) from rfl,
        towerPointers_towerChain_castSucc (fun _ => bitProj_isHermitian _)
          (fun _ => permMatrix_isHermitian (factorSwap_factorSwap _ _))
          (fun _ => permMatrix_isHermitian (factorSwap_factorSwap _ _)), ih]
      rfl

end Bridge

end CSD.RecordLayer
