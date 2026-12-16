/-
Copyright (c) 2026 Zayn Blore. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zayn Blore
-/
module

public import CsdLean4.RecordLayer.SelectingTower

/-!
# RecordLayer/SelectThenChain: the selection and the chain after it on one arena

**TERM-SCOPE(Hamiltonian)** — this module uses the *restricted* sense of "Hamiltonian";
`specs/TERMS.md` records what is backed and what is not.

**Category:** 7-SigmaLayer (dynamical measurement). The author's programme of 2026-12-13
("Physical origin of quantum measurement"), Task 5, the first link joined to the chain on one
arena. BACKLOG #445.

`SelectingTower.lean` composes the `n + 1` selecting runs on the arena `Tower N n`.
`TowerChain.lean` composes a chain of runs on an arena of the same kind, from a given carrier.
Here the two are one map of one arena, `Tower N (n + m)`: the carrier, the `n + 1` tori of the
selecting runs, and `m` more tori, one for each run of the chain.

`chainAfter f` is any map `f` of `Tower N n` followed by `m` runs, run `k` coupled to the torus
`n + 1 + k` only. With `f` the selecting runs and the runs those of `RegisterChain.lean`, it is
`selectThenChain`.

* The whole map is a finite composition of Hamiltonian flows of the one arena and preserves its
  symplectic volume.
* The chain's runs move no torus of the selection: at the end the tori `0, …, n` hold what the
  selecting runs wrote.
* The carrier at the end is the carrier of the chain of `RegisterChain.lean`, started from the
  carrier that the selecting runs left, and the torus `n + 1 + k` holds that chain's `k`-th
  record.
* From a start whose carrier has weight at least `1 − δ` on "the register `y` holds `1` and the
  register `n` holds `0`", after any number of chain runs each outside its corridor, the repeat
  of the next measurement contradicts the first outcome on a fraction at most `δ` of the ready
  pointers.

## Main results

* `isFlowComposite_towerRun`, `chainAfter`, `chainAfter_succ`, `towerAppend`.
* ★★ `isFlowComposite_chainAfter`, `measurePreserving_chainAfter`.
* ★★ `towerPointers_chainAfter_castLE` — the later runs move no earlier torus.
* `chainAfterOnTower`, ★★ `towerCarrier_chainAfterOnTower`,
  ★★ `rep_towerPointers_chainAfterOnTower`.
* `chainHolds_chainStates`.
* `selectThenChain`, ★★ `isFlowComposite_selectThenChain`,
  `measurePreserving_selectThenChain`, ★★ `towerPointers_selectThenChain_castLE`,
  ★★★ `selectThenChain_repeat`.

## Exact scope

* **The energies of the chain's runs are chosen from the earlier records**, as in
  `TowerChain.lean`: `selectThenChain` takes the starting state of the chain and the pointers
  as parameters. The chain with energies fixed in advance is appended in
  `RecordLayer/SelectThenFixedChain.lean`.
* Not one energy: `n + 1 + 3m` flows in sequence, switched from outside.
* The bound needs every chain run outside its corridor. It is `δ` at every link, never `0`.
* The `Yes` fraction of the next measurement is the weight that the measured factor holds on
  the carrier *after* the selecting runs. The selecting runs keep that weight:
  `RecordLayer/SelectThenChainOutside.lean`.
* **No volume on the arena `Tower 7 (n + m)` is computed.** The fraction of the selected starts
  whose carrier fails the hypothesis goes to `0` on the arena `Tower 7 n`
  (`SelectingTowerVolume.lean`); it is carried to the larger arena in
  `RecordLayer/SelectThenChainVolume.lean`.
* The detector's calibration (UA-24) is assumed. The weight is not derived.
* Diagonal projectors, the system with two registers on `ℂ⁸`.

## References

`RecordLayer/SelectingTower.lean` (`selectTower`, `isFlowComposite_selectTower`,
`expectation_towerCarrier_selectTower`); `RecordLayer/TowerChain.lean` (`towerRun`,
`towerRun_apply`, `chainStates`); `RecordLayer/RegisterChain.lean` (`chainStep`,
`chainPointer`); `RecordLayer/FirstLink.lean` (`ChainHolds`, `chainHolds_chainStep`);
`RecordLayer/NearCalibratedChain.lean` (`chainHolds_repeat_le`, `nearSet`);
`RecordLayer/RecordSelectedChain.lean` (`ChainRepeatBound`, `chainHolds_one`);
`RecordLayer/SelectingTowerVolume.lean` (`tendsto_towerVolume_not_near_threeQubit`);
`LF4/PointerTower.lean` (`Tower`, `IsFlowComposite`); `LF4/TowerVolume.lean` (`towerVolume`);
`specs/unified-record-spacetime-plan.md` (UA-24); `specs/BACKLOG.md` #445; `specs/future-work.md`.
-/

@[expose] public section

noncomputable section

open Projectivization MeasureTheory Set Filter CSD.LF4 DifferentialForm
open scoped Manifold ContDiff LinearAlgebra.Projectivization Matrix.Norms.L2Operator Topology
open scoped Matrix ENNReal

namespace CSD.RecordLayer

/-! ### Runs appended to any map of the arena -/

section Append

variable {N : ℕ}

/-- One run on the newest torus is a finite composition of Hamiltonian flows. -/
theorem isFlowComposite_towerRun (P Sy Sn : Matrix (Fin (N + 1)) (Fin (N + 1)) ℂ) (L ε : ℝ)
    (n : ℕ) : IsFlowComposite (towerForm_isSymplectic N (n + 1)) (towerRun P Sy Sn L ε n) := by
  have h := IsFlowComposite.flow (hβ := towerForm_isSymplectic N (n + 1))
    (contMDiff_towerCoupledEnergyFst 0 (exchangeQ Sn)
      (exchangeCtrlNeg_periodic (3 * L - ε / 2) (3 * L + ε / 2))
      (contDiff_exchangeCtrlNeg _ _) n) Real.pi
    (IsFlowComposite.flow
      (contMDiff_towerCoupledEnergyFst 0 (exchangeQ Sy)
        (exchangeCtrl_periodic (3 * L - ε / 2) (3 * L + ε / 2))
        (contDiff_exchangeCtrl _ _) n) Real.pi
      (IsFlowComposite.flow
        (contMDiff_towerCoupledEnergy 0 (binaryB P) rampF_periodic contDiff_rampF n) L
        IsFlowComposite.id))
  exact h

variable {n : ℕ}

/-- **A map of the arena with `n + 1` tori, then `m` runs on `m` more tori.** Run `k` uses the
projector `P k` and the exchanges `Sy k`, `Sn k`, and is coupled to the torus `n + 1 + k`. -/
def chainAfter (f : Tower N n → Tower N n)
    (P Sy Sn : ℕ → Matrix (Fin (N + 1)) (Fin (N + 1)) ℂ) (L ε : ℝ) :
    ∀ m, Tower N (n + m) → Tower N (n + m)
  | 0 => f
  | m + 1 => fun z =>
    towerRun (P m) (Sy m) (Sn m) L ε (n + m)
      ((chainAfter f P Sy Sn L ε m (z : Tower N (n + m) × KTorus).1,
        (z : Tower N (n + m) × KTorus).2) : Tower N (n + m) × KTorus)

/-- The start on the larger arena: the start `z` of the arena with `n + 1` tori and the
pointers `qs 0, …, qs (m − 1)` on the new tori. -/
def towerAppend (z : Tower N n) (qs : ℕ → KTorus) : ∀ m, Tower N (n + m)
  | 0 => z
  | m + 1 => ((towerAppend z qs m, qs m) : Tower N (n + m) × KTorus)

variable {f : Tower N n → Tower N n} {P Sy Sn : ℕ → Matrix (Fin (N + 1)) (Fin (N + 1)) ℂ}

/-- The last appended run acts on the carrier that the earlier maps left and on the newest
torus as the protocol of the arena with one torus, and moves no older torus. -/
theorem chainAfter_succ (hP : ∀ k, (P k).IsHermitian) (hSy : ∀ k, (Sy k).IsHermitian)
    (hSn : ∀ k, (Sn k).IsHermitian) (L ε : ℝ) (m : ℕ) (s : Tower N (n + m)) (ψ : KTorus) :
    chainAfter f P Sy Sn L ε (m + 1) ((s, ψ) : Tower N (n + m) × KTorus)
      = ((setCarrier N (n + m) (repeatProtocol (P m) (Sy m) (Sn m) L ε
            (towerCarrier N (n + m) (chainAfter f P Sy Sn L ε m s), ψ)).1
            (chainAfter f P Sy Sn L ε m s),
          (repeatProtocol (P m) (Sy m) (Sn m) L ε
            (towerCarrier N (n + m) (chainAfter f P Sy Sn L ε m s), ψ)).2) :
          Tower N (n + m) × KTorus) :=
  towerRun_apply (hP m) (hSy m) (hSn m) L ε (n + m) (chainAfter f P Sy Sn L ε m s) ψ

/-- The carrier after the last appended run. -/
theorem towerCarrier_chainAfter_succ (hP : ∀ k, (P k).IsHermitian)
    (hSy : ∀ k, (Sy k).IsHermitian) (hSn : ∀ k, (Sn k).IsHermitian) (L ε : ℝ) (m : ℕ)
    (s : Tower N (n + m)) (ψ : KTorus) :
    towerCarrier N (n + m + 1)
        (chainAfter f P Sy Sn L ε (m + 1) ((s, ψ) : Tower N (n + m) × KTorus))
      = (repeatProtocol (P m) (Sy m) (Sn m) L ε
          (towerCarrier N (n + m) (chainAfter f P Sy Sn L ε m s), ψ)).1 :=
  (congrArg (towerCarrier N (n + m + 1)) (chainAfter_succ hP hSy hSn L ε m s ψ)).trans
    (towerCarrier_setCarrier N (n + m) _ _)

/-- The newest torus holds what the last appended run wrote. -/
theorem towerPointers_chainAfter_last (hP : ∀ k, (P k).IsHermitian)
    (hSy : ∀ k, (Sy k).IsHermitian) (hSn : ∀ k, (Sn k).IsHermitian) (L ε : ℝ) (m : ℕ)
    (s : Tower N (n + m)) (ψ : KTorus) :
    towerPointers N (n + m + 1)
        (chainAfter f P Sy Sn L ε (m + 1) ((s, ψ) : Tower N (n + m) × KTorus))
        (Fin.last (n + m + 1))
      = (repeatProtocol (P m) (Sy m) (Sn m) L ε
          (towerCarrier N (n + m) (chainAfter f P Sy Sn L ε m s), ψ)).2 :=
  (congrArg (fun w => towerPointers N (n + m + 1) w (Fin.last (n + m + 1)))
    (chainAfter_succ hP hSy hSn L ε m s ψ)).trans (towerPointers_succ_last (n + m) _ _)

/-- The last appended run moves no older torus. -/
theorem towerPointers_chainAfter_castSucc (hP : ∀ k, (P k).IsHermitian)
    (hSy : ∀ k, (Sy k).IsHermitian) (hSn : ∀ k, (Sn k).IsHermitian) (L ε : ℝ) (m : ℕ)
    (s : Tower N (n + m)) (ψ : KTorus) (i : Fin (n + m + 1)) :
    towerPointers N (n + m + 1)
        (chainAfter f P Sy Sn L ε (m + 1) ((s, ψ) : Tower N (n + m) × KTorus)) i.castSucc
      = towerPointers N (n + m) (chainAfter f P Sy Sn L ε m s) i :=
  ((congrArg (fun w => towerPointers N (n + m + 1) w i.castSucc)
    (chainAfter_succ hP hSy hSn L ε m s ψ)).trans
      (towerPointers_succ_castSucc (n + m) _ _ i)).trans
    (congrFun (towerPointers_setCarrier N (n + m) _ _) i)

/-- ★★ **A composition of flows followed by appended runs is a composition of flows** of the
larger arena. -/
theorem isFlowComposite_chainAfter (hf : IsFlowComposite (towerForm_isSymplectic N n) f)
    (P Sy Sn : ℕ → Matrix (Fin (N + 1)) (Fin (N + 1)) ℂ) (L ε : ℝ) :
    ∀ m, IsFlowComposite (towerForm_isSymplectic N (n + m)) (chainAfter f P Sy Sn L ε m)
  | 0 => hf
  | m + 1 => by
    have hlift : IsFlowComposite (towerForm_isSymplectic N (n + m + 1))
        (Prod.map (chainAfter f P Sy Sn L ε m) (id : KTorus → KTorus)) :=
      (isFlowComposite_chainAfter hf P Sy Sn L ε m).prodMap
    exact (isFlowComposite_towerRun (P m) (Sy m) (Sn m) L ε (n + m)).comp hlift

/-- The map with its appended runs preserves the symplectic volume of the larger arena. -/
theorem measurePreserving_chainAfter (hf : IsFlowComposite (towerForm_isSymplectic N n) f)
    (P Sy Sn : ℕ → Matrix (Fin (N + 1)) (Fin (N + 1)) ℂ) (L ε : ℝ) (m : ℕ) :
    MeasurePreserving (chainAfter f P Sy Sn L ε m) (towerVolume N (n + m))
      (towerVolume N (n + m)) :=
  (isFlowComposite_chainAfter hf P Sy Sn L ε m).measurePreserving_towerVolume

/-- ★★ **The appended runs move no torus of the first arena.** At the end the tori `0, …, n`
hold what `f` wrote. -/
theorem towerPointers_chainAfter_castLE (hP : ∀ k, (P k).IsHermitian)
    (hSy : ∀ k, (Sy k).IsHermitian) (hSn : ∀ k, (Sn k).IsHermitian) (L ε : ℝ) (z : Tower N n)
    (qs : ℕ → KTorus) : ∀ (m : ℕ) (i : Fin (n + 1)),
    towerPointers N (n + m) (chainAfter f P Sy Sn L ε m (towerAppend z qs m))
        (Fin.castLE (Nat.succ_le_succ (Nat.le_add_right n m)) i)
      = towerPointers N n (f z) i
  | 0, _ => rfl
  | m + 1, i =>
    (towerPointers_chainAfter_castSucc hP hSy hSn L ε m (towerAppend z qs m) (qs m)
      (Fin.castLE (Nat.succ_le_succ (Nat.le_add_right n m)) i)).trans
      (towerPointers_chainAfter_castLE hP hSy hSn L ε z qs m i)

end Append

/-! ### The chain of `RegisterChain.lean` appended to a map -/

section Bridge

variable {n : ℕ} {L ε : ℝ}

/-- **The chain of `RegisterChain.lean` after a map `f`**: run `k` measures the factor that the
roles before run `k` name, and exchanges it with the two registers they name. -/
def chainAfterOnTower (f : Tower 7 n → Tower 7 n) (L ε : ℝ) (s : ChainState)
    (qs : ℕ → KTorus) (m : ℕ) : Tower 7 (n + m) → Tower 7 (n + m) :=
  chainAfter f (fun k => bitProj (factorYes ((chainStates L ε s qs k).1 0)))
    (fun k => (factorSwap ((chainStates L ε s qs k).1 0)
      ((chainStates L ε s qs k).1 1)).permMatrix ℂ)
    (fun k => (factorSwap ((chainStates L ε s qs k).1 0)
      ((chainStates L ε s qs k).1 2)).permMatrix ℂ) L ε m

/-- ★★ **The carrier at the end is the chain's carrier**, when the chain starts from the
carrier that `f` left. -/
theorem towerCarrier_chainAfterOnTower (f : Tower 7 n → Tower 7 n) (s : ChainState)
    (z : Tower 7 n) (hs : s.2 = towerCarrier 7 n (f z)) (qs : ℕ → KTorus) : ∀ m,
    towerCarrier 7 (n + m) (chainAfterOnTower f L ε s qs m (towerAppend z qs m))
      = (chainStates L ε s qs m).2
  | 0 => hs.symm
  | m + 1 => by
    have ih := towerCarrier_chainAfterOnTower f s z hs qs m
    unfold chainAfterOnTower at ih ⊢
    refine (towerCarrier_chainAfter_succ (fun _ => bitProj_isHermitian _)
      (fun _ => permMatrix_isHermitian (factorSwap_factorSwap _ _))
      (fun _ => permMatrix_isHermitian (factorSwap_factorSwap _ _)) L ε m
      (towerAppend z qs m) (qs m)).trans ?_
    rw [ih]
    rfl

/-- ★★ **The torus `n + 1 + k` holds the chain's `k`-th record.** -/
theorem rep_towerPointers_chainAfterOnTower (f : Tower 7 n → Tower 7 n) (s : ChainState)
    (z : Tower 7 n) (hs : s.2 = towerCarrier 7 n (f z)) (qs : ℕ → KTorus) :
    ∀ (m k : ℕ) (hk : k < m),
    rep (towerPointers 7 (n + m) (chainAfterOnTower f L ε s qs m (towerAppend z qs m))
        ⟨n + 1 + k, by omega⟩).1
      = chainPointer L (chainStates L ε s qs k) (qs k)
  | 0, _, hk => absurd hk (Nat.not_lt_zero _)
  | m + 1, k, hk => by
    have hc := towerCarrier_chainAfterOnTower (L := L) (ε := ε) f s z hs qs m
    rcases Nat.lt_succ_iff_lt_or_eq.1 hk with hlt | rfl
    · have ih := rep_towerPointers_chainAfterOnTower f s z hs qs m k hlt
      unfold chainAfterOnTower at ih ⊢
      have hp := towerPointers_chainAfter_castSucc
        (f := f) (fun _ => bitProj_isHermitian _)
        (fun _ => permMatrix_isHermitian (factorSwap_factorSwap _ _))
        (fun _ => permMatrix_isHermitian (factorSwap_factorSwap _ _)) L ε m
        (P := fun k => bitProj (factorYes ((chainStates L ε s qs k).1 0)))
        (Sy := fun k => (factorSwap ((chainStates L ε s qs k).1 0)
          ((chainStates L ε s qs k).1 1)).permMatrix ℂ)
        (Sn := fun k => (factorSwap ((chainStates L ε s qs k).1 0)
          ((chainStates L ε s qs k).1 2)).permMatrix ℂ)
        (towerAppend z qs m) (qs m) ⟨n + 1 + k, by omega⟩
      exact (congrArg (fun q : KTorus => rep q.1) hp).trans ih
    · unfold chainAfterOnTower at hc ⊢
      have hp := towerPointers_chainAfter_last
        (f := f) (fun _ => bitProj_isHermitian _)
        (fun _ => permMatrix_isHermitian (factorSwap_factorSwap _ _))
        (fun _ => permMatrix_isHermitian (factorSwap_factorSwap _ _)) L ε k
        (P := fun k => bitProj (factorYes ((chainStates L ε s qs k).1 0)))
        (Sy := fun k => (factorSwap ((chainStates L ε s qs k).1 0)
          ((chainStates L ε s qs k).1 1)).permMatrix ℂ)
        (Sn := fun k => (factorSwap ((chainStates L ε s qs k).1 0)
          ((chainStates L ε s qs k).1 2)).permMatrix ℂ)
        (towerAppend z qs k) (qs k)
      have hidx : (⟨n + 1 + k, by omega⟩ : Fin (n + (k + 1) + 1)) = Fin.last (n + k + 1) :=
        Fin.ext (by simp only [Fin.val_last]; omega)
      rw [hidx]
      refine (congrArg (fun q : KTorus => rep q.1) hp).trans ?_
      rw [hc]
      show rep (repeatProtocol _ _ _ L ε ((chainStates L ε s qs k).2, qs k)).2.1 = _
      rw [repeatProtocol_pointer (permMatrix_isHermitian (factorSwap_factorSwap _ _))
        (permMatrix_isHermitian (factorSwap_factorSwap _ _))]
      rfl

/-- The weights that the roles name are kept along the states of the chain, as long as every
run is outside its corridor. -/
theorem chainHolds_chainStates (hL : L < 1 / 8) (hε0 : 0 < ε) (hε : ε < L) {w : Fin 3 → ℝ}
    (s : ChainState) (qs : ℕ → KTorus) (h : ChainHolds w s) : ∀ m,
    (∀ k < m, chainPointer L (chainStates L ε s qs k) (qs k) ∈ Ioc (3 * L + ε) (4 * L)
      ∨ chainPointer L (chainStates L ε s qs k) (qs k) ∈ Ioc (2 * L) (3 * L - ε)) →
    ChainHolds w (chainStates L ε s qs m)
  | 0, _ => h
  | m + 1, hout =>
    chainHolds_chainStep hL hε0 hε _ _
      (chainHolds_chainStates hL hε0 hε s qs h m fun k hk => hout k (Nat.lt_succ_of_lt hk))
      (hout m (Nat.lt_succ_self m))

end Bridge

/-! ### The selecting runs, then the chain -/

section SelectThenChain

variable {L ε δ : ℝ}

/-- **The selecting runs, then the chain, on one arena.** On `Tower 7 (n + m)`: the `n + 1`
selecting runs of "the register `y` holds `1` and the register `n` holds `0`" on the tori
`0, …, n`, then `m` runs of the chain from the state `s` on the tori `n + 1, …, n + m`. -/
def selectThenChain (L ε : ℝ) (n : ℕ) (s : ChainState) (qs : ℕ → KTorus) (m : ℕ) :
    Tower 7 (n + m) → Tower 7 (n + m) :=
  chainAfterOnTower (selectTower (bitProj (regYYes \ regNYes)) L n) L ε s qs m

/-- ★★ **The selecting runs and the chain after them are one finite composition of Hamiltonian
flows of the one arena.** -/
theorem isFlowComposite_selectThenChain (L ε : ℝ) (n : ℕ) (s : ChainState) (qs : ℕ → KTorus)
    (m : ℕ) :
    IsFlowComposite (towerForm_isSymplectic 7 (n + m)) (selectThenChain L ε n s qs m) :=
  isFlowComposite_chainAfter (isFlowComposite_selectTower _ L n) _ _ _ L ε m

/-- The selecting runs and the chain after them preserve the symplectic volume of the arena. -/
theorem measurePreserving_selectThenChain (L ε : ℝ) (n : ℕ) (s : ChainState)
    (qs : ℕ → KTorus) (m : ℕ) :
    MeasurePreserving (selectThenChain L ε n s qs m) (towerVolume 7 (n + m))
      (towerVolume 7 (n + m)) :=
  (isFlowComposite_selectThenChain L ε n s qs m).measurePreserving_towerVolume

/-- ★★ **The chain moves no torus of the selection.** At the end of the whole map the tori
`0, …, n` hold what the selecting runs wrote. -/
theorem towerPointers_selectThenChain_castLE (L ε : ℝ) (n : ℕ) (s : ChainState)
    (z : Tower 7 n) (qs : ℕ → KTorus) (m : ℕ) (i : Fin (n + 1)) :
    towerPointers 7 (n + m) (selectThenChain L ε n s qs m (towerAppend z qs m))
        (Fin.castLE (Nat.succ_le_succ (Nat.le_add_right n m)) i)
      = towerPointers 7 n (selectTower (bitProj (regYYes \ regNYes)) L n z) i :=
  towerPointers_chainAfter_castLE (fun _ => bitProj_isHermitian _)
    (fun _ => permMatrix_isHermitian (factorSwap_factorSwap _ _))
    (fun _ => permMatrix_isHermitian (factorSwap_factorSwap _ _)) L ε z qs m i

/-- ★★★ **The selection and the chain after it, on one arena.** Take a start of the arena with
`n + 1` tori whose carrier has weight at least `1 − δ` on "the register `y` holds `1` and the
register `n` holds `0`", and `m` more pointers. Let the chain start with the roles `s`, `y`,
`n` from the carrier that the selecting runs left, and let every one of its `m` runs be outside
its corridor. Then at the end of the one map:

* the carrier of the arena is the chain's carrier;
* the next measurement has `Yes` fraction equal to the weight that the measured factor held on
  the carrier after the selecting runs;
* the repeat of the next measurement contradicts its first outcome on a fraction at most `δ`
  of the ready pointers. -/
theorem selectThenChain_repeat (hL0 : 0 < L) (hL : L < 1 / 8) (hε0 : 0 < ε) (hε : ε < L)
    (n : ℕ) (z : Tower 7 n)
    (hz : 1 - δ ≤ expectation (bitProj (regYYes \ regNYes)) (towerCarrier 7 n z))
    (qs : ℕ → KTorus) (m : ℕ)
    (hout : ∀ k < m,
      chainPointer L (chainStates L ε ((1 : Equiv.Perm (Fin 3)),
          towerCarrier 7 n (selectTower (bitProj (regYYes \ regNYes)) L n z)) qs k) (qs k)
        ∈ Ioc (3 * L + ε) (4 * L)
      ∨ chainPointer L (chainStates L ε ((1 : Equiv.Perm (Fin 3)),
          towerCarrier 7 n (selectTower (bitProj (regYYes \ regNYes)) L n z)) qs k) (qs k)
        ∈ Ioc (2 * L) (3 * L - ε)) :
    towerCarrier 7 (n + m) (selectThenChain L ε n ((1 : Equiv.Perm (Fin 3)),
          towerCarrier 7 n (selectTower (bitProj (regYYes \ regNYes)) L n z)) qs m
        (towerAppend z qs m))
      = (chainStates L ε ((1 : Equiv.Perm (Fin 3)),
          towerCarrier 7 n (selectTower (bitProj (regYYes \ regNYes)) L n z)) qs m).2
    ∧ volume (binaryYesSet (bitProj (factorYes ((chainStates L ε ((1 : Equiv.Perm (Fin 3)),
          towerCarrier 7 n (selectTower (bitProj (regYYes \ regNYes)) L n z)) qs m).1 0))) L
        (chainStates L ε ((1 : Equiv.Perm (Fin 3)),
          towerCarrier 7 n (selectTower (bitProj (regYYes \ regNYes)) L n z)) qs m).2)
      = ENNReal.ofReal (expectation (bitProj sysYes)
          (towerCarrier 7 n (selectTower (bitProj (regYYes \ regNYes)) L n z)))
        * volume (binaryReady L)
    ∧ ChainRepeatBound L ε δ (chainStates L ε ((1 : Equiv.Perm (Fin 3)),
        towerCarrier 7 n (selectTower (bitProj (regYYes \ regNYes)) L n z)) qs m) := by
  have hnear : towerCarrier 7 n (selectTower (bitProj (regYYes \ regNYes)) L n z)
      ∈ nearSet regYYes regNYes δ := by
    refine weight_sdiff_subset_nearSet regYYes regNYes δ ?_
    show 1 - δ ≤ expectation (bitProj (regYYes \ regNYes))
      (towerCarrier 7 n (selectTower (bitProj (regYYes \ regNYes)) L n z))
    rw [expectation_towerCarrier_selectTower (bitProj_isHermitian _)]
    exact hz
  have hc := chainHolds_chainStates hL hε0 hε _ qs
    (chainHolds_one (towerCarrier 7 n (selectTower (bitProj (regYYes \ regNYes)) L n z))) m hout
  exact ⟨towerCarrier_chainAfterOnTower _ _ z rfl qs m, chainHolds_next_yes hL0 hL _ hc,
    fun q => chainHolds_repeat_le hL0 hL hε0 hε _ hc hnear.1 hnear.2 q⟩

end SelectThenChain

end CSD.RecordLayer

end
