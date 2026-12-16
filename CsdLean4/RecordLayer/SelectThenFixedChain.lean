/-
Copyright (c) 2026 Zayn Blore. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zayn Blore
-/
module

public import CsdLean4.RecordLayer.SelectThenChainOutside
public import CsdLean4.RecordLayer.RecordControlledChain

/-!
# RecordLayer/SelectThenFixedChain: the chain with fixed energies after the selection

**TERM-SCOPE(Hamiltonian)** — this module uses the *restricted* sense of "Hamiltonian";
`specs/TERMS.md` records what is backed and what is not.

**Category:** 7-SigmaLayer (dynamical measurement). The author's programme of 2026-12-13
("Physical origin of quantum measurement"), Task 5, the first link joined to the chain on one
arena. BACKLOG #445.

In `SelectThenChain.lean` the selecting runs and the chain after them are one map of the arena
`Tower 7 (n + m)`, but the projector and the exchanges of each chain run are those that the
roles before that run name. The roles depend on the earlier outcomes, so the map takes the
chain's starting state and the pointers as parameters. Here the energies are fixed in advance.

`tailRoleEnergy` is an energy of `Tower N (n + m)` that reads the record angles of the last `m`
tori only, through the smooth control of the exchange and its complement, and weighs the
carrier energies `−2⟨F r⟩` of all role assignments `r` accordingly. With `m = 0` it is the
carrier energy of the starting roles. The tori `0, …, n` are not read. Where every one of the
last `m` record angles is on one of the two open arcs `yesArc`, `noArc`, it is the carrier
energy of the roles that those records name (`tailRoleEnergy_eq`).

`fixedAfter f` is any map `f` of `Tower N n` followed by `m` runs with these energies.
`selectThenFixedChain L ε n m` is the selecting runs followed by the chain with these energies.
It depends on `L`, `ε`, `n` and `m` only.

* It is a finite composition of Hamiltonian flows of the one arena and preserves its
  symplectic volume.
* From every start whose chain runs are all outside their corridors it is the map of
  `SelectThenChain.lean`.
* So on the selected starts whose chain runs are outside their corridors, a set whose volume
  `SelectThenChainOutside.lean` gives, it has the repeat bound `δ` at the next link.

## Main results

* `tailRoleEnergy`, `contMDiff_tailRoleEnergy`, `tailRoleSet`, `isOpen_tailRoleSet`,
  `setCarrier_mem_tailRoleSet`, ★★ `tailRoleEnergy_eq`.
* `tailDetEnergy`, `tailExEnergy`, ★★ `hamiltonianFlow_tailDet`, `hamiltonianFlow_tailEx`.
* `tailRun`, ★★ `tailRun_apply`, `fixedAfter`, ★★ `isFlowComposite_fixedAfter`,
  `measurePreserving_fixedAfter`.
* `mem_tailRoleSet_chainAfterOnTower`, ★★★ `fixedAfter_eq_chainAfterOnTower`.
* `selectThenFixedChain`, ★★ `isFlowComposite_selectThenFixedChain`,
  `measurePreserving_selectThenFixedChain`, ★★★ `selectThenFixedChain_eq_selectThenChain`,
  ★★★ `selectedOutside_fixed_eq`, ★★★ `selectedOutside_fixed_repeat`.

## Exact scope

* **Outside the corridors only.** The equality with the map of `SelectThenChain.lean` is for
  starts whose chain runs before the last all have their first pointer outside the corridor.
  Inside a corridor the energy is a mixture of two runs' energies and nothing is proved.
* **The selecting records are not read.** The chain starts with the roles `s`, `y`, `n`
  whatever the tori `0, …, n` hold. "Selected" is a condition on the start, not something an
  energy enforces.
* Not one energy: `n + 1 + 3m` flows in sequence, switched from outside. What is fixed in
  advance is each flow's energy, not the switching. `RecordLayer/ClockedFirstLink.lean` puts
  the switching on two clocks.
* **Forward times.** The locality theorem used is for times `≥ 0`.
* The repeat bound is `δ` at the next link, never `0`.
* No new volume is computed here.
* The detector's calibration (UA-24) is assumed. The weight is not derived.
* Diagonal projectors, the system with two registers on `ℂ⁸`.

## References

`RecordLayer/RecordControlledChain.lean` (`yesArc`, `noArc`, `mem_yesArc`, `mem_noArc`,
`chainFP`, `chainFSy`, `chainFSn`, `chainStep_roles_yes`, `chainStep_roles_no`, the model
`roleEnergy`, `ctrlRun_apply`, `fixedChain_eq_chainOnTower`);
`RecordLayer/SelectThenChain.lean` (`chainAfter`, `chainAfter_succ`, `chainAfterOnTower`,
`towerCarrier_chainAfterOnTower`, `selectThenChain`, `towerAppend`);
`RecordLayer/SelectThenChainOutside.lean` (`selectedOutside`, `selectedOutside_repeat`,
`towerVolume_selectedOutside_of_fit`); `RecordLayer/SelectingTower.lean` (`selectTower`,
`isFlowComposite_selectTower`); `RecordLayer/TowerChain.lean` (`towerRun`, `chainStates`);
`LF4/PointerTower.lean` (`Tower`, `carrierEnergy`, `hamiltonianFlow_towerCoupled`,
`IsFlowComposite`); `Mathlib/Geometry/Manifold/HamiltonianFlowLocality.lean`
(`IsSymplectic.hamiltonianFlow_eq_of_eqOn_isOpen`);
`specs/unified-record-spacetime-plan.md` (UA-24); `specs/BACKLOG.md` #445;
`specs/future-work.md`.
-/

@[expose] public section

noncomputable section

open Projectivization MeasureTheory Set Filter CSD.LF4 DifferentialForm
open scoped Manifold ContDiff LinearAlgebra.Projectivization Matrix.Norms.L2Operator Topology
open scoped Matrix ENNReal

namespace CSD.RecordLayer

/-! ### The carrier energy that the last `m` records choose -/

section TailEnergy

variable {N : ℕ} (n : ℕ) (r₀ : Equiv.Perm (Fin 3)) (L ε : ℝ)

/-- **The carrier energy that the last `m` records choose.** `F r` is the matrix for the role
assignment `r`. The record angle of each of the last `m` tori is read through the control.
The tori `0, …, n` are not read. -/
def tailRoleEnergy : ∀ m, (Equiv.Perm (Fin 3) → Matrix (Fin (N + 1)) (Fin (N + 1)) ℂ) →
    Tower N (n + m) → ℝ
  | 0, F => carrierEnergy (F r₀) n
  | m + 1, F => fun z =>
    tailRoleEnergy m (fun r => F (r * Equiv.swap 0 1)) (z : Tower N (n + m) × KTorus).1
        * torusWindow (yesP L ε) (z : Tower N (n + m) × KTorus).2
      + tailRoleEnergy m (fun r => F (r * Equiv.swap 0 2)) (z : Tower N (n + m) × KTorus).1
        * torusWindow (noP L ε) (z : Tower N (n + m) × KTorus).2

theorem contMDiff_tailRoleEnergy : ∀ (m : ℕ)
    (F : Equiv.Perm (Fin 3) → Matrix (Fin (N + 1)) (Fin (N + 1)) ℂ),
    ContMDiff 𝓘(ℝ, TModel N (n + m)) 𝓘(ℝ, ℝ) ∞ (tailRoleEnergy n r₀ L ε m F)
  | 0, F => contMDiff_carrierEnergy (F r₀) n
  | m + 1, _ =>
    (contMDiff_windowTerm (contMDiff_tailRoleEnergy m _) (yesP L ε)
        (contDiff_exchangeCtrl _ _)).add
      (contMDiff_windowTerm (contMDiff_tailRoleEnergy m _) (noP L ε)
        (contDiff_exchangeCtrlNeg _ _))

/-- **The points whose last `m` records name the roles `ρ`**: each of those record angles is on
one of the two arcs, and the swaps they name take the starting roles `r₀` to `ρ`. -/
def tailRoleSet : ∀ m, Equiv.Perm (Fin 3) → Set (Tower N (n + m))
  | 0, ρ => {_z | ρ = r₀}
  | m + 1, ρ => {z | ((z : Tower N (n + m) × KTorus).2.1 ∈ yesArc L ε
        ∧ (z : Tower N (n + m) × KTorus).1 ∈ tailRoleSet m (ρ * Equiv.swap 0 1))
      ∨ ((z : Tower N (n + m) × KTorus).2.1 ∈ noArc L ε
        ∧ (z : Tower N (n + m) × KTorus).1 ∈ tailRoleSet m (ρ * Equiv.swap 0 2))}

theorem isOpen_tailRoleSet : ∀ (m : ℕ) (ρ : Equiv.Perm (Fin 3)),
    IsOpen (tailRoleSet (N := N) n r₀ L ε m ρ)
  | 0, _ => isOpen_const
  | m + 1, ρ => by
    have hc : Continuous fun z : Tower N (n + m) × KTorus => z.2.1 :=
      continuous_fst.comp continuous_snd
    have h1 : Continuous fun z : Tower N (n + m) × KTorus => z.1 := continuous_fst
    have h : IsOpen {z : Tower N (n + m) × KTorus | (z.2.1 ∈ yesArc L ε
          ∧ z.1 ∈ tailRoleSet n r₀ L ε m (ρ * Equiv.swap 0 1))
        ∨ (z.2.1 ∈ noArc L ε ∧ z.1 ∈ tailRoleSet n r₀ L ε m (ρ * Equiv.swap 0 2))} :=
      (((isOpen_yesArc L ε).preimage hc).inter ((isOpen_tailRoleSet m _).preimage h1)).union
        (((isOpen_noArc L ε).preimage hc).inter ((isOpen_tailRoleSet m _).preimage h1))
    exact h

/-- Changing the carrier does not change which roles the last `m` records name. -/
theorem setCarrier_mem_tailRoleSet : ∀ (m : ℕ) (ρ : Equiv.Perm (Fin 3)) (x : CPN (N + 1))
    (z : Tower N (n + m)), z ∈ tailRoleSet n r₀ L ε m ρ →
      setCarrier N (n + m) x z ∈ tailRoleSet n r₀ L ε m ρ
  | 0, _, _, _ => fun h => h
  | m + 1, _, x, z => fun h =>
    h.imp
      (And.imp_right (setCarrier_mem_tailRoleSet m _ x (z : Tower N (n + m) × KTorus).1))
      (And.imp_right (setCarrier_mem_tailRoleSet m _ x (z : Tower N (n + m) × KTorus).1))

/-- ★★ **Where the last `m` records name the roles `ρ`, the chosen energy is the carrier energy
of `F ρ`.** -/
theorem tailRoleEnergy_eq : ∀ (m : ℕ)
    (F : Equiv.Perm (Fin 3) → Matrix (Fin (N + 1)) (Fin (N + 1)) ℂ) (ρ : Equiv.Perm (Fin 3))
    (z : Tower N (n + m)), z ∈ tailRoleSet n r₀ L ε m ρ →
      tailRoleEnergy n r₀ L ε m F z = carrierEnergy (F ρ) (n + m) z
  | 0, F, ρ, z => by
    intro h
    have hρ : ρ = r₀ := h
    rw [hρ]
    rfl
  | m + 1, F, ρ, z => by
    rintro (⟨hy, hz⟩ | ⟨hn, hz⟩)
    · show tailRoleEnergy n r₀ L ε m (fun r => F (r * Equiv.swap 0 1))
              (z : Tower N (n + m) × KTorus).1
            * torusWindow (yesP L ε) (z : Tower N (n + m) × KTorus).2
          + tailRoleEnergy n r₀ L ε m (fun r => F (r * Equiv.swap 0 2))
              (z : Tower N (n + m) × KTorus).1
            * torusWindow (noP L ε) (z : Tower N (n + m) × KTorus).2
        = carrierEnergy (F ρ) (n + m) (z : Tower N (n + m) × KTorus).1
      rw [window_yes_of_mem_yesArc hy, window_no_of_mem_yesArc hy, mul_one, mul_zero, add_zero,
        tailRoleEnergy_eq m _ _ _ hz]
      show carrierEnergy (F (ρ * Equiv.swap 0 1 * Equiv.swap 0 1)) (n + m) _ = _
      rw [mul_assoc, Equiv.swap_mul_self, mul_one]
    · show tailRoleEnergy n r₀ L ε m (fun r => F (r * Equiv.swap 0 1))
              (z : Tower N (n + m) × KTorus).1
            * torusWindow (yesP L ε) (z : Tower N (n + m) × KTorus).2
          + tailRoleEnergy n r₀ L ε m (fun r => F (r * Equiv.swap 0 2))
              (z : Tower N (n + m) × KTorus).1
            * torusWindow (noP L ε) (z : Tower N (n + m) × KTorus).2
        = carrierEnergy (F ρ) (n + m) (z : Tower N (n + m) × KTorus).1
      rw [window_yes_of_mem_noArc hn, window_no_of_mem_noArc hn, mul_one, mul_zero, zero_add,
        tailRoleEnergy_eq m _ _ _ hz]
      show carrierEnergy (F (ρ * Equiv.swap 0 2 * Equiv.swap 0 2)) (n + m) _ = _
      rw [mul_assoc, Equiv.swap_mul_self, mul_one]

/-! ### The detector and the exchange whose observable the last records choose -/

variable {g : ℝ → ℝ} (F : Equiv.Perm (Fin 3) → Matrix (Fin (N + 1)) (Fin (N + 1)) ℂ)

/-- **The detector whose observable the last `m` records choose**, coupled to the newest
torus's second angle. -/
def tailDetEnergy (hg : Function.Periodic g 1) (m : ℕ) : Tower N (n + m + 1) → ℝ :=
  stepEnergy (carrierEnergy 0 (n + m)) (tailRoleEnergy n r₀ L ε m F) hg

theorem contMDiff_tailDetEnergy (hg : Function.Periodic g 1) (hc : ContDiff ℝ ∞ g) (m : ℕ) :
    ContMDiff 𝓘(ℝ, TModel N (n + m + 1)) 𝓘(ℝ, ℝ) ∞ (tailDetEnergy n r₀ L ε F hg m) :=
  contMDiff_stepEnergy (contMDiff_carrierEnergy 0 (n + m))
    (contMDiff_tailRoleEnergy n r₀ L ε m F) hg hc

/-- **The exchange whose generator the last `m` records choose**, coupled to the newest torus's
first angle. -/
def tailExEnergy (hg : Function.Periodic g 1) (m : ℕ) : Tower N (n + m + 1) → ℝ :=
  stepEnergyFst (carrierEnergy 0 (n + m)) (tailRoleEnergy n r₀ L ε m F) hg

theorem contMDiff_tailExEnergy (hg : Function.Periodic g 1) (hc : ContDiff ℝ ∞ g) (m : ℕ) :
    ContMDiff 𝓘(ℝ, TModel N (n + m + 1)) 𝓘(ℝ, ℝ) ∞ (tailExEnergy n r₀ L ε F hg m) :=
  contMDiff_stepEnergyFst (contMDiff_carrierEnergy 0 (n + m))
    (contMDiff_tailRoleEnergy n r₀ L ε m F) hg hc

theorem isOpen_fst_tailRoleSet (m : ℕ) (ρ : Equiv.Perm (Fin 3)) :
    IsOpen {p : Tower N (n + m + 1) |
      (p : Tower N (n + m) × KTorus).1 ∈ tailRoleSet n r₀ L ε m ρ} := by
  have h1 : Continuous fun z : Tower N (n + m) × KTorus => z.1 := continuous_fst
  have h : IsOpen {p : Tower N (n + m) × KTorus | p.1 ∈ tailRoleSet n r₀ L ε m ρ} :=
    (isOpen_tailRoleSet n r₀ L ε m ρ).preimage h1
  exact h

variable {n r₀ L ε F}

/-- ★★ **The detector that the last records choose.** Where they name the roles `ρ`, the flow
of the fixed energy is, for times `t ≥ 0`, the flow of the detector of `F ρ`. -/
theorem hamiltonianFlow_tailDet (hF : ∀ r, (F r).IsHermitian) (hg : Function.Periodic g 1)
    (hc : ContDiff ℝ ∞ g) (m : ℕ) {ρ : Equiv.Perm (Fin 3)} {s : Tower N (n + m)}
    (hs : s ∈ tailRoleSet n r₀ L ε m ρ) (ψ : KTorus) {t : ℝ} (ht : 0 ≤ t) :
    (towerForm_isSymplectic N (n + m + 1)).hamiltonianFlow
        (contMDiff_tailDetEnergy n r₀ L ε F hg hc m) t ((s, ψ) : Tower N (n + m) × KTorus)
      = (towerForm_isSymplectic N (n + m + 1)).hamiltonianFlow
        (contMDiff_towerCoupledEnergy 0 (F ρ) hg hc (n + m)) t
        ((s, ψ) : Tower N (n + m) × KTorus) := by
  refine (towerForm_isSymplectic N (n + m + 1)).hamiltonianFlow_eq_of_eqOn_isOpen _ _
    (isOpen_fst_tailRoleSet n r₀ L ε m ρ) (fun p hp => ?_) ht (fun u _ _ => ?_) ht le_rfl
  · show carrierEnergy 0 (n + m) (p : Tower N (n + m) × KTorus).1
        + tailRoleEnergy n r₀ L ε m F (p : Tower N (n + m) × KTorus).1
          * torusPotential hg (p : Tower N (n + m) × KTorus).2
      = carrierEnergy 0 (n + m) (p : Tower N (n + m) × KTorus).1
        + carrierEnergy (F ρ) (n + m) (p : Tower N (n + m) × KTorus).1
          * torusPotential hg (p : Tower N (n + m) × KTorus).2
    rw [tailRoleEnergy_eq n r₀ L ε m F ρ _ hp]
  · rw [hamiltonianFlow_towerCoupled Matrix.isHermitian_zero (hF ρ) hg hc u (n + m) s ψ]
    exact setCarrier_mem_tailRoleSet n r₀ L ε m ρ _ s hs

/-- **The exchange that the last records choose.** Where they name the roles `ρ`, the flow of
the fixed energy is, for times `t ≥ 0`, the flow of the exchange of `F ρ`. -/
theorem hamiltonianFlow_tailEx (hF : ∀ r, (F r).IsHermitian) (hg : Function.Periodic g 1)
    (hc : ContDiff ℝ ∞ g) (m : ℕ) {ρ : Equiv.Perm (Fin 3)} {s : Tower N (n + m)}
    (hs : s ∈ tailRoleSet n r₀ L ε m ρ) (ψ : KTorus) {t : ℝ} (ht : 0 ≤ t) :
    (towerForm_isSymplectic N (n + m + 1)).hamiltonianFlow
        (contMDiff_tailExEnergy n r₀ L ε F hg hc m) t ((s, ψ) : Tower N (n + m) × KTorus)
      = (towerForm_isSymplectic N (n + m + 1)).hamiltonianFlow
        (contMDiff_towerCoupledEnergyFst 0 (F ρ) hg hc (n + m)) t
        ((s, ψ) : Tower N (n + m) × KTorus) := by
  refine (towerForm_isSymplectic N (n + m + 1)).hamiltonianFlow_eq_of_eqOn_isOpen _ _
    (isOpen_fst_tailRoleSet n r₀ L ε m ρ) (fun p hp => ?_) ht (fun u _ _ => ?_) ht le_rfl
  · show carrierEnergy 0 (n + m) (p : Tower N (n + m) × KTorus).1
        + tailRoleEnergy n r₀ L ε m F (p : Tower N (n + m) × KTorus).1
          * torusWindow hg (p : Tower N (n + m) × KTorus).2
      = carrierEnergy 0 (n + m) (p : Tower N (n + m) × KTorus).1
        + carrierEnergy (F ρ) (n + m) (p : Tower N (n + m) × KTorus).1
          * torusWindow hg (p : Tower N (n + m) × KTorus).2
    rw [tailRoleEnergy_eq n r₀ L ε m F ρ _ hp]
  · rw [hamiltonianFlow_towerCoupledFst Matrix.isHermitian_zero (hF ρ) hg hc u (n + m) s ψ]
    exact setCarrier_mem_tailRoleSet n r₀ L ε m ρ _ s hs

end TailEnergy

/-! ### Runs with fixed energies appended to any map of the arena -/

section FixedAfter

variable {N : ℕ} (n : ℕ) (r₀ : Equiv.Perm (Fin 3))
  (FP FSy FSn : Equiv.Perm (Fin 3) → Matrix (Fin (N + 1)) (Fin (N + 1)) ℂ) (L ε : ℝ)

/-- **One appended run whose observable and exchanges the last `m` records choose**: three
flows of three energies of the arena, fixed in advance. -/
def tailRun (m : ℕ) (z : Tower N (n + m + 1)) : Tower N (n + m + 1) :=
  (towerForm_isSymplectic N (n + m + 1)).hamiltonianFlow
    (contMDiff_tailExEnergy n r₀ L ε (fun r => exchangeQ (FSn r)) (noP L ε)
      (contDiff_exchangeCtrlNeg _ _) m) Real.pi
    ((towerForm_isSymplectic N (n + m + 1)).hamiltonianFlow
      (contMDiff_tailExEnergy n r₀ L ε (fun r => exchangeQ (FSy r)) (yesP L ε)
        (contDiff_exchangeCtrl _ _) m) Real.pi
      ((towerForm_isSymplectic N (n + m + 1)).hamiltonianFlow
        (contMDiff_tailDetEnergy n r₀ L ε (fun r => binaryB (FP r)) rampF_periodic
          contDiff_rampF m) L z))

theorem isFlowComposite_tailRun (m : ℕ) :
    IsFlowComposite (towerForm_isSymplectic N (n + m + 1)) (tailRun n r₀ FP FSy FSn L ε m) := by
  have h := IsFlowComposite.flow (hβ := towerForm_isSymplectic N (n + m + 1))
    (contMDiff_tailExEnergy n r₀ L ε (fun r => exchangeQ (FSn r)) (noP L ε)
      (contDiff_exchangeCtrlNeg _ _) m) Real.pi
    (IsFlowComposite.flow
      (contMDiff_tailExEnergy n r₀ L ε (fun r => exchangeQ (FSy r)) (yesP L ε)
        (contDiff_exchangeCtrl _ _) m) Real.pi
      (IsFlowComposite.flow
        (contMDiff_tailDetEnergy n r₀ L ε (fun r => binaryB (FP r)) rampF_periodic
          contDiff_rampF m) L
        IsFlowComposite.id))
  exact h

variable {n r₀ FP FSy FSn L ε}

/-- ★★ **Where the last `m` records name the roles `ρ`, the run with fixed energies is the run
of `ρ`.** -/
theorem tailRun_apply (hP : ∀ r, (FP r).IsHermitian) (hSy : ∀ r, (FSy r).IsHermitian)
    (hSn : ∀ r, (FSn r).IsHermitian) (hL : 0 ≤ L) (m : ℕ) {ρ : Equiv.Perm (Fin 3)}
    {s : Tower N (n + m)} (hs : s ∈ tailRoleSet n r₀ L ε m ρ) (ψ : KTorus) :
    tailRun n r₀ FP FSy FSn L ε m ((s, ψ) : Tower N (n + m) × KTorus)
      = towerRun (FP ρ) (FSy ρ) (FSn ρ) L ε (n + m) ((s, ψ) : Tower N (n + m) × KTorus) := by
  have h1 := hamiltonianFlow_towerCoupled Matrix.isHermitian_zero (binaryB_isHermitian (hP ρ))
    rampF_periodic contDiff_rampF L (n + m) s ψ
  have h2 := fun (s' : Tower N (n + m)) (ψ' : KTorus) =>
    hamiltonianFlow_towerCoupledFst Matrix.isHermitian_zero (exchangeQ_isHermitian (hSy ρ))
      (yesP L ε) (contDiff_exchangeCtrl _ _) Real.pi (n + m) s' ψ'
  unfold tailRun towerRun towerExchange towerDetector
  rw [hamiltonianFlow_tailDet (F := fun r => binaryB (FP r))
      (fun r => binaryB_isHermitian (hP r)) rampF_periodic contDiff_rampF m hs ψ hL, h1,
    hamiltonianFlow_tailEx (F := fun r => exchangeQ (FSy r))
      (fun r => exchangeQ_isHermitian (hSy r)) (yesP L ε) (contDiff_exchangeCtrl _ _) m
      (setCarrier_mem_tailRoleSet n r₀ L ε m ρ _ s hs) _ Real.pi_pos.le, h2,
    hamiltonianFlow_tailEx (F := fun r => exchangeQ (FSn r))
      (fun r => exchangeQ_isHermitian (hSn r)) (noP L ε) (contDiff_exchangeCtrlNeg _ _) m
      (setCarrier_mem_tailRoleSet n r₀ L ε m ρ _ _
        (setCarrier_mem_tailRoleSet n r₀ L ε m ρ _ s hs)) _ Real.pi_pos.le]

variable (n r₀ FP FSy FSn L ε)

/-- **A map of the arena with `n + 1` tori, then `m` runs with energies fixed in advance** on
`m` more tori. The first appended run uses the starting roles `r₀`; every later one reads the
records of the appended runs before it. -/
def fixedAfter (f : Tower N n → Tower N n) : ∀ m, Tower N (n + m) → Tower N (n + m)
  | 0 => f
  | m + 1 => fun z =>
    tailRun n r₀ FP FSy FSn L ε m
      ((fixedAfter f m (z : Tower N (n + m) × KTorus).1, (z : Tower N (n + m) × KTorus).2) :
        Tower N (n + m) × KTorus)

variable {n}

/-- ★★ **A composition of flows followed by runs with fixed energies is a composition of
flows** of the larger arena. -/
theorem isFlowComposite_fixedAfter {f : Tower N n → Tower N n}
    (hf : IsFlowComposite (towerForm_isSymplectic N n) f) :
    ∀ m, IsFlowComposite (towerForm_isSymplectic N (n + m))
      (fixedAfter n r₀ FP FSy FSn L ε f m)
  | 0 => hf
  | m + 1 => by
    have hlift : IsFlowComposite (towerForm_isSymplectic N (n + m + 1))
        (Prod.map (fixedAfter n r₀ FP FSy FSn L ε f m) (id : KTorus → KTorus)) :=
      (isFlowComposite_fixedAfter hf m).prodMap
    exact (isFlowComposite_tailRun n r₀ FP FSy FSn L ε m).comp hlift

/-- The map with its appended runs preserves the symplectic volume of the larger arena. -/
theorem measurePreserving_fixedAfter {f : Tower N n → Tower N n}
    (hf : IsFlowComposite (towerForm_isSymplectic N n) f) (m : ℕ) :
    MeasurePreserving (fixedAfter n r₀ FP FSy FSn L ε f m) (towerVolume N (n + m))
      (towerVolume N (n + m)) :=
  (isFlowComposite_fixedAfter r₀ FP FSy FSn L ε hf m).measurePreserving_towerVolume

end FixedAfter

/-! ### The chain of `RegisterChain.lean` with fixed energies, after a map -/

section Bridge

variable {n : ℕ} {L ε : ℝ}

/-- **After appended runs outside their corridors, their records name the chain's roles.** -/
theorem mem_tailRoleSet_chainAfterOnTower (hL : L < 1 / 8) (hε0 : 0 < ε) (hε : ε < L)
    (f : Tower 7 n → Tower 7 n) (s : ChainState) (z : Tower 7 n)
    (hs : s.2 = towerCarrier 7 n (f z)) (qs : ℕ → KTorus) : ∀ m,
    (∀ k < m, chainPointer L (chainStates L ε s qs k) (qs k) ∈ Ioc (3 * L + ε) (4 * L)
      ∨ chainPointer L (chainStates L ε s qs k) (qs k) ∈ Ioc (2 * L) (3 * L - ε)) →
    chainAfterOnTower f L ε s qs m (towerAppend z qs m)
      ∈ tailRoleSet n s.1 L ε m (chainStates L ε s qs m).1
  | 0, _ => rfl
  | m + 1, hout => by
    have ih := mem_tailRoleSet_chainAfterOnTower hL hε0 hε f s z hs qs m
      fun k hk => hout k (Nat.lt_succ_of_lt hk)
    have hcar := towerCarrier_chainAfterOnTower (L := L) (ε := ε) f s z hs qs m
    have hz : (repeatProtocol (chainFP (chainStates L ε s qs m).1)
          (chainFSy (chainStates L ε s qs m).1)
          (chainFSn (chainStates L ε s qs m).1) L ε
          ((chainStates L ε s qs m).2, qs m)).2.1
        = (binaryFlow (chainFP (chainStates L ε s qs m).1) rampF_periodic contDiff_rampF L
          ((chainStates L ε s qs m).2, qs m)).2.1 :=
      repeatProtocol_pointer (chainFSy_isHermitian _) (chainFSn_isHermitian _) L ε _ _
    have hpt : chainAfterOnTower f L ε s qs (m + 1) (towerAppend z qs (m + 1))
        = ((setCarrier 7 (n + m) (repeatProtocol (chainFP (chainStates L ε s qs m).1)
              (chainFSy (chainStates L ε s qs m).1)
              (chainFSn (chainStates L ε s qs m).1) L ε
              ((chainStates L ε s qs m).2, qs m)).1
              (chainAfterOnTower f L ε s qs m (towerAppend z qs m)),
            (repeatProtocol (chainFP (chainStates L ε s qs m).1)
              (chainFSy (chainStates L ε s qs m).1)
              (chainFSn (chainStates L ε s qs m).1) L ε
              ((chainStates L ε s qs m).2, qs m)).2) : Tower 7 (n + m) × KTorus) := by
      unfold chainAfterOnTower at hcar ⊢
      refine (chainAfter_succ (fun _ => bitProj_isHermitian _)
        (fun _ => permMatrix_isHermitian (factorSwap_factorSwap _ _))
        (fun _ => permMatrix_isHermitian (factorSwap_factorSwap _ _)) L ε m
        (towerAppend z qs m) (qs m)).trans ?_
      rw [hcar]
      rfl
    rw [hpt]
    rcases hout m (Nat.lt_succ_self m) with hy | hn
    · have h' : rep (repeatProtocol (chainFP (chainStates L ε s qs m).1)
          (chainFSy (chainStates L ε s qs m).1)
          (chainFSn (chainStates L ε s qs m).1) L ε
          ((chainStates L ε s qs m).2, qs m)).2.1
          ∈ Ioc (3 * L + ε) (4 * L) := by rw [hz]; exact hy
      refine Or.inl ⟨mem_yesArc hL hε0 hε h', ?_⟩
      refine setCarrier_mem_tailRoleSet n s.1 L ε m _ _ _ ?_
      have hr : (chainStates L ε s qs (m + 1)).1 * Equiv.swap 0 1
          = (chainStates L ε s qs m).1 := by
        show (chainStep L ε (chainStates L ε s qs m) (qs m)).1 * Equiv.swap 0 1 = _
        rw [chainStep_roles_yes hy, mul_assoc, Equiv.swap_mul_self, mul_one]
      rw [hr]
      exact ih
    · have h' : rep (repeatProtocol (chainFP (chainStates L ε s qs m).1)
          (chainFSy (chainStates L ε s qs m).1)
          (chainFSn (chainStates L ε s qs m).1) L ε
          ((chainStates L ε s qs m).2, qs m)).2.1
          ∈ Ioc (2 * L) (3 * L - ε) := by rw [hz]; exact hn
      refine Or.inr ⟨mem_noArc hL hε0 hε h', ?_⟩
      refine setCarrier_mem_tailRoleSet n s.1 L ε m _ _ _ ?_
      have hr : (chainStates L ε s qs (m + 1)).1 * Equiv.swap 0 2
          = (chainStates L ε s qs m).1 := by
        show (chainStep L ε (chainStates L ε s qs m) (qs m)).1 * Equiv.swap 0 2 = _
        rw [chainStep_roles_no hε0 hn, mul_assoc, Equiv.swap_mul_self, mul_one]
      rw [hr]
      exact ih

/-- ★★★ **The appended chain with fixed energies is the appended chain.** From every start
whose first `m − 1` chain runs are outside their corridors, `f` followed by `m` runs with
energies fixed in advance gives the same point of the arena as `f` followed by the `m` runs
whose energies were chosen from the records. -/
theorem fixedAfter_eq_chainAfterOnTower (hL0 : 0 < L) (hL : L < 1 / 8) (hε0 : 0 < ε)
    (hε : ε < L) (f : Tower 7 n → Tower 7 n) (s : ChainState) (z : Tower 7 n)
    (hs : s.2 = towerCarrier 7 n (f z)) (qs : ℕ → KTorus) : ∀ m,
    (∀ k, k + 1 < m →
      chainPointer L (chainStates L ε s qs k) (qs k) ∈ Ioc (3 * L + ε) (4 * L)
        ∨ chainPointer L (chainStates L ε s qs k) (qs k) ∈ Ioc (2 * L) (3 * L - ε)) →
    fixedAfter n s.1 chainFP chainFSy chainFSn L ε f m (towerAppend z qs m)
      = chainAfterOnTower f L ε s qs m (towerAppend z qs m)
  | 0, _ => rfl
  | m + 1, hout => by
    have hprev : ∀ k < m,
        chainPointer L (chainStates L ε s qs k) (qs k) ∈ Ioc (3 * L + ε) (4 * L)
          ∨ chainPointer L (chainStates L ε s qs k) (qs k) ∈ Ioc (2 * L) (3 * L - ε) :=
      fun k hk => hout k (Nat.succ_lt_succ hk)
    have ih := fixedAfter_eq_chainAfterOnTower hL0 hL hε0 hε f s z hs qs m
      fun k hk => hprev k (Nat.lt_of_succ_lt hk)
    have hmem := mem_tailRoleSet_chainAfterOnTower hL hε0 hε f s z hs qs m hprev
    show tailRun n s.1 chainFP chainFSy chainFSn L ε m
        ((fixedAfter n s.1 chainFP chainFSy chainFSn L ε f m (towerAppend z qs m), qs m) :
          Tower 7 (n + m) × KTorus) = _
    rw [ih, tailRun_apply chainFP_isHermitian chainFSy_isHermitian chainFSn_isHermitian hL0.le
      m hmem (qs m)]
    rfl

end Bridge

/-! ### The selecting runs, then the chain with fixed energies -/

section SelectThenFixed

variable {L ε δ : ℝ}

/-- **The selecting runs, then the chain with its energies fixed in advance, on one arena.**
It depends on `L`, `ε`, `n` and `m` only: not on the start, the pointers or the records. -/
def selectThenFixedChain (L ε : ℝ) (n m : ℕ) : Tower 7 (n + m) → Tower 7 (n + m) :=
  fixedAfter n (1 : Equiv.Perm (Fin 3)) chainFP chainFSy chainFSn L ε
    (selectTower (bitProj (regYYes \ regNYes)) L n) m

/-- ★★ **The selecting runs and the chain with fixed energies are one finite composition of
Hamiltonian flows of the one arena.** -/
theorem isFlowComposite_selectThenFixedChain (L ε : ℝ) (n m : ℕ) :
    IsFlowComposite (towerForm_isSymplectic 7 (n + m)) (selectThenFixedChain L ε n m) :=
  isFlowComposite_fixedAfter _ _ _ _ L ε (isFlowComposite_selectTower _ L n) m

/-- They preserve the symplectic volume of the arena. -/
theorem measurePreserving_selectThenFixedChain (L ε : ℝ) (n m : ℕ) :
    MeasurePreserving (selectThenFixedChain L ε n m) (towerVolume 7 (n + m))
      (towerVolume 7 (n + m)) :=
  (isFlowComposite_selectThenFixedChain L ε n m).measurePreserving_towerVolume

/-- ★★★ **With fixed energies it is the map of `SelectThenChain.lean`**, from every start whose
first `m − 1` chain runs are outside their corridors. -/
theorem selectThenFixedChain_eq_selectThenChain (hL0 : 0 < L) (hL : L < 1 / 8) (hε0 : 0 < ε)
    (hε : ε < L) (n : ℕ) (z : Tower 7 n) (qs : ℕ → KTorus) (m : ℕ)
    (hout : ∀ k, k + 1 < m →
      chainPointer L (chainStates L ε ((1 : Equiv.Perm (Fin 3)),
          towerCarrier 7 n (selectTower (bitProj (regYYes \ regNYes)) L n z)) qs k) (qs k)
        ∈ Ioc (3 * L + ε) (4 * L)
      ∨ chainPointer L (chainStates L ε ((1 : Equiv.Perm (Fin 3)),
          towerCarrier 7 n (selectTower (bitProj (regYYes \ regNYes)) L n z)) qs k) (qs k)
        ∈ Ioc (2 * L) (3 * L - ε)) :
    selectThenFixedChain L ε n m (towerAppend z qs m)
      = selectThenChain L ε n ((1 : Equiv.Perm (Fin 3)),
          towerCarrier 7 n (selectTower (bitProj (regYYes \ regNYes)) L n z)) qs m
        (towerAppend z qs m) :=
  fixedAfter_eq_chainAfterOnTower hL0 hL hε0 hε
    (selectTower (bitProj (regYYes \ regNYes)) L n) ((1 : Equiv.Perm (Fin 3)),
      towerCarrier 7 n (selectTower (bitProj (regYYes \ regNYes)) L n z)) z rfl qs m hout

/-- ★★★ **On the selected starts whose chain runs are outside their corridors, the map with
fixed energies is the map whose energies were chosen from the records.** -/
theorem selectedOutside_fixed_eq (hL0 : 0 < L) (hL : L < 1 / 8) (hε0 : 0 < ε) (hε : ε < L)
    (n m : ℕ) (D : Set (CPN (7 + 1))) (z : Tower 7 n) (qs : ℕ → KTorus)
    (hw : towerAppend z qs m ∈ selectedOutside L ε n m D) :
    selectThenFixedChain L ε n m (towerAppend z qs m)
      = selectThenChain L ε n ((1 : Equiv.Perm (Fin 3)),
          towerCarrier 7 n (selectTower (bitProj (regYYes \ regNYes)) L n z)) qs m
        (towerAppend z qs m) := by
  obtain ⟨-, b, hb⟩ := hw
  rw [towerRestrict_towerAppend] at hb
  have hf : (fun j : Fin m => towerPointers 7 (n + m) (towerAppend z qs m)
      ⟨n + 1 + j, by omega⟩) = fun j : Fin m => qs j :=
    funext fun j => towerPointers_towerAppend z qs m j j.2
  rw [hf] at hb
  have hst := chainHistory_states m _ qs b hb
  exact selectThenFixedChain_eq_selectThenChain hL0 hL hε0 hε n z qs m fun k hk =>
    chainPointer_of_mem_chainBranch (hst ⟨k, Nat.lt_of_succ_lt hk⟩)

/-- ★★★ **The selection and the chain with fixed energies: the repeat bound.** Take a selected
start whose carrier has weight at least `1 − δ` on "the register `y` holds `1` and the register
`n` holds `0`" and whose `m` chain runs are all outside their corridors. Then the one map with
energies fixed in advance ends at the chain's carrier, and the repeat of the next measurement
contradicts its first outcome on a fraction at most `δ` of the ready pointers. -/
theorem selectedOutside_fixed_repeat (hL0 : 0 < L) (hL : L < 1 / 8) (hε0 : 0 < ε) (hε : ε < L)
    (n m : ℕ) (z : Tower 7 n) (qs : ℕ → KTorus)
    (hw : towerAppend z qs m ∈ selectedOutside L ε n m
      {x | 1 - δ ≤ expectation (bitProj (regYYes \ regNYes)) x}) :
    towerCarrier 7 (n + m) (selectThenFixedChain L ε n m (towerAppend z qs m))
      = (chainStates L ε ((1 : Equiv.Perm (Fin 3)),
          towerCarrier 7 n (selectTower (bitProj (regYYes \ regNYes)) L n z)) qs m).2
    ∧ ChainRepeatBound L ε δ (chainStates L ε ((1 : Equiv.Perm (Fin 3)),
        towerCarrier 7 n (selectTower (bitProj (regYYes \ regNYes)) L n z)) qs m) := by
  have heq := selectedOutside_fixed_eq hL0 hL hε0 hε n m _ z qs hw
  have h := selectedOutside_repeat hL0 hL hε0 hε n m z qs hw
  exact ⟨(congrArg (towerCarrier 7 (n + m)) heq).trans h.1, h.2⟩

end SelectThenFixed

end CSD.RecordLayer

end
