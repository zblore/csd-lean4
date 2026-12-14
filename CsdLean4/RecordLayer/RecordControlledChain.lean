/-
Copyright (c) 2026 Zayn Blore. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zayn Blore
-/
module

public import CsdLean4.RecordLayer.TowerChain
public import CsdLean4.Mathlib.Geometry.Manifold.HamiltonianFlowLocality

/-!
# RecordLayer/RecordControlledChain: the chain with its energies fixed in advance

**TERM-SCOPE(Hamiltonian)** — this module uses the *restricted* sense of "Hamiltonian";
`specs/TERMS.md` records what is backed and what is not.

**Category:** 7-SigmaLayer (dynamical measurement). The author's programme of 2026-12-13
("Physical origin of quantum measurement"), Task 4, the chain on one arena. BACKLOG #445.

In `TowerChain.lean` the projector and the exchanges of run `k` are those that the roles before
run `k` name, and the roles depend on the earlier outcomes. So the energies of a later run were
chosen from outside, by reading the earlier records. Here they are fixed in advance.

`roleEnergy` is an energy of the arena with `n + 1` tori that reads every torus's record angle
through the smooth control of the exchange and its complement, and weighs the carrier energies
`−2⟨F r⟩` of all role assignments `r` accordingly. Where every record angle is on one of the two
open arcs `yesArc`, `noArc` on which the control is flat, exactly one role assignment has
weight `1` (`roleEnergy_eq`), and that holds on an open set (`isOpen_roleSet`) which no flow
of the carrier leaves (`setCarrier_mem_roleSet`).

The detector and the exchanges of run `n + 1` take `roleEnergy` as their carrier observable
(`ctrlDetEnergy`, `ctrlExEnergy`). On that open set their flows are the flows of the run that
the records name (`hamiltonianFlow_ctrlDet`, `hamiltonianFlow_ctrlEx`, `ctrlRun_apply`), by
the locality of Hamiltonian flows.

**The chain.** `fixedChain` is the chain with these energies. They depend on the starting
roles, `L` and `ε` only. It is a finite composition of Hamiltonian flows of the one arena
(`isFlowComposite_ctrlChain`), and from every start whose runs are all outside their corridors
it is the chain of `TowerChain.lean` (`fixedChain_eq_chainOnTower`).

## Main results

* `yesArc`, `noArc`, `mem_yesArc`, `mem_noArc`.
* `roleEnergy`, `contMDiff_roleEnergy`, `roleSet`, `isOpen_roleSet`, `setCarrier_mem_roleSet`,
  ★★ `roleEnergy_eq`.
* `ctrlDetEnergy`, `ctrlExEnergy`, ★★★ `hamiltonianFlow_ctrlDet`, `hamiltonianFlow_ctrlEx`.
* `ctrlRun`, ★★★ `ctrlRun_apply`, `ctrlChain`, ★★ `isFlowComposite_ctrlChain`.
* `OutsideUpTo`, `mem_roleSet_chainOnTower`, ★★★ `fixedChain_eq_chainOnTower`.

## Exact scope

* **Outside the corridors only.** The equality with the earlier chain is for starts whose runs
  all have their first pointer outside the corridor. Inside a corridor the control is between
  `0` and `1`, the energy is a mixture of two runs' energies, it moves the older torus's second
  angle, and nothing is proved.
* **Forward times.** The locality theorem used is for times `≥ 0`; the durations `L` and `π`
  are.
* Still `3 (n + 1)` flows in sequence, switched from outside. What is fixed in advance is each
  flow's energy, not the switching. `RecordLayer/ClockedChain.lean` puts the switching inside:
  the chain is the time-`1` map of one energy with two clock tori.
* The first run needs no control: its roles are the starting roles.
* No measure statement here; see `RecordLayer/TowerChainVolume.lean`.
* The detector's calibration (UA-24) is assumed. The weight is not derived.

## References

`RecordLayer/TowerChain.lean` (`towerRun`, `towerChain`, `chainOnTower`, `chainStates`);
`LF4/PointerTower.lean` (`Tower`, `carrierEnergy`, `hamiltonianFlow_towerCoupled`,
`IsFlowComposite`); `Mathlib/Geometry/Manifold/HamiltonianFlowLocality.lean`
(`IsSymplectic.hamiltonianFlow_eq_of_eqOn_isOpen`);
`RecordLayer/RepeatableBinaryMeasurement.lean` (`exchangeCtrl`, `exchangeCtrl_eq_one`,
`exchangeCtrl_eq_zero`); `RecordLayer/RegisterChain.lean` (`chainStep`, `chainPointer`);
`specs/unified-record-spacetime-plan.md` (UA-24); `specs/BACKLOG.md` #445;
`specs/future-work.md`.
-/

@[expose] public section

noncomputable section

open Projectivization MeasureTheory Set Filter CSD.LF4 DifferentialForm
open scoped Manifold ContDiff LinearAlgebra.Projectivization Matrix.Norms.L2Operator Topology
open scoped Matrix ENNReal

namespace CSD.RecordLayer

/-! ### The two arcs on which the control is flat -/

section Arcs

variable (L ε : ℝ)

theorem yesP : Function.Periodic (exchangeCtrl (3 * L - ε / 2) (3 * L + ε / 2)) 1 :=
  exchangeCtrl_periodic _ _

theorem noP : Function.Periodic (exchangeCtrlNeg (3 * L - ε / 2) (3 * L + ε / 2)) 1 :=
  exchangeCtrlNeg_periodic _ _

/-- The open set of record angles around which the control is `1`. -/
def yesArc : Set (AddCircle (1 : ℝ)) := interior {φ | (yesP L ε).lift φ = 1}

/-- The open set of record angles around which the control is `0`. -/
def noArc : Set (AddCircle (1 : ℝ)) := interior {φ | (yesP L ε).lift φ = 0}

theorem isOpen_yesArc : IsOpen (yesArc L ε) := isOpen_interior

theorem isOpen_noArc : IsOpen (noArc L ε) := isOpen_interior

variable {L ε}

theorem noP_lift (φ : AddCircle (1 : ℝ)) : (noP L ε).lift φ = 1 - (yesP L ε).lift φ := by
  induction φ using QuotientAddGroup.induction_on with
  | H x => rfl

theorem window_yes_of_mem_yesArc {θ : KTorus} (h : θ.1 ∈ yesArc L ε) :
    torusWindow (yesP L ε) θ = 1 :=
  interior_subset (s := {φ | (yesP L ε).lift φ = 1}) h

theorem window_no_of_mem_yesArc {θ : KTorus} (h : θ.1 ∈ yesArc L ε) :
    torusWindow (noP L ε) θ = 0 := by
  show (noP L ε).lift θ.1 = 0
  rw [noP_lift, show (yesP L ε).lift θ.1 = 1 from window_yes_of_mem_yesArc h, sub_self]

theorem window_yes_of_mem_noArc {θ : KTorus} (h : θ.1 ∈ noArc L ε) :
    torusWindow (yesP L ε) θ = 0 :=
  interior_subset (s := {φ | (yesP L ε).lift φ = 0}) h

theorem window_no_of_mem_noArc {θ : KTorus} (h : θ.1 ∈ noArc L ε) :
    torusWindow (noP L ε) θ = 1 := by
  show (noP L ε).lift θ.1 = 1
  rw [noP_lift, show (yesP L ε).lift θ.1 = 0 from window_yes_of_mem_noArc h, sub_zero]

/-- A record angle outside the corridor on the `Yes` side is on the `Yes` arc. -/
theorem mem_yesArc (hL : L < 1 / 8) (hε0 : 0 < ε) (hε : ε < L) {φ : AddCircle (1 : ℝ)}
    (h : rep φ ∈ Ioc (3 * L + ε) (4 * L)) : φ ∈ yesArc L ε := by
  have hopen : IsOpen ((fun x : ℝ => (x : AddCircle (1 : ℝ))) '' Ioo (3 * L + ε / 2) (1 / 2)) :=
    QuotientAddGroup.isOpenMap_coe _ isOpen_Ioo
  refine interior_maximal ?_ hopen ⟨rep φ, ⟨by linarith [h.1], by linarith [h.2]⟩, coe_rep φ⟩
  rintro _ ⟨x, hx, rfl⟩
  show (yesP L ε).lift (x : AddCircle (1 : ℝ)) = 1
  rw [Function.Periodic.lift_coe]
  exact exchangeCtrl_eq_one (by linarith) (by linarith) hx.1.le hx.2.le

/-- A record angle outside the corridor on the `No` side is on the `No` arc. -/
theorem mem_noArc (hL : L < 1 / 8) (hε0 : 0 < ε) (hε : ε < L) {φ : AddCircle (1 : ℝ)}
    (h : rep φ ∈ Ioc (2 * L) (3 * L - ε)) : φ ∈ noArc L ε := by
  have hopen : IsOpen ((fun x : ℝ => (x : AddCircle (1 : ℝ))) '' Ioo 0 (3 * L - ε / 2)) :=
    QuotientAddGroup.isOpenMap_coe _ isOpen_Ioo
  refine interior_maximal ?_ hopen ⟨rep φ, ⟨by linarith [h.1], by linarith [h.2]⟩, coe_rep φ⟩
  rintro _ ⟨x, hx, rfl⟩
  show (yesP L ε).lift (x : AddCircle (1 : ℝ)) = 0
  rw [Function.Periodic.lift_coe]
  exact exchangeCtrl_eq_zero (by linarith) (by linarith) hx.1.le hx.2.le

end Arcs

/-! ### The carrier energy that the records choose -/

section RoleEnergy

variable {N : ℕ} (r₀ : Equiv.Perm (Fin 3)) (L ε : ℝ)

/-- **The carrier energy that the records choose.** `F r` is the matrix for the role assignment
`r`. Each torus's record angle is read through the control: weight `control` to the roles after
`Yes`, weight `1 − control` to the roles after `No`. -/
def roleEnergy : ∀ n, (Equiv.Perm (Fin 3) → Matrix (Fin (N + 1)) (Fin (N + 1)) ℂ) →
    Tower N n → ℝ
  | 0, F => fun z =>
    schrodingerHamiltonian (F (r₀ * Equiv.swap 0 1)) (z : KSigma (N + 1)).1
        * torusWindow (yesP L ε) (z : KSigma (N + 1)).2
      + schrodingerHamiltonian (F (r₀ * Equiv.swap 0 2)) (z : KSigma (N + 1)).1
        * torusWindow (noP L ε) (z : KSigma (N + 1)).2
  | n + 1, F => fun z =>
    roleEnergy n (fun r => F (r * Equiv.swap 0 1)) (z : Tower N n × KTorus).1
        * torusWindow (yesP L ε) (z : Tower N n × KTorus).2
      + roleEnergy n (fun r => F (r * Equiv.swap 0 2)) (z : Tower N n × KTorus).1
        * torusWindow (noP L ε) (z : Tower N n × KTorus).2

theorem contMDiff_roleEnergy : ∀ (n : ℕ)
    (F : Equiv.Perm (Fin 3) → Matrix (Fin (N + 1)) (Fin (N + 1)) ℂ),
    ContMDiff 𝓘(ℝ, TModel N n) 𝓘(ℝ, ℝ) ∞ (roleEnergy r₀ L ε n F)
  | 0, F =>
    (contMDiff_windowTerm (contMDiff_schrodingerHamiltonian (F (r₀ * Equiv.swap 0 1)))
        (yesP L ε) (contDiff_exchangeCtrl _ _)).add
      (contMDiff_windowTerm (contMDiff_schrodingerHamiltonian (F (r₀ * Equiv.swap 0 2)))
        (noP L ε) (contDiff_exchangeCtrlNeg _ _))
  | n + 1, _ =>
    (contMDiff_windowTerm (contMDiff_roleEnergy n _) (yesP L ε)
        (contDiff_exchangeCtrl _ _)).add
      (contMDiff_windowTerm (contMDiff_roleEnergy n _) (noP L ε)
        (contDiff_exchangeCtrlNeg _ _))

/-- **The points whose records name the roles `ρ`**: every record angle is on one of the two
arcs, and the swaps they name take the starting roles `r₀` to `ρ`. -/
def roleSet : ∀ n, Equiv.Perm (Fin 3) → Set (Tower N n)
  | 0, ρ => {z | ((z : KSigma (N + 1)).2.1 ∈ yesArc L ε ∧ ρ = r₀ * Equiv.swap 0 1)
      ∨ ((z : KSigma (N + 1)).2.1 ∈ noArc L ε ∧ ρ = r₀ * Equiv.swap 0 2)}
  | n + 1, ρ => {z | ((z : Tower N n × KTorus).2.1 ∈ yesArc L ε
        ∧ (z : Tower N n × KTorus).1 ∈ roleSet n (ρ * Equiv.swap 0 1))
      ∨ ((z : Tower N n × KTorus).2.1 ∈ noArc L ε
        ∧ (z : Tower N n × KTorus).1 ∈ roleSet n (ρ * Equiv.swap 0 2))}

theorem isOpen_roleSet : ∀ (n : ℕ) (ρ : Equiv.Perm (Fin 3)),
    IsOpen (roleSet (N := N) r₀ L ε n ρ)
  | 0, ρ => by
    have hc : Continuous fun z : KSigma (N + 1) => z.2.1 := continuous_fst.comp continuous_snd
    exact (((isOpen_yesArc L ε).preimage hc).inter isOpen_const).union
      (((isOpen_noArc L ε).preimage hc).inter isOpen_const)
  | n + 1, ρ => by
    have hc : Continuous fun z : Tower N n × KTorus => z.2.1 :=
      continuous_fst.comp continuous_snd
    have h1 : Continuous fun z : Tower N n × KTorus => z.1 := continuous_fst
    have h : IsOpen {z : Tower N n × KTorus | (z.2.1 ∈ yesArc L ε
          ∧ z.1 ∈ roleSet r₀ L ε n (ρ * Equiv.swap 0 1))
        ∨ (z.2.1 ∈ noArc L ε ∧ z.1 ∈ roleSet r₀ L ε n (ρ * Equiv.swap 0 2))} :=
      (((isOpen_yesArc L ε).preimage hc).inter ((isOpen_roleSet n _).preimage h1)).union
        (((isOpen_noArc L ε).preimage hc).inter ((isOpen_roleSet n _).preimage h1))
    exact h

/-- Changing the carrier does not change which roles the records name. -/
theorem setCarrier_mem_roleSet : ∀ (n : ℕ) (ρ : Equiv.Perm (Fin 3)) (x : CPN (N + 1))
    (z : Tower N n), z ∈ roleSet r₀ L ε n ρ → setCarrier N n x z ∈ roleSet r₀ L ε n ρ
  | 0, _, _, _ => fun h => h
  | n + 1, _, x, z => fun h =>
    h.imp (And.imp_right (setCarrier_mem_roleSet n _ x (z : Tower N n × KTorus).1))
      (And.imp_right (setCarrier_mem_roleSet n _ x (z : Tower N n × KTorus).1))

/-- ★★ **Where the records name the roles `ρ`, the chosen energy is the carrier energy of
`F ρ`.** -/
theorem roleEnergy_eq : ∀ (n : ℕ)
    (F : Equiv.Perm (Fin 3) → Matrix (Fin (N + 1)) (Fin (N + 1)) ℂ) (ρ : Equiv.Perm (Fin 3))
    (z : Tower N n), z ∈ roleSet r₀ L ε n ρ →
      roleEnergy r₀ L ε n F z = carrierEnergy (F ρ) n z
  | 0, F, ρ, z => by
    rintro (⟨hy, rfl⟩ | ⟨hn, rfl⟩)
    · show schrodingerHamiltonian (F (r₀ * Equiv.swap 0 1)) (z : KSigma (N + 1)).1
            * torusWindow (yesP L ε) (z : KSigma (N + 1)).2
          + schrodingerHamiltonian (F (r₀ * Equiv.swap 0 2)) (z : KSigma (N + 1)).1
            * torusWindow (noP L ε) (z : KSigma (N + 1)).2
        = schrodingerHamiltonian (F (r₀ * Equiv.swap 0 1)) (z : KSigma (N + 1)).1
      rw [window_yes_of_mem_yesArc hy, window_no_of_mem_yesArc hy, mul_one, mul_zero, add_zero]
    · show schrodingerHamiltonian (F (r₀ * Equiv.swap 0 1)) (z : KSigma (N + 1)).1
            * torusWindow (yesP L ε) (z : KSigma (N + 1)).2
          + schrodingerHamiltonian (F (r₀ * Equiv.swap 0 2)) (z : KSigma (N + 1)).1
            * torusWindow (noP L ε) (z : KSigma (N + 1)).2
        = schrodingerHamiltonian (F (r₀ * Equiv.swap 0 2)) (z : KSigma (N + 1)).1
      rw [window_yes_of_mem_noArc hn, window_no_of_mem_noArc hn, mul_one, mul_zero, zero_add]
  | n + 1, F, ρ, z => by
    rintro (⟨hy, hz⟩ | ⟨hn, hz⟩)
    · show roleEnergy r₀ L ε n (fun r => F (r * Equiv.swap 0 1)) (z : Tower N n × KTorus).1
            * torusWindow (yesP L ε) (z : Tower N n × KTorus).2
          + roleEnergy r₀ L ε n (fun r => F (r * Equiv.swap 0 2)) (z : Tower N n × KTorus).1
            * torusWindow (noP L ε) (z : Tower N n × KTorus).2
        = carrierEnergy (F ρ) n (z : Tower N n × KTorus).1
      rw [window_yes_of_mem_yesArc hy, window_no_of_mem_yesArc hy, mul_one, mul_zero, add_zero,
        roleEnergy_eq n _ _ _ hz]
      show carrierEnergy (F (ρ * Equiv.swap 0 1 * Equiv.swap 0 1)) n _ = _
      rw [mul_assoc, Equiv.swap_mul_self, mul_one]
    · show roleEnergy r₀ L ε n (fun r => F (r * Equiv.swap 0 1)) (z : Tower N n × KTorus).1
            * torusWindow (yesP L ε) (z : Tower N n × KTorus).2
          + roleEnergy r₀ L ε n (fun r => F (r * Equiv.swap 0 2)) (z : Tower N n × KTorus).1
            * torusWindow (noP L ε) (z : Tower N n × KTorus).2
        = carrierEnergy (F ρ) n (z : Tower N n × KTorus).1
      rw [window_yes_of_mem_noArc hn, window_no_of_mem_noArc hn, mul_one, mul_zero, zero_add,
        roleEnergy_eq n _ _ _ hz]
      show carrierEnergy (F (ρ * Equiv.swap 0 2 * Equiv.swap 0 2)) n _ = _
      rw [mul_assoc, Equiv.swap_mul_self, mul_one]

/-! ### The detector and the exchange whose observable the records choose -/

variable {g : ℝ → ℝ} (F : Equiv.Perm (Fin 3) → Matrix (Fin (N + 1)) (Fin (N + 1)) ℂ)

/-- **The detector whose observable the earlier records choose**, coupled to the newest
torus's second angle. -/
def ctrlDetEnergy (hg : Function.Periodic g 1) (n : ℕ) : Tower N (n + 1) → ℝ :=
  stepEnergy (carrierEnergy 0 n) (roleEnergy r₀ L ε n F) hg

theorem contMDiff_ctrlDetEnergy (hg : Function.Periodic g 1) (hc : ContDiff ℝ ∞ g) (n : ℕ) :
    ContMDiff 𝓘(ℝ, TModel N (n + 1)) 𝓘(ℝ, ℝ) ∞ (ctrlDetEnergy r₀ L ε F hg n) :=
  contMDiff_stepEnergy (contMDiff_carrierEnergy 0 n) (contMDiff_roleEnergy r₀ L ε n F) hg hc

/-- **The exchange whose generator the earlier records choose**, coupled to the newest torus's
first angle. -/
def ctrlExEnergy (hg : Function.Periodic g 1) (n : ℕ) : Tower N (n + 1) → ℝ :=
  stepEnergyFst (carrierEnergy 0 n) (roleEnergy r₀ L ε n F) hg

theorem contMDiff_ctrlExEnergy (hg : Function.Periodic g 1) (hc : ContDiff ℝ ∞ g) (n : ℕ) :
    ContMDiff 𝓘(ℝ, TModel N (n + 1)) 𝓘(ℝ, ℝ) ∞ (ctrlExEnergy r₀ L ε F hg n) :=
  contMDiff_stepEnergyFst (contMDiff_carrierEnergy 0 n) (contMDiff_roleEnergy r₀ L ε n F) hg hc

theorem isOpen_fst_roleSet (n : ℕ) (ρ : Equiv.Perm (Fin 3)) :
    IsOpen {p : Tower N (n + 1) | (p : Tower N n × KTorus).1 ∈ roleSet r₀ L ε n ρ} := by
  have h1 : Continuous fun z : Tower N n × KTorus => z.1 := continuous_fst
  have h : IsOpen {p : Tower N n × KTorus | p.1 ∈ roleSet r₀ L ε n ρ} :=
    (isOpen_roleSet r₀ L ε n ρ).preimage h1
  exact h

variable {r₀ L ε F}

/-- ★★★ **The detector that the records choose.** Where the earlier records name the roles
`ρ`, the flow of the fixed energy is, for times `t ≥ 0`, the flow of the detector of `F ρ`. -/
theorem hamiltonianFlow_ctrlDet (hF : ∀ r, (F r).IsHermitian) (hg : Function.Periodic g 1)
    (hc : ContDiff ℝ ∞ g) (n : ℕ) {ρ : Equiv.Perm (Fin 3)} {s : Tower N n}
    (hs : s ∈ roleSet r₀ L ε n ρ) (ψ : KTorus) {t : ℝ} (ht : 0 ≤ t) :
    (towerForm_isSymplectic N (n + 1)).hamiltonianFlow
        (contMDiff_ctrlDetEnergy r₀ L ε F hg hc n) t ((s, ψ) : Tower N n × KTorus)
      = (towerForm_isSymplectic N (n + 1)).hamiltonianFlow
        (contMDiff_towerCoupledEnergy 0 (F ρ) hg hc n) t ((s, ψ) : Tower N n × KTorus) := by
  refine (towerForm_isSymplectic N (n + 1)).hamiltonianFlow_eq_of_eqOn_isOpen _ _
    (isOpen_fst_roleSet r₀ L ε n ρ) (fun p hp => ?_) ht (fun u _ _ => ?_) ht le_rfl
  · show carrierEnergy 0 n (p : Tower N n × KTorus).1
        + roleEnergy r₀ L ε n F (p : Tower N n × KTorus).1
          * torusPotential hg (p : Tower N n × KTorus).2
      = carrierEnergy 0 n (p : Tower N n × KTorus).1
        + carrierEnergy (F ρ) n (p : Tower N n × KTorus).1
          * torusPotential hg (p : Tower N n × KTorus).2
    rw [roleEnergy_eq r₀ L ε n F ρ _ hp]
  · rw [hamiltonianFlow_towerCoupled Matrix.isHermitian_zero (hF ρ) hg hc u n s ψ]
    exact setCarrier_mem_roleSet r₀ L ε n ρ _ s hs

/-- ★★★ **The exchange that the records choose.** Where the earlier records name the roles
`ρ`, the flow of the fixed energy is, for times `t ≥ 0`, the flow of the exchange of `F ρ`. -/
theorem hamiltonianFlow_ctrlEx (hF : ∀ r, (F r).IsHermitian) (hg : Function.Periodic g 1)
    (hc : ContDiff ℝ ∞ g) (n : ℕ) {ρ : Equiv.Perm (Fin 3)} {s : Tower N n}
    (hs : s ∈ roleSet r₀ L ε n ρ) (ψ : KTorus) {t : ℝ} (ht : 0 ≤ t) :
    (towerForm_isSymplectic N (n + 1)).hamiltonianFlow
        (contMDiff_ctrlExEnergy r₀ L ε F hg hc n) t ((s, ψ) : Tower N n × KTorus)
      = (towerForm_isSymplectic N (n + 1)).hamiltonianFlow
        (contMDiff_towerCoupledEnergyFst 0 (F ρ) hg hc n) t ((s, ψ) : Tower N n × KTorus) := by
  refine (towerForm_isSymplectic N (n + 1)).hamiltonianFlow_eq_of_eqOn_isOpen _ _
    (isOpen_fst_roleSet r₀ L ε n ρ) (fun p hp => ?_) ht (fun u _ _ => ?_) ht le_rfl
  · show carrierEnergy 0 n (p : Tower N n × KTorus).1
        + roleEnergy r₀ L ε n F (p : Tower N n × KTorus).1
          * torusWindow hg (p : Tower N n × KTorus).2
      = carrierEnergy 0 n (p : Tower N n × KTorus).1
        + carrierEnergy (F ρ) n (p : Tower N n × KTorus).1
          * torusWindow hg (p : Tower N n × KTorus).2
    rw [roleEnergy_eq r₀ L ε n F ρ _ hp]
  · rw [hamiltonianFlow_towerCoupledFst Matrix.isHermitian_zero (hF ρ) hg hc u n s ψ]
    exact setCarrier_mem_roleSet r₀ L ε n ρ _ s hs

end RoleEnergy

/-! ### The run and the chain with fixed energies -/

section CtrlChain

variable {N : ℕ} (r₀ : Equiv.Perm (Fin 3))
  (FP FSy FSn : Equiv.Perm (Fin 3) → Matrix (Fin (N + 1)) (Fin (N + 1)) ℂ) (L ε : ℝ)

/-- **One run whose observable and exchanges the earlier records choose**: three flows of three
energies of the arena, fixed in advance. -/
def ctrlRun (n : ℕ) (z : Tower N (n + 1)) : Tower N (n + 1) :=
  (towerForm_isSymplectic N (n + 1)).hamiltonianFlow
    (contMDiff_ctrlExEnergy r₀ L ε (fun r => exchangeQ (FSn r)) (noP L ε)
      (contDiff_exchangeCtrlNeg _ _) n) Real.pi
    ((towerForm_isSymplectic N (n + 1)).hamiltonianFlow
      (contMDiff_ctrlExEnergy r₀ L ε (fun r => exchangeQ (FSy r)) (yesP L ε)
        (contDiff_exchangeCtrl _ _) n) Real.pi
      ((towerForm_isSymplectic N (n + 1)).hamiltonianFlow
        (contMDiff_ctrlDetEnergy r₀ L ε (fun r => binaryB (FP r)) rampF_periodic
          contDiff_rampF n) L z))

variable {r₀ FP FSy FSn L ε}

/-- ★★★ **Where the earlier records name the roles `ρ`, the run with fixed energies is the run
of `ρ`.** -/
theorem ctrlRun_apply (hP : ∀ r, (FP r).IsHermitian) (hSy : ∀ r, (FSy r).IsHermitian)
    (hSn : ∀ r, (FSn r).IsHermitian) (hL : 0 ≤ L) (n : ℕ) {ρ : Equiv.Perm (Fin 3)}
    {s : Tower N n} (hs : s ∈ roleSet r₀ L ε n ρ) (ψ : KTorus) :
    ctrlRun r₀ FP FSy FSn L ε n ((s, ψ) : Tower N n × KTorus)
      = towerRun (FP ρ) (FSy ρ) (FSn ρ) L ε n ((s, ψ) : Tower N n × KTorus) := by
  have h1 := hamiltonianFlow_towerCoupled Matrix.isHermitian_zero (binaryB_isHermitian (hP ρ))
    rampF_periodic contDiff_rampF L n s ψ
  have h2 := fun (s' : Tower N n) (ψ' : KTorus) =>
    hamiltonianFlow_towerCoupledFst Matrix.isHermitian_zero (exchangeQ_isHermitian (hSy ρ))
      (yesP L ε) (contDiff_exchangeCtrl _ _) Real.pi n s' ψ'
  unfold ctrlRun towerRun towerExchange towerDetector
  rw [hamiltonianFlow_ctrlDet (F := fun r => binaryB (FP r))
      (fun r => binaryB_isHermitian (hP r)) rampF_periodic contDiff_rampF n hs ψ hL, h1,
    hamiltonianFlow_ctrlEx (F := fun r => exchangeQ (FSy r))
      (fun r => exchangeQ_isHermitian (hSy r)) (yesP L ε) (contDiff_exchangeCtrl _ _) n
      (setCarrier_mem_roleSet r₀ L ε n ρ _ s hs) _ Real.pi_pos.le, h2,
    hamiltonianFlow_ctrlEx (F := fun r => exchangeQ (FSn r))
      (fun r => exchangeQ_isHermitian (hSn r)) (noP L ε) (contDiff_exchangeCtrlNeg _ _) n
      (setCarrier_mem_roleSet r₀ L ε n ρ _ _ (setCarrier_mem_roleSet r₀ L ε n ρ _ s hs)) _
      Real.pi_pos.le]

variable (r₀ FP FSy FSn L ε)

/-- **The chain with its energies fixed in advance.** The first run uses the starting roles;
every later run reads the earlier records. -/
def ctrlChain : ∀ n, Tower N n → Tower N n
  | 0 => repeatProtocol (FP r₀) (FSy r₀) (FSn r₀) L ε
  | n + 1 => fun z =>
    ctrlRun r₀ FP FSy FSn L ε n
      ((ctrlChain n (z : Tower N n × KTorus).1, (z : Tower N n × KTorus).2) :
        Tower N n × KTorus)

/-- ★★ **The chain with fixed energies is a finite composition of Hamiltonian flows of the one
arena.** -/
theorem isFlowComposite_ctrlChain :
    ∀ n, IsFlowComposite (towerForm_isSymplectic N n) (ctrlChain r₀ FP FSy FSn L ε n)
  | 0 => by
    have h := IsFlowComposite.flow (hβ := arenaForm_isSymplectic N)
      (contMDiff_coupledEnergyFst 0 (exchangeQ (FSn r₀))
        (exchangeCtrlNeg_periodic (3 * L - ε / 2) (3 * L + ε / 2))
        (contDiff_exchangeCtrlNeg _ _)) Real.pi
      (IsFlowComposite.flow
        (contMDiff_coupledEnergyFst 0 (exchangeQ (FSy r₀))
          (exchangeCtrl_periodic (3 * L - ε / 2) (3 * L + ε / 2))
          (contDiff_exchangeCtrl _ _)) Real.pi
        (IsFlowComposite.flow
          (contMDiff_coupledEnergy 0 (binaryB (FP r₀)) rampF_periodic contDiff_rampF) L
          IsFlowComposite.id))
    exact h
  | n + 1 => by
    have hrun : IsFlowComposite (towerForm_isSymplectic N (n + 1))
        (ctrlRun r₀ FP FSy FSn L ε n) := by
      have h := IsFlowComposite.flow (hβ := towerForm_isSymplectic N (n + 1))
        (contMDiff_ctrlExEnergy r₀ L ε (fun r => exchangeQ (FSn r)) (noP L ε)
          (contDiff_exchangeCtrlNeg _ _) n) Real.pi
        (IsFlowComposite.flow
          (contMDiff_ctrlExEnergy r₀ L ε (fun r => exchangeQ (FSy r)) (yesP L ε)
            (contDiff_exchangeCtrl _ _) n) Real.pi
          (IsFlowComposite.flow
            (contMDiff_ctrlDetEnergy r₀ L ε (fun r => binaryB (FP r)) rampF_periodic
              contDiff_rampF n) L
            IsFlowComposite.id))
      exact h
    have hlift : IsFlowComposite (towerForm_isSymplectic N (n + 1))
        (Prod.map (ctrlChain r₀ FP FSy FSn L ε n) (id : KTorus → KTorus)) :=
      (isFlowComposite_ctrlChain n).prodMap
    exact hrun.comp hlift

end CtrlChain

/-! ### The chain of `RegisterChain.lean` with fixed energies -/

section Fixed

/-- The projector that the roles `r` name: the measured factor holds `1`. -/
def chainFP (r : Equiv.Perm (Fin 3)) : Matrix (Fin (7 + 1)) (Fin (7 + 1)) ℂ :=
  bitProj (factorYes (r 0))

/-- The exchange of the measured factor and the register of `1`, for the roles `r`. -/
def chainFSy (r : Equiv.Perm (Fin 3)) : Matrix (Fin (7 + 1)) (Fin (7 + 1)) ℂ :=
  (factorSwap (r 0) (r 1)).permMatrix ℂ

/-- The exchange of the measured factor and the register of `0`, for the roles `r`. -/
def chainFSn (r : Equiv.Perm (Fin 3)) : Matrix (Fin (7 + 1)) (Fin (7 + 1)) ℂ :=
  (factorSwap (r 0) (r 2)).permMatrix ℂ

theorem chainFP_isHermitian (r : Equiv.Perm (Fin 3)) : (chainFP r).IsHermitian :=
  bitProj_isHermitian _

theorem chainFSy_isHermitian (r : Equiv.Perm (Fin 3)) : (chainFSy r).IsHermitian :=
  permMatrix_isHermitian (factorSwap_factorSwap _ _)

theorem chainFSn_isHermitian (r : Equiv.Perm (Fin 3)) : (chainFSn r).IsHermitian :=
  permMatrix_isHermitian (factorSwap_factorSwap _ _)

/-- **The chain with its energies fixed in advance**, for the three-qubit carrier: the energies
depend on the starting roles `r₀`, `L` and `ε` only. -/
def fixedChain (r₀ : Equiv.Perm (Fin 3)) (L ε : ℝ) (n : ℕ) : Tower 7 n → Tower 7 n :=
  ctrlChain r₀ chainFP chainFSy chainFSn L ε n

/-- Every run up to run `n` has its first pointer outside the corridor. -/
def OutsideUpTo (L ε : ℝ) (s : ChainState) (qs : ℕ → KTorus) (n : ℕ) : Prop :=
  ∀ k ≤ n, chainPointer L (chainStates L ε s qs k) (qs k) ∈ Ioc (3 * L + ε) (4 * L)
    ∨ chainPointer L (chainStates L ε s qs k) (qs k) ∈ Ioc (2 * L) (3 * L - ε)

variable {L ε : ℝ}

theorem chainStep_roles_yes {s : ChainState} {q : KTorus}
    (h : chainPointer L s q ∈ Ioc (3 * L + ε) (4 * L)) :
    (chainStep L ε s q).1 = s.1 * Equiv.swap 0 1 := by
  show (if _ then _ else _) = _
  split_ifs with h'
  · rfl
  · exact absurd h h'

theorem chainStep_roles_no (hε0 : 0 < ε) {s : ChainState} {q : KTorus}
    (h : chainPointer L s q ∈ Ioc (2 * L) (3 * L - ε)) :
    (chainStep L ε s q).1 = s.1 * Equiv.swap 0 2 := by
  show (if _ then _ else _) = _
  split_ifs with h'
  · linarith [h'.1, h.2]
  · rfl

/-- **After runs outside their corridors, the records name the chain's roles.** -/
theorem mem_roleSet_chainOnTower (hL : L < 1 / 8) (hε0 : 0 < ε) (hε : ε < L) (s : ChainState)
    (qs : ℕ → KTorus) : ∀ n, OutsideUpTo L ε s qs n →
      chainOnTower L ε s qs n (towerStart s.2 qs n)
        ∈ roleSet s.1 L ε n (chainStates L ε s qs (n + 1)).1
  | 0, hout => by
    have hz : (repeatProtocol (chainFP s.1) (chainFSy s.1) (chainFSn s.1) L ε (s.2, qs 0)).2.1
        = (binaryFlow (chainFP s.1) rampF_periodic contDiff_rampF L (s.2, qs 0)).2.1 :=
      repeatProtocol_pointer (chainFSy_isHermitian _) (chainFSn_isHermitian _) L ε s.2 (qs 0)
    rcases hout 0 le_rfl with hy | hn
    · have h' : rep (repeatProtocol (chainFP s.1) (chainFSy s.1) (chainFSn s.1) L ε
          (s.2, qs 0)).2.1 ∈ Ioc (3 * L + ε) (4 * L) := by rw [hz]; exact hy
      exact Or.inl ⟨mem_yesArc hL hε0 hε h', chainStep_roles_yes hy⟩
    · have h' : rep (repeatProtocol (chainFP s.1) (chainFSy s.1) (chainFSn s.1) L ε
          (s.2, qs 0)).2.1 ∈ Ioc (2 * L) (3 * L - ε) := by rw [hz]; exact hn
      exact Or.inr ⟨mem_noArc hL hε0 hε h', chainStep_roles_no hε0 hn⟩
  | n + 1, hout => by
    have ih := mem_roleSet_chainOnTower hL hε0 hε s qs n fun k hk => hout k (by omega)
    have hcar := towerCarrier_chainOnTower (L := L) (ε := ε) s qs n
    have hz : (repeatProtocol (chainFP (chainStates L ε s qs (n + 1)).1)
          (chainFSy (chainStates L ε s qs (n + 1)).1)
          (chainFSn (chainStates L ε s qs (n + 1)).1) L ε
          ((chainStates L ε s qs (n + 1)).2, qs (n + 1))).2.1
        = (binaryFlow (chainFP (chainStates L ε s qs (n + 1)).1) rampF_periodic contDiff_rampF L
          ((chainStates L ε s qs (n + 1)).2, qs (n + 1))).2.1 :=
      repeatProtocol_pointer (chainFSy_isHermitian _) (chainFSn_isHermitian _) L ε _ _
    unfold chainOnTower at ih hcar ⊢
    rw [show towerStart s.2 qs (n + 1)
        = ((towerStart s.2 qs n, qs (n + 1)) : Tower 7 n × KTorus) from rfl,
      towerChain_succ (fun _ => bitProj_isHermitian _)
        (fun _ => permMatrix_isHermitian (factorSwap_factorSwap _ _))
        (fun _ => permMatrix_isHermitian (factorSwap_factorSwap _ _)), hcar]
    rcases hout (n + 1) le_rfl with hy | hn
    · have h' : rep (repeatProtocol (chainFP (chainStates L ε s qs (n + 1)).1)
          (chainFSy (chainStates L ε s qs (n + 1)).1)
          (chainFSn (chainStates L ε s qs (n + 1)).1) L ε
          ((chainStates L ε s qs (n + 1)).2, qs (n + 1))).2.1
          ∈ Ioc (3 * L + ε) (4 * L) := by rw [hz]; exact hy
      refine Or.inl ⟨mem_yesArc hL hε0 hε h', ?_⟩
      refine setCarrier_mem_roleSet s.1 L ε n _ _ _ ?_
      have hr : (chainStates L ε s qs (n + 1 + 1)).1 * Equiv.swap 0 1
          = (chainStates L ε s qs (n + 1)).1 := by
        show (chainStep L ε (chainStates L ε s qs (n + 1)) (qs (n + 1))).1 * Equiv.swap 0 1 = _
        rw [chainStep_roles_yes hy, mul_assoc, Equiv.swap_mul_self, mul_one]
      rw [hr]
      exact ih
    · have h' : rep (repeatProtocol (chainFP (chainStates L ε s qs (n + 1)).1)
          (chainFSy (chainStates L ε s qs (n + 1)).1)
          (chainFSn (chainStates L ε s qs (n + 1)).1) L ε
          ((chainStates L ε s qs (n + 1)).2, qs (n + 1))).2.1
          ∈ Ioc (2 * L) (3 * L - ε) := by rw [hz]; exact hn
      refine Or.inr ⟨mem_noArc hL hε0 hε h', ?_⟩
      refine setCarrier_mem_roleSet s.1 L ε n _ _ _ ?_
      have hr : (chainStates L ε s qs (n + 1 + 1)).1 * Equiv.swap 0 2
          = (chainStates L ε s qs (n + 1)).1 := by
        show (chainStep L ε (chainStates L ε s qs (n + 1)) (qs (n + 1))).1 * Equiv.swap 0 2 = _
        rw [chainStep_roles_no hε0 hn, mul_assoc, Equiv.swap_mul_self, mul_one]
      rw [hr]
      exact ih

/-- ★★★ **The chain with fixed energies is the chain.** From every start whose runs up to run
`n` are all outside their corridors, the `n + 1` runs with energies fixed in advance give the
same point of the arena as the runs whose energies were chosen from the records. -/
theorem fixedChain_eq_chainOnTower (hL0 : 0 < L) (hL : L < 1 / 8) (hε0 : 0 < ε) (hε : ε < L)
    (s : ChainState) (qs : ℕ → KTorus) : ∀ n, OutsideUpTo L ε s qs n →
      fixedChain s.1 L ε n (towerStart s.2 qs n)
        = chainOnTower L ε s qs n (towerStart s.2 qs n)
  | 0, _ => rfl
  | n + 1, hout => by
    have hprev : OutsideUpTo L ε s qs n := fun k hk => hout k (by omega)
    have ih := fixedChain_eq_chainOnTower hL0 hL hε0 hε s qs n hprev
    have hmem := mem_roleSet_chainOnTower hL hε0 hε s qs n hprev
    show ctrlRun s.1 chainFP chainFSy chainFSn L ε n
        ((fixedChain s.1 L ε n (towerStart s.2 qs n), qs (n + 1)) : Tower 7 n × KTorus) = _
    rw [ih, ctrlRun_apply chainFP_isHermitian chainFSy_isHermitian chainFSn_isHermitian hL0.le
      n hmem (qs (n + 1))]
    rfl

end Fixed

end CSD.RecordLayer
