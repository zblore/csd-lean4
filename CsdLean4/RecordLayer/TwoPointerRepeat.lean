/-
Copyright (c) 2026 Zayn Blore. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zayn Blore
-/
module

public import CsdLean4.RecordLayer.ChainHistories
public import CsdLean4.LF4.EchoLiouville
public import CsdLean4.LF4.LawStepFlow

/-!
# RecordLayer/TwoPointerRepeat: both measurements on one arena with two pointers

**TERM-SCOPE(Hamiltonian)** — this module uses the *restricted* sense of "Hamiltonian";
`specs/TERMS.md` records what is backed and what is not.

**Category:** 7-SigmaLayer (dynamical measurement). The author's programme of 2026-12-13
("Physical origin of quantum measurement"), Task 4, the repeat on one arena. BACKLOG #445.

Until now the repeat used "a new ready pointer on a second copy of the arena": the second
detector's flow was the flow of the first arena, applied to the carrier that the first run left
and to another pointer pair. This module puts both pointers on one arena,
`(ℂℙᴺ × T²) × T²` with the form `ω_arena ⊕ dψ₁ ∧ dψ₂` (`stepForm`), and runs four flows of four
energies of that one arena:

1. the detector, energy `(2 + ⟨P⟩) f(θ₂)`, coupled to the first pointer;
2. the exchange `S_y`, controlled by the first pointer's record;
3. the exchange `S_n`, controlled by the first pointer's record;
4. the second detector, energy `(2 + ⟨P⟩) f(ψ₂)`, coupled to the second pointer.

The first three leave the second pointer alone (`firstRun_apply`). The fourth leaves the first
pointer pair alone and moves the second pointer's angle by `f'(ψ₂) L (2 + ⟨P⟩)`
(`secondFlow_apply`).

**The bridge.** The second pointer pair after the four flows is exactly the pointer pair of the
earlier theorems (`twoPointerProtocol_second`). So every earlier statement about "a new pointer"
is a statement about the second pointer of one arena.

**The repeat.** With the registers calibrated and the first pointer outside the corridor, the
second pointer reads the first outcome again from every ready pair (`twoPointer_repeat`). At the
end both records are held on the one arena, and they disagree on a set of pairs of ready pointer
pairs of volume at most `(2ε / 32) · (L / 32)` (`volume_twoPointer_disagree_le`).

## Main results

* `hamiltonianFlow_sectorEnergy` — the flow on the arena of an energy of the carrier alone.
* `hamiltonianFlow_stepEnergy_inert`, `liftFlow`, `liftFlow_apply` — an energy of the first
  arena acts on the arena with two pointers and leaves the second pointer alone.
* `secondFlow`, ★★ `secondFlow_apply` — the second detector in closed form.
* `firstRun`, `firstRun_apply`, `twoPointerProtocol` — the four flows.
* ★★ `measurePreserving_twoPointerProtocol` — the protocol preserves the symplectic volume of
  the arena with two pointers.
* ★★★ `twoPointerProtocol_second` — the bridge to the earlier theorems.
* ★★ `twoPointerProtocol_first`, `expectation_twoPointerProtocol` — the first record and the
  carrier's weights survive the second measurement.
* ★★★ `twoPointer_repeat`, `volume_twoPointer_disagree_le` — the repeat on one arena.
* ★★★ `twoPointer_repeat_threeQubit` — the system with two registers.

## Exact scope

* Four flows of four energies of one arena, run in sequence. It is not one energy: switching
  from one to the next is done from outside.
* Two pointers, one repeat. A chain of `n` runs on one arena would need `n` pointer tori; the
  step that adds a torus is general (`LF4/PointerStep.lean`) but the arena with `n` tori is not
  built here.
* The disagreement volume is of pairs of pointer pairs in the product Haar volume at a fixed
  carrier. It is not identified with the symplectic volume `echoVolume` of a set of the arena.
* The registers' calibration is a hypothesis; by `FirstLink.lean` it holds on a set of carriers
  of volume `0`. For registers within `δ` the bridge and `NearCalibratedChain.lean` give the
  second pointer's fractions.
* Nothing is claimed for a first pointer inside the corridor.
* The detector's calibration (UA-24) is assumed throughout. The weight is not derived.

## References

`LF4/PointerStep.lean` (`stepForm`, `stepEnergy`, `hamiltonianFlow_stepEnergy`);
`LF4/EchoLiouville.lean` (`echoVolume`, `echoVolume_map_hamiltonianFlow`);
`LF4/ArenaCoupledFlow.lean` (`hamiltonianFlow_coupledEnergy`);
`RecordLayer/HamiltonianBinaryMeasurement.lean` (`binaryFlow_apply`, `binaryB`);
`RecordLayer/RepeatableBinaryMeasurement.lean` (`repeatProtocol`,
`expectation_repeatProtocol_yes_of_commute`); `RecordLayer/RepeatableBinaryInstance.lean`;
`specs/unified-record-spacetime-plan.md` (UA-24); `specs/BACKLOG.md` #445; `specs/future-work.md`.
-/

@[expose] public section

noncomputable section

open Projectivization MeasureTheory Set Filter CSD.LF4 DifferentialForm
open scoped Manifold ContDiff LinearAlgebra.Projectivization Matrix.Norms.L2Operator Topology
open scoped Matrix ENNReal

namespace CSD.RecordLayer

section Flows

variable {N : ℕ} {f : ℝ → ℝ} {P : Matrix (Fin (N + 1)) (Fin (N + 1)) ℂ}

theorem schrodingerHamiltonian_zero_matrix (x : CPN (N + 1)) :
    schrodingerHamiltonian (0 : Matrix (Fin (N + 1)) (Fin (N + 1)) ℂ) x = 0 := by
  simp [schrodingerHamiltonian, expectation]

/-- The zero energy on the arena is smooth. -/
theorem contMDiff_zeroEnergy (N : ℕ) :
    ContMDiff 𝓘(ℝ, ArenaModel N) 𝓘(ℝ, ℝ) ∞ fun _ : KSigma (N + 1) => (0 : ℝ) :=
  contMDiff_const

/-- **The flow of an energy of the carrier alone**, `−2⟨A⟩(x)`: the carrier moves by the
unitary of `A` and the pointer pair does not move. -/
theorem hamiltonianFlow_sectorEnergy (A : Matrix (Fin (N + 1)) (Fin (N + 1)) ℂ)
    (hA : A.IsHermitian) (hf : Function.Periodic f 1) (hc : ContDiff ℝ ∞ f) (t : ℝ)
    (x : CPN (N + 1)) (θ : KTorus) :
    (arenaForm_isSymplectic N).hamiltonianFlow (contMDiff_coupledEnergy A 0 hf hc) t (x, θ)
      = (Matrix.schrodingerUnitary
          (coupledMatrix_isHermitian hA Matrix.isHermitian_zero hf θ.2) t • x, θ) := by
  have hacc : coupledAccum hA Matrix.isHermitian_zero hf θ.2 x t = 0 := by
    unfold coupledAccum
    simp_rw [schrodingerHamiltonian_zero_matrix]
    simp
  rw [hamiltonianFlow_coupledEnergy hA Matrix.isHermitian_zero hf hc t x θ, hacc, mul_zero]
  simp

/-- **An energy of the first arena acts on the arena with two pointers and leaves the second
pointer alone.** The flow of `H(s)` on `(ℂℙᴺ × T²) × T²` is the flow of `H` on the first factor
and the identity on the added torus. -/
theorem hamiltonianFlow_stepEnergy_inert {H : KSigma (N + 1) → ℝ}
    (hH : ContMDiff 𝓘(ℝ, ArenaModel N) 𝓘(ℝ, ℝ) ∞ H) (t : ℝ) (s : KSigma (N + 1))
    (ψ : KTorus) :
    (stepForm_isSymplectic (arenaForm_isSymplectic N)).hamiltonianFlow
        (contMDiff_stepEnergy hH (contMDiff_zeroEnergy N) rampF_periodic contDiff_rampF) t (s, ψ)
      = ((arenaForm_isSymplectic N).hamiltonianFlow hH t s, ψ) := by
  rw [hamiltonianFlow_stepEnergy (arenaForm_isSymplectic N) hH (contMDiff_zeroEnergy N)
      rampF_periodic contDiff_rampF t s ψ,
    hamiltonianFlow_congr (arenaForm_isSymplectic N) (H' := H) (by funext p; simp) _ hH]
  simp

/-- The energy of the second detector with the second pointer's angle held is an energy of the
carrier alone. -/
theorem secondEnergy_base_eq (P : Matrix (Fin (N + 1)) (Fin (N + 1)) ℂ) (c : ℝ) :
    ((fun _ : KSigma (N + 1) => (0 : ℝ)) + c • coupledEnergy (binaryB P) 0 rampF_periodic)
      = coupledEnergy ((c : ℂ) • binaryB P) 0 rampF_periodic := by
  funext p
  show (0 : ℝ) + c * (schrodingerHamiltonian (binaryB P) p.1
      + schrodingerHamiltonian 0 p.1 * torusPotential rampF_periodic p.2)
    = schrodingerHamiltonian ((c : ℂ) • binaryB P) p.1
      + schrodingerHamiltonian 0 p.1 * torusPotential rampF_periodic p.2
  rw [schrodingerHamiltonian_zero_matrix, zero_mul, add_zero, add_zero, zero_add,
    schrodingerHamiltonian, schrodingerHamiltonian, expectation_real_smul]
  ring

theorem coupledEnergy_binaryB_sector (x : CPN (N + 1)) (θ : KTorus) :
    coupledEnergy (binaryB P) 0 rampF_periodic (x, θ) = 2 + expectation P x := by
  show schrodingerHamiltonian (binaryB P) x
      + schrodingerHamiltonian 0 x * torusPotential rampF_periodic θ = _
  rw [schrodingerHamiltonian_zero_matrix, zero_mul, add_zero, schrodingerHamiltonian_binaryB]

/-- **The second detector's flow**: the flow, on the arena with two pointers, of the energy
`(2 + ⟨P⟩(x)) f(ψ₂)` coupled to the second pointer. -/
def secondFlow (P : Matrix (Fin (N + 1)) (Fin (N + 1)) ℂ) (t : ℝ) : EchoSigma N → EchoSigma N :=
  (stepForm_isSymplectic (arenaForm_isSymplectic N)).hamiltonianFlow
    (contMDiff_stepEnergy (contMDiff_zeroEnergy N)
      (contMDiff_coupledEnergy (binaryB P) 0 rampF_periodic contDiff_rampF)
      rampF_periodic contDiff_rampF) t

/-- ★★ **The second detector in closed form.** The second pointer's angle `ψ₁` advances by
`f'(ψ₂) t (2 + ⟨P⟩)`, the first pointer pair does not move, and every observable of the carrier
that commutes with `P` keeps its expectation. -/
theorem secondFlow_apply (hP : P.IsHermitian) (t : ℝ) (x : CPN (N + 1)) (θ ψ : KTorus) :
    (secondFlow P t ((x, θ), ψ)).2
        = (ψ.1 + ((rampF_periodic.deriv_periodic.lift ψ.2 * (t * (2 + expectation P x)) : ℝ) :
            AddCircle (1 : ℝ)), ψ.2)
    ∧ (secondFlow P t ((x, θ), ψ)).1.2 = θ
    ∧ ∀ M : Matrix (Fin (N + 1)) (Fin (N + 1)) ℂ, M.IsHermitian → M * P = P * M →
        expectation M (secondFlow P t ((x, θ), ψ)).1.1 = expectation M x := by
  obtain ⟨c, hc⟩ : ∃ c : ℝ, c = rampF_periodic.lift ψ.2 := ⟨_, rfl⟩
  have hcB : (((c : ℝ) : ℂ) • binaryB P).IsHermitian := by
    simpa using isHermitian_add_real_smul Matrix.isHermitian_zero (binaryB_isHermitian hP) c
  have hG := contMDiff_coupledEnergy (N := N) (binaryB P) 0 rampF_periodic contDiff_rampF
  have hbase : ∀ u : ℝ, (arenaForm_isSymplectic N).hamiltonianFlow
      (contMDiff_add_const_smul (contMDiff_zeroEnergy N) hG c) u (x, θ)
        = (Matrix.schrodingerUnitary
            (coupledMatrix_isHermitian hcB Matrix.isHermitian_zero rampF_periodic θ.2) u • x,
          θ) := by
    intro u
    rw [hamiltonianFlow_congr (arenaForm_isSymplectic N) (secondEnergy_base_eq P c) _
      (contMDiff_coupledEnergy _ 0 rampF_periodic contDiff_rampF)]
    exact hamiltonianFlow_sectorEnergy _ hcB rampF_periodic contDiff_rampF u x θ
  have hcons : ∀ M : Matrix (Fin (N + 1)) (Fin (N + 1)) ℂ, M.IsHermitian → M * P = P * M →
      ∀ u : ℝ, expectation M (Matrix.schrodingerUnitary
        (coupledMatrix_isHermitian hcB Matrix.isHermitian_zero rampF_periodic θ.2) u • x)
        = expectation M x := by
    intro M hM hMP u
    refine (expectation_conserved_iff_commute hM _).2 ?_ x u
    simp only [coupledMatrix, binaryB, smul_zero, add_zero, mul_smul_comm, smul_mul_assoc,
      mul_add, add_mul, mul_one, one_mul, hMP]
  have hflow := hamiltonianFlow_stepEnergy (arenaForm_isSymplectic N) (contMDiff_zeroEnergy N)
    hG rampF_periodic contDiff_rampF t (x, θ) ψ
  rw [← hc] at hflow
  have hint : (∫ u in (0 : ℝ)..t, coupledEnergy (binaryB P) 0 rampF_periodic
      ((arenaForm_isSymplectic N).hamiltonianFlow
        (contMDiff_add_const_smul (contMDiff_zeroEnergy N) hG c) u (x, θ)))
        = t * (2 + expectation P x) := by
    simp_rw [hbase, coupledEnergy_binaryB_sector, hcons P hP rfl]
    rw [intervalIntegral.integral_const, smul_eq_mul, sub_zero]
  refine ⟨?_, ?_, fun M hM hMP => ?_⟩
  · rw [secondFlow, hflow, hint]
  · rw [secondFlow, hflow, hbase]
  · rw [secondFlow, hflow, hbase]
    exact hcons M hM hMP t

end Flows

/-! ### Both measurements on one arena -/

section Protocol

variable {N : ℕ} {P Sy Sn : Matrix (Fin (N + 1)) (Fin (N + 1)) ℂ}

/-- An energy of the first arena, acting on the arena with two pointers. -/
def liftFlow {H : KSigma (N + 1) → ℝ} (hH : ContMDiff 𝓘(ℝ, ArenaModel N) 𝓘(ℝ, ℝ) ∞ H)
    (t : ℝ) : EchoSigma N → EchoSigma N :=
  (stepForm_isSymplectic (arenaForm_isSymplectic N)).hamiltonianFlow
    (contMDiff_stepEnergy hH (contMDiff_zeroEnergy N) rampF_periodic contDiff_rampF) t

theorem liftFlow_apply {H : KSigma (N + 1) → ℝ}
    (hH : ContMDiff 𝓘(ℝ, ArenaModel N) 𝓘(ℝ, ℝ) ∞ H) (t : ℝ) (s : KSigma (N + 1))
    (ψ : KTorus) :
    liftFlow hH t (s, ψ) = ((arenaForm_isSymplectic N).hamiltonianFlow hH t s, ψ) :=
  hamiltonianFlow_stepEnergy_inert hH t s ψ

/-- **The first run on the arena with two pointers**: the detector and the two exchanges, each
the flow of its own energy on `(ℂℙᴺ × T²) × T²`, coupled to the first pointer. -/
def firstRun (P Sy Sn : Matrix (Fin (N + 1)) (Fin (N + 1)) ℂ) (L ε : ℝ) (z : EchoSigma N) :
    EchoSigma N :=
  liftFlow (contMDiff_coupledEnergyFst 0 (exchangeQ Sn)
      (exchangeCtrlNeg_periodic (3 * L - ε / 2) (3 * L + ε / 2))
      (contDiff_exchangeCtrlNeg _ _)) Real.pi
    (liftFlow (contMDiff_coupledEnergyFst 0 (exchangeQ Sy)
        (exchangeCtrl_periodic (3 * L - ε / 2) (3 * L + ε / 2))
        (contDiff_exchangeCtrl _ _)) Real.pi
      (liftFlow (contMDiff_coupledEnergy 0 (binaryB P) rampF_periodic contDiff_rampF) L z))

/-- The first run is the protocol on the first arena and the identity on the second pointer. -/
theorem firstRun_apply (L ε : ℝ) (s : KSigma (N + 1)) (ψ : KTorus) :
    firstRun P Sy Sn L ε (s, ψ) = (repeatProtocol P Sy Sn L ε s, ψ) := by
  simp only [firstRun, liftFlow_apply]
  rfl

/-- **Both measurements on one arena**: the first run, then the second detector, coupled to the
second pointer. Four flows of four energies of `(ℂℙᴺ × T²) × T²`. -/
def twoPointerProtocol (P Sy Sn : Matrix (Fin (N + 1)) (Fin (N + 1)) ℂ) (L ε : ℝ)
    (z : EchoSigma N) : EchoSigma N :=
  secondFlow P L (firstRun P Sy Sn L ε z)

set_option synthInstance.maxSize 1024 in
/-- The flow of every smooth energy on the arena with two pointers is measure preserving. -/
theorem measurePreserving_echo_hamiltonianFlow {H : EchoSigma N → ℝ}
    (hH : ContMDiff 𝓘(ℝ, EchoModel N) 𝓘(ℝ, ℝ) ∞ H) (t : ℝ) :
    MeasurePreserving
      ((stepForm_isSymplectic (arenaForm_isSymplectic N)).hamiltonianFlow hH t)
      (echoVolume N) (echoVolume N) :=
  ⟨((stepForm_isSymplectic (arenaForm_isSymplectic N)).continuous_hamiltonianFlow hH
    t).measurable, echoVolume_map_hamiltonianFlow hH t⟩

set_option synthInstance.maxSize 1024 in
/-- ★★ **The whole protocol preserves the symplectic volume of the arena with two pointers.** -/
theorem measurePreserving_twoPointerProtocol (P Sy Sn : Matrix (Fin (N + 1)) (Fin (N + 1)) ℂ)
    (L ε : ℝ) :
    MeasurePreserving (twoPointerProtocol P Sy Sn L ε) (echoVolume N) (echoVolume N) :=
  (measurePreserving_echo_hamiltonianFlow _ L).comp
    ((measurePreserving_echo_hamiltonianFlow _ Real.pi).comp
      ((measurePreserving_echo_hamiltonianFlow _ Real.pi).comp
        (measurePreserving_echo_hamiltonianFlow _ L)))

/-- ★★★ **The second pointer of the one arena is the new pointer of the earlier theorems.** For
every start, the second pointer pair after the protocol on the arena with two pointers is the
pointer pair that the detector's flow gives, on a copy of the first arena, to the same pair set
beside the carrier that the first run leaves. -/
theorem twoPointerProtocol_second (hP : P.IsHermitian) (L ε : ℝ) (x : CPN (N + 1))
    (q ψ : KTorus) :
    (twoPointerProtocol P Sy Sn L ε ((x, q), ψ)).2
      = (binaryFlow P rampF_periodic contDiff_rampF L
          ((repeatProtocol P Sy Sn L ε (x, q)).1, ψ)).2 := by
  rw [twoPointerProtocol, firstRun_apply,
    binaryFlow_apply hP rampF_periodic contDiff_rampF L _ ψ]
  exact (secondFlow_apply hP L (repeatProtocol P Sy Sn L ε (x, q)).1
    (repeatProtocol P Sy Sn L ε (x, q)).2 ψ).1

/-- ★★ **The first record survives the second measurement.** The first pointer pair after the
whole protocol is the one the first run left, and its record angle is the detector's. -/
theorem twoPointerProtocol_first (hP : P.IsHermitian) (hSy : Sy.IsHermitian)
    (hSn : Sn.IsHermitian) (L ε : ℝ) (x : CPN (N + 1)) (q ψ : KTorus) :
    (twoPointerProtocol P Sy Sn L ε ((x, q), ψ)).1.2 = (repeatProtocol P Sy Sn L ε (x, q)).2
    ∧ (twoPointerProtocol P Sy Sn L ε ((x, q), ψ)).1.2.1
      = (binaryFlow P rampF_periodic contDiff_rampF L (x, q)).2.1 := by
  have h : (twoPointerProtocol P Sy Sn L ε ((x, q), ψ)).1.2
      = (repeatProtocol P Sy Sn L ε (x, q)).2 := by
    rw [twoPointerProtocol, firstRun_apply]
    exact (secondFlow_apply hP L (repeatProtocol P Sy Sn L ε (x, q)).1
      (repeatProtocol P Sy Sn L ε (x, q)).2 ψ).2.1
  exact ⟨h, by rw [h, repeatProtocol_pointer hSy hSn]⟩

/-- The carrier after the whole protocol has the expectations of the carrier that the first run
left, for every observable that commutes with `P`. -/
theorem expectation_twoPointerProtocol {M : Matrix (Fin (N + 1)) (Fin (N + 1)) ℂ}
    (hP : P.IsHermitian) (hM : M.IsHermitian) (hMP : M * P = P * M) (L ε : ℝ)
    (x : CPN (N + 1)) (q ψ : KTorus) :
    expectation M (twoPointerProtocol P Sy Sn L ε ((x, q), ψ)).1.1
      = expectation M (repeatProtocol P Sy Sn L ε (x, q)).1 := by
  rw [twoPointerProtocol, firstRun_apply]
  exact (secondFlow_apply hP L (repeatProtocol P Sy Sn L ε (x, q)).1
    (repeatProtocol P Sy Sn L ε (x, q)).2 ψ).2.2 M hM hMP

/-- ★★★ **The repeat on one arena.** With the registers calibrated and the first pointer
outside the corridor, the second pointer of the same arena, from every ready pair, reads the
first outcome again: `Yes` after `Yes`, `No` after `No`. -/
theorem twoPointer_repeat (hP : P.IsHermitian) (hPP : P * P = P) (hSy : Sy.IsHermitian)
    (hSyy : Sy * Sy = 1) (hSn : Sn.IsHermitian) (hSnn : Sn * Sn = 1)
    (hcy : Sy * P * Sy * P = P * (Sy * P * Sy)) (hcn : Sn * P * Sn * P = P * (Sn * P * Sn))
    {L ε : ℝ} (hL0 : 0 < L) (hL : L < 1 / 8) (hε0 : 0 < ε) (hε : ε < L) (x : CPN (N + 1))
    (hy : expectation (Sy * P * Sy) x = 1) (hn : expectation (Sn * P * Sn) x = 0)
    (q : KTorus) {ψ : KTorus} (hψ : ψ ∈ binaryReady L) :
    (rep (binaryFlow P rampF_periodic contDiff_rampF L (x, q)).2.1
        ∈ Ioc (3 * L + ε) (4 * L) →
      rep (twoPointerProtocol P Sy Sn L ε ((x, q), ψ)).2.1 ∈ Ioc (3 * L) (4 * L))
    ∧ (rep (binaryFlow P rampF_periodic contDiff_rampF L (x, q)).2.1
        ∈ Ioc (2 * L) (3 * L - ε) →
      rep (twoPointerProtocol P Sy Sn L ε ((x, q), ψ)).2.1 ∈ Ioc (2 * L) (3 * L)) := by
  have hL4 : L < 1 / 4 := by linarith
  rw [twoPointerProtocol_second hP L ε x q ψ]
  refine ⟨fun hq => ?_, fun hq => ?_⟩
  · rw [binaryFlow_mem_yes_iff hP hPP rampF_periodic contDiff_rampF rampF_hramp hL0 hL4 _ hψ,
      expectation_repeatProtocol_yes_of_commute hP hP hSy hSyy hSn hcy hL hε0 hε x q hq, hy]
    linarith [hψ.1.1]
  · rw [binaryFlow_mem_no_iff hP hPP rampF_periodic contDiff_rampF rampF_hramp hL0 hL4 _ hψ,
      expectation_repeatProtocol_no_of_commute hP hP hSy hSn hSnn hcn hL hε0 hε x q hq, hn]
    linarith [hψ.1.2]

/-- The two pointers of one arena agree: both `Yes` or both `No`. -/
def twoPointerAgree (P Sy Sn : Matrix (Fin (N + 1)) (Fin (N + 1)) ℂ) (L ε : ℝ)
    (x : CPN (N + 1)) (q ψ : KTorus) : Prop :=
  (rep (twoPointerProtocol P Sy Sn L ε ((x, q), ψ)).1.2.1 ∈ Ioc (3 * L) (4 * L)
      ∧ rep (twoPointerProtocol P Sy Sn L ε ((x, q), ψ)).2.1 ∈ Ioc (3 * L) (4 * L))
    ∨ (rep (twoPointerProtocol P Sy Sn L ε ((x, q), ψ)).1.2.1 ∈ Ioc (2 * L) (3 * L)
      ∧ rep (twoPointerProtocol P Sy Sn L ε ((x, q), ψ)).2.1 ∈ Ioc (2 * L) (3 * L))

/-- ★★★ **The two records of one arena disagree on a small set.** With the registers
calibrated, the pairs of ready pointer pairs whose two final records do not agree have volume at
most `(2ε / 32) · (L / 32)`: the first pointer must have been left in the corridor. -/
theorem volume_twoPointer_disagree_le (hP : P.IsHermitian) (hPP : P * P = P)
    (hSy : Sy.IsHermitian) (hSyy : Sy * Sy = 1) (hSn : Sn.IsHermitian) (hSnn : Sn * Sn = 1)
    (hcy : Sy * P * Sy * P = P * (Sy * P * Sy)) (hcn : Sn * P * Sn * P = P * (Sn * P * Sn))
    {L ε : ℝ} (hL0 : 0 < L) (hL : L < 1 / 8) (hε0 : 0 < ε) (hε : ε < L) (x : CPN (N + 1))
    (hy : expectation (Sy * P * Sy) x = 1) (hn : expectation (Sn * P * Sn) x = 0) :
    volume {z : KTorus × KTorus | z.1 ∈ binaryReady L ∧ z.2 ∈ binaryReady L
        ∧ ¬ twoPointerAgree P Sy Sn L ε x z.1 z.2}
      ≤ ENNReal.ofReal (2 * ε) * ENNReal.ofReal (1 / 32) * ENNReal.ofReal (L / 32) := by
  have hL4 : L < 1 / 4 := by linarith
  have hsub : {z : KTorus × KTorus | z.1 ∈ binaryReady L ∧ z.2 ∈ binaryReady L
        ∧ ¬ twoPointerAgree P Sy Sn L ε x z.1 z.2}
      ⊆ {q : KTorus | q ∈ binaryReady L
          ∧ rep (binaryFlow P rampF_periodic contDiff_rampF L (x, q)).2.1
            ∈ Ioc (3 * L - ε) (3 * L + ε)} ×ˢ binaryReady L := by
    rintro ⟨q, ψ⟩ ⟨hq, hψ, hna⟩
    refine ⟨⟨hq, ?_⟩, hψ⟩
    by_contra hcor
    have h0 := expectation_nonneg_of_idempotent hP hPP x
    have h1 := expectation_le_one_of_idempotent hP hPP x
    have hrep := rep_binaryFlow hP hPP rampF_periodic contDiff_rampF rampF_hramp hL0 hL4 x hq
    have hlo : 2 * L < rep (binaryFlow P rampF_periodic contDiff_rampF L (x, q)).2.1 := by
      rw [hrep]
      nlinarith [hq.1.1, mul_nonneg hL0.le h0]
    have hhi : rep (binaryFlow P rampF_periodic contDiff_rampF L (x, q)).2.1 ≤ 4 * L := by
      rw [hrep]
      nlinarith [hq.1.2, mul_le_mul_of_nonneg_left h1 hL0.le]
    have hrec := (twoPointerProtocol_first (Sy := Sy) (Sn := Sn) hP hSy hSn L ε x q ψ).2
    have hrp := twoPointer_repeat hP hPP hSy hSyy hSn hSnn hcy hcn hL0 hL hε0 hε x hy hn q hψ
    rw [mem_Ioc, not_and_or, not_lt, not_le] at hcor
    apply hna
    rcases hcor with hc | hc
    · have hno : rep (binaryFlow P rampF_periodic contDiff_rampF L (x, q)).2.1
          ∈ Ioc (2 * L) (3 * L - ε) := ⟨hlo, hc⟩
      exact Or.inr ⟨by rw [hrec]; exact ⟨hlo, by linarith⟩, hrp.2 hno⟩
    · have hyes : rep (binaryFlow P rampF_periodic contDiff_rampF L (x, q)).2.1
          ∈ Ioc (3 * L + ε) (4 * L) := ⟨hc, hhi⟩
      exact Or.inl ⟨by rw [hrec]; exact ⟨by linarith, hhi⟩, hrp.1 hyes⟩
  refine (measure_mono hsub).trans ?_
  rw [Measure.volume_eq_prod, Measure.prod_prod, volume_binaryReady hL0.le (by linarith)]
  gcongr
  exact volume_binaryCorridor_le hP hPP rampF_periodic contDiff_rampF rampF_hramp hL0 hL4 x ε

end Protocol

/-! ### The system with two registers -/

section ThreeQubit

variable {p L ε : ℝ}

/-- ★★★ **The repeat on one arena, for the system with two registers.** From
`(√(1−p)|0⟩ + √p|1⟩) ⊗ |1⟩ ⊗ |0⟩`, on `(ℂℙ⁷ × T²) × T²`: with the first pointer outside the
corridor the second pointer reads the first outcome again from every ready pair, and the pairs
of ready pointer pairs whose two final records disagree have volume at most
`(2ε / 32) · (L / 32)`. -/
theorem twoPointer_repeat_threeQubit (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (hL0 : 0 < L)
    (hL : L < 1 / 8) (hε0 : 0 < ε) (hε : ε < L) :
    (∀ (q : KTorus) {ψ : KTorus}, ψ ∈ binaryReady L →
      (rep (binaryFlow (bitProj sysYes) rampF_periodic contDiff_rampF L
          (regRay hp0 hp1, q)).2.1 ∈ Ioc (3 * L + ε) (4 * L) →
        rep (twoPointerProtocol (bitProj sysYes) (swapSY.permMatrix ℂ) (swapSN.permMatrix ℂ)
          L ε ((regRay hp0 hp1, q), ψ)).2.1 ∈ Ioc (3 * L) (4 * L))
      ∧ (rep (binaryFlow (bitProj sysYes) rampF_periodic contDiff_rampF L
          (regRay hp0 hp1, q)).2.1 ∈ Ioc (2 * L) (3 * L - ε) →
        rep (twoPointerProtocol (bitProj sysYes) (swapSY.permMatrix ℂ) (swapSN.permMatrix ℂ)
          L ε ((regRay hp0 hp1, q), ψ)).2.1 ∈ Ioc (2 * L) (3 * L)))
    ∧ volume {z : KTorus × KTorus | z.1 ∈ binaryReady L ∧ z.2 ∈ binaryReady L
        ∧ ¬ twoPointerAgree (bitProj sysYes) (swapSY.permMatrix ℂ) (swapSN.permMatrix ℂ) L ε
          (regRay hp0 hp1) z.1 z.2}
      ≤ ENNReal.ofReal (2 * ε) * ENNReal.ofReal (1 / 32) * ENNReal.ofReal (L / 32) := by
  have hP := bitProj_isHermitian sysYes
  have hPP := bitProj_mul_self sysYes
  have hSy := permMatrix_isHermitian (σ := swapSY) swapSY_swapSY
  have hSyy := permMatrix_mul_self (σ := swapSY) swapSY_swapSY
  have hSn := permMatrix_isHermitian (σ := swapSN) swapSN_swapSN
  have hSnn := permMatrix_mul_self (σ := swapSN) swapSN_swapSN
  have hcy : swapSY.permMatrix ℂ * bitProj sysYes * swapSY.permMatrix ℂ * bitProj sysYes
      = bitProj sysYes * (swapSY.permMatrix ℂ * bitProj sysYes * swapSY.permMatrix ℂ) := by
    rw [permMatrix_mul_bitProj_mul swapSY_swapSY swapSY_mem_sysYes]
    exact bitProj_mul_comm _ _
  have hcn : swapSN.permMatrix ℂ * bitProj sysYes * swapSN.permMatrix ℂ * bitProj sysYes
      = bitProj sysYes * (swapSN.permMatrix ℂ * bitProj sysYes * swapSN.permMatrix ℂ) := by
    rw [permMatrix_mul_bitProj_mul swapSN_swapSN swapSN_mem_sysYes]
    exact bitProj_mul_comm _ _
  exact ⟨fun q _ hψ => twoPointer_repeat hP hPP hSy hSyy hSn hSnn hcy hcn hL0 hL hε0 hε _
      (expectation_swapSY_regRay hp0 hp1) (expectation_swapSN_regRay hp0 hp1) q hψ,
    volume_twoPointer_disagree_le hP hPP hSy hSyy hSn hSnn hcy hcn hL0 hL hε0 hε _
      (expectation_swapSY_regRay hp0 hp1) (expectation_swapSN_regRay hp0 hp1)⟩

end ThreeQubit

end CSD.RecordLayer

end
