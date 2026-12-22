/-
Copyright (c) 2026 Zayn Blore. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zayn Blore
-/
module

public import CsdLean4.RecordLayer.SelectThenFixedChain
public import CsdLean4.RecordLayer.RegisterFromRecord

/-!
# RecordLayer/RecordAsApparatus: a record as part of the apparatus of another measurement

**TERM-SCOPE(Hamiltonian)** — this module uses the *restricted* sense of "Hamiltonian";
`specs/TERMS.md` records what is backed and what is not.

**Category:** 7-SigmaLayer (dynamical measurement). The author's programme "From physical
records to emergent spacetime", RS3 task 12: a record that works as apparatus for another
subsystem. BACKLOG #445.

A first detector measures a projector `P` of the carrier and leaves its record on the first
pointer torus. A second detector, on a second pointer torus, has one energy fixed in advance,
`switchedDetector`. That energy reads the first torus's record angle through the smooth
control of the exchange: where the record says `Yes` it is the detector of a projector `A`,
where the record says `No` it is the detector of a projector `B`. Nothing outside the arena
inspects the first outcome.

If `A` and `B` commute with `P` (they belong to another subsystem than the one measured
first), then for every carrier `x` and every first pointer outside the corridor:

* after `Yes`, the second pointer says `Yes` on the fraction `⟨A⟩(x)` of its ready pairs;
* after `No`, on the fraction `⟨B⟩(x)`;
* the first record is unchanged.

So the first record is part of the second apparatus: it decides which quantity the second
pointer measures.

## Main results

* `switchF`, `switchF_yes`, `switchF_no`, `switchedDetector`.
* `hamiltonianFlow_ctrlDet_eq` — `hamiltonianFlow_ctrlDet` with the matrix named.
* ★★ `switchedDetector_yes`, `switchedDetector_no` — where the record is on an arc, the fixed
  energy's flow is the detector of `A`, of `B`, in closed form.
* `recordApparatus`, ★★ `isFlowComposite_recordApparatus`, `recordApparatus_yes`,
  `recordApparatus_no`.
* ★★★ `record_as_apparatus` — the two fractions.
* ★★ `record_as_apparatus_threeQubit` — an instance on `ℂ⁸`: after `Yes` the second pointer
  says `Yes` on all its ready pairs, after `No` on none.

## Exact scope

* **Outside the corridor only.** For a first pointer within `ε` of the threshold the energy is
  a mixture of the two detectors' energies, it moves the first torus's second angle, and
  nothing is proved.
* **Two flows in sequence**, of two energies fixed in advance, for the times `L` and `L`. The
  composite is a finite composition of Hamiltonian flows of the arena with two tori
  (`isFlowComposite_recordApparatus`). It is not put on a clock here;
  `RecordLayer/AutonomousRecordNetwork.lean` (`machineFlow_one_add_rest`) does that for any
  finite sequence.
* **"Another subsystem" is `A P = P A` and `B P = P B`.** No tensor factorisation of the
  carrier is used. Without it the first detector changes `⟨A⟩` and the fractions are those of
  the carrier after the first run.
* The fractions are for a fixed carrier and a fixed first pointer; the volume over both
  pointers together is not computed.
* The first run has no exchange, so the first measurement is not made repeatable here.
* In the instance the two other factors are prepared in `|1⟩` and `|0⟩` by hand, so the second
  outcome copies the first.
* The detector's calibration (UA-24) is assumed. The weight is not derived. No new assumption.

## References

`RecordLayer/RecordControlledChain.lean` (`roleEnergy`, `roleSet`, `ctrlDetEnergy`,
`hamiltonianFlow_ctrlDet`, `yesArc`, `noArc`, `mem_yesArc`, `mem_noArc`);
`RecordLayer/HamiltonianBinaryMeasurement.lean` (`binaryFlow`, `binaryReady`,
`volume_binaryYes`, `rampF_deriv_lift`); `RecordLayer/SelectThenChainOutside.lean`
(`expectation_binaryFlow_of_commute`); `LF4/PointerTower.lean` (`Tower`,
`hamiltonianFlow_towerCoupled`, `IsFlowComposite`, `IsFlowComposite.prodMap`);
`RecordLayer/RegisterFromRecord.lean` (`expectation_regYYes_regRay`,
`expectation_regNYes_regRay`); `RecordLayer/RepeatableBinaryInstance.lean` (`bitProj`,
`regRay`); `specs/unified-record-spacetime-plan.md` (UA-24); `specs/BACKLOG.md` #445;
`specs/future-work.md`.
-/

@[expose] public section

noncomputable section

open Projectivization MeasureTheory Set Filter CSD.LF4 DifferentialForm
open scoped Manifold ContDiff LinearAlgebra.Projectivization Matrix.Norms.L2Operator Topology
open scoped Matrix ENNReal

namespace CSD.RecordLayer

/-! ### The detector that the record switches -/

section Switch

variable {N : ℕ}

/-- `hamiltonianFlow_ctrlDet` with the matrix that the records name given a name. -/
theorem hamiltonianFlow_ctrlDet_eq {r₀ : Equiv.Perm (Fin 3)} {L ε : ℝ} {g : ℝ → ℝ}
    {F : Equiv.Perm (Fin 3) → Matrix (Fin (N + 1)) (Fin (N + 1)) ℂ}
    (hF : ∀ r, (F r).IsHermitian) (hg : Function.Periodic g 1)
    (hc : ContDiff ℝ ∞ g) (n : ℕ) {ρ : Equiv.Perm (Fin 3)} {s : Tower N n}
    (hs : s ∈ roleSet r₀ L ε n ρ) (ψ : KTorus) {t : ℝ} (ht : 0 ≤ t)
    {M : Matrix (Fin (N + 1)) (Fin (N + 1)) ℂ} (hM : F ρ = M) :
    (towerForm_isSymplectic N (n + 1)).hamiltonianFlow
        (contMDiff_ctrlDetEnergy r₀ L ε F hg hc n) t ((s, ψ) : Tower N n × KTorus)
      = (towerForm_isSymplectic N (n + 1)).hamiltonianFlow
        (contMDiff_towerCoupledEnergy 0 M hg hc n) t ((s, ψ) : Tower N n × KTorus) := by
  subst hM
  exact hamiltonianFlow_ctrlDet hF hg hc n hs ψ ht

variable (r₀ : Equiv.Perm (Fin 3)) (A B : Matrix (Fin (N + 1)) (Fin (N + 1)) ℂ) (L ε : ℝ)

/-- **The projector that the record names**: `A` for the roles after `Yes`, `B` otherwise. -/
def switchF (r : Equiv.Perm (Fin 3)) : Matrix (Fin (N + 1)) (Fin (N + 1)) ℂ :=
  if r = r₀ * Equiv.swap 0 1 then A else B

theorem switchF_yes : switchF r₀ A B (r₀ * Equiv.swap 0 1) = A := by
  simp [switchF]

theorem switchF_no : switchF r₀ A B (r₀ * Equiv.swap 0 2) = B := by
  unfold switchF
  split_ifs with h
  · exact absurd (mul_left_cancel h : (Equiv.swap 0 2 : Equiv.Perm (Fin 3)) = Equiv.swap 0 1)
      (by decide)
  · rfl

/-- **The detector that the first record switches**: the flow, on the arena with two tori, of
the one energy `(2 + c(θ₁) ⟨A⟩ + (1 − c(θ₁)) ⟨B⟩) f(ψ₂)`, with `θ₁` the first torus's record
angle, `c` the smooth control and `ψ₂` the second torus's second angle. -/
def switchedDetector (t : ℝ) : Tower N 1 → Tower N 1 :=
  (towerForm_isSymplectic N 1).hamiltonianFlow
    (contMDiff_ctrlDetEnergy r₀ L ε (fun r => binaryB (switchF r₀ A B r)) rampF_periodic
      contDiff_rampF 0) t

variable {r₀ A B L ε}

theorem binaryB_switchF_isHermitian (hA : A.IsHermitian) (hB : B.IsHermitian)
    (r : Equiv.Perm (Fin 3)) : (binaryB (switchF r₀ A B r)).IsHermitian := by
  unfold switchF
  split_ifs
  exacts [binaryB_isHermitian hA, binaryB_isHermitian hB]

/-- ★★ **Where the first record says `Yes`, the fixed energy's flow is the detector of `A`**:
the carrier and the second torus move as under the detector of `A` on the arena with one
torus, and the first torus is left alone. -/
theorem switchedDetector_yes (hA : A.IsHermitian) (hB : B.IsHermitian) {s : Tower N 0}
    (hs : (s : KSigma (N + 1)).2.1 ∈ yesArc L ε) (ψ : KTorus) {t : ℝ} (ht : 0 ≤ t) :
    switchedDetector r₀ A B L ε t ((s, ψ) : Tower N 0 × KTorus)
      = ((setCarrier N 0 (binaryFlow A rampF_periodic contDiff_rampF t
            (towerCarrier N 0 s, ψ)).1 s,
          (binaryFlow A rampF_periodic contDiff_rampF t (towerCarrier N 0 s, ψ)).2) :
          Tower N 0 × KTorus) := by
  have h := hamiltonianFlow_ctrlDet_eq (r₀ := r₀) (L := L) (ε := ε)
    (F := fun r => binaryB (switchF r₀ A B r)) (binaryB_switchF_isHermitian hA hB)
    rampF_periodic contDiff_rampF 0 (ρ := r₀ * Equiv.swap 0 1) (s := s)
    (Or.inl ⟨hs, rfl⟩) ψ ht (M := binaryB A) (by rw [switchF_yes])
  unfold switchedDetector
  rw [h]
  exact hamiltonianFlow_towerCoupled Matrix.isHermitian_zero (binaryB_isHermitian hA)
    rampF_periodic contDiff_rampF t 0 s ψ

/-- ★★ **Where the first record says `No`, the fixed energy's flow is the detector of `B`.** -/
theorem switchedDetector_no (hA : A.IsHermitian) (hB : B.IsHermitian) {s : Tower N 0}
    (hs : (s : KSigma (N + 1)).2.1 ∈ noArc L ε) (ψ : KTorus) {t : ℝ} (ht : 0 ≤ t) :
    switchedDetector r₀ A B L ε t ((s, ψ) : Tower N 0 × KTorus)
      = ((setCarrier N 0 (binaryFlow B rampF_periodic contDiff_rampF t
            (towerCarrier N 0 s, ψ)).1 s,
          (binaryFlow B rampF_periodic contDiff_rampF t (towerCarrier N 0 s, ψ)).2) :
          Tower N 0 × KTorus) := by
  have h := hamiltonianFlow_ctrlDet_eq (r₀ := r₀) (L := L) (ε := ε)
    (F := fun r => binaryB (switchF r₀ A B r)) (binaryB_switchF_isHermitian hA hB)
    rampF_periodic contDiff_rampF 0 (ρ := r₀ * Equiv.swap 0 2) (s := s)
    (Or.inr ⟨hs, rfl⟩) ψ ht (M := binaryB B) (by rw [switchF_no])
  unfold switchedDetector
  rw [h]
  exact hamiltonianFlow_towerCoupled Matrix.isHermitian_zero (binaryB_isHermitian hB)
    rampF_periodic contDiff_rampF t 0 s ψ

end Switch

/-! ### The first measurement, then the measurement that its record switches -/

section Apparatus

variable {N : ℕ} (r₀ : Equiv.Perm (Fin 3)) (P A B : Matrix (Fin (N + 1)) (Fin (N + 1)) ℂ)
  (L ε : ℝ)

/-- The first detector, of `P`, on the arena with one torus. -/
def firstDetector : Tower N 0 → Tower N 0 :=
  binaryFlow P rampF_periodic contDiff_rampF L

/-- **The two measurements**: the detector of `P` on the first torus for the time `L`, then the
switched detector on the second torus for the time `L`. -/
def recordApparatus (z : Tower N 1) : Tower N 1 :=
  switchedDetector r₀ A B L ε L
    (Prod.map (firstDetector P L) (_root_.id : KTorus → KTorus) (z : Tower N 0 × KTorus))

/-- ★★ **The two measurements are a finite composition of Hamiltonian flows of the arena with
two tori**, with energies fixed in advance. -/
theorem isFlowComposite_recordApparatus :
    IsFlowComposite (towerForm_isSymplectic N 1) (recordApparatus r₀ P A B L ε) := by
  have h1 : IsFlowComposite (towerForm_isSymplectic N 0) (firstDetector P L) :=
    IsFlowComposite.flow (hβ := arenaForm_isSymplectic N)
      (contMDiff_coupledEnergy 0 (binaryB P) rampF_periodic contDiff_rampF) L
      IsFlowComposite.id
  exact IsFlowComposite.flow (hβ := towerForm_isSymplectic N 1)
    (contMDiff_ctrlDetEnergy r₀ L ε (fun r => binaryB (switchF r₀ A B r)) rampF_periodic
      contDiff_rampF 0) L h1.prodMap

variable {r₀ P A B L ε}

/-- After a first `Yes` outside the corridor, the second torus is where the detector of `A`
takes it from the carrier that the first run leaves, and the first torus is where the first
run left it. -/
theorem recordApparatus_yes (hA : A.IsHermitian) (hB : B.IsHermitian) (hL0 : 0 < L)
    (hL : L < 1 / 8) (hε0 : 0 < ε) (hε : ε < L) (z₀ : Tower N 0) (q₁ : KTorus)
    (hq : rep (firstDetector P L z₀ : KSigma (N + 1)).2.1 ∈ Ioc (3 * L + ε) (4 * L)) :
    recordApparatus r₀ P A B L ε ((z₀, q₁) : Tower N 0 × KTorus)
      = ((setCarrier N 0 (binaryFlow A rampF_periodic contDiff_rampF L
            (towerCarrier N 0 (firstDetector P L z₀), q₁)).1 (firstDetector P L z₀),
          (binaryFlow A rampF_periodic contDiff_rampF L
            (towerCarrier N 0 (firstDetector P L z₀), q₁)).2) : Tower N 0 × KTorus) :=
  switchedDetector_yes hA hB (s := firstDetector P L z₀) (mem_yesArc hL hε0 hε hq) q₁ hL0.le

/-- After a first `No` outside the corridor, the same with the detector of `B`. -/
theorem recordApparatus_no (hA : A.IsHermitian) (hB : B.IsHermitian) (hL0 : 0 < L)
    (hL : L < 1 / 8) (hε0 : 0 < ε) (hε : ε < L) (z₀ : Tower N 0) (q₁ : KTorus)
    (hq : rep (firstDetector P L z₀ : KSigma (N + 1)).2.1 ∈ Ioc (2 * L) (3 * L - ε)) :
    recordApparatus r₀ P A B L ε ((z₀, q₁) : Tower N 0 × KTorus)
      = ((setCarrier N 0 (binaryFlow B rampF_periodic contDiff_rampF L
            (towerCarrier N 0 (firstDetector P L z₀), q₁)).1 (firstDetector P L z₀),
          (binaryFlow B rampF_periodic contDiff_rampF L
            (towerCarrier N 0 (firstDetector P L z₀), q₁)).2) : Tower N 0 × KTorus) :=
  switchedDetector_no hA hB (s := firstDetector P L z₀) (mem_noArc hL hε0 hε hq) q₁ hL0.le

/-- The first detector keeps the weight of every Hermitian matrix that commutes with `P`. -/
theorem expectation_firstDetector_of_commute {M : Matrix (Fin (N + 1)) (Fin (N + 1)) ℂ}
    (hM : M.IsHermitian) (hMP : M * P = P * M) (hP : P.IsHermitian) (z₀ : Tower N 0) :
    expectation M (towerCarrier N 0 (firstDetector P L z₀))
      = expectation M (towerCarrier N 0 z₀) :=
  expectation_binaryFlow_of_commute hM hMP hP L (z₀ : KSigma (N + 1)).1
    (z₀ : KSigma (N + 1)).2

/-- ★★★ **A record as part of the apparatus of another measurement.** `P`, `A`, `B` Hermitian
projectors, `A` and `B` commuting with `P`, `0 < ε < L < 1/8`. The detector of `P` runs on the
first torus, then the switched detector, one energy fixed in advance, on the second. For every
start `z₀` of the carrier and the first pointer:

* if the first pointer ends in `(3L + ε, 4L]` (`Yes`), the ready pairs of the second pointer
  that end in `Yes` have volume `⟨A⟩` of the starting carrier times the volume of the ready
  pairs, and the first torus is where the first run left it;
* if it ends in `(2L, 3L − ε]` (`No`), the same with `⟨B⟩`. -/
theorem record_as_apparatus (hP : P.IsHermitian) (hA : A.IsHermitian) (hAA : A * A = A)
    (hB : B.IsHermitian) (hBB : B * B = B) (hAP : A * P = P * A) (hBP : B * P = P * B)
    (hL0 : 0 < L) (hL : L < 1 / 8) (hε0 : 0 < ε) (hε : ε < L) (z₀ : Tower N 0) :
    (rep (firstDetector P L z₀ : KSigma (N + 1)).2.1 ∈ Ioc (3 * L + ε) (4 * L)
      → volume {q₁ : KTorus | q₁ ∈ binaryReady L
            ∧ rep (recordApparatus r₀ P A B L ε ((z₀, q₁) : Tower N 0 × KTorus) :
                Tower N 0 × KTorus).2.1 ∈ Ioc (3 * L) (4 * L)}
          = ENNReal.ofReal (expectation A (towerCarrier N 0 z₀)) * volume (binaryReady L)
        ∧ ∀ q₁ : KTorus, ((recordApparatus r₀ P A B L ε ((z₀, q₁) : Tower N 0 × KTorus) :
              Tower N 0 × KTorus).1 : KSigma (N + 1)).2
          = (firstDetector P L z₀ : KSigma (N + 1)).2)
    ∧ (rep (firstDetector P L z₀ : KSigma (N + 1)).2.1 ∈ Ioc (2 * L) (3 * L - ε)
      → volume {q₁ : KTorus | q₁ ∈ binaryReady L
            ∧ rep (recordApparatus r₀ P A B L ε ((z₀, q₁) : Tower N 0 × KTorus) :
                Tower N 0 × KTorus).2.1 ∈ Ioc (3 * L) (4 * L)}
          = ENNReal.ofReal (expectation B (towerCarrier N 0 z₀)) * volume (binaryReady L)
        ∧ ∀ q₁ : KTorus, ((recordApparatus r₀ P A B L ε ((z₀, q₁) : Tower N 0 × KTorus) :
              Tower N 0 × KTorus).1 : KSigma (N + 1)).2
          = (firstDetector P L z₀ : KSigma (N + 1)).2) := by
  have hramp : ∀ φ : AddCircle (1 : ℝ), rep φ ∈ Ioc (0 : ℝ) (1 / 32)
      → rampF_periodic.deriv_periodic.lift φ = 1 := fun _ hφ => rampF_deriv_lift hφ
  have hL4 : L < 1 / 4 := by linarith
  refine ⟨fun hq => ⟨?_, fun q₁ => ?_⟩, fun hq => ⟨?_, fun q₁ => ?_⟩⟩
  · have hset : {q₁ : KTorus | q₁ ∈ binaryReady L
          ∧ rep (recordApparatus r₀ P A B L ε ((z₀, q₁) : Tower N 0 × KTorus) :
              Tower N 0 × KTorus).2.1 ∈ Ioc (3 * L) (4 * L)}
        = {q₁ : KTorus | q₁ ∈ binaryReady L
          ∧ rep (binaryFlow A rampF_periodic contDiff_rampF L
              (towerCarrier N 0 (firstDetector P L z₀), q₁)).2.1 ∈ Ioc (3 * L) (4 * L)} := by
      ext q₁
      rw [mem_ofPred_eq, mem_ofPred_eq, recordApparatus_yes hA hB hL0 hL hε0 hε z₀ q₁ hq]
    rw [hset, volume_binaryYes hA hAA rampF_periodic contDiff_rampF hramp hL0 hL4,
      expectation_firstDetector_of_commute hA hAP hP]
  · rw [recordApparatus_yes hA hB hL0 hL hε0 hε z₀ q₁ hq]
    rfl
  · have hset : {q₁ : KTorus | q₁ ∈ binaryReady L
          ∧ rep (recordApparatus r₀ P A B L ε ((z₀, q₁) : Tower N 0 × KTorus) :
              Tower N 0 × KTorus).2.1 ∈ Ioc (3 * L) (4 * L)}
        = {q₁ : KTorus | q₁ ∈ binaryReady L
          ∧ rep (binaryFlow B rampF_periodic contDiff_rampF L
              (towerCarrier N 0 (firstDetector P L z₀), q₁)).2.1 ∈ Ioc (3 * L) (4 * L)} := by
      ext q₁
      rw [mem_ofPred_eq, mem_ofPred_eq, recordApparatus_no hA hB hL0 hL hε0 hε z₀ q₁ hq]
    rw [hset, volume_binaryYes hB hBB rampF_periodic contDiff_rampF hramp hL0 hL4,
      expectation_firstDetector_of_commute hB hBP hP]
  · rw [recordApparatus_no hA hB hL0 hL hε0 hε z₀ q₁ hq]
    rfl

end Apparatus

/-! ### An instance on three qubits -/

section ThreeQubit

/-- ★★ **The instance on `ℂ⁸`.** The carrier starts at `(√(1−p)|0⟩ + √p|1⟩) ⊗ |1⟩ ⊗ |0⟩`. The
first detector measures the factor `s`. The second, switched by the first record, measures the
factor `y` after `Yes` and the factor `n` after `No`. After a first `Yes` outside the corridor
the second pointer says `Yes` on all its ready pairs; after a first `No`, on a set of volume
`0`. -/
theorem record_as_apparatus_threeQubit (r₀ : Equiv.Perm (Fin 3)) {L ε p : ℝ} (hL0 : 0 < L)
    (hL : L < 1 / 8) (hε0 : 0 < ε) (hε : ε < L) (hp0 : 0 ≤ p) (hp1 : p ≤ 1)
    (z₀ : Tower 7 0) (hz : towerCarrier 7 0 z₀ = regRay hp0 hp1) :
    (rep (firstDetector (bitProj sysYes) L z₀ : KSigma (7 + 1)).2.1
          ∈ Ioc (3 * L + ε) (4 * L)
      → volume {q₁ : KTorus | q₁ ∈ binaryReady L
            ∧ rep (recordApparatus r₀ (bitProj sysYes) (bitProj regYYes) (bitProj regNYes) L ε
                ((z₀, q₁) : Tower 7 0 × KTorus) : Tower 7 0 × KTorus).2.1
              ∈ Ioc (3 * L) (4 * L)}
          = volume (binaryReady L))
    ∧ (rep (firstDetector (bitProj sysYes) L z₀ : KSigma (7 + 1)).2.1
          ∈ Ioc (2 * L) (3 * L - ε)
      → volume {q₁ : KTorus | q₁ ∈ binaryReady L
            ∧ rep (recordApparatus r₀ (bitProj sysYes) (bitProj regYYes) (bitProj regNYes) L ε
                ((z₀, q₁) : Tower 7 0 × KTorus) : Tower 7 0 × KTorus).2.1
              ∈ Ioc (3 * L) (4 * L)}
          = 0) := by
  have h := record_as_apparatus (r₀ := r₀) (bitProj_isHermitian sysYes)
    (bitProj_isHermitian regYYes) (bitProj_mul_self regYYes) (bitProj_isHermitian regNYes)
    (bitProj_mul_self regNYes) (bitProj_mul_comm regYYes sysYes)
    (bitProj_mul_comm regNYes sysYes) hL0 hL hε0 hε z₀
  refine ⟨fun hq => ?_, fun hq => ?_⟩
  · rw [(h.1 hq).1, hz, expectation_regYYes_regRay, ENNReal.ofReal_one, one_mul]
  · rw [(h.2 hq).1, hz, expectation_regNYes_regRay, ENNReal.ofReal_zero, zero_mul]

end ThreeQubit

end CSD.RecordLayer

end
