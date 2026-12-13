/-
Copyright (c) 2026 Zayn Blore. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zayn Blore
-/
module

public import CsdLean4.RecordLayer.RepeatableBinaryMeasurement
public import Mathlib.LinearAlgebra.Matrix.Permutation

/-!
# RecordLayer/RepeatableBinaryInstance: a system and two registers meeting the package

**TERM-SCOPE(Hamiltonian)** — this module uses the *restricted* sense of "Hamiltonian";
`specs/TERMS.md` records what is backed and what is not.

**Category:** 7-SigmaLayer (dynamical measurement). The author's programme of 2026-12-13
("Physical origin of quantum measurement"), Task 4, the instance. BACKLOG #445.

`repeatableBinaryMeasurement` takes a projector, two exchanges and a calibrated carrier as
hypotheses. This module exhibits them, so the package is not vacuous.

* **General part.** On `ℂᴺ⁺¹` let `bitProj A` be the diagonal projector onto the basis vectors
  indexed by a finite set `A`, and let `σ` be a permutation of the indices with `σ ∘ σ = id`. Its
  permutation matrix is a Hermitian involution, and it carries `bitProj A` to `bitProj B` where
  `B = σ⁻¹ A`. Diagonal projectors commute.
* **The instance.** Three two-level factors, a system `s` and registers `y`, `n`, on `ℂ⁸` with the
  basis vector `|s y n⟩` at the index `4s + 2y + n`. `P` is "the system is `1`"; `S_y` exchanges
  the system with the register `y`, `S_n` with the register `n`. The carrier is
  `(√(1−p)|0⟩ + √p|1⟩) ⊗ |1⟩ ⊗ |0⟩`: the register `y` holds `1` and the register `n` holds `0`.

## Main results

* `bitProj`, `bitProj_isHermitian`, `bitProj_mul_self`, `bitProj_mul_comm`,
  `expectation_bitProj_mk`; `permMatrix_isHermitian`, `permMatrix_mul_self`,
  `permMatrix_mul_bitProj_mul` — the general part.
* `swapSY_val`, `swapSN_val`, `mem_sysYes_iff` — the two permutations are the exchanges of the
  binary digits, and `P` reads the system's digit.
* ★ `expectation_sysYes_regRay`, `expectation_swapSY_regRay`, `expectation_swapSN_regRay` — at the
  carrier, `⟨P⟩ = p`, `⟨S_y P S_y⟩ = 1`, `⟨S_n P S_n⟩ = 0`.
* ★★★ `repeatableBinaryMeasurement_threeQubit` — the package for this instance, for every
  `p ∈ [0, 1]`: first `Yes` fraction `p`; record kept; a fresh pointer repeats the first outcome
  outside the corridor; corridor volume at most `2ε / 32`.

## Exact scope

* One instance, on `ℂ⁸`. The registers are prepared in `|1⟩` and `|0⟩` by hand: that preparation
  is the registers' calibration, exhibited and not derived.
* The three factors are an indexing of `ℂ⁸` by binary digits (`swapSY_val`, `swapSN_val`,
  `mem_sysYes_iff`). No tensor product type is used.
* Everything else is as in `RepeatableBinaryMeasurement.lean`: three flows of three energies in
  sequence; the repeat is a fresh pointer on a second copy of the arena; nothing is claimed in the
  corridor; the detector's calibration (UA-24) is assumed.

## References

`RecordLayer/RepeatableBinaryMeasurement.lean` (`repeatableBinaryMeasurement`);
`RecordLayer/PointerControlledExchange.lean`; `RecordLayer/HamiltonianBinaryMeasurement.lean`;
`specs/unified-record-spacetime-plan.md` (UA-24); `specs/BACKLOG.md` #445; `specs/future-work.md`.
-/

@[expose] public section

noncomputable section

open Projectivization MeasureTheory Set CSD.LF4
open scoped Manifold ContDiff LinearAlgebra.Projectivization Matrix.Norms.L2Operator Topology
open scoped Matrix

namespace CSD.RecordLayer

/-! ### Diagonal projectors and exchanges of basis vectors -/

section General

variable {N : ℕ}

/-- **The diagonal projector** onto the basis vectors indexed by `A`. -/
def bitProj (A : Finset (Fin (N + 1))) : Matrix (Fin (N + 1)) (Fin (N + 1)) ℂ :=
  Matrix.diagonal fun i => if i ∈ A then 1 else 0

theorem bitProj_isHermitian (A : Finset (Fin (N + 1))) : (bitProj A).IsHermitian := by
  refine Matrix.isHermitian_diagonal_of_self_adjoint _ ?_
  rw [isSelfAdjoint_iff]
  ext i
  simp only [Pi.star_apply]
  split_ifs <;> simp

theorem bitProj_mul_self (A : Finset (Fin (N + 1))) : bitProj A * bitProj A = bitProj A := by
  unfold bitProj
  rw [Matrix.diagonal_mul_diagonal]
  congr 1
  ext i
  split_ifs <;> simp

theorem bitProj_mul_comm (A B : Finset (Fin (N + 1))) :
    bitProj A * bitProj B = bitProj B * bitProj A := by
  unfold bitProj
  rw [Matrix.diagonal_mul_diagonal, Matrix.diagonal_mul_diagonal]
  congr 1
  ext i
  exact mul_comm _ _

/-- The expectation of a diagonal projector: the weight of the vector on the chosen indices. -/
theorem expectation_bitProj_mk (A : Finset (Fin (N + 1))) (ψ : EuclideanSpace ℂ (Fin (N + 1)))
    (hψ : ψ ≠ 0) :
    expectation (bitProj A) (mk ℂ ψ hψ)
      = (∑ i, if i ∈ A then ‖ψ i‖ ^ 2 else 0) / ‖ψ‖ ^ 2 := by
  rw [expectation_mk]
  congr 1
  rw [show Matrix.toEuclideanLin (bitProj A) ψ
      = WithLp.toLp 2 (bitProj A *ᵥ WithLp.ofLp ψ) from rfl, PiLp.inner_apply, Complex.re_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  have hi : (WithLp.toLp 2 (bitProj A *ᵥ WithLp.ofLp ψ) : EuclideanSpace ℂ (Fin (N + 1))) i
      = (if i ∈ A then 1 else 0) * ψ i := by
    show (bitProj A *ᵥ WithLp.ofLp ψ) i = _
    rw [bitProj, Matrix.mulVec_diagonal]
  rw [hi]
  split_ifs
  · rw [one_mul, ← RCLike.re_to_complex]
    exact inner_self_eq_norm_sq _
  · rw [zero_mul, inner_zero_right, Complex.zero_re]

variable {σ : Equiv.Perm (Fin (N + 1))}

/-- The permutation matrix of an involution is Hermitian. -/
theorem permMatrix_isHermitian (hσ : ∀ i, σ (σ i) = i) : (σ.permMatrix ℂ).IsHermitian := by
  have hinv : σ⁻¹ = σ := Equiv.ext fun i => by
    rw [Equiv.Perm.inv_eq_iff_eq]
    exact (hσ i).symm
  rw [Matrix.IsHermitian, Matrix.conjTranspose_permMatrix, hinv]

/-- The permutation matrix of an involution squares to `1`. -/
theorem permMatrix_mul_self (hσ : ∀ i, σ (σ i) = i) :
    σ.permMatrix ℂ * σ.permMatrix ℂ = 1 := by
  have h1 : σ * σ = 1 := Equiv.ext fun i => by
    rw [Equiv.Perm.mul_apply, hσ]
    rfl
  rw [← Matrix.permMatrix_mul, h1, Matrix.permMatrix_one]

/-- **An exchange of basis vectors carries a diagonal projector to a diagonal projector**: the
one onto the indices that the exchange sends into `A`. -/
theorem permMatrix_mul_bitProj_mul (hσ : ∀ i, σ (σ i) = i) {A B : Finset (Fin (N + 1))}
    (hAB : ∀ i, σ i ∈ A ↔ i ∈ B) :
    σ.permMatrix ℂ * bitProj A * σ.permMatrix ℂ = bitProj B := by
  apply Matrix.mulVec_injective
  funext v
  rw [← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, Matrix.permMatrix_mulVec,
    Matrix.permMatrix_mulVec]
  ext i
  simp only [Function.comp_apply, bitProj, Matrix.mulVec_diagonal, hAB, hσ]

end General

/-! ### A system and two registers on `ℂ⁸` -/

section ThreeQubit

/-- The indices `4s + 2y + n` at which the system's digit `s` is `1`. -/
def sysYes : Finset (Fin (7 + 1)) := {4, 5, 6, 7}

/-- The indices at which the register `y` holds `1`. -/
def regYYes : Finset (Fin (7 + 1)) := {2, 3, 6, 7}

/-- The indices at which the register `n` holds `1`. -/
def regNYes : Finset (Fin (7 + 1)) := {1, 3, 5, 7}

/-- The exchange of the system with the register `y`, on the indices. -/
def swapSY : Equiv.Perm (Fin (7 + 1)) := Equiv.swap 2 4 * Equiv.swap 3 5

/-- The exchange of the system with the register `n`, on the indices. -/
def swapSN : Equiv.Perm (Fin (7 + 1)) := Equiv.swap 1 4 * Equiv.swap 3 6

/-- `P` reads the system's digit. -/
theorem mem_sysYes_iff : ∀ i : Fin (7 + 1), i ∈ sysYes ↔ i.val / 4 % 2 = 1 := by decide

/-- `swapSY` exchanges the digits `s` and `y` of `4s + 2y + n`. -/
theorem swapSY_val : ∀ i : Fin (7 + 1),
    (swapSY i).val = 4 * (i.val / 2 % 2) + 2 * (i.val / 4 % 2) + i.val % 2 := by decide

/-- `swapSN` exchanges the digits `s` and `n` of `4s + 2y + n`. -/
theorem swapSN_val : ∀ i : Fin (7 + 1),
    (swapSN i).val = 4 * (i.val % 2) + 2 * (i.val / 2 % 2) + i.val / 4 % 2 := by decide

theorem swapSY_swapSY : ∀ i : Fin (7 + 1), swapSY (swapSY i) = i := by decide

theorem swapSN_swapSN : ∀ i : Fin (7 + 1), swapSN (swapSN i) = i := by decide

theorem swapSY_mem_sysYes : ∀ i : Fin (7 + 1), swapSY i ∈ sysYes ↔ i ∈ regYYes := by decide

theorem swapSN_mem_sysYes : ∀ i : Fin (7 + 1), swapSN i ∈ sysYes ↔ i ∈ regNYes := by decide

/-- `S_y P S_y` is "the register `y` holds `1`". -/
theorem swapSY_conj_sysYes :
    swapSY.permMatrix ℂ * bitProj sysYes * swapSY.permMatrix ℂ = bitProj regYYes :=
  permMatrix_mul_bitProj_mul swapSY_swapSY swapSY_mem_sysYes

/-- `S_n P S_n` is "the register `n` holds `1`". -/
theorem swapSN_conj_sysYes :
    swapSN.permMatrix ℂ * bitProj sysYes * swapSN.permMatrix ℂ = bitProj regNYes :=
  permMatrix_mul_bitProj_mul swapSN_swapSN swapSN_mem_sysYes

/-- The vector `(√(1−p)|0⟩ + √p|1⟩) ⊗ |1⟩ ⊗ |0⟩`: components at the indices `2` and `6`. -/
def regVec (p : ℝ) : EuclideanSpace ℂ (Fin (7 + 1)) :=
  WithLp.toLp 2 fun i =>
    if i = 2 then ((Real.sqrt (1 - p) : ℝ) : ℂ) else if i = 6 then ((Real.sqrt p : ℝ) : ℂ) else 0

/-- The squared moduli of the components. -/
theorem norm_regVec_apply_sq {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (i : Fin (7 + 1)) :
    ‖regVec p i‖ ^ 2 = if i = 2 then 1 - p else if i = 6 then p else 0 := by
  show ‖(if i = 2 then ((Real.sqrt (1 - p) : ℝ) : ℂ)
    else if i = 6 then ((Real.sqrt p : ℝ) : ℂ) else 0)‖ ^ 2 = _
  split_ifs
  · rw [Complex.norm_real, Real.norm_eq_abs, sq_abs, Real.sq_sqrt (sub_nonneg.2 hp1)]
  · rw [Complex.norm_real, Real.norm_eq_abs, sq_abs, Real.sq_sqrt hp0]
  · simp

theorem norm_regVec_sq {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) : ‖regVec p‖ ^ 2 = 1 := by
  rw [EuclideanSpace.norm_sq_eq]
  simp only [norm_regVec_apply_sq hp0 hp1]
  refine (Fin.sum_univ_eight _).trans ?_
  simp

theorem regVec_ne_zero {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) : regVec p ≠ 0 := fun h => by
  have h1 := norm_regVec_sq hp0 hp1
  rw [h, norm_zero] at h1
  norm_num at h1

/-- **The calibrated carrier**: the system has weight `p` on `1`, the register `y` holds `1` and
the register `n` holds `0`. -/
def regRay {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) : CPN (7 + 1) :=
  mk ℂ (regVec p) (regVec_ne_zero hp0 hp1)

/-- ★ The system's weight on `1` is `p`. -/
theorem expectation_sysYes_regRay {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) :
    expectation (bitProj sysYes) (regRay hp0 hp1) = p := by
  rw [regRay, expectation_bitProj_mk, norm_regVec_sq hp0 hp1, div_one]
  simp only [norm_regVec_apply_sq hp0 hp1]
  refine (Fin.sum_univ_eight _).trans ?_
  simp [sysYes]

/-- ★ The register `y` is calibrated: `⟨S_y P S_y⟩ = 1`. -/
theorem expectation_swapSY_regRay {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) :
    expectation (swapSY.permMatrix ℂ * bitProj sysYes * swapSY.permMatrix ℂ) (regRay hp0 hp1)
      = 1 := by
  rw [swapSY_conj_sysYes, regRay, expectation_bitProj_mk, norm_regVec_sq hp0 hp1, div_one]
  simp only [norm_regVec_apply_sq hp0 hp1]
  refine (Fin.sum_univ_eight _).trans ?_
  simp [regYYes]

/-- ★ The register `n` is calibrated: `⟨S_n P S_n⟩ = 0`. -/
theorem expectation_swapSN_regRay {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) :
    expectation (swapSN.permMatrix ℂ * bitProj sysYes * swapSN.permMatrix ℂ) (regRay hp0 hp1)
      = 0 := by
  rw [swapSN_conj_sysYes, regRay, expectation_bitProj_mk, norm_regVec_sq hp0 hp1, div_one]
  simp only [norm_regVec_apply_sq hp0 hp1]
  refine (Fin.sum_univ_eight _).trans ?_
  simp [regNYes]

/-- ★★★ **The package holds for a system and two registers.** On `ℂ⁸` with `P` "the system is
`1`", `S_y`, `S_n` the exchanges of the system with the two registers, and the carrier
`(√(1−p)|0⟩ + √p|1⟩) ⊗ |1⟩ ⊗ |0⟩`, for every `p ∈ [0, 1]` and `0 < ε < L < 1/8`:

* the first `Yes` fraction is `p`;
* the detector's record survives the exchanges;
* for a ready pointer left in `(3L + ε, 4L]`, a fresh ready pointer through the same detector on
  the final carrier ends in `Yes` on all of its ready pairs;
* for a ready pointer left in `(2L, 3L − ε]`, a fresh one ends in `Yes` on none;
* the ready pairs left in the corridor `(3L − ε, 3L + ε]` have volume at most `2ε / 32`.

The detector's calibration (UA-24) is assumed; the registers are prepared by hand. -/
theorem repeatableBinaryMeasurement_threeQubit {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) {L ε : ℝ}
    (hL0 : 0 < L) (hL : L < 1 / 8) (hε0 : 0 < ε) (hε : ε < L) :
    volume {q : KTorus | q ∈ binaryReady L
        ∧ rep (binaryFlow (bitProj sysYes) rampF_periodic contDiff_rampF L
          (regRay hp0 hp1, q)).2.1 ∈ Ioc (3 * L) (4 * L)}
      = ENNReal.ofReal p * volume (binaryReady L)
    ∧ (∀ q : KTorus, (repeatProtocol (bitProj sysYes) (swapSY.permMatrix ℂ)
          (swapSN.permMatrix ℂ) L ε (regRay hp0 hp1, q)).2.1
        = (binaryFlow (bitProj sysYes) rampF_periodic contDiff_rampF L
          (regRay hp0 hp1, q)).2.1)
    ∧ (∀ q : KTorus, rep (binaryFlow (bitProj sysYes) rampF_periodic contDiff_rampF L
          (regRay hp0 hp1, q)).2.1 ∈ Ioc (3 * L + ε) (4 * L) →
        volume {q' : KTorus | q' ∈ binaryReady L
            ∧ rep (binaryFlow (bitProj sysYes) rampF_periodic contDiff_rampF L
              ((repeatProtocol (bitProj sysYes) (swapSY.permMatrix ℂ) (swapSN.permMatrix ℂ)
                L ε (regRay hp0 hp1, q)).1, q')).2.1 ∈ Ioc (3 * L) (4 * L)}
          = volume (binaryReady L))
    ∧ (∀ q : KTorus, rep (binaryFlow (bitProj sysYes) rampF_periodic contDiff_rampF L
          (regRay hp0 hp1, q)).2.1 ∈ Ioc (2 * L) (3 * L - ε) →
        volume {q' : KTorus | q' ∈ binaryReady L
            ∧ rep (binaryFlow (bitProj sysYes) rampF_periodic contDiff_rampF L
              ((repeatProtocol (bitProj sysYes) (swapSY.permMatrix ℂ) (swapSN.permMatrix ℂ)
                L ε (regRay hp0 hp1, q)).1, q')).2.1 ∈ Ioc (3 * L) (4 * L)}
          = 0)
    ∧ volume {q : KTorus | q ∈ binaryReady L
        ∧ rep (binaryFlow (bitProj sysYes) rampF_periodic contDiff_rampF L
          (regRay hp0 hp1, q)).2.1 ∈ Ioc (3 * L - ε) (3 * L + ε)}
      ≤ ENNReal.ofReal (2 * ε) * ENNReal.ofReal (1 / 32) := by
  have h := repeatableBinaryMeasurement (bitProj_isHermitian sysYes) (bitProj_mul_self sysYes)
    (permMatrix_isHermitian swapSY_swapSY) (permMatrix_mul_self swapSY_swapSY)
    (permMatrix_isHermitian swapSN_swapSN) (permMatrix_mul_self swapSN_swapSN)
    (by rw [swapSY_conj_sysYes]; exact bitProj_mul_comm _ _)
    (by rw [swapSN_conj_sysYes]; exact bitProj_mul_comm _ _)
    hL0 hL hε0 hε (regRay hp0 hp1) (expectation_swapSY_regRay hp0 hp1)
    (expectation_swapSN_regRay hp0 hp1)
  rw [expectation_sysYes_regRay hp0 hp1] at h
  exact h

end ThreeQubit

end CSD.RecordLayer

end
