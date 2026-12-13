/-
Copyright (c) 2026 Zayn Blore. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zayn Blore
-/
module

public import CsdLean4.RecordLayer.BinaryPreparationGap

/-!
# RecordLayer/RegisterFromRecord: the register of the next measurement is the last one's record

**TERM-SCOPE(Hamiltonian)** — this module uses the *restricted* sense of "Hamiltonian";
`specs/TERMS.md` records what is backed and what is not.

**Category:** 7-SigmaLayer (dynamical measurement). The author's programme of 2026-12-13
("Physical origin of quantum measurement"), Task 5, the registers. BACKLOG #445. The author's
choice of 2026-12-13: the registers are earlier records.

The protocol of `RepeatableBinaryInstance.lean` needs a register holding `1` and a register
holding `0`. This module shows where they come from after the first run: from the run itself.

Index `ℂ⁸` by `4s + 2y + n` and start at `(√(1−p)|0⟩ + √p|1⟩) ⊗ |1⟩ ⊗ |0⟩`. Run the protocol
with the factor `s` as the system.

* **After `Yes`** (first pointer in `(3L + ε, 4L]`): the factor `s` holds `1`, the factor `n`
  still holds `0`, and the factor `y` carries the weight `p`. So the carrier is calibrated for a
  second measurement with `y` as the system, `s` as the register of `1` and `n` as the register
  of `0`.
* **After `No`** (first pointer in `(2L, 3L − ε]`): the factor `s` holds `0`, the factor `y`
  still holds `1`, and the factor `n` carries the weight `p`. So the carrier is calibrated for a
  second measurement with `n` as the system, `y` as the register of `1` and `s` as the register
  of `0`.

In both cases the factor that the first record describes becomes a register of the second run.

## Main results

* `expectation_bitProj_repeatProtocol_yes`, `expectation_bitProj_repeatProtocol_no` — on a
  branch, a diagonal projector on the final carrier is the exchanged diagonal projector on the
  carrier that entered.
* `swapYN`, `swapYN_val` — the exchange of the two registers' digits.
* ★★ `register_from_record_yes`, `register_from_record_no` — the three calibrations of the second
  measurement hold on the carrier that the first run leaves.
* ★★★ `second_measurement_after_yes`, `second_measurement_after_no` — so the second measurement
  has first `Yes` fraction `p` and repeat failure volume at most `2ε / 32`, with no register
  prepared by hand after the first run.

## Exact scope

* The first run still starts from registers prepared by hand in `|1⟩` and `|0⟩`: the chain has a
  first link that is not explained. After it, each run outside its corridor leaves one factor
  carrying the weight `p`, one holding `1` and one holding `0`, so no new register is consumed.
* **The weight `p` is moved, not used up.** After a `Yes` the factor `y` carries the same weight
  `p` that the system entered with, and the second measurement (of `y`) says `Yes` on the
  fraction `p` again, whatever the first outcome was. The first outcome is repeated by measuring
  the factor `s`; the factor `y` is a second, independent trial of the same weight. This is how
  the protocol conditions the carrier: by exchange with a register, not by projection.
* Nothing is claimed when the first pointer is in the corridor.
* The statements are expectations of diagonal projectors (`1`, `0`, `p`), which is what the
  package's hypotheses ask. They do not identify the final vector.
* The detector's calibration (UA-24) is assumed throughout. The weight is not derived.

## References

`RecordLayer/RepeatableBinaryMeasurement.lean` (`expectation_repeatProtocol_yes_of_commute`,
`expectation_repeatProtocol_no_of_commute`); `RecordLayer/RepeatableBinaryInstance.lean`;
`RecordLayer/BinaryMeasurementTradeoff.lean` (`volume_repeatFailure_le`);
`RecordLayer/BinaryPreparationGap.lean` (`binaryYesSet`);
`specs/unified-record-spacetime-plan.md` (UA-24); `specs/BACKLOG.md` #445; `specs/future-work.md`.
-/

@[expose] public section

noncomputable section

open Projectivization MeasureTheory Set Filter CSD.LF4
open scoped Manifold ContDiff LinearAlgebra.Projectivization Matrix.Norms.L2Operator Topology
open scoped Matrix

namespace CSD.RecordLayer

/-! ### Diagonal projectors along a branch -/

section General

variable {N : ℕ} {σ : Equiv.Perm (Fin (N + 1))}

/-- On the `Yes` branch, a diagonal projector on the final carrier is the exchanged diagonal
projector on the carrier that entered. -/
theorem expectation_bitProj_repeatProtocol_yes (hσ : ∀ i, σ (σ i) = i)
    (A : Finset (Fin (N + 1))) {B B' : Finset (Fin (N + 1))} (hB : ∀ i, σ i ∈ B ↔ i ∈ B')
    {Sn : Matrix (Fin (N + 1)) (Fin (N + 1)) ℂ} (hSn : Sn.IsHermitian) {L ε : ℝ}
    (hL : L < 1 / 8) (hε0 : 0 < ε) (hε : ε < L) (x : CPN (N + 1)) (q : KTorus)
    (hq : rep (binaryFlow (bitProj A) rampF_periodic contDiff_rampF L (x, q)).2.1
      ∈ Ioc (3 * L + ε) (4 * L)) :
    expectation (bitProj B) (repeatProtocol (bitProj A) (σ.permMatrix ℂ) Sn L ε (x, q)).1
      = expectation (bitProj B') x := by
  rw [expectation_repeatProtocol_yes_of_commute (bitProj_isHermitian A) (bitProj_isHermitian B)
    (permMatrix_isHermitian hσ) (permMatrix_mul_self hσ) hSn
    (by rw [permMatrix_mul_bitProj_mul hσ hB]; exact bitProj_mul_comm _ _) hL hε0 hε x q hq,
    permMatrix_mul_bitProj_mul hσ hB]

/-- On the `No` branch, a diagonal projector on the final carrier is the exchanged diagonal
projector on the carrier that entered. -/
theorem expectation_bitProj_repeatProtocol_no (hσ : ∀ i, σ (σ i) = i)
    (A : Finset (Fin (N + 1))) {B B' : Finset (Fin (N + 1))} (hB : ∀ i, σ i ∈ B ↔ i ∈ B')
    {Sy : Matrix (Fin (N + 1)) (Fin (N + 1)) ℂ} (hSy : Sy.IsHermitian) {L ε : ℝ}
    (hL : L < 1 / 8) (hε0 : 0 < ε) (hε : ε < L) (x : CPN (N + 1)) (q : KTorus)
    (hq : rep (binaryFlow (bitProj A) rampF_periodic contDiff_rampF L (x, q)).2.1
      ∈ Ioc (2 * L) (3 * L - ε)) :
    expectation (bitProj B) (repeatProtocol (bitProj A) Sy (σ.permMatrix ℂ) L ε (x, q)).1
      = expectation (bitProj B') x := by
  rw [expectation_repeatProtocol_no_of_commute (bitProj_isHermitian A) (bitProj_isHermitian B)
    hSy (permMatrix_isHermitian hσ) (permMatrix_mul_self hσ)
    (by rw [permMatrix_mul_bitProj_mul hσ hB]; exact bitProj_mul_comm _ _) hL hε0 hε x q hq,
    permMatrix_mul_bitProj_mul hσ hB]

end General

/-! ### The system with two registers: the second measurement -/

/-- The exchange of the two registers, on the indices. -/
def swapYN : Equiv.Perm (Fin (7 + 1)) := Equiv.swap 1 2 * Equiv.swap 5 6

/-- `swapYN` exchanges the digits `y` and `n` of `4s + 2y + n`. -/
theorem swapYN_val : ∀ i : Fin (7 + 1),
    (swapYN i).val = 4 * (i.val / 4 % 2) + 2 * (i.val % 2) + i.val / 2 % 2 := by decide

theorem swapYN_swapYN : ∀ i : Fin (7 + 1), swapYN (swapYN i) = i := by decide

theorem swapSY_mem_regYYes : ∀ i : Fin (7 + 1), swapSY i ∈ regYYes ↔ i ∈ sysYes := by decide

theorem swapSY_mem_regNYes : ∀ i : Fin (7 + 1), swapSY i ∈ regNYes ↔ i ∈ regNYes := by decide

theorem swapSN_mem_regNYes : ∀ i : Fin (7 + 1), swapSN i ∈ regNYes ↔ i ∈ sysYes := by decide

theorem swapSN_mem_regYYes : ∀ i : Fin (7 + 1), swapSN i ∈ regYYes ↔ i ∈ regYYes := by decide

theorem swapYN_mem_regYYes : ∀ i : Fin (7 + 1), swapYN i ∈ regYYes ↔ i ∈ regNYes := by decide

theorem swapYN_mem_regNYes : ∀ i : Fin (7 + 1), swapYN i ∈ regNYes ↔ i ∈ regYYes := by decide

/-- At the starting carrier the register `y` holds `1`. -/
theorem expectation_regYYes_regRay {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) :
    expectation (bitProj regYYes) (regRay hp0 hp1) = 1 := by
  rw [← swapSY_conj_sysYes]
  exact expectation_swapSY_regRay hp0 hp1

/-- At the starting carrier the register `n` holds `0`. -/
theorem expectation_regNYes_regRay {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) :
    expectation (bitProj regNYes) (regRay hp0 hp1) = 0 := by
  rw [← swapSN_conj_sysYes]
  exact expectation_swapSN_regRay hp0 hp1

section Chain

variable {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) {L ε : ℝ}

/-- ★★ **After `Yes`, the carrier is calibrated for a second measurement** of the factor `y`,
with the factor `s` (which the record says holds `1`) as the register of `1` and the factor `n`
as the register of `0`. -/
theorem register_from_record_yes (hL : L < 1 / 8) (hε0 : 0 < ε) (hε : ε < L) (q : KTorus)
    (hq : rep (binaryFlow (bitProj sysYes) rampF_periodic contDiff_rampF L
      (regRay hp0 hp1, q)).2.1 ∈ Ioc (3 * L + ε) (4 * L)) :
    expectation (bitProj regYYes) (repeatProtocol (bitProj sysYes) (swapSY.permMatrix ℂ)
        (swapSN.permMatrix ℂ) L ε (regRay hp0 hp1, q)).1 = p
    ∧ expectation (swapSY.permMatrix ℂ * bitProj regYYes * swapSY.permMatrix ℂ)
        (repeatProtocol (bitProj sysYes) (swapSY.permMatrix ℂ) (swapSN.permMatrix ℂ) L ε
          (regRay hp0 hp1, q)).1 = 1
    ∧ expectation (swapYN.permMatrix ℂ * bitProj regYYes * swapYN.permMatrix ℂ)
        (repeatProtocol (bitProj sysYes) (swapSY.permMatrix ℂ) (swapSN.permMatrix ℂ) L ε
          (regRay hp0 hp1, q)).1 = 0 := by
  have hSn := permMatrix_isHermitian (σ := swapSN) swapSN_swapSN
  refine ⟨?_, ?_, ?_⟩
  · rw [expectation_bitProj_repeatProtocol_yes swapSY_swapSY sysYes swapSY_mem_regYYes hSn hL
      hε0 hε _ q hq]
    exact expectation_sysYes_regRay hp0 hp1
  · rw [permMatrix_mul_bitProj_mul swapSY_swapSY swapSY_mem_regYYes,
      expectation_bitProj_repeatProtocol_yes swapSY_swapSY sysYes swapSY_mem_sysYes hSn hL
      hε0 hε _ q hq]
    exact expectation_regYYes_regRay hp0 hp1
  · rw [permMatrix_mul_bitProj_mul swapYN_swapYN swapYN_mem_regYYes,
      expectation_bitProj_repeatProtocol_yes swapSY_swapSY sysYes swapSY_mem_regNYes hSn hL
      hε0 hε _ q hq]
    exact expectation_regNYes_regRay hp0 hp1

/-- ★★ **After `No`, the carrier is calibrated for a second measurement** of the factor `n`,
with the factor `y` as the register of `1` and the factor `s` (which the record says holds `0`)
as the register of `0`. -/
theorem register_from_record_no (hL : L < 1 / 8) (hε0 : 0 < ε) (hε : ε < L) (q : KTorus)
    (hq : rep (binaryFlow (bitProj sysYes) rampF_periodic contDiff_rampF L
      (regRay hp0 hp1, q)).2.1 ∈ Ioc (2 * L) (3 * L - ε)) :
    expectation (bitProj regNYes) (repeatProtocol (bitProj sysYes) (swapSY.permMatrix ℂ)
        (swapSN.permMatrix ℂ) L ε (regRay hp0 hp1, q)).1 = p
    ∧ expectation (swapYN.permMatrix ℂ * bitProj regNYes * swapYN.permMatrix ℂ)
        (repeatProtocol (bitProj sysYes) (swapSY.permMatrix ℂ) (swapSN.permMatrix ℂ) L ε
          (regRay hp0 hp1, q)).1 = 1
    ∧ expectation (swapSN.permMatrix ℂ * bitProj regNYes * swapSN.permMatrix ℂ)
        (repeatProtocol (bitProj sysYes) (swapSY.permMatrix ℂ) (swapSN.permMatrix ℂ) L ε
          (regRay hp0 hp1, q)).1 = 0 := by
  have hSy := permMatrix_isHermitian (σ := swapSY) swapSY_swapSY
  refine ⟨?_, ?_, ?_⟩
  · rw [expectation_bitProj_repeatProtocol_no swapSN_swapSN sysYes swapSN_mem_regNYes hSy hL
      hε0 hε _ q hq]
    exact expectation_sysYes_regRay hp0 hp1
  · rw [permMatrix_mul_bitProj_mul swapYN_swapYN swapYN_mem_regNYes,
      expectation_bitProj_repeatProtocol_no swapSN_swapSN sysYes swapSN_mem_regYYes hSy hL
      hε0 hε _ q hq]
    exact expectation_regYYes_regRay hp0 hp1
  · rw [permMatrix_mul_bitProj_mul swapSN_swapSN swapSN_mem_regNYes,
      expectation_bitProj_repeatProtocol_no swapSN_swapSN sysYes swapSN_mem_sysYes hSy hL
      hε0 hε _ q hq]
    exact expectation_regNYes_regRay hp0 hp1

/-- ★★★ **The second measurement after a `Yes`**, of the factor `y`, with the registers that the
first run left: its `Yes` fraction is `p` and its repeat fails on a set of volume at most
`2ε / 32`. No register is prepared by hand after the first run. -/
theorem second_measurement_after_yes (hL0 : 0 < L) (hL : L < 1 / 8) (hε0 : 0 < ε) (hε : ε < L)
    (q : KTorus)
    (hq : rep (binaryFlow (bitProj sysYes) rampF_periodic contDiff_rampF L
      (regRay hp0 hp1, q)).2.1 ∈ Ioc (3 * L + ε) (4 * L)) :
    volume (binaryYesSet (bitProj regYYes) L
        (repeatProtocol (bitProj sysYes) (swapSY.permMatrix ℂ) (swapSN.permMatrix ℂ) L ε
          (regRay hp0 hp1, q)).1)
      = ENNReal.ofReal p * volume (binaryReady L)
    ∧ volume (repeatFailure (bitProj regYYes) (swapSY.permMatrix ℂ) (swapYN.permMatrix ℂ) L ε
        (repeatProtocol (bitProj sysYes) (swapSY.permMatrix ℂ) (swapSN.permMatrix ℂ) L ε
          (regRay hp0 hp1, q)).1)
      ≤ ENNReal.ofReal (2 * ε) * ENNReal.ofReal (1 / 32) := by
  obtain ⟨h1, h2, h3⟩ := register_from_record_yes hp0 hp1 hL hε0 hε q hq
  have hP := bitProj_isHermitian regYYes
  have hPP := bitProj_mul_self regYYes
  refine ⟨?_, ?_⟩
  · have h := volume_binaryYes hP hPP rampF_periodic contDiff_rampF rampF_hramp hL0
      (by linarith : L < 1 / 4) (repeatProtocol (bitProj sysYes) (swapSY.permMatrix ℂ)
        (swapSN.permMatrix ℂ) L ε (regRay hp0 hp1, q)).1
    rw [h1] at h
    exact h
  · exact volume_repeatFailure_le hP hPP (permMatrix_isHermitian swapSY_swapSY)
      (permMatrix_mul_self swapSY_swapSY) (permMatrix_isHermitian swapYN_swapYN)
      (permMatrix_mul_self swapYN_swapYN)
      (by rw [permMatrix_mul_bitProj_mul swapSY_swapSY swapSY_mem_regYYes]
          exact bitProj_mul_comm _ _)
      (by rw [permMatrix_mul_bitProj_mul swapYN_swapYN swapYN_mem_regYYes]
          exact bitProj_mul_comm _ _)
      hL0 hL hε0 hε _ h2 h3

/-- ★★★ **The second measurement after a `No`**, of the factor `n`, with the registers that the
first run left: its `Yes` fraction is `p` and its repeat fails on a set of volume at most
`2ε / 32`. No register is prepared by hand after the first run. -/
theorem second_measurement_after_no (hL0 : 0 < L) (hL : L < 1 / 8) (hε0 : 0 < ε) (hε : ε < L)
    (q : KTorus)
    (hq : rep (binaryFlow (bitProj sysYes) rampF_periodic contDiff_rampF L
      (regRay hp0 hp1, q)).2.1 ∈ Ioc (2 * L) (3 * L - ε)) :
    volume (binaryYesSet (bitProj regNYes) L
        (repeatProtocol (bitProj sysYes) (swapSY.permMatrix ℂ) (swapSN.permMatrix ℂ) L ε
          (regRay hp0 hp1, q)).1)
      = ENNReal.ofReal p * volume (binaryReady L)
    ∧ volume (repeatFailure (bitProj regNYes) (swapYN.permMatrix ℂ) (swapSN.permMatrix ℂ) L ε
        (repeatProtocol (bitProj sysYes) (swapSY.permMatrix ℂ) (swapSN.permMatrix ℂ) L ε
          (regRay hp0 hp1, q)).1)
      ≤ ENNReal.ofReal (2 * ε) * ENNReal.ofReal (1 / 32) := by
  obtain ⟨h1, h2, h3⟩ := register_from_record_no hp0 hp1 hL hε0 hε q hq
  have hP := bitProj_isHermitian regNYes
  have hPP := bitProj_mul_self regNYes
  refine ⟨?_, ?_⟩
  · have h := volume_binaryYes hP hPP rampF_periodic contDiff_rampF rampF_hramp hL0
      (by linarith : L < 1 / 4) (repeatProtocol (bitProj sysYes) (swapSY.permMatrix ℂ)
        (swapSN.permMatrix ℂ) L ε (regRay hp0 hp1, q)).1
    rw [h1] at h
    exact h
  · exact volume_repeatFailure_le hP hPP (permMatrix_isHermitian swapYN_swapYN)
      (permMatrix_mul_self swapYN_swapYN) (permMatrix_isHermitian swapSN_swapSN)
      (permMatrix_mul_self swapSN_swapSN)
      (by rw [permMatrix_mul_bitProj_mul swapYN_swapYN swapYN_mem_regNYes]
          exact bitProj_mul_comm _ _)
      (by rw [permMatrix_mul_bitProj_mul swapSN_swapSN swapSN_mem_regNYes]
          exact bitProj_mul_comm _ _)
      hL0 hL hε0 hε _ h2 h3

end Chain

end CSD.RecordLayer

end
