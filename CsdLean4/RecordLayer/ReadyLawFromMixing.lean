/-
Copyright (c) 2026 Zayn Blore. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zayn Blore
-/
module

public import CsdLean4.Mathlib.Dynamics.CatMapStrongMixing
public import CsdLean4.RecordLayer.GainDetector
public import CsdLean4.RecordLayer.RegisterFromRecord

/-!
# RecordLayer/ReadyLawFromMixing: where the uniform ready law can come from, and what else is needed

**TERM-SCOPE(Hamiltonian)** — this module uses the *restricted* sense of "Hamiltonian";
`specs/TERMS.md` records what is backed and what is not.

**Category:** 7-SigmaLayer (dynamical measurement). The author's programme "From physical
records to emergent spacetime", RS4 (physical origin of UA-24), tasks 3, 8 and 10. BACKLOG #445.
No new assumption.

`PointerCalibration.lean` shows that the calibrated detector needs the pointer's first angle
uniform on the ready interval, and `GainDetector.lean` that a pointer spread over its whole
circle reads nothing. This module joins the two with the deterministic mixing already in the
corpus.

**Mixing and one record give the ready law in the limit** (`Mixing.tendsto_cond_ratio`,
`tendsto_share_after_cat`): let the pointer start anywhere in a set `A` of positive volume, be
carried by `n` steps of a mixing map, and then be found in the ready cell. Among those starts
the share on which the detector says `Yes` tends to `⟨P⟩` as `n → ∞`. Nothing is asked of `A`
but positive volume. The instance is Arnold's cat map on the pointer torus (`cat_mixing`).

**Conservation of the measured weight is not enough** (`conserving_detector_reads_other_weight`):
for the system with two registers there is a member of the family, matched in every other
respect, whose flow conserves the system's weight `⟨P⟩` and whose share of `Yes` is `1` on the
carriers `regRay` of every weight `p`. It couples through the register `y`. So the detector must
couple through `P` itself; that it leaves `⟨P⟩` unchanged does not make it a detector of `P`.

`real_detectorYes_matched` is the calibrated detector as a member of the family: the uniform law
on `(0, L]`, slope `1`, time `L`, gain `1`, background `2`, readout `(3L, 4L]`.

## Exact scope

* **A limit, with no rate.** The share after `n` steps is not computed. The rate of the cat map
  on rectangles is in `Mathlib/Dynamics/CatMapMixing.lean` and is not carried over here.
* **The cat map is a map of the torus, not the flow of an energy on the arena.** It stands for
  any mixing dynamics of the pointer before the run. Whether an energy of the arena mixes the
  pointer is not treated; the corpus's own flows on the fibre do not
  (`LF4/KahlerFlowNoMixing.lean`).
* **"Found in the ready cell" is a record of the pointer made before the run.** It is assumed,
  not built: an apparatus that makes it would need its own ready law. The regress is not closed.
* The volume on the starts in `A` is the Haar volume. That a preparation is a set of positive
  volume weighted by volume is Posit 1's kind of commitment, here made for the pointer. Posit 1
  is not discharged.

## References

`Mathlib/Dynamics/CatMapStrongMixing.lean` (`Mixing`, `cat_mixing`);
`RecordLayer/HamiltonianBinaryMeasurement.lean` (`volume_binaryYes`);
`RecordLayer/BinaryPreparationGap.lean` (`binaryYesSet`, `measurableSet_binaryYesSet`);
`RecordLayer/GainDetector.lean` (`real_detectorYes_gain`, `volume_detectorYes_haar`);
`RecordLayer/PointerCalibration.lean` (`yesWeight_matched`);
`specs/unified-record-spacetime-plan.md` (UA-24); `specs/POSITS.md` (Posit 1);
`specs/BACKLOG.md` #445; `specs/future-work.md`.
-/

@[expose] public section

noncomputable section

open Projectivization MeasureTheory Set Filter CSD.LF4
open scoped Manifold ContDiff LinearAlgebra.Projectivization Matrix.Norms.L2Operator Topology
open scoped Matrix ENNReal

/-- ★★ **Mixing makes the conditional share forget the start.** For a mixing map of a
probability space, a set `A` of starts of positive measure and a cell `R` of positive measure:
among the starts in `A` that `n` steps carry into `R`, the share carried into `Y` tends to
`μ Y / μ R`. -/
theorem Mixing.tendsto_cond_ratio {α : Type*} [MeasurableSpace α] {F : α → α} {μ : Measure α}
    [IsProbabilityMeasure μ] (hF : Mixing F μ) {A R Y : Set α} (hA : MeasurableSet A)
    (hR : MeasurableSet R) (hY : MeasurableSet Y) (hA0 : μ A ≠ 0) (hR0 : μ R ≠ 0) :
    Tendsto (fun n : ℕ => (μ (F^[n] ⁻¹' Y ∩ A)).toReal / (μ (F^[n] ⁻¹' R ∩ A)).toReal) atTop
      (𝓝 ((μ Y).toReal / (μ R).toReal)) := by
  have hnum := (ENNReal.tendsto_toReal
    (ENNReal.mul_ne_top (measure_ne_top μ Y) (measure_ne_top μ A))).comp
    (hF.tendsto_measure_preimage_iterate_inter hY hA)
  have hden := (ENNReal.tendsto_toReal
    (ENNReal.mul_ne_top (measure_ne_top μ R) (measure_ne_top μ A))).comp
    (hF.tendsto_measure_preimage_iterate_inter hR hA)
  have hA' : (μ A).toReal ≠ 0 := (ENNReal.toReal_ne_zero.2 ⟨hA0, measure_ne_top μ A⟩)
  have hR' : (μ R).toReal ≠ 0 := (ENNReal.toReal_ne_zero.2 ⟨hR0, measure_ne_top μ R⟩)
  have hlim := hnum.div hden (by rw [ENNReal.toReal_mul]; exact mul_ne_zero hR' hA')
  rw [ENNReal.toReal_mul, ENNReal.toReal_mul, mul_div_mul_right _ _ hA'] at hlim
  exact hlim

namespace CSD.RecordLayer

section Mixing

variable {N : ℕ} {P : Matrix (Fin (N + 1)) (Fin (N + 1)) ℂ} {L : ℝ}

/-- ★★★ **Mixing and one record give the ready law in the limit.** Let the pointer start in a
set `A` of positive volume, be carried by `n` steps of the cat map, and be found in the ready
cell. Among those starts, the share on which the calibrated detector says `Yes` at the carrier
`x` tends to `⟨P⟩(x)`. -/
theorem tendsto_share_after_cat (hP : P.IsHermitian) (hPP : P * P = P) (hL0 : 0 < L)
    (hL : L < 1 / 4) (x : CPN (N + 1)) {A : Set KTorus} (hA : MeasurableSet A)
    (hA0 : (volume : Measure KTorus) A ≠ 0) :
    Tendsto (fun n : ℕ =>
        ((volume : Measure KTorus) (cat^[n] ⁻¹' binaryYesSet P L x ∩ A)).toReal
          / ((volume : Measure KTorus) (cat^[n] ⁻¹' binaryReady L ∩ A)).toReal) atTop
      (𝓝 (expectation P x)) := by
  have hR0 : (volume : Measure KTorus) (binaryReady L) ≠ 0 := by
    rw [volume_binaryReady hL0.le (by linarith)]
    simpa using hL0
  have hRt : (volume : Measure KTorus) (binaryReady L) ≠ ⊤ := by
    rw [volume_binaryReady hL0.le (by linarith)]
    exact ENNReal.ofReal_ne_top
  have h := cat_mixing.tendsto_cond_ratio hA (measurableSet_binaryReady L)
    (measurableSet_binaryYesSet hP hPP hL0 hL x) hA0 hR0
  have hY : (volume : Measure KTorus) (binaryYesSet P L x)
      = ENNReal.ofReal (expectation P x) * volume (binaryReady L) :=
    volume_binaryYes hP hPP rampF_periodic contDiff_rampF rampF_hramp hL0 hL x
  have hval : ((volume : Measure KTorus) (binaryYesSet P L x)).toReal
      / ((volume : Measure KTorus) (binaryReady L)).toReal = expectation P x := by
    rw [hY, ENNReal.toReal_mul,
      ENNReal.toReal_ofReal (expectation_nonneg_of_idempotent hP hPP x),
      mul_div_cancel_right₀ _ (ENNReal.toReal_ne_zero.2 ⟨hR0, hRt⟩)]
  rw [hval] at h
  exact h

end Mixing

/-! ### The calibrated detector as a member of the family -/

section Matched

variable {N : ℕ} {P : Matrix (Fin (N + 1)) (Fin (N + 1)) ℂ} {L : ℝ}

/-- ★★ **The calibrated member.** First angle uniform on `(0, L]`, second angle on fibres of
slope `1`, time `L`, gain `1`, background `2`, readout `(3L, 4L]`: the share of `Yes` is
`⟨P⟩`. -/
theorem real_detectorYes_matched (hP : P.IsHermitian) (hPP : P * P = P)
    (ν₂ : Measure (AddCircle (1 : ℝ))) [IsProbabilityMeasure ν₂] (hL0 : 0 < L) (hL : L < 1 / 4)
    (hν : ν₂ {φ | rampF_periodic.deriv_periodic.lift φ ≠ 1} = 0) (x : CPN (N + 1)) :
    ((intervalLaw 0 L).prod ν₂).real
        (detectorYes (gainB 1 2 P) rampF_periodic contDiff_rampF L x (3 * L) L)
      = expectation P x := by
  have := isProbabilityMeasure_intervalLaw 0 hL0
  rw [real_detectorYes_gain hP hPP rampF_periodic contDiff_rampF (intervalLaw 0 L) ν₂
    (intervalLaw_compl 0 L) hν (by nlinarith) (by nlinarith) (by nlinarith) (by linarith) x]
  have e1 : 3 * L - 1 * L * 2 = 0 + L := by ring
  have e2 : 1 * L * 1 = L := by ring
  rw [e1, e2]
  exact yesWeight_matched 0 hL0 ⟨expectation_nonneg_of_idempotent hP hPP x,
    expectation_le_one_of_idempotent hP hPP x⟩

end Matched

/-! ### Conservation of the measured weight is not enough -/

/-- ★★★ **A detector that conserves the system's weight and reads another.** For the system
with two registers, the matched detector that couples through "the register `y` holds `1`"
conserves the system's weight `⟨P⟩` along its flow, for every start and time; and at the carrier
`regRay` of weight `p` its share of `Yes` is `1`, for every `p`. -/
theorem conserving_detector_reads_other_weight {L : ℝ} (hL0 : 0 < L) (hL : L < 1 / 4)
    (ν₂ : Measure (AddCircle (1 : ℝ))) [IsProbabilityMeasure ν₂]
    (hν : ν₂ {φ | rampF_periodic.deriv_periodic.lift φ ≠ 1} = 0) :
    (∀ (t : ℝ) (x : CPN (7 + 1)) (θ : KTorus),
        expectation (bitProj sysYes)
          (detectorFlow (gainB 1 2 (bitProj regYYes)) rampF_periodic contDiff_rampF t (x, θ)).1
          = expectation (bitProj sysYes) x)
      ∧ ∀ (p : ℝ) (hp0 : 0 ≤ p) (hp1 : p ≤ 1),
        expectation (bitProj sysYes) (regRay hp0 hp1) = p
          ∧ ((intervalLaw 0 L).prod ν₂).real
              (detectorYes (gainB 1 2 (bitProj regYYes)) rampF_periodic contDiff_rampF L
                (regRay hp0 hp1) (3 * L) L) = 1 := by
  refine ⟨fun t x θ => ?_, fun p hp0 hp1 => ⟨expectation_sysYes_regRay hp0 hp1, ?_⟩⟩
  · rw [detectorFlow_apply (gainB_isHermitian 1 2 (bitProj_isHermitian regYYes))]
    refine (expectation_conserved_iff_commute (bitProj_isHermitian sysYes) _).2 ?_ x t
    simp only [coupledMatrix, gainB, zero_add, mul_smul_comm, smul_mul_assoc, mul_add, add_mul,
      mul_one, one_mul]
    rw [bitProj_mul_comm sysYes regYYes]
  · rw [real_detectorYes_matched (bitProj_isHermitian regYYes) (bitProj_mul_self regYYes) ν₂
      hL0 hL hν]
    exact expectation_regYYes_regRay hp0 hp1

end CSD.RecordLayer

end
