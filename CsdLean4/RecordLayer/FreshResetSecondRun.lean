/-
Copyright (c) 2026 Zayn Blore. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zayn Blore
-/
module

public import CsdLean4.RecordLayer.FreshReset

/-!
# RecordLayer/FreshResetSecondRun: what a second run reads after a fresh reset

**TERM-SCOPE(Hamiltonian)** — this module uses the *restricted* sense of "Hamiltonian";
`specs/TERMS.md` records what is backed and what is not.

**Category:** 7-SigmaLayer (dynamical measurement). The author's programme of 2026-12-13
("Physical origin of quantum measurement"), Task 5, the fresh pointer. BACKLOG #445.

A reset `Φ` has given a pointer as good as new on a branch `Y` of the first run: the volume on
`Y` is carried to `μ_FS` on a set `A` of carriers times the volume on the ready pairs
(`FreshPointerPrice.lean` shows every such reset has this form). The detector runs again on the
reset pointer.

**The second run reads the weight of the carrier it finds, and the carriers it finds are those
of `A`.** The starts of the branch whose second run says `Yes`, with the carrier after the
reset in a set `K₂`, have volume `(∫_{A ∩ K₂} ⟨P⟩ dμ_FS) · vol(ready)`; with `No`,
`(∫_{A ∩ K₂} (1 − ⟨P⟩) dμ_FS) · vol(ready)`. At each carrier the pointer divides in the
proportion `⟨P⟩ : 1 − ⟨P⟩`, as a new pointer does. The first outcome enters only through the
set `A`.

For the reset built in `FreshReset.lean`, `A` is the carriers with `⟨P⟩ > 1/2` after `Yes` and
those with `⟨P⟩ < 1/2` after `No`. So after `Yes` the second run says `Yes` on at least as
much volume as `No`, and after `No` it says `No` on at least as much volume as `Yes`. It is not
a repeat: the volume on which the two runs differ is
`(∫_{⟨P⟩ > 1/2} (1 − ⟨P⟩) + ∫_{⟨P⟩ < 1/2} ⟨P⟩) · vol(ready)`.

## Main results

* ★★★ `kMuL_branch_then_yes`, `kMuL_branch_then_no` — the second run after any reset that
  gives a pointer as good as new on a branch.
* ★★ `setLIntegral_one_sub_le_of_half_le`, `setLIntegral_le_one_sub_of_le_half` — where the
  weight is at least a half, `Yes` has at least the volume of `No`, and conversely.
* ★★★ `exists_fresh_reset_second_run` — the four joint volumes for the reset of
  `FreshReset.lean`, and the two inequalities.
* ★★★ `exists_fresh_reset_second_run_threeQubit` — the same for the system with two registers
  on `ℂ⁸`, with no hypothesis.

## Exact scope

* The second run uses the same detector and the reset pointer. `Φ` need only be measurable in
  the two general theorems.
* The inequalities are not strict. It is not proved here that the second outcome depends on the
  first: that needs `∫_{⟨P⟩ > 1/2} ⟨P⟩ > μ_FS{⟨P⟩ > 1/2} / 2`, which is not computed.
* The volumes are for the first run with the carrier anywhere and the pointer ready. Nothing is
  said about a third run, nor about a reset after the second run.
* The reset of `FreshReset.lean` is not a flow.
* The detector's calibration (UA-24) is assumed. The weight is not derived.

## References

`RecordLayer/FreshReset.lean` (`exists_fresh_reset`, `exists_fresh_reset_threeQubit`);
`RecordLayer/FreshPointerPrice.lean` (`fresh_reset_carrier_set`, `kMuL_binaryYesStarts`,
`kMuL_binaryNoStarts`); `RecordLayer/OutcomeJointLaw.lean` (the two-run law at a fixed carrier);
`specs/unified-record-spacetime-plan.md` (UA-24); `specs/BACKLOG.md` #445; `specs/future-work.md`.
-/

@[expose] public section

noncomputable section

open Projectivization MeasureTheory Set Filter CSD.LF4 Matrix.UnitaryGroup
open scoped Manifold ContDiff LinearAlgebra.Projectivization Matrix.Norms.L2Operator Topology
open scoped Matrix ENNReal

namespace CSD.RecordLayer

section General

variable {N : ℕ} {P : Matrix (Fin (N + 1)) (Fin (N + 1)) ℂ} {L : ℝ}

theorem binaryYesStarts_inter_prod (A K₂ : Set (CPN (N + 1))) :
    binaryYesStarts P L K₂ ∩ A ×ˢ binaryReady L = binaryYesStarts P L (A ∩ K₂) := by
  ext z
  constructor
  · rintro ⟨⟨hk, hy⟩, ha, -⟩
    exact ⟨⟨ha, hk⟩, hy⟩
  · rintro ⟨⟨ha, hk⟩, hy⟩
    exact ⟨⟨hk, hy⟩, ha, hy.1⟩

theorem binaryNoStarts_inter_prod (A K₂ : Set (CPN (N + 1))) :
    binaryNoStarts P L K₂ ∩ A ×ˢ binaryReady L = binaryNoStarts P L (A ∩ K₂) := by
  ext z
  constructor
  · rintro ⟨⟨hk, hy⟩, ha, -⟩
    exact ⟨⟨ha, hk⟩, hy⟩
  · rintro ⟨⟨ha, hk⟩, hy⟩
    exact ⟨⟨hk, hy⟩, ha, hy.1⟩

/-- ★★★ **After a fresh reset the second run says `Yes` on the weight of the carriers of `A`.**
If `Φ` carries the volume on a branch `Y` to `μ_FS|A ⊗ vol|ready`, the starts of `Y` whose
second run says `Yes`, with the carrier after the reset in `K₂`, have volume
`(∫_{A ∩ K₂} ⟨P⟩) · vol(ready)`. -/
theorem kMuL_branch_then_yes (hP : P.IsHermitian) (hPP : P * P = P) (hL0 : 0 < L)
    (hL : L < 1 / 4) (p₀ : CPN (N + 1)) {Y : Set (KSigma (N + 1))}
    {Φ : KSigma (N + 1) → KSigma (N + 1)} (hΦ : Measurable Φ) {A K₂ : Set (CPN (N + 1))}
    (hA : MeasurableSet A) (hK₂ : MeasurableSet K₂)
    (h : Measure.map Φ ((kMuL p₀).restrict Y)
      = ((fsMeasure p₀).restrict A).prod ((volume : Measure KTorus).restrict (binaryReady L))) :
    kMuL p₀ (Y ∩ Φ ⁻¹' binaryYesStarts P L K₂)
      = (∫⁻ x in A ∩ K₂, ENNReal.ofReal (expectation P x) ∂(fsMeasure p₀))
        * volume (binaryReady L) := by
  have hm := measurableSet_binaryYesStarts hP hPP hL0 hL hK₂
  have hr : ((fsMeasure p₀).restrict A).prod ((volume : Measure KTorus).restrict (binaryReady L))
      = (kMuL p₀).restrict (A ×ˢ binaryReady L) := Measure.prod_restrict A (binaryReady L)
  have h1 := congrArg (fun k : Measure (KSigma (N + 1)) => k (binaryYesStarts P L K₂)) h
  simp only [Measure.map_apply hΦ hm, Measure.restrict_apply (hΦ hm), hr,
    Measure.restrict_apply hm] at h1
  rw [inter_comm, h1, binaryYesStarts_inter_prod,
    kMuL_binaryYesStarts hP hPP hL0 hL p₀ (hA.inter hK₂)]

/-- ★★★ **After a fresh reset the second run says `No` on the complementary weight.** -/
theorem kMuL_branch_then_no (hP : P.IsHermitian) (hPP : P * P = P) (hL0 : 0 < L)
    (hL : L < 1 / 4) (p₀ : CPN (N + 1)) {Y : Set (KSigma (N + 1))}
    {Φ : KSigma (N + 1) → KSigma (N + 1)} (hΦ : Measurable Φ) {A K₂ : Set (CPN (N + 1))}
    (hA : MeasurableSet A) (hK₂ : MeasurableSet K₂)
    (h : Measure.map Φ ((kMuL p₀).restrict Y)
      = ((fsMeasure p₀).restrict A).prod ((volume : Measure KTorus).restrict (binaryReady L))) :
    kMuL p₀ (Y ∩ Φ ⁻¹' binaryNoStarts P L K₂)
      = (∫⁻ x in A ∩ K₂, ENNReal.ofReal (1 - expectation P x) ∂(fsMeasure p₀))
        * volume (binaryReady L) := by
  have hm := measurableSet_binaryNoStarts hP hPP hL0 hL hK₂
  have hr : ((fsMeasure p₀).restrict A).prod ((volume : Measure KTorus).restrict (binaryReady L))
      = (kMuL p₀).restrict (A ×ˢ binaryReady L) := Measure.prod_restrict A (binaryReady L)
  have h1 := congrArg (fun k : Measure (KSigma (N + 1)) => k (binaryNoStarts P L K₂)) h
  simp only [Measure.map_apply hΦ hm, Measure.restrict_apply (hΦ hm), hr,
    Measure.restrict_apply hm] at h1
  rw [inter_comm, h1, binaryNoStarts_inter_prod,
    kMuL_binaryNoStarts hP hPP hL0 hL p₀ (hA.inter hK₂)]

/-- ★★ Where the weight is at least a half, `No` has at most the volume of `Yes`. -/
theorem setLIntegral_one_sub_le_of_half_le (p₀ : CPN (N + 1)) {A : Set (CPN (N + 1))}
    (hA : ∀ x ∈ A, 1 / 2 ≤ expectation P x) :
    ∫⁻ x in A, ENNReal.ofReal (1 - expectation P x) ∂(fsMeasure p₀)
      ≤ ∫⁻ x in A, ENNReal.ofReal (expectation P x) ∂(fsMeasure p₀) :=
  setLIntegral_mono (ENNReal.measurable_ofReal.comp (continuous_expectation P).measurable)
    fun x hx => ENNReal.ofReal_le_ofReal (by linarith [hA x hx])

/-- ★★ Where the weight is at most a half, `Yes` has at most the volume of `No`. -/
theorem setLIntegral_le_one_sub_of_le_half (p₀ : CPN (N + 1)) {A : Set (CPN (N + 1))}
    (hA : ∀ x ∈ A, expectation P x ≤ 1 / 2) :
    ∫⁻ x in A, ENNReal.ofReal (expectation P x) ∂(fsMeasure p₀)
      ≤ ∫⁻ x in A, ENNReal.ofReal (1 - expectation P x) ∂(fsMeasure p₀) :=
  setLIntegral_mono (ENNReal.measurable_ofReal.comp
      (measurable_const.sub (continuous_expectation P).measurable))
    fun x hx => ENNReal.ofReal_le_ofReal (by linarith [hA x hx])

/-- ★★★ **The second run after the reset of `FreshReset.lean`.** With a flip `c` of the
carriers, there is a volume-preserving equivalence `Φ` of the arena, its own inverse, after
which the second run has these joint volumes with the first (in units of the volume of the
ready pairs): `Yes, Yes`: `∫_{⟨P⟩ > 1/2} ⟨P⟩`; `Yes, No`: `∫_{⟨P⟩ > 1/2} (1 − ⟨P⟩)`;
`No, Yes`: `∫_{⟨P⟩ < 1/2} ⟨P⟩`; `No, No`: `∫_{⟨P⟩ < 1/2} (1 − ⟨P⟩)`. The second run differs
from the first on at most as much volume as it agrees, in each branch. -/
theorem exists_fresh_reset_second_run {c : CPN (N + 1) → CPN (N + 1)} (hP : P.IsHermitian)
    (hPP : P * P = P) (hL0 : 0 < L) (hL : L < 1 / 4) (p₀ : CPN (N + 1))
    (hc : ∀ x, c (c x) = x) (hcp : MeasurePreserving c (fsMeasure p₀) (fsMeasure p₀))
    (hce : ∀ x, expectation P (c x) = 1 - expectation P x)
    (hhalf : fsMeasure p₀ {x | expectation P x = 1 / 2} = 0) :
    ∃ Φ : KSigma (N + 1) ≃ᵐ KSigma (N + 1), MeasurePreserving Φ (kMuL p₀) (kMuL p₀)
      ∧ (∀ z, Φ (Φ z) = z)
      ∧ kMuL p₀ (binaryYesStarts P L univ ∩ Φ ⁻¹' binaryYesStarts P L univ)
        = (∫⁻ x in {x | 1 / 2 < expectation P x}, ENNReal.ofReal (expectation P x)
            ∂(fsMeasure p₀)) * volume (binaryReady L)
      ∧ kMuL p₀ (binaryYesStarts P L univ ∩ Φ ⁻¹' binaryNoStarts P L univ)
        = (∫⁻ x in {x | 1 / 2 < expectation P x}, ENNReal.ofReal (1 - expectation P x)
            ∂(fsMeasure p₀)) * volume (binaryReady L)
      ∧ kMuL p₀ (binaryNoStarts P L univ ∩ Φ ⁻¹' binaryYesStarts P L univ)
        = (∫⁻ x in {x | expectation P x < 1 / 2}, ENNReal.ofReal (expectation P x)
            ∂(fsMeasure p₀)) * volume (binaryReady L)
      ∧ kMuL p₀ (binaryNoStarts P L univ ∩ Φ ⁻¹' binaryNoStarts P L univ)
        = (∫⁻ x in {x | expectation P x < 1 / 2}, ENNReal.ofReal (1 - expectation P x)
            ∂(fsMeasure p₀)) * volume (binaryReady L)
      ∧ kMuL p₀ (binaryYesStarts P L univ ∩ Φ ⁻¹' binaryNoStarts P L univ)
        ≤ kMuL p₀ (binaryYesStarts P L univ ∩ Φ ⁻¹' binaryYesStarts P L univ)
      ∧ kMuL p₀ (binaryNoStarts P L univ ∩ Φ ⁻¹' binaryYesStarts P L univ)
        ≤ kMuL p₀ (binaryNoStarts P L univ ∩ Φ ⁻¹' binaryNoStarts P L univ) := by
  obtain ⟨Φ, hΦ, hinv, hy, hn⟩ := exists_fresh_reset (K := univ) hP hPP hL0 hL p₀
    MeasurableSet.univ hc hcp hce (fun _ _ => mem_univ _) hhalf
  rw [univ_inter] at hy hn
  have hpm : Measurable fun x : CPN (N + 1) => expectation P x :=
    (continuous_expectation P).measurable
  have hA : MeasurableSet {x : CPN (N + 1) | 1 / 2 < expectation P x} :=
    measurableSet_lt measurable_const hpm
  have hB : MeasurableSet {x : CPN (N + 1) | expectation P x < 1 / 2} :=
    measurableSet_lt hpm measurable_const
  have hyy := kMuL_branch_then_yes hP hPP hL0 hL p₀ Φ.measurable hA MeasurableSet.univ hy
  have hyn := kMuL_branch_then_no hP hPP hL0 hL p₀ Φ.measurable hA MeasurableSet.univ hy
  have hny := kMuL_branch_then_yes hP hPP hL0 hL p₀ Φ.measurable hB MeasurableSet.univ hn
  have hnn := kMuL_branch_then_no hP hPP hL0 hL p₀ Φ.measurable hB MeasurableSet.univ hn
  rw [inter_univ] at hyy hyn hny hnn
  refine ⟨Φ, hΦ, hinv, hyy, hyn, hny, hnn, ?_, ?_⟩
  · rw [hyy, hyn]
    gcongr ?_ * _
    exact setLIntegral_one_sub_le_of_half_le (P := P)
      (A := {x | 1 / 2 < expectation P x}) p₀ fun x hx => le_of_lt hx
  · rw [hny, hnn]
    gcongr ?_ * _
    exact setLIntegral_le_one_sub_of_le_half (P := P)
      (A := {x | expectation P x < 1 / 2}) p₀ fun x hx => le_of_lt hx

end General

/-- ★★★ **The second run after a fresh reset, for the system with two registers.** The
statement of `exists_fresh_reset_second_run` holds on `ℂ⁸` with `P` = "the system is `1`", with
no hypothesis. -/
theorem exists_fresh_reset_second_run_threeQubit {L : ℝ} (hL0 : 0 < L) (hL : L < 1 / 4)
    (p₀ : CPN (7 + 1)) :
    ∃ Φ : KSigma (7 + 1) ≃ᵐ KSigma (7 + 1), MeasurePreserving Φ (kMuL p₀) (kMuL p₀)
      ∧ (∀ z, Φ (Φ z) = z)
      ∧ kMuL p₀ (binaryYesStarts (bitProj sysYes) L univ
          ∩ Φ ⁻¹' binaryYesStarts (bitProj sysYes) L univ)
        = (∫⁻ x in {x | 1 / 2 < expectation (bitProj sysYes) x},
            ENNReal.ofReal (expectation (bitProj sysYes) x) ∂(fsMeasure p₀))
          * volume (binaryReady L)
      ∧ kMuL p₀ (binaryYesStarts (bitProj sysYes) L univ
          ∩ Φ ⁻¹' binaryNoStarts (bitProj sysYes) L univ)
        = (∫⁻ x in {x | 1 / 2 < expectation (bitProj sysYes) x},
            ENNReal.ofReal (1 - expectation (bitProj sysYes) x) ∂(fsMeasure p₀))
          * volume (binaryReady L)
      ∧ kMuL p₀ (binaryNoStarts (bitProj sysYes) L univ
          ∩ Φ ⁻¹' binaryYesStarts (bitProj sysYes) L univ)
        = (∫⁻ x in {x | expectation (bitProj sysYes) x < 1 / 2},
            ENNReal.ofReal (expectation (bitProj sysYes) x) ∂(fsMeasure p₀))
          * volume (binaryReady L)
      ∧ kMuL p₀ (binaryNoStarts (bitProj sysYes) L univ
          ∩ Φ ⁻¹' binaryNoStarts (bitProj sysYes) L univ)
        = (∫⁻ x in {x | expectation (bitProj sysYes) x < 1 / 2},
            ENNReal.ofReal (1 - expectation (bitProj sysYes) x) ∂(fsMeasure p₀))
          * volume (binaryReady L)
      ∧ kMuL p₀ (binaryYesStarts (bitProj sysYes) L univ
          ∩ Φ ⁻¹' binaryNoStarts (bitProj sysYes) L univ)
        ≤ kMuL p₀ (binaryYesStarts (bitProj sysYes) L univ
          ∩ Φ ⁻¹' binaryYesStarts (bitProj sysYes) L univ)
      ∧ kMuL p₀ (binaryNoStarts (bitProj sysYes) L univ
          ∩ Φ ⁻¹' binaryYesStarts (bitProj sysYes) L univ)
        ≤ kMuL p₀ (binaryNoStarts (bitProj sysYes) L univ
          ∩ Φ ⁻¹' binaryNoStarts (bitProj sysYes) L univ) :=
  exists_fresh_reset_second_run (c := fun x => permUnitary sysFlip • x)
    (bitProj_isHermitian sysYes) (bitProj_mul_self sysYes) hL0 hL p₀
    permUnitary_sysFlip_smul_smul
    ⟨(continuous_const_smul _).measurable, fsMeasure_smul_invariant _ p₀⟩
    expectation_sysYes_sysFlip (fsMeasure_sysYes_eq_half p₀)

end CSD.RecordLayer

end
