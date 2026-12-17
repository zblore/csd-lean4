/-
Copyright (c) 2026 Zayn Blore. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zayn Blore
-/
module

public import CsdLean4.RecordLayer.FreshReset
public import CsdLean4.RecordLayer.RecordSelectedRegister

/-!
# RecordLayer/RecordSelectedFactor: what the selection does to the measured factor

**Category:** 7-SigmaLayer (dynamical measurement). The author's programme of 2026-12-13
("Physical origin of quantum measurement"), Task 5, the first link. BACKLOG #445.

`RecordSelectedRegister.lean` selects the carriers whose registers were read `Yes` by `n` new
pointers. This module asks what that selection does to the factor that the chain measures next.

The answer is a symmetry. The selection weighs a carrier by a power of its weight `⟨Q⟩`. A map
of the carriers that preserves `μ_FS` and keeps `⟨Q⟩` therefore preserves the volume of the
selected starts. For the system with two registers, exchanging the system's two values is such
a map: it keeps "the register `y` holds `1` and the register `n` holds `0`", and it turns the
weight `⟨P⟩` on "the system is `1`" into `1 − ⟨P⟩`. So the selection does not favour either
value of the measured factor.

## Main results

* ★★ `volume_allYesStarts_preimage` — a map of the carriers that preserves `μ_FS` and keeps
  `⟨Q⟩` preserves the volume of the selected starts over any measurable set of carriers.
* `setLIntegral_allYesStarts` — an integral over the selected starts of a function of the
  carrier is `∫ g · (⟨Q⟩ · vol(ready))ⁿ dμ_FS`.
* `selectedThen`, ★★ `volume_selectedThen` — the selected starts with one more pointer in a
  given set, and their volume.
* `expectation_regSel_sysFlip` — the exchange of the system's values keeps the selecting weight.
* ★★★ `volume_allYes_sysYes_gt_eq_lt` — among the selected starts, the carriers with
  `⟨P⟩ > 1/2` and those with `⟨P⟩ < 1/2` have the same volume; `volume_allYes_sysYes_eq_half`:
  those with `⟨P⟩ = 1/2` have volume `0`.
* ★★★ `volume_selectedThen_yes_eq_no` — the selected starts on which one more pointer through
  the detector of `P` says `Yes` have the same volume as those on which it says `No`.

## Exact scope

* The next measurement's outcome volumes use the detector's calibration (UA-24), which is
  assumed. The weight is not derived.
* The result is a symmetry of the selection, for the system with two registers on `ℂ⁸` and the
  selecting projector "`y` holds `1` and `n` holds `0`". It gives equal volumes for the two
  outcomes of the next measurement. It does not give the law of `⟨P⟩` among the selected starts;
  `RecordLayer/RecordSelectedLaw.lean` shows that law tends to the uniform law.
* The selecting runs and the extra pointer are independent ready pointers against one carrier.
  They are not composed as one flow on one arena.
* The equality is of volumes of starts. On one carrier the next measurement still has `Yes`
  fraction `⟨P⟩`, which is not `1/2` in general.

## References

`RecordLayer/RecordSelectedRegister.lean` (`allYesStarts`, `volume_allYesStarts`);
`RecordLayer/FreshReset.lean` (`sysFlip`, `expectation_sysYes_sysFlip`,
`fsMeasure_sysYes_eq_half`); `RecordLayer/FreshPointerPrice.lean` (`binaryYesStarts`,
`binaryNoStarts`); `RecordLayer/NearCalibratedRate.lean` (`permUnitary`,
`momentMap_permUnitary_smul`); `specs/unified-record-spacetime-plan.md` (UA-24);
`specs/BACKLOG.md` #445; `specs/future-work.md`.
-/

@[expose] public section

noncomputable section

open Projectivization MeasureTheory Set Filter CSD.LF4 Matrix.UnitaryGroup
open scoped Manifold ContDiff LinearAlgebra.Projectivization Matrix.Norms.L2Operator Topology
open scoped Matrix ENNReal

namespace CSD.RecordLayer

section General

variable {N : ℕ} {Q : Matrix (Fin (N + 1)) (Fin (N + 1)) ℂ} {L : ℝ}

/-- ★★ **A symmetry of the selecting weight is a symmetry of the selection.** A map of the
carriers that preserves `μ_FS` and keeps `⟨Q⟩` preserves the volume of the starts with `n`
records of `Yes` over any measurable set of carriers. -/
theorem volume_allYesStarts_preimage (hQ : Q.IsHermitian) (hQQ : Q * Q = Q) (hL0 : 0 < L)
    (hL : L < 1 / 4) (p₀ : CPN (N + 1)) (n : ℕ) {c : CPN (N + 1) → CPN (N + 1)}
    (hc : MeasurePreserving c (fsMeasure p₀) (fsMeasure p₀))
    (hQc : ∀ x, expectation Q (c x) = expectation Q x) {D : Set (CPN (N + 1))}
    (hD : MeasurableSet D) :
    ((fsMeasure p₀).prod (volume : Measure (Fin n → KTorus))) (allYesStarts Q L n (c ⁻¹' D))
      = ((fsMeasure p₀).prod (volume : Measure (Fin n → KTorus))) (allYesStarts Q L n D) := by
  rw [volume_allYesStarts hQ hQQ hL0 hL p₀ n (hc.measurable hD),
    volume_allYesStarts hQ hQQ hL0 hL p₀ n hD,
    ← hc.setLIntegral_comp_preimage hD (measurable_yesWeight_pow Q L n)]
  simp only [hQc]

/-- An integral over the starts with `n` records of `Yes` of a function of the carrier. -/
theorem setLIntegral_allYesStarts (hQ : Q.IsHermitian) (hQQ : Q * Q = Q) (hL0 : 0 < L)
    (hL : L < 1 / 4) (p₀ : CPN (N + 1)) (n : ℕ) {g : CPN (N + 1) → ℝ≥0∞} (hg : Measurable g) :
    ∫⁻ s in allYesStarts Q L n univ, g s.1
        ∂((fsMeasure p₀).prod (volume : Measure (Fin n → KTorus)))
      = ∫⁻ x, g x * (ENNReal.ofReal (expectation Q x)
          * (volume : Measure KTorus) (binaryReady L)) ^ n ∂(fsMeasure p₀) := by
  have hA := measurableSet_allYesStarts (Q := Q) hQ hQQ hL0 hL n MeasurableSet.univ
  rw [← lintegral_indicator hA]
  refine (lintegral_prod _ ((hg.comp measurable_fst).indicator hA).aemeasurable).trans
    (lintegral_congr fun x => ?_)
  have hs : Prod.mk x ⁻¹' allYesStarts Q L n univ
      = Set.pi univ fun _ : Fin n => binaryYesSet Q L x := by
    ext f
    simp [allYesStarts]
  have hv : (volume : Measure KTorus) (binaryYesSet Q L x)
      = ENNReal.ofReal (expectation Q x) * volume (binaryReady L) :=
    volume_binaryYes hQ hQQ rampF_periodic contDiff_rampF rampF_hramp hL0 hL x
  have hi : (fun f : Fin n → KTorus =>
      (allYesStarts Q L n univ).indicator (fun s => g s.1) (x, f))
      = (Prod.mk x ⁻¹' allYesStarts Q L n univ).indicator fun _ => g x := by
    ext f
    by_cases hf : (x, f) ∈ allYesStarts Q L n univ
    · have hf' : f ∈ Prod.mk x ⁻¹' allYesStarts Q L n univ := mem_preimage.2 hf
      rw [indicator_of_mem hf, indicator_of_mem hf']
    · have hf' : f ∉ Prod.mk x ⁻¹' allYesStarts Q L n univ := fun h => hf (mem_preimage.1 h)
      rw [indicator_of_notMem hf, indicator_of_notMem hf']
  refine (lintegral_congr fun f => congrFun hi f).trans ?_
  rw [lintegral_indicator (measurable_prodMk_left hA), setLIntegral_const, hs, volume_pi_pi]
  simp [hv]

/-- The starts with `n` records of `Yes` and one more pointer, with the carrier and that
pointer in the set `S` of the arena. -/
def selectedThen (Q : Matrix (Fin (N + 1)) (Fin (N + 1)) ℂ) (L : ℝ) (n : ℕ)
    (S : Set (KSigma (N + 1))) : Set ((CPN (N + 1) × (Fin n → KTorus)) × KTorus) :=
  {s | s.1 ∈ allYesStarts Q L n univ ∧ (s.1.1, s.2) ∈ S}

/-- ★★ **The volume of the selected starts with one more pointer in `S`**, when the pointers of
`S` over the carrier `x` have volume `g x`. -/
theorem volume_selectedThen (hQ : Q.IsHermitian) (hQQ : Q * Q = Q) (hL0 : 0 < L)
    (hL : L < 1 / 4) (p₀ : CPN (N + 1)) (n : ℕ) {S : Set (KSigma (N + 1))}
    (hS : MeasurableSet S) {g : CPN (N + 1) → ℝ≥0∞} (hg : Measurable g)
    (hSg : ∀ x, (volume : Measure KTorus) (Prod.mk x ⁻¹' S) = g x) :
    (((fsMeasure p₀).prod (volume : Measure (Fin n → KTorus))).prod
        (volume : Measure KTorus)) (selectedThen Q L n S)
      = ∫⁻ x, g x * (ENNReal.ofReal (expectation Q x)
          * (volume : Measure KTorus) (binaryReady L)) ^ n ∂(fsMeasure p₀) := by
  have hA := measurableSet_allYesStarts (Q := Q) hQ hQQ hL0 hL n MeasurableSet.univ
  have hm : Measurable fun s : (CPN (N + 1) × (Fin n → KTorus)) × KTorus => (s.1.1, s.2) :=
    (measurable_fst.comp measurable_fst).prodMk measurable_snd
  have hT : MeasurableSet (selectedThen Q L n S) := (measurable_fst hA).inter (hm hS)
  rw [Measure.prod_apply hT, ← setLIntegral_allYesStarts hQ hQQ hL0 hL p₀ n hg,
    ← lintegral_indicator hA]
  refine lintegral_congr fun s => ?_
  by_cases hs : s ∈ allYesStarts Q L n univ
  · have he : Prod.mk s ⁻¹' selectedThen Q L n S = Prod.mk s.1 ⁻¹' S := by
      ext q
      simp [selectedThen, hs]
    rw [indicator_of_mem hs, he, hSg]
  · have he : Prod.mk s ⁻¹' selectedThen Q L n S = ∅ := by
      ext q
      simp [selectedThen, hs]
    rw [indicator_of_notMem hs, he, measure_empty]

end General

section ThreeQubit

/-- The exchange of the system's two values keeps the weight on "the register `y` holds `1`
and the register `n` holds `0`". -/
theorem expectation_regSel_sysFlip (x : CPN (7 + 1)) :
    expectation (bitProj (regYYes \ regNYes)) (permUnitary sysFlip • x)
      = expectation (bitProj (regYYes \ regNYes)) x := by
  have h2 : sysFlip 2 = 6 := by decide
  have h6 : sysFlip 6 = 2 := by decide
  have hm : ∀ i : Fin (7 + 1), i ∈ regYYes \ regNYes ↔ i = 2 ∨ i = 6 := by decide
  rw [expectation_bitProj_eq_sum, expectation_bitProj_eq_sum]
  simp only [momentMap_permUnitary_smul]
  rw [Fin.sum_univ_eight, Fin.sum_univ_eight]
  simp [hm, h2, h6]
  ring

variable {L : ℝ}

/-- The exchange of the system's two values preserves `μ_FS`. -/
theorem measurePreserving_sysFlip (p₀ : CPN (7 + 1)) :
    MeasurePreserving (fun x : CPN (7 + 1) => permUnitary sysFlip • x) (fsMeasure p₀)
      (fsMeasure p₀) :=
  ⟨(continuous_const_smul _).measurable, fsMeasure_smul_invariant _ p₀⟩

/-- ★★★ **The selection does not favour either value of the measured factor.** Among the
starts with `n` records of `Yes` for "`y` holds `1` and `n` holds `0`", the carriers with
`⟨P⟩ > 1/2` and those with `⟨P⟩ < 1/2` have the same volume, `P` = "the system is `1`". -/
theorem volume_allYes_sysYes_gt_eq_lt (hL0 : 0 < L) (hL : L < 1 / 4) (p₀ : CPN (7 + 1))
    (n : ℕ) :
    ((fsMeasure p₀).prod (volume : Measure (Fin n → KTorus)))
        (allYesStarts (bitProj (regYYes \ regNYes)) L n
          {x | 1 / 2 < expectation (bitProj sysYes) x})
      = ((fsMeasure p₀).prod (volume : Measure (Fin n → KTorus)))
        (allYesStarts (bitProj (regYYes \ regNYes)) L n
          {x | expectation (bitProj sysYes) x < 1 / 2}) := by
  have hD : MeasurableSet {x : CPN (7 + 1) | expectation (bitProj sysYes) x < 1 / 2} :=
    measurableSet_lt (continuous_expectation _).measurable measurable_const
  have h := volume_allYesStarts_preimage (bitProj_isHermitian (regYYes \ regNYes))
    (bitProj_mul_self _) hL0 hL p₀ n (measurePreserving_sysFlip p₀)
    expectation_regSel_sysFlip hD
  have he : (fun x : CPN (7 + 1) => permUnitary sysFlip • x) ⁻¹'
      {x | expectation (bitProj sysYes) x < 1 / 2}
      = {x | 1 / 2 < expectation (bitProj sysYes) x} := by
    ext x
    show expectation (bitProj sysYes) (permUnitary sysFlip • x) < 1 / 2
      ↔ 1 / 2 < expectation (bitProj sysYes) x
    rw [expectation_sysYes_sysFlip]
    constructor <;> intro h <;> linarith
  rw [he] at h
  exact h

/-- Among the selected starts, the carriers with `⟨P⟩ = 1/2` have volume `0`. -/
theorem volume_allYes_sysYes_eq_half (hL0 : 0 < L) (hL : L < 1 / 4) (p₀ : CPN (7 + 1))
    (n : ℕ) :
    ((fsMeasure p₀).prod (volume : Measure (Fin n → KTorus)))
        (allYesStarts (bitProj (regYYes \ regNYes)) L n
          {x | expectation (bitProj sysYes) x = 1 / 2}) = 0 := by
  have hD : MeasurableSet {x : CPN (7 + 1) | expectation (bitProj sysYes) x = 1 / 2} :=
    (isClosed_eq (continuous_expectation _) continuous_const).measurableSet
  rw [volume_allYesStarts (bitProj_isHermitian (regYYes \ regNYes)) (bitProj_mul_self _) hL0 hL
    p₀ n hD]
  exact setLIntegral_measure_zero _ _ (fsMeasure_sysYes_eq_half p₀)

/-- ★★★ **The next measurement says `Yes` and `No` on equal volumes of the selected starts.**
Take the starts with `n` records of `Yes` for "`y` holds `1` and `n` holds `0`", and one more
ready pointer through the detector of `P` = "the system is `1`". The starts on which it says
`Yes` have the same volume as those on which it says `No`. -/
theorem volume_selectedThen_yes_eq_no (hL0 : 0 < L) (hL : L < 1 / 4) (p₀ : CPN (7 + 1))
    (n : ℕ) :
    (((fsMeasure p₀).prod (volume : Measure (Fin n → KTorus))).prod (volume : Measure KTorus))
        (selectedThen (bitProj (regYYes \ regNYes)) L n
          (binaryYesStarts (bitProj sysYes) L univ))
      = (((fsMeasure p₀).prod (volume : Measure (Fin n → KTorus))).prod
          (volume : Measure KTorus))
        (selectedThen (bitProj (regYYes \ regNYes)) L n
          (binaryNoStarts (bitProj sysYes) L univ)) := by
  have hQ := bitProj_isHermitian (regYYes \ regNYes)
  have hQQ := bitProj_mul_self (regYYes \ regNYes)
  have hP := bitProj_isHermitian sysYes
  have hPP := bitProj_mul_self sysYes
  have hpm : Measurable fun x : CPN (7 + 1) => expectation (bitProj sysYes) x :=
    (continuous_expectation _).measurable
  have hgy : Measurable fun x : CPN (7 + 1) =>
      ENNReal.ofReal (expectation (bitProj sysYes) x)
        * (volume : Measure KTorus) (binaryReady L) :=
    (ENNReal.measurable_ofReal.comp hpm).mul_const _
  have hgn : Measurable fun x : CPN (7 + 1) =>
      ENNReal.ofReal (1 - expectation (bitProj sysYes) x)
        * (volume : Measure KTorus) (binaryReady L) :=
    (ENNReal.measurable_ofReal.comp (measurable_const.sub hpm)).mul_const _
  have hy : ∀ x : CPN (7 + 1), (volume : Measure KTorus)
      (Prod.mk x ⁻¹' binaryYesStarts (bitProj sysYes) L univ)
      = ENNReal.ofReal (expectation (bitProj sysYes) x) * volume (binaryReady L) := fun x => by
    have he : Prod.mk x ⁻¹' binaryYesStarts (bitProj sysYes) L univ
        = binaryYesSet (bitProj sysYes) L x := by
      ext q
      simp [binaryYesStarts]
    rw [he]
    exact volume_binaryYes hP hPP rampF_periodic contDiff_rampF rampF_hramp hL0 hL x
  have hn : ∀ x : CPN (7 + 1), (volume : Measure KTorus)
      (Prod.mk x ⁻¹' binaryNoStarts (bitProj sysYes) L univ)
      = ENNReal.ofReal (1 - expectation (bitProj sysYes) x) * volume (binaryReady L) :=
    fun x => by
      have he : Prod.mk x ⁻¹' binaryNoStarts (bitProj sysYes) L univ
          = binaryNoSet (bitProj sysYes) L x := by
        ext q
        simp [binaryNoStarts]
      rw [he]
      exact volume_binaryNo hP hPP rampF_periodic contDiff_rampF rampF_hramp hL0 hL x
  rw [volume_selectedThen hQ hQQ hL0 hL p₀ n
      (measurableSet_binaryYesStarts hP hPP hL0 hL MeasurableSet.univ) hgy hy,
    volume_selectedThen hQ hQQ hL0 hL p₀ n
      (measurableSet_binaryNoStarts hP hPP hL0 hL MeasurableSet.univ) hgn hn]
  have hlc := (measurePreserving_sysFlip p₀).lintegral_comp
    (f := fun x => ENNReal.ofReal (1 - expectation (bitProj sysYes) x)
      * (volume : Measure KTorus) (binaryReady L)
      * (ENNReal.ofReal (expectation (bitProj (regYYes \ regNYes)) x)
        * (volume : Measure KTorus) (binaryReady L)) ^ n)
    (hgn.mul (measurable_yesWeight_pow (bitProj (regYYes \ regNYes)) L n))
  refine Eq.trans (lintegral_congr fun x => ?_) hlc
  show _ = ENNReal.ofReal (1 - expectation (bitProj sysYes) (permUnitary sysFlip • x))
      * (volume : Measure KTorus) (binaryReady L)
      * (ENNReal.ofReal (expectation (bitProj (regYYes \ regNYes)) (permUnitary sysFlip • x))
        * (volume : Measure KTorus) (binaryReady L)) ^ n
  rw [expectation_sysYes_sysFlip, expectation_regSel_sysFlip, sub_sub_cancel]

end ThreeQubit

end CSD.RecordLayer

end
