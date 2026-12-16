/-
Copyright (c) 2026 Zayn Blore. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zayn Blore
-/
module

public import CsdLean4.RecordLayer.FreshPointerPrice
public import CsdLean4.RecordLayer.NearCalibratedRate

/-!
# RecordLayer/RecordSelectedRegister: a register selected by its own earlier records

**TERM-SCOPE(Hamiltonian)** — this module uses the *restricted* sense of "Hamiltonian";
`specs/TERMS.md` records what is backed and what is not.

**Category:** 7-SigmaLayer (dynamical measurement). The author's programme of 2026-12-13
("Physical origin of quantum measurement"), Task 5, the first link of the chain. BACKLOG #445.
The author's decision of 2026-12-15: a first register is nearly calibrated because of its own
earlier records.

`FirstLink.lean` shows that no volume-preserving map prepares a register holding exactly `1` on
starts of positive volume. A preparation in CSD is a region of starts, and a record selects one.
This module selects by `n` records.

Take a projector `Q` (for a register: "the register holds its value") and `n` new ready
pointers. Each is run through the detector of `Q` against the carrier. The detector keeps the
weight `⟨Q⟩` of the carrier, so every run says `Yes` on the fraction `⟨Q⟩(x)` of its ready
pointers. The starts are a carrier and `n` pointers, with volume `μ_FS ⊗ volⁿ`.

**The starts whose `n` records are all `Yes`**, with the carrier in `D`, have volume
`∫_D (⟨Q⟩ · vol(ready))ⁿ dμ_FS`. So among them the carriers with `⟨Q⟩ < 1 − δ` are a fraction
at most `((1 − δ)/(1 − η))ⁿ / μ_FS{⟨Q⟩ ≥ 1 − η}` for every `η < δ`, and this goes to `0` as
`n` grows. A factor that has been read `Yes` `n` times is within `δ` of holding its value,
except on a fraction of the selected starts that is exponentially small in `n`.

For the system with two registers on `ℂ⁸`, `Q` = "the register `y` holds `1` and the register
`n` holds `0`": the carriers selected by `n` records of `Yes` lie in the nearly calibrated set
`nearSet regYYes regNYes δ` of `NearCalibratedChain.lean`, except on a fraction that goes to `0`.

## Main results

* `allYesStarts`, `measurableSet_allYesStarts`, ★★ `volume_allYesStarts` — the selected starts
  and their volume.
* ★★ `volume_allYesStarts_le`, `le_volume_allYesStarts` — bounds where the weight is bounded.
* ★★★ `volume_allYesStarts_far_le` — the bound on the selected starts far from calibration.
* ★★★ `tendsto_allYes_far_fraction` — their fraction goes to `0`.
* `le_expectation_bitProj_sdiff`, `weight_sdiff_subset_nearSet` — one projector reads both
  registers.
* ★★★ `tendsto_allYes_not_near_threeQubit` — the statement for the system with two registers.

## Exact scope

* The selection uses the detector's calibration (UA-24): each run says `Yes` on the fraction
  `⟨Q⟩`. This is assumed. The weight is not derived, and the concentration is a consequence of
  that calibration.
* The `n` runs are counted as `n` independent ready pointers against one carrier whose weight
  the detector keeps. They are not composed here as one flow on one arena; `TowerChain.lean`
  does that for the chain.
* The selected starts have volume `∫ (⟨Q⟩ vol(ready))ⁿ`, which itself goes to `0` as `n` grows.
  The statement is about the fraction among the selected starts.
* The selected register is within `δ`, never exact. `NearCalibratedChain.lean` gives the chain's
  error for registers within `δ`.
* What the selection does to the measured factor is in `RecordLayer/RecordSelectedFactor.lean`.
* This does not end the regress: the detector that reads the register is given.

The chain started from a register selected this way is in `RecordLayer/RecordSelectedChain.lean`.

## References

`RecordLayer/FirstLink.lean` (`arenaVolume_chainCalibrated_null`);
`RecordLayer/NearCalibratedChain.lean` (`nearSet`, `nearCalibrated_chain`);
`RecordLayer/NearCalibratedRate.lean` (`expectation_bitProj_eq_sum`);
`RecordLayer/HamiltonianBinaryMeasurement.lean` (`volume_binaryYes`);
`RecordLayer/ChainHistories.lean` (`joint_law_n_runs`);
`specs/unified-record-spacetime-plan.md` (UA-24); `specs/BACKLOG.md` #445; `specs/future-work.md`.
-/

@[expose] public section

noncomputable section

open Projectivization MeasureTheory Set Filter CSD.LF4 Matrix.UnitaryGroup
open scoped Manifold ContDiff LinearAlgebra.Projectivization Matrix.Norms.L2Operator Topology
open scoped Matrix ENNReal

namespace CSD.RecordLayer

section General

variable {N : ℕ} {Q : Matrix (Fin (N + 1)) (Fin (N + 1)) ℂ} {L : ℝ}

/-- The starts, a carrier in `D` and `n` pointers, on which every pointer is ready and says
`Yes` for the carrier. -/
def allYesStarts (Q : Matrix (Fin (N + 1)) (Fin (N + 1)) ℂ) (L : ℝ) (n : ℕ)
    (D : Set (CPN (N + 1))) : Set (CPN (N + 1) × (Fin n → KTorus)) :=
  {s | s.1 ∈ D ∧ ∀ i, s.2 i ∈ binaryYesSet Q L s.1}

theorem allYesStarts_mono (n : ℕ) {D D' : Set (CPN (N + 1))} (h : D ⊆ D') :
    allYesStarts Q L n D ⊆ allYesStarts Q L n D' := fun _ hs => ⟨h hs.1, hs.2⟩

theorem measurableSet_allYesStarts (hQ : Q.IsHermitian) (hQQ : Q * Q = Q) (hL0 : 0 < L)
    (hL : L < 1 / 4) (n : ℕ) {D : Set (CPN (N + 1))} (hD : MeasurableSet D) :
    MeasurableSet (allYesStarts Q L n D) := by
  have h : allYesStarts Q L n D = Prod.fst ⁻¹' D ∩ ⋂ i : Fin n,
      ({s : CPN (N + 1) × (Fin n → KTorus) | s.2 i ∈ binaryReady L}
        ∩ {s | L * (1 - expectation Q s.1) < rep (s.2 i).1}) := by
    ext s
    simp only [allYesStarts, binaryYesSet_eq hQ hQQ hL0 hL, mem_ofPred_eq, mem_inter_iff,
      mem_preimage, mem_iInter]
  rw [h]
  refine (measurable_fst hD).inter (MeasurableSet.iInter fun i => ?_)
  have hi : Measurable fun s : CPN (N + 1) × (Fin n → KTorus) => s.2 i :=
    (measurable_pi_apply i).comp measurable_snd
  exact (hi (measurableSet_binaryReady L)).inter
    (measurableSet_lt (measurable_const.mul (measurable_const.sub
        ((continuous_expectation Q).measurable.comp measurable_fst)))
      (measurable_rep.comp (measurable_fst.comp hi)))

theorem measurable_yesWeight_pow (Q : Matrix (Fin (N + 1)) (Fin (N + 1)) ℂ) (L : ℝ) (n : ℕ) :
    Measurable fun x : CPN (N + 1) =>
      (ENNReal.ofReal (expectation Q x) * (volume : Measure KTorus) (binaryReady L)) ^ n :=
  ((ENNReal.measurable_ofReal.comp (continuous_expectation Q).measurable).mul_const _).pow_const _

/-- ★★ **The volume of the starts with `n` records of `Yes`** and the carrier in `D` is
`∫_D (⟨Q⟩ · vol(ready))ⁿ dμ_FS`. -/
theorem volume_allYesStarts (hQ : Q.IsHermitian) (hQQ : Q * Q = Q) (hL0 : 0 < L)
    (hL : L < 1 / 4) (p₀ : CPN (N + 1)) (n : ℕ) {D : Set (CPN (N + 1))} (hD : MeasurableSet D) :
    ((fsMeasure p₀).prod (volume : Measure (Fin n → KTorus))) (allYesStarts Q L n D)
      = ∫⁻ x in D, (ENNReal.ofReal (expectation Q x)
          * (volume : Measure KTorus) (binaryReady L)) ^ n ∂(fsMeasure p₀) := by
  rw [Measure.prod_apply (measurableSet_allYesStarts hQ hQQ hL0 hL n hD),
    ← lintegral_indicator hD]
  refine lintegral_congr fun x => ?_
  by_cases hx : x ∈ D
  · have hs : Prod.mk x ⁻¹' allYesStarts Q L n D
        = Set.pi univ fun _ : Fin n => binaryYesSet Q L x := by
      ext f
      simp [allYesStarts, hx]
    have hv : (volume : Measure KTorus) (binaryYesSet Q L x)
        = ENNReal.ofReal (expectation Q x) * volume (binaryReady L) :=
      volume_binaryYes hQ hQQ rampF_periodic contDiff_rampF rampF_hramp hL0 hL x
    rw [indicator_of_mem hx, hs, volume_pi_pi]
    simp [hv]
  · have hs : Prod.mk x ⁻¹' allYesStarts Q L n D = ∅ := by
      ext f
      simp [allYesStarts, hx]
    rw [indicator_of_notMem hx, hs, measure_empty]

/-- ★★ Where the weight is at most `a`, the starts with `n` records of `Yes` have volume at
most `(a · vol(ready))ⁿ · μ_FS D`. -/
theorem volume_allYesStarts_le (hQ : Q.IsHermitian) (hQQ : Q * Q = Q) (hL0 : 0 < L)
    (hL : L < 1 / 4) (p₀ : CPN (N + 1)) (n : ℕ) {D : Set (CPN (N + 1))} (hD : MeasurableSet D)
    {a : ℝ} (ha : ∀ x ∈ D, expectation Q x ≤ a) :
    ((fsMeasure p₀).prod (volume : Measure (Fin n → KTorus))) (allYesStarts Q L n D)
      ≤ (ENNReal.ofReal a * (volume : Measure KTorus) (binaryReady L)) ^ n * fsMeasure p₀ D := by
  rw [volume_allYesStarts hQ hQQ hL0 hL p₀ n hD, ← setLIntegral_const]
  refine setLIntegral_mono measurable_const fun x hx => ?_
  gcongr
  exact ha x hx

/-- ★★ Where the weight is at least `a`, the starts with `n` records of `Yes` have volume at
least `(a · vol(ready))ⁿ · μ_FS D`. -/
theorem le_volume_allYesStarts (hQ : Q.IsHermitian) (hQQ : Q * Q = Q) (hL0 : 0 < L)
    (hL : L < 1 / 4) (p₀ : CPN (N + 1)) (n : ℕ) {D : Set (CPN (N + 1))} (hD : MeasurableSet D)
    {a : ℝ} (ha : ∀ x ∈ D, a ≤ expectation Q x) :
    (ENNReal.ofReal a * (volume : Measure KTorus) (binaryReady L)) ^ n * fsMeasure p₀ D
      ≤ ((fsMeasure p₀).prod (volume : Measure (Fin n → KTorus))) (allYesStarts Q L n D) := by
  rw [volume_allYesStarts hQ hQQ hL0 hL p₀ n hD, ← setLIntegral_const]
  refine setLIntegral_mono (measurable_yesWeight_pow Q L n) fun x hx => ?_
  gcongr
  exact ha x hx

/-- ★★★ **The selected starts far from calibration.** For `η < δ ≤ 1`, the starts with `n`
records of `Yes` whose carrier has `⟨Q⟩ < 1 − δ` have volume at most
`((1 − δ)/(1 − η))ⁿ / μ_FS{⟨Q⟩ ≥ 1 − η}` times the volume of all the starts with `n` records of
`Yes`. -/
theorem volume_allYesStarts_far_le (hQ : Q.IsHermitian) (hQQ : Q * Q = Q) (hL0 : 0 < L)
    (hL : L < 1 / 4) (p₀ : CPN (N + 1)) (n : ℕ) {η δ : ℝ} (hηδ : η < δ)
    (hδ : δ ≤ 1) (hG : fsMeasure p₀ {x | 1 - η ≤ expectation Q x} ≠ 0) :
    ((fsMeasure p₀).prod (volume : Measure (Fin n → KTorus)))
        (allYesStarts Q L n {x | expectation Q x < 1 - δ})
      ≤ ENNReal.ofReal ((1 - δ) / (1 - η)) ^ n
        * (fsMeasure p₀ {x | 1 - η ≤ expectation Q x})⁻¹
        * ((fsMeasure p₀).prod (volume : Measure (Fin n → KTorus)))
          (allYesStarts Q L n univ) := by
  have hpm : Measurable fun x : CPN (N + 1) => expectation Q x :=
    (continuous_expectation Q).measurable
  have hBad : MeasurableSet {x : CPN (N + 1) | expectation Q x < 1 - δ} :=
    measurableSet_lt hpm measurable_const
  have hGm : MeasurableSet {x : CPN (N + 1) | 1 - η ≤ expectation Q x} :=
    measurableSet_le measurable_const hpm
  have hGtop : fsMeasure p₀ {x | 1 - η ≤ expectation Q x} ≠ ⊤ := measure_ne_top _ _
  have hη1 : 0 < 1 - η := by linarith
  have hc : ENNReal.ofReal (1 - δ)
      = ENNReal.ofReal ((1 - δ) / (1 - η)) * ENNReal.ofReal (1 - η) := by
    rw [← ENNReal.ofReal_mul (div_nonneg (by linarith) hη1.le), div_mul_cancel₀ _ hη1.ne']
  have hup := volume_allYesStarts_le hQ hQQ hL0 hL p₀ n hBad (a := 1 - δ)
    fun x hx => le_of_lt hx
  have hlow := le_volume_allYesStarts hQ hQQ hL0 hL p₀ n hGm (a := 1 - η) fun x hx => hx
  have hmono := measure_mono (μ := (fsMeasure p₀).prod (volume : Measure (Fin n → KTorus)))
    (allYesStarts_mono (Q := Q) (L := L) n (subset_univ {x | 1 - η ≤ expectation Q x}))
  calc ((fsMeasure p₀).prod (volume : Measure (Fin n → KTorus)))
        (allYesStarts Q L n {x | expectation Q x < 1 - δ})
      ≤ (ENNReal.ofReal (1 - δ) * (volume : Measure KTorus) (binaryReady L)) ^ n
          * fsMeasure p₀ {x | expectation Q x < 1 - δ} := hup
    _ ≤ (ENNReal.ofReal (1 - δ) * (volume : Measure KTorus) (binaryReady L)) ^ n * 1 := by
        gcongr
        exact prob_le_one
    _ = ENNReal.ofReal ((1 - δ) / (1 - η)) ^ n
          * (fsMeasure p₀ {x | 1 - η ≤ expectation Q x})⁻¹
          * ((ENNReal.ofReal (1 - η) * (volume : Measure KTorus) (binaryReady L)) ^ n
            * fsMeasure p₀ {x | 1 - η ≤ expectation Q x}) := by
        have key : ∀ X G : ℝ≥0∞, G ≠ 0 → G ≠ ⊤ → X = G⁻¹ * (X * G) := fun X G h0 ht => by
          rw [mul_comm X G, ← mul_assoc, ENNReal.inv_mul_cancel h0 ht, one_mul]
        rw [hc, mul_one, mul_assoc (ENNReal.ofReal ((1 - δ) / (1 - η))), mul_pow, mul_assoc]
        congr 1
        exact key _ _ hG hGtop
    _ ≤ ENNReal.ofReal ((1 - δ) / (1 - η)) ^ n
          * (fsMeasure p₀ {x | 1 - η ≤ expectation Q x})⁻¹
          * ((fsMeasure p₀).prod (volume : Measure (Fin n → KTorus)))
            (allYesStarts Q L n univ) := by
        gcongr
        exact hlow.trans hmono

/-- ★★★ **A factor read `Yes` `n` times is nearly calibrated.** Among the starts with `n`
records of `Yes`, the fraction whose carrier has `⟨Q⟩ < 1 − δ` goes to `0` as `n` grows, as soon
as one carrier has `⟨Q⟩ = 1`. -/
theorem tendsto_allYes_far_fraction (hQ : Q.IsHermitian) (hQQ : Q * Q = Q) (hL0 : 0 < L)
    (hL : L < 1 / 4) (p₀ : CPN (N + 1)) {δ : ℝ} (hδ0 : 0 < δ) (hδ : δ ≤ 1)
    {x₀ : CPN (N + 1)} (hx₀ : expectation Q x₀ = 1) :
    Tendsto (fun n : ℕ =>
      ((fsMeasure p₀).prod (volume : Measure (Fin n → KTorus)))
          (allYesStarts Q L n {x | expectation Q x < 1 - δ})
        / ((fsMeasure p₀).prod (volume : Measure (Fin n → KTorus)))
          (allYesStarts Q L n univ)) atTop (𝓝 0) := by
  have hηδ : δ / 2 < δ := by linarith
  have hG : fsMeasure p₀ {x | 1 - δ / 2 ≤ expectation Q x} ≠ 0 := by
    have hU : IsOpen {x : CPN (N + 1) | 1 - δ / 2 < expectation Q x} :=
      isOpen_lt continuous_const (continuous_expectation Q)
    have hne : {x : CPN (N + 1) | 1 - δ / 2 < expectation Q x}.Nonempty :=
      ⟨x₀, show 1 - δ / 2 < expectation Q x₀ by rw [hx₀]; linarith⟩
    exact fun h0 => fsMeasure_pos_of_isOpen p₀ hU hne
      (measure_mono_null (show {x : CPN (N + 1) | 1 - δ / 2 < expectation Q x}
        ⊆ {x | 1 - δ / 2 ≤ expectation Q x} from fun x hx =>
          show 1 - δ / 2 ≤ expectation Q x from
            le_of_lt (show 1 - δ / 2 < expectation Q x from hx)) h0)
  have hc1 : ENNReal.ofReal ((1 - δ) / (1 - δ / 2)) < 1 := by
    rw [ENNReal.ofReal_lt_one, div_lt_one (by linarith)]
    linarith
  have hlim : Tendsto (fun n : ℕ => ENNReal.ofReal ((1 - δ) / (1 - δ / 2)) ^ n
      * (fsMeasure p₀ {x | 1 - δ / 2 ≤ expectation Q x})⁻¹) atTop (𝓝 0) := by
    have h := ENNReal.Tendsto.mul_const (ENNReal.tendsto_pow_atTop_nhds_zero_of_lt_one hc1)
      (Or.inr (ENNReal.inv_ne_top.2 hG) :
        (0 : ℝ≥0∞) ≠ 0 ∨ (fsMeasure p₀ {x | 1 - δ / 2 ≤ expectation Q x})⁻¹ ≠ ⊤)
    simpa using h
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hlim
    (fun n => zero_le) fun n => ?_
  exact ENNReal.div_le_of_le_mul
    (volume_allYesStarts_far_le hQ hQQ hL0 hL p₀ n hηδ hδ hG)

end General

section Registers

variable {N : ℕ} {B C : Finset (Fin (N + 1))}

/-- The weight on "in `B` and not in `C`" is at least the weight on `B` less the weight on
`C`. -/
theorem le_expectation_bitProj_sdiff (B C : Finset (Fin (N + 1))) (x : CPN (N + 1)) :
    expectation (bitProj B) x - expectation (bitProj C) x
      ≤ expectation (bitProj (B \ C)) x := by
  rw [expectation_bitProj_eq_sum, expectation_bitProj_eq_sum, expectation_bitProj_eq_sum,
    ← Finset.sum_sub_distrib]
  refine Finset.sum_le_sum fun i _ => ?_
  have h0 := momentMap_nonneg x i
  by_cases hB : i ∈ B <;> by_cases hC : i ∈ C <;> simp [hB, hC, h0]

/-- A carrier with weight at least `1 − δ` on "in `B` and not in `C`" is nearly calibrated. -/
theorem weight_sdiff_subset_nearSet (B C : Finset (Fin (N + 1))) (δ : ℝ) :
    {x : CPN (N + 1) | 1 - δ ≤ expectation (bitProj (B \ C)) x} ⊆ nearSet B C δ := by
  intro x hx
  have hx' : 1 - δ ≤ expectation (bitProj (B \ C)) x := hx
  have hs := momentMap_sum_eq_one x
  have hB : expectation (bitProj (B \ C)) x ≤ expectation (bitProj B) x := by
    rw [expectation_bitProj_eq_sum, expectation_bitProj_eq_sum]
    refine Finset.sum_le_sum fun i _ => ?_
    have h0 := momentMap_nonneg x i
    by_cases hB : i ∈ B <;> by_cases hC : i ∈ C <;> simp [hB, hC, h0]
  have hC : expectation (bitProj C) x + expectation (bitProj (B \ C)) x ≤ 1 := by
    rw [expectation_bitProj_eq_sum, expectation_bitProj_eq_sum, ← Finset.sum_add_distrib, ← hs]
    refine Finset.sum_le_sum fun i _ => ?_
    have h0 := momentMap_nonneg x i
    by_cases hB : i ∈ B <;> by_cases hC : i ∈ C <;> simp [hB, hC, h0]
  exact ⟨by linarith, by linarith⟩

/-- ★★★ **The registers of the system with two registers, selected by `n` records.** With `Q`
= "the register `y` holds `1` and the register `n` holds `0`", among the starts with `n`
records of `Yes` the fraction whose carrier is not nearly calibrated goes to `0` as `n` grows. -/
theorem tendsto_allYes_not_near_threeQubit {L : ℝ} (hL0 : 0 < L) (hL : L < 1 / 4)
    (p₀ : CPN (7 + 1)) {δ : ℝ} (hδ0 : 0 < δ) (hδ : δ ≤ 1) :
    Tendsto (fun n : ℕ =>
      ((fsMeasure p₀).prod (volume : Measure (Fin n → KTorus)))
          (allYesStarts (bitProj (regYYes \ regNYes)) L n (nearSet regYYes regNYes δ)ᶜ)
        / ((fsMeasure p₀).prod (volume : Measure (Fin n → KTorus)))
          (allYesStarts (bitProj (regYYes \ regNYes)) L n univ)) atTop (𝓝 0) := by
  have hx₀ : expectation (bitProj (regYYes \ regNYes))
      (regRay (p := 0) le_rfl zero_le_one) = 1 := by
    refine le_antisymm (expectation_le_one_of_idempotent (bitProj_isHermitian _)
      (bitProj_mul_self _) _) ?_
    have h := le_expectation_bitProj_sdiff regYYes regNYes (regRay (p := 0) le_rfl zero_le_one)
    rw [expectation_regYYes_regRay (p := 0) le_rfl zero_le_one,
      expectation_regNYes_regRay (p := 0) le_rfl zero_le_one] at h
    linarith
  have hlim := tendsto_allYes_far_fraction (bitProj_isHermitian (regYYes \ regNYes))
    (bitProj_mul_self _) hL0 hL p₀ hδ0 hδ hx₀
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hlim
    (fun n => zero_le) fun n => ?_
  refine ENNReal.div_le_div_right (measure_mono (allYesStarts_mono n fun x hx => ?_)) _
  by_contra hge
  have hge' : ¬ expectation (bitProj (regYYes \ regNYes)) x < 1 - δ := hge
  exact hx (weight_sdiff_subset_nearSet regYYes regNYes δ
    (show 1 - δ ≤ expectation (bitProj (regYYes \ regNYes)) x from not_lt.1 hge'))

end Registers

end CSD.RecordLayer

end
