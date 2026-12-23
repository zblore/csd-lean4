/-
Copyright (c) 2026 Zayn Blore. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zayn Blore
-/
module

public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
public import Mathlib.MeasureTheory.Measure.Real
public import Mathlib.MeasureTheory.Constructions.BorelSpace.Order

/-!
# RecordLayer/PointerCalibration: which pointer laws make a threshold detector read the weight

**Category:** 7-SigmaLayer (dynamical measurement). The author's programme "From physical
records to emergent spacetime", RS4 (physical origin of UA-24), tasks 2, 4, 5, 6, 7, 9 and 10.
BACKLOG #445. No new assumption.

Every detector of the family of `RecordLayer/GainDetector.lean` comes down to this. The pointer
starts at a real position `u` drawn from a law `lam`. A carrier of weight `p` moves it by
`a + κ p`. It says `Yes` when it ends above a fixed edge `j`, that is when `u > τ₀ − κ p` with
`τ₀ = j − a`. The share of `Yes` is

  `yesWeight lam τ₀ κ p = lam (τ₀ − κ p, ∞)`.

`κ` is the product of the coupling's gain, the profile's slope and the time; `τ₀` holds the
background displacement and the readout edge. The questions of RS4 are questions about `lam`,
`τ₀` and `κ`.

**Which laws give the weight exactly** (`yesWeight_eq_iff_intervalLaw`): `yesWeight = p` for
every `p` in `[0, 1]` exactly when `lam` is uniform on the interval `(τ₀ − κ, τ₀]`. So the
uniform ready law, the equality of gain and width, and the place of the edge are all forced by
exactness; none of them can be traded against another.

**What calibration against definite preparations fixes** (`matched_iff_calibrated`): let the
law be uniform on some interval `(u₀, u₀ + L]`. Then three conditions together give `τ₀ = u₀ + L`
and `κ = L`, hence the weight: a carrier of weight `0` never says `Yes`; a carrier of weight `1`
always does; and no carrier of weight strictly between says `Yes` never or always. Without the
third there are detectors with dead zones, `yesWeight = clamp ((κ p − m) / L)`.

**What it does not fix** (`exists_calibrated_not_born`): with a law that is not uniform, the
same three conditions hold and the share at weight `1/2` is `2/3`. A displacement linear in the
weight and correct endpoints do not make the share linear.

**Stability** (`abs_yesWeight_sub_le`): if the law is within `δ` of the uniform one on every
half-line, the share differs from the weight by at most
`δ + |κ / L − 1| + |τ₀ − (u₀ + L)| / L`.

**A pointer that holds a record is not calibrated** (`yesWeight_after_yes`,
`yesWeight_after_no`, `yesWeight_after_record_avg`): after a `Yes` on a carrier of weight `p`
the pointer is uniform on the upper part of length `L p`. Used again on a carrier of weight
`p'` it says `Yes` on the share `min 1 (p' / p)`; after a `No`, on the share
`max 0 ((p' − p) / (1 − p))`. Weighted by `p` and `1 − p` the two give `p'` again.

## Exact scope

* The pointer's position is a real number and the readout is a half-line. The circle, the upper
  edge of the readout interval and the carrier are in `RecordLayer/GainDetector.lean`, where
  the hypotheses that prevent wrapping are stated.
* One gain `κ` for the whole law. A profile whose slope differs between ready fibres is a mixture
  of these laws and is not classified here.
* **The uniform law is not derived.** The first theorem says it is necessary for exactness; the
  third says the calibrations do not supply it. It is the volume of the ready cell of the
  pointer, the same commitment as Posit 1 made for the apparatus. Posit 1 is not discharged.
* The stability bound is an upper bound. It is not claimed sharp.

## References

`RecordLayer/HamiltonianBinaryMeasurement.lean` (`volume_binaryYes`: the matched case);
`RecordLayer/ResetChain.lean` (the reused pointer as a rotation);
`specs/unified-record-spacetime-plan.md` (UA-24); `specs/POSITS.md` (Posit 1);
`specs/BACKLOG.md` #445; `specs/future-work.md`.
-/

@[expose] public section

noncomputable section

open MeasureTheory Set
open scoped ENNReal

namespace CSD.RecordLayer

/-! ### The clamp to `[0, 1]` -/

/-- The clamp of a real number to `[0, 1]`. -/
def clamp01 (x : ℝ) : ℝ := max 0 (min 1 x)

theorem clamp01_of_nonpos {x : ℝ} (h : x ≤ 0) : clamp01 x = 0 := by
  unfold clamp01
  simp only [max_def, min_def]
  split_ifs <;> linarith

theorem clamp01_of_one_le {x : ℝ} (h : 1 ≤ x) : clamp01 x = 1 := by
  unfold clamp01
  simp only [max_def, min_def]
  split_ifs <;> linarith

theorem clamp01_of_mem {x : ℝ} (h : x ∈ Icc (0 : ℝ) 1) : clamp01 x = x := by
  obtain ⟨h0, h1⟩ := h
  unfold clamp01
  simp only [max_def, min_def]
  split_ifs <;> linarith

theorem clamp01_nonneg (x : ℝ) : 0 ≤ clamp01 x := le_max_left _ _

theorem clamp01_le_one (x : ℝ) : clamp01 x ≤ 1 := max_le zero_le_one (min_le_left _ _)

theorem clamp01_eq_zero_iff {x : ℝ} : clamp01 x = 0 ↔ x ≤ 0 := by
  refine ⟨fun h => ?_, clamp01_of_nonpos⟩
  by_contra hx
  rw [not_le] at hx
  rcases le_total x 1 with h1 | h1
  · rw [clamp01_of_mem ⟨hx.le, h1⟩] at h
    linarith
  · rw [clamp01_of_one_le h1] at h
    linarith

theorem clamp01_eq_one_iff {x : ℝ} : clamp01 x = 1 ↔ 1 ≤ x := by
  refine ⟨fun h => ?_, clamp01_of_one_le⟩
  by_contra hx
  rw [not_le] at hx
  rcases le_total x 0 with h0 | h0
  · rw [clamp01_of_nonpos h0] at h
    linarith
  · rw [clamp01_of_mem ⟨h0, hx.le⟩] at h
    linarith

/-- The clamp moves a number no further from a point of `[0, 1]`. -/
theorem abs_clamp01_sub_le (x : ℝ) {p : ℝ} (hp : p ∈ Icc (0 : ℝ) 1) :
    |clamp01 x - p| ≤ |x - p| := by
  obtain ⟨h0, h1⟩ := hp
  rcases le_total x 0 with hx | hx
  · rw [clamp01_of_nonpos hx, abs_le]
    constructor <;> cases abs_cases (x - p) <;> linarith
  · rcases le_total x 1 with hx1 | hx1
    · rw [clamp01_of_mem ⟨hx, hx1⟩]
    · rw [clamp01_of_one_le hx1, abs_le]
      constructor <;> cases abs_cases (x - p) <;> linarith

/-! ### The share of `Yes`, and the uniform law on an interval -/

/-- **The share of `Yes`**: the pointer's start is drawn from `lam`, and it says `Yes` when the
start is above `τ₀ − κ p`. -/
def yesWeight (lam : Measure ℝ) (τ₀ κ p : ℝ) : ℝ := lam.real (Ioi (τ₀ - κ * p))

/-- The uniform law on `(u₀, u₀ + w]`. -/
def intervalLaw (u₀ w : ℝ) : Measure ℝ :=
  ENNReal.ofReal (1 / w) • (volume : Measure ℝ).restrict (Ioc u₀ (u₀ + w))

theorem isProbabilityMeasure_intervalLaw (u₀ : ℝ) {w : ℝ} (hw : 0 < w) :
    IsProbabilityMeasure (intervalLaw u₀ w) := by
  refine ⟨?_⟩
  unfold intervalLaw
  rw [Measure.smul_apply, Measure.restrict_apply MeasurableSet.univ, univ_inter, Real.volume_Ioc,
    smul_eq_mul, ← ENNReal.ofReal_mul (by positivity)]
  rw [show 1 / w * (u₀ + w - u₀) = 1 by field_simp; ring, ENNReal.ofReal_one]

/-- The uniform law of a half-line: the clamp of `(u₀ + w − t) / w`. -/
theorem intervalLaw_real_Ioi (u₀ : ℝ) {w : ℝ} (hw : 0 < w) (t : ℝ) :
    (intervalLaw u₀ w).real (Ioi t) = clamp01 ((u₀ + w - t) / w) := by
  have hset : Ioi t ∩ Ioc u₀ (u₀ + w) = Ioc (max u₀ t) (u₀ + w) := by
    rw [inter_comm, Ioc_inter_Ioi]
  unfold intervalLaw
  rw [measureReal_def, Measure.smul_apply, Measure.restrict_apply measurableSet_Ioi, hset,
    Real.volume_Ioc, smul_eq_mul, ENNReal.toReal_mul, ENNReal.toReal_ofReal (by positivity),
    ENNReal.toReal_ofReal']
  rcases le_total t u₀ with ht | ht
  · rw [max_eq_left ht, clamp01_of_one_le ((one_le_div hw).2 (by linarith)),
      max_eq_left (by linarith)]
    field_simp
    ring
  · rw [max_eq_right ht]
    rcases le_total (u₀ + w) t with ht2 | ht2
    · rw [clamp01_of_nonpos (div_nonpos_of_nonpos_of_nonneg (by linarith) hw.le),
        max_eq_right (by linarith), mul_zero]
    · rw [clamp01_of_mem ⟨div_nonneg (by linarith) hw.le, (div_le_one hw).2 (by linarith)⟩,
        max_eq_left (by linarith)]
      field_simp

/-- The share of `Yes` for a uniform law on `(u₀, u₀ + L]`. -/
theorem yesWeight_intervalLaw (u₀ : ℝ) {L : ℝ} (hL : 0 < L) (τ₀ κ p : ℝ) :
    yesWeight (intervalLaw u₀ L) τ₀ κ p = clamp01 ((κ * p - (τ₀ - (u₀ + L))) / L) := by
  rw [yesWeight, intervalLaw_real_Ioi u₀ hL]
  congr 1
  ring

/-- ★★ **The matched detector reads the weight.** Uniform law on `(u₀, u₀ + L]`, edge at
`u₀ + L`, gain `L`: the share of `Yes` is `p`. -/
theorem yesWeight_matched (u₀ : ℝ) {L : ℝ} (hL : 0 < L) {p : ℝ} (hp : p ∈ Icc (0 : ℝ) 1) :
    yesWeight (intervalLaw u₀ L) (u₀ + L) L p = p := by
  rw [yesWeight_intervalLaw u₀ hL, sub_self, sub_zero, mul_div_cancel_left₀ p hL.ne',
    clamp01_of_mem hp]

/-! ### Calibration against definite preparations -/

/-- ★★★ **Calibration fixes the gain and the edge, given a uniform law.** For the uniform law on
`(u₀, u₀ + L]` and a positive gain: weight `0` never says `Yes`, weight `1` always does, and no
weight strictly between says `Yes` never or always, exactly when the edge is at `u₀ + L` and the
gain is `L`. -/
theorem matched_iff_calibrated (u₀ : ℝ) {L κ : ℝ} (hL : 0 < L) (hκ : 0 < κ) (τ₀ : ℝ) :
    (yesWeight (intervalLaw u₀ L) τ₀ κ 0 = 0 ∧ yesWeight (intervalLaw u₀ L) τ₀ κ 1 = 1
        ∧ ∀ p ∈ Ioo (0 : ℝ) 1, 0 < yesWeight (intervalLaw u₀ L) τ₀ κ p
          ∧ yesWeight (intervalLaw u₀ L) τ₀ κ p < 1)
      ↔ τ₀ = u₀ + L ∧ κ = L := by
  constructor
  · rintro ⟨h0, h1, hmid⟩
    rw [yesWeight_intervalLaw u₀ hL, clamp01_eq_zero_iff, mul_zero, zero_sub] at h0
    rw [yesWeight_intervalLaw u₀ hL, clamp01_eq_one_iff, mul_one, le_div_iff₀ hL] at h1
    have hm0 : 0 ≤ τ₀ - (u₀ + L) := by
      by_contra hneg
      rw [not_le] at hneg
      have := div_pos (neg_pos.2 hneg) hL
      linarith
    have hm : τ₀ - (u₀ + L) = 0 := by
      by_contra hne
      have hmpos : 0 < τ₀ - (u₀ + L) := lt_of_le_of_ne hm0 (Ne.symm hne)
      have hp : (τ₀ - (u₀ + L)) / (2 * κ) ∈ Ioo (0 : ℝ) 1 := by
        refine ⟨by positivity, ?_⟩
        rw [div_lt_one (by positivity)]
        linarith
      have h := (hmid _ hp).1
      rw [yesWeight_intervalLaw u₀ hL, clamp01_of_nonpos] at h
      · exact lt_irrefl _ h
      · refine div_nonpos_of_nonpos_of_nonneg ?_ hL.le
        have : κ * ((τ₀ - (u₀ + L)) / (2 * κ)) = (τ₀ - (u₀ + L)) / 2 := by
          field_simp
        linarith
    have hκL : κ = L := by
      by_contra hne
      have hgt : L < κ := lt_of_le_of_ne (by linarith) (Ne.symm hne)
      have hp : (L / κ + 1) / 2 ∈ Ioo (0 : ℝ) 1 := by
        have h1' : L / κ < 1 := (div_lt_one hκ).2 hgt
        have h0' : 0 < L / κ := div_pos hL hκ
        exact ⟨by linarith, by linarith⟩
      have h := (hmid _ hp).2
      rw [yesWeight_intervalLaw u₀ hL, clamp01_of_one_le] at h
      · exact lt_irrefl _ h
      · rw [hm, sub_zero, le_div_iff₀ hL]
        have : κ * ((L / κ + 1) / 2) = (L + κ) / 2 := by
          field_simp
        linarith
    exact ⟨by linarith, hκL⟩
  · rintro ⟨rfl, rfl⟩
    refine ⟨yesWeight_matched u₀ hL ⟨le_rfl, zero_le_one⟩,
      yesWeight_matched u₀ hL ⟨zero_le_one, le_rfl⟩, fun p hp => ?_⟩
    rw [yesWeight_matched u₀ hL ⟨hp.1.le, hp.2.le⟩]
    exact hp

/-! ### The laws that give the weight exactly -/

/-- ★★★ **Exactness forces the uniform law.** For a probability law of the pointer and a
positive gain, the share of `Yes` is `p` for every `p` in `[0, 1]` exactly when the law is
uniform on `(τ₀ − κ, τ₀]`: an interval whose length is the gain and whose upper end is the
threshold of weight `0`. -/
theorem yesWeight_eq_iff_intervalLaw (lam : Measure ℝ) [IsProbabilityMeasure lam] {κ : ℝ}
    (hκ : 0 < κ) (τ₀ : ℝ) :
    (∀ p ∈ Icc (0 : ℝ) 1, yesWeight lam τ₀ κ p = p) ↔ lam = intervalLaw (τ₀ - κ) κ := by
  constructor
  · intro h
    have := isProbabilityMeasure_intervalLaw (τ₀ - κ) hκ
    have hreal : ∀ a : ℝ, lam.real (Ioi a) = (intervalLaw (τ₀ - κ) κ).real (Ioi a) := by
      intro a
      rw [intervalLaw_real_Ioi (τ₀ - κ) hκ, show τ₀ - κ + κ - a = τ₀ - a by ring]
      have h0 : lam.real (Ioi τ₀) = 0 := by
        have := h 0 ⟨le_rfl, zero_le_one⟩
        rwa [yesWeight, mul_zero, sub_zero] at this
      have h1 : lam.real (Ioi (τ₀ - κ)) = 1 := by
        have := h 1 ⟨zero_le_one, le_rfl⟩
        rwa [yesWeight, mul_one] at this
      rcases le_total τ₀ a with ha | ha
      · rw [clamp01_of_nonpos (div_nonpos_of_nonpos_of_nonneg (by linarith) hκ.le)]
        have hle : lam.real (Ioi a) ≤ lam.real (Ioi τ₀) := measureReal_mono (Ioi_subset_Ioi ha)
        exact le_antisymm (hle.trans h0.le) measureReal_nonneg
      · rcases le_total a (τ₀ - κ) with ha2 | ha2
        · rw [clamp01_of_one_le ((one_le_div hκ).2 (by linarith))]
          have hle : lam.real (Ioi (τ₀ - κ)) ≤ lam.real (Ioi a) :=
            measureReal_mono (Ioi_subset_Ioi ha2)
          exact le_antisymm measureReal_le_one (h1.symm.le.trans hle)
        · have hp : (τ₀ - a) / κ ∈ Icc (0 : ℝ) 1 :=
            ⟨div_nonneg (by linarith) hκ.le, (div_le_one hκ).2 (by linarith)⟩
          have := h _ hp
          rw [yesWeight, mul_div_cancel₀ _ hκ.ne', sub_sub_cancel] at this
          rw [this, clamp01_of_mem hp]
    refine Measure.ext_of_Iic lam _ fun a => ?_
    have hIoi : lam (Ioi a) = intervalLaw (τ₀ - κ) κ (Ioi a) :=
      (ENNReal.toReal_eq_toReal_iff' (measure_ne_top _ _) (measure_ne_top _ _)).1 (hreal a)
    rw [← compl_Ioi, measure_compl measurableSet_Ioi (measure_ne_top _ _),
      measure_compl measurableSet_Ioi (measure_ne_top _ _), measure_univ, measure_univ, hIoi]
  · rintro rfl p hp
    have h := yesWeight_matched (τ₀ - κ) hκ hp
    rwa [sub_add_cancel] at h

/-! ### A law that passes the calibrations and does not give the weight -/

/-- The real measure of a combination of two finite measures with non-negative weights. -/
theorem measureReal_ofReal_smul_add (μ ν : Measure ℝ) [IsFiniteMeasure μ] [IsFiniteMeasure ν]
    {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (s : Set ℝ) :
    (ENNReal.ofReal a • μ + ENNReal.ofReal b • ν).real s = a * μ.real s + b * ν.real s := by
  simp only [measureReal_def, Measure.add_apply, Measure.smul_apply, smul_eq_mul]
  rw [ENNReal.toReal_add (ENNReal.mul_ne_top ENNReal.ofReal_ne_top (measure_ne_top _ _))
      (ENNReal.mul_ne_top ENNReal.ofReal_ne_top (measure_ne_top _ _)),
    ENNReal.toReal_mul, ENNReal.toReal_mul, ENNReal.toReal_ofReal ha, ENNReal.toReal_ofReal hb]

/-- A law on `(u₀, u₀ + L]` that puts one third on the lower half and two thirds on the upper
half, uniformly on each. -/
def twoStepLaw (u₀ L : ℝ) : Measure ℝ :=
  ENNReal.ofReal (1 / 3) • intervalLaw u₀ (L / 2)
    + ENNReal.ofReal (2 / 3) • intervalLaw (u₀ + L / 2) (L / 2)

theorem isProbabilityMeasure_twoStepLaw (u₀ : ℝ) {L : ℝ} (hL : 0 < L) :
    IsProbabilityMeasure (twoStepLaw u₀ L) := by
  have := isProbabilityMeasure_intervalLaw u₀ (half_pos hL)
  have := isProbabilityMeasure_intervalLaw (u₀ + L / 2) (half_pos hL)
  refine ⟨?_⟩
  unfold twoStepLaw
  rw [Measure.add_apply, Measure.smul_apply, Measure.smul_apply, measure_univ, measure_univ,
    smul_eq_mul, smul_eq_mul, mul_one, mul_one, ← ENNReal.ofReal_add (by norm_num) (by norm_num)]
  norm_num

/-- The share of `Yes` for the two-step law with the matched edge and gain. -/
theorem yesWeight_twoStepLaw (u₀ : ℝ) {L : ℝ} (hL : 0 < L) (p : ℝ) :
    yesWeight (twoStepLaw u₀ L) (u₀ + L) L p
      = 1 / 3 * clamp01 (2 * p - 1) + 2 / 3 * clamp01 (2 * p) := by
  have := isProbabilityMeasure_intervalLaw u₀ (half_pos hL)
  have := isProbabilityMeasure_intervalLaw (u₀ + L / 2) (half_pos hL)
  unfold yesWeight twoStepLaw
  rw [measureReal_ofReal_smul_add _ _ (by norm_num) (by norm_num),
    intervalLaw_real_Ioi u₀ (half_pos hL), intervalLaw_real_Ioi (u₀ + L / 2) (half_pos hL)]
  congr 3
  · field_simp
    ring
  · field_simp
    ring

/-- ★★★ **The calibrations do not give the weight.** There is a probability law of the pointer
on the ready interval for which, with the matched edge and gain, weight `0` never says `Yes`,
weight `1` always does, every weight strictly between says `Yes` on a share strictly between `0`
and `1`, and the share at weight `1/2` is `2/3`. -/
theorem exists_calibrated_not_born (u₀ : ℝ) {L : ℝ} (hL : 0 < L) :
    ∃ lam : Measure ℝ, IsProbabilityMeasure lam ∧ lam (Ioc u₀ (u₀ + L))ᶜ = 0
      ∧ yesWeight lam (u₀ + L) L 0 = 0 ∧ yesWeight lam (u₀ + L) L 1 = 1
      ∧ (∀ p ∈ Ioo (0 : ℝ) 1, 0 < yesWeight lam (u₀ + L) L p ∧ yesWeight lam (u₀ + L) L p < 1)
      ∧ yesWeight lam (u₀ + L) L (1 / 2) = 2 / 3 := by
  refine ⟨twoStepLaw u₀ L, isProbabilityMeasure_twoStepLaw u₀ hL, ?_, ?_, ?_, ?_, ?_⟩
  · unfold twoStepLaw intervalLaw
    have hm : MeasurableSet (Ioc u₀ (u₀ + L))ᶜ := measurableSet_Ioc.compl
    rw [Measure.add_apply, Measure.smul_apply, Measure.smul_apply, Measure.smul_apply,
      Measure.smul_apply, Measure.restrict_apply hm, Measure.restrict_apply hm]
    have e1 : (Ioc u₀ (u₀ + L))ᶜ ∩ Ioc u₀ (u₀ + L / 2) = ∅ := by
      ext t
      constructor
      · rintro ⟨h1, h2, h3⟩
        exact (h1 ⟨h2, by linarith⟩).elim
      · intro h
        exact h.elim
    have e2 : (Ioc u₀ (u₀ + L))ᶜ ∩ Ioc (u₀ + L / 2) (u₀ + L / 2 + L / 2) = ∅ := by
      ext t
      constructor
      · rintro ⟨h1, h2, h3⟩
        exact (h1 ⟨by linarith, by linarith⟩).elim
      · intro h
        exact h.elim
    rw [e1, e2]
    simp
  · rw [yesWeight_twoStepLaw u₀ hL, clamp01_of_nonpos (by norm_num),
      clamp01_of_nonpos (by norm_num)]
    norm_num
  · rw [yesWeight_twoStepLaw u₀ hL, clamp01_of_one_le (by norm_num),
      clamp01_of_one_le (by norm_num)]
    norm_num
  · intro p hp
    rw [yesWeight_twoStepLaw u₀ hL]
    have a0 := clamp01_nonneg (2 * p - 1)
    have a1 := clamp01_le_one (2 * p)
    constructor
    · have hb : 0 < clamp01 (2 * p) := by
        rcases le_total (2 * p) 1 with h | h
        · rw [clamp01_of_mem ⟨by linarith [hp.1], h⟩]
          linarith [hp.1]
        · rw [clamp01_of_one_le h]
          norm_num
      linarith
    · have hb : clamp01 (2 * p - 1) < 1 := by
        rcases le_total (2 * p - 1) 0 with h | h
        · rw [clamp01_of_nonpos h]
          norm_num
        · rw [clamp01_of_mem ⟨h, by linarith [hp.2]⟩]
          linarith [hp.2]
      linarith
  · rw [yesWeight_twoStepLaw u₀ hL, clamp01_of_nonpos (by norm_num),
      clamp01_of_one_le (by norm_num)]
    norm_num

/-! ### Stability -/

/-- ★★★ **Stability of the calibration.** Let the pointer's law be within `δ` of the uniform law
on `(u₀, u₀ + L]` on every half-line. Then for every weight `p` in `[0, 1]` the share of `Yes`
differs from `p` by at most `δ + |κ / L − 1| + |τ₀ − (u₀ + L)| / L`. -/
theorem abs_yesWeight_sub_le (lam : Measure ℝ) (u₀ : ℝ) {L : ℝ} (hL : 0 < L) (τ₀ κ : ℝ) {δ : ℝ}
    (hδ : ∀ t : ℝ, |lam.real (Ioi t) - (intervalLaw u₀ L).real (Ioi t)| ≤ δ) {p : ℝ}
    (hp : p ∈ Icc (0 : ℝ) 1) :
    |yesWeight lam τ₀ κ p - p| ≤ δ + |κ / L - 1| + |τ₀ - (u₀ + L)| / L := by
  have h1 : |yesWeight lam τ₀ κ p - yesWeight (intervalLaw u₀ L) τ₀ κ p| ≤ δ := hδ _
  have h2 : |yesWeight (intervalLaw u₀ L) τ₀ κ p - p|
      ≤ |κ / L - 1| + |τ₀ - (u₀ + L)| / L := by
    rw [yesWeight_intervalLaw u₀ hL]
    refine (abs_clamp01_sub_le _ hp).trans ?_
    have he : (κ * p - (τ₀ - (u₀ + L))) / L - p
        = (κ / L - 1) * p + -((τ₀ - (u₀ + L)) / L) := by
      field_simp
      ring
    rw [he]
    refine (abs_add_le _ _).trans ?_
    rw [abs_neg, abs_div, abs_of_pos hL, abs_mul, abs_of_nonneg hp.1]
    have : |κ / L - 1| * p ≤ |κ / L - 1| := mul_le_of_le_one_right (abs_nonneg _) hp.2
    linarith
  calc |yesWeight lam τ₀ κ p - p|
      = |(yesWeight lam τ₀ κ p - yesWeight (intervalLaw u₀ L) τ₀ κ p)
          + (yesWeight (intervalLaw u₀ L) τ₀ κ p - p)| := by ring_nf
    _ ≤ |yesWeight lam τ₀ κ p - yesWeight (intervalLaw u₀ L) τ₀ κ p|
          + |yesWeight (intervalLaw u₀ L) τ₀ κ p - p| := abs_add_le _ _
    _ ≤ δ + |κ / L - 1| + |τ₀ - (u₀ + L)| / L := by linarith

/-! ### A pointer that holds a record -/

/-- ★★ **After a `Yes`.** A matched pointer that said `Yes` on a carrier of weight `p` is
uniform on the upper part of the ready interval, of length `L p`. Used again without a new
preparation on a carrier of weight `p'`, it says `Yes` on the share `min 1 (p' / p)`. -/
theorem yesWeight_after_yes (u₀ : ℝ) {L p p' : ℝ} (hL : 0 < L) (hp : 0 < p)
    (hp' : 0 ≤ p') :
    yesWeight (intervalLaw (u₀ + L * (1 - p)) (L * p)) (u₀ + L) L p' = min 1 (p' / p) := by
  rw [yesWeight_intervalLaw _ (mul_pos hL hp)]
  have he : (L * p' - (u₀ + L - (u₀ + L * (1 - p) + L * p))) / (L * p) = p' / p := by
    field_simp
    ring
  rw [he]
  have h0 : 0 ≤ p' / p := div_nonneg hp' hp.le
  rcases le_total (p' / p) 1 with h | h
  · rw [clamp01_of_mem ⟨h0, h⟩, min_eq_right h]
  · rw [clamp01_of_one_le h, min_eq_left h]

/-- ★★ **After a `No`.** The pointer is uniform on the lower part, of length `L (1 − p)`; used
again on a carrier of weight `p'` it says `Yes` on the share `max 0 ((p' − p) / (1 − p))`. -/
theorem yesWeight_after_no (u₀ : ℝ) {L p p' : ℝ} (hL : 0 < L) (hp : p < 1) (hp' : p' ≤ 1) :
    yesWeight (intervalLaw u₀ (L * (1 - p))) (u₀ + L) L p' = max 0 ((p' - p) / (1 - p)) := by
  have h1p : 0 < 1 - p := by linarith
  rw [yesWeight_intervalLaw _ (mul_pos hL h1p)]
  have he : (L * p' - (u₀ + L - (u₀ + L * (1 - p)))) / (L * (1 - p)) = (p' - p) / (1 - p) := by
    field_simp
    ring
  rw [he]
  have h1 : (p' - p) / (1 - p) ≤ 1 := (div_le_one h1p).2 (by linarith)
  rcases le_total ((p' - p) / (1 - p)) 0 with h | h
  · rw [clamp01_of_nonpos h, max_eq_left h]
  · rw [clamp01_of_mem ⟨h, h1⟩, max_eq_right h]

/-- ★★ **The two together give the weight again.** Weighted by `p` and `1 − p`, the shares after
`Yes` and after `No` add up to `p'`: the pointer with its record forgotten is the calibrated
pointer. -/
theorem yesWeight_after_record_avg {p p' : ℝ} (hp0 : 0 < p) (hp1 : p < 1) :
    p * min 1 (p' / p) + (1 - p) * max 0 ((p' - p) / (1 - p)) = p' := by
  have h1p : 0 < 1 - p := by linarith
  rcases le_total p' p with h | h
  · rw [min_eq_right ((div_le_one hp0).2 h),
      max_eq_left (div_nonpos_of_nonpos_of_nonneg (by linarith) h1p.le)]
    field_simp
    ring
  · rw [min_eq_left ((one_le_div hp0).2 h), max_eq_right (div_nonneg (by linarith) h1p.le)]
    field_simp
    ring

end CSD.RecordLayer

end
