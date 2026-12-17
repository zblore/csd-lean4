/-
Copyright (c) 2026 Zayn Blore. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zayn Blore
-/
module

public import CsdLean4.RecordLayer.RecordSelectedFactor

/-!
# RecordLayer/RecordSelectedLaw: the law of the measured factor among the selected starts

**Category:** 7-SigmaLayer (dynamical measurement). The author's programme of 2026-12-13
("Physical origin of quantum measurement"), Task 5, the first link. BACKLOG #445.

`RecordSelectedFactor.lean` proves that the selection by `n` records of `Yes` does not favour
either value of the measured factor. This module gives the law.

Take the system with two registers on `ℂ⁸`, the selecting projector `Q` = "the register `y`
holds `1` and the register `n` holds `0`" and `P` = "the system is `1`". The weight `⟨Q⟩` is the
sum of two of the eight weights of the carrier: the one where the system is `1` and the one
where it is `0`. Call the first one's part of the sum the *share* of the system's value `1`.

* **The share is exactly uniform, for every number of records.** Among the starts with `n`
  records of `Yes`, those whose share is below `c` have `c` times the volume of all of them
  (`volume_allYes_share_lt`).
* **The weight `⟨P⟩` differs from the share by at most `1 − ⟨Q⟩`.** So the starts with
  `⟨P⟩ < c − δ` have volume at most `c` times the selected volume plus the volume of the selected
  starts with `⟨Q⟩ < 1 − δ`, and the reverse bound holds with `c + δ`
  (`volume_allYes_sysYes_lt_le`, `le_volume_allYes_sysYes_lt`).
* **The law of `⟨P⟩` tends to the uniform law.** For `0 < c < 1` the selected fraction with
  `⟨P⟩ < c` tends to `c` as the number of records grows (`tendsto_allYes_sysYes_lt_fraction`).

The reason is a shear of the simplex of weights. It multiplies the first of the two weights by
`c` and gives the rest of it to the second, so it keeps their sum and every other weight, it
multiplies Lebesgue volume by `c`, and it carries the whole simplex onto the part with share
below `c`.

## Main results

* `shareShear`, `shareShear_apply`, `det_shareShear`, `sum_shareShear` — the shear.
* ★★ `setLIntegral_simplex_share_lt` — on the open simplex, for any function of the sum of two
  coordinates.
* ★★ `setLIntegral_fs_share_lt` — the same for `μ_FS` and two weights of the carrier.
* ★★★ `volume_allYes_share_lt` — the share is uniform among the selected starts.
* ★★ `volume_allYes_sysYes_lt_le`, `le_volume_allYes_sysYes_lt` — the two bounds for `⟨P⟩`.
* ★★★ `tendsto_allYes_sysYes_lt_fraction` — the law of `⟨P⟩` tends to the uniform law.

## Exact scope

* **Volumes of starts, with the detector's calibration (UA-24) assumed.** The weight is not
  derived. The law is a law of the carrier's weight over the selected starts under the
  arena's volume; it is not a law of outcomes on one carrier.
* The exact statement is for the share. For `⟨P⟩` itself the statement at a fixed `n` is the pair
  of bounds, and the exact law of `⟨P⟩` at a fixed `n` is not computed.
* No rate is given for the limit.
* The selecting runs are independent ready pointers against one carrier, as in
  `RecordSelectedRegister.lean`; they are not composed as one flow here.
* Diagonal projectors, the system with two registers on `ℂ⁸`. The two indices of `Q` are `2`
  and `6`; the index `6` is the one where the system is `1`.

## References

`RecordLayer/RecordSelectedRegister.lean` (`allYesStarts`, `volume_allYesStarts`,
`tendsto_allYes_far_fraction`); `RecordLayer/RecordSelectedFactor.lean`
(`volume_allYes_sysYes_gt_eq_lt`); `RecordLayer/NearCalibratedRate.lean`
(`expectation_bitProj_eq_sum`); `LF4/MomentDirichletN.lean` (`fs_moment_joint_dirichlet_N`);
`LF4/MomentRatioUniformN.lean` (`openSimplexFree`);
`specs/unified-record-spacetime-plan.md` (UA-24); `specs/BACKLOG.md` #445;
`specs/future-work.md`.
-/

@[expose] public section

noncomputable section

open Projectivization MeasureTheory Set Filter CSD.LF4 Matrix.UnitaryGroup
open scoped Manifold ContDiff LinearAlgebra.Projectivization Matrix.Norms.L2Operator Topology
open scoped Matrix ENNReal

namespace CSD.RecordLayer

/-! ### The shear of the simplex -/

section Simplex

variable {M : ℕ}

/-- **The shear**: multiply the coordinate `a` by `c` and add the rest of it to the coordinate
`b`. -/
def shareShear (a b : Fin M) (c : ℝ) : Matrix (Fin M) (Fin M) ℝ :=
  Matrix.diagonal (fun i => if i = a then c else 1) * Matrix.transvection b a (1 - c)

theorem shareShear_apply {a b : Fin M} (hab : a ≠ b) (c : ℝ) (r : Fin M → ℝ) (i : Fin M) :
    Matrix.toLin' (shareShear a b c) r i
      = if i = a then c * r a else if i = b then r b + (1 - c) * r a else r i := by
  rw [shareShear, Matrix.toLin'_apply, ← Matrix.mulVec_mulVec, Matrix.mulVec_diagonal,
    Matrix.transvection, Matrix.add_mulVec, Matrix.one_mulVec, Matrix.single_mulVec]
  by_cases h1 : i = a
  · subst h1
    simp [Function.update_of_ne hab]
  · by_cases h2 : i = b
    · subst h2
      simp [h1]
    · simp [h1, h2]

theorem det_shareShear {a b : Fin M} (hab : a ≠ b) (c : ℝ) : (shareShear a b c).det = c := by
  rw [shareShear, Matrix.det_mul, Matrix.det_diagonal,
    Matrix.det_transvection_of_ne _ _ hab.symm, mul_one, Finset.prod_ite_eq']
  simp

/-- The shear keeps the sum of the coordinates. -/
theorem sum_shareShear {a b : Fin M} (hab : a ≠ b) (c : ℝ) (r : Fin M → ℝ) :
    ∑ i, Matrix.toLin' (shareShear a b c) r i = ∑ i, r i := by
  have h : ∀ i, Matrix.toLin' (shareShear a b c) r i
      = r i + ((if i = a then (c - 1) * r a else 0) + (if i = b then (1 - c) * r a else 0)) := by
    intro i
    rw [shareShear_apply hab]
    by_cases h1 : i = a
    · subst h1
      simp [hab]
      ring
    · by_cases h2 : i = b
      · subst h2
        simp [h1]
      · simp [h1, h2]
  simp_rw [h]
  rw [Finset.sum_add_distrib, Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.sum_ite_eq']
  simp only [Finset.mem_univ, ↓reduceIte]
  ring

/-- The shear carries the open simplex onto its part where the share of `a` is below `c`. -/
theorem shareShear_mem_iff {a b : Fin M} (hab : a ≠ b) {c : ℝ} (hc0 : 0 < c) (hc1 : c ≤ 1)
    (r : Fin M → ℝ) :
    Matrix.toLin' (shareShear a b c) r ∈ openSimplexFree ∩ {t | t a < c * (t a + t b)}
      ↔ r ∈ openSimplexFree := by
  have ha : Matrix.toLin' (shareShear a b c) r a = c * r a := by
    rw [shareShear_apply hab]
    simp
  have hb : Matrix.toLin' (shareShear a b c) r b = r b + (1 - c) * r a := by
    rw [shareShear_apply hab]
    simp [hab.symm]
  constructor
  · rintro ⟨⟨hpos, hsum⟩, hE⟩
    have hE' : c * r a < c * (c * r a + (r b + (1 - c) * r a)) := by
      have := hE
      simp only [mem_ofPred_eq, ha, hb] at this
      exact this
    have hra : 0 < r a := by
      have := hpos a
      rw [ha] at this
      exact (mul_pos_iff_of_pos_left hc0).1 this
    have hrb : 0 < r b := by nlinarith
    refine ⟨fun k => ?_, by rwa [sum_shareShear hab] at hsum⟩
    by_cases h1 : k = a
    · exact h1 ▸ hra
    · by_cases h2 : k = b
      · exact h2 ▸ hrb
      · have := hpos k
        rw [shareShear_apply hab] at this
        simpa [h1, h2] using this
  · rintro ⟨hpos, hsum⟩
    have hra := hpos a
    have hrb := hpos b
    refine ⟨⟨fun k => ?_, by rwa [sum_shareShear hab]⟩, ?_⟩
    · rw [shareShear_apply hab]
      by_cases h1 : k = a
      · simp only [h1, ↓reduceIte]
        positivity
      · by_cases h2 : k = b
        · subst h2
          simp only [h1, ↓reduceIte]
          nlinarith
        · simpa [h1, h2] using hpos k
    · show Matrix.toLin' (shareShear a b c) r a
        < c * (Matrix.toLin' (shareShear a b c) r a + Matrix.toLin' (shareShear a b c) r b)
      rw [ha, hb]
      nlinarith

/-- ★★ **On the open simplex the share of one of two coordinates is uniform**, against any
function of their sum: the part with share below `c` carries `c` times the integral. -/
theorem setLIntegral_simplex_share_lt {a b : Fin M} (hab : a ≠ b) {c : ℝ} (hc0 : 0 < c)
    (hc1 : c ≤ 1) {F : ℝ → ℝ≥0∞} (hF : Measurable F) :
    ∫⁻ r in openSimplexFree ∩ {t : Fin M → ℝ | t a < c * (t a + t b)}, F (r a + r b)
      = ENNReal.ofReal c * ∫⁻ r in (openSimplexFree : Set (Fin M → ℝ)), F (r a + r b) := by
  set T := Matrix.toLin' (shareShear a b c) with hT
  have hTm : Measurable T := T.continuous_of_finiteDimensional.measurable
  have hmap : Measure.map T (volume : Measure (Fin M → ℝ))
      = ENNReal.ofReal c⁻¹ • volume := by
    have h := Real.map_matrix_volume_pi_eq_smul_volume_pi
      (M := shareShear a b c) (by rw [det_shareShear hab]; exact hc0.ne')
    rw [det_shareShear hab, abs_of_pos (inv_pos.2 hc0)] at h
    exact h
  have hG : Measurable fun r : Fin M → ℝ => F (r a + r b) :=
    hF.comp ((measurable_pi_apply a).add (measurable_pi_apply b))
  have hE : MeasurableSet {t : Fin M → ℝ | t a < c * (t a + t b)} :=
    measurableSet_lt (measurable_pi_apply a)
      (measurable_const.mul ((measurable_pi_apply a).add (measurable_pi_apply b)))
  have hSE := measurableSet_openSimplexFree.inter hE
  have hcomp : (fun r => (openSimplexFree ∩ {t : Fin M → ℝ | t a < c * (t a + t b)}).indicator
      (fun r : Fin M → ℝ => F (r a + r b)) (T r))
      = (openSimplexFree : Set (Fin M → ℝ)).indicator fun r => F (r a + r b) := by
    funext r
    have hsumab : T r a + T r b = r a + r b := by
      rw [hT, shareShear_apply hab, shareShear_apply hab]
      simp [hab.symm]
      ring
    by_cases hr : r ∈ openSimplexFree
    · rw [indicator_of_mem ((shareShear_mem_iff hab hc0 hc1 r).2 hr), indicator_of_mem hr,
        hsumab]
    · rw [indicator_of_notMem (fun h => hr ((shareShear_mem_iff hab hc0 hc1 r).1 h)),
        indicator_of_notMem hr]
  have h1 : ∫⁻ r, (openSimplexFree ∩ {t : Fin M → ℝ | t a < c * (t a + t b)}).indicator
      (fun r : Fin M → ℝ => F (r a + r b)) (T r)
      = ENNReal.ofReal c⁻¹ * ∫⁻ r, (openSimplexFree
          ∩ {t : Fin M → ℝ | t a < c * (t a + t b)}).indicator
        (fun r : Fin M → ℝ => F (r a + r b)) r := by
    rw [← lintegral_map (hG.indicator hSE) hTm, hmap, lintegral_smul_measure, smul_eq_mul]
  rw [hcomp, lintegral_indicator measurableSet_openSimplexFree, lintegral_indicator hSE] at h1
  rw [h1, ← mul_assoc, ← ENNReal.ofReal_mul hc0.le, mul_inv_cancel₀ hc0.ne',
    ENNReal.ofReal_one, one_mul]

/-- ★★ **Under `μ_FS` the share of one of two weights of the carrier is uniform**, against any
function of their sum. The two weights are among the first `M`. -/
theorem setLIntegral_fs_share_lt (p₀ : CPN (M + 1)) {a b : Fin M} (hab : a ≠ b) {c : ℝ}
    (hc0 : 0 < c) (hc1 : c ≤ 1) {F : ℝ → ℝ≥0∞} (hF : Measurable F) :
    ∫⁻ x in {x : CPN (M + 1) | momentMap x (Fin.castSucc a)
          < c * (momentMap x (Fin.castSucc a) + momentMap x (Fin.castSucc b))},
        F (momentMap x (Fin.castSucc a) + momentMap x (Fin.castSucc b)) ∂(fsMeasure p₀)
      = ENNReal.ofReal c * ∫⁻ x, F (momentMap x (Fin.castSucc a)
          + momentMap x (Fin.castSucc b)) ∂(fsMeasure p₀) := by
  set free : CPN (M + 1) → Fin M → ℝ := fun x k => momentMap x (Fin.castSucc k) with hfree
  have hfm : Measurable free :=
    measurable_pi_iff.mpr fun k => momentMap_measurable (Fin.castSucc k)
  have hmap : Measure.map free (fsMeasure p₀)
      = (Nat.factorial M : ℝ≥0∞) • volume.restrict openSimplexFree := by
    have h := fs_moment_joint_dirichlet_N p₀
    have hr : (fun p : CPN (M + 1) => ratioN (fun i => momentMap p i)) = free := by
      funext p k
      unfold ratioN
      rw [momentMap_sum_eq_one, div_one]
    rwa [hr] at h
  have hG : Measurable fun r : Fin M → ℝ => F (r a + r b) :=
    hF.comp ((measurable_pi_apply a).add (measurable_pi_apply b))
  have hE : MeasurableSet {t : Fin M → ℝ | t a < c * (t a + t b)} :=
    measurableSet_lt (measurable_pi_apply a)
      (measurable_const.mul ((measurable_pi_apply a).add (measurable_pi_apply b)))
  have hL : ∫⁻ x in free ⁻¹' {t : Fin M → ℝ | t a < c * (t a + t b)},
        F (free x a + free x b) ∂(fsMeasure p₀)
      = (Nat.factorial M : ℝ≥0∞) * ∫⁻ r in openSimplexFree
          ∩ {t : Fin M → ℝ | t a < c * (t a + t b)}, F (r a + r b) := by
    rw [← setLIntegral_map hE hG hfm, hmap, Measure.restrict_smul, lintegral_smul_measure,
      smul_eq_mul, Measure.restrict_restrict hE, inter_comm]
  have hR : ∫⁻ x, F (free x a + free x b) ∂(fsMeasure p₀)
      = (Nat.factorial M : ℝ≥0∞) * ∫⁻ r in (openSimplexFree : Set (Fin M → ℝ)),
          F (r a + r b) := by
    rw [← lintegral_map hG hfm, hmap, lintegral_smul_measure, smul_eq_mul]
  show ∫⁻ x in free ⁻¹' {t : Fin M → ℝ | t a < c * (t a + t b)},
      F (free x a + free x b) ∂(fsMeasure p₀) = _
  rw [hL, setLIntegral_simplex_share_lt hab hc0 hc1 hF]
  show _ = ENNReal.ofReal c * ∫⁻ x, F (free x a + free x b) ∂(fsMeasure p₀)
  rw [hR]
  ring

end Simplex

/-! ### The system with two registers -/

section ThreeQubit

variable {L : ℝ}

/-- The selecting weight is the sum of the weights at the indices `6` and `2`. -/
theorem expectation_regSel_eq (x : CPN (7 + 1)) :
    expectation (bitProj (regYYes \ regNYes)) x = momentMap x 6 + momentMap x 2 := by
  have hm : ∀ i : Fin (7 + 1), i ∈ regYYes \ regNYes ↔ i = 2 ∨ i = 6 := by decide
  rw [expectation_bitProj_eq_sum, Fin.sum_univ_eight]
  simp [hm]
  ring

/-- The part of the selecting weight where the system is `1` is the weight at the index `6`. -/
theorem expectation_sysSel_eq (x : CPN (7 + 1)) :
    expectation (bitProj (sysYes ∩ (regYYes \ regNYes))) x = momentMap x 6 := by
  have hm : ∀ i : Fin (7 + 1), i ∈ sysYes ∩ (regYYes \ regNYes) ↔ i = 6 := by decide
  rw [expectation_bitProj_eq_sum, Fin.sum_univ_eight]
  simp [hm]

/-- The weight on "the system is `1`" is the sum of the weights at the indices `4` to `7`. -/
theorem expectation_sysYes_eq (x : CPN (7 + 1)) :
    expectation (bitProj sysYes) x
      = momentMap x 4 + momentMap x 5 + momentMap x 6 + momentMap x 7 := by
  have hm : ∀ i : Fin (7 + 1), i ∈ sysYes ↔ i = 4 ∨ i = 5 ∨ i = 6 ∨ i = 7 := by decide
  rw [expectation_bitProj_eq_sum, Fin.sum_univ_eight]
  simp [hm]

theorem measurableSet_share_lt (c : ℝ) :
    MeasurableSet {x : CPN (7 + 1) | expectation (bitProj (sysYes ∩ (regYYes \ regNYes))) x
      < c * expectation (bitProj (regYYes \ regNYes)) x} :=
  measurableSet_lt (continuous_expectation _).measurable
    (measurable_const.mul (continuous_expectation _).measurable)

/-- ★★★ **The share of the system's value `1` is uniform among the selected starts.** Among
the starts with `n` records of `Yes` for "`y` holds `1` and `n` holds `0`", those whose carrier
has the part of `⟨Q⟩` where the system is `1` below `c ⟨Q⟩` have `c` times the volume of all of
them, for every `n` and every `0 < c ≤ 1`. -/
theorem volume_allYes_share_lt (hL0 : 0 < L) (hL : L < 1 / 4) (p₀ : CPN (7 + 1)) (n : ℕ)
    {c : ℝ} (hc0 : 0 < c) (hc1 : c ≤ 1) :
    ((fsMeasure p₀).prod (volume : Measure (Fin n → KTorus)))
        (allYesStarts (bitProj (regYYes \ regNYes)) L n
          {x | expectation (bitProj (sysYes ∩ (regYYes \ regNYes))) x
            < c * expectation (bitProj (regYYes \ regNYes)) x})
      = ENNReal.ofReal c * ((fsMeasure p₀).prod (volume : Measure (Fin n → KTorus)))
        (allYesStarts (bitProj (regYYes \ regNYes)) L n univ) := by
  have hF : Measurable fun s : ℝ =>
      (ENNReal.ofReal s * (volume : Measure KTorus) (binaryReady L)) ^ n :=
    (ENNReal.measurable_ofReal.mul_const _).pow_const _
  have key := setLIntegral_fs_share_lt p₀ (a := (6 : Fin 7)) (b := (2 : Fin 7)) (by decide)
    hc0 hc1 hF
  have h6 : Fin.castSucc (6 : Fin 7) = (6 : Fin (7 + 1)) := rfl
  have h2 : Fin.castSucc (2 : Fin 7) = (2 : Fin (7 + 1)) := rfl
  rw [h6, h2] at key
  have hset : {x : CPN (7 + 1) | expectation (bitProj (sysYes ∩ (regYYes \ regNYes))) x
        < c * expectation (bitProj (regYYes \ regNYes)) x}
      = {x | momentMap x 6 < c * (momentMap x 6 + momentMap x 2)} := by
    ext x
    simp only [mem_ofPred_eq, expectation_sysSel_eq, expectation_regSel_eq]
  rw [volume_allYesStarts (bitProj_isHermitian _) (bitProj_mul_self _) hL0 hL p₀ n
      (measurableSet_share_lt c),
    volume_allYesStarts (bitProj_isHermitian _) (bitProj_mul_self _) hL0 hL p₀ n
      MeasurableSet.univ, Measure.restrict_univ, hset]
  simp_rw [expectation_regSel_eq]
  exact key

/-- ★★ **The carriers with `⟨P⟩ < c − δ`**: among the selected starts their volume is at most
`c` times the selected volume plus the volume of the selected starts with `⟨Q⟩ < 1 − δ`. -/
theorem volume_allYes_sysYes_lt_le (hL0 : 0 < L) (hL : L < 1 / 4) (p₀ : CPN (7 + 1)) (n : ℕ)
    {c δ : ℝ} (hc0 : 0 < c) (hc1 : c ≤ 1) (hδ : 0 ≤ δ) :
    ((fsMeasure p₀).prod (volume : Measure (Fin n → KTorus)))
        (allYesStarts (bitProj (regYYes \ regNYes)) L n
          {x | expectation (bitProj sysYes) x < c - δ})
      ≤ ENNReal.ofReal c * ((fsMeasure p₀).prod (volume : Measure (Fin n → KTorus)))
          (allYesStarts (bitProj (regYYes \ regNYes)) L n univ)
        + ((fsMeasure p₀).prod (volume : Measure (Fin n → KTorus)))
          (allYesStarts (bitProj (regYYes \ regNYes)) L n
            {x | expectation (bitProj (regYYes \ regNYes)) x < 1 - δ}) := by
  rw [← volume_allYes_share_lt hL0 hL p₀ n hc0 hc1]
  refine (measure_mono fun s hs => ?_).trans (measure_union_le _ _)
  by_cases hq : expectation (bitProj (regYYes \ regNYes)) s.1 < 1 - δ
  · exact Or.inr ⟨hq, hs.2⟩
  · refine Or.inl ⟨?_, hs.2⟩
    have hp : expectation (bitProj sysYes) s.1 < c - δ := hs.1
    show expectation (bitProj (sysYes ∩ (regYYes \ regNYes))) s.1
      < c * expectation (bitProj (regYYes \ regNYes)) s.1
    rw [expectation_sysSel_eq]
    rw [expectation_sysYes_eq] at hp
    have h4 := momentMap_nonneg s.1 (4 : Fin (7 + 1))
    have h5 := momentMap_nonneg s.1 (5 : Fin (7 + 1))
    have h7 := momentMap_nonneg s.1 (7 : Fin (7 + 1))
    have hq' := not_lt.1 hq
    nlinarith

/-- ★★ **The carriers with `⟨P⟩ < c + δ`**: among the selected starts their volume, plus the
volume of the selected starts with `⟨Q⟩ < 1 − δ`, is at least `c` times the selected volume. -/
theorem le_volume_allYes_sysYes_lt (hL0 : 0 < L) (hL : L < 1 / 4) (p₀ : CPN (7 + 1)) (n : ℕ)
    {c δ : ℝ} (hc0 : 0 < c) (hc1 : c ≤ 1) :
    ENNReal.ofReal c * ((fsMeasure p₀).prod (volume : Measure (Fin n → KTorus)))
        (allYesStarts (bitProj (regYYes \ regNYes)) L n univ)
      ≤ ((fsMeasure p₀).prod (volume : Measure (Fin n → KTorus)))
          (allYesStarts (bitProj (regYYes \ regNYes)) L n
            {x | expectation (bitProj sysYes) x < c + δ})
        + ((fsMeasure p₀).prod (volume : Measure (Fin n → KTorus)))
          (allYesStarts (bitProj (regYYes \ regNYes)) L n
            {x | expectation (bitProj (regYYes \ regNYes)) x < 1 - δ}) := by
  rw [← volume_allYes_share_lt hL0 hL p₀ n hc0 hc1]
  refine (measure_mono fun s hs => ?_).trans (measure_union_le _ _)
  by_cases hq : expectation (bitProj (regYYes \ regNYes)) s.1 < 1 - δ
  · exact Or.inr ⟨hq, hs.2⟩
  · refine Or.inl ⟨?_, hs.2⟩
    have hsh : expectation (bitProj (sysYes ∩ (regYYes \ regNYes))) s.1
      < c * expectation (bitProj (regYYes \ regNYes)) s.1 := hs.1
    show expectation (bitProj sysYes) s.1 < c + δ
    have hq' := not_lt.1 hq
    rw [expectation_sysSel_eq] at hsh
    rw [expectation_regSel_eq] at hsh hq'
    rw [expectation_sysYes_eq]
    have hsum := momentMap_sum_eq_one s.1
    rw [Fin.sum_univ_eight] at hsum
    have h0 := momentMap_nonneg s.1 (0 : Fin (7 + 1))
    have h1 := momentMap_nonneg s.1 (1 : Fin (7 + 1))
    have h3 := momentMap_nonneg s.1 (3 : Fin (7 + 1))
    have h4 := momentMap_nonneg s.1 (4 : Fin (7 + 1))
    have h5 := momentMap_nonneg s.1 (5 : Fin (7 + 1))
    have h7 := momentMap_nonneg s.1 (7 : Fin (7 + 1))
    have hq1 : momentMap s.1 6 + momentMap s.1 2 ≤ 1 := by linarith
    nlinarith

/-- The selected starts have positive volume. -/
theorem volume_allYes_regSel_ne_zero (hL0 : 0 < L) (hL : L < 1 / 4) (p₀ : CPN (7 + 1))
    (n : ℕ) :
    ((fsMeasure p₀).prod (volume : Measure (Fin n → KTorus)))
      (allYesStarts (bitProj (regYYes \ regNYes)) L n univ) ≠ 0 := by
  have hx₀ : expectation (bitProj (regYYes \ regNYes))
      (regRay (p := 0) le_rfl zero_le_one) = 1 := by
    refine le_antisymm (expectation_le_one_of_idempotent (bitProj_isHermitian _)
      (bitProj_mul_self _) _) ?_
    have h := le_expectation_bitProj_sdiff regYYes regNYes (regRay (p := 0) le_rfl zero_le_one)
    rw [expectation_regYYes_regRay (p := 0) le_rfl zero_le_one,
      expectation_regNYes_regRay (p := 0) le_rfl zero_le_one] at h
    linarith
  have hU : IsOpen {x : CPN (7 + 1) | 1 / 2 < expectation (bitProj (regYYes \ regNYes)) x} :=
    isOpen_lt continuous_const (continuous_expectation _)
  have hpos := fsMeasure_pos_of_isOpen p₀ hU
    ⟨_, show (1 : ℝ) / 2 < expectation (bitProj (regYYes \ regNYes))
      (regRay (p := 0) le_rfl zero_le_one) by rw [hx₀]; norm_num⟩
  have hlow := le_volume_allYesStarts (bitProj_isHermitian (regYYes \ regNYes))
    (bitProj_mul_self _) hL0 hL p₀ n hU.measurableSet (a := 1 / 2)
    (fun x hx => le_of_lt (show (1 : ℝ) / 2 < _ from hx))
  have hv : (volume : Measure KTorus) (binaryReady L) ≠ 0 := by
    rw [volume_binaryReady hL0.le (by linarith)]
    simpa using hL0
  have hne : (ENNReal.ofReal (1 / 2) * (volume : Measure KTorus) (binaryReady L)) ^ n
      * fsMeasure p₀ {x | 1 / 2 < expectation (bitProj (regYYes \ regNYes)) x} ≠ 0 :=
    mul_ne_zero (pow_ne_zero _ (mul_ne_zero (by simp) hv)) hpos
  exact fun h0 => hne (le_antisymm
    ((hlow.trans (measure_mono (allYesStarts_mono n (subset_univ _)))).trans h0.le) bot_le)

/-- ★★★ **The law of the measured factor's weight among the selected starts tends to the
uniform law.** For `0 < c < 1`, among the starts with `n` records of `Yes` for "`y` holds `1`
and `n` holds `0`", the fraction whose carrier has `⟨P⟩ < c` tends to `c` as `n` grows, `P` =
"the system is `1`". -/
theorem tendsto_allYes_sysYes_lt_fraction (hL0 : 0 < L) (hL : L < 1 / 4) (p₀ : CPN (7 + 1))
    {c : ℝ} (hc0 : 0 < c) (hc1 : c < 1) :
    Tendsto (fun n : ℕ =>
      ((fsMeasure p₀).prod (volume : Measure (Fin n → KTorus)))
          (allYesStarts (bitProj (regYYes \ regNYes)) L n
            {x | expectation (bitProj sysYes) x < c})
        / ((fsMeasure p₀).prod (volume : Measure (Fin n → KTorus)))
          (allYesStarts (bitProj (regYYes \ regNYes)) L n univ)) atTop
      (𝓝 (ENNReal.ofReal c)) := by
  have hx₀ : expectation (bitProj (regYYes \ regNYes))
      (regRay (p := 0) le_rfl zero_le_one) = 1 := by
    refine le_antisymm (expectation_le_one_of_idempotent (bitProj_isHermitian _)
      (bitProj_mul_self _) _) ?_
    have h := le_expectation_bitProj_sdiff regYYes regNYes (regRay (p := 0) le_rfl zero_le_one)
    rw [expectation_regYYes_regRay (p := 0) le_rfl zero_le_one,
      expectation_regNYes_regRay (p := 0) le_rfl zero_le_one] at h
    linarith
  rw [ENNReal.tendsto_nhds ENNReal.ofReal_ne_top]
  intro ε hε
  -- a real `δ` with `2 δ ≤ ε`, `c + δ ≤ 1` and `0 < c − δ`
  set e : ℝ≥0∞ := min ε 1 with he
  have he0 : 0 < e := lt_min hε one_pos
  have hetop : e ≠ ⊤ := ne_top_of_le_ne_top ENNReal.one_ne_top (min_le_right _ _)
  have her : 0 < e.toReal := ENNReal.toReal_pos he0.ne' hetop
  set δ : ℝ := min (min (1 - c) (c / 2)) (e.toReal / 2) with hδdef
  have hδ0 : 0 < δ := lt_min (lt_min (by linarith) (by linarith)) (by linarith)
  have hδ1 : δ ≤ 1 - c := (min_le_left _ _).trans (min_le_left _ _)
  have hδ2 : δ ≤ c / 2 := (min_le_left _ _).trans (min_le_right _ _)
  have hδ3 : δ ≤ e.toReal / 2 := min_le_right _ _
  have h2δ : ENNReal.ofReal δ + ENNReal.ofReal δ ≤ ε := by
    rw [← ENNReal.ofReal_add hδ0.le hδ0.le]
    calc ENNReal.ofReal (δ + δ) ≤ ENNReal.ofReal e.toReal :=
          ENNReal.ofReal_le_ofReal (by linarith)
      _ = e := ENNReal.ofReal_toReal hetop
      _ ≤ ε := min_le_left _ _
  have hfar := tendsto_allYes_far_fraction (bitProj_isHermitian (regYYes \ regNYes))
    (bitProj_mul_self _) hL0 hL p₀ hδ0 (by linarith) hx₀
  have hev := (ENNReal.tendsto_nhds_zero.1 hfar) (ENNReal.ofReal δ)
    (ENNReal.ofReal_pos.2 hδ0)
  filter_upwards [hev] with n hn
  set S := ((fsMeasure p₀).prod (volume : Measure (Fin n → KTorus)))
    (allYesStarts (bitProj (regYYes \ regNYes)) L n univ) with hS
  have hS0 : S ≠ 0 := volume_allYes_regSel_ne_zero hL0 hL p₀ n
  have hSt : S ≠ ⊤ := measure_ne_top _ _
  constructor
  · -- the lower bound
    have h := le_volume_allYes_sysYes_lt hL0 hL p₀ n (c := c - δ) (δ := δ) (by linarith)
      (by linarith)
    rw [sub_add_cancel] at h
    have h' := ENNReal.div_le_div_right h S
    rw [ENNReal.mul_div_cancel_right hS0 hSt, ENNReal.add_div] at h'
    rw [tsub_le_iff_right]
    calc ENNReal.ofReal c = ENNReal.ofReal (c - δ) + ENNReal.ofReal δ := by
          rw [← ENNReal.ofReal_add (by linarith) hδ0.le, sub_add_cancel]
      _ ≤ _ + ENNReal.ofReal δ + ENNReal.ofReal δ :=
          add_le_add_left (h'.trans (add_le_add_right hn _)) _
      _ ≤ _ + ε := by
          rw [add_assoc]
          exact add_le_add_right h2δ _
  · -- the upper bound
    have h := volume_allYes_sysYes_lt_le hL0 hL p₀ n (c := c + δ) (δ := δ) (by linarith)
      (by linarith) hδ0.le
    rw [add_sub_cancel_right] at h
    have h' := ENNReal.div_le_div_right h S
    rw [ENNReal.add_div, ENNReal.mul_div_cancel_right hS0 hSt] at h'
    calc _ ≤ ENNReal.ofReal (c + δ) + ENNReal.ofReal δ := h'.trans (add_le_add_right hn _)
      _ = ENNReal.ofReal c + (ENNReal.ofReal δ + ENNReal.ofReal δ) := by
          rw [ENNReal.ofReal_add hc0.le hδ0.le, add_assoc]
      _ ≤ ENNReal.ofReal c + ε := add_le_add_right h2δ _

end ThreeQubit

end CSD.RecordLayer

end
