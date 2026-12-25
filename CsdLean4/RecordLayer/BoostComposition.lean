/-
Copyright (c) 2026 Zayn Blore. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zayn Blore
-/
module

public import CsdLean4.RecordLayer.RadarTrilateration
public import CsdLean4.RecordLayer.FrameCovariance

/-!
# Boosts along one line compose; three observer groups are consistent within their errors

**Category:** 7-SigmaLayer (the record layer; the geometry half of records→spacetime).
BACKLOG #447, RS10, tasks 11 and 12. No new assumption; kinematics on `ℝ × E`.

The route compares two observer groups by a boost (`two_groups_charts_linear`, UD-346). For a
third group the boosts must compose. Here they do, along one line, and the errors of two
comparisons give the error of the third.

* `one_sub_velAdd_sq` — `1 − w² = (1 − u²)(1 − v²)/(1 + u v)²` for the sum
  `w = velAdd u v = (u + v)/(1 + u v)` of `RecordLayer/FrameCovariance.lean`;
* ★★ `boostGamma_velAdd` — `γ(w) = γ(u) γ(v) (1 + u v)`; `one_le_boostGamma`;
* ★★★ `boostD_boostD` — **the boost at `u` followed by the boost at `v` along the same unit
  vector is the boost at the summed speed**; `boostD_neg_boostD` — the boost back;
* ★★ `norm_boostD_le` — a boost stretches a displacement by at most `γ (1 + |v|)`;
* ★★★ `three_groups_consistent` — **if the boost at `u` carries `A`'s chart point within `η₁`
  of `B`'s and the boost at `v` carries `B`'s within `η₂` of `C`'s, the boost at the summed
  speed carries `A`'s within `γ(v) (1 + |v|) η₁ + η₂` of `C`'s**;
* ★★ `minkowskiSqD_three_groups` — the three groups read one interval.

## Exact scope

* **Kinematics.** The chart points and the bounds `η₁`, `η₂` are hypotheses. From flows the
  library has two groups, at rest and at `3/5` (UD-346, UD-347); a third group's counts are
  not derived, so the three-group statement is not yet applied to a run.
* **One line.** Boosts along different directions do not compose to a boost; that case is not
  treated.
* The norm is that of `ℝ × E`, the larger of the time and the place.

References: `specs/BACKLOG.md` #447; `specs/unified-record-spacetime-plan.md` (UD-346, UD-347,
UD-432); `RecordLayer/LorentzKinematics.lean` (`boostD`, `boostGamma`, `minkowskiSqD_boostD`);
`RecordLayer/RadarTrilateration.lean` (`boostD_zero`); `RecordLayer/FrameCovariance.lean`
(`velAdd`, `abs_velAdd_lt`, `one_add_mul_pos`); `RecordLayer/ReceptionChartLinear.lean`
(`two_groups_charts_linear`); `specs/future-work.md`.
-/

@[expose] public section

noncomputable section

open RealInnerProductSpace

namespace CSD.RecordLayer

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- `1 − w² = (1 − u²)(1 − v²)/(1 + uv)²` for the sum `w` of `u` and `v`. -/
theorem one_sub_velAdd_sq {u v : ℝ} (hu : |u| < 1) (hv : |v| < 1) :
    1 - velAdd u v ^ 2 = (1 - u ^ 2) * (1 - v ^ 2) / (1 + u * v) ^ 2 := by
  have h := (one_add_mul_pos hu hv).ne'
  unfold velAdd
  field_simp
  ring

/-- ★★ **The factor of the sum**: `γ(w) = γ(u) γ(v) (1 + uv)`. -/
theorem boostGamma_velAdd {u v : ℝ} (hu : |u| < 1) (hv : |v| < 1) :
    boostGamma (velAdd u v) = boostGamma u * boostGamma v * (1 + u * v) := by
  have hw := abs_velAdd_lt hu hv
  have h1 := boostGamma_sq_mul hw
  have h2 := boostGamma_sq_mul hu
  have h3 := boostGamma_sq_mul hv
  have hp := one_add_mul_pos hu hv
  have hpos : 0 < boostGamma u * boostGamma v * (1 + u * v) :=
    mul_pos (mul_pos (boostGamma_pos hu) (boostGamma_pos hv)) hp
  have h4 : (boostGamma u * boostGamma v * (1 + u * v)) ^ 2 * (1 - velAdd u v ^ 2) = 1 := by
    rw [one_sub_velAdd_sq hu hv]
    field_simp
    nlinarith [h2, h3]
  have hsq : boostGamma (velAdd u v) ^ 2 = (boostGamma u * boostGamma v * (1 + u * v)) ^ 2 := by
    have h5 : 0 < 1 - velAdd u v ^ 2 := one_sub_sq_pos hw
    have := h1.trans h4.symm
    exact mul_right_cancel₀ h5.ne' this
  exact (sq_eq_sq₀ (boostGamma_pos hw).le hpos.le).1 hsq

theorem one_le_boostGamma {v : ℝ} (hv : |v| < 1) : 1 ≤ boostGamma v := by
  have h1 := boostGamma_sq_mul hv
  have h2 := boostGamma_pos hv
  have h3 := one_sub_sq_pos hv
  by_contra h
  rw [not_le] at h
  have : boostGamma v ^ 2 < 1 := by nlinarith
  nlinarith [sq_nonneg v]

/-- ★★★ **Two boosts along one line compose to the boost at the summed speed.** -/
theorem boostD_boostD {n : E} (hn : ‖n‖ = 1) {u v : ℝ} (hu : |u| < 1) (hv : |v| < 1)
    (e : ℝ × E) : boostD n v (boostD n u e) = boostD n (velAdd u v) e := by
  have hγ := boostGamma_velAdd hu hv
  have hp := (one_add_mul_pos hu hv).ne'
  have hnn : ⟪n, n⟫ = 1 := by rw [real_inner_self_eq_norm_sq, hn, one_pow]
  have hw : velAdd u v * (1 + u * v) = u + v := by
    unfold velAdd
    field_simp
  have hin : ⟪n, (boostD n u e).2⟫ = boostGamma u * (⟪n, e.2⟫ - u * e.1) := by
    simp only [boostD, inner_add_right, real_inner_smul_right, hnn]
    ring
  refine Prod.ext ?_ ?_
  · show boostGamma v * ((boostD n u e).1 - v * ⟪n, (boostD n u e).2⟫)
      = boostGamma (velAdd u v) * (e.1 - velAdd u v * ⟪n, e.2⟫)
    rw [hin, hγ]
    simp only [boostD]
    linear_combination (boostGamma u * boostGamma v * ⟪n, e.2⟫) * hw
  · show (boostD n u e).2 + ((boostGamma v - 1) * ⟪n, (boostD n u e).2⟫
        - boostGamma v * v * (boostD n u e).1) • n
      = e.2 + ((boostGamma (velAdd u v) - 1) * ⟪n, e.2⟫
        - boostGamma (velAdd u v) * velAdd u v * e.1) • n
    rw [hin, hγ]
    simp only [boostD]
    rw [add_assoc, ← add_smul]
    congr 2
    linear_combination (boostGamma u * boostGamma v * e.1) * hw

/-- **A boost and the boost back.** -/
theorem boostD_neg_boostD {n : E} (hn : ‖n‖ = 1) {v : ℝ} (hv : |v| < 1) (e : ℝ × E) :
    boostD n (-v) (boostD n v e) = e := by
  rw [boostD_boostD hn hv (by rwa [abs_neg])]
  have : velAdd v (-v) = 0 := by simp [velAdd]
  rw [this, boostD_zero]

/-- ★★ **A boost stretches a displacement by at most `γ (1 + |v|)`**, in the norm of
`ℝ × E`. -/
theorem norm_boostD_le {n : E} (hn : ‖n‖ = 1) {v : ℝ} (hv : |v| < 1) (e : ℝ × E) :
    ‖boostD n v e‖ ≤ boostGamma v * (1 + |v|) * ‖e‖ := by
  have hγ := boostGamma_pos hv
  have hγ1 := one_le_boostGamma hv
  have h1 : ‖e.1‖ ≤ ‖e‖ := norm_fst_le e
  have h2 : ‖e.2‖ ≤ ‖e‖ := norm_snd_le e
  have ha : |⟪n, e.2⟫| ≤ ‖e.2‖ := by
    have := abs_real_inner_le_norm n e.2
    rwa [hn, one_mul] at this
  have hv0 := abs_nonneg v
  rw [Real.norm_eq_abs] at h1
  refine max_le ?_ ?_
  · show ‖boostGamma v * (e.1 - v * ⟪n, e.2⟫)‖ ≤ _
    rw [Real.norm_eq_abs, abs_mul, abs_of_pos hγ, mul_assoc]
    refine mul_le_mul_of_nonneg_left ?_ hγ.le
    calc |e.1 - v * ⟪n, e.2⟫| ≤ |e.1| + |v * ⟪n, e.2⟫| := abs_sub _ _
      _ = |e.1| + |v| * |⟪n, e.2⟫| := by rw [abs_mul]
      _ ≤ ‖e‖ + |v| * ‖e‖ := add_le_add h1 (mul_le_mul_of_nonneg_left (ha.trans h2) hv0)
      _ = (1 + |v|) * ‖e‖ := by ring
  · show ‖e.2 + ((boostGamma v - 1) * ⟪n, e.2⟫ - boostGamma v * v * e.1) • n‖ ≤ _
    refine (norm_add_le _ _).trans ?_
    rw [norm_smul, hn, mul_one, Real.norm_eq_abs]
    have h3 : |(boostGamma v - 1) * ⟪n, e.2⟫ - boostGamma v * v * e.1|
        ≤ (boostGamma v - 1) * ‖e‖ + boostGamma v * |v| * ‖e‖ := by
      refine (abs_sub _ _).trans (add_le_add ?_ ?_)
      · rw [abs_mul, abs_of_nonneg (by linarith : 0 ≤ boostGamma v - 1)]
        exact mul_le_mul_of_nonneg_left (ha.trans h2) (by linarith)
      · rw [abs_mul, abs_mul, abs_of_pos hγ]
        exact mul_le_mul_of_nonneg_left h1 (by positivity)
    nlinarith [h2, h3]

/-- ★★★ **Three observer groups are consistent within their errors.** Groups `A`, `B`, `C`
moving along one line, `B` at `u` relative to `A` and `C` at `v` relative to `B`. If the boost
at `u` carries `A`'s chart point of an event within `η₁` of `B`'s, and the boost at `v` carries
`B`'s within `η₂` of `C`'s, then the boost at the summed speed carries `A`'s within
`γ(v) (1 + |v|) η₁ + η₂` of `C`'s. -/
theorem three_groups_consistent {n : E} (hn : ‖n‖ = 1) {u v : ℝ} (hu : |u| < 1) (hv : |v| < 1)
    {eA eB eC : ℝ × E} {η₁ η₂ : ℝ} (h1 : ‖boostD n u eA - eB‖ ≤ η₁)
    (h2 : ‖boostD n v eB - eC‖ ≤ η₂) :
    ‖boostD n (velAdd u v) eA - eC‖ ≤ boostGamma v * (1 + |v|) * η₁ + η₂ := by
  have e : boostD n (velAdd u v) eA - eC
      = boostD n v (boostD n u eA - eB) + (boostD n v eB - eC) := by
    rw [boostD_sub, boostD_boostD hn hu hv]
    abel
  rw [e]
  refine (norm_add_le _ _).trans (add_le_add ((norm_boostD_le hn hv _).trans ?_) h2)
  exact mul_le_mul_of_nonneg_left h1
    (mul_nonneg (boostGamma_pos hv).le (by positivity))

/-- ★★ **The three groups read one interval**: the Minkowski square of a displacement is the
same in `A`'s chart, in `B`'s and in `C`'s, for exact boosts. -/
theorem minkowskiSqD_three_groups {n : E} (hn : ‖n‖ = 1) {u v : ℝ} (hu : |u| < 1)
    (hv : |v| < 1) (e : ℝ × E) :
    minkowskiSqD (boostD n u e) = minkowskiSqD e
      ∧ minkowskiSqD (boostD n (velAdd u v) e) = minkowskiSqD e := by
  refine ⟨minkowskiSqD_boostD hn hu e, ?_⟩
  rw [← boostD_boostD hn hu hv, minkowskiSqD_boostD hn hv, minkowskiSqD_boostD hn hu]

end CSD.RecordLayer

end
