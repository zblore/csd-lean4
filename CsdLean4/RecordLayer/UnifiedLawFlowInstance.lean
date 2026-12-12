/-
Copyright (c) 2026 Zayn Blore. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zayn Blore
-/
module

public import CsdLean4.RecordLayer.UnifiedLawFlow
public import CsdLean4.RecordLayer.UnifiedEmissionReading
public import CsdLean4.SigmaLayer.ActivatedRegime

/-!
# The flow with the squares law, on a two-level mode: a swing and a count, with values

**Category:** 7-SigmaLayer (the record layer). BACKLOG #444, fiftieth brick: an instance of
UD-360's reading, for the rate-law comparison of obligation UO-18. No new assumption.

`isSwing_lawFlow` (UD-360) takes the reading along the ray's orbit as a hypothesis:
`−2⟨B_B⟩ = −a sin(R u)`. Here it is exhibited. The carrier has two levels `μ₀ < μ₁`, the ray is
their equal superposition, and `B_B` is the level swap `(a/2) [[0, i], [−i, 0]]`. Then the
reading is `−a sin((μ₁ − μ₀) u)` at every flow time. The law is the normalised-squares law
`sqLaw x = 2x/(1 + x²)`, which is not the identity, and the thresholds are checked with values.

* `contDiff_sqLaw`, `le_sqLaw`, `sqLaw_le` — the law is `C^∞`, and `x ≤ sqLaw x ≤ 2x` on
  `[0, 1]`;
* `lawProfile_sqLaw_one_bounds` — its profile at amplitude one lies between `1 − c` and
  `2 (1 − c)`;
* `levelMatrix`, `swapRead`, `levelRay` — the two levels, the swap, the equal superposition;
* ★★ `schrodingerHamiltonian_swapRead_orbit` — **the reading**: along the orbit of the levels'
  unitary, `−2⟨swapRead a⟩ = −a sin((μ₁ − μ₀) u)`, exactly, at every `u`;
* ★★★ `isSwing_lawFlow_sqLaw` — **the last pointer of the flow with the squares law is a swing
  at the rate `μ₁ − μ₀`**, up to every `T`, with thresholds `1/4` and `−3/4`;
* ★★★ `lawFlow_sqLaw_count` — **its count**: at every flow time `T ≥ 0` the pointer has a tick
  count `N` with `|2π N − (μ₁ − μ₀) T| ≤ 2π`.

## Exact scope

* **One configuration.** Amplitude `a = 1`, the last profile `((μ₁ − μ₀)/5) · trainF` on its
  fibre `0`, the last pointer starting at `1/30` of a turn, thresholds `1/4` and `−3/4`. The
  profile's strength is tied to the levels' rate.
* **The first pointer sits on a fibre where its profile vanishes** (`hθ`), so the ray moves by
  the levels' unitary alone; `B_A` and `f` are otherwise arbitrary.
* **The law's argument is the swap reading `−2⟨B_B⟩`**, not a difference of the moment map's
  coordinates: `sqRate_two_sub` (UD-359) is not used, and this is not `sqContext`'s cell law.
* **The profile's bounds, not its value.** `lawProfile sqLaw 1` is bounded between the
  identity's profile and twice it; no closed form is given.
* **All times are flow times.** No gate, no messenger, no composite carrier, no moving clock:
  the count is not attached to an arrival. UO-18 is not met.

References: `specs/future-work.md` (records to spacetime); `specs/BACKLOG.md` #444;
`specs/unified-record-spacetime-plan.md` (UA-5, UA-12, UO-18, UD-359, UD-360);
`RecordLayer/UnifiedLawFlow.lean` (`isSwing_lawFlow`); `RecordLayer/UnifiedOddRateLaw.lean`
(`sqLaw`, `lawProfile`); `RecordLayer/UnifiedDiracClockTicks.lean` (`IsSwing`,
`IsSwing.exists_tickCount`, `IsSwing.abs_tickCount_sub_le`);
`SigmaLayer/ActivatedRegime.lean` (`schrodingerUnitary_smul_mk`).
-/

@[expose] public section

noncomputable section

open CSD.CV CSD.LF4 Projectivization MeasureTheory Set
open scoped Topology ContDiff

namespace CSD.RecordLayer

/-! ### The squares law: smoothness and bounds -/

theorem contDiff_sqLaw : ContDiff ℝ ∞ sqLaw :=
  (contDiff_const.mul contDiff_id).div (contDiff_const.add (contDiff_id.pow 2))
    fun x => by positivity

/-- On `[0, 1]` the squares law is at least the identity. -/
theorem le_sqLaw {x : ℝ} (h0 : 0 ≤ x) (h1 : x ≤ 1) : x ≤ sqLaw x := by
  unfold sqLaw
  rw [le_div_iff₀ (by positivity)]
  nlinarith [mul_nonneg h0 (mul_nonneg h0 (sub_nonneg.2 h1)), mul_nonneg h0 h0]

/-- On `[0, ∞)` the squares law is at most twice the identity. -/
theorem sqLaw_le {x : ℝ} (h0 : 0 ≤ x) : sqLaw x ≤ 2 * x := by
  unfold sqLaw
  rw [div_le_iff₀ (by positivity)]
  nlinarith [mul_nonneg h0 (mul_nonneg h0 h0)]

/-- The profile of the squares law at amplitude one lies between the identity's and twice
it. -/
theorem lawProfile_sqLaw_one_bounds {c : ℝ} (h1 : -1 ≤ c) (h2 : c ≤ 1) :
    1 - c ≤ lawProfile sqLaw 1 c ∧ lawProfile sqLaw 1 c ≤ 2 * (1 - c) := by
  have h0 : (0 : ℝ) ≤ Real.arccos c := Real.arccos_nonneg c
  have hs : ∀ u ∈ Icc (0 : ℝ) (Real.arccos c), 0 ≤ Real.sin u := fun u hu =>
    Real.sin_nonneg_of_nonneg_of_le_pi hu.1 (hu.2.trans (Real.arccos_le_pi c))
  have hi : IntervalIntegrable (fun u : ℝ => sqLaw (1 * Real.sin u)) volume 0 (Real.arccos c) :=
    (continuous_sqLaw.comp (continuous_const.mul Real.continuous_sin)).intervalIntegrable _ _
  have hsin : ∫ u in (0 : ℝ)..Real.arccos c, Real.sin u = 1 - c := by
    rw [integral_sin, Real.cos_zero, Real.cos_arccos h1 h2]
  unfold lawProfile lawPhase
  constructor
  · rw [← hsin]
    refine intervalIntegral.integral_mono_on h0
      (Real.continuous_sin.intervalIntegrable _ _) hi fun u hu => ?_
    rw [one_mul]
    exact le_sqLaw (hs u hu) (Real.sin_le_one u)
  · rw [← hsin, ← intervalIntegral.integral_const_mul]
    refine intervalIntegral.integral_mono_on h0 hi
      ((continuous_const.mul Real.continuous_sin).intervalIntegrable _ _) fun u hu => ?_
    rw [one_mul]
    exact sqLaw_le (hs u hu)

/-! ### The two-level mode and its swap reading -/

/-- The two levels `μ₀`, `μ₁`. -/
def levelMatrix (μ₀ μ₁ : ℝ) : Matrix (Fin (1 + 1)) (Fin (1 + 1)) ℂ :=
  Matrix.diagonal fun j => ((![μ₀, μ₁] j : ℝ) : ℂ)

theorem levelMatrix_isHermitian (μ₀ μ₁ : ℝ) : (levelMatrix μ₀ μ₁).IsHermitian := by
  unfold levelMatrix
  rw [Matrix.IsHermitian, Matrix.diagonal_conjTranspose]
  congr 1
  funext j
  simp

/-- The level swap read at amplitude `a`: `(a/2) [[0, i], [−i, 0]]`. -/
def swapRead (a : ℝ) : Matrix (Fin (1 + 1)) (Fin (1 + 1)) ℂ :=
  !![0, Complex.I * ((a / 2 : ℝ) : ℂ); -(Complex.I * ((a / 2 : ℝ) : ℂ)), 0]

/-- The equal superposition of the two levels, as a vector. -/
def levelVec : EuclideanSpace ℂ (Fin (1 + 1)) := WithLp.toLp 2 fun _ => 1

theorem levelVec_ne_zero : levelVec ≠ 0 := fun h => by
  have := congrArg (fun v : EuclideanSpace ℂ (Fin (1 + 1)) => v 0) h
  simp [levelVec] at this

/-- The equal superposition of the two levels, as a ray. -/
def levelRay : CPN (1 + 1) := mk ℂ levelVec levelVec_ne_zero

theorem exp_levelMatrix (μ₀ μ₁ u : ℝ) :
    NormedSpace.exp (u • ((-Complex.I) • levelMatrix μ₀ μ₁))
      = Matrix.diagonal fun j =>
          Complex.exp (-(Complex.I * ((u * ![μ₀, μ₁] j : ℝ) : ℂ))) := by
  unfold levelMatrix
  rw [← Matrix.diagonal_smul, ← Matrix.diagonal_smul, Matrix.exp_diagonal]
  congr 1
  funext j
  rw [Pi.exp_def]
  show NormedSpace.exp (u • ((-Complex.I) • ((![μ₀, μ₁] j : ℝ) : ℂ)))
      = Complex.exp (-(Complex.I * ((u * ![μ₀, μ₁] j : ℝ) : ℂ)))
  rw [← Complex.exp_eq_exp_ℂ, Complex.real_smul, smul_eq_mul]
  congr 1
  push_cast
  ring

theorem exp_neg_I_mul (x : ℝ) :
    Complex.exp (-(Complex.I * (x : ℂ)))
      = (Real.cos x : ℂ) - (Real.sin x : ℂ) * Complex.I := by
  rw [show -(Complex.I * (x : ℂ)) = ((-x : ℝ) : ℂ) * Complex.I by push_cast; ring,
    Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin, Real.cos_neg, Real.sin_neg]
  push_cast
  ring

/-- ★★ **The reading.** Along the orbit of the levels' unitary through the equal superposition,
`−2⟨swapRead a⟩ = −a sin((μ₁ − μ₀) u)`. -/
theorem schrodingerHamiltonian_swapRead_orbit (μ₀ μ₁ a u : ℝ) :
    schrodingerHamiltonian (swapRead a)
        (Matrix.schrodingerUnitary (levelMatrix_isHermitian μ₀ μ₁) u • levelRay)
      = -(a * Real.sin ((μ₁ - μ₀) * u)) := by
  obtain ⟨hw, hn, hU⟩ := SigmaLayer.schrodingerUnitary_smul_mk (levelMatrix_isHermitian μ₀ μ₁) u
    levelVec levelVec_ne_zero
  have hv : ‖levelVec‖ ^ 2 = 2 := by
    rw [EuclideanSpace.norm_sq_eq]
    simp [levelVec]
  unfold schrodingerHamiltonian levelRay
  rw [hU, expectation_mk, hn, hv, exp_levelMatrix]
  have key : (inner ℂ
      (Matrix.toEuclideanLin (Matrix.diagonal fun j : Fin (1 + 1) =>
        Complex.exp (-(Complex.I * ((u * ![μ₀, μ₁] j : ℝ) : ℂ)))) levelVec)
      (Matrix.toEuclideanLin (swapRead a)
        (Matrix.toEuclideanLin (Matrix.diagonal fun j : Fin (1 + 1) =>
          Complex.exp (-(Complex.I * ((u * ![μ₀, μ₁] j : ℝ) : ℂ)))) levelVec))).re
      = a * Real.sin ((μ₁ - μ₀) * u) := by
    rw [show (μ₁ - μ₀) * u = u * μ₁ - u * μ₀ by ring, Real.sin_sub]
    simp only [PiLp.inner_apply, RCLike.inner_apply, Matrix.toLpLin_apply,
      Matrix.mulVec, dotProduct, swapRead, levelVec, Matrix.diagonal_apply, exp_neg_I_mul]
    simp
    simp only [← Complex.ofReal_mul, Complex.cos_ofReal_re, Complex.sin_ofReal_re,
      Complex.cos_ofReal_im, Complex.sin_ofReal_im]
    ring
  rw [key]
  ring

/-! ### The instance -/

variable {f : ℝ → ℝ} {BA : Matrix (Fin (1 + 1)) (Fin (1 + 1)) ℂ}

/-- ★★★ **The last pointer of the flow with the squares law is a swing at the levels' rate.**
Two levels `μ₀ < μ₁` in equal superposition, read on the swap at amplitude one, the first
pointer on a fibre where its profile vanishes, the last profile `((μ₁ − μ₀)/5) · trainF` on its
fibre `0`, the last pointer starting at `1/30` of a turn: the history of `lawFlow` with
`sqLaw` is a swing at the rate `μ₁ − μ₀` with thresholds `1/4` and `−3/4`, up to every `T`. -/
theorem isSwing_lawFlow_sqLaw (hBA : BA.IsHermitian) (hf : Function.Periodic f 1)
    (hc : ContDiff ℝ ∞ f) {θ : KTorus} (hθ : hf.lift θ.2 = 0) {μ₀ μ₁ : ℝ} (hμ : μ₀ < μ₁)
    (T : ℝ) :
    IsSwing {y : EchoSigma 1 | y.2 ∈ readyArc 2} {y : EchoSigma 1 | y.2 ∈ displayArc}
      (fun t => lawFlow (levelMatrix μ₀ μ₁) BA (swapRead 1) contDiff_sqLaw hf
        (scaledTrainF_periodic ((μ₁ - μ₀) / 5)) hc (contDiff_scaledTrainF _) t
        ((levelRay, θ), ((((1 / 30 : ℝ) : CircleFibre)), (0 : AddCircle (1 : ℝ)))))
      (μ₁ - μ₀) (1 / 4) (-3 / 4) T := by
  have hR : 0 < μ₁ - μ₀ := sub_pos.2 hμ
  have hA := levelMatrix_isHermitian μ₀ μ₁
  have hM : coupledMatrix (levelMatrix μ₀ μ₁) BA hf θ.2 = levelMatrix μ₀ μ₁ := by
    simp [coupledMatrix, hθ]
  have hrep : rep (((1 / 30 : ℝ) : CircleFibre)) = 1 / 30 :=
    rep_coe_of_mem_Ioc ⟨by norm_num, by norm_num⟩
  have hz : -(scaledTrainF_periodic ((μ₁ - μ₀) / 5)).deriv_periodic.lift (0 : AddCircle (1 : ℝ))
      / (μ₁ - μ₀) = 1 / 5 := by
    rw [scaledTrainF_deriv_lift_zero]
    field_simp
  obtain ⟨hc1, hc2⟩ := lawProfile_sqLaw_one_bounds (c := 1 / 4) (by norm_num) (by norm_num)
  obtain ⟨hd1, -⟩ := lawProfile_sqLaw_one_bounds (c := -3 / 4) (by norm_num) (by norm_num)
  obtain ⟨-, he2⟩ := lawProfile_sqLaw_one_bounds (c := -1) (by norm_num) (by norm_num)
  refine isSwing_lawFlow hA hBA contDiff_sqLaw sqLaw_neg (a := 1) zero_le_one
    (fun y hy _ => sqLaw_nonneg hy) hf _ hc _ levelRay θ (scaledTrainF_lift_zero _) ?_ hR
    (by norm_num) (by norm_num) (by norm_num) (fun u _ _ => ?_) ?_ ?_ ?_ ?_ ?_ ?_
  · show (scaledTrainF_periodic ((μ₁ - μ₀) / 5)).deriv_periodic.lift (0 : AddCircle (1 : ℝ)) ≤ 0
    rw [scaledTrainF_deriv_lift_zero]
    linarith
  · rw [schrodingerUnitary_congr hM (coupledMatrix_isHermitian hA hBA hf θ.2) hA,
      schrodingerHamiltonian_swapRead_orbit]
  · show 0 < rep (((1 / 30 : ℝ) : CircleFibre))
    rw [hrep]
    norm_num
  · show rep (((1 / 30 : ℝ) : CircleFibre)) ≤ 1 / 6
    rw [hrep]
    norm_num
  · show 1 / 6 < rep (((1 / 30 : ℝ) : CircleFibre))
      + -(scaledTrainF_periodic ((μ₁ - μ₀) / 5)).deriv_periodic.lift (0 : AddCircle (1 : ℝ))
        / (μ₁ - μ₀) * lawProfile sqLaw 1 (1 / 4)
    rw [hrep, hz]
    linarith
  · show rep (((1 / 30 : ℝ) : CircleFibre))
      + -(scaledTrainF_periodic ((μ₁ - μ₀) / 5)).deriv_periodic.lift (0 : AddCircle (1 : ℝ))
        / (μ₁ - μ₀) * lawProfile sqLaw 1 (1 / 4) ≤ 1 / 3
    rw [hrep, hz]
    linarith
  · show 1 / 3 < rep (((1 / 30 : ℝ) : CircleFibre))
      + -(scaledTrainF_periodic ((μ₁ - μ₀) / 5)).deriv_periodic.lift (0 : AddCircle (1 : ℝ))
        / (μ₁ - μ₀) * lawProfile sqLaw 1 (-3 / 4)
    rw [hrep, hz]
    linarith
  · show rep (((1 / 30 : ℝ) : CircleFibre))
      + -(scaledTrainF_periodic ((μ₁ - μ₀) / 5)).deriv_periodic.lift (0 : AddCircle (1 : ℝ))
        / (μ₁ - μ₀) * lawProfile sqLaw 1 (-1) ≤ 5 / 6
    rw [hrep, hz]
    linarith

/-- ★★★ **The count of the flow with the squares law.** In the configuration of
`isSwing_lawFlow_sqLaw`, at every flow time `T ≥ 0` the last pointer has a tick count `N`, and
`|2π N − (μ₁ − μ₀) T| ≤ 2π`. -/
theorem lawFlow_sqLaw_count (hBA : BA.IsHermitian) (hf : Function.Periodic f 1)
    (hc : ContDiff ℝ ∞ f) {θ : KTorus} (hθ : hf.lift θ.2 = 0) {μ₀ μ₁ : ℝ} (hμ : μ₀ < μ₁)
    {T : ℝ} (hT : 0 ≤ T) :
    ∃ N : ℕ,
      IsTickCount {y : EchoSigma 1 | y.2 ∈ readyArc 2} {y : EchoSigma 1 | y.2 ∈ displayArc}
          (fun t => lawFlow (levelMatrix μ₀ μ₁) BA (swapRead 1) contDiff_sqLaw hf
            (scaledTrainF_periodic ((μ₁ - μ₀) / 5)) hc (contDiff_scaledTrainF _) t
            ((levelRay, θ), ((((1 / 30 : ℝ) : CircleFibre)), (0 : AddCircle (1 : ℝ))))) T N
        ∧ |(N : ℝ) * (2 * Real.pi) - (μ₁ - μ₀) * T| ≤ 2 * Real.pi := by
  have h := isSwing_lawFlow_sqLaw hBA hf hc hθ hμ T
  obtain ⟨N, hN⟩ := h.exists_tickCount hT
  exact ⟨N, hN, h.abs_tickCount_sub_le hT hN⟩

end CSD.RecordLayer

end
