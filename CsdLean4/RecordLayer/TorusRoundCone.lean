/-
Copyright (c) 2026 Zayn Blore. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zayn Blore
-/
module

public import CsdLean4.RecordLayer.UniversalRecordSpeed

/-!
# The cone on the torus is round

**Category:** 7-SigmaLayer (the record layer). BACKLOG #447, RS6 ("The limiting speed of
physical information"), Task D (multiple spatial directions); obligation UO-32, the upper half
in every direction; node N4 and item F1 of `specs/operational-spacetime-architecture.md`. No
new assumption.

`RecordLayer/UniversalRecordSpeed.lean` bounds the weighted propagator on the torus by adding
the axes' rates: `2|J| Σ_i sinh(λ a_i)`. That is the cube. It is not the best the argument
gives. For a weight that is a sum of functions of the single coordinates, the Hermitian part of
the weighted generator is `Σ_i B_i ⊗ α_i` with `B_i` acting on the coordinate `i` alone: the
`B_i` commute and the `α_i` anticommute, so the summands anticommute and their squares add.
The rate is `2|J| √(Σ_i sinh²(λ a_i))`, and for a weight `Σ_i n_i · dist(x_i)` with
`Σ_i n_i² ≤ 1` it is the chain's `2|J| sinh λ`.

* `shiftM`, `shiftM_mul`, `shiftM_mul_diagonal`, `diag_shift_mul`, `diag_shift_comm` — shifts
  of the torus and diagonal matrices;
* `stepV`, `stepSign`, `axisC`, `axisB`, `AxisSep` — the two steps along an axis, the factor of
  each, the matrix `B_i`, and a weight whose changes along one axis do not depend on the other
  coordinates;
* `axisB_comm` — for such a weight the `B_i` commute;
* ★★ `torus_weighted_symm_eq_kronecker` — the Hermitian part is `Σ_i B_i ⊗ α_i`;
* ★★ `norm_sum_sq_le_of_anticomm` — for pairwise anticommuting matrices with a Hermitian sum,
  `‖Σ_i K_i‖² ≤ Σ_i ‖K_i‖²`;
* ★★★ `norm_weighted_torus_propagator_le_sqrt` — **the weighted propagator, with the rates
  added in squares**: `‖e^{λ w} e^{−itH} e^{−λ w}‖ ≤ exp(2|J| √(Σ_i sinh²(λ a_i)) t)`;
* `sinh_mul_le` — `sinh(θ x) ≤ θ sinh x` for `0 ≤ θ ≤ 1`, `x ≥ 0`;
* `coordWeight`, `axisLip_coordWeight`, `axisSep_coordWeight` — the weight `Σ_i n_i · dist(x_i)`;
* ★★★ `norm_torus_propagator_apply_le_dir` — **the chain's rate in every direction.** For
  every `n` with `n_i ≥ 0` and `Σ_i n_i² ≤ 1`, `λ ≥ 0`, `t ≥ 0`, the amplitude between two
  indices is at most `exp(−λ Σ_i n_i (dist(q_i) − dist(p_i)) + 2|J| sinh(λ) t)`.

## What this says

* **One speed in every direction, for the upper half.** Where the ring distances are the
  coordinates' sizes, `Σ_i n_i (dist(q_i) − dist(p_i))` is the component of the displacement
  along `n`. So for every direction the amplitude is exponentially small once that component
  exceeds `2|J| (sinh λ/λ) t`: outside every ball of radius above `2|J| t` in the Euclidean
  length. The cube of `UniversalRecordSpeed.lean` is not attained off the axes.
* **It agrees with the band.** The messengers of the torus family move within
  `148/(10⁷ k²)` of `2J` in the four directions `(3,0,0)`, `(0,3,0)`, `(0,0,3)`, `(2,2,1)`,
  each of Euclidean length `3` (`abs_groupVelD_fam_sub_le`): the same speed along an axis and
  off it, and it is the radius of this cone.

## Exact scope

* **Directions with non-negative components.** The weight uses the ring distance of each
  coordinate from `0`, which grows in both senses of the axis, so a direction with a negative
  component is covered by the reflected one; the statement is for `n_i ≥ 0`.
* **Upper bounds.** Nothing arrives by these theorems.
* **Any Clifford family and rest energy**; the clocks `deviceHamD` are not covered.
* **Periodic boundaries** enter through the ring distance, as on the chain.

References: `specs/BACKLOG.md` #447 (RS6); `specs/unified-record-spacetime-plan.md` (§9.7,
UO-32, UA-8, UD-207, UD-375, UD-379); `specs/operational-spacetime-architecture.md` (N4, F1);
`RecordLayer/UniversalRecordSpeed.lean` (`torus_weighted_symm_eq`, `norm_weighted_exp_le`,
`hopV`, `AxisLip`); `RecordLayer/SharpDiracCone.lean` (`ringDist0`, `edgeLip_ringDist0`);
`CV/DiracLatticeD.lean` (`latticeDiracHam`, `IsCliffordFamily`); `specs/future-work.md`.
-/

@[expose] public section

noncomputable section

open CSD.CV CSD.LF4 Matrix.UnitaryGroup MeasureTheory NormedSpace Set
open scoped Matrix Matrix.Norms.L2Operator
open scoped Topology Kronecker

namespace CSD.RecordLayer

/-! ### Anticommuting matrices -/

section Anticomm

variable {ι n : Type*} [Fintype ι] [Fintype n] [DecidableEq n]

/-- ★★ **Squares add for anticommuting matrices.** If the `K i` anticommute pairwise and their
sum is Hermitian, `‖Σ_i K_i‖² ≤ Σ_i ‖K_i‖²`. -/
theorem norm_sum_sq_le_of_anticomm (K : ι → Matrix n n ℂ) (hH : (∑ i, K i)ᴴ = ∑ i, K i)
    (hac : ∀ i j, i ≠ j → K i * K j + K j * K i = 0) :
    ‖∑ i, K i‖ ^ 2 ≤ ∑ i, ‖K i‖ ^ 2 := by
  have hsq : (∑ i, K i) * (∑ i, K i) = ∑ i, K i * K i := by
    rw [Finset.sum_mul_sum]
    have h2 : (∑ i, ∑ j, K i * K j) + (∑ i, ∑ j, K i * K j)
        = (∑ i, K i * K i) + (∑ i, K i * K i) := by
      nth_rewrite 2 [Finset.sum_comm]
      rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [← Finset.sum_add_distrib, Finset.sum_eq_single i]
      · intro j _ hj
        exact hac i j (Ne.symm hj)
      · intro hi
        exact absurd (Finset.mem_univ i) hi
    have h3 : (2 : ℂ) • (∑ i, ∑ j, K i * K j) = (2 : ℂ) • ∑ i, K i * K i := by
      rw [two_smul, two_smul, h2]
    exact smul_right_injective _ (two_ne_zero : (2 : ℂ) ≠ 0) h3
  have e : ‖∑ i, K i‖ ^ 2 = ‖(∑ i, K i) * (∑ i, K i)‖ := by
    rw [pow_two, ← Matrix.l2_opNorm_conjTranspose_mul_self, hH]
  rw [e, hsq]
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun i _ => ?_)
  rw [pow_two]
  exact norm_mul_le _ _

end Anticomm

/-! ### Shifts of the torus -/

section Shift

variable {ι : Type*} [Fintype ι] [DecidableEq ι] {L : ℕ} [NeZero L]

/-- **The shift of the torus by the lattice vector `v`.** -/
def shiftM (v : ι → ZMod L) : Matrix (ι → ZMod L) (ι → ZMod L) ℂ := Matrix.of fun x y =>
  if y = x + v then 1 else 0

theorem shiftM_mul (u v : ι → ZMod L) : shiftM u * shiftM v = shiftM (u + v) := by
  ext x z
  rw [Matrix.mul_apply]
  simp only [shiftM, Matrix.of_apply]
  rw [Finset.sum_eq_single (x + u)]
  · simp [add_assoc]
  · intro y _ hy
    simp [hy]
  · simp

theorem shiftM_mul_diagonal (v : ι → ZMod L) (f : (ι → ZMod L) → ℂ) :
    shiftM v * Matrix.diagonal f = Matrix.diagonal (fun x => f (x + v)) * shiftM v := by
  ext x z
  rw [Matrix.mul_diagonal, Matrix.diagonal_mul]
  simp only [shiftM, Matrix.of_apply]
  split_ifs with h
  · rw [h, one_mul, mul_one]
  · rw [zero_mul, mul_zero]

/-- A diagonal times a shift, twice. -/
theorem diag_shift_mul (f g : (ι → ZMod L) → ℂ) (u v : ι → ZMod L) :
    (Matrix.diagonal f * shiftM u) * (Matrix.diagonal g * shiftM v)
      = Matrix.diagonal (fun x => f x * g (x + u)) * shiftM (u + v) := by
  rw [Matrix.mul_assoc, ← Matrix.mul_assoc (shiftM u), shiftM_mul_diagonal, Matrix.mul_assoc,
    shiftM_mul, ← Matrix.mul_assoc, Matrix.diagonal_mul_diagonal]

/-- Two such products commute when each diagonal is unchanged by the other's shift. -/
theorem diag_shift_comm {f g : (ι → ZMod L) → ℂ} {u v : ι → ZMod L}
    (hg : ∀ x, g (x + u) = g x) (hf : ∀ x, f (x + v) = f x) :
    (Matrix.diagonal f * shiftM u) * (Matrix.diagonal g * shiftM v)
      = (Matrix.diagonal g * shiftM v) * (Matrix.diagonal f * shiftM u) := by
  rw [diag_shift_mul, diag_shift_mul, add_comm v u]
  congr 2
  funext x
  rw [hg, hf, mul_comm]

/-- The two steps along the axis `i`. -/
def stepV (i : ι) (s : Bool) : ι → ZMod L := if s then Pi.single i 1 else -Pi.single i 1

/-- The factor of each step. -/
def stepSign (s : Bool) : ℝ := if s then -2 else 2

/-- The diagonal factor of the step `s` along the axis `i`. -/
def axisC (J : ℝ) (w : (ι → ZMod L) → ℝ) (lam : ℝ) (i : ι) (s : Bool) :
    (ι → ZMod L) → ℂ := fun x =>
  ((stepSign s * J * Real.sinh (lam * (w x - w (x + stepV i s))) : ℝ) : ℂ)

/-- **The site part of the Hermitian part along the axis `i`.** -/
def axisB (J : ℝ) (w : (ι → ZMod L) → ℝ) (lam : ℝ) (i : ι) :
    Matrix (ι → ZMod L) (ι → ZMod L) ℂ :=
  Matrix.diagonal (axisC J w lam i true) * shiftM (stepV i true)
    + Matrix.diagonal (axisC J w lam i false) * shiftM (stepV i false)

/-- **A weight whose changes along one axis do not depend on the other coordinates.** -/
def AxisSep (w : (ι → ZMod L) → ℝ) : Prop :=
  ∀ i j, i ≠ j → ∀ (s s' : Bool) (x : ι → ZMod L),
    w (x + stepV j s') - w (x + stepV j s' + stepV i s) = w x - w (x + stepV i s)

omit [Fintype ι] [NeZero L] in
theorem axisC_shift {w : (ι → ZMod L) → ℝ} (hw : AxisSep w) (J lam : ℝ) {i j : ι}
    (hij : i ≠ j) (s s' : Bool) (x : ι → ZMod L) :
    axisC J w lam i s (x + stepV j s') = axisC J w lam i s x := by
  unfold axisC
  rw [hw i j hij s s' x]

/-- For such a weight the site parts along two different axes commute. -/
theorem axisB_comm {w : (ι → ZMod L) → ℝ} (hw : AxisSep w) (J lam : ℝ) {i j : ι}
    (hij : i ≠ j) : axisB J w lam i * axisB J w lam j = axisB J w lam j * axisB J w lam i := by
  have h : ∀ s s' : Bool,
      (Matrix.diagonal (axisC J w lam i s) * shiftM (stepV i s))
          * (Matrix.diagonal (axisC J w lam j s') * shiftM (stepV j s'))
        = (Matrix.diagonal (axisC J w lam j s') * shiftM (stepV j s'))
          * (Matrix.diagonal (axisC J w lam i s) * shiftM (stepV i s)) := fun s s' =>
    diag_shift_comm (fun x => axisC_shift hw J lam (Ne.symm hij) s' s x)
      (fun x => axisC_shift hw J lam hij s s' x)
  unfold axisB
  rw [add_mul, mul_add, mul_add, add_mul, mul_add, mul_add, h true true, h true false,
    h false true, h false false]
  abel

end Shift

/-! ### The Hermitian part as a sum of anticommuting terms -/

section Round

variable {ι S : Type*} [Fintype ι] [DecidableEq ι] [Fintype S] [DecidableEq S] {L : ℕ}
  [NeZero L] {α : ι → Matrix S S ℂ} {β : Matrix S S ℂ}

theorem diag_mul_hopV_eq_kronecker (c : (ι → ZMod L) → ℂ) (v : ι → ZMod L)
    (A : Matrix S S ℂ) :
    Matrix.diagonal (fun p : (ι → ZMod L) × S => c p.1) * hopV v A
      = (Matrix.diagonal c * shiftM v) ⊗ₖ A := by
  ext p q
  simp only [Matrix.diagonal_mul, hopV, Matrix.of_apply, Matrix.kroneckerMap_apply, shiftM]
  split_ifs <;> simp

/-- ★★ **The Hermitian part of the weighted generator on the torus is `Σ_i B_i ⊗ α_i`.** -/
theorem torus_weighted_symm_eq_kronecker (h : IsCliffordFamily α β) (J μ : ℝ)
    (w : (ι → ZMod L) → ℝ) (lam : ℝ) :
    (expW Prod.fst w lam * ((-Complex.I) • latticeDiracHam (L := L) α β J μ)
          * expW Prod.fst w (-lam))ᴴ
        + expW Prod.fst w lam * ((-Complex.I) • latticeDiracHam (L := L) α β J μ)
          * expW Prod.fst w (-lam)
      = ∑ i, axisB J w lam i ⊗ₖ α i := by
  rw [torus_weighted_symm_eq h J μ w lam]
  refine Finset.sum_congr rfl fun i _ => ?_
  unfold axisB
  rw [Matrix.add_kronecker, ← diag_mul_hopV_eq_kronecker, ← diag_mul_hopV_eq_kronecker]
  simp [axisC, stepV, stepSign]

/-- The term of one axis has norm at most `4|J| sinh(λ a_i)`. -/
theorem norm_axisB_kronecker_le (h : IsCliffordFamily α β) (J : ℝ) {w : (ι → ZMod L) → ℝ}
    {a : ι → ℝ} (hw : AxisLip w a) {lam : ℝ} (hlam : 0 ≤ lam) (i : ι) :
    ‖axisB J w lam i ⊗ₖ α i‖ ≤ 4 * |J| * Real.sinh (lam * a i) := by
  have ha0 : 0 ≤ a i := (abs_nonneg _).trans (hw i (fun _ => 0))
  have hs0 : 0 ≤ Real.sinh (lam * a i) := Real.sinh_nonneg_iff.2 (mul_nonneg hlam ha0)
  have hU : (α i)ᴴ * α i = 1 := by rw [(h.isHermitian_α i).eq, h.α_mul_self i]
  have hstep : ∀ (s : Bool) (x : ι → ZMod L), |w x - w (x + stepV i s)| ≤ a i := fun s x => by
    cases s
    · have hh := hw i (x + -Pi.single i 1)
      rw [neg_add_cancel_right] at hh
      simpa [stepV] using hh
    · have hh := hw i x
      rw [abs_sub_comm] at hh
      simpa [stepV] using hh
  have hsg : ∀ s : Bool, |stepSign s| = 2 := fun s => by cases s <;> simp [stepSign]
  have hd : ∀ s : Bool,
      ‖Matrix.diagonal (fun p : (ι → ZMod L) × S => axisC J w lam i s p.1)
          * hopV (stepV i s) (α i)‖ ≤ 2 * |J| * Real.sinh (lam * a i) := fun s => by
    refine (norm_mul_le _ _).trans ?_
    have h1 : ‖Matrix.diagonal (fun p : (ι → ZMod L) × S => axisC J w lam i s p.1)‖
        ≤ 2 * |J| * Real.sinh (lam * a i) :=
      Matrix.l2_opNorm_diagonal_le _ (by positivity) fun p => by
        rw [axisC, Complex.norm_real, Real.norm_eq_abs, abs_mul, abs_mul, hsg]
        refine mul_le_mul_of_nonneg_left ?_ (by positivity)
        rw [Real.abs_sinh]
        refine Real.sinh_le_sinh.2 ?_
        rw [abs_mul, abs_of_nonneg hlam]
        exact mul_le_mul_of_nonneg_left (hstep s p.1) hlam
    calc ‖Matrix.diagonal (fun p : (ι → ZMod L) × S => axisC J w lam i s p.1)‖
          * ‖hopV (stepV i s) (α i)‖
        ≤ 2 * |J| * Real.sinh (lam * a i) * 1 :=
          mul_le_mul h1 (norm_hopV_le_one _ hU) (norm_nonneg _) (by positivity)
      _ = 2 * |J| * Real.sinh (lam * a i) := mul_one _
  unfold axisB
  rw [Matrix.add_kronecker, ← diag_mul_hopV_eq_kronecker, ← diag_mul_hopV_eq_kronecker]
  refine (norm_add_le _ _).trans ?_
  linarith [hd true, hd false]

/-- The Hermitian part has norm at most `4|J| √(Σ_i sinh²(λ a_i))`. -/
theorem norm_torus_weighted_symm_le_sqrt (h : IsCliffordFamily α β) (J μ : ℝ)
    {w : (ι → ZMod L) → ℝ} {a : ι → ℝ} (hw : AxisLip w a) (hsep : AxisSep w) {lam : ℝ}
    (hlam : 0 ≤ lam) :
    ‖(expW Prod.fst w lam * ((-Complex.I) • latticeDiracHam (L := L) α β J μ)
          * expW Prod.fst w (-lam))ᴴ
        + expW Prod.fst w lam * ((-Complex.I) • latticeDiracHam (L := L) α β J μ)
          * expW Prod.fst w (-lam)‖
      ≤ 2 * (2 * |J| * Real.sqrt (∑ i, Real.sinh (lam * a i) ^ 2)) := by
  have hH : (∑ i, axisB J w lam i ⊗ₖ α i)ᴴ = ∑ i, axisB J w lam i ⊗ₖ α i := by
    rw [← torus_weighted_symm_eq_kronecker h J μ w lam, Matrix.conjTranspose_add,
      Matrix.conjTranspose_conjTranspose, add_comm]
  have hsq := norm_sum_sq_le_of_anticomm (fun i => axisB J w lam i ⊗ₖ α i) hH
    fun i j hij => by
      rw [← Matrix.mul_kronecker_mul, ← Matrix.mul_kronecker_mul, axisB_comm hsep J lam hij,
        ← Matrix.kronecker_add, h.α_anticomm i j hij, Matrix.kronecker_zero]
  rw [torus_weighted_symm_eq_kronecker h J μ w lam]
  have hS0 : 0 ≤ ∑ i, Real.sinh (lam * a i) ^ 2 := Finset.sum_nonneg fun i _ => sq_nonneg _
  have hle : ∑ i, ‖axisB J w lam i ⊗ₖ α i‖ ^ 2
      ≤ (4 * |J|) ^ 2 * ∑ i, Real.sinh (lam * a i) ^ 2 := by
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun i _ => ?_
    have h1 := norm_axisB_kronecker_le h J hw hlam i
    have h2 := pow_le_pow_left₀ (norm_nonneg _) h1 2
    rwa [mul_pow] at h2
  have e : (2 * (2 * |J| * Real.sqrt (∑ i, Real.sinh (lam * a i) ^ 2))) ^ 2
      = (4 * |J|) ^ 2 * ∑ i, Real.sinh (lam * a i) ^ 2 := by
    rw [show 2 * (2 * |J| * Real.sqrt (∑ i, Real.sinh (lam * a i) ^ 2))
      = 4 * |J| * Real.sqrt (∑ i, Real.sinh (lam * a i) ^ 2) by ring, mul_pow,
      Real.sq_sqrt hS0]
  refine (pow_le_pow_iff_left₀ (norm_nonneg _) (by positivity) two_ne_zero).1 ?_
  rw [e]
  exact hsq.trans hle

variable [Nonempty S]

/-- ★★★ **The weighted propagator on the torus, with the axes' rates added in squares.** For
a weight that changes by at most `a i` along the axis `i` and whose changes along one axis do
not depend on the other coordinates:
`‖e^{λ w} e^{−itH} e^{−λ w}‖ ≤ exp(2|J| √(Σ_i sinh²(λ a_i)) t)`. -/
theorem norm_weighted_torus_propagator_le_sqrt (h : IsCliffordFamily α β) (J μ : ℝ)
    {w : (ι → ZMod L) → ℝ} {a : ι → ℝ} (hw : AxisLip w a) (hsep : AxisSep w) {lam : ℝ}
    (hlam : 0 ≤ lam) {t : ℝ} (ht : 0 ≤ t) :
    ‖expW Prod.fst w lam * exp (t • ((-Complex.I) • latticeDiracHam (L := L) α β J μ))
        * expW Prod.fst w (-lam)‖
      ≤ Real.exp (2 * |J| * Real.sqrt (∑ i, Real.sinh (lam * a i) ^ 2) * t) :=
  norm_weighted_exp_le Prod.fst w _ (norm_torus_weighted_symm_le_sqrt h J μ hw hsep hlam) ht

end Round

/-! ### Every direction -/

/-- `sinh(θ x) ≤ θ sinh x` for `0 ≤ θ ≤ 1` and `x ≥ 0`. -/
theorem sinh_mul_le {θ x : ℝ} (hθ0 : 0 ≤ θ) (hθ1 : θ ≤ 1) (hx : 0 ≤ x) :
    Real.sinh (θ * x) ≤ θ * Real.sinh x := by
  have hd : ∀ y : ℝ, HasDerivAt (fun y : ℝ => θ * Real.sinh y - Real.sinh (θ * y))
      (θ * Real.cosh y - Real.cosh (θ * y) * θ) y := fun y => by
    have h1 := (Real.hasDerivAt_sinh y).const_mul θ
    have h2 : HasDerivAt (fun y : ℝ => Real.sinh (θ * y)) (Real.cosh (θ * y) * θ) y := by
      have h3 : HasDerivAt (fun y : ℝ => θ * y) θ y := by
        simpa using (hasDerivAt_id y).const_mul θ
      exact (Real.hasDerivAt_sinh (θ * y)).comp y h3
    exact h1.sub h2
  have hmono : MonotoneOn (fun y : ℝ => θ * Real.sinh y - Real.sinh (θ * y)) (Set.Ici 0) :=
    monotoneOn_of_deriv_nonneg (convex_Ici 0)
      (fun y _ => (hd y).continuousAt.continuousWithinAt)
      (fun y _ => (hd y).differentiableAt.differentiableWithinAt) fun y hy => by
        rw [interior_Ici] at hy
        rw [(hd y).deriv]
        have hy0 : (0 : ℝ) ≤ y := (Set.mem_Ioi.1 hy).le
        have hc : Real.cosh (θ * y) ≤ Real.cosh y := by
          rw [Real.cosh_le_cosh, abs_of_nonneg (mul_nonneg hθ0 hy0), abs_of_nonneg hy0]
          nlinarith
        nlinarith
  have h := hmono (Set.mem_Ici.2 le_rfl) (Set.mem_Ici.2 hx) hx
  simp only [Real.sinh_zero, mul_zero, sub_zero] at h
  linarith

section Direction

variable {ι S : Type*} [Fintype ι] [DecidableEq ι] [Fintype S] [DecidableEq S] {L : ℕ}
  [NeZero L] {α : ι → Matrix S S ℂ} {β : Matrix S S ℂ}

/-- **The weight along a direction `n`**: `Σ_i n_i · dist(x_i)`, `dist` the ring distance of a
coordinate from `0`. -/
def coordWeight (L : ℕ) (n : ι → ℝ) (x : ι → ZMod L) : ℝ :=
  ∑ l, n l * ringDist0 L (x l)

omit [NeZero L] in
theorem coordWeight_add_single (n : ι → ℝ) (i : ι) (u : ZMod L) (x : ι → ZMod L) :
    coordWeight L n (x + Pi.single i u) - coordWeight L n x
      = n i * (ringDist0 L (x i + u) - ringDist0 L (x i)) := by
  unfold coordWeight
  rw [← Finset.sum_sub_distrib, Finset.sum_eq_single i]
  · rw [Pi.add_apply, Pi.single_eq_same]
    ring
  · intro l _ hl
    rw [Pi.add_apply, Pi.single_eq_of_ne hl, add_zero, sub_self]
  · intro hi
    exact absurd (Finset.mem_univ i) hi

theorem axisLip_coordWeight {n : ι → ℝ} (hn : ∀ i, 0 ≤ n i) : AxisLip (coordWeight L n) n := by
  intro i x
  rw [coordWeight_add_single, abs_mul, abs_of_nonneg (hn i)]
  have := edgeLip_ringDist0 (x i)
  nlinarith [hn i]

omit [Fintype ι] [NeZero L] in
theorem stepV_eq (i : ι) (s : Bool) :
    stepV (L := L) i s = Pi.single i (if s then 1 else -1) := by
  cases s <;> simp [stepV, Pi.single_neg]

omit [NeZero L] in
theorem axisSep_coordWeight (n : ι → ℝ) : AxisSep (coordWeight L n) := by
  intro i j hij s s' x
  have e1 := coordWeight_add_single n i (if s then (1 : ZMod L) else -1) (x + stepV j s')
  have e2 := coordWeight_add_single n i (if s then (1 : ZMod L) else -1) x
  rw [← stepV_eq] at e1 e2
  have hx : (x + stepV j s' : ι → ZMod L) i = x i := by
    rw [Pi.add_apply, stepV_eq, Pi.single_eq_of_ne hij, add_zero]
  rw [hx] at e1
  linarith

variable [Nonempty S]

/-- ★★★ **The chain's rate in every direction.** For the lattice Dirac Hamiltonian on the torus,
any Clifford family, and every `n` with `n_i ≥ 0` and `Σ_i n_i² ≤ 1`: for `λ ≥ 0`, `t ≥ 0` the
amplitude between two indices is at most
`exp(−λ (Σ_i n_i dist(q_i) − Σ_i n_i dist(p_i)) + 2|J| sinh(λ) t)`. -/
theorem norm_torus_propagator_apply_le_dir (h : IsCliffordFamily α β) (J μ : ℝ) {n : ι → ℝ}
    (hn : ∀ i, 0 ≤ n i) (hn1 : ∑ i, n i ^ 2 ≤ 1) {lam : ℝ} (hlam : 0 ≤ lam) {t : ℝ}
    (ht : 0 ≤ t) (q p : (ι → ZMod L) × S) :
    ‖(exp (t • ((-Complex.I) • latticeDiracHam (L := L) α β J μ)) :
        Matrix ((ι → ZMod L) × S) ((ι → ZMod L) × S) ℂ) q p‖
      ≤ Real.exp (-lam * (coordWeight L n q.1 - coordWeight L n p.1)
          + 2 * |J| * Real.sinh lam * t) := by
  have hs0 : 0 ≤ Real.sinh lam := Real.sinh_nonneg_iff.2 hlam
  have hn1' : ∀ i, n i ≤ 1 := fun i => by
    have h1 : n i ^ 2 ≤ ∑ j, n j ^ 2 :=
      Finset.single_le_sum (fun j _ => sq_nonneg (n j)) (Finset.mem_univ i)
    nlinarith [hn i]
  have hsq : Real.sqrt (∑ i, Real.sinh (lam * n i) ^ 2) ≤ Real.sinh lam := by
    refine Real.sqrt_le_iff.2 ⟨hs0, ?_⟩
    calc ∑ i, Real.sinh (lam * n i) ^ 2 ≤ ∑ i, (n i * Real.sinh lam) ^ 2 :=
          Finset.sum_le_sum fun i _ => by
            have h1 := sinh_mul_le (hn i) (hn1' i) hlam
            rw [mul_comm] at h1
            exact pow_le_pow_left₀
              (Real.sinh_nonneg_iff.2 (mul_nonneg hlam (hn i))) h1 2
      _ = Real.sinh lam ^ 2 * ∑ i, n i ^ 2 := by
          rw [Finset.mul_sum]
          exact Finset.sum_congr rfl fun i _ => by ring
      _ ≤ Real.sinh lam ^ 2 := by nlinarith [sq_nonneg (Real.sinh lam)]
  have hB := norm_weighted_torus_propagator_le_sqrt (L := L) h J μ (axisLip_coordWeight hn)
    (axisSep_coordWeight n) hlam ht
  have hh := (Matrix.norm_entry_le_l2_opNorm
    (expW Prod.fst (coordWeight L n) lam
      * exp (t • ((-Complex.I) • latticeDiracHam (L := L) α β J μ))
      * expW Prod.fst (coordWeight L n) (-lam)) q p).trans hB
  simp only [expW, Matrix.mul_diagonal, Matrix.diagonal_mul] at hh
  rw [norm_mul, norm_mul, Complex.norm_real, Complex.norm_real, Real.norm_eq_abs,
    Real.norm_eq_abs, abs_of_pos (Real.exp_pos _), abs_of_pos (Real.exp_pos _)] at hh
  have hrate : Real.exp (2 * |J| * Real.sqrt (∑ i, Real.sinh (lam * n i) ^ 2) * t)
      ≤ Real.exp (2 * |J| * Real.sinh lam * t) := by
    refine Real.exp_le_exp.2 ?_
    have hJ := abs_nonneg J
    have := mul_le_mul_of_nonneg_left hsq (by positivity : (0 : ℝ) ≤ 2 * |J|)
    exact mul_le_mul_of_nonneg_right this ht
  have e : Real.exp (-lam * (coordWeight L n q.1 - coordWeight L n p.1)
        + 2 * |J| * Real.sinh lam * t)
      = Real.exp (2 * |J| * Real.sinh lam * t)
        / (Real.exp (lam * coordWeight L n q.1) * Real.exp (-lam * coordWeight L n p.1)) := by
    rw [← Real.exp_add, ← Real.exp_sub]
    congr 1
    ring
  rw [e, le_div_iff₀ (by positivity)]
  nlinarith [hh, hrate]

end Direction

end CSD.RecordLayer

end
