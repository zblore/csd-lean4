/-
Copyright (c) 2026 Zayn Blore. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zayn Blore
-/
module

public import CsdLean4.Mathlib.Analysis.Matrix.DuhamelBound

/-!
# The Duhamel bound on one vector

**Category:** 1-Mathlib (CSD-free; staged as a Mathlib-upstream candidate). BACKLOG #437.

`Matrix.norm_exp_smul_sub_exp_smul_le` bounds `‖exp (t C) − exp (t A)‖` by `|t| ‖C − A‖`,
whatever the state. `DuhamelState.lean` pays the price only along the unperturbed orbit of a
prepared matrix `X`: `‖(exp (t C) − exp (t A)) X‖ ≤ ∫₀ᵗ ‖(C − A) exp (s A) X‖ ds`. Here the
same for one vector `v` of the Euclidean space, with a uniform bound in place of the
integral: `‖exp (t C) v − exp (t A) v‖ ≤ t · sup_s ‖(C − A) exp (s A) v‖`. It is the form an
expectation at a ray needs.

* `Matrix.norm_toEuclideanLin_apply_le'` — `‖A v‖ ≤ ‖A‖ ‖v‖` in the L2 operator norm;
  `Matrix.toEuclideanLin_mul_apply'`;
* ★★ `Matrix.norm_exp_smul_apply_sub_le` — the bound on one vector.

## Honest scope

⚠️ **A uniform bound on the unperturbed orbit is asked**, not its integral: the hypothesis
is `‖(C − A) exp (s A) v‖ ≤ K` on `[0, t]` and the conclusion is `K t`.

⚠️ **Forward times.**

References: `Mathlib/Analysis/Matrix/DuhamelBound.lean` (`norm_exp_smul_sub_exp_smul_le`,
`l2_opNorm_exp_smul_skew`); `Mathlib/Analysis/Matrix/DuhamelState.lean`
(`norm_exp_smul_sub_exp_smul_mul_le`, the bound for a matrix); `specs/future-work.md`.
-/

@[expose] public section

open scoped Matrix.Norms.L2Operator Matrix
open NormedSpace

namespace Matrix

variable {m : Type*} [Fintype m] [DecidableEq m] [Nonempty m]

omit [Nonempty m] in
/-- `‖A v‖ ≤ ‖A‖ ‖v‖` for the L2 operator norm. -/
theorem norm_toEuclideanLin_apply_le' (A : Matrix m m ℂ) (v : EuclideanSpace ℂ m) :
    ‖Matrix.toEuclideanLin A v‖ ≤ ‖A‖ * ‖v‖ :=
  (Matrix.toEuclideanCLM (n := m) (𝕜 := ℂ) A).le_opNorm v

omit [Nonempty m] in
/-- A product of matrices acts as the composite. -/
theorem toEuclideanLin_mul_apply' (A B : Matrix m m ℂ) (v : EuclideanSpace ℂ m) :
    Matrix.toEuclideanLin (A * B) v = Matrix.toEuclideanLin A (Matrix.toEuclideanLin B v) :=
  congrArg (fun T : EuclideanSpace ℂ m →L[ℂ] EuclideanSpace ℂ m => T v)
    (map_mul (Matrix.toEuclideanCLM (n := m) (𝕜 := ℂ)) A B)

/-- ★★ **The Duhamel bound on one vector.** For skew-Hermitian generators `C`, `A`, a vector
`v` and `t ≥ 0`: if `‖(C − A) exp (s A) v‖ ≤ K` at every `s` of `[0, t]`, then
`‖exp (t C) v − exp (t A) v‖ ≤ K t`. -/
theorem norm_exp_smul_apply_sub_le (C A : Matrix m m ℂ) (hC : Cᴴ = -C)
    (v : EuclideanSpace ℂ m) {K t : ℝ} (ht : 0 ≤ t)
    (hK : ∀ s, 0 ≤ s → s ≤ t → ‖Matrix.toEuclideanLin ((C - A) * exp (s • A)) v‖ ≤ K) :
    ‖Matrix.toEuclideanLin (exp (t • C)) v - Matrix.toEuclideanLin (exp (t • A)) v‖
      ≤ K * t := by
  set φ : ℝ → Matrix m m ℂ := fun s => exp ((t - s) • C) * exp (s • A) with hφ
  have hderiv : ∀ s : ℝ, HasDerivAt φ (-(exp ((t - s) • C) * ((C - A) * exp (s • A)))) s := by
    intro s
    have h1 : HasDerivAt (fun u : ℝ => exp (u • A)) (exp (s • A) * A) s :=
      hasDerivAt_exp_smul_const A s
    have hg : HasDerivAt (fun u : ℝ => t - u) (-1) s := by
      simpa using (hasDerivAt_id s).const_sub t
    have h2 : HasDerivAt (fun u : ℝ => exp ((t - u) • C))
        ((-1 : ℝ) • (exp ((t - s) • C) * C)) s :=
      (hasDerivAt_exp_smul_const C (t - s)).scomp s hg
    have hmul := h2.mul h1
    have hcomm : exp (s • A) * A = A * exp (s • A) :=
      (((Commute.refl A).smul_left s).exp_left).eq
    have hD : (-1 : ℝ) • (exp ((t - s) • C) * C) * exp (s • A)
          + exp ((t - s) • C) * (exp (s • A) * A)
        = -(exp ((t - s) • C) * ((C - A) * exp (s • A))) := by
      rw [hcomm, neg_one_smul]
      noncomm_ring
    exact hD ▸ hmul
  let L : Matrix m m ℂ →ₗ[ℝ] EuclideanSpace ℂ m :=
    { toFun := fun M => Matrix.toEuclideanLin M v
      map_add' := fun M N => by rw [map_add, LinearMap.add_apply]
      map_smul' := fun c M => by
        rw [RingHom.id_apply, ← Complex.coe_smul, map_smul, LinearMap.smul_apply,
          Complex.coe_smul] }
  have hL : ∀ M, LinearMap.toContinuousLinearMap L M = Matrix.toEuclideanLin M v := fun _ => rfl
  have hΦ : ∀ s : ℝ, HasDerivAt (fun u => Matrix.toEuclideanLin (φ u) v)
      (Matrix.toEuclideanLin (-(exp ((t - s) • C) * ((C - A) * exp (s • A)))) v) s := fun s =>
    ((LinearMap.toContinuousLinearMap L).hasFDerivAt.comp_hasDerivAt s (hderiv s))
  have hbound : ∀ s, s ∈ Set.Icc (0 : ℝ) t →
      ‖Matrix.toEuclideanLin (-(exp ((t - s) • C) * ((C - A) * exp (s • A)))) v‖ ≤ K := by
    intro s hs
    rw [map_neg, LinearMap.neg_apply, norm_neg, toEuclideanLin_mul_apply']
    refine (norm_toEuclideanLin_apply_le' _ _).trans ?_
    rw [l2_opNorm_exp_smul_skew C hC (t - s), one_mul]
    exact hK s hs.1 hs.2
  have hmvt := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le
    (f := fun u => Matrix.toEuclideanLin (φ u) v)
    (f' := fun s => Matrix.toEuclideanLin (-(exp ((t - s) • C) * ((C - A) * exp (s • A)))) v)
    (s := Set.Icc (0 : ℝ) t) (C := K)
    (fun s _ => (hΦ s).hasDerivWithinAt) hbound (convex_Icc 0 t)
    (Set.left_mem_Icc.2 ht) (Set.right_mem_Icc.2 ht)
  have hφt : φ t = exp (t • A) := by
    simp [hφ, sub_self]
  have hφ0 : φ 0 = exp (t • C) := by
    simp [hφ]
  simp only [hφt, hφ0] at hmvt
  rw [← norm_neg, neg_sub]
  simpa [abs_of_nonneg ht] using hmvt

end Matrix
