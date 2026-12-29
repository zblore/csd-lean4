/-
Copyright (c) 2026 Zayn Blore. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zayn Blore
-/
module

public import CsdLean4.RecordLayer.ChartBoxTransfer
public import CsdLean4.RecordLayer.ProjectorAmplitude

/-!
# From operators to preparations: a region's states in two systems

**Category:** 7-SigmaLayer (the record layer). BACKLOG #448 (SP1, task 4: the transfer for
preparations and for a pointer's displacement), #447. No new assumption.

`chart_box_transfer` (UD-519) compares two systems on a region's operators. A pointer's
displacement is an integral of an expectation along the orbit of a preparation, so the
comparison is needed for rays. Here: a ray of the region, placed in each system through its
embedding, has expectations of the region's observables that differ by at most the operator
bound.

* `arenaObs_idxFreeU_heisenberg` — the expectation along the uncoupled orbit is the
  expectation of the evolved observable;
* `norm_toEuclideanLin_isometry`, `toEuclideanLin_isometry_ne_zero`,
  `arenaObs_mk_isometry` — a ray placed through an isometry `J` reads `X` as the ray reads
  `Jᴴ X J`;
* ★★ `abs_arenaObs_two_systems_sub_le` — **a region's ray in two systems**: the expectations
  of `J₁ D J₁ᴴ` and `J₂ D J₂ᴴ` at the time `t` differ by at most
  `‖J₁ᴴ τ¹_t(J₁ D J₁ᴴ) J₁ − J₂ᴴ τ²_t(J₂ D J₂ᴴ) J₂‖`;
* `norm_toEuclideanLin_le`, ★★ `arenaObs_proj_kick_le_of_near` — **a nearby preparation**: if
  a projector's expectation after `U` is at most `a²` from `v`, it is at most
  `((a + δ)/(1 − δ))²` from any `w` with `‖v − w‖ ≤ δ ‖v‖`.

## Exact scope

* The first bound is the operator bound applied to one ray; it adds no estimate.
* The second is for projectors and loses the factor `(1 − δ)⁻²` from the norm of `w`.

References: `specs/BACKLOG.md` #448, #447; `specs/operational-spacetime-architecture.md`
(§8.11); `specs/unified-record-spacetime-plan.md` (UD-519, UD-523);
`RecordLayer/ChartBoxTransfer.lean` (`chart_box_transfer`);
`RecordLayer/ProjectorAmplitude.lean` (`arenaObs_proj_kick_mk`);
`RecordLayer/DiracPointerClick.lean` (`arenaObs_mk_eq_inner`); `specs/future-work.md`.
-/

@[expose] public section

noncomputable section

open CSD.CV CSD.LF4 Projectivization Matrix.UnitaryGroup NormedSpace
open scoped Matrix Matrix.Norms.L2Operator LinearAlgebra.Projectivization
open scoped RealInnerProductSpace

namespace CSD.RecordLayer

section Heis

variable {ν : Type*} [Fintype ν] [DecidableEq ν]

/-- **The expectation along the uncoupled orbit is the expectation of the evolved
observable.** -/
theorem arenaObs_idxFreeU_heisenberg {H : Matrix ν ν ℂ} (hH : H.IsHermitian) (A : Matrix ν ν ℂ)
    (t : ℝ) (p : GenArena ν) :
    arenaObs A (arenaKick (idxFreeU hH t) p)
      = arenaObs (heisenbergFlow ((-Complex.I) • H) t A) p := by
  rw [arenaObs_kick_conj]
  have hstar : star (exp (t • ((-Complex.I) • H))) = exp ((-t) • ((-Complex.I) • H)) := by
    rw [Matrix.star_eq_conjTranspose, ← Matrix.exp_conjTranspose,
      Matrix.conjTranspose_real_smul_skew (idxFreeGen_skew hH) t]
    simp only [neg_smul]
  rw [idxFreeU_val, hstar, heisenbergFlow]

end Heis

section Iso

variable {m r : Type*} [Fintype m] [DecidableEq m] [Fintype r] [DecidableEq r]

/-- An isometry keeps the norm. -/
theorem norm_toEuclideanLin_isometry {J : Matrix m r ℂ} (hJ : Jᴴ * J = 1)
    (χ : EuclideanSpace ℂ r) : ‖Matrix.toEuclideanLin J χ‖ = ‖χ‖ := by
  have h1 : inner ℂ (Matrix.toEuclideanLin J χ) (Matrix.toEuclideanLin J χ)
      = inner ℂ χ χ := by
    rw [← LinearMap.adjoint_inner_right, ← Matrix.toEuclideanLin_conjTranspose_eq_adjoint,
      ← LinearMap.comp_apply, ← Matrix.toLpLin_mul_same, hJ, Matrix.toLpLin_one,
      LinearMap.id_apply]
  have h2 := congrArg Complex.re h1
  rw [inner_self_eq_norm_sq_to_K, inner_self_eq_norm_sq_to_K] at h2
  have h3 : ‖Matrix.toEuclideanLin J χ‖ ^ 2 = ‖χ‖ ^ 2 := by
    have := h2
    norm_cast at this
  exact (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).1 h3

theorem toEuclideanLin_isometry_ne_zero {J : Matrix m r ℂ} (hJ : Jᴴ * J = 1)
    {χ : EuclideanSpace ℂ r} (hχ : χ ≠ 0) : Matrix.toEuclideanLin J χ ≠ 0 := by
  rw [← norm_ne_zero_iff, norm_toEuclideanLin_isometry hJ]
  exact norm_ne_zero_iff.2 hχ

/-- **A ray placed through an isometry `J` reads `X` as the ray reads `Jᴴ X J`.** -/
theorem arenaObs_mk_isometry {J : Matrix m r ℂ} (hJ : Jᴴ * J = 1) (X : Matrix m m ℂ)
    {χ : EuclideanSpace ℂ r} (hχ : χ ≠ 0) :
    arenaObs X (Projectivization.mk ℂ (Matrix.toEuclideanLin J χ)
        (toEuclideanLin_isometry_ne_zero hJ hχ))
      = arenaObs (Jᴴ * X * J) (Projectivization.mk ℂ χ hχ) := by
  rw [arenaObs_mk_eq_inner, arenaObs_mk_eq_inner, norm_toEuclideanLin_isometry hJ]
  congr 2
  rw [← LinearMap.adjoint_inner_right, ← Matrix.toEuclideanLin_conjTranspose_eq_adjoint,
    Matrix.toLpLin_mul_same, Matrix.toLpLin_mul_same]
  rfl

end Iso

section Two

variable {m₁ m₂ r : Type*} [Fintype m₁] [DecidableEq m₁] [Fintype m₂] [DecidableEq m₂]
  [Fintype r] [DecidableEq r] [Nonempty r]

/-- ★★ **A region's ray in two systems.** For isometries `J₁`, `J₂` of the region into the two
systems and an observable `D` of the region, the expectations at the time `t`, from the ray `χ`
placed in each system, differ by at most the operator bound. -/
theorem abs_arenaObs_two_systems_sub_le {H₁ : Matrix m₁ m₁ ℂ} (h₁ : H₁.IsHermitian)
    {H₂ : Matrix m₂ m₂ ℂ} (h₂ : H₂.IsHermitian) {J₁ : Matrix m₁ r ℂ} {J₂ : Matrix m₂ r ℂ}
    (hJ₁ : J₁ᴴ * J₁ = 1) (hJ₂ : J₂ᴴ * J₂ = 1) (D : Matrix r r ℂ) (t : ℝ)
    {χ : EuclideanSpace ℂ r} (hχ : χ ≠ 0) :
    |arenaObs (J₁ * D * J₁ᴴ) (arenaKick (idxFreeU h₁ t)
          (Projectivization.mk ℂ (Matrix.toEuclideanLin J₁ χ)
            (toEuclideanLin_isometry_ne_zero hJ₁ hχ)))
        - arenaObs (J₂ * D * J₂ᴴ) (arenaKick (idxFreeU h₂ t)
          (Projectivization.mk ℂ (Matrix.toEuclideanLin J₂ χ)
            (toEuclideanLin_isometry_ne_zero hJ₂ hχ)))|
      ≤ ‖J₁ᴴ * heisenbergFlow ((-Complex.I) • H₁) t (J₁ * D * J₁ᴴ) * J₁
          - J₂ᴴ * heisenbergFlow ((-Complex.I) • H₂) t (J₂ * D * J₂ᴴ) * J₂‖ := by
  rw [arenaObs_idxFreeU_heisenberg, arenaObs_idxFreeU_heisenberg,
    arenaObs_mk_isometry hJ₁ _ hχ, arenaObs_mk_isometry hJ₂ _ hχ]
  exact arenaObs_sub_le _ _ _

end Two

section Near

variable {ν : Type*} [Fintype ν] [DecidableEq ν]

/-- A matrix moves a vector by at most its norm. -/
theorem norm_toEuclideanLin_le (M : Matrix ν ν ℂ) (x : EuclideanSpace ℂ ν) :
    ‖Matrix.toEuclideanLin M x‖ ≤ ‖M‖ * ‖x‖ := by
  have h := (Matrix.toEuclideanCLM (𝕜 := ℂ) M).le_opNorm x
  rwa [Matrix.l2_opNorm_toEuclideanCLM] at h

/-- ★★ **A nearby preparation.** A projector `P` whose expectation after the unitary `U`, from
`v`, is at most `a²`, has expectation at most `((a + δ)/(1 − δ))²` from any `w` with
`‖v − w‖ ≤ δ ‖v‖`, `δ < 1`. -/
theorem arenaObs_proj_kick_le_of_near {P : Matrix ν ν ℂ} (hP : P.IsHermitian) (hPP : P * P = P)
    (U : Matrix.unitaryGroup ν ℂ) {v w : EuclideanSpace ℂ ν} (hv : v ≠ 0) (hw : w ≠ 0)
    {a δ : ℝ} (ha : 0 ≤ a) (hδ1 : δ < 1) (hvw : ‖v - w‖ ≤ δ * ‖v‖)
    (h : arenaObs P (arenaKick U (Projectivization.mk ℂ v hv)) ≤ a ^ 2) :
    arenaObs P (arenaKick U (Projectivization.mk ℂ w hw)) ≤ ((a + δ) / (1 - δ)) ^ 2 := by
  have hvn : 0 < ‖v‖ := norm_pos_iff.2 hv
  have hwn : 0 < ‖w‖ := norm_pos_iff.2 hw
  have hδ0 : 0 ≤ δ := by
    have := (norm_nonneg (v - w)).trans hvw
    exact nonneg_of_mul_nonneg_left this hvn
  rw [arenaObs_proj_kick_mk hP hPP U hv] at h
  rw [arenaObs_proj_kick_mk hP hPP U hw]
  have h1 : ‖Matrix.toEuclideanLin (P * U.val) v‖ / ‖v‖ ≤ a :=
    abs_le_of_sq_le_sq' h ha |>.2
  have h1' : ‖Matrix.toEuclideanLin (P * U.val) v‖ ≤ a * ‖v‖ := (div_le_iff₀ hvn).1 h1
  have hU : ‖U.val‖ ≤ 1 := l2_opNorm_le_one_of_conjTranspose_mul_self (by
    have hmem := U.property
    rwa [Matrix.mem_unitaryGroup_iff', Matrix.star_eq_conjTranspose] at hmem)
  have hPn : ‖P‖ ≤ 1 := norm_le_one_of_isHermitian_idem hP hPP
  have hPU : ‖P * U.val‖ ≤ 1 := by
    calc ‖P * U.val‖ ≤ ‖P‖ * ‖U.val‖ := Matrix.l2_opNorm_mul _ _
      _ ≤ 1 * 1 := mul_le_mul hPn hU (norm_nonneg _) zero_le_one
      _ = 1 := one_mul 1
  have h2 : ‖Matrix.toEuclideanLin (P * U.val) w‖ ≤ (a + δ) * ‖v‖ := by
    have e : Matrix.toEuclideanLin (P * U.val) w
        = Matrix.toEuclideanLin (P * U.val) v - Matrix.toEuclideanLin (P * U.val) (v - w) := by
      rw [map_sub]
      abel
    rw [e]
    have h3 := norm_toEuclideanLin_le (P * U.val) (v - w)
    have h4 : ‖Matrix.toEuclideanLin (P * U.val) (v - w)‖ ≤ δ * ‖v‖ :=
      h3.trans ((mul_le_mul hPU hvw (norm_nonneg _) zero_le_one).trans (by rw [one_mul]))
    have := norm_sub_le (Matrix.toEuclideanLin (P * U.val) v)
      (Matrix.toEuclideanLin (P * U.val) (v - w))
    linarith
  have h5 : (1 - δ) * ‖v‖ ≤ ‖w‖ := by
    have := norm_sub_norm_le v w
    linarith
  have hd : 0 < 1 - δ := by linarith
  have h6 : ‖Matrix.toEuclideanLin (P * U.val) w‖ / ‖w‖ ≤ (a + δ) / (1 - δ) := by
    rw [div_le_div_iff₀ hwn hd]
    calc ‖Matrix.toEuclideanLin (P * U.val) w‖ * (1 - δ)
        ≤ (a + δ) * ‖v‖ * (1 - δ) := mul_le_mul_of_nonneg_right h2 hd.le
      _ = (a + δ) * ((1 - δ) * ‖v‖) := by ring
      _ ≤ (a + δ) * ‖w‖ := mul_le_mul_of_nonneg_left h5 (by linarith)
  exact pow_le_pow_left₀ (div_nonneg (norm_nonneg _) hwn.le) h6 2

end Near

end CSD.RecordLayer

end
