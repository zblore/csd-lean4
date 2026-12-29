/-
Copyright (c) 2026 Zayn Blore. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zayn Blore
-/
module

public import CsdLean4.RecordLayer.ConeStateTransfer

/-!
# The sizes of the two carriers' matrices

**Category:** 7-SigmaLayer (the record layer). BACKLOG #448 (SP1, task 4), #447. No new
assumption.

The transfer bound of UD-519 carries the factor `‖H_cone‖ + ‖H_torus‖`. To use it for a
concrete lattice the two norms need a bound in the lattice's size. A crude one is enough,
because the factor multiplies an exponential in the same size.

* `norm_entry_le` — an entry is at most the operator norm;
* `norm_single_le`, ★ `l2_opNorm_le_card_sq` — a matrix with entries at most `B` has norm at
  most `(card)² B`;
* `norm_cliffordTurn_le`, `norm_diracKernel_le` — the turn has norm at most `1`, the kernel at
  most `3|J| + |μ|`;
* ★★ `norm_coneDiracMat_le`, ★★ `norm_latticeDiracHam_le` — **the carrier's matrix on the
  disclinated lattice, and on the torus, has norm at most `(card)² (3|J| + |μ|)`, respectively
  `(card)² (6|J| + |μ|)`**;
* `sinh_one_le`, `exp_neg_le_factorial_div` — `sinh 1 ≤ 1.18`; `e^{−x} ≤ 8!/x⁸`.

## Exact scope

* **Crude.** The true norms are of the order `|J| + |μ|`, with no factor of the size; the
  factor `(card)²` is what summing the entries gives.

References: `specs/BACKLOG.md` #448, #447; `specs/operational-spacetime-architecture.md`
(§8.11); `specs/unified-record-spacetime-plan.md` (UD-506, UD-519, UD-523);
`RecordLayer/CliffordTurn.lean` (`coneDiracMat`, `diracKernel`, `cliffordTurn`);
`RecordLayer/ChartBoxTransfer.lean` (`chart_box_transfer`); `specs/future-work.md`.
-/

@[expose] public section

noncomputable section

open CSD.CV CSD.LF4 NormedSpace
open scoped Matrix Matrix.Norms.L2Operator

namespace CSD.RecordLayer

section Entries

variable {ν : Type*} [Fintype ν] [DecidableEq ν]

/-- **An entry is at most the operator norm.** -/
theorem norm_entry_le (A : Matrix ν ν ℂ) (a b : ν) : ‖A a b‖ ≤ ‖A‖ := by
  have h1 : (Matrix.toEuclideanLin A (EuclideanSpace.single b (1 : ℂ))) a = A a b := by
    rw [CSD.CV.toEuclideanLin_coord]
    simp [Matrix.mulVec, dotProduct]
  have h2 := PiLp.norm_apply_le (Matrix.toEuclideanLin A (EuclideanSpace.single b (1 : ℂ))) a
  have h3 := norm_toEuclideanLin_le A (EuclideanSpace.single b (1 : ℂ))
  rw [show ‖EuclideanSpace.single b (1 : ℂ)‖ = ‖(1 : ℂ)‖ from
      PiLp.norm_single 2 (fun _ : ν => ℂ) b 1,
    norm_one, mul_one] at h3
  rw [h1] at h2
  exact h2.trans h3

/-- A matrix with one entry has norm at most that entry's size. -/
theorem norm_single_le (i j : ν) (c : ℂ) : ‖Matrix.single i j c‖ ≤ ‖c‖ := by
  refine l2_opNorm_le_of_forall (norm_nonneg c) fun w => ?_
  have hv : Matrix.toEuclideanLin (Matrix.single i j c) w
      = EuclideanSpace.single i (c * w j) := by
    ext a
    rw [CSD.CV.toEuclideanLin_coord, Matrix.single_mulVec]
    simp [Function.update_apply]
  rw [hv, show ‖EuclideanSpace.single i (c * w j)‖ = ‖c * w j‖ from
    PiLp.norm_single 2 (fun _ : ν => ℂ) i (c * w j), norm_mul]
  exact mul_le_mul_of_nonneg_left (PiLp.norm_apply_le w j) (norm_nonneg c)

/-- ★ **A matrix with entries at most `B` has norm at most `(card)² B`.** -/
theorem l2_opNorm_le_card_sq {M : Matrix ν ν ℂ} {B : ℝ} (hB : ∀ a b, ‖M a b‖ ≤ B) :
    ‖M‖ ≤ (Fintype.card ν : ℝ) ^ 2 * B := by
  have h := Matrix.matrix_eq_sum_single M
  have h1 : ‖M‖ ≤ ∑ i, ∑ j, ‖M i j‖ := by
    conv_lhs => rw [h]
    refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun i _ => ?_)
    exact (norm_sum_le _ _).trans (Finset.sum_le_sum fun j _ => norm_single_le i j _)
  refine h1.trans ?_
  calc ∑ i : ν, ∑ j : ν, ‖M i j‖ ≤ ∑ _i : ν, ∑ _j : ν, B :=
        Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ => hB i j
    _ = (Fintype.card ν : ℝ) ^ 2 * B := by
        simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
        ring

end Entries

section Kernel

variable {S : Type*} [Fintype S] [DecidableEq S] {α : Fin 3 → Matrix S S ℂ} {β : Matrix S S ℂ}

theorem norm_clifford_α_le (h : IsCliffordFamily α β) (i : Fin 3) : ‖α i‖ ≤ 1 :=
  norm_le_one_of_isHermitian_invol (h.isHermitian_α i) (h.α_mul_self i)

theorem norm_clifford_β_le (h : IsCliffordFamily α β) : ‖β‖ ≤ 1 :=
  norm_le_one_of_isHermitian_invol h.isHermitian_β h.β_mul_self

/-- The turn has norm at most `1`. -/
theorem norm_cliffordTurn_le (h : IsCliffordFamily α β) : ‖cliffordTurn α‖ ≤ 1 := by
  have h1 := cliffordTurn_mul_conjTranspose h
  exact l2_opNorm_le_one_of_conjTranspose_mul_self (mul_eq_one_comm.1 h1)

theorem norm_cliffordTurn_conjTranspose_le (h : IsCliffordFamily α β) :
    ‖(cliffordTurn α)ᴴ‖ ≤ 1 := by
  rw [Matrix.l2_opNorm_conjTranspose]
  exact norm_cliffordTurn_le h

theorem norm_diracPlaneStep_le (h : IsCliffordFamily α β) (J : ℝ) (d : ℤ × ℤ) :
    ‖diracPlaneStep α J d‖ ≤ |J| := by
  have hc : ‖((J : ℂ) * (-Complex.I))‖ = |J| := by simp
  have h0 := norm_clifford_α_le h 0
  have h1 := norm_clifford_α_le h 1
  have hJ := abs_nonneg J
  unfold diracPlaneStep
  split_ifs
  · rw [norm_smul, hc]
    nlinarith
  · rw [norm_neg, norm_smul, hc]
    nlinarith
  · rw [norm_smul, hc]
    nlinarith
  · rw [norm_neg, norm_smul, hc]
    nlinarith
  · rw [norm_zero]
    exact hJ

theorem norm_diracAxisPart_le (h : IsCliffordFamily α β) (J μ : ℝ) {Lz : ℕ} (z z' : ZMod Lz) :
    ‖diracAxisPart α β J μ z z'‖ ≤ 2 * |J| + |μ| := by
  have h2 := norm_clifford_α_le h 2
  have hb := norm_clifford_β_le h
  have hJ := abs_nonneg J
  have hμ := abs_nonneg μ
  unfold diracAxisPart
  refine (norm_add_le _ _).trans (add_le_add ?_ ?_)
  · rw [norm_smul, norm_mul]
    have hc : ‖((J : ℂ) * (-Complex.I))‖ = |J| := by simp
    have hd : ‖((if z' = z + 1 then (1 : ℂ) else 0) - (if z' = z - 1 then 1 else 0))‖ ≤ 2 := by
      refine (norm_sub_le _ _).trans ?_
      split_ifs <;> norm_num
    rw [hc]
    calc |J| * ‖((if z' = z + 1 then (1 : ℂ) else 0) - (if z' = z - 1 then 1 else 0))‖ * ‖α 2‖
        ≤ |J| * 2 * 1 := mul_le_mul (mul_le_mul_of_nonneg_left hd hJ) h2 (norm_nonneg _)
          (by positivity)
      _ = 2 * |J| := by ring
  · split_ifs
    · rw [norm_smul]
      have hc : ‖(μ : ℂ)‖ = |μ| := by simp
      rw [hc]
      nlinarith
    · rw [norm_zero]
      exact hμ

/-- The kernel has norm at most `3|J| + |μ|`. -/
theorem norm_diracKernel_le (h : IsCliffordFamily α β) (J μ : ℝ) (Lz : ℕ) (d : ℤ × ℤ)
    (z z' : ZMod Lz) : ‖diracKernel α β J μ Lz d z z'‖ ≤ 3 * |J| + |μ| := by
  have h1 := norm_diracPlaneStep_le h J d
  have h2 := norm_diracAxisPart_le h J μ z z'
  have hJ := abs_nonneg J
  have hμ := abs_nonneg μ
  unfold diracKernel
  refine (norm_add_le _ _).trans ?_
  have a1 : ‖(if z' = z then diracPlaneStep α J d else 0)‖ ≤ |J| := by
    split_ifs
    · exact h1
    · rw [norm_zero]
      exact hJ
  have a2 : ‖(if d.1 = 0 ∧ d.2 = 0 then diracAxisPart α β J μ z z' else 0)‖
      ≤ 2 * |J| + |μ| := by
    split_ifs
    · exact h2
    · rw [norm_zero]
      positivity
  linarith

/-- ★★ **The carrier's matrix on the disclinated lattice has norm at most
`(card)² (3|J| + |μ|)`.** -/
theorem norm_coneDiracMat_le {n R : ℕ} [NeZero n] (h : IsCliffordFamily α β) (J μ : ℝ)
    (Lz : ℕ) [NeZero Lz] :
    ‖coneDiracMat n R α β J μ Lz‖
      ≤ (Fintype.card ((ConeSite n R × ZMod Lz) × S) : ℝ) ^ 2 * (3 * |J| + |μ|) := by
  refine l2_opNorm_le_card_sq fun x y => ?_
  have hK := fun (d : ℤ × ℤ) => norm_diracKernel_le h J μ Lz d x.1.2 y.1.2
  have hW := norm_cliffordTurn_le h
  have hWc := norm_cliffordTurn_conjTranspose_le h
  have hB : (0 : ℝ) ≤ 3 * |J| + |μ| := by positivity
  unfold coneDiracMat coneKernelMat
  rw [Matrix.of_apply]
  split_ifs
  · exact (norm_entry_le _ _ _).trans (hK _)
  · refine (norm_entry_le _ _ _).trans ((Matrix.l2_opNorm_mul _ _).trans ?_)
    calc ‖diracKernel α β J μ Lz _ x.1.2 y.1.2‖ * ‖(cliffordTurn α)ᴴ‖
        ≤ (3 * |J| + |μ|) * 1 := mul_le_mul (hK _) hWc (norm_nonneg _) hB
      _ = 3 * |J| + |μ| := mul_one _
  · refine (norm_entry_le _ _ _).trans ((Matrix.l2_opNorm_mul _ _).trans ?_)
    calc ‖cliffordTurn α‖ * ‖diracKernel α β J μ Lz _ x.1.2 y.1.2‖
        ≤ 1 * (3 * |J| + |μ|) := mul_le_mul hW (hK _) (norm_nonneg _) zero_le_one
      _ = 3 * |J| + |μ| := one_mul _
  · rw [norm_zero]
    exact hB

/-- ★★ **The carrier's matrix on the torus has norm at most `(card)² (6|J| + |μ|)`.** -/
theorem norm_latticeDiracHam_le {L : ℕ} [NeZero L] (h : IsCliffordFamily α β) (J μ : ℝ) :
    ‖latticeDiracHam (L := L) α β J μ‖
      ≤ (Fintype.card ((Fin 3 → ZMod L) × S) : ℝ) ^ 2 * (6 * |J| + |μ|) := by
  refine l2_opNorm_le_card_sq fun x y => ?_
  have e : latticeDiracHam (L := L) α β J μ x y
      = ∑ l, ((J : ℂ) * (-Complex.I) * ((if y.1 = x.1 + Pi.single l 1 then 1 else 0)
          - (if y.1 = x.1 - Pi.single l 1 then 1 else 0))) * α l x.2 y.2
        + ((μ : ℂ) * (if y.1 = x.1 then 1 else 0)) * β x.2 y.2 := rfl
  have hJ := abs_nonneg J
  have hμ := abs_nonneg μ
  have hc : ‖((J : ℂ) * (-Complex.I))‖ = |J| := by simp
  rw [e]
  refine (norm_add_le _ _).trans ?_
  have a1 : ‖∑ l : Fin 3, ((J : ℂ) * (-Complex.I)
        * ((if y.1 = x.1 + Pi.single l 1 then 1 else 0)
          - (if y.1 = x.1 - Pi.single l 1 then 1 else 0))) * α l x.2 y.2‖ ≤ 6 * |J| := by
    refine (norm_sum_le _ _).trans ?_
    have hl : ∀ l : Fin 3, ‖((J : ℂ) * (-Complex.I)
        * ((if y.1 = x.1 + Pi.single l 1 then 1 else 0)
          - (if y.1 = x.1 - Pi.single l 1 then 1 else 0))) * α l x.2 y.2‖ ≤ 2 * |J| := fun l => by
      rw [norm_mul, norm_mul, hc]
      have hd : ‖((if y.1 = x.1 + Pi.single l 1 then (1 : ℂ) else 0)
          - (if y.1 = x.1 - Pi.single l 1 then 1 else 0))‖ ≤ 2 := by
        refine (norm_sub_le _ _).trans ?_
        split_ifs <;> norm_num
      have he := (norm_entry_le (α l) x.2 y.2).trans (norm_clifford_α_le h l)
      calc |J| * ‖((if y.1 = x.1 + Pi.single l 1 then (1 : ℂ) else 0)
              - (if y.1 = x.1 - Pi.single l 1 then 1 else 0))‖ * ‖α l x.2 y.2‖
          ≤ |J| * 2 * 1 := mul_le_mul (mul_le_mul_of_nonneg_left hd hJ) he (norm_nonneg _)
            (by positivity)
        _ = 2 * |J| := by ring
    calc ∑ l : Fin 3, ‖((J : ℂ) * (-Complex.I)
            * ((if y.1 = x.1 + Pi.single l 1 then 1 else 0)
              - (if y.1 = x.1 - Pi.single l 1 then 1 else 0))) * α l x.2 y.2‖
        ≤ ∑ _l : Fin 3, 2 * |J| := Finset.sum_le_sum fun l _ => hl l
      _ = 6 * |J| := by
          simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
          ring
  have a2 : ‖((μ : ℂ) * (if y.1 = x.1 then 1 else 0)) * β x.2 y.2‖ ≤ |μ| := by
    rw [norm_mul, norm_mul]
    have hm : ‖(μ : ℂ)‖ = |μ| := by simp
    have hi : ‖(if y.1 = x.1 then (1 : ℂ) else 0)‖ ≤ 1 := by split_ifs <;> norm_num
    have he := (norm_entry_le β x.2 y.2).trans (norm_clifford_β_le h)
    rw [hm]
    calc |μ| * ‖(if y.1 = x.1 then (1 : ℂ) else 0)‖ * ‖β x.2 y.2‖
        ≤ |μ| * 1 * 1 := mul_le_mul (mul_le_mul_of_nonneg_left hi hμ) he (norm_nonneg _)
          (by positivity)
      _ = |μ| := by ring
  linarith

end Kernel

/-! ### Two numbers -/

theorem sinh_one_le : Real.sinh 1 ≤ 1.18 := by
  have h1 := Real.exp_one_lt_d9
  have h2 := Real.exp_one_gt_d9
  have h3 : (0.36 : ℝ) ≤ Real.exp (-1) := by
    rw [Real.exp_neg, le_inv_comm₀ (by norm_num) (Real.exp_pos 1)]
    norm_num
    linarith
  rw [Real.sinh_eq]
  linarith

/-- `e^{−x} ≤ 8!/x⁸` for `x > 0`. -/
theorem exp_neg_le_factorial_div {x : ℝ} (hx : 0 < x) : Real.exp (-x) ≤ 40320 / x ^ 8 := by
  have h := Real.pow_div_factorial_le_exp (x := x) hx.le 8
  have h8 : ((Nat.factorial 8 : ℕ) : ℝ) = 40320 := by norm_num [Nat.factorial]
  rw [h8] at h
  rw [Real.exp_neg, le_div_iff₀ (pow_pos hx 8), inv_mul_le_iff₀ (Real.exp_pos x)]
  have := (div_le_iff₀ (by norm_num : (0 : ℝ) < 40320)).1 h
  linarith

end CSD.RecordLayer

end
