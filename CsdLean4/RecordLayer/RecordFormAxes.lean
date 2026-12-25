/-
Copyright (c) 2026 Zayn Blore. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zayn Blore
-/
module

public import CsdLean4.RecordLayer.RecordFormDirections

/-!
# What readings along the axes fix, and what they leave open

**Category:** 7-SigmaLayer (the record layer; the geometry half of records→spacetime).
BACKLOG #446 remainder (vi)(a), #447 (RS9). No new assumption; linear algebra of a symmetric
form on `ℝ × E`.

`torus_family_triangle_turned_axis` (`RecordLayer/SecondAxisClocks.lean`) gives readings along
the three axes of the lattice. `form_lorentzian_of_all_directions` asks for every direction.
This file says how far finitely many directions go.

* `crossForm`, `crossForm_apply`, ★★ `axis_readings_do_not_fix_form` — **readings along two
  orthogonal axes, both ways, and the resting clock's do not fix the form**: a symmetric form
  meets all of them exactly and is positive on a spatial vector;
* ★★ `abs_form_cross_le_of_diagonal` — **one more reading, along the diagonal between two axes,
  fixes their mixed entry**: within `2δ` of `0` when the three spatial entries are within `δ`;
* ★★★ `form_spatial_of_basis_entries` — **entries on an orthonormal basis within `η` of the
  Minkowski entries give `|B(x, x) + ‖x‖²| ≤ d η ‖x‖²` on every spatial vector**, `d` the
  dimension; `form_neg_of_basis_entries` — so the form is negative on space when `d η < 1`.

## Exact scope

* **The readings are hypotheses on a form.** Those along the axes are derived in
  `RecordLayer/SecondAxisClocks.lean`. A reading along a diagonal between two axes does not
  follow from them by symmetry: the lattice has no symmetry that carries an axis to a
  diagonal. It is derived as a separate run in `RecordLayer/DiagonalClock.lean`
  (`torus_diagonal_clock_reading`), at the speed `4√2/9`, and used in
  `RecordLayer/RecordFormDiagonal.lean`.
* **The counterexample is exact**: it is not a statement about errors.

References: `specs/BACKLOG.md` #446, #447; `specs/unified-record-spacetime-plan.md` (UD-421,
UD-422); `RecordLayer/RecordFormDirections.lean` (`form_entries_of_leg_readings`,
`form_lorentzian_of_all_directions`); `RecordLayer/SecondAxisClocks.lean`
(`torus_family_triangle_turned_axis`); `RecordLayer/ProperTimeSeparation.lean`
(`minkowskiForm`); `specs/future-work.md`.
-/

@[expose] public section

open scoped RealInnerProductSpace

noncomputable section

namespace CSD.RecordLayer

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-! ### The axes do not fix the mixed entries -/

/-- The functional `x ↦ ⟪n, x.2⟫` on `ℝ × E`. -/
def spaceCoord (n : E) : (ℝ × E) →ₗ[ℝ] ℝ := (innerₛₗ ℝ n).comp (LinearMap.snd ℝ ℝ E)

theorem spaceCoord_apply (n : E) (x : ℝ × E) : spaceCoord n x = ⟪n, x.2⟫ := rfl

/-- **The Minkowski form with a mixed term between two spatial directions**:
`B(x, y) + 2 (⟪n₁, x⟫ ⟪n₂, y⟫ + ⟪n₂, x⟫ ⟪n₁, y⟫)`. -/
def crossForm (n₁ n₂ : E) : (ℝ × E) →ₗ[ℝ] (ℝ × E) →ₗ[ℝ] ℝ :=
  minkowskiForm + (2 : ℝ) • ((spaceCoord n₁).smulRight (spaceCoord n₂)
    + (spaceCoord n₂).smulRight (spaceCoord n₁))

theorem crossForm_apply (n₁ n₂ : E) (x y : ℝ × E) :
    crossForm n₁ n₂ x y = minkowskiForm x y
      + 2 * (⟪n₁, x.2⟫ * ⟪n₂, y.2⟫ + ⟪n₂, x.2⟫ * ⟪n₁, y.2⟫) := by
  simp only [crossForm, LinearMap.add_apply, LinearMap.smul_apply, LinearMap.smulRight_apply,
    spaceCoord_apply, smul_eq_mul]

/-- ★★ **Readings along two orthogonal axes do not fix the form.** For orthonormal `n₁`, `n₂`
the symmetric form `crossForm n₁ n₂` has the value `16/25` on the four legs `(1, ±(3/5) n_i)`
and `4` on `(2, 0)`, as the Minkowski form has, and the value `2 > 0` on the spatial vector
`n₁ + n₂`. -/
theorem axis_readings_do_not_fix_form {n₁ n₂ : E} (h1 : ‖n₁‖ = 1) (h2 : ‖n₂‖ = 1)
    (h12 : ⟪n₁, n₂⟫ = 0) :
    (∀ x y, crossForm n₁ n₂ x y = crossForm n₁ n₂ y x)
      ∧ crossForm n₁ n₂ (1, (3 / 5 : ℝ) • n₁) (1, (3 / 5 : ℝ) • n₁) = 16 / 25
      ∧ crossForm n₁ n₂ (1, (3 / 5 : ℝ) • (-n₁)) (1, (3 / 5 : ℝ) • (-n₁)) = 16 / 25
      ∧ crossForm n₁ n₂ (1, (3 / 5 : ℝ) • n₂) (1, (3 / 5 : ℝ) • n₂) = 16 / 25
      ∧ crossForm n₁ n₂ (1, (3 / 5 : ℝ) • (-n₂)) (1, (3 / 5 : ℝ) • (-n₂)) = 16 / 25
      ∧ crossForm n₁ n₂ (2, 0) (2, 0) = 4
      ∧ crossForm n₁ n₂ (0, n₁ + n₂) (0, n₁ + n₂) = 2 := by
  have hM : ∀ x : ℝ × E, minkowskiForm x x = x.1 ^ 2 - ‖x.2‖ ^ 2 := fun x => by
    rw [← minkowskiSqD_eq_form, minkowskiSqD_eq]
  have h21 : ⟪n₂, n₁⟫ = 0 := by rw [real_inner_comm, h12]
  have s1 : ⟪n₁, n₁⟫ = 1 := by rw [real_inner_self_eq_norm_sq, h1]; norm_num
  have s2 : ⟪n₂, n₂⟫ = 1 := by rw [real_inner_self_eq_norm_sq, h2]; norm_num
  refine ⟨fun x y => ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [crossForm_apply, crossForm_apply, minkowskiForm_apply, minkowskiForm_apply]
    unfold minkowskiInner
    rw [real_inner_comm x.2 y.2]
    ring
  · rw [crossForm_apply, hM]
    simp only [inner_smul_right, norm_smul, s1, h21, h1]
    norm_num
  · rw [crossForm_apply, hM]
    simp only [inner_smul_right, inner_neg_right, norm_smul, norm_neg, s1, h21, h1]
    norm_num
  · rw [crossForm_apply, hM]
    simp only [inner_smul_right, norm_smul, s2, h12, h2]
    norm_num
  · rw [crossForm_apply, hM]
    simp only [inner_smul_right, inner_neg_right, norm_smul, norm_neg, s2, h12, h2]
    norm_num
  · rw [crossForm_apply, hM]
    simp
    norm_num
  · rw [crossForm_apply, hM]
    have hn : ‖n₁ + n₂‖ ^ 2 = 2 := by
      rw [norm_add_sq_real, h1, h2, h12]
      norm_num
    simp only [inner_add_right, s1, s2, h12, h21, hn]
    norm_num

/-! ### A diagonal fixes the mixed entry -/

variable {B : (ℝ × E) →ₗ[ℝ] (ℝ × E) →ₗ[ℝ] ℝ}

/-- ★★ **A reading along the diagonal between two directions fixes their mixed entry.** If the
spatial entries of a symmetric form on `n₁`, on `n₂` and on `(n₁ + n₂)/√2` are within `δ` of
`−1`, its mixed entry on `n₁`, `n₂` is within `2δ` of `0`. -/
theorem abs_form_cross_le_of_diagonal (hsym : ∀ x y, B x y = B y x) {n₁ n₂ : E} {δ : ℝ}
    (h1 : |B (0, n₁) (0, n₁) + 1| ≤ δ) (h2 : |B (0, n₂) (0, n₂) + 1| ≤ δ)
    (hd : |B (0, (√2)⁻¹ • (n₁ + n₂)) (0, (√2)⁻¹ • (n₁ + n₂)) + 1| ≤ δ) :
    |B (0, n₁) (0, n₂)| ≤ 2 * δ := by
  have e : (((0 : ℝ), (√2)⁻¹ • (n₁ + n₂)) : ℝ × E)
      = (√2)⁻¹ • (((0 : ℝ), n₁) + ((0 : ℝ), n₂)) := by
    refine Prod.ext ?_ ?_ <;> simp
  have hc : (√2)⁻¹ * (√2)⁻¹ = (1 / 2 : ℝ) := by
    rw [← mul_inv, Real.mul_self_sqrt (by norm_num)]
    norm_num
  rw [e] at hd
  simp only [map_add, map_smul, LinearMap.add_apply, LinearMap.smul_apply, smul_eq_mul] at hd
  rw [hsym (0, n₂) (0, n₁)] at hd
  have e2 : (√2)⁻¹ * ((√2)⁻¹ * (B (0, n₁) (0, n₁) + B (0, n₁) (0, n₂))
        + (√2)⁻¹ * (B (0, n₁) (0, n₂) + B (0, n₂) (0, n₂))) + 1
      = (√2)⁻¹ * (√2)⁻¹ * ((B (0, n₁) (0, n₁) + 1) + (B (0, n₂) (0, n₂) + 1)
          + 2 * B (0, n₁) (0, n₂)) + (1 - 2 * ((√2)⁻¹ * (√2)⁻¹)) := by ring
  rw [e2, hc] at hd
  have a := abs_le.1 h1
  have b := abs_le.1 h2
  have c := abs_le.1 hd
  rw [abs_le]
  constructor <;> linarith only [a.1, a.2, b.1, b.2, c.1, c.2]

/-! ### Entries on a basis give the form on space -/

/-- ★★★ **Entries on an orthonormal basis give the form on every spatial vector.** If the
spatial entries of `B` on an orthonormal basis of `E` are within `η` of the Minkowski entries
(`−1` on the diagonal, `0` off it), then `|B(x, x) + ‖x‖²| ≤ d η ‖x‖²` for every `x`, `d` the
dimension. -/
theorem form_spatial_of_basis_entries {ι : Type*} [Fintype ι] [DecidableEq ι]
    (b : OrthonormalBasis ι ℝ E) {η : ℝ}
    (hη : ∀ i j, |B (0, b i) (0, b j) + (if i = j then 1 else 0)| ≤ η) (x : E) :
    |B (0, x) (0, x) + ‖x‖ ^ 2| ≤ Fintype.card ι * η * ‖x‖ ^ 2 := by
  obtain ⟨c, hc⟩ : ∃ c : ι → ℝ, c = fun i => b.repr x i := ⟨_, rfl⟩
  have hx : x = ∑ i, c i • b i := by
    rw [hc]
    exact (b.sum_repr x).symm
  have hT : (((0 : ℝ), x) : ℝ × E) = ∑ i, c i • ((0 : ℝ), b i) := by
    have h := congrArg (LinearMap.inr ℝ ℝ E) hx
    simpa only [LinearMap.coe_inr, map_sum, map_smul] using h
  have hn : ‖x‖ ^ 2 = ∑ i, c i ^ 2 := by
    rw [hc, ← b.repr.norm_map x, EuclideanSpace.norm_sq_eq]
    exact Finset.sum_congr rfl fun i _ => by rw [Real.norm_eq_abs, sq_abs]
  have hB : B (0, x) (0, x) = ∑ i, ∑ j, c i * c j * B (0, b i) (0, b j) := by
    rw [hT]
    simp only [map_sum, map_smul, LinearMap.sum_apply, LinearMap.smul_apply, smul_eq_mul,
      Finset.mul_sum]
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring
  have hsq : ∑ i, c i ^ 2 = ∑ i, ∑ j, c i * c j * (if i = j then (1 : ℝ) else 0) := by
    refine Finset.sum_congr rfl fun i _ => ?_
    simp only [mul_ite, mul_one, mul_zero, Finset.sum_ite_eq, Finset.mem_univ, ite_true]
    ring
  have hsum : B (0, x) (0, x) + ‖x‖ ^ 2
      = ∑ i, ∑ j, c i * c j * (B (0, b i) (0, b j) + (if i = j then 1 else 0)) := by
    rw [hB, hn, hsq, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun j _ => by ring
  by_cases hne : Nonempty ι
  · obtain ⟨i₀⟩ := hne
    have hη' : 0 ≤ η := (abs_nonneg _).trans (hη i₀ i₀)
    have hbound : |B (0, x) (0, x) + ‖x‖ ^ 2| ≤ η * (∑ i, |c i|) ^ 2 := by
      rw [hsum, sq, Finset.sum_mul_sum, Finset.mul_sum]
      refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun i _ => ?_)
      rw [Finset.mul_sum]
      refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun j _ => ?_)
      rw [abs_mul, abs_mul, mul_comm η]
      exact mul_le_mul_of_nonneg_left (hη i j) (mul_nonneg (abs_nonneg _) (abs_nonneg _))
    have hcs : (∑ i, |c i|) ^ 2 ≤ Fintype.card ι * ∑ i, |c i| ^ 2 := by
      have := Finset.sum_mul_sq_le_sq_mul_sq (Finset.univ : Finset ι) (fun _ => (1 : ℝ))
        (fun i => |c i|)
      simpa using this
    have habs : ∑ i, |c i| ^ 2 = ‖x‖ ^ 2 := by
      rw [hn]
      exact Finset.sum_congr rfl fun i _ => sq_abs _
    calc |B (0, x) (0, x) + ‖x‖ ^ 2| ≤ η * (∑ i, |c i|) ^ 2 := hbound
      _ ≤ η * (Fintype.card ι * ∑ i, |c i| ^ 2) := mul_le_mul_of_nonneg_left hcs hη'
      _ = Fintype.card ι * η * ‖x‖ ^ 2 := by rw [habs]; ring
  · rw [not_nonempty_iff] at hne
    have h0 : B (0, x) (0, x) + ‖x‖ ^ 2 = 0 := by
      rw [hsum]
      simp
    rw [h0, abs_zero, Fintype.card_eq_zero]
    simp

/-- So the form is negative on every nonzero spatial vector when `d η < 1`. -/
theorem form_neg_of_basis_entries {ι : Type*} [Fintype ι] [DecidableEq ι]
    (b : OrthonormalBasis ι ℝ E) {η : ℝ}
    (hη : ∀ i j, |B (0, b i) (0, b j) + (if i = j then 1 else 0)| ≤ η)
    (hd : Fintype.card ι * η < 1) {x : E} (hx : x ≠ 0) : B (0, x) (0, x) < 0 := by
  have h := (abs_le.1 (form_spatial_of_basis_entries b hη x)).2
  have hx0 : 0 < ‖x‖ ^ 2 := by
    have := norm_pos_iff.2 hx
    positivity
  nlinarith only [h, hx0, hd]

end CSD.RecordLayer
