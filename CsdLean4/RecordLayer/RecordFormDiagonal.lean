/-
Copyright (c) 2026 Zayn Blore. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zayn Blore
-/
module

public import CsdLean4.RecordLayer.RecordFormAxes

/-!
# The form on space from readings along the axes and the face diagonals

**Category:** 7-SigmaLayer (the record layer; the geometry half of records→spacetime).
BACKLOG #446 remainder (vi)(a), #447 (RS9). No new assumption; linear algebra of a symmetric
form on `ℝ × E`.

`axis_readings_do_not_fix_form` (UD-422) shows that readings along the axes leave the mixed
spatial entries of the form open. `torus_diagonal_clock_reading` (UD-427) gives a reading
along each face diagonal, at the speed `4√2/9`: the leg `(1, (4/9) (n₁ + n₂))` with the value
`(7/9)² = 49/81`. This file says what those readings fix, together with the axis readings at
the speed `3/5`.

* ★★ `form_entry_of_leg_readings` — **legs `(1, ±w)` at any speed fix the entry on `w`** within
  `5ε/4`;
* ★★★ `form_cross_of_diagonal_legs` — **two axes and the diagonal between them fix the mixed
  entry: `|B (0, n₁) (0, n₂)| ≤ 7ε`**;
* ★★★ `form_spatial_of_axis_and_diagonal_legs` — **axes and face diagonals of an orthonormal
  basis give `|B (0, x) (0, x) + ‖x‖²| ≤ 7 d ε ‖x‖²` on all of space**, the time entry within
  `ε/4` of `1`, and a form negative on space when `7 d ε < 1`.

## Exact scope

* **The readings are hypotheses on a form**, as in `RecordLayer/RecordFormAxes.lean`. The
  counts behind them are derived from the flow: along the axes in
  `RecordLayer/SecondAxisClocks.lean`, along the face diagonals in
  `RecordLayer/DiagonalClock.lean`. Nothing here builds the form from those counts.
* **Two speeds.** The axis legs are at `3/5` and the diagonal legs at `4√2/9`, the speeds of
  the two clocks; the lemmas use each leg at its own speed.
* **One error `ε` for all legs**, as a fraction of the squared duration.
* The mixed entries of time with space are those of `form_entries_of_leg_readings`, at most
  `5ε/6` on each axis, and are not restated.

References: `specs/BACKLOG.md` #446, #447; `specs/unified-record-spacetime-plan.md` (UD-421,
UD-422, UD-427, UD-428); `RecordLayer/RecordFormAxes.lean` (`axis_readings_do_not_fix_form`,
`abs_form_cross_le_of_diagonal`, `form_spatial_of_basis_entries`);
`RecordLayer/RecordFormDirections.lean` (`form_entries_of_leg_readings`);
`RecordLayer/DiagonalClock.lean` (`torus_diagonal_clock_reading`, `properTime_diag`);
`specs/future-work.md`.
-/

@[expose] public section

open scoped RealInnerProductSpace

noncomputable section

namespace CSD.RecordLayer

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  {B : (ℝ × E) →ₗ[ℝ] (ℝ × E) →ₗ[ℝ] ℝ} {ε : ℝ}

/-- ★★ **Readings on the legs `(1, w)` and `(1, −w)`, at any speed, fix the form's entry on
`w`.** For a symmetric form whose values on `(1, ±w)` are within `ε` of `1 − ‖w‖²` and whose
value on `(2, 0)` is within `ε` of `4`: `|B (0, w) (0, w) + ‖w‖²| ≤ 5ε/4`. -/
theorem form_entry_of_leg_readings (hsym : ∀ x y, B x y = B y x) {w : E}
    (hp : |B (1, w) (1, w) - (1 - ‖w‖ ^ 2)| ≤ ε)
    (hm : |B (1, -w) (1, -w) - (1 - ‖w‖ ^ 2)| ≤ ε) (h0 : |B (2, 0) (2, 0) - 4| ≤ ε) :
    |B (0, w) (0, w) + ‖w‖ ^ 2| ≤ 5 * ε / 4 := by
  have e1 : (((1 : ℝ), w) : ℝ × E) = (1, 0) + ((0 : ℝ), w) := by
    refine Prod.ext ?_ ?_ <;> simp
  have e2 : (((1 : ℝ), -w) : ℝ × E) = (1, 0) + (-1 : ℝ) • ((0 : ℝ), w) := by
    refine Prod.ext ?_ ?_ <;> simp
  have e3 : (((2 : ℝ), (0 : E)) : ℝ × E) = (2 : ℝ) • ((1 : ℝ), (0 : E)) := by
    refine Prod.ext ?_ ?_ <;> simp
  rw [e1] at hp
  rw [e2] at hm
  rw [e3] at h0
  simp only [map_add, map_smul, LinearMap.add_apply, LinearMap.smul_apply, smul_eq_mul] at hp hm h0
  rw [hsym (0, w) (1, 0)] at hp hm
  have a := abs_le.1 hp
  have b := abs_le.1 hm
  have c := abs_le.1 h0
  rw [abs_le]
  constructor <;> linarith only [a.1, a.2, b.1, b.2, c.1, c.2]

/-- ★★★ **Readings along two axes and along the diagonal between them fix the mixed entry.** For
orthonormal `n₁`, `n₂` and a symmetric form whose values on the legs `(1, ±(3/5) n₁)`,
`(1, ±(3/5) n₂)` are within `ε` of `16/25`, on the diagonal legs `(1, ±(4/9) (n₁ + n₂))` within
`ε` of `49/81`, and on `(2, 0)` within `ε` of `4`: `|B (0, n₁) (0, n₂)| ≤ 7ε`. -/
theorem form_cross_of_diagonal_legs (hsym : ∀ x y, B x y = B y x) {n₁ n₂ : E}
    (h1 : ‖n₁‖ = 1) (h2 : ‖n₂‖ = 1) (h12 : ⟪n₁, n₂⟫ = 0)
    (hp1 : |B (1, (3 / 5 : ℝ) • n₁) (1, (3 / 5 : ℝ) • n₁) - 16 / 25| ≤ ε)
    (hm1 : |B (1, (3 / 5 : ℝ) • (-n₁)) (1, (3 / 5 : ℝ) • (-n₁)) - 16 / 25| ≤ ε)
    (hp2 : |B (1, (3 / 5 : ℝ) • n₂) (1, (3 / 5 : ℝ) • n₂) - 16 / 25| ≤ ε)
    (hm2 : |B (1, (3 / 5 : ℝ) • (-n₂)) (1, (3 / 5 : ℝ) • (-n₂)) - 16 / 25| ≤ ε)
    (hpd : |B (1, (4 / 9 : ℝ) • (n₁ + n₂)) (1, (4 / 9 : ℝ) • (n₁ + n₂)) - 49 / 81| ≤ ε)
    (hmd : |B (1, (4 / 9 : ℝ) • (-(n₁ + n₂))) (1, (4 / 9 : ℝ) • (-(n₁ + n₂))) - 49 / 81| ≤ ε)
    (h0 : |B (2, 0) (2, 0) - 4| ≤ ε) :
    |B (0, n₁) (0, n₂)| ≤ 7 * ε := by
  have hε0 : 0 ≤ ε := (abs_nonneg _).trans h0
  obtain ⟨-, -, k1⟩ := form_entries_of_leg_readings hsym hp1 hm1 h0
  obtain ⟨-, -, k2⟩ := form_entries_of_leg_readings hsym hp2 hm2 h0
  have hn : ‖(4 / 9 : ℝ) • (n₁ + n₂)‖ ^ 2 = 32 / 81 := by
    rw [norm_smul, mul_pow, norm_add_sq_real, h1, h2, h12]
    norm_num
  have hv : (1 : ℝ) - ‖(4 / 9 : ℝ) • (n₁ + n₂)‖ ^ 2 = 49 / 81 := by rw [hn]; norm_num
  rw [smul_neg] at hmd
  have kd := form_entry_of_leg_readings hsym (by rw [hv]; exact hpd) (by rw [hv]; exact hmd) h0
  rw [hn] at kd
  have e : (((0 : ℝ), (4 / 9 : ℝ) • (n₁ + n₂)) : ℝ × E)
      = (4 / 9 : ℝ) • (((0 : ℝ), n₁) + ((0 : ℝ), n₂)) := by
    refine Prod.ext ?_ ?_ <;> simp
  rw [e] at kd
  simp only [map_add, map_smul, LinearMap.add_apply, LinearMap.smul_apply, smul_eq_mul] at kd
  rw [hsym (0, n₂) (0, n₁)] at kd
  have a := abs_le.1 k1
  have b := abs_le.1 k2
  have c := abs_le.1 kd
  rw [abs_le]
  constructor <;> linarith only [a.1, a.2, b.1, b.2, c.1, c.2, hε0]

/-- ★★★ **Readings along the axes and the face diagonals of an orthonormal basis give the form
on every spatial vector.** A symmetric form whose values on the legs `(1, ±(3/5) b_i)` are
within `ε` of `16/25`, on the diagonal legs `(1, ±(4/9) (b_i + b_j))`, `i ≠ j`, within `ε` of
`49/81`, and on `(2, 0)` within `ε` of `4`: it is within `ε/4` of `1` on the time axis, and
`|B (0, x) (0, x) + ‖x‖²| ≤ 7 d ε ‖x‖²` for every `x`, `d` the dimension; so it is negative on
every nonzero spatial vector when `7 d ε < 1`. -/
theorem form_spatial_of_axis_and_diagonal_legs {ι : Type*} [Fintype ι] [DecidableEq ι]
    (b : OrthonormalBasis ι ℝ E) (hsym : ∀ x y, B x y = B y x)
    (hpa : ∀ i, |B (1, (3 / 5 : ℝ) • b i) (1, (3 / 5 : ℝ) • b i) - 16 / 25| ≤ ε)
    (hma : ∀ i, |B (1, (3 / 5 : ℝ) • (-b i)) (1, (3 / 5 : ℝ) • (-b i)) - 16 / 25| ≤ ε)
    (hpd : ∀ i j, i ≠ j →
      |B (1, (4 / 9 : ℝ) • (b i + b j)) (1, (4 / 9 : ℝ) • (b i + b j)) - 49 / 81| ≤ ε)
    (hmd : ∀ i j, i ≠ j →
      |B (1, (4 / 9 : ℝ) • (-(b i + b j))) (1, (4 / 9 : ℝ) • (-(b i + b j))) - 49 / 81| ≤ ε)
    (h0 : |B (2, 0) (2, 0) - 4| ≤ ε) :
    |B (1, 0) (1, 0) - 1| ≤ ε / 4
      ∧ (∀ x : E, |B (0, x) (0, x) + ‖x‖ ^ 2| ≤ Fintype.card ι * (7 * ε) * ‖x‖ ^ 2)
      ∧ (Fintype.card ι * (7 * ε) < 1 → ∀ x : E, x ≠ 0 → B (0, x) (0, x) < 0) := by
  have hε0 : 0 ≤ ε := (abs_nonneg _).trans h0
  have hη : ∀ i j, |B (0, b i) (0, b j) + (if i = j then 1 else 0)| ≤ 7 * ε := fun i j => by
    by_cases hij : i = j
    · subst hij
      obtain ⟨-, -, k1⟩ := form_entries_of_leg_readings hsym (hpa i) (hma i) h0
      simp only [↓reduceIte]
      linarith
    · simp only [hij, ↓reduceIte, add_zero]
      exact form_cross_of_diagonal_legs hsym (b.orthonormal.1 i) (b.orthonormal.1 j)
        (b.orthonormal.2 hij) (hpa i) (hma i) (hpa j) (hma j) (hpd i j hij) (hmd i j hij) h0
  refine ⟨?_, form_spatial_of_basis_entries b hη,
    fun hd x hx => form_neg_of_basis_entries b hη hd hx⟩
  have e3 : (((2 : ℝ), (0 : E)) : ℝ × E) = (2 : ℝ) • ((1 : ℝ), (0 : E)) := by
    refine Prod.ext ?_ ?_ <;> simp
  rw [e3] at h0
  simp only [map_smul, LinearMap.smul_apply, smul_eq_mul] at h0
  have c := abs_le.1 h0
  rw [abs_le]
  constructor <;> linarith only [c.1, c.2]

end CSD.RecordLayer

end
