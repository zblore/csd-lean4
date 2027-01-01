/-
Copyright (c) 2026 Zayn Blore. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zayn Blore
-/
module

public import CsdLean4.RecordLayer.FormFromReadings

/-!
# A form on `3 + 1` dimensions from six triangles of clock readings

**Category:** 7-SigmaLayer (the record layer; the geometry half of records→spacetime).
BACKLOG #447 (work package 1 in `3 + 1`; node N9 of
`specs/operational-spacetime-architecture.md`), towards #298 and #446. No new assumption; this
module is real arithmetic.

A triangle of events in a direction `n` has three readings: `a` along the out leg
`T (t + (3/5) n)`, `b` along the back leg `T (t − (3/5) n)`, `c` along their sum `2T t`. A
symmetric bilinear form with those squares has `B(t, t) = c²/(4T²)`,
`B(n, n) = (25/36)(2a² + 2b² − c²)/T²` and `B(t, n) = (5/12)(a² − b²)/T²`. So one triangle
fixes the form on the plane of `t` and `n`, with one speed. Three directions that span give
every entry but the three between different space directions; a quadratic form on space is
fixed by its values on six directions, so triangles along the three axes and along
`(2, 2, 1)/3`, `(2, 1, 2)/3`, `(1, 2, 2)/3` give all ten entries.

* `triTT`, `triQ`, `triTN` — the three entries from one triangle;
* ★★ `triangle_form_entries` — **a symmetric form with the three squares has those entries**;
* ★★ `form_cross_eq` — **the entry between two axes from the form's values on the three axes
  and the three oblique directions**;
* `mink4`, `form4`, `gram6` — the Minkowski entries, a form from its entries, and the entries
  from the eighteen readings of six triangles;
* ★★ `abs_gram6_sub_le` — **readings within `δ` of `(4/5) T`, `(4/5) T`, `2T` in each of the six
  triangles give entries within `14 δ (4T + δ)/T²` of the Minkowski ones**;
* ★★★ `form4_lorentzian_of_near` — **a symmetric form whose entries are within `ε < 1/3` of the
  Minkowski ones is positive on the time axis and negative on every nonzero vector orthogonal
  to it**: signature `(1, 3)`.

## Exact scope

* **The form is a definition and fits the readings it is built from.** Of the eighteen
  readings ten combinations are used; the six resting readings give six values of one entry and
  the three oblique triangles three more values of `B(t, n)`. Those eight agreements are tests
  of the form. They are not stated here; they are `RecordLayer/FormTestsSixTriangles.lean`
  (UD-557).
* **`abs_gram6_sub_le` compares with the Minkowski entries**, in the unit in which the
  limiting speed is `1` and the legs have the speed `3/5`; that speed is supplied.
* **The signature is from nearness to the Minkowski entries**, not from the readings' gaps
  alone as in a plane (`recForm_two_lorentzian`).

References: `specs/BACKLOG.md` #447, #446, #298; `specs/operational-spacetime-architecture.md`
(N8, N9, F2); `RecordLayer/FormFromReadings.lean` (`recForm`, `recForm_two_lorentzian`);
`RecordLayer/ApproximateSeparation.lean` (`abs_sq_sub_sq_le_of_near`);
`RecordLayer/HyperbolicNorm.lean` (`hyperbolicNorm_lorentzian`); `specs/future-work.md`.
-/

@[expose] public section

noncomputable section

namespace CSD.RecordLayer

/-! ### One triangle -/

/-- The entry on the time axis from the resting reading `c`: `c²/(4T²)`. -/
def triTT (c T : ℝ) : ℝ := c ^ 2 / (4 * T ^ 2)

/-- The entry on the direction of the triangle: `(25/36)(2a² + 2b² − c²)/T²`. -/
def triQ (a b c T : ℝ) : ℝ := (2 * a ^ 2 + 2 * b ^ 2 - c ^ 2) * 25 / (36 * T ^ 2)

/-- The entry between the time axis and the direction: `(5/12)(a² − b²)/T²`. -/
def triTN (a b T : ℝ) : ℝ := 5 * (a ^ 2 - b ^ 2) / (12 * T ^ 2)

/-- ★★ **The entries of a form from one triangle.** A symmetric bilinear form whose values on
the out leg `T (t + (3/5) n)`, the back leg `T (t − (3/5) n)` and their sum are `a²`, `b²`,
`c²` has `B(t, t) = triTT`, `B(n, n) = triQ` and `B(t, n) = triTN`. -/
theorem triangle_form_entries {V : Type*} [AddCommGroup V] [Module ℝ V]
    (B : V →ₗ[ℝ] V →ₗ[ℝ] ℝ) (hB : ∀ x y, B x y = B y x) {t n : V} {T a b c : ℝ} (hT : T ≠ 0)
    (ha : B (T • (t + (3 / 5 : ℝ) • n)) (T • (t + (3 / 5 : ℝ) • n)) = a ^ 2)
    (hb : B (T • (t - (3 / 5 : ℝ) • n)) (T • (t - (3 / 5 : ℝ) • n)) = b ^ 2)
    (hc : B (T • (t + (3 / 5 : ℝ) • n) + T • (t - (3 / 5 : ℝ) • n))
      (T • (t + (3 / 5 : ℝ) • n) + T • (t - (3 / 5 : ℝ) • n)) = c ^ 2) :
    B t t = triTT c T ∧ B n n = triQ a b c T ∧ B t n = triTN a b T := by
  have hnt := hB n t
  simp only [map_add, map_sub, map_smul, LinearMap.add_apply, LinearMap.sub_apply,
    LinearMap.smul_apply, smul_eq_mul, hnt] at ha hb hc
  have hT2 : T ^ 2 ≠ 0 := pow_ne_zero 2 hT
  refine ⟨?_, ?_, ?_⟩
  · rw [triTT, eq_div_iff (by positivity)]
    linarith
  · rw [triQ, eq_div_iff (by positivity)]
    linarith
  · rw [triTN, eq_div_iff (by positivity)]
    linarith

/-- ★★ **The entry between two axes from six directions.** For a symmetric bilinear form and
three vectors `x`, `y`, `z`, with `u₁ = (2x + 2y + z)/3`, `u₂ = (2x + y + 2z)/3`,
`u₃ = (x + 2y + 2z)/3` and `r_i = 9 B(u_i, u_i)` less the axes' part:
`B(x, y) = (3 r₁ − r₂ − r₃)/16`. -/
theorem form_cross_eq {V : Type*} [AddCommGroup V] [Module ℝ V] (B : V →ₗ[ℝ] V →ₗ[ℝ] ℝ)
    (hB : ∀ x y, B x y = B y x) (x y z : V) :
    B x y
      = (3 * (9 * B ((1 / 3 : ℝ) • (2 • x + 2 • y + z)) ((1 / 3 : ℝ) • (2 • x + 2 • y + z))
              - 4 * B x x - 4 * B y y - B z z)
          - (9 * B ((1 / 3 : ℝ) • (2 • x + y + 2 • z)) ((1 / 3 : ℝ) • (2 • x + y + 2 • z))
              - 4 * B x x - B y y - 4 * B z z)
          - (9 * B ((1 / 3 : ℝ) • (x + 2 • y + 2 • z)) ((1 / 3 : ℝ) • (x + 2 • y + 2 • z))
              - B x x - 4 * B y y - 4 * B z z)) / 16 := by
  have h1 := hB y x
  have h2 := hB z x
  have h3 := hB z y
  simp only [map_add, map_smul, LinearMap.add_apply, LinearMap.smul_apply, smul_eq_mul,
    two_smul, h1, h2, h3]
  ring

/-! ### The entries from six triangles -/

/-- The Minkowski entries: `1` on the time axis, `−1` on each space axis. -/
def mink4 (i j : Fin 4) : ℝ := if i = j then (if i = 0 then 1 else -1) else 0

/-- A bilinear form on `ℝ⁴` from its entries. -/
def form4 (g : Fin 4 → Fin 4 → ℝ) (v w : Fin 4 → ℝ) : ℝ := ∑ i, ∑ j, g i j * v i * w j

/-- **The entries of the `3 + 1` form of six triangles.** The readings `a j`, `b j`, `c j` of
the triangle in direction `j`: `0, 1, 2` the three axes, `3, 4, 5` the directions
`(2, 2, 1)/3`, `(2, 1, 2)/3`, `(1, 2, 2)/3`. The time entries are those of the axes' triangles;
the entries between two axes are from `form_cross_eq`. -/
def gram6 (a b c : Fin 6 → ℝ) (T : ℝ) (i j : Fin 4) : ℝ :=
  let qx := triQ (a 0) (b 0) (c 0) T
  let qy := triQ (a 1) (b 1) (c 1) T
  let qz := triQ (a 2) (b 2) (c 2) T
  let r1 := 9 * triQ (a 3) (b 3) (c 3) T - 4 * qx - 4 * qy - qz
  let r2 := 9 * triQ (a 4) (b 4) (c 4) T - 4 * qx - qy - 4 * qz
  let r3 := 9 * triQ (a 5) (b 5) (c 5) T - qx - 4 * qy - 4 * qz
  ![![triTT (c 0) T, triTN (a 0) (b 0) T, triTN (a 1) (b 1) T, triTN (a 2) (b 2) T],
    ![triTN (a 0) (b 0) T, qx, (3 * r1 - r2 - r3) / 16, (3 * r2 - r1 - r3) / 16],
    ![triTN (a 1) (b 1) T, (3 * r1 - r2 - r3) / 16, qy, (3 * r3 - r1 - r2) / 16],
    ![triTN (a 2) (b 2) T, (3 * r2 - r1 - r3) / 16, (3 * r3 - r1 - r2) / 16, qz]] i j

theorem gram6_symm (a b c : Fin 6 → ℝ) (T : ℝ) (i j : Fin 4) :
    gram6 a b c T i j = gram6 a b c T j i := by
  fin_cases i <;> fin_cases j <;> rfl

/-- One triangle's entries near the Minkowski ones. -/
theorem tri_entries_near {a b c T δ : ℝ} (hT : 0 < T)
    (ha : |a - 4 / 5 * T| ≤ δ) (hb : |b - 4 / 5 * T| ≤ δ) (hc : |c - 2 * T| ≤ δ) :
    |triTT c T - 1| ≤ δ * (4 * T + δ) / (4 * T ^ 2)
      ∧ |triQ a b c T - -1| ≤ 125 * (δ * (4 * T + δ)) / (36 * T ^ 2)
      ∧ |triTN a b T| ≤ 5 * (δ * (4 * T + δ)) / (6 * T ^ 2) := by
  have hδ0 : 0 ≤ δ := (abs_nonneg _).trans ha
  have hη : ∀ {r m : ℝ}, 0 ≤ m → m ≤ 2 * T → |r - m| ≤ δ → |r ^ 2 - m ^ 2| ≤ δ * (4 * T + δ) :=
    fun hm hmT hr => (abs_sq_sub_sq_le_of_near hm hr).trans
      (mul_le_mul_of_nonneg_left (by linarith) hδ0)
  have sa := abs_le.1 (hη (by positivity : (0 : ℝ) ≤ 4 / 5 * T) (by linarith) ha)
  have sb := abs_le.1 (hη (by positivity : (0 : ℝ) ≤ 4 / 5 * T) (by linarith) hb)
  have sc := abs_le.1 (hη (by positivity : (0 : ℝ) ≤ 2 * T) le_rfl hc)
  have hT2 : (0 : ℝ) < T ^ 2 := by positivity
  refine ⟨?_, ?_, ?_⟩
  · have e : triTT c T - 1 = (c ^ 2 - (2 * T) ^ 2) / (4 * T ^ 2) := by
      rw [triTT]
      field_simp
      ring
    rw [e, abs_div, abs_of_pos (by positivity : (0 : ℝ) < 4 * T ^ 2)]
    exact div_le_div_of_nonneg_right (abs_le.2 sc) (by positivity)
  · have e : triQ a b c T - -1
        = (2 * (a ^ 2 - (4 / 5 * T) ^ 2) + 2 * (b ^ 2 - (4 / 5 * T) ^ 2)
            - (c ^ 2 - (2 * T) ^ 2)) * 25 / (36 * T ^ 2) := by
      rw [triQ]
      field_simp
      ring
    rw [e, abs_div, abs_of_pos (by positivity : (0 : ℝ) < 36 * T ^ 2)]
    refine div_le_div_of_nonneg_right ?_ (by positivity)
    rw [abs_le]
    constructor <;> linarith [sa.1, sa.2, sb.1, sb.2, sc.1, sc.2]
  · have e : triTN a b T
        = 5 * ((a ^ 2 - (4 / 5 * T) ^ 2) - (b ^ 2 - (4 / 5 * T) ^ 2)) / (12 * T ^ 2) := by
      rw [triTN]
      ring
    rw [e, abs_div, abs_of_pos (by positivity : (0 : ℝ) < 12 * T ^ 2),
      div_le_div_iff₀ (by positivity) (by positivity)]
    have h : |5 * ((a ^ 2 - (4 / 5 * T) ^ 2) - (b ^ 2 - (4 / 5 * T) ^ 2))|
        ≤ 10 * (δ * (4 * T + δ)) := by
      rw [abs_le]
      constructor <;> linarith [sa.1, sa.2, sb.1, sb.2]
    nlinarith [mul_le_mul_of_nonneg_right h (by positivity : (0 : ℝ) ≤ 6 * T ^ 2)]

/-- ★★ **The entries of six triangles near the Minkowski ones.** If in each of the six
triangles the readings are within `δ` of `(4/5) T`, `(4/5) T` and `2T`, every entry of
`gram6` is within `14 δ (4T + δ)/T²` of the Minkowski entry. -/
theorem abs_gram6_sub_le {a b c : Fin 6 → ℝ} {T δ : ℝ} (hT : 0 < T)
    (ha : ∀ j, |a j - 4 / 5 * T| ≤ δ) (hb : ∀ j, |b j - 4 / 5 * T| ≤ δ)
    (hc : ∀ j, |c j - 2 * T| ≤ δ) (i j : Fin 4) :
    |gram6 a b c T i j - mink4 i j| ≤ 14 * (δ * (4 * T + δ)) / T ^ 2 := by
  have hδ0 : 0 ≤ δ := (abs_nonneg _).trans (ha 0)
  have hT2 : (0 : ℝ) < T ^ 2 := by positivity
  obtain ⟨E, hE⟩ : ∃ E : ℝ, E = δ * (4 * T + δ) / T ^ 2 := ⟨_, rfl⟩
  have hE0 : 0 ≤ E := by rw [hE]; positivity
  have h := fun m => tri_entries_near hT (ha m) (hb m) (hc m)
  have e1 : δ * (4 * T + δ) / (4 * T ^ 2) = E / 4 := by rw [hE]; field_simp
  have e2 : 125 * (δ * (4 * T + δ)) / (36 * T ^ 2) = 125 / 36 * E := by rw [hE]; field_simp
  have e3 : 5 * (δ * (4 * T + δ)) / (6 * T ^ 2) = 5 / 6 * E := by rw [hE]; field_simp
  have e4 : 14 * (δ * (4 * T + δ)) / T ^ 2 = 14 * E := by rw [hE]; field_simp
  simp only [e1, e2, e3] at h
  rw [e4]
  have t0 := abs_le.1 (h 0).1
  have q0 := abs_le.1 (h 0).2.1
  have q1 := abs_le.1 (h 1).2.1
  have q2 := abs_le.1 (h 2).2.1
  have q3 := abs_le.1 (h 3).2.1
  have q4 := abs_le.1 (h 4).2.1
  have q5 := abs_le.1 (h 5).2.1
  have n0 := abs_le.1 (h 0).2.2
  have n1 := abs_le.1 (h 1).2.2
  have n2 := abs_le.1 (h 2).2.2
  fin_cases i <;> fin_cases j <;>
    simp only [gram6, mink4, Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.cons_val, Fin.isValue, ↓reduceIte, Fin.reduceEq,
      one_ne_zero, sub_zero] <;>
    rw [abs_le] <;> constructor <;> linarith

/-! ### The signature -/

/-- For `|c| ≤ ε`: `2 c x y ≤ ε (x² + y²)`. -/
theorem two_mul_mul_le {c ε x y : ℝ} (hc : |c| ≤ ε) : 2 * c * x * y ≤ ε * (x ^ 2 + y ^ 2) := by
  have h := abs_le.1 hc
  nlinarith [mul_nonneg (by linarith [h.2] : (0 : ℝ) ≤ ε - c) (sq_nonneg (x + y)),
    mul_nonneg (by linarith [h.1] : (0 : ℝ) ≤ ε + c) (sq_nonneg (x - y))]

/-- ★★★ **A form near the Minkowski one has its signature.** A symmetric form on `ℝ⁴` whose
entries are within `ε < 1/3` of the Minkowski entries is positive on the time axis and negative
on every nonzero vector orthogonal to the time axis. -/
theorem form4_lorentzian_of_near {g : Fin 4 → Fin 4 → ℝ} {ε : ℝ} (hε : ε < 1 / 3)
    (hsym : ∀ i j, g i j = g j i) (h : ∀ i j, |g i j - mink4 i j| ≤ ε) :
    0 < form4 g (Pi.single 0 1) (Pi.single 0 1)
      ∧ ∀ w : Fin 4 → ℝ, w ≠ 0 → form4 g w (Pi.single 0 1) = 0 → form4 g w w < 0 := by
  have hε0 : 0 ≤ ε := (abs_nonneg _).trans (h 0 0)
  have m00 : mink4 0 0 = 1 := by simp [mink4]
  have m11 : mink4 1 1 = -1 := by simp [mink4]
  have m22 : mink4 2 2 = -1 := by simp [mink4]
  have m33 : mink4 3 3 = -1 := by simp [mink4]
  have m12 : mink4 1 2 = 0 := by simp [mink4]
  have m13 : mink4 1 3 = 0 := by simp [mink4]
  have m23 : mink4 2 3 = 0 := by simp [mink4]
  have g00 := abs_le.1 (h 0 0)
  have g11 := abs_le.1 (h 1 1)
  have g22 := abs_le.1 (h 2 2)
  have g33 := abs_le.1 (h 3 3)
  have g12 := h 1 2
  have g13 := h 1 3
  have g23 := h 2 3
  rw [m00] at g00
  rw [m11] at g11
  rw [m22] at g22
  rw [m33] at g33
  rw [m12, sub_zero] at g12
  rw [m13, sub_zero] at g13
  rw [m23, sub_zero] at g23
  constructor
  · simp only [form4, Fin.sum_univ_four, Pi.single_apply]
    simp
    linarith [g00.1]
  · intro w hw hw0
    simp only [form4, Fin.sum_univ_four, Pi.single_apply] at hw0 ⊢
    simp at hw0
    have s10 := hsym 1 0
    have s20 := hsym 2 0
    have s30 := hsym 3 0
    have s21 := hsym 2 1
    have s31 := hsym 3 1
    have s32 := hsym 3 2
    rw [s10, s20, s30] at hw0
    rw [s10, s20, s30, s21, s31, s32]
    have c12 := two_mul_mul_le (x := w 1) (y := w 2) g12
    have c13 := two_mul_mul_le (x := w 1) (y := w 3) g13
    have c23 := two_mul_mul_le (x := w 2) (y := w 3) g23
    have hpos : 0 < w 0 ^ 2 + w 1 ^ 2 + w 2 ^ 2 + w 3 ^ 2 := by
      by_contra hcon
      have hz : w 0 ^ 2 + w 1 ^ 2 + w 2 ^ 2 + w 3 ^ 2 = 0 :=
        le_antisymm (not_lt.1 hcon) (by positivity)
      have z0 : w 0 ^ 2 = 0 := by
        linarith [sq_nonneg (w 0), sq_nonneg (w 1), sq_nonneg (w 2), sq_nonneg (w 3)]
      have z1 : w 1 ^ 2 = 0 := by
        linarith [sq_nonneg (w 0), sq_nonneg (w 1), sq_nonneg (w 2), sq_nonneg (w 3)]
      have z2 : w 2 ^ 2 = 0 := by
        linarith [sq_nonneg (w 0), sq_nonneg (w 1), sq_nonneg (w 2), sq_nonneg (w 3)]
      have z3 : w 3 ^ 2 = 0 := by
        linarith [sq_nonneg (w 0), sq_nonneg (w 1), sq_nonneg (w 2), sq_nonneg (w 3)]
      apply hw
      funext i
      fin_cases i
      · exact pow_eq_zero_iff (two_ne_zero) |>.1 z0
      · exact pow_eq_zero_iff (two_ne_zero) |>.1 z1
      · exact pow_eq_zero_iff (two_ne_zero) |>.1 z2
      · exact pow_eq_zero_iff (two_ne_zero) |>.1 z3
    have key : g 0 0 * w 0 * w 0 + g 0 1 * w 0 * w 1 + g 0 2 * w 0 * w 2 + g 0 3 * w 0 * w 3
        + (g 0 1 * w 1 * w 0 + g 1 1 * w 1 * w 1 + g 1 2 * w 1 * w 2 + g 1 3 * w 1 * w 3)
        + (g 0 2 * w 2 * w 0 + g 1 2 * w 2 * w 1 + g 2 2 * w 2 * w 2 + g 2 3 * w 2 * w 3)
        + (g 0 3 * w 3 * w 0 + g 1 3 * w 3 * w 1 + g 2 3 * w 3 * w 2 + g 3 3 * w 3 * w 3)
        = -(g 0 0 * w 0 ^ 2) + (g 1 1 * w 1 ^ 2 + g 2 2 * w 2 ^ 2 + g 3 3 * w 3 ^ 2
          + 2 * g 1 2 * w 1 * w 2 + 2 * g 1 3 * w 1 * w 3 + 2 * g 2 3 * w 2 * w 3) := by
      linear_combination 2 * w 0 * hw0
    rw [key]
    have a0 := mul_nonneg (by linarith [g00.1] : (0 : ℝ) ≤ g 0 0 - (1 - ε)) (sq_nonneg (w 0))
    have a1 := mul_nonneg (by linarith [g11.2] : (0 : ℝ) ≤ -1 + ε - g 1 1) (sq_nonneg (w 1))
    have a2 := mul_nonneg (by linarith [g22.2] : (0 : ℝ) ≤ -1 + ε - g 2 2) (sq_nonneg (w 2))
    have a3 := mul_nonneg (by linarith [g33.2] : (0 : ℝ) ≤ -1 + ε - g 3 3) (sq_nonneg (w 3))
    have e0 := mul_nonneg hε0 (sq_nonneg (w 0))
    have hP := mul_pos (by linarith : (0 : ℝ) < 1 - 3 * ε) hpos
    linarith [a0, a1, a2, a3, e0, hP, c12, c13, c23]

end CSD.RecordLayer
