/-
Copyright (c) 2026 Zayn Blore. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zayn Blore
-/
module

public import CsdLean4.RecordLayer.ApproximateSeparation

/-!
# A bilinear form from finitely many clock readings

**Category:** 7-SigmaLayer (the record layer; the geometry half of records→spacetime).
BACKLOG #447 (work package 1; node N9 of `specs/operational-spacetime-architecture.md`), towards
#298 and #446. No new assumption; this module is linear algebra and real arithmetic.

The cone theorem (`hyperbolicNorm_lorentzian`) takes a time separation on a whole cone. Records
give finitely many readings, each with an error. This module is the finite statement. For a basis
`b` of displacements, the readings `a i` along `b i` and `c i j` along `b i + b j` are
`(n² + n)/2` numbers, and a symmetric bilinear form has that many entries: the polarization
identity turns the readings into a form.

* `recGram`, `recForm` — the Gram matrix `a i ²` on the diagonal and
  `(c i j ² − a i ² − a j ²)/2` off it, and its form;
* `recForm_basis`, `recForm_symm`, ★ `recForm_self_basis`, ★ `recForm_self_add` — the form has
  the readings' squares on `b i` and on `b i + b j`;
* ★★ `abs_form_sub_le_of_net` — **two symmetric forms whose squares agree within `η` on the net
  `b i`, `b i + b j` agree within `3η/2` on every pair of basis vectors**;
* ★ `abs_form_sub_le_of_basis` — and then within `ε (Σ|vᵢ|)(Σ|wⱼ|)` on every pair of vectors;
* ★★ `abs_recForm_sub_le` — **readings within `δ` of the square roots of a symmetric form `B₀` on
  the net, each root at most `M`, give a form within `(3/2) δ (2M + δ) (Σ|vᵢ|)(Σ|wⱼ|)` of
  `B₀`**;
* ★★ `recForm_two_lorentzian` — **in a plane, if the reading along the sum exceeds the sum of
  the two readings, the form is positive on `b 0` and negative on every nonzero vector
  orthogonal to it**;
* ★★ `recForm_two_degenerate_of_add` — **if the reading along the sum is the sum of the two
  readings, the form is degenerate** (the case of elapsed time).

## Exact scope

* **The form always exists and always fits its net.** `recForm` is a definition, and it has the
  readings' squares on the net whatever the readings are. Fitting is not a test. A test is a
  further reading, along a vector outside the net, against the form's value there; none is
  stated here.
* **`abs_recForm_sub_le` compares with a form that is given** (`B₀`, in use the Minkowski form
  of the model). It says the recorded form is near it; it does not obtain `B₀` from weaker
  conditions on the readings.
* **The signature is proved in a plane only.** In higher dimension the strict reverse triangle
  inequalities of the net do not by themselves give the signature; nothing is stated.

References: `specs/BACKLOG.md` #447, #446, #298; `specs/operational-spacetime-architecture.md`
(N8, N9, F2); `RecordLayer/HyperbolicNorm.lean` (`hypPairing`, `hyperbolicNorm_lorentzian`);
`RecordLayer/HyperbolicNormModels.lean` (`elapsed_fails_only_strict`);
`RecordLayer/ApproximateSeparation.lean` (`abs_sq_sub_sq_le_of_near`); `specs/future-work.md`.
-/

@[expose] public section

noncomputable section

namespace CSD.RecordLayer

section Net

variable {ι V : Type*} [Fintype ι] [DecidableEq ι] [AddCommGroup V] [Module ℝ V]

/-- **The Gram matrix of the readings**: `a i ²` on the diagonal and the polarization
`(c i j ² − a i ² − a j ²)/2` of the reading along `b i + b j` off it. -/
def recGram (a : ι → ℝ) (c : ι → ι → ℝ) : Matrix ι ι ℝ :=
  Matrix.of fun i j => if i = j then a i ^ 2 else (c i j ^ 2 - a i ^ 2 - a j ^ 2) / 2

/-- **The form of the readings** in the basis `b`. -/
def recForm (b : Module.Basis ι ℝ V) (a : ι → ℝ) (c : ι → ι → ℝ) : V →ₗ[ℝ] V →ₗ[ℝ] ℝ :=
  Matrix.toLinearMap₂ b b (recGram a c)

theorem recForm_basis (b : Module.Basis ι ℝ V) (a : ι → ℝ) (c : ι → ι → ℝ) (i j : ι) :
    recForm b a c (b i) (b j) = if i = j then a i ^ 2 else (c i j ^ 2 - a i ^ 2 - a j ^ 2) / 2 := by
  rw [recForm, Matrix.toLinearMap₂_apply_basis]
  rfl

omit [DecidableEq ι] in
/-- A bilinear map in coordinates. -/
theorem bilin_eq_sum (b : Module.Basis ι ℝ V) (B : V →ₗ[ℝ] V →ₗ[ℝ] ℝ) (v w : V) :
    B v w = ∑ i, ∑ j, b.repr v i * (b.repr w j * B (b i) (b j)) := by
  conv_lhs => rw [← b.sum_repr v, ← b.sum_repr w]
  simp only [map_sum, LinearMap.sum_apply, map_smul, LinearMap.smul_apply, smul_eq_mul,
    Finset.mul_sum]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring

omit [DecidableEq ι] in
/-- ★ **Two bilinear maps within `ε` on every pair of basis vectors** are within
`ε (Σ|vᵢ|)(Σ|wⱼ|)` on every pair of vectors. -/
theorem abs_form_sub_le_of_basis (b : Module.Basis ι ℝ V) (B B' : V →ₗ[ℝ] V →ₗ[ℝ] ℝ) {ε : ℝ}
    (h : ∀ i j, |B (b i) (b j) - B' (b i) (b j)| ≤ ε) (v w : V) :
    |B v w - B' v w| ≤ ε * ((∑ i, |b.repr v i|) * ∑ j, |b.repr w j|) := by
  rw [bilin_eq_sum b B, bilin_eq_sum b B', ← Finset.sum_sub_distrib, Finset.sum_mul_sum,
    Finset.mul_sum]
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun i _ => ?_)
  rw [← Finset.sum_sub_distrib, Finset.mul_sum]
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun j _ => ?_)
  rw [show b.repr v i * (b.repr w j * B (b i) (b j)) - b.repr v i * (b.repr w j * B' (b i) (b j))
      = b.repr v i * b.repr w j * (B (b i) (b j) - B' (b i) (b j)) by ring, abs_mul, abs_mul,
    mul_comm ε]
  exact mul_le_mul_of_nonneg_left (h i j) (by positivity)

omit [Fintype ι] [DecidableEq ι] in
/-- ★★ **The net determines the form.** Two symmetric bilinear maps whose squares agree within
`η` on every `b i` and every `b i + b j` agree within `3η/2` on every pair of basis vectors. -/
theorem abs_form_sub_le_of_net (b : Module.Basis ι ℝ V) {B B' : V →ₗ[ℝ] V →ₗ[ℝ] ℝ}
    (hB : ∀ x y, B x y = B y x) (hB' : ∀ x y, B' x y = B' y x) {η : ℝ}
    (h1 : ∀ i, |B (b i) (b i) - B' (b i) (b i)| ≤ η)
    (h2 : ∀ i j, |B (b i + b j) (b i + b j) - B' (b i + b j) (b i + b j)| ≤ η) (i j : ι) :
    |B (b i) (b j) - B' (b i) (b j)| ≤ 3 * η / 2 := by
  have e : ∀ C : V →ₗ[ℝ] V →ₗ[ℝ] ℝ, (∀ x y, C x y = C y x) →
      C (b i) (b j)
        = (C (b i + b j) (b i + b j) - C (b i) (b i) - C (b j) (b j)) / 2 := fun C hC => by
    simp only [map_add, LinearMap.add_apply]
    rw [hC (b j) (b i)]
    ring
  rw [e B hB, e B' hB']
  have a1 := abs_le.1 (h1 i)
  have a2 := abs_le.1 (h1 j)
  have a3 := abs_le.1 (h2 i j)
  rw [abs_le]
  constructor <;> linarith

variable (b : Module.Basis ι ℝ V) (a : ι → ℝ) (c : ι → ι → ℝ)

/-- The form of the readings is symmetric when the readings along the sums are. -/
theorem recForm_symm (hc : ∀ i j, c i j = c j i) (x y : V) :
    recForm b a c x y = recForm b a c y x := by
  rw [bilin_eq_sum b (recForm b a c) x y, bilin_eq_sum b (recForm b a c) y x, Finset.sum_comm]
  refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun i _ => ?_
  have h : recForm b a c (b i) (b j) = recForm b a c (b j) (b i) := by
    rw [recForm_basis, recForm_basis]
    by_cases hij : i = j
    · subst hij
      rfl
    · simp only [hij, Ne.symm hij, ↓reduceIte, hc i j]
      ring
  rw [h]
  ring

/-- ★ The form has the square of the reading on each basis vector. -/
theorem recForm_self_basis (i : ι) : recForm b a c (b i) (b i) = a i ^ 2 := by
  simp [recForm_basis]

/-- ★ The form has the square of the reading on each sum of two different basis vectors. -/
theorem recForm_self_add (hc : ∀ i j, c i j = c j i) {i j : ι} (hij : i ≠ j) :
    recForm b a c (b i + b j) (b i + b j) = c i j ^ 2 := by
  simp only [map_add, LinearMap.add_apply, recForm_basis, hij, Ne.symm hij, ↓reduceIte,
    hc j i]
  ring

/-- ★★ **The form of readings near a given form.** `B₀` symmetric; on the net its values are
the squares of `τ`, with `0 ≤ τ ≤ M`; the readings are within `δ` of `τ` (on the sums of two
different basis vectors only). Then the form of the
readings is within `(3/2) δ (2M + δ) (Σ|vᵢ|)(Σ|wⱼ|)` of `B₀`. -/
theorem abs_recForm_sub_le (hc : ∀ i j, c i j = c j i) {B₀ : V →ₗ[ℝ] V →ₗ[ℝ] ℝ}
    (hB₀ : ∀ x y, B₀ x y = B₀ y x) {τ₁ : ι → ℝ} {τ₂ : ι → ι → ℝ} {δ M : ℝ}
    (h1 : ∀ i, B₀ (b i) (b i) = τ₁ i ^ 2)
    (h2 : ∀ i j, i ≠ j → B₀ (b i + b j) (b i + b j) = τ₂ i j ^ 2)
    (p1 : ∀ i, 0 ≤ τ₁ i) (p2 : ∀ i j, i ≠ j → 0 ≤ τ₂ i j) (m1 : ∀ i, τ₁ i ≤ M)
    (m2 : ∀ i j, i ≠ j → τ₂ i j ≤ M)
    (r1 : ∀ i, |a i - τ₁ i| ≤ δ) (r2 : ∀ i j, i ≠ j → |c i j - τ₂ i j| ≤ δ) (v w : V) :
    |recForm b a c v w - B₀ v w|
      ≤ 3 * (δ * (2 * M + δ)) / 2 * ((∑ i, |b.repr v i|) * ∑ j, |b.repr w j|) := by
  have hδ : ∀ i, 0 ≤ δ := fun i => (abs_nonneg _).trans (r1 i)
  have sq1 : ∀ i, |a i ^ 2 - τ₁ i ^ 2| ≤ δ * (2 * M + δ) := fun i =>
    (abs_sq_sub_sq_le_of_near (p1 i) (r1 i)).trans
      (mul_le_mul_of_nonneg_left (by linarith [m1 i]) (hδ i))
  have sq2 : ∀ i j, i ≠ j → |c i j ^ 2 - τ₂ i j ^ 2| ≤ δ * (2 * M + δ) := fun i j hij =>
    (abs_sq_sub_sq_le_of_near (p2 i j hij) (r2 i j hij)).trans
      (mul_le_mul_of_nonneg_left (by linarith [m2 i j hij]) (hδ i))
  refine abs_form_sub_le_of_basis b _ _ (fun i j => ?_) v w
  by_cases hij : i = j
  · subst hij
    rw [recForm_self_basis, h1]
    have h := sq1 i
    have h0 : 0 ≤ δ * (2 * M + δ) := (abs_nonneg _).trans h
    linarith
  · have e : ∀ C : V →ₗ[ℝ] V →ₗ[ℝ] ℝ, (∀ x y, C x y = C y x) →
        C (b i) (b j)
          = (C (b i + b j) (b i + b j) - C (b i) (b i) - C (b j) (b j)) / 2 := fun C hC => by
      simp only [map_add, LinearMap.add_apply]
      rw [hC (b j) (b i)]
      ring
    rw [e _ (recForm_symm b a c hc), e _ hB₀, recForm_self_add b a c hc hij, recForm_self_basis,
      recForm_self_basis, h1, h1, h2 i j hij]
    have a1 := abs_le.1 (sq1 i)
    have a2 := abs_le.1 (sq1 j)
    have a3 := abs_le.1 (sq2 i j hij)
    rw [abs_le]
    constructor <;> linarith

end Net

/-! ### A plane: the signature from the gap of three readings -/

section Plane

variable {V : Type*} [AddCommGroup V] [Module ℝ V] (b : Module.Basis (Fin 2) ℝ V)
  (a : Fin 2 → ℝ) (c : Fin 2 → Fin 2 → ℝ)

/-- The form of the readings in a plane, in coordinates. -/
theorem recForm_two_apply (v w : V) :
    recForm b a c v w
      = b.repr v 0 * b.repr w 0 * a 0 ^ 2
        + b.repr v 0 * b.repr w 1 * ((c 0 1 ^ 2 - a 0 ^ 2 - a 1 ^ 2) / 2)
        + b.repr v 1 * b.repr w 0 * ((c 1 0 ^ 2 - a 1 ^ 2 - a 0 ^ 2) / 2)
        + b.repr v 1 * b.repr w 1 * a 1 ^ 2 := by
  rw [bilin_eq_sum b]
  simp only [Fin.sum_univ_two, recForm_basis]
  simp
  ring

/-- ★★ **The signature from the gap.** In a plane with positive readings `a 0`, `a 1` along the
basis vectors, if the reading along their sum exceeds `a 0 + a 1`, the form of the readings is
positive on `b 0` and negative on every nonzero vector orthogonal to `b 0`. -/
theorem recForm_two_lorentzian (hc : c 1 0 = c 0 1) (h0 : 0 < a 0) (h1 : 0 < a 1)
    (hgap : a 0 + a 1 < c 0 1) :
    0 < recForm b a c (b 0) (b 0)
      ∧ ∀ w : V, w ≠ 0 → recForm b a c w (b 0) = 0 → recForm b a c w w < 0 := by
  refine ⟨by rw [recForm_self_basis]; positivity, fun w hw0 hw => ?_⟩
  rw [recForm_two_apply] at hw ⊢
  simp only [Module.Basis.repr_self, Finsupp.single_eq_same, hc] at hw ⊢
  have e10 : (Finsupp.single (0 : Fin 2) (1 : ℝ)) 1 = 0 := by simp
  rw [e10] at hw
  set x := b.repr w 0
  set y := b.repr w 1
  set g := (c 0 1 ^ 2 - a 0 ^ 2 - a 1 ^ 2) / 2 with hg
  have hg' : (c 0 1 ^ 2 - a 1 ^ 2 - a 0 ^ 2) / 2 = g := by rw [hg]; ring
  rw [hg'] at hw ⊢
  have hga : a 0 * a 1 < g := by
    rw [hg]
    nlinarith [mul_pos h0 h1, add_pos h0 h1]
  have hy : y ≠ 0 := by
    intro hy0
    have hx0 : x = 0 := by
      rw [hy0] at hw
      have : x * a 0 ^ 2 = 0 := by linarith
      rcases mul_eq_zero.1 this with h | h
      · exact h
      · exact absurd (pow_eq_zero_iff (by norm_num) |>.1 h) h0.ne'
    apply hw0
    apply b.repr.injective
    ext i
    fin_cases i
    · simpa using hx0
    · simpa using hy0
  have hx : x * a 0 ^ 2 = -(y * g) := by linarith
  have hkey : (x * x * a 0 ^ 2 + x * y * g + y * x * g + y * y * a 1 ^ 2) * a 0 ^ 2
      = y ^ 2 * (a 0 ^ 2 * a 1 ^ 2 - g ^ 2) := by
    have : x * x * a 0 ^ 2 * a 0 ^ 2 = (x * a 0 ^ 2) ^ 2 := by ring
    have h2 : (x * y * g + y * x * g) * a 0 ^ 2 = 2 * y * g * (x * a 0 ^ 2) := by ring
    nlinarith [this, h2, hx]
  have hneg : y ^ 2 * (a 0 ^ 2 * a 1 ^ 2 - g ^ 2) < 0 := by
    have hy2 : 0 < y ^ 2 := by positivity
    have : a 0 ^ 2 * a 1 ^ 2 < g ^ 2 := by nlinarith [mul_pos h0 h1]
    nlinarith
  have ha2 : 0 < a 0 ^ 2 := by positivity
  by_contra hcon
  rw [not_lt] at hcon
  have := mul_nonneg hcon ha2.le
  linarith

/-- ★★ **Additive readings give a degenerate form.** In a plane with positive readings along the
basis vectors, if the reading along their sum is exactly their sum, the nonzero vector
`a 1 • b 0 − a 0 • b 1` is orthogonal to every vector. -/
theorem recForm_two_degenerate_of_add (hc : c 1 0 = c 0 1) (h0 : 0 < a 0)
    (hadd : c 0 1 = a 0 + a 1) :
    a 1 • b 0 - a 0 • b 1 ≠ 0 ∧ ∀ u : V, recForm b a c (a 1 • b 0 - a 0 • b 1) u = 0 := by
  constructor
  · intro h
    have := congrArg (fun v => b.repr v 1) h
    simp at this
    exact h0.ne' this
  · intro u
    rw [recForm_two_apply]
    simp only [map_sub, map_smul, Module.Basis.repr_self, hc, hadd]
    simp
    ring

end Plane

end CSD.RecordLayer
