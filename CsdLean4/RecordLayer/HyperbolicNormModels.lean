/-
Copyright (c) 2026 Zayn Blore. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zayn Blore
-/
module

public import CsdLean4.RecordLayer.HyperbolicNorm

/-!
# Three time separations tested against the cone theorem

**Category:** 7-SigmaLayer (the record layer; the geometry half of records→spacetime).
BACKLOG #446 (towards #298; bricks L1, L2 and the `2+1` case of L4 of the cone route).

`RecordLayer/HyperbolicNorm.lean` turns a time separation on a cone into a Lorentzian form under
four conditions. This file runs three separations through those conditions.

## What is proved

**The boost-invariant separation in `1+1` (null coordinates `u = t + x`, `v = t − x`).**

* ★★★ `boostInvariant_eq_sqrt` — **a separation on the closed future cone that scales linearly and
  is unchanged by every boost `(u, v) ↦ (l u, v / l)` is `τ (1, 1) · √(u v)`.** The formula is
  forced; nothing else is assumed of `τ`.
* `nullSep c` is `c √(u v)`: `isHyperbolicNorm_nullSep`, `posPolarizable_nullSep`,
  ★ `strictlyHyperbolic_nullSep`, `generating_nullQuadrant`, `nullQuadrant_core`. So it meets every
  condition of the cone theorem.
* `nullForm c` is `c² (u v' + v u') / 2`; `nullForm_eq_hypPairing` (it is the induced form),
  ★ `nullForm_tx` (in `(t, x)` it is `c² (t t' − x x')`), ★★ `nullForm_lorentzian` (it is `1` on
  `(1, 1)` and negative on the nonzero vectors orthogonal to it, obtained from the cone theorem).

**The elapsed-time separation, `elapsedSep` (coordinates `(t, x)`, cone `|x| ≤ t`, `τ = t`).**

* `isHyperbolicNorm_elapsed`, `posPolarizable_elapsed`, `generating_elapsedCone`,
  `elapsedCone_core`: every condition holds except one;
* ★★ `not_strictlyHyperbolic_elapsed` — it is additive on independent vectors;
* ★★ `elapsedForm_degenerate` — its induced form `t t'` (`elapsedForm_eq_hypPairing`) vanishes on a
  nonzero vector. ★★ `elapsed_fails_only_strict` — the package.

**The diamond cone in `2+1` (`|x| + |y| ≤ t`, the cone of nearest-neighbour hops on a square
lattice).**

* ★★ `form_self_eq_zero_of_diamond_boundary` — a bilinear form on `ℝ³` whose square vanishes on the
  boundary of the diamond cone has square zero everywhere;
* ★★★ `diamond_no_polarizable_null_boundary` — **a positively polarizable hyperbolic norm on the
  diamond cone that vanishes on the cone's boundary vanishes on the whole cone.**

## What this says and does not say

* `boostInvariant_eq_sqrt` assumes the boost invariance. Nothing here derives it from records. A
  field of records that looks the same after every boost would supply it; no such field is built.
* The elapsed-time separation is the shape of the record order's own distance on the witnesses of
  this library: `CV/ChronoPrecedes.lean`, `chronoDist_le_elapsed`, bounds the chrono distance by the
  elapsed periods, and `RecordLayer/ChainChrono.lean`, `chronoDist_siteEvents`, has equality on
  the chain. That link is by those theorems; this file proves statements about `τ = t` only.
* The diamond theorem is for `2+1` and for this cone. It does not exclude hyperbolic norms on the
  diamond that are positive somewhere on its boundary. A statement for every cone that is not round
  is not proved here.

References: `specs/BACKLOG.md` #446, #298, #297, #192; arXiv:2508.17052;
`RecordLayer/HyperbolicNorm.lean` (`hyperbolicNorm_lorentzian`, `exists_inducedForm`);
`CV/ChronoPrecedes.lean`, `RecordLayer/ChainChrono.lean`, `RecordLayer/LorentzKinematics.lean`;
`specs/future-work.md`.
-/

@[expose] public section

noncomputable section

namespace CSD.RecordLayer

/-! ### The boost-invariant separation in null coordinates -/

/-- The closed future cone of `1+1` in null coordinates `u = t + x`, `v = t − x`. -/
def nullQuadrant : Set (ℝ × ℝ) := {p | 0 ≤ p.1 ∧ 0 ≤ p.2}

theorem mem_nullQuadrant {p : ℝ × ℝ} : p ∈ nullQuadrant ↔ 0 ≤ p.1 ∧ 0 ≤ p.2 := Iff.rfl

/-- **A boost-invariant separation that scales linearly is `τ (1, 1) · √(u v)`.** -/
theorem boostInvariant_eq_sqrt {τ : ℝ × ℝ → ℝ}
    (hhom : ∀ s : ℝ, 0 < s → ∀ p ∈ nullQuadrant, τ (s • p) = s * τ p)
    (hboost : ∀ l : ℝ, 0 < l → ∀ p ∈ nullQuadrant, τ (l * p.1, p.2 / l) = τ p)
    {p : ℝ × ℝ} (hp : p ∈ nullQuadrant) : τ p = τ (1, 1) * √(p.1 * p.2) := by
  obtain ⟨u, v⟩ := p
  have hu : 0 ≤ u := hp.1
  have hv : 0 ≤ v := hp.2
  show τ (u, v) = τ (1, 1) * √(u * v)
  rcases hu.eq_or_lt with hu0 | hu'
  · subst hu0
    have h1 : τ (2 * 0, v / 2) = τ (0, v) :=
      hboost 2 two_pos (0, v) (mem_nullQuadrant.2 ⟨le_rfl, hv⟩)
    have h2 : τ ((1 / 2 : ℝ) • ((0 : ℝ), v)) = 1 / 2 * τ (0, v) :=
      hhom (1 / 2) (by norm_num) (0, v) (mem_nullQuadrant.2 ⟨le_rfl, hv⟩)
    have e : ((1 / 2 : ℝ) • ((0 : ℝ), v)) = (2 * 0, v / 2) := by
      apply Prod.ext
      · simp
      · simp only [Prod.smul_mk, smul_eq_mul]
        ring
    rw [e, h1] at h2
    have h3 : τ (0, v) = 0 := by linarith
    rw [h3, zero_mul, Real.sqrt_zero, mul_zero]
  rcases hv.eq_or_lt with hv0 | hv'
  · subst hv0
    have h1 : τ (2 * u, 0 / 2) = τ (u, 0) :=
      hboost 2 two_pos (u, 0) (mem_nullQuadrant.2 ⟨hu, le_rfl⟩)
    have h2 : τ ((2 : ℝ) • (u, (0 : ℝ))) = 2 * τ (u, 0) :=
      hhom 2 two_pos (u, 0) (mem_nullQuadrant.2 ⟨hu, le_rfl⟩)
    have e : ((2 : ℝ) • (u, (0 : ℝ))) = (2 * u, 0 / 2) := by
      apply Prod.ext
      · simp only [Prod.smul_mk, smul_eq_mul]
      · simp
    rw [e, h1] at h2
    have h3 : τ (u, 0) = 0 := by linarith
    rw [h3, mul_zero, Real.sqrt_zero, mul_zero]
  obtain ⟨a, ha, hau⟩ : ∃ a : ℝ, 0 < a ∧ a * a = u :=
    ⟨√u, Real.sqrt_pos.2 hu', Real.mul_self_sqrt hu⟩
  obtain ⟨b, hb, hbv⟩ : ∃ b : ℝ, 0 < b ∧ b * b = v :=
    ⟨√v, Real.sqrt_pos.2 hv', Real.mul_self_sqrt hv⟩
  subst hau
  subst hbv
  have h1 : τ (b / a * (a * a), b * b / (b / a)) = τ (a * a, b * b) :=
    hboost (b / a) (div_pos hb ha) (a * a, b * b) (mem_nullQuadrant.2 ⟨hu, hv⟩)
  have h2 : τ ((a * b) • ((1 : ℝ), (1 : ℝ))) = a * b * τ (1, 1) :=
    hhom (a * b) (mul_pos ha hb) (1, 1) (mem_nullQuadrant.2 ⟨zero_le_one, zero_le_one⟩)
  have e : (b / a * (a * a), b * b / (b / a)) = (a * b) • ((1 : ℝ), (1 : ℝ)) := by
    apply Prod.ext
    · simp only [Prod.smul_mk, smul_eq_mul, mul_one]
      field_simp
    · simp only [Prod.smul_mk, smul_eq_mul, mul_one]
      field_simp
  rw [show a * a * (b * b) = a * b * (a * b) by ring, Real.sqrt_mul_self (mul_pos ha hb).le,
    ← h1, e, h2]
  ring

/-- The boost-invariant separation with constant `c`: `c √(u v)`. -/
def nullSep (c : ℝ) (p : ℝ × ℝ) : ℝ := c * √(p.1 * p.2)

theorem nullSep_sq (c : ℝ) {p : ℝ × ℝ} (hp : p ∈ nullQuadrant) :
    nullSep c p ^ 2 = c ^ 2 * (p.1 * p.2) := by
  unfold nullSep
  rw [mul_pow, Real.sq_sqrt (mul_nonneg hp.1 hp.2)]

theorem add_mem_nullQuadrant {p q : ℝ × ℝ} (hp : p ∈ nullQuadrant) (hq : q ∈ nullQuadrant) :
    p + q ∈ nullQuadrant :=
  mem_nullQuadrant.2 ⟨add_nonneg hp.1 hq.1, add_nonneg hp.2 hq.2⟩

/-- The reverse triangle inequality for `√(u v)`. -/
theorem sqrt_mul_add_sqrt_mul_le {u₁ v₁ u₂ v₂ : ℝ} (hu₁ : 0 ≤ u₁) (hv₁ : 0 ≤ v₁) (hu₂ : 0 ≤ u₂)
    (hv₂ : 0 ≤ v₂) : √(u₁ * v₁) + √(u₂ * v₂) ≤ √((u₁ + u₂) * (v₁ + v₂)) := by
  have hs := Real.sq_sqrt (mul_nonneg hu₁ hv₁)
  have hr := Real.sq_sqrt (mul_nonneg hu₂ hv₂)
  have hsr : √(u₁ * v₁) * √(u₂ * v₂) ≤ (u₁ * v₂ + u₂ * v₁) / 2 := by
    apply (pow_le_pow_iff_left₀ (mul_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _))
      (div_nonneg (add_nonneg (mul_nonneg hu₁ hv₂) (mul_nonneg hu₂ hv₁)) zero_le_two)
      two_ne_zero).1
    rw [mul_pow, hs, hr]
    nlinarith [sq_nonneg (u₁ * v₂ - u₂ * v₁)]
  have key : (√(u₁ * v₁) + √(u₂ * v₂)) ^ 2 ≤ (u₁ + u₂) * (v₁ + v₂) := by
    rw [add_sq, hs, hr]
    linarith
  calc √(u₁ * v₁) + √(u₂ * v₂)
      = √((√(u₁ * v₁) + √(u₂ * v₂)) ^ 2) :=
        (Real.sqrt_sq (add_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _))).symm
    _ ≤ √((u₁ + u₂) * (v₁ + v₂)) := Real.sqrt_le_sqrt key

theorem isHyperbolicNorm_nullSep {c : ℝ} (hc : 0 ≤ c) :
    IsHyperbolicNorm nullQuadrant (nullSep c) where
  zero_mem := mem_nullQuadrant.2 ⟨le_rfl, le_rfl⟩
  add_mem := add_mem_nullQuadrant
  smul_mem := fun hs hv => mem_nullQuadrant.2 ⟨mul_nonneg hs hv.1, mul_nonneg hs hv.2⟩
  nonneg := fun _ => mul_nonneg hc (Real.sqrt_nonneg _)
  add_le := fun {v w} hv hw => by
    unfold nullSep
    simp only [Prod.fst_add, Prod.snd_add]
    rw [← mul_add]
    exact mul_le_mul_of_nonneg_left (sqrt_mul_add_sqrt_mul_le hv.1 hv.2 hw.1 hw.2) hc
  map_smul := fun {s v} hs _ => by
    unfold nullSep
    simp only [Prod.smul_fst, Prod.smul_snd, smul_eq_mul]
    rw [show s * v.1 * (s * v.2) = s ^ 2 * (v.1 * v.2) by ring, Real.sqrt_mul (sq_nonneg s),
      Real.sqrt_sq hs]
    ring

theorem posPolarizable_nullSep (c : ℝ) : PosPolarizable nullQuadrant (nullSep c) := by
  intro v w hv hw
  rw [nullSep_sq c (add_mem_nullQuadrant hv (add_mem_nullQuadrant hw hw)), nullSep_sq c hv,
    nullSep_sq c (add_mem_nullQuadrant hv hw), nullSep_sq c hw]
  simp only [Prod.fst_add, Prod.snd_add]
  ring

/-- The boost-invariant separation has no flat pieces. -/
theorem strictlyHyperbolic_nullSep {c : ℝ} (hc : 0 < c) :
    StrictlyHyperbolic nullQuadrant (nullSep c) := by
  intro p q hp hq hadd
  obtain ⟨u₁, v₁⟩ := p
  obtain ⟨u₂, v₂⟩ := q
  have hu₁ : 0 ≤ u₁ := hp.1
  have hv₁ : 0 ≤ v₁ := hp.2
  have hu₂ : 0 ≤ u₂ := hq.1
  have hv₂ : 0 ≤ v₂ := hq.2
  have h1 : √((u₁ + u₂) * (v₁ + v₂)) = √(u₁ * v₁) + √(u₂ * v₂) := by
    have h0 : c * √((u₁ + u₂) * (v₁ + v₂)) = c * √(u₁ * v₁) + c * √(u₂ * v₂) := hadd
    rw [← mul_add] at h0
    exact mul_left_cancel₀ hc.ne' h0
  have hs := Real.sq_sqrt (mul_nonneg hu₁ hv₁)
  have hr := Real.sq_sqrt (mul_nonneg hu₂ hv₂)
  have hsum := Real.sq_sqrt (mul_nonneg (add_nonneg hu₁ hu₂) (add_nonneg hv₁ hv₂))
  have h2 : u₁ * v₂ + u₂ * v₁ = 2 * (√(u₁ * v₁) * √(u₂ * v₂)) := by
    rw [h1, add_sq, hs, hr] at hsum
    linarith
  have h3 : (√(u₁ * v₁) * √(u₂ * v₂)) ^ 2 = u₁ * v₂ * (u₂ * v₁) := by
    rw [mul_pow, hs, hr]
    ring
  have h4 : (u₁ * v₂ - u₂ * v₁) ^ 2 = 0 := by
    have e : (u₁ * v₂ - u₂ * v₁) ^ 2 = (u₁ * v₂ + u₂ * v₁) ^ 2 - 4 * (u₁ * v₂ * (u₂ * v₁)) := by
      ring
    rw [e, h2, ← h3]
    ring
  have h5 : u₁ * v₂ = u₂ * v₁ := by
    have h6 := pow_eq_zero_iff (two_ne_zero) |>.1 h4
    linarith
  rcases hu₁.eq_or_lt with h0 | hpos
  · subst h0
    rcases hv₁.eq_or_lt with h0' | hpos'
    · subst h0'
      exact ⟨0, le_rfl, Or.inl (by simp)⟩
    · have hu2 : u₂ = 0 := by
        have h6 : u₂ * v₁ = 0 := by linarith
        rcases mul_eq_zero.1 h6 with h7 | h7
        · exact h7
        · exact absurd h7 hpos'.ne'
      subst hu2
      refine ⟨v₂ / v₁, div_nonneg hv₂ hpos'.le, Or.inr ?_⟩
      apply Prod.ext
      · simp
      · simp only [Prod.smul_mk, smul_eq_mul]
        field_simp
  · refine ⟨u₂ / u₁, div_nonneg hu₂ hpos.le, Or.inr ?_⟩
    apply Prod.ext
    · simp only [Prod.smul_mk, smul_eq_mul]
      field_simp
    · simp only [Prod.smul_mk, smul_eq_mul]
      field_simp
      linarith

theorem generating_nullQuadrant : Generating nullQuadrant := fun x =>
  ⟨(max x.1 0, max x.2 0), mem_nullQuadrant.2 ⟨le_max_right _ _, le_max_right _ _⟩,
    (max (-x.1) 0, max (-x.2) 0), mem_nullQuadrant.2 ⟨le_max_right _ _, le_max_right _ _⟩,
    Prod.ext (max_zero_sub_max_neg_zero_eq_self x.1).symm
      (max_zero_sub_max_neg_zero_eq_self x.2).symm⟩

/-- From `(1, 1)` one can move a little in every direction and stay in the cone. -/
theorem nullQuadrant_core (v : ℝ × ℝ) :
    ∃ ε : ℝ, 0 < ε ∧ ((1 : ℝ), (1 : ℝ)) + ε • v ∈ nullQuadrant := by
  have hD : 0 < 1 + |v.1| + |v.2| := by positivity
  refine ⟨1 / (1 + |v.1| + |v.2|), by positivity, mem_nullQuadrant.2 ⟨?_, ?_⟩⟩
  · have h1 : -1 ≤ 1 / (1 + |v.1| + |v.2|) * v.1 := by
      rw [one_div, inv_mul_eq_div, le_div_iff₀ hD]
      linarith [neg_abs_le v.1, abs_nonneg v.2]
    show 0 ≤ 1 + 1 / (1 + |v.1| + |v.2|) * v.1
    linarith
  · have h1 : -1 ≤ 1 / (1 + |v.1| + |v.2|) * v.2 := by
      rw [one_div, inv_mul_eq_div, le_div_iff₀ hD]
      linarith [neg_abs_le v.2, abs_nonneg v.1]
    show 0 ≤ 1 + 1 / (1 + |v.1| + |v.2|) * v.2
    linarith

/-- The form `c² (u v' + v u') / 2`. -/
def nullForm (c : ℝ) : (ℝ × ℝ) →ₗ[ℝ] (ℝ × ℝ) →ₗ[ℝ] ℝ :=
  LinearMap.mk₂ ℝ (fun p q => c ^ 2 * (p.1 * q.2 + p.2 * q.1) / 2)
    (fun p p' q => by simp only [Prod.fst_add, Prod.snd_add]; ring)
    (fun s p q => by simp only [Prod.smul_fst, Prod.smul_snd, smul_eq_mul]; ring)
    (fun p q q' => by simp only [Prod.fst_add, Prod.snd_add]; ring)
    (fun s p q => by simp only [Prod.smul_fst, Prod.smul_snd, smul_eq_mul]; ring)

theorem nullForm_apply (c : ℝ) (p q : ℝ × ℝ) :
    nullForm c p q = c ^ 2 * (p.1 * q.2 + p.2 * q.1) / 2 := rfl

/-- `nullForm c` is the form induced by `nullSep c`. -/
theorem nullForm_eq_hypPairing (c : ℝ) {p q : ℝ × ℝ} (hp : p ∈ nullQuadrant)
    (hq : q ∈ nullQuadrant) : nullForm c p q = hypPairing (nullSep c) p q := by
  rw [nullForm_apply]
  unfold hypPairing
  rw [nullSep_sq c (add_mem_nullQuadrant hp hq), nullSep_sq c hp, nullSep_sq c hq]
  simp only [Prod.fst_add, Prod.snd_add]
  ring

/-- In the coordinates `(t, x)` the induced form is `c² (t t' − x x')`. -/
theorem nullForm_tx (c t x t' x' : ℝ) :
    nullForm c (t + x, t - x) (t' + x', t' - x') = c ^ 2 * (t * t' - x * x') := by
  rw [nullForm_apply]
  ring

theorem nullSep_one_unit : nullSep 1 (1, 1) = 1 := by
  simp [nullSep]

/-- **The boost-invariant separation gives a Lorentzian form**: `nullForm 1` is `1` on `(1, 1)` and
negative on every nonzero vector orthogonal to it. Obtained from the cone theorem. -/
theorem nullForm_lorentzian :
    nullForm 1 (1, 1) (1, 1) = 1 ∧
      ∀ w : ℝ × ℝ, w ≠ 0 → nullForm 1 w (1, 1) = 0 → nullForm 1 w w < 0 := by
  have hB : ∀ v ∈ nullQuadrant, ∀ w ∈ nullQuadrant,
      nullForm 1 v w = hypPairing (nullSep 1) v w :=
    fun v hv w hw => nullForm_eq_hypPairing 1 hv hw
  have ht : ((1 : ℝ), (1 : ℝ)) ∈ nullQuadrant := mem_nullQuadrant.2 ⟨zero_le_one, zero_le_one⟩
  refine ⟨?_, fun w hw0 hwt => inducedForm_neg_of_orthogonal (isHyperbolicNorm_nullSep zero_le_one)
    generating_nullQuadrant hB (strictlyHyperbolic_nullSep one_pos) ht nullSep_one_unit
    nullQuadrant_core hw0 hwt⟩
  rw [nullForm_apply]
  norm_num

/-! ### The elapsed-time separation -/

/-- The cone `|x| ≤ t` in the coordinates `(t, x)`. -/
def elapsedCone : Set (ℝ × ℝ) := {p | |p.2| ≤ p.1}

theorem mem_elapsedCone {p : ℝ × ℝ} : p ∈ elapsedCone ↔ |p.2| ≤ p.1 := Iff.rfl

/-- The elapsed time of a displacement `(t, x)`. -/
def elapsedSep (p : ℝ × ℝ) : ℝ := p.1

theorem isHyperbolicNorm_elapsed : IsHyperbolicNorm elapsedCone elapsedSep where
  zero_mem := mem_elapsedCone.2 (by simp)
  add_mem := fun {v w} hv hw => mem_elapsedCone.2
    ((abs_add_le v.2 w.2).trans (add_le_add (mem_elapsedCone.1 hv) (mem_elapsedCone.1 hw)))
  smul_mem := fun {c v} hc hv => mem_elapsedCone.2 (by
    show |c * v.2| ≤ c * v.1
    rw [abs_mul, abs_of_nonneg hc]
    exact mul_le_mul_of_nonneg_left (mem_elapsedCone.1 hv) hc)
  nonneg := fun {v} hv => (abs_nonneg v.2).trans (mem_elapsedCone.1 hv)
  add_le := fun _ _ => le_rfl
  map_smul := fun _ _ => rfl

theorem posPolarizable_elapsed : PosPolarizable elapsedCone elapsedSep := by
  intro v w _ _
  show (v.1 + (w.1 + w.1)) ^ 2 + v.1 ^ 2 = 2 * (v.1 + w.1) ^ 2 + 2 * w.1 ^ 2
  ring

theorem generating_elapsedCone : Generating elapsedCone := fun x =>
  ⟨(max x.1 0 + |x.2|, x.2),
    mem_elapsedCone.2 (le_add_of_nonneg_left (le_max_right _ _)),
    (max (-x.1) 0 + |x.2|, 0),
    mem_elapsedCone.2 (by
      show |(0 : ℝ)| ≤ max (-x.1) 0 + |x.2|
      rw [abs_zero]
      exact add_nonneg (le_max_right _ _) (abs_nonneg _)),
    Prod.ext (by
      show x.1 = max x.1 0 + |x.2| - (max (-x.1) 0 + |x.2|)
      linarith [max_zero_sub_max_neg_zero_eq_self x.1]) (sub_zero x.2).symm⟩

/-- From `(1, 0)` one can move a little in every direction and stay in the cone. -/
theorem elapsedCone_core (v : ℝ × ℝ) :
    ∃ ε : ℝ, 0 < ε ∧ ((1 : ℝ), (0 : ℝ)) + ε • v ∈ elapsedCone := by
  have hD : 0 < 2 * (1 + |v.1| + |v.2|) := by positivity
  refine ⟨1 / (2 * (1 + |v.1| + |v.2|)), by positivity, mem_elapsedCone.2 ?_⟩
  have h1 : -(1 / 2) ≤ 1 / (2 * (1 + |v.1| + |v.2|)) * v.1 := by
    rw [one_div_mul_eq_div, le_div_iff₀ hD]
    linarith [neg_abs_le v.1, abs_nonneg v.2]
  have h2 : |1 / (2 * (1 + |v.1| + |v.2|)) * v.2| ≤ 1 / 2 := by
    rw [abs_mul, abs_of_pos (by positivity), one_div_mul_eq_div, div_le_iff₀ hD]
    linarith [abs_nonneg v.1]
  show |0 + 1 / (2 * (1 + |v.1| + |v.2|)) * v.2| ≤ 1 + 1 / (2 * (1 + |v.1| + |v.2|)) * v.1
  rw [zero_add]
  linarith

/-- **Elapsed time has flat pieces**: it is additive on independent vectors. -/
theorem not_strictlyHyperbolic_elapsed : ¬ StrictlyHyperbolic elapsedCone elapsedSep := by
  intro hs
  obtain ⟨c, _, h | h⟩ := hs (u := (1, 0)) (v := (1, 1)) (mem_elapsedCone.2 (by simp))
    (mem_elapsedCone.2 (by simp)) rfl
  · have h1 : (1 : ℝ) = c * 1 := congrArg Prod.fst h
    have h2 : (0 : ℝ) = c * 1 := congrArg Prod.snd h
    linarith
  · have h2 : (1 : ℝ) = c * 0 := congrArg Prod.snd h
    linarith

/-- The form `t t'`. -/
def elapsedForm : (ℝ × ℝ) →ₗ[ℝ] (ℝ × ℝ) →ₗ[ℝ] ℝ :=
  LinearMap.mk₂ ℝ (fun p q => p.1 * q.1)
    (fun p p' q => by simp only [Prod.fst_add]; ring)
    (fun s p q => by simp only [Prod.smul_fst, smul_eq_mul]; ring)
    (fun p q q' => by simp only [Prod.fst_add]; ring)
    (fun s p q => by simp only [Prod.smul_fst, smul_eq_mul]; ring)

theorem elapsedForm_apply (p q : ℝ × ℝ) : elapsedForm p q = p.1 * q.1 := rfl

/-- `elapsedForm` is the form induced by the elapsed time. -/
theorem elapsedForm_eq_hypPairing (p q : ℝ × ℝ) : elapsedForm p q = hypPairing elapsedSep p q := by
  rw [elapsedForm_apply]
  show p.1 * q.1 = ((p.1 + q.1) ^ 2 - p.1 ^ 2 - q.1 ^ 2) / 2
  ring

/-- **The form induced by elapsed time is degenerate**: it vanishes on the space direction. -/
theorem elapsedForm_degenerate : ∃ v : ℝ × ℝ, v ≠ 0 ∧ ∀ u, elapsedForm v u = 0 :=
  ⟨(0, 1), by simp, fun u => by rw [elapsedForm_apply]; simp⟩

/-- **Elapsed time meets every condition of the cone theorem except strict hyperbolicity, and its
form is degenerate.** -/
theorem elapsed_fails_only_strict :
    IsHyperbolicNorm elapsedCone elapsedSep ∧ PosPolarizable elapsedCone elapsedSep ∧
      Generating elapsedCone ∧ ((1 : ℝ), (0 : ℝ)) ∈ elapsedCone ∧ elapsedSep (1, 0) = 1 ∧
      (∀ v : ℝ × ℝ, ∃ ε : ℝ, 0 < ε ∧ ((1 : ℝ), (0 : ℝ)) + ε • v ∈ elapsedCone) ∧
      ¬ StrictlyHyperbolic elapsedCone elapsedSep ∧
      (∀ v ∈ elapsedCone, ∀ w ∈ elapsedCone, elapsedForm v w = hypPairing elapsedSep v w) ∧
      ∃ v : ℝ × ℝ, v ≠ 0 ∧ ∀ u, elapsedForm v u = 0 :=
  ⟨isHyperbolicNorm_elapsed, posPolarizable_elapsed, generating_elapsedCone,
    mem_elapsedCone.2 (by simp), rfl, elapsedCone_core, not_strictlyHyperbolic_elapsed,
    fun v _ w _ => elapsedForm_eq_hypPairing v w, elapsedForm_degenerate⟩

/-! ### The diamond cone in `2+1` -/

/-- The cone `|x| + |y| ≤ t` in the coordinates `(t, x, y)`. -/
def diamondCone : Set (ℝ × ℝ × ℝ) := {p | |p.2.1| + |p.2.2| ≤ p.1}

theorem mem_diamondCone {p : ℝ × ℝ × ℝ} : p ∈ diamondCone ↔ |p.2.1| + |p.2.2| ≤ p.1 := Iff.rfl

/-- The square of a bilinear form on `ℝ³` in coordinates. -/
theorem form_self_expand (B : (ℝ × ℝ × ℝ) →ₗ[ℝ] (ℝ × ℝ × ℝ) →ₗ[ℝ] ℝ) (t x y : ℝ) :
    B (t, x, y) (t, x, y) =
      t ^ 2 * B (1, 0, 0) (1, 0, 0) + x ^ 2 * B (0, 1, 0) (0, 1, 0) +
        y ^ 2 * B (0, 0, 1) (0, 0, 1) +
        t * x * (B (1, 0, 0) (0, 1, 0) + B (0, 1, 0) (1, 0, 0)) +
        t * y * (B (1, 0, 0) (0, 0, 1) + B (0, 0, 1) (1, 0, 0)) +
        x * y * (B (0, 1, 0) (0, 0, 1) + B (0, 0, 1) (0, 1, 0)) := by
  have hp : ((t, x, y) : ℝ × ℝ × ℝ) =
      t • ((1 : ℝ), (0 : ℝ), (0 : ℝ)) + x • ((0 : ℝ), (1 : ℝ), (0 : ℝ)) +
        y • ((0 : ℝ), (0 : ℝ), (1 : ℝ)) := by
    simp
  rw [hp]
  simp only [map_add, map_smul, LinearMap.add_apply, LinearMap.smul_apply, smul_eq_mul]
  ring

/-- **A bilinear form whose square vanishes on the boundary of the diamond cone has square zero
everywhere.** -/
theorem form_self_eq_zero_of_diamond_boundary (B : (ℝ × ℝ × ℝ) →ₗ[ℝ] (ℝ × ℝ × ℝ) →ₗ[ℝ] ℝ)
    (hbd : ∀ p : ℝ × ℝ × ℝ, |p.2.1| + |p.2.2| = p.1 → B p p = 0) (p : ℝ × ℝ × ℝ) :
    B p p = 0 := by
  have h1 := hbd (1, 1, 0) (by norm_num)
  have h2 := hbd (1, -1, 0) (by norm_num)
  have h3 := hbd (1, 0, 1) (by norm_num)
  have h4 := hbd (1, 0, -1) (by norm_num)
  have h5 := hbd (2, 1, 1) (by norm_num)
  have h6 := hbd (2, 1, -1) (by norm_num)
  rw [form_self_expand] at h1 h2 h3 h4 h5 h6
  have ha : B (1, 0, 0) (1, 0, 0) = 0 := by linarith
  have hb : B (0, 1, 0) (0, 1, 0) = 0 := by linarith
  have hc : B (0, 0, 1) (0, 0, 1) = 0 := by linarith
  have hD : B (1, 0, 0) (0, 1, 0) + B (0, 1, 0) (1, 0, 0) = 0 := by linarith
  have hE : B (1, 0, 0) (0, 0, 1) + B (0, 0, 1) (1, 0, 0) = 0 := by linarith
  have hF : B (0, 1, 0) (0, 0, 1) + B (0, 0, 1) (0, 1, 0) = 0 := by linarith
  obtain ⟨t, x, y⟩ := p
  rw [form_self_expand]
  linear_combination t ^ 2 * ha + x ^ 2 * hb + y ^ 2 * hc + t * x * hD + t * y * hE + x * y * hF

theorem generating_diamondCone : Generating diamondCone := fun p =>
  ⟨(max p.1 0 + |p.2.1| + |p.2.2|, p.2.1, p.2.2),
    mem_diamondCone.2 (by
      show |p.2.1| + |p.2.2| ≤ max p.1 0 + |p.2.1| + |p.2.2|
      linarith [le_max_right p.1 0]),
    (max (-p.1) 0 + |p.2.1| + |p.2.2|, 0, 0),
    mem_diamondCone.2 (by
      show |(0 : ℝ)| + |(0 : ℝ)| ≤ max (-p.1) 0 + |p.2.1| + |p.2.2|
      rw [abs_zero]
      linarith [le_max_right (-p.1) 0, abs_nonneg p.2.1, abs_nonneg p.2.2]),
    Prod.ext (by
      show p.1 = max p.1 0 + |p.2.1| + |p.2.2| - (max (-p.1) 0 + |p.2.1| + |p.2.2|)
      linarith [max_zero_sub_max_neg_zero_eq_self p.1])
      (Prod.ext (sub_zero p.2.1).symm (sub_zero p.2.2).symm)⟩

/-- **On the diamond cone no positively polarizable hyperbolic norm vanishes exactly on the
boundary**: if it vanishes on the boundary it vanishes on the whole cone. -/
theorem diamond_no_polarizable_null_boundary {τ : ℝ × ℝ × ℝ → ℝ}
    (h : IsHyperbolicNorm diamondCone τ) (hp : PosPolarizable diamondCone τ)
    (hbd : ∀ p : ℝ × ℝ × ℝ, |p.2.1| + |p.2.2| = p.1 → τ p = 0) {p : ℝ × ℝ × ℝ}
    (hpF : p ∈ diamondCone) : τ p = 0 := by
  obtain ⟨B, hB⟩ := exists_inducedForm h hp generating_diamondCone
  have h1 := form_self_eq_zero_of_diamond_boundary B (fun q hq => by
    rw [inducedForm_self h hB (mem_diamondCone.2 hq.le), hbd q hq]
    norm_num) p
  rw [inducedForm_self h hB hpF] at h1
  exact pow_eq_zero_iff (two_ne_zero) |>.1 h1

end CSD.RecordLayer
