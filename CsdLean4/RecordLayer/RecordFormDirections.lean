/-
Copyright (c) 2026 Zayn Blore. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zayn Blore
-/
module

public import CsdLean4.RecordLayer.RecordLorentzianForm
public import CsdLean4.RecordLayer.UnifiedRadarGeometry

/-!
# The form on all of spacetime from readings in every direction; one rule for both observers

**Category:** 7-SigmaLayer (the record layer; the geometry half of records→spacetime).
BACKLOG #446 (remainder (vi)) and #447 (RS9); `specs/unified-record-spacetime-plan.md`, UD-421.

`record_gram_lorentzian` gives a Lorentzian form on the plane of one triangle. This file says
what readings fix the form on all of `ℝ × E`, and derives the rule shared by two observers from
dilation and the boost.

## What is proved

**Readings in every direction.**

* ★★★ `form_entries_of_leg_readings` — for a symmetric form `B` whose values on the legs
  `(1, ±(3/5) n)` are within `ε` of `16/25` and on `(2, 0)` within `ε` of `4`:
  `|B e₀ e₀ − 1| ≤ ε/4`, `|B e₀ (0, n)| ≤ 5ε/6`, `|B (0, n) (0, n) + 1| ≤ 125ε/36`;
* ★★★ `form_lorentzian_of_all_directions` — **if that holds for every unit `n` and
  `ε < 36/125`, the form is positive on the time axis and negative on every nonzero spatial
  vector, within `(125ε/36) ‖x‖²` of `−‖x‖²` there, with mixed entries at most `(5ε/6) ‖x‖`**,
  in every dimension and without a basis;
* `minkowskiForm_leg_readings` — the Minkowski form meets the hypothesis with `ε = 0`.

**One rule.**

* ★★★ `rule_eq_interval_of_dilation` — if the clock carried at velocity `v` for a rest time `t`
  reads `t √(1 − v²)`, the rest observer's separation of `(t, x)`, `|x| < t`, is `√(t² − x²)`;
* `lorentzBoost_mem_openPlaneCone`;
* ★★★ `rule_boost_invariant_of_dilation` — **then the rule returns the same value on the
  boosted coordinates**: an observer whose coordinates are the boost of the rest observer's,
  applying the rest observer's rule to their own coordinates, obtains the recorded separation.
  The equivalence of the two observer systems is a consequence, not an assumption;
* ★★ `abs_interval_sub_le_of_near_boost` — if the coordinates are within `η` of the boost, the
  two intervals differ by at most `2η (|t'| + |x'| + η)`.

## What this says and does not say

* **The readings in every direction are a hypothesis.** In
  `torus_family_triangle_placed_clocks` the unit vector `n` labels the events only: the run and
  its six counts are the same for every `n`. So this library has readings along one axis, and
  the form on all of `ℝ × E` rests on the stated hypothesis that clocks carried in the other
  directions read the same within `ε`. `clock_reading_interval` is the statement at any
  momentum of the lattice, with the count's bound as its hypothesis.
* **Dilation at every speed is a hypothesis of the rule theorems.** The library derives it,
  within errors, at the family's speeds. With errors the rule is the interval within errors; that
  version is not stated here.
* `abs_interval_sub_le_of_near_boost` is not instantiated on the released radar run.

References: `specs/BACKLOG.md` #446, #447, #298;
`RecordLayer/RecordLorentzianForm.lean` (`record_gram_lorentzian`,
`rule_invariant_of_observer_equivalence`, `boostInvariant_eq_interval`),
`RecordLayer/UnifiedRadarGeometry.lean` (`lorentzBoost_interval`),
`RecordLayer/ClockReadingAnySpeed.lean` (`clock_reading_interval`),
`RecordLayer/ReleasedRadarOpen.lean` (`released_radar_open`); `specs/future-work.md`.
-/

@[expose] public section

open scoped RealInnerProductSpace

noncomputable section

namespace CSD.RecordLayer

/-! ### A form fixed by out-and-back readings in every direction -/

section Directions

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  {B : (ℝ × E) →ₗ[ℝ] (ℝ × E) →ₗ[ℝ] ℝ} {ε : ℝ}

/-- ★★★ **Readings on legs at speed `3/5` in a direction and its opposite, and across both, fix
the form's entries on the plane of time and that direction.** For a symmetric form `B` whose
values on `(1, ±(3/5) n)` are within `ε` of `16/25` and whose value on `(2, 0)` is within `ε` of
`4`: `|B e₀ e₀ − 1| ≤ ε/4`, `|B e₀ (0, n)| ≤ 5ε/6`, `|B (0, n) (0, n) + 1| ≤ 125ε/36`. -/
theorem form_entries_of_leg_readings (hsym : ∀ x y, B x y = B y x) {n : E}
    (hp : |B (1, (3 / 5 : ℝ) • n) (1, (3 / 5 : ℝ) • n) - 16 / 25| ≤ ε)
    (hm : |B (1, (3 / 5 : ℝ) • (-n)) (1, (3 / 5 : ℝ) • (-n)) - 16 / 25| ≤ ε)
    (h0 : |B (2, 0) (2, 0) - 4| ≤ ε) :
    |B (1, 0) (1, 0) - 1| ≤ ε / 4 ∧ |B (1, 0) (0, n)| ≤ 5 * ε / 6
      ∧ |B (0, n) (0, n) + 1| ≤ 125 * ε / 36 := by
  have e1 : (((1 : ℝ), (3 / 5 : ℝ) • n) : ℝ × E) = (1, 0) + (3 / 5 : ℝ) • ((0 : ℝ), n) := by
    refine Prod.ext ?_ ?_ <;> simp
  have e2 : (((1 : ℝ), (3 / 5 : ℝ) • (-n)) : ℝ × E)
      = (1, 0) + (-(3 / 5) : ℝ) • ((0 : ℝ), n) := by
    refine Prod.ext ?_ ?_ <;> simp
  have e3 : (((2 : ℝ), (0 : E)) : ℝ × E) = (2 : ℝ) • ((1 : ℝ), (0 : E)) := by
    refine Prod.ext ?_ ?_ <;> simp
  rw [e1] at hp
  rw [e2] at hm
  rw [e3] at h0
  simp only [map_add, map_smul, LinearMap.add_apply, LinearMap.smul_apply, smul_eq_mul] at hp hm h0
  rw [hsym (0, n) (1, 0)] at hp hm
  have a := abs_le.1 hp
  have b := abs_le.1 hm
  have c := abs_le.1 h0
  refine ⟨?_, ?_, ?_⟩ <;> rw [abs_le] <;> constructor <;>
    linarith only [a.1, a.2, b.1, b.2, c.1, c.2]

/-- ★★★ **Readings in every direction make the form Lorentzian on all of `ℝ × E`.** A symmetric
form whose values on the legs `(1, (3/5) n)`, for every unit `n`, are within `ε` of `16/25`, and
whose value on `(2, 0)` is within `ε` of `4`, with `ε < 36/125`: it is positive on the time
axis, negative on every nonzero spatial vector, within `(125ε/36) ‖x‖²` of `−‖x‖²` there, and
its mixed entries are at most `(5ε/6) ‖x‖`. Every dimension; no basis. -/
theorem form_lorentzian_of_all_directions (hsym : ∀ x y, B x y = B y x)
    (hleg : ∀ n : E, ‖n‖ = 1 → |B (1, (3 / 5 : ℝ) • n) (1, (3 / 5 : ℝ) • n) - 16 / 25| ≤ ε)
    (h0 : |B (2, 0) (2, 0) - 4| ≤ ε) (hε : ε < 36 / 125) :
    0 < B (1, 0) (1, 0)
      ∧ (∀ x : E, |B (0, x) (0, x) + ‖x‖ ^ 2| ≤ 125 * ε / 36 * ‖x‖ ^ 2)
      ∧ (∀ x : E, |B (1, 0) (0, x)| ≤ 5 * ε / 6 * ‖x‖)
      ∧ ∀ x : E, x ≠ 0 → B (0, x) (0, x) < 0 := by
  have hε0 : 0 ≤ ε := (abs_nonneg _).trans h0
  have hB0 : ∀ y : ℝ × E, B (0, 0) y = 0 := fun y => by
    have : (((0 : ℝ), (0 : E)) : ℝ × E) = 0 := rfl
    rw [this, map_zero, LinearMap.zero_apply]
  have hunit : ∀ x : E, x ≠ 0 →
      |B (1, 0) (0, x)| ≤ 5 * ε / 6 * ‖x‖
        ∧ |B (0, x) (0, x) + ‖x‖ ^ 2| ≤ 125 * ε / 36 * ‖x‖ ^ 2 := fun x hx => by
    have hx0 : 0 < ‖x‖ := norm_pos_iff.2 hx
    have hn : ‖(‖x‖⁻¹) • x‖ = 1 := by
      rw [norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ hx0.ne']
    have hn' : ‖-((‖x‖⁻¹) • x)‖ = 1 := by rw [norm_neg, hn]
    obtain ⟨-, k2, k3⟩ := form_entries_of_leg_readings hsym (hleg _ hn) (hleg _ hn') h0
    have ex : (((0 : ℝ), x) : ℝ × E) = ‖x‖ • ((0 : ℝ), (‖x‖⁻¹) • x) := by
      refine Prod.ext (by simp) ?_
      show x = ‖x‖ • ((‖x‖⁻¹) • x)
      rw [smul_smul, mul_inv_cancel₀ hx0.ne', one_smul]
    rw [ex]
    simp only [map_smul, LinearMap.smul_apply, smul_eq_mul]
    constructor
    · rw [abs_mul, abs_of_pos hx0, mul_comm]
      exact mul_le_mul_of_nonneg_right k2 hx0.le
    · have e : ‖x‖ * (‖x‖ * B (0, (‖x‖⁻¹) • x) (0, (‖x‖⁻¹) • x)) + ‖x‖ ^ 2
          = ‖x‖ ^ 2 * (B (0, (‖x‖⁻¹) • x) (0, (‖x‖⁻¹) • x) + 1) := by ring
      rw [e, abs_mul, abs_of_nonneg (sq_nonneg _), mul_comm]
      exact mul_le_mul_of_nonneg_right k3 (sq_nonneg _)
  have hall : ∀ x : E, |B (1, 0) (0, x)| ≤ 5 * ε / 6 * ‖x‖
      ∧ |B (0, x) (0, x) + ‖x‖ ^ 2| ≤ 125 * ε / 36 * ‖x‖ ^ 2 := fun x => by
    by_cases hx : x = 0
    · subst hx
      rw [hsym (1, 0) (0, 0), hB0, hB0]
      simp
    · exact hunit x hx
  refine ⟨?_, fun x => (hall x).2, fun x => (hall x).1, fun x hx => ?_⟩
  · have e3 : (((2 : ℝ), (0 : E)) : ℝ × E) = (2 : ℝ) • ((1 : ℝ), (0 : E)) := by
      refine Prod.ext ?_ ?_ <;> simp
    rw [e3] at h0
    simp only [map_smul, LinearMap.smul_apply, smul_eq_mul] at h0
    have := (abs_le.1 h0).1
    linarith only [this, hε]
  · have h1 := (abs_le.1 (hall x).2).2
    have hx0 : 0 < ‖x‖ ^ 2 := by
      have := norm_pos_iff.2 hx
      positivity
    nlinarith only [h1, hx0, hε]

/-- The Minkowski form meets the hypothesis exactly: the validation witness. -/
theorem minkowskiForm_leg_readings {n : E} (hn : ‖n‖ = 1) :
    minkowskiForm ((1 : ℝ), (3 / 5 : ℝ) • n) (1, (3 / 5 : ℝ) • n) = 16 / 25
      ∧ minkowskiForm ((2 : ℝ), (0 : E)) (2, 0) = 4 := by
  constructor
  · rw [← minkowskiSqD_eq_form, minkowskiSqD_eq]
    show (1 : ℝ) ^ 2 - ‖(3 / 5 : ℝ) • n‖ ^ 2 = 16 / 25
    rw [norm_smul, hn]
    norm_num
  · rw [← minkowskiSqD_eq_form, minkowskiSqD_eq]
    show (2 : ℝ) ^ 2 - ‖(0 : E)‖ ^ 2 = 4
    rw [norm_zero]
    norm_num

end Directions

/-! ### One rule for both observers, from dilation and the boost -/

/-- The open future cone of `1+1` in the coordinates `(t, x)`. -/
def openPlaneCone : Set (ℝ × ℝ) := {p | |p.2| < p.1}

/-- ★★★ **Dilation fixes the rest observer's rule.** If the clock carried at velocity `v` for a
rest time `t` reads `t √(1 − v²)`, for every `|v| < 1` and `t > 0`, the separation the rest
observer assigns to a displacement `(t, x)` with `|x| < t` is `√(t² − x²)`. -/
theorem rule_eq_interval_of_dilation {τ : ℝ × ℝ → ℝ}
    (hdil : ∀ t v : ℝ, 0 < t → |v| < 1 → τ (t, v * t) = t * √(1 - v ^ 2)) {p : ℝ × ℝ}
    (hp : p ∈ openPlaneCone) : τ p = √(p.1 ^ 2 - p.2 ^ 2) := by
  have hlt : |p.2| < p.1 := hp
  have ht : 0 < p.1 := lt_of_le_of_lt (abs_nonneg _) hlt
  have hv : |p.2 / p.1| < 1 := by
    rw [abs_div, abs_of_pos ht, div_lt_one ht]
    exact hlt
  have h1 := hdil p.1 (p.2 / p.1) ht hv
  have e1 : ((p.1, p.2 / p.1 * p.1) : ℝ × ℝ) = p :=
    Prod.ext rfl (by show p.2 / p.1 * p.1 = p.2; field_simp)
  rw [e1] at h1
  rw [h1]
  have e2 : p.1 ^ 2 - p.2 ^ 2 = p.1 ^ 2 * (1 - (p.2 / p.1) ^ 2) := by
    field_simp
  rw [e2, Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq ht.le]

/-- A boost maps the open future cone to itself. -/
theorem lorentzBoost_mem_openPlaneCone {β : ℝ} (hβ : |β| < 1) {p : ℝ × ℝ}
    (hp : p ∈ openPlaneCone) : lorentzBoost 1 β p ∈ openPlaneCone := by
  have hlt := abs_lt.1 (show |p.2| < p.1 from hp)
  have hb := abs_lt.1 hβ
  have hs := sqrt_one_sub_pos hβ
  show |(p.2 - β * p.1) / Real.sqrt (1 - β ^ 2 / 1 ^ 2)|
      < (p.1 - β * p.2 / 1 ^ 2) / Real.sqrt (1 - β ^ 2 / 1 ^ 2)
  rw [abs_div, abs_of_pos hs, div_lt_div_iff_of_pos_right hs, abs_lt]
  constructor
  · nlinarith only [mul_pos (sub_pos.2 hb.2) (by linarith only [hlt.1] : 0 < p.1 + p.2)]
  · nlinarith only [mul_pos (by linarith only [hb.1] : 0 < 1 + β) (sub_pos.2 hlt.2)]

/-- ★★★ **Both observers use one rule: derived from dilation and the boost.** If the rest
observer's separation is fixed by dilated clocks, then for every boost `β` and every displacement
of the open future cone, the rule applied to the boosted coordinates returns the same value. So
an observer whose coordinates are the boost of the rest observer's, using the rest observer's
rule on their own coordinates, obtains the recorded separation. -/
theorem rule_boost_invariant_of_dilation {τ : ℝ × ℝ → ℝ}
    (hdil : ∀ t v : ℝ, 0 < t → |v| < 1 → τ (t, v * t) = t * √(1 - v ^ 2)) {β : ℝ} (hβ : |β| < 1)
    {p : ℝ × ℝ} (hp : p ∈ openPlaneCone) : τ (lorentzBoost 1 β p) = τ p := by
  rw [rule_eq_interval_of_dilation hdil hp,
    rule_eq_interval_of_dilation hdil (lorentzBoost_mem_openPlaneCone hβ hp),
    lorentzBoost_interval hβ]

/-- ★★ **At the resolution of the records.** If an observer's coordinates `p'` of a displacement
are within `η` of the boost of the rest observer's `p`, in each component, the two intervals
differ by at most `2η (|t'| + |x'| + η)`. -/
theorem abs_interval_sub_le_of_near_boost {β η : ℝ} (hβ : |β| < 1) {p p' : ℝ × ℝ}
    (h1 : |p'.1 - (lorentzBoost 1 β p).1| ≤ η) (h2 : |p'.2 - (lorentzBoost 1 β p).2| ≤ η) :
    |(p'.1 ^ 2 - p'.2 ^ 2) - (p.1 ^ 2 - p.2 ^ 2)| ≤ 2 * η * (|p'.1| + |p'.2| + η) := by
  rw [← lorentzBoost_interval hβ p]
  obtain ⟨b, hb⟩ : ∃ b : ℝ × ℝ, b = lorentzBoost 1 β p := ⟨_, rfl⟩
  rw [← hb] at h1 h2 ⊢
  have hη : 0 ≤ η := (abs_nonneg _).trans h1
  have k : ∀ x y : ℝ, |x - y| ≤ η → |x ^ 2 - y ^ 2| ≤ η * (2 * |x| + η) := fun x y h => by
    have e : x ^ 2 - y ^ 2 = (x - y) * (x + y) := by ring
    have h3 : |x + y| ≤ 2 * |x| + η := by
      have e2 : x + y = 2 * x - (x - y) := by ring
      rw [e2]
      refine (abs_sub _ _).trans ?_
      rw [abs_mul, abs_two]
      linarith only [h]
    rw [e, abs_mul]
    exact mul_le_mul h h3 (abs_nonneg _) hη
  have a := abs_le.1 (k _ _ h1)
  have c := abs_le.1 (k _ _ h2)
  rw [abs_le]
  constructor <;> nlinarith only [a.1, a.2, c.1, c.2]

end CSD.RecordLayer

end
