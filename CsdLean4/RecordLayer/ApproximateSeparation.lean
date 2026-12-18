/-
Copyright (c) 2026 Zayn Blore. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zayn Blore
-/
module

public import CsdLean4.RecordLayer.ProperTimeSeparation

/-!
# The cone theorem with errors

**Category:** 7-SigmaLayer (the record layer; the geometry half of records→spacetime).
BACKLOG #446 (towards #298; the cone route with errors).

A reading taken from records is not an exact separation. This file says what survives of the cone
theorem when the conditions hold only within errors, in two forms.

## What is proved

**From the defect of the parallelogram-type identity** (no hypothesis on `τ` at all):

* `polDefect τ v w` — `τ (v + 2w)² + τ v² − 2 τ (v + w)² − 2 τ w²`;
  `posPolarizable_iff_polDefect`;
* ★★★ `hypPairing_add_left_defect` — **the failure of the pairing to be additive is exactly
  `(D(v, u + w) − D(v + 2u, w) − 2 D(v + w, u) + D(v, u)) / 4`**, with `D = polDefect τ`;
* ★★ `abs_hypPairing_add_left_le` — so if those four defects are at most `ε` in size, the pairing
  is additive within `5 ε / 4`.

**From closeness to an exact separation.** If `|τ' v − τ v| ≤ δ` on the cone, where `τ` is a
hyperbolic norm:

* ★ `abs_sq_sub_sq_le_of_near` — `|τ' v² − τ v²| ≤ δ (2 τ v + δ)`;
* ★★ `add_le_add_of_near` — the reverse triangle inequality holds for `τ'` within `3 δ`;
* ★★ `abs_polDefect_le_of_near` — if `τ` is positively polarizable, the defect of `τ'` at `v`, `w`
  is at most `δ (2 τ (v + 2w) + δ) + δ (2 τ v + δ) + 2 δ (2 τ (v + w) + δ) + 2 δ (2 τ w + δ)`;
* ★★★ `abs_reading_sq_sub_form_le` — **a reading of pairs of events within `δ` of an event
  separation whose square is a form `B` of the displacement has its own square within
  `δ (2 d e₁ e₂ + δ)` of `B (e₂ − e₁) (e₂ − e₁)`**;
* ★★★ `abs_reading_sq_sub_minkowskiSqD_le` — **a reading within `δ` of the proper time of the
  displacement has its square within `δ (2 · proper time + δ)` of the Minkowski interval**, in
  every dimension; `reading_add_le` — and obeys the reverse triangle inequality within `3 δ`.

## What this says and does not say

* The second group assumes the reading is within `δ` of an exact separation. It does not prove that
  any reading in this library is; the packet clocks of this library are compared with the dilated
  rate within stated errors (`specs/unified-record-spacetime-plan.md`, UD-235, UD-238, UD-327), and
  joining those statements to `abs_reading_sq_sub_minkowskiSqD_le` is not done here.
* The first group is exact and assumes nothing, but it controls additivity only. A bilinear form
  near an approximately additive pairing, with a bound, is not constructed.
* The errors are absolute. They are not small against `τ` for short displacements.

References: `specs/BACKLOG.md` #446, #298, #296; arXiv:2508.17052;
`RecordLayer/HyperbolicNorm.lean` (`hypPairing_add_left`), `RecordLayer/ProperTimeSeparation.lean`
(`eventSeparation_lorentzian`, `properTime_lorentzian`); `specs/future-work.md`.
-/

@[expose] public section

noncomputable section

namespace CSD.RecordLayer

variable {V : Type*} [AddCommGroup V] [Module ℝ V] {F : Set V} {τ τ' : V → ℝ}

/-! ### The defect of the parallelogram-type identity -/

/-- The defect of the parallelogram-type identity at `v`, `w`. -/
def polDefect (τ : V → ℝ) (v w : V) : ℝ :=
  τ (v + (w + w)) ^ 2 + τ v ^ 2 - 2 * τ (v + w) ^ 2 - 2 * τ w ^ 2

omit [Module ℝ V] in
theorem posPolarizable_iff_polDefect :
    PosPolarizable F τ ↔ ∀ ⦃v w : V⦄, v ∈ F → w ∈ F → polDefect τ v w = 0 := by
  unfold PosPolarizable polDefect
  constructor
  · intro h v w hv hw
    linarith [h hv hw]
  · intro h v w hv hw
    linarith [h hv hw]

omit [Module ℝ V] in
/-- **The failure of the pairing to be additive, in terms of four defects.** No hypothesis. -/
theorem hypPairing_add_left_defect (τ : V → ℝ) (v u w : V) :
    hypPairing τ (v + u) w - hypPairing τ v w - hypPairing τ u w =
      (polDefect τ v (u + w) - polDefect τ (v + (u + u)) w - 2 * polDefect τ (v + w) u +
        polDefect τ v u) / 4 := by
  simp only [hypPairing, polDefect]
  rw [show v + (u + w + (u + w)) = v + (u + u) + (w + w) by abel,
    show v + (u + u) + w = v + w + (u + u) by abel,
    show v + w + u = v + (u + w) by abel, add_assoc v u w]
  ring

omit [Module ℝ V] in
/-- **If the four defects are at most `ε` in size, the pairing is additive within `5 ε / 4`.** -/
theorem abs_hypPairing_add_left_le {ε : ℝ} {v u w : V}
    (h1 : |polDefect τ v (u + w)| ≤ ε) (h2 : |polDefect τ (v + (u + u)) w| ≤ ε)
    (h3 : |polDefect τ (v + w) u| ≤ ε) (h4 : |polDefect τ v u| ≤ ε) :
    |hypPairing τ (v + u) w - hypPairing τ v w - hypPairing τ u w| ≤ 5 * ε / 4 := by
  rw [hypPairing_add_left_defect]
  have a1 := abs_le.1 h1
  have a2 := abs_le.1 h2
  have a3 := abs_le.1 h3
  have a4 := abs_le.1 h4
  rw [abs_le]
  constructor <;> linarith

/-! ### A reading near an exact separation -/

/-- Squares of two numbers within `δ`, the second nonnegative. -/
theorem abs_sq_sub_sq_le_of_near {a b δ : ℝ} (hb : 0 ≤ b) (h : |a - b| ≤ δ) :
    |a ^ 2 - b ^ 2| ≤ δ * (2 * b + δ) := by
  have h1 := abs_le.1 h
  have hδ : 0 ≤ δ := (abs_nonneg _).trans h
  have h2 : (a - b) ^ 2 ≤ δ ^ 2 := sq_le_sq' h1.1 h1.2
  have h3 : a ^ 2 - b ^ 2 = 2 * b * (a - b) + (a - b) ^ 2 := by ring
  have h4 : b * (a - b) ≤ b * δ := mul_le_mul_of_nonneg_left h1.2 hb
  have h5 : b * -δ ≤ b * (a - b) := mul_le_mul_of_nonneg_left h1.1 hb
  rw [h3, abs_le]
  constructor <;> nlinarith [sq_nonneg (a - b), mul_nonneg hδ hb]

/-- **The reverse triangle inequality within `3 δ`** for a reading within `δ` of a hyperbolic
norm. -/
theorem add_le_add_of_near (h : IsHyperbolicNorm F τ) {δ : ℝ}
    (hnear : ∀ v ∈ F, |τ' v - τ v| ≤ δ) {v w : V} (hv : v ∈ F) (hw : w ∈ F) :
    τ' v + τ' w ≤ τ' (v + w) + 3 * δ := by
  have h1 := abs_le.1 (hnear v hv)
  have h2 := abs_le.1 (hnear w hw)
  have h3 := abs_le.1 (hnear (v + w) (h.add_mem hv hw))
  linarith [h.add_le hv hw]

/-- **The defect of a reading within `δ` of a positively polarizable hyperbolic norm.** -/
theorem abs_polDefect_le_of_near (h : IsHyperbolicNorm F τ) (hp : PosPolarizable F τ) {δ : ℝ}
    (hnear : ∀ v ∈ F, |τ' v - τ v| ≤ δ) {v w : V} (hv : v ∈ F) (hw : w ∈ F) :
    |polDefect τ' v w| ≤
      δ * (2 * τ (v + (w + w)) + δ) + δ * (2 * τ v + δ) + 2 * (δ * (2 * τ (v + w) + δ)) +
        2 * (δ * (2 * τ w + δ)) := by
  have hvww := h.add_mem hv (h.add_mem hw hw)
  have hvw := h.add_mem hv hw
  have e1 := abs_le.1 (abs_sq_sub_sq_le_of_near (h.nonneg hvww) (hnear _ hvww))
  have e2 := abs_le.1 (abs_sq_sub_sq_le_of_near (h.nonneg hv) (hnear _ hv))
  have e3 := abs_le.1 (abs_sq_sub_sq_le_of_near (h.nonneg hvw) (hnear _ hvw))
  have e4 := abs_le.1 (abs_sq_sub_sq_le_of_near (h.nonneg hw) (hnear _ hw))
  have h0 := hp hv hw
  unfold polDefect
  rw [abs_le]
  constructor <;> linarith

/-- **A reading within `δ` of an event separation whose square is a form of the displacement has
its square within `δ (2 d + δ)` of that form.** -/
theorem abs_reading_sq_sub_form_le {d r : V → V → ℝ} (h : IsEventSeparation F d)
    {B : V →ₗ[ℝ] V →ₗ[ℝ] ℝ}
    (hB : ∀ e₁ e₂ : V, e₂ - e₁ ∈ F → d e₁ e₂ ^ 2 = B (e₂ - e₁) (e₂ - e₁)) {δ : ℝ} {e₁ e₂ : V}
    (he : e₂ - e₁ ∈ F) (hnear : |r e₁ e₂ - d e₁ e₂| ≤ δ) :
    |r e₁ e₂ ^ 2 - B (e₂ - e₁) (e₂ - e₁)| ≤ δ * (2 * d e₁ e₂ + δ) := by
  rw [← hB e₁ e₂ he]
  exact abs_sq_sub_sq_le_of_near (h.nonneg he) hnear

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- **A reading within `δ` of the proper time has its square within `δ (2 · proper time + δ)` of
the Minkowski interval.** -/
theorem abs_reading_sq_sub_minkowskiSqD_le {r : ℝ × E → ℝ × E → ℝ} {δ : ℝ} {e₁ e₂ : ℝ × E}
    (he : e₂ - e₁ ∈ futureCone) (hnear : |r e₁ e₂ - properTime (e₂ - e₁)| ≤ δ) :
    |r e₁ e₂ ^ 2 - minkowskiSqD (e₂ - e₁)| ≤ δ * (2 * properTime (e₂ - e₁) + δ) := by
  rw [← properTime_sq he]
  exact abs_sq_sub_sq_le_of_near (properTime_nonneg _) hnear

/-- A reading within `δ` of the proper time obeys the reverse triangle inequality within `3 δ`. -/
theorem reading_add_le {r : ℝ × E → ℝ × E → ℝ} {δ : ℝ}
    (hnear : ∀ e₁ e₂ : ℝ × E, e₂ - e₁ ∈ futureCone → |r e₁ e₂ - properTime (e₂ - e₁)| ≤ δ)
    {e₁ e₂ e₃ : ℝ × E} (h12 : e₂ - e₁ ∈ futureCone) (h23 : e₃ - e₂ ∈ futureCone) :
    r e₁ e₂ + r e₂ e₃ ≤ r e₁ e₃ + 3 * δ := by
  have h13 : e₃ - e₁ ∈ futureCone := by
    have h0 := add_mem_futureCone h12 h23
    rwa [sub_add_sub_cancel'] at h0
  have a1 := abs_le.1 (hnear e₁ e₂ h12)
  have a2 := abs_le.1 (hnear e₂ e₃ h23)
  have a3 := abs_le.1 (hnear e₁ e₃ h13)
  have h4 := isHyperbolicNorm_properTime.add_le h12 h23
  rw [sub_add_sub_cancel'] at h4
  linarith

end CSD.RecordLayer
