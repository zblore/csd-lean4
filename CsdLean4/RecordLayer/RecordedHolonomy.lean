/-
Copyright (c) 2026 Zayn Blore. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zayn Blore
-/
module

public import Mathlib.Analysis.Normed.Operator.Basic
public import Mathlib.Analysis.Normed.Operator.Mul
public import CsdLean4.RecordLayer.RecordHolonomy

/-!
# Transitions and a holonomy read from records with errors

**Category:** 7-SigmaLayer (the record layer). BACKLOG #447, RS11, tasks 4, 5 and 6, owed item
(b) of block (31): the link between charts read from records and the holonomy test; the
architecture is `specs/operational-spacetime-architecture.md` §8 (nodes C4, C6). No
assumption: normed linear algebra, no flow in this file.

`transition_unique` (UD-474) fixes the map between two charts from exact separations that
span. Records have errors. Here the determination is made quantitative, and with it the
holonomy test: maps fitted to recorded separations are close to any ideal maps that fit the
same records, so a product of fitted maps around a closed chain is close to the product of
the ideal ones.

* `IsFrame` — a family of vectors in which every vector has coordinates of total size at
  most `κ` times its length; `IsFrame.mono`, `IsFrame.map`;
* ★★ `opNorm_le_of_frame` — a linear map small on a frame is small;
* ★★★ `transition_determined` — **the transition is determined by records within their
  errors.** If the recorded separations `u k` of one chart are within `α` of a frame `f k`,
  those of the other chart `w k` within `β` of `Λ (f k)`, and `T` fits the records within
  `η` (`‖w k − T (u k)‖ ≤ η`), then `‖T − Λ‖ ≤ 2 κ (η + β + α ‖Λ‖)` when `κ α ≤ 1/2`;
* ★★★ `norm_comp₃_sub_le` — **a product of three fitted maps is close to the product of the
  ideal ones**: within `D₁ (‖Λ₂‖ + D₂)(‖Λ₃‖ + D₃) + ‖Λ₁‖ D₂ (‖Λ₃‖ + D₃) + ‖Λ₁‖ ‖Λ₂‖ D₃`.

## Exact scope

* **The ideal maps are any maps that fit**, not a geometry assumed in advance: the theorems
  compare two descriptions of the same records. When ideal maps whose product is the
  identity exist (a flat description), every fitted holonomy is near the identity; a fitted
  holonomy farther from the identity than the bound shows that no flat description fits.
* A frame is finitely many vectors that span with a stated conditioning; in space-time it is
  four separations, hence five events.
* Three maps: a triangle of charts. Longer chains are not written out.

References: `specs/future-work.md` (records to spacetime); `specs/BACKLOG.md` #447;
`specs/operational-spacetime-architecture.md` (§8, C4, C6);
`specs/unified-record-spacetime-plan.md` (UD-474, UD-481, UD-483);
`RecordLayer/EffectiveMetric.lean` (`transition_unique`, `holonomy_eq_one_of_flat`);
`RecordLayer/MetricConditions.lean` (`twoEvent_transitions`).
-/

@[expose] public section

noncomputable section

namespace CSD.RecordLayer

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] {m : Type*} [Fintype m]

/-- **A frame with conditioning `κ`**: every vector is a combination of the `f k` with
coefficients of total size at most `κ` times its length. -/
def IsFrame (f : m → V) (κ : ℝ) : Prop :=
  ∀ v : V, ∃ c : m → ℝ, v = ∑ k, c k • f k ∧ ∑ k, |c k| ≤ κ * ‖v‖

theorem IsFrame.mono {f : m → V} {κ κ' : ℝ} (h : IsFrame f κ) (hκ : κ ≤ κ') :
    IsFrame f κ' := fun v => by
  obtain ⟨c, h1, h2⟩ := h v
  exact ⟨c, h1, h2.trans (mul_le_mul_of_nonneg_right hκ (norm_nonneg v))⟩

/-- The image of a frame under an invertible map is a frame. -/
theorem IsFrame.map {f : m → V} {κ : ℝ} (h : IsFrame f κ) (hκ : 0 ≤ κ) {Λ Λ' : V →L[ℝ] V}
    (hinv : ∀ v, Λ (Λ' v) = v) : IsFrame (fun k => Λ (f k)) (κ * ‖Λ'‖) := fun v => by
  obtain ⟨c, h1, h2⟩ := h (Λ' v)
  refine ⟨c, ?_, ?_⟩
  · have := congrArg Λ h1
    rw [hinv, map_sum] at this
    simpa only [map_smul] using this
  · calc ∑ k, |c k| ≤ κ * ‖Λ' v‖ := h2
      _ ≤ κ * (‖Λ'‖ * ‖v‖) := mul_le_mul_of_nonneg_left (Λ'.le_opNorm v) hκ
      _ = κ * ‖Λ'‖ * ‖v‖ := by ring

/-- ★★ **A linear map small on a frame is small.** -/
theorem opNorm_le_of_frame {f : m → V} {κ : ℝ} (h : IsFrame f κ) (hκ : 0 ≤ κ)
    (Δ : V →L[ℝ] V) {B : ℝ} (hB : 0 ≤ B) (hΔ : ∀ k, ‖Δ (f k)‖ ≤ B) : ‖Δ‖ ≤ κ * B := by
  refine Δ.opNorm_le_bound (mul_nonneg hκ hB) fun v => ?_
  obtain ⟨c, h1, h2⟩ := h v
  have e : Δ v = ∑ k, c k • Δ (f k) := by
    conv_lhs => rw [h1]
    rw [map_sum]
    simp only [map_smul]
  rw [e]
  calc ‖∑ k, c k • Δ (f k)‖ ≤ ∑ k, ‖c k • Δ (f k)‖ := norm_sum_le _ _
    _ ≤ ∑ k, |c k| * B := Finset.sum_le_sum fun k _ => by
        rw [norm_smul, Real.norm_eq_abs]
        exact mul_le_mul_of_nonneg_left (hΔ k) (abs_nonneg _)
    _ = (∑ k, |c k|) * B := by rw [Finset.sum_mul]
    _ ≤ κ * ‖v‖ * B := mul_le_mul_of_nonneg_right h2 hB
    _ = κ * B * ‖v‖ := by ring

/-- ★★★ **The transition is determined by records within their errors.** -/
theorem transition_determined [Nonempty m] {f : m → V} {κ : ℝ} (h : IsFrame f κ)
    (hκ : 0 ≤ κ) {T Λ : V →L[ℝ] V} {u w : m → V} {α β η : ℝ}
    (hu : ∀ k, ‖u k - f k‖ ≤ α) (hw : ∀ k, ‖w k - Λ (f k)‖ ≤ β)
    (hfit : ∀ k, ‖w k - T (u k)‖ ≤ η) (hsmall : κ * α ≤ 1 / 2) :
    ‖T - Λ‖ ≤ 2 * κ * (η + β + α * ‖Λ‖) := by
  obtain ⟨k₀⟩ := (inferInstance : Nonempty m)
  have hα : 0 ≤ α := (norm_nonneg _).trans (hu k₀)
  have hβ : 0 ≤ β := (norm_nonneg _).trans (hw k₀)
  have hη : 0 ≤ η := (norm_nonneg _).trans (hfit k₀)
  have hT : ‖T‖ ≤ ‖Λ‖ + ‖T - Λ‖ := by
    have := norm_add_le Λ (T - Λ)
    rwa [add_sub_cancel] at this
  have hB : 0 ≤ (‖Λ‖ + ‖T - Λ‖) * α + η + β := by positivity
  have hk : ∀ k, ‖(T - Λ) (f k)‖ ≤ (‖Λ‖ + ‖T - Λ‖) * α + η + β := fun k => by
    have e : (T - Λ) (f k) = T (f k - u k) + (T (u k) - w k) + (w k - Λ (f k)) := by
      simp only [sub_apply, map_sub]
      abel
    rw [e]
    have a1 : ‖T (f k - u k)‖ ≤ (‖Λ‖ + ‖T - Λ‖) * α := by
      calc ‖T (f k - u k)‖ ≤ ‖T‖ * ‖f k - u k‖ := T.le_opNorm _
        _ ≤ (‖Λ‖ + ‖T - Λ‖) * α :=
            mul_le_mul hT (by rw [norm_sub_rev]; exact hu k) (norm_nonneg _) (by positivity)
    have a2 : ‖T (u k) - w k‖ ≤ η := by rw [norm_sub_rev]; exact hfit k
    have := norm_add₃_le (a := T (f k - u k)) (b := T (u k) - w k) (c := w k - Λ (f k))
    linarith [hw k]
  have hD := opNorm_le_of_frame h hκ (T - Λ) hB hk
  have hDn := norm_nonneg (T - Λ)
  have hΛ := norm_nonneg Λ
  nlinarith [mul_le_mul_of_nonneg_right hsmall hDn]

/-- ★★★ **A product of three fitted maps is close to the product of the ideal ones.** -/
theorem norm_comp₃_sub_le {T₁ T₂ T₃ Λ₁ Λ₂ Λ₃ : V →L[ℝ] V} {D₁ D₂ D₃ : ℝ}
    (h1 : ‖T₁ - Λ₁‖ ≤ D₁) (h2 : ‖T₂ - Λ₂‖ ≤ D₂) (h3 : ‖T₃ - Λ₃‖ ≤ D₃) :
    ‖T₁.comp (T₂.comp T₃) - Λ₁.comp (Λ₂.comp Λ₃)‖
      ≤ D₁ * (‖Λ₂‖ + D₂) * (‖Λ₃‖ + D₃) + ‖Λ₁‖ * D₂ * (‖Λ₃‖ + D₃) + ‖Λ₁‖ * ‖Λ₂‖ * D₃ := by
  have hD1 : 0 ≤ D₁ := (norm_nonneg _).trans h1
  have hD2 : 0 ≤ D₂ := (norm_nonneg _).trans h2
  have hT2 : ‖T₂‖ ≤ ‖Λ₂‖ + D₂ := by
    have := norm_add_le Λ₂ (T₂ - Λ₂)
    rw [add_sub_cancel] at this
    linarith
  have hT3 : ‖T₃‖ ≤ ‖Λ₃‖ + D₃ := by
    have := norm_add_le Λ₃ (T₃ - Λ₃)
    rw [add_sub_cancel] at this
    linarith
  have e : T₁.comp (T₂.comp T₃) - Λ₁.comp (Λ₂.comp Λ₃)
      = (T₁ - Λ₁).comp (T₂.comp T₃) + Λ₁.comp ((T₂ - Λ₂).comp T₃)
        + Λ₁.comp (Λ₂.comp (T₃ - Λ₃)) := by
    ext v
    simp only [sub_apply, add_apply,
      ContinuousLinearMap.comp_apply, map_sub]
    abel
  have n1 : ‖(T₁ - Λ₁).comp (T₂.comp T₃)‖ ≤ D₁ * (‖Λ₂‖ + D₂) * (‖Λ₃‖ + D₃) := by
    calc ‖(T₁ - Λ₁).comp (T₂.comp T₃)‖ ≤ ‖T₁ - Λ₁‖ * ‖T₂.comp T₃‖ :=
          ContinuousLinearMap.opNorm_comp_le _ _
      _ ≤ ‖T₁ - Λ₁‖ * (‖T₂‖ * ‖T₃‖) :=
          mul_le_mul_of_nonneg_left (ContinuousLinearMap.opNorm_comp_le _ _) (norm_nonneg _)
      _ ≤ D₁ * ((‖Λ₂‖ + D₂) * (‖Λ₃‖ + D₃)) :=
          mul_le_mul h1 (mul_le_mul hT2 hT3 (norm_nonneg _) (by positivity))
            (by positivity) hD1
      _ = D₁ * (‖Λ₂‖ + D₂) * (‖Λ₃‖ + D₃) := by ring
  have n2 : ‖Λ₁.comp ((T₂ - Λ₂).comp T₃)‖ ≤ ‖Λ₁‖ * D₂ * (‖Λ₃‖ + D₃) := by
    calc ‖Λ₁.comp ((T₂ - Λ₂).comp T₃)‖ ≤ ‖Λ₁‖ * ‖(T₂ - Λ₂).comp T₃‖ :=
          ContinuousLinearMap.opNorm_comp_le _ _
      _ ≤ ‖Λ₁‖ * (‖T₂ - Λ₂‖ * ‖T₃‖) :=
          mul_le_mul_of_nonneg_left (ContinuousLinearMap.opNorm_comp_le _ _) (norm_nonneg _)
      _ ≤ ‖Λ₁‖ * (D₂ * (‖Λ₃‖ + D₃)) :=
          mul_le_mul_of_nonneg_left (mul_le_mul h2 hT3 (norm_nonneg _) hD2) (norm_nonneg _)
      _ = ‖Λ₁‖ * D₂ * (‖Λ₃‖ + D₃) := by ring
  have n3 : ‖Λ₁.comp (Λ₂.comp (T₃ - Λ₃))‖ ≤ ‖Λ₁‖ * ‖Λ₂‖ * D₃ := by
    calc ‖Λ₁.comp (Λ₂.comp (T₃ - Λ₃))‖ ≤ ‖Λ₁‖ * ‖Λ₂.comp (T₃ - Λ₃)‖ :=
          ContinuousLinearMap.opNorm_comp_le _ _
      _ ≤ ‖Λ₁‖ * (‖Λ₂‖ * ‖T₃ - Λ₃‖) :=
          mul_le_mul_of_nonneg_left (ContinuousLinearMap.opNorm_comp_le _ _) (norm_nonneg _)
      _ ≤ ‖Λ₁‖ * (‖Λ₂‖ * D₃) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left h3 (norm_nonneg _))
            (norm_nonneg _)
      _ = ‖Λ₁‖ * ‖Λ₂‖ * D₃ := by ring
  rw [e]
  have := norm_add₃_le (a := (T₁ - Λ₁).comp (T₂.comp T₃))
    (b := Λ₁.comp ((T₂ - Λ₂).comp T₃)) (c := Λ₁.comp (Λ₂.comp (T₃ - Λ₃)))
  linarith

end CSD.RecordLayer

end
