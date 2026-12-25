/-
Copyright (c) 2026 Zayn Blore. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zayn Blore
-/
module

public import CsdLean4.RecordLayer.ProperTimeSeparation

/-!
# A Lorentzian separation that vanishes on the boundary has the round cone

**Category:** 7-SigmaLayer (the record layer; the geometry half of records→spacetime).
BACKLOG #446 (remainder (iii), the general L4 question) and #447 (RS9);
`specs/unified-record-spacetime-plan.md`, UD-416.

The cone theorem (`hyperbolicNorm_lorentzian`) gives a form `B` from a separation `τ` on a cone
`F`, and does not say what `F` is. This file answers that under two stated hypotheses on the
cone, in every dimension and with no topology on the space.

## What is proved

* `LineClosed F` — every line meets `F` in a closed set of parameters; `coneCore F` — the points
  from which a short step in every direction stays in `F`; `NullBoundary F τ` — `τ` is zero at
  every point of `F` outside the core; `formCone B t` — `{v | 0 ≤ B v v ∧ 0 ≤ B t v}`.
* `subset_formCone` — a cone carrying a hyperbolic norm whose pairing is `B` lies in
  `formCone B t`;
* ★★ `mem_of_form_pos` — with a line-closed cone and a null boundary, every `v` with
  `0 < B v v` and `0 < B t v` is in the cone (along the segment from `t` to `v` the form stays
  positive, so the segment cannot leave through a point where `τ` is zero);
* ★★★ `cone_eq_formCone` — **`F = formCone B t`**: hyperbolic norm `τ` on `F`, symmetric `B`
  equal to the pairing on `F`, `τ t = 1`, `F` line-closed, `τ` null on the boundary. No
  dimension, no topology, no strict hyperbolicity;
* ★★ `mem_cone_iff_round` — in the splitting `v = B t v • t + x`, `B t x = 0`:
  `v ∈ F ↔ 0 ≤ B t v ∧ −B x x ≤ (B t v)²`, the round cone of the positive form `−B` on the
  complement of `t`;
* ★★★ `lorentzian_null_boundary_round` — the cone theorem and the round cone in one statement;
* ★★ `no_null_boundary_of_not_formCone` — the contrapositive: a cone that is not the form's cone
  has a boundary point where the separation is not zero.

**The hypothesis cannot be dropped.**

* ★★ `posPolarizable_linear` — a linear functional that is nonnegative on a cone is a positively
  polarizable hyperbolic norm on it, whatever the cone; its pairing is a form of rank one.
  With `elapsed_fails_only_strict` and the quadrant model of `HyperbolicNormModels`, separations
  that do not vanish on the boundary live on cones of any shape.

**Validation witness.**

* `lineClosed_futureCone`, `mem_coneCore_futureCone`, `nullBoundary_properTime`,
  ★★ `futureCone_eq_formCone` — the closed future cone of `ℝ × E` is line-closed, proper time
  vanishes on its boundary, and the cone is `formCone minkowskiForm (1, 0)`.

## What this says and does not say

* "Round up to linear equivalence" is stated as `mem_cone_iff_round`: the cone is the round cone
  of the form the separation itself gives. No normal form of `B` by a basis is constructed.
* Line-closedness and the null boundary are hypotheses on the cone. Neither is derived for a
  separation read from records in this library; the three-clock readings of the torus family
  are away from the boundary.
* The paper's abstract cone, its spanned space and its Theorems 3.22(i), (iii) and 3.34 are not
  formalised: nothing in the record construction uses them (the cones here are subsets of a
  vector space from the start).

References: `specs/BACKLOG.md` #446, #447, #298; arXiv:2508.17052;
`RecordLayer/HyperbolicNorm.lean` (`hyperbolicNorm_lorentzian`, `mul_le_hypPairing`),
`RecordLayer/ProperTimeSeparation.lean` (`properTime_lorentzian`),
`RecordLayer/HyperbolicNormModels.lean` (`elapsed_fails_only_strict`); `specs/future-work.md`.
-/

@[expose] public section

open RealInnerProductSpace

noncomputable section

namespace CSD.RecordLayer

/-! ### Cones closed along lines, and the points with room around them -/

section Rigidity

variable {V : Type*} [AddCommGroup V] [Module ℝ V] {F : Set V} {τ : V → ℝ}
  {B : V →ₗ[ℝ] V →ₗ[ℝ] ℝ}

/-- `F` is closed along every line: the parameters at which a line is in `F` are a closed set of
`ℝ`. No topology on `V` is used. -/
def LineClosed (F : Set V) : Prop := ∀ a b : V, IsClosed {s : ℝ | a + s • b ∈ F}

/-- **The points of `F` with room around them in every direction** (the algebraic interior). -/
def coneCore (F : Set V) : Set V := {w | ∀ u : V, ∃ ε : ℝ, 0 < ε ∧ w + ε • u ∈ F}

/-- **The separation vanishes on the boundary of the cone**: at every point of `F` that has no
room around it in some direction. -/
def NullBoundary (F : Set V) (τ : V → ℝ) : Prop := ∀ w ∈ F, w ∉ coneCore F → τ w = 0

/-- The solid cone of a bilinear form `B` about `t`: `0 ≤ B v v` and `0 ≤ B t v`. -/
def formCone (B : V →ₗ[ℝ] V →ₗ[ℝ] ℝ) (t : V) : Set V := {v | 0 ≤ B v v ∧ 0 ≤ B t v}

/-- A cone is inside the solid cone of its induced form. -/
theorem subset_formCone (h : IsHyperbolicNorm F τ)
    (hB : ∀ v ∈ F, ∀ w ∈ F, B v w = hypPairing τ v w) {t : V} (ht : t ∈ F) :
    F ⊆ formCone B t := fun v hv => by
  refine ⟨?_, ?_⟩
  · rw [inducedForm_self h hB hv]
    positivity
  · rw [hB t ht v hv]
    exact (mul_nonneg (h.nonneg ht) (h.nonneg hv)).trans (mul_le_hypPairing h ht hv)

/-- The form on a point of the segment from `t` to `v`. -/
theorem form_segment (hsym : ∀ x y, B x y = B y x) (t v : V) (s : ℝ) :
    B (t + s • (v - t)) (t + s • (v - t))
      = (1 - s) ^ 2 * B t t + 2 * s * (1 - s) * B t v + s ^ 2 * B v v := by
  have e : t + s • (v - t) = (1 - s) • t + s • v := by
    rw [smul_sub, sub_smul, one_smul]
    abel
  rw [e]
  simp only [map_add, map_smul, LinearMap.add_apply, LinearMap.smul_apply, smul_eq_mul]
  rw [hsym v t]
  ring

/-- ★★ **A point strictly inside the solid cone of the induced form is in the cone.** Let `τ` be
a hyperbolic norm on a cone `F` closed along lines, with a symmetric form `B` equal to the
pairing on `F`, a unit vector `t ∈ F`, and `τ` zero on the boundary of `F`. Then every `v` with
`0 < B v v` and `0 < B t v` is in `F`. -/
theorem mem_of_form_pos (h : IsHyperbolicNorm F τ)
    (hB : ∀ v ∈ F, ∀ w ∈ F, B v w = hypPairing τ v w) (hsym : ∀ x y, B x y = B y x) {t : V}
    (ht : t ∈ F) (ht1 : τ t = 1) (hcl : LineClosed F) (hbd : NullBoundary F τ) {v : V}
    (hv : 0 < B v v) (htv : 0 < B t v) : v ∈ F := by
  have hBtt : B t t = 1 := by
    rw [inducedForm_self h hB ht, ht1]
    norm_num
  -- the last parameter of the segment from `t` to `v` that is in `F`
  have hS : IsCompact ({s : ℝ | t + s • (v - t) ∈ F} ∩ Set.Icc 0 1) :=
    Set.inter_comm _ _ ▸ isCompact_Icc.inter_right (hcl t (v - t))
  have h0 : (0 : ℝ) ∈ {s : ℝ | t + s • (v - t) ∈ F} ∩ Set.Icc 0 1 :=
    ⟨by
      show t + (0 : ℝ) • (v - t) ∈ F
      rw [zero_smul, add_zero]
      exact ht, le_rfl, zero_le_one⟩
  obtain ⟨hsF, hs0, hs1⟩ := hS.sSup_mem ⟨0, h0⟩
  set s := sSup ({s : ℝ | t + s • (v - t) ∈ F} ∩ Set.Icc 0 1) with hsd
  rcases eq_or_lt_of_le hs1 with h1 | h1
  · have e : t + s • (v - t) = v := by
      rw [h1, one_smul]
      abel
    rw [← e]
    exact hsF
  · exfalso
    -- the last point has no room towards `v`
    have hnc : t + s • (v - t) ∉ coneCore F := by
      intro hc
      obtain ⟨ε, hε, hεF⟩ := hc (v - t)
      -- a point further along the segment, still before `v`
      have hm0 : 0 < min ε (1 - s) := lt_min hε (by linarith only [h1])
      have hθ0 : 0 ≤ min ε (1 - s) / ε := div_nonneg hm0.le hε.le
      have hθ1 : min ε (1 - s) / ε ≤ 1 := (div_le_one hε).2 (min_le_left _ _)
      have hmem : t + (s + min ε (1 - s)) • (v - t) ∈ F := by
        have e : t + (s + min ε (1 - s)) • (v - t)
            = (1 - min ε (1 - s) / ε) • (t + s • (v - t))
              + (min ε (1 - s) / ε) • (t + s • (v - t) + ε • (v - t)) := by
          have e2 : min ε (1 - s) = (min ε (1 - s) / ε) * ε := (div_mul_cancel₀ _ hε.ne').symm
          generalize min ε (1 - s) / ε = θ at e2 ⊢
          rw [e2]
          module
        rw [e]
        exact h.add_mem (h.smul_mem (by linarith only [hθ1]) hsF) (h.smul_mem hθ0 hεF)
      have hle : s + min ε (1 - s) ≤ s :=
        le_csSup hS.bddAbove ⟨hmem, by linarith only [hs0, hm0],
          by linarith only [min_le_right ε (1 - s)]⟩
      linarith only [hle, hm0]
    have hτ : τ (t + s • (v - t)) = 0 := hbd _ hsF hnc
    have hz : B (t + s • (v - t)) (t + s • (v - t)) = 0 := by
      rw [inducedForm_self h hB hsF, hτ]
      norm_num
    rw [form_segment hsym, hBtt] at hz
    have p1 : 0 < (1 - s) ^ 2 := by
      have : 0 < 1 - s := by linarith only [h1]
      positivity
    have p2 : 0 ≤ 2 * s * (1 - s) * B t v :=
      mul_nonneg (mul_nonneg (by linarith only [hs0]) (by linarith only [h1])) htv.le
    have p3 : 0 ≤ s ^ 2 * B v v := mul_nonneg (sq_nonneg s) hv.le
    linarith only [hz, p1, p2, p3]

/-- ★★★ **A Lorentzian separation that vanishes on the boundary forces the quadric cone, in every
dimension.** Let `τ` be a hyperbolic norm on a cone `F` of a real vector space, with a symmetric
bilinear form `B` equal to the pairing of `τ` on `F` (positive polarizability gives one,
`exists_inducedForm`) and a unit vector `t ∈ F`. If `F` is closed along lines and `τ` vanishes at
every point of `F` with no room around it, then `F` is the solid cone of `B` about `t`:

`F = {v | 0 ≤ B v v ∧ 0 ≤ B t v}`.

No dimension, no topology on `V` and no strict hyperbolicity is used. -/
theorem cone_eq_formCone (h : IsHyperbolicNorm F τ)
    (hB : ∀ v ∈ F, ∀ w ∈ F, B v w = hypPairing τ v w) (hsym : ∀ x y, B x y = B y x) {t : V}
    (ht : t ∈ F) (ht1 : τ t = 1) (hcl : LineClosed F) (hbd : NullBoundary F τ) :
    F = formCone B t := by
  have hBtt : B t t = 1 := by
    rw [inducedForm_self h hB ht, ht1]
    norm_num
  refine Set.Subset.antisymm (subset_formCone h hB ht) fun v hv => ?_
  -- `v + ε t` is strictly inside for every `ε > 0`
  have hpos : Set.Ioi (0 : ℝ) ⊆ {s : ℝ | v + s • t ∈ F} := fun ε hε => by
    have hε' : (0 : ℝ) < ε := hε
    refine mem_of_form_pos h hB hsym ht ht1 hcl hbd ?_ ?_
    · have e : B (v + ε • t) (v + ε • t) = B v v + 2 * ε * B t v + ε ^ 2 * B t t := by
        simp only [map_add, map_smul, LinearMap.add_apply, LinearMap.smul_apply, smul_eq_mul]
        rw [hsym v t]
        ring
      rw [e, hBtt]
      have := mul_nonneg hε'.le hv.2
      nlinarith only [hv.1, this, hε']
    · have e : B t (v + ε • t) = B t v + ε * B t t := by
        simp only [map_add, map_smul, smul_eq_mul]
      rw [e, hBtt]
      linarith only [hv.2, hε']
  have hcl0 := (hcl v t).closure_subset_iff.2 hpos
  rw [closure_Ioi] at hcl0
  have h0 := hcl0 (Set.mem_Ici.2 le_rfl)
  have e : v + (0 : ℝ) • t = v := by rw [zero_smul, add_zero]
  rw [← e]
  exact h0

/-- ★★ **The cone is round about `t`.** Under the hypotheses of `cone_eq_formCone`, split
`v = a t + x` with `a = B t v` and `x = v − a t`, which is orthogonal to `t`. Then `v ∈ F` exactly
when `0 ≤ a` and `−B x x ≤ a²`. When `B` is Lorentzian, `−B` is positive on the nonzero vectors
orthogonal to `t` (`inducedForm_neg_of_orthogonal`), so this is the cone `‖x‖ ≤ a` of that norm:
the round cone, up to the linear map that takes `t` and an orthonormal frame of its complement
to the standard ones. -/
theorem mem_cone_iff_round (h : IsHyperbolicNorm F τ)
    (hB : ∀ v ∈ F, ∀ w ∈ F, B v w = hypPairing τ v w) (hsym : ∀ x y, B x y = B y x) {t : V}
    (ht : t ∈ F) (ht1 : τ t = 1) (hcl : LineClosed F) (hbd : NullBoundary F τ) (v : V) :
    B (v - B t v • t) t = 0
      ∧ (v ∈ F ↔ 0 ≤ B t v ∧ -(B (v - B t v • t) (v - B t v • t)) ≤ B t v ^ 2) := by
  have hBtt : B t t = 1 := by
    rw [inducedForm_self h hB ht, ht1]
    norm_num
  have e1 : B (v - B t v • t) t = 0 := by
    simp only [map_sub, map_smul, LinearMap.sub_apply, LinearMap.smul_apply, smul_eq_mul]
    rw [hBtt, hsym v t]
    ring
  have e2 : B (v - B t v • t) (v - B t v • t) = B v v - B t v ^ 2 := by
    simp only [map_sub, map_smul, LinearMap.sub_apply, LinearMap.smul_apply, smul_eq_mul]
    rw [hBtt, hsym v t]
    ring
  refine ⟨e1, ?_⟩
  rw [cone_eq_formCone h hB hsym ht ht1 hcl hbd, e2]
  show 0 ≤ B v v ∧ 0 ≤ B t v ↔ _
  constructor
  · rintro ⟨a, b⟩
    exact ⟨b, by linarith only [a]⟩
  · rintro ⟨a, b⟩
    exact ⟨by linarith only [b], a⟩

/-- ★★★ **The package, in every dimension.** A hyperbolic norm on a generating cone that is
positively polarizable and strictly hyperbolic, with a unit vector `t` that has room around it,
on a cone closed along lines, and vanishing on the cone's boundary: it is the square root of a
Lorentzian form `B`, and the cone is the solid cone of `B` about `t`. -/
theorem lorentzian_null_boundary_round (h : IsHyperbolicNorm F τ) (hp : PosPolarizable F τ)
    (hgen : Generating F) (hs : StrictlyHyperbolic F τ) {t : V} (ht : t ∈ F) (ht1 : τ t = 1)
    (hcore : ∀ v : V, ∃ ε : ℝ, 0 < ε ∧ t + ε • v ∈ F) (hcl : LineClosed F)
    (hbd : NullBoundary F τ) :
    ∃ B : V →ₗ[ℝ] V →ₗ[ℝ] ℝ,
      (∀ v ∈ F, B v v = τ v ^ 2) ∧ (∀ x y, B x y = B y x) ∧ B t t = 1 ∧
      (∀ w, w ≠ 0 → B w t = 0 → B w w < 0) ∧ F = formCone B t := by
  obtain ⟨B, hB⟩ := exists_inducedForm h hp hgen
  have hsym := inducedForm_symm hgen hB
  refine ⟨B, fun v hv => inducedForm_self h hB hv, hsym, ?_,
    fun w hw0 hwt => inducedForm_neg_of_orthogonal h hgen hB hs ht ht1 hcore hw0 hwt,
    cone_eq_formCone h hB hsym ht ht1 hcl hbd⟩
  rw [inducedForm_self h hB ht, ht1]
  norm_num

/-- ★★ **A cone that is not a quadric cone carries no such separation.** If `F` is closed along
lines and is not the solid cone about `t` of any symmetric bilinear form, then no positively
polarizable hyperbolic norm on `F` (generating) with `τ t = 1` vanishes on the boundary of
`F`. -/
theorem no_null_boundary_of_not_formCone (hgen : Generating F) {t : V} (ht : t ∈ F)
    (hcl : LineClosed F)
    (hF : ∀ B : V →ₗ[ℝ] V →ₗ[ℝ] ℝ, (∀ x y, B x y = B y x) → F ≠ formCone B t)
    (h : IsHyperbolicNorm F τ) (hp : PosPolarizable F τ) (ht1 : τ t = 1) :
    ¬ NullBoundary F τ := fun hbd => by
  obtain ⟨B, hB⟩ := exists_inducedForm h hp hgen
  have hsym := inducedForm_symm hgen hB
  exact hF B hsym (cone_eq_formCone h hB hsym ht ht1 hcl hbd)

/-! ### The null boundary cannot be dropped -/

/-- A linear functional that is nonnegative on a cone is a hyperbolic norm on it. -/
theorem isHyperbolicNorm_linear (hF0 : (0 : V) ∈ F) (hadd : ∀ {v w : V}, v ∈ F → w ∈ F → v + w ∈ F)
    (hsmul : ∀ {c : ℝ} {v : V}, 0 ≤ c → v ∈ F → c • v ∈ F) (φ : V →ₗ[ℝ] ℝ)
    (hφ : ∀ v ∈ F, 0 ≤ φ v) : IsHyperbolicNorm F φ where
  zero_mem := hF0
  add_mem := hadd
  smul_mem := hsmul
  nonneg := fun hv => hφ _ hv
  add_le := fun _ _ => by rw [map_add]
  map_smul := fun _ _ => by rw [map_smul, smul_eq_mul]

/-- ★★ **A linear functional is positively polarizable on any cone.** So positive
polarizability, with the other conditions of a hyperbolic norm, says nothing about the shape of
the cone: the elapsed time `τ = t` is such a separation on every cone of the half space `t ≥ 0`.
It is the vanishing on the boundary that forces the quadric (`cone_eq_formCone`). -/
theorem posPolarizable_linear (F : Set V) (φ : V →ₗ[ℝ] ℝ) : PosPolarizable F φ := by
  intro v w _ _
  simp only [map_add]
  ring

end Rigidity

/-! ### The validation witness: the round cone and proper time -/

section Witness

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- The future cone is closed along lines. -/
theorem lineClosed_futureCone : LineClosed (futureCone (E := E)) := fun a b => by
  have e : {s : ℝ | a + s • b ∈ futureCone} = {s : ℝ | ‖a.2 + s • b.2‖ ≤ a.1 + s * b.1} := rfl
  rw [e]
  exact isClosed_le (by fun_prop) (by fun_prop)

/-- A point strictly inside the future cone has room around it. -/
theorem mem_coneCore_futureCone {w : ℝ × E} (hw : ‖w.2‖ < w.1) :
    w ∈ coneCore (futureCone (E := E)) := fun u => by
  have hD : 0 < 1 + |u.1| + ‖u.2‖ := by positivity
  refine ⟨(w.1 - ‖w.2‖) / (1 + |u.1| + ‖u.2‖), div_pos (by linarith only [hw]) hD,
    mem_futureCone.2 ?_⟩
  set ε := (w.1 - ‖w.2‖) / (1 + |u.1| + ‖u.2‖) with hε
  have hε0 : 0 < ε := div_pos (by linarith only [hw]) hD
  have hεD : ε * (1 + |u.1| + ‖u.2‖) = w.1 - ‖w.2‖ := div_mul_cancel₀ _ hD.ne'
  show ‖w.2 + ε • u.2‖ ≤ w.1 + ε * u.1
  have h1 : ‖w.2 + ε • u.2‖ ≤ ‖w.2‖ + ε * ‖u.2‖ := by
    refine (norm_add_le _ _).trans ?_
    rw [norm_smul, Real.norm_of_nonneg hε0.le]
  have h2 : -(ε * |u.1|) ≤ ε * u.1 := by
    have := neg_abs_le u.1
    nlinarith only [this, hε0]
  have h3 : ε * (1 + |u.1| + ‖u.2‖) = ε + ε * |u.1| + ε * ‖u.2‖ := by ring
  linarith only [h1, h2, hεD, h3, hε0]

/-- Proper time vanishes on the boundary of the future cone. -/
theorem nullBoundary_properTime : NullBoundary (futureCone (E := E)) properTime := by
  intro w hw hnc
  have hle : ‖w.2‖ ≤ w.1 := mem_futureCone.1 hw
  have heq : ‖w.2‖ = w.1 := by
    by_contra hne
    exact hnc (mem_coneCore_futureCone (lt_of_le_of_ne hle hne))
  rw [properTime, minkowskiSqD_eq, heq, sub_self, Real.sqrt_zero]

/-- ★★ **The validation witness.** The future cone of `ℝ × E`, in every dimension, with proper
time, meets the hypotheses of `cone_eq_formCone`, and the theorem returns it as the solid cone
of the Minkowski form about the time axis. -/
theorem futureCone_eq_formCone :
    futureCone (E := E) = formCone minkowskiForm ((1 : ℝ), (0 : E)) :=
  cone_eq_formCone isHyperbolicNorm_properTime
    (fun _ hp _ hq => minkowskiForm_eq_hypPairing hp hq)
    (fun x y => by
      rw [minkowskiForm_apply, minkowskiForm_apply]
      unfold minkowskiInner
      rw [real_inner_comm, mul_comm])
    (mem_futureCone.2 (by simp)) properTime_unit lineClosed_futureCone nullBoundary_properTime

end Witness

end CSD.RecordLayer

end
