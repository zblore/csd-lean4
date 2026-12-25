/-
Copyright (c) 2026 Zayn Blore. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zayn Blore
-/
module

public import CsdLean4.RecordLayer.OperationalSeparationNear

/-!
# A boundary that is null only approximately

**Category:** 7-SigmaLayer (the record layer; the geometry half of records→spacetime).
BACKLOG #446 remainder (vi)(c), #447 (RS9). No new assumption; cone geometry over a real vector
space, no dimension and no topology on the space.

`cone_eq_formCone` (`RecordLayer/GeneralConeRigidity.lean`) needs the separation to vanish at
every boundary point of the cone. A record separation is small there, not zero
(`abs_opSep_boundary_le`). Here the boundary value is bounded by `δ` times the time component
`B t w`, with `0 ≤ δ < 1`, and the conclusion is two inclusions.

* `NearNullBoundary`, `narrowCone`, `NullBoundary.near`;
* ★★★ `mem_of_mem_narrowCone` — **every `v` with `0 < B t v` and `δ² (B t v)² < B v v` is in the
  cone**;
* ★★ `narrowCone_subset_subset_formCone` — `narrowCone B t δ ⊆ F ⊆ formCone B t`;
* `mem_coneCore_slowCone`, ★ `nearNullBoundary_slowCone`, ★ `mem_narrowCone_minkowski` — **the
  bound is attained**: on the cone of speeds at most `c` the boundary value of proper time is
  `√(1 − c²)` times the time component, and the narrow cone for `δ = √(1 − c²)` is the set of
  speeds below `c`, the cone without its boundary;
* `isHyperbolicNorm_properTime_slowCone`, `lineClosed_slowCone`,
  ★ `narrowCone_subset_slowCone` — the theorem applied to that cone, with `δ > 0`.

## Exact scope

* **The separation is exactly positively polarizable** here (the form `B` equals the pairing on
  the cone). A separation that is polarizable only within an error
  (`abs_polDefect_opSep_le`) together with a boundary that is null only within an error is not
  treated: the two approximations are not combined.
* **The inner inclusion does not reach the boundary.** Between the narrow cone and the form's
  cone nothing is decided, and `mem_narrowCone_minkowski` shows that nothing can be: the cone
  of speeds at most `c` meets the hypothesis and stops at `c`.
* **In Minkowski terms** `δ` bounds how far below the speed `1` the fastest clocks may be:
  speeds below `√(1 − δ²)` are in the cone.

References: `specs/BACKLOG.md` #446, #447; `specs/unified-record-spacetime-plan.md` (UD-416,
UD-420, UD-423); `RecordLayer/GeneralConeRigidity.lean` (`cone_eq_formCone`, `mem_of_form_pos`,
`coneCore`, `LineClosed`, `formCone`); `RecordLayer/OperationalSeparationNear.lean`
(`abs_opSep_boundary_le`, `slowCone`, `slowCone_boundary_not_null`);
`RecordLayer/HyperbolicNorm.lean` (`IsHyperbolicNorm`, `inducedForm_self`);
`specs/future-work.md`.
-/

@[expose] public section

open scoped RealInnerProductSpace

noncomputable section

namespace CSD.RecordLayer

section Near

variable {V : Type*} [AddCommGroup V] [Module ℝ V] {F : Set V} {τ : V → ℝ}
  {B : V →ₗ[ℝ] V →ₗ[ℝ] ℝ}

/-- **The separation is at most `δ` times the time component on the boundary of the cone.** -/
def NearNullBoundary (F : Set V) (τ : V → ℝ) (B : V →ₗ[ℝ] V →ₗ[ℝ] ℝ) (t : V) (δ : ℝ) : Prop :=
  ∀ w ∈ F, w ∉ coneCore F → τ w ≤ δ * B t w

/-- The cone of `B` about `t` narrowed by `δ`: `0 < B t v` and `δ² (B t v)² < B v v`. -/
def narrowCone (B : V →ₗ[ℝ] V →ₗ[ℝ] ℝ) (t : V) (δ : ℝ) : Set V :=
  {v | 0 < B t v ∧ δ ^ 2 * B t v ^ 2 < B v v}

/-- A null boundary is a boundary null within `0`. -/
theorem NullBoundary.near (hbd : NullBoundary F τ) (t : V) : NearNullBoundary F τ B t 0 :=
  fun w hw hc => by rw [hbd w hw hc, zero_mul]

/-- ★★★ **A boundary null within `δ` leaves the narrowed cone inside.** Let `τ` be a hyperbolic
norm on a cone `F` closed along lines, with a symmetric form `B` equal to the pairing on `F` and
a unit vector `t ∈ F`. If at every boundary point `τ w ≤ δ B t w` with `0 ≤ δ < 1`, then every
`v` with `0 < B t v` and `δ² (B t v)² < B v v` is in `F`. -/
theorem mem_of_mem_narrowCone (h : IsHyperbolicNorm F τ)
    (hB : ∀ v ∈ F, ∀ w ∈ F, B v w = hypPairing τ v w) (hsym : ∀ x y, B x y = B y x) {t : V}
    (ht : t ∈ F) (ht1 : τ t = 1) (hcl : LineClosed F) {δ : ℝ} (hδ0 : 0 ≤ δ) (hδ1 : δ < 1)
    (hbd : NearNullBoundary F τ B t δ) {v : V} (hv : v ∈ narrowCone B t δ) : v ∈ F := by
  obtain ⟨htv, hq⟩ := hv
  have hBtt : B t t = 1 := by
    rw [inducedForm_self h hB ht, ht1]
    norm_num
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
    have hnc : t + s • (v - t) ∉ coneCore F := by
      intro hc
      obtain ⟨ε, hε, hεF⟩ := hc (v - t)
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
    have hτ : τ (t + s • (v - t)) ≤ δ * B t (t + s • (v - t)) := hbd _ hsF hnc
    have hτ0 : 0 ≤ τ (t + s • (v - t)) := h.nonneg hsF
    have hBt : B t (t + s • (v - t)) = (1 - s) + s * B t v := by
      simp only [map_add, map_smul, map_sub, smul_eq_mul, hBtt]
      ring
    have hz : B (t + s • (v - t)) (t + s • (v - t)) ≤ δ ^ 2 * ((1 - s) + s * B t v) ^ 2 := by
      rw [inducedForm_self h hB hsF, ← mul_pow, ← hBt]
      exact pow_le_pow_left₀ hτ0 hτ 2
    rw [form_segment hsym, hBtt] at hz
    have hd : 0 < 1 - δ ^ 2 := by nlinarith only [hδ0, hδ1]
    have hs1' : 0 < 1 - s := by linarith only [h1]
    have p1 : 0 < (1 - s) ^ 2 * (1 - δ ^ 2) := by positivity
    have p2 : 0 ≤ 2 * s * (1 - s) * B t v * (1 - δ ^ 2) :=
      mul_nonneg (mul_nonneg (mul_nonneg (by linarith only [hs0]) hs1'.le) htv.le) hd.le
    have p3 : 0 ≤ s ^ 2 * (B v v - δ ^ 2 * B t v ^ 2) :=
      mul_nonneg (sq_nonneg s) (by linarith only [hq])
    have key : (1 - s) ^ 2 * 1 + 2 * s * (1 - s) * B t v + s ^ 2 * B v v
          - δ ^ 2 * ((1 - s) + s * B t v) ^ 2
        = (1 - s) ^ 2 * (1 - δ ^ 2) + 2 * s * (1 - s) * B t v * (1 - δ ^ 2)
          + s ^ 2 * (B v v - δ ^ 2 * B t v ^ 2) := by ring
    linarith only [hz, p1, p2, p3, key]

/-- ★★ **The cone lies between the narrowed cone and the form's cone.** -/
theorem narrowCone_subset_subset_formCone (h : IsHyperbolicNorm F τ)
    (hB : ∀ v ∈ F, ∀ w ∈ F, B v w = hypPairing τ v w) (hsym : ∀ x y, B x y = B y x) {t : V}
    (ht : t ∈ F) (ht1 : τ t = 1) (hcl : LineClosed F) {δ : ℝ} (hδ0 : 0 ≤ δ) (hδ1 : δ < 1)
    (hbd : NearNullBoundary F τ B t δ) : narrowCone B t δ ⊆ F ∧ F ⊆ formCone B t :=
  ⟨fun _ hv => mem_of_mem_narrowCone h hB hsym ht ht1 hcl hδ0 hδ1 hbd hv,
    subset_formCone h hB ht⟩

end Near

/-! ### The bound is attained: clocks no faster than `c` -/

section Slow

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

omit [InnerProductSpace ℝ E] in
/-- A point of speed below `c` has room around it in the cone of speeds at most `c`. -/
theorem mem_coneCore_slowCone [NormedSpace ℝ E] {c : ℝ} (hc : 0 < c) {w : ℝ × E}
    (hw : ‖w.2‖ < c * w.1) : w ∈ coneCore (slowCone (E := E) c) := fun u => by
  have hD : 0 < 1 + c * |u.1| + ‖u.2‖ := by positivity
  obtain ⟨ε, hε⟩ : ∃ ε : ℝ, ε = (c * w.1 - ‖w.2‖) / (1 + c * |u.1| + ‖u.2‖) := ⟨_, rfl⟩
  have hε0 : 0 < ε := by
    rw [hε]
    exact div_pos (by linarith only [hw]) hD
  have hεD : ε * (1 + c * |u.1| + ‖u.2‖) = c * w.1 - ‖w.2‖ := by
    rw [hε]
    exact div_mul_cancel₀ _ hD.ne'
  have h1 : ‖w.2 + ε • u.2‖ ≤ ‖w.2‖ + ε * ‖u.2‖ := by
    refine (norm_add_le _ _).trans ?_
    rw [norm_smul, Real.norm_of_nonneg hε0.le]
  have h2 : -|u.1| ≤ u.1 := neg_abs_le _
  have h3 : ‖w.2 + ε • u.2‖ ≤ c * (w.1 + ε * u.1) := by
    nlinarith only [h1, h2, hεD, hε0, hc, abs_nonneg u.1, norm_nonneg u.2,
      mul_le_mul_of_nonneg_left h2 (mul_pos hε0 hc).le]
  refine ⟨ε, hε0, ?_, h3⟩
  show 0 ≤ w.1 + ε * u.1
  have h4 := (norm_nonneg (w.2 + ε • u.2)).trans h3
  exact nonneg_of_mul_nonneg_right h4 hc

/-- ★ **On the cone of speeds at most `c`, proper time at the boundary is `√(1 − c²)` times the
time component.** -/
theorem nearNullBoundary_slowCone {c : ℝ} (hc0 : 0 < c) :
    NearNullBoundary (slowCone (E := E) c) properTime minkowskiForm ((1 : ℝ), (0 : E))
      √(1 - c ^ 2) := by
  intro w hw hnc
  have heq : ‖w.2‖ = c * w.1 := by
    by_contra hne
    exact hnc (mem_coneCore_slowCone hc0 (lt_of_le_of_ne hw.2 hne))
  have hB : minkowskiForm ((1 : ℝ), (0 : E)) w = w.1 := by
    rw [minkowskiForm_apply]
    simp [minkowskiInner]
  rw [hB, properTime, minkowskiSqD_eq, heq,
    show w.1 ^ 2 - (c * w.1) ^ 2 = (1 - c ^ 2) * w.1 ^ 2 by ring,
    Real.sqrt_mul' _ (sq_nonneg _), Real.sqrt_sq hw.1]

/-- ★ **The narrowed Minkowski cone for `δ = √(1 − c²)` is the set of speeds below `c`.** -/
theorem mem_narrowCone_minkowski {c : ℝ} (hc0 : 0 ≤ c) (hc1 : c ≤ 1) (v : ℝ × E) :
    v ∈ narrowCone (minkowskiForm (E := E)) ((1 : ℝ), (0 : E)) √(1 - c ^ 2)
      ↔ 0 < v.1 ∧ ‖v.2‖ < c * v.1 := by
  have hB : minkowskiForm ((1 : ℝ), (0 : E)) v = v.1 := by
    rw [minkowskiForm_apply]
    simp [minkowskiInner]
  have hsq : √(1 - c ^ 2) ^ 2 = 1 - c ^ 2 := Real.sq_sqrt (by nlinarith only [hc0, hc1])
  show (0 < minkowskiForm ((1 : ℝ), (0 : E)) v
      ∧ √(1 - c ^ 2) ^ 2 * minkowskiForm ((1 : ℝ), (0 : E)) v ^ 2 < minkowskiForm v v) ↔ _
  rw [hB, hsq, ← minkowskiSqD_eq_form, minkowskiSqD_eq]
  refine and_congr_right fun hv1 => ?_
  have hcv : 0 ≤ c * v.1 := mul_nonneg hc0 hv1.le
  constructor
  · intro h
    have h2 : ‖v.2‖ ^ 2 < (c * v.1) ^ 2 := by nlinarith only [h]
    exact lt_of_pow_lt_pow_left₀ 2 hcv h2
  · intro h
    have h2 : ‖v.2‖ ^ 2 < (c * v.1) ^ 2 := pow_lt_pow_left₀ h (norm_nonneg _) (by norm_num)
    nlinarith only [h2]

omit [InnerProductSpace ℝ E] in
/-- The cone of speeds at most `c` is closed along lines. -/
theorem lineClosed_slowCone [NormedSpace ℝ E] (c : ℝ) : LineClosed (slowCone (E := E) c) :=
  fun a b => by
    have e : {s : ℝ | a + s • b ∈ slowCone (E := E) c}
        = {s : ℝ | 0 ≤ a.1 + s * b.1} ∩ {s : ℝ | ‖a.2 + s • b.2‖ ≤ c * (a.1 + s * b.1)} := rfl
    rw [e]
    exact (isClosed_le (by fun_prop) (by fun_prop)).inter
      (isClosed_le (by fun_prop) (by fun_prop))

/-- Proper time is a hyperbolic norm on the cone of speeds at most `c ≤ 1`. -/
theorem isHyperbolicNorm_properTime_slowCone {c : ℝ} (hc1 : c ≤ 1) :
    IsHyperbolicNorm (slowCone (E := E) c) properTime where
  zero_mem := ⟨le_rfl, by simp⟩
  add_mem := fun {v w} hv hw => ⟨add_nonneg hv.1 hw.1, by
    show ‖v.2 + w.2‖ ≤ c * (v.1 + w.1)
    have := norm_add_le v.2 w.2
    nlinarith only [this, hv.2, hw.2]⟩
  smul_mem := fun {a v} ha hv => ⟨mul_nonneg ha hv.1, by
    show ‖a • v.2‖ ≤ c * (a * v.1)
    rw [norm_smul, Real.norm_of_nonneg ha]
    nlinarith only [mul_le_mul_of_nonneg_left hv.2 ha]⟩
  nonneg := fun hv =>
    (isHyperbolicNorm_properTime (E := E)).nonneg (slowCone_subset_futureCone hc1 hv)
  add_le := fun hv hw =>
    (isHyperbolicNorm_properTime (E := E)).add_le (slowCone_subset_futureCone hc1 hv)
      (slowCone_subset_futureCone hc1 hw)
  map_smul := fun ha hv =>
    (isHyperbolicNorm_properTime (E := E)).map_smul ha (slowCone_subset_futureCone hc1 hv)

/-- ★ **The theorem applied with `δ > 0`**: every displacement of speed below `c` is in the cone
of speeds at most `c`, obtained from the boundary value of proper time there. -/
theorem narrowCone_subset_slowCone {c : ℝ} (hc0 : 0 < c) (hc1 : c ≤ 1) :
    narrowCone (minkowskiForm (E := E)) ((1 : ℝ), (0 : E)) √(1 - c ^ 2)
      ⊆ slowCone (E := E) c := fun v hv =>
  mem_of_mem_narrowCone (isHyperbolicNorm_properTime_slowCone hc1)
    (fun _ hp _ hq => minkowskiForm_eq_hypPairing (slowCone_subset_futureCone hc1 hp)
      (slowCone_subset_futureCone hc1 hq))
    (fun x y => by
      rw [minkowskiForm_apply, minkowskiForm_apply]
      unfold minkowskiInner
      rw [real_inner_comm, mul_comm])
    ⟨zero_le_one, by simpa using hc0.le⟩ properTime_unit (lineClosed_slowCone c)
    (Real.sqrt_nonneg _)
    (by
      rw [Real.sqrt_lt' one_pos]
      nlinarith only [hc0])
    (nearNullBoundary_slowCone hc0) hv

end Slow

end CSD.RecordLayer
