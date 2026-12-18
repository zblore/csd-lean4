/-
Copyright (c) 2026 Zayn Blore. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zayn Blore
-/
module

public import CsdLean4.RecordLayer.HyperbolicNorm
public import CsdLean4.RecordLayer.LorentzKinematics

/-!
# From separations between events to a separation on a cone, and the proper-time case

**Category:** 7-SigmaLayer (the record layer; the geometry half of records→spacetime).
BACKLOG #446 (towards #298; the link from events to the cone, and the round cone in `d+1`).

`RecordLayer/HyperbolicNorm.lean` starts from a separation `τ` on a cone of displacements. Records
give separations between pairs of events. This file states what a separation between events must
obey for it to be such a `τ`, and shows that the proper time of a displacement obeys all of it in
every dimension.

## What is proved

**From events to the cone.** For a real vector space `V` of events, a cone `F` of displacements
and `d : V → V → ℝ`:

* `IsEventSeparation F d` — `F` is a cone, and on pairs `e₁`, `e₂` with `e₂ − e₁ ∈ F`: `0 ≤ d`,
  `d` is unchanged when both events are moved by the same displacement, `d e₁ e₂ + d e₂ e₃ ≤
  d e₁ e₃` (the reverse triangle inequality), and `d 0 (c • v) = c * d 0 v` for `0 ≤ c`.
* `dispSep d v := d 0 v`; `IsEventSeparation.eq_dispSep` (`d e₁ e₂ = dispSep d (e₂ − e₁)`);
  ★★ `isHyperbolicNorm_dispSep` — it is a hyperbolic norm on `F`.
* ★★★ `eventSeparation_lorentzian` — **if it is also positively polarizable and strictly
  hyperbolic, with a unit displacement that has room around it, there is a Lorentzian form `B` with
  `d e₁ e₂ ² = B (e₂ − e₁) (e₂ − e₁)` for every ordered pair of events.**

**Proper time in `d+1`** (`ℝ × E` for any real inner-product space `E`, with `properTime` of
`RecordLayer/LorentzKinematics.lean`):

* `futureCone` — `‖x‖ ≤ t`; `minkowskiForm` — `minkowskiInner` as a bilinear form;
* ★★ `properTime_mul_le_minkowskiInner` — the reverse Cauchy–Schwarz inequality on the cone;
* `isHyperbolicNorm_properTime`, `posPolarizable_properTime`, ★★ `strictlyHyperbolic_properTime`,
  `generating_futureCone`, `futureCone_core`, `properTime_unit`: every condition of the cone
  theorem holds;
* `minkowskiForm_eq_hypPairing` — the induced form is the Minkowski form;
* ★★ `isEventSeparation_properTime` — `d e₁ e₂ := properTime (e₂ − e₁)` is an event separation;
* ★★★ `properTime_lorentzian` — the package: proper time meets every condition, and the form the
  cone theorem gives is the Minkowski form.

## What this says and does not say

* The events form a vector space and the separation is unchanged by translation and scales
  linearly. A finite lattice of record events has neither property exactly; both are hypotheses
  here.
* The record order's own distance on the witnesses is the elapsed time, which fails strict
  hyperbolicity (`RecordLayer/HyperbolicNormModels.lean`, `elapsed_fails_only_strict`). The
  separation that passes is the proper time. In this library a clock carried on a segment reads the
  proper time as exact kinematics (`properTime_worldline`), and a clock on a packet runs at the
  dilated rate within stated errors (`specs/unified-record-spacetime-plan.md` §9.5). That the
  reading of a carried clock, as a record, is a separation between events obeying
  `IsEventSeparation` is not proved here.

References: `specs/BACKLOG.md` #446, #298, ~~#292~~; arXiv:2508.17052;
`RecordLayer/HyperbolicNorm.lean` (`hyperbolicNorm_lorentzian`),
`RecordLayer/LorentzKinematics.lean` (`minkowskiInner`, `properTime`, `properTime_worldline`,
`properTime_boostD`), `RecordLayer/HyperbolicNormModels.lean`; `specs/future-work.md`.
-/

@[expose] public section

open RealInnerProductSpace

noncomputable section

namespace CSD.RecordLayer

/-! ### From separations between events to a separation on the cone -/

section Bridge

variable {V : Type*} [AddCommGroup V] [Module ℝ V] {F : Set V} {d : V → V → ℝ}

/-- A separation between events of a vector space, on the pairs ordered by a cone `F` of
displacements: nonnegative, unchanged by translation, superadditive along ordered triples, and
scaling linearly from the origin. -/
structure IsEventSeparation (F : Set V) (d : V → V → ℝ) : Prop where
  zero_mem : (0 : V) ∈ F
  add_mem : ∀ {v w : V}, v ∈ F → w ∈ F → v + w ∈ F
  smul_mem : ∀ {c : ℝ} {v : V}, 0 ≤ c → v ∈ F → c • v ∈ F
  nonneg : ∀ {e₁ e₂ : V}, e₂ - e₁ ∈ F → 0 ≤ d e₁ e₂
  translate : ∀ a e₁ e₂ : V, d (e₁ + a) (e₂ + a) = d e₁ e₂
  add_le : ∀ {e₁ e₂ e₃ : V}, e₂ - e₁ ∈ F → e₃ - e₂ ∈ F → d e₁ e₂ + d e₂ e₃ ≤ d e₁ e₃
  scale : ∀ {c : ℝ} {v : V}, 0 ≤ c → v ∈ F → d 0 (c • v) = c * d 0 v

/-- The separation of a displacement: the separation from the origin. -/
def dispSep (d : V → V → ℝ) (v : V) : ℝ := d 0 v

/-- The separation of two events is the separation of their displacement. -/
theorem IsEventSeparation.eq_dispSep (h : IsEventSeparation F d) (e₁ e₂ : V) :
    d e₁ e₂ = dispSep d (e₂ - e₁) := by
  have h1 := h.translate (-e₁) e₁ e₂
  rw [add_neg_cancel, ← sub_eq_add_neg] at h1
  exact h1.symm

/-- **A separation between events gives a hyperbolic norm on the cone of displacements.** -/
theorem isHyperbolicNorm_dispSep (h : IsEventSeparation F d) :
    IsHyperbolicNorm F (dispSep d) where
  zero_mem := h.zero_mem
  add_mem := h.add_mem
  smul_mem := h.smul_mem
  nonneg := fun {v} hv => h.nonneg (e₁ := 0) (e₂ := v) (by rwa [sub_zero])
  add_le := fun {v w} hv hw => by
    have h1 := h.add_le (e₁ := 0) (e₂ := v) (e₃ := v + w) (by rwa [sub_zero])
      (by rwa [add_sub_cancel_left])
    rw [h.eq_dispSep v (v + w), add_sub_cancel_left] at h1
    exact h1
  map_smul := h.scale

/-- **A separation between events that is positively polarizable and strictly hyperbolic is the
square root of a Lorentzian form of the displacement.** -/
theorem eventSeparation_lorentzian (h : IsEventSeparation F d)
    (hp : PosPolarizable F (dispSep d)) (hgen : Generating F)
    (hs : StrictlyHyperbolic F (dispSep d)) {t : V} (ht : t ∈ F) (ht1 : d 0 t = 1)
    (hcore : ∀ v : V, ∃ ε : ℝ, 0 < ε ∧ t + ε • v ∈ F) :
    ∃ B : V →ₗ[ℝ] V →ₗ[ℝ] ℝ,
      (∀ e₁ e₂ : V, e₂ - e₁ ∈ F → d e₁ e₂ ^ 2 = B (e₂ - e₁) (e₂ - e₁)) ∧
      (∀ x y, B x y = B y x) ∧ B t t = 1 ∧
      (∀ w, w ≠ 0 → B w t = 0 → B w w < 0) ∧ (∀ v, (∀ u, B v u = 0) → v = 0) := by
  obtain ⟨B, h1, h2, h3, h4, h5⟩ :=
    hyperbolicNorm_lorentzian (isHyperbolicNorm_dispSep h) hp hgen hs ht ht1 hcore
  exact ⟨B, fun e₁ e₂ he => by rw [h.eq_dispSep e₁ e₂, h1 _ he], h2, h3, h4, h5⟩

end Bridge

/-! ### Proper time in `d+1` -/

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- The closed future cone of `ℝ × E`: `‖x‖ ≤ t`. -/
def futureCone : Set (ℝ × E) := {p | ‖p.2‖ ≤ p.1}

omit [InnerProductSpace ℝ E] in
theorem mem_futureCone {p : ℝ × E} : p ∈ futureCone ↔ ‖p.2‖ ≤ p.1 := Iff.rfl

omit [InnerProductSpace ℝ E] in
theorem add_mem_futureCone {p q : ℝ × E} (hp : p ∈ futureCone) (hq : q ∈ futureCone) :
    p + q ∈ futureCone :=
  mem_futureCone.2 ((norm_add_le p.2 q.2).trans
    (add_le_add (mem_futureCone.1 hp) (mem_futureCone.1 hq)))

theorem minkowskiInner_swap (p q : ℝ × E) : minkowskiInner p q = minkowskiInner q p := by
  unfold minkowskiInner
  rw [real_inner_comm, mul_comm]

/-- The Minkowski inner product as a bilinear form. -/
def minkowskiForm : (ℝ × E) →ₗ[ℝ] (ℝ × E) →ₗ[ℝ] ℝ :=
  LinearMap.mk₂ ℝ (fun p q => minkowskiInner p q)
    (fun p p' q => by
      unfold minkowskiInner
      simp only [Prod.fst_add, Prod.snd_add, inner_add_left]
      ring)
    (fun s p q => by
      unfold minkowskiInner
      simp only [Prod.smul_fst, Prod.smul_snd, smul_eq_mul, real_inner_smul_left]
      ring)
    (fun p q q' => by
      unfold minkowskiInner
      simp only [Prod.fst_add, Prod.snd_add, inner_add_right]
      ring)
    (fun s p q => by
      unfold minkowskiInner
      simp only [Prod.smul_fst, Prod.smul_snd, smul_eq_mul, real_inner_smul_right]
      ring)

theorem minkowskiForm_apply (p q : ℝ × E) : minkowskiForm p q = minkowskiInner p q := rfl

theorem minkowskiSqD_eq_form (p : ℝ × E) : minkowskiSqD p = minkowskiForm p p := rfl

theorem minkowskiSqD_nonneg {p : ℝ × E} (hp : p ∈ futureCone) : 0 ≤ minkowskiSqD p := by
  rw [minkowskiSqD_eq]
  have h1 := mem_futureCone.1 hp
  nlinarith [norm_nonneg p.2]

theorem properTime_sq {p : ℝ × E} (hp : p ∈ futureCone) :
    properTime p ^ 2 = minkowskiSqD p :=
  Real.sq_sqrt (minkowskiSqD_nonneg hp)

theorem properTime_nonneg (p : ℝ × E) : 0 ≤ properTime p := Real.sqrt_nonneg _

theorem minkowskiSqD_add (p q : ℝ × E) :
    minkowskiSqD (p + q) = minkowskiSqD p + 2 * minkowskiInner p q + minkowskiSqD q := by
  simp only [minkowskiSqD_eq_form, map_add, LinearMap.add_apply]
  rw [minkowskiForm_apply p q, minkowskiForm_apply q p, minkowskiInner_swap q p]
  ring

/-- The gap between the two sides of the reverse Cauchy–Schwarz inequality, in the middle. -/
theorem minkowskiSqD_mul_le {p q : ℝ × E} (hp : p ∈ futureCone) (hq : q ∈ futureCone) :
    0 ≤ p.1 * q.1 - ‖p.2‖ * ‖q.2‖ ∧
      minkowskiSqD p * minkowskiSqD q =
        (p.1 * q.1 - ‖p.2‖ * ‖q.2‖) ^ 2 - (p.1 * ‖q.2‖ - q.1 * ‖p.2‖) ^ 2 := by
  have h1 := mem_futureCone.1 hp
  have h2 := mem_futureCone.1 hq
  refine ⟨sub_nonneg.2 (mul_le_mul h1 h2 (norm_nonneg _) ((norm_nonneg _).trans h1)), ?_⟩
  rw [minkowskiSqD_eq, minkowskiSqD_eq]
  ring

/-- **The reverse Cauchy–Schwarz inequality for proper time.** -/
theorem properTime_mul_le_minkowskiInner {p q : ℝ × E} (hp : p ∈ futureCone)
    (hq : q ∈ futureCone) : properTime p * properTime q ≤ minkowskiInner p q := by
  obtain ⟨hA, hprod⟩ := minkowskiSqD_mul_le hp hq
  have h3 : properTime p * properTime q ≤ p.1 * q.1 - ‖p.2‖ * ‖q.2‖ := by
    unfold properTime
    rw [← Real.sqrt_mul (minkowskiSqD_nonneg hp), hprod]
    calc √((p.1 * q.1 - ‖p.2‖ * ‖q.2‖) ^ 2 - (p.1 * ‖q.2‖ - q.1 * ‖p.2‖) ^ 2)
        ≤ √((p.1 * q.1 - ‖p.2‖ * ‖q.2‖) ^ 2) :=
          Real.sqrt_le_sqrt (sub_le_self _ (sq_nonneg _))
      _ = p.1 * q.1 - ‖p.2‖ * ‖q.2‖ := Real.sqrt_sq hA
  have h4 : ⟪p.2, q.2⟫ ≤ ‖p.2‖ * ‖q.2‖ := real_inner_le_norm _ _
  unfold minkowskiInner
  linarith

theorem isHyperbolicNorm_properTime : IsHyperbolicNorm (futureCone (E := E)) properTime where
  zero_mem := mem_futureCone.2 (by simp)
  add_mem := add_mem_futureCone
  smul_mem := fun {c v} hc hv => mem_futureCone.2 (by
    show ‖c • v.2‖ ≤ c * v.1
    rw [norm_smul, Real.norm_of_nonneg hc]
    exact mul_le_mul_of_nonneg_left (mem_futureCone.1 hv) hc)
  nonneg := fun _ => properTime_nonneg _
  add_le := fun {v w} hv hw => by
    have h1 : (properTime v + properTime w) ^ 2 ≤ minkowskiSqD (v + w) := by
      rw [minkowskiSqD_add, add_sq, properTime_sq hv, properTime_sq hw]
      linarith [properTime_mul_le_minkowskiInner hv hw]
    calc properTime v + properTime w
        = √((properTime v + properTime w) ^ 2) :=
          (Real.sqrt_sq (add_nonneg (properTime_nonneg v) (properTime_nonneg w))).symm
      _ ≤ properTime (v + w) := Real.sqrt_le_sqrt h1
  map_smul := fun {c v} hc _ => by
    have h1 : minkowskiSqD (c • v) = c ^ 2 * minkowskiSqD v := by
      simp only [minkowskiSqD_eq_form, map_smul, LinearMap.smul_apply, smul_eq_mul]
      ring
    unfold properTime
    rw [h1, Real.sqrt_mul (sq_nonneg c), Real.sqrt_sq hc]

theorem posPolarizable_properTime : PosPolarizable (futureCone (E := E)) properTime := by
  intro v w hv hw
  rw [properTime_sq (add_mem_futureCone hv (add_mem_futureCone hw hw)), properTime_sq hv,
    properTime_sq (add_mem_futureCone hv hw), properTime_sq hw]
  simp only [minkowskiSqD_eq_form, map_add, LinearMap.add_apply]
  ring

/-- The induced form of proper time is the Minkowski form. -/
theorem minkowskiForm_eq_hypPairing {p q : ℝ × E} (hp : p ∈ futureCone) (hq : q ∈ futureCone) :
    minkowskiForm p q = hypPairing properTime p q := by
  unfold hypPairing
  rw [properTime_sq (add_mem_futureCone hp hq), properTime_sq hp, properTime_sq hq,
    minkowskiSqD_add, minkowskiForm_apply]
  ring

/-- **Proper time has no flat pieces.** -/
theorem strictlyHyperbolic_properTime : StrictlyHyperbolic (futureCone (E := E)) properTime := by
  intro p q hp hq hadd
  obtain ⟨hA, hprod⟩ := minkowskiSqD_mul_le hp hq
  have h1 := mem_futureCone.1 hp
  have h2 := mem_futureCone.1 hq
  -- the pairing equals the product of the proper times
  have hpair : minkowskiInner p q = properTime p * properTime q := by
    have h3 := properTime_sq (add_mem_futureCone hp hq)
    rw [hadd, add_sq, properTime_sq hp, properTime_sq hq, minkowskiSqD_add] at h3
    linarith
  have h4 : ⟪p.2, q.2⟫ ≤ ‖p.2‖ * ‖q.2‖ := real_inner_le_norm _ _
  have h5 : properTime p * properTime q ≤ p.1 * q.1 - ‖p.2‖ * ‖q.2‖ := by
    unfold properTime
    rw [← Real.sqrt_mul (minkowskiSqD_nonneg hp), hprod]
    calc √((p.1 * q.1 - ‖p.2‖ * ‖q.2‖) ^ 2 - (p.1 * ‖q.2‖ - q.1 * ‖p.2‖) ^ 2)
        ≤ √((p.1 * q.1 - ‖p.2‖ * ‖q.2‖) ^ 2) :=
          Real.sqrt_le_sqrt (sub_le_self _ (sq_nonneg _))
      _ = p.1 * q.1 - ‖p.2‖ * ‖q.2‖ := Real.sqrt_sq hA
  have h6 : minkowskiInner p q = p.1 * q.1 - ⟪p.2, q.2⟫ := rfl
  have hinner : ⟪p.2, q.2⟫ = ‖p.2‖ * ‖q.2‖ := by linarith
  have hmid : properTime p * properTime q = p.1 * q.1 - ‖p.2‖ * ‖q.2‖ := by linarith
  have hcross : p.1 * ‖q.2‖ = q.1 * ‖p.2‖ := by
    have h7 : (properTime p * properTime q) ^ 2 = minkowskiSqD p * minkowskiSqD q := by
      rw [mul_pow, properTime_sq hp, properTime_sq hq]
    rw [hmid, hprod] at h7
    have h8 : (p.1 * ‖q.2‖ - q.1 * ‖p.2‖) ^ 2 = 0 := by linarith
    have h9 := pow_eq_zero_iff (two_ne_zero) |>.1 h8
    linarith
  have hpar : ‖q.2‖ • p.2 = ‖p.2‖ • q.2 := inner_eq_norm_mul_iff_real.1 hinner
  have hp0 : 0 ≤ p.1 := (norm_nonneg _).trans h1
  have hq0 : 0 ≤ q.1 := (norm_nonneg _).trans h2
  rcases hp0.eq_or_lt with h0 | hpos
  · have hx : p.2 = 0 := norm_le_zero_iff.1 (h0 ▸ h1)
    refine ⟨0, le_rfl, Or.inl ?_⟩
    rw [zero_smul]
    exact Prod.ext h0.symm hx
  · refine ⟨q.1 / p.1, div_nonneg hq0 hpos.le, Or.inr ?_⟩
    apply Prod.ext
    · show q.1 = q.1 / p.1 * p.1
      rw [div_mul_cancel₀ _ hpos.ne']
    · show q.2 = (q.1 / p.1) • p.2
      by_cases hx : p.2 = 0
      · rw [hx, norm_zero, mul_zero] at hcross
        have h7 : ‖q.2‖ = 0 := by
          rcases mul_eq_zero.1 hcross with h8 | h8
          · exact absurd h8 hpos.ne'
          · exact h8
        rw [hx, smul_zero]
        exact norm_eq_zero.1 h7
      · have hn : ‖p.2‖ ≠ 0 := norm_ne_zero_iff.2 hx
        apply smul_right_injective E hn
        show ‖p.2‖ • q.2 = ‖p.2‖ • (q.1 / p.1) • p.2
        rw [← hpar, smul_smul]
        congr 1
        field_simp
        linarith

omit [InnerProductSpace ℝ E] in
theorem generating_futureCone : Generating (futureCone (E := E)) := fun p =>
  ⟨(max p.1 0 + ‖p.2‖, p.2), mem_futureCone.2 (le_add_of_nonneg_left (le_max_right _ _)),
    (max (-p.1) 0 + ‖p.2‖, 0),
    mem_futureCone.2 (by
      show ‖(0 : E)‖ ≤ max (-p.1) 0 + ‖p.2‖
      rw [norm_zero]
      exact add_nonneg (le_max_right _ _) (norm_nonneg _)),
    Prod.ext (by
      show p.1 = max p.1 0 + ‖p.2‖ - (max (-p.1) 0 + ‖p.2‖)
      linarith [max_zero_sub_max_neg_zero_eq_self p.1]) (sub_zero p.2).symm⟩

/-- From `(1, 0)` one can move a little in every direction and stay in the future cone. -/
theorem futureCone_core (v : ℝ × E) :
    ∃ ε : ℝ, 0 < ε ∧ ((1 : ℝ), (0 : E)) + ε • v ∈ futureCone := by
  have hD : 0 < 2 * (1 + |v.1| + ‖v.2‖) := by positivity
  refine ⟨1 / (2 * (1 + |v.1| + ‖v.2‖)), by positivity, mem_futureCone.2 ?_⟩
  have h1 : -(1 / 2) ≤ 1 / (2 * (1 + |v.1| + ‖v.2‖)) * v.1 := by
    rw [one_div_mul_eq_div, le_div_iff₀ hD]
    linarith [neg_abs_le v.1, norm_nonneg v.2]
  have h2 : ‖(1 / (2 * (1 + |v.1| + ‖v.2‖))) • v.2‖ ≤ 1 / 2 := by
    rw [norm_smul, Real.norm_of_nonneg (by positivity), one_div_mul_eq_div, div_le_iff₀ hD]
    linarith [abs_nonneg v.1]
  show ‖(0 : E) + (1 / (2 * (1 + |v.1| + ‖v.2‖))) • v.2‖ ≤
    1 + 1 / (2 * (1 + |v.1| + ‖v.2‖)) * v.1
  rw [zero_add]
  linarith

theorem properTime_unit : properTime ((1 : ℝ), (0 : E)) = 1 := by
  simp [properTime, minkowskiSqD_eq]

/-- **Proper time between events is an event separation.** -/
theorem isEventSeparation_properTime :
    IsEventSeparation (futureCone (E := E)) (fun e₁ e₂ => properTime (e₂ - e₁)) where
  zero_mem := isHyperbolicNorm_properTime.zero_mem
  add_mem := add_mem_futureCone
  smul_mem := isHyperbolicNorm_properTime.smul_mem
  nonneg := fun _ => properTime_nonneg _
  translate := fun a e₁ e₂ => by
    show properTime (e₂ + a - (e₁ + a)) = properTime (e₂ - e₁)
    rw [add_sub_add_right_eq_sub]
  add_le := fun {e₁ e₂ e₃} h12 h23 => by
    have h1 := isHyperbolicNorm_properTime.add_le h12 h23
    rwa [sub_add_sub_cancel'] at h1
  scale := fun {c v} hc hv => by
    show properTime (c • v - 0) = c * properTime (v - 0)
    rw [sub_zero, sub_zero]
    exact isHyperbolicNorm_properTime.map_smul hc hv

/-- **Proper time meets every condition of the cone theorem, in every dimension, and the form it
gives is the Minkowski form**: `1` on `(1, 0)`, negative on the nonzero vectors orthogonal to it. -/
theorem properTime_lorentzian :
    IsHyperbolicNorm (futureCone (E := E)) properTime ∧
      PosPolarizable (futureCone (E := E)) properTime ∧
      StrictlyHyperbolic (futureCone (E := E)) properTime ∧
      Generating (futureCone (E := E)) ∧
      (∀ p ∈ futureCone, ∀ q ∈ futureCone,
        minkowskiForm p q = hypPairing properTime (p : ℝ × E) q) ∧
      minkowskiForm ((1 : ℝ), (0 : E)) (1, 0) = 1 ∧
      ∀ w : ℝ × E, w ≠ 0 → minkowskiForm w (1, 0) = 0 → minkowskiForm w w < 0 := by
  have hB : ∀ p ∈ futureCone, ∀ q ∈ futureCone,
      minkowskiForm p q = hypPairing properTime (p : ℝ × E) q :=
    fun p hp q hq => minkowskiForm_eq_hypPairing hp hq
  have ht : ((1 : ℝ), (0 : E)) ∈ futureCone := mem_futureCone.2 (by simp)
  refine ⟨isHyperbolicNorm_properTime, posPolarizable_properTime, strictlyHyperbolic_properTime,
    generating_futureCone, hB, ?_, fun w hw0 hwt =>
      inducedForm_neg_of_orthogonal isHyperbolicNorm_properTime generating_futureCone hB
        strictlyHyperbolic_properTime ht properTime_unit futureCone_core hw0 hwt⟩
  rw [minkowskiForm_apply]
  simp [minkowskiInner]

end CSD.RecordLayer
