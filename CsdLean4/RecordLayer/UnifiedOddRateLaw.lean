/-
Copyright (c) 2026 Zayn Blore. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zayn Blore
-/
module

public import CsdLean4.RecordLayer.UnifiedIdentityReadout
public import CsdLean4.RecordLayer.CellLawFreedom

/-!
# A pointer driven by any odd law of the level reading counts the levels' rate

**Category:** 7-SigmaLayer (the record layer). BACKLOG #444, forty-eighth brick: the rate-law
comparison of obligation UO-18, by the author's decision of 2026-12-12 (any odd law), in
symbolic form at the level of the pointer's displacement. No new assumption.

The route's clock pointer drifts at a rate proportional to the level-swap reading
`x(s) = a sin(R s)` (UA-12: the moment map's law), so its displacement is `A (1 − cos R t)`.
Here the rate is `κ Φ(x(s))` for a continuous **odd** `Φ` that is nonnegative on `[0, a]`. The
displacement is then `(κ/R) P(R t)` with `P(φ) = ∫₀^φ Φ(a sin u) du`, and because `Φ` is odd
`P` is even and `2π`-periodic: a function of `cos φ` alone, decreasing in it, zero at `cos = 1`.
So the pointer rests at every whole turn of the levels' phase and is displayed about every half
turn: it is a swing at the rate `R`, whatever `Φ` is, and its count is `R t/(2π)` within a tick.

* ★★ `isSwing_of_profile_shift` — a last pointer whose displacement is within `δ` of a
  decreasing function `G` of `cos (R t)`, `G 1 = 0`, is a swing at the rate `R`, with
  thresholds `c`, `d` wherever `G c` and `G d` separate the ready and displayed arcs;
* `lawPhase`, `lawProfile` — the phase integral `P` and the profile `c ↦ P (arccos c)`;
* `continuous_law_sin`, `lawPhase_neg`, `lawPhase_periodic`,
  ★★ `lawPhase_eq_lawProfile_cos`, `lawPhase_le_lawPhase`, `lawProfile_antitoneOn`,
  `lawProfile_one`, `integral_law_sin` — the facts above;
* `lawProfile_id` — the check: for the route's own law `Φ = id` the profile is `a (1 − c)`;
* ★★★ `isSwing_of_oddLaw_shift` — **a pointer driven by an odd law is a swing at the levels'
  rate**;
* ★★★ `oddLaw_gated_count` — **its gated count is `R t_a/(2π)`**: counts `N_a` at `t_a` with
  `|2π N_a − R t_a| ≤ 2π`, and the counts through the gate's closing as in
  `gated_pointer_count`;
* `sqLaw` and `continuous_sqLaw`, `sqLaw_neg`, `sqLaw_nonneg`, ★★ `sqRate_two_sub` — the
  normalised-squares law `Φ(x) = 2x/(1 + x²)` is odd, and it is `sqContext`'s rate difference
  on a two-cell context in terms of the moment map's.

## Exact scope

* **At the level of the displacement law.** The hypothesis is that the pointer's displacement
  is within `δ` of `κ ∫₀ᵗ Φ(a sin(R s)) ds`. No energy on the arena whose Hamiltonian flow
  drives a pointer at the rate `κ Φ(⟨X⟩)` is exhibited: the corpus's coupled flows are for
  energies linear in an expectation (UA-5, UA-12), and a nonlinear `Φ` is not of that form.
* **The level reading is taken as `a sin(R s)`**, the form the route's devices give within
  their stated errors (UD-327); the error is carried by `δ`.
* **Symbolic.** The thresholds' conditions on `(κ/R) P` are hypotheses; no run of the route
  with values is given for any `Φ` other than the identity.
* **Odd laws only.** A law that is not odd has a mean drift and is not covered; whether the
  route rejects it is not examined.
* **`sqRate_two_sub` is for two cells** (`ℂℙ¹`). How `sqContext` applies to the clock pointer's
  gated reading on the product index (which cells, with the gate closed as a third) is a
  choice not made here.
* **UO-18 is not met.**

References: `specs/future-work.md` (records to spacetime); `specs/BACKLOG.md` #444;
`specs/unified-record-spacetime-plan.md` (UA-5, UA-6, UA-12, UO-18, UD-24, UD-327, UD-357);
`RecordLayer/UnifiedTwoCounts.lean` (`isSwing_snd_of_abs_shift_sub_le`, the route's law);
`RecordLayer/UnifiedIdentityReadout.lean` (`gated_pointer_count_of_swing`);
`RecordLayer/UnifiedGatedReading.lean` (`gated_pointer_count`);
`RecordLayer/CellLawFreedom.lean` (`sqRate`, `sqContext`, `sqContext_not_torusGenerated`).
-/

@[expose] public section

noncomputable section

open CSD.CV CSD.LF4 Projectivization MeasureTheory Set
open scoped Topology

namespace CSD.RecordLayer

/-! ### A displacement that is a decreasing function of the phase's cosine -/

section Profile

variable {Y : Type*}

/-- ★★ **The swing criterion for a profile.** A last pointer whose displacement `D` is within
`δ` of `G (cos (R t))`, `G` decreasing on `[−1, 1]` with `G 1 = 0`, from a start in the ready
arc by more than `δ`: if `G c` lies between the ready and the displayed arcs by `δ` and `G d`
beyond the displayed arc's edge by `δ`, with the full swing `G (−1)` inside it, the history is a
swing at the rate `R` with the thresholds `c` and `d`. -/
theorem isSwing_of_profile_shift {γ : ℝ → Y × KTorus} {q : KTorus} {D G : ℝ → ℝ}
    {R δ c d T : ℝ} (hR : 0 < R) (hδ : 0 ≤ δ) (hG : AntitoneOn G (Icc (-1) 1))
    (hG1 : G 1 = 0) (hd : -1 < d) (hdc : d ≤ c) (hc1 : c ≤ 1)
    (hγ : ∀ t, 0 ≤ t → t ≤ T → (γ t).2 = pshift (D t) q)
    (hD : ∀ t, 0 ≤ t → t ≤ T → |D t - G (Real.cos (R * t))| ≤ δ)
    (h₁ : δ < rep q.1) (h₂ : rep q.1 + δ ≤ 1 / 6)
    (h₃ : 1 / 6 < rep q.1 + G c - δ) (h₄ : rep q.1 + G c + δ ≤ 1 / 3)
    (h₅ : 1 / 3 < rep q.1 + G d - δ) (h₆ : rep q.1 + G (-1) + δ ≤ 5 / 6) :
    IsSwing {x : Y × KTorus | x.2 ∈ readyArc 2} {x : Y × KTorus | x.2 ∈ displayArc} γ R c d
      T := by
  have hmem : ∀ t : ℝ, Real.cos (R * t) ∈ Icc (-1 : ℝ) 1 := fun t =>
    ⟨Real.neg_one_le_cos _, Real.cos_le_one _⟩
  have hcm : c ∈ Icc (-1 : ℝ) 1 := ⟨by linarith, hc1⟩
  have hdm : d ∈ Icc (-1 : ℝ) 1 := ⟨hd.le, hdc.trans hc1⟩
  have h1m : (1 : ℝ) ∈ Icc (-1 : ℝ) 1 := ⟨by norm_num, le_rfl⟩
  have hnm : (-1 : ℝ) ∈ Icc (-1 : ℝ) 1 := ⟨le_rfl, by norm_num⟩
  have hlo : ∀ t : ℝ, 0 ≤ G (Real.cos (R * t)) := fun t => by
    have := hG (hmem t) h1m (hmem t).2
    linarith
  have hhi : ∀ t : ℝ, G (Real.cos (R * t)) ≤ G (-1) := fun t => hG hnm (hmem t) (hmem t).1
  refine ⟨hR, hd, hdc, ?_, ?_, ?_, ?_⟩
  · intro t ht0 htT hcos
    have a := abs_le.1 (hD t ht0 htT)
    rw [hcos, hG1] at a
    show (γ t).2 ∈ readyArc 2
    rw [hγ t ht0 htT, pshift_mem_readyArc_iff (by linarith) (by linarith)]
    linarith
  · intro t ht0 htT hlt
    have a := abs_le.1 (hD t ht0 htT)
    have g1 : G d ≤ G (Real.cos (R * t)) := hG (hmem t) hdm hlt.le
    have g2 := hhi t
    show (γ t).2 ∈ displayArc
    rw [hγ t ht0 htT, pshift_mem_displayArc_iff (by linarith) (by linarith)]
    linarith
  · intro t ht0 htT hr
    by_contra hlt
    rw [not_le] at hlt
    have a := abs_le.1 (hD t ht0 htT)
    have g1 : G c ≤ G (Real.cos (R * t)) := hG (hmem t) hcm hlt.le
    have g2 := hhi t
    have hr' : (γ t).2 ∈ readyArc 2 := hr
    rw [hγ t ht0 htT, pshift_mem_readyArc_iff (by linarith) (by linarith)] at hr'
    linarith
  · intro t ht0 htT hdp
    by_contra hge
    rw [not_lt] at hge
    have a := abs_le.1 (hD t ht0 htT)
    have g1 : G (Real.cos (R * t)) ≤ G c := hG hcm (hmem t) hge
    have g0 := hlo t
    have g2 := hhi t
    have hd' : (γ t).2 ∈ displayArc := hdp
    rw [hγ t ht0 htT, pshift_mem_displayArc_iff (by linarith) (by linarith)] at hd'
    linarith

end Profile

/-! ### The phase integral of a law along a sine -/

section Law

/-- The phase integral of a rate law `Φ` along a sine of amplitude `a`:
`P(φ) = ∫₀^φ Φ(a sin u) du`. -/
def lawPhase (Φ : ℝ → ℝ) (a φ : ℝ) : ℝ := ∫ u in (0 : ℝ)..φ, Φ (a * Real.sin u)

/-- The profile of a rate law: the phase integral as a function of the phase's cosine. -/
def lawProfile (Φ : ℝ → ℝ) (a c : ℝ) : ℝ := lawPhase Φ a (Real.arccos c)

variable {Φ : ℝ → ℝ} {a : ℝ}

theorem continuous_law_sin (hΦ : Continuous Φ) (a : ℝ) :
    Continuous fun u : ℝ => Φ (a * Real.sin u) :=
  hΦ.comp (continuous_const.mul Real.continuous_sin)

/-- For an odd law the phase integral is even. -/
theorem lawPhase_neg (hΦo : ∀ x, Φ (-x) = -Φ x) (a φ : ℝ) :
    lawPhase Φ a (-φ) = lawPhase Φ a φ := by
  have h := intervalIntegral.integral_comp_neg (a := (0 : ℝ)) (b := φ)
    (f := fun u : ℝ => Φ (a * Real.sin u))
  have e : (fun x : ℝ => Φ (a * Real.sin (-x))) = fun x => -Φ (a * Real.sin x) := by
    funext x
    rw [Real.sin_neg, mul_neg, hΦo]
  simp only [e, intervalIntegral.integral_neg, neg_zero] at h
  unfold lawPhase
  rw [intervalIntegral.integral_symm (-φ) 0]
  linarith

/-- For a continuous odd law the phase integral has the period `2π`. -/
theorem lawPhase_periodic (hΦ : Continuous Φ) (hΦo : ∀ x, Φ (-x) = -Φ x) (a : ℝ) :
    Function.Periodic (lawPhase Φ a) (2 * Real.pi) := by
  intro φ
  have hc := continuous_law_sin hΦ a
  have hper : Function.Periodic (fun u : ℝ => Φ (a * Real.sin u)) (2 * Real.pi) := fun u => by
    show Φ (a * Real.sin (u + 2 * Real.pi)) = Φ (a * Real.sin u)
    rw [Real.sin_add_two_pi]
  have h1 := hper.intervalIntegral_add_eq φ (-Real.pi)
  have h2 := intervalIntegral.integral_comp_neg (a := -Real.pi) (b := Real.pi)
    (f := fun u : ℝ => Φ (a * Real.sin u))
  have e : (fun x : ℝ => Φ (a * Real.sin (-x))) = fun x => -Φ (a * Real.sin x) := by
    funext x
    rw [Real.sin_neg, mul_neg, hΦo]
  simp only [e, intervalIntegral.integral_neg, neg_neg] at h2
  have h3 : ∫ u in (-Real.pi)..(-Real.pi + 2 * Real.pi), Φ (a * Real.sin u) = 0 := by
    rw [show -Real.pi + 2 * Real.pi = Real.pi by ring]
    linarith
  have h4 := intervalIntegral.integral_add_adjacent_intervals
    (hc.intervalIntegrable (μ := volume) (0 : ℝ) φ)
    (hc.intervalIntegrable (μ := volume) φ (φ + 2 * Real.pi))
  unfold lawPhase
  linarith

/-- ★★ **For a continuous odd law the phase integral is a function of the phase's cosine.** -/
theorem lawPhase_eq_lawProfile_cos (hΦ : Continuous Φ) (hΦo : ∀ x, Φ (-x) = -Φ x)
    (a φ : ℝ) : lawPhase Φ a φ = lawProfile Φ a (Real.cos φ) := by
  have hcos : Real.cos (Real.arccos (Real.cos φ)) = Real.cos φ :=
    Real.cos_arccos (Real.neg_one_le_cos φ) (Real.cos_le_one φ)
  have hper := lawPhase_periodic hΦ hΦo a
  obtain ⟨k, hk | hk⟩ := Real.cos_eq_cos_iff.1 hcos
  · conv_lhs => rw [hk, show 2 * (k : ℝ) * Real.pi + Real.arccos (Real.cos φ)
        = Real.arccos (Real.cos φ) + k * (2 * Real.pi) by ring, (hper.int_mul k) _]
    rfl
  · conv_lhs => rw [hk, show 2 * (k : ℝ) * Real.pi - Real.arccos (Real.cos φ)
        = -Real.arccos (Real.cos φ) + k * (2 * Real.pi) by ring, (hper.int_mul k) _,
      lawPhase_neg hΦo]
    rfl

/-- For a law that is nonnegative on `[0, a]` the phase integral increases on `[0, π]`. -/
theorem lawPhase_le_lawPhase (hΦ : Continuous Φ) (ha : 0 ≤ a)
    (hΦp : ∀ x, 0 ≤ x → x ≤ a → 0 ≤ Φ x) {φ₁ φ₂ : ℝ} (h0 : 0 ≤ φ₁) (h12 : φ₁ ≤ φ₂)
    (hπ : φ₂ ≤ Real.pi) : lawPhase Φ a φ₁ ≤ lawPhase Φ a φ₂ := by
  have hc := continuous_law_sin hΦ a
  have h := intervalIntegral.integral_add_adjacent_intervals
    (hc.intervalIntegrable (μ := volume) (0 : ℝ) φ₁) (hc.intervalIntegrable (μ := volume) φ₁ φ₂)
  have hn : 0 ≤ ∫ u in φ₁..φ₂, Φ (a * Real.sin u) :=
    intervalIntegral.integral_nonneg h12 fun u hu => by
      have hs0 : 0 ≤ Real.sin u :=
        Real.sin_nonneg_of_nonneg_of_le_pi (h0.trans hu.1) (hu.2.trans hπ)
      exact hΦp _ (mul_nonneg ha hs0) (by nlinarith [Real.sin_le_one u])
  unfold lawPhase
  linarith

/-- The profile decreases on `[−1, 1]`. -/
theorem lawProfile_antitoneOn (hΦ : Continuous Φ) (ha : 0 ≤ a)
    (hΦp : ∀ x, 0 ≤ x → x ≤ a → 0 ≤ Φ x) : AntitoneOn (lawProfile Φ a) (Icc (-1) 1) :=
  fun x _ y _ hxy => lawPhase_le_lawPhase hΦ ha hΦp (Real.arccos_nonneg y)
    (Real.arccos_le_arccos hxy) (Real.arccos_le_pi x)

theorem lawProfile_one (Φ : ℝ → ℝ) (a : ℝ) : lawProfile Φ a 1 = 0 := by
  unfold lawProfile lawPhase
  rw [Real.arccos_one, intervalIntegral.integral_same]

/-- The displacement of a pointer driven at the rate `Φ(a sin(R s))`, as a phase integral. -/
theorem integral_law_sin (Φ : ℝ → ℝ) (a : ℝ) {R : ℝ} (hR : R ≠ 0) (t : ℝ) :
    ∫ s in (0 : ℝ)..t, Φ (a * Real.sin (R * s)) = R⁻¹ * lawPhase Φ a (R * t) := by
  have h := intervalIntegral.integral_comp_mul_left (a := (0 : ℝ)) (b := t)
    (fun u : ℝ => Φ (a * Real.sin u)) hR
  rw [mul_zero, smul_eq_mul] at h
  exact h

/-- **The check: the route's own law.** For `Φ = id` the profile is `a (1 − c)`, the
displacement law `A (1 − cos R t)` of `isSwing_snd_of_abs_shift_sub_le`. -/
theorem lawProfile_id (a : ℝ) {c : ℝ} (h1 : -1 ≤ c) (h2 : c ≤ 1) :
    lawProfile (fun x => x) a c = a * (1 - c) := by
  unfold lawProfile lawPhase
  rw [intervalIntegral.integral_const_mul, integral_sin, Real.cos_zero, Real.cos_arccos h1 h2]

end Law

/-! ### A pointer driven by an odd law -/

section OddLaw

variable {Y : Type*} {Φ : ℝ → ℝ}

/-- ★★★ **A pointer driven by an odd law is a swing at the levels' rate.** A last pointer whose
displacement `D` is within `δ` of `κ ∫₀ᵗ Φ(a sin(R s)) ds`, for a continuous odd `Φ` that is
nonnegative on `[0, a]`: under the thresholds' conditions on the profile `(κ/R) P`, the history
is a swing at the rate `R`. -/
theorem isSwing_of_oddLaw_shift {γ : ℝ → Y × KTorus} {q : KTorus} {D : ℝ → ℝ}
    {a κ R δ c d T : ℝ} (hΦ : Continuous Φ) (hΦo : ∀ x, Φ (-x) = -Φ x) (ha : 0 ≤ a)
    (hΦp : ∀ x, 0 ≤ x → x ≤ a → 0 ≤ Φ x) (hκ : 0 ≤ κ) (hR : 0 < R) (hδ : 0 ≤ δ)
    (hd : -1 < d) (hdc : d ≤ c) (hc1 : c ≤ 1)
    (hγ : ∀ t, 0 ≤ t → t ≤ T → (γ t).2 = pshift (D t) q)
    (hD : ∀ t, 0 ≤ t → t ≤ T →
      |D t - κ * ∫ s in (0 : ℝ)..t, Φ (a * Real.sin (R * s))| ≤ δ)
    (h₁ : δ < rep q.1) (h₂ : rep q.1 + δ ≤ 1 / 6)
    (h₃ : 1 / 6 < rep q.1 + κ / R * lawProfile Φ a c - δ)
    (h₄ : rep q.1 + κ / R * lawProfile Φ a c + δ ≤ 1 / 3)
    (h₅ : 1 / 3 < rep q.1 + κ / R * lawProfile Φ a d - δ)
    (h₆ : rep q.1 + κ / R * lawProfile Φ a (-1) + δ ≤ 5 / 6) :
    IsSwing {x : Y × KTorus | x.2 ∈ readyArc 2} {x : Y × KTorus | x.2 ∈ displayArc} γ R c d
      T := by
  have hκR : 0 ≤ κ / R := div_nonneg hκ hR.le
  refine isSwing_of_profile_shift (G := fun x => κ / R * lawProfile Φ a x) hR hδ
    (fun x hx y hy hxy =>
      mul_le_mul_of_nonneg_left (lawProfile_antitoneOn hΦ ha hΦp hx hy hxy) hκR)
    (by rw [lawProfile_one, mul_zero]) hd hdc hc1 hγ (fun t ht0 htT => ?_) h₁ h₂ h₃ h₄ h₅ h₆
  have h := hD t ht0 htT
  rw [integral_law_sin Φ a hR.ne', lawPhase_eq_lawProfile_cos hΦ hΦo] at h
  rwa [show κ / R * lawProfile Φ a (Real.cos (R * t))
    = κ * (R⁻¹ * lawProfile Φ a (Real.cos (R * t))) by rw [div_eq_mul_inv]; ring]

/-- ★★★ **The gated count of a pointer driven by an odd law is the levels'.** A last pointer
whose displacement is within `δ` of `κ ∫₀ᵗ Φ(a sin(R s)) ds` up to `t_a`, changes by at most
`v (t − s)` between flow times of `[t_a, t_b]` and by at most a sixth of a turn between flow
times of `[t_b, t_c]`: it has a count `N_a` at `t_a` with `|2π N_a − R t_a| ≤ 2π`, a count
`N_b` at `t_b` with `N_a ≤ N_b ≤ N_a + 3 v (t_b − t_a) + 3/2`, and at every flow time of
`[t_b, t_c]` a count that is `N_b` or `N_b + 1`. The law `Φ` enters the thresholds' conditions
only. -/
theorem oddLaw_gated_count {γ : ℝ → Y × KTorus} {q : KTorus} {D : ℝ → ℝ}
    {a κ R δ c d v ta tb tc : ℝ} (hΦ : Continuous Φ) (hΦo : ∀ x, Φ (-x) = -Φ x) (ha : 0 ≤ a)
    (hΦp : ∀ x, 0 ≤ x → x ≤ a → 0 ≤ Φ x) (hκ : 0 ≤ κ) (hR : 0 < R) (hδ : 0 ≤ δ)
    (hd : -1 < d) (hdc : d ≤ c) (hc1 : c ≤ 1) (hta : 0 ≤ ta) (hab : ta ≤ tb) (hbc : tb ≤ tc)
    (hγ : ∀ t, 0 ≤ t → t ≤ tc → (γ t).2 = pshift (D t) q)
    (hopen : ∀ t, 0 ≤ t → t ≤ ta →
      |D t - κ * ∫ s in (0 : ℝ)..t, Φ (a * Real.sin (R * s))| ≤ δ)
    (h₁ : δ < rep q.1) (h₂ : rep q.1 + δ ≤ 1 / 6)
    (h₃ : 1 / 6 < rep q.1 + κ / R * lawProfile Φ a c - δ)
    (h₄ : rep q.1 + κ / R * lawProfile Φ a c + δ ≤ 1 / 3)
    (h₅ : 1 / 3 < rep q.1 + κ / R * lawProfile Φ a d - δ)
    (h₆ : rep q.1 + κ / R * lawProfile Φ a (-1) + δ ≤ 5 / 6)
    (hmid : ∀ s t, ta ≤ s → s ≤ t → t ≤ tb → |D t - D s| ≤ v * (t - s))
    (hclosed : ∀ s t, tb ≤ s → s ≤ t → t ≤ tc → |D t - D s| ≤ 1 / 6) :
    ∃ Na Nb : ℕ,
      IsTickCount {x : Y × KTorus | x.2 ∈ readyArc 2} {x : Y × KTorus | x.2 ∈ displayArc}
          γ ta Na
        ∧ |(Na : ℝ) * (2 * Real.pi) - R * ta| ≤ 2 * Real.pi
        ∧ IsTickCount {x : Y × KTorus | x.2 ∈ readyArc 2}
            {x : Y × KTorus | x.2 ∈ displayArc} γ tb Nb
        ∧ Na ≤ Nb ∧ (Nb : ℝ) ≤ Na + 3 * v * (tb - ta) + 3 / 2
        ∧ ∀ t, tb ≤ t → t ≤ tc →
            ∃ N, IsTickCount {x : Y × KTorus | x.2 ∈ readyArc 2}
                {x : Y × KTorus | x.2 ∈ displayArc} γ t N ∧ Nb ≤ N ∧ N ≤ Nb + 1 :=
  gated_pointer_count_of_swing hta hab hbc hγ
    (isSwing_of_oddLaw_shift hΦ hΦo ha hΦp hκ hR hδ hd hdc hc1
      (fun t h0 hT => hγ t h0 (hT.trans (hab.trans hbc))) hopen h₁ h₂ h₃ h₄ h₅ h₆)
    hmid hclosed

end OddLaw

/-! ### The normalised-squares law -/

/-- The normalised-squares law on two cells, as a function of the moment map's rate difference
`x`: `2x/(1 + x²)`. -/
def sqLaw (x : ℝ) : ℝ := 2 * x / (1 + x ^ 2)

theorem continuous_sqLaw : Continuous sqLaw :=
  (continuous_const.mul continuous_id).div (continuous_const.add (continuous_id.pow 2))
    fun x => by positivity

theorem sqLaw_neg (x : ℝ) : sqLaw (-x) = -sqLaw x := by
  unfold sqLaw
  rw [neg_sq]
  ring

theorem sqLaw_nonneg {x : ℝ} (hx : 0 ≤ x) : 0 ≤ sqLaw x := by
  unfold sqLaw
  positivity

/-- ★★ **`sqContext`'s rate difference on two cells is the odd law `2x/(1 + x²)` of the moment
map's.** -/
theorem sqRate_two_sub (p : CPN 2) :
    sqRate p 0 - sqRate p 1 = sqLaw (momentMap p 0 - momentMap p 1) := by
  have hs := momentMap_sum_eq_one p
  rw [Fin.sum_univ_two] at hs
  have h1 : momentMap p 1 = 1 - momentMap p 0 := by linarith
  have hpos : 0 < momentMap p 0 ^ 2 + (1 - momentMap p 0) ^ 2 := by
    nlinarith [sq_nonneg (2 * momentMap p 0 - 1)]
  unfold sqRate sqLaw
  rw [Fin.sum_univ_two, h1]
  have hne : momentMap p 0 ^ 2 + (1 - momentMap p 0) ^ 2 ≠ 0 := hpos.ne'
  have hne2 : 1 + (momentMap p 0 - (1 - momentMap p 0)) ^ 2 ≠ 0 := by positivity
  field_simp
  ring

end CSD.RecordLayer

end
