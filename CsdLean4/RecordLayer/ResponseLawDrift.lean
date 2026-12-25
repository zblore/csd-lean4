/-
Copyright (c) 2026 Zayn Blore. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zayn Blore
-/
module

public import CsdLean4.RecordLayer.UnifiedSquareLaw

/-!
# The mean of a response law over a period decides what its pointer counts

**Category:** 7-SigmaLayer (the record layer). BACKLOG #447, RS10 ("Universality and physical
theory discrimination"), tasks 4 to 8; obligation UO-18's rate-law comparison. No new assumption.

The route's clock pointer moves at a rate `κ Φ(x(s))`, `x(s) = a sin(R s)` the reading of the
clock's two levels and `Φ` the response law. UD-359 and UD-362 treat odd `Φ`: the pointer swings
at the levels' rate `R`. UD-365 treats `Φ(x) = x²`: the pointer drifts and counts the flow
parameter. Here the dividing quantity is named. For any continuous `Φ` the accumulated rate is
`m t` within a bound that does not grow with `t`, where `m = lawMean Φ a` is the mean of
`Φ(a sin u)` over a period. For an odd law `m = 0`. For a law with `m > 0`, whatever else it
is, the gated pointer counts the flow time at the rate `z m`.

* `lawMean`, `lawPhase_add_two_pi`, `lawPhase_sub_mean_periodic`, `continuous_lawPhase`,
  ★★ `exists_abs_lawPhase_sub_mean_le`;
* ★★★ `exists_abs_integral_law_sub_mean_le` — **for every continuous law there is `M` with
  `|∫₀ᵗ Φ(a sin(R s)) ds − m t| ≤ M/R` for all `R > 0` and `t`**;
  `exists_abs_integral_law_neg_sub_mean_le`;
* `lawMean_of_odd` (**odd laws, linear or not: `m = 0`**), `lawMean_add`,
  ★★ `lawMean_add_odd` (**a mixed law has the mean of its even part**), `lawMean_mono`,
  `lawMean_squareLaw` (`a²/2`), ★ `le_lawMean_of_sq_le` (a law above `g x²` has `m ≥ g a²/2`);
* `abs_integral_law_sub_le`, `abs_integral_law_le`;
* ★★★ `coincLawFlow_gated_drift` — **the gated pointer with any `C^∞` law that vanishes at `0`,
  is Lipschitz with constant `K` on `[−2, 2]` and drifts at `m > 0` along the clock's swing has,
  at every flow time of `[t_b, t_c]`, a tick count `N` with
  `|2π N − 2π (z m) t_a| ≤ 2π (6 K z (t_b − t_a) + 7/2)`**. For `Φ(x) = x²`, `K = 4` and
  `m = am²/2`, this is the count of `coincLawFlow_gated_square` (UD-365) with `24 z` where
  that theorem has `12 z`.

## Exact scope

* **This is the response law of the clock's pointer, not a law of outcome weights.** `Φ` is the
  function through which the last pointer's energy depends on the gated level reading
  (`coincLawFlow`, UD-362). It is a term of the deterministic flow. The weights of outcomes,
  the volumes of compatible preparations, are a different object (`cellLaw`, `sqContext`,
  BACKLOG #19 and #445) and nothing here bears on them.
* **Two cases, not a classification.** Odd laws (`m = 0`, UD-359) and laws with `m > 0` are
  covered. A law with `m = 0` that is not odd (for instance `x² − a²/2` at the amplitude `a`),
  a law with `Φ 0 ≠ 0`, and a law with `m < 0` are not treated; nothing is inferred about them.
* **`M` is not computed.** It exists by compactness; for the square law it is `a²/4`.
* **The drift and the clock's own reading are hypotheses of the gated count**, as in UD-365;
  no run with values for a law other than `x²` is given here.
* **The mean depends on the amplitude**, which is twice the alignment of the device's levels;
  a clock read through such a law is calibrated at one amplitude.
* The fibres where both profiles vanish; a product ray; flow times (UA-7).

References: `specs/future-work.md` (records to spacetime); `specs/BACKLOG.md` #447, #444;
`specs/unified-record-spacetime-plan.md` (UA-5, UA-12, UO-18, UD-359, UD-362, UD-365, UD-429);
`RecordLayer/UnifiedOddRateLaw.lean` (`lawPhase`, `integral_law_sin`, `lawPhase_periodic`);
`RecordLayer/UnifiedSquareLaw.lean` (`coincLawFlow_gated_square`, `squareLaw`);
`RecordLayer/UnifiedLawGate.lean` (`coincLawFlow`, `coincLawShift`);
`RecordLayer/UnifiedIdentityReadout.lean` (`isSwing_of_linear_shift`,
`gated_pointer_count_of_swing`); `RecordLayer/FlowTimeSeparation.lean` (what such clocks read).
-/

@[expose] public section

noncomputable section

open CSD.CV CSD.LF4 Projectivization Matrix.UnitaryGroup MeasureTheory NormedSpace Set
open scoped Manifold ContDiff Matrix Matrix.Norms.L2Operator LinearAlgebra.Projectivization
open scoped Topology Kronecker

namespace CSD.RecordLayer

/-! ### The mean of a law over a period of the reading -/

section Mean

variable {Φ Ψ : ℝ → ℝ} {a : ℝ}

/-- The mean of the rate law `Φ` over a period of the reading `a sin u`. -/
def lawMean (Φ : ℝ → ℝ) (a : ℝ) : ℝ := lawPhase Φ a (2 * Real.pi) / (2 * Real.pi)

theorem lawPhase_zero (Φ : ℝ → ℝ) (a : ℝ) : lawPhase Φ a 0 = 0 := by
  simp [lawPhase]

/-- Over a period the phase integral grows by `2π` times the mean. -/
theorem lawPhase_add_two_pi (hΦ : Continuous Φ) (a φ : ℝ) :
    lawPhase Φ a (φ + 2 * Real.pi) = lawPhase Φ a φ + 2 * Real.pi * lawMean Φ a := by
  have hc := continuous_law_sin hΦ a
  have hper : Function.Periodic (fun u : ℝ => Φ (a * Real.sin u)) (2 * Real.pi) := fun u => by
    show Φ (a * Real.sin (u + 2 * Real.pi)) = Φ (a * Real.sin u)
    rw [Real.sin_add_two_pi]
  have h1 := hper.intervalIntegral_add_eq φ 0
  rw [zero_add] at h1
  have h2 := intervalIntegral.integral_add_adjacent_intervals (μ := volume)
    (hc.intervalIntegrable 0 φ) (hc.intervalIntegrable φ (φ + 2 * Real.pi))
  have hπ : 2 * Real.pi ≠ 0 := by positivity
  unfold lawMean lawPhase
  rw [← h2, h1]
  field_simp

/-- The phase integral less its mean growth is periodic. -/
theorem lawPhase_sub_mean_periodic (hΦ : Continuous Φ) (a : ℝ) :
    Function.Periodic (fun φ => lawPhase Φ a φ - lawMean Φ a * φ) (2 * Real.pi) := fun φ => by
  show lawPhase Φ a (φ + 2 * Real.pi) - lawMean Φ a * (φ + 2 * Real.pi)
    = lawPhase Φ a φ - lawMean Φ a * φ
  rw [lawPhase_add_two_pi hΦ]
  ring

theorem continuous_lawPhase (hΦ : Continuous Φ) (a : ℝ) : Continuous (lawPhase Φ a) :=
  intervalIntegral.continuous_primitive
    (fun x y => (continuous_law_sin hΦ a).intervalIntegrable x y) 0

/-- ★★ **The phase integral is its mean growth within a bound**: there is `M ≥ 0` with
`|P(φ) − m φ| ≤ M` for every `φ`, `m` the mean of the law over a period. -/
theorem exists_abs_lawPhase_sub_mean_le (hΦ : Continuous Φ) (a : ℝ) :
    ∃ M : ℝ, 0 ≤ M ∧ ∀ φ, |lawPhase Φ a φ - lawMean Φ a * φ| ≤ M := by
  have hcont : Continuous fun φ => lawPhase Φ a φ - lawMean Φ a * φ :=
    (continuous_lawPhase hΦ a).sub (continuous_const.mul continuous_id)
  obtain ⟨C, hC⟩ := isCompact_Icc.exists_bound_of_continuousOn
    (s := Icc (0 : ℝ) (2 * Real.pi)) hcont.continuousOn
  have hπ : (0 : ℝ) < 2 * Real.pi := by positivity
  refine ⟨|C|, abs_nonneg _, fun φ => ?_⟩
  obtain ⟨y, hy, hfy⟩ := (lawPhase_sub_mean_periodic hΦ a).exists_mem_Ico₀ hπ φ
  have h := hC y ⟨hy.1, hy.2.le⟩
  rw [Real.norm_eq_abs] at h
  rw [hfy]
  exact h.trans (le_abs_self C)

/-- ★★★ **A pointer driven by any continuous law of a swinging reading drifts at the law's
mean**: there is `M ≥ 0` such that for every rate `R > 0` and every `t`,
`|∫₀ᵗ Φ(a sin(R s)) ds − m t| ≤ M/R`. -/
theorem exists_abs_integral_law_sub_mean_le (hΦ : Continuous Φ) (a : ℝ) :
    ∃ M : ℝ, 0 ≤ M ∧ ∀ R : ℝ, 0 < R → ∀ t : ℝ,
      |(∫ s in (0 : ℝ)..t, Φ (a * Real.sin (R * s))) - lawMean Φ a * t| ≤ M / R := by
  obtain ⟨M, hM0, hM⟩ := exists_abs_lawPhase_sub_mean_le hΦ a
  refine ⟨M, hM0, fun R hR t => ?_⟩
  rw [integral_law_sin Φ a hR.ne' t]
  have e : R⁻¹ * lawPhase Φ a (R * t) - lawMean Φ a * t
      = R⁻¹ * (lawPhase Φ a (R * t) - lawMean Φ a * (R * t)) := by
    field_simp
  rw [e, abs_mul, abs_of_pos (inv_pos.2 hR), div_eq_inv_mul]
  exact mul_le_mul_of_nonneg_left (hM _) (inv_pos.2 hR).le

/-- **An odd law has mean zero.** -/
theorem lawMean_of_odd (hΦ : Continuous Φ) (hΦo : ∀ x, Φ (-x) = -Φ x) (a : ℝ) :
    lawMean Φ a = 0 := by
  have h := lawPhase_periodic hΦ hΦo a 0
  rw [zero_add, lawPhase_zero] at h
  rw [lawMean, h, zero_div]

/-- **The mean of a sum of laws is the sum of the means.** -/
theorem lawMean_add (hΦ : Continuous Φ) (hΨ : Continuous Ψ) (a : ℝ) :
    lawMean (fun x => Φ x + Ψ x) a = lawMean Φ a + lawMean Ψ a := by
  unfold lawMean lawPhase
  rw [intervalIntegral.integral_add ((continuous_law_sin hΦ a).intervalIntegrable _ _)
    ((continuous_law_sin hΨ a).intervalIntegrable _ _), add_div]

/-- ★★ **A mixed law has the mean of its even part**: adding an odd law changes nothing. -/
theorem lawMean_add_odd (hΦ : Continuous Φ) (hΦo : ∀ x, Φ (-x) = -Φ x) (hΨ : Continuous Ψ)
    (a : ℝ) : lawMean (fun x => Φ x + Ψ x) a = lawMean Ψ a := by
  rw [lawMean_add hΦ hΨ, lawMean_of_odd hΦ hΦo, zero_add]

/-- The mean is monotone in the law. -/
theorem lawMean_mono (hΦ : Continuous Φ) (hΨ : Continuous Ψ) (h : ∀ x, Φ x ≤ Ψ x) (a : ℝ) :
    lawMean Φ a ≤ lawMean Ψ a := by
  have hπ : (0 : ℝ) < 2 * Real.pi := by positivity
  unfold lawMean lawPhase
  refine div_le_div_of_nonneg_right ?_ hπ.le
  exact intervalIntegral.integral_mono_on hπ.le
    ((continuous_law_sin hΦ a).intervalIntegrable _ _)
    ((continuous_law_sin hΨ a).intervalIntegrable _ _) fun u _ => h _

/-- **The square law has the mean `a²/2`.** -/
theorem lawMean_squareLaw (a : ℝ) : lawMean squareLaw a = a ^ 2 / 2 := by
  have hπ : (0 : ℝ) < Real.pi := Real.pi_pos
  have h1 : (fun u : ℝ => squareLaw (a * Real.sin u)) = fun u : ℝ => a ^ 2 * Real.sin u ^ 2 := by
    funext u
    unfold squareLaw
    ring
  unfold lawMean lawPhase
  rw [h1, intervalIntegral.integral_const_mul, integral_sin_sq]
  simp only [Real.sin_zero, Real.cos_zero, Real.sin_two_pi, Real.cos_two_pi]
  field_simp
  ring

/-- ★ **A law that dominates `g x²` has a mean at least `g a²/2`.** -/
theorem le_lawMean_of_sq_le (hΦ : Continuous Φ) {g : ℝ} (h : ∀ x, g * x ^ 2 ≤ Φ x) (a : ℝ) :
    g * (a ^ 2 / 2) ≤ lawMean Φ a := by
  have hc : Continuous fun x : ℝ => g * squareLaw x :=
    continuous_const.mul contDiff_squareLaw.continuous
  have h1 := lawMean_mono hc hΦ (fun x => h x) a
  have h2 : lawMean (fun x : ℝ => g * squareLaw x) a = g * lawMean squareLaw a := by
    unfold lawMean lawPhase
    rw [intervalIntegral.integral_const_mul, mul_div_assoc]
  rw [h2, lawMean_squareLaw] at h1
  exact h1

/-- The same for the reading `−am sin(R u)`, the form of the route's clock: the drift is the
mean at the amplitude `−am`. -/
theorem exists_abs_integral_law_neg_sub_mean_le (hΦ : Continuous Φ) (am : ℝ) :
    ∃ M : ℝ, 0 ≤ M ∧ ∀ R : ℝ, 0 < R → ∀ t : ℝ,
      |(∫ u in (0 : ℝ)..t, Φ (-(am * Real.sin (R * u)))) - lawMean Φ (-am) * t| ≤ M / R := by
  obtain ⟨M, h0, h⟩ := exists_abs_integral_law_sub_mean_le hΦ (-am)
  refine ⟨M, h0, fun R hR t => ?_⟩
  have := h R hR t
  simpa only [neg_mul] using this

end Mean

/-! ### The gated pointer with a law of positive mean -/

section Lipschitz

variable {Φ : ℝ → ℝ}

/-- **The accumulated law of two readings within `η` of each other**, both of size at most
`2`, for a law that is Lipschitz with constant `K` on `[−2, 2]`: at most `K η (t − s)` apart. -/
theorem abs_integral_law_sub_le (hΦ : Continuous Φ) {ρ ρ' : ℝ → ℝ} (hρ : Continuous ρ)
    (hρ' : Continuous ρ') {K η s t : ℝ}
    (hK : ∀ x y, |x| ≤ 2 → |y| ≤ 2 → |Φ x - Φ y| ≤ K * |x - y|) (hK0 : 0 ≤ K) (hst : s ≤ t)
    (hM : ∀ u, s ≤ u → u ≤ t → |ρ u| ≤ 2) (hM' : ∀ u, s ≤ u → u ≤ t → |ρ' u| ≤ 2)
    (h : ∀ u, s ≤ u → u ≤ t → |ρ u - ρ' u| ≤ η) :
    |(∫ u in s..t, Φ (ρ u)) - ∫ u in s..t, Φ (ρ' u)| ≤ K * η * (t - s) := by
  have hi : ∀ σ : ℝ → ℝ, Continuous σ → IntervalIntegrable (fun u : ℝ => Φ (σ u)) volume s t :=
    fun σ hσ => (hΦ.comp hσ).intervalIntegrable _ _
  rw [← intervalIntegral.integral_sub (hi ρ hρ) (hi ρ' hρ')]
  have hI := intervalIntegral.norm_integral_le_of_norm_le_const (a := s) (b := t)
    (C := K * η) (f := fun u : ℝ => Φ (ρ u) - Φ (ρ' u)) (fun u hu => by
      rw [Set.uIoc_of_le hst] at hu
      rw [Real.norm_eq_abs]
      exact (hK _ _ (hM u hu.1.le hu.2) (hM' u hu.1.le hu.2)).trans
        (mul_le_mul_of_nonneg_left (h u hu.1.le hu.2) hK0))
  rwa [Real.norm_eq_abs, abs_of_nonneg (sub_nonneg.2 hst)] at hI

/-- The accumulated law of a reading with `|Φ (ρ u)| ≤ B` over `[s, t]`. -/
theorem abs_integral_law_le {ρ : ℝ → ℝ} {B s t : ℝ} (hst : s ≤ t)
    (hB : ∀ u, s ≤ u → u ≤ t → |Φ (ρ u)| ≤ B) : |∫ u in s..t, Φ (ρ u)| ≤ B * (t - s) := by
  have hI := intervalIntegral.norm_integral_le_of_norm_le_const (a := s) (b := t)
    (C := B) (f := fun u : ℝ => Φ (ρ u)) (fun u hu => by
      rw [Set.uIoc_of_le hst] at hu
      rw [Real.norm_eq_abs]
      exact hB u hu.1.le hu.2)
  rwa [Real.norm_eq_abs, abs_of_nonneg (sub_nonneg.2 hst)] at hI

end Lipschitz

section Reading

variable {ι κ S : Type*} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ] [Fintype S]
  [DecidableEq S] {a b : ℕ} (e₁ : ι ≃ Fin (a + 1)) (e₂ : κ ≃ Fin (b + 1)) {f h : ℝ → ℝ}
  (σ : ι → S) (τ : κ → S) (r : S → S → Prop) [DecidableRel r]
  {A₀ : Matrix ι ι ℂ} {C₀ : Matrix κ κ ℂ} {G₁ : Matrix (ι × κ) (ι × κ) ℂ} {Y : Matrix κ κ ℂ}
  {Φ : ℝ → ℝ}

/-- ★★★ **The gated pointer with any law of positive mean counts the flow time.** For
`coincLawFlow` with its last pointer coupled to `gateOp r Y` through a `C^∞` law `Φ` with
`Φ 0 = 0`, Lipschitz with constant `K` on `[−2, 2]`, from a product ray on a fibre where both
profiles vanish, `z > 0` the derivative of the last pointer's profile. Suppose the law's
accumulation along the clock's swing `−am sin(R u)` is within `Mb` of the drift `m t`, `m > 0`
(`exists_abs_integral_law_sub_mean_le`: `m` is the law's mean and `Mb = M/R`). Suppose that up
to `t_a` the two carriers have weight at most `ε` outside the relation and the clock's own
reading `−2⟨Y⟩` is within `η` of `−am sin(R u)`, `0 < am ≤ 2`, and that on `[t_b, t_c]` they
have weight at most `ε` inside the relation with `2 K z ε (t_c − t_b) ≤ 1/6`. If the start is in
the ready arc by more than `z (K (2ε + η) t_a + Mb)`, then at every flow time of `[t_b, t_c]`
the pointer has a tick count `N` with `|2π N − 2π (z m) t_a| ≤ 2π (6 K z (t_b − t_a) + 7/2)`. -/
theorem coincLawFlow_gated_drift (hA : A₀.IsHermitian) (hC : C₀.IsHermitian)
    (hG₁ : G₁.IsHermitian)
    (hY : ∀ s' (q : GenArena κ), |arenaObs (siteSel τ s' * Y) q| ≤ arenaObs (siteSel τ s') q)
    (hΦ : ContDiff ℝ ∞ Φ) (hΦ0 : Φ 0 = 0) {K : ℝ} (hK0 : 0 ≤ K)
    (hK : ∀ x y, |x| ≤ 2 → |y| ≤ 2 → |Φ x - Φ y| ≤ K * |x - y|)
    (hf : Function.Periodic f 1) (hh : Function.Periodic h 1) (hc : ContDiff ℝ ∞ f)
    (hch : ContDiff ℝ ∞ h) (p : GenArena ι) (q : GenArena κ) {θ ψ : KTorus}
    (hθ : hf.lift θ.2 = 0) (hψ : hh.lift ψ.2 = 0) (hz : 0 < hh.deriv_periodic.lift ψ.2)
    {R am m Mb η ε ta tb tc : ℝ} (ham0 : 0 < am) (ham2 : am ≤ 2) (hm : 0 < m) (hMb : 0 ≤ Mb)
    (hdrift : ∀ t, |(∫ u in (0 : ℝ)..t, Φ (-(am * Real.sin (R * u)))) - m * t| ≤ Mb)
    (hη : 0 ≤ η) (hε : 0 ≤ ε) (hta : 0 ≤ ta) (hab : ta ≤ tb) (hbc : tb ≤ tc)
    (hclock : ∀ u, 0 ≤ u → u ≤ ta →
      |-2 * arenaObs Y (arenaKick (idxFreeU hC u) q) - -(am * Real.sin (R * u))| ≤ η)
    (hopen : ∀ s, 0 ≤ s → s ≤ ta →
      arenaObs (coincProj σ τ fun x y => ¬ r x y)
        (prodRay (arenaKick (idxFreeU hA s) p) (arenaKick (idxFreeU hC s) q)) ≤ ε)
    (hclosed : ∀ s, tb ≤ s → s ≤ tc →
      arenaObs (coincProj σ τ r)
        (prodRay (arenaKick (idxFreeU hA s) p) (arenaKick (idxFreeU hC s) q)) ≤ ε)
    (hsmall : 2 * K * hh.deriv_periodic.lift ψ.2 * ε * (tc - tb) ≤ 1 / 6)
    (h₁ : hh.deriv_periodic.lift ψ.2 * (K * (2 * ε + η) * ta + Mb) < rep ψ.1)
    (h₂ : rep ψ.1 + hh.deriv_periodic.lift ψ.2 * (K * (2 * ε + η) * ta + Mb) ≤ 1 / 6) :
    ∀ t, tb ≤ t → t ≤ tc →
      ∃ N : ℕ, IsTickCount {x : EchoSigma (a * (b + 1) + b) | x.2 ∈ readyArc 2}
          {x : EchoSigma (a * (b + 1) + b) | x.2 ∈ displayArc}
          (fun t => coincLawFlow e₁ e₂ A₀ C₀ G₁ (gateOp σ τ r Y) hΦ hf hh hc
            hch t ((idxArenaEquiv (prodIdx e₁ e₂) (prodRay p q), θ), ψ)) t N
        ∧ |(N : ℝ) * (2 * Real.pi) - 2 * Real.pi * (hh.deriv_periodic.lift ψ.2 * m) * ta|
            ≤ 2 * Real.pi * (6 * K * hh.deriv_periodic.lift ψ.2 * (tb - ta) + 7 / 2) := by
  set z := hh.deriv_periodic.lift ψ.2 with hzdef
  have hπ := Real.pi_pos
  have hΦc : Continuous Φ := hΦ.continuous
  -- the reading
  set ρ : ℝ → ℝ := fun u => -2 * arenaObs (gateOp σ τ r Y)
    (prodRay (arenaKick (idxFreeU hA u) p) (arenaKick (idxFreeU hC u) q)) with hρdef
  have hρc : Continuous ρ :=
    continuous_const.mul (continuous_arenaObs_prodRay_free hA hC (gateOp σ τ r Y) p q)
  have hW1 : ∀ u, arenaObs (coincProj σ τ r)
      (prodRay (arenaKick (idxFreeU hA u) p) (arenaKick (idxFreeU hC u) q)) ≤ 1 := fun u => by
    have h1 := arenaObs_coincProj_add_not σ τ r
      (prodRay (arenaKick (idxFreeU hA u) p) (arenaKick (idxFreeU hC u) q))
    have h2 := arenaObs_coincProj_prodRay_nonneg σ τ (fun x y => ¬ r x y)
      (arenaKick (idxFreeU hA u) p) (arenaKick (idxFreeU hC u) q)
    linarith
  have hρW : ∀ u, |ρ u| ≤ 2 * arenaObs (coincProj σ τ r)
      (prodRay (arenaKick (idxFreeU hA u) p) (arenaKick (idxFreeU hC u) q)) := fun u => by
    have h1 := abs_arenaObs_gateOp_prodRay_le σ τ r hY (arenaKick (idxFreeU hA u) p)
      (arenaKick (idxFreeU hC u) q)
    show |-2 * _| ≤ _
    rw [abs_mul, show |(-2 : ℝ)| = 2 by norm_num]
    linarith
  have hρ2 : ∀ u, |ρ u| ≤ 2 := fun u => (hρW u).trans (by linarith [hW1 u])
  have hlaw : ∀ u (B : ℝ), |ρ u| ≤ B → |Φ (ρ u)| ≤ K * B := fun u B hB => by
    have h1 := hK (ρ u) 0 (hρ2 u) (by norm_num)
    rw [hΦ0, sub_zero, sub_zero] at h1
    exact h1.trans (mul_le_mul_of_nonneg_left hB hK0)
  have hi : ∀ x y : ℝ, IntervalIntegrable (fun u : ℝ => Φ (ρ u)) volume x y :=
    fun x y => (hΦc.comp hρc).intervalIntegrable _ _
  have hD : ∀ t, coincLawShift hA hC Φ (gateOp σ τ r Y) z p q t
      = z * ∫ u in (0 : ℝ)..t, Φ (ρ u) := fun t => rfl
  have hDsub : ∀ s t, coincLawShift hA hC Φ (gateOp σ τ r Y) z p q t
      - coincLawShift hA hC Φ (gateOp σ τ r Y) z p q s
      = z * ∫ u in s..t, Φ (ρ u) := fun s t => by
    rw [hD, hD, ← mul_sub, intervalIntegral.integral_interval_sub_left (hi 0 t) (hi 0 s)]
  -- the displacement while the gate is open: a drift
  have hopen' : ∀ t, 0 ≤ t → t ≤ ta →
      |coincLawShift hA hC Φ (gateOp σ τ r Y) z p q t - z * m * t|
        ≤ z * (K * (2 * ε + η) * ta + Mb) := by
    intro t ht0 htta
    have hσc : Continuous fun u : ℝ => -(am * Real.sin (R * u)) :=
      (continuous_const.mul (Real.continuous_sin.comp (continuous_const.mul continuous_id))).neg
    have hI := abs_integral_law_sub_le hΦc hρc hσc (η := 2 * ε + η) hK hK0 ht0
      (fun u _ _ => hρ2 u)
      (fun u _ _ => by
        rw [abs_neg, abs_mul, abs_of_pos ham0]
        have := Real.abs_sin_le_one (R * u)
        nlinarith)
      (fun u hu0 hut => by
        have h1 := abs_arenaObs_gateOp_prodRay_sub_le σ τ r hY (arenaKick (idxFreeU hA u) p)
          (arenaKick (idxFreeU hC u) q)
        have h2 := hopen u hu0 (hut.trans htta)
        have h3 := hclock u hu0 (hut.trans htta)
        show |-2 * _ - -(am * Real.sin (R * u))| ≤ _
        rw [abs_le] at h1 h3 ⊢
        constructor <;> linarith [h1.1, h1.2, h3.1, h3.2])
    have hS := hdrift t
    rw [sub_zero] at hI
    have hε2 : 0 ≤ 2 * ε + η := by linarith
    have hmono : K * (2 * ε + η) * t ≤ K * (2 * ε + η) * ta :=
      mul_le_mul_of_nonneg_left htta (mul_nonneg hK0 hε2)
    rw [hD, show z * (∫ u in (0 : ℝ)..t, Φ (ρ u)) - z * m * t
      = z * ((∫ u in (0 : ℝ)..t, Φ (ρ u)) - m * t) by ring, abs_mul, abs_of_pos hz]
    refine mul_le_mul_of_nonneg_left ?_ hz.le
    rw [abs_le] at hI hS ⊢
    constructor <;> linarith [hI.1, hI.2, hS.1, hS.2]
  have hγ : ∀ t, 0 ≤ t → t ≤ tc →
      (coincLawFlow e₁ e₂ A₀ C₀ G₁ (gateOp σ τ r Y) hΦ hf hh hc hch t
        ((idxArenaEquiv (prodIdx e₁ e₂) (prodRay p q), θ), ψ)).2
        = pshift (coincLawShift hA hC Φ (gateOp σ τ r Y) z p q t) ψ := fun t _ _ => by
    rw [coincLawFlow_prodRay e₁ e₂ hA hC hG₁ hΦ hf hh hc hch t p q hθ hψ]
    rfl
  have hδ0 : 0 ≤ z * (K * (2 * ε + η) * ta + Mb) := by
    have : 0 ≤ K * (2 * ε + η) * ta := by positivity
    exact mul_nonneg hz.le (by linarith)
  have hsw := isSwing_of_linear_shift (Y := KSigma (a * (b + 1) + b + 1))
    (γ := fun t => coincLawFlow e₁ e₂ A₀ C₀ G₁ (gateOp σ τ r Y) hΦ hf hh hc
      hch t ((idxArenaEquiv (prodIdx e₁ e₂) (prodRay p q), θ), ψ))
    (q := ψ) (D := fun t => coincLawShift hA hC Φ (gateOp σ τ r Y) z p q t)
    (κ := z * m) (T := ta) (mul_pos hz hm) hδ0
    (fun t h0 hT => hγ t h0 (hT.trans (hab.trans hbc))) hopen' h₁ h₂
  obtain ⟨Na, Nb, hNa, hNa', hNb, hNab, hNb', hwin⟩ := gated_pointer_count_of_swing
    (q := ψ) (D := fun t => coincLawShift hA hC Φ (gateOp σ τ r Y) z p q t)
    (v := 2 * K * z) hta hab hbc hγ hsw
    (fun s t _ hst _ => by
      have h := abs_integral_law_le (Φ := Φ) (ρ := ρ) (B := K * 2) hst
        (fun u _ _ => hlaw u 2 (hρ2 u))
      show |coincLawShift hA hC Φ (gateOp σ τ r Y) z p q t
        - coincLawShift hA hC Φ (gateOp σ τ r Y) z p q s| ≤ _
      rw [hDsub, abs_mul, abs_of_pos hz]
      have h' := mul_le_mul_of_nonneg_left h hz.le
      linarith)
    (fun s t hbs hst htc => by
      have h := abs_integral_law_le (Φ := Φ) (ρ := ρ) (B := K * (2 * ε)) hst
        (fun u hsu hut => hlaw u (2 * ε) ((hρW u).trans
          (by linarith [hclosed u (hbs.trans hsu) (hut.trans htc)])))
      show |coincLawShift hA hC Φ (gateOp σ τ r Y) z p q t
        - coincLawShift hA hC Φ (gateOp σ τ r Y) z p q s| ≤ _
      rw [hDsub, abs_mul, abs_of_pos hz]
      have hmono : z * (K * (2 * ε) * (t - s)) ≤ z * (K * (2 * ε) * (tc - tb)) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (by linarith) (by positivity))
          hz.le
      have h' := mul_le_mul_of_nonneg_left h hz.le
      linarith)
  intro t hbt htc
  obtain ⟨N, hN, h1, h2⟩ := hwin t hbt htc
  refine ⟨N, hN, ?_⟩
  have hNa1 : (Na : ℝ) ≤ N := by exact_mod_cast hNab.trans h1
  have hN1 : (N : ℝ) ≤ Nb + 1 := by exact_mod_cast h2
  have hNb'' : (Nb : ℝ) ≤ Na + 6 * K * z * (tb - ta) + 3 / 2 := by linarith
  have htr : 0 ≤ 6 * K * z * (tb - ta) := by
    have : 0 ≤ tb - ta := sub_nonneg.2 hab
    positivity
  rw [abs_le] at hNa' ⊢
  constructor
  · nlinarith [hNa'.1, hNa'.2]
  · nlinarith [hNa'.1, hNa'.2]

end Reading

end CSD.RecordLayer

end
