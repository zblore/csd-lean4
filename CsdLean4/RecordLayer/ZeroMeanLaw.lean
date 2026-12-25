/-
Copyright (c) 2026 Zayn Blore. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zayn Blore
-/
module

public import CsdLean4.RecordLayer.ResponseLawDrift
public import CsdLean4.RecordLayer.DiracPointerThreshold
public import CsdLean4.RecordLayer.CausalRecordNetworkOpen

/-!
# A law of zero mean that is not odd: the pointer does not drift, and weakly coupled it never ticks

**Category:** 7-SigmaLayer (the record layer). BACKLOG #447, RS10, tasks 4 to 8, owed item
(e); obligation UO-18's rate-law comparison. No new assumption.

UD-429 treats two kinds of response law: odd laws, whose pointer swings at the levels' rate,
and laws of positive mean, whose pointer counts the flow time. A law of zero mean that is not
odd is neither. Here is what can be said of it, with an example.

* ★★ `lawPhase_periodic_of_lawMean_eq_zero` — **for any continuous law of zero mean the
  pointer's displacement is a periodic function of the levels' phase**;
* ★★ `exists_abs_integral_law_le_of_lawMean_eq_zero` — so the accumulation is bounded for all
  time, by `M/R`;
* `zmLaw`, `contDiff_zmLaw`, `zmLaw_zero`, `zmLaw_neg`, `zmLaw_not_odd` — the even law
  `x² − (4/(3a²)) x⁴`;
* `hasDerivAt_zmPrimitive`, ★★ `lawPhase_zmLaw` — its phase integral at the amplitude `a` is
  `(a²/6) sin 2φ sin² φ`: it rises and falls within each half turn of the levels' phase;
  `lawMean_zmLaw`, ★★ `abs_integral_zmLaw_le` — mean `0`, accumulation at most `a²/(6R)`;
* ★★★ `coincLawFlow_bounded_law_no_ticks` — **for `coincLawFlow` with any `C^∞` law, Lipschitz
  with constant `K` on `[−2, 2]`, whose accumulation along the clock's swing is at most `Mb`:
  if `|z| (K (2ε + η) T + Mb) < 1/6` the pointer's tick count at `T` is `0`**.

## Exact scope

* **Weak coupling only.** The count is `0` when the pointer's whole excursion is under a sixth
  of a turn. For a coupling strong enough to reach the display arc nothing is proved: by the
  first item the displacement then repeats with the levels' phase, so one expects a count
  proportional to the proper time with some whole number of ticks per turn, a change of
  calibration; that is not shown, and for `zmLaw` the profile is not a function of the phase's
  cosine, so `isSwing_of_profile_shift` (UD-359) does not apply.
* **One example.** `zmLaw a` has zero mean at the amplitude `a` only; at another amplitude its
  mean is not zero and UD-429 applies.
* **The clock's own reading and the weights are hypotheses** of the gated statement, as in
  UD-362; the gate is open up to `T`.
* This is the response law of the clock's pointer, not a law of outcome weights.

References: `specs/future-work.md` (records to spacetime); `specs/BACKLOG.md` #447, #444;
`specs/unified-record-spacetime-plan.md` (UO-18, UD-359, UD-362, UD-429, UD-438);
`RecordLayer/ResponseLawDrift.lean` (`lawMean`, `lawPhase_add_two_pi`,
`exists_abs_integral_law_sub_mean_le`, `abs_integral_law_sub_le`);
`RecordLayer/UnifiedOddRateLaw.lean` (`lawPhase`, `integral_law_sin`);
`RecordLayer/UnifiedLawGate.lean` (`coincLawFlow`, `coincLawFlow_prodRay`);
`RecordLayer/DiracPointerThreshold.lean` (`pshift_notMem_displayArc`);
`RecordLayer/CausalRecordNetworkOpen.lean` (`isTickCount_zero_of_not_disp`).
-/

@[expose] public section

noncomputable section

open CSD.CV CSD.LF4 Projectivization Matrix.UnitaryGroup MeasureTheory NormedSpace Set
open scoped Manifold ContDiff Matrix Matrix.Norms.L2Operator LinearAlgebra.Projectivization
open scoped Topology Kronecker

namespace CSD.RecordLayer

/-! ### Zero mean: the accumulation is a periodic function of the levels' phase -/

section Mean

variable {Φ : ℝ → ℝ}

/-- ★★ **For a law of zero mean the phase integral is periodic**: the pointer's displacement is
a function of the levels' phase modulo a turn, whatever the parity of the law. -/
theorem lawPhase_periodic_of_lawMean_eq_zero (hΦ : Continuous Φ) {a : ℝ}
    (h0 : lawMean Φ a = 0) : Function.Periodic (lawPhase Φ a) (2 * Real.pi) := fun φ => by
  rw [lawPhase_add_two_pi hΦ, h0, mul_zero, add_zero]

/-- ★★ **For a law of zero mean the accumulation along a swing is bounded for all time**, by
`M/R`. -/
theorem exists_abs_integral_law_le_of_lawMean_eq_zero (hΦ : Continuous Φ) {a : ℝ}
    (h0 : lawMean Φ a = 0) :
    ∃ M : ℝ, 0 ≤ M ∧ ∀ R : ℝ, 0 < R → ∀ t : ℝ,
      |∫ s in (0 : ℝ)..t, Φ (a * Real.sin (R * s))| ≤ M / R := by
  obtain ⟨M, hM0, hM⟩ := exists_abs_integral_law_sub_mean_le hΦ a
  refine ⟨M, hM0, fun R hR t => ?_⟩
  have := hM R hR t
  rwa [h0, zero_mul, sub_zero] at this

end Mean

/-! ### An even law of zero mean -/

/-- **An even law with zero mean at the amplitude `a`**: `x² − (4/(3a²)) x⁴`. -/
def zmLaw (a x : ℝ) : ℝ := x ^ 2 - 4 / (3 * a ^ 2) * x ^ 4

theorem contDiff_zmLaw (a : ℝ) : ContDiff ℝ ∞ (zmLaw a) :=
  (contDiff_id.pow 2).sub (contDiff_const.mul (contDiff_id.pow 4))

theorem zmLaw_zero (a : ℝ) : zmLaw a 0 = 0 := by
  simp [zmLaw]

/-- The law is even. -/
theorem zmLaw_neg (a x : ℝ) : zmLaw a (-x) = zmLaw a x := by
  unfold zmLaw
  ring

/-- The law is not odd: `Φ (−a) = Φ a = −a²/3 ≠ 0`. -/
theorem zmLaw_not_odd {a : ℝ} (ha : a ≠ 0) : zmLaw a (-a) ≠ -zmLaw a a := by
  have e : zmLaw a a = -(a ^ 2 / 3) := by
    unfold zmLaw
    field_simp
    ring
  rw [zmLaw_neg, e]
  have : 0 < a ^ 2 := by positivity
  intro h
  linarith

theorem hasDerivAt_zmPrimitive (a φ : ℝ) :
    HasDerivAt (fun φ : ℝ => a ^ 2 / 6 * (Real.sin (2 * φ) * Real.sin φ ^ 2))
      (a ^ 2 * Real.sin φ ^ 2 - 4 / 3 * a ^ 2 * Real.sin φ ^ 4) φ := by
  have h1 : HasDerivAt (fun φ : ℝ => Real.sin (2 * φ)) (Real.cos (2 * φ) * 2) φ :=
    (((hasDerivAt_id' φ).const_mul (2 : ℝ)).sin).congr_deriv (by ring)
  have h2 : HasDerivAt (fun φ : ℝ => Real.sin φ ^ 2) (2 * Real.sin φ * Real.cos φ) φ := by
    have := (Real.hasDerivAt_sin φ).mul (Real.hasDerivAt_sin φ)
    convert this using 1
    · funext y
      exact sq _
    · ring
  have h3 := (h1.mul h2).const_mul (a ^ 2 / 6)
  convert h3 using 1
  rw [Real.sin_two_mul, Real.cos_two_mul]
  linear_combination (-(4 / 3 * a ^ 2 * Real.sin φ ^ 2)) * Real.sin_sq_add_cos_sq φ

/-- ★★ **The phase integral of the law at its own amplitude, in closed form**:
`(a²/6) sin 2φ sin² φ`. -/
theorem lawPhase_zmLaw {a : ℝ} (ha : a ≠ 0) (φ : ℝ) :
    lawPhase (zmLaw a) a φ = a ^ 2 / 6 * (Real.sin (2 * φ) * Real.sin φ ^ 2) := by
  have e : (fun u : ℝ => zmLaw a (a * Real.sin u))
      = fun u : ℝ => a ^ 2 * Real.sin u ^ 2 - 4 / 3 * a ^ 2 * Real.sin u ^ 4 := by
    funext u
    unfold zmLaw
    field_simp
  have hc : Continuous fun u : ℝ => a ^ 2 * Real.sin u ^ 2 - 4 / 3 * a ^ 2 * Real.sin u ^ 4 :=
    by fun_prop
  unfold lawPhase
  rw [e, intervalIntegral.integral_eq_sub_of_hasDerivAt
    (fun x _ => hasDerivAt_zmPrimitive a x) (hc.intervalIntegrable _ _)]
  simp

/-- **The law has zero mean at its own amplitude.** -/
theorem lawMean_zmLaw {a : ℝ} (ha : a ≠ 0) : lawMean (zmLaw a) a = 0 := by
  rw [lawMean, lawPhase_zmLaw ha, Real.sin_two_pi]
  simp

/-- ★★ **Its accumulation along a swing is at most `a²/(6R)`, for all time.** -/
theorem abs_integral_zmLaw_le {a : ℝ} (ha : a ≠ 0) {R : ℝ} (hR : 0 < R) (t : ℝ) :
    |∫ u in (0 : ℝ)..t, zmLaw a (-(a * Real.sin (R * u)))| ≤ a ^ 2 / (6 * R) := by
  have e : (fun u : ℝ => zmLaw a (-(a * Real.sin (R * u))))
      = fun u : ℝ => zmLaw a (a * Real.sin (R * u)) := funext fun u => zmLaw_neg a _
  rw [e, integral_law_sin (zmLaw a) a hR.ne' t, lawPhase_zmLaw ha, abs_mul,
    abs_of_pos (inv_pos.2 hR), abs_mul, abs_of_nonneg (by positivity : 0 ≤ a ^ 2 / 6)]
  have h1 : |Real.sin (2 * (R * t)) * Real.sin (R * t) ^ 2| ≤ 1 := by
    rw [abs_mul, abs_pow]
    have a1 := Real.abs_sin_le_one (2 * (R * t))
    have a2 := Real.abs_sin_le_one (R * t)
    have a3 : |Real.sin (R * t)| ^ 2 ≤ 1 := pow_le_one₀ (abs_nonneg _) a2
    calc |Real.sin (2 * (R * t))| * |Real.sin (R * t)| ^ 2 ≤ 1 * 1 :=
          mul_le_mul a1 a3 (by positivity) zero_le_one
      _ = 1 := one_mul 1
  calc R⁻¹ * (a ^ 2 / 6 * |Real.sin (2 * (R * t)) * Real.sin (R * t) ^ 2|)
      ≤ R⁻¹ * (a ^ 2 / 6 * 1) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left h1 (by positivity))
          (inv_pos.2 hR).le
    _ = a ^ 2 / (6 * R) := by
        field_simp

/-! ### The gated pointer with a law whose accumulation is bounded -/

section Reading

variable {ι κ S : Type*} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ] [Fintype S]
  [DecidableEq S] {a b : ℕ} (e₁ : ι ≃ Fin (a + 1)) (e₂ : κ ≃ Fin (b + 1)) {f h : ℝ → ℝ}
  (σ : ι → S) (τ : κ → S) (r : S → S → Prop) [DecidableRel r]
  {A₀ : Matrix ι ι ℂ} {C₀ : Matrix κ κ ℂ} {G₁ : Matrix (ι × κ) (ι × κ) ℂ} {Y : Matrix κ κ ℂ}
  {Φ : ℝ → ℝ}

/-- ★★★ **A pointer coupled through a law whose accumulation along the clock's swing is bounded,
weakly enough, never ticks.** For `coincLawFlow` with its last pointer coupled to `gateOp r Y`
through a `C^∞` law `Φ`, Lipschitz with constant `K` on `[−2, 2]`, from a product ray on a fibre
where both profiles vanish, the last pointer starting in the ready arc, `z` the derivative of its
profile. Suppose the accumulation of `Φ` along `−am sin(R u)` is at most `Mb` in size for all
time, and up to `T` the two carriers have weight at most `ε` outside the relation and the
clock's own reading is within `η` of `−am sin(R u)`, `|am| ≤ 2`. If
`|z| (K (2ε + η) T + Mb) < 1/6`, the pointer's tick count at `T` is `0`. -/
theorem coincLawFlow_bounded_law_no_ticks (hA : A₀.IsHermitian) (hC : C₀.IsHermitian)
    (hG₁ : G₁.IsHermitian)
    (hY : ∀ s' (q : GenArena κ), |arenaObs (siteSel τ s' * Y) q| ≤ arenaObs (siteSel τ s') q)
    (hΦ : ContDiff ℝ ∞ Φ) {K : ℝ} (hK0 : 0 ≤ K)
    (hK : ∀ x y, |x| ≤ 2 → |y| ≤ 2 → |Φ x - Φ y| ≤ K * |x - y|)
    (hf : Function.Periodic f 1) (hh : Function.Periodic h 1) (hc : ContDiff ℝ ∞ f)
    (hch : ContDiff ℝ ∞ h) (p : GenArena ι) (q : GenArena κ) {θ ψ : KTorus}
    (hθ : hf.lift θ.2 = 0) (hψ : hh.lift ψ.2 = 0) (hready : ψ ∈ readyArc 2)
    {R am Mb η ε T : ℝ} (ham : |am| ≤ 2)
    (hbdd : ∀ t, |∫ u in (0 : ℝ)..t, Φ (-(am * Real.sin (R * u)))| ≤ Mb)
    (hη : 0 ≤ η) (hε : 0 ≤ ε)
    (hclock : ∀ u, 0 ≤ u → u ≤ T →
      |-2 * arenaObs Y (arenaKick (idxFreeU hC u) q) - -(am * Real.sin (R * u))| ≤ η)
    (hopen : ∀ s, 0 ≤ s → s ≤ T →
      arenaObs (coincProj σ τ fun x y => ¬ r x y)
        (prodRay (arenaKick (idxFreeU hA s) p) (arenaKick (idxFreeU hC s) q)) ≤ ε)
    (hsmall : |hh.deriv_periodic.lift ψ.2| * (K * (2 * ε + η) * T + Mb) < 1 / 6) :
    IsTickCount {x : EchoSigma (a * (b + 1) + b) | x.2 ∈ readyArc 2}
      {x : EchoSigma (a * (b + 1) + b) | x.2 ∈ displayArc}
      (fun t => coincLawFlow e₁ e₂ A₀ C₀ G₁ (gateOp σ τ r Y) hΦ hf hh hc
        hch t ((idxArenaEquiv (prodIdx e₁ e₂) (prodRay p q), θ), ψ)) T 0 := by
  set z := hh.deriv_periodic.lift ψ.2 with hzdef
  have hΦc : Continuous Φ := hΦ.continuous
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
  have hρ2 : ∀ u, |ρ u| ≤ 2 := fun u => by
    have h1 := abs_arenaObs_gateOp_prodRay_le σ τ r hY (arenaKick (idxFreeU hA u) p)
      (arenaKick (idxFreeU hC u) q)
    show |-2 * _| ≤ _
    rw [abs_mul, show |(-2 : ℝ)| = 2 by norm_num]
    linarith [hW1 u]
  have hD : ∀ t, coincLawShift hA hC Φ (gateOp σ τ r Y) z p q t
      = z * ∫ u in (0 : ℝ)..t, Φ (ρ u) := fun t => rfl
  refine isTickCount_zero_of_not_disp fun t ht0 htT => ?_
  have hγ : (coincLawFlow e₁ e₂ A₀ C₀ G₁ (gateOp σ τ r Y) hΦ hf hh hc hch t
        ((idxArenaEquiv (prodIdx e₁ e₂) (prodRay p q), θ), ψ)).2
        = pshift (coincLawShift hA hC Φ (gateOp σ τ r Y) z p q t) ψ := by
    rw [coincLawFlow_prodRay e₁ e₂ hA hC hG₁ hΦ hf hh hc hch t p q hθ hψ]
    rfl
  show (coincLawFlow e₁ e₂ A₀ C₀ G₁ (gateOp σ τ r Y) hΦ hf hh hc hch t
    ((idxArenaEquiv (prodIdx e₁ e₂) (prodRay p q), θ), ψ)).2 ∉ displayArc
  rw [hγ]
  refine pshift_notMem_displayArc hready (lt_of_le_of_lt ?_ hsmall)
  have hσc : Continuous fun u : ℝ => -(am * Real.sin (R * u)) :=
    (continuous_const.mul (Real.continuous_sin.comp (continuous_const.mul continuous_id))).neg
  have hI := abs_integral_law_sub_le hΦc hρc hσc (η := 2 * ε + η) hK hK0 ht0
    (fun u _ _ => hρ2 u)
    (fun u _ _ => by
      rw [abs_neg, abs_mul]
      have := Real.abs_sin_le_one (R * u)
      nlinarith [abs_nonneg am, abs_nonneg (Real.sin (R * u))])
    (fun u hu0 hut => by
      have h1 := abs_arenaObs_gateOp_prodRay_sub_le σ τ r hY (arenaKick (idxFreeU hA u) p)
        (arenaKick (idxFreeU hC u) q)
      have h2 := hopen u hu0 (hut.trans htT)
      have h3 := hclock u hu0 (hut.trans htT)
      show |-2 * _ - -(am * Real.sin (R * u))| ≤ _
      rw [abs_le] at h1 h3 ⊢
      constructor <;> linarith [h1.1, h1.2, h3.1, h3.2])
  have hS := hbdd t
  rw [sub_zero] at hI
  have hε2 : 0 ≤ 2 * ε + η := by linarith
  have hmono : K * (2 * ε + η) * t ≤ K * (2 * ε + η) * T :=
    mul_le_mul_of_nonneg_left htT (mul_nonneg hK0 hε2)
  rw [hD, abs_mul]
  refine mul_le_mul_of_nonneg_left ?_ (abs_nonneg z)
  rw [abs_le] at hI hS ⊢
  constructor <;> linarith [hI.1, hI.2, hS.1, hS.2]

end Reading

end CSD.RecordLayer

end
