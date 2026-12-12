/-
Copyright (c) 2026 Zayn Blore. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zayn Blore
-/
module

public import CsdLean4.RecordLayer.UnifiedTorusLawClock

/-!
# A pointer driven by the square of the level reading counts the flow parameter

**Category:** 7-SigmaLayer (the record layer). BACKLOG #444, fifty-fourth brick: a rate law
that is not odd, for the rate-law comparison of obligation UO-18. No new assumption.

For the law `Φ(x) = x²` the rate of a pointer that reads `a sin(R s)` is `a² sin²(R s)`, whose
accumulation is `(a²/2) t − a² sin(2 R t)/(4 R)`: a constant drift, and an oscillation bounded
by `a²/(4R)`. So the pointer is a swing at the rate `π κ a²` in the flow time, with no reference
to the clock's rate `R`: the count reads the flow parameter, scaled by the square of the
reading's amplitude. This is the identity coupling's behaviour (UD-357), by another route.

* `squareLaw`, `contDiff_squareLaw`, `squareLaw_neg` — the law, `C^∞` and even;
* `abs_integral_sq_sub_le`, `abs_integral_sin_sq_sub_le` — the accumulated squares of two
  readings within `η` of each other; `∫₀ᵗ (a sin(R s))² = (a²/2) t` within `a²/(4R)`;
* ★★★ `coincLawFlow_gated_square` — **the gated pointer with the square law counts the flow
  time**: on the composite carrier, behind the gate, at every flow time of `[t_b, t_c]` a tick
  count `N` with `|2π N − 2π (z a²/2) t_a| ≤ 2π (12 z (t_b − t_a) + 7/2)`;
* ★★★ `torus_square_clock_reading` — the same for the route's flat messenger and flat device,
  `a = 2 A₀`.

## Exact scope

* **The count's rate is `z a²/2` per unit of flow time**, `z > 0` the derivative of the last
  pointer's profile and `a` the amplitude of the clock's own reading. The clock's rate `R`
  enters one error term only, `z a²/(4R)`, which must be small against a sixth of a turn: the
  pointer's turn must be long against the clock's period.
* **Symbolic.** The clock's own reading within `η` of `−a sin(R u)`, the weights and the two
  conditions on the start are hypotheses. No run with values and no rejection by the
  five-clock check here (`RecordLayer/UnifiedSquareRoute.lean`).
* **One law that is not odd.** Nothing is shown about other even or mixed laws.
* **The fibres where both profiles vanish; a product ray; flow times.** UO-18 is not met.

References: `specs/future-work.md` (records to spacetime); `specs/BACKLOG.md` #444;
`specs/unified-record-spacetime-plan.md` (UA-5, UA-7, UA-12, UA-18, UO-18, UD-357, UD-359,
UD-362); `RecordLayer/UnifiedLawGate.lean` (`coincLawFlow`, `coincLawFlow_prodRay`,
`coincLawShift`); `RecordLayer/UnifiedIdentityReadout.lean` (`isSwing_of_linear_shift`,
`gated_pointer_count_of_swing`, `coincFlow_gated_identity`);
`RecordLayer/UnifiedTorusLawClock.lean` (`torus_moving_clock_law_reading`).
-/

@[expose] public section

noncomputable section

open CSD.CV CSD.LF4 Projectivization Matrix.UnitaryGroup MeasureTheory NormedSpace Set
open scoped Manifold ContDiff Matrix Matrix.Norms.L2Operator LinearAlgebra.Projectivization
open scoped Topology Kronecker

namespace CSD.RecordLayer

/-! ### The square law -/

/-- The square law: `x²`. -/
def squareLaw (x : ℝ) : ℝ := x ^ 2

theorem contDiff_squareLaw : ContDiff ℝ ∞ squareLaw :=
  contDiff_id.pow 2

/-- The square law is even. -/
theorem squareLaw_neg (x : ℝ) : squareLaw (-x) = squareLaw x := by
  unfold squareLaw
  rw [neg_sq]

/-- **The accumulated squares of two readings within `η` of each other**, both bounded by
`M`, differ by at most `2 M η (t − s)`. -/
theorem abs_integral_sq_sub_le {ρ ρ' : ℝ → ℝ} (hρ : Continuous ρ) (hρ' : Continuous ρ')
    {M η s t : ℝ} (hst : s ≤ t) (hM : ∀ u, s ≤ u → u ≤ t → |ρ u| ≤ M)
    (hM' : ∀ u, s ≤ u → u ≤ t → |ρ' u| ≤ M) (h : ∀ u, s ≤ u → u ≤ t → |ρ u - ρ' u| ≤ η) :
    |(∫ u in s..t, squareLaw (ρ u)) - ∫ u in s..t, squareLaw (ρ' u)|
      ≤ 2 * M * η * (t - s) := by
  have hi : ∀ σ : ℝ → ℝ, Continuous σ →
      IntervalIntegrable (fun u : ℝ => squareLaw (σ u)) volume s t :=
    fun σ hσ => (contDiff_squareLaw.continuous.comp hσ).intervalIntegrable _ _
  rw [← intervalIntegral.integral_sub (hi ρ hρ) (hi ρ' hρ')]
  have hI := intervalIntegral.norm_integral_le_of_norm_le_const (a := s) (b := t)
    (C := 2 * M * η) (f := fun u : ℝ => squareLaw (ρ u) - squareLaw (ρ' u)) (fun u hu => by
      rw [Set.uIoc_of_le hst] at hu
      have h1 := h u hu.1.le hu.2
      have h2 : |ρ u + ρ' u| ≤ 2 * M :=
        (abs_add_le _ _).trans (by linarith [hM u hu.1.le hu.2, hM' u hu.1.le hu.2])
      rw [Real.norm_eq_abs, show squareLaw (ρ u) - squareLaw (ρ' u)
        = (ρ u + ρ' u) * (ρ u - ρ' u) by unfold squareLaw; ring, abs_mul]
      exact mul_le_mul h2 h1 (abs_nonneg _) ((abs_nonneg _).trans h2))
  rwa [Real.norm_eq_abs, abs_of_nonneg (sub_nonneg.2 hst)] at hI

/-- The accumulated square of a reading bounded by `B` in square over `[s, t]`. -/
theorem abs_integral_sq_le {ρ : ℝ → ℝ} {B s t : ℝ} (hst : s ≤ t)
    (hB : ∀ u, s ≤ u → u ≤ t → squareLaw (ρ u) ≤ B) :
    |∫ u in s..t, squareLaw (ρ u)| ≤ B * (t - s) := by
  have hI := intervalIntegral.norm_integral_le_of_norm_le_const (a := s) (b := t)
    (C := B) (f := fun u : ℝ => squareLaw (ρ u)) (fun u hu => by
      rw [Set.uIoc_of_le hst] at hu
      rw [Real.norm_eq_abs, abs_of_nonneg (by unfold squareLaw; positivity)]
      exact hB u hu.1.le hu.2)
  rwa [Real.norm_eq_abs, abs_of_nonneg (sub_nonneg.2 hst)] at hI

/-- ★★ **The accumulated square of a swing is a drift**: `∫₀ᵗ (a sin(R s))² ds` is
`(a²/2) t` within `a²/(4R)`. -/
theorem abs_integral_sin_sq_sub_le (a : ℝ) {R : ℝ} (hR : 0 < R) (t : ℝ) :
    |(∫ s in (0 : ℝ)..t, squareLaw (-(a * Real.sin (R * s)))) - a ^ 2 / 2 * t|
      ≤ a ^ 2 / (4 * R) := by
  have e : ∫ s in (0 : ℝ)..t, squareLaw (-(a * Real.sin (R * s)))
      = a ^ 2 * (R⁻¹ * ((-(Real.sin (R * t) * Real.cos (R * t)) + R * t) / 2)) := by
    have h1 : (fun s : ℝ => squareLaw (-(a * Real.sin (R * s))))
        = fun s : ℝ => a ^ 2 * (fun x : ℝ => Real.sin x ^ 2) (R * s) := by
      funext s
      unfold squareLaw
      ring
    rw [h1, intervalIntegral.integral_const_mul,
      intervalIntegral.integral_comp_mul_left (fun x : ℝ => Real.sin x ^ 2) hR.ne',
      integral_sin_sq]
    simp
  have hsc : |Real.sin (R * t) * Real.cos (R * t)| ≤ 1 / 2 := by
    rw [abs_le]
    have h2 := Real.sin_sq_add_cos_sq (R * t)
    constructor <;>
      nlinarith [sq_nonneg (Real.sin (R * t) + Real.cos (R * t)),
        sq_nonneg (Real.sin (R * t) - Real.cos (R * t))]
  have e2 : a ^ 2 * (R⁻¹ * ((-(Real.sin (R * t) * Real.cos (R * t)) + R * t) / 2))
        - a ^ 2 / 2 * t
      = -(a ^ 2 / (2 * R) * (Real.sin (R * t) * Real.cos (R * t))) := by
    field_simp
    ring
  rw [e, e2, abs_neg, abs_mul, abs_of_nonneg (by positivity : (0 : ℝ) ≤ a ^ 2 / (2 * R))]
  calc a ^ 2 / (2 * R) * |Real.sin (R * t) * Real.cos (R * t)|
      ≤ a ^ 2 / (2 * R) * (1 / 2) := mul_le_mul_of_nonneg_left hsc (by positivity)
    _ = a ^ 2 / (4 * R) := by
        field_simp
        ring

/-! ### The gated pointer with the square law -/

section Reading

variable {ι κ S : Type*} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ] [Fintype S]
  [DecidableEq S] {a b : ℕ} (e₁ : ι ≃ Fin (a + 1)) (e₂ : κ ≃ Fin (b + 1)) {f h : ℝ → ℝ}
  (σ : ι → S) (τ : κ → S) (r : S → S → Prop) [DecidableRel r]
  {A₀ : Matrix ι ι ℂ} {C₀ : Matrix κ κ ℂ} {G₁ : Matrix (ι × κ) (ι × κ) ℂ} {Y : Matrix κ κ ℂ}

/-- ★★★ **The gated pointer with the square law counts the flow time.** For `coincLawFlow`
with its last pointer coupled to `gateOp r Y` through `squareLaw`, from a product ray on a
fibre where both profiles vanish, `z > 0` the derivative of the last pointer's profile.
Suppose that up to `t_a` the two carriers have weight at most `ε` outside the relation and the
clock's own reading `−2⟨Y⟩` is within `η` of `−am sin(R u)`, `0 < am ≤ 2`, and that on
`[t_b, t_c]` they have weight at most `ε` inside the relation with
`4 z ε (t_c − t_b) ≤ 1/6`. If the start is in the ready arc by more than
`z (4 (2ε + η) t_a + am²/(4R))`, then at every flow time of `[t_b, t_c]` the pointer has a tick
count `N` with `|2π N − 2π (z am²/2) t_a| ≤ 2π (12 z (t_b − t_a) + 7/2)`. -/
theorem coincLawFlow_gated_square (hA : A₀.IsHermitian) (hC : C₀.IsHermitian)
    (hG₁ : G₁.IsHermitian)
    (hY : ∀ s' (q : GenArena κ), |arenaObs (siteSel τ s' * Y) q| ≤ arenaObs (siteSel τ s') q)
    (hf : Function.Periodic f 1) (hh : Function.Periodic h 1) (hc : ContDiff ℝ ∞ f)
    (hch : ContDiff ℝ ∞ h) (p : GenArena ι) (q : GenArena κ) {θ ψ : KTorus}
    (hθ : hf.lift θ.2 = 0) (hψ : hh.lift ψ.2 = 0) (hz : 0 < hh.deriv_periodic.lift ψ.2)
    {R am η ε ta tb tc : ℝ} (hR : 0 < R) (ham0 : 0 < am) (ham2 : am ≤ 2) (hη : 0 ≤ η)
    (hε : 0 ≤ ε) (hta : 0 ≤ ta) (hab : ta ≤ tb) (hbc : tb ≤ tc)
    (hclock : ∀ u, 0 ≤ u → u ≤ ta →
      |-2 * arenaObs Y (arenaKick (idxFreeU hC u) q) - -(am * Real.sin (R * u))| ≤ η)
    (hopen : ∀ s, 0 ≤ s → s ≤ ta →
      arenaObs (coincProj σ τ fun x y => ¬ r x y)
        (prodRay (arenaKick (idxFreeU hA s) p) (arenaKick (idxFreeU hC s) q)) ≤ ε)
    (hclosed : ∀ s, tb ≤ s → s ≤ tc →
      arenaObs (coincProj σ τ r)
        (prodRay (arenaKick (idxFreeU hA s) p) (arenaKick (idxFreeU hC s) q)) ≤ ε)
    (hsmall : 4 * hh.deriv_periodic.lift ψ.2 * ε * (tc - tb) ≤ 1 / 6)
    (h₁ : hh.deriv_periodic.lift ψ.2 * (4 * (2 * ε + η) * ta + am ^ 2 / (4 * R)) < rep ψ.1)
    (h₂ : rep ψ.1 + hh.deriv_periodic.lift ψ.2 * (4 * (2 * ε + η) * ta + am ^ 2 / (4 * R))
      ≤ 1 / 6) :
    ∀ t, tb ≤ t → t ≤ tc →
      ∃ N : ℕ, IsTickCount {x : EchoSigma (a * (b + 1) + b) | x.2 ∈ readyArc 2}
          {x : EchoSigma (a * (b + 1) + b) | x.2 ∈ displayArc}
          (fun t => coincLawFlow e₁ e₂ A₀ C₀ G₁ (gateOp σ τ r Y) contDiff_squareLaw hf hh hc
            hch t ((idxArenaEquiv (prodIdx e₁ e₂) (prodRay p q), θ), ψ)) t N
        ∧ |(N : ℝ) * (2 * Real.pi)
              - 2 * Real.pi * (hh.deriv_periodic.lift ψ.2 * am ^ 2 / 2) * ta|
            ≤ 2 * Real.pi * (12 * hh.deriv_periodic.lift ψ.2 * (tb - ta) + 7 / 2) := by
  set z := hh.deriv_periodic.lift ψ.2 with hzdef
  have hπ := Real.pi_pos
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
  have hsq : ∀ u (B : ℝ), |ρ u| ≤ B → squareLaw (ρ u) ≤ 2 * B := fun u B hB => by
    have h0 := abs_nonneg (ρ u)
    have h2 := hρ2 u
    unfold squareLaw
    rw [← sq_abs]
    nlinarith
  have hi : ∀ x y : ℝ, IntervalIntegrable (fun u : ℝ => squareLaw (ρ u)) volume x y :=
    fun x y => (contDiff_squareLaw.continuous.comp hρc).intervalIntegrable _ _
  have hD : ∀ t, coincLawShift hA hC squareLaw (gateOp σ τ r Y) z p q t
      = z * ∫ u in (0 : ℝ)..t, squareLaw (ρ u) := fun t => rfl
  have hDsub : ∀ s t, coincLawShift hA hC squareLaw (gateOp σ τ r Y) z p q t
      - coincLawShift hA hC squareLaw (gateOp σ τ r Y) z p q s
      = z * ∫ u in s..t, squareLaw (ρ u) := fun s t => by
    rw [hD, hD, ← mul_sub, intervalIntegral.integral_interval_sub_left (hi 0 t) (hi 0 s)]
  -- the displacement while the gate is open: a drift
  have hopen' : ∀ t, 0 ≤ t → t ≤ ta →
      |coincLawShift hA hC squareLaw (gateOp σ τ r Y) z p q t - z * am ^ 2 / 2 * t|
        ≤ z * (4 * (2 * ε + η) * ta + am ^ 2 / (4 * R)) := by
    intro t ht0 htta
    have hσc : Continuous fun u : ℝ => -(am * Real.sin (R * u)) :=
      (continuous_const.mul (Real.continuous_sin.comp (continuous_const.mul continuous_id))).neg
    have hI := abs_integral_sq_sub_le hρc hσc (M := 2) (η := 2 * ε + η) ht0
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
    have hS := abs_integral_sin_sq_sub_le am hR t
    rw [sub_zero] at hI
    have hε2 : 0 ≤ 2 * ε + η := by linarith
    have hmono : 2 * 2 * (2 * ε + η) * t ≤ 4 * (2 * ε + η) * ta := by nlinarith
    rw [hD, show z * (∫ u in (0 : ℝ)..t, squareLaw (ρ u)) - z * am ^ 2 / 2 * t
      = z * ((∫ u in (0 : ℝ)..t, squareLaw (ρ u)) - am ^ 2 / 2 * t) by ring, abs_mul,
      abs_of_pos hz]
    refine mul_le_mul_of_nonneg_left ?_ hz.le
    rw [abs_le] at hI hS ⊢
    constructor <;> linarith [hI.1, hI.2, hS.1, hS.2]
  have hγ : ∀ t, 0 ≤ t → t ≤ tc →
      (coincLawFlow e₁ e₂ A₀ C₀ G₁ (gateOp σ τ r Y) contDiff_squareLaw hf hh hc hch t
        ((idxArenaEquiv (prodIdx e₁ e₂) (prodRay p q), θ), ψ)).2
        = pshift (coincLawShift hA hC squareLaw (gateOp σ τ r Y) z p q t) ψ := fun t _ _ => by
    rw [coincLawFlow_prodRay e₁ e₂ hA hC hG₁ contDiff_squareLaw hf hh hc hch t p q hθ hψ]
    rfl
  have hδ0 : 0 ≤ z * (4 * (2 * ε + η) * ta + am ^ 2 / (4 * R)) := by positivity
  have hsw := isSwing_of_linear_shift (Y := KSigma (a * (b + 1) + b + 1))
    (γ := fun t => coincLawFlow e₁ e₂ A₀ C₀ G₁ (gateOp σ τ r Y) contDiff_squareLaw hf hh hc
      hch t ((idxArenaEquiv (prodIdx e₁ e₂) (prodRay p q), θ), ψ))
    (q := ψ) (D := fun t => coincLawShift hA hC squareLaw (gateOp σ τ r Y) z p q t)
    (κ := z * am ^ 2 / 2) (T := ta) (by positivity) hδ0
    (fun t h0 hT => hγ t h0 (hT.trans (hab.trans hbc))) hopen' h₁ h₂
  obtain ⟨Na, Nb, hNa, hNa', hNb, hNab, hNb', hwin⟩ := gated_pointer_count_of_swing
    (q := ψ) (D := fun t => coincLawShift hA hC squareLaw (gateOp σ τ r Y) z p q t)
    (v := 4 * z) hta hab hbc hγ hsw
    (fun s t _ hst _ => by
      have h := abs_integral_sq_le (ρ := ρ) (B := 4) hst
        (fun u _ _ => by linarith [hsq u 2 (hρ2 u)])
      show |coincLawShift hA hC squareLaw (gateOp σ τ r Y) z p q t
        - coincLawShift hA hC squareLaw (gateOp σ τ r Y) z p q s| ≤ _
      rw [hDsub, abs_mul, abs_of_pos hz]
      nlinarith)
    (fun s t hbs hst htc => by
      have h := abs_integral_sq_le (ρ := ρ) (B := 4 * ε) hst
        (fun u hsu hut => by
          have := hsq u (2 * ε) ((hρW u).trans
            (by linarith [hclosed u (hbs.trans hsu) (hut.trans htc)]))
          linarith)
      show |coincLawShift hA hC squareLaw (gateOp σ τ r Y) z p q t
        - coincLawShift hA hC squareLaw (gateOp σ τ r Y) z p q s| ≤ _
      rw [hDsub, abs_mul, abs_of_pos hz]
      have hmono : z * (4 * ε * (t - s)) ≤ z * (4 * ε * (tc - tb)) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (by linarith) (by positivity))
          hz.le
      have h' := mul_le_mul_of_nonneg_left h hz.le
      linarith)
  intro t hbt htc
  obtain ⟨N, hN, h1, h2⟩ := hwin t hbt htc
  refine ⟨N, hN, ?_⟩
  have hNa1 : (Na : ℝ) ≤ N := by exact_mod_cast hNab.trans h1
  have hN1 : (N : ℝ) ≤ Nb + 1 := by exact_mod_cast h2
  have hNb'' : (Nb : ℝ) ≤ Na + 12 * z * (tb - ta) + 3 / 2 := by linarith
  have htr : 0 ≤ 12 * z * (tb - ta) := by
    have : 0 ≤ tb - ta := sub_nonneg.2 hab
    positivity
  rw [abs_le] at hNa' ⊢
  constructor
  · nlinarith [hNa'.1, hNa'.2]
  · nlinarith [hNa'.1, hNa'.2]

end Reading

/-! ### The route's carriers -/

section Clock

variable {ι S : Type*} [Fintype ι] [DecidableEq ι] [Fintype S] [DecidableEq S] {L : ℕ}
  [NeZero L] {α : ι → Matrix S S ℂ} {β : Matrix S S ℂ} {a b : ℕ}
  (e₁ : (ι → ZMod L) × S ≃ Fin (a + 1)) (e₂ : ((ι → ZMod L) × S) × Fin 2 ≃ Fin (b + 1))
  {f g : ℝ → ℝ}
  {G₁ : Matrix (((ι → ZMod L) × S) × (((ι → ZMod L) × S) × Fin 2))
    (((ι → ZMod L) × S) × (((ι → ZMod L) × S) × Fin 2)) ℂ}

/-- ★★★ **A moving clock read through the square law counts the flow time.** The messenger,
the device, the place, the gate and the boxes of `torus_moving_clock_reading`, with the last
pointer coupled to the gate times the level swap through `squareLaw`, the last pointer's
profile having the derivative `z > 0`. With `A₀ ≤ 1` the alignment of the device's levels,
`R` their splitting and `η` at least `2 t_a A₀ · 4J² (μ₁ − μ₀)/μ₀² · w`: if the start is in the
ready arc by more than `z (4 (2ε + η) t_a + (2A₀)²/(4R))`, then at every flow time of
`[t_b, t_c]` the pointer has a tick count `N` with
`|2π N − 2π (z (2A₀)²/2) t_a| ≤ 2π (12 z (t_b − t_a) + 7/2)`. -/
theorem torus_square_clock_reading (h : IsCliffordFamily α β) {e₀ : S → ℂ}
    (he : β *ᵥ e₀ = e₀) (hn : star e₀ ⬝ᵥ e₀ = 1) {J μ : ℝ} (hμ : 0 < μ) {Jd μ₀ μ₁ : ℝ}
    (h0 : 0 < μ₀) (h01 : μ₀ ≤ μ₁) (hG₁ : G₁.IsHermitian)
    (hf : Function.Periodic f 1) (hg : Function.Periodic g 1) (hc : ContDiff ℝ ∞ f)
    (hcg : ContDiff ℝ ∞ g)
    -- the messenger
    (lo : ι → ℤ) {Nw : ι → ℕ} (hN : ∀ j, 0 < Nw j) (hNL : ∀ j, Nw j < L) (k₀ : ι → ℝ)
    {wk : ι → ℝ} (hwk0 : ∀ j, 0 ≤ wk j)
    (hwk : ∀ m ∈ boxWindowD lo Nw, ∀ j, |angleZD L m j - k₀ j| ≤ wk j)
    (hp : (WithLp.toLp 2 (packetD (L := L) α β J μ e₀ (boxWindowD lo Nw)
      (unitAmpD L J μ (flatAmpD lo Nw)) 0) : EuclideanSpace ℂ ((ι → ZMod L) × S)) ≠ 0)
    -- the device
    (lod : ι → ℤ) {Nd : ι → ℕ} (hNd : ∀ j, 0 < Nd j) (hNdL : ∀ j, Nd j < L) (kd : ι → ℝ)
    {wd : ι → ℝ} (hwd0 : ∀ j, 0 ≤ wd j)
    (hwd : ∀ m ∈ boxWindowD lod Nd, ∀ j, |angleZD L m j - kd j| ≤ wd j) {wsum : ℝ}
    (hwsum : ∀ m ∈ boxWindowD lod Nd, ∑ i, |angleZD L m i - kd i| ≤ wsum)
    (x₀ : ι → ZMod L) (hR : 0 < latticeED Jd μ₁ kd - latticeED Jd μ₀ kd)
    -- the fibre
    {θ ψ : KTorus} (hθ : hf.lift θ.2 = 0) (hψ : hg.lift ψ.2 = 0)
    (hz : 0 < hg.deriv_periodic.lift ψ.2)
    -- the boxes
    {w δ' δd : ι → ℝ} {c : ℝ → ι → ℝ} (hδd : ∀ i, 0 ≤ δd i)
    (hγd : ∀ i, Real.cos (δd i) < 1) (hδ' : ∀ i, δd i ≤ δ' i)
    (hγ : ∀ i, Real.cos (δ' i) < 1) (hw : ∀ i, 2 * δ' i ≤ w i)
    (hwπ : ∀ i, w i + 2 * δ' i ≤ Real.pi)
    {η ε ta tb tc : ℝ} (hε0 : 0 ≤ ε)
    (hε : flatTailD L J μ Nw wk (fun i => Real.cos (δ' i)) tc
      + (flatTailD L Jd μ₀ Nd wd (fun i => Real.cos (δd i)) tc
        + flatTailD L Jd μ₁ Nd wd (fun i => Real.cos (δd i)) tc) / 2 ≤ ε)
    (hta : 0 ≤ ta) (hab : ta ≤ tb) (hbc : tb ≤ tc)
    (hη : 2 * ta * (flatAlignD α β L Jd μ₀ μ₁ e₀ lod Nd
      * (4 * Jd ^ 2 * (μ₁ - μ₀) / μ₀ ^ 2 * wsum)) ≤ η)
    (hlev0 : ∀ s, 0 ≤ s → s ≤ tc → ∀ i, Real.cos (δ' i - δd i)
      ≤ Real.cos (2 * Real.pi / L * groupVelD Jd μ₀ kd i * s - c s i))
    (hlev1 : ∀ s, 0 ≤ s → s ≤ tc → ∀ i, Real.cos (δ' i - δd i)
      ≤ Real.cos (2 * Real.pi / L * groupVelD Jd μ₁ kd i * s - c s i))
    (hapart : ∀ s, 0 ≤ s → s ≤ ta → ∃ i,
      Real.cos (2 * Real.pi / L * groupVelD J μ k₀ i * s
          - (c s i + 2 * Real.pi * (x₀ i).val / L))
        < Real.cos (w i + 2 * δ' i))
    (hnear : ∀ s, tb ≤ s → s ≤ tc → ∀ i, Real.cos (w i - 2 * δ' i)
      ≤ Real.cos (2 * Real.pi / L * groupVelD J μ k₀ i * s
          - (c s i + 2 * Real.pi * (x₀ i).val / L)))
    (hsmall : 4 * hg.deriv_periodic.lift ψ.2 * ε * (tc - tb) ≤ 1 / 6)
    (h₁ : hg.deriv_periodic.lift ψ.2 * (4 * (2 * ε + η) * ta
        + (2 * flatAlignD α β L Jd μ₀ μ₁ e₀ lod Nd) ^ 2
          / (4 * (latticeED Jd μ₁ kd - latticeED Jd μ₀ kd))) < rep ψ.1)
    (h₂ : rep ψ.1 + hg.deriv_periodic.lift ψ.2 * (4 * (2 * ε + η) * ta
        + (2 * flatAlignD α β L Jd μ₀ μ₁ e₀ lod Nd) ^ 2
          / (4 * (latticeED Jd μ₁ kd - latticeED Jd μ₀ kd))) ≤ 1 / 6) :
    ∀ t, tb ≤ t → t ≤ tc →
      ∃ N : ℕ, IsTickCount {x : EchoSigma (a * (b + 1) + b) | x.2 ∈ readyArc 2}
          {x : EchoSigma (a * (b + 1) + b) | x.2 ∈ displayArc}
          (fun t => coincLawFlow e₁ e₂ (latticeDiracHam (L := L) α β J μ)
            (deviceHamD (L := L) α β Jd μ₀ μ₁) G₁
            (gateOp (Prod.fst : (ι → ZMod L) × S → ι → ZMod L)
              (shiftedDeviceSiteD (S := S) x₀)
              (fun k k' => ¬ torusNear L w k k') (levelSwap ((ι → ZMod L) × S)))
            contDiff_squareLaw hf hg hc hcg t
            ((idxArenaEquiv (prodIdx e₁ e₂)
              (prodRay (Projectivization.mk ℂ _ hp)
                (Projectivization.mk ℂ _ (flatDevicePacketD_ne_zero (L := L) (J := Jd) h he hn
                  h0 (lt_of_lt_of_le h0 h01) lod hNd hNdL 0))), θ), ψ)) t N
        ∧ |(N : ℝ) * (2 * Real.pi) - 2 * Real.pi * (hg.deriv_periodic.lift ψ.2
              * (2 * flatAlignD α β L Jd μ₀ μ₁ e₀ lod Nd) ^ 2 / 2) * ta|
            ≤ 2 * Real.pi * (12 * hg.deriv_periodic.lift ψ.2 * (tb - ta) + 7 / 2) := by
  have h1 : 0 < μ₁ := lt_of_lt_of_le h0 h01
  obtain ⟨-, hA0, -⟩ := flatCoherenceD_zero_eq (L := L) h he hn (J := Jd) h0 h1 lod hNd hNdL
  obtain ⟨-, hA1⟩ := flatAlignD_mem (L := L) h he hn (J := Jd) h0 h01 lod hNd hNdL
  have hδ'0 : ∀ i, 0 ≤ δ' i := fun i => (hδd i).trans (hδ' i)
  have hπ : ∀ i, δ' i ≤ Real.pi := fun i => by linarith [hδ'0 i, hw i, hwπ i]
  have hw0 : ∀ i, 0 ≤ w i := fun i => by linarith [hδ'0 i, hw i]
  have hwπ' : ∀ i, w i ≤ Real.pi := fun i => by linarith [hδ'0 i, hwπ i]
  have hγ1 : ∀ i, (fun i => Real.cos (δ' i)) i < 1 := hγ
  have hE0 : 0 ≤ flatAlignD α β L Jd μ₀ μ₁ e₀ lod Nd
      * (4 * Jd ^ 2 * (μ₁ - μ₀) / μ₀ ^ 2 * wsum) := by
    have hws : 0 ≤ wsum := by
      obtain ⟨m, hm⟩ : (boxWindowD lod Nd).Nonempty :=
        Finset.card_pos.1 (by exact_mod_cast card_boxWindowD_pos lod hNd)
      exact (Finset.sum_nonneg fun i _ => abs_nonneg _).trans (hwsum m hm)
    have h3 : 0 ≤ 4 * Jd ^ 2 * (μ₁ - μ₀) / μ₀ ^ 2 :=
      div_nonneg (mul_nonneg (by positivity) (by linarith)) (by positivity)
    exact mul_nonneg hA0.le (mul_nonneg h3 hws)
  have hη0 : 0 ≤ η := (mul_nonneg (by positivity) hE0).trans hη
  have hmess : ∀ s, 0 ≤ s → s ≤ tc →
      1 - ∑ k ∈ torusArcBox L (fun i => 2 * Real.pi / L * groupVelD J μ k₀ i * s) δ',
          arenaObs (siteSel (Prod.fst : (ι → ZMod L) × S → ι → ZMod L) k)
            (arenaKick (idxFreeU (latticeDiracHam_isHermitian (L := L) h J μ) s)
              (Projectivization.mk ℂ _ hp))
        ≤ flatTailD L J μ Nw wk (fun i => Real.cos (δ' i)) tc := fun s hs hstc =>
    (one_sub_sum_arenaObs_torusArcBox_flatPacket_le h he hn hμ lo hN hNL k₀ hwk0 hwk hγ hp
      hs).trans (flatTailD_mono hμ Nw hwk0 hγ1 hstc)
  have hbox : ∀ s, 0 ≤ s → s ≤ tc →
      1 - ∑ k ∈ torusArcBox L (fun i => c s i + 2 * Real.pi * (x₀ i).val / L) δ',
          arenaObs (siteSel (shiftedDeviceSiteD (S := S) x₀) k)
            (arenaKick (idxFreeU (deviceHamD_isHermitian (L := L) h Jd μ₀ μ₁) s)
              (Projectivization.mk ℂ _ (flatDevicePacketD_ne_zero (L := L) (J := Jd) h he hn
                h0 (lt_of_lt_of_le h0 h01) lod hNd hNdL 0)))
        ≤ (flatTailD L Jd μ₀ Nd wd (fun i => Real.cos (δd i)) tc
          + flatTailD L Jd μ₁ Nd wd (fun i => Real.cos (δd i)) tc) / 2 := by
    intro s hs0 hs
    rw [sum_arenaObs_siteSel_shiftedDeviceSiteD]
    have hb := one_sub_sum_arenaObs_torusArcBox_flatDevice_le (L := L) h he hn h0 h1 lod hNd
      hNdL kd hwd0 hwd hδd hγd hδ' hπ hs0 (hlev0 s hs0 hs) (hlev1 s hs0 hs)
    have m0 := flatTailD_mono (L := L) (J := Jd) h0 Nd hwd0 hγd hs
    have m1 := flatTailD_mono (L := L) (J := Jd) h1 Nd hwd0 hγd hs
    linarith
  refine coincLawFlow_gated_square e₁ e₂ (Prod.fst : (ι → ZMod L) × S → ι → ZMod L)
    (shiftedDeviceSiteD (S := S) x₀) (fun k k' => ¬ torusNear L w k k')
    (latticeDiracHam_isHermitian (L := L) h J μ) (deviceHamD_isHermitian (L := L) h Jd μ₀ μ₁)
    hG₁ (fun s' q => abs_arenaObs_siteSel_mul_levelSwap_le
      (fun p : (ι → ZMod L) × S => p.1 + x₀) s' q)
    hf hg hc hcg (Projectivization.mk ℂ _ hp) _ hθ hψ hz hR
    (am := 2 * flatAlignD α β L Jd μ₀ μ₁ e₀ lod Nd) (by linarith) (by linarith) hη0 hε0
    hta hab hbc (fun u hu0 hua => ?_) (fun s hs0 hs => ?_) (fun s hbs hs => ?_) hsmall h₁ h₂
  · rw [arenaObs_levelSwap_flatDevice (L := L) (J := Jd) h he hn h0 h1 lod hNd hNdL u]
    have hb := abs_arenaObs_levelSwap_flatDevice_sub_le (L := L) (J := Jd) h he hn h0 h01 lod
      hNd hNdL kd hwsum u
    rw [abs_of_nonneg hu0] at hb
    have hmono : u * (flatAlignD α β L Jd μ₀ μ₁ e₀ lod Nd
          * (4 * Jd ^ 2 * (μ₁ - μ₀) / μ₀ ^ 2 * wsum))
        ≤ ta * (flatAlignD α β L Jd μ₀ μ₁ e₀ lod Nd
          * (4 * Jd ^ 2 * (μ₁ - μ₀) / μ₀ ^ 2 * wsum)) :=
      mul_le_mul_of_nonneg_right hua hE0
    rw [abs_le] at hb ⊢
    constructor <;> linarith [hb.1, hb.2]
  · obtain ⟨i, hi⟩ := hapart s hs0 hs
    have k1 := torusGate_le (S := S) (shiftedDeviceSiteD (S := S) x₀)
      (x := fun i => 2 * Real.pi / L * groupVelD J μ k₀ i * s)
      (y := fun i => c s i + 2 * Real.pi * (x₀ i).val / L) (hδ'0 i) (hw0 i) (hwπ i) hi
      (arenaKick (idxFreeU (latticeDiracHam_isHermitian (L := L) h J μ) s)
        (Projectivization.mk ℂ _ hp))
      (arenaKick (idxFreeU (deviceHamD_isHermitian (L := L) h Jd μ₀ μ₁) s)
        (Projectivization.mk ℂ _ (flatDevicePacketD_ne_zero (L := L) (J := Jd) h he hn
          h0 (lt_of_lt_of_le h0 h01) lod hNd hNdL 0)))
    rw [← coincProj_not_not (Prod.fst : (ι → ZMod L) × S → ι → ZMod L)
      (shiftedDeviceSiteD (S := S) x₀) (torusNear L w)] at k1
    linarith [hmess s hs0 (hs.trans (hab.trans hbc)), hbox s hs0 (hs.trans (hab.trans hbc))]
  · have hs0 : 0 ≤ s := (hta.trans hab).trans hbs
    have k1 := torusGate_not_le (S := S) (shiftedDeviceSiteD (S := S) x₀)
      (x := fun i => 2 * Real.pi / L * groupVelD J μ k₀ i * s)
      (y := fun i => c s i + 2 * Real.pi * (x₀ i).val / L) hδ'0 hw hwπ' (hnear s hbs hs)
      (arenaKick (idxFreeU (latticeDiracHam_isHermitian (L := L) h J μ) s)
        (Projectivization.mk ℂ _ hp))
      (arenaKick (idxFreeU (deviceHamD_isHermitian (L := L) h Jd μ₀ μ₁) s)
        (Projectivization.mk ℂ _ (flatDevicePacketD_ne_zero (L := L) (J := Jd) h he hn
          h0 (lt_of_lt_of_le h0 h01) lod hNd hNdL 0)))
    linarith [hmess s hs0 hs, hbox s hs0 hs]

end Clock

end CSD.RecordLayer

end
