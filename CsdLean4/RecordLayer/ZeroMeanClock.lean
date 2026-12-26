/-
Copyright (c) 2026 Zayn Blore. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zayn Blore
-/
module

public import CsdLean4.RecordLayer.ZeroMeanLaw
public import CsdLean4.RecordLayer.UnifiedTorusLawClockInstance

/-!
# A law that is not odd, of zero mean, coupled strongly enough to tick

**Category:** 7-SigmaLayer (the record layer). BACKLOG #447, RS10, tasks 4, 5 and 8, owed item
(e); obligation UO-18's rate-law comparison. No new assumption.

`coincLawFlow_bounded_law_no_ticks` (UD-438) says that a law of zero mean, weakly coupled, gives
no tick. Here a law that is not odd and has zero mean at the clock's amplitude is coupled as
strongly as the route's linear coupling, and its count is the levels' phase: the clock reads
the proper time. The law is an odd law plus a part whose accumulation along the swing is
bounded; the bounded part enters the swing's error and nothing else.

* ★★★ `coincLawFlow_gated_oddPlus` — **the gated pointer with a law `Φ = Φ_o + Ψ`, `Φ_o` odd
  and `Ψ` of bounded accumulation along the clock's swing, counts the levels' phase**:
  `|2π N − R t_a| ≤ 2π (6 K |z| (t_b − t_a) + 7/2)`, under the thresholds' conditions on the
  profile of `Φ_o` with the error `|z| (K (2ε + η) t_a + M_b)`;
* ★★★ `torus_oddPlus_clock_reading` — the same for the route's flat messenger and flat device;
* `zmOddLaw` (`x + (x² − 4x⁴/(3a²))/16`), `contDiff_zmOddLaw`, `zmOddLaw_zero`,
  `zmOddLaw_not_odd`, `zmOddLaw_not_even`, ★ `lawMean_zmOddLaw` (zero at the amplitude `a`),
  `zmOddLaw_lipschitz` (constant `23/16` on `[−2, 2]` for `a² ≥ 3.92`);
* ★★★ `torus_zeroMean_clock_instance` — **the moving clock of UD-329 read through `zmOddLaw`
  at its own amplitude: the count times the rest tick is within `22 Q` of
  `4096 Q = (4/5) · 5120 Q`**, the proper time of the clock's displacement.

## Exact scope

* **What decides between the proper time and the flow time is the law's mean, not its
  parity.** `x² + x/100` (UD-440) and `x² + x` (UD-442) have a positive mean and count the flow
  time; this law is not odd either, has zero mean, and counts the proper time.
* **The part that is not odd is small**: a sixteenth of `x² − 4x⁴/(3a²)`. A law of zero mean
  with no odd part (UD-438's `zmLaw`) is not shown to tick at any coupling: its swing is a
  third of the linear law's at the same Lipschitz constant, and the tails' term
  `|z| K (2ε + η) t_a` then exceeds the start's margin.
* **Zero mean at one amplitude.** The law depends on `a`, twice the alignment of the clock's
  levels; at another amplitude its mean is not zero.
* **The thresholds' conditions are hypotheses of the general theorems**; they are met in the
  instance (`c = 1/3`, `d = −1/2`, start `1/12`).
* One run, one clock, one messenger; the reading is of `t_a`; flow times (UA-7). UO-18 is not
  met.

References: `specs/future-work.md` (records to spacetime); `specs/BACKLOG.md` #447, #444;
`specs/unified-record-spacetime-plan.md` (UA-5, UA-12, UO-18, UD-329, UD-359, UD-362, UD-363,
UD-429, UD-438, UD-445); `RecordLayer/UnifiedOddRateLaw.lean` (`oddLaw_gated_count`,
`lawProfile_id`); `RecordLayer/UnifiedLawGate.lean` (`coincLawFlow_gated_reading`);
`RecordLayer/ResponseLawDrift.lean` (`abs_integral_law_sub_le`, `lawMean`);
`RecordLayer/ZeroMeanLaw.lean` (`zmLaw`, `abs_integral_zmLaw_le`);
`RecordLayer/UnifiedTorusLawClock.lean` (`torus_moving_clock_law_reading`);
`RecordLayer/UnifiedTorusLawClockInstance.lean` (`torus_moving_clock_law_instance`).
-/

@[expose] public section

noncomputable section

open CSD.CV CSD.LF4 Projectivization Matrix.UnitaryGroup MeasureTheory NormedSpace Set
open scoped Manifold ContDiff Matrix Matrix.Norms.L2Operator LinearAlgebra.Projectivization
open scoped Topology Kronecker RealInnerProductSpace

namespace CSD.RecordLayer

/-! ### The gated pointer with an odd law plus a part of bounded accumulation -/

section Reading

variable {ι κ S : Type*} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ] [Fintype S]
  [DecidableEq S] {a b : ℕ} (e₁ : ι ≃ Fin (a + 1)) (e₂ : κ ≃ Fin (b + 1)) {f h : ℝ → ℝ}
  (σ : ι → S) (τ : κ → S) (r : S → S → Prop) [DecidableRel r]
  {A₀ : Matrix ι ι ℂ} {C₀ : Matrix κ κ ℂ} {G₁ : Matrix (ι × κ) (ι × κ) ℂ} {Y : Matrix κ κ ℂ}
  {Φ : ℝ → ℝ}

/-- ★★★ **The gated count with an odd law plus a part of bounded accumulation is the
clock's.** For `coincLawFlow` with its last pointer coupled to `gateOp r Y` through a `C^∞` law
`Φ` with `Φ 0 = 0`, Lipschitz with constant `K` on `[−2, 2]`, where `Φ = Φ_o + Ψ`, `Φ_o` odd and
nonnegative on `[0, α]`, `α ≤ 2`, and the accumulation of `Ψ` along `−α sin(R u)` is at most
`M_b` in size up to `t_a`; from a product ray on a fibre where both profiles vanish, `z ≤ 0`
the derivative of the last pointer's profile. Suppose that up to `t_a` the two carriers have
weight at most `ε` outside the relation and the clock's own reading `−2⟨Y⟩` is within `η` of
`−α sin(R u)`, and that on `[t_b, t_c]` they have weight at most `ε` inside the relation with
`2 K |z| ε (t_c − t_b) ≤ 1/6`. Then, under the thresholds' conditions on the profile
`(−z/R) P` of `Φ_o` with the error `|z| (K (2ε + η) t_a + M_b)`, at every flow time of
`[t_b, t_c]` the pointer has a tick count `N` with
`|2π N − R t_a| ≤ 2π (6 K |z| (t_b − t_a) + 7/2)`. -/
theorem coincLawFlow_gated_oddPlus (hA : A₀.IsHermitian) (hC : C₀.IsHermitian)
    (hG₁ : G₁.IsHermitian)
    (hY : ∀ s' (q : GenArena κ), |arenaObs (siteSel τ s' * Y) q| ≤ arenaObs (siteSel τ s') q)
    (hΦ : ContDiff ℝ ∞ Φ) (hΦ0 : Φ 0 = 0) {K : ℝ} (hK0 : 0 ≤ K)
    (hK : ∀ x y, |x| ≤ 2 → |y| ≤ 2 → |Φ x - Φ y| ≤ K * |x - y|)
    {Φo Ψ : ℝ → ℝ} (hΦo : Continuous Φo) (hΨ : Continuous Ψ) (hsum : ∀ x, Φ x = Φo x + Ψ x)
    (hodd : ∀ x, Φo (-x) = -Φo x) {α : ℝ} (hα : 0 ≤ α) (hα2 : α ≤ 2)
    (hΦp : ∀ x, 0 ≤ x → x ≤ α → 0 ≤ Φo x)
    (hf : Function.Periodic f 1) (hh : Function.Periodic h 1) (hc : ContDiff ℝ ∞ f)
    (hch : ContDiff ℝ ∞ h) (p : GenArena ι) (q : GenArena κ) {θ ψ : KTorus}
    (hθ : hf.lift θ.2 = 0) (hψ : hh.lift ψ.2 = 0) (hz : hh.deriv_periodic.lift ψ.2 ≤ 0)
    {R c d η ε ta tb tc Mb : ℝ} (hR : 0 < R) (hd : -1 < d) (hdc : d ≤ c) (hc1 : c ≤ 1)
    (hMb : 0 ≤ Mb)
    (hacc : ∀ t, 0 ≤ t → t ≤ ta → |∫ u in (0 : ℝ)..t, Ψ (-(α * Real.sin (R * u)))| ≤ Mb)
    (hη : 0 ≤ η) (hε : 0 ≤ ε) (hta : 0 ≤ ta) (hab : ta ≤ tb) (hbc : tb ≤ tc)
    (hclock : ∀ u, 0 ≤ u → u ≤ ta →
      |-2 * arenaObs Y (arenaKick (idxFreeU hC u) q) - -(α * Real.sin (R * u))| ≤ η)
    (hopen : ∀ s, 0 ≤ s → s ≤ ta →
      arenaObs (coincProj σ τ fun x y => ¬ r x y)
        (prodRay (arenaKick (idxFreeU hA s) p) (arenaKick (idxFreeU hC s) q)) ≤ ε)
    (hclosed : ∀ s, tb ≤ s → s ≤ tc →
      arenaObs (coincProj σ τ r)
        (prodRay (arenaKick (idxFreeU hA s) p) (arenaKick (idxFreeU hC s) q)) ≤ ε)
    (hsmall : 2 * K * |hh.deriv_periodic.lift ψ.2| * ε * (tc - tb) ≤ 1 / 6)
    (h₁ : |hh.deriv_periodic.lift ψ.2| * (K * (2 * ε + η) * ta + Mb) < rep ψ.1)
    (h₂ : rep ψ.1 + |hh.deriv_periodic.lift ψ.2| * (K * (2 * ε + η) * ta + Mb) ≤ 1 / 6)
    (h₃ : 1 / 6 < rep ψ.1 + -hh.deriv_periodic.lift ψ.2 / R * lawProfile Φo α c
      - |hh.deriv_periodic.lift ψ.2| * (K * (2 * ε + η) * ta + Mb))
    (h₄ : rep ψ.1 + -hh.deriv_periodic.lift ψ.2 / R * lawProfile Φo α c
      + |hh.deriv_periodic.lift ψ.2| * (K * (2 * ε + η) * ta + Mb) ≤ 1 / 3)
    (h₅ : 1 / 3 < rep ψ.1 + -hh.deriv_periodic.lift ψ.2 / R * lawProfile Φo α d
      - |hh.deriv_periodic.lift ψ.2| * (K * (2 * ε + η) * ta + Mb))
    (h₆ : rep ψ.1 + -hh.deriv_periodic.lift ψ.2 / R * lawProfile Φo α (-1)
      + |hh.deriv_periodic.lift ψ.2| * (K * (2 * ε + η) * ta + Mb) ≤ 5 / 6) :
    ∀ t, tb ≤ t → t ≤ tc →
      ∃ N : ℕ, IsTickCount {x : EchoSigma (a * (b + 1) + b) | x.2 ∈ readyArc 2}
          {x : EchoSigma (a * (b + 1) + b) | x.2 ∈ displayArc}
          (fun t => coincLawFlow e₁ e₂ A₀ C₀ G₁ (gateOp σ τ r Y) hΦ hf hh hc hch t
            ((idxArenaEquiv (prodIdx e₁ e₂) (prodRay p q), θ), ψ)) t N
        ∧ |(N : ℝ) * (2 * Real.pi) - R * ta|
            ≤ 2 * Real.pi * (6 * K * |hh.deriv_periodic.lift ψ.2| * (tb - ta) + 7 / 2) := by
  set z := hh.deriv_periodic.lift ψ.2 with hzdef
  have hπ := Real.pi_pos
  have hz0 : 0 ≤ |z| := abs_nonneg z
  have hzabs : |z| = -z := abs_of_nonpos hz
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
  have hδ0 : 0 ≤ |z| * (K * (2 * ε + η) * ta + Mb) := by
    have : 0 ≤ K * (2 * ε + η) * ta := by positivity
    exact mul_nonneg hz0 (by linarith)
  -- the displacement while the gate is open
  have hopen' : ∀ t, 0 ≤ t → t ≤ ta →
      |coincLawShift hA hC Φ (gateOp σ τ r Y) z p q t
          - -z * ∫ s in (0 : ℝ)..t, Φo (α * Real.sin (R * s))|
        ≤ |z| * (K * (2 * ε + η) * ta + Mb) := by
    intro t ht0 htta
    have hsin : Continuous fun u : ℝ => -(α * Real.sin (R * u)) :=
      (continuous_const.mul (Real.continuous_sin.comp (continuous_const.mul continuous_id))).neg
    have hI := abs_integral_law_sub_le hΦc hρc hsin (η := 2 * ε + η) hK hK0 ht0
      (fun u _ _ => hρ2 u)
      (fun u _ _ => by
        rw [abs_neg, abs_mul, abs_of_nonneg hα]
        have := Real.abs_sin_le_one (R * u)
        nlinarith)
      (fun u hu0 hut => by
        have h1 := abs_arenaObs_gateOp_prodRay_sub_le σ τ r hY (arenaKick (idxFreeU hA u) p)
          (arenaKick (idxFreeU hC u) q)
        have h2 := hopen u hu0 (hut.trans htta)
        have h3 := hclock u hu0 (hut.trans htta)
        show |-2 * _ - -(α * Real.sin (R * u))| ≤ _
        rw [abs_le] at h1 h3 ⊢
        constructor <;> linarith [h1.1, h1.2, h3.1, h3.2])
    rw [sub_zero] at hI
    have esum : ∫ u in (0 : ℝ)..t, Φ (-(α * Real.sin (R * u)))
        = (∫ u in (0 : ℝ)..t, Φo (-(α * Real.sin (R * u))))
          + ∫ u in (0 : ℝ)..t, Ψ (-(α * Real.sin (R * u))) := by
      have i1 : IntervalIntegrable (fun u : ℝ => Φo (-(α * Real.sin (R * u)))) volume 0 t :=
        (hΦo.comp hsin).intervalIntegrable _ _
      have i2 : IntervalIntegrable (fun u : ℝ => Ψ (-(α * Real.sin (R * u)))) volume 0 t :=
        (hΨ.comp hsin).intervalIntegrable _ _
      rw [← intervalIntegral.integral_add i1 i2]
      exact intervalIntegral.integral_congr fun u _ => hsum _
    have eodd : ∫ u in (0 : ℝ)..t, Φo (-(α * Real.sin (R * u)))
        = -∫ u in (0 : ℝ)..t, Φo (α * Real.sin (R * u)) := by
      rw [← intervalIntegral.integral_neg]
      exact intervalIntegral.integral_congr fun u _ => hodd _
    have hS := hacc t ht0 htta
    have hε2 : 0 ≤ 2 * ε + η := by linarith
    have hmono : K * (2 * ε + η) * t ≤ K * (2 * ε + η) * ta :=
      mul_le_mul_of_nonneg_left htta (mul_nonneg hK0 hε2)
    rw [esum, eodd] at hI
    rw [hD, show z * (∫ u in (0 : ℝ)..t, Φ (ρ u))
        - -z * ∫ s in (0 : ℝ)..t, Φo (α * Real.sin (R * s))
      = z * ((∫ u in (0 : ℝ)..t, Φ (ρ u)) + ∫ u in (0 : ℝ)..t, Φo (α * Real.sin (R * u)))
      by ring, abs_mul]
    refine mul_le_mul_of_nonneg_left ?_ hz0
    rw [abs_le] at hI hS ⊢
    constructor <;> linarith [hI.1, hI.2, hS.1, hS.2]
  have hγ : ∀ t, 0 ≤ t → t ≤ tc →
      (coincLawFlow e₁ e₂ A₀ C₀ G₁ (gateOp σ τ r Y) hΦ hf hh hc hch t
        ((idxArenaEquiv (prodIdx e₁ e₂) (prodRay p q), θ), ψ)).2
        = pshift (coincLawShift hA hC Φ (gateOp σ τ r Y) z p q t) ψ := fun t _ _ => by
    rw [coincLawFlow_prodRay e₁ e₂ hA hC hG₁ hΦ hf hh hc hch t p q hθ hψ]
    rfl
  obtain ⟨Na, Nb, hNa, hNa', hNb, hNab, hNb', hwin⟩ := oddLaw_gated_count
    (Y := KSigma (a * (b + 1) + b + 1))
    (γ := fun t => coincLawFlow e₁ e₂ A₀ C₀ G₁ (gateOp σ τ r Y) hΦ hf hh hc hch t
      ((idxArenaEquiv (prodIdx e₁ e₂) (prodRay p q), θ), ψ))
    (q := ψ) (D := fun t => coincLawShift hA hC Φ (gateOp σ τ r Y) z p q t)
    (κ := -z) (δ := |z| * (K * (2 * ε + η) * ta + Mb)) (v := 2 * K * |z|)
    hΦo hodd hα hΦp (by linarith) hR hδ0 hd hdc hc1 hta hab hbc hγ hopen'
    h₁ h₂ h₃ h₄ h₅ h₆
    (fun s t _ hst _ => by
      have h := abs_integral_law_le (Φ := Φ) (ρ := ρ) (B := K * 2) hst
        (fun u _ _ => hlaw u 2 (hρ2 u))
      show |coincLawShift hA hC Φ (gateOp σ τ r Y) z p q t
        - coincLawShift hA hC Φ (gateOp σ τ r Y) z p q s| ≤ _
      rw [hDsub, abs_mul]
      have h' := mul_le_mul_of_nonneg_left h hz0
      linarith)
    (fun s t hbs hst htc => by
      have h := abs_integral_law_le (Φ := Φ) (ρ := ρ) (B := K * (2 * ε)) hst
        (fun u hsu hut => hlaw u (2 * ε) ((hρW u).trans
          (by linarith [hclosed u (hbs.trans hsu) (hut.trans htc)])))
      show |coincLawShift hA hC Φ (gateOp σ τ r Y) z p q t
        - coincLawShift hA hC Φ (gateOp σ τ r Y) z p q s| ≤ _
      rw [hDsub, abs_mul]
      have hmono : |z| * (K * (2 * ε) * (t - s)) ≤ |z| * (K * (2 * ε) * (tc - tb)) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (by linarith) (by positivity))
          hz0
      have h' := mul_le_mul_of_nonneg_left h hz0
      linarith)
  intro t hbt htc
  obtain ⟨N, hN, h1, h2⟩ := hwin t hbt htc
  refine ⟨N, hN, ?_⟩
  have hNa1 : (Na : ℝ) ≤ N := by exact_mod_cast hNab.trans h1
  have hN1 : (N : ℝ) ≤ Nb + 1 := by exact_mod_cast h2
  have hNb'' : (Nb : ℝ) ≤ Na + 6 * K * |z| * (tb - ta) + 3 / 2 := by linarith
  have htr : 0 ≤ 6 * K * |z| * (tb - ta) := by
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
    (((ι → ZMod L) × S) × (((ι → ZMod L) × S) × Fin 2)) ℂ} {Φ : ℝ → ℝ}

/-- ★★★ **A moving clock's count through an odd law plus a part of bounded accumulation.** The
carriers, the gate and the boxes of `torus_moving_clock_law_reading`, with the last pointer
coupled through a `C^∞` law `Φ = Φ_o + Ψ` with `Φ 0 = 0`, Lipschitz with constant `K` on
`[−2, 2]`, `Φ_o` odd and nonnegative on `[0, ∞)`, the accumulation of `Ψ` along the clock's
swing `−2A₀ sin(R u)` at most `M_b` up to `t_a`. Under the six conditions of the thresholds
on the profile `(−z/R) P` of `Φ_o` at the amplitude `2 A₀`, with the error
`|z| (K (2ε + η) t_a + M_b)`, at every flow time of `[t_b, t_c]` the pointer has a tick count
`N` with `|2π N − R t_a| ≤ 2π (6 K |z| (t_b − t_a) + 7/2)`. -/
theorem torus_oddPlus_clock_reading (h : IsCliffordFamily α β) {e₀ : S → ℂ}
    (he : β *ᵥ e₀ = e₀) (hn : star e₀ ⬝ᵥ e₀ = 1) {J μ : ℝ} (hμ : 0 < μ) {Jd μ₀ μ₁ : ℝ}
    (h0 : 0 < μ₀) (h01 : μ₀ ≤ μ₁) (hG₁ : G₁.IsHermitian)
    (hΦ : ContDiff ℝ ∞ Φ) (hΦ0 : Φ 0 = 0) {K : ℝ} (hK0 : 0 ≤ K)
    (hK : ∀ x y, |x| ≤ 2 → |y| ≤ 2 → |Φ x - Φ y| ≤ K * |x - y|)
    {Φo Ψ : ℝ → ℝ} (hΦo : Continuous Φo) (hΨ : Continuous Ψ) (hsum : ∀ x, Φ x = Φo x + Ψ x)
    (hodd : ∀ x, Φo (-x) = -Φo x) (hΦp : ∀ x, 0 ≤ x → 0 ≤ Φo x)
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
    (hz : hg.deriv_periodic.lift ψ.2 ≤ 0)
    -- the boxes
    {w δ' δd : ι → ℝ} {c : ℝ → ι → ℝ} (hδd : ∀ i, 0 ≤ δd i)
    (hγd : ∀ i, Real.cos (δd i) < 1) (hδ' : ∀ i, δd i ≤ δ' i)
    (hγ : ∀ i, Real.cos (δ' i) < 1) (hw : ∀ i, 2 * δ' i ≤ w i)
    (hwπ : ∀ i, w i + 2 * δ' i ≤ Real.pi)
    {c₁ d₁ η ε ta tb tc Mb : ℝ} (hd : -1 < d₁) (hdc : d₁ ≤ c₁) (hc1 : c₁ ≤ 1)
    (hMb : 0 ≤ Mb)
    (hacc : ∀ t, 0 ≤ t → t ≤ ta → |∫ u in (0 : ℝ)..t, Ψ (-(2 * flatAlignD α β L Jd μ₀ μ₁ e₀ lod Nd
      * Real.sin ((latticeED Jd μ₁ kd - latticeED Jd μ₀ kd) * u)))| ≤ Mb)
    (hε0 : 0 ≤ ε)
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
    (hsmall : 2 * K * |hg.deriv_periodic.lift ψ.2| * ε * (tc - tb) ≤ 1 / 6)
    (h₁ : |hg.deriv_periodic.lift ψ.2| * (K * (2 * ε + η) * ta + Mb) < rep ψ.1)
    (h₂ : rep ψ.1 + |hg.deriv_periodic.lift ψ.2| * (K * (2 * ε + η) * ta + Mb) ≤ 1 / 6)
    (h₃ : 1 / 6 < rep ψ.1 + -hg.deriv_periodic.lift ψ.2
        / (latticeED Jd μ₁ kd - latticeED Jd μ₀ kd)
        * lawProfile Φo (2 * flatAlignD α β L Jd μ₀ μ₁ e₀ lod Nd) c₁
      - |hg.deriv_periodic.lift ψ.2| * (K * (2 * ε + η) * ta + Mb))
    (h₄ : rep ψ.1 + -hg.deriv_periodic.lift ψ.2
        / (latticeED Jd μ₁ kd - latticeED Jd μ₀ kd)
        * lawProfile Φo (2 * flatAlignD α β L Jd μ₀ μ₁ e₀ lod Nd) c₁
      + |hg.deriv_periodic.lift ψ.2| * (K * (2 * ε + η) * ta + Mb) ≤ 1 / 3)
    (h₅ : 1 / 3 < rep ψ.1 + -hg.deriv_periodic.lift ψ.2
        / (latticeED Jd μ₁ kd - latticeED Jd μ₀ kd)
        * lawProfile Φo (2 * flatAlignD α β L Jd μ₀ μ₁ e₀ lod Nd) d₁
      - |hg.deriv_periodic.lift ψ.2| * (K * (2 * ε + η) * ta + Mb))
    (h₆ : rep ψ.1 + -hg.deriv_periodic.lift ψ.2
        / (latticeED Jd μ₁ kd - latticeED Jd μ₀ kd)
        * lawProfile Φo (2 * flatAlignD α β L Jd μ₀ μ₁ e₀ lod Nd) (-1)
      + |hg.deriv_periodic.lift ψ.2| * (K * (2 * ε + η) * ta + Mb) ≤ 5 / 6) :
    ∀ t, tb ≤ t → t ≤ tc →
      ∃ N : ℕ, IsTickCount {x : EchoSigma (a * (b + 1) + b) | x.2 ∈ readyArc 2}
          {x : EchoSigma (a * (b + 1) + b) | x.2 ∈ displayArc}
          (fun t => coincLawFlow e₁ e₂ (latticeDiracHam (L := L) α β J μ)
            (deviceHamD (L := L) α β Jd μ₀ μ₁) G₁
            (gateOp (Prod.fst : (ι → ZMod L) × S → ι → ZMod L)
              (shiftedDeviceSiteD (S := S) x₀)
              (fun k k' => ¬ torusNear L w k k') (levelSwap ((ι → ZMod L) × S)))
            hΦ hf hg hc hcg t
            ((idxArenaEquiv (prodIdx e₁ e₂)
              (prodRay (Projectivization.mk ℂ _ hp)
                (Projectivization.mk ℂ _ (flatDevicePacketD_ne_zero (L := L) (J := Jd) h he hn
                  h0 (lt_of_lt_of_le h0 h01) lod hNd hNdL 0))), θ), ψ)) t N
        ∧ |(N : ℝ) * (2 * Real.pi) - (latticeED Jd μ₁ kd - latticeED Jd μ₀ kd) * ta|
            ≤ 2 * Real.pi
              * (6 * K * |hg.deriv_periodic.lift ψ.2| * (tb - ta) + 7 / 2) := by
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
  refine coincLawFlow_gated_oddPlus e₁ e₂ (Prod.fst : (ι → ZMod L) × S → ι → ZMod L)
    (shiftedDeviceSiteD (S := S) x₀) (fun k k' => ¬ torusNear L w k k')
    (latticeDiracHam_isHermitian (L := L) h J μ) (deviceHamD_isHermitian (L := L) h Jd μ₀ μ₁)
    hG₁ (fun s' q => abs_arenaObs_siteSel_mul_levelSwap_le
      (fun p : (ι → ZMod L) × S => p.1 + x₀) s' q)
    hΦ hΦ0 hK0 hK hΦo hΨ hsum hodd
    (α := 2 * flatAlignD α β L Jd μ₀ μ₁ e₀ lod Nd) (by linarith) (by linarith)
    (fun x hx _ => hΦp x hx) hf hg hc hcg (Projectivization.mk ℂ _ hp) _ hθ hψ hz
    hR hd hdc hc1 hMb hacc hη0 hε0
    hta hab hbc (fun u hu0 hua => ?_) (fun s hs0 hs => ?_) (fun s hbs hs => ?_) hsmall h₁ h₂
    h₃ h₄ h₅ h₆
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

/-! ### A law that is not odd, with zero mean at its amplitude -/

/-- **A law that is neither odd nor even, with zero mean at the amplitude `a`**: the reading
plus a sixteenth of `x² − (4/(3a²)) x⁴`. -/
def zmOddLaw (a x : ℝ) : ℝ := x + zmLaw a x / 16

theorem contDiff_zmOddLaw (a : ℝ) : ContDiff ℝ ∞ (zmOddLaw a) :=
  contDiff_id.add ((contDiff_zmLaw a).div_const 16)

theorem zmOddLaw_zero (a : ℝ) : zmOddLaw a 0 = 0 := by
  simp [zmOddLaw, zmLaw_zero]

/-- The law is not odd: `Φ (−a) + Φ a = −a²/24 ≠ 0`. -/
theorem zmOddLaw_not_odd {a : ℝ} (ha : a ≠ 0) : zmOddLaw a (-a) ≠ -zmOddLaw a a := by
  have e : zmLaw a a = -(a ^ 2 / 3) := by
    unfold zmLaw
    field_simp
    ring
  unfold zmOddLaw
  rw [zmLaw_neg, e]
  have : 0 < a ^ 2 := by positivity
  intro h
  linarith

/-- The law is not even: `Φ (−a) − Φ a = −2a ≠ 0`. -/
theorem zmOddLaw_not_even {a : ℝ} (ha : a ≠ 0) : zmOddLaw a (-a) ≠ zmOddLaw a a := by
  unfold zmOddLaw
  rw [zmLaw_neg]
  intro h
  exact ha (by linarith)

/-- ★ **The law has zero mean at its own amplitude.** -/
theorem lawMean_zmOddLaw {a : ℝ} (ha : a ≠ 0) : lawMean (zmOddLaw a) a = 0 := by
  have hc : Continuous fun x : ℝ => zmLaw a x / 16 := (contDiff_zmLaw a).continuous.div_const 16
  have h1 := lawMean_add_odd (Φ := fun x : ℝ => x) (Ψ := fun x : ℝ => zmLaw a x / 16)
    continuous_id (fun x => rfl) hc a
  have h2 : lawMean (fun x : ℝ => zmLaw a x / 16) a = lawMean (zmLaw a) a / 16 := by
    unfold lawMean lawPhase
    rw [intervalIntegral.integral_div]
    ring
  rw [h2, lawMean_zmLaw ha, zero_div] at h1
  exact h1

/-- The law is Lipschitz with constant `23/16` on `[−2, 2]`, for `a² ≥ 3.92`. -/
theorem zmOddLaw_lipschitz {a : ℝ} (ha : 392 / 100 ≤ a ^ 2) (x y : ℝ) (hx : |x| ≤ 2)
    (hy : |y| ≤ 2) : |zmOddLaw a x - zmOddLaw a y| ≤ 23 / 16 * |x - y| := by
  have ha0 : 0 < a ^ 2 := by linarith
  set cc : ℝ := 4 / (3 * a ^ 2) with hcc
  have hc0 : 0 ≤ cc := by positivity
  have hc1 : cc ≤ 11 / 32 := by
    rw [hcc, div_le_iff₀ (by positivity)]
    linarith
  have e : zmOddLaw a x - zmOddLaw a y
      = (1 + (x + y) * (1 - cc * (x ^ 2 + y ^ 2)) / 16) * (x - y) := by
    unfold zmOddLaw zmLaw
    rw [← hcc]
    ring
  have ax := abs_le.1 hx
  have ay := abs_le.1 hy
  have hq0 : 0 ≤ x ^ 2 + y ^ 2 := by positivity
  have hq8 : x ^ 2 + y ^ 2 ≤ 8 := by nlinarith [ax.1, ax.2, ay.1, ay.2]
  have hw : |1 - cc * (x ^ 2 + y ^ 2)| ≤ 7 / 4 := by
    have h1 : 0 ≤ cc * (x ^ 2 + y ^ 2) := mul_nonneg hc0 hq0
    have h2 : cc * (x ^ 2 + y ^ 2) ≤ 11 / 32 * 8 := mul_le_mul hc1 hq8 hq0 (by norm_num)
    rw [abs_le]
    constructor <;> linarith
  have hs : |x + y| ≤ 4 := by
    rw [abs_le]
    constructor <;> linarith [ax.1, ax.2, ay.1, ay.2]
  have hp : |(x + y) * (1 - cc * (x ^ 2 + y ^ 2))| ≤ 4 * (7 / 4) := by
    rw [abs_mul]
    exact mul_le_mul hs hw (abs_nonneg _) (by norm_num)
  have h1 : |1 + (x + y) * (1 - cc * (x ^ 2 + y ^ 2)) / 16| ≤ 23 / 16 := by
    have hp' := abs_le.1 hp
    rw [abs_le]
    constructor <;> linarith [hp'.1, hp'.2]
  rw [e, abs_mul]
  exact mul_le_mul_of_nonneg_right h1 (abs_nonneg _)

/-! ### The run, with values -/

section Instance

variable {L : ℕ} [NeZero L] {a b : ℕ}

set_option maxHeartbeats 8000000 in
/-- ★★★ **A moving clock read through a law that is not odd and has zero mean counts `4/5` of
the flow time.** The lattice, the messenger, the clock, the gate and the times of
`torus_moving_clock_instance`. The last pointer has the profile `(16/(10 Q)) · trainF`, starts
at `(1/12, 0)` and is coupled through `zmOddLaw a`, `a = 2 A₀` twice the alignment of the
clock's levels, to the gate "not within `π/20000` on every axis" times the level swap. At any
reading time within `5120 Q/20000` of the arrival at `5120 Q` the pointer has a tick count `N`
whose product with the rest tick `2π/(16/Q)` is within `22 Q` of `4096 Q = (4/5) · 5120 Q`. -/
theorem torus_zeroMean_clock_instance {Q : ℕ} (hL : L = 65536 * Q) (hQ : 10 ^ 40 ≤ Q)
    (e₁ : (Fin 3 → ZMod L) × (Fin 2 × Fin 2) ≃ Fin (a + 1))
    (e₂ : ((Fin 3 → ZMod L) × (Fin 2 × Fin 2)) × Fin 2 ≃ Fin (b + 1)) {t : ℝ}
    (ht1 : 5120 * (Q : ℝ) - 5120 * Q / 20000 ≤ t)
    (ht2 : t ≤ 5120 * (Q : ℝ) + 5120 * Q / 20000) :
    ∃ N : ℕ, IsTickCount {x : EchoSigma (a * (b + 1) + b) | x.2 ∈ readyArc 2}
        {x : EchoSigma (a * (b + 1) + b) | x.2 ∈ displayArc}
        (fun s => coincLawFlow e₁ e₂
          (latticeDiracHam (L := L) (fun i : Fin 3 => pauli 0 ⊗ₖ pauli i)
            (pauli 2 ⊗ₖ (1 : Matrix (Fin 2) (Fin 2) ℂ)) 2 fastMu)
          (deviceHamD (L := L) (fun i : Fin 3 => pauli 0 ⊗ₖ pauli i)
            (pauli 2 ⊗ₖ (1 : Matrix (Fin 2) (Fin 2) ℂ)) 2 movMu (movMu + 16 / (Q : ℝ))) 0
          (gateOp (Prod.fst : (Fin 3 → ZMod L) × (Fin 2 × Fin 2) → Fin 3 → ZMod L)
            (shiftedDeviceSiteD (S := Fin 2 × Fin 2) (movSite L Q))
            (fun k k' => ¬ torusNear L (fun _ => Real.pi / 20000) k k')
            (levelSwap ((Fin 3 → ZMod L) × (Fin 2 × Fin 2))))
          (contDiff_zmOddLaw (2 * flatAlignD
      (fun i : Fin 3 => pauli 0 ⊗ₖ pauli i)
      (pauli 2 ⊗ₖ (1 : Matrix (Fin 2) (Fin 2) ℂ)) L 2 movMu (movMu + 16 / (Q : ℝ)) chartSpinor
      (fastLo Q 0) (fun _ : Fin 3 => 10 ^ 20)))
          trainF_periodic (scaledTrainF_periodic (16 / (10 * (Q : ℝ)))) contDiff_trainF
          (contDiff_scaledTrainF (16 / (10 * (Q : ℝ)))) s
          ((idxArenaEquiv (prodIdx e₁ e₂)
            (prodRay (Projectivization.mk ℂ _ (fastPacket_ne_zero hQ hL 0))
              (Projectivization.mk ℂ _ (movDevice_ne_zero hQ hL))), arrivalFibre),
            ((((1 / 12 : ℝ) : CircleFibre)), (0 : AddCircle (1 : ℝ))))) t N
      ∧ |(N : ℝ) * (2 * Real.pi / (16 / (Q : ℝ))) - 4096 * Q| ≤ 22 * Q := by
  have hQr : (10 ^ 40 : ℝ) ≤ Q := by exact_mod_cast hQ
  have hQ0 : (0 : ℝ) < Q := by linarith [show (0 : ℝ) < 10 ^ 40 by positivity]
  have hLr : (L : ℝ) = 65536 * Q := by rw [hL, Nat.cast_mul]; norm_num
  have hπ := Real.pi_lt_d2
  have hπ1 := Real.pi_gt_d2
  have hπ0 := Real.pi_pos
  obtain ⟨hμlo, hμhi⟩ := movMu_bounds
  have hμ := movMu_pos
  -- the rest splitting and the profile
  have hΔ0 : (0 : ℝ) < 16 / (Q : ℝ) := by positivity
  have hΔQ : 16 / (Q : ℝ) * Q = 16 := by field_simp
  have hΔs : 16 / (Q : ℝ) ≤ 16 / 10 ^ 40 := div_le_div_of_nonneg_left (by norm_num)
    (by positivity) hQr
  have hΔ : 16 / (Q : ℝ) ≤ movMu / 10 ^ 9 := by
    have : (16 : ℝ) / 10 ^ 40 ≤ 1 / 1000 / 10 ^ 9 := by norm_num
    have h2 : (1 : ℝ) / 1000 / 10 ^ 9 ≤ movMu / 10 ^ 9 :=
      div_le_div_of_nonneg_right hμlo (by positivity)
    linarith
  have hg0 : (0 : ℝ) < 16 / (10 * (Q : ℝ)) := by positivity
  have hgΔ : 16 / (10 * (Q : ℝ)) = 16 / (Q : ℝ) / 10 := by
    field_simp
  obtain ⟨hRlo, hRhi⟩ := movRate_mem hΔ0 hΔ
  have hR : 0 < latticeED 2 (movMu + 16 / (Q : ℝ)) (fastMom 0)
      - latticeED 2 movMu (fastMom 0) := by linarith
  -- the lattice spacing in angle
  have hx0 : 0 < 2 * Real.pi / (L : ℝ) := by rw [hLr]; positivity
  have hxQ : 2 * Real.pi / (L : ℝ) * Q = Real.pi / 32768 := by
    rw [hLr]
    field_simp
    ring
  have hxs : 2 * Real.pi / (L : ℝ) ≤ 1 / 10 ^ 44 := by
    rw [le_div_iff₀ (by positivity)]
    have h5 := mul_le_mul_of_nonneg_left hQr hx0.le
    linarith
  -- the speeds
  have hvm := abs_le.1 abs_groupVelD_mess_sub_le
  have hvu := abs_le.1 abs_groupVelD_mov_sub_le
  -- cosines
  have hγ : Real.cos (Real.pi / 60000) < 1 := by
    have h1 := sq_div_four_le_one_sub_cos (δ := Real.pi / 60000)
      (by rw [abs_of_pos (by positivity)]; linarith)
    have h2 : 0 < (Real.pi / 60000) ^ 2 / 4 := by positivity
    linarith
  have hγd : Real.cos (Real.pi / 120000) < 1 := by
    have h1 := sq_div_four_le_one_sub_cos (δ := Real.pi / 120000)
      (by rw [abs_of_pos (by positivity)]; linarith)
    have h2 : 0 < (Real.pi / 120000) ^ 2 / 4 := by positivity
    linarith
  -- the windows
  have hwk := abs_angleZD_window_le (L := L) (fastLo Q 0) (fastMom 0) (fun l => by
    simp only [fastMom, fastLo]
    rw [hLr]
    push_cast
    field_simp
    ring) (10 ^ 16)
  have hwd := abs_angleZD_window_le (L := L) (fastLo Q 0) (fastMom 0) (fun l => by
    simp only [fastMom, fastLo]
    rw [hLr]
    push_cast
    field_simp
    ring) (10 ^ 20)
  -- the alignment
  obtain ⟨hAlo, hAhi⟩ := flatAlignD_mem (L := L) cliffordThree chartSpinor_fixed
    star_chartSpinor_dotProduct (J := 2) hμ (by linarith : movMu ≤ movMu + 16 / (Q : ℝ))
    (fastLo Q 0) (Nw := fun _ : Fin 3 => 10 ^ 20) (fun _ => by positivity) (fun _ => by
      have : 10 ^ 20 < 10 ^ 40 := by norm_num
      omega)
  have hA99 : 99 / 100 ≤ flatAlignD (fun i : Fin 3 => pauli 0 ⊗ₖ pauli i)
      (pauli 2 ⊗ₖ (1 : Matrix (Fin 2) (Fin 2) ℂ)) L 2 movMu (movMu + 16 / (Q : ℝ)) chartSpinor
      (fastLo Q 0) (fun _ : Fin 3 => 10 ^ 20) := by
    refine le_trans ?_ hAlo
    rw [add_sub_cancel_left]
    have h3 : 16 / (Q : ℝ) / movMu ≤ 1 / 10 ^ 9 := by
      rw [div_le_iff₀ hμ]
      linarith
    have h4 : 0 ≤ 16 / (Q : ℝ) / movMu := by positivity
    nlinarith
  -- the site of the clock
  have hsite0 : (movSite L Q 0).val = 8192 * Q := by
    have : movSite L Q 0 = ((8192 * Q : ℕ) : ZMod L) := by simp [movSite]
    rw [this]
    exact ZMod.val_natCast_of_lt (by omega)
  have hsite1 : (movSite L Q 1).val = 0 := by simp [movSite]
  have hsite2 : (movSite L Q 2).val = 0 := by simp [movSite]
  have harg0 : 2 * Real.pi * ((movSite L Q 0).val : ℝ) / L = Real.pi / 4 := by
    rw [hsite0, hLr]
    push_cast
    field_simp
    ring
  -- the times
  have hta0 : (0 : ℝ) ≤ 5120 * Q - 5120 * Q / 1500 := by linarith
  have htc7 : 5120 * (Q : ℝ) + 5120 * Q / 20000 ≤ 7000 * Q := by linarith
  -- the relative angle on the first axis, as a multiple of `x s`
  have hrel : ∀ s : ℝ, 2 * Real.pi / L * groupVelD 2 fastMu (fastMom 0) 0 * s
      - (2 * Real.pi / L * groupVelD 2 movMu (fastMom 0) 0 * s
        + 2 * Real.pi * ((movSite L Q 0).val : ℝ) / L)
      = (groupVelD 2 fastMu (fastMom 0) 0 - groupVelD 2 movMu (fastMom 0) 0)
        * (2 * Real.pi / L * s) - Real.pi / 4 := fun s => by
    rw [harg0]
    ring
  have hxs' : ∀ s : ℝ, 2 * Real.pi / (L : ℝ) * s = Real.pi / 32768 * (s / Q) := fun s => by
    rw [← hxQ]
    field_simp
  -- the profile's strength against the rate
  have hkq1 : 1249 / 10000
      ≤ - -(16 / (10 * (Q : ℝ))) / (latticeED 2 (movMu + 16 / (Q : ℝ)) (fastMom 0)
        - latticeED 2 movMu (fastMom 0)) := by
    rw [neg_neg, le_div_iff₀ hR, hgΔ]
    nlinarith
  have hkq2 : - -(16 / (10 * (Q : ℝ))) / (latticeED 2 (movMu + 16 / (Q : ℝ)) (fastMom 0)
        - latticeED 2 movMu (fastMom 0)) ≤ 1 / 8 := by
    rw [neg_neg, div_le_iff₀ hR, hgΔ]
    nlinarith
  have hkq0 : 0 ≤ - -(16 / (10 * (Q : ℝ))) / (latticeED 2 (movMu + 16 / (Q : ℝ)) (fastMom 0)
        - latticeED 2 movMu (fastMom 0)) := le_trans (by norm_num) hkq1
  -- the profile
  have hA0' : 0 ≤ flatAlignD
      (fun i : Fin 3 => pauli 0 ⊗ₖ pauli i)
      (pauli 2 ⊗ₖ (1 : Matrix (Fin 2) (Fin 2) ℂ)) L 2 movMu (movMu + 16 / (Q : ℝ)) chartSpinor
      (fastLo Q 0) (fun _ : Fin 3 => 10 ^ 20) := le_trans (by norm_num) hA99
  have hprof : ∀ c : ℝ, -1 ≤ c → c ≤ 1 →
      2 * (99 / 100) * (1 - c)
        ≤ lawProfile (fun x : ℝ => x) (2 * flatAlignD
      (fun i : Fin 3 => pauli 0 ⊗ₖ pauli i)
      (pauli 2 ⊗ₖ (1 : Matrix (Fin 2) (Fin 2) ℂ)) L 2 movMu (movMu + 16 / (Q : ℝ)) chartSpinor
      (fastLo Q 0) (fun _ : Fin 3 => 10 ^ 20)) (c)
      ∧ lawProfile (fun x : ℝ => x) (2 * flatAlignD
      (fun i : Fin 3 => pauli 0 ⊗ₖ pauli i)
      (pauli 2 ⊗ₖ (1 : Matrix (Fin 2) (Fin 2) ℂ)) L 2 movMu (movMu + 16 / (Q : ℝ)) chartSpinor
      (fastLo Q 0) (fun _ : Fin 3 => 10 ^ 20)) (c)
        ≤ 2 * (1 - c) := fun c h1 h2 => by
    rw [lawProfile_id _ h1 h2]
    have hc0 : 0 ≤ 1 - c := by linarith
    have q1 := mul_le_mul_of_nonneg_right hA99 hc0
    have q2 := mul_le_mul_of_nonneg_right hAhi hc0
    constructor <;> linarith
  obtain ⟨hPc1, hPc2⟩ := hprof (1 / 3) (by norm_num) (by norm_num)
  obtain ⟨hPd1, -⟩ := hprof (-1 / 2) (by norm_num) (by norm_num)
  obtain ⟨-, hPe2⟩ := hprof (-1) (by norm_num) (by norm_num)
  have m3 := mul_le_mul hkq1 hPc1 (by norm_num) hkq0
  have m4 := mul_le_mul hkq2 hPc2 (le_trans (by norm_num) hPc1) (by norm_num)
  have m5 := mul_le_mul hkq1 hPd1 (by norm_num) hkq0
  have m6 := mul_le_mul hkq2 hPe2 (le_trans (by norm_num) (hprof (-1) (by norm_num)
    (by norm_num)).1) (by norm_num)
  -- the law
  have haL : 392 / 100 ≤ (2 * flatAlignD
      (fun i : Fin 3 => pauli 0 ⊗ₖ pauli i)
      (pauli 2 ⊗ₖ (1 : Matrix (Fin 2) (Fin 2) ℂ)) L 2 movMu (movMu + 16 / (Q : ℝ)) chartSpinor
      (fastLo Q 0) (fun _ : Fin 3 => 10 ^ 20)) ^ 2 := by
    nlinarith [hA99]
  have ha0 : (2 * flatAlignD
      (fun i : Fin 3 => pauli 0 ⊗ₖ pauli i)
      (pauli 2 ⊗ₖ (1 : Matrix (Fin 2) (Fin 2) ℂ)) L 2 movMu (movMu + 16 / (Q : ℝ)) chartSpinor
      (fastLo Q 0) (fun _ : Fin 3 => 10 ^ 20)) ≠ 0 := ne_of_gt (by linarith)
  have hMb0 : 0 ≤ (2 * flatAlignD
      (fun i : Fin 3 => pauli 0 ⊗ₖ pauli i)
      (pauli 2 ⊗ₖ (1 : Matrix (Fin 2) (Fin 2) ℂ)) L 2 movMu (movMu + 16 / (Q : ℝ)) chartSpinor
      (fastLo Q 0) (fun _ : Fin 3 => 10 ^ 20)) ^ 2
      / (96 * (latticeED 2 (movMu + 16 / (Q : ℝ)) (fastMom 0)
        - latticeED 2 movMu (fastMom 0))) := div_nonneg (sq_nonneg _) (by linarith)
  have hacc : ∀ t : ℝ, |∫ u in (0 : ℝ)..t, (fun x : ℝ => zmLaw (2 * flatAlignD
      (fun i : Fin 3 => pauli 0 ⊗ₖ pauli i)
      (pauli 2 ⊗ₖ (1 : Matrix (Fin 2) (Fin 2) ℂ)) L 2 movMu (movMu + 16 / (Q : ℝ)) chartSpinor
      (fastLo Q 0) (fun _ : Fin 3 => 10 ^ 20)) x / 16)
        (-(2 * flatAlignD
      (fun i : Fin 3 => pauli 0 ⊗ₖ pauli i)
      (pauli 2 ⊗ₖ (1 : Matrix (Fin 2) (Fin 2) ℂ)) L 2 movMu (movMu + 16 / (Q : ℝ)) chartSpinor
      (fastLo Q 0) (fun _ : Fin 3 => 10 ^ 20)
          * Real.sin ((latticeED 2 (movMu + 16 / (Q : ℝ)) (fastMom 0)
        - latticeED 2 movMu (fastMom 0)) * u)))|
      ≤ (2 * flatAlignD
      (fun i : Fin 3 => pauli 0 ⊗ₖ pauli i)
      (pauli 2 ⊗ₖ (1 : Matrix (Fin 2) (Fin 2) ℂ)) L 2 movMu (movMu + 16 / (Q : ℝ)) chartSpinor
      (fastLo Q 0) (fun _ : Fin 3 => 10 ^ 20)) ^ 2
      / (96 * (latticeED 2 (movMu + 16 / (Q : ℝ)) (fastMom 0)
        - latticeED 2 movMu (fastMom 0))) := fun t => by
    have h := abs_integral_zmLaw_le ha0 hR t
    show |∫ u in (0 : ℝ)..t, zmLaw (2 * flatAlignD
      (fun i : Fin 3 => pauli 0 ⊗ₖ pauli i)
      (pauli 2 ⊗ₖ (1 : Matrix (Fin 2) (Fin 2) ℂ)) L 2 movMu (movMu + 16 / (Q : ℝ)) chartSpinor
      (fastLo Q 0) (fun _ : Fin 3 => 10 ^ 20))
        (-(2 * flatAlignD
      (fun i : Fin 3 => pauli 0 ⊗ₖ pauli i)
      (pauli 2 ⊗ₖ (1 : Matrix (Fin 2) (Fin 2) ℂ)) L 2 movMu (movMu + 16 / (Q : ℝ)) chartSpinor
      (fastLo Q 0) (fun _ : Fin 3 => 10 ^ 20)
          * Real.sin ((latticeED 2 (movMu + 16 / (Q : ℝ)) (fastMom 0)
        - latticeED 2 movMu (fastMom 0)) * u))) / 16| ≤ _
    rw [intervalIntegral.integral_div, abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 16),
      div_le_iff₀ (by norm_num)]
    refine h.trans (le_of_eq ?_)
    field_simp
    ring
  -- the reading's error
  have hδe : 16 / (10 * (Q : ℝ)) * (23 / 16 * (2 * (2 / 10 ^ 6) + 1 / 10 ^ 9)
        * (5120 * Q - 5120 * Q / 1500))
      = 16 / (Q : ℝ) * Q * (1 / 10 * (23 / 16) * (2 * (2 / 10 ^ 6) + 1 / 10 ^ 9)
        * (5120 * 1499 / 1500)) := by
    rw [hgΔ]
    ring
  have hgMb : 16 / (10 * (Q : ℝ)) * ((2 * flatAlignD
      (fun i : Fin 3 => pauli 0 ⊗ₖ pauli i)
      (pauli 2 ⊗ₖ (1 : Matrix (Fin 2) (Fin 2) ℂ)) L 2 movMu (movMu + 16 / (Q : ℝ)) chartSpinor
      (fastLo Q 0) (fun _ : Fin 3 => 10 ^ 20)) ^ 2
      / (96 * (latticeED 2 (movMu + 16 / (Q : ℝ)) (fastMom 0)
        - latticeED 2 movMu (fastMom 0)))) ≤ 1 / 192 := by
    have h4 : (2 * flatAlignD
      (fun i : Fin 3 => pauli 0 ⊗ₖ pauli i)
      (pauli 2 ⊗ₖ (1 : Matrix (Fin 2) (Fin 2) ℂ)) L 2 movMu (movMu + 16 / (Q : ℝ)) chartSpinor
      (fastLo Q 0) (fun _ : Fin 3 => 10 ^ 20)) ^ 2 ≤ 4 := by
      nlinarith [hA0', hAhi]
    have e : 16 / (10 * (Q : ℝ)) * ((2 * flatAlignD
      (fun i : Fin 3 => pauli 0 ⊗ₖ pauli i)
      (pauli 2 ⊗ₖ (1 : Matrix (Fin 2) (Fin 2) ℂ)) L 2 movMu (movMu + 16 / (Q : ℝ)) chartSpinor
      (fastLo Q 0) (fun _ : Fin 3 => 10 ^ 20)) ^ 2
        / (96 * (latticeED 2 (movMu + 16 / (Q : ℝ)) (fastMom 0)
        - latticeED 2 movMu (fastMom 0))))
        = - -(16 / (10 * (Q : ℝ))) / (latticeED 2 (movMu + 16 / (Q : ℝ)) (fastMom 0)
        - latticeED 2 movMu (fastMom 0))
          * ((2 * flatAlignD
      (fun i : Fin 3 => pauli 0 ⊗ₖ pauli i)
      (pauli 2 ⊗ₖ (1 : Matrix (Fin 2) (Fin 2) ℂ)) L 2 movMu (movMu + 16 / (Q : ℝ)) chartSpinor
      (fastLo Q 0) (fun _ : Fin 3 => 10 ^ 20)) ^ 2 / 96) := by
      field_simp
    rw [e]
    have := mul_le_mul hkq2 (div_le_div_of_nonneg_right h4 (by norm_num : (0 : ℝ) ≤ 96))
      (by positivity) (by norm_num)
    linarith
  have hδ : 16 / (10 * (Q : ℝ)) * (23 / 16 * (2 * (2 / 10 ^ 6) + 1 / 10 ^ 9)
        * (5120 * Q - 5120 * Q / 1500) + (2 * flatAlignD
      (fun i : Fin 3 => pauli 0 ⊗ₖ pauli i)
      (pauli 2 ⊗ₖ (1 : Matrix (Fin 2) (Fin 2) ℂ)) L 2 movMu (movMu + 16 / (Q : ℝ)) chartSpinor
      (fastLo Q 0) (fun _ : Fin 3 => 10 ^ 20)) ^ 2
      / (96 * (latticeED 2 (movMu + 16 / (Q : ℝ)) (fastMom 0)
        - latticeED 2 movMu (fastMom 0)))) ≤ 53 / 1000 := by
    rw [mul_add, hδe, hΔQ]
    linarith
  have hδ0 : 0 ≤ 16 / (10 * (Q : ℝ)) * (23 / 16 * (2 * (2 / 10 ^ 6) + 1 / 10 ^ 9)
        * (5120 * Q - 5120 * Q / 1500) + (2 * flatAlignD
      (fun i : Fin 3 => pauli 0 ⊗ₖ pauli i)
      (pauli 2 ⊗ₖ (1 : Matrix (Fin 2) (Fin 2) ℂ)) L 2 movMu (movMu + 16 / (Q : ℝ)) chartSpinor
      (fastLo Q 0) (fun _ : Fin 3 => 10 ^ 20)) ^ 2
      / (96 * (latticeED 2 (movMu + 16 / (Q : ℝ)) (fastMom 0)
        - latticeED 2 movMu (fastMom 0)))) :=
    mul_nonneg hg0.le (add_nonneg (mul_nonneg (by norm_num) hta0) hMb0)
  obtain ⟨N, hN, hb⟩ := torus_oddPlus_clock_reading e₁ e₂ cliffordThree chartSpinor_fixed
    star_chartSpinor_dotProduct (J := 2) (μ := fastMu) fastMu_pos (Jd := 2) (μ₀ := movMu)
    (μ₁ := movMu + 16 / (Q : ℝ)) hμ (by linarith) (G₁ := 0) Matrix.isHermitian_zero
    (contDiff_zmOddLaw _) (zmOddLaw_zero _) (K := 23 / 16) (by norm_num)
    (zmOddLaw_lipschitz haL) (Φo := fun x : ℝ => x)
    (Ψ := fun x : ℝ => zmLaw (2 * flatAlignD
      (fun i : Fin 3 => pauli 0 ⊗ₖ pauli i)
      (pauli 2 ⊗ₖ (1 : Matrix (Fin 2) (Fin 2) ℂ)) L 2 movMu (movMu + 16 / (Q : ℝ)) chartSpinor
      (fastLo Q 0) (fun _ : Fin 3 => 10 ^ 20)) x / 16) continuous_id
    ((contDiff_zmLaw _).continuous.div_const 16) (fun x => rfl) (fun x => rfl)
    (fun x hx => hx)
    trainF_periodic (scaledTrainF_periodic (16 / (10 * (Q : ℝ)))) contDiff_trainF
    (contDiff_scaledTrainF (16 / (10 * (Q : ℝ))))
    (fastLo Q 0) (Nw := fun _ => 10 ^ 16) (fun _ => by positivity)
    (fun _ => by
      have : 10 ^ 16 < 10 ^ 40 := by norm_num
      omega)
    (fastMom 0) (wk := fun _ => ((10 ^ 16 : ℕ) : ℝ) * (2 * Real.pi / L))
    (fun _ => by positivity) hwk (fastPacket_ne_zero hQ hL 0)
    (fastLo Q 0) (Nd := fun _ => 10 ^ 20) (fun _ => by positivity)
    (fun _ => by
      have : 10 ^ 20 < 10 ^ 40 := by norm_num
      omega)
    (fastMom 0) (wd := fun _ => ((10 ^ 20 : ℕ) : ℝ) * (2 * Real.pi / L))
    (fun _ => by positivity) hwd
    (wsum := 3 * (((10 ^ 20 : ℕ) : ℝ) * (2 * Real.pi / L)))
    (fun m hm => by
      rw [Fin.sum_univ_three]
      linarith [hwd m hm 0, hwd m hm 1, hwd m hm 2])
    (movSite L Q) hR
    (θ := arrivalFibre)
    (ψ := ((((1 / 12 : ℝ) : CircleFibre)), (0 : AddCircle (1 : ℝ))))
    trainF_lift_zero (scaledTrainF_lift_zero _)
    (by rw [scaledTrainF_deriv_lift_zero]; linarith)
    (w := fun _ => Real.pi / 20000) (δ' := fun _ => Real.pi / 60000)
    (δd := fun _ => Real.pi / 120000)
    (c := fun s i => 2 * Real.pi / L * groupVelD 2 movMu (fastMom 0) i * s)
    (fun _ => by positivity) (fun _ => hγd) (fun _ => by linarith) (fun _ => hγ)
    (fun _ => by linarith) (fun _ => by linarith)
    (c₁ := 1 / 3) (d₁ := -1 / 2) (η := 1 / 10 ^ 9) (ε := 2 / 10 ^ 6)
    (ta := 5120 * Q - 5120 * Q / 1500)
    (tb := 5120 * Q - 5120 * Q / 20000) (tc := 5120 * Q + 5120 * Q / 20000)
    (by norm_num) (by norm_num) (by norm_num) hMb0 (fun t _ _ => hacc t)
    (by norm_num)
    (by
      have a1 := flatTailD_fast_le hL hQ htc7
      have a2 := flatTailD_mov_le hL hQ (μ := movMu) hμlo htc7
      have a3 := flatTailD_mov_le hL hQ (μ := movMu + 16 / (Q : ℝ)) (by linarith) htc7
      linarith)
    hta0 (by linarith) (by linarith)
    (by
      rw [add_sub_cancel_left]
      have hc20 : ((10 ^ 20 : ℕ) : ℝ) = 10 ^ 20 := by norm_num
      have hμ2 : 1 ≤ 10 ^ 6 * movMu ^ 2 := by nlinarith
      have h1 : 4 * 2 ^ 2 * (16 / (Q : ℝ)) / movMu ^ 2 ≤ 16 * (16 / (Q : ℝ)) * 10 ^ 6 := by
        rw [div_le_iff₀ (pow_pos hμ 2)]
        calc 4 * 2 ^ 2 * (16 / (Q : ℝ)) = 16 * (16 / (Q : ℝ)) * 1 := by ring
          _ ≤ 16 * (16 / (Q : ℝ)) * (10 ^ 6 * movMu ^ 2) :=
              mul_le_mul_of_nonneg_left hμ2 (by positivity)
          _ = 16 * (16 / (Q : ℝ)) * 10 ^ 6 * movMu ^ 2 := by ring
      have h2 : 4 * 2 ^ 2 * (16 / (Q : ℝ)) / movMu ^ 2
            * (3 * (((10 ^ 20 : ℕ) : ℝ) * (2 * Real.pi / L)))
          ≤ 16 * (16 / (Q : ℝ)) * 10 ^ 6 * (3 * (10 ^ 20 * (1 / 10 ^ 44))) :=
        mul_le_mul h1 (by rw [hc20]; linarith) (by positivity) (by positivity)
      have h3 := mul_le_mul hAhi h2 (by positivity) zero_le_one
      have h4 : 2 * (5120 * (Q : ℝ) - 5120 * Q / 1500) ≤ 2 * (5120 * Q) := by linarith
      have h5 := mul_le_mul h4 h3 (mul_nonneg hA0' (by positivity)) (by positivity)
      refine h5.trans ?_
      have h6 : 2 * (5120 * (Q : ℝ)) * (1 * (16 * (16 / (Q : ℝ)) * 10 ^ 6
            * (3 * (10 ^ 20 * (1 / 10 ^ 44)))))
          = 16 / (Q : ℝ) * Q * (2 * 5120 * (16 * 10 ^ 6 * (3 * (10 ^ 20 * (1 / 10 ^ 44))))) := by
        ring
      rw [h6, hΔQ]
      norm_num)
    (fun s _ _ i => by
      simp only [sub_self, Real.cos_zero]
      exact Real.cos_le_one _)
    (fun s hs0 hs i => by
      have hd := abs_groupVelD_levels_sub_le hμ (by linarith : movMu ≤ movMu + 16 / (Q : ℝ))
        2 (fastMom 0) i
      rw [abs_two, add_sub_cancel_left] at hd
      have hd' : |groupVelD 2 (movMu + 16 / (Q : ℝ)) (fastMom 0) i
          - groupVelD 2 movMu (fastMom 0) i| ≤ 1 / 10 ^ 30 := by
        refine hd.trans ?_
        rw [div_le_iff₀ hμ]
        linarith
      have hxs1 : 2 * Real.pi / (L : ℝ) * s ≤ 1 := by
        rw [hxs' s]
        have : s / (Q : ℝ) ≤ 7000 := by
          rw [div_le_iff₀ hQ0]
          linarith
        nlinarith
      have hxs0 : 0 ≤ 2 * Real.pi / (L : ℝ) * s := mul_nonneg hx0.le hs0
      show Real.cos (Real.pi / 60000 - Real.pi / 120000)
        ≤ Real.cos (2 * Real.pi / L * groupVelD 2 (movMu + 16 / (Q : ℝ)) (fastMom 0) i * s
          - 2 * Real.pi / L * groupVelD 2 movMu (fastMom 0) i * s)
      rw [← Real.cos_abs (2 * Real.pi / L * groupVelD 2 (movMu + 16 / (Q : ℝ)) (fastMom 0) i * s
          - 2 * Real.pi / L * groupVelD 2 movMu (fastMom 0) i * s)]
      refine Real.cos_le_cos_of_nonneg_of_le_pi (abs_nonneg _) (by linarith) ?_
      rw [show 2 * Real.pi / L * groupVelD 2 (movMu + 16 / (Q : ℝ)) (fastMom 0) i * s
            - 2 * Real.pi / L * groupVelD 2 movMu (fastMom 0) i * s
          = 2 * Real.pi / L * s * (groupVelD 2 (movMu + 16 / (Q : ℝ)) (fastMom 0) i
            - groupVelD 2 movMu (fastMom 0) i) by ring, abs_mul, abs_of_nonneg hxs0]
      have h9 := mul_le_mul hxs1 hd' (abs_nonneg _) zero_le_one
      have h10 : (1 : ℝ) * (1 / 10 ^ 30) ≤ Real.pi / 60000 - Real.pi / 120000 := by
        have : (1 : ℝ) * (1 / 10 ^ 30) ≤ 3 / 120000 := by norm_num
        linarith
      linarith)
    (fun s hs0 hs => ⟨0, by
      have hr0 : 0 ≤ s / (Q : ℝ) := div_nonneg hs0 hQ0.le
      have hr1 : s / (Q : ℝ) ≤ 5120 * 1499 / 1500 := by
        rw [div_le_iff₀ hQ0]
        linarith
      have hb0 : 0 ≤ Real.pi / 32768 * (s / (Q : ℝ)) := by positivity
      have hb1 : Real.pi / 32768 * (s / (Q : ℝ)) ≤ Real.pi / 32768 * (5120 * 1499 / 1500) :=
        mul_le_mul_of_nonneg_left hr1 (by positivity)
      have hv0 : 0 ≤ groupVelD 2 fastMu (fastMom 0) 0 - groupVelD 2 movMu (fastMom 0) 0 := by
        linarith [hvm.1, hvu.2]
      have hv1 : groupVelD 2 fastMu (fastMom 0) 0 - groupVelD 2 movMu (fastMom 0) 0
          ≤ 8 / 5 + 151 / 10 ^ 7 := by linarith [hvm.2, hvu.1]
      have hp0 := mul_nonneg hv0 hb0
      have hp1 := mul_le_mul hv1 hb1 hb0 (by norm_num)
      have hp2 : (8 / 5 + 151 / 10 ^ 7) * (Real.pi / 32768 * (5120 * 1499 / 1500))
          ≤ Real.pi / 4 - Real.pi / 11000 := by
        have e : (8 / 5 + 151 / 10 ^ 7) * (Real.pi / 32768 * (5120 * 1499 / 1500))
            = Real.pi * ((8 / 5 + 151 / 10 ^ 7) * (5120 * 1499 / 1500) / 32768) := by ring
        have e2 : Real.pi / 4 - Real.pi / 11000 = Real.pi * (1 / 4 - 1 / 11000) := by ring
        rw [e, e2]
        exact mul_le_mul_of_nonneg_left (by norm_num) hπ0.le
      show Real.cos (2 * Real.pi / L * groupVelD 2 fastMu (fastMom 0) 0 * s
          - (2 * Real.pi / L * groupVelD 2 movMu (fastMom 0) 0 * s
            + 2 * Real.pi * ((movSite L Q 0).val : ℝ) / L))
        < Real.cos (Real.pi / 20000 + 2 * (Real.pi / 60000))
      rw [hrel s, hxs' s, ← Real.cos_abs
        ((groupVelD 2 fastMu (fastMom 0) 0 - groupVelD 2 movMu (fastMom 0) 0)
          * (Real.pi / 32768 * (s / (Q : ℝ))) - Real.pi / 4),
        abs_of_nonpos (by linarith)]
      exact Real.cos_lt_cos_of_nonneg_of_le_pi (by positivity) (by linarith) (by linarith)⟩)
    (fun s hbs hs i => by
      by_cases hi : i = 0
      · subst hi
        have hr0 : 5120 * (1 - 1 / 20000) ≤ s / (Q : ℝ) := by
          rw [le_div_iff₀ hQ0]
          linarith
        have hr1 : s / (Q : ℝ) ≤ 5120 * (1 + 1 / 20000) := by
          rw [div_le_iff₀ hQ0]
          linarith
        have hb0 : Real.pi / 32768 * (5120 * (1 - 1 / 20000))
            ≤ Real.pi / 32768 * (s / (Q : ℝ)) :=
          mul_le_mul_of_nonneg_left hr0 (by positivity)
        have hb1 : Real.pi / 32768 * (s / (Q : ℝ))
            ≤ Real.pi / 32768 * (5120 * (1 + 1 / 20000)) :=
          mul_le_mul_of_nonneg_left hr1 (by positivity)
        have hbpos : 0 ≤ Real.pi / 32768 * (s / (Q : ℝ)) :=
          le_trans (by positivity) hb0
        have hv0 : 8 / 5 - 151 / 10 ^ 7
            ≤ groupVelD 2 fastMu (fastMom 0) 0 - groupVelD 2 movMu (fastMom 0) 0 := by
          linarith [hvm.1, hvu.2]
        have hv1 : groupVelD 2 fastMu (fastMom 0) 0 - groupVelD 2 movMu (fastMom 0) 0
            ≤ 8 / 5 + 151 / 10 ^ 7 := by linarith [hvm.2, hvu.1]
        have hp0 := mul_le_mul hv0 hb0 (by positivity) (by linarith)
        have hp1 := mul_le_mul hv1 hb1 hbpos (by norm_num)
        have hq0 : Real.pi / 4 - Real.pi / 60000
            ≤ (8 / 5 - 151 / 10 ^ 7) * (Real.pi / 32768 * (5120 * (1 - 1 / 20000))) := by
          have e : (8 / 5 - 151 / 10 ^ 7) * (Real.pi / 32768 * (5120 * (1 - 1 / 20000)))
              = Real.pi * ((8 / 5 - 151 / 10 ^ 7) * (5120 * (1 - 1 / 20000)) / 32768) := by
            ring
          have e2 : Real.pi / 4 - Real.pi / 60000 = Real.pi * (1 / 4 - 1 / 60000) := by ring
          rw [e, e2]
          exact mul_le_mul_of_nonneg_left (by norm_num) hπ0.le
        have hq1 : (8 / 5 + 151 / 10 ^ 7) * (Real.pi / 32768 * (5120 * (1 + 1 / 20000)))
            ≤ Real.pi / 4 + Real.pi / 60000 := by
          have e : (8 / 5 + 151 / 10 ^ 7) * (Real.pi / 32768 * (5120 * (1 + 1 / 20000)))
              = Real.pi * ((8 / 5 + 151 / 10 ^ 7) * (5120 * (1 + 1 / 20000)) / 32768) := by
            ring
          have e2 : Real.pi / 4 + Real.pi / 60000 = Real.pi * (1 / 4 + 1 / 60000) := by ring
          rw [e, e2]
          exact mul_le_mul_of_nonneg_left (by norm_num) hπ0.le
        show Real.cos (Real.pi / 20000 - 2 * (Real.pi / 60000))
          ≤ Real.cos (2 * Real.pi / L * groupVelD 2 fastMu (fastMom 0) 0 * s
            - (2 * Real.pi / L * groupVelD 2 movMu (fastMom 0) 0 * s
              + 2 * Real.pi * ((movSite L Q 0).val : ℝ) / L))
        rw [hrel s, hxs' s, ← Real.cos_abs
          ((groupVelD 2 fastMu (fastMom 0) 0 - groupVelD 2 movMu (fastMom 0) 0)
            * (Real.pi / 32768 * (s / (Q : ℝ))) - Real.pi / 4)]
        refine Real.cos_le_cos_of_nonneg_of_le_pi (abs_nonneg _) (by linarith) ?_
        rw [abs_le]
        constructor <;> linarith
      · have hval : (movSite L Q i).val = 0 := by simp [movSite, hi]
        show Real.cos (Real.pi / 20000 - 2 * (Real.pi / 60000))
          ≤ Real.cos (2 * Real.pi / L * groupVelD 2 fastMu (fastMom 0) i * s
            - (2 * Real.pi / L * groupVelD 2 movMu (fastMom 0) i * s
              + 2 * Real.pi * ((movSite L Q i).val : ℝ) / L))
        rw [groupVelD_fastMom_zero_of_ne _ _ hi, groupVelD_fastMom_zero_of_ne _ _ hi, hval]
        simp only [Nat.cast_zero, mul_zero, zero_mul, zero_div, add_zero, sub_self,
          Real.cos_zero]
        exact Real.cos_le_one _)
    (by
      rw [scaledTrainF_deriv_lift_zero, abs_neg, abs_of_pos hg0]
      have e : 2 * (23 / 16) * (16 / (10 * (Q : ℝ))) * (2 / 10 ^ 6)
            * (5120 * Q + 5120 * Q / 20000 - (5120 * Q - 5120 * Q / 20000))
          = 16 / (Q : ℝ) * Q * (2 * (23 / 16) / 10 * (2 / 10 ^ 6) * (2 * 5120 / 20000)) := by
        rw [hgΔ]
        ring
      rw [e, hΔQ]
      norm_num)
    (by
      rw [scaledTrainF_deriv_lift_zero, abs_neg, abs_of_pos hg0,
        rep_coe_of_mem_Ioc ⟨by norm_num, by norm_num⟩]
      linarith [hδ, hδ0])
    (by
      rw [scaledTrainF_deriv_lift_zero, abs_neg, abs_of_pos hg0,
        rep_coe_of_mem_Ioc ⟨by norm_num, by norm_num⟩]
      linarith [hδ, hδ0])
    (by
      rw [scaledTrainF_deriv_lift_zero, abs_neg, abs_of_pos hg0,
        rep_coe_of_mem_Ioc ⟨by norm_num, by norm_num⟩]
      linarith [m3, hδ, hδ0])
    (by
      rw [scaledTrainF_deriv_lift_zero, abs_neg, abs_of_pos hg0,
        rep_coe_of_mem_Ioc ⟨by norm_num, by norm_num⟩]
      linarith [m4, hδ, hδ0])
    (by
      rw [scaledTrainF_deriv_lift_zero, abs_neg, abs_of_pos hg0,
        rep_coe_of_mem_Ioc ⟨by norm_num, by norm_num⟩]
      linarith [m5, hδ, hδ0])
    (by
      rw [scaledTrainF_deriv_lift_zero, abs_neg, abs_of_pos hg0,
        rep_coe_of_mem_Ioc ⟨by norm_num, by norm_num⟩]
      linarith [m6, hδ, hδ0])
    t ht1 ht2
  refine ⟨N, hN, ?_⟩
  rw [scaledTrainF_deriv_lift_zero, abs_neg, abs_of_pos hg0] at hb
  have hΔta : 16 / (Q : ℝ) * (5120 * Q - 5120 * Q / 1500)
      = 16 / (Q : ℝ) * Q * (5120 * 1499 / 1500) := by ring
  rw [hΔQ] at hΔta
  have hRt0 := mul_le_mul_of_nonneg_right hRlo hta0
  have hRt1 := mul_le_mul_of_nonneg_right hRhi hta0
  rw [mul_assoc, hΔta] at hRt0 hRt1
  have hbnd : 2 * Real.pi * (6 * (23 / 16) * (16 / (10 * (Q : ℝ)))
        * (5120 * Q - 5120 * Q / 20000 - (5120 * Q - 5120 * Q / 1500)) + 7 / 2) ≤ 297 := by
    have e : 6 * (23 / 16) * (16 / (10 * (Q : ℝ)))
          * (5120 * Q - 5120 * Q / 20000 - (5120 * Q - 5120 * Q / 1500))
        = 16 / (Q : ℝ) * Q * (6 * (23 / 16) / 10 * 5120 * (1 / 1500 - 1 / 20000)) := by
      rw [hgΔ]
      ring
    rw [e, hΔQ]
    nlinarith
  have hb2 := abs_le.1 (hb.trans hbnd)
  have e : (N : ℝ) * (2 * Real.pi / (16 / (Q : ℝ))) - 4096 * Q
      = ((N : ℝ) * (2 * Real.pi) - 65536) * (Q / 16) := by
    field_simp
    ring
  rw [e, abs_mul, abs_of_pos (by positivity : (0 : ℝ) < Q / 16)]
  have h341 : |(N : ℝ) * (2 * Real.pi) - 65536| ≤ 341 := by
    rw [abs_le]
    constructor <;> nlinarith [hb2.1, hb2.2, hRt0, hRt1]
  nlinarith [mul_le_mul_of_nonneg_right h341 (by positivity : (0 : ℝ) ≤ Q / 16)]

end Instance

end CSD.RecordLayer

end
