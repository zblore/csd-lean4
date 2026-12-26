/-
Copyright (c) 2026 Zayn Blore. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zayn Blore
-/
module

public import CsdLean4.RecordLayer.ZeroMeanClock

/-!
# An even law of zero mean, strongly coupled: a tick every half period, and what it needs

**Category:** 7-SigmaLayer (the record layer). BACKLOG #447, RS10, tasks 4, 5 and 8, owed item
(e) of block (24); obligation UO-18's rate-law comparison. No new assumption.

`zmLaw a x = x² − 4x⁴/(3a²)` (UD-438) is even and has zero mean at the amplitude `a`. Weakly
coupled it gives no tick. Its accumulation along the swing is `(a²/12) sin 2φ (1 − cos 2φ)`,
`φ` the levels' phase: it returns to `0` every half period and goes to `−a²/12` and `+a²/12` in
between. So a pointer coupled strongly enough, started between the two arcs, passes from the
ready arc to the displayed arc once in every half period of the levels.

* ★ `lawPhase_zmLaw_double` — the accumulation as a function of the doubled phase;
  `lawPhase_zmLaw_rest`, `lawPhase_zmLaw_disp` — its values `∓a²/12` at the phases
  `3π/4 + iπ` and `5π/4 + iπ`;
* `zmLaw_lipschitz` — the law is Lipschitz with constant `7` on `[−2, 2]` for `a² ≥ 3.92`;
* ★★★ `hasTicks_even_zeroMean` — **a pointer whose displacement is within `δ` of
  `κ ∫₀ᵗ zmLaw a (a sin R s) ds`, with `B = (κ/R) a²/12` and
  `δ < r₀ − B`, `r₀ − B + δ ≤ 1/6`, `1/3 < r₀ + B − δ`, `r₀ + B + δ ≤ 5/6`, has `n` ticks once
  the phase has reached `(n + 1/4) π`: one in every half period of the levels, and any count is
  at least `n`**;
* ★★★ `coincLawFlow_even_zeroMean_ticks` — **the gated pointer of `coincLawFlow` coupled
  through `zmLaw` at the clock's amplitude, while the gate is open: the same, with
  `δ = |z| K (2ε + η) T`.**

## Exact scope

* **A lower bound on the count.** `n` ticks are exhibited; that there are no more is not
  proved. The clock would read the levels' phase at twice the rate of the linear coupling's
  clock, a calibration and not another time, if the count is exact.
* **The condition is on the error against the swing**: `2B − 2δ > 1/6` and `δ ≤ 1/12`, so
  `δ < B − 1/12`. For the lattice run of UD-329, `δ/B = 12 K (2ε + η) t_a R / a²`, which with
  `K = 7`, `ε = 2/10⁶`, `t_a = 5117 Q`, `R = 12.8/Q`, `a = 2` is about `5.5`. **The present
  packets do not meet it: no run with values is given, and the missing condition is a tail
  weight about six times smaller, or a run six times shorter.** The run's length is fixed by
  the distance the messenger travels; the tails by the windows' sizes.
* **The start is between the arcs** (`B + δ < r₀`), not in the ready arc.
* **Zero mean at one amplitude**: the law depends on `a`.
* The gated theorem holds up to a time `T` while the gate is open; the fibres where both
  profiles vanish; a product ray; flow times (UA-7).

References: `specs/future-work.md` (records to spacetime); `specs/BACKLOG.md` #447, #444;
`specs/unified-record-spacetime-plan.md` (UA-5, UA-12, UO-18, UD-329, UD-362, UD-429, UD-438,
UD-445, UD-453); `RecordLayer/ZeroMeanLaw.lean` (`zmLaw`, `lawPhase_zmLaw`,
`coincLawFlow_bounded_law_no_ticks`); `RecordLayer/UnifiedOddRateLaw.lean`
(`integral_law_sin`, `lawPhase`); `RecordLayer/ResponseLawDrift.lean`
(`abs_integral_law_sub_le`); `RecordLayer/UnifiedLawGate.lean` (`coincLawFlow_prodRay`,
`coincLawShift`).
-/

@[expose] public section

noncomputable section

open CSD.CV CSD.LF4 Projectivization Matrix.UnitaryGroup MeasureTheory NormedSpace Set
open scoped Manifold ContDiff Matrix Matrix.Norms.L2Operator LinearAlgebra.Projectivization
open scoped Topology Kronecker RealInnerProductSpace

namespace CSD.RecordLayer

/-! ### The accumulation of the even law at the quarter phases -/

/-- ★ **The accumulation as a function of the doubled phase**:
`(a²/12) sin 2φ (1 − cos 2φ)`. -/
theorem lawPhase_zmLaw_double {a : ℝ} (ha : a ≠ 0) (φ : ℝ) :
    lawPhase (zmLaw a) a φ = a ^ 2 / 12 * (Real.sin (2 * φ) * (1 - Real.cos (2 * φ))) := by
  rw [lawPhase_zmLaw ha, Real.sin_sq_eq_half_sub]
  ring

theorem lawPhase_zmLaw_rest {a : ℝ} (ha : a ≠ 0) (i : ℕ) :
    lawPhase (zmLaw a) a (3 * Real.pi / 4 + i * Real.pi) = -(a ^ 2 / 12) := by
  have e : 2 * (3 * Real.pi / 4 + i * Real.pi) = Real.pi / 2 + Real.pi + i * (2 * Real.pi) := by
    ring
  rw [lawPhase_zmLaw_double ha, e, Real.sin_add_nat_mul_two_pi, Real.cos_add_nat_mul_two_pi,
    Real.sin_add_pi, Real.cos_add_pi, Real.sin_pi_div_two, Real.cos_pi_div_two]
  ring

theorem lawPhase_zmLaw_disp {a : ℝ} (ha : a ≠ 0) (i : ℕ) :
    lawPhase (zmLaw a) a (5 * Real.pi / 4 + i * Real.pi) = a ^ 2 / 12 := by
  have e : 2 * (5 * Real.pi / 4 + i * Real.pi)
      = Real.pi / 2 + ((i + 1 : ℕ) : ℝ) * (2 * Real.pi) := by
    push_cast
    ring
  rw [lawPhase_zmLaw_double ha, e, Real.sin_add_nat_mul_two_pi, Real.cos_add_nat_mul_two_pi,
    Real.sin_pi_div_two, Real.cos_pi_div_two]
  ring

/-- The law is Lipschitz with constant `7` on `[−2, 2]`, for `a² ≥ 3.92`. -/
theorem zmLaw_lipschitz {a : ℝ} (ha : 392 / 100 ≤ a ^ 2) (x y : ℝ) (hx : |x| ≤ 2)
    (hy : |y| ≤ 2) : |zmLaw a x - zmLaw a y| ≤ 7 * |x - y| := by
  have ha0 : 0 < a ^ 2 := by linarith
  set cc : ℝ := 4 / (3 * a ^ 2) with hcc
  have hc0 : 0 ≤ cc := by positivity
  have hc1 : cc ≤ 11 / 32 := by
    rw [hcc, div_le_iff₀ (by positivity)]
    linarith
  have e : zmLaw a x - zmLaw a y = (x + y) * (1 - cc * (x ^ 2 + y ^ 2)) * (x - y) := by
    unfold zmLaw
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
  have hp : |(x + y) * (1 - cc * (x ^ 2 + y ^ 2))| ≤ 7 := by
    rw [abs_mul]
    calc |x + y| * |1 - cc * (x ^ 2 + y ^ 2)| ≤ 4 * (7 / 4) :=
          mul_le_mul hs hw (abs_nonneg _) (by norm_num)
      _ = 7 := by norm_num
  rw [e, abs_mul]
  exact mul_le_mul_of_nonneg_right hp (abs_nonneg _)

/-! ### A pointer that follows the even law's accumulation -/

section Pointer

variable {Y : Type*} {γ : ℝ → Y × KTorus} {q : KTorus}

/-- ★★★ **A pointer coupled through the even law of zero mean ticks once in every half period
of the levels.** A pointer whose displacement `D` is within `δ` of
`κ ∫₀ᵗ zmLaw a (a sin R s) ds` up to `T`, with `B = (κ/R) a²/12` and a start `r₀` such that
`δ < r₀ − B`, `r₀ − B + δ ≤ 1/6`, `1/3 < r₀ + B − δ` and `r₀ + B + δ ≤ 5/6`: once the phase
`R T` has reached `(n + 1/4) π` the history has `n` ticks, and any tick count at `T` is at
least `n`. -/
theorem hasTicks_even_zeroMean {D : ℝ → ℝ} {a κ R δ T : ℝ} (ha : a ≠ 0) (hR : 0 < R)
    (hγ : ∀ t, 0 ≤ t → t ≤ T → (γ t).2 = pshift (D t) q)
    (hD : ∀ t, 0 ≤ t → t ≤ T →
      |D t - κ * ∫ s in (0 : ℝ)..t, zmLaw a (a * Real.sin (R * s))| ≤ δ)
    (h₁ : δ < rep q.1 - κ / R * (a ^ 2 / 12))
    (h₂ : rep q.1 - κ / R * (a ^ 2 / 12) + δ ≤ 1 / 6)
    (h₃ : 1 / 3 < rep q.1 + κ / R * (a ^ 2 / 12) - δ)
    (h₄ : rep q.1 + κ / R * (a ^ 2 / 12) + δ ≤ 5 / 6) {n : ℕ}
    (hn : ((n : ℝ) + 1 / 4) * Real.pi ≤ R * T) :
    HasTicks {x : Y × KTorus | x.2 ∈ readyArc 2} {x : Y × KTorus | x.2 ∈ displayArc} γ T n
      ∧ ∀ N : ℕ, IsTickCount {x : Y × KTorus | x.2 ∈ readyArc 2}
          {x : Y × KTorus | x.2 ∈ displayArc} γ T N → n ≤ N := by
  have hπ := Real.pi_pos
  have hval : ∀ (φ : ℝ), κ * ∫ s in (0 : ℝ)..φ / R, zmLaw a (a * Real.sin (R * s))
      = κ / R * lawPhase (zmLaw a) a φ := fun φ => by
    rw [integral_law_sin (zmLaw a) a hR.ne', mul_div_cancel₀ _ hR.ne']
    ring
  have hle : ∀ (i : ℕ), i < n → (5 * Real.pi / 4 + i * Real.pi) / R ≤ T := fun i hi => by
    rw [div_le_iff₀ hR]
    have hin : (i : ℝ) + 1 ≤ n := by exact_mod_cast hi
    have := mul_le_mul_of_nonneg_right hin hπ.le
    nlinarith
  have hticks : HasTicks {x : Y × KTorus | x.2 ∈ readyArc 2}
      {x : Y × KTorus | x.2 ∈ displayArc} γ T n := by
    refine ⟨fun i => (3 * Real.pi / 4 + i * Real.pi) / R,
      fun i => (5 * Real.pi / 4 + i * Real.pi) / R, fun i hi => ?_, fun i _ => ?_⟩
    · have ha0 : (0 : ℝ) ≤ (3 * Real.pi / 4 + i * Real.pi) / R := by positivity
      have hab : (3 * Real.pi / 4 + i * Real.pi) / R < (5 * Real.pi / 4 + i * Real.pi) / R :=
        div_lt_div_of_pos_right (by linarith) hR
      have hb := hle i hi
      refine ⟨ha0, hab, hb, ?_, ?_⟩
      · show (γ _).2 ∈ readyArc 2
        have hd := abs_le.1 (hD _ ha0 (hab.le.trans hb))
        rw [hval, lawPhase_zmLaw_rest ha] at hd
        rw [hγ _ ha0 (hab.le.trans hb), pshift_mem_readyArc_iff (by linarith) (by linarith)]
        linarith
      · show (γ _).2 ∈ displayArc
        have hd := abs_le.1 (hD _ (ha0.trans hab.le) hb)
        rw [hval, lawPhase_zmLaw_disp ha] at hd
        rw [hγ _ (ha0.trans hab.le) hb,
          pshift_mem_displayArc_iff (by linarith) (by linarith)]
        linarith
    · show (5 * Real.pi / 4 + i * Real.pi) / R
        < (3 * Real.pi / 4 + ((i + 1 : ℕ) : ℝ) * Real.pi) / R
      rw [div_lt_div_iff_of_pos_right hR]
      push_cast
      linarith
  refine ⟨hticks, fun N hN => ?_⟩
  by_contra hlt
  rw [not_le] at hlt
  exact hN.2 (hticks.mono_count (by omega))

end Pointer

/-! ### The gated pointer of the composite carrier -/

section Reading

variable {ι κ S : Type*} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ] [Fintype S]
  [DecidableEq S] {a b : ℕ} (e₁ : ι ≃ Fin (a + 1)) (e₂ : κ ≃ Fin (b + 1)) {f h : ℝ → ℝ}
  (σ : ι → S) (τ : κ → S) (r : S → S → Prop) [DecidableRel r]
  {A₀ : Matrix ι ι ℂ} {C₀ : Matrix κ κ ℂ} {G₁ : Matrix (ι × κ) (ι × κ) ℂ} {Y : Matrix κ κ ℂ}

/-- ★★★ **The gated pointer coupled through the even law of zero mean ticks once in every half
period, while the gate is open.** For `coincLawFlow` with its last pointer coupled to
`gateOp r Y` through `zmLaw am`, Lipschitz with constant `K` on `[−2, 2]`, from a product ray on
a fibre where both profiles vanish, `z` the derivative of the last pointer's profile. Suppose
that up to `T` the two carriers have weight at most `ε` outside the relation and the clock's
own reading `−2⟨Y⟩` is within `η` of `−am sin(R u)`, `0 < am ≤ 2`. With
`B = (z/R) am²/12` and `δ = |z| K (2ε + η) T`, under the four conditions of
`hasTicks_even_zeroMean` on the start, the pointer has `n` ticks once `R T ≥ (n + 1/4) π`, and
any tick count at `T` is at least `n`. -/
theorem coincLawFlow_even_zeroMean_ticks (hA : A₀.IsHermitian) (hC : C₀.IsHermitian)
    (hG₁ : G₁.IsHermitian)
    (hY : ∀ s' (q : GenArena κ), |arenaObs (siteSel τ s' * Y) q| ≤ arenaObs (siteSel τ s') q)
    {am K : ℝ} (ham0 : 0 < am) (ham2 : am ≤ 2) (hK0 : 0 ≤ K)
    (hK : ∀ x y, |x| ≤ 2 → |y| ≤ 2 → |zmLaw am x - zmLaw am y| ≤ K * |x - y|)
    (hf : Function.Periodic f 1) (hh : Function.Periodic h 1) (hc : ContDiff ℝ ∞ f)
    (hch : ContDiff ℝ ∞ h) (p : GenArena ι) (q : GenArena κ) {θ ψ : KTorus}
    (hθ : hf.lift θ.2 = 0) (hψ : hh.lift ψ.2 = 0)
    {R η ε T : ℝ} (hR : 0 < R) (hη : 0 ≤ η) (hε : 0 ≤ ε)
    (hclock : ∀ u, 0 ≤ u → u ≤ T →
      |-2 * arenaObs Y (arenaKick (idxFreeU hC u) q) - -(am * Real.sin (R * u))| ≤ η)
    (hopen : ∀ s, 0 ≤ s → s ≤ T →
      arenaObs (coincProj σ τ fun x y => ¬ r x y)
        (prodRay (arenaKick (idxFreeU hA s) p) (arenaKick (idxFreeU hC s) q)) ≤ ε)
    (h₁ : |hh.deriv_periodic.lift ψ.2| * K * (2 * ε + η) * T
      < rep ψ.1 - hh.deriv_periodic.lift ψ.2 / R * (am ^ 2 / 12))
    (h₂ : rep ψ.1 - hh.deriv_periodic.lift ψ.2 / R * (am ^ 2 / 12)
      + |hh.deriv_periodic.lift ψ.2| * K * (2 * ε + η) * T ≤ 1 / 6)
    (h₃ : 1 / 3 < rep ψ.1 + hh.deriv_periodic.lift ψ.2 / R * (am ^ 2 / 12)
      - |hh.deriv_periodic.lift ψ.2| * K * (2 * ε + η) * T)
    (h₄ : rep ψ.1 + hh.deriv_periodic.lift ψ.2 / R * (am ^ 2 / 12)
      + |hh.deriv_periodic.lift ψ.2| * K * (2 * ε + η) * T ≤ 5 / 6) {n : ℕ}
    (hn : ((n : ℝ) + 1 / 4) * Real.pi ≤ R * T) :
    HasTicks {x : EchoSigma (a * (b + 1) + b) | x.2 ∈ readyArc 2}
        {x : EchoSigma (a * (b + 1) + b) | x.2 ∈ displayArc}
        (fun t => coincLawFlow e₁ e₂ A₀ C₀ G₁ (gateOp σ τ r Y) (contDiff_zmLaw am) hf hh hc
          hch t ((idxArenaEquiv (prodIdx e₁ e₂) (prodRay p q), θ), ψ)) T n
      ∧ ∀ N : ℕ, IsTickCount {x : EchoSigma (a * (b + 1) + b) | x.2 ∈ readyArc 2}
          {x : EchoSigma (a * (b + 1) + b) | x.2 ∈ displayArc}
          (fun t => coincLawFlow e₁ e₂ A₀ C₀ G₁ (gateOp σ τ r Y) (contDiff_zmLaw am) hf hh hc
            hch t ((idxArenaEquiv (prodIdx e₁ e₂) (prodRay p q), θ), ψ)) T N → n ≤ N := by
  set z := hh.deriv_periodic.lift ψ.2 with hzdef
  have hz0 : 0 ≤ |z| := abs_nonneg z
  have hΦc : Continuous (zmLaw am) := (contDiff_zmLaw am).continuous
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
  have hD : ∀ t, coincLawShift hA hC (zmLaw am) (gateOp σ τ r Y) z p q t
      = z * ∫ u in (0 : ℝ)..t, zmLaw am (ρ u) := fun t => rfl
  refine hasTicks_even_zeroMean (Y := KSigma (a * (b + 1) + b + 1))
    (D := fun t => coincLawShift hA hC (zmLaw am) (gateOp σ τ r Y) z p q t)
    (δ := |z| * K * (2 * ε + η) * T) ham0.ne' hR
    (fun t _ _ => by
      rw [coincLawFlow_prodRay e₁ e₂ hA hC hG₁ (contDiff_zmLaw am) hf hh hc hch t p q hθ hψ]
      rfl)
    (fun t ht0 htT => ?_) h₁ h₂ h₃ h₄ hn
  have hsin : Continuous fun u : ℝ => -(am * Real.sin (R * u)) :=
    (continuous_const.mul (Real.continuous_sin.comp (continuous_const.mul continuous_id))).neg
  have hI := abs_integral_law_sub_le hΦc hρc hsin (η := 2 * ε + η) hK hK0 ht0
    (fun u _ _ => hρ2 u)
    (fun u _ _ => by
      rw [abs_neg, abs_mul, abs_of_pos ham0]
      have := Real.abs_sin_le_one (R * u)
      nlinarith)
    (fun u hu0 hut => by
      have h1 := abs_arenaObs_gateOp_prodRay_sub_le σ τ r hY (arenaKick (idxFreeU hA u) p)
        (arenaKick (idxFreeU hC u) q)
      have h2 := hopen u hu0 (hut.trans htT)
      have h3 := hclock u hu0 (hut.trans htT)
      show |-2 * _ - -(am * Real.sin (R * u))| ≤ _
      rw [abs_le] at h1 h3 ⊢
      constructor <;> linarith [h1.1, h1.2, h3.1, h3.2])
  rw [sub_zero] at hI
  have eev : ∫ u in (0 : ℝ)..t, zmLaw am (-(am * Real.sin (R * u)))
      = ∫ u in (0 : ℝ)..t, zmLaw am (am * Real.sin (R * u)) :=
    intervalIntegral.integral_congr fun u _ => zmLaw_neg am _
  rw [eev] at hI
  have hε2 : 0 ≤ 2 * ε + η := by linarith
  have hmono : K * (2 * ε + η) * t ≤ K * (2 * ε + η) * T :=
    mul_le_mul_of_nonneg_left htT (mul_nonneg hK0 hε2)
  show |coincLawShift hA hC (zmLaw am) (gateOp σ τ r Y) z p q t
      - z * ∫ s in (0 : ℝ)..t, zmLaw am (am * Real.sin (R * s))| ≤ _
  rw [hD, ← mul_sub, abs_mul]
  calc |z| * |(∫ u in (0 : ℝ)..t, zmLaw am (ρ u))
          - ∫ u in (0 : ℝ)..t, zmLaw am (am * Real.sin (R * u))|
      ≤ |z| * (K * (2 * ε + η) * T) := mul_le_mul_of_nonneg_left (hI.trans hmono) hz0
    _ = |z| * K * (2 * ε + η) * T := by ring

end Reading

end CSD.RecordLayer

end
