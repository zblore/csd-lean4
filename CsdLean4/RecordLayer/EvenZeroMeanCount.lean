/-
Copyright (c) 2026 Zayn Blore. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zayn Blore
-/
module

public import CsdLean4.RecordLayer.EvenZeroMeanTicks
public import CsdLean4.RecordLayer.PositiveMeanNotRejected
public import CsdLean4.RecordLayer.UnifiedWindowSwing

/-!
# The even law of zero mean: the exact count; and the rates the five-clock check rejects

**Category:** 7-SigmaLayer (the record layer). BACKLOG #447, RS10, tasks 4, 5, 6 and 8, owed
item (e) of block (27); obligation UO-18's rate-law comparison. No new assumption.

`hasTicks_even_zeroMean` (UD-453) exhibits `n` ticks of a pointer coupled strongly through
`zmLaw` once the levels' phase has reached `(n + 1/4) π`, and leaves open that there are no
more. `not_fitsFive_of_flowTime_readings` (UD-451) rejects readings that follow the flow time,
and leaves open the rates between the proper time's and the flow time's. Both are closed here.

* `abs_sin_mul_one_sub_cos_le` — `|sin x (1 − cos x)| ≤ 13/10`;
* `odd_floor_of_sin_neg`, `even_floor_of_sin_pos` — the parity of `⌊x/π⌋` from the sign of
  `sin x`;
* ★★ `hasTicks_pi_le_of_sign` — **a history that rests only where `sin 2Rt < 0` and displays
  only where `sin 2Rt > 0` has at most `R T/π` ticks up to `T`**;
* ★★★ `isTickCount_even_zeroMean` — **the pointer of `hasTicks_even_zeroMean`, with two
  further conditions on the start, has the tick count `n` at every `T` with
  `(n + 1/4) π ≤ R T < (n + 1) π`: one tick in every half period of the levels, no more**;
* ★★★ `coincLawFlow_even_zeroMean_count` — the same for the gated pointer of `coincLawFlow`,
  while the gate is open;
* ★★★ `not_fitsFive_of_rate_readings` — **two clocks of the moving group on the axis whose
  readings follow `ρ` times the flow time within `E`, `ρ > 4/5`: no point of the group's chart
  fits the route's readings within `e` whenever `e + 4 E < 2560 (ρ − 4/5) Q`.** At `ρ = 1` this
  is `not_fitsFive_of_flowTime_readings`.

## Exact scope

* **The two further conditions** are `1/6 < r₀ − δ` and `r₀ + δ ≤ 1/3`: the start is between
  the arcs with the error to spare. With the earlier four they keep the swing's extremes
  `±(3√3/4) B` from wrapping into the other arc. With `B = 1/5`, `r₀ = 27/100` and
  `δ ≤ 1/25` all six conditions hold.
* **The count is exact outside a quarter of each half period**: for
  `n π ≤ R T < (n + 1/4) π` the count is `n − 1` or `n` and is not decided here.
* **The clock reads the levels' phase at twice the rate of the linear coupling's clock**: a
  calibration, not another time. No lattice run with values is given here; the condition on
  the packets is that of UD-453.
* **Rates below `4/5` are not rejected by the two clocks on the axis**: their readings then
  differ by less than the clocks' separation, which some point fits. The criterion is
  kinematic; that a law's count follows `ρ` times the flow time is a hypothesis.

References: `specs/future-work.md` (records to spacetime); `specs/BACKLOG.md` #447, #444;
`specs/unified-record-spacetime-plan.md` (UO-18, UD-358, UD-438, UD-451, UD-453, UD-467);
`RecordLayer/EvenZeroMeanTicks.lean` (`hasTicks_even_zeroMean`,
`coincLawFlow_even_zeroMean_ticks`, `lawPhase_zmLaw_double`);
`RecordLayer/PositiveMeanNotRejected.lean` (`not_fitsFive_of_flowTime_readings`);
`RecordLayer/UnifiedTorusFamilyEther.lean` (`not_fitsFive_of_spread`);
`RecordLayer/UnifiedWindowSwing.lean` (`pshift_mem_displayArc_iff_of_nonpos`);
`RecordLayer/UnifiedDiracClockTicks.lean` (`HasTicks`, `IsTickCount`).
-/

@[expose] public section

noncomputable section

open CSD.CV CSD.LF4 Projectivization Matrix.UnitaryGroup MeasureTheory NormedSpace Set
open scoped Manifold ContDiff Matrix Matrix.Norms.L2Operator LinearAlgebra.Projectivization
open scoped Topology Kronecker RealInnerProductSpace

namespace CSD.RecordLayer

/-! ### At most one tick in every half period -/

theorem abs_sin_mul_one_sub_cos_le (x : ℝ) : |Real.sin x * (1 - Real.cos x)| ≤ 13 / 10 := by
  have h := Real.sin_sq_add_cos_sq x
  refine abs_le_of_sq_le_sq ?_ (by norm_num)
  have hs : Real.sin x ^ 2 = 1 - Real.cos x ^ 2 := by linarith
  have e : (Real.sin x * (1 - Real.cos x)) ^ 2
      = 27 / 16 - (Real.cos x + 1 / 2) ^ 2 * (Real.cos x ^ 2 - 3 * Real.cos x + 11 / 4) := by
    rw [mul_pow, hs]
    ring
  rw [e]
  have h1 : (0 : ℝ) ≤ Real.cos x ^ 2 - 3 * Real.cos x + 11 / 4 := by
    nlinarith [sq_nonneg (Real.cos x - 3 / 2)]
  nlinarith [mul_nonneg (sq_nonneg (Real.cos x + 1 / 2)) h1]

theorem sin_eq_floor_pi (x : ℝ) :
    Real.sin x = (-1) ^ ⌊x / Real.pi⌋ * Real.sin (x - ⌊x / Real.pi⌋ * Real.pi)
      ∧ 0 ≤ Real.sin (x - ⌊x / Real.pi⌋ * Real.pi) := by
  have hπ := Real.pi_pos
  have h1 : (⌊x / Real.pi⌋ : ℝ) ≤ x / Real.pi := Int.floor_le _
  have h2 : x / Real.pi < ⌊x / Real.pi⌋ + 1 := Int.lt_floor_add_one _
  have h3 : 0 ≤ x - ⌊x / Real.pi⌋ * Real.pi := by
    have := (le_div_iff₀ hπ).1 h1
    linarith
  have h4 : x - ⌊x / Real.pi⌋ * Real.pi ≤ Real.pi := by
    have := (div_lt_iff₀ hπ).1 h2
    linarith
  refine ⟨?_, Real.sin_nonneg_of_nonneg_of_le_pi h3 h4⟩
  rw [← Real.sin_add_int_mul_pi, sub_add_cancel]

theorem odd_floor_of_sin_neg {x : ℝ} (h : Real.sin x < 0) : Odd ⌊x / Real.pi⌋ := by
  by_contra hodd
  rw [Int.not_odd_iff_even] at hodd
  obtain ⟨hs, h0⟩ := sin_eq_floor_pi x
  rw [hs, hodd.neg_one_zpow, one_mul] at h
  linarith

theorem even_floor_of_sin_pos {x : ℝ} (h : 0 < Real.sin x) : Even ⌊x / Real.pi⌋ := by
  by_contra hev
  rw [Int.not_even_iff_odd] at hev
  obtain ⟨hs, h0⟩ := sin_eq_floor_pi x
  rw [hs, hev.neg_one_zpow] at h
  linarith

/-- ★★ **At most one tick in every half period.** A history that rests only where
`sin 2Rt < 0` and displays only where `sin 2Rt > 0` has at most `R T/π` ticks up to `T`. -/
theorem hasTicks_pi_le_of_sign {X : Type*} {rest disp : Set X} {γ : ℝ → X} {R T : ℝ}
    (hR : 0 < R) (hT : 0 ≤ T)
    (hrest : ∀ t, 0 ≤ t → t ≤ T → γ t ∈ rest → Real.sin (2 * (R * t)) < 0)
    (hdisp : ∀ t, 0 ≤ t → t ≤ T → γ t ∈ disp → 0 < Real.sin (2 * (R * t))) {N : ℕ}
    (h : HasTicks rest disp γ T N) : (N : ℝ) * Real.pi ≤ R * T := by
  obtain ⟨a, b, h1, h2⟩ := h
  have hπ := Real.pi_pos
  rcases Nat.eq_zero_or_pos N with rfl | hN
  · simp only [Nat.cast_zero, zero_mul]
    positivity
  have mono : ∀ {s t : ℝ}, s ≤ t → ⌊2 * (R * s) / Real.pi⌋ ≤ ⌊2 * (R * t) / Real.pi⌋ :=
    fun {s t} hst => Int.floor_mono (div_le_div_of_nonneg_right
      (by nlinarith [mul_le_mul_of_nonneg_left hst hR.le]) hπ.le)
  have key : ∀ i, i < N → 2 * (i : ℤ) + 2 ≤ ⌊2 * (R * b i) / Real.pi⌋ := by
    intro i
    induction i with
    | zero =>
      intro hi
      obtain ⟨ha0, hab, hbT, har, hbd⟩ := h1 0 hi
      obtain ⟨p, hp⟩ := odd_floor_of_sin_neg (hrest _ ha0 (hab.le.trans hbT) har)
      obtain ⟨q, hq⟩ := even_floor_of_sin_pos (hdisp _ (ha0.trans hab.le) hbT hbd)
      have hnn : 0 ≤ ⌊2 * (R * a 0) / Real.pi⌋ := Int.floor_nonneg.2 (by positivity)
      have hm := mono hab.le
      push_cast
      omega
    | succ i ih =>
      intro hi
      have ih' := ih (by omega)
      obtain ⟨ha0, hab, hbT, har, hbd⟩ := h1 (i + 1) hi
      obtain ⟨p, hp⟩ := odd_floor_of_sin_neg (hrest _ ha0 (hab.le.trans hbT) har)
      obtain ⟨q, hq⟩ := even_floor_of_sin_pos (hdisp _ (ha0.trans hab.le) hbT hbd)
      have hm1 := mono (h2 i hi).le
      have hm2 := mono hab.le
      push_cast
      omega
  have hl := key (N - 1) (by omega)
  obtain ⟨hb0, hab, hbT, -, -⟩ := h1 (N - 1) (by omega)
  have hfl : ((⌊2 * (R * b (N - 1)) / Real.pi⌋ : ℤ) : ℝ) ≤ 2 * (R * b (N - 1)) / Real.pi :=
    Int.floor_le _
  have hc : ((2 * ((N - 1 : ℕ) : ℤ) + 2 : ℤ) : ℝ) = 2 * (N : ℝ) := by
    have : (2 * ((N - 1 : ℕ) : ℤ) + 2 : ℤ) = 2 * (N : ℤ) := by omega
    rw [this]
    push_cast
    ring
  have hl' : (2 : ℝ) * N ≤ 2 * (R * b (N - 1)) / Real.pi := by
    rw [← hc]
    exact (Int.cast_le.2 hl).trans hfl
  rw [le_div_iff₀ hπ] at hl'
  have := mul_le_mul_of_nonneg_left hbT hR.le
  linarith

section Pointer

variable {Y : Type*} {γ : ℝ → Y × KTorus} {q : KTorus}

/-- ★★★ **The even law of zero mean, strongly coupled: the exact count.** A pointer whose
displacement is within `δ` of `κ ∫₀ᵗ zmLaw a (a sin R s) ds`, with `B = (κ/R) a²/12`, under
the four conditions of `hasTicks_even_zeroMean` and `1/6 < r₀ − δ`, `r₀ + δ ≤ 1/3`: for
`(n + 1/4) π ≤ R T < (n + 1) π` its tick count at `T` is `n`. -/
theorem isTickCount_even_zeroMean {D : ℝ → ℝ} {a κ R δ T : ℝ} (ha : a ≠ 0) (hR : 0 < R)
    (hγ : ∀ t, 0 ≤ t → t ≤ T → (γ t).2 = pshift (D t) q)
    (hD : ∀ t, 0 ≤ t → t ≤ T →
      |D t - κ * ∫ s in (0 : ℝ)..t, zmLaw a (a * Real.sin (R * s))| ≤ δ)
    (h₁ : δ < rep q.1 - κ / R * (a ^ 2 / 12))
    (h₂ : rep q.1 - κ / R * (a ^ 2 / 12) + δ ≤ 1 / 6)
    (h₃ : 1 / 3 < rep q.1 + κ / R * (a ^ 2 / 12) - δ)
    (h₄ : rep q.1 + κ / R * (a ^ 2 / 12) + δ ≤ 5 / 6)
    (h₅ : 1 / 6 < rep q.1 - δ) (h₆ : rep q.1 + δ ≤ 1 / 3)
    {n : ℕ}
    (hn : ((n : ℝ) + 1 / 4) * Real.pi ≤ R * T) (hn' : R * T < ((n : ℝ) + 1) * Real.pi) :
    IsTickCount {x : Y × KTorus | x.2 ∈ readyArc 2} {x : Y × KTorus | x.2 ∈ displayArc} γ T
      n := by
  have hπ := Real.pi_pos
  obtain ⟨ht, -⟩ := hasTicks_even_zeroMean (γ := γ) ha hR hγ hD h₁ h₂ h₃ h₄ hn
  have hT0 : 0 ≤ T := by
    have h9 : 0 ≤ R * T := le_trans (by positivity) hn
    exact nonneg_of_mul_nonneg_right h9 hR
  have hδ0 : 0 ≤ δ := (abs_nonneg _).trans (hD 0 le_rfl hT0)
  have hB : 0 ≤ κ / R * (a ^ 2 / 12) := by linarith
  have hv : ∀ t, κ * ∫ s in (0 : ℝ)..t, zmLaw a (a * Real.sin (R * s))
      = κ / R * (a ^ 2 / 12)
        * (Real.sin (2 * (R * t)) * (1 - Real.cos (2 * (R * t)))) := fun t => by
    rw [integral_law_sin (zmLaw a) a hR.ne', lawPhase_zmLaw_double ha]
    ring
  refine ⟨ht, fun h => ?_⟩
  have hup := hasTicks_pi_le_of_sign (rest := {x : Y × KTorus | x.2 ∈ readyArc 2})
    (disp := {x : Y × KTorus | x.2 ∈ displayArc}) (γ := γ) hR hT0
    (fun t ht0 htT hmem => ?_) (fun t ht0 htT hmem => ?_) h
  · push_cast at hup
    linarith
  · by_contra hs
    rw [not_lt] at hs
    have hd := abs_le.1 (hD t ht0 htT)
    rw [hv] at hd
    have hc := Real.cos_le_one (2 * (R * t))
    have hg0 : 0 ≤ Real.sin (2 * (R * t)) * (1 - Real.cos (2 * (R * t))) :=
      mul_nonneg hs (by linarith)
    have hg1 := (le_abs_self _).trans (abs_sin_mul_one_sub_cos_le (2 * (R * t)))
    have m0 := mul_nonneg hB hg0
    have m1 := mul_le_mul_of_nonneg_left hg1 hB
    have hm : (γ t).2 ∈ readyArc 2 := hmem
    rw [hγ t ht0 htT, pshift_mem_readyArc_iff (by linarith) (by linarith)] at hm
    linarith
  · by_contra hs
    rw [not_lt] at hs
    have hd := abs_le.1 (hD t ht0 htT)
    rw [hv] at hd
    have hc := Real.cos_le_one (2 * (R * t))
    have hg0 : Real.sin (2 * (R * t)) * (1 - Real.cos (2 * (R * t))) ≤ 0 :=
      mul_nonpos_of_nonpos_of_nonneg hs (by linarith)
    have hg1 := (neg_abs_le _).trans' (neg_le_neg (abs_sin_mul_one_sub_cos_le (2 * (R * t))))
    have m0 := mul_nonpos_of_nonneg_of_nonpos hB hg0
    have m1 := mul_le_mul_of_nonneg_left hg1 hB
    have hm : (γ t).2 ∈ displayArc := hmem
    rw [hγ t ht0 htT] at hm
    rcases le_or_gt (rep q.1 + D t) 0 with hp | hp
    · rw [pshift_mem_displayArc_iff_of_nonpos (by linarith) hp] at hm
      linarith
    · rw [pshift_mem_displayArc_iff hp (by linarith)] at hm
      linarith

end Pointer

/-! ### The gated pointer of the composite carrier -/

section Reading

variable {ι κ S : Type*} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ] [Fintype S]
  [DecidableEq S] {a b : ℕ} (e₁ : ι ≃ Fin (a + 1)) (e₂ : κ ≃ Fin (b + 1)) {f h : ℝ → ℝ}
  (σ : ι → S) (τ : κ → S) (r : S → S → Prop) [DecidableRel r]
  {A₀ : Matrix ι ι ℂ} {C₀ : Matrix κ κ ℂ} {G₁ : Matrix (ι × κ) (ι × κ) ℂ} {Y : Matrix κ κ ℂ}

/-- ★★★ **The gated pointer coupled through the even law of zero mean: the exact count.** The
setting of `coincLawFlow_even_zeroMean_ticks`, with the two further conditions of
`isTickCount_even_zeroMean` on the start: for `(n + 1/4) π ≤ R T < (n + 1) π` the pointer's
tick count at `T` is `n`. -/
theorem coincLawFlow_even_zeroMean_count (hA : A₀.IsHermitian) (hC : C₀.IsHermitian)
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
      + |hh.deriv_periodic.lift ψ.2| * K * (2 * ε + η) * T ≤ 5 / 6)
    (h₅ : 1 / 6 < rep ψ.1 - |hh.deriv_periodic.lift ψ.2| * K * (2 * ε + η) * T)
    (h₆ : rep ψ.1 + |hh.deriv_periodic.lift ψ.2| * K * (2 * ε + η) * T ≤ 1 / 3)
    {n : ℕ}
    (hn : ((n : ℝ) + 1 / 4) * Real.pi ≤ R * T) (hn' : R * T < ((n : ℝ) + 1) * Real.pi) :
    IsTickCount {x : EchoSigma (a * (b + 1) + b) | x.2 ∈ readyArc 2}
        {x : EchoSigma (a * (b + 1) + b) | x.2 ∈ displayArc}
        (fun t => coincLawFlow e₁ e₂ A₀ C₀ G₁ (gateOp σ τ r Y) (contDiff_zmLaw am) hf hh hc
          hch t ((idxArenaEquiv (prodIdx e₁ e₂) (prodRay p q), θ), ψ)) T n := by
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
  refine isTickCount_even_zeroMean (Y := KSigma (a * (b + 1) + b + 1))
    (D := fun t => coincLawShift hA hC (zmLaw am) (gateOp σ τ r Y) z p q t)
    (δ := |z| * K * (2 * ε + η) * T) ham0.ne' hR
    (fun t _ _ => by
      rw [coincLawFlow_prodRay e₁ e₂ hA hC hG₁ (contDiff_zmLaw am) hf hh hc hch t p q hθ hψ]
      rfl)
    (fun t ht0 htT => ?_) h₁ h₂ h₃ h₄ h₅ h₆ hn hn'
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

/-! ### The rates the five-clock check rejects -/

/-- ★★★ **Readings that follow a rate above the proper time's admit no chart.** If two clocks
of the moving group on the axis give readings within `E` of `ρ` times the flow times `3840 Q`
and `5120 Q`, no point of the group's chart fits the route's readings within `e` whenever
`e + 4 E < 2560 (ρ − 4/5) Q`. -/
theorem not_fitsFive_of_rate_readings {Q e E XA XB ρ : ℝ} (hQ : 0 ≤ Q)
    (hA : |XA - ρ * (3840 * Q)| ≤ E) (hB : |XB - ρ * (5120 * Q)| ≤ E)
    (h : e + 4 * E < 2560 * (ρ - 4 / 5) * Q)
    {σ : Fin 5 → ℝ} (h0 : σ 0 = movReading Q XA 6) (h4 : σ 4 = movReading Q XB 8) (T : ℝ)
    (y : EuclideanSpace ℝ (Fin 3)) : ¬ FitsFive (movPlaces Q) σ e T y := by
  have aA := abs_le.1 hA
  have aB := abs_le.1 hB
  refine not_fitsFive_of_spread (i := 0) (j := 4) ?_
  rw [norm_movPlaces_four_sub_zero hQ, h0, h4]
  unfold movReading
  linarith [aA.1, aA.2, aB.1, aB.2]

end CSD.RecordLayer

end
