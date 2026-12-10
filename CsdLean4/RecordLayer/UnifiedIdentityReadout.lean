/-
Copyright (c) 2026 Zayn Blore. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zayn Blore
-/
module

public import CsdLean4.RecordLayer.UnifiedGatedReading
public import CsdLean4.RecordLayer.UnifiedDiracClock

/-!
# A pointer on the identity counts the flow parameter, not the clock

**Category:** 7-SigmaLayer (the record layer). BACKLOG #444, forty-sixth brick: the couplings
comparison of obligation UO-18, by the author's decision of 2026-12-10: the route's clocks read
by a pointer coupled to the **identity** (behind the same coincidence gate) in place of the
clock's level swap (UA-12). No new assumption; the identity coupling is the control of
`idxPointerShift_one`.

A pointer coupled to the identity drifts at the constant rate `κ = −2 f'(θ₂)` in the flow time,
whatever the carrier. Through any number of turns such a drift is a swing at the rate `2πκ`: it
rests in the ready arc near every whole turn and is displayed near every half turn, so it
leaves one tick record a turn. Behind the coincidence gate, its count when the messenger
arrives is `κ t_a` within the gate's bound, **with no reference to the clock carrier**: the
clock's Hamiltonian, levels and state do not enter. The count reads the flow parameter.

* `pshift_sub_int`, `cos_two_pi_mul_ge_half`, `cos_two_pi_mul_lt_half`,
  `fract_mem_of_cos_lt_neg_half` — the circle's facts;
* ★★ `isSwing_of_linear_shift` — **a pointer within `δ` of a linear drift `κ t` is a swing at
  the rate `2πκ`**, with the thresholds `1/2` and `−1/2`;
* `gated_pointer_count_of_swing` — the gated count, for any swing up to `t_a`;
* ★★★ `coincFlow_gated_identity` — **the gated identity pointer's count is `κ t_a`**: at every
  flow time of `[t_b, t_c]` it has a tick count `N` with
  `|2π N − 2π κ t_a| ≤ 2π (6|z| (t_b − t_a) + 7/2)`, `κ = −2z`, for any second carrier.

## Exact scope

* **The count reads the flow time `t_a`, undilated, for any clock carrier.** For a moving group
  read this way, the readings are the flow times of the messenger's arrivals; for a messenger
  whose speed is fixed in the lattice's frame these are the ether world's readings (UD-348),
  which the five-clock check rejects. That composition, with values for a Dirac messenger and
  moving devices, is not made here (the next brick).
* **This is UA-7 made visible**: the flow parameter is not an observable of the model, and a
  coupling that reads it reads no clock. It confirms that the Lorentz readings of UD-343 to
  UD-347 depend on the pointer reading the clock's levels.
* **The fibres where both profiles vanish; a product ray; flow times.** UO-18 is not met.

References: `specs/BACKLOG.md` #444; `specs/unified-record-spacetime-plan.md` (UA-5, UA-7,
UA-12, UA-18, UO-18, UD-348); `RecordLayer/UnifiedDiracClock.lean` (`idxPointerShift_one`,
`arenaObs_one`); `RecordLayer/UnifiedGatedReading.lean` (`coincFlow_gated_reading`,
`gated_pointer_count`); `RecordLayer/UnifiedDiracClockTicks.lean` (`IsSwing`).
-/

@[expose] public section

noncomputable section

open CSD.CV CSD.LF4 Projectivization Matrix.UnitaryGroup MeasureTheory NormedSpace Set
open scoped Manifold ContDiff Matrix Matrix.Norms.L2Operator LinearAlgebra.Projectivization
open scoped Topology

namespace CSD.RecordLayer

/-! ### The circle -/

theorem pshift_sub_int (a : ℝ) (k : ℤ) (x : KTorus) : pshift (a - k) x = pshift a x := by
  have hk : (((k : ℝ)) : AddCircle (1 : ℝ)) = 0 :=
    (AddCircle.coe_eq_zero_iff (1 : ℝ)).2 ⟨k, by simp⟩
  simp only [pshift, AddCircle.coe_sub, hk, sub_zero]

/-- Within a sixth of a whole turn the cosine is at least `1/2`. -/
theorem cos_two_pi_mul_ge_half {u : ℝ} {k : ℤ} (h : |u - k| ≤ 1 / 6) :
    1 / 2 ≤ Real.cos (2 * Real.pi * u) := by
  have e : 2 * Real.pi * u = 2 * Real.pi * (u - k) + k * (2 * Real.pi) := by ring
  rw [e, Real.cos_add_int_mul_two_pi, ← Real.cos_abs, abs_mul,
    abs_of_pos (by positivity : (0 : ℝ) < 2 * Real.pi), ← Real.cos_pi_div_three]
  refine Real.cos_le_cos_of_nonneg_of_le_pi (by positivity) (by linarith [Real.pi_pos]) ?_
  have := mul_le_mul_of_nonneg_left h (by positivity : (0 : ℝ) ≤ 2 * Real.pi)
  linarith

/-- Strictly between a sixth and five sixths of a turn the cosine is below `1/2`. -/
theorem cos_two_pi_mul_lt_half {u : ℝ} {k : ℤ} (h1 : 1 / 6 < u - k) (h2 : u - k < 5 / 6) :
    Real.cos (2 * Real.pi * u) < 1 / 2 := by
  have hπ := Real.pi_pos
  have e : 2 * Real.pi * u = 2 * Real.pi * (u - k) + k * (2 * Real.pi) := by ring
  rw [e, Real.cos_add_int_mul_two_pi, ← Real.cos_pi_div_three]
  by_cases hh : u - k ≤ 1 / 2
  · exact Real.cos_lt_cos_of_nonneg_of_le_pi (by positivity) (by nlinarith) (by nlinarith)
  · rw [← Real.cos_two_pi_sub]
    exact Real.cos_lt_cos_of_nonneg_of_le_pi (by positivity) (by nlinarith) (by nlinarith)

/-- Where the cosine is below `−1/2` the turn's fraction is strictly between a third and two
thirds. -/
theorem fract_mem_of_cos_lt_neg_half {u : ℝ} (h : Real.cos (2 * Real.pi * u) < -1 / 2) :
    1 / 3 < Int.fract u ∧ Int.fract u < 2 / 3 := by
  have hπ := Real.pi_pos
  have hf0 := Int.fract_nonneg u
  have hf1 := Int.fract_lt_one u
  have e : 2 * Real.pi * u = 2 * Real.pi * Int.fract u + (⌊u⌋ : ℤ) * (2 * Real.pi) := by
    rw [← Int.self_sub_floor]
    ring
  rw [e, Real.cos_add_int_mul_two_pi] at h
  have hc : Real.cos (2 * Real.pi / 3) = -1 / 2 := by
    rw [show 2 * Real.pi / 3 = Real.pi - Real.pi / 3 by ring, Real.cos_pi_sub,
      Real.cos_pi_div_three]
    norm_num
  constructor
  · by_contra hle
    push Not at hle
    have := Real.cos_le_cos_of_nonneg_of_le_pi (x := 2 * Real.pi * Int.fract u)
      (y := 2 * Real.pi / 3) (by positivity) (by nlinarith) (by nlinarith)
    linarith
  · by_contra hle
    push Not at hle
    rw [← Real.cos_two_pi_sub] at h
    have := Real.cos_le_cos_of_nonneg_of_le_pi (x := 2 * Real.pi - 2 * Real.pi * Int.fract u)
      (y := 2 * Real.pi / 3) (by nlinarith) (by nlinarith) (by nlinarith)
    linarith

/-! ### A linear drift is a swing -/

section Linear

variable {Y : Type*}

/-- The representative of a shifted pointer, by the turn that brings it into `(0, 1]`. -/
theorem rep_pshift_eq_sub (a : ℝ) (q : KTorus) :
    rep (pshift a q).1 = rep q.1 + a - ((⌈rep q.1 + a⌉ - 1 : ℤ) : ℝ) := by
  set k : ℤ := ⌈rep q.1 + a⌉ - 1 with hk
  have hc1 := Int.ceil_lt_add_one (rep q.1 + a)
  have hc2 := Int.le_ceil (rep q.1 + a)
  rw [← pshift_sub_int a k]
  have hmem : rep q.1 + (a - k) ∈ Ioc (0 : ℝ) 1 := by
    rw [hk]
    push_cast
    constructor <;> linarith
  rw [rep_pshift_of_mem q (a - k) hmem]
  ring

/-- ★★ **A linear drift is a swing.** A last pointer whose displacement `D` is within `δ` of
`κ t`, `κ > 0`, from a start in the ready arc by more than `δ` (`δ < θ₁`, `θ₁ + δ ≤ 1/6`), is a
swing at the rate `2πκ` with the separating threshold `1/2` and the displaying threshold
`−1/2`, through any number of turns. -/
theorem isSwing_of_linear_shift {γ : ℝ → Y × KTorus} {q : KTorus} {D : ℝ → ℝ}
    {κ δ T : ℝ} (hκ : 0 < κ) (hδ : 0 ≤ δ)
    (hγ : ∀ t, 0 ≤ t → t ≤ T → (γ t).2 = pshift (D t) q)
    (hD : ∀ t, 0 ≤ t → t ≤ T → |D t - κ * t| ≤ δ)
    (h₁ : δ < rep q.1) (h₂ : rep q.1 + δ ≤ 1 / 6) :
    IsSwing {x : Y × KTorus | x.2 ∈ readyArc 2} {x : Y × KTorus | x.2 ∈ displayArc} γ
      (2 * Real.pi * κ) (1 / 2) (-1 / 2) T := by
  have hrep1 : rep q.1 ≤ 1 := by linarith
  refine ⟨by positivity, by norm_num, by norm_num, ?_, ?_, ?_, ?_⟩
  · -- rests at every whole turn
    intro t ht0 htT hcos
    obtain ⟨m, hm⟩ := (Real.cos_eq_one_iff _).1 hcos
    have hκt : κ * t = m := by
      have := Real.pi_pos
      have h2 : (m : ℝ) * (2 * Real.pi) = 2 * Real.pi * (κ * t) := by rw [hm]; ring
      nlinarith
    have hd := abs_le.1 (hD t ht0 htT)
    show (γ t).2 ∈ readyArc 2
    rw [hγ t ht0 htT, ← pshift_sub_int (D t) m]
    rw [pshift_mem_readyArc_iff (by linarith) (by linarith)]
    linarith
  · -- displays where the cosine is below `−1/2`
    intro t ht0 htT hcos
    rw [mul_assoc] at hcos
    obtain ⟨hf1, hf2⟩ := fract_mem_of_cos_lt_neg_half hcos
    have hd := abs_le.1 (hD t ht0 htT)
    have hfl := Int.floor_add_fract (κ * t)
    show (γ t).2 ∈ displayArc
    rw [hγ t ht0 htT, ← pshift_sub_int (D t) ⌊κ * t⌋]
    rw [pshift_mem_displayArc_iff (by linarith) (by linarith)]
    linarith
  · -- rests only near a whole turn
    intro t ht0 htT hr
    have hr' : (γ t).2 ∈ readyArc 2 := hr
    rw [hγ t ht0 htT] at hr'
    have hrep := rep_pshift_eq_sub (D t) q
    have hmem : rep (pshift (D t) q).1 ∈ Ioc (0 : ℝ) (1 / 6) := by
      have := hr'
      simp only [readyArc, shearWidth_two, Set.mem_ofPred_eq] at this
      exact this
    have hd := abs_le.1 (hD t ht0 htT)
    rw [mul_assoc]
    refine cos_two_pi_mul_ge_half (k := ⌈rep q.1 + D t⌉ - 1) (abs_le.2 ⟨?_, ?_⟩)
    · linarith [hmem.1]
    · linarith [hmem.2]
  · -- displays only away from a whole turn
    intro t ht0 htT hd'
    have hd'' : (γ t).2 ∈ displayArc := hd'
    rw [hγ t ht0 htT] at hd''
    have hrep := rep_pshift_eq_sub (D t) q
    have hmem : rep (pshift (D t) q).1 ∈ Ioc (2 * (1 / 6 : ℝ)) (1 - 1 / 6) := by
      have := hd''
      simp only [displayArc, shearWidth_two, Set.mem_ofPred_eq] at this
      exact this
    have hd := abs_le.1 (hD t ht0 htT)
    rw [mul_assoc]
    exact cos_two_pi_mul_lt_half (k := ⌈rep q.1 + D t⌉ - 1) (by linarith [hmem.1])
      (by linarith [hmem.2])

/-- **The count of a gated pointer, for any swing up to `t_a`**: as `gated_pointer_count`, with
the swing as a hypothesis. -/
theorem gated_pointer_count_of_swing {γ : ℝ → Y × KTorus} {q : KTorus} {D : ℝ → ℝ}
    {R c d v ta tb tc : ℝ} (hta : 0 ≤ ta) (hab : ta ≤ tb) (hbc : tb ≤ tc)
    (hγ : ∀ t, 0 ≤ t → t ≤ tc → (γ t).2 = pshift (D t) q)
    (hsw : IsSwing {x : Y × KTorus | x.2 ∈ readyArc 2} {x : Y × KTorus | x.2 ∈ displayArc}
      γ R c d ta)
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
                {x : Y × KTorus | x.2 ∈ displayArc} γ t N ∧ Nb ≤ N ∧ N ≤ Nb + 1 := by
  obtain ⟨Na, hNa⟩ := hsw.exists_tickCount hta
  have hB : ∀ m, HasTicks {x : Y × KTorus | x.2 ∈ readyArc 2}
      {x : Y × KTorus | x.2 ∈ displayArc} γ tb m → (m : ℝ) ≤ Na + 3 * v * (tb - ta) + 3 / 2 := by
    intro m hm
    have h := hasTicks_snd_le_of_travel (W := fun t => v * t) hab
      (fun t h1 h2 => hγ t (hta.trans h1) (h2.trans hbc))
      (fun s t h1 h2 h3 => by
        show |D t - D s| ≤ v * t - v * s
        rw [← mul_sub]
        exact hmid s t h1 h2 h3) hm hNa.2
    have e : (fun t => v * t) tb - (fun t => v * t) ta = v * (tb - ta) := by
      show v * tb - v * ta = v * (tb - ta)
      ring
    rw [e] at h
    linarith
  obtain ⟨B, hBn⟩ := exists_nat_ge ((Na : ℝ) + 3 * v * (tb - ta) + 3 / 2)
  obtain ⟨Nb, hNb⟩ := exists_tickCount_of_bdd (B := B)
    (fun m hm => by exact_mod_cast (hB m hm).trans hBn)
  have hNab : Na ≤ Nb := by
    by_contra hlt
    rw [not_le] at hlt
    exact hNb.2 ((hNa.1.mono_time hab).mono_count (by omega))
  refine ⟨Na, Nb, hNa, hsw.abs_tickCount_sub_le hta hNa, hNb, hNab, hB Nb hNb.1, ?_⟩
  intro t hbt htc
  have hno : ∀ a' b', tb ≤ a' → a' ≤ b' → b' ≤ t →
      γ a' ∈ {x : Y × KTorus | x.2 ∈ readyArc 2} →
      γ b' ∉ {x : Y × KTorus | x.2 ∈ displayArc} := by
    intro a' b' h1 h2 h3 hr hd
    have h0a : 0 ≤ a' := (hta.trans hab).trans h1
    have habs := hclosed a' b' h1 h2 (h3.trans htc)
    have hr' : pshift (D a') q ∈ readyArc 2 := by
      rw [← hγ a' h0a ((h2.trans h3).trans htc)]
      exact hr
    have hnd := pshift_notMem_displayArc_of_mem_readyArc habs hr'
    rw [pshift_add, sub_add_cancel] at hnd
    apply hnd
    rw [← hγ b' (h0a.trans h2) (h3.trans htc)]
    exact hd
  obtain ⟨N, hN⟩ := exists_tickCount_of_bdd (B := Nb + 1)
    (fun m hm => hasTicks_le_succ_of_no_passage hno hm hNb.2)
  exact ⟨N, hN, hNb.le_succ_of_no_passage hbt hno hN⟩

end Linear

/-! ### The gated identity pointer -/

section Reading

variable {ι κ S : Type*} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ] [Fintype S]
  [DecidableEq S] {a b : ℕ} (e₁ : ι ≃ Fin (a + 1)) (e₂ : κ ≃ Fin (b + 1)) {f h : ℝ → ℝ}
  (σ : ι → S) (τ : κ → S) (r : S → S → Prop) [DecidableRel r]
  {A₀ : Matrix ι ι ℂ} {C₀ : Matrix κ κ ℂ} {G₁ : Matrix (ι × κ) (ι × κ) ℂ}

/-- ★★★ **The gated identity pointer counts the flow time.** For the flow of #393 with its last
pointer coupled to `gateOp r 1` (the gate times the identity), from a product ray on a fibre
where both profiles vanish, `z < 0` the derivative of the last pointer's profile, `κ = −2z`:
if up to `t_a` the two carriers have weight at most `ε` outside the relation, on `[t_b, t_c]` at
most `ε` inside it with `2|z| ε (t_c − t_b) ≤ 1/6`, and the start is in the ready arc by more
than `2|z| ε t_a`, then at every flow time of `[t_b, t_c]` the pointer has a tick count `N` with
`|2π N − 2πκ t_a| ≤ 2π (6|z| (t_b − t_a) + 7/2)`. The second carrier `C₀` is arbitrary. -/
theorem coincFlow_gated_identity (hA : A₀.IsHermitian) (hC : C₀.IsHermitian)
    (hG₁ : G₁.IsHermitian) (hf : Function.Periodic f 1) (hh : Function.Periodic h 1)
    (hc : ContDiff ℝ ∞ f) (hch : ContDiff ℝ ∞ h) (p : GenArena ι) (q : GenArena κ)
    {θ ψ : KTorus} (hθ : hf.lift θ.2 = 0) (hψ : hh.lift ψ.2 = 0)
    (hz : hh.deriv_periodic.lift ψ.2 < 0) {ε ta tb tc : ℝ} (hε : 0 ≤ ε) (hta : 0 ≤ ta)
    (hab : ta ≤ tb) (hbc : tb ≤ tc)
    (hopen : ∀ s, 0 ≤ s → s ≤ ta →
      arenaObs (coincProj σ τ fun x y => ¬ r x y)
        (prodRay (arenaKick (idxFreeU hA s) p) (arenaKick (idxFreeU hC s) q)) ≤ ε)
    (hclosed : ∀ s, tb ≤ s → s ≤ tc →
      arenaObs (coincProj σ τ r)
        (prodRay (arenaKick (idxFreeU hA s) p) (arenaKick (idxFreeU hC s) q)) ≤ ε)
    (hsmall : 2 * |hh.deriv_periodic.lift ψ.2| * ε * (tc - tb) ≤ 1 / 6)
    (h₁ : 2 * |hh.deriv_periodic.lift ψ.2| * ε * ta < rep ψ.1)
    (h₂ : rep ψ.1 + 2 * |hh.deriv_periodic.lift ψ.2| * ε * ta ≤ 1 / 6) :
    ∀ t, tb ≤ t → t ≤ tc →
      ∃ N : ℕ, IsTickCount {x : EchoSigma (a * (b + 1) + b) | x.2 ∈ readyArc 2}
          {x : EchoSigma (a * (b + 1) + b) | x.2 ∈ displayArc}
          (fun t => coincFlow e₁ e₂ A₀ C₀ G₁ (gateOp σ τ r (1 : Matrix κ κ ℂ)) hf hh hc hch t
            ((idxArenaEquiv (prodIdx e₁ e₂) (prodRay p q), θ), ψ)) t N
        ∧ |(N : ℝ) * (2 * Real.pi) - 2 * Real.pi * (-2 * hh.deriv_periodic.lift ψ.2) * ta|
            ≤ 2 * Real.pi * (6 * |hh.deriv_periodic.lift ψ.2| * (tb - ta) + 7 / 2) := by
  set z := hh.deriv_periodic.lift ψ.2 with hzdef
  have hπ := Real.pi_pos
  have hz0 : 0 ≤ |z| := abs_nonneg z
  have hY : ∀ s' (q : GenArena κ), |arenaObs (siteSel τ s' * (1 : Matrix κ κ ℂ)) q|
      ≤ arenaObs (siteSel τ s') q := fun s' q => by
    rw [mul_one, abs_of_nonneg (arenaObs_siteSel_nonneg τ s' q)]
  have hYs : ∀ i j, τ i ≠ τ j → (1 : Matrix κ κ ℂ) i j = 0 := fun i j hij =>
    Matrix.one_apply_ne fun h => hij (h ▸ rfl)
  have hW1 : ∀ u, arenaObs (coincProj σ τ r)
      (prodRay (arenaKick (idxFreeU hA u) p) (arenaKick (idxFreeU hC u) q)) ≤ 1 := fun u => by
    have h1 := arenaObs_coincProj_add_not σ τ r
      (prodRay (arenaKick (idxFreeU hA u) p) (arenaKick (idxFreeU hC u) q))
    have h2 := arenaObs_coincProj_prodRay_nonneg σ τ (fun x y => ¬ r x y)
      (arenaKick (idxFreeU hA u) p) (arenaKick (idxFreeU hC u) q)
    linarith
  -- the displacement while the gate is open: the flow time
  have hopen' : ∀ t, 0 ≤ t → t ≤ ta →
      |coincShift hA hC (gateOp σ τ r 1) z p q t - (-2 * z) * t| ≤ 2 * |z| * ε * ta := by
    intro t ht0 htta
    have e := coincShift_gateOp_add_not σ τ r hA hC (1 : Matrix κ κ ℂ) z p q t
    simp only [arenaObs_one, intervalIntegral.integral_const, sub_zero, smul_eq_mul,
      mul_one] at e
    have hnot := abs_coincShift_sub_le hA hC (gateOp σ τ (fun x y => ¬ r x y) 1) z p q
      (ε := ε) ht0 (fun u hu0 hut =>
        (abs_arenaObs_gateOp_prodRay_le σ τ (fun x y => ¬ r x y) hY _ _).trans
          (hopen u hu0 (hut.trans htta)))
    have h0 : coincShift hA hC (gateOp σ τ (fun x y => ¬ r x y) 1) z p q 0 = 0 := by
      rw [coincShift, intervalIntegral.integral_same, mul_zero]
    rw [h0, sub_zero, sub_zero] at hnot
    have hmono : 2 * |z| * ε * t ≤ 2 * |z| * ε * ta :=
      mul_le_mul_of_nonneg_left htta (by positivity)
    rw [abs_le] at hnot ⊢
    constructor <;> linarith [hnot.1, hnot.2]
  have hγ : ∀ t, 0 ≤ t → t ≤ tc →
      (coincFlow e₁ e₂ A₀ C₀ G₁ (gateOp σ τ r 1) hf hh hc hch t
        ((idxArenaEquiv (prodIdx e₁ e₂) (prodRay p q), θ), ψ)).2
        = pshift (coincShift hA hC (gateOp σ τ r 1) z p q t) ψ := fun t _ _ => by
    rw [coincFlow_prodRay e₁ e₂ hA hC hG₁
      (gateOp_isHermitian σ τ r Matrix.isHermitian_one hYs) hf hh hc hch t p q hθ hψ]
    rfl
  have hsw := isSwing_of_linear_shift (Y := KSigma (a * (b + 1) + b + 1))
    (γ := fun t => coincFlow e₁ e₂ A₀ C₀ G₁ (gateOp σ τ r 1) hf hh hc hch t
      ((idxArenaEquiv (prodIdx e₁ e₂) (prodRay p q), θ), ψ))
    (q := ψ) (D := fun t => coincShift hA hC (gateOp σ τ r 1) z p q t) (κ := -2 * z)
    (T := ta) (by linarith) (by positivity) (fun t h0 hT => hγ t h0 (hT.trans (hab.trans hbc)))
    hopen' h₁ h₂
  obtain ⟨Na, Nb, hNa, hNa', hNb, hNab, hNb', hwin⟩ := gated_pointer_count_of_swing
    (q := ψ) (D := fun t => coincShift hA hC (gateOp σ τ r 1) z p q t) (v := 2 * |z|)
    hta hab hbc hγ hsw
    (fun s t _ hst _ => by
      have h := abs_coincShift_sub_le hA hC (gateOp σ τ r 1) z p q (ε := 1) hst
        (fun u _ _ => (abs_arenaObs_gateOp_prodRay_le σ τ r hY _ _).trans (hW1 u))
      linarith)
    (fun s t hbs hst htc => by
      have h := abs_coincShift_sub_le hA hC (gateOp σ τ r 1) z p q (ε := ε) hst
        (fun u hsu hut => (abs_arenaObs_gateOp_prodRay_le σ τ r hY _ _).trans
          (hclosed u (hbs.trans hsu) (hut.trans htc)))
      have hmono : 2 * |z| * ε * (t - s) ≤ 2 * |z| * ε * (tc - tb) :=
        mul_le_mul_of_nonneg_left (by linarith) (by positivity)
      linarith)
  intro t hbt htc
  obtain ⟨N, hN, h1, h2⟩ := hwin t hbt htc
  refine ⟨N, hN, ?_⟩
  have hNa1 : (Na : ℝ) ≤ N := by exact_mod_cast hNab.trans h1
  have hN1 : (N : ℝ) ≤ Nb + 1 := by exact_mod_cast h2
  have hNb'' : (Nb : ℝ) ≤ Na + 6 * |z| * (tb - ta) + 3 / 2 := by linarith
  have htr : 0 ≤ 6 * |z| * (tb - ta) := by
    have : 0 ≤ tb - ta := sub_nonneg.2 hab
    positivity
  rw [abs_le] at hNa' ⊢
  constructor
  · nlinarith [hNa'.1, hNa'.2]
  · nlinarith [hNa'.1, hNa'.2]

end Reading

end CSD.RecordLayer

end
