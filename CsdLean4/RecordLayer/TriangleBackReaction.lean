/-
Copyright (c) 2026 Zayn Blore. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zayn Blore
-/
module

public import CsdLean4.RecordLayer.TriangleFibreDrift
public import CsdLean4.RecordLayer.UnifiedTriFibre
public import CsdLean4.RecordLayer.UnifiedTripleCarrier
public import CsdLean4.RecordLayer.ClockReadingTriangleGates
public import CsdLean4.RecordLayer.PointerCountCap
public import CsdLean4.RecordLayer.UnifiedRayDrift

/-!
# A gated pointer's count off the fibre where the profiles vanish

**Category:** 7-SigmaLayer (the record layer). BACKLOG #447 (RS2, step (c); work package 4). No
new assumption.

The general lemmas between a pointer's history on the fibre where the profiles vanish and its
count on a nearby fibre, where the pointers act back on the carriers.

* ★★★ `fibre_pointer_robust_count` — **a pointer of any arena whose angle is
  `pshift (freeShift G z′ P′ t)` along the free orbit of a matrix `H′` from a ray `P′ = W P`
  turned from `P`, started at `1/12 + η`: if
  the displacement along the free orbit of `H` from `P` with strength `−g` is within `δ` of
  `A (1 − cos R t)` up to `t_a` and moves by at most `c₀` inside `[t_b, t_c]`, and `lam` bounds
  the drift rate, then under four inequalities on `δ + |η| + lam t_c` the pointer has a count at
  every flow time of `[t_b, t_c]`, with `|2π N − R t_a| ≤ 2π (3 (2g + lam)(t_b − t_a) + 7/2)`**;
* ★★ `fibre6_rate_le` — the drift rate on a fibre of the six-pointer arena whose six conserved
  profile values are at most `γ ρ`, for observables of norm at most `1`:
  at most `ρ (24 γ² T + 14 γ)`;
* ★★ `reading_of_count` — a count bound with a slack `x` as a reading bound: the family's
  bound plus `x/(16/Q)`;
* ★ `gate_triangle_bounds_wide` — the triangle's inequalities from six readings each `Q` wider
  than in `gate_triangle_bounds`: `12 Q`, `13 Q`, `16 Q`, and the gap `1024 Q k − 41 Q`;
* `norm_pairObs_idem_invol_le_one` — an observable of two of three carriers that is a
  Hermitian idempotent times a Hermitian involution has norm at most `1` on the three.

## Exact scope

* **General lemmas; no arena and no region.** The triangle off the fibre is
  `torus_family_triangle_robust`.
* **The drift bound is the operator-norm bound of `freeShift_drift`**, with the factor `T`.

References: `specs/BACKLOG.md` #447; `RecordLayer/UnifiedGatedReading.lean`
(`gated_pointer_count`); `RecordLayer/UnifiedFibreDrift.lean` (`freeShift_drift`);
`RecordLayer/PointerCountCap.lean` (`abs_freeShift_sub_le`); `RecordLayer/UnifiedTriFibre.lean`
(`fibre_rate_le`, `norm_idem_mul_invol_le_one`); `RecordLayer/ClockReadingTriangleGates.lean`
(`gate_triangle_bounds`); `RecordLayer/UnifiedTorusMovingFamily.lean` (`famMovB`);
`specs/future-work.md`.
-/

@[expose] public section

noncomputable section

open CSD.CV CSD.LF4 Projectivization Matrix.UnitaryGroup MeasureTheory NormedSpace Set
open scoped Manifold ContDiff Matrix Matrix.Norms.L2Operator LinearAlgebra.Projectivization
open scoped Topology Kronecker RealInnerProductSpace

namespace CSD.RecordLayer

section Pointer

variable {ν : Type*} [Fintype ν] [DecidableEq ν] [Nonempty ν] {H H' : Matrix ν ν ℂ}

/-- ★★★ **The count of a gated pointer off the fibre where the profiles vanish, from a turned
ray.** The drift rate `lam` bounds the fibre's term and the ray's term
`4 g ‖G‖ ‖W − 1‖`. -/
theorem fibre_pointer_robust_count (hH : H.IsHermitian) (hH' : H'.IsHermitian)
    (G : Matrix ν ν ℂ) (P : GenArena ν) (W : Matrix.unitaryGroup ν ℂ) {X : Type*}
    {π : X → KTorus} {γ : ℝ → X} {θ : KTorus} {g z' η R A δ c₀ lam ta tb tc : ℝ}
    (hπ : ∀ t, π (γ t) = pshift (freeShift hH' G z' (arenaKick W P) t) θ)
    (hθ1 : θ.1 = ((1 / 12 + η : ℝ) : AddCircle (1 : ℝ)))
    (hR : 0 < R) (hA : 0 < A) (hδ : 0 ≤ δ) (hg : 0 ≤ g) (hG : ‖G‖ ≤ 1)
    (hta : 0 ≤ ta) (hab : ta ≤ tb) (hbc : tb ≤ tc)
    (hS : ∀ t, 0 ≤ t → t ≤ ta → |freeShift hH G (-g) P t - A * (1 - Real.cos (R * t))| ≤ δ)
    (hC : ∀ s t, tb ≤ s → s ≤ t → t ≤ tc →
      |freeShift hH G (-g) P t - freeShift hH G (-g) P s| ≤ c₀)
    (hlam : 4 * |z'| * ‖G‖ * tc * ‖H' - H‖ + 2 * |z' - -g| * ‖G‖
      + 4 * g * ‖G‖ * ‖W.val - 1‖ ≤ lam)
    (q₁ : δ + |η| + lam * tc < 1 / 12)
    (q₃ : 1 / 3 < 1 / 12 + 2 * A - (δ + |η| + lam * tc))
    (q₄ : 1 / 12 + 2 * A + (δ + |η| + lam * tc) ≤ 5 / 6)
    (q₅ : c₀ + lam * (tc - tb) ≤ 1 / 6) :
    ∀ t, tb ≤ t → t ≤ tc →
      ∃ N : ℕ, IsTickCount {x : X | π x ∈ readyArc 2} {x : X | π x ∈ displayArc} γ t N
        ∧ |(N : ℝ) * (2 * Real.pi) - R * ta|
            ≤ 2 * Real.pi * (3 * (2 * g + lam) * (tb - ta) + 7 / 2) := by
  have hπ0 := Real.pi_pos
  have htc0 : 0 ≤ tc := (hta.trans hab).trans hbc
  have hray0 : 0 ≤ 4 * g * ‖G‖ * ‖W.val - 1‖ :=
    mul_nonneg (mul_nonneg (mul_nonneg (by norm_num) hg) (norm_nonneg _)) (norm_nonneg _)
  have hfib0 : 0 ≤ 4 * |z'| * ‖G‖ * tc * ‖H' - H‖ + 2 * |z' - -g| * ‖G‖ := by positivity
  have hlam0 : 0 ≤ lam := le_trans (add_nonneg hfib0 hray0) hlam
  have hdrift : ∀ s t, 0 ≤ s → s ≤ t → t ≤ tc →
      |(freeShift hH' G z' (arenaKick W P) t - freeShift hH G (-g) P t)
          - (freeShift hH' G z' (arenaKick W P) s - freeShift hH G (-g) P s)|
        ≤ lam * (t - s) := fun s t hs hst ht => by
    have d1 := freeShift_drift hH hH' G (-g) z' (arenaKick W P) hs hst ht
    have d2 := freeShift_ray_drift hH G (-g) W P hst
    rw [abs_neg, abs_of_nonneg hg] at d2
    have hsum := mul_le_mul_of_nonneg_right hlam (sub_nonneg.2 hst)
    have e : (freeShift hH' G z' (arenaKick W P) t - freeShift hH G (-g) P t)
          - (freeShift hH' G z' (arenaKick W P) s - freeShift hH G (-g) P s)
        = ((freeShift hH' G z' (arenaKick W P) t - freeShift hH G (-g) (arenaKick W P) t)
            - (freeShift hH' G z' (arenaKick W P) s - freeShift hH G (-g) (arenaKick W P) s))
          + ((freeShift hH G (-g) (arenaKick W P) t - freeShift hH G (-g) P t)
            - (freeShift hH G (-g) (arenaKick W P) s - freeShift hH G (-g) P s)) := by ring
    rw [e]
    refine (abs_add_le _ _).trans ?_
    linarith
  have hq : rep ((((1 / 12 : ℝ) : CircleFibre)), θ.2).1 = 1 / 12 :=
    rep_coe_of_mem_Ioc ⟨by norm_num, by norm_num⟩
  obtain ⟨Na, Nb, -, hNa', -, hNab, hNb', hwin⟩ := gated_pointer_count (Y := Unit)
    (γ := fun t => ((), π (γ t))) (q := ((((1 / 12 : ℝ) : CircleFibre)), θ.2))
    (D := fun t => η + freeShift hH' G z' (arenaKick W P) t) (A := A) (R := R)
    (δ := δ + |η| + lam * tc) (v := 2 * g + lam) (ta := ta) (tb := tb) (tc := tc) hR hA
    (by positivity) hta hab hbc
    (fun t _ _ => by
      show π (γ t) = _
      rw [hπ t, pshift_eq_of_start hθ1])
    (fun t ht0 hta' => by
      have h1 := hS t ht0 hta'
      have h2 := hdrift 0 t le_rfl ht0 (hta'.trans (hab.trans hbc))
      rw [freeShift_zero, freeShift_zero, sub_self, sub_zero] at h2
      have h3 : lam * t ≤ lam * tc :=
        mul_le_mul_of_nonneg_left (hta'.trans (hab.trans hbc)) hlam0
      have h4 := abs_le.1 (le_refl |η|)
      rw [abs_le] at h1 h2 ⊢
      constructor <;> linarith [h1.1, h1.2, h2.1, h2.2, neg_abs_le η, le_abs_self η])
    (by rw [hq]; exact q₁) (by rw [hq]; linarith) (by rw [hq]; exact q₃)
    (by rw [hq]; exact q₄)
    (fun s t has hst htb => by
      have h1 := abs_freeShift_sub_le hH G (-g) P hst
      rw [abs_neg, abs_of_nonneg hg, abs_sub_comm] at h1
      have h2 := hdrift s t (hta.trans has) hst (htb.trans hbc)
      have h3 : 2 * g * ‖G‖ * (t - s) ≤ 2 * g * (t - s) := by
        have : 2 * g * ‖G‖ ≤ 2 * g * 1 := mul_le_mul_of_nonneg_left hG (by positivity)
        nlinarith [sub_nonneg.2 hst]
      rw [abs_le] at h1 h2 ⊢
      constructor <;> nlinarith [h1.1, h1.2, h2.1, h2.2])
    (fun s t hbs hst htc => by
      have h1 := hC s t hbs hst htc
      have h2 := hdrift s t ((hta.trans hab).trans hbs) hst htc
      have h3 : lam * (t - s) ≤ lam * (tc - tb) :=
        mul_le_mul_of_nonneg_left (by linarith) hlam0
      rw [abs_le] at h1 h2 ⊢
      constructor <;> linarith [h1.1, h1.2, h2.1, h2.2])
  intro t hbt htc
  obtain ⟨N, hN, c1, c2⟩ := hwin t hbt htc
  refine ⟨N, hN, ?_⟩
  have hNa1 : (Na : ℝ) ≤ N := by exact_mod_cast hNab.trans c1
  have hN1 : (N : ℝ) ≤ Nb + 1 := by exact_mod_cast c2
  have htr : 0 ≤ 3 * (2 * g + lam) * (tb - ta) :=
    mul_nonneg (by positivity) (sub_nonneg.2 hab)
  rw [abs_le] at hNa' ⊢
  constructor
  · nlinarith [hNa'.1, hNa'.2]
  · nlinarith [hNa'.1, hNa'.2]

variable {G₁ G₂ G₃ G₄ G₅ G₆ G : Matrix ν ν ℂ}

omit [Nonempty ν] in
/-- ★★ **The drift rate on a fibre of the six-pointer arena.** If the six conserved profile
values are at most `γ ρ`, the six observables and `G` have norm at most `1`, and the strength
`z'` is at most `γ` and within `7 γ ρ` of `z`: the drift rate up to `t_c ≤ T` is at most
`ρ (24 γ² T + 14 γ)`. -/
theorem fibre6_rate_le {a b c d u v z z' γ ρ T tc : ℝ} (ha : |a| ≤ γ * ρ) (hb : |b| ≤ γ * ρ)
    (hc : |c| ≤ γ * ρ) (hd : |d| ≤ γ * ρ) (hu : |u| ≤ γ * ρ) (hv : |v| ≤ γ * ρ)
    (h₁ : ‖G₁‖ ≤ 1) (h₂ : ‖G₂‖ ≤ 1) (h₃ : ‖G₃‖ ≤ 1) (h₄ : ‖G₄‖ ≤ 1) (h₅ : ‖G₅‖ ≤ 1)
    (h₆ : ‖G₆‖ ≤ 1) (hG : ‖G‖ ≤ 1) (hz' : |z'| ≤ γ) (hzz : |z' - z| ≤ γ * (7 * ρ))
    (hρ : 0 ≤ ρ) (htc0 : 0 ≤ tc) (htc : tc ≤ T) :
    4 * |z'| * ‖G‖ * tc * ‖fibreH6 H G₁ G₂ G₃ G₄ G₅ G₆ a b c d u v - H‖
        + 2 * |z' - z| * ‖G‖
      ≤ ρ * (24 * γ ^ 2 * T + 14 * γ) := by
  have hγ : 0 ≤ γ := (abs_nonneg z').trans hz'
  have hT : 0 ≤ T := htc0.trans htc
  have hγρ : 0 ≤ γ * ρ := mul_nonneg hγ hρ
  have p : ∀ {x : ℝ} {K : Matrix ν ν ℂ}, |x| ≤ γ * ρ → ‖K‖ ≤ 1 → |x| * ‖K‖ ≤ γ * ρ :=
    fun hx hK => by
      have := mul_le_mul hx hK (norm_nonneg _) hγρ
      linarith
  have hE : ‖fibreH6 H G₁ G₂ G₃ G₄ G₅ G₆ a b c d u v - H‖ ≤ 6 * (γ * ρ) := by
    have := norm_fibreH6_sub_le H G₁ G₂ G₃ G₄ G₅ G₆ a b c d u v
    linarith only [this, p ha h₁, p hb h₂, p hc h₃, p hd h₄, p hu h₅, p hv h₆]
  have hE0 : 0 ≤ ‖fibreH6 H G₁ G₂ G₃ G₄ G₅ G₆ a b c d u v - H‖ := norm_nonneg _
  have hz0 : 0 ≤ |z'| := abs_nonneg _
  have hG0 : 0 ≤ ‖G‖ := norm_nonneg _
  have s1 : |z'| * ‖G‖ ≤ γ * 1 := mul_le_mul hz' hG hG0 hγ
  have s2 : |z'| * ‖G‖ * tc ≤ γ * 1 * T := mul_le_mul s1 htc htc0 (by positivity)
  have s3 : |z'| * ‖G‖ * tc * ‖fibreH6 H G₁ G₂ G₃ G₄ G₅ G₆ a b c d u v - H‖
      ≤ γ * 1 * T * (6 * (γ * ρ)) := mul_le_mul s2 hE hE0 (by positivity)
  have s4 : |z' - z| * ‖G‖ ≤ γ * (7 * ρ) * 1 :=
    mul_le_mul hzz hG hG0 (mul_nonneg hγ (by linarith only [hρ]))
  have e : 4 * (γ * 1 * T * (6 * (γ * ρ))) + 2 * (γ * (7 * ρ) * 1)
      = ρ * (24 * γ ^ 2 * T + 14 * γ) := by ring
  linarith only [s3, s4, e]

end Pointer

/-! ### Reading bounds -/

/-- ★★ **A count bound with a slack as a reading bound.** For a clock of the family read at a
meeting at `T = τ Q k`: if the rate `R` is between `ρ` and `ρ + 10⁻⁶/k` of `16/Q` and the count
`N` has `|2π N − R t_a| ≤ 2π (6 (16/(10 Q)) (t_b − t_a) + 7/2) + x`, `t_a = T − T/(D k)`,
`t_b = T − T/(W k)`, then `N` times the rest tick is within
`Q (famMovB τ D W + (ρ − 4/5) τ/D) + x/(16/Q)` of `ρ T`. -/
theorem reading_of_count {Q k τ D W : ℝ} (hQ : 0 < Q) (hk : 1 ≤ k) (hτ : 0 < τ) (hD : 1 ≤ D)
    (hDW : D ≤ W) {ρ R x : ℝ} (hρ : 4 / 5 ≤ ρ) (hr1 : ρ * (16 / Q) ≤ R)
    (hr2 : R ≤ (ρ + 1 / (10 ^ 6 * k)) * (16 / Q)) {N : ℕ}
    (hb : |(N : ℝ) * (2 * Real.pi) - R * (τ * Q * k - τ * Q * k / (D * k))|
      ≤ 2 * Real.pi * (6 * (16 / (10 * Q))
          * (τ * Q * k - τ * Q * k / (W * k) - (τ * Q * k - τ * Q * k / (D * k))) + 7 / 2)
        + x) :
    |(N : ℝ) * (2 * Real.pi / (16 / Q)) - ρ * (τ * Q * k)|
      ≤ Q * (famMovB τ D W + (ρ - 4 / 5) * (τ / D)) + x / (16 / Q) := by
  have hk0 : 0 < k := by linarith
  have hD0 : 0 < D := by linarith
  have hW0 : 0 < W := by linarith
  have hΔ0 : (0 : ℝ) < 16 / Q := by positivity
  set T : ℝ := τ * Q * k with hT
  have hT0 : 0 < T := by positivity
  set ta := T - T / (D * k) with hta
  have hTDe : T / (D * k) = τ * Q / D := by
    rw [hT]
    field_simp
  have hta0 : 0 ≤ ta := by
    rw [hta]
    have : T / (D * k) ≤ T := div_le_self hT0.le (by nlinarith)
    linarith
  have hr1' : ρ ≤ R / (16 / Q) := by rw [le_div_iff₀ hΔ0]; linarith
  have hr2' : R / (16 / Q) ≤ ρ + 1 / (10 ^ 6 * k) := by rw [div_le_iff₀ hΔ0]; linarith
  have k1 : |((N : ℝ) * (2 * Real.pi) - R * ta) / (16 / Q)|
      ≤ (2 * Real.pi * (6 * (16 / (10 * Q)) * (T - T / (W * k) - ta) + 7 / 2) + x)
        / (16 / Q) := by
    rw [abs_div, abs_of_pos hΔ0]
    exact div_le_div_of_nonneg_right hb hΔ0.le
  have hB1 : (2 * Real.pi * (6 * (16 / (10 * Q)) * (T - T / (W * k) - ta) + 7 / 2) + x)
        / (16 / Q)
      = Q * (2 * Real.pi * (6 * (16 / 10) * τ * (1 / D - 1 / W) + 7 / 2) / 16)
        + x / (16 / Q) := by
    rw [hta, hT]
    field_simp
    ring
  have p1 := mul_le_mul_of_nonneg_right hr1' hta0
  have p2 := mul_le_mul_of_nonneg_right hr2' hta0
  rw [add_mul] at p2
  have p3 : 1 / (10 ^ 6 * k) * ta ≤ 1 / (10 ^ 6 * k) * T :=
    mul_le_mul_of_nonneg_left (by rw [hta]; have : 0 ≤ T / (D * k) := by positivity
                                  linarith) (by positivity)
  have p4 : 1 / (10 ^ 6 * k) * T = τ * Q / 10 ^ 6 := by
    rw [hT]
    field_simp
  have k2 : |R / (16 / Q) * ta - ρ * T| ≤ ρ * (τ * Q / D) + τ * Q / 10 ^ 6 := by
    have e : T - ta = τ * Q / D := by rw [hta, hTDe]; ring
    have eρ : ρ * ta = ρ * T - ρ * (τ * Q / D) := by rw [← e]; ring
    have hτQ : (0 : ℝ) ≤ τ * Q / 10 ^ 6 := by positivity
    have hρD : 0 ≤ ρ * (τ * Q / D) := mul_nonneg (by linarith) (by positivity)
    rw [abs_le]
    constructor <;> linarith
  have eX : (N : ℝ) * (2 * Real.pi / (16 / Q)) - ρ * T
      = ((N : ℝ) * (2 * Real.pi) - R * ta) / (16 / Q) + (R / (16 / Q) * ta - ρ * T) := by
    field_simp
    ring
  rw [eX]
  refine (abs_add_le _ _).trans ?_
  have eB : Q * (famMovB τ D W + (ρ - 4 / 5) * (τ / D)) + x / (16 / Q)
      = Q * (2 * Real.pi * (6 * (16 / 10) * τ * (1 / D - 1 / W) + 7 / 2) / 16)
        + x / (16 / Q) + (ρ * (τ * Q / D) + τ * Q / 10 ^ 6) := by
    unfold famMovB
    ring
  rw [eB, ← hB1]
  linarith

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- ★ The triangle's inequalities from six readings, each `Q` wider than in
`gate_triangle_bounds`. -/
theorem gate_triangle_bounds_wide {Q k : ℝ} (hQ : 0 < Q) (hk : 0 < k) {n : E} (hn : ‖n‖ = 1)
    {p q s : ℝ × E} (hpq : q - p = (2560 * Q * k, (2560 * Q * k) • ((3 / 5 : ℝ) • n)))
    (hqs : s - q = (2560 * Q * k, (2560 * Q * k) • (-((3 / 5 : ℝ) • n))))
    {aP aQ bQ bS cP cS : ℝ}
    (hAp : |aP - 4 / 5 * (1000 * Q * k)| ≤ 7 * Q) (hAq : |aQ - 4 / 5 * (3560 * Q * k)| ≤ 5 * Q)
    (hBq : |bQ - 4 / 5 * (3560 * Q * k)| ≤ 5 * Q) (hBs : |bS - 4 / 5 * (6120 * Q * k)| ≤ 8 * Q)
    (hCp : |cP - 1000 * Q * k| ≤ 8 * Q) (hCs : |cS - 6120 * Q * k| ≤ 8 * Q) :
    |(aQ - aP) - properTime (q - p)| ≤ 12 * Q ∧ |(bS - bQ) - properTime (s - q)| ≤ 13 * Q
      ∧ |(cS - cP) - properTime (s - p)| ≤ 16 * Q
      ∧ 1024 * Q * k - 41 * Q ≤ (cS - cP) - (aQ - aP) - (bS - bQ) := by
  have hT : (0 : ℝ) < 2560 * Q * k := by positivity
  have a1 := abs_le.1 hAp
  have a2 := abs_le.1 hAq
  have a3 := abs_le.1 hBq
  have a4 := abs_le.1 hBs
  have a5 := abs_le.1 hCp
  have a6 := abs_le.1 hCs
  have hA : |(aQ - aP) - 4 / 5 * (2560 * Q * k)| ≤ 12 * Q := by
    rw [abs_le]
    constructor <;> linarith
  have hB : |(bS - bQ) - 4 / 5 * (2560 * Q * k)| ≤ 13 * Q := by
    rw [abs_le]
    constructor <;> linarith
  have h1 := (slowed_reading_interval hn hT hpq hA).2.1
  have hqs' : s - q = (2560 * Q * k, (2560 * Q * k) • ((3 / 5 : ℝ) • (-n))) := by
    rw [hqs, smul_neg (3 / 5 : ℝ) n]
  have h2 := (slowed_reading_interval (by rwa [norm_neg]) hT hqs' hB).2.1
  have hps := properTime_out_back hT.le hpq hqs
  have h3 : |(cS - cP) - properTime (s - p)| ≤ 16 * Q := by
    rw [hps, abs_le]
    constructor <;> linarith
  have hgap := twin_readings_gap hT.le hpq hqs h1 h2 h3
  have hu : ‖(3 / 5 : ℝ) • n‖ = 3 / 5 := by
    rw [norm_smul, hn, mul_one, Real.norm_eq_abs, abs_of_pos (by norm_num)]
  rw [hu, sqrt_one_sub_three_fifths_sq] at hgap
  exact ⟨h1, h2, h3, by linarith⟩

/-! ### The norm of an observable of two of three carriers -/

section Norm

variable {ι κ μ T : Type*} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]
  [Fintype μ] [DecidableEq μ] [Fintype T] [DecidableEq T]

/-- An observable of two of three carriers that is a Hermitian idempotent times a Hermitian
involution has norm at most `1` on the three. -/
theorem norm_pairObs_idem_invol_le_one (σ : (ι × κ) × μ ≃ T)
    {P U : Matrix (ι × κ) (ι × κ) ℂ} (hP : P.IsHermitian) (hPP : P * P = P)
    (hU : U.IsHermitian) (hUU : U * U = 1) : ‖pairObs (μ := μ) σ (P * U)‖ ≤ 1 := by
  have hmul : ∀ X Y : Matrix (ι × κ) (ι × κ) ℂ,
      pairObs (μ := μ) σ (X * Y) = pairObs (μ := μ) σ X * pairObs (μ := μ) σ Y := fun X Y => by
    have h := Matrix.mul_kronecker_mul X Y (1 : Matrix μ μ ℂ) (1 : Matrix μ μ ℂ)
    rw [one_mul] at h
    unfold pairObs
    rw [h]
    simp [Matrix.reindex_apply, Matrix.submatrix_mul_equiv]
  have hone : pairObs (μ := μ) σ (1 : Matrix (ι × κ) (ι × κ) ℂ) = 1 := by
    unfold pairObs
    rw [Matrix.one_kronecker_one]
    simp [Matrix.reindex_apply]
  rw [hmul]
  exact norm_idem_mul_invol_le_one (pairObs_isHermitian σ hP) (by rw [← hmul, hPP])
    (pairObs_isHermitian σ hU) (by rw [← hmul, hUU, hone])

end Norm

end CSD.RecordLayer
