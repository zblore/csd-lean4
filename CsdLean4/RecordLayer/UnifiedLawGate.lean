/-
Copyright (c) 2026 Zayn Blore. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zayn Blore
-/
module

public import CsdLean4.RecordLayer.UnifiedLawFlow

/-!
# The flow with a law behind the coincidence gate: the gated count is the clock's

**Category:** 7-SigmaLayer (the record layer). BACKLOG #444, fifty-first brick: UD-360's flow on
the composite carrier of a messenger and a clock, behind the route's coincidence gate, for the
rate-law comparison of obligation UO-18. No new assumption.

`coincFlow` (#393) is the flow of `−2⟨A₀ ⊗ 1 + 1 ⊗ C₀⟩ − 2 f(θ₂)⟨G₁⟩ − 2 h(ψ₂)⟨G₂⟩`. Here the
last term is `Φ(−2⟨G₂⟩) h(ψ₂)` for a `C^∞` law `Φ`. On a fibre where both profiles vanish, from
a product ray, the carriers move by their uncoupled propagators and the last pointer advances
by `h'(ψ₂) ∫ Φ(−2⟨G₂⟩)`. With `G₂ = gateOp r Y`, the reading is the clock's own reading of `Y`
while the gate is open, within twice the weight outside the relation, and is within twice the
weight inside it of zero while the gate is closed. A Lipschitz law passes those errors on.

* `abs_law_integral_sub_le`, `abs_lawShift_sub_le` — a Lipschitz law of two readings within
  `η` of each other; the displacement over `[s, t]` from a bound of the reading;
* `sqLaw_lipschitz` — the squares law is Lipschitz with constant `2`;
* `coincLawFlow`, `coincLawShift` — the flow and the last pointer's lifted displacement;
* `coincLawFlow_id` — for `Φ = id` the flow is `coincFlow`;
* ★★ `coincLawFlow_prodRay` — **the flow from a product ray, on a fibre where both profiles
  vanish**, in closed form;
* ★★★ `coincLawFlow_gated_reading` — **the gated count with an odd Lipschitz law is the
  clock's**: counts `N_a` at `t_a` with `|2π N_a − R t_a| ≤ 2π`, `N_b` at `t_b` with
  `N_a ≤ N_b ≤ N_a + 6 K |z| (t_b − t_a) + 3/2`, and at every flow time of `[t_b, t_c]` a
  count `N` with `|2π N − R t_a| ≤ 2π (6 K |z| (t_b − t_a) + 7/2)`.

## Exact scope

* **Symbolic.** The clock's own reading `−2⟨Y⟩ = −α sin(R u)` within `η` up to `t_a`, the
  weights outside and inside the relation, and the six conditions of the thresholds on the
  profile `(−z/R) P` are hypotheses. No messenger, clock and law are exhibited with values
  here; UD-361's instance has no gate.
* **Odd, Lipschitz, `C^∞` laws that are nonnegative on `[0, α]`.** The constant `K` enters the
  errors and the bound on the count after `t_a`.
* **The fibres where both profiles vanish; a product ray; flow times**, as #393 and #394.
* **The count reads the clock's rate `R`**, as the linear law's does (UD-148). It is not a
  moving clock's reading, a five-clock check or a rejection. UO-18 is not met.

References: `specs/future-work.md` (records to spacetime); `specs/BACKLOG.md` #444;
`specs/unified-record-spacetime-plan.md` (UA-5, UA-12, UA-18, UO-18, UD-148, UD-359, UD-360);
`LF4/LawStepFlow.lean` (`lawFlow`, `lawFlow_of_lift_eq_zero`);
`RecordLayer/UnifiedOddRateLaw.lean` (`oddLaw_gated_count`, `sqLaw`);
`RecordLayer/UnifiedCoincidenceFlow.lean` (`coincFlow`, `coincShift`,
`arenaKick_idxFreeU_composite`); `RecordLayer/UnifiedGatedReading.lean`
(`coincFlow_gated_reading`, `abs_arenaObs_gateOp_prodRay_le`,
`abs_arenaObs_gateOp_prodRay_sub_le`).
-/

@[expose] public section

noncomputable section

open CSD.CV CSD.LF4 Projectivization Matrix.UnitaryGroup MeasureTheory NormedSpace Set
open scoped Manifold ContDiff Matrix Matrix.Norms.L2Operator LinearAlgebra.Projectivization
open scoped Topology Kronecker

namespace CSD.RecordLayer

/-! ### A Lipschitz law of a reading -/

section Lipschitz

variable {Φ : ℝ → ℝ} {K : ℝ}

/-- **A Lipschitz law of two readings within `η` of each other**: the accumulated laws over
`[s, t]` differ by at most `K η (t − s)`. -/
theorem abs_law_integral_sub_le (hΦ : Continuous Φ) (hK : ∀ x y, |Φ x - Φ y| ≤ K * |x - y|)
    {ρ ρ' : ℝ → ℝ} (hρ : Continuous ρ) (hρ' : Continuous ρ') {η s t : ℝ} (hst : s ≤ t)
    (h : ∀ u, s ≤ u → u ≤ t → |ρ u - ρ' u| ≤ η) :
    |(∫ u in s..t, Φ (ρ u)) - ∫ u in s..t, Φ (ρ' u)| ≤ K * η * (t - s) := by
  have hK0 : 0 ≤ K := (abs_nonneg _).trans (by simpa using hK 0 1)
  have hi : ∀ σ : ℝ → ℝ, Continuous σ →
      IntervalIntegrable (fun u : ℝ => Φ (σ u)) volume s t :=
    fun σ hσ => (hΦ.comp hσ).intervalIntegrable _ _
  rw [← intervalIntegral.integral_sub (hi ρ hρ) (hi ρ' hρ')]
  have hI := intervalIntegral.norm_integral_le_of_norm_le_const (a := s) (b := t)
    (C := K * η) (f := fun u : ℝ => Φ (ρ u) - Φ (ρ' u)) (fun u hu => by
      rw [Set.uIoc_of_le hst] at hu
      rw [Real.norm_eq_abs]
      exact (hK _ _).trans (mul_le_mul_of_nonneg_left (h u hu.1.le hu.2) hK0))
  rwa [Real.norm_eq_abs, abs_of_nonneg (sub_nonneg.2 hst)] at hI

/-- **The displacement over `[s, t]` from a bound of the reading**, for an odd Lipschitz
law. -/
theorem abs_lawShift_sub_le (hΦ : Continuous Φ) (hΦo : ∀ x, Φ (-x) = -Φ x)
    (hK : ∀ x y, |Φ x - Φ y| ≤ K * |x - y|) {ρ : ℝ → ℝ} (hρ : Continuous ρ) (z : ℝ)
    {M s t : ℝ} (hst : s ≤ t) (h : ∀ u, s ≤ u → u ≤ t → |ρ u| ≤ M) :
    |z * (∫ u in (0 : ℝ)..t, Φ (ρ u)) - z * ∫ u in (0 : ℝ)..s, Φ (ρ u)|
      ≤ |z| * K * M * (t - s) := by
  have h0 : Φ 0 = 0 := by
    have := hΦo 0
    rw [neg_zero] at this
    linarith
  have hi : ∀ x y : ℝ, IntervalIntegrable (fun u : ℝ => Φ (ρ u)) volume x y :=
    fun x y => (hΦ.comp hρ).intervalIntegrable _ _
  have hI := abs_law_integral_sub_le hΦ hK hρ (continuous_const (y := (0 : ℝ))) hst
    (fun u h1 h2 => by rw [sub_zero]; exact h u h1 h2)
  simp only [h0, intervalIntegral.integral_const, smul_zero, sub_zero] at hI
  rw [← mul_sub, intervalIntegral.integral_interval_sub_left (hi 0 t) (hi 0 s), abs_mul]
  calc |z| * |∫ u in s..t, Φ (ρ u)| ≤ |z| * (K * M * (t - s)) :=
        mul_le_mul_of_nonneg_left hI (abs_nonneg z)
    _ = |z| * K * M * (t - s) := by ring

/-- The squares law is Lipschitz with constant `2`. -/
theorem sqLaw_lipschitz (x y : ℝ) : |sqLaw x - sqLaw y| ≤ 2 * |x - y| := by
  have hx : (0 : ℝ) < 1 + x ^ 2 := by positivity
  have hy : (0 : ℝ) < 1 + y ^ 2 := by positivity
  have hD : (0 : ℝ) < (1 + x ^ 2) * (1 + y ^ 2) := mul_pos hx hy
  have key : sqLaw x - sqLaw y
      = 2 * (x - y) * ((1 - x * y) / ((1 + x ^ 2) * (1 + y ^ 2))) := by
    unfold sqLaw
    field_simp
    ring
  have hq : |(1 - x * y) / ((1 + x ^ 2) * (1 + y ^ 2))| ≤ 1 := by
    rw [abs_div, abs_of_pos hD, div_le_one hD, abs_le]
    constructor <;> nlinarith [sq_nonneg (x + y), sq_nonneg (x - y), sq_nonneg (x * y)]
  rw [key, abs_mul, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
  calc 2 * |x - y| * |(1 - x * y) / ((1 + x ^ 2) * (1 + y ^ 2))|
      ≤ 2 * |x - y| * 1 := mul_le_mul_of_nonneg_left hq (by positivity)
    _ = 2 * |x - y| := mul_one _

end Lipschitz

/-! ### The flow on the composite carrier -/

section PairFlow

variable {ι κ : Type*} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ] {a b : ℕ}
  (e₁ : ι ≃ Fin (a + 1)) (e₂ : κ ≃ Fin (b + 1)) {f h : ℝ → ℝ}
  {A₀ : Matrix ι ι ℂ} {C₀ : Matrix κ κ ℂ} {G₁ G₂ : Matrix (ι × κ) (ι × κ) ℂ} {Φ : ℝ → ℝ}

/-- **The joint flow of a composite carrier with two pointers, the last one driven by a law**:
the flow, for the form of `ℂℙ^N × T² × T²`, of
`−2⟨A₀ ⊗ 1 + 1 ⊗ C₀⟩ − 2 f(θ₂)⟨G₁⟩ + Φ(−2⟨G₂⟩) h(ψ₂)`. -/
noncomputable def coincLawFlow (A₀ : Matrix ι ι ℂ) (C₀ : Matrix κ κ ℂ)
    (G₁ G₂ : Matrix (ι × κ) (ι × κ) ℂ) (hΦ : ContDiff ℝ ∞ Φ) (hf : Function.Periodic f 1)
    (hh : Function.Periodic h 1) (hc : ContDiff ℝ ∞ f) (hch : ContDiff ℝ ∞ h) (t : ℝ) :
    EchoSigma (a * (b + 1) + b) → EchoSigma (a * (b + 1) + b) :=
  lawFlow
    (Matrix.reindex (prodIdx e₁ e₂) (prodIdx e₁ e₂) (compositeH A₀ C₀))
    (Matrix.reindex (prodIdx e₁ e₂) (prodIdx e₁ e₂) G₁)
    (Matrix.reindex (prodIdx e₁ e₂) (prodIdx e₁ e₂) G₂) hΦ hf hh hc hch t

omit [Fintype ι] [Fintype κ] in
/-- **The check.** For the identity law the flow is `coincFlow`. -/
theorem coincLawFlow_id (A₀ : Matrix ι ι ℂ) (C₀ : Matrix κ κ ℂ)
    (G₁ G₂ : Matrix (ι × κ) (ι × κ) ℂ) (hf : Function.Periodic f 1)
    (hh : Function.Periodic h 1) (hc : ContDiff ℝ ∞ f) (hch : ContDiff ℝ ∞ h) (t : ℝ) :
    coincLawFlow e₁ e₂ A₀ C₀ G₁ G₂ (Φ := fun y => y) contDiff_id hf hh hc hch t
      = coincFlow e₁ e₂ A₀ C₀ G₁ G₂ hf hh hc hch t :=
  rfl

/-- **The last pointer's lifted displacement from a product ray**, on a fibre where both
profiles vanish: `z` times the accumulated law of `−2⟨G⟩` along the two carriers' uncoupled
orbits. -/
noncomputable def coincLawShift (hA : A₀.IsHermitian) (hC : C₀.IsHermitian) (Φ : ℝ → ℝ)
    (G : Matrix (ι × κ) (ι × κ) ℂ) (z : ℝ) (p : GenArena ι) (q : GenArena κ) (t : ℝ) : ℝ :=
  z * ∫ s in (0 : ℝ)..t, Φ (-2 * arenaObs G
    (prodRay (arenaKick (idxFreeU hA s) p) (arenaKick (idxFreeU hC s) q)))

/-- For the identity law the displacement is `coincShift`. -/
theorem coincLawShift_id (hA : A₀.IsHermitian) (hC : C₀.IsHermitian)
    (G : Matrix (ι × κ) (ι × κ) ℂ) (z : ℝ) (p : GenArena ι) (q : GenArena κ) (t : ℝ) :
    coincLawShift hA hC (fun y => y) G z p q t = coincShift hA hC G z p q t := by
  unfold coincLawShift coincShift
  rw [intervalIntegral.integral_const_mul]
  ring

/-- ★★ **The flow from a product ray, on a fibre where both profiles vanish.** The carrier
stays a product ray, each carrier moving by its own uncoupled propagator; the first pointer
advances by `coincShift` of its observable and the last by `coincLawShift`. -/
theorem coincLawFlow_prodRay (hA : A₀.IsHermitian) (hC : C₀.IsHermitian)
    (hG₁ : G₁.IsHermitian) (hΦ : ContDiff ℝ ∞ Φ) (hf : Function.Periodic f 1)
    (hh : Function.Periodic h 1) (hc : ContDiff ℝ ∞ f) (hch : ContDiff ℝ ∞ h) (t : ℝ)
    (p : GenArena ι) (q : GenArena κ) {θ ψ : KTorus} (hθ : hf.lift θ.2 = 0)
    (hψ : hh.lift ψ.2 = 0) :
    coincLawFlow e₁ e₂ A₀ C₀ G₁ G₂ hΦ hf hh hc hch t
        ((idxArenaEquiv (prodIdx e₁ e₂) (prodRay p q), θ), ψ)
      = ((idxArenaEquiv (prodIdx e₁ e₂)
            (prodRay (arenaKick (idxFreeU hA t) p) (arenaKick (idxFreeU hC t) q)),
          (θ.1 + ((coincShift hA hC G₁ (hf.deriv_periodic.lift θ.2) p q t : ℝ)
            : AddCircle (1 : ℝ)), θ.2)),
         (ψ.1 + ((coincLawShift hA hC Φ G₂ (hh.deriv_periodic.lift ψ.2) p q t : ℝ)
            : AddCircle (1 : ℝ)), ψ.2)) := by
  have hH := compositeH_isHermitian hA hC
  have key : ∀ s, Matrix.schrodingerUnitary (coupledMatrix_isHermitian
        (hH.reindex (prodIdx e₁ e₂)) (hG₁.reindex (prodIdx e₁ e₂)) hf θ.2) s
        • (idxArenaEquiv (prodIdx e₁ e₂) (prodRay p q) : CPN (a * (b + 1) + b + 1))
      = idxArenaEquiv (prodIdx e₁ e₂)
          (prodRay (arenaKick (idxFreeU hA s) p) (arenaKick (idxFreeU hC s) q)) := fun s => by
    rw [← idxArenaEquiv_kick (prodIdx e₁ e₂) hH hG₁ hf θ.2 s,
      idxCarrierU_of_lift_eq_zero hH hG₁ hf hθ, arenaKick_idxFreeU_composite]
  have hfst : hf.deriv_periodic.lift θ.2
        * coupledAccum (hH.reindex (prodIdx e₁ e₂)) (hG₁.reindex (prodIdx e₁ e₂)) hf θ.2
          (idxArenaEquiv (prodIdx e₁ e₂) (prodRay p q)) t
      = coincShift hA hC G₁ (hf.deriv_periodic.lift θ.2) p q t := by
    unfold coupledAccum coincShift
    simp only [key, schrodingerHamiltonian_reindex]
    rw [intervalIntegral.integral_const_mul]
    ring
  rw [coincLawFlow, lawFlow_of_lift_eq_zero (hH.reindex (prodIdx e₁ e₂))
    (hG₁.reindex (prodIdx e₁ e₂)) hΦ hf hh hc hch t _ θ hψ, hfst]
  simp only [key, schrodingerHamiltonian_reindex, coincLawShift]

end PairFlow

/-! ### The gated reading -/

section Reading

variable {ι κ S : Type*} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ] [Fintype S]
  [DecidableEq S] {a b : ℕ} (e₁ : ι ≃ Fin (a + 1)) (e₂ : κ ≃ Fin (b + 1)) {f h : ℝ → ℝ}
  (σ : ι → S) (τ : κ → S) (r : S → S → Prop) [DecidableRel r]
  {A₀ : Matrix ι ι ℂ} {C₀ : Matrix κ κ ℂ} {G₁ : Matrix (ι × κ) (ι × κ) ℂ} {Y : Matrix κ κ ℂ}
  {Φ : ℝ → ℝ}

/-- ★★★ **The gated count with an odd Lipschitz law is the clock's.** For `coincLawFlow` with
its last pointer coupled to `gateOp r Y` through a `C^∞` odd law `Φ`, Lipschitz with constant
`K` and nonnegative on `[0, α]`, from a product ray on a fibre where both profiles vanish,
`z ≤ 0` the derivative of the last pointer's profile. Suppose that up to `t_a` the two
carriers have weight at most `ε` outside the relation and the clock's own reading `−2⟨Y⟩` is
within `η` of `−α sin(R u)`, and that on `[t_b, t_c]` they have weight at most `ε` inside the
relation with `2 K |z| ε (t_c − t_b) ≤ 1/6`. Then, under the thresholds' conditions on the
profile `(−z/R) P` with the error `|z| K (2ε + η) t_a`, the pointer has a count `N_a` at `t_a`
with `|2π N_a − R t_a| ≤ 2π`; a count `N_b` at `t_b` with
`N_a ≤ N_b ≤ N_a + 6 K |z| (t_b − t_a) + 3/2`; and at every flow time of `[t_b, t_c]` a count
`N` that is `N_b` or `N_b + 1`, with `|2π N − R t_a| ≤ 2π (6 K |z| (t_b − t_a) + 7/2)`. -/
theorem coincLawFlow_gated_reading (hA : A₀.IsHermitian) (hC : C₀.IsHermitian)
    (hG₁ : G₁.IsHermitian)
    (hY : ∀ s' (q : GenArena κ), |arenaObs (siteSel τ s' * Y) q| ≤ arenaObs (siteSel τ s') q)
    (hΦ : ContDiff ℝ ∞ Φ) (hΦo : ∀ x, Φ (-x) = -Φ x) {K : ℝ}
    (hK : ∀ x y, |Φ x - Φ y| ≤ K * |x - y|) {α : ℝ} (hα : 0 ≤ α)
    (hΦp : ∀ x, 0 ≤ x → x ≤ α → 0 ≤ Φ x)
    (hf : Function.Periodic f 1) (hh : Function.Periodic h 1) (hc : ContDiff ℝ ∞ f)
    (hch : ContDiff ℝ ∞ h) (p : GenArena ι) (q : GenArena κ) {θ ψ : KTorus}
    (hθ : hf.lift θ.2 = 0) (hψ : hh.lift ψ.2 = 0) (hz : hh.deriv_periodic.lift ψ.2 ≤ 0)
    {R c d η ε ta tb tc : ℝ} (hR : 0 < R) (hd : -1 < d) (hdc : d ≤ c) (hc1 : c ≤ 1)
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
    (h₁ : |hh.deriv_periodic.lift ψ.2| * K * (2 * ε + η) * ta < rep ψ.1)
    (h₂ : rep ψ.1 + |hh.deriv_periodic.lift ψ.2| * K * (2 * ε + η) * ta ≤ 1 / 6)
    (h₃ : 1 / 6 < rep ψ.1 + -hh.deriv_periodic.lift ψ.2 / R * lawProfile Φ α c
      - |hh.deriv_periodic.lift ψ.2| * K * (2 * ε + η) * ta)
    (h₄ : rep ψ.1 + -hh.deriv_periodic.lift ψ.2 / R * lawProfile Φ α c
      + |hh.deriv_periodic.lift ψ.2| * K * (2 * ε + η) * ta ≤ 1 / 3)
    (h₅ : 1 / 3 < rep ψ.1 + -hh.deriv_periodic.lift ψ.2 / R * lawProfile Φ α d
      - |hh.deriv_periodic.lift ψ.2| * K * (2 * ε + η) * ta)
    (h₆ : rep ψ.1 + -hh.deriv_periodic.lift ψ.2 / R * lawProfile Φ α (-1)
      + |hh.deriv_periodic.lift ψ.2| * K * (2 * ε + η) * ta ≤ 5 / 6) :
    ∃ Na Nb : ℕ,
      IsTickCount {x : EchoSigma (a * (b + 1) + b) | x.2 ∈ readyArc 2}
          {x : EchoSigma (a * (b + 1) + b) | x.2 ∈ displayArc}
          (fun t => coincLawFlow e₁ e₂ A₀ C₀ G₁ (gateOp σ τ r Y) hΦ hf hh hc hch t
            ((idxArenaEquiv (prodIdx e₁ e₂) (prodRay p q), θ), ψ)) ta Na
        ∧ |(Na : ℝ) * (2 * Real.pi) - R * ta| ≤ 2 * Real.pi
        ∧ IsTickCount {x : EchoSigma (a * (b + 1) + b) | x.2 ∈ readyArc 2}
            {x : EchoSigma (a * (b + 1) + b) | x.2 ∈ displayArc}
            (fun t => coincLawFlow e₁ e₂ A₀ C₀ G₁ (gateOp σ τ r Y) hΦ hf hh hc hch t
              ((idxArenaEquiv (prodIdx e₁ e₂) (prodRay p q), θ), ψ)) tb Nb
        ∧ Na ≤ Nb
        ∧ (Nb : ℝ) ≤ Na + 6 * K * |hh.deriv_periodic.lift ψ.2| * (tb - ta) + 3 / 2
        ∧ ∀ t, tb ≤ t → t ≤ tc →
            ∃ N, IsTickCount {x : EchoSigma (a * (b + 1) + b) | x.2 ∈ readyArc 2}
                {x : EchoSigma (a * (b + 1) + b) | x.2 ∈ displayArc}
                (fun t => coincLawFlow e₁ e₂ A₀ C₀ G₁ (gateOp σ τ r Y) hΦ hf hh hc hch t
                  ((idxArenaEquiv (prodIdx e₁ e₂) (prodRay p q), θ), ψ)) t N
              ∧ Nb ≤ N ∧ N ≤ Nb + 1
              ∧ |(N : ℝ) * (2 * Real.pi) - R * ta|
                  ≤ 2 * Real.pi
                    * (6 * K * |hh.deriv_periodic.lift ψ.2| * (tb - ta) + 7 / 2) := by
  set z := hh.deriv_periodic.lift ψ.2 with hzdef
  have hπ := Real.pi_pos
  have hz0 : 0 ≤ |z| := abs_nonneg z
  have hzabs : |z| = -z := abs_of_nonpos hz
  have hK0 : 0 ≤ K := (abs_nonneg _).trans (by simpa using hK 0 1)
  have hΦc : Continuous Φ := hΦ.continuous
  -- the reading and its continuity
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
  have hD : ∀ t, coincLawShift hA hC Φ (gateOp σ τ r Y) z p q t
      = z * ∫ u in (0 : ℝ)..t, Φ (ρ u) := fun t => rfl
  -- the displacement while the gate is open
  have hopen' : ∀ t, 0 ≤ t → t ≤ ta →
      |coincLawShift hA hC Φ (gateOp σ τ r Y) z p q t
          - -z * ∫ s in (0 : ℝ)..t, Φ (α * Real.sin (R * s))|
        ≤ |z| * K * (2 * ε + η) * ta := by
    intro t ht0 htta
    have hσc : Continuous fun u : ℝ => -(α * Real.sin (R * u)) :=
      (continuous_const.mul (Real.continuous_sin.comp (continuous_const.mul continuous_id))).neg
    have hI := abs_law_integral_sub_le hΦc hK hρc hσc (η := 2 * ε + η) ht0
      (fun u hu0 hut => by
        have h1 := abs_arenaObs_gateOp_prodRay_sub_le σ τ r hY (arenaKick (idxFreeU hA u) p)
          (arenaKick (idxFreeU hC u) q)
        have h2 := hopen u hu0 (hut.trans htta)
        have h3 := hclock u hu0 (hut.trans htta)
        show |-2 * _ - -(α * Real.sin (R * u))| ≤ _
        rw [abs_le] at h1 h3 ⊢
        constructor <;> linarith [h1.1, h1.2, h3.1, h3.2])
    have e : ∫ u in (0 : ℝ)..t, Φ (-(α * Real.sin (R * u)))
        = -∫ u in (0 : ℝ)..t, Φ (α * Real.sin (R * u)) := by
      rw [← intervalIntegral.integral_neg]
      exact intervalIntegral.integral_congr fun u _ => hΦo _
    rw [sub_zero, e] at hI
    rw [hD, show z * (∫ u in (0 : ℝ)..t, Φ (ρ u))
        - -z * ∫ s in (0 : ℝ)..t, Φ (α * Real.sin (R * s))
      = z * ((∫ u in (0 : ℝ)..t, Φ (ρ u)) - -∫ u in (0 : ℝ)..t, Φ (α * Real.sin (R * u)))
      by ring, abs_mul]
    have hε2 : 0 ≤ 2 * ε + η := by linarith
    calc |z| * |(∫ u in (0 : ℝ)..t, Φ (ρ u)) - -∫ u in (0 : ℝ)..t, Φ (α * Real.sin (R * u))|
        ≤ |z| * (K * (2 * ε + η) * t) := mul_le_mul_of_nonneg_left hI hz0
      _ ≤ |z| * (K * (2 * ε + η) * ta) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left htta (by positivity)) hz0
      _ = |z| * K * (2 * ε + η) * ta := by ring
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
    (κ := -z) (δ := |z| * K * (2 * ε + η) * ta) (v := 2 * K * |z|)
    hΦc hΦo hα hΦp (by linarith) hR (by positivity) hd hdc hc1 hta hab hbc hγ hopen'
    h₁ h₂ h₃ h₄ h₅ h₆
    (fun s t _ hst _ => by
      have h := abs_lawShift_sub_le hΦc hΦo hK hρc z (M := 2) hst
        (fun u _ _ => (hρW u).trans (by linarith [hW1 u]))
      rw [hD, hD]
      linarith)
    (fun s t hbs hst htc => by
      have h := abs_lawShift_sub_le hΦc hΦo hK hρc z (M := 2 * ε) hst
        (fun u hsu hut => (hρW u).trans
          (by linarith [hclosed u (hbs.trans hsu) (hut.trans htc)]))
      have hmono : |z| * K * (2 * ε) * (t - s) ≤ |z| * K * (2 * ε) * (tc - tb) :=
        mul_le_mul_of_nonneg_left (by linarith) (by positivity)
      rw [hD, hD]
      linarith)
  have hNb'' : (Nb : ℝ) ≤ Na + 6 * K * |z| * (tb - ta) + 3 / 2 := by linarith
  refine ⟨Na, Nb, hNa, hNa', hNb, hNab, hNb'', fun t hbt htc => ?_⟩
  obtain ⟨N, hN, h1, h2⟩ := hwin t hbt htc
  refine ⟨N, hN, h1, h2, ?_⟩
  have hNa1 : (Na : ℝ) ≤ N := by exact_mod_cast hNab.trans h1
  have hN1 : (N : ℝ) ≤ Nb + 1 := by exact_mod_cast h2
  have htr : 0 ≤ 6 * K * |z| * (tb - ta) := by
    have : 0 ≤ tb - ta := sub_nonneg.2 hab
    positivity
  rw [abs_le] at hNa' ⊢
  constructor
  · nlinarith [hNa'.1, hNa'.2]
  · nlinarith [hNa'.1, hNa'.2]

end Reading

end CSD.RecordLayer

end
