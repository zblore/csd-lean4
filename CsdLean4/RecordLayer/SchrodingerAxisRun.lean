/-
Copyright (c) 2026 Zayn Blore. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zayn Blore
-/
module

public import CsdLean4.RecordLayer.SchrodingerGate
public import CsdLean4.RecordLayer.UnifiedTorusFamilyEther

/-!
# The route on the Schrödinger carrier: its own counts are rejected

**Category:** 7-SigmaLayer (the record layer). BACKLOG #444, forty-fourth brick: a run of the
route on the comparison carrier of UO-18's dispersion comparison (UD-350 to UD-354), in
symbolic form, along one axis. No new assumption.

A flat Schrödinger messenger leaves the origin along the first axis at the angular rate
`ω_m = (2π/L) c`, `c = 2J sin k₀`; a Schrödinger clock starts `a` sites ahead and moves the same
way at `ω_d = (2π/L) v`, `v = 2J_d sin k_d`, with `v < c`. The gate's conditions on the
predicted angles are derived here from explicit flow times: with the relative rate
`Ω = ω_m − ω_d`, the place's angle `φ = 2π a/L` and a margin `g` above the gate's edge, the boxes
are apart up to `t_a = (φ − g)/Ω` and near on `[t_a + Δ_b, t_a + Δ_c]`. So the clock's count
gives the reading `N · 2π/(μ₁ − μ₀)` within `B/(μ₁ − μ₀)` of `t_a`.

For two clocks of the moving group at `a < b` sites ahead the readings, scaled by `c` to the
messenger's unit, differ by `c (b − a)/(c − v)` within `2cB/(μ₁ − μ₀)`. The clocks are `b − a`
apart. When `v (b − a)/(c − v)` exceeds the errors, the spread is larger than the separation
plus `2e`, and the group's five-clock check rejects the readings (`not_fitsFive_of_spread`,
UD-348): no point of its chart fits them, whatever the other three clocks read.

* `cos_lt_cos_apart`, `cos_le_cos_near` — the gate's angle conditions from the times;
* ★★★ `torus_schr_axis_reading` — **one moving Schrödinger clock's reading**: a tick count `N`
  with `|N · 2π/(μ₁ − μ₀) − t_a| ≤ 2π (6|z| Δ_b + 7/2)/(μ₁ − μ₀)`, `t_a = (φ − g)/Ω`;
* ★★ `schr_spread_rejects` — **two such readings are rejected by the five-clock check**: the
  readings of two runs of `torus_schr_axis_reading`, one for each clock on the axis, scaled by
  `c`, admit no point of the moving group's chart once the margin condition holds. The two are
  composed for a run with values in the next brick.

## Exact scope

* **Symbolic.** The tails, the smallness conditions of the pointer and the margin condition
  `v (b − a)/(c − v) > errors` are hypotheses; no lattice, momenta and times are exhibited that
  meet them (the next brick). So the rejection is not yet shown for any run.
* **Two runs, two clocks, one axis.** The other three clocks of the group are not run; the
  check needs only the two on the axis. The places are the fabric's (the author's decision
  under UO-28) and are supplied in the group's frame, uncontracted.
* **Readings in flow time, scaled by the messenger's speed `c`**, so that the messenger has the
  speed `1` in the chart's unit (sites); the offset of the gate's edge is the same for both
  clocks and cancels in the spread.
* **UO-18 is not met**: the dispersion comparison is complete only once the values are given,
  and the couplings and rate-law comparisons are not begun.

References: `specs/BACKLOG.md` #444; `specs/unified-record-spacetime-plan.md` (UO-18, UO-28,
UD-348, UD-350 to UD-354); `RecordLayer/SchrodingerGate.lean` (`torus_schr_clock_reading`);
`RecordLayer/UnifiedTorusFamilyEther.lean` (`not_fitsFive_of_spread`);
`RecordLayer/UnifiedTorusMovingGate.lean` (`count_mul_rest_tick_sub_le`).
-/

@[expose] public section

noncomputable section

open CSD.CV CSD.LF4 Projectivization Matrix.UnitaryGroup MeasureTheory NormedSpace Set
open scoped Manifold ContDiff Matrix Matrix.Norms.L2Operator LinearAlgebra.Projectivization
open scoped Topology Kronecker

namespace CSD.RecordLayer

/-! ### The gate's conditions from the times -/

/-- Apart: an angle in `(w, π]` has its cosine below `cos w`. -/
theorem cos_lt_cos_apart {x w : ℝ} (hw : 0 ≤ w) (hx : w < x) (hxπ : x ≤ Real.pi) :
    Real.cos (-x) < Real.cos w := by
  rw [Real.cos_neg]
  exact Real.cos_lt_cos_of_nonneg_of_le_pi hw hxπ hx

/-- Near: an angle within `w ≤ π` of zero has its cosine at least `cos w`. -/
theorem cos_le_cos_near {x w : ℝ} (hwπ : w ≤ Real.pi) (hx : |x| ≤ w) :
    Real.cos w ≤ Real.cos (-x) := by
  rw [Real.cos_neg, ← Real.cos_abs x]
  exact Real.cos_le_cos_of_nonneg_of_le_pi (abs_nonneg x) hwπ hx

/-! ### One moving clock along the axis -/

section Axis

variable {S : Type*} [Fintype S] [DecidableEq S] {L : ℕ} [NeZero L] {a b : ℕ}
  (e₁ : (Fin 3 → ZMod L) × S ≃ Fin (a + 1)) (e₂ : (Fin 3 → ZMod L) × Fin 2 ≃ Fin (b + 1))
  {f g : ℝ → ℝ}
  {G₁ : Matrix (((Fin 3 → ZMod L) × S) × ((Fin 3 → ZMod L) × Fin 2))
    (((Fin 3 → ZMod L) × S) × ((Fin 3 → ZMod L) × Fin 2)) ℂ}

/-- The place `a` sites along the first axis. -/
def axisSite (L n : ℕ) : Fin 3 → ZMod L := fun i => if i = 0 then (n : ZMod L) else 0

/-- ★★★ **One moving Schrödinger clock's reading along the axis.** A flat Schrödinger messenger
whose window is centred on the first axis (`k₀ i = 0` off it) and the flat Schrödinger device of
rest energies `μ₀ < μ₁` likewise, placed `n < L` sites ahead, `φ = 2π n/L ≤ π`. With the
relative angular rate `Ω = (2π/L)(2J sin k₀₀ − 2J_d sin k_d₀) > 0`, a margin `g` with
`w₀ + 2δ₀ < g ≤ φ`, the times `t_a = (φ − g)/Ω`, `t_b = t_a + Δ_b`, `t_c = t_a + Δ_c` with
`g − Ω Δ_b ≤ w₀ − 2δ₀` and `−(w₀ − 2δ₀) ≤ g − Ω Δ_c`, the tails within `ε` at `t_c`, and the
pointer's conditions: the pointer has a tick count `N` at `t_b` with
`|N · 2π/(μ₁ − μ₀) − t_a| ≤ 2π (6|z| Δ_b + 7/2)/(μ₁ − μ₀)`. -/
theorem torus_schr_axis_reading (J : ℝ) {M : Matrix S S ℂ} (hM : M.IsHermitian) {u : S → ℂ}
    {μ : ℝ} (hu : M *ᵥ u = (μ : ℂ) • u) (hn : ∑ a, star (u a) * u a = 1)
    {Jd μ₀ μ₁ : ℝ} (h01 : μ₀ < μ₁) (hG₁ : G₁.IsHermitian)
    (hf : Function.Periodic f 1) (hg : Function.Periodic g 1) (hc : ContDiff ℝ ∞ f)
    (hcg : ContDiff ℝ ∞ g)
    (lo : Fin 3 → ℤ) {Nw : Fin 3 → ℕ} (hN : ∀ j, 0 < Nw j) (hNL : ∀ j, Nw j < L)
    (k₀ : Fin 3 → ℝ) (hk₀ : ∀ i, i ≠ 0 → k₀ i = 0) {wk : Fin 3 → ℝ} (hwk0 : ∀ j, 0 ≤ wk j)
    (hwk : ∀ i, ∀ m ∈ boxWindowD lo Nw, |angleZD L m i - k₀ i| ≤ wk i)
    (hp : (WithLp.toLp 2 (schrPacketD (L := L) J μ u (boxWindowD lo Nw)
      (schrUnitAmp L (flatAmpD lo Nw)) 0) : EuclideanSpace ℂ ((Fin 3 → ZMod L) × S)) ≠ 0)
    (lod : Fin 3 → ℤ) {Nd : Fin 3 → ℕ} (hNd : ∀ j, 0 < Nd j) (hNdL : ∀ j, Nd j < L)
    (kd : Fin 3 → ℝ) (hkd : ∀ i, i ≠ 0 → kd i = 0) {wd : Fin 3 → ℝ} (hwd0 : ∀ j, 0 ≤ wd j)
    (hwd : ∀ i, ∀ m ∈ boxWindowD lod Nd, |angleZD L m i - kd i| ≤ wd i)
    (hv : (WithLp.toLp 2 (schrDevice (L := L) Jd μ₀ μ₁ (boxWindowD lod Nd)
      (schrUnitAmp L (flatAmpD lod Nd)) 0) : EuclideanSpace ℂ ((Fin 3 → ZMod L) × Fin 2)) ≠ 0)
    {n : ℕ} (hnL : n < L)
    {θ ψ : KTorus} (hθ : hf.lift θ.2 = 0) (hψ : hg.lift ψ.2 = 0)
    (hz : hg.deriv_periodic.lift ψ.2 < 0)
    {w δ : Fin 3 → ℝ} (hδ : ∀ i, 0 ≤ δ i) (hγ : ∀ i, Real.cos (δ i) < 1)
    (hw : ∀ i, 2 * δ i ≤ w i) (hwπ : ∀ i, w i + 2 * δ i ≤ Real.pi)
    {Ω gm Δb Δc ε : ℝ}
    (hΩ : Ω = 2 * Real.pi / L * (2 * J * Real.sin (k₀ 0))
      - 2 * Real.pi / L * (2 * Jd * Real.sin (kd 0)))
    (hΩ0 : 0 < Ω) (hgm : w 0 + 2 * δ 0 < gm) (hgφ : gm ≤ 2 * Real.pi * n / L)
    (hφπ : 2 * Real.pi * n / L ≤ Real.pi) (hΔb : 0 ≤ Δb) (hbc : Δb ≤ Δc)
    (hb : gm - Ω * Δb ≤ w 0 - 2 * δ 0) (hc' : -(w 0 - 2 * δ 0) ≤ gm - Ω * Δc)
    (hε0 : 0 ≤ ε)
    (hε : schrFlatTail L J Nw wk (fun i => Real.cos (δ i))
        ((2 * Real.pi * n / L - gm) / Ω + Δc)
      + schrFlatTail L Jd Nd wd (fun i => Real.cos (δ i))
        ((2 * Real.pi * n / L - gm) / Ω + Δc) ≤ ε)
    (hsmall : 2 * |hg.deriv_periodic.lift ψ.2| * ε * (Δc - Δb) ≤ 1 / 6)
    (h₁ : 2 * |hg.deriv_periodic.lift ψ.2| * ε * ((2 * Real.pi * n / L - gm) / Ω) < rep ψ.1)
    (h₂ : rep ψ.1 + 2 * |hg.deriv_periodic.lift ψ.2| * ε * ((2 * Real.pi * n / L - gm) / Ω)
      ≤ 1 / 6)
    (h₃ : 1 / 3 < rep ψ.1 + 2 * (-2 * hg.deriv_periodic.lift ψ.2 / (μ₁ - μ₀))
      - 2 * |hg.deriv_periodic.lift ψ.2| * ε * ((2 * Real.pi * n / L - gm) / Ω))
    (h₄ : rep ψ.1 + 2 * (-2 * hg.deriv_periodic.lift ψ.2 / (μ₁ - μ₀))
      + 2 * |hg.deriv_periodic.lift ψ.2| * ε * ((2 * Real.pi * n / L - gm) / Ω) ≤ 5 / 6) :
    ∃ N : ℕ, IsTickCount {x : EchoSigma (a * (b + 1) + b) | x.2 ∈ readyArc 2}
        {x : EchoSigma (a * (b + 1) + b) | x.2 ∈ displayArc}
        (fun t => coincFlow e₁ e₂ (latticeSchrHam (L := L) J M)
          (latticeSchrHam (L := L) Jd (levelDiag μ₀ μ₁)) G₁
          (gateOp (Prod.fst : (Fin 3 → ZMod L) × S → Fin 3 → ZMod L)
            (schrDeviceSite (axisSite L n))
            (fun k k' => ¬ torusNear L w k k') (levelSwap (Fin 3 → ZMod L)))
          hf hg hc hcg t
          ((idxArenaEquiv (prodIdx e₁ e₂)
            (prodRay (Projectivization.mk ℂ _ hp) (Projectivization.mk ℂ _ hv)), θ), ψ))
        ((2 * Real.pi * n / L - gm) / Ω + Δb) N
      ∧ |(N : ℝ) * (2 * Real.pi / (μ₁ - μ₀)) - (2 * Real.pi * n / L - gm) / Ω|
          ≤ 2 * Real.pi * (6 * |hg.deriv_periodic.lift ψ.2| * Δb + 7 / 2) / (μ₁ - μ₀) := by
  set ta := (2 * Real.pi * n / L - gm) / Ω with hta
  have hR : 0 < μ₁ - μ₀ := sub_pos.2 h01
  have hta0 : 0 ≤ ta := div_nonneg (by linarith) hΩ0.le
  have hΩta : Ω * ta = 2 * Real.pi * n / L - gm := by rw [hta]; field_simp
  have hval0 : ((axisSite L n 0).val : ℝ) = n := by
    simp [axisSite, ZMod.val_natCast_of_lt hnL]
  have hvalj : ∀ j : Fin 3, j ≠ 0 → ((axisSite L n j).val : ℝ) = 0 := fun j hj => by
    simp [axisSite, hj]
  have key := torus_schr_clock_reading e₁ e₂ J hM hu hn h01 hG₁ hf hg hc hcg lo hN hNL k₀
    hwk0 hwk hp lod hNd hNdL kd hwd0 hwd hv (axisSite L n) hθ hψ hz hδ hγ hw hwπ
    (ta := ta) (tb := ta + Δb) (tc := ta + Δc) hε0 hε hta0 (by linarith) (by linarith)
    (fun s hs0 hs => ⟨0, by
      rw [hval0]
      have e : 2 * Real.pi / L * (2 * J * Real.sin (k₀ 0)) * s
          - (2 * Real.pi / L * (2 * Jd * Real.sin (kd 0)) * s + 2 * Real.pi * n / L)
          = -(2 * Real.pi * n / L - Ω * s) := by rw [hΩ]; ring
      rw [show 2 * Real.pi * (n : ℝ) / L = 2 * Real.pi * n / L from rfl, e]
      refine cos_lt_cos_apart (by linarith [hδ 0, hw 0]) ?_ ?_
      · have := mul_le_mul_of_nonneg_left hs hΩ0.le
        linarith
      · have := mul_nonneg hΩ0.le hs0
        linarith⟩)
    (fun s hbs hs i => by
      by_cases hi : i = 0
      · subst hi
        rw [hval0]
        have e : 2 * Real.pi / L * (2 * J * Real.sin (k₀ 0)) * s
            - (2 * Real.pi / L * (2 * Jd * Real.sin (kd 0)) * s + 2 * Real.pi * n / L)
            = -(2 * Real.pi * n / L - Ω * s) := by rw [hΩ]; ring
        rw [e]
        refine cos_le_cos_near (by linarith [hδ 0, hwπ 0]) (abs_le.2 ⟨?_, ?_⟩)
        · have := mul_le_mul_of_nonneg_left hs hΩ0.le
          nlinarith
        · have := mul_le_mul_of_nonneg_left hbs hΩ0.le
          nlinarith
      · rw [hk₀ i hi, hkd i hi, hvalj i hi, Real.sin_zero]
        simp only [mul_zero, zero_mul, zero_add, sub_zero, zero_div, Real.cos_zero]
        exact Real.cos_le_one _)
    (by rw [show ta + Δc - (ta + Δb) = Δc - Δb by ring]; exact hsmall) h₁ h₂ h₃ h₄
    (ta + Δb) le_rfl (by linarith)
  obtain ⟨N, hN', hbound⟩ := key
  refine ⟨N, hN', ?_⟩
  rw [show ta + Δb - ta = Δb by ring] at hbound
  have := count_mul_rest_tick_sub_le (N := (N : ℝ)) (R := μ₁ - μ₀) (R₀ := μ₁ - μ₀) (lam := 1)
    hR (by ring) hbound
  rwa [one_mul] at this

end Axis

/-! ### Two clocks: the spread is rejected -/

/-- ★★ **Two readings whose spread exceeds the separation are rejected.** Readings `ρ_A`, `ρ_B`
in flow time within `E` of `(φ_A − g)/Ω` and `(φ_B − g)/Ω`, `φ = 2π n/L`, scaled by the
messenger's speed `c`, where `Ω = (2π/L)(c − v)`: if the clocks' places are `n_B − n_A` apart
and `(n_B − n_A) + 2e + 2cE < c (n_B − n_A)/(c − v)`, no point fits readings with these two
values at the places `0` and `4`. -/
theorem schr_spread_rejects {L : ℕ} (hL : 0 < L) {c v Ω gm E e ρA ρB : ℝ} {nA nB : ℕ}
    (hc : 0 < c) (hcv : v < c) (hΩ : Ω = 2 * Real.pi / L * c - 2 * Real.pi / L * v)
    (hA : |ρA - (2 * Real.pi * nA / L - gm) / Ω| ≤ E)
    (hB : |ρB - (2 * Real.pi * nB / L - gm) / Ω| ≤ E)
    (hgap : ((nB : ℝ) - nA) + 2 * e + 2 * c * E < c * ((nB : ℝ) - nA) / (c - v))
    {p : Fin 5 → EuclideanSpace ℝ (Fin 3)} (hp : ‖p 4 - p 0‖ = (nB : ℝ) - nA)
    {σ : Fin 5 → ℝ} (hσ0 : σ 0 = c * ρA) (hσ4 : σ 4 = c * ρB) (T : ℝ)
    (y : EuclideanSpace ℝ (Fin 3)) : ¬ FitsFive p σ e T y := by
  have hLr : (0 : ℝ) < L := by exact_mod_cast hL
  have hcv' : 0 < c - v := by linarith
  have hΩ' : Ω = 2 * Real.pi / L * (c - v) := by rw [hΩ]; ring
  have hΩ0 : 0 < Ω := by rw [hΩ']; positivity
  have hdiff : (2 * Real.pi * nB / L - gm) / Ω - (2 * Real.pi * nA / L - gm) / Ω
      = ((nB : ℝ) - nA) / (c - v) := by
    rw [hΩ']
    field_simp
    ring
  have aA := abs_le.1 hA
  have aB := abs_le.1 hB
  refine not_fitsFive_of_spread (i := 0) (j := 4) ?_
  rw [hp, hσ0, hσ4]
  have hspread : ρB - ρA ≥ ((nB : ℝ) - nA) / (c - v) - 2 * E := by linarith
  have hmul := mul_le_mul_of_nonneg_left hspread hc.le
  have e2 : c * (((nB : ℝ) - nA) / (c - v)) = c * ((nB : ℝ) - nA) / (c - v) := by ring
  nlinarith

end CSD.RecordLayer

end
