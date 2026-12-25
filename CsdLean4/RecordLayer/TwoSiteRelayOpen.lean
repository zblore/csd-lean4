/-
Copyright (c) 2026 Zayn Blore. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zayn Blore
-/
module

public import CsdLean4.RecordLayer.TwoSiteRelay
public import CsdLean4.RecordLayer.UnifiedTriFibre

/-!
# The two-site relay from an open set of pointer angles

**TERM-SCOPE(Hamiltonian)** — this module uses the *restricted* sense of "Hamiltonian";
`specs/TERMS.md` records what is backed and what is not.

**Category:** 7-SigmaLayer (the record layer). BACKLOG #447, RS8: an open set of starts for the
two-site run. Assumption UA-18. Plan row UD-412 of `specs/unified-record-spacetime-plan.md`; the
route is `specs/future-work.md` §9.6, criterion 7.

`two_site_relay_family` (UD-404) is for the start `(1/12, 0)` of every pointer. On the
three-carrier run the flow is solved on every fibre (`pentaRun_fibre`, #428), so a gated
history survives a small change of the five pointer angles with an explicit radius
(`IsGatedHistory.of_fibre`). Here that is done for the two relay pointers.

* ★★★ `penta_two_gated_near` — **two gated counts of the five-pointer run from every five
  pointer angles within an explicit radius**, for any carrier and any ray;
* ★★ `tri_two_relay_near` — the same for three carriers and the two relay gates;
* ★★★ `two_site_relay_open` — **for every `k ≥ 100` and every ring with `4Q` sites: from every
  five pointer angles within `1/(12000 k²)` of `(1/12, 0)`, the mid clock's and the far
  clock's pointers have tick counts in the two reading windows, and
  `|(N_a − N_b) · 2π/Δ − (π/2) K| ≤ 51 K/k`.**

## Exact scope

* **An open set of the five pointers' angles**, of the radius `1/(12000 k²)` in each of the ten
  angles; the carriers' rays are the prepared ones. The set of such angles is open
  (`isOpen_nearStart`).
* **The error is `51 K/k`**, one more than at the start `(1/12, 0)`.
* Everything `RecordLayer/TwoSiteRelay.lean` states under "Exact scope" holds here too: the
  two clocks are at rest and set by their preparation, the speed `1` is the lattice's, and
  the three other pointers of the run are not read.

References: `specs/BACKLOG.md` #447 (RS8), #428, #430; `specs/unified-record-spacetime-plan.md`
(UA-18, §9.6, UD-404); `RecordLayer/TwoSiteRelay.lean` (`two_site_relay_histories`,
`tri_two_relay_counts`); `RecordLayer/UnifiedTriFibre.lean` (`IsGatedHistory.of_fibre`,
`fibre_rate_le`, `scaledTrainF_near`, `NearStart`, `tri_gate_norms_le_one`,
`penta_radar_lorentz_near`); `RecordLayer/UnifiedFibreRun.lean` (`pentaRun_fibre`);
`RecordLayer/UnifiedFibreRadar.lean` (`pshift_eq_of_start`);
`RecordLayer/UnifiedWallOpen.lean` (`wallRunAt`); `specs/future-work.md`.
-/

@[expose] public section

noncomputable section

open CSD.CV CSD.LF4 Projectivization Matrix.UnitaryGroup MeasureTheory NormedSpace Set
open scoped Manifold ContDiff Matrix Matrix.Norms.L2Operator LinearAlgebra.Projectivization
open scoped Topology Kronecker

namespace CSD.RecordLayer

section PentaTwo

variable {ν : Type*} [Fintype ν] [DecidableEq ν] [Nonempty ν]
  {H G₁ G₂ G₃ G₄ G₅ : Matrix ν ν ℂ}

/-- ★★★ **Two gated counts from every pointer angle within an explicit radius, for any carrier
and any ray.** The flow of UA-18's arena for a carrier with any index type, five Hermitian
observables of norm at most `S` and the profiles `g_i · trainF`, from any ray `P`. If the
displacements `freeShift G₂ (−g₂)` and `freeShift G₄ (−g₄)` along the free orbit from `P` are
gated histories that move by at most `c_b`, `c_a` while their gates are closed, with a slack
`s` below every margin, then every `ρ > 0` with `ρ ≤ s/4` and `ρ C T ≤ s/4`,
`C = 20 γ² S² T + 14 γ S`, is a radius: from every five pointer angles within `ρ` of
`(1/12, 0)` the second and the fourth pointers have counts within the gated errors at the
speeds enlarged by `ρ C`. -/
theorem penta_two_gated_near (hH : H.IsHermitian) (hG₁ : G₁.IsHermitian)
    (hG₂ : G₂.IsHermitian) (hG₃ : G₃.IsHermitian) (hG₄ : G₄.IsHermitian)
    (hG₅ : G₅.IsHermitian) (g₁ g₂ g₃ g₄ g₅ : ℝ) (P : GenArena ν)
    {RB RA δb vb tab tbb tcb δa va taa tba tca cb ca : ℝ}
    (Hb : IsGatedHistory (freeShift hH G₂ (-g₂) P) RB δb vb tab tbb tcb)
    (Ha : IsGatedHistory (freeShift hH G₄ (-g₄) P) RA δa va taa tba tca)
    (hcb : ∀ s t, tbb ≤ s → s ≤ t → t ≤ tcb →
      |freeShift hH G₂ (-g₂) P t - freeShift hH G₂ (-g₂) P s| ≤ cb)
    (hca : ∀ s t, tba ≤ s → s ≤ t → t ≤ tca →
      |freeShift hH G₄ (-g₄) P t - freeShift hH G₄ (-g₄) P s| ≤ ca)
    {S γ T s ρ : ℝ}
    (hS1 : ‖G₁‖ ≤ S) (hS2 : ‖G₂‖ ≤ S) (hS3 : ‖G₃‖ ≤ S) (hS4 : ‖G₄‖ ≤ S) (hS5 : ‖G₅‖ ≤ S)
    (hγ1 : |g₁| ≤ γ) (hγ2 : |g₂| ≤ γ) (hγ3 : |g₃| ≤ γ) (hγ4 : |g₄| ≤ γ) (hγ5 : |g₅| ≤ γ)
    (hT1 : tcb ≤ T) (hT2 : tca ≤ T) (sp : 0 < s) (q1 : s ≤ 1 / 12 - δb)
    (q2 : s ≤ 1 / 12 - δa) (q3 : s ≤ 1 / 6 - cb) (q4 : s ≤ 1 / 6 - ca) (hρ0 : 0 < ρ)
    (hρs : ρ ≤ s / 4) (hρA : ρ * ((20 * γ ^ 2 * S ^ 2 * T + 14 * γ * S) * T) ≤ s / 4) :
    ∀ (N : ℕ) (e : ν ≃ Fin (N + 1)) (θ ψ χ ξ ζ : KTorus),
      NearStart ρ θ → NearStart ρ ψ → NearStart ρ χ → NearStart ρ ξ → NearStart ρ ζ →
      ∀ sb, tbb ≤ sb → sb ≤ tcb → ∀ sa, tba ≤ sa → sa ≤ tca →
      ∃ Nb Na : ℕ,
        IsTickCount {x : PentaSigma N | x.1.1.1.2 ∈ readyArc 2}
            {x : PentaSigma N | x.1.1.1.2 ∈ displayArc}
            (fun t => fiveCoupledFlow (Matrix.reindex e e H) (Matrix.reindex e e G₁)
              (Matrix.reindex e e G₂) (Matrix.reindex e e G₃) (Matrix.reindex e e G₄)
              (Matrix.reindex e e G₅) (scaledTrainF_periodic g₁) (scaledTrainF_periodic g₂)
              (scaledTrainF_periodic g₃) (scaledTrainF_periodic g₄) (scaledTrainF_periodic g₅)
              (contDiff_scaledTrainF g₁) (contDiff_scaledTrainF g₂) (contDiff_scaledTrainF g₃)
              (contDiff_scaledTrainF g₄) (contDiff_scaledTrainF g₅) t
              (((((idxArenaEquiv e P, θ), ψ), χ), ξ), ζ)) sb Nb
        ∧ IsTickCount {x : PentaSigma N | x.1.2 ∈ readyArc 2}
            {x : PentaSigma N | x.1.2 ∈ displayArc}
            (fun t => fiveCoupledFlow (Matrix.reindex e e H) (Matrix.reindex e e G₁)
              (Matrix.reindex e e G₂) (Matrix.reindex e e G₃) (Matrix.reindex e e G₄)
              (Matrix.reindex e e G₅) (scaledTrainF_periodic g₁) (scaledTrainF_periodic g₂)
              (scaledTrainF_periodic g₃) (scaledTrainF_periodic g₄) (scaledTrainF_periodic g₅)
              (contDiff_scaledTrainF g₁) (contDiff_scaledTrainF g₂) (contDiff_scaledTrainF g₃)
              (contDiff_scaledTrainF g₄) (contDiff_scaledTrainF g₅) t
              (((((idxArenaEquiv e P, θ), ψ), χ), ξ), ζ)) sa Na
        ∧ |(Nb : ℝ) * (2 * Real.pi) - RB * tab| ≤ gatedErr (vb + ρ * (20 * γ ^ 2 * S ^ 2 * T + 14
            * γ * S)) tab tbb
        ∧ |(Na : ℝ) * (2 * Real.pi) - RA * taa| ≤ gatedErr (va + ρ * (20 * γ ^ 2 * S ^ 2 * T + 14
            * γ * S)) taa tba := by
  have hS0 : 0 ≤ S := (norm_nonneg _).trans hS1
  have hγ0 : 0 ≤ γ := (abs_nonneg _).trans hγ1
  have htbb0 : 0 ≤ tbb := Hb.ta_nonneg.trans Hb.ta_le
  have htcb0 : 0 ≤ tcb := htbb0.trans Hb.tb_le
  have htba0 : 0 ≤ tba := Ha.ta_nonneg.trans Ha.ta_le
  have htca0 : 0 ≤ tca := htba0.trans Ha.tb_le
  have hT0 : 0 ≤ T := htcb0.trans hT1
  have hC0 : 0 ≤ (20 * γ ^ 2 * S ^ 2 * T + 14 * γ * S) := by positivity
  have hρC : 0 ≤ ρ * (20 * γ ^ 2 * S ^ 2 * T + 14 * γ * S) := mul_nonneg hρ0.le hC0
  have mono : ∀ t : ℝ, 0 ≤ t → t ≤ T → ρ * (20 * γ ^ 2 * S ^ 2 * T + 14 * γ * S) * t ≤ ρ * ((20 *
      γ ^ 2 * S ^ 2 * T + 14 * γ * S) * T) := fun t _ ht => by
    rw [mul_assoc]
    exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left ht hC0) hρ0.le
  have mono' : ∀ t t' : ℝ, 0 ≤ t' → ρ * (20 * γ ^ 2 * S ^ 2 * T + 14 * γ * S) * (t - t') ≤ ρ *
      (20 * γ ^ 2 * S ^ 2 * T + 14 * γ * S) * t := fun t t' ht' =>
    mul_le_mul_of_nonneg_left (by linarith only [ht']) hρC
  rintro N e θ ψ χ ξ ζ ⟨ηe, xe, hηe, hxe, hθ1, hθ2⟩ ⟨ηr, xr, hηr, hxr, hψ1, hψ2⟩
    ⟨ημ, xμ, hημ, hxμ, hχ1, hχ2⟩ ⟨ηρ, xρ, hηρ, hxρ, hξ1, hξ2⟩ ⟨ηm, xm, hηm, hxm, hζ1, hζ2⟩
  have aθ := scaledTrainF_near hθ2 hγ1 hxe.le
  have aψ := scaledTrainF_near hψ2 hγ2 hxr.le
  have aχ := scaledTrainF_near hχ2 hγ3 hxμ.le
  have aξ := scaledTrainF_near hξ2 hγ4 hxρ.le
  have aζ := scaledTrainF_near hζ2 hγ5 hxm.le
  have hF := fibreH_isHermitian hH hG₁ hG₂ hG₃ hG₄ hG₅
    ((scaledTrainF_periodic g₁).lift θ.2) ((scaledTrainF_periodic g₂).lift ψ.2)
    ((scaledTrainF_periodic g₃).lift χ.2) ((scaledTrainF_periodic g₄).lift ξ.2)
    ((scaledTrainF_periodic g₅).lift ζ.2)
  have Hb' := IsGatedHistory.of_fibre (η₀ := ρ) (lam := ρ * (20 * γ ^ 2 * S ^ 2 * T + 14 * γ *
      S)) hH hF Hb hcb
      (fibre_rate_le (T := T) aθ.1 aψ.1 aχ.1 aξ.1 aζ.1 hS1 hS2 hS3 hS4 hS5 hS2 aψ.2.1 aψ.2.2
        hρ0.le htcb0 hT1) hηr.le
      (by
        have := mono _ htcb0 hT1
        linarith only [sp, this, hρs, hρA, q1])
      (by
        have := mono _ htcb0 hT1
        have h' := mono' tcb tbb htbb0
        linarith only [sp, this, h', hρA, q3])
  have Ha' := IsGatedHistory.of_fibre (η₀ := ρ) (lam := ρ * (20 * γ ^ 2 * S ^ 2 * T + 14 * γ *
      S)) hH hF Ha hca
      (fibre_rate_le (T := T) aθ.1 aψ.1 aχ.1 aξ.1 aζ.1 hS1 hS2 hS3 hS4 hS5 hS4 aξ.2.1 aξ.2.2
        hρ0.le htca0 hT2) hηρ.le
      (by
        have := mono _ htca0 hT2
        linarith only [sp, this, hρs, hρA, q2])
      (by
        have := mono _ htca0 hT2
        have h' := mono' tca tba htba0
        linarith only [sp, this, h', hρA, q4])
  intro sb h1 h2 sa h3 h4
  have key := pentaRun_fibre e hH hG₁ hG₂ hG₃ hG₄ hG₅ (scaledTrainF_periodic g₁)
    (scaledTrainF_periodic g₂) (scaledTrainF_periodic g₃) (scaledTrainF_periodic g₄)
    (scaledTrainF_periodic g₅) (contDiff_scaledTrainF g₁) (contDiff_scaledTrainF g₂)
    (contDiff_scaledTrainF g₃) (contDiff_scaledTrainF g₄) (contDiff_scaledTrainF g₅) P θ ψ
    χ ξ ζ hF
  have hrep : rep (((1 / 12 : ℝ) : CircleFibre)) = 1 / 12 :=
    rep_coe_of_mem_Ioc ⟨by norm_num, by norm_num⟩
  obtain ⟨Nb, cb', eb⟩ := Hb'.exists_count (X := PentaSigma N) (π := fun x => x.1.1.1.2)
    (γ := (fun t => fiveCoupledFlow (Matrix.reindex e e H) (Matrix.reindex e e G₁)
              (Matrix.reindex e e G₂) (Matrix.reindex e e G₃) (Matrix.reindex e e G₄)
              (Matrix.reindex e e G₅) (scaledTrainF_periodic g₁) (scaledTrainF_periodic g₂)
              (scaledTrainF_periodic g₃) (scaledTrainF_periodic g₄) (scaledTrainF_periodic g₅)
              (contDiff_scaledTrainF g₁) (contDiff_scaledTrainF g₂) (contDiff_scaledTrainF g₃)
              (contDiff_scaledTrainF g₄) (contDiff_scaledTrainF g₅) t
              (((((idxArenaEquiv e P, θ), ψ), χ), ξ), ζ)))
    (q := ((((1 / 12 : ℝ) : CircleFibre)), ψ.2)) hrep
    (fun t _ _ => by
      show (fiveCoupledFlow _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ t _).1.1.1.2 = _
      rw [key t]
      exact pshift_eq_of_start hψ1 _) sb h1 h2
  obtain ⟨Na, ca', ea⟩ := Ha'.exists_count (X := PentaSigma N) (π := fun x => x.1.2)
    (γ := (fun t => fiveCoupledFlow (Matrix.reindex e e H) (Matrix.reindex e e G₁)
              (Matrix.reindex e e G₂) (Matrix.reindex e e G₃) (Matrix.reindex e e G₄)
              (Matrix.reindex e e G₅) (scaledTrainF_periodic g₁) (scaledTrainF_periodic g₂)
              (scaledTrainF_periodic g₃) (scaledTrainF_periodic g₄) (scaledTrainF_periodic g₅)
              (contDiff_scaledTrainF g₁) (contDiff_scaledTrainF g₂) (contDiff_scaledTrainF g₃)
              (contDiff_scaledTrainF g₄) (contDiff_scaledTrainF g₅) t
              (((((idxArenaEquiv e P, θ), ψ), χ), ξ), ζ)))
    (q := ((((1 / 12 : ℝ) : CircleFibre)), ξ.2)) hrep
    (fun t _ _ => by
      show (fiveCoupledFlow _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ t _).1.2 = _
      rw [key t]
      exact pshift_eq_of_start hξ1 _) sa h3 h4
  exact ⟨Nb, Na, cb', ca', eb, ea⟩

end PentaTwo

section TriTwo

variable {ι κa κb S : Type*} [Fintype ι] [DecidableEq ι] [Fintype κa] [DecidableEq κa]
  [Fintype κb] [DecidableEq κb] [Fintype S] [DecidableEq S] [Nonempty ι] [Nonempty κa]
  [Nonempty κb] {M₀ : Matrix ι ι ℂ} {A₀ : Matrix κa κa ℂ}
  {B₀ : Matrix κb κb ℂ} {σ : ι → S} {α : κa → S} {β : κb → S}
  {r₁ r₂ r₃ r₄ r₅ : S → S → Prop} [DecidableRel r₁] [DecidableRel r₂] [DecidableRel r₃]
  [DecidableRel r₄] [DecidableRel r₅] {Ya : Matrix κa κa ℂ} {Yb : Matrix κb κb ℂ}

/-- ★★ **Two relay counts of the three-carrier run from every pointer angle within an explicit
radius.** `penta_two_gated_near` for the messenger and two clocks from a product ray: the
second pointer (gated by `r₂` between the messenger and clock `B`) and the fourth (gated by
`r₄` between the messenger and clock `A`). -/
theorem tri_two_relay_near (hM : M₀.IsHermitian) (hA : A₀.IsHermitian)
    (hB : B₀.IsHermitian) (hYa : Ya.IsHermitian) (hYas : ∀ i j, α i ≠ α j → Ya i j = 0)
    (hYb : Yb.IsHermitian) (hYbs : ∀ i j, β i ≠ β j → Yb i j = 0) (g₁ g₂ g₃ g₄ g₅ : ℝ)
    (p : GenArena ι) (qa : GenArena κa) (qb : GenArena κb)
    {RB RA δb vb tab tbb tcb δa va taa tba tca cb ca : ℝ}
    (Hb : IsGatedHistory (coincShift hM hB (gateOp σ β r₂ Yb) (-g₂) p qb) RB δb vb tab tbb tcb)
    (Ha : IsGatedHistory (coincShift hM hA (gateOp σ α r₄ Ya) (-g₄) p qa) RA δa va taa tba tca)
    (hcb : ∀ s t, tbb ≤ s → s ≤ t → t ≤ tcb →
      |coincShift hM hB (gateOp σ β r₂ Yb) (-g₂) p qb t
        - coincShift hM hB (gateOp σ β r₂ Yb) (-g₂) p qb s| ≤ cb)
    (hca : ∀ s t, tba ≤ s → s ≤ t → t ≤ tca →
      |coincShift hM hA (gateOp σ α r₄ Ya) (-g₄) p qa t
        - coincShift hM hA (gateOp σ α r₄ Ya) (-g₄) p qa s| ≤ ca)
    {Sn γ T s ρ : ℝ}
    (hS1 : ‖gateOp σ (fun k : κa × κb => β k.2) r₁ ((1 : Matrix κa κa ℂ) ⊗ₖ Yb)‖ ≤ Sn)
    (hS2 : ‖gateOp σ (fun k : κa × κb => β k.2) r₂ ((1 : Matrix κa κa ℂ) ⊗ₖ Yb)‖ ≤ Sn)
    (hS3 : ‖(1 : Matrix ι ι ℂ) ⊗ₖ gateOp α β r₃ Yb‖ ≤ Sn)
    (hS4 : ‖gateOp σ (fun k : κa × κb => α k.1) r₄ (Ya ⊗ₖ (1 : Matrix κb κb ℂ))‖ ≤ Sn)
    (hS5 : ‖(1 : Matrix ι ι ℂ) ⊗ₖ gateOpL α β r₅ Ya‖ ≤ Sn)
    (hγ1 : |g₁| ≤ γ) (hγ2 : |g₂| ≤ γ) (hγ3 : |g₃| ≤ γ) (hγ4 : |g₄| ≤ γ) (hγ5 : |g₅| ≤ γ)
    (hT1 : tcb ≤ T) (hT2 : tca ≤ T) (sp : 0 < s) (q1 : s ≤ 1 / 12 - δb)
    (q2 : s ≤ 1 / 12 - δa) (q3 : s ≤ 1 / 6 - cb) (q4 : s ≤ 1 / 6 - ca) (hρ0 : 0 < ρ)
    (hρs : ρ ≤ s / 4) (hρA : ρ * ((20 * γ ^ 2 * Sn ^ 2 * T + 14 * γ * Sn) * T) ≤ s / 4) :
    ∀ (N : ℕ) (e : ι × (κa × κb) ≃ Fin (N + 1)) (θ ψ χ ξ ζ : KTorus),
      NearStart ρ θ → NearStart ρ ψ → NearStart ρ χ → NearStart ρ ξ → NearStart ρ ζ →
      ∀ sb, tbb ≤ sb → sb ≤ tcb → ∀ sa, tba ≤ sa → sa ≤ tca →
      ∃ Nb Na : ℕ,
        IsTickCount {x : PentaSigma N | x.1.1.1.2 ∈ readyArc 2}
            {x : PentaSigma N | x.1.1.1.2 ∈ displayArc}
            (triRun e M₀ A₀ B₀ σ α β r₁ r₂ r₃ r₄ r₅ Ya Yb (scaledTrainF_periodic g₁)
              (scaledTrainF_periodic g₂) (scaledTrainF_periodic g₃) (scaledTrainF_periodic g₄)
              (scaledTrainF_periodic g₅) (contDiff_scaledTrainF g₁) (contDiff_scaledTrainF g₂)
              (contDiff_scaledTrainF g₃) (contDiff_scaledTrainF g₄) (contDiff_scaledTrainF g₅)
              p qa qb θ ψ χ ξ ζ) sb Nb
        ∧ IsTickCount {x : PentaSigma N | x.1.2 ∈ readyArc 2}
            {x : PentaSigma N | x.1.2 ∈ displayArc}
            (triRun e M₀ A₀ B₀ σ α β r₁ r₂ r₃ r₄ r₅ Ya Yb (scaledTrainF_periodic g₁)
              (scaledTrainF_periodic g₂) (scaledTrainF_periodic g₃) (scaledTrainF_periodic g₄)
              (scaledTrainF_periodic g₅) (contDiff_scaledTrainF g₁) (contDiff_scaledTrainF g₂)
              (contDiff_scaledTrainF g₃) (contDiff_scaledTrainF g₄) (contDiff_scaledTrainF g₅)
              p qa qb θ ψ χ ξ ζ) sa Na
        ∧ |(Nb : ℝ) * (2 * Real.pi) - RB * tab|
            ≤ gatedErr (vb + ρ * (20 * γ ^ 2 * Sn ^ 2 * T + 14 * γ * Sn)) tab tbb
        ∧ |(Na : ℝ) * (2 * Real.pi) - RA * taa|
            ≤ gatedErr (va + ρ * (20 * γ ^ 2 * Sn ^ 2 * T + 14 * γ * Sn)) taa tba := by
  have hAB := compositeH_isHermitian hA hB
  have hH := compositeH_isHermitian hM hAB
  have hG₁ := gateOp_snd_isHermitian (κa := κa) σ β r₁ hYb hYbs
  have hG₂ := gateOp_snd_isHermitian (κa := κa) σ β r₂ hYb hYbs
  have hG₃ : ((1 : Matrix ι ι ℂ) ⊗ₖ gateOp α β r₃ Yb).IsHermitian :=
    kronecker_isHermitian Matrix.isHermitian_one (gateOp_isHermitian α β r₃ hYb hYbs)
  have hG₄ := gateOp_fst_isHermitian (κb := κb) σ α r₄ hYa hYas
  have hG₅ : ((1 : Matrix ι ι ℂ) ⊗ₖ gateOpL α β r₅ Ya).IsHermitian :=
    kronecker_isHermitian Matrix.isHermitian_one (gateOpL_isHermitian α β r₅ hYa hYas)
  rw [← freeShift_tri_gate_snd σ β r₂ hM hA hB Yb (-g₂) p qa qb] at Hb hcb
  rw [← freeShift_tri_gate_fst σ α r₄ hM hA hB Ya (-g₄) p qa qb] at Ha hca
  exact penta_two_gated_near hH hG₁ hG₂ hG₃ hG₄ hG₅ g₁ g₂ g₃ g₄ g₅
    (prodRay p (prodRay qa qb)) Hb Ha hcb hca hS1 hS2 hS3 hS4 hS5 hγ1 hγ2 hγ3 hγ4 hγ5 hT1
    hT2 sp q1 q2 q3 q4 hρ0 hρs hρA

end TriTwo

/-! ### The family -/

set_option maxHeartbeats 1600000 in
/-- ★★★ **Two clocks of the rest group read one messenger at two sites, from an open set of
pointer angles.** For every `k ≥ 100` and every ring with `M + 1 = 4Q` sites, `M ≥ 210000 N³`:
with the packets and strengths of `two_site_relay_family`, from every five pointer angles
within `1/(12000 k²)` of `(1/12, 0)`, at every choice of flow times in the two reading windows
the pointer of the mid clock and the pointer of the far clock have tick counts `N_b`, `N_a`
of that one run, and `|(N_a − N_b) · 2π/Δ − (π/2) K| ≤ 51 K/k`. -/
theorem two_site_relay_open {k : ℕ} (hk : 100 ≤ k) {M Q : ℕ}
    (hM : 210000 * wallN k ^ 2 * wallN k ≤ M) (hQ : M + 1 = 4 * Q) :
    ∃ (hψ : oddWall (L := M + 1) 1 (wallMu k) (ringLen (1200 * wallN k * wallN k))
          (Finset.Ico (600 * (wallN k : ℤ) * wallN k) (600 * (wallN k : ℤ) * wallN k + wallN k))
          (flatAmpN (wallN k)) (radarRateB k * radarTau k M / radarRateA k) ≠ 0)
      (gA gB : ℝ)
      (hΨA : devicePacket (L := M + 1) (ringHop (1200 * wallN k * wallN k) M) 1
        (1 + wallGap k) (wallWindow (wallN k) ∪ negWin (wallWindow (wallN k)))
        (oddExt (wallWindow (wallN k)) (flatAmpN (wallN k)))
        (-(Real.pi / (2 * ringRate (1200 * wallN k * wallN k) M 0 (wallGap k)))) ≠ 0)
      (hΨB : devicePacket (L := M + 1) (ringHop (1200 * wallN k * wallN k) M) 1
        (1 + wallGap k) (wallWindow (wallN k) ∪ negWin (wallWindow (wallN k)))
        (oddExt (wallWindow (wallN k)) (flatAmpN (wallN k)))
        (-(Real.pi / (2 * ringRate (1200 * wallN k * wallN k) M 0 (wallGap k)))) ≠ 0),
      0 < gA ∧ 0 < gB
      ∧ ∀ θ ψ χ ξ ζ : KTorus, NearStart (1 / (12000 * (k : ℝ) ^ 2)) θ → NearStart (1 / (12000 *
          (k : ℝ) ^ 2)) ψ →
        NearStart (1 / (12000 * (k : ℝ) ^ 2)) χ → NearStart (1 / (12000 * (k : ℝ) ^ 2)) ξ →
            NearStart (1 / (12000 * (k : ℝ) ^ 2)) ζ →
        ∀ (D : ℕ) (e : (ZMod (M + 1) × Fin 2) × (((ZMod (M + 1) × Fin 2) × Fin 2)
          × ((ZMod (M + 1) × Fin 2) × Fin 2)) ≃ Fin (D + 1)),
        ∀ sb, midTbR k M ≤ sb → sb ≤ midTcR k M → ∀ sa, famTbR k M ≤ sa → sa ≤ famTcR k M →
        ∃ Nb Na : ℕ,
          IsTickCount {x : PentaSigma D | x.1.1.1.2 ∈ readyArc 2}
              {x : PentaSigma D | x.1.1.1.2 ∈ displayArc}
              (wallRunAt (wallN k) (wallN k) M (wallMu k) (wallGap k) (3 * wallDelta k) gA gB e
                (chainRay _ hψ)
                (deviceRay (deviceShift (((2 * Q : ℕ) : ZMod (M + 1))) _) (deviceShift_ne_zero _
                    hΨA))
                (deviceRay (deviceShift (((Q : ℕ) : ZMod (M + 1))) _) (deviceShift_ne_zero _ hΨB))
                θ ψ χ ξ ζ) sb Nb
          ∧ IsTickCount {x : PentaSigma D | x.1.2 ∈ readyArc 2}
              {x : PentaSigma D | x.1.2 ∈ displayArc}
              (wallRunAt (wallN k) (wallN k) M (wallMu k) (wallGap k) (3 * wallDelta k) gA gB e
                (chainRay _ hψ)
                (deviceRay (deviceShift (((2 * Q : ℕ) : ZMod (M + 1))) _) (deviceShift_ne_zero _
                    hΨA))
                (deviceRay (deviceShift (((Q : ℕ) : ZMod (M + 1))) _) (deviceShift_ne_zero _ hΨB))
                θ ψ χ ξ ζ) sa Na
          ∧ |((Na : ℝ) - Nb) * (2 * Real.pi) / wallGap k - Real.pi / 2 * wallK k|
              ≤ 51 * (wallK k / k) := by
  have hX : (100 : ℝ) ≤ k := by exact_mod_cast hk
  have hX0 : (0 : ℝ) < k := by linarith only [hX]
  obtain ⟨hK0, -, hΔK, -, -, -, -, -, -, -, -⟩ := radar_family_rates hk M
  obtain ⟨hψ, gA, gB, hΨA, hΨB, hgA0, hgA5, hgB0, hgB5, HA, HB, tA8, tBA, mA, mB, clA, clB,
    Har⟩ := two_site_relay_histories hk hM hQ
  refine ⟨hψ, gA, gB, hΨA, hΨB, hgA0, hgB0, fun θ ψ χ ξ ζ hθ hψ' hχ hξ hζ D e sb hb1 hb2 sa
    ha1 ha2 => ?_⟩
  have hΔ0 : 0 < wallGap k := by
    by_contra h
    rw [not_lt] at h
    nlinarith only [mul_nonneg (neg_nonneg.2 h) hK0.le, hΔK, hX0]
  have hYY := levelSwap_mul_self (n := ZMod (M + 1) × Fin 2)
  obtain ⟨n1, n2, n3, n4, n5⟩ := tri_gate_norms_le_one
    (Prod.fst : ZMod (M + 1) × Fin 2 → ZMod (M + 1))
    (fun x : (ZMod (M + 1) × Fin 2) × Fin 2 => x.1.1)
    (fun x : (ZMod (M + 1) × Fin 2) × Fin 2 => x.1.1)
    (wallNear (M + 1) (3 * wallDelta k))
    (fun k' k'' => ¬ wallNear (M + 1) (3 * wallDelta k) k' k'')
    (fun k' k'' => ¬ wallNear (M + 1) (3 * wallDelta k) k' k'')
    (fun k' k'' => ¬ wallNear (M + 1) (3 * wallDelta k) k' k'')
    (fun k' k'' => ¬ wallNear (M + 1) (3 * wallDelta k) k' k'')
    (levelSwap_isHermitian (ZMod (M + 1) × Fin 2)) hYY
    (levelSwap_isHermitian (ZMod (M + 1) × Fin 2)) hYY
  have gA' : |gA| ≤ wallGap k / 5 := by
    rw [abs_of_pos hgA0]
    exact hgA5
  have gB' : |gB| ≤ wallGap k / 5 := by
    rw [abs_of_pos hgB0]
    exact hgB5
  -- the radius
  have hγT : wallGap k / 5 * (8 * wallK k) = 8 / 5 * (k : ℝ) := by
    rw [← hΔK]
    ring
  have hCT : (20 * (wallGap k / 5) ^ 2 * 1 ^ 2 * (8 * wallK k) + 14 * (wallGap k / 5) * 1)
      * (8 * wallK k) ≤ 52 * (k : ℝ) ^ 2 := by
    have e : (20 * (wallGap k / 5) ^ 2 * 1 ^ 2 * (8 * wallK k) + 14 * (wallGap k / 5) * 1)
        * (8 * wallK k)
        = 20 * (wallGap k / 5 * (8 * wallK k)) ^ 2 + 14 * (wallGap k / 5 * (8 * wallK k)) := by
      ring
    rw [e, hγT]
    nlinarith only [hX]
  have hρ0 : (0 : ℝ) < 1 / (12000 * (k : ℝ) ^ 2) := by positivity
  have hρCT : 1 / (12000 * (k : ℝ) ^ 2)
      * ((20 * (wallGap k / 5) ^ 2 * 1 ^ 2 * (8 * wallK k) + 14 * (wallGap k / 5) * 1)
        * (8 * wallK k)) ≤ 52 / 12000 := by
    have h1 := mul_le_mul_of_nonneg_left hCT hρ0.le
    have e : 1 / (12000 * (k : ℝ) ^ 2) * (52 * (k : ℝ) ^ 2) = 52 / 12000 := by
      field_simp
    rw [e] at h1
    exact h1
  have hρk : (1 : ℝ) / (12000 * (k : ℝ) ^ 2) ≤ 1 / 160 := by
    rw [div_le_div_iff₀ (by positivity) (by norm_num)]
    nlinarith only [hX]
  have near := tri_two_relay_near (r₁ := wallNear (M + 1) (3 * wallDelta k))
    (r₃ := fun k' k'' => ¬ wallNear (M + 1) (3 * wallDelta k) k' k'')
    (r₅ := fun k' k'' => ¬ wallNear (M + 1) (3 * wallDelta k) k' k'')
    (diracHam_isHermitian (L := M + 1) (ringHop (1200 * wallN k * wallN k) M) (wallMu k))
    (deviceHam_isHermitian (L := M + 1) (ringHop (1200 * wallN k * wallN k) M) 1 (1 + wallGap k))
    (deviceHam_isHermitian (L := M + 1) (ringHop (1200 * wallN k * wallN k) M) 1 (1 + wallGap k))
    (levelSwap_isHermitian (ZMod (M + 1) × Fin 2)) levelSwap_apply_eq_zero_of_site_ne
    (levelSwap_isHermitian (ZMod (M + 1) × Fin 2)) levelSwap_apply_eq_zero_of_site_ne
    gB gB gB gA gA (chainRay _ hψ)
    (deviceRay (deviceShift (((2 * Q : ℕ) : ZMod (M + 1))) _) (deviceShift_ne_zero _ hΨA))
    (deviceRay (deviceShift (((Q : ℕ) : ZMod (M + 1))) _) (deviceShift_ne_zero _ hΨB))
    HB HA clB clA n1 n2 n3 n4 n5 gB' gB' gB' gA' gA' (T := 8 * wallK k) (s := 1 / 40)
    (ρ := 1 / (12000 * (k : ℝ) ^ 2)) (tBA.trans tA8) tA8 (by norm_num)
    (by linarith only [mB]) (by linarith only [mA]) (by norm_num) (by norm_num) hρ0
    (by linarith only [hρk]) (by linarith only [hρCT]) D e θ ψ χ ξ ζ hθ hψ' hχ hξ hζ sb hb1
    hb2 sa ha1 ha2
  obtain ⟨Nb, Na, cb, ca, eb, ea⟩ := near
  refine ⟨Nb, Na, cb, ca, ?_⟩
  rw [gatedErr_add] at eb ea
  obtain ⟨Cc, hCc⟩ : ∃ c : ℝ, c = 20 * (wallGap k / 5) ^ 2 * 1 ^ 2 * (8 * wallK k)
      + 14 * (wallGap k / 5) * 1 := ⟨_, rfl⟩
  rw [← hCc] at eb ea hρCT
  have hCc0 : 0 ≤ Cc := by
    rw [hCc]
    have := hΔ0
    positivity
  have hslack : ∀ ta tb : ℝ, 0 ≤ ta → ta ≤ tb → tb ≤ 8 * wallK k →
      6 * Real.pi * (1 / (12000 * (k : ℝ) ^ 2) * Cc) * (tb - ta) ≤ 1 / 10 :=
    fun ta tb h0 h1 h2 => by
      have h4 : 1 / (12000 * (k : ℝ) ^ 2) * Cc * (tb - ta)
          ≤ 1 / (12000 * (k : ℝ) ^ 2) * Cc * (8 * wallK k) :=
        mul_le_mul_of_nonneg_left (by linarith only [h0, h2]) (mul_nonneg hρ0.le hCc0)
      have e8 : 1 / (12000 * (k : ℝ) ^ 2) * Cc * (8 * wallK k)
          = 1 / (12000 * (k : ℝ) ^ 2) * (Cc * (8 * wallK k)) := by ring
      have h5 : 0 ≤ 1 / (12000 * (k : ℝ) ^ 2) * Cc * (tb - ta) :=
        mul_nonneg (mul_nonneg hρ0.le hCc0) (sub_nonneg.2 h1)
      have h3 : 1 / (12000 * (k : ℝ) ^ 2) * Cc * (tb - ta) ≤ 52 / 12000 := by
        linarith only [h4, e8, hρCT]
      nlinarith only [h3, h5, Real.pi_lt_d2, Real.pi_pos]
  have sB := hslack _ _ HB.ta_nonneg HB.ta_le (HB.tb_le.trans (tBA.trans tA8))
  have sA := hslack _ _ HA.ta_nonneg HA.ta_le (HA.tb_le.trans tA8)
  have m := Har (1 / 10) (by norm_num) (by norm_num) Nb Na
    (eb.trans (by linarith only [sB])) (ea.trans (by linarith only [sA]))
  have hq0 : 0 ≤ wallK k / (k : ℝ) := by positivity
  exact m.trans (by nlinarith only [hq0])

end CSD.RecordLayer

end
