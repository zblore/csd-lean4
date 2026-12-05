/-
Copyright (c) 2026 Zayn Blore. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zayn Blore
-/
module

public import CsdLean4.RecordLayer.UnifiedTorusChartInstance
public import CsdLean4.RecordLayer.UnifiedPentaRun
public import CsdLean4.RecordLayer.TickCountLaw

/-!
# The four resting clocks in one run

**Category:** 7-SigmaLayer (the record layer). BACKLOG #444 — the author's programme "From `Σ`
to physical spacetime", statement S1 of `specs/unified-m7-feasibility.md`, obligations UO-17
and UO-29; fifth brick: the four observers of UD-316 in one flow. No new assumption: the
arena is the four-pointer arena of #381 and each coupling has the form of UA-18.

UD-316 has four observers, each with a flow of its own. Here the eight carriers (four
messengers, four clocks) are one composite carrier, the four gated pointers are the four
pointers of one arena `ℂℙᴺ × T² × T² × T² × T²`, and each pointer is coupled to the gate of
its own messenger and clock. On the fibre where the four profiles vanish, from a product
ray, each pointer turns exactly as it does in its separate flow, so it has the same count.

* `isTickCount_pointer_congr` — two histories whose pointers agree at every time have the
  same counts;
* ★ `quadRun_eq` — the four-pointer run of a carrier with any index type (the four-pointer
  case of `pentaRun_eq`);
* `coincShift_eq_freeShift`, ★ `coincFlow_snd` — the gated pointer of #393 in the terms of
  `freeShift`;
* `arenaKick_idxFreeU_four`, `freeShift_four_first` … `freeShift_four_fourth` — in a
  composite of four carriers a product ray stays a product, and an observable of one carrier
  accumulates along that carrier's own orbit;
* `fourCarrierFlow`, ★★ `fourCarrier_run` — **four carriers and four pointers in one flow**:
  from a product ray on the fibre where the four profiles vanish, pointer `i` is turned by
  `freeShift` of its own carrier and observable;
* `ChartIdx`, `chartGate`, `chartPairRay`, `chartRun`;
* ★★★ `torus_resting_chart_one_arena` — **the four counts of UD-316 are counts of the four
  pointers of one run**, and every point with the read distances is within `M/16` of the
  origin.

## Exact scope

* **The same counts, by an identity of pointer angles.** The proof does not estimate anything
  new: on the fibre where the four profiles vanish no pointer acts on the carrier, the
  composite moves by the product of the eight uncoupled propagators, and each pointer's angle
  at every flow time is the angle of UD-316's pointer. The numbers and the bound `M/16` are
  those of UD-316.
* **Four messengers are four carriers, each on its own copy of the lattice index.** The
  composite's index is the product of eight index types. The four packets are not four
  excitations of one field on one lattice; what the observers share is the labelling of the
  sites and the flow parameter. Nothing couples one observer's carriers to another's.
* **Only the fibre where all four profiles vanish, and only product starts.** A null set of
  fibres and of rays, as in UD-316; four pointers started at `(1/12, 0)`. Off that fibre a
  gate joins its two carriers and the composite does not stay a product; nothing is proved
  there.
* **Each count is read at its own flow time** `t j` in its own window. The counts are of one
  flow line; they are not read at one common time.
* **The places, the speed and the rate are still supplied.** Only the counts are read, so
  UO-29 is not met by its own test, and UO-17 is not met.
* **What UD-316 leaves open stays open**: messengers along the axes only; one accuracy, not
  a limit; a point with the read distances is supposed, not shown to exist; fixed clocks.
* **The arena's dimension** is `(8 L³)⁴` here; the equivalence with `Fin (n + 1)` is a
  parameter.
* **That the flow preserves the product measure** is #381 (`quadMuL_map_fourCoupledFlow`) and
  is not restated.

## References

`specs/future-work.md` (records to spacetime); `specs/unified-record-spacetime-plan.md` (UA-15,
UA-17, UA-18, UO-17, UO-29, UD-122, UD-145, UD-316); `specs/unified-m7-feasibility.md` (S1);
`LF4/QuadCoupledFlow.lean` (#381: `fourCoupledFlow`, `QuadSigma`);
`RecordLayer/UnifiedPentaRun.lean` (`fourCoupledFlow_of_lift_eq_zero`, `freeShift`,
`freeTurn_reindex`, `idxArenaEquiv_kick_free`, `pentaRun_eq`);
`RecordLayer/UnifiedCoincidenceFlow.lean` (#393: `coincFlow`, `coincFlow_prodRay`,
`coincShift`, `arenaKick_idxFreeU_composite`); `RecordLayer/TickCountLaw.lean`
(`hasTicks_congr`); `RecordLayer/UnifiedTorusChartInstance.lean` (UD-316:
`torus_resting_chart_instance`, `chartAx`, `chartDist`, `chartPacket_ne_zero`);
`CV/ProductRay.lean` (`prodRay`, `arenaObs_kronecker_one`, `arenaObs_one_kronecker`,
`kronecker_isHermitian`).
-/

@[expose] public section

noncomputable section

open CSD.CV CSD.LF4 Projectivization Matrix.UnitaryGroup MeasureTheory NormedSpace Set
open scoped Manifold ContDiff Matrix Matrix.Norms.L2Operator LinearAlgebra.Projectivization
open scoped Topology Kronecker RealInnerProductSpace

namespace CSD.RecordLayer

/-! ### Counts of pointers that agree -/

section Counts

variable {X Y : Type*}

/-- **Two histories whose pointers agree at every time of `[0, T]` have the same counts.** -/
theorem isTickCount_pointer_congr {π : X → KTorus} {π' : Y → KTorus} {γ : ℝ → X}
    {γ' : ℝ → Y} {T : ℝ} (h : ∀ t, 0 ≤ t → t ≤ T → π (γ t) = π' (γ' t)) (N : ℕ) :
    IsTickCount {x : X | π x ∈ readyArc 2} {x : X | π x ∈ displayArc} γ T N
      ↔ IsTickCount {y : Y | π' y ∈ readyArc 2} {y : Y | π' y ∈ displayArc} γ' T N := by
  have hc : ∀ n, HasTicks {x : X | π x ∈ readyArc 2} {x : X | π x ∈ displayArc} γ T n
      ↔ HasTicks {y : Y | π' y ∈ readyArc 2} {y : Y | π' y ∈ displayArc} γ' T n := fun n =>
    hasTicks_congr (fun t h0 hT =>
      ⟨by
        show π (γ t) ∈ readyArc 2 ↔ π' (γ' t) ∈ readyArc 2
        rw [h t h0 hT], by
        show π (γ t) ∈ displayArc ↔ π' (γ' t) ∈ displayArc
        rw [h t h0 hT]⟩) n
  rw [IsTickCount, IsTickCount, hc N, hc (N + 1)]

end Counts

/-! ### The four-pointer run of a carrier with any index type -/

section QuadRun

variable {ν : Type*} [Fintype ν] [DecidableEq ν] {N : ℕ} (e : ν ≃ Fin (N + 1))
  {H G₁ G₂ G₃ G₄ : Matrix ν ν ℂ} {f g k l : ℝ → ℝ}

/-- ★ **The four-pointer run of a carrier.** The flow of the four-pointer arena of #381 for a
carrier with any index type, from a ray on the fibre where the four profiles vanish: the
carrier moves by its uncoupled propagator, and pointer `i` is at
`pshift (freeShift G_i z_i p t)` of its start. -/
theorem quadRun_eq (hH : H.IsHermitian) (hG₁ : G₁.IsHermitian) (hG₂ : G₂.IsHermitian)
    (hf : Function.Periodic f 1) (hg : Function.Periodic g 1) (hk : Function.Periodic k 1)
    (hl : Function.Periodic l 1) (hc : ContDiff ℝ ∞ f) (hcg : ContDiff ℝ ∞ g)
    (hck : ContDiff ℝ ∞ k) (hcl : ContDiff ℝ ∞ l) (p : GenArena ν) {θ ψ χ ξ : KTorus}
    (hθ : hf.lift θ.2 = 0) (hψ : hg.lift ψ.2 = 0) (hχ : hk.lift χ.2 = 0)
    (hξ : hl.lift ξ.2 = 0) (t : ℝ) :
    fourCoupledFlow (Matrix.reindex e e H) (Matrix.reindex e e G₁) (Matrix.reindex e e G₂)
        (Matrix.reindex e e G₃) (Matrix.reindex e e G₄) hf hg hk hl hc hcg hck hcl t
        ((((idxArenaEquiv e p, θ), ψ), χ), ξ)
      = ((((idxArenaEquiv e (arenaKick (idxFreeU hH t) p),
              pshift (freeShift hH G₁ (hf.deriv_periodic.lift θ.2) p t) θ),
            pshift (freeShift hH G₂ (hg.deriv_periodic.lift ψ.2) p t) ψ),
           pshift (freeShift hH G₃ (hk.deriv_periodic.lift χ.2) p t) χ),
         pshift (freeShift hH G₄ (hl.deriv_periodic.lift ξ.2) p t) ξ) := by
  rw [fourCoupledFlow_of_lift_eq_zero (hH.reindex e) (hG₁.reindex e) (hG₂.reindex e) hf hg hk
    hl hc hcg hck hcl _ hθ hψ hχ hξ]
  rw [freeTurn_reindex e hH G₁, freeTurn_reindex e hH G₂, freeTurn_reindex e hH G₃,
    freeTurn_reindex e hH G₄, idxArenaEquiv_kick_free e hH]

end QuadRun

/-! ### The gated pointer of a pair, in the terms of `freeShift` -/

section Pair

variable {ι κ : Type*} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ] {a b : ℕ}
  (e₁ : ι ≃ Fin (a + 1)) (e₂ : κ ≃ Fin (b + 1)) {f h : ℝ → ℝ}
  {A₀ : Matrix ι ι ℂ} {C₀ : Matrix κ κ ℂ} {G₁ G₂ : Matrix (ι × κ) (ι × κ) ℂ}

/-- The displacement of #393 is `freeShift` of the composite from the product ray. -/
theorem coincShift_eq_freeShift (hA : A₀.IsHermitian) (hC : C₀.IsHermitian)
    (G : Matrix (ι × κ) (ι × κ) ℂ) (z : ℝ) (p : GenArena ι) (q : GenArena κ) (t : ℝ) :
    coincShift hA hC G z p q t
      = freeShift (compositeH_isHermitian hA hC) G z (prodRay p q) t := by
  simp only [coincShift, freeShift, arenaKick_idxFreeU_composite hA hC]

/-- ★ **The last pointer of the two-pointer flow of a pair**, from a product ray on the fibre
where both profiles vanish. -/
theorem coincFlow_snd (hA : A₀.IsHermitian) (hC : C₀.IsHermitian) (hG₁ : G₁.IsHermitian)
    (hG₂ : G₂.IsHermitian) (hf : Function.Periodic f 1) (hh : Function.Periodic h 1)
    (hc : ContDiff ℝ ∞ f) (hch : ContDiff ℝ ∞ h) (t : ℝ) (p : GenArena ι) (q : GenArena κ)
    {θ ψ : KTorus} (hθ : hf.lift θ.2 = 0) (hψ : hh.lift ψ.2 = 0) :
    (coincFlow e₁ e₂ A₀ C₀ G₁ G₂ hf hh hc hch t
        ((idxArenaEquiv (prodIdx e₁ e₂) (prodRay p q), θ), ψ)).2
      = pshift (freeShift (compositeH_isHermitian hA hC) G₂ (hh.deriv_periodic.lift ψ.2)
          (prodRay p q) t) ψ := by
  rw [coincFlow_prodRay e₁ e₂ hA hC hG₁ hG₂ hf hh hc hch t p q hθ hψ,
    ← coincShift_eq_freeShift]
  rfl

end Pair

/-! ### Four carriers and four pointers in one flow -/

section Four

variable {ν₁ ν₂ ν₃ ν₄ : Type*} [Fintype ν₁] [DecidableEq ν₁] [Fintype ν₂] [DecidableEq ν₂]
  [Fintype ν₃] [DecidableEq ν₃] [Fintype ν₄] [DecidableEq ν₄]
  {H₁ : Matrix ν₁ ν₁ ℂ} {H₂ : Matrix ν₂ ν₂ ℂ} {H₃ : Matrix ν₃ ν₃ ℂ} {H₄ : Matrix ν₄ ν₄ ℂ}

/-- In a composite of four carriers a product ray stays a product, each carrier moving by
its own uncoupled propagator. -/
theorem arenaKick_idxFreeU_four (h₁ : H₁.IsHermitian) (h₂ : H₂.IsHermitian)
    (h₃ : H₃.IsHermitian) (h₄ : H₄.IsHermitian) (t : ℝ) (p₁ : GenArena ν₁)
    (p₂ : GenArena ν₂) (p₃ : GenArena ν₃) (p₄ : GenArena ν₄) :
    arenaKick (idxFreeU (compositeH_isHermitian (compositeH_isHermitian h₁ h₂)
        (compositeH_isHermitian h₃ h₄)) t) (prodRay (prodRay p₁ p₂) (prodRay p₃ p₄))
      = prodRay
          (prodRay (arenaKick (idxFreeU h₁ t) p₁) (arenaKick (idxFreeU h₂ t) p₂))
          (prodRay (arenaKick (idxFreeU h₃ t) p₃) (arenaKick (idxFreeU h₄ t) p₄)) := by
  rw [arenaKick_idxFreeU_composite (compositeH_isHermitian h₁ h₂)
    (compositeH_isHermitian h₃ h₄), arenaKick_idxFreeU_composite h₁ h₂,
    arenaKick_idxFreeU_composite h₃ h₄]

/-- An observable of the first of four carriers accumulates along that carrier's orbit. -/
theorem freeShift_four_first (h₁ : H₁.IsHermitian) (h₂ : H₂.IsHermitian)
    (h₃ : H₃.IsHermitian) (h₄ : H₄.IsHermitian) (G : Matrix ν₁ ν₁ ℂ) (z : ℝ)
    (p₁ : GenArena ν₁) (p₂ : GenArena ν₂) (p₃ : GenArena ν₃) (p₄ : GenArena ν₄) (t : ℝ) :
    freeShift (compositeH_isHermitian (compositeH_isHermitian h₁ h₂)
        (compositeH_isHermitian h₃ h₄))
        ((G ⊗ₖ (1 : Matrix ν₂ ν₂ ℂ)) ⊗ₖ (1 : Matrix (ν₃ × ν₄) (ν₃ × ν₄) ℂ)) z
        (prodRay (prodRay p₁ p₂) (prodRay p₃ p₄)) t
      = freeShift h₁ G z p₁ t := by
  simp only [freeShift, arenaKick_idxFreeU_four h₁ h₂ h₃ h₄, arenaObs_kronecker_one]

/-- An observable of the second of four carriers accumulates along that carrier's orbit. -/
theorem freeShift_four_second (h₁ : H₁.IsHermitian) (h₂ : H₂.IsHermitian)
    (h₃ : H₃.IsHermitian) (h₄ : H₄.IsHermitian) (G : Matrix ν₂ ν₂ ℂ) (z : ℝ)
    (p₁ : GenArena ν₁) (p₂ : GenArena ν₂) (p₃ : GenArena ν₃) (p₄ : GenArena ν₄) (t : ℝ) :
    freeShift (compositeH_isHermitian (compositeH_isHermitian h₁ h₂)
        (compositeH_isHermitian h₃ h₄))
        (((1 : Matrix ν₁ ν₁ ℂ) ⊗ₖ G) ⊗ₖ (1 : Matrix (ν₃ × ν₄) (ν₃ × ν₄) ℂ)) z
        (prodRay (prodRay p₁ p₂) (prodRay p₃ p₄)) t
      = freeShift h₂ G z p₂ t := by
  simp only [freeShift, arenaKick_idxFreeU_four h₁ h₂ h₃ h₄, arenaObs_kronecker_one,
    arenaObs_one_kronecker]

/-- An observable of the third of four carriers accumulates along that carrier's orbit. -/
theorem freeShift_four_third (h₁ : H₁.IsHermitian) (h₂ : H₂.IsHermitian)
    (h₃ : H₃.IsHermitian) (h₄ : H₄.IsHermitian) (G : Matrix ν₃ ν₃ ℂ) (z : ℝ)
    (p₁ : GenArena ν₁) (p₂ : GenArena ν₂) (p₃ : GenArena ν₃) (p₄ : GenArena ν₄) (t : ℝ) :
    freeShift (compositeH_isHermitian (compositeH_isHermitian h₁ h₂)
        (compositeH_isHermitian h₃ h₄))
        ((1 : Matrix (ν₁ × ν₂) (ν₁ × ν₂) ℂ) ⊗ₖ (G ⊗ₖ (1 : Matrix ν₄ ν₄ ℂ))) z
        (prodRay (prodRay p₁ p₂) (prodRay p₃ p₄)) t
      = freeShift h₃ G z p₃ t := by
  simp only [freeShift, arenaKick_idxFreeU_four h₁ h₂ h₃ h₄, arenaObs_kronecker_one,
    arenaObs_one_kronecker]

/-- An observable of the fourth of four carriers accumulates along that carrier's orbit. -/
theorem freeShift_four_fourth (h₁ : H₁.IsHermitian) (h₂ : H₂.IsHermitian)
    (h₃ : H₃.IsHermitian) (h₄ : H₄.IsHermitian) (G : Matrix ν₄ ν₄ ℂ) (z : ℝ)
    (p₁ : GenArena ν₁) (p₂ : GenArena ν₂) (p₃ : GenArena ν₃) (p₄ : GenArena ν₄) (t : ℝ) :
    freeShift (compositeH_isHermitian (compositeH_isHermitian h₁ h₂)
        (compositeH_isHermitian h₃ h₄))
        ((1 : Matrix (ν₁ × ν₂) (ν₁ × ν₂) ℂ) ⊗ₖ ((1 : Matrix ν₃ ν₃ ℂ) ⊗ₖ G)) z
        (prodRay (prodRay p₁ p₂) (prodRay p₃ p₄)) t
      = freeShift h₄ G z p₄ t := by
  simp only [freeShift, arenaKick_idxFreeU_four h₁ h₂ h₃ h₄, arenaObs_one_kronecker]

variable {n : ℕ} (e : (ν₁ × ν₂) × (ν₃ × ν₄) ≃ Fin (n + 1)) {f g k l : ℝ → ℝ}
  {G₁ : Matrix ν₁ ν₁ ℂ} {G₂ : Matrix ν₂ ν₂ ℂ} {G₃ : Matrix ν₃ ν₃ ℂ} {G₄ : Matrix ν₄ ν₄ ℂ}

/-- **The joint flow of four carriers with four pointers**, pointer `i` coupled to the
observable `G_i` of carrier `i` alone: the four-pointer flow of #381 for the composite
`H₁ ⊗ 1 ⊗ 1 ⊗ 1 + … + 1 ⊗ 1 ⊗ 1 ⊗ H₄`. -/
def fourCarrierFlow (H₁ : Matrix ν₁ ν₁ ℂ) (H₂ : Matrix ν₂ ν₂ ℂ) (H₃ : Matrix ν₃ ν₃ ℂ)
    (H₄ : Matrix ν₄ ν₄ ℂ) (G₁ : Matrix ν₁ ν₁ ℂ) (G₂ : Matrix ν₂ ν₂ ℂ) (G₃ : Matrix ν₃ ν₃ ℂ)
    (G₄ : Matrix ν₄ ν₄ ℂ) (hf : Function.Periodic f 1) (hg : Function.Periodic g 1)
    (hk : Function.Periodic k 1) (hl : Function.Periodic l 1) (hc : ContDiff ℝ ∞ f)
    (hcg : ContDiff ℝ ∞ g) (hck : ContDiff ℝ ∞ k) (hcl : ContDiff ℝ ∞ l) (t : ℝ) :
    QuadSigma n → QuadSigma n :=
  fourCoupledFlow
    (Matrix.reindex e e (compositeH (compositeH H₁ H₂) (compositeH H₃ H₄)))
    (Matrix.reindex e e
      ((G₁ ⊗ₖ (1 : Matrix ν₂ ν₂ ℂ)) ⊗ₖ (1 : Matrix (ν₃ × ν₄) (ν₃ × ν₄) ℂ)))
    (Matrix.reindex e e
      (((1 : Matrix ν₁ ν₁ ℂ) ⊗ₖ G₂) ⊗ₖ (1 : Matrix (ν₃ × ν₄) (ν₃ × ν₄) ℂ)))
    (Matrix.reindex e e
      ((1 : Matrix (ν₁ × ν₂) (ν₁ × ν₂) ℂ) ⊗ₖ (G₃ ⊗ₖ (1 : Matrix ν₄ ν₄ ℂ))))
    (Matrix.reindex e e
      ((1 : Matrix (ν₁ × ν₂) (ν₁ × ν₂) ℂ) ⊗ₖ ((1 : Matrix ν₃ ν₃ ℂ) ⊗ₖ G₄)))
    hf hg hk hl hc hcg hck hcl t

/-- ★★ **Four carriers and four pointers in one flow.** From a product ray of the four
carriers, on the fibre where the four profiles vanish: the composite stays a product, each
carrier moving by its own uncoupled propagator, and pointer `i` is turned by `freeShift` of
carrier `i` and its observable, as if the other three carriers and pointers were absent. -/
theorem fourCarrier_run (h₁ : H₁.IsHermitian) (h₂ : H₂.IsHermitian) (h₃ : H₃.IsHermitian)
    (h₄ : H₄.IsHermitian) (hG₁ : G₁.IsHermitian) (hG₂ : G₂.IsHermitian)
    (hf : Function.Periodic f 1) (hg : Function.Periodic g 1) (hk : Function.Periodic k 1)
    (hl : Function.Periodic l 1) (hc : ContDiff ℝ ∞ f) (hcg : ContDiff ℝ ∞ g)
    (hck : ContDiff ℝ ∞ k) (hcl : ContDiff ℝ ∞ l) (p₁ : GenArena ν₁) (p₂ : GenArena ν₂)
    (p₃ : GenArena ν₃) (p₄ : GenArena ν₄) {θ ψ χ ξ : KTorus} (hθ : hf.lift θ.2 = 0)
    (hψ : hg.lift ψ.2 = 0) (hχ : hk.lift χ.2 = 0) (hξ : hl.lift ξ.2 = 0) (t : ℝ) :
    fourCarrierFlow e H₁ H₂ H₃ H₄ G₁ G₂ G₃ G₄ hf hg hk hl hc hcg hck hcl t
        ((((idxArenaEquiv e (prodRay (prodRay p₁ p₂) (prodRay p₃ p₄)), θ), ψ), χ), ξ)
      = ((((idxArenaEquiv e (prodRay
                (prodRay (arenaKick (idxFreeU h₁ t) p₁) (arenaKick (idxFreeU h₂ t) p₂))
                (prodRay (arenaKick (idxFreeU h₃ t) p₃) (arenaKick (idxFreeU h₄ t) p₄))),
              pshift (freeShift h₁ G₁ (hf.deriv_periodic.lift θ.2) p₁ t) θ),
            pshift (freeShift h₂ G₂ (hg.deriv_periodic.lift ψ.2) p₂ t) ψ),
           pshift (freeShift h₃ G₃ (hk.deriv_periodic.lift χ.2) p₃ t) χ),
         pshift (freeShift h₄ G₄ (hl.deriv_periodic.lift ξ.2) p₄ t) ξ) := by
  rw [fourCarrierFlow, quadRun_eq e
    (compositeH_isHermitian (compositeH_isHermitian h₁ h₂) (compositeH_isHermitian h₃ h₄))
    (kronecker_isHermitian (kronecker_isHermitian hG₁ Matrix.isHermitian_one)
      Matrix.isHermitian_one)
    (kronecker_isHermitian (kronecker_isHermitian Matrix.isHermitian_one hG₂)
      Matrix.isHermitian_one) hf hg hk hl hc hcg hck hcl _ hθ hψ hχ hξ,
    freeShift_four_first h₁ h₂ h₃ h₄, freeShift_four_second h₁ h₂ h₃ h₄,
    freeShift_four_third h₁ h₂ h₃ h₄, freeShift_four_fourth h₁ h₂ h₃ h₄,
    arenaKick_idxFreeU_four h₁ h₂ h₃ h₄]

end Four

/-! ### The four clocks of UD-316 in one run -/

section Instance

variable {L : ℕ} [NeZero L]

/-- The index of one observer's two carriers: a messenger on the three-axis lattice with a
four-component spinor, and a two-level clock. -/
abbrev ChartIdx (L : ℕ) : Type := ((Fin 3 → ZMod L) × (Fin 2 × Fin 2)) × Fin 2

/-- The gate of the observer `j`: "the messenger is not within `π/20000` of the clock's site
on every axis", times the clock's quadrature. -/
def chartGate (L : ℕ) [NeZero L] (M : ℕ) (j : Fin 4) : Matrix (ChartIdx L) (ChartIdx L) ℂ :=
  gateOp (Prod.fst : (Fin 3 → ZMod L) × (Fin 2 × Fin 2) → Fin 3 → ZMod L)
    (fun _ : Fin 2 => (Pi.single (chartAx j) ((chartDist M j : ℕ) : ZMod L) :
      Fin 3 → ZMod L))
    (fun k k' => ¬ torusNear L (fun _ => Real.pi / 20000) k k') tickClockY

/-- The start of the observer `j`'s two carriers: its messenger packet at the origin and its
clock. -/
def chartPairRay {M : ℕ} (hL : L = 8 * M) (hM : 10 ^ 35 ≤ M) (j : Fin 4) :
    GenArena (ChartIdx L) :=
  prodRay (Projectivization.mk ℂ _ (chartPacket_ne_zero hL hM (chartAx j)))
    (Projectivization.mk ℂ tickClockVec tickClockVec_ne_zero)

/-- **The one run**: the eight carriers of the four observers of UD-316 and their four gated
pointers, on the four-pointer arena, from the product of the four observers' starts with
every pointer at `(1/12, 0)`. -/
def chartRun {M : ℕ} (hL : L = 8 * M) (hM : 10 ^ 35 ≤ M) {n : ℕ}
    (e : (ChartIdx L × ChartIdx L) × (ChartIdx L × ChartIdx L) ≃ Fin (n + 1)) (s : ℝ) :
    QuadSigma n :=
  fourCarrierFlow e
    (compositeH (latticeDiracHam (L := L) (fun i : Fin 3 => pauli 0 ⊗ₖ pauli i)
      (pauli 2 ⊗ₖ (1 : Matrix (Fin 2) (Fin 2) ℂ)) 2 1) (tickClockH (220000 / (M : ℝ))))
    (compositeH (latticeDiracHam (L := L) (fun i : Fin 3 => pauli 0 ⊗ₖ pauli i)
      (pauli 2 ⊗ₖ (1 : Matrix (Fin 2) (Fin 2) ℂ)) 2 1) (tickClockH (220000 / (M : ℝ))))
    (compositeH (latticeDiracHam (L := L) (fun i : Fin 3 => pauli 0 ⊗ₖ pauli i)
      (pauli 2 ⊗ₖ (1 : Matrix (Fin 2) (Fin 2) ℂ)) 2 1) (tickClockH (220000 / (M : ℝ))))
    (compositeH (latticeDiracHam (L := L) (fun i : Fin 3 => pauli 0 ⊗ₖ pauli i)
      (pauli 2 ⊗ₖ (1 : Matrix (Fin 2) (Fin 2) ℂ)) 2 1) (tickClockH (220000 / (M : ℝ))))
    (chartGate L M 0) (chartGate L M 1) (chartGate L M 2) (chartGate L M 3)
    (scaledTrainF_periodic (27500 / (M : ℝ))) (scaledTrainF_periodic (27500 / (M : ℝ)))
    (scaledTrainF_periodic (27500 / (M : ℝ))) (scaledTrainF_periodic (27500 / (M : ℝ)))
    (contDiff_scaledTrainF (27500 / (M : ℝ))) (contDiff_scaledTrainF (27500 / (M : ℝ)))
    (contDiff_scaledTrainF (27500 / (M : ℝ))) (contDiff_scaledTrainF (27500 / (M : ℝ))) s
    ((((idxArenaEquiv e (prodRay (prodRay (chartPairRay hL hM 0) (chartPairRay hL hM 1))
            (prodRay (chartPairRay hL hM 2) (chartPairRay hL hM 3))),
          ((((1 / 12 : ℝ) : CircleFibre)), (0 : AddCircle (1 : ℝ)))),
        ((((1 / 12 : ℝ) : CircleFibre)), (0 : AddCircle (1 : ℝ)))),
      ((((1 / 12 : ℝ) : CircleFibre)), (0 : AddCircle (1 : ℝ)))),
     ((((1 / 12 : ℝ) : CircleFibre)), (0 : AddCircle (1 : ℝ))))

/-- ★★★ **The four resting clocks of UD-316 in one run.** The lattice, the four clocks, the
four messengers, the gates, the profile and the starts of `torus_resting_chart_instance`,
with the eight carriers one composite carrier and the four gated pointers the four pointers
of one arena (`chartRun`). At any reading times `t j` with
`3d_j/8 − M/40000 ≤ t j ≤ 3d_j/8 + M/40000`, `d_j` the observer's site, the four pointers of
that one flow line have tick counts `N j`, and every point `y` of space whose distance to
each observer's site is `(8/3) · N j · 2π/(220000/M)` is within `M/16` of the origin. -/
theorem torus_resting_chart_one_arena {M : ℕ} (hL : L = 8 * M) (hM : 10 ^ 35 ≤ M) {n : ℕ}
    (e : (ChartIdx L × ChartIdx L) × (ChartIdx L × ChartIdx L) ≃ Fin (n + 1))
    (t : Fin 4 → ℝ) (ht1 : ∀ j, 3 * (chartDist M j : ℝ) / 8 - M / 40000 ≤ t j)
    (ht2 : ∀ j, t j ≤ 3 * (chartDist M j : ℝ) / 8 + M / 40000) :
    ∃ N : Fin 4 → ℕ,
      IsTickCount {x : QuadSigma n | x.1.1.1.2 ∈ readyArc 2}
          {x : QuadSigma n | x.1.1.1.2 ∈ displayArc} (chartRun hL hM e) (t 0) (N 0)
        ∧ IsTickCount {x : QuadSigma n | x.1.1.2 ∈ readyArc 2}
          {x : QuadSigma n | x.1.1.2 ∈ displayArc} (chartRun hL hM e) (t 1) (N 1)
        ∧ IsTickCount {x : QuadSigma n | x.1.2 ∈ readyArc 2}
          {x : QuadSigma n | x.1.2 ∈ displayArc} (chartRun hL hM e) (t 2) (N 2)
        ∧ IsTickCount {x : QuadSigma n | x.2 ∈ readyArc 2}
          {x : QuadSigma n | x.2 ∈ displayArc} (chartRun hL hM e) (t 3) (N 3)
        ∧ ∀ y : EuclideanSpace ℝ (Fin 3),
            (∀ j, ‖y - EuclideanSpace.single (chartAx j) (chartDist M j : ℝ)‖
              = 8 / 3 * ((N j : ℝ) * (2 * Real.pi / (220000 / (M : ℝ))))) →
            ‖y‖ ≤ (M : ℝ) / 16 := by
  obtain ⟨a, ha⟩ := Nat.exists_eq_succ_of_ne_zero
    (Fintype.card_ne_zero (α := (Fin 3 → ZMod L) × (Fin 2 × Fin 2)))
  obtain ⟨N, hN, hY⟩ := torus_resting_chart_instance (a := a) hL hM
    (Fintype.equivFinOfCardEq ha) t ht1 ht2
  have hD := latticeDiracHam_isHermitian (L := L) cliffordThree 2 1
  have hC := tickClockH_isHermitian (220000 / (M : ℝ))
  have hP := compositeH_isHermitian hD hC
  have hG : ∀ j, (chartGate L M j).IsHermitian := fun j =>
    gateOp_isHermitian _ _ _ tickClockY_isHermitian (fun i j hij => absurd rfl hij)
  have hψ := scaledTrainF_lift_zero (27500 / (M : ℝ))
  -- each observer's pointer in its own flow
  have key : ∀ j s,
      (coincFlow (Fintype.equivFinOfCardEq ha) (Equiv.refl (Fin 2))
          (latticeDiracHam (L := L) (fun i : Fin 3 => pauli 0 ⊗ₖ pauli i)
            (pauli 2 ⊗ₖ (1 : Matrix (Fin 2) (Fin 2) ℂ)) 2 1)
          (tickClockH (220000 / (M : ℝ))) 0 (chartGate L M j)
          trainF_periodic (scaledTrainF_periodic (27500 / (M : ℝ))) contDiff_trainF
          (contDiff_scaledTrainF (27500 / (M : ℝ))) s
          ((idxArenaEquiv (prodIdx (Fintype.equivFinOfCardEq ha) (Equiv.refl (Fin 2)))
            (prodRay (Projectivization.mk ℂ _ (chartPacket_ne_zero hL hM (chartAx j)))
              (Projectivization.mk ℂ tickClockVec tickClockVec_ne_zero)), arrivalFibre),
            ((((1 / 12 : ℝ) : CircleFibre)), (0 : AddCircle (1 : ℝ))))).2
        = pshift (freeShift hP (chartGate L M j)
            ((scaledTrainF_periodic (27500 / (M : ℝ))).deriv_periodic.lift 0)
            (chartPairRay hL hM j) s)
            ((((1 / 12 : ℝ) : CircleFibre)), (0 : AddCircle (1 : ℝ))) := fun j s =>
    coincFlow_snd _ _ hD hC Matrix.isHermitian_zero (hG j) trainF_periodic
      (scaledTrainF_periodic (27500 / (M : ℝ))) contDiff_trainF
      (contDiff_scaledTrainF (27500 / (M : ℝ))) s _ _ trainF_lift_zero hψ
  -- the four pointers of the one run
  have hrun := fun s => fourCarrier_run e hP hP hP hP (hG 0) (hG 1) (G₃ := chartGate L M 2)
    (G₄ := chartGate L M 3)
    (scaledTrainF_periodic (27500 / (M : ℝ))) (scaledTrainF_periodic (27500 / (M : ℝ)))
    (scaledTrainF_periodic (27500 / (M : ℝ))) (scaledTrainF_periodic (27500 / (M : ℝ)))
    (contDiff_scaledTrainF (27500 / (M : ℝ))) (contDiff_scaledTrainF (27500 / (M : ℝ)))
    (contDiff_scaledTrainF (27500 / (M : ℝ))) (contDiff_scaledTrainF (27500 / (M : ℝ)))
    (chartPairRay hL hM 0) (chartPairRay hL hM 1) (chartPairRay hL hM 2)
    (chartPairRay hL hM 3)
    (θ := ((((1 / 12 : ℝ) : CircleFibre)), (0 : AddCircle (1 : ℝ))))
    (ψ := ((((1 / 12 : ℝ) : CircleFibre)), (0 : AddCircle (1 : ℝ))))
    (χ := ((((1 / 12 : ℝ) : CircleFibre)), (0 : AddCircle (1 : ℝ))))
    (ξ := ((((1 / 12 : ℝ) : CircleFibre)), (0 : AddCircle (1 : ℝ)))) hψ hψ hψ hψ s
  refine ⟨N, ?_, ?_, ?_, ?_, hY⟩
  · exact (isTickCount_pointer_congr (π := fun x : EchoSigma (a * (1 + 1) + 1) => x.2)
      (π' := fun x : QuadSigma n => x.1.1.1.2) (γ' := chartRun hL hM e)
      (fun s _ _ => (key 0 s).trans
        (congrArg (fun x : QuadSigma n => x.1.1.1.2) (hrun s)).symm) (N 0)).1 (hN 0)
  · exact (isTickCount_pointer_congr (π := fun x : EchoSigma (a * (1 + 1) + 1) => x.2)
      (π' := fun x : QuadSigma n => x.1.1.2) (γ' := chartRun hL hM e)
      (fun s _ _ => (key 1 s).trans
        (congrArg (fun x : QuadSigma n => x.1.1.2) (hrun s)).symm) (N 1)).1 (hN 1)
  · exact (isTickCount_pointer_congr (π := fun x : EchoSigma (a * (1 + 1) + 1) => x.2)
      (π' := fun x : QuadSigma n => x.1.2) (γ' := chartRun hL hM e)
      (fun s _ _ => (key 2 s).trans
        (congrArg (fun x : QuadSigma n => x.1.2) (hrun s)).symm) (N 2)).1 (hN 2)
  · exact (isTickCount_pointer_congr (π := fun x : EchoSigma (a * (1 + 1) + 1) => x.2)
      (π' := fun x : QuadSigma n => x.2) (γ' := chartRun hL hM e)
      (fun s _ _ => (key 3 s).trans
        (congrArg (fun x : QuadSigma n => x.2) (hrun s)).symm) (N 3)).1 (hN 3)

end Instance

end CSD.RecordLayer

end
