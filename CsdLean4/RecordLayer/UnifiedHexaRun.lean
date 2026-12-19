/-
Copyright (c) 2026 Zayn Blore. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zayn Blore
-/
module

public import CsdLean4.LF4.HexaCoupledFlow
public import CsdLean4.RecordLayer.UnifiedTorusOneArena

/-!
# Six carriers and six pointers in one flow

**Category:** 7-SigmaLayer (the record layer; the geometry half of records→spacetime).
BACKLOG #446 (towards #298; the cone route, the six gated pointers of the triangle in one flow).
No new assumption: the arena is the six-pointer arena of `LF4/HexaCoupledFlow.lean` and each
coupling has the form of UA-18.

`fourCarrier_run` (`RecordLayer/UnifiedTorusOneArena.lean`) puts four carriers with four pointers
in one flow of the four-pointer arena. Here the same is done for six.

* `sixCoupledFlow_of_lift_eq_zero` — the six-pointer flow on the fibre where the six profiles
  vanish;
* `hexaRun_eq` — the six-pointer run of a carrier with any index type;
* `arenaKick_idxFreeU_six`, `freeShift_six_first` … `freeShift_six_sixth`;
* `sixCarrierFlow`, ★★ `sixCarrier_run` — **six carriers and six pointers in one flow: from a
  product ray, on the fibre where the six profiles vanish, the composite stays a product and
  pointer `i` is turned by `freeShift` of carrier `i` and its observable.**

## Exact scope

* **Six carriers, each on its own index type.** The composite's index is
  `((ν₁ × ν₂) × (ν₃ × ν₄)) × (ν₅ × ν₆)`. Pointer `i` is coupled to an observable of carrier `i`
  alone, and nothing couples one carrier to another.
* **Only the fibre where all six profiles vanish, and only product starts.** Off that fibre
  nothing is proved.
* **That the flow preserves the product measure** is `hexaMuL_map_sixCoupledFlow` and is not
  restated.

References: `specs/BACKLOG.md` #446, #389, #381; `specs/unified-record-spacetime-plan.md`
(UA-18, UD-317, UD-344); `LF4/HexaCoupledFlow.lean` (`sixCoupledFlow`, `HexaSigma`);
`RecordLayer/UnifiedPentaRun.lean` (`fiveCoupledFlow_of_lift_eq_zero`, `freeTurn`, `freeShift`,
`freeTurn_reindex`, `idxArenaEquiv_kick_free`); `RecordLayer/UnifiedTorusOneArena.lean`
(`arenaKick_idxFreeU_four`, `fourCarrier_run`); `CV/ProductRay.lean` (`prodRay`,
`arenaObs_kronecker_one`, `arenaObs_one_kronecker`); `specs/future-work.md`.
-/

@[expose] public section

noncomputable section

open CSD.CV CSD.LF4 Projectivization Matrix.UnitaryGroup MeasureTheory NormedSpace Set
open scoped Manifold ContDiff Matrix Matrix.Norms.L2Operator LinearAlgebra.Projectivization
open scoped Topology Kronecker RealInnerProductSpace

namespace CSD.RecordLayer

/-! ### The six-pointer flow on the fibre where the profiles vanish -/

section Fibre

variable {N : ℕ} {f g k l r w : ℝ → ℝ}
  {A BA BB BC BD BE BF : Matrix (Fin (N + 1)) (Fin (N + 1)) ℂ}

/-- **The six-pointer flow on the fibre where all six profiles vanish.** The ray moves by the
uncoupled Schrödinger unitary of `A`, and each pointer is turned by its profile's derivative
times the accumulated `−2⟨B⟩` of its own observable along that orbit. -/
theorem sixCoupledFlow_of_lift_eq_zero (hA : A.IsHermitian) (hBA : BA.IsHermitian)
    (hBB : BB.IsHermitian) (hf : Function.Periodic f 1) (hg : Function.Periodic g 1)
    (hk : Function.Periodic k 1) (hl : Function.Periodic l 1) (hr : Function.Periodic r 1)
    (hw : Function.Periodic w 1) (hc : ContDiff ℝ ∞ f) (hcg : ContDiff ℝ ∞ g)
    (hck : ContDiff ℝ ∞ k) (hcl : ContDiff ℝ ∞ l) (hcr : ContDiff ℝ ∞ r)
    (hcw : ContDiff ℝ ∞ w) (x : CPN (N + 1)) {θ ψ χ ξ ζ η : KTorus} (hθ : hf.lift θ.2 = 0)
    (hψ : hg.lift ψ.2 = 0) (hχ : hk.lift χ.2 = 0) (hξ : hl.lift ξ.2 = 0)
    (hζ : hr.lift ζ.2 = 0) (hη : hw.lift η.2 = 0) (t : ℝ) :
    sixCoupledFlow A BA BB BC BD BE BF hf hg hk hl hr hw hc hcg hck hcl hcr hcw t
        ((((((x, θ), ψ), χ), ξ), ζ), η)
      = ((((((Matrix.schrodingerUnitary hA t • x,
                  pshift (freeTurn hA BA (hf.deriv_periodic.lift θ.2) x t) θ),
                pshift (freeTurn hA BB (hg.deriv_periodic.lift ψ.2) x t) ψ),
               pshift (freeTurn hA BC (hk.deriv_periodic.lift χ.2) x t) χ),
              pshift (freeTurn hA BD (hl.deriv_periodic.lift ξ.2) x t) ξ),
            pshift (freeTurn hA BE (hr.deriv_periodic.lift ζ.2) x t) ζ),
         pshift (freeTurn hA BF (hw.deriv_periodic.lift η.2) x t) η) := by
  refine Prod.ext ?_ ?_
  · rw [sixCoupledFlow_fst_of_lift_eq_zero A BA BB BC BD BE BF hf hg hk hl hr hw hc hcg hck hcl
        hcr hcw t _ hη,
      fiveCoupledFlow_of_lift_eq_zero hA hBA hBB hf hg hk hl hr hc hcg hck hcl hcr x hθ hψ hχ hξ
        hζ]
  · rw [sixCoupledFlow_snd_of_lift_eq_zero A BA BB BC BD BE BF hf hg hk hl hr hw hc hcg hck hcl
        hcr hcw t _ hη]
    simp only [pentaRayEnergy, quadRayEnergy, triRayEnergy, echoRayEnergy,
      fiveCoupledFlow_of_lift_eq_zero hA hBA hBB hf hg hk hl hr hc hcg hck hcl hcr x hθ hψ hχ hξ
        hζ]
    rfl

end Fibre

/-! ### The six-pointer run of a carrier with any index type -/

section HexaRun

variable {ν : Type*} [Fintype ν] [DecidableEq ν] {N : ℕ} (e : ν ≃ Fin (N + 1))
  {H G₁ G₂ G₃ G₄ G₅ G₆ : Matrix ν ν ℂ} {f g k l r w : ℝ → ℝ}

/-- **The six-pointer run of a carrier.** The flow of the six-pointer arena for a carrier with
any index type, from a ray on the fibre where the six profiles vanish: the carrier moves by its
uncoupled propagator, and pointer `i` is at `pshift (freeShift G_i z_i p t)` of its start. -/
theorem hexaRun_eq (hH : H.IsHermitian) (hG₁ : G₁.IsHermitian) (hG₂ : G₂.IsHermitian)
    (hf : Function.Periodic f 1) (hg : Function.Periodic g 1) (hk : Function.Periodic k 1)
    (hl : Function.Periodic l 1) (hr : Function.Periodic r 1) (hw : Function.Periodic w 1)
    (hc : ContDiff ℝ ∞ f) (hcg : ContDiff ℝ ∞ g) (hck : ContDiff ℝ ∞ k)
    (hcl : ContDiff ℝ ∞ l) (hcr : ContDiff ℝ ∞ r) (hcw : ContDiff ℝ ∞ w) (p : GenArena ν)
    {θ ψ χ ξ ζ η : KTorus} (hθ : hf.lift θ.2 = 0) (hψ : hg.lift ψ.2 = 0)
    (hχ : hk.lift χ.2 = 0) (hξ : hl.lift ξ.2 = 0) (hζ : hr.lift ζ.2 = 0)
    (hη : hw.lift η.2 = 0) (t : ℝ) :
    sixCoupledFlow (Matrix.reindex e e H) (Matrix.reindex e e G₁) (Matrix.reindex e e G₂)
        (Matrix.reindex e e G₃) (Matrix.reindex e e G₄) (Matrix.reindex e e G₅)
        (Matrix.reindex e e G₆) hf hg hk hl hr hw hc hcg hck hcl hcr hcw t
        ((((((idxArenaEquiv e p, θ), ψ), χ), ξ), ζ), η)
      = ((((((idxArenaEquiv e (arenaKick (idxFreeU hH t) p),
                  pshift (freeShift hH G₁ (hf.deriv_periodic.lift θ.2) p t) θ),
                pshift (freeShift hH G₂ (hg.deriv_periodic.lift ψ.2) p t) ψ),
               pshift (freeShift hH G₃ (hk.deriv_periodic.lift χ.2) p t) χ),
              pshift (freeShift hH G₄ (hl.deriv_periodic.lift ξ.2) p t) ξ),
            pshift (freeShift hH G₅ (hr.deriv_periodic.lift ζ.2) p t) ζ),
         pshift (freeShift hH G₆ (hw.deriv_periodic.lift η.2) p t) η) := by
  rw [sixCoupledFlow_of_lift_eq_zero (hH.reindex e) (hG₁.reindex e) (hG₂.reindex e) hf hg hk
    hl hr hw hc hcg hck hcl hcr hcw _ hθ hψ hχ hξ hζ hη]
  rw [freeTurn_reindex e hH G₁, freeTurn_reindex e hH G₂, freeTurn_reindex e hH G₃,
    freeTurn_reindex e hH G₄, freeTurn_reindex e hH G₅, freeTurn_reindex e hH G₆,
    idxArenaEquiv_kick_free e hH]

end HexaRun

/-! ### Six carriers and six pointers in one flow -/

section Six

variable {ν₁ ν₂ ν₃ ν₄ ν₅ ν₆ : Type*} [Fintype ν₁] [DecidableEq ν₁] [Fintype ν₂]
  [DecidableEq ν₂] [Fintype ν₃] [DecidableEq ν₃] [Fintype ν₄] [DecidableEq ν₄] [Fintype ν₅]
  [DecidableEq ν₅] [Fintype ν₆] [DecidableEq ν₆]
  {H₁ : Matrix ν₁ ν₁ ℂ} {H₂ : Matrix ν₂ ν₂ ℂ} {H₃ : Matrix ν₃ ν₃ ℂ} {H₄ : Matrix ν₄ ν₄ ℂ}
  {H₅ : Matrix ν₅ ν₅ ℂ} {H₆ : Matrix ν₆ ν₆ ℂ}

omit [Fintype ν₁] [Fintype ν₂] [Fintype ν₃] [Fintype ν₄] [Fintype ν₅] [Fintype ν₆] in
/-- The composite of six Hermitian matrices is Hermitian. -/
theorem compositeH_six_isHermitian (h₁ : H₁.IsHermitian) (h₂ : H₂.IsHermitian)
    (h₃ : H₃.IsHermitian) (h₄ : H₄.IsHermitian) (h₅ : H₅.IsHermitian) (h₆ : H₆.IsHermitian) :
    (compositeH (compositeH (compositeH H₁ H₂) (compositeH H₃ H₄))
      (compositeH H₅ H₆)).IsHermitian :=
  compositeH_isHermitian
    (compositeH_isHermitian (compositeH_isHermitian h₁ h₂) (compositeH_isHermitian h₃ h₄))
    (compositeH_isHermitian h₅ h₆)

/-- In a composite of six carriers a product ray stays a product, each carrier moving by its
own uncoupled propagator. -/
theorem arenaKick_idxFreeU_six (h₁ : H₁.IsHermitian) (h₂ : H₂.IsHermitian)
    (h₃ : H₃.IsHermitian) (h₄ : H₄.IsHermitian) (h₅ : H₅.IsHermitian) (h₆ : H₆.IsHermitian)
    (t : ℝ) (p₁ : GenArena ν₁) (p₂ : GenArena ν₂) (p₃ : GenArena ν₃) (p₄ : GenArena ν₄)
    (p₅ : GenArena ν₅) (p₆ : GenArena ν₆) :
    arenaKick (idxFreeU (compositeH_six_isHermitian h₁ h₂ h₃ h₄ h₅ h₆) t)
        (prodRay (prodRay (prodRay p₁ p₂) (prodRay p₃ p₄)) (prodRay p₅ p₆))
      = prodRay
          (prodRay
            (prodRay (arenaKick (idxFreeU h₁ t) p₁) (arenaKick (idxFreeU h₂ t) p₂))
            (prodRay (arenaKick (idxFreeU h₃ t) p₃) (arenaKick (idxFreeU h₄ t) p₄)))
          (prodRay (arenaKick (idxFreeU h₅ t) p₅) (arenaKick (idxFreeU h₆ t) p₆)) := by
  rw [arenaKick_idxFreeU_composite
      (compositeH_isHermitian (compositeH_isHermitian h₁ h₂) (compositeH_isHermitian h₃ h₄))
      (compositeH_isHermitian h₅ h₆),
    arenaKick_idxFreeU_four h₁ h₂ h₃ h₄, arenaKick_idxFreeU_composite h₅ h₆]

variable (h₁ : H₁.IsHermitian) (h₂ : H₂.IsHermitian) (h₃ : H₃.IsHermitian)
  (h₄ : H₄.IsHermitian) (h₅ : H₅.IsHermitian) (h₆ : H₆.IsHermitian) (z : ℝ)
  (p₁ : GenArena ν₁) (p₂ : GenArena ν₂) (p₃ : GenArena ν₃) (p₄ : GenArena ν₄)
  (p₅ : GenArena ν₅) (p₆ : GenArena ν₆) (t : ℝ)

/-- An observable of the first of six carriers accumulates along that carrier's orbit. -/
theorem freeShift_six_first (G : Matrix ν₁ ν₁ ℂ) :
    freeShift (compositeH_six_isHermitian h₁ h₂ h₃ h₄ h₅ h₆)
        (((G ⊗ₖ (1 : Matrix ν₂ ν₂ ℂ)) ⊗ₖ (1 : Matrix (ν₃ × ν₄) (ν₃ × ν₄) ℂ))
          ⊗ₖ (1 : Matrix (ν₅ × ν₆) (ν₅ × ν₆) ℂ)) z
        (prodRay (prodRay (prodRay p₁ p₂) (prodRay p₃ p₄)) (prodRay p₅ p₆)) t
      = freeShift h₁ G z p₁ t := by
  simp only [freeShift, arenaKick_idxFreeU_six h₁ h₂ h₃ h₄ h₅ h₆, arenaObs_kronecker_one]

/-- An observable of the second of six carriers accumulates along that carrier's orbit. -/
theorem freeShift_six_second (G : Matrix ν₂ ν₂ ℂ) :
    freeShift (compositeH_six_isHermitian h₁ h₂ h₃ h₄ h₅ h₆)
        ((((1 : Matrix ν₁ ν₁ ℂ) ⊗ₖ G) ⊗ₖ (1 : Matrix (ν₃ × ν₄) (ν₃ × ν₄) ℂ))
          ⊗ₖ (1 : Matrix (ν₅ × ν₆) (ν₅ × ν₆) ℂ)) z
        (prodRay (prodRay (prodRay p₁ p₂) (prodRay p₃ p₄)) (prodRay p₅ p₆)) t
      = freeShift h₂ G z p₂ t := by
  simp only [freeShift, arenaKick_idxFreeU_six h₁ h₂ h₃ h₄ h₅ h₆, arenaObs_kronecker_one,
    arenaObs_one_kronecker]

/-- An observable of the third of six carriers accumulates along that carrier's orbit. -/
theorem freeShift_six_third (G : Matrix ν₃ ν₃ ℂ) :
    freeShift (compositeH_six_isHermitian h₁ h₂ h₃ h₄ h₅ h₆)
        (((1 : Matrix (ν₁ × ν₂) (ν₁ × ν₂) ℂ) ⊗ₖ (G ⊗ₖ (1 : Matrix ν₄ ν₄ ℂ)))
          ⊗ₖ (1 : Matrix (ν₅ × ν₆) (ν₅ × ν₆) ℂ)) z
        (prodRay (prodRay (prodRay p₁ p₂) (prodRay p₃ p₄)) (prodRay p₅ p₆)) t
      = freeShift h₃ G z p₃ t := by
  simp only [freeShift, arenaKick_idxFreeU_six h₁ h₂ h₃ h₄ h₅ h₆, arenaObs_kronecker_one,
    arenaObs_one_kronecker]

/-- An observable of the fourth of six carriers accumulates along that carrier's orbit. -/
theorem freeShift_six_fourth (G : Matrix ν₄ ν₄ ℂ) :
    freeShift (compositeH_six_isHermitian h₁ h₂ h₃ h₄ h₅ h₆)
        (((1 : Matrix (ν₁ × ν₂) (ν₁ × ν₂) ℂ) ⊗ₖ ((1 : Matrix ν₃ ν₃ ℂ) ⊗ₖ G))
          ⊗ₖ (1 : Matrix (ν₅ × ν₆) (ν₅ × ν₆) ℂ)) z
        (prodRay (prodRay (prodRay p₁ p₂) (prodRay p₃ p₄)) (prodRay p₅ p₆)) t
      = freeShift h₄ G z p₄ t := by
  simp only [freeShift, arenaKick_idxFreeU_six h₁ h₂ h₃ h₄ h₅ h₆, arenaObs_kronecker_one,
    arenaObs_one_kronecker]

/-- An observable of the fifth of six carriers accumulates along that carrier's orbit. -/
theorem freeShift_six_fifth (G : Matrix ν₅ ν₅ ℂ) :
    freeShift (compositeH_six_isHermitian h₁ h₂ h₃ h₄ h₅ h₆)
        ((1 : Matrix ((ν₁ × ν₂) × (ν₃ × ν₄)) ((ν₁ × ν₂) × (ν₃ × ν₄)) ℂ)
          ⊗ₖ (G ⊗ₖ (1 : Matrix ν₆ ν₆ ℂ))) z
        (prodRay (prodRay (prodRay p₁ p₂) (prodRay p₃ p₄)) (prodRay p₅ p₆)) t
      = freeShift h₅ G z p₅ t := by
  simp only [freeShift, arenaKick_idxFreeU_six h₁ h₂ h₃ h₄ h₅ h₆, arenaObs_kronecker_one,
    arenaObs_one_kronecker]

/-- An observable of the sixth of six carriers accumulates along that carrier's orbit. -/
theorem freeShift_six_sixth (G : Matrix ν₆ ν₆ ℂ) :
    freeShift (compositeH_six_isHermitian h₁ h₂ h₃ h₄ h₅ h₆)
        ((1 : Matrix ((ν₁ × ν₂) × (ν₃ × ν₄)) ((ν₁ × ν₂) × (ν₃ × ν₄)) ℂ)
          ⊗ₖ ((1 : Matrix ν₅ ν₅ ℂ) ⊗ₖ G)) z
        (prodRay (prodRay (prodRay p₁ p₂) (prodRay p₃ p₄)) (prodRay p₅ p₆)) t
      = freeShift h₆ G z p₆ t := by
  simp only [freeShift, arenaKick_idxFreeU_six h₁ h₂ h₃ h₄ h₅ h₆, arenaObs_one_kronecker]

variable {n : ℕ} (e : ((ν₁ × ν₂) × (ν₃ × ν₄)) × (ν₅ × ν₆) ≃ Fin (n + 1))
  {f g k l r w : ℝ → ℝ}
  {G₁ : Matrix ν₁ ν₁ ℂ} {G₂ : Matrix ν₂ ν₂ ℂ} {G₃ : Matrix ν₃ ν₃ ℂ} {G₄ : Matrix ν₄ ν₄ ℂ}
  {G₅ : Matrix ν₅ ν₅ ℂ} {G₆ : Matrix ν₆ ν₆ ℂ}

/-- **The joint flow of six carriers with six pointers**, pointer `i` coupled to the observable
`G_i` of carrier `i` alone: the six-pointer flow for the composite of the six `H_i`. -/
def sixCarrierFlow (H₁ : Matrix ν₁ ν₁ ℂ) (H₂ : Matrix ν₂ ν₂ ℂ) (H₃ : Matrix ν₃ ν₃ ℂ)
    (H₄ : Matrix ν₄ ν₄ ℂ) (H₅ : Matrix ν₅ ν₅ ℂ) (H₆ : Matrix ν₆ ν₆ ℂ) (G₁ : Matrix ν₁ ν₁ ℂ)
    (G₂ : Matrix ν₂ ν₂ ℂ) (G₃ : Matrix ν₃ ν₃ ℂ) (G₄ : Matrix ν₄ ν₄ ℂ) (G₅ : Matrix ν₅ ν₅ ℂ)
    (G₆ : Matrix ν₆ ν₆ ℂ) (hf : Function.Periodic f 1) (hg : Function.Periodic g 1)
    (hk : Function.Periodic k 1) (hl : Function.Periodic l 1) (hr : Function.Periodic r 1)
    (hw : Function.Periodic w 1) (hc : ContDiff ℝ ∞ f) (hcg : ContDiff ℝ ∞ g)
    (hck : ContDiff ℝ ∞ k) (hcl : ContDiff ℝ ∞ l) (hcr : ContDiff ℝ ∞ r)
    (hcw : ContDiff ℝ ∞ w) (t : ℝ) : HexaSigma n → HexaSigma n :=
  sixCoupledFlow
    (Matrix.reindex e e
      (compositeH (compositeH (compositeH H₁ H₂) (compositeH H₃ H₄)) (compositeH H₅ H₆)))
    (Matrix.reindex e e
      (((G₁ ⊗ₖ (1 : Matrix ν₂ ν₂ ℂ)) ⊗ₖ (1 : Matrix (ν₃ × ν₄) (ν₃ × ν₄) ℂ))
        ⊗ₖ (1 : Matrix (ν₅ × ν₆) (ν₅ × ν₆) ℂ)))
    (Matrix.reindex e e
      ((((1 : Matrix ν₁ ν₁ ℂ) ⊗ₖ G₂) ⊗ₖ (1 : Matrix (ν₃ × ν₄) (ν₃ × ν₄) ℂ))
        ⊗ₖ (1 : Matrix (ν₅ × ν₆) (ν₅ × ν₆) ℂ)))
    (Matrix.reindex e e
      (((1 : Matrix (ν₁ × ν₂) (ν₁ × ν₂) ℂ) ⊗ₖ (G₃ ⊗ₖ (1 : Matrix ν₄ ν₄ ℂ)))
        ⊗ₖ (1 : Matrix (ν₅ × ν₆) (ν₅ × ν₆) ℂ)))
    (Matrix.reindex e e
      (((1 : Matrix (ν₁ × ν₂) (ν₁ × ν₂) ℂ) ⊗ₖ ((1 : Matrix ν₃ ν₃ ℂ) ⊗ₖ G₄))
        ⊗ₖ (1 : Matrix (ν₅ × ν₆) (ν₅ × ν₆) ℂ)))
    (Matrix.reindex e e
      ((1 : Matrix ((ν₁ × ν₂) × (ν₃ × ν₄)) ((ν₁ × ν₂) × (ν₃ × ν₄)) ℂ)
        ⊗ₖ (G₅ ⊗ₖ (1 : Matrix ν₆ ν₆ ℂ))))
    (Matrix.reindex e e
      ((1 : Matrix ((ν₁ × ν₂) × (ν₃ × ν₄)) ((ν₁ × ν₂) × (ν₃ × ν₄)) ℂ)
        ⊗ₖ ((1 : Matrix ν₅ ν₅ ℂ) ⊗ₖ G₆)))
    hf hg hk hl hr hw hc hcg hck hcl hcr hcw t

omit z in
/-- ★★ **Six carriers and six pointers in one flow.** From a product ray of the six carriers,
on the fibre where the six profiles vanish: the composite stays a product, each carrier moving
by its own uncoupled propagator, and pointer `i` is turned by `freeShift` of carrier `i` and
its observable, as if the other five carriers and pointers were absent. -/
theorem sixCarrier_run (hG₁ : G₁.IsHermitian) (hG₂ : G₂.IsHermitian)
    (hf : Function.Periodic f 1) (hg : Function.Periodic g 1) (hk : Function.Periodic k 1)
    (hl : Function.Periodic l 1) (hr : Function.Periodic r 1) (hw : Function.Periodic w 1)
    (hc : ContDiff ℝ ∞ f) (hcg : ContDiff ℝ ∞ g) (hck : ContDiff ℝ ∞ k)
    (hcl : ContDiff ℝ ∞ l) (hcr : ContDiff ℝ ∞ r) (hcw : ContDiff ℝ ∞ w)
    {θ ψ χ ξ ζ η : KTorus} (hθ : hf.lift θ.2 = 0) (hψ : hg.lift ψ.2 = 0)
    (hχ : hk.lift χ.2 = 0) (hξ : hl.lift ξ.2 = 0) (hζ : hr.lift ζ.2 = 0)
    (hη : hw.lift η.2 = 0) :
    sixCarrierFlow e H₁ H₂ H₃ H₄ H₅ H₆ G₁ G₂ G₃ G₄ G₅ G₆ hf hg hk hl hr hw hc hcg hck hcl hcr
        hcw t
        ((((((idxArenaEquiv e
            (prodRay (prodRay (prodRay p₁ p₂) (prodRay p₃ p₄)) (prodRay p₅ p₆)), θ), ψ), χ),
          ξ), ζ), η)
      = ((((((idxArenaEquiv e (prodRay
                  (prodRay
                    (prodRay (arenaKick (idxFreeU h₁ t) p₁) (arenaKick (idxFreeU h₂ t) p₂))
                    (prodRay (arenaKick (idxFreeU h₃ t) p₃) (arenaKick (idxFreeU h₄ t) p₄)))
                  (prodRay (arenaKick (idxFreeU h₅ t) p₅) (arenaKick (idxFreeU h₆ t) p₆))),
                  pshift (freeShift h₁ G₁ (hf.deriv_periodic.lift θ.2) p₁ t) θ),
                pshift (freeShift h₂ G₂ (hg.deriv_periodic.lift ψ.2) p₂ t) ψ),
               pshift (freeShift h₃ G₃ (hk.deriv_periodic.lift χ.2) p₃ t) χ),
              pshift (freeShift h₄ G₄ (hl.deriv_periodic.lift ξ.2) p₄ t) ξ),
            pshift (freeShift h₅ G₅ (hr.deriv_periodic.lift ζ.2) p₅ t) ζ),
         pshift (freeShift h₆ G₆ (hw.deriv_periodic.lift η.2) p₆ t) η) := by
  rw [sixCarrierFlow, hexaRun_eq e (compositeH_six_isHermitian h₁ h₂ h₃ h₄ h₅ h₆)
    (kronecker_isHermitian (kronecker_isHermitian (kronecker_isHermitian hG₁
      Matrix.isHermitian_one) Matrix.isHermitian_one) Matrix.isHermitian_one)
    (kronecker_isHermitian (kronecker_isHermitian (kronecker_isHermitian
      Matrix.isHermitian_one hG₂) Matrix.isHermitian_one) Matrix.isHermitian_one)
    hf hg hk hl hr hw hc hcg hck hcl hcr hcw _ hθ hψ hχ hξ hζ hη,
    freeShift_six_first h₁ h₂ h₃ h₄ h₅ h₆, freeShift_six_second h₁ h₂ h₃ h₄ h₅ h₆,
    freeShift_six_third h₁ h₂ h₃ h₄ h₅ h₆, freeShift_six_fourth h₁ h₂ h₃ h₄ h₅ h₆,
    freeShift_six_fifth h₁ h₂ h₃ h₄ h₅ h₆, freeShift_six_sixth h₁ h₂ h₃ h₄ h₅ h₆,
    arenaKick_idxFreeU_six h₁ h₂ h₃ h₄ h₅ h₆]

end Six

end CSD.RecordLayer
