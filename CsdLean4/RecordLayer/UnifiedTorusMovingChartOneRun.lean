/-
Copyright (c) 2026 Zayn Blore. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zayn Blore
-/
module

public import CsdLean4.RecordLayer.UnifiedTorusMovingChart
public import CsdLean4.RecordLayer.UnifiedTorusTwoClocks

/-!
# The moving group's five clocks in one run

**Category:** 7-SigmaLayer (the record layer). BACKLOG #444, twenty-fifth brick: the chart of
UD-334 read off five pointers of one flow, obligations UO-17, UO-29 and UO-30. No new
assumption: the arena is the five-pointer arena of UA-18 (#389) and each coupling has the
form of UA-18.

UD-334 draws the moving group's chart from five tick counts, each of its own flow. Here the
ten carriers (five messengers, five moving clocks) are one composite carrier and the five
gated pointers are the five pointers of one arena `ℂℙᴺ × (T²)⁵`. On the fibre where the five
profiles vanish, from a product ray, each pointer turns exactly as it does in its own flow
(the method of UD-317 and UD-330), so the five counts are counts of one flow line and the
chart of UD-334 holds for them.

* `freeShift_five_left`, `freeShift_five_right` — an observable of the first four of five
  carriers, or of the fifth, accumulates along its own carrier's orbit;
* `fiveCarrierFlow`, ★★ `fiveCarrier_run` — **five carriers and five pointers in one flow**:
  from a product ray on the fibre where the five profiles vanish, pointer `i` is turned by
  `freeShift` of carrier `i` and its observable;
* `recGate`, `recPairRay`, `fiveClockRun`;
* ★★★ `torus_moving_group_chart_one_run` — **the five pointers of one flow line have tick
  counts whose corrected readings locate the event in the moving group's frame**: the origin
  fits them within `52 Q` (`68 Q` for the fifth), and every `(T, y)` that fits has
  `‖y‖ ≤ 537 Q` and `|T| ≤ 264 Q` (since UD-338).

## Exact scope

* **The same counts, by an identity of pointer angles.** Nothing new is estimated: on the
  fibre where the five profiles vanish no pointer acts on the carrier, the composite moves by
  the product of the ten uncoupled propagators, and each pointer's angle is that of its
  separate flow.
* **Ten carriers, each on its own copy of the lattice index.** The five messengers are five
  packets with one start at the origin, not one packet; nothing couples one clock's pair to
  another's. What the clocks share is the labelling of the sites and the flow parameter.
* **Only the fibre where all five profiles vanish, and only product starts**: a null set,
  as in UD-317. Each count is read at its own flow time.
* **Everything UD-334 leaves open stays open**: the event is the common origin; the velocity,
  the places, the common start, the rest tick and the speed are supplied; the bound is `3%`
  to `7%` of the distances (since UD-338). UO-17, UO-29 and UO-30 are not met.

References: `specs/future-work.md` (records to spacetime); `specs/BACKLOG.md` #444;
`specs/unified-record-spacetime-plan.md` (UA-18, UO-17, UO-29, UO-30, UD-317, UD-330, UD-334);
`RecordLayer/UnifiedPentaRun.lean` (`pentaRun_eq`, `freeShift`); `LF4/PentaCoupledFlow.lean`
(#389: `fiveCoupledFlow`, `PentaSigma`); `RecordLayer/UnifiedTorusOneArena.lean`
(`freeShift_four_first` … `freeShift_four_fourth`, `coincFlow_snd`,
`isTickCount_pointer_congr`); `RecordLayer/UnifiedTorusMovingChart.lean`
(`torus_moving_group_chart`); `RecordLayer/UnifiedTorusTwoClocks.lean` (`MovIdx`, `movGate`,
`movPairRay`).
-/

@[expose] public section

noncomputable section

open CSD.CV CSD.LF4 Projectivization Matrix.UnitaryGroup MeasureTheory NormedSpace Set
open scoped Manifold ContDiff Matrix Matrix.Norms.L2Operator LinearAlgebra.Projectivization
open scoped Topology Kronecker RealInnerProductSpace

namespace CSD.RecordLayer

/-! ### Five carriers and five pointers in one flow -/

section Five

variable {ν₁ ν₂ ν₃ ν₄ ν₅ : Type*} [Fintype ν₁] [DecidableEq ν₁] [Fintype ν₂] [DecidableEq ν₂]
  [Fintype ν₃] [DecidableEq ν₃] [Fintype ν₄] [DecidableEq ν₄] [Fintype ν₅] [DecidableEq ν₅]
  {H₁ : Matrix ν₁ ν₁ ℂ} {H₂ : Matrix ν₂ ν₂ ℂ} {H₃ : Matrix ν₃ ν₃ ℂ} {H₄ : Matrix ν₄ ν₄ ℂ}
  {H₅ : Matrix ν₅ ν₅ ℂ}

/-- An observable of the first four of five carriers accumulates along their orbit. -/
theorem freeShift_five_left (h₁ : H₁.IsHermitian) (h₂ : H₂.IsHermitian)
    (h₃ : H₃.IsHermitian) (h₄ : H₄.IsHermitian) (h₅ : H₅.IsHermitian)
    (G : Matrix ((ν₁ × ν₂) × (ν₃ × ν₄)) ((ν₁ × ν₂) × (ν₃ × ν₄)) ℂ) (z : ℝ)
    (P : GenArena ((ν₁ × ν₂) × (ν₃ × ν₄))) (p₅ : GenArena ν₅) (t : ℝ) :
    freeShift (compositeH_isHermitian (compositeH_isHermitian (compositeH_isHermitian h₁ h₂)
        (compositeH_isHermitian h₃ h₄)) h₅) (G ⊗ₖ (1 : Matrix ν₅ ν₅ ℂ)) z (prodRay P p₅) t
      = freeShift (compositeH_isHermitian (compositeH_isHermitian h₁ h₂)
          (compositeH_isHermitian h₃ h₄)) G z P t := by
  simp only [freeShift, arenaKick_idxFreeU_composite (compositeH_isHermitian
    (compositeH_isHermitian h₁ h₂) (compositeH_isHermitian h₃ h₄)) h₅, arenaObs_kronecker_one]

/-- An observable of the fifth of five carriers accumulates along its own orbit. -/
theorem freeShift_five_right (h₁ : H₁.IsHermitian) (h₂ : H₂.IsHermitian)
    (h₃ : H₃.IsHermitian) (h₄ : H₄.IsHermitian) (h₅ : H₅.IsHermitian) (G : Matrix ν₅ ν₅ ℂ)
    (z : ℝ) (P : GenArena ((ν₁ × ν₂) × (ν₃ × ν₄))) (p₅ : GenArena ν₅) (t : ℝ) :
    freeShift (compositeH_isHermitian (compositeH_isHermitian (compositeH_isHermitian h₁ h₂)
        (compositeH_isHermitian h₃ h₄)) h₅)
        ((1 : Matrix ((ν₁ × ν₂) × (ν₃ × ν₄)) ((ν₁ × ν₂) × (ν₃ × ν₄)) ℂ) ⊗ₖ G) z
        (prodRay P p₅) t
      = freeShift h₅ G z p₅ t := by
  simp only [freeShift, arenaKick_idxFreeU_composite (compositeH_isHermitian
    (compositeH_isHermitian h₁ h₂) (compositeH_isHermitian h₃ h₄)) h₅, arenaObs_one_kronecker]

variable {n : ℕ} (e : ((ν₁ × ν₂) × (ν₃ × ν₄)) × ν₅ ≃ Fin (n + 1)) {f g k l r : ℝ → ℝ}
  {G₁ : Matrix ν₁ ν₁ ℂ} {G₂ : Matrix ν₂ ν₂ ℂ} {G₃ : Matrix ν₃ ν₃ ℂ} {G₄ : Matrix ν₄ ν₄ ℂ}
  {G₅ : Matrix ν₅ ν₅ ℂ}

/-- **The joint flow of five carriers with five pointers**, pointer `i` coupled to the
observable `G_i` of carrier `i` alone: the five-pointer flow of #389 for the composite of
the five carriers. -/
def fiveCarrierFlow (H₁ : Matrix ν₁ ν₁ ℂ) (H₂ : Matrix ν₂ ν₂ ℂ) (H₃ : Matrix ν₃ ν₃ ℂ)
    (H₄ : Matrix ν₄ ν₄ ℂ) (H₅ : Matrix ν₅ ν₅ ℂ) (G₁ : Matrix ν₁ ν₁ ℂ) (G₂ : Matrix ν₂ ν₂ ℂ)
    (G₃ : Matrix ν₃ ν₃ ℂ) (G₄ : Matrix ν₄ ν₄ ℂ) (G₅ : Matrix ν₅ ν₅ ℂ)
    (hf : Function.Periodic f 1) (hg : Function.Periodic g 1) (hk : Function.Periodic k 1)
    (hl : Function.Periodic l 1) (hr : Function.Periodic r 1) (hc : ContDiff ℝ ∞ f)
    (hcg : ContDiff ℝ ∞ g) (hck : ContDiff ℝ ∞ k) (hcl : ContDiff ℝ ∞ l)
    (hcr : ContDiff ℝ ∞ r) (t : ℝ) : PentaSigma n → PentaSigma n :=
  fiveCoupledFlow
    (Matrix.reindex e e (compositeH (compositeH (compositeH H₁ H₂) (compositeH H₃ H₄)) H₅))
    (Matrix.reindex e e (((G₁ ⊗ₖ (1 : Matrix ν₂ ν₂ ℂ)) ⊗ₖ (1 : Matrix (ν₃ × ν₄) (ν₃ × ν₄) ℂ))
      ⊗ₖ (1 : Matrix ν₅ ν₅ ℂ)))
    (Matrix.reindex e e ((((1 : Matrix ν₁ ν₁ ℂ) ⊗ₖ G₂)
      ⊗ₖ (1 : Matrix (ν₃ × ν₄) (ν₃ × ν₄) ℂ)) ⊗ₖ (1 : Matrix ν₅ ν₅ ℂ)))
    (Matrix.reindex e e (((1 : Matrix (ν₁ × ν₂) (ν₁ × ν₂) ℂ) ⊗ₖ (G₃ ⊗ₖ (1 : Matrix ν₄ ν₄ ℂ)))
      ⊗ₖ (1 : Matrix ν₅ ν₅ ℂ)))
    (Matrix.reindex e e (((1 : Matrix (ν₁ × ν₂) (ν₁ × ν₂) ℂ) ⊗ₖ ((1 : Matrix ν₃ ν₃ ℂ) ⊗ₖ G₄))
      ⊗ₖ (1 : Matrix ν₅ ν₅ ℂ)))
    (Matrix.reindex e e ((1 : Matrix ((ν₁ × ν₂) × (ν₃ × ν₄)) ((ν₁ × ν₂) × (ν₃ × ν₄)) ℂ)
      ⊗ₖ G₅))
    hf hg hk hl hr hc hcg hck hcl hcr t

/-- ★★ **Five carriers and five pointers in one flow.** From a product ray of the five
carriers, on the fibre where the five profiles vanish: pointer `i` is turned by `freeShift`
of carrier `i` and its observable, as if the other carriers and pointers were absent. -/
theorem fiveCarrier_run (h₁ : H₁.IsHermitian) (h₂ : H₂.IsHermitian) (h₃ : H₃.IsHermitian)
    (h₄ : H₄.IsHermitian) (h₅ : H₅.IsHermitian) (hG₁ : G₁.IsHermitian)
    (hG₂ : G₂.IsHermitian) (hf : Function.Periodic f 1) (hg : Function.Periodic g 1)
    (hk : Function.Periodic k 1) (hl : Function.Periodic l 1) (hr : Function.Periodic r 1)
    (hc : ContDiff ℝ ∞ f) (hcg : ContDiff ℝ ∞ g) (hck : ContDiff ℝ ∞ k)
    (hcl : ContDiff ℝ ∞ l) (hcr : ContDiff ℝ ∞ r) (p₁ : GenArena ν₁) (p₂ : GenArena ν₂)
    (p₃ : GenArena ν₃) (p₄ : GenArena ν₄) (p₅ : GenArena ν₅) {θ ψ χ ξ ζ : KTorus}
    (hθ : hf.lift θ.2 = 0) (hψ : hg.lift ψ.2 = 0) (hχ : hk.lift χ.2 = 0)
    (hξ : hl.lift ξ.2 = 0) (hζ : hr.lift ζ.2 = 0) (t : ℝ) :
    fiveCarrierFlow e H₁ H₂ H₃ H₄ H₅ G₁ G₂ G₃ G₄ G₅ hf hg hk hl hr hc hcg hck hcl hcr t
        (((((idxArenaEquiv e (prodRay (prodRay (prodRay p₁ p₂) (prodRay p₃ p₄)) p₅), θ), ψ),
          χ), ξ), ζ)
      = (((((idxArenaEquiv e (arenaKick (idxFreeU (compositeH_isHermitian
                (compositeH_isHermitian (compositeH_isHermitian h₁ h₂)
                  (compositeH_isHermitian h₃ h₄)) h₅) t)
                (prodRay (prodRay (prodRay p₁ p₂) (prodRay p₃ p₄)) p₅)),
              pshift (freeShift h₁ G₁ (hf.deriv_periodic.lift θ.2) p₁ t) θ),
            pshift (freeShift h₂ G₂ (hg.deriv_periodic.lift ψ.2) p₂ t) ψ),
           pshift (freeShift h₃ G₃ (hk.deriv_periodic.lift χ.2) p₃ t) χ),
          pshift (freeShift h₄ G₄ (hl.deriv_periodic.lift ξ.2) p₄ t) ξ),
         pshift (freeShift h₅ G₅ (hr.deriv_periodic.lift ζ.2) p₅ t) ζ) := by
  rw [fiveCarrierFlow, pentaRun_eq e
    (compositeH_isHermitian (compositeH_isHermitian (compositeH_isHermitian h₁ h₂)
      (compositeH_isHermitian h₃ h₄)) h₅)
    (kronecker_isHermitian (kronecker_isHermitian (kronecker_isHermitian hG₁
      Matrix.isHermitian_one) Matrix.isHermitian_one) Matrix.isHermitian_one)
    (kronecker_isHermitian (kronecker_isHermitian (kronecker_isHermitian
      Matrix.isHermitian_one hG₂) Matrix.isHermitian_one) Matrix.isHermitian_one)
    hf hg hk hl hr hc hcg hck hcl hcr _ hθ hψ hχ hξ hζ]
  rw [freeShift_five_left h₁ h₂ h₃ h₄ h₅, freeShift_five_left h₁ h₂ h₃ h₄ h₅,
    freeShift_five_left h₁ h₂ h₃ h₄ h₅, freeShift_five_left h₁ h₂ h₃ h₄ h₅,
    freeShift_five_right h₁ h₂ h₃ h₄ h₅, freeShift_four_first h₁ h₂ h₃ h₄,
    freeShift_four_second h₁ h₂ h₃ h₄, freeShift_four_third h₁ h₂ h₃ h₄,
    freeShift_four_fourth h₁ h₂ h₃ h₄]

end Five

/-! ### The five moving clocks in one run -/

section Run

variable {L : ℕ} [NeZero L]

/-- The index of one moving clock's pair is finite (named, so that the products of five are
found quickly). -/
local instance : Fintype (MovIdx L) := inferInstance

/-- The gate of the moving clock that UD-321's messenger `j` meets. -/
def recGate (L : ℕ) [NeZero L] (Q : ℕ) (j : Fin 4) : Matrix (MovIdx L) (MovIdx L) ℂ :=
  gateOp (Prod.fst : (Fin 3 → ZMod L) × (Fin 2 × Fin 2) → Fin 3 → ZMod L)
    (shiftedDeviceSiteD (S := Fin 2 × Fin 2) (recSite L Q j))
    (fun k k' => ¬ torusNear L (fun _ => Real.pi / 20000) k k')
    (levelSwap ((Fin 3 → ZMod L) × (Fin 2 × Fin 2)))

/-- The start of that clock's two carriers: the messenger `j` and the moving device. -/
def recPairRay {Q : ℕ} (hQ : 10 ^ 40 ≤ Q) (hL : L = 65536 * Q) (j : Fin 4) :
    GenArena (MovIdx L) :=
  prodRay (Projectivization.mk ℂ _ (fastPacket_ne_zero hQ hL j))
    (Projectivization.mk ℂ _ (movDevice_ne_zero hQ hL))

/-- **The one run**: the five clocks of the moving group with their messengers, ten
carriers in one composite, and their five gated pointers on the five-pointer arena, every
pointer started at `(1/12, 0)`. -/
def fiveClockRun {Q : ℕ} (hQ : 10 ^ 40 ≤ Q) (hL : L = 65536 * Q) {n : ℕ}
    (e : ((MovIdx L × MovIdx L) × (MovIdx L × MovIdx L)) × MovIdx L ≃ Fin (n + 1))
    (s : ℝ) : PentaSigma n :=
  fiveCarrierFlow e
    (compositeH (latticeDiracHam (L := L) (fun i : Fin 3 => pauli 0 ⊗ₖ pauli i)
        (pauli 2 ⊗ₖ (1 : Matrix (Fin 2) (Fin 2) ℂ)) 2 fastMu)
      (deviceHamD (L := L) (fun i : Fin 3 => pauli 0 ⊗ₖ pauli i)
        (pauli 2 ⊗ₖ (1 : Matrix (Fin 2) (Fin 2) ℂ)) 2 movMu (movMu + 16 / (Q : ℝ))))
    (compositeH (latticeDiracHam (L := L) (fun i : Fin 3 => pauli 0 ⊗ₖ pauli i)
        (pauli 2 ⊗ₖ (1 : Matrix (Fin 2) (Fin 2) ℂ)) 2 fastMu)
      (deviceHamD (L := L) (fun i : Fin 3 => pauli 0 ⊗ₖ pauli i)
        (pauli 2 ⊗ₖ (1 : Matrix (Fin 2) (Fin 2) ℂ)) 2 movMu (movMu + 16 / (Q : ℝ))))
    (compositeH (latticeDiracHam (L := L) (fun i : Fin 3 => pauli 0 ⊗ₖ pauli i)
        (pauli 2 ⊗ₖ (1 : Matrix (Fin 2) (Fin 2) ℂ)) 2 fastMu)
      (deviceHamD (L := L) (fun i : Fin 3 => pauli 0 ⊗ₖ pauli i)
        (pauli 2 ⊗ₖ (1 : Matrix (Fin 2) (Fin 2) ℂ)) 2 movMu (movMu + 16 / (Q : ℝ))))
    (compositeH (latticeDiracHam (L := L) (fun i : Fin 3 => pauli 0 ⊗ₖ pauli i)
        (pauli 2 ⊗ₖ (1 : Matrix (Fin 2) (Fin 2) ℂ)) 2 fastMu)
      (deviceHamD (L := L) (fun i : Fin 3 => pauli 0 ⊗ₖ pauli i)
        (pauli 2 ⊗ₖ (1 : Matrix (Fin 2) (Fin 2) ℂ)) 2 movMu (movMu + 16 / (Q : ℝ))))
    (compositeH (latticeDiracHam (L := L) (fun i : Fin 3 => pauli 0 ⊗ₖ pauli i)
        (pauli 2 ⊗ₖ (1 : Matrix (Fin 2) (Fin 2) ℂ)) 2 fastMu)
      (deviceHamD (L := L) (fun i : Fin 3 => pauli 0 ⊗ₖ pauli i)
        (pauli 2 ⊗ₖ (1 : Matrix (Fin 2) (Fin 2) ℂ)) 2 movMu (movMu + 16 / (Q : ℝ))))
    (recGate L Q 0) (recGate L Q 1) (recGate L Q 2) (recGate L Q 3) (movGate L Q)
    (scaledTrainF_periodic (16 / (10 * (Q : ℝ)))) (scaledTrainF_periodic (16 / (10 * (Q : ℝ))))
    (scaledTrainF_periodic (16 / (10 * (Q : ℝ)))) (scaledTrainF_periodic (16 / (10 * (Q : ℝ))))
    (scaledTrainF_periodic (16 / (10 * (Q : ℝ))))
    (contDiff_scaledTrainF (16 / (10 * (Q : ℝ)))) (contDiff_scaledTrainF (16 / (10 * (Q : ℝ))))
    (contDiff_scaledTrainF (16 / (10 * (Q : ℝ)))) (contDiff_scaledTrainF (16 / (10 * (Q : ℝ))))
    (contDiff_scaledTrainF (16 / (10 * (Q : ℝ)))) s
    (((((idxArenaEquiv e (prodRay (prodRay (prodRay (recPairRay hQ hL 0) (recPairRay hQ hL 1))
              (prodRay (recPairRay hQ hL 2) (recPairRay hQ hL 3))) (movPairRay hQ hL)),
            ((((1 / 12 : ℝ) : CircleFibre)), (0 : AddCircle (1 : ℝ)))),
          ((((1 / 12 : ℝ) : CircleFibre)), (0 : AddCircle (1 : ℝ)))),
        ((((1 / 12 : ℝ) : CircleFibre)), (0 : AddCircle (1 : ℝ)))),
      ((((1 / 12 : ℝ) : CircleFibre)), (0 : AddCircle (1 : ℝ)))),
     ((((1 / 12 : ℝ) : CircleFibre)), (0 : AddCircle (1 : ℝ))))

set_option maxHeartbeats 1600000 in
/-- ★★★ **The moving group's chart from five pointers of one flow.** The five clocks of
UD-334 with their messengers in one run (`fiveClockRun`). For reading times `t j` within
`3840 Q/32000` of `3840 Q` and `tE` within `5120 Q/20000` of `5120 Q`, the five pointers of
that one flow line have tick counts `N j`, `NE`, and with the corrected readings
`movReading Q (N · 2π/(16/Q)) c₀`: the origin at the time `0` fits the five readings within
`52 Q` (`68 Q` for the fifth), and every `T` and `y` of the group's frame that fit them
within those tolerances have `‖y‖ ≤ 537 Q` and `|T| ≤ 264 Q`. -/
theorem torus_moving_group_chart_one_run {Q : ℕ} (hL : L = 65536 * Q) (hQ : 10 ^ 40 ≤ Q)
    {n : ℕ} (e : ((MovIdx L × MovIdx L) × (MovIdx L × MovIdx L)) × MovIdx L ≃ Fin (n + 1))
    (t : Fin 4 → ℝ) (ht1 : ∀ j, 3840 * (Q : ℝ) - 3840 * Q / 32000 ≤ t j)
    (ht2 : ∀ j, t j ≤ 3840 * (Q : ℝ) + 3840 * Q / 32000) {tE : ℝ}
    (htE1 : 5120 * (Q : ℝ) - 5120 * Q / 20000 ≤ tE)
    (htE2 : tE ≤ 5120 * (Q : ℝ) + 5120 * Q / 20000) :
    ∃ (N : Fin 4 → ℕ) (NE : ℕ),
      IsTickCount {x : PentaSigma n | x.1.1.1.1.2 ∈ readyArc 2}
          {x : PentaSigma n | x.1.1.1.1.2 ∈ displayArc} (fiveClockRun hQ hL e) (t 0) (N 0)
        ∧ IsTickCount {x : PentaSigma n | x.1.1.1.2 ∈ readyArc 2}
          {x : PentaSigma n | x.1.1.1.2 ∈ displayArc} (fiveClockRun hQ hL e) (t 1) (N 1)
        ∧ IsTickCount {x : PentaSigma n | x.1.1.2 ∈ readyArc 2}
          {x : PentaSigma n | x.1.1.2 ∈ displayArc} (fiveClockRun hQ hL e) (t 2) (N 2)
        ∧ IsTickCount {x : PentaSigma n | x.1.2 ∈ readyArc 2}
          {x : PentaSigma n | x.1.2 ∈ displayArc} (fiveClockRun hQ hL e) (t 3) (N 3)
        ∧ IsTickCount {x : PentaSigma n | x.2 ∈ readyArc 2}
          {x : PentaSigma n | x.2 ∈ displayArc} (fiveClockRun hQ hL e) tE NE
        ∧ (|‖(0 : EuclideanSpace ℝ (Fin 3)) - fivePlace Q (15 / 2) 0 0‖
              - (movReading Q ((N 0 : ℝ) * (2 * Real.pi / (16 / (Q : ℝ)))) 6 - 0)| ≤ 52 * Q
          ∧ |‖(0 : EuclideanSpace ℝ (Fin 3)) - fivePlace Q (-45 / 4) 15 0‖
              - (movReading Q ((N 1 : ℝ) * (2 * Real.pi / (16 / (Q : ℝ)))) (-9) - 0)| ≤ 52 * Q
          ∧ |‖(0 : EuclideanSpace ℝ (Fin 3)) - fivePlace Q (-45 / 4) 0 15‖
              - (movReading Q ((N 2 : ℝ) * (2 * Real.pi / (16 / (Q : ℝ)))) (-9) - 0)| ≤ 52 * Q
          ∧ |‖(0 : EuclideanSpace ℝ (Fin 3)) - fivePlace Q (5 / 4) 10 5‖
              - (movReading Q ((N 3 : ℝ) * (2 * Real.pi / (16 / (Q : ℝ)))) 1 - 0)| ≤ 52 * Q
          ∧ |‖(0 : EuclideanSpace ℝ (Fin 3)) - fivePlace Q 10 0 0‖
              - (movReading Q ((NE : ℝ) * (2 * Real.pi / (16 / (Q : ℝ)))) 8 - 0)| ≤ 68 * Q)
        ∧ ∀ (T : ℝ) (y : EuclideanSpace ℝ (Fin 3)),
          |‖y - fivePlace Q (15 / 2) 0 0‖
            - (movReading Q ((N 0 : ℝ) * (2 * Real.pi / (16 / (Q : ℝ)))) 6 - T)| ≤ 52 * Q →
          |‖y - fivePlace Q (-45 / 4) 15 0‖
            - (movReading Q ((N 1 : ℝ) * (2 * Real.pi / (16 / (Q : ℝ)))) (-9) - T)| ≤ 52 * Q →
          |‖y - fivePlace Q (-45 / 4) 0 15‖
            - (movReading Q ((N 2 : ℝ) * (2 * Real.pi / (16 / (Q : ℝ)))) (-9) - T)| ≤ 52 * Q →
          |‖y - fivePlace Q (5 / 4) 10 5‖
            - (movReading Q ((N 3 : ℝ) * (2 * Real.pi / (16 / (Q : ℝ)))) 1 - T)| ≤ 52 * Q →
          |‖y - fivePlace Q 10 0 0‖
            - (movReading Q ((NE : ℝ) * (2 * Real.pi / (16 / (Q : ℝ)))) 8 - T)| ≤ 68 * Q →
          ‖y‖ ≤ 537 * Q ∧ |T| ≤ 264 * Q := by
  obtain ⟨a, ha⟩ := Nat.exists_eq_succ_of_ne_zero
    (Fintype.card_ne_zero (α := (Fin 3 → ZMod L) × (Fin 2 × Fin 2)))
  obtain ⟨b, hb⟩ := Nat.exists_eq_succ_of_ne_zero
    (Fintype.card_ne_zero (α := ((Fin 3 → ZMod L) × (Fin 2 × Fin 2)) × Fin 2))
  obtain ⟨N, NE, hN, hNE, hfit, hchart⟩ := torus_moving_group_chart (a := a) (b := b) hL hQ
    (Fintype.equivFinOfCardEq ha) (Fintype.equivFinOfCardEq hb) t ht1 ht2 htE1 htE2
  have hD := latticeDiracHam_isHermitian (L := L) cliffordThree 2 fastMu
  have hDev := deviceHamD_isHermitian (L := L) cliffordThree 2 movMu (movMu + 16 / (Q : ℝ))
  have hPm := compositeH_isHermitian hD hDev
  have hGate : ∀ x₀ : Fin 3 → ZMod L, (gateOp
      (Prod.fst : (Fin 3 → ZMod L) × (Fin 2 × Fin 2) → Fin 3 → ZMod L)
      (shiftedDeviceSiteD (S := Fin 2 × Fin 2) x₀)
      (fun k k' => ¬ torusNear L (fun _ => Real.pi / 20000) k k')
      (levelSwap ((Fin 3 → ZMod L) × (Fin 2 × Fin 2)))).IsHermitian := fun x₀ =>
    gateOp_isHermitian _ _ _ (levelSwap_isHermitian _) (fun i j hij => by
      have h1 : i.1 ≠ j.1 := fun h => hij (by simp only [shiftedDeviceSiteD, h])
      simp [levelSwap, h1])
  have hψm := scaledTrainF_lift_zero (16 / (10 * (Q : ℝ)))
  -- each pointer in its own flow
  have key : ∀ (x₀ : Fin 3 → ZMod L) (j : Fin 4) (s : ℝ),
      (coincFlow (Fintype.equivFinOfCardEq ha) (Fintype.equivFinOfCardEq hb)
          (latticeDiracHam (L := L) (fun i : Fin 3 => pauli 0 ⊗ₖ pauli i)
            (pauli 2 ⊗ₖ (1 : Matrix (Fin 2) (Fin 2) ℂ)) 2 fastMu)
          (deviceHamD (L := L) (fun i : Fin 3 => pauli 0 ⊗ₖ pauli i)
            (pauli 2 ⊗ₖ (1 : Matrix (Fin 2) (Fin 2) ℂ)) 2 movMu (movMu + 16 / (Q : ℝ))) 0
          (gateOp (Prod.fst : (Fin 3 → ZMod L) × (Fin 2 × Fin 2) → Fin 3 → ZMod L)
            (shiftedDeviceSiteD (S := Fin 2 × Fin 2) x₀)
            (fun k k' => ¬ torusNear L (fun _ => Real.pi / 20000) k k')
            (levelSwap ((Fin 3 → ZMod L) × (Fin 2 × Fin 2))))
          trainF_periodic (scaledTrainF_periodic (16 / (10 * (Q : ℝ))))
          contDiff_trainF (contDiff_scaledTrainF (16 / (10 * (Q : ℝ)))) s
          ((idxArenaEquiv (prodIdx (Fintype.equivFinOfCardEq ha) (Fintype.equivFinOfCardEq hb))
            (recPairRay hQ hL j), arrivalFibre),
            ((((1 / 12 : ℝ) : CircleFibre)), (0 : AddCircle (1 : ℝ))))).2
        = pshift (freeShift hPm (gateOp
              (Prod.fst : (Fin 3 → ZMod L) × (Fin 2 × Fin 2) → Fin 3 → ZMod L)
              (shiftedDeviceSiteD (S := Fin 2 × Fin 2) x₀)
              (fun k k' => ¬ torusNear L (fun _ => Real.pi / 20000) k k')
              (levelSwap ((Fin 3 → ZMod L) × (Fin 2 × Fin 2))))
            ((scaledTrainF_periodic (16 / (10 * (Q : ℝ)))).deriv_periodic.lift 0)
            (recPairRay hQ hL j) s)
            ((((1 / 12 : ℝ) : CircleFibre)), (0 : AddCircle (1 : ℝ))) := fun x₀ j s =>
    coincFlow_snd _ _ hD hDev Matrix.isHermitian_zero (hGate x₀) trainF_periodic
      (scaledTrainF_periodic (16 / (10 * (Q : ℝ)))) contDiff_trainF
      (contDiff_scaledTrainF (16 / (10 * (Q : ℝ)))) s _ _ trainF_lift_zero hψm
  -- the five pointers of the one run
  have hrun := fun s => fiveCarrier_run e hPm hPm hPm hPm hPm (hGate (recSite L Q 0))
    (hGate (recSite L Q 1)) (G₃ := recGate L Q 2) (G₄ := recGate L Q 3)
    (G₅ := movGate L Q)
    (scaledTrainF_periodic (16 / (10 * (Q : ℝ)))) (scaledTrainF_periodic (16 / (10 * (Q : ℝ))))
    (scaledTrainF_periodic (16 / (10 * (Q : ℝ)))) (scaledTrainF_periodic (16 / (10 * (Q : ℝ))))
    (scaledTrainF_periodic (16 / (10 * (Q : ℝ))))
    (contDiff_scaledTrainF (16 / (10 * (Q : ℝ)))) (contDiff_scaledTrainF (16 / (10 * (Q : ℝ))))
    (contDiff_scaledTrainF (16 / (10 * (Q : ℝ)))) (contDiff_scaledTrainF (16 / (10 * (Q : ℝ))))
    (contDiff_scaledTrainF (16 / (10 * (Q : ℝ))))
    (recPairRay hQ hL 0) (recPairRay hQ hL 1) (recPairRay hQ hL 2) (recPairRay hQ hL 3)
    (movPairRay hQ hL)
    (θ := ((((1 / 12 : ℝ) : CircleFibre)), (0 : AddCircle (1 : ℝ))))
    (ψ := ((((1 / 12 : ℝ) : CircleFibre)), (0 : AddCircle (1 : ℝ))))
    (χ := ((((1 / 12 : ℝ) : CircleFibre)), (0 : AddCircle (1 : ℝ))))
    (ξ := ((((1 / 12 : ℝ) : CircleFibre)), (0 : AddCircle (1 : ℝ))))
    (ζ := ((((1 / 12 : ℝ) : CircleFibre)), (0 : AddCircle (1 : ℝ)))) hψm hψm hψm hψm hψm s
  refine ⟨N, NE, ?_, ?_, ?_, ?_, ?_, hfit, hchart⟩
  · exact (isTickCount_pointer_congr (π := fun x : EchoSigma (a * (b + 1) + b) => x.2)
      (π' := fun x : PentaSigma n => x.1.1.1.1.2) (γ' := fiveClockRun hQ hL e)
      (fun s _ _ => (key (recSite L Q 0) 0 s).trans
        (congrArg (fun x : PentaSigma n => x.1.1.1.1.2) (hrun s)).symm) (N 0)).1 (hN 0)
  · exact (isTickCount_pointer_congr (π := fun x : EchoSigma (a * (b + 1) + b) => x.2)
      (π' := fun x : PentaSigma n => x.1.1.1.2) (γ' := fiveClockRun hQ hL e)
      (fun s _ _ => (key (recSite L Q 1) 1 s).trans
        (congrArg (fun x : PentaSigma n => x.1.1.1.2) (hrun s)).symm) (N 1)).1 (hN 1)
  · exact (isTickCount_pointer_congr (π := fun x : EchoSigma (a * (b + 1) + b) => x.2)
      (π' := fun x : PentaSigma n => x.1.1.2) (γ' := fiveClockRun hQ hL e)
      (fun s _ _ => (key (recSite L Q 2) 2 s).trans
        (congrArg (fun x : PentaSigma n => x.1.1.2) (hrun s)).symm) (N 2)).1 (hN 2)
  · exact (isTickCount_pointer_congr (π := fun x : EchoSigma (a * (b + 1) + b) => x.2)
      (π' := fun x : PentaSigma n => x.1.2) (γ' := fiveClockRun hQ hL e)
      (fun s _ _ => (key (recSite L Q 3) 3 s).trans
        (congrArg (fun x : PentaSigma n => x.1.2) (hrun s)).symm) (N 3)).1 (hN 3)
  · exact (isTickCount_pointer_congr (π := fun x : EchoSigma (a * (b + 1) + b) => x.2)
      (π' := fun x : PentaSigma n => x.2) (γ' := fiveClockRun hQ hL e)
      (fun s _ _ => (key (movSite L Q) 0 s).trans
        (congrArg (fun x : PentaSigma n => x.2) (hrun s)).symm) NE).1 hNE

end Run

end CSD.RecordLayer

end
