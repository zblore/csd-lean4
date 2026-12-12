/-
Copyright (c) 2026 Zayn Blore. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zayn Blore
-/
module

public import CsdLean4.RecordLayer.UnifiedOddRateLaw
public import CsdLean4.LF4.LawStepFlow

/-!
# A pointer driven by an odd law, as a Hamiltonian flow on the arena: it is a swing

**Category:** 7-SigmaLayer (the record layer). BACKLOG #444, forty-ninth brick: UD-359's swing
for the flow of an energy on the two-torus arena, for the rate-law comparison of obligation
UO-18. No new assumption.

`LF4/LawStepFlow.lean` gives the Hamiltonian flow `lawFlow` of the energy
`−2⟨A⟩ − 2⟨B_A⟩ f(θ₂) + Φ(−2⟨B_B⟩) g(ψ₂)` on `ℂℙᴺ × T² × T²`. On a fibre where the last profile
vanishes, with `z = g'(ψ₂) ≤ 0`, the last pointer's displacement is `z ∫₀ᵗ Φ(−2⟨B_B⟩)` along the
ray's orbit. If the reading `2⟨B_B⟩` along that orbit is `a sin(R u)` and `Φ` is odd, this is
`(−z) ∫₀ᵗ Φ(a sin(R u)) du`, the displacement law of UD-359 with no error.

* ★★★ `isSwing_lawFlow` — **the last pointer of `lawFlow` is a swing at the rate `R`**, for a
  `C^∞` odd law that is nonnegative on `[0, a]`, under the thresholds' conditions on the
  profile `(−z/R) P`.

## Exact scope

* **The reading is a hypothesis**: `−2⟨B_B⟩ = −a sin(R u)` exactly along the orbit, up to `T`.
  No matrices `A`, `B_B` and ray are exhibited here for which it holds (a two-level mode read
  on its level swap is the intended case); with an error in the reading the law would need a
  Lipschitz bound, not given.
* **Only the fibres where the last profile vanishes**; the first pointer's coupling is
  arbitrary and enters through the ray's orbit.
* **No gate, no count behind a gate, no composite carrier**: the flow is on the two-torus
  arena over `Fin (N + 1)`, not reindexed to a messenger and a clock.
* **Symbolic** in the thresholds. UO-18 is not met.

References: `specs/future-work.md` (records to spacetime); `specs/BACKLOG.md` #444;
`specs/unified-record-spacetime-plan.md` (UA-5, UA-12, UO-18, UD-359);
`LF4/LawStepFlow.lean` (`lawFlow`, `lawFlow_of_lift_eq_zero`);
`RecordLayer/UnifiedOddRateLaw.lean` (`isSwing_of_oddLaw_shift`, `lawProfile`).
-/

@[expose] public section

noncomputable section

open CSD.CV CSD.LF4 Projectivization MeasureTheory Set
open scoped Topology ContDiff

namespace CSD.RecordLayer

variable {N : ℕ} {f g : ℝ → ℝ} {A BA BB : Matrix (Fin (N + 1)) (Fin (N + 1)) ℂ}

/-- ★★★ **The last pointer of the flow with an odd law is a swing at the reading's rate.** On a
fibre where the last profile vanishes and its derivative is `z ≤ 0`, if along the ray's orbit
`−2⟨B_B⟩ = −a sin(R u)` up to `T`, then for a `C^∞` odd law `Φ` that is nonnegative on `[0, a]`
the history of `lawFlow` is a swing at the rate `R`, under the thresholds' conditions on
`(−z/R) P`. -/
theorem isSwing_lawFlow (hA : A.IsHermitian) (hBA : BA.IsHermitian) {Φ : ℝ → ℝ}
    (hΦ : ContDiff ℝ ∞ Φ) (hΦo : ∀ y, Φ (-y) = -Φ y) {a : ℝ} (ha : 0 ≤ a)
    (hΦp : ∀ y, 0 ≤ y → y ≤ a → 0 ≤ Φ y) (hf : Function.Periodic f 1)
    (hg : Function.Periodic g 1) (hc : ContDiff ℝ ∞ f) (hcg : ContDiff ℝ ∞ g)
    (x : CPN (N + 1)) (θ : KTorus) {ψ : KTorus} (hψ : hg.lift ψ.2 = 0)
    (hz : hg.deriv_periodic.lift ψ.2 ≤ 0) {R c d T : ℝ} (hR : 0 < R) (hd : -1 < d)
    (hdc : d ≤ c) (hc1 : c ≤ 1)
    (hread : ∀ u, 0 ≤ u → u ≤ T →
      schrodingerHamiltonian BB
          (Matrix.schrodingerUnitary (coupledMatrix_isHermitian hA hBA hf θ.2) u • x)
        = -(a * Real.sin (R * u)))
    (h₁ : 0 < rep ψ.1) (h₂ : rep ψ.1 ≤ 1 / 6)
    (h₃ : 1 / 6 < rep ψ.1 + -hg.deriv_periodic.lift ψ.2 / R * lawProfile Φ a c)
    (h₄ : rep ψ.1 + -hg.deriv_periodic.lift ψ.2 / R * lawProfile Φ a c ≤ 1 / 3)
    (h₅ : 1 / 3 < rep ψ.1 + -hg.deriv_periodic.lift ψ.2 / R * lawProfile Φ a d)
    (h₆ : rep ψ.1 + -hg.deriv_periodic.lift ψ.2 / R * lawProfile Φ a (-1) ≤ 5 / 6) :
    IsSwing {y : EchoSigma N | y.2 ∈ readyArc 2} {y : EchoSigma N | y.2 ∈ displayArc}
      (fun t => lawFlow A BA BB hΦ hf hg hc hcg t ((x, θ), ψ)) R c d T := by
  refine isSwing_of_oddLaw_shift (Y := KSigma (N + 1)) (Φ := Φ)
    (D := fun t => hg.deriv_periodic.lift ψ.2 * ∫ u in (0 : ℝ)..t,
      Φ (schrodingerHamiltonian BB
        (Matrix.schrodingerUnitary (coupledMatrix_isHermitian hA hBA hf θ.2) u • x)))
    (κ := -hg.deriv_periodic.lift ψ.2) (δ := 0) hΦ.continuous hΦo ha hΦp (by linarith) hR
    le_rfl hd hdc hc1 (fun t _ _ => ?_) (fun t ht0 htT => ?_) h₁ (by linarith) (by linarith)
    (by linarith) (by linarith) (by linarith)
  · rw [lawFlow_of_lift_eq_zero hA hBA hΦ hf hg hc hcg t x θ hψ]
    rfl
  · have e : ∫ u in (0 : ℝ)..t, Φ (schrodingerHamiltonian BB
          (Matrix.schrodingerUnitary (coupledMatrix_isHermitian hA hBA hf θ.2) u • x))
        = ∫ u in (0 : ℝ)..t, -Φ (a * Real.sin (R * u)) :=
      intervalIntegral.integral_congr fun u hu => by
        rw [uIcc_of_le ht0] at hu
        show Φ _ = -Φ _
        rw [hread u hu.1 (hu.2.trans htT), hΦo]
    show |hg.deriv_periodic.lift ψ.2 * (∫ u in (0 : ℝ)..t, Φ (schrodingerHamiltonian BB
          (Matrix.schrodingerUnitary (coupledMatrix_isHermitian hA hBA hf θ.2) u • x)))
        - -hg.deriv_periodic.lift ψ.2 * ∫ s in (0 : ℝ)..t, Φ (a * Real.sin (R * s))| ≤ 0
    rw [e, intervalIntegral.integral_neg]
    simp

end CSD.RecordLayer

end
