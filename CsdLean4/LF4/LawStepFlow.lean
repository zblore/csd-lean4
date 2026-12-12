/-
Copyright (c) 2026 Zayn Blore. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zayn Blore
-/
module

public import CsdLean4.LF4.PointerStep

/-!
# A pointer driven by a law of an observable: the Hamiltonian flow

**TERM-SCOPE(Hamiltonian)** — this module uses the *restricted* sense of "Hamiltonian";
`specs/TERMS.md` records what is backed and what is not.

**Category:** 3-Local (the Kähler arena). BACKLOG #444, forty-ninth brick: the arena flow that
UD-359 left owed, for the rate-law comparison of obligation UO-18. No new assumption.

The pointer step of #368 couples a new torus to any `C^∞` function `G` of the base. Taking
`G = Φ ∘ F`, a law `Φ` of a base function `F`, gives the energy `H(s) + Φ(F(s)) g(ψ₂)`, and the
step theorem gives its flow. On a fibre where the new profile vanishes the base moves by its
own flow of `H`, and the new pointer's angle advances by `g'(ψ₂) ∫₀ᵗ Φ(F(φ_u s)) du`: its rate
is the law `Φ` of the reading `F` along the base's orbit.

* ★★ `hamiltonianFlow_stepEnergy_of_lift_eq_zero` — the step flow on a fibre where the new
  profile vanishes, for any base and any `G`;
* `contMDiff_law_comp` — a `C^∞` law of a `C^∞` function is `C^∞`;
* `lawEnergy`, `contMDiff_lawEnergy`, `lawFlow` — on the two-torus arena `ℂℙᴺ × T² × T²`: the
  energy `−2⟨A⟩ − 2⟨B_A⟩ f(θ₂) + Φ(−2⟨B_B⟩) g(ψ₂)` and its Hamiltonian flow for `echoForm`;
* `lawEnergy_id` — for `Φ = id` it is `twoCoupledEnergy`, the energy of the route's flows;
* ★★★ `lawFlow_of_lift_eq_zero` — **the flow in closed form on a fibre where the last profile
  vanishes**: the ray moves by the Schrödinger unitary of `A + f(θ₂) B_A`, the first pointer as
  in `hamiltonianFlow_coupledEnergy`, and the last pointer's angle advances by
  `g'(ψ₂) ∫₀ᵗ Φ(−2⟨B_B⟩)` along that orbit.

## Exact scope

* **Only the fibres where the last profile vanishes.** Elsewhere the base moves by the flow of
  `H + g(ψ₂) Φ ∘ F`, which for a nonlinear `Φ` is not a Schrödinger unitary; that flow exists
  (compact base) and nothing is computed about it.
* **A `C^∞` law.** The flow needs a `C^∞` energy.
* **The law's argument is `−2⟨B_B⟩`**, the function the linear coupling uses, so `Φ = id` is the
  existing energy. No record, swing or count here (`RecordLayer/UnifiedLawFlow.lean`).
* **The measure.** That this flow preserves the product measure is not shown:
  `map_hamiltonianFlow_stepEnergy` would need every base flow of `H + c Φ ∘ F` to preserve it.

## References

`specs/future-work.md` (records to spacetime); `specs/BACKLOG.md` #444;
`specs/unified-record-spacetime-plan.md` (UA-5, UA-13, UO-18, UD-95, UD-359);
`LF4/PointerStep.lean` (`stepEnergy`, `hamiltonianFlow_stepEnergy`, `hamiltonianFlow_congr`,
`twoCoupledEnergy_eq_stepEnergy`); `LF4/ArenaCoupledFlow.lean`
(`hamiltonianFlow_coupledEnergy`, `coupledAccum`); `LF4/EchoVolume.lean` (`twoCoupledFlow`).
-/

@[expose] public section

open Projectivization DifferentialForm MeasureTheory
open scoped Manifold ContDiff LinearAlgebra.Projectivization Matrix.Norms.L2Operator

namespace CSD
namespace LF4

section Step

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {S : Type*} [TopologicalSpace S] [ChartedSpace E S] [IsManifold 𝓘(ℝ, E) ∞ S]
  {g : ℝ → ℝ} {β : DifferentialForm 𝓘(ℝ, E) S ∞ (Fin 2) ℝ}

omit [IsManifold 𝓘(ℝ, E) ∞ S] in
/-- A `C^∞` law of a `C^∞` function of the base is `C^∞`. -/
theorem contMDiff_law_comp {Φ : ℝ → ℝ} (hΦ : ContDiff ℝ ∞ Φ) {F : S → ℝ}
    (hF : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, ℝ) ∞ F) :
    ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, ℝ) ∞ (fun s : S => Φ (F s)) :=
  hΦ.contMDiff.comp hF

variable [FiniteDimensional ℝ E] [CompactSpace S] [T2Space S]

/-- ★★ **The step flow on a fibre where the new profile vanishes.** The base moves by its own
Hamiltonian flow of `H`, and the new pointer's angle advances by `g'(ψ₂)` times the accumulated
`G` along that orbit. -/
theorem hamiltonianFlow_stepEnergy_of_lift_eq_zero (hβ : β.IsSymplectic) {H G : S → ℝ}
    (hH : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, ℝ) ∞ H) (hG : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, ℝ) ∞ G)
    (hg : Function.Periodic g 1) (hcg : ContDiff ℝ ∞ g) (t : ℝ) (s : S) {ψ : KTorus}
    (hψ : hg.lift ψ.2 = 0) :
    (stepForm_isSymplectic hβ).hamiltonianFlow (contMDiff_stepEnergy hH hG hg hcg) t (s, ψ)
      = (hβ.hamiltonianFlow hH t s,
          (ψ.1 + ((hg.deriv_periodic.lift ψ.2 * ∫ u in (0 : ℝ)..t,
              G (hβ.hamiltonianFlow hH u s) : ℝ) : AddCircle (1 : ℝ)), ψ.2)) := by
  have e : hβ.hamiltonianFlow (contMDiff_add_const_smul hH hG (hg.lift ψ.2))
      = hβ.hamiltonianFlow hH :=
    hamiltonianFlow_congr hβ (by rw [hψ, zero_smul, add_zero]) _ hH
  rw [hamiltonianFlow_stepEnergy hβ hH hG hg hcg t s ψ, e]

end Step

/-! ### The two-torus arena with a law on the last pointer -/

section Arena

variable {N : ℕ} {f g : ℝ → ℝ} (A BA BB : Matrix (Fin (N + 1)) (Fin (N + 1)) ℂ) (Φ : ℝ → ℝ)

/-- **The energy with a law on the last pointer**:
`−2⟨A⟩ − 2⟨B_A⟩ f(θ₂) + Φ(−2⟨B_B⟩) g(ψ₂)` on `ℂℙᴺ × T² × T²`. -/
noncomputable def lawEnergy (hf : Function.Periodic f 1) (hg : Function.Periodic g 1) :
    EchoSigma N → ℝ :=
  stepEnergy (coupledEnergy A BA hf)
    (fun p : KSigma (N + 1) => Φ (schrodingerHamiltonian BB p.1)) hg

/-- **The check.** For the identity law the energy is the two-torus energy of the route. -/
theorem lawEnergy_id (hf : Function.Periodic f 1) (hg : Function.Periodic g 1) :
    lawEnergy A BA BB (fun y => y) hf hg = twoCoupledEnergy A BA BB hf hg :=
  rfl

/-- The energy with a `C^∞` law is `C^∞`. -/
theorem contMDiff_lawEnergy {Φ : ℝ → ℝ} (hΦ : ContDiff ℝ ∞ Φ) (hf : Function.Periodic f 1)
    (hg : Function.Periodic g 1) (hc : ContDiff ℝ ∞ f) (hcg : ContDiff ℝ ∞ g) :
    ContMDiff 𝓘(ℝ, EchoModel N) 𝓘(ℝ, ℝ) ∞ (lawEnergy A BA BB Φ hf hg) :=
  contMDiff_stepEnergy (contMDiff_coupledEnergy A BA hf hc)
    (contMDiff_law_comp hΦ
      (contMDiff_sectorEnergy (contMDiff_schrodingerHamiltonian (m := ∞) BB))) hg hcg

/-- **The flow with a law on the last pointer**: the Hamiltonian flow of `lawEnergy` for the
form `echoForm`. -/
noncomputable def lawFlow {Φ : ℝ → ℝ} (hΦ : ContDiff ℝ ∞ Φ) (hf : Function.Periodic f 1)
    (hg : Function.Periodic g 1) (hc : ContDiff ℝ ∞ f) (hcg : ContDiff ℝ ∞ g) (t : ℝ) :
    EchoSigma N → EchoSigma N :=
  (echoForm_isSymplectic N).hamiltonianFlow (contMDiff_lawEnergy A BA BB hΦ hf hg hc hcg) t

variable {A BA BB}

/-- ★★★ **The flow with a law on the last pointer, on a fibre where the last profile
vanishes.** The ray moves by the Schrödinger unitary of `A + f(θ₂) B_A`, the first pointer by
`f'(θ₂)` times the accumulated `−2⟨B_A⟩`, and the last pointer's angle advances by `g'(ψ₂)`
times the accumulated `Φ(−2⟨B_B⟩)` along that orbit. -/
theorem lawFlow_of_lift_eq_zero (hA : A.IsHermitian) (hBA : BA.IsHermitian) {Φ : ℝ → ℝ}
    (hΦ : ContDiff ℝ ∞ Φ) (hf : Function.Periodic f 1) (hg : Function.Periodic g 1)
    (hc : ContDiff ℝ ∞ f) (hcg : ContDiff ℝ ∞ g) (t : ℝ) (x : CPN (N + 1)) (θ : KTorus)
    {ψ : KTorus} (hψ : hg.lift ψ.2 = 0) :
    lawFlow A BA BB hΦ hf hg hc hcg t ((x, θ), ψ)
      = ((Matrix.schrodingerUnitary (coupledMatrix_isHermitian hA hBA hf θ.2) t • x,
            (θ.1 + ((hf.deriv_periodic.lift θ.2 * coupledAccum hA hBA hf θ.2 x t : ℝ) :
              AddCircle (1 : ℝ)), θ.2)),
          (ψ.1 + ((hg.deriv_periodic.lift ψ.2 * ∫ u in (0 : ℝ)..t,
              Φ (schrodingerHamiltonian BB
                (Matrix.schrodingerUnitary (coupledMatrix_isHermitian hA hBA hf θ.2) u • x))
              : ℝ) : AddCircle (1 : ℝ)), ψ.2)) := by
  have h := hamiltonianFlow_stepEnergy_of_lift_eq_zero (arenaForm_isSymplectic N)
    (contMDiff_coupledEnergy A BA hf hc)
    (contMDiff_law_comp hΦ
      (contMDiff_sectorEnergy (contMDiff_schrodingerHamiltonian (m := ∞) BB))) hg hcg t
    (x, θ) hψ
  simp only [hamiltonianFlow_coupledEnergy hA hBA hf hc] at h
  exact h

end Arena

end LF4
end CSD

end
