/-
Copyright (c) 2026 Zayn Blore. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zayn Blore
-/
module

public import CsdLean4.RecordLayer.CausalRecordNetworkRun
public import CsdLean4.LF4.ClockedStage
public import CsdLean4.Mathlib.QuantumInfo.RotatingFrame

/-!
# A record that releases a second carrier: the chain `A → B → C` in one energy

**TERM-SCOPE(Hamiltonian)** — this module uses the *restricted* sense of "Hamiltonian";
`specs/TERMS.md` records what is backed and what is not.

**Category:** 7-SigmaLayer (the record layer). BACKLOG #447, RS7 ("Causally generated event
networks"), task 4 in its first alternative: the record at `B` starts a carrier that generates
`C`. Assumptions UA-20 and UA-22 (c); no new assumption.

`RecordLayer/CausalRecordNetwork.lean` has one release, by `A`. Its flow comes from
`hamiltonianFlow_released`, which solves a carrier with one pointer that is both driven and
releasing. A second such pointer is not of the step form. Here is the flow theorem for it, over
any base, and the chain built on it.

**The energy** on `Tower N 2` (a carrier and the pointers `A`, `B`, `C`), one function that does
not depend on time (`ReleaseChain.energy2`):

`−2⟨B₀⟩ f(a₂) + c₁ b(a₁)(−2⟨C₁⟩) + (−2⟨G_B⟩) g(β₂) + c₂ w(β₁)(−2⟨C₂⟩) + (−2⟨G_C⟩) g(γ₂)`.

`A`'s record releases the first carrier (generator `C₁`); `B` reads it; **`B`'s record
releases the second carrier** (generator `C₂`); `C` reads that.

* `releaseStepEnergy`, `isHamiltonianVectorField_releaseStep`,
  ★★★ `hamiltonianFlow_releaseStep` — **a base with one more pointer that is driven by `G` and
  releases `K` through a window of its own moving angle**: on a fibre where the pointer's
  profile vanishes, a curve of the base that moves by the field of `H` plus `c w(θ)` times the
  field of `K`, with `K = 0` along it, is the flow;
* ★ `hasDerivAt_two_clocks`, `schrodingerHamiltonian_smul_of_commute`,
  `schrodingerHamiltonian_two_smul_of_commute`, `schrodingerField_zero_matrix`;
* `ReleaseChain`, its energies, `ReleaseChain.clock1`, `ReleaseChain.turnB`,
  `ReleaseChain.clock2`, `ReleaseChain.ray`, `ReleaseChain.shiftC`;
* ★★ `ReleaseChain.hasMFDerivAt_base`, `ReleaseChain.flow1`,
  ★★★ `ReleaseChain.flow_start` — **the run in closed form**: the carrier is turned by `C₁` for
  the first clock `c₁ ∫ b(a₁)` and by `C₂` for the second clock `c₂ ∫ w(β₁)`;
* `ReleaseChain.dynamics`, `ReleaseChain.readout` (the tower's symplectic volume is preserved);
* ★★★ `ReleaseChain.heldBy_A_B`, ★★★ `ReleaseChain.heldBy_B_C`, ★★★ `ReleaseChain.chain_order`
  — from every start of `ReleaseChain.starts`: `B` rests while `A` has not displayed, **the
  second carrier is not released and `C` rests while `B` has not displayed**, and the first
  displays are in the strict order `A < B < C`.

## Exact scope

* **On the fibres where the three profiles vanish**, a set of starts of volume zero.
* **The two generators commute, and each release conserves what the other detector reads**
  (`hC₁C₂`, `hGBC₂`, `hGCC₁`). The two carriers are two channels of one carrier; they do not
  interact.
* **Both generators read `0` on the start** (`⟨C₁⟩ = ⟨C₂⟩ = 0`), as in UA-22.
* **Levels, not places.** Nothing that any pointer does display is here; that is
  `RecordLayer/RecordReleaseChainRun.lean`.

References: `specs/BACKLOG.md` #447 (RS7); `specs/unified-record-spacetime-plan.md` (UA-20,
UA-22, UO-26, UD-395); `LF4/ReleasedFlow.lean` (`isHamiltonianVectorField_released`,
`hamiltonianFlow_released`); `LF4/PointerStep.lean` (`isHamiltonianVectorField_step`);
`LF4/ClockedStage.lean` (`isHamiltonianVectorField_windowTerm`);
`Mathlib/Geometry/Manifold/Instances/ProjectiveSpaceUnitaryCurve.lean`
(`hasMFDerivAt_unitaryCurve_smul`); `RecordLayer/CausalRecordNetwork.lean`;
`RecordLayer/RecordEventDependence.lean`; `RecordLayer/RecordCausalOrder.lean`;
`specs/future-work.md`.
-/

@[expose] public section

noncomputable section

open CSD.SigmaLayer CSD.LF4 Projectivization MeasureTheory Set DifferentialForm
open scoped Manifold ContDiff Matrix LinearAlgebra.Projectivization Topology
open scoped Matrix.Norms.L2Operator

namespace CSD.RecordLayer

/-! ### A pointer that is driven by one observable and releases another -/

section Abstract

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {S : Type*} [TopologicalSpace S] [ChartedSpace E S] [IsManifold 𝓘(ℝ, E) ∞ S]
  {g w : ℝ → ℝ} {β : DifferentialForm 𝓘(ℝ, E) S ∞ (Fin 2) ℝ}

/-- **The energy of a base with one more pointer that is driven by `G` and releases `K`**:
`H(s) + G(s) g(ψ₂) + c w(ψ₁) K(s)`. -/
def releaseStepEnergy (H G K : S → ℝ) (hg : Function.Periodic g 1) (hw : Function.Periodic w 1)
    (c : ℝ) : S × KTorus → ℝ :=
  stepEnergy H G hg + c • fun p : S × KTorus => K p.1 * torusWindow hw p.2

omit [IsManifold 𝓘(ℝ, E) ∞ S] in
theorem contMDiff_releaseStepEnergy {H G K : S → ℝ} (hH : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, ℝ) ∞ H)
    (hG : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, ℝ) ∞ G) (hK : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, ℝ) ∞ K)
    (hg : Function.Periodic g 1) (hcg : ContDiff ℝ ∞ g) (hw : Function.Periodic w 1)
    (hcw : ContDiff ℝ ∞ w) (c : ℝ) :
    ContMDiff 𝓘(ℝ, E × (ℝ × ℝ)) 𝓘(ℝ, ℝ) ∞ (releaseStepEnergy H G K hg hw c) :=
  contMDiff_add_const_smul (contMDiff_stepEnergy hH hG hg hcg) (contMDiff_windowTerm hK hw hcw) c

/-- `ι_X ω = d𝓗` for that energy. -/
theorem isHamiltonianVectorField_releaseStep {XH XG XK : ∀ s : S, TangentSpace 𝓘(ℝ, E) s}
    {H G K : S → ℝ} (hH : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, ℝ) ∞ H)
    (hG : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, ℝ) ∞ G) (hK : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, ℝ) ∞ K)
    (hXH : IsHamiltonianVectorField (fun s => β s) XH H)
    (hXG : IsHamiltonianVectorField (fun s => β s) XG G)
    (hXK : IsHamiltonianVectorField (fun s => β s) XK K) (hg : Function.Periodic g 1)
    (hcg : ContDiff ℝ ∞ g) (hw : Function.Periodic w 1) (hcw : ContDiff ℝ ∞ w) (c : ℝ) :
    IsHamiltonianVectorField (fun p => stepForm β p)
      (fun p : S × KTorus =>
        ((((XH p.1 + torusPotential hg p.2 • XG p.1 : E),
            ((G p.1 * hg.deriv_periodic.lift p.2.2, 0) : ℝ × ℝ)) :
            TangentSpace 𝓘(ℝ, E × (ℝ × ℝ)) p)
          + c • (((torusWindow hw p.2 • XK p.1 : E),
            ((0, -(K p.1 * hw.deriv_periodic.lift p.2.1)) : ℝ × ℝ)) :
            TangentSpace 𝓘(ℝ, E × (ℝ × ℝ)) p)))
      (releaseStepEnergy H G K hg hw c) := by
  have hdH : ∀ p : S × KTorus, MDifferentiableAt 𝓘(ℝ, E × (ℝ × ℝ)) 𝓘(ℝ, ℝ)
      (stepEnergy H G hg) p := fun p =>
    (contMDiff_stepEnergy hH hG hg hcg p).mdifferentiableAt (by simp)
  have hdK : ∀ p : S × KTorus, MDifferentiableAt 𝓘(ℝ, E × (ℝ × ℝ)) 𝓘(ℝ, ℝ)
      (fun p : S × KTorus => K p.1 * torusWindow hw p.2) p := fun p =>
    (contMDiff_windowTerm hK hw hcw p).mdifferentiableAt (by simp)
  exact (isHamiltonianVectorField_step hH hG hXH hXG hg hcg).add
    ((isHamiltonianVectorField_windowTerm hK hXK hw (hcw.differentiable (by simp))).smul c hdK)
    hdH (fun p => (hdK p).const_smul c)

variable [FiniteDimensional ℝ E] [CompactSpace S] [T2Space S]

/-- ★★★ **The flow of a base with a pointer that is driven by `G` and releases `K`**, on a
fibre where the pointer's profile vanishes. Let `σ` be a curve of the base that moves by the
field of `H` plus `c w(θ)` times the field of `K`, with `K = 0` along it, and let `θ` advance
at the rate `G(σ) g'(ψ₂)`. Then the flow of `H + G g(ψ₂) + c w(ψ₁) K` carries
`(σ 0, (θ 0, ψ₂))` to `(σ t, (θ t, ψ₂))`. -/
theorem hamiltonianFlow_releaseStep (hβ : β.IsSymplectic)
    {XH XG XK : ∀ s : S, TangentSpace 𝓘(ℝ, E) s} {H G K : S → ℝ}
    (hH : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, ℝ) ∞ H) (hG : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, ℝ) ∞ G)
    (hK : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, ℝ) ∞ K)
    (hXH : IsHamiltonianVectorField (fun s => β s) XH H)
    (hXG : IsHamiltonianVectorField (fun s => β s) XG G)
    (hXK : IsHamiltonianVectorField (fun s => β s) XK K) (hg : Function.Periodic g 1)
    (hcg : ContDiff ℝ ∞ g) (hw : Function.Periodic w 1) (hcw : ContDiff ℝ ∞ w) (c : ℝ)
    {σ : ℝ → S} {θ : ℝ → ℝ} {ψ₂ : AddCircle (1 : ℝ)} (hψ : hg.lift ψ₂ = 0)
    (hσ : ∀ t, HasMFDerivAt 𝓘(ℝ, ℝ) 𝓘(ℝ, E) σ t
      ((1 : ℝ →L[ℝ] ℝ).smulRight (XH (σ t) + (c * w (θ t)) • XK (σ t))))
    (hθ : ∀ t, HasDerivAt θ (G (σ t) * hg.deriv_periodic.lift ψ₂) t)
    (hK0 : ∀ t, K (σ t) = 0) (t : ℝ) :
    (stepForm_isSymplectic hβ).hamiltonianFlow
        (contMDiff_releaseStepEnergy hH hG hK hg hcg hw hcw c) t
        (σ 0, (((θ 0 : ℝ) : AddCircle (1 : ℝ)), ψ₂))
      = (σ t, (((θ t : ℝ) : AddCircle (1 : ℝ)), ψ₂)) := by
  have hγ : IsMIntegralCurve
      (fun s : ℝ => ((σ s, (((θ s : ℝ) : AddCircle (1 : ℝ)), ψ₂)) : S × KTorus))
      ((stepForm_isSymplectic hβ).hamiltonianVectorField (releaseStepEnergy H G K hg hw c)) := by
    rw [← (isHamiltonianVectorField_releaseStep hH hG hK hXH hXG hXK hg hcg hw hcw
      c).eq_isSymplectic_hamiltonianVectorField (stepForm_isSymplectic hβ)]
    intro s
    have hθ₁ : HasMFDerivAt 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ)
        (fun u : ℝ => ((θ u : ℝ) : AddCircle (1 : ℝ))) s
        ((1 : ℝ →L[ℝ] ℝ).smulRight (G (σ s) * hg.deriv_periodic.lift ψ₂)) :=
      AddCircle.hasMFDerivAt_coe_comp (hθ s)
    have hθ₂ : HasMFDerivAt 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ) (fun _ : ℝ => ψ₂) s
        (0 : TangentSpace 𝓘(ℝ, ℝ) s →L[ℝ] TangentSpace 𝓘(ℝ, ℝ) ψ₂) :=
      hasMFDerivAt_const ψ₂ s
    have h := (hσ s).prodMk_self (hθ₁.prodMk_self hθ₂)
    refine h.congr_deriv ?_
    refine ContinuousLinearMap.ext fun r => Prod.ext ?_ (Prod.ext ?_ ?_)
    · show ((1 : ℝ →L[ℝ] ℝ) r) • (XH (σ s) + (c * w (θ s)) • XK (σ s))
        = ((1 : ℝ →L[ℝ] ℝ) r) • ((XH (σ s) + hg.lift ψ₂ • XG (σ s))
          + c • (hw.lift ((θ s : ℝ) : AddCircle (1 : ℝ)) • XK (σ s)))
      rw [hψ, zero_smul, add_zero, hw.lift_coe, smul_smul]
    · show ((1 : ℝ →L[ℝ] ℝ) r) • (G (σ s) * hg.deriv_periodic.lift ψ₂)
        = ((1 : ℝ →L[ℝ] ℝ) r) • (G (σ s) * hg.deriv_periodic.lift ψ₂ + c • (0 : ℝ))
      rw [smul_zero, add_zero]
    · show (0 : ℝ) = ((1 : ℝ →L[ℝ] ℝ) r) • ((0 : ℝ)
        + c • -(K (σ s) * hw.deriv_periodic.lift ((θ s : ℝ) : AddCircle (1 : ℝ))))
      rw [hK0 s, zero_mul, neg_zero, smul_zero, add_zero, smul_zero]
  have h := integralFlow_eq_of_isMIntegralCurve
    ((stepForm_isSymplectic hβ).contMDiff_hamiltonianVectorField_tangent
      (contMDiff_releaseStepEnergy hH hG hK hg hcg hw hcw c)) hγ rfl
  rw [IsSymplectic.hamiltonianFlow, ← congrFun h t]

end Abstract

/-! ### Two clocks on one carrier -/

section TwoClocks

variable {N : ℕ}

/-- **Two commuting groups, each run with its own clock.** -/
theorem hasDerivAt_two_clocks {C₁ C₂ : Matrix (Fin N) (Fin N) ℂ} (h1 : C₁.IsHermitian)
    (h2 : C₂.IsHermitian) (hc : C₂ * C₁ = C₁ * C₂) {κ₁ κ₂ : ℝ → ℝ} {r₁ r₂ t : ℝ}
    (hκ₁ : HasDerivAt κ₁ r₁ t) (hκ₂ : HasDerivAt κ₂ r₂ t) :
    HasDerivAt
      (fun s : ℝ => ((Matrix.schrodingerUnitary h1 (κ₁ s) * Matrix.schrodingerUnitary h2 (κ₂ s) :
        Matrix.unitaryGroup (Fin N) ℂ) : Matrix (Fin N) (Fin N) ℂ))
      (((-Complex.I) • ((0 + (r₁ : ℂ) • C₁) + (r₂ : ℂ) • C₂))
        * ((Matrix.schrodingerUnitary h1 (κ₁ t) * Matrix.schrodingerUnitary h2 (κ₂ t) :
          Matrix.unitaryGroup (Fin N) ℂ) : Matrix (Fin N) (Fin N) ℂ)) t := by
  have a := HasDerivAt.scomp t
    (QuantumInfo.RotatingFrame.schrodingerUnitary_hasDerivAt_left C₁ h1 (κ₁ t)) hκ₁
  have b := HasDerivAt.scomp t
    (QuantumInfo.RotatingFrame.schrodingerUnitary_hasDerivAt_left C₂ h2 (κ₂ t)) hκ₂
  have h := a.mul b
  have hcomm := mul_schrodingerUnitary_of_commute h1 hc (κ₁ t)
  refine h.congr_deriv ?_
  show (r₁ • (((-Complex.I) • C₁)
          * (Matrix.schrodingerUnitary h1 (κ₁ t) : Matrix (Fin N) (Fin N) ℂ)))
        * (Matrix.schrodingerUnitary h2 (κ₂ t) : Matrix (Fin N) (Fin N) ℂ)
      + (Matrix.schrodingerUnitary h1 (κ₁ t) : Matrix (Fin N) (Fin N) ℂ)
        * (r₂ • (((-Complex.I) • C₂)
          * (Matrix.schrodingerUnitary h2 (κ₂ t) : Matrix (Fin N) (Fin N) ℂ)))
    = ((-Complex.I) • ((0 + (r₁ : ℂ) • C₁) + (r₂ : ℂ) • C₂))
      * ((Matrix.schrodingerUnitary h1 (κ₁ t) : Matrix (Fin N) (Fin N) ℂ)
        * (Matrix.schrodingerUnitary h2 (κ₂ t) : Matrix (Fin N) (Fin N) ℂ))
  have e : (Matrix.schrodingerUnitary h1 (κ₁ t) : Matrix (Fin N) (Fin N) ℂ)
        * (C₂ * (Matrix.schrodingerUnitary h2 (κ₂ t) : Matrix (Fin N) (Fin N) ℂ))
      = C₂ * ((Matrix.schrodingerUnitary h1 (κ₁ t) : Matrix (Fin N) (Fin N) ℂ)
        * (Matrix.schrodingerUnitary h2 (κ₂ t) : Matrix (Fin N) (Fin N) ℂ)) := by
    rw [← mul_assoc, ← hcomm, mul_assoc]
  rw [← Complex.coe_smul r₁, ← Complex.coe_smul r₂]
  simp only [mul_smul_comm, smul_mul_assoc, smul_add, add_mul, zero_add, mul_assoc]
  rw [e]
  module

/-- A matrix that commutes with `M` has the same expectation after the unitary of `M`. -/
theorem schrodingerHamiltonian_smul_of_commute {Q M : Matrix (Fin (N + 1)) (Fin (N + 1)) ℂ}
    (hQ : Q.IsHermitian) (hM : M.IsHermitian) (h : Q * M = M * Q) (s : ℝ) (p : CPN (N + 1)) :
    schrodingerHamiltonian Q (Matrix.schrodingerUnitary hM s • p) = schrodingerHamiltonian Q p := by
  unfold schrodingerHamiltonian
  rw [(expectation_conserved_iff_commute hQ hM).2 h]

/-- The same after two such unitaries. -/
theorem schrodingerHamiltonian_two_smul_of_commute
    {Q M₁ M₂ : Matrix (Fin (N + 1)) (Fin (N + 1)) ℂ} (hQ : Q.IsHermitian) (h1 : M₁.IsHermitian)
    (h2 : M₂.IsHermitian) (hc1 : Q * M₁ = M₁ * Q) (hc2 : Q * M₂ = M₂ * Q) (s τ : ℝ)
    (p : CPN (N + 1)) :
    schrodingerHamiltonian Q
        ((Matrix.schrodingerUnitary h1 s * Matrix.schrodingerUnitary h2 τ) • p)
      = schrodingerHamiltonian Q p := by
  rw [mul_smul, schrodingerHamiltonian_smul_of_commute hQ h1 hc1,
    schrodingerHamiltonian_smul_of_commute hQ h2 hc2]

theorem schrodingerField_zero_matrix (x : CPN (N + 1)) :
    schrodingerField (0 : Matrix (Fin (N + 1)) (Fin (N + 1)) ℂ) x = 0 := by
  have h0 : (0 : Matrix (Fin (N + 1)) (Fin (N + 1)) ℂ).IsHermitian := Matrix.isHermitian_zero
  have h := schrodingerField_add_real_smul h0 h0 1 x
  have e : (0 : Matrix (Fin (N + 1)) (Fin (N + 1)) ℂ) + ((1 : ℝ) : ℂ) • 0 = 0 := by simp
  rw [e, one_smul] at h
  exact left_eq_add.1 h

end TwoClocks

/-! ### The chain: `A` releases a carrier, `B` reads it, `B`'s record releases a second -/

/-- The primitive of a continuous function has that function as derivative. -/
theorem hasDerivAt_primitive_zero {F : ℝ → ℝ} (hF : Continuous F) (t : ℝ) :
    HasDerivAt (fun s : ℝ => ∫ u in (0 : ℝ)..s, F u) (F t) t :=
  intervalIntegral.integral_hasDerivAt_right (hF.intervalIntegrable 0 t)
    (hF.stronglyMeasurableAtFilter volume _) hF.continuousAt

/-- **The data of the chain**: a source observable, two release generators, two detector
observables, the profiles, the two windows and the two strengths. -/
structure ReleaseChain (N : ℕ) where
  /-- The source observable, which drives pointer `A`. -/
  B₀ : Matrix (Fin (N + 1)) (Fin (N + 1)) ℂ
  /-- The generator of the first carrier, released by `A`'s record. -/
  C₁ : Matrix (Fin (N + 1)) (Fin (N + 1)) ℂ
  /-- The generator of the second carrier, released by `B`'s record. -/
  C₂ : Matrix (Fin (N + 1)) (Fin (N + 1)) ℂ
  /-- The observable that drives pointer `B`. -/
  GB : Matrix (Fin (N + 1)) (Fin (N + 1)) ℂ
  /-- The observable that drives pointer `C`. -/
  GC : Matrix (Fin (N + 1)) (Fin (N + 1)) ℂ
  /-- The profile of pointer `A`. -/
  f : ℝ → ℝ
  /-- The profile of the pointers `B` and `C`. -/
  g : ℝ → ℝ
  /-- The first release window, of `A`'s moving angle. -/
  b : ℝ → ℝ
  /-- The second release window, of `B`'s moving angle. -/
  w : ℝ → ℝ
  /-- The strength of the first release. -/
  c₁ : ℝ
  /-- The strength of the second release. -/
  c₂ : ℝ
  hf : Function.Periodic f 1
  hcf : ContDiff ℝ ∞ f
  hg : Function.Periodic g 1
  hcg : ContDiff ℝ ∞ g
  hb : Function.Periodic b 1
  hcb : ContDiff ℝ ∞ b
  hw : Function.Periodic w 1
  hcw : ContDiff ℝ ∞ w
  hB₀ : B₀.IsHermitian
  hC₁ : C₁.IsHermitian
  hC₂ : C₂.IsHermitian
  hGB : GB.IsHermitian
  hGC : GC.IsHermitian
  hB₀C₁ : B₀ * C₁ = C₁ * B₀
  hB₀C₂ : B₀ * C₂ = C₂ * B₀
  hC₁C₂ : C₁ * C₂ = C₂ * C₁
  /-- The second release does not disturb what `B` reads. -/
  hGBC₂ : GB * C₂ = C₂ * GB
  /-- The first release does not disturb what `C` reads. -/
  hGCC₁ : GC * C₁ = C₁ * GC
  /-- The first window vanishes off the displaying arc. -/
  b_supp : ∀ θ : KTorus, θ ∉ displayArc → hb.lift θ.1 = 0
  /-- The second window vanishes off the displaying arc. -/
  w_supp : ∀ θ : KTorus, θ ∉ displayArc → hw.lift θ.1 = 0

namespace ReleaseChain

variable {N : ℕ} (P : ReleaseChain N)

/-- The carrier with pointer `A` and the first release. -/
def energy0 : Tower N 0 → ℝ :=
  coupledEnergy (0 : Matrix (Fin (N + 1)) (Fin (N + 1)) ℂ) P.B₀ P.hf + P.c₁ • controlObs P.C₁ P.hb

theorem contMDiff_energy0 : ContMDiff 𝓘(ℝ, TModel N 0) 𝓘(ℝ, ℝ) ∞ P.energy0 :=
  contMDiff_add_const_smul (contMDiff_coupledEnergy 0 P.B₀ P.hf P.hcf)
    (contMDiff_controlObs P.C₁ P.hb P.hcb) P.c₁

/-- With pointer `B`, driven by `G_B` and releasing `C₂` through the window of its own moving
angle. -/
def energy1 : Tower N 1 → ℝ :=
  releaseStepEnergy P.energy0 (carrierEnergy P.GB 0) (carrierEnergy P.C₂ 0) P.hg P.hw P.c₂

theorem contMDiff_energy1 : ContMDiff 𝓘(ℝ, TModel N 1) 𝓘(ℝ, ℝ) ∞ P.energy1 :=
  contMDiff_releaseStepEnergy P.contMDiff_energy0 (contMDiff_carrierEnergy P.GB 0)
    (contMDiff_carrierEnergy P.C₂ 0) P.hg P.hcg P.hw P.hcw P.c₂

/-- **The energy of the chain**: with pointer `C`, driven by `G_C`. -/
def energy2 : Tower N 2 → ℝ := stepEnergy P.energy1 (carrierEnergy P.GC 1) P.hg

theorem contMDiff_energy2 : ContMDiff 𝓘(ℝ, TModel N 2) 𝓘(ℝ, ℝ) ∞ P.energy2 :=
  contMDiff_stepEnergy P.contMDiff_energy1 (contMDiff_carrierEnergy P.GC 1) P.hg P.hcg

/-- **The flow of the chain.** -/
def flow (t : ℝ) : Tower N 2 → Tower N 2 :=
  (towerForm_isSymplectic N 2).hamiltonianFlow P.contMDiff_energy2 t

/-! ### The run's quantities -/

/-- Pointer `A`'s moving angle. -/
def angle (x : CPN (N + 1)) (a₀ : ℝ) (φ : AddCircle (1 : ℝ)) (u : ℝ) : ℝ :=
  a₀ + P.hf.deriv_periodic.lift φ * (u * schrodingerHamiltonian P.B₀ x)

/-- The first carrier's clock. -/
def clock1 (x : CPN (N + 1)) (a₀ : ℝ) (φ : AddCircle (1 : ℝ)) (t : ℝ) : ℝ :=
  P.c₁ * ∫ u in (0 : ℝ)..t, P.b (P.angle x a₀ φ u)

/-- What `B` reads: `G_B` on the first carrier's released state. -/
def rateB (x : CPN (N + 1)) (a₀ : ℝ) (φ : AddCircle (1 : ℝ)) (u : ℝ) : ℝ :=
  schrodingerHamiltonian P.GB (Matrix.schrodingerUnitary P.hC₁ (P.clock1 x a₀ φ u) • x)

/-- Pointer `B`'s moving angle, as a real number. -/
def turnB (x : CPN (N + 1)) (a₀ : ℝ) (φ : AddCircle (1 : ℝ)) (β₀ ζ : ℝ) (t : ℝ) : ℝ :=
  β₀ + ζ * ∫ u in (0 : ℝ)..t, P.rateB x a₀ φ u

/-- **The second carrier's clock**: `c₂ ∫ w(B's angle)`. -/
def clock2 (x : CPN (N + 1)) (a₀ : ℝ) (φ : AddCircle (1 : ℝ)) (β₀ ζ : ℝ) (t : ℝ) : ℝ :=
  P.c₂ * ∫ u in (0 : ℝ)..t, P.w (P.turnB x a₀ φ β₀ ζ u)

/-- The carrier's ray: turned by `C₁` for the first clock and by `C₂` for the second. -/
def ray (x : CPN (N + 1)) (a₀ : ℝ) (φ : AddCircle (1 : ℝ)) (β₀ ζ : ℝ) (t : ℝ) : CPN (N + 1) :=
  (Matrix.schrodingerUnitary P.hC₁ (P.clock1 x a₀ φ t)
    * Matrix.schrodingerUnitary P.hC₂ (P.clock2 x a₀ φ β₀ ζ t)) • x

/-- Pointer `C`'s displacement. -/
def shiftC (x : CPN (N + 1)) (a₀ : ℝ) (φ : AddCircle (1 : ℝ)) (β₀ ζ ζC : ℝ) (t : ℝ) : ℝ :=
  ζC * ∫ u in (0 : ℝ)..t, schrodingerHamiltonian P.GC (P.ray x a₀ φ β₀ ζ u)

theorem continuous_angle (x : CPN (N + 1)) (a₀ : ℝ) (φ : AddCircle (1 : ℝ)) :
    Continuous (P.angle x a₀ φ) := by
  unfold angle
  fun_prop

theorem continuous_clock1 (x : CPN (N + 1)) (a₀ : ℝ) (φ : AddCircle (1 : ℝ)) :
    Continuous (P.clock1 x a₀ φ) :=
  continuous_const.mul
    (continuous_primitive_zero (P.hcb.continuous.comp (P.continuous_angle x a₀ φ)))

theorem continuous_rateB (x : CPN (N + 1)) (a₀ : ℝ) (φ : AddCircle (1 : ℝ)) :
    Continuous (P.rateB x a₀ φ) :=
  (continuous_schrodingerHamiltonian P.GB).comp
    (((continuous_schrodingerUnitary P.hC₁).comp (P.continuous_clock1 x a₀ φ)).smul
      continuous_const)

theorem continuous_turnB (x : CPN (N + 1)) (a₀ : ℝ) (φ : AddCircle (1 : ℝ)) (β₀ ζ : ℝ) :
    Continuous (P.turnB x a₀ φ β₀ ζ) :=
  continuous_const.add
    (continuous_const.mul (continuous_primitive_zero (P.continuous_rateB x a₀ φ)))

theorem continuous_clock2 (x : CPN (N + 1)) (a₀ : ℝ) (φ : AddCircle (1 : ℝ)) (β₀ ζ : ℝ) :
    Continuous (P.clock2 x a₀ φ β₀ ζ) :=
  continuous_const.mul
    (continuous_primitive_zero (P.hcw.continuous.comp (P.continuous_turnB x a₀ φ β₀ ζ)))

theorem hasDerivAt_angle (x : CPN (N + 1)) (a₀ : ℝ) (φ : AddCircle (1 : ℝ)) (t : ℝ) :
    HasDerivAt (P.angle x a₀ φ)
      (P.hf.deriv_periodic.lift φ * schrodingerHamiltonian P.B₀ x) t := by
  have h := (((hasDerivAt_id t).mul_const (schrodingerHamiltonian P.B₀ x)).const_mul
    (P.hf.deriv_periodic.lift φ)).const_add a₀
  rw [one_mul] at h
  exact h

theorem hasDerivAt_clock1 (x : CPN (N + 1)) (a₀ : ℝ) (φ : AddCircle (1 : ℝ)) (t : ℝ) :
    HasDerivAt (P.clock1 x a₀ φ) (P.c₁ * P.b (P.angle x a₀ φ t)) t :=
  (hasDerivAt_primitive_zero (P.hcb.continuous.comp (P.continuous_angle x a₀ φ)) t).const_mul _

theorem hasDerivAt_turnB (x : CPN (N + 1)) (a₀ : ℝ) (φ : AddCircle (1 : ℝ)) (β₀ ζ : ℝ) (t : ℝ) :
    HasDerivAt (P.turnB x a₀ φ β₀ ζ) (ζ * P.rateB x a₀ φ t) t :=
  ((hasDerivAt_primitive_zero (P.continuous_rateB x a₀ φ) t).const_mul ζ).const_add β₀

theorem hasDerivAt_clock2 (x : CPN (N + 1)) (a₀ : ℝ) (φ : AddCircle (1 : ℝ)) (β₀ ζ : ℝ) (t : ℝ) :
    HasDerivAt (P.clock2 x a₀ φ β₀ ζ) (P.c₂ * P.w (P.turnB x a₀ φ β₀ ζ t)) t :=
  (hasDerivAt_primitive_zero (P.hcw.continuous.comp (P.continuous_turnB x a₀ φ β₀ ζ))
    t).const_mul _

theorem angle_zero (x : CPN (N + 1)) (a₀ : ℝ) (φ : AddCircle (1 : ℝ)) : P.angle x a₀ φ 0 = a₀ := by
  simp [angle]

theorem turnB_zero (x : CPN (N + 1)) (a₀ : ℝ) (φ : AddCircle (1 : ℝ)) (β₀ ζ : ℝ) :
    P.turnB x a₀ φ β₀ ζ 0 = β₀ := by
  simp [turnB]

theorem ray_zero (x : CPN (N + 1)) (a₀ : ℝ) (φ : AddCircle (1 : ℝ)) (β₀ ζ : ℝ) :
    P.ray x a₀ φ β₀ ζ 0 = x := by
  have e1 : P.clock1 x a₀ φ 0 = 0 := by simp [clock1]
  have e2 : P.clock2 x a₀ φ β₀ ζ 0 = 0 := by simp [clock2]
  unfold ray
  rw [e1, e2, schrodingerUnitary_zero_val', schrodingerUnitary_zero_val', one_mul, one_smul]

/-- The field of an observable of the carrier alone, on the arena. -/
def carrierField (C : Matrix (Fin (N + 1)) (Fin (N + 1)) ℂ) (p : KSigma (N + 1)) :
    TangentSpace 𝓘(ℝ, ArenaModel N) p :=
  ((schrodingerField C p.1, (0 : ℝ × ℝ)) : TangentSpace 𝓘(ℝ, ArenaModel N) p)

/-- The field of the carrier with pointer `A` and the first release. -/
def baseField (p : KSigma (N + 1)) : TangentSpace 𝓘(ℝ, ArenaModel N) p :=
  coupledField 0 P.B₀ P.hf p + P.c₁ • releaseField P.C₁ P.hb p

set_option maxHeartbeats 1600000 in
/-- ★★ **The carrier with pointer `A` moves by its own energy plus the second release.** -/
theorem hasMFDerivAt_base {x : CPN (N + 1)} (a₀ : ℝ) {φ : AddCircle (1 : ℝ)}
    (hφ : P.hf.lift φ = 0) (β₀ ζ : ℝ) (hx₁ : schrodingerHamiltonian P.C₁ x = 0) (t : ℝ) :
    HasMFDerivAt 𝓘(ℝ, ℝ) 𝓘(ℝ, ArenaModel N)
      (fun s : ℝ => ((P.ray x a₀ φ β₀ ζ s,
        (((P.angle x a₀ φ s : ℝ) : AddCircle (1 : ℝ)), φ)) : KSigma (N + 1))) t
      ((1 : ℝ →L[ℝ] ℝ).smulRight
        (P.baseField ((P.ray x a₀ φ β₀ ζ t,
              (((P.angle x a₀ φ t : ℝ) : AddCircle (1 : ℝ)), φ)) : KSigma (N + 1))
          + (P.c₂ * P.w (P.turnB x a₀ φ β₀ ζ t))
            • carrierField P.C₂ ((P.ray x a₀ φ β₀ ζ t,
              (((P.angle x a₀ φ t : ℝ) : AddCircle (1 : ℝ)), φ)) : KSigma (N + 1)))) := by
  have hκ₁ := P.hasDerivAt_clock1 x a₀ φ t
  have hκ₂ := P.hasDerivAt_clock2 x a₀ φ β₀ ζ t
  have hWc : Continuous fun s : ℝ => Matrix.schrodingerUnitary P.hC₁ (P.clock1 x a₀ φ s)
      * Matrix.schrodingerUnitary P.hC₂ (P.clock2 x a₀ φ β₀ ζ s) :=
    ((continuous_schrodingerUnitary P.hC₁).comp (P.continuous_clock1 x a₀ φ)).mul
      ((continuous_schrodingerUnitary P.hC₂).comp (P.continuous_clock2 x a₀ φ β₀ ζ))
  have hray := hasMFDerivAt_unitaryCurve_smul hWc
    (hasDerivAt_two_clocks P.hC₁ P.hC₂ P.hC₁C₂.symm hκ₁ hκ₂) x
  have h0 : (0 : Matrix (Fin (N + 1)) (Fin (N + 1)) ℂ).IsHermitian := Matrix.isHermitian_zero
  rw [schrodingerField_add_real_smul (isHermitian_add_real_smul h0 P.hC₁ _) P.hC₂,
    schrodingerField_add_real_smul h0 P.hC₁, schrodingerField_zero_matrix, zero_add] at hray
  have hθ₁ : HasMFDerivAt 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ)
      (fun u : ℝ => ((P.angle x a₀ φ u : ℝ) : AddCircle (1 : ℝ))) t
      ((1 : ℝ →L[ℝ] ℝ).smulRight
        (P.hf.deriv_periodic.lift φ * schrodingerHamiltonian P.B₀ x)) :=
    AddCircle.hasMFDerivAt_coe_comp (P.hasDerivAt_angle x a₀ φ t)
  have hθ₂ : HasMFDerivAt 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ) (fun _ : ℝ => φ) t
      (0 : TangentSpace 𝓘(ℝ, ℝ) t →L[ℝ] TangentSpace 𝓘(ℝ, ℝ) φ) :=
    hasMFDerivAt_const φ t
  have hB := schrodingerHamiltonian_two_smul_of_commute P.hB₀ P.hC₁ P.hC₂ P.hB₀C₁ P.hB₀C₂
    (P.clock1 x a₀ φ t) (P.clock2 x a₀ φ β₀ ζ t) x
  have hC := (schrodingerHamiltonian_two_smul_of_commute P.hC₁ P.hC₁ P.hC₂ rfl P.hC₁C₂
    (P.clock1 x a₀ φ t) (P.clock2 x a₀ φ β₀ ζ t) x).trans hx₁
  have h := hray.prodMk_self (hθ₁.prodMk_self hθ₂)
  refine h.congr_deriv ?_
  refine ContinuousLinearMap.ext fun r => Prod.ext ?_ (Prod.ext ?_ ?_)
  · show ((1 : ℝ →L[ℝ] ℝ) r) • ((P.c₁ * P.b (P.angle x a₀ φ t))
          • schrodingerField P.C₁ (P.ray x a₀ φ β₀ ζ t)
        + (P.c₂ * P.w (P.turnB x a₀ φ β₀ ζ t)) • schrodingerField P.C₂ (P.ray x a₀ φ β₀ ζ t))
      = ((1 : ℝ →L[ℝ] ℝ) r) • (((schrodingerField 0 (P.ray x a₀ φ β₀ ζ t)
            + P.hf.lift φ • schrodingerField P.B₀ (P.ray x a₀ φ β₀ ζ t))
          + P.c₁ • (P.hb.lift ((P.angle x a₀ φ t : ℝ) : AddCircle (1 : ℝ))
            • schrodingerField P.C₁ (P.ray x a₀ φ β₀ ζ t)))
        + (P.c₂ * P.w (P.turnB x a₀ φ β₀ ζ t)) • schrodingerField P.C₂ (P.ray x a₀ φ β₀ ζ t))
    rw [hφ, zero_smul, add_zero, schrodingerField_zero_matrix, zero_add, P.hb.lift_coe, smul_smul]
  · show ((1 : ℝ →L[ℝ] ℝ) r) • (P.hf.deriv_periodic.lift φ * schrodingerHamiltonian P.B₀ x)
      = ((1 : ℝ →L[ℝ] ℝ) r) • ((schrodingerHamiltonian P.B₀ (P.ray x a₀ φ β₀ ζ t)
            * P.hf.deriv_periodic.lift φ + P.c₁ • (0 : ℝ))
          + (P.c₂ * P.w (P.turnB x a₀ φ β₀ ζ t)) • (0 : ℝ))
    rw [show schrodingerHamiltonian P.B₀ (P.ray x a₀ φ β₀ ζ t)
      = schrodingerHamiltonian P.B₀ x from hB, smul_zero, add_zero, smul_zero, add_zero, mul_comm]
  · show (0 : ℝ) = ((1 : ℝ →L[ℝ] ℝ) r) • (((0 : ℝ) + P.c₁
          • -(schrodingerHamiltonian P.C₁ (P.ray x a₀ φ β₀ ζ t)
            * P.hb.deriv_periodic.lift ((P.angle x a₀ φ t : ℝ) : AddCircle (1 : ℝ))))
        + (P.c₂ * P.w (P.turnB x a₀ φ β₀ ζ t)) • (0 : ℝ))
    rw [show schrodingerHamiltonian P.C₁ (P.ray x a₀ φ β₀ ζ t) = 0 from hC, zero_mul, neg_zero,
      smul_zero, add_zero, smul_zero, add_zero, smul_zero]

/-- The carrier with `A` and `B`, in closed form, on the fibres where the profiles of `A` and
`B` vanish, from a carrier on which both release generators read `0`. -/
theorem flow1 {x : CPN (N + 1)} (a₀ : ℝ) {φ : AddCircle (1 : ℝ)} (β₀ : ℝ)
    {β₂ : AddCircle (1 : ℝ)} (hφ : P.hf.lift φ = 0) (hβ : P.hg.lift β₂ = 0)
    (hx₁ : schrodingerHamiltonian P.C₁ x = 0) (hx₂ : schrodingerHamiltonian P.C₂ x = 0) (t : ℝ) :
    (towerForm_isSymplectic N 1).hamiltonianFlow P.contMDiff_energy1 t
        ((((x, ((a₀ : AddCircle (1 : ℝ)), φ)) : KSigma (N + 1)),
          ((β₀ : AddCircle (1 : ℝ)), β₂)) : Tower N 0 × KTorus)
      = ((((P.ray x a₀ φ β₀ (P.hg.deriv_periodic.lift β₂) t,
            (((P.angle x a₀ φ t : ℝ) : AddCircle (1 : ℝ)), φ)) : KSigma (N + 1)),
          (((P.turnB x a₀ φ β₀ (P.hg.deriv_periodic.lift β₂) t : ℝ) : AddCircle (1 : ℝ)), β₂)) :
          Tower N 0 × KTorus) := by
  have h0 : (0 : Matrix (Fin (N + 1)) (Fin (N + 1)) ℂ).IsHermitian := Matrix.isHermitian_zero
  have hXH : IsHamiltonianVectorField (fun p => arenaForm N p) P.baseField P.energy0 :=
    isHamiltonianVectorField_released h0 P.hB₀ P.hC₁ P.hf P.hb P.hcf P.hcb P.c₁
  have hXG : IsHamiltonianVectorField (fun p => arenaForm N p) (carrierField P.GB)
      (carrierEnergy P.GB 0) :=
    isHamiltonianVectorField_sectorEnergy (contMDiff_schrodingerHamiltonian P.GB)
      (schrodingerField_isHamiltonianVectorField P.hGB)
  have hXK : IsHamiltonianVectorField (fun p => arenaForm N p) (carrierField P.C₂)
      (carrierEnergy P.C₂ 0) :=
    isHamiltonianVectorField_sectorEnergy (contMDiff_schrodingerHamiltonian P.C₂)
      (schrodingerField_isHamiltonianVectorField P.hC₂)
  have h := hamiltonianFlow_releaseStep (arenaForm_isSymplectic N) P.contMDiff_energy0
    (contMDiff_carrierEnergy P.GB 0) (contMDiff_carrierEnergy P.C₂ 0) hXH hXG hXK P.hg P.hcg
    P.hw P.hcw P.c₂
    (σ := fun s : ℝ => ((P.ray x a₀ φ β₀ (P.hg.deriv_periodic.lift β₂) s,
      (((P.angle x a₀ φ s : ℝ) : AddCircle (1 : ℝ)), φ)) : KSigma (N + 1)))
    (θ := P.turnB x a₀ φ β₀ (P.hg.deriv_periodic.lift β₂)) hβ
    (fun s => P.hasMFDerivAt_base a₀ hφ β₀ _ hx₁ s)
    (fun s => by
      show HasDerivAt _ (schrodingerHamiltonian P.GB
        (P.ray x a₀ φ β₀ (P.hg.deriv_periodic.lift β₂) s) * P.hg.deriv_periodic.lift β₂) s
      rw [show schrodingerHamiltonian P.GB (P.ray x a₀ φ β₀ (P.hg.deriv_periodic.lift β₂) s)
        = P.rateB x a₀ φ s from schrodingerHamiltonian_mul_smul_of_commute P.hC₁ P.hGB P.hC₂
          P.hC₁C₂.symm P.hGBC₂ _ _ x, mul_comm]
      exact P.hasDerivAt_turnB x a₀ φ β₀ _ s)
    (fun s => (schrodingerHamiltonian_two_smul_of_commute P.hC₂ P.hC₁ P.hC₂ P.hC₁C₂.symm rfl
      _ _ x).trans hx₂) t
  simp only [P.ray_zero, P.angle_zero, P.turnB_zero] at h
  exact h

/-- **A start of the chain's arena**: a carrier and the three pointers. -/
def chainStart (x : CPN (N + 1)) (θA θB θC : KTorus) : Tower N 2 :=
  let s0 : Tower N 0 := ((x, θA) : KSigma (N + 1))
  let s1 : Tower N 1 := ((s0, θB) : Tower N 0 × KTorus)
  ((s1, θC) : Tower N 1 × KTorus)

theorem shiftC_eq (x : CPN (N + 1)) (a₀ : ℝ) (φ : AddCircle (1 : ℝ)) (β₀ ζ ζC : ℝ) (t : ℝ) :
    P.shiftC x a₀ φ β₀ ζ ζC t
      = ζC * ∫ u in (0 : ℝ)..t, schrodingerHamiltonian P.GC (P.ray x a₀ φ β₀ ζ u) := rfl

set_option maxHeartbeats 1600000 in
/-- ★★★ **The run of the chain in closed form**, on the fibres where the three profiles
vanish, from a carrier on which both release generators read `0`. -/
theorem flow_start {x : CPN (N + 1)} (a₀ : ℝ) {φ : AddCircle (1 : ℝ)} (β₀ : ℝ)
    {β₂ : AddCircle (1 : ℝ)} {θC : KTorus} (hφ : P.hf.lift φ = 0) (hβ : P.hg.lift β₂ = 0)
    (hC : P.hg.lift θC.2 = 0) (hx₁ : schrodingerHamiltonian P.C₁ x = 0)
    (hx₂ : schrodingerHamiltonian P.C₂ x = 0) (t : ℝ) :
    P.flow t (chainStart x ((a₀ : AddCircle (1 : ℝ)), φ) ((β₀ : AddCircle (1 : ℝ)), β₂) θC)
      = chainStart (P.ray x a₀ φ β₀ (P.hg.deriv_periodic.lift β₂) t)
          (((P.angle x a₀ φ t : ℝ) : AddCircle (1 : ℝ)), φ)
          (((P.turnB x a₀ φ β₀ (P.hg.deriv_periodic.lift β₂) t : ℝ) : AddCircle (1 : ℝ)), β₂)
          (pshift (P.shiftC x a₀ φ β₀ (P.hg.deriv_periodic.lift β₂)
            (P.hg.deriv_periodic.lift θC.2) t) θC) := by
  have e1 := P.flow1 a₀ β₀ hφ hβ hx₁ hx₂
  refine (hamiltonianFlow_stepEnergy_of_lift_eq_zero (towerForm_isSymplectic N 1)
    P.contMDiff_energy1 (contMDiff_carrierEnergy P.GC 1) P.hg P.hcg t
    ((((x, ((a₀ : AddCircle (1 : ℝ)), φ)) : KSigma (N + 1)),
      ((β₀ : AddCircle (1 : ℝ)), β₂)) : Tower N 0 × KTorus) hC).trans ?_
  have hint : (∫ v in (0 : ℝ)..t, carrierEnergy P.GC 1
      ((towerForm_isSymplectic N 1).hamiltonianFlow P.contMDiff_energy1 v
        ((((x, ((a₀ : AddCircle (1 : ℝ)), φ)) : KSigma (N + 1)),
          ((β₀ : AddCircle (1 : ℝ)), β₂)) : Tower N 0 × KTorus)))
      = ∫ v in (0 : ℝ)..t, schrodingerHamiltonian P.GC
        (P.ray x a₀ φ β₀ (P.hg.deriv_periodic.lift β₂) v) :=
    intervalIntegral.integral_congr fun v _ =>
      (congrArg (carrierEnergy P.GC 1) (e1 v)).trans (carrierEnergy_one_mk P.GC _ _ _)
  rw [P.shiftC_eq]
  exact step_pair_eq (e1 t) hint

/-! ### The arena as a dynamics with a readout -/

/-- **The chain's arena as a `ConstraintDynamics`**, with the tower's symplectic volume. -/
def dynamics : ConstraintDynamics (Tower N 2) where
  muL := ⟨towerVolume N 2, inferInstance⟩
  flow := P.flow
  measurable_flow t :=
    ((towerForm_isSymplectic N 2).continuous_hamiltonianFlow P.contMDiff_energy2 t).measurable
  flow_zero x :=
    integralFlow_zero ((towerForm_isSymplectic N 2).contMDiff_hamiltonianVectorField_tangent
      P.contMDiff_energy2) x
  flow_add s t x :=
    integralFlow_add ((towerForm_isSymplectic N 2).contMDiff_hamiltonianVectorField_tangent
      P.contMDiff_energy2) s t x
  flow_preserves t := measurePreserving_tower_hamiltonianFlow P.contMDiff_energy2 t

/-- **The tick readout of the three pointers**: `0` is `A`, `1` is `B`, `2` is `C`. -/
def readout : TickReadout P.dynamics (Fin 3) where
  rest j := {z | towerPointers N 2 z j ∈ readyArc 2}
  disp j := {z | towerPointers N 2 z j ∈ displayArc}
  continuous_flow :=
    continuous_integralFlow ((towerForm_isSymplectic N 2).contMDiff_hamiltonianVectorField_tangent
      P.contMDiff_energy2)
  rest_sigmaClosed j := isSigmaClosed_readyArc.preimage (continuous_towerPointers N 2 j)
  disp_sigmaClosed j := isSigmaClosed_displayArc.preimage (continuous_towerPointers N 2 j)
  disjoint _ := readyArc_disjoint_displayArc.preimage _

theorem separated_readout : P.readout.Separated := fun j =>
  (disjoint_readyArc_closure_displayArc.preimage fun z : Tower N 2 =>
    towerPointers N 2 z j).mono_right
      ((continuous_towerPointers N 2 j).closure_preimage_subset displayArc)

theorem towerPointers_chainStart_zero (x : CPN (N + 1)) (θA θB θC : KTorus) :
    towerPointers N 2 (chainStart x θA θB θC) 0 = θA := rfl

theorem towerPointers_chainStart_one (x : CPN (N + 1)) (θA θB θC : KTorus) :
    towerPointers N 2 (chainStart x θA θB θC) 1 = θB := rfl

theorem towerPointers_chainStart_two (x : CPN (N + 1)) (θA θB θC : KTorus) :
    towerPointers N 2 (chainStart x θA θB θC) 2 = θC := rfl

/-! ### While a window is shut -/

theorem clock1_eq_zero {x : CPN (N + 1)} {a₀ : ℝ} {φ : AddCircle (1 : ℝ)} {t : ℝ} (ht : 0 ≤ t)
    (h : ∀ u, 0 ≤ u → u < t → P.b (P.angle x a₀ φ u) = 0) : P.clock1 x a₀ φ t = 0 := by
  unfold clock1
  rw [intervalIntegral_eq_zero_of_Ico ht h, mul_zero]

/-- ★★ While `A`'s window is shut, `B` does not move. -/
theorem turnB_eq_of_shut {x : CPN (N + 1)} {a₀ : ℝ} {φ : AddCircle (1 : ℝ)} (β₀ ζ : ℝ) {t : ℝ}
    (ht : 0 ≤ t) (hG : schrodingerHamiltonian P.GB x = 0)
    (h : ∀ u, 0 ≤ u → u < t → P.b (P.angle x a₀ φ u) = 0) : P.turnB x a₀ φ β₀ ζ t = β₀ := by
  have hz : ∀ u, 0 ≤ u → u < t → P.rateB x a₀ φ u = 0 := fun u h0 hu => by
    unfold rateB
    rw [P.clock1_eq_zero h0 fun v hv0 hvu => h v hv0 (hvu.trans hu), schrodingerUnitary_zero_smul]
    exact hG
  unfold turnB
  rw [intervalIntegral_eq_zero_of_Ico ht hz, mul_zero, add_zero]

theorem clock2_eq_zero {x : CPN (N + 1)} {a₀ : ℝ} {φ : AddCircle (1 : ℝ)} {β₀ ζ : ℝ} {t : ℝ}
    (ht : 0 ≤ t) (h : ∀ u, 0 ≤ u → u < t → P.w (P.turnB x a₀ φ β₀ ζ u) = 0) :
    P.clock2 x a₀ φ β₀ ζ t = 0 := by
  unfold clock2
  rw [intervalIntegral_eq_zero_of_Ico ht h, mul_zero]

/-- ★★ While `B`'s window is shut, `C` does not move. -/
theorem shiftC_eq_zero {x : CPN (N + 1)} {a₀ : ℝ} {φ : AddCircle (1 : ℝ)} {β₀ ζ : ℝ} (ζC : ℝ)
    {t : ℝ} (ht : 0 ≤ t) (hG : schrodingerHamiltonian P.GC x = 0)
    (h : ∀ u, 0 ≤ u → u < t → P.w (P.turnB x a₀ φ β₀ ζ u) = 0) :
    P.shiftC x a₀ φ β₀ ζ ζC t = 0 := by
  have hz : ∀ u, 0 ≤ u → u < t → schrodingerHamiltonian P.GC (P.ray x a₀ φ β₀ ζ u) = 0 :=
    fun u h0 hu => by
      unfold ray
      rw [P.clock2_eq_zero h0 fun v hv0 hvu => h v hv0 (hvu.trans hu),
        schrodingerUnitary_zero_val', mul_one,
        schrodingerHamiltonian_smul_of_commute P.hGC P.hC₁ P.hGCC₁]
      exact hG
  rw [P.shiftC_eq, intervalIntegral_eq_zero_of_Ico ht hz, mul_zero]

/-! ### The starts, and what is held by what -/

/-- **The starts**: the three profiles vanish; both release generators and both detector
observables read `0` on the carrier; `B` and `C` rest. -/
def starts : Set (Tower N 2) :=
  {z | ∃ (x : CPN (N + 1)) (a₀ : ℝ) (φ : AddCircle (1 : ℝ)) (β₀ : ℝ) (β₂ : AddCircle (1 : ℝ))
      (θC : KTorus),
    z = chainStart x ((a₀ : AddCircle (1 : ℝ)), φ) ((β₀ : AddCircle (1 : ℝ)), β₂) θC
      ∧ P.hf.lift φ = 0 ∧ P.hg.lift β₂ = 0 ∧ P.hg.lift θC.2 = 0
      ∧ schrodingerHamiltonian P.C₁ x = 0 ∧ schrodingerHamiltonian P.C₂ x = 0
      ∧ schrodingerHamiltonian P.GB x = 0 ∧ schrodingerHamiltonian P.GC x = 0
      ∧ (((β₀ : AddCircle (1 : ℝ)), β₂) : KTorus) ∈ readyArc 2 ∧ θC ∈ readyArc 2}

/-- ★★★ **`B` is held by `A`.** -/
theorem heldBy_A_B : P.readout.HeldBy P.starts 0 1 := by
  rintro z ⟨x, a₀, φ, β₀, β₂, θC, rfl, hφ, hβ, hC, hx₁, hx₂, hGB, -, rB, -⟩ t ht hpre
  show towerPointers N 2 (P.flow t (chainStart x ((a₀ : AddCircle (1 : ℝ)), φ)
    ((β₀ : AddCircle (1 : ℝ)), β₂) θC)) 1 ∈ readyArc 2
  have hb0 : ∀ u, 0 ≤ u → u < t → P.b (P.angle x a₀ φ u) = 0 := fun u h0 hu => by
    have hnd : ((((P.angle x a₀ φ u : ℝ) : AddCircle (1 : ℝ)), φ) : KTorus) ∉ displayArc :=
      fun hmem => hpre u h0 hu (by
        show towerPointers N 2 (P.flow u (chainStart x ((a₀ : AddCircle (1 : ℝ)), φ)
          ((β₀ : AddCircle (1 : ℝ)), β₂) θC)) 0 ∈ displayArc
        rw [P.flow_start a₀ β₀ hφ hβ hC hx₁ hx₂ u, towerPointers_chainStart_zero]
        exact hmem)
    have h := P.b_supp _ hnd
    rwa [P.hb.lift_coe] at h
  rw [P.flow_start a₀ β₀ hφ hβ hC hx₁ hx₂ t, towerPointers_chainStart_one,
    P.turnB_eq_of_shut β₀ _ ht hGB hb0]
  exact rB

/-- ★★★ **`C` is held by `B`**: the second carrier is not released while `B` has not
displayed. -/
theorem heldBy_B_C : P.readout.HeldBy P.starts 1 2 := by
  rintro z ⟨x, a₀, φ, β₀, β₂, θC, rfl, hφ, hβ, hC, hx₁, hx₂, -, hGC, -, rC⟩ t ht hpre
  show towerPointers N 2 (P.flow t (chainStart x ((a₀ : AddCircle (1 : ℝ)), φ)
    ((β₀ : AddCircle (1 : ℝ)), β₂) θC)) 2 ∈ readyArc 2
  have hw0 : ∀ u, 0 ≤ u → u < t →
      P.w (P.turnB x a₀ φ β₀ (P.hg.deriv_periodic.lift β₂) u) = 0 := fun u h0 hu => by
    have hnd : ((((P.turnB x a₀ φ β₀ (P.hg.deriv_periodic.lift β₂) u : ℝ) : AddCircle (1 : ℝ)),
        β₂) : KTorus) ∉ displayArc :=
      fun hmem => hpre u h0 hu (by
        show towerPointers N 2 (P.flow u (chainStart x ((a₀ : AddCircle (1 : ℝ)), φ)
          ((β₀ : AddCircle (1 : ℝ)), β₂) θC)) 1 ∈ displayArc
        rw [P.flow_start a₀ β₀ hφ hβ hC hx₁ hx₂ u, towerPointers_chainStart_one]
        exact hmem)
    have h := P.w_supp _ hnd
    rwa [P.hw.lift_coe] at h
  rw [P.flow_start a₀ β₀ hφ hβ hC hx₁ hx₂ t, towerPointers_chainStart_two,
    P.shiftC_eq_zero _ ht hGC hw0, pshift_zero]
  exact rC

/-- ★★★ **The order of the chain's events**, from every start of `starts`: if `C` displays at
`t` then `B` displayed strictly before `t`, and if `B` displays at `t` then `A` displayed
strictly before `t`; if `C` ever displays the first displays are in the strict order
`A < B < C`; a start from which `A` has not displayed by `t` is one from which neither `B` nor
`C` has, and one from which `B` has not is one from which `C` has not. -/
theorem chain_order {z : Tower N 2} (hz : z ∈ P.starts) :
    (∀ t, 0 ≤ t → P.dynamics.flow t z ∈ P.readout.disp 2 →
        ∃ u, 0 ≤ u ∧ u < t ∧ P.dynamics.flow u z ∈ P.readout.disp 1)
      ∧ (∀ t, 0 ≤ t → P.dynamics.flow t z ∈ P.readout.disp 1 →
        ∃ u, 0 ≤ u ∧ u < t ∧ P.dynamics.flow u z ∈ P.readout.disp 0)
      ∧ ((∃ t, 0 ≤ t ∧ P.dynamics.flow t z ∈ P.readout.disp 2) →
        P.readout.firstDisplay 0 z < P.readout.firstDisplay 1 z
          ∧ P.readout.firstDisplay 1 z < P.readout.firstDisplay 2 z)
      ∧ (∀ t, ¬ P.readout.Displayed 0 z t →
        ¬ P.readout.Displayed 1 z t ∧ ¬ P.readout.Displayed 2 z t)
      ∧ ∀ t, ¬ P.readout.Displayed 1 z t → ¬ P.readout.Displayed 2 z t := by
  refine ⟨fun t ht hd => P.heldBy_B_C.exists_earlier hz ht hd,
    fun t ht hd => P.heldBy_A_B.exists_earlier hz ht hd, fun hC => ?_,
    fun t hA => ⟨P.heldBy_A_B.removal hz hA, (P.heldBy_A_B.trans P.heldBy_B_C).removal hz hA⟩,
    fun t hB => P.heldBy_B_C.removal hz hB⟩
  obtain ⟨t, ht, hd⟩ := hC
  obtain ⟨u, hu0, -, hub⟩ := P.heldBy_B_C.exists_earlier hz ht hd
  exact ⟨P.heldBy_A_B.firstDisplay_lt P.separated_readout hz ⟨u, hu0, hub⟩,
    P.heldBy_B_C.firstDisplay_lt P.separated_readout hz ⟨t, ht, hd⟩⟩

end ReleaseChain

end CSD.RecordLayer

end
