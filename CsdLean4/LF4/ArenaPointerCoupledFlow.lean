/-
Copyright (c) 2026 Zayn Blore. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zayn Blore
-/
module

public import CsdLean4.LF4.ArenaCoupledFlow

/-!
# A sector energy coupled to the first torus angle: the Hamiltonian flow on the arena

**TERM-SCOPE(Hamiltonian)** — this module uses the *restricted* sense of "Hamiltonian";
`specs/TERMS.md` records what is backed and what is not.

**Category:** 3-Local (the corpus's arena, assembled from Category-1 pieces). BACKLOG #445, the
first brick of Task 4 of the programme "Physical origin of quantum measurement".

`ArenaCoupledFlow.lean` couples a sector energy to the second torus angle `θ₂`; its flow
conserves `θ₂` and moves `θ₁`. A pointer whose record is held in `θ₁` can then not control a later
interaction, because that energy does not read `θ₁`. This module is the mirror image:

  `𝓗(x, θ) = −2⟨A⟩(x) − 2⟨B⟩(x) · g(θ₁)`,   `A, B` Hermitian, `g` smooth of period `1`.

Hamilton's equations for `π₁^* ω_FS + π₂^* (dθ₁ ∧ dθ₂)`: `θ₁` is conserved, the ray runs the
Schrödinger unitary of `A + g(θ₁) B`, and `θ₂` moves at the rate `+2⟨B⟩(x) g'(θ₁)`. The sign is
opposite to the one in `ArenaCoupledFlow.lean` because the area form is antisymmetric.

* `torusPotentialFst`, ★ `isHamiltonianVectorField_torusPotentialFst` — the Hamiltonian vector
  field of `g(θ₁)` for the area form is `(0, −g'(θ₁))`;
* `coupledEnergyFst`, `coupledFieldFst`, ★★ `isHamiltonianVectorField_coupledFst`;
* `coupledCurveFst`, ★★ `isMIntegralCurve_coupledCurveFst`;
* ★★★ `hamiltonianFlow_coupledEnergyFst` — the flow in closed form;
* ★ `arenaVolume_map_coupledFlowFst` — Liouville for it, read off the explicit map.

## Exact scope

The same as `ArenaCoupledFlow.lean`: the sector is `ℂℙᴺ` with the `Fin (N+1)` index, the
normalisation is the corpus's (`−2⟨H⟩` generates the unitary of `H`), and `g` is `C^∞` where the
flow is taken. The state-dependent matrix, the orbit and the accumulated energy density are the
declarations of `ArenaCoupledFlow.lean` (`coupledMatrix`, `coupledAccum`), read at the angle
`θ₁`. The result is a flow in closed form. No measurement, record or exchange is built here.

References: `LF4/ArenaCoupledFlow.lean` (`coupledMatrix`, `coupledAccum`,
`hamiltonianFlow_coupledEnergy`); `LF4/ArenaSymplectic.lean` (`arenaForm`,
`arenaVolume_map_hamiltonianFlow`); `specs/BACKLOG.md` #445, #195; `specs/future-work.md`.
-/

@[expose] public section

noncomputable section

open Projectivization DifferentialForm MeasureTheory
open scoped Manifold ContDiff LinearAlgebra.Projectivization Matrix.Norms.L2Operator

namespace CSD
namespace LF4

variable {N : ℕ} {f : ℝ → ℝ}

/-! ### The torus potential `g(θ₁)` and its Hamiltonian vector field -/

/-- The first torus angle read through a periodic potential. -/
def torusPotentialFst (hf : Function.Periodic f 1) (θ : KTorus) : ℝ := hf.lift θ.1

theorem hasMFDerivAt_torusPotentialFst (hf : Function.Periodic f 1) (hd : Differentiable ℝ f)
    (θ : KTorus) :
    HasMFDerivAt 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, ℝ) (torusPotentialFst hf) θ
      (((1 : ℝ →L[ℝ] ℝ).smulRight (hf.deriv_periodic.lift θ.1)).comp
        (ContinuousLinearMap.fst ℝ ℝ ℝ)) :=
  (hf.hasMFDerivAt_lift hd θ.1).comp θ
    (Prod.hasMFDerivAt_fst_self (E := ℝ) (F := ℝ) (M := AddCircle (1 : ℝ))
      (N := AddCircle (1 : ℝ)) θ)

theorem contMDiff_torusPotentialFst (hf : Function.Periodic f 1) (hc : ContDiff ℝ ∞ f) :
    ContMDiff 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, ℝ) ∞ (torusPotentialFst hf) :=
  (hf.contMDiff_lift hc).comp
    (Prod.contMDiff_fst_self (E := ℝ) (F := ℝ) (M := AddCircle (1 : ℝ)) (N := AddCircle (1 : ℝ)))

/-- ★ **The Hamiltonian vector field of `g(θ₁)` for the area form `dθ₁ ∧ dθ₂` is
`(0, −g'(θ₁))`.** -/
theorem isHamiltonianVectorField_torusPotentialFst (hf : Function.Periodic f 1)
    (hd : Differentiable ℝ f) :
    IsHamiltonianVectorField (fun θ : KTorus => AddCircle.torusAreaForm (T := 1) (T' := 1) θ)
      (fun θ => ((0, -hf.deriv_periodic.lift θ.1) : TangentSpace 𝓘(ℝ, ℝ × ℝ) θ))
      (torusPotentialFst hf) := by
  intro θ v
  rw [(hasMFDerivAt_torusPotentialFst hf hd θ).mfderiv]
  show TorusForm.areaForm ![((0, -hf.deriv_periodic.lift θ.1) : ℝ × ℝ), (v : ℝ × ℝ)]
    = (v : ℝ × ℝ).1 * hf.deriv_periodic.lift θ.1
  rw [TorusForm.areaForm_apply]
  show TorusForm.area ((0, -hf.deriv_periodic.lift θ.1) : ℝ × ℝ) (v : ℝ × ℝ)
    = (v : ℝ × ℝ).1 * hf.deriv_periodic.lift θ.1
  unfold TorusForm.area
  ring

/-! ### The coupled energy and its Hamiltonian vector field -/

variable (A B : Matrix (Fin (N + 1)) (Fin (N + 1)) ℂ)

/-- **The energy coupled to the first angle** `−2⟨A⟩(x) − 2⟨B⟩(x) g(θ₁)` on the arena. -/
def coupledEnergyFst (hf : Function.Periodic f 1) (p : KSigma (N + 1)) : ℝ :=
  schrodingerHamiltonian A p.1 + schrodingerHamiltonian B p.1 * torusPotentialFst hf p.2

theorem coupledEnergyFst_eq (hf : Function.Periodic f 1) :
    coupledEnergyFst A B hf
      = sectorEnergy (schrodingerHamiltonian A)
        + fun p : KSigma (N + 1) => schrodingerHamiltonian B p.1 * torusPotentialFst hf p.2 :=
  rfl

theorem contMDiff_torusPotentialFst_snd (hf : Function.Periodic f 1) (hc : ContDiff ℝ ∞ f) :
    ContMDiff 𝓘(ℝ, ArenaModel N) 𝓘(ℝ, ℝ) ∞
      (fun p : KSigma (N + 1) => torusPotentialFst hf p.2) :=
  (contMDiff_torusPotentialFst hf hc).comp
    (Prod.contMDiff_snd_self (E := Fin N → ℂ) (F := ℝ × ℝ) (M := CPN (N + 1)) (N := KTorus))

/-- The energy coupled to the first angle is `C^∞` on the arena. -/
theorem contMDiff_coupledEnergyFst (hf : Function.Periodic f 1) (hc : ContDiff ℝ ∞ f) :
    ContMDiff 𝓘(ℝ, ArenaModel N) 𝓘(ℝ, ℝ) ∞ (coupledEnergyFst A B hf) := by
  rw [coupledEnergyFst_eq]
  exact (contMDiff_sectorEnergy (contMDiff_schrodingerHamiltonian (m := ∞) A)).add
    ((contMDiff_sectorEnergy (contMDiff_schrodingerHamiltonian (m := ∞) B)).mul
      (contMDiff_torusPotentialFst_snd (N := N) hf hc))

/-- **The coupled field** `(X_A + g(θ₁) X_B, (0, 2⟨B⟩ g'(θ₁)))`. -/
def coupledFieldFst (hf : Function.Periodic f 1) (p : KSigma (N + 1)) :
    TangentSpace 𝓘(ℝ, ArenaModel N) p :=
  ((schrodingerField A p.1 + torusPotentialFst hf p.2 • schrodingerField B p.1,
    ((0, -(schrodingerHamiltonian B p.1 * hf.deriv_periodic.lift p.2.1)) : ℝ × ℝ)) :
    TangentSpace 𝓘(ℝ, ArenaModel N) p)

/-- The coupled term alone: `ι_X ω = d (−2⟨B⟩ · g(θ₁))` on the arena for
`X = (g(θ₁) X_B, (0, 2⟨B⟩ g'(θ₁)))`. -/
theorem isHamiltonianVectorField_coupledTermFst {B : Matrix (Fin (N + 1)) (Fin (N + 1)) ℂ}
    (hB : B.IsHermitian) (hf : Function.Periodic f 1) (hd : Differentiable ℝ f) :
    IsHamiltonianVectorField (fun p => arenaForm N p)
      (fun p : KSigma (N + 1) =>
        ((torusPotentialFst hf p.2 • schrodingerField B p.1,
          ((0, -(schrodingerHamiltonian B p.1 * hf.deriv_periodic.lift p.2.1)) : ℝ × ℝ)) :
          TangentSpace 𝓘(ℝ, ArenaModel N) p))
      (fun p => schrodingerHamiltonian B p.1 * torusPotentialFst hf p.2) := by
  intro p v
  have ha : HasMFDerivAt 𝓘(ℝ, ArenaModel N) 𝓘(ℝ, ℝ)
      (fun q : KSigma (N + 1) => schrodingerHamiltonian B q.1) p
      ((mfderiv 𝓘(ℝ, Fin N → ℂ) 𝓘(ℝ, ℝ) (schrodingerHamiltonian B) p.1).comp
        (ContinuousLinearMap.fst ℝ (Fin N → ℂ) (ℝ × ℝ))) :=
    (mdifferentiableAt_schrodingerHamiltonian B p.1).hasMFDerivAt.comp p
      (Prod.hasMFDerivAt_fst_self (E := Fin N → ℂ) (F := ℝ × ℝ) p)
  have hb : HasMFDerivAt 𝓘(ℝ, ArenaModel N) 𝓘(ℝ, ℝ)
      (fun q : KSigma (N + 1) => torusPotentialFst hf q.2) p
      ((((1 : ℝ →L[ℝ] ℝ).smulRight (hf.deriv_periodic.lift p.2.1)).comp
        (ContinuousLinearMap.fst ℝ ℝ ℝ)).comp (ContinuousLinearMap.snd ℝ (Fin N → ℂ) (ℝ × ℝ))) :=
    (hasMFDerivAt_torusPotentialFst hf hd p.2).comp p
      (Prod.hasMFDerivAt_snd_self (E := Fin N → ℂ) (F := ℝ × ℝ) p)
  have hprod : HasMFDerivAt 𝓘(ℝ, ArenaModel N) 𝓘(ℝ, ℝ)
      (fun q : KSigma (N + 1) => schrodingerHamiltonian B q.1 * torusPotentialFst hf q.2) p _ :=
    ha.mul hb
  beta_reduce
  rw [hprod.mfderiv]
  have hX := schrodingerField_isHamiltonianVectorField hB p.1 (v : ArenaModel N).1
  have h1 : (arenaForm N p) ![((torusPotentialFst hf p.2 • schrodingerField B p.1,
      ((0, -(schrodingerHamiltonian B p.1 * hf.deriv_periodic.lift p.2.1)) : ℝ × ℝ)) :
        TangentSpace 𝓘(ℝ, ArenaModel N) p), v]
      = toFlat (fsForm (n := N) p.1)
          ![torusPotentialFst hf p.2 • schrodingerField B p.1, (v : ArenaModel N).1]
        + TorusForm.areaForm
          ![((0, -(schrodingerHamiltonian B p.1 * hf.deriv_periodic.lift p.2.1)) : ℝ × ℝ),
            (v : ArenaModel N).2] :=
    ContinuousAlternatingMap.prodSum_pair (toFlat (fsForm (n := N) p.1)) TorusForm.areaForm _ _
  rw [h1]
  have h2 : toFlat (fsForm (n := N) p.1)
      ![torusPotentialFst hf p.2 • schrodingerField B p.1, (v : ArenaModel N).1]
      = torusPotentialFst hf p.2 * toFlat (fsForm (n := N) p.1)
          ![schrodingerField B p.1, (v : ArenaModel N).1] :=
    apply_smul_left (fun x : CPN (N + 1) => fsForm (n := N) x) p.1 _ _ _
  rw [h2]
  have h3 : toFlat (fsForm (n := N) p.1) ![schrodingerField B p.1, (v : ArenaModel N).1]
      = mfderiv 𝓘(ℝ, Fin N → ℂ) 𝓘(ℝ, ℝ) (schrodingerHamiltonian B) p.1 (v : ArenaModel N).1 := hX
  rw [h3, TorusForm.areaForm_apply]
  set D : ℝ := mfderiv 𝓘(ℝ, Fin N → ℂ) 𝓘(ℝ, ℝ) (schrodingerHamiltonian B) p.1 (v : ArenaModel N).1
    with hD
  show torusPotentialFst hf p.2 * D
      + (0 * (v : ArenaModel N).2.2
        - -(schrodingerHamiltonian B p.1 * hf.deriv_periodic.lift p.2.1) * (v : ArenaModel N).2.1)
    = schrodingerHamiltonian B p.1 * ((v : ArenaModel N).2.1 * hf.deriv_periodic.lift p.2.1)
      + torusPotentialFst hf p.2 * D
  ring

/-- ★★ **`ι_X ω = d𝓗` on the arena for the energy coupled to the first angle.** -/
theorem isHamiltonianVectorField_coupledFst {A B : Matrix (Fin (N + 1)) (Fin (N + 1)) ℂ}
    (hA : A.IsHermitian) (hB : B.IsHermitian) (hf : Function.Periodic f 1)
    (hd : Differentiable ℝ f) :
    IsHamiltonianVectorField (fun p => arenaForm N p) (coupledFieldFst A B hf)
      (coupledEnergyFst A B hf) := by
  have hS := isHamiltonianVectorField_sectorEnergy (contMDiff_schrodingerHamiltonian A)
    (schrodingerField_isHamiltonianVectorField hA)
  have hC := isHamiltonianVectorField_coupledTermFst hB hf hd
  have hdiffS : ∀ p : KSigma (N + 1), MDifferentiableAt 𝓘(ℝ, ArenaModel N) 𝓘(ℝ, ℝ)
      (sectorEnergy (schrodingerHamiltonian A)) p := fun p =>
    (contMDiff_sectorEnergy (contMDiff_schrodingerHamiltonian (m := ∞) A) p).mdifferentiableAt
      (by simp)
  have hdiffC : ∀ p : KSigma (N + 1), MDifferentiableAt 𝓘(ℝ, ArenaModel N) 𝓘(ℝ, ℝ)
      (fun p : KSigma (N + 1) => schrodingerHamiltonian B p.1 * torusPotentialFst hf p.2) p := by
    intro p
    have ha : HasMFDerivAt 𝓘(ℝ, ArenaModel N) 𝓘(ℝ, ℝ)
        (fun q : KSigma (N + 1) => schrodingerHamiltonian B q.1) p
        ((mfderiv 𝓘(ℝ, Fin N → ℂ) 𝓘(ℝ, ℝ) (schrodingerHamiltonian B) p.1).comp
          (ContinuousLinearMap.fst ℝ (Fin N → ℂ) (ℝ × ℝ))) :=
      (mdifferentiableAt_schrodingerHamiltonian B p.1).hasMFDerivAt.comp p
        (Prod.hasMFDerivAt_fst_self (E := Fin N → ℂ) (F := ℝ × ℝ) p)
    have hb : HasMFDerivAt 𝓘(ℝ, ArenaModel N) 𝓘(ℝ, ℝ)
        (fun q : KSigma (N + 1) => torusPotentialFst hf q.2) p
        ((((1 : ℝ →L[ℝ] ℝ).smulRight (hf.deriv_periodic.lift p.2.1)).comp
          (ContinuousLinearMap.fst ℝ ℝ ℝ)).comp
            (ContinuousLinearMap.snd ℝ (Fin N → ℂ) (ℝ × ℝ))) :=
      (hasMFDerivAt_torusPotentialFst hf hd p.2).comp p
        (Prod.hasMFDerivAt_snd_self (E := Fin N → ℂ) (F := ℝ × ℝ) p)
    exact (ha.mul hb).mdifferentiableAt
  have hfield : coupledFieldFst A B hf = fun p : KSigma (N + 1) =>
      ((schrodingerField A p.1, (0 : ℝ × ℝ)) : TangentSpace 𝓘(ℝ, ArenaModel N) p)
        + ((torusPotentialFst hf p.2 • schrodingerField B p.1,
          ((0, -(schrodingerHamiltonian B p.1 * hf.deriv_periodic.lift p.2.1)) : ℝ × ℝ)) :
          TangentSpace 𝓘(ℝ, ArenaModel N) p) := by
    funext p
    show ((schrodingerField A p.1 + torusPotentialFst hf p.2 • schrodingerField B p.1,
      ((0, -(schrodingerHamiltonian B p.1 * hf.deriv_periodic.lift p.2.1)) : ℝ × ℝ)) :
        ArenaModel N)
      = (schrodingerField A p.1, (0 : ℝ × ℝ))
        + (torusPotentialFst hf p.2 • schrodingerField B p.1,
          ((0, -(schrodingerHamiltonian B p.1 * hf.deriv_periodic.lift p.2.1)) : ℝ × ℝ))
    rw [Prod.mk_add_mk, zero_add]
    rfl
  rw [hfield, coupledEnergyFst_eq]
  exact hS.add hC hdiffS hdiffC

/-- **`X_𝓗 = coupledFieldFst`**, by uniqueness for the symplectic `arenaForm`. -/
theorem coupledFieldFst_eq_hamiltonianVectorField
    {A B : Matrix (Fin (N + 1)) (Fin (N + 1)) ℂ}
    (hA : A.IsHermitian) (hB : B.IsHermitian) (hf : Function.Periodic f 1)
    (hd : Differentiable ℝ f) :
    coupledFieldFst A B hf
      = (arenaForm_isSymplectic N).hamiltonianVectorField (coupledEnergyFst A B hf) :=
  (isHamiltonianVectorField_coupledFst hA hB hf hd).eq_isSymplectic_hamiltonianVectorField
    (arenaForm_isSymplectic N)

/-! ### The flow in closed form -/

variable {A B}

/-- **The closed-form curve**: the orbit detuned by `g(θ₁)`, `θ₁ = φ`,
`θ₂ = b₀ − g'(φ) ∫₀ᵗ (−2⟨B⟩)`. -/
def coupledCurveFst (hA : A.IsHermitian) (hB : B.IsHermitian) (hf : Function.Periodic f 1)
    (x : CPN (N + 1)) (φ : AddCircle (1 : ℝ)) (b₀ : ℝ) (t : ℝ) : KSigma (N + 1) :=
  (Matrix.schrodingerUnitary (coupledMatrix_isHermitian hA hB hf φ) t • x,
    (φ, ((b₀ - hf.deriv_periodic.lift φ * coupledAccum hA hB hf φ x t : ℝ) : AddCircle (1 : ℝ))))

/-- ★★ **The closed-form curve is an integral curve of the coupled field.** -/
theorem isMIntegralCurve_coupledCurveFst (hA : A.IsHermitian) (hB : B.IsHermitian)
    (hf : Function.Periodic f 1) (hd : Differentiable ℝ f) (x : CPN (N + 1))
    (φ : AddCircle (1 : ℝ)) (b₀ : ℝ) :
    IsMIntegralCurve (coupledCurveFst hA hB hf x φ b₀)
      ((arenaForm_isSymplectic N).hamiltonianVectorField (coupledEnergyFst A B hf)) := by
  rw [← coupledFieldFst_eq_hamiltonianVectorField hA hB hf hd]
  intro t
  have hray := isMIntegralCurve_schrodingerUnitary_smul (coupledMatrix_isHermitian hA hB hf φ) x t
  have hθ₂ : HasMFDerivAt 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ)
      (fun u : ℝ => (((b₀ - hf.deriv_periodic.lift φ * coupledAccum hA hB hf φ x u : ℝ) :
        AddCircle (1 : ℝ)))) t
      ((1 : ℝ →L[ℝ] ℝ).smulRight (-(hf.deriv_periodic.lift φ * schrodingerHamiltonian B
        (Matrix.schrodingerUnitary (coupledMatrix_isHermitian hA hB hf φ) t • x)))) :=
    AddCircle.hasMFDerivAt_coe_comp
      (((hasDerivAt_coupledAccum hA hB hf φ x t).const_mul _).const_sub b₀)
  have hθ₁ : HasMFDerivAt 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ) (fun _ : ℝ => φ) t
      (0 : TangentSpace 𝓘(ℝ, ℝ) t →L[ℝ] TangentSpace 𝓘(ℝ, ℝ) φ) :=
    hasMFDerivAt_const φ t
  rw [schrodingerField_coupledMatrix hA hB] at hray
  have h := hray.prodMk_self (hθ₁.prodMk_self hθ₂)
  refine h.congr_deriv ?_
  refine ContinuousLinearMap.ext fun s => Prod.ext ?_ (Prod.ext ?_ ?_)
  · rfl
  · show (0 : ℝ) = ((1 : ℝ →L[ℝ] ℝ) s) • (0 : ℝ)
    rw [smul_zero]
  · show ((1 : ℝ →L[ℝ] ℝ) s) • (-(hf.deriv_periodic.lift φ * schrodingerHamiltonian B
        (Matrix.schrodingerUnitary (coupledMatrix_isHermitian hA hB hf φ) t • x)))
      = ((1 : ℝ →L[ℝ] ℝ) s) • (-(schrodingerHamiltonian B
        (Matrix.schrodingerUnitary (coupledMatrix_isHermitian hA hB hf φ) t • x)
          * hf.deriv_periodic.lift φ))
    rw [mul_comm]

/-- ★★★ **The Hamiltonian flow of the energy coupled to the first angle, in closed form.** At
`(x, θ)` the flow for time `t` is the Schrödinger unitary of `A + g(θ₁) B` on the sector, `θ₁`
unchanged, and `θ₂` moved back by `g'(θ₁) ∫₀ᵗ (−2⟨B⟩)` along that orbit. -/
theorem hamiltonianFlow_coupledEnergyFst (hA : A.IsHermitian) (hB : B.IsHermitian)
    (hf : Function.Periodic f 1) (hc : ContDiff ℝ ∞ f) (t : ℝ) (x : CPN (N + 1)) (θ : KTorus) :
    (arenaForm_isSymplectic N).hamiltonianFlow (contMDiff_coupledEnergyFst A B hf hc) t (x, θ)
      = (Matrix.schrodingerUnitary (coupledMatrix_isHermitian hA hB hf θ.1) t • x,
          (θ.1, θ.2 - ((hf.deriv_periodic.lift θ.1 * coupledAccum hA hB hf θ.1 x t : ℝ) :
            AddCircle (1 : ℝ)))) := by
  obtain ⟨b₀, hb₀⟩ := QuotientAddGroup.mk_surjective θ.2
  have hγ := isMIntegralCurve_coupledCurveFst hA hB hf (hc.differentiable (by simp)) x θ.1 b₀
  have h0 : coupledCurveFst hA hB hf x θ.1 b₀ 0 = (x, θ) := by
    unfold coupledCurveFst
    rw [(Matrix.expNegITH_unitary_group (coupledMatrix_isHermitian hA hB hf θ.1)).2, one_smul,
      coupledAccum_zero, mul_zero, sub_zero, hb₀]
  have h := integralFlow_eq_of_isMIntegralCurve
    ((arenaForm_isSymplectic N).contMDiff_hamiltonianVectorField_tangent
      (contMDiff_coupledEnergyFst A B hf hc)) hγ h0
  rw [IsSymplectic.hamiltonianFlow, ← congrFun h t]
  unfold coupledCurveFst
  rw [AddCircle.coe_sub, hb₀]

/-- ★ **Liouville for the flow coupled to the first angle**, read off the explicit map. -/
theorem arenaVolume_map_coupledFlowFst (hA : A.IsHermitian) (hB : B.IsHermitian)
    (hf : Function.Periodic f 1) (hc : ContDiff ℝ ∞ f) (t : ℝ) :
    Measure.map (fun p : KSigma (N + 1) =>
        (Matrix.schrodingerUnitary (coupledMatrix_isHermitian hA hB hf p.2.1) t • p.1,
          (p.2.1, p.2.2 - ((hf.deriv_periodic.lift p.2.1 * coupledAccum hA hB hf p.2.1 p.1 t : ℝ) :
            AddCircle (1 : ℝ)))))
      (arenaVolume N) = arenaVolume N := by
  have h : (fun p : KSigma (N + 1) =>
      (Matrix.schrodingerUnitary (coupledMatrix_isHermitian hA hB hf p.2.1) t • p.1,
        (p.2.1, p.2.2 - ((hf.deriv_periodic.lift p.2.1 * coupledAccum hA hB hf p.2.1 p.1 t : ℝ) :
          AddCircle (1 : ℝ)))))
      = (arenaForm_isSymplectic N).hamiltonianFlow (contMDiff_coupledEnergyFst A B hf hc) t :=
    funext fun p => (hamiltonianFlow_coupledEnergyFst hA hB hf hc t p.1 p.2).symm
  rw [h]
  exact arenaVolume_map_hamiltonianFlow (contMDiff_coupledEnergyFst A B hf hc) t

end LF4
end CSD

end
