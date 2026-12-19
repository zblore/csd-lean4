/-
Copyright (c) 2026 Zayn Blore. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zayn Blore
-/
module

public import CsdLean4.LF4.PentaCoupledFlow

/-!
# The Hamiltonian flow of a ray coupled to six tori

**TERM-SCOPE(Hamiltonian)** — this module uses the *restricted* sense of "Hamiltonian";
`specs/TERMS.md` records what is backed and what is not.

**Category:** 3-Local (the Kähler arena). BACKLOG #446 (towards #298; the cone route): the
manifold, form, energy, flow and invariant measure of an arena with six pointers, for the six
gated pointers of the triangle of events (`RecordLayer/ClockReadingTriangleGates.lean`).

The arena is `ℂℙᴺ × (T²)⁶`, with the energy

  `𝓗 = −2⟨A⟩ − 2⟨B_A⟩ f(θ₂) − 2⟨B_B⟩ g(ψ₂) − 2⟨B_C⟩ k(χ₂) − 2⟨B_D⟩ l(ξ₂) − 2⟨B_E⟩ r(ζ₂)
        − 2⟨B_F⟩ w(η₂)`.

It is `LF4/PointerStep.lean` applied once more, to the five-torus arena of
`LF4/PentaCoupledFlow.lean`: the form is `stepForm pentaForm` (`hexaForm`,
`hexaForm_isSymplectic`) and the energy is `stepEnergy` of the five-torus energy and the ray
observable `−2⟨B_F⟩` (`sixCoupledEnergy`).

* `HexaModel`, `HexaSigma`, `hexaForm`, `hexaForm_isSymplectic`;
* `pentaRayEnergy`, `contMDiff_pentaRayEnergy`, `sixCoupledEnergy`, `sixCoupledEnergy_apply`,
  `contMDiff_sixCoupledEnergy`, `fiveCoupledEnergy_add_smul_pentaRayEnergy`;
* `sixCoupledFlow`, ★ `sixCoupledFlow_apply` — **the six-torus flow is a skew product over the
  sixth conserved angle**;
* `sixCoupledFlow_fst_of_lift_eq_zero`, `sixCoupledFlow_snd_of_lift_eq_zero` — on a fibre where
  the sixth profile vanishes;
* `hexaMuL`, ★ `hexaMuL_map_sixCoupledFlow` — **the flow preserves `μ_FS ⊗ vol⁶`**.

## Exact scope

* **One more application of the step theorem.** Nothing here is new mathematics beyond
  `LF4/PointerStep.lean`. No arena indexed by the number of tori is used (that of
  `LF4/PointerTower.lean` couples only the newest torus).
* **Only the bare arena.** The matrices are arbitrary Hermitian matrices on the ray's space. No
  carrier, gate or record is defined here.
* **The coupling's form is assumed**, as in #368: each pointer's term is a ray observable times
  a function of that pointer's conserved angle. No moving angle enters the energy and there is
  no term between pointers.
* **The measure statement is invariance only.**

## References

`specs/future-work.md` (records to spacetime); `specs/BACKLOG.md` #446, #389, #381;
`specs/unified-record-spacetime-plan.md` (UA-18, UD-139); `LF4/PointerStep.lean` (`stepForm`,
`stepEnergy`, `hamiltonianFlow_stepEnergy`, `map_hamiltonianFlow_stepEnergy`,
`hamiltonianFlow_congr`); `LF4/PentaCoupledFlow.lean` (`pentaForm`, `fiveCoupledEnergy`,
`fiveCoupledFlow`, `pentaMuL`, `pentaMuL_map_fiveCoupledFlow`,
`fourCoupledEnergy_add_smul_quadRayEnergy`).
-/

@[expose] public section

open Projectivization DifferentialForm MeasureTheory
open scoped Manifold ContDiff LinearAlgebra.Projectivization Matrix.Norms.L2Operator

namespace CSD
namespace LF4

variable {N : ℕ}

/-! ### The six-torus arena and its symplectic form -/

/-- The six-torus arena's normed model. -/
abbrev HexaModel (N : ℕ) : Type := PentaModel N × (ℝ × ℝ)

/-- The six-torus arena `ℂℙᴺ × (T²)⁶`. -/
abbrev HexaSigma (N : ℕ) : Type := PentaSigma N × KTorus

/-- **The six-torus arena's symplectic form**: the step over `pentaForm`. -/
noncomputable def hexaForm (N : ℕ) :
    DifferentialForm 𝓘(ℝ, HexaModel N) (HexaSigma N) ∞ (Fin 2) ℝ :=
  stepForm (pentaForm N)

/-- **`ℂℙᴺ × (T²)⁶` is a symplectic manifold.** -/
theorem hexaForm_isSymplectic (N : ℕ) : (hexaForm N).IsSymplectic :=
  stepForm_isSymplectic (pentaForm_isSymplectic N)

/-! ### The energy -/

section Energy

variable {f g k l r w : ℝ → ℝ} (A BA BB BC BD BE BF : Matrix (Fin (N + 1)) (Fin (N + 1)) ℂ)

/-- **A ray observable read on the five-torus arena**: `−2⟨C⟩` at the ray. -/
noncomputable def pentaRayEnergy (C : Matrix (Fin (N + 1)) (Fin (N + 1)) ℂ) (p : PentaSigma N) :
    ℝ :=
  quadRayEnergy C p.1

theorem contMDiff_pentaRayEnergy (C : Matrix (Fin (N + 1)) (Fin (N + 1)) ℂ) :
    ContMDiff 𝓘(ℝ, PentaModel N) 𝓘(ℝ, ℝ) ∞ (pentaRayEnergy (N := N) C) :=
  (contMDiff_quadRayEnergy C).comp
    (Prod.contMDiff_fst_self (E := QuadModel N) (F := ℝ × ℝ) (M := QuadSigma N) (N := KTorus))

/-- **The six-torus energy**: the step over the five-torus energy. -/
noncomputable def sixCoupledEnergy (hf : Function.Periodic f 1) (hg : Function.Periodic g 1)
    (hk : Function.Periodic k 1) (hl : Function.Periodic l 1) (hr : Function.Periodic r 1)
    (hw : Function.Periodic w 1) : HexaSigma N → ℝ :=
  stepEnergy (fiveCoupledEnergy A BA BB BC BD BE hf hg hk hl hr) (pentaRayEnergy BF) hw

/-- The six-torus energy, term by term. -/
theorem sixCoupledEnergy_apply (hf : Function.Periodic f 1) (hg : Function.Periodic g 1)
    (hk : Function.Periodic k 1) (hl : Function.Periodic l 1) (hr : Function.Periodic r 1)
    (hw : Function.Periodic w 1) (x : CPN (N + 1)) (θ ψ χ ξ ζ η : KTorus) :
    sixCoupledEnergy A BA BB BC BD BE BF hf hg hk hl hr hw ((((((x, θ), ψ), χ), ξ), ζ), η)
      = schrodingerHamiltonian A x + schrodingerHamiltonian BA x * hf.lift θ.2
        + schrodingerHamiltonian BB x * hg.lift ψ.2
        + schrodingerHamiltonian BC x * hk.lift χ.2
        + schrodingerHamiltonian BD x * hl.lift ξ.2
        + schrodingerHamiltonian BE x * hr.lift ζ.2
        + schrodingerHamiltonian BF x * hw.lift η.2 :=
  rfl

/-- The six-torus energy is `C^∞`. -/
theorem contMDiff_sixCoupledEnergy (hf : Function.Periodic f 1) (hg : Function.Periodic g 1)
    (hk : Function.Periodic k 1) (hl : Function.Periodic l 1) (hr : Function.Periodic r 1)
    (hw : Function.Periodic w 1) (hc : ContDiff ℝ ∞ f) (hcg : ContDiff ℝ ∞ g)
    (hck : ContDiff ℝ ∞ k) (hcl : ContDiff ℝ ∞ l) (hcr : ContDiff ℝ ∞ r)
    (hcw : ContDiff ℝ ∞ w) :
    ContMDiff 𝓘(ℝ, HexaModel N) 𝓘(ℝ, ℝ) ∞
      (sixCoupledEnergy A BA BB BC BD BE BF hf hg hk hl hr hw) :=
  contMDiff_stepEnergy
    (contMDiff_fiveCoupledEnergy A BA BB BC BD BE hf hg hk hl hr hc hcg hck hcl hcr)
    (contMDiff_pentaRayEnergy BF) hw hcw

/-- **Adding `c` times the ray observable `−2⟨B_F⟩` to the five-torus energy is replacing `A`
by `A + c B_F`.** -/
theorem fiveCoupledEnergy_add_smul_pentaRayEnergy (hf : Function.Periodic f 1)
    (hg : Function.Periodic g 1) (hk : Function.Periodic k 1) (hl : Function.Periodic l 1)
    (hr : Function.Periodic r 1) (c : ℝ) :
    fiveCoupledEnergy A BA BB BC BD BE hf hg hk hl hr + c • pentaRayEnergy BF
      = fiveCoupledEnergy (A + ((c : ℝ) : ℂ) • BF) BA BB BC BD BE hf hg hk hl hr := by
  funext p
  have h := congrFun (fourCoupledEnergy_add_smul_quadRayEnergy A BA BB BC BD BF hf hg hk hl c) p.1
  simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul] at h
  simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, fiveCoupledEnergy, stepEnergy,
    pentaRayEnergy]
  linarith

/-! ### The flow -/

/-- **The flow of the six-torus energy**: the Hamiltonian flow of `sixCoupledEnergy` for the
form `hexaForm`. -/
noncomputable def sixCoupledFlow (hf : Function.Periodic f 1) (hg : Function.Periodic g 1)
    (hk : Function.Periodic k 1) (hl : Function.Periodic l 1) (hr : Function.Periodic r 1)
    (hw : Function.Periodic w 1) (hc : ContDiff ℝ ∞ f) (hcg : ContDiff ℝ ∞ g)
    (hck : ContDiff ℝ ∞ k) (hcl : ContDiff ℝ ∞ l) (hcr : ContDiff ℝ ∞ r)
    (hcw : ContDiff ℝ ∞ w) (t : ℝ) : HexaSigma N → HexaSigma N :=
  (hexaForm_isSymplectic N).hamiltonianFlow
    (contMDiff_sixCoupledEnergy A BA BB BC BD BE BF hf hg hk hl hr hw hc hcg hck hcl hcr hcw) t

/-- ★ **The six-torus flow is a skew product over the sixth conserved angle.** With `η₂` held,
the ray and the first five tori move by the five-torus flow with uncoupled matrix
`A + w(η₂) B_F`, the sixth pointer's moving angle advances by `w'(η₂)` times the accumulated
`−2⟨B_F⟩` along that orbit, and `η₂` is fixed. -/
theorem sixCoupledFlow_apply (hf : Function.Periodic f 1) (hg : Function.Periodic g 1)
    (hk : Function.Periodic k 1) (hl : Function.Periodic l 1) (hr : Function.Periodic r 1)
    (hw : Function.Periodic w 1) (hc : ContDiff ℝ ∞ f) (hcg : ContDiff ℝ ∞ g)
    (hck : ContDiff ℝ ∞ k) (hcl : ContDiff ℝ ∞ l) (hcr : ContDiff ℝ ∞ r)
    (hcw : ContDiff ℝ ∞ w) (t : ℝ) (q : PentaSigma N) (η : KTorus) :
    sixCoupledFlow A BA BB BC BD BE BF hf hg hk hl hr hw hc hcg hck hcl hcr hcw t (q, η)
      = (fiveCoupledFlow (A + ((hw.lift η.2 : ℝ) : ℂ) • BF) BA BB BC BD BE hf hg hk hl hr hc hcg
            hck hcl hcr t q,
          (η.1 + ((hw.deriv_periodic.lift η.2 * ∫ u in (0 : ℝ)..t,
              pentaRayEnergy BF
                (fiveCoupledFlow (A + ((hw.lift η.2 : ℝ) : ℂ) • BF) BA BB BC BD BE hf hg hk hl
                  hr hc hcg hck hcl hcr u q) : ℝ) : AddCircle (1 : ℝ)), η.2)) := by
  have h := hamiltonianFlow_stepEnergy (pentaForm_isSymplectic N)
    (contMDiff_fiveCoupledEnergy A BA BB BC BD BE hf hg hk hl hr hc hcg hck hcl hcr)
    (contMDiff_pentaRayEnergy BF) hw hcw t q η
  have hflow : (pentaForm_isSymplectic N).hamiltonianFlow
        (contMDiff_add_const_smul
          (contMDiff_fiveCoupledEnergy A BA BB BC BD BE hf hg hk hl hr hc hcg hck hcl hcr)
          (contMDiff_pentaRayEnergy BF) (hw.lift η.2))
      = (pentaForm_isSymplectic N).hamiltonianFlow
        (contMDiff_fiveCoupledEnergy (A + ((hw.lift η.2 : ℝ) : ℂ) • BF) BA BB BC BD BE hf hg hk
          hl hr hc hcg hck hcl hcr) :=
    hamiltonianFlow_congr (pentaForm_isSymplectic N)
      (fiveCoupledEnergy_add_smul_pentaRayEnergy A BA BB BC BD BE BF hf hg hk hl hr
        (hw.lift η.2)) _ _
  simp only [hflow] at h
  exact h

/-- On a fibre where the sixth profile vanishes the ray and the first five pointers move as
on the five-pointer arena. -/
theorem sixCoupledFlow_fst_of_lift_eq_zero (hf : Function.Periodic f 1)
    (hg : Function.Periodic g 1) (hk : Function.Periodic k 1) (hl : Function.Periodic l 1)
    (hr : Function.Periodic r 1) (hw : Function.Periodic w 1) (hc : ContDiff ℝ ∞ f)
    (hcg : ContDiff ℝ ∞ g) (hck : ContDiff ℝ ∞ k) (hcl : ContDiff ℝ ∞ l)
    (hcr : ContDiff ℝ ∞ r) (hcw : ContDiff ℝ ∞ w) (t : ℝ) (q : PentaSigma N) {η : KTorus}
    (hz : hw.lift η.2 = 0) :
    (sixCoupledFlow A BA BB BC BD BE BF hf hg hk hl hr hw hc hcg hck hcl hcr hcw t (q, η)).1
      = fiveCoupledFlow A BA BB BC BD BE hf hg hk hl hr hc hcg hck hcl hcr t q := by
  rw [sixCoupledFlow_apply]
  simp only [hz, Complex.ofReal_zero, zero_smul, add_zero]

/-- The sixth pointer on a fibre where its profile vanishes: turned by `w'(η₂)` times the
accumulated `−2⟨B_F⟩` along the five-pointer orbit. -/
theorem sixCoupledFlow_snd_of_lift_eq_zero (hf : Function.Periodic f 1)
    (hg : Function.Periodic g 1) (hk : Function.Periodic k 1) (hl : Function.Periodic l 1)
    (hr : Function.Periodic r 1) (hw : Function.Periodic w 1) (hc : ContDiff ℝ ∞ f)
    (hcg : ContDiff ℝ ∞ g) (hck : ContDiff ℝ ∞ k) (hcl : ContDiff ℝ ∞ l)
    (hcr : ContDiff ℝ ∞ r) (hcw : ContDiff ℝ ∞ w) (t : ℝ) (q : PentaSigma N) {η : KTorus}
    (hz : hw.lift η.2 = 0) :
    (sixCoupledFlow A BA BB BC BD BE BF hf hg hk hl hr hw hc hcg hck hcl hcr hcw t (q, η)).2
      = (η.1 + ((hw.deriv_periodic.lift η.2 * ∫ u in (0 : ℝ)..t,
          pentaRayEnergy BF
            (fiveCoupledFlow A BA BB BC BD BE hf hg hk hl hr hc hcg hck hcl hcr u q) : ℝ) :
            AddCircle (1 : ℝ)), η.2) := by
  rw [sixCoupledFlow_apply]
  simp only [hz, Complex.ofReal_zero, zero_smul, add_zero]

/-! ### The preserved measure -/

/-- **The measure of the six-torus arena**: `μ_FS ⊗ vol_{T²}` six times. -/
noncomputable def hexaMuL (p₀ : CPN (N + 1)) : Measure (HexaSigma N) :=
  (pentaMuL p₀).prod (volume : Measure KTorus)

variable {A BA BB BC BD BE BF}

set_option synthInstance.maxSize 4096 in
/-- ★ **The flow of the six-torus energy preserves `μ_FS ⊗ vol⁶`**, for all Hermitian
matrices: the step over the five-torus statement. -/
theorem hexaMuL_map_sixCoupledFlow (hA : A.IsHermitian) (hBA : BA.IsHermitian)
    (hBB : BB.IsHermitian) (hBC : BC.IsHermitian) (hBD : BD.IsHermitian)
    (hBE : BE.IsHermitian) (hBF : BF.IsHermitian) (hf : Function.Periodic f 1)
    (hg : Function.Periodic g 1) (hk : Function.Periodic k 1) (hl : Function.Periodic l 1)
    (hr : Function.Periodic r 1) (hw : Function.Periodic w 1) (hc : ContDiff ℝ ∞ f)
    (hcg : ContDiff ℝ ∞ g) (hck : ContDiff ℝ ∞ k) (hcl : ContDiff ℝ ∞ l)
    (hcr : ContDiff ℝ ∞ r) (hcw : ContDiff ℝ ∞ w) (p₀ : CPN (N + 1)) (t : ℝ) :
    Measure.map (sixCoupledFlow A BA BB BC BD BE BF hf hg hk hl hr hw hc hcg hck hcl hcr hcw t)
        (hexaMuL p₀) = hexaMuL p₀ := by
  have h1 : SFinite (echoMuL p₀) := by
    unfold echoMuL
    infer_instance
  have h2 : SFinite (triMuL p₀) := by
    unfold triMuL
    infer_instance
  have h3 : SFinite (quadMuL p₀) := by
    unfold quadMuL
    infer_instance
  have h4 : SFinite (pentaMuL p₀) := by
    unfold pentaMuL
    infer_instance
  refine map_hamiltonianFlow_stepEnergy (pentaForm_isSymplectic N)
    (contMDiff_fiveCoupledEnergy A BA BB BC BD BE hf hg hk hl hr hc hcg hck hcl hcr)
    (contMDiff_pentaRayEnergy BF) hw hcw (pentaMuL p₀) t fun c => ?_
  rw [hamiltonianFlow_congr (pentaForm_isSymplectic N)
    (fiveCoupledEnergy_add_smul_pentaRayEnergy A BA BB BC BD BE BF hf hg hk hl hr c) _
    (contMDiff_fiveCoupledEnergy (A + ((c : ℝ) : ℂ) • BF) BA BB BC BD BE hf hg hk hl hr hc hcg
      hck hcl hcr)]
  exact pentaMuL_map_fiveCoupledFlow (isHermitian_add_real_smul hA hBF c) hBA hBB hBC hBD hBE hf
    hg hk hl hr hc hcg hck hcl hcr p₀ t

end Energy

end LF4
end CSD

end
