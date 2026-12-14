/-
Copyright (c) 2026 Zayn Blore. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zayn Blore
-/
module

public import CsdLean4.LF4.ReleasedFlow

/-!
# A stage switched by a clock torus: one energy, its flow in closed form

**TERM-SCOPE(Hamiltonian)** — this module uses the *restricted* sense of "Hamiltonian";
`specs/TERMS.md` records what is backed and what is not.

**Category:** 3-Local (the Kähler arena). BACKLOG #445 (the author's programme of 2026-12-13,
"Physical origin of quantum measurement", Task 4: the protocol as one energy).

Every protocol of #445 runs its flows in sequence, each for its own duration, and the switching
is done from outside. This module puts the switch inside the arena, for one stage. Over a
compact symplectic arena `S` add a torus `(τ₁, τ₂)`, the clock, and take the one energy

  `g(τ₂) + w(τ₁) · G(s)`.

`g` drives the clock's angle `τ₁` at the rate `g'(τ₂)`, and the window `w` of that angle turns
the stage energy `G` on and off. The window acts back on the clock: `τ₂` moves at the rate
`−G(s) w'(τ₁)`. Where `g` has a constant slope `κ` along that motion, the flow is solved:

* `τ₁(t) = a₀ + κ t`;
* the arena is at `Φ^G` run for the exposure `∫₀ᵗ w(a₀ + κ u) du`;
* `τ₂(t) = b₀ − G(s) (w(a₀ + κ t) − w(a₀)) / κ`.

So while the window is shut the arena does not move, and after the window has shut again the
clock's second angle is back where it started.

## Main results

* `hamiltonianFlow_energy_eq` — an energy is constant along its own flow.
* `isHamiltonianVectorField_clockTerm`, `isHamiltonianVectorField_windowTerm`,
  ★ `isHamiltonianVectorField_clockEnergy` — the field `(w(τ₁) X_G, (g'(τ₂), −G w'(τ₁)))`.
* `clockEnergy`, `contMDiff_clockEnergy`.
* ★★★ `hamiltonianFlow_clockEnergy` — the flow in closed form where the slope is constant.
* ★★ `hamiltonianFlow_clockEnergy_fst_eq_of_shut` — the arena does not move while the window is
  shut.

## Exact scope

* **One stage.** One window and one stage energy. A sequence of stages on one clock is not
  built here.
* **The slope hypothesis is a budget.** `g` is periodic, so its slope is constant only on a
  stretch of `τ₂`. The hypothesis asks that `b₀ − G(s) (w(·) − w(a₀)) / κ` stays where the
  slope is `κ`. With exposure `T` in one lap the window's height is at least `κ T`, so the
  hypothesis needs `|G(s)| T` below the length of that stretch, which is below `1`, the area of
  the torus. Outside this budget no closed form is given.
* **Compact base**, as for `integralFlow`.
* The clock's start is given by real lifts `a₀`, `b₀` of its two angles.

## References

`LF4/PointerStep.lean` (`stepForm`, `isHamiltonianVectorField_stepTerm`,
`hamiltonianFlow_stepEnergy`); `LF4/ControlledStep.lean` (`torusWindow`);
`LF4/ReleasedFlow.lean` (`hasMFDerivAt_torusWindow`; the window on the one-pointer arena, solved
where the released observable vanishes);
`Mathlib/Geometry/Manifold/IntegralCurve/GlobalFlow.lean` (`integralFlow`,
`integralFlow_eq_of_isMIntegralCurve`); `specs/BACKLOG.md` #445; `specs/future-work.md`.
-/

@[expose] public section

open Projectivization DifferentialForm MeasureTheory
open scoped Manifold ContDiff LinearAlgebra.Projectivization Matrix.Norms.L2Operator

namespace CSD
namespace LF4

section Clock

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {S : Type*} [TopologicalSpace S] [ChartedSpace E S] [IsManifold 𝓘(ℝ, E) ∞ S]
  {g w : ℝ → ℝ} {β : DifferentialForm 𝓘(ℝ, E) S ∞ (Fin 2) ℝ}

/-! ### The energy -/

/-- **The energy of a stage switched by a clock torus**: `g(τ₂) + G(s) w(τ₁)`. -/
noncomputable def clockEnergy (G : S → ℝ) (hw : Function.Periodic w 1)
    (hg : Function.Periodic g 1) (p : S × KTorus) : ℝ :=
  torusPotential hg p.2 + G p.1 * torusWindow hw p.2

omit [TopologicalSpace S] [ChartedSpace E S] [IsManifold 𝓘(ℝ, E) ∞ S] in
theorem clockEnergy_eq (G : S → ℝ) (hw : Function.Periodic w 1) (hg : Function.Periodic g 1) :
    clockEnergy G hw hg
      = (fun p : S × KTorus => torusPotential hg p.2)
        + fun p : S × KTorus => G p.1 * torusWindow hw p.2 :=
  rfl

omit [IsManifold 𝓘(ℝ, E) ∞ S] in
theorem contMDiff_clockTerm (hg : Function.Periodic g 1) (hcg : ContDiff ℝ ∞ g) :
    ContMDiff 𝓘(ℝ, E × (ℝ × ℝ)) 𝓘(ℝ, ℝ) ∞ (fun p : S × KTorus => torusPotential hg p.2) :=
  (contMDiff_torusPotential hg hcg).comp
    (Prod.contMDiff_snd_self (E := E) (F := ℝ × ℝ) (M := S) (N := KTorus))

omit [IsManifold 𝓘(ℝ, E) ∞ S] in
theorem contMDiff_windowTerm {G : S → ℝ} (hG : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, ℝ) ∞ G)
    (hw : Function.Periodic w 1) (hcw : ContDiff ℝ ∞ w) :
    ContMDiff 𝓘(ℝ, E × (ℝ × ℝ)) 𝓘(ℝ, ℝ) ∞
      (fun p : S × KTorus => G p.1 * torusWindow hw p.2) :=
  (hG.comp (Prod.contMDiff_fst_self (E := E) (F := ℝ × ℝ) (M := S) (N := KTorus))).mul
    ((contMDiff_torusWindow hw hcw).comp
      (Prod.contMDiff_snd_self (E := E) (F := ℝ × ℝ) (M := S) (N := KTorus)))

omit [IsManifold 𝓘(ℝ, E) ∞ S] in
/-- The clocked energy is `C^∞`. -/
theorem contMDiff_clockEnergy {G : S → ℝ} (hG : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, ℝ) ∞ G)
    (hw : Function.Periodic w 1) (hcw : ContDiff ℝ ∞ w) (hg : Function.Periodic g 1)
    (hcg : ContDiff ℝ ∞ g) :
    ContMDiff 𝓘(ℝ, E × (ℝ × ℝ)) 𝓘(ℝ, ℝ) ∞ (clockEnergy G hw hg) := by
  rw [clockEnergy_eq]
  exact (contMDiff_clockTerm hg hcg).add (contMDiff_windowTerm hG hw hcw)

/-! ### The Hamiltonian vector field -/

/-- **The clock's own term**: `ι_X (stepForm β) = d(g(τ₂))` for `X = (0, (g'(τ₂), 0))`. -/
theorem isHamiltonianVectorField_clockTerm (hg : Function.Periodic g 1)
    (hd : Differentiable ℝ g) :
    IsHamiltonianVectorField (fun p => stepForm β p)
      (fun p : S × KTorus =>
        (((0 : E), ((hg.deriv_periodic.lift p.2.2, 0) : ℝ × ℝ)) :
          TangentSpace 𝓘(ℝ, E × (ℝ × ℝ)) p))
      (fun p => torusPotential hg p.2) := by
  intro p v
  have hb := (hasMFDerivAt_torusPotential hg hd p.2).comp p
    (Prod.hasMFDerivAt_snd_self (E := E) (F := ℝ × ℝ) p)
  have hb' : HasMFDerivAt 𝓘(ℝ, E × (ℝ × ℝ)) 𝓘(ℝ, ℝ)
      (fun q : S × KTorus => torusPotential hg q.2) p _ := hb
  beta_reduce
  rw [hb'.mfderiv]
  have h1 : (stepForm β p)
      ![(((0 : E), ((hg.deriv_periodic.lift p.2.2, 0) : ℝ × ℝ)) :
          TangentSpace 𝓘(ℝ, E × (ℝ × ℝ)) p), v]
      = toFlat (β p.1) ![(0 : E), (v : E × (ℝ × ℝ)).1]
        + TorusForm.areaForm
          ![((hg.deriv_periodic.lift p.2.2, 0) : ℝ × ℝ), (v : E × (ℝ × ℝ)).2] :=
    ContinuousAlternatingMap.prodSum_pair (toFlat (β p.1)) TorusForm.areaForm _ _
  have hz : toFlat (β p.1) ![(0 : E), (v : E × (ℝ × ℝ)).1] = 0 :=
    ContinuousMultilinearMap.map_coord_zero _ 0 rfl
  rw [h1, hz, zero_add, TorusForm.areaForm_apply]
  show hg.deriv_periodic.lift p.2.2 * (v : E × (ℝ × ℝ)).2.2 - 0 * (v : E × (ℝ × ℝ)).2.1
    = (v : E × (ℝ × ℝ)).2.2 * hg.deriv_periodic.lift p.2.2
  ring

/-- ★ **The window's term**: `ι_X (stepForm β) = d(G w(τ₁))` for
`X = (w(τ₁) X_G, (0, −G w'(τ₁)))`. -/
theorem isHamiltonianVectorField_windowTerm {XG : ∀ s : S, TangentSpace 𝓘(ℝ, E) s}
    {G : S → ℝ} (hG : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, ℝ) ∞ G)
    (hXG : IsHamiltonianVectorField (fun s => β s) XG G) (hw : Function.Periodic w 1)
    (hd : Differentiable ℝ w) :
    IsHamiltonianVectorField (fun p => stepForm β p)
      (fun p : S × KTorus =>
        (((torusWindow hw p.2 • XG p.1 : E),
          ((0, -(G p.1 * hw.deriv_periodic.lift p.2.1)) : ℝ × ℝ)) :
          TangentSpace 𝓘(ℝ, E × (ℝ × ℝ)) p))
      (fun p => G p.1 * torusWindow hw p.2) := by
  intro p v
  have ha := ((hG p.1).mdifferentiableAt (by simp)).hasMFDerivAt.comp p
    (Prod.hasMFDerivAt_fst_self (E := E) (F := ℝ × ℝ) p)
  have hb := (hasMFDerivAt_torusWindow hw hd p.2).comp p
    (Prod.hasMFDerivAt_snd_self (E := E) (F := ℝ × ℝ) p)
  have hprod : HasMFDerivAt 𝓘(ℝ, E × (ℝ × ℝ)) 𝓘(ℝ, ℝ)
      (fun q : S × KTorus => G q.1 * torusWindow hw q.2) p _ := ha.mul hb
  beta_reduce
  rw [hprod.mfderiv]
  have hX := hXG p.1 (v : E × (ℝ × ℝ)).1
  have h1 : (stepForm β p)
      ![(((torusWindow hw p.2 • XG p.1 : E),
          ((0, -(G p.1 * hw.deriv_periodic.lift p.2.1)) : ℝ × ℝ)) :
          TangentSpace 𝓘(ℝ, E × (ℝ × ℝ)) p), v]
      = toFlat (β p.1) ![(torusWindow hw p.2 • XG p.1 : E), (v : E × (ℝ × ℝ)).1]
        + TorusForm.areaForm
          ![((0, -(G p.1 * hw.deriv_periodic.lift p.2.1)) : ℝ × ℝ), (v : E × (ℝ × ℝ)).2] :=
    ContinuousAlternatingMap.prodSum_pair (toFlat (β p.1)) TorusForm.areaForm _ _
  rw [h1]
  have h3 : toFlat (β p.1) ![(torusWindow hw p.2 • XG p.1 : E), (v : E × (ℝ × ℝ)).1]
      = torusWindow hw p.2 * toFlat (β p.1) ![(XG p.1 : E), (v : E × (ℝ × ℝ)).1] :=
    apply_smul_left (fun s : S => β s) p.1 _ _ _
  have h4 : toFlat (β p.1) ![(XG p.1 : E), (v : E × (ℝ × ℝ)).1]
      = mfderiv 𝓘(ℝ, E) 𝓘(ℝ, ℝ) G p.1 (v : E × (ℝ × ℝ)).1 := hX
  rw [h3, h4, TorusForm.areaForm_apply]
  set D : ℝ := mfderiv 𝓘(ℝ, E) 𝓘(ℝ, ℝ) G p.1 (v : E × (ℝ × ℝ)).1 with hD
  show torusWindow hw p.2 * D
      + (0 * (v : E × (ℝ × ℝ)).2.2
        - -(G p.1 * hw.deriv_periodic.lift p.2.1) * (v : E × (ℝ × ℝ)).2.1)
    = G p.1 * ((v : E × (ℝ × ℝ)).2.1 * hw.deriv_periodic.lift p.2.1)
      + torusWindow hw p.2 * D
  ring

/-- ★ **`ι_X (stepForm β) = d(clockEnergy G)`** for
`X = (w(τ₁) X_G, (g'(τ₂), −G w'(τ₁)))`. -/
theorem isHamiltonianVectorField_clockEnergy {XG : ∀ s : S, TangentSpace 𝓘(ℝ, E) s}
    {G : S → ℝ} (hG : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, ℝ) ∞ G)
    (hXG : IsHamiltonianVectorField (fun s => β s) XG G) (hw : Function.Periodic w 1)
    (hcw : ContDiff ℝ ∞ w) (hg : Function.Periodic g 1) (hcg : ContDiff ℝ ∞ g) :
    IsHamiltonianVectorField (fun p => stepForm β p)
      (fun p : S × KTorus =>
        (((torusWindow hw p.2 • XG p.1 : E),
          ((hg.deriv_periodic.lift p.2.2, -(G p.1 * hw.deriv_periodic.lift p.2.1)) : ℝ × ℝ)) :
          TangentSpace 𝓘(ℝ, E × (ℝ × ℝ)) p))
      (clockEnergy G hw hg) := by
  have hC := isHamiltonianVectorField_clockTerm (β := β) hg (hcg.differentiable (by simp))
  have hW := isHamiltonianVectorField_windowTerm (β := β) hG hXG hw
    (hcw.differentiable (by simp))
  have hdiffC : ∀ p : S × KTorus, MDifferentiableAt 𝓘(ℝ, E × (ℝ × ℝ)) 𝓘(ℝ, ℝ)
      (fun p : S × KTorus => torusPotential hg p.2) p := fun p =>
    (contMDiff_clockTerm hg hcg p).mdifferentiableAt (by simp)
  have hdiffW : ∀ p : S × KTorus, MDifferentiableAt 𝓘(ℝ, E × (ℝ × ℝ)) 𝓘(ℝ, ℝ)
      (fun p : S × KTorus => G p.1 * torusWindow hw p.2) p := fun p =>
    (contMDiff_windowTerm hG hw hcw p).mdifferentiableAt (by simp)
  have hfield : (fun p : S × KTorus =>
        (((torusWindow hw p.2 • XG p.1 : E),
          ((hg.deriv_periodic.lift p.2.2, -(G p.1 * hw.deriv_periodic.lift p.2.1)) : ℝ × ℝ)) :
          TangentSpace 𝓘(ℝ, E × (ℝ × ℝ)) p))
      = fun p : S × KTorus =>
        (((0 : E), ((hg.deriv_periodic.lift p.2.2, 0) : ℝ × ℝ)) :
          TangentSpace 𝓘(ℝ, E × (ℝ × ℝ)) p)
          + (((torusWindow hw p.2 • XG p.1 : E),
            ((0, -(G p.1 * hw.deriv_periodic.lift p.2.1)) : ℝ × ℝ)) :
            TangentSpace 𝓘(ℝ, E × (ℝ × ℝ)) p) := by
    funext p
    show (((torusWindow hw p.2 • XG p.1 : E),
          ((hg.deriv_periodic.lift p.2.2, -(G p.1 * hw.deriv_periodic.lift p.2.1)) : ℝ × ℝ)) :
          E × (ℝ × ℝ))
      = (((0 : E), ((hg.deriv_periodic.lift p.2.2, 0) : ℝ × ℝ)) : E × (ℝ × ℝ))
        + (((torusWindow hw p.2 • XG p.1 : E),
          ((0, -(G p.1 * hw.deriv_periodic.lift p.2.1)) : ℝ × ℝ)) : E × (ℝ × ℝ))
    exact Prod.ext (zero_add _).symm (Prod.ext (add_zero _).symm (zero_add _).symm)
  rw [hfield, clockEnergy_eq]
  exact hC.add hW hdiffC hdiffW

/-! ### An energy is constant along its own flow -/

variable [FiniteDimensional ℝ E] [CompactSpace S] [T2Space S]

/-- **An energy is constant along its own Hamiltonian flow.** -/
theorem hamiltonianFlow_energy_eq (hβ : β.IsSymplectic) {G : S → ℝ}
    (hG : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, ℝ) ∞ G) (t : ℝ) (s : S) :
    G (hβ.hamiltonianFlow hG t s) = G s := by
  have hXG := hβ.hamiltonianVectorField_isHamiltonianVectorField G
  have hΦ : IsMIntegralCurve (fun u : ℝ => hβ.hamiltonianFlow hG u s)
      (hβ.hamiltonianVectorField G) := isMIntegralCurve_integralFlow _ s
  have hconst := hXG.comp_eq_of_isMIntegralCurve hΦ
    (fun x => (hG x).mdifferentiableAt (by simp)) t 0
  rw [hconst]
  exact congrArg G (integralFlow_zero _ s)

/-! ### The flow in closed form -/

/-- ★★★ **The flow of a stage switched by a clock, in closed form.** From the arena point `s`
and the clock angles `(a₀, b₀)`, if the slope of `g` is `κ` at every value that
`b₀ − G(s) (w(a₀ + κ r) − w(a₀)) / κ` takes, then at time `t` the arena is at the flow of `G`
run for the exposure `∫₀ᵗ w(a₀ + κ u) du`, the clock's first angle is `a₀ + κ t`, and its
second is `b₀ − G(s) (w(a₀ + κ t) − w(a₀)) / κ`. -/
theorem hamiltonianFlow_clockEnergy (hβ : β.IsSymplectic) {G : S → ℝ}
    (hG : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, ℝ) ∞ G) (hw : Function.Periodic w 1) (hcw : ContDiff ℝ ∞ w)
    (hg : Function.Periodic g 1) (hcg : ContDiff ℝ ∞ g) {κ : ℝ} (hκ : κ ≠ 0) (s : S)
    (a₀ b₀ : ℝ)
    (hslope : ∀ r : ℝ, hg.deriv_periodic.lift
      ((b₀ - G s * (w (a₀ + κ * r) - w a₀) / κ : ℝ) : AddCircle (1 : ℝ)) = κ) (t : ℝ) :
    (stepForm_isSymplectic hβ).hamiltonianFlow (contMDiff_clockEnergy hG hw hcw hg hcg) t
        (s, ((a₀ : AddCircle (1 : ℝ)), (b₀ : AddCircle (1 : ℝ))))
      = (hβ.hamiltonianFlow hG (∫ u in (0 : ℝ)..t, w (a₀ + κ * u)) s,
          (((a₀ + κ * t : ℝ) : AddCircle (1 : ℝ)),
            ((b₀ - G s * (w (a₀ + κ * t) - w a₀) / κ : ℝ) : AddCircle (1 : ℝ)))) := by
  have hXG := hβ.hamiltonianVectorField_isHamiltonianVectorField G
  have hΦ : IsMIntegralCurve (fun u : ℝ => hβ.hamiltonianFlow hG u s)
      (hβ.hamiltonianVectorField G) := isMIntegralCurve_integralFlow _ s
  have hwc : Continuous fun u : ℝ => w (a₀ + κ * u) :=
    hcw.continuous.comp (continuous_const.add (continuous_const.mul continuous_id))
  have hexp : ∀ r : ℝ, HasDerivAt (fun r : ℝ => ∫ u in (0 : ℝ)..r, w (a₀ + κ * u))
      (w (a₀ + κ * r)) r := fun r =>
    intervalIntegral.integral_hasDerivAt_right (hwc.intervalIntegrable 0 r)
      (hwc.stronglyMeasurableAtFilter volume _) hwc.continuousAt
  have hwd : ∀ x : ℝ, HasDerivAt w (deriv w x) x := fun x =>
    ((hcw.differentiable (by simp)) x).hasDerivAt
  have hγ : IsMIntegralCurve
      (fun r : ℝ => ((hβ.hamiltonianFlow hG (∫ u in (0 : ℝ)..r, w (a₀ + κ * u)) s,
        (((a₀ + κ * r : ℝ) : AddCircle (1 : ℝ)),
          ((b₀ - G s * (w (a₀ + κ * r) - w a₀) / κ : ℝ) : AddCircle (1 : ℝ)))) : S × KTorus))
      ((stepForm_isSymplectic hβ).hamiltonianVectorField (clockEnergy G hw hg)) := by
    rw [← (isHamiltonianVectorField_clockEnergy (β := β) hG hXG hw hcw hg
      hcg).eq_isSymplectic_hamiltonianVectorField (stepForm_isSymplectic hβ)]
    intro r
    have hS : HasMFDerivAt 𝓘(ℝ, ℝ) 𝓘(ℝ, E)
        (fun r : ℝ => hβ.hamiltonianFlow hG (∫ u in (0 : ℝ)..r, w (a₀ + κ * u)) s) r _ :=
      (hΦ (∫ u in (0 : ℝ)..r, w (a₀ + κ * u))).comp r (hexp r).hasFDerivAt.hasMFDerivAt
    have h1d : HasDerivAt (fun r : ℝ => a₀ + κ * r) κ r := by
      simpa using ((hasDerivAt_id r).const_mul κ).const_add a₀
    have h2d : HasDerivAt (fun r : ℝ => b₀ - G s * (w (a₀ + κ * r) - w a₀) / κ)
        (-(G s * deriv w (a₀ + κ * r))) r := by
      have hin : HasDerivAt (fun r : ℝ => w (a₀ + κ * r)) (deriv w (a₀ + κ * r) * κ) r :=
        (hwd (a₀ + κ * r)).comp r h1d
      have h := (((hin.sub_const (w a₀)).const_mul (G s)).div_const κ).const_sub b₀
      convert h using 1
      field_simp
    have hψ₁ : HasMFDerivAt 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ)
        (fun r : ℝ => ((a₀ + κ * r : ℝ) : AddCircle (1 : ℝ))) r
        ((1 : ℝ →L[ℝ] ℝ).smulRight κ) := AddCircle.hasMFDerivAt_coe_comp h1d
    have hψ₂ : HasMFDerivAt 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ)
        (fun r : ℝ => ((b₀ - G s * (w (a₀ + κ * r) - w a₀) / κ : ℝ) : AddCircle (1 : ℝ))) r
        ((1 : ℝ →L[ℝ] ℝ).smulRight (-(G s * deriv w (a₀ + κ * r)))) :=
      AddCircle.hasMFDerivAt_coe_comp h2d
    have h := hS.prodMk_self (hψ₁.prodMk_self hψ₂)
    refine h.congr_deriv ?_
    have hGc := hamiltonianFlow_energy_eq hβ hG (∫ u in (0 : ℝ)..r, w (a₀ + κ * u)) s
    refine ContinuousLinearMap.ext fun a => Prod.ext ?_ (Prod.ext ?_ ?_)
    · show ((1 : ℝ →L[ℝ] ℝ) a * w (a₀ + κ * r)) • (hβ.hamiltonianVectorField G
          (hβ.hamiltonianFlow hG (∫ u in (0 : ℝ)..r, w (a₀ + κ * u)) s) : E)
        = ((1 : ℝ →L[ℝ] ℝ) a) • (w (a₀ + κ * r) • (hβ.hamiltonianVectorField G
          (hβ.hamiltonianFlow hG (∫ u in (0 : ℝ)..r, w (a₀ + κ * u)) s) : E))
      rw [mul_smul]
    · show ((1 : ℝ →L[ℝ] ℝ) a) • κ = ((1 : ℝ →L[ℝ] ℝ) a) • hg.deriv_periodic.lift
          ((b₀ - G s * (w (a₀ + κ * r) - w a₀) / κ : ℝ) : AddCircle (1 : ℝ))
      rw [hslope r]
    · show ((1 : ℝ →L[ℝ] ℝ) a) • (-(G s * deriv w (a₀ + κ * r)))
        = ((1 : ℝ →L[ℝ] ℝ) a) • (-(G (hβ.hamiltonianFlow hG
          (∫ u in (0 : ℝ)..r, w (a₀ + κ * u)) s) * deriv w (a₀ + κ * r)))
      rw [hGc]
  have h0 : ((hβ.hamiltonianFlow hG (∫ u in (0 : ℝ)..(0 : ℝ), w (a₀ + κ * u)) s,
      (((a₀ + κ * 0 : ℝ) : AddCircle (1 : ℝ)),
        ((b₀ - G s * (w (a₀ + κ * 0) - w a₀) / κ : ℝ) : AddCircle (1 : ℝ)))) : S × KTorus)
      = (s, ((a₀ : AddCircle (1 : ℝ)), (b₀ : AddCircle (1 : ℝ)))) := by
    rw [intervalIntegral.integral_same, mul_zero, add_zero, sub_self, mul_zero, zero_div,
      sub_zero]
    exact Prod.ext (integralFlow_zero (hβ.contMDiff_hamiltonianVectorField_tangent hG) s) rfl
  have h := integralFlow_eq_of_isMIntegralCurve
    ((stepForm_isSymplectic hβ).contMDiff_hamiltonianVectorField_tangent
      (contMDiff_clockEnergy hG hw hcw hg hcg)) hγ h0
  rw [IsSymplectic.hamiltonianFlow, ← congrFun h t]

/-- ★★ **The arena does not move while the window is shut.** Under the slope hypothesis, if the
window is `0` at the clock's angle at every time between `t₁` and `t₂`, the arena is at the same
point at `t₁` and at `t₂`. -/
theorem hamiltonianFlow_clockEnergy_fst_eq_of_shut (hβ : β.IsSymplectic) {G : S → ℝ}
    (hG : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, ℝ) ∞ G) (hw : Function.Periodic w 1) (hcw : ContDiff ℝ ∞ w)
    (hg : Function.Periodic g 1) (hcg : ContDiff ℝ ∞ g) {κ : ℝ} (hκ : κ ≠ 0) (s : S)
    (a₀ b₀ : ℝ)
    (hslope : ∀ r : ℝ, hg.deriv_periodic.lift
      ((b₀ - G s * (w (a₀ + κ * r) - w a₀) / κ : ℝ) : AddCircle (1 : ℝ)) = κ) {t₁ t₂ : ℝ}
    (hshut : ∀ u ∈ Set.uIcc t₁ t₂, w (a₀ + κ * u) = 0) :
    ((stepForm_isSymplectic hβ).hamiltonianFlow (contMDiff_clockEnergy hG hw hcw hg hcg) t₂
        (s, ((a₀ : AddCircle (1 : ℝ)), (b₀ : AddCircle (1 : ℝ))))).1
      = ((stepForm_isSymplectic hβ).hamiltonianFlow (contMDiff_clockEnergy hG hw hcw hg hcg) t₁
        (s, ((a₀ : AddCircle (1 : ℝ)), (b₀ : AddCircle (1 : ℝ))))).1 := by
  have hwc : Continuous fun u : ℝ => w (a₀ + κ * u) :=
    hcw.continuous.comp (continuous_const.add (continuous_const.mul continuous_id))
  have hz : (∫ u in t₁..t₂, w (a₀ + κ * u)) = 0 := by
    rw [intervalIntegral.integral_congr (g := fun _ => (0 : ℝ)) hshut]
    simp
  have hadd : (∫ u in (0 : ℝ)..t₂, w (a₀ + κ * u)) = ∫ u in (0 : ℝ)..t₁, w (a₀ + κ * u) := by
    rw [← intervalIntegral.integral_add_adjacent_intervals (hwc.intervalIntegrable 0 t₁)
      (hwc.intervalIntegrable t₁ t₂), hz, add_zero]
  rw [hamiltonianFlow_clockEnergy hβ hG hw hcw hg hcg hκ s a₀ b₀ hslope t₂,
    hamiltonianFlow_clockEnergy hβ hG hw hcw hg hcg hκ s a₀ b₀ hslope t₁, hadd]

end Clock

end LF4
end CSD
