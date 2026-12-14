/-
Copyright (c) 2026 Zayn Blore. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zayn Blore
-/
module

public import CsdLean4.LF4.ClockedStage
public import CsdLean4.LF4.ArenaPointerCoupledFlow

/-!
# The arena with `n + 1` pointer tori

**TERM-SCOPE(Hamiltonian)** — this module uses the *restricted* sense of "Hamiltonian";
`specs/TERMS.md` records what is backed and what is not.

**Category:** 3-Local (the Kähler arena). BACKLOG #445 (the author's programme of 2026-12-13,
"Physical origin of quantum measurement", Task 4: the chain of runs on one arena).

`LF4/PointerStep.lean` adds one torus to any compact symplectic arena and says that `n` tori are
`n` applications, with no arena indexed by `n`. This module defines that arena:

  `Tower N 0 = ℂℙᴺ × T²`,  `Tower N (n + 1) = Tower N n × T²`,

with the form `towerForm`, built by `stepForm` at each level, and symplectic at every level. It
then solves, at every level, the two couplings of the carrier to the newest torus:

* `−2⟨A⟩ − 2⟨B⟩ f(ψ₂)` (`towerCoupledEnergy`), the detector's kind;
* `−2⟨A⟩ − 2⟨B⟩ w(ψ₁)` (`towerCoupledEnergyFst`), the controlled exchange's kind.

Each acts on the carrier and the newest torus exactly as the same energy acts on the arena with
one torus, and leaves every other torus alone.

## Main results

* `hamiltonianFlow_fstEnergy` — an energy of the base, on the arena with one more torus.
* `stepEnergyFst`, `isHamiltonianVectorField_stepFst`, ★★ `hamiltonianFlow_stepEnergyFst` — the
  step whose coupling is a window of the new torus's first angle, for any base.
* `IsFlowComposite`, `IsFlowComposite.comp`, ★ `IsFlowComposite.prodMap` — a finite composition
  of Hamiltonian flows stays one on the arena with one more torus.
* `TModel`, `Tower`, `towerForm`, ★ `towerForm_isSymplectic`.
* `towerCarrier`, `setCarrier`, `towerPointers`.
* `carrierEnergy`, ★★ `hamiltonianFlow_carrierEnergy` — an energy of the carrier alone moves the
  carrier by its unitary and no torus, at every level.
* ★★★ `hamiltonianFlow_towerCoupled`, `hamiltonianFlow_towerCoupledFst` — the two couplings to
  the newest torus, at every level.

## Exact scope

* The type is built by recursion on `n`; its manifold structure at level `n + 1` is the product
  structure of level `n` and a torus. No volume is defined on it and no Liouville statement is
  made at levels above the first (`LF4/EchoLiouville.lean` has level `1`).
* The couplings are to the **newest** torus. A coupling of the carrier to an older torus is an
  energy of a lower level, lifted (`hamiltonianFlow_fstEnergy`).
* No energy here depends on two tori.

## References

`LF4/PointerStep.lean` (`stepForm`, `stepEnergy`, `hamiltonianFlow_stepEnergy`);
`LF4/ClockedStage.lean` (`isHamiltonianVectorField_windowTerm`);
`LF4/ArenaCoupledFlow.lean` (`hamiltonianFlow_coupledEnergy`, `coupledAccum`);
`LF4/ArenaPointerCoupledFlow.lean` (`hamiltonianFlow_coupledEnergyFst`);
`LF4/ArenaSymplectic.lean` (`hamiltonianFlow_sectorEnergy_schrodinger`);
`specs/BACKLOG.md` #445; `specs/future-work.md`.
-/

@[expose] public section

open Projectivization DifferentialForm MeasureTheory
open scoped Manifold ContDiff LinearAlgebra.Projectivization Matrix.Norms.L2Operator

namespace CSD
namespace LF4

noncomputable section

section Generic

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {S : Type*} [TopologicalSpace S] [ChartedSpace E S] [IsManifold 𝓘(ℝ, E) ∞ S]
  {w : ℝ → ℝ} {β : DifferentialForm 𝓘(ℝ, E) S ∞ (Fin 2) ℝ}

/-! ### An energy of the base on the arena with one more torus -/

omit [IsManifold 𝓘(ℝ, E) ∞ S] in
theorem contMDiff_fstEnergy {H : S → ℝ} (hH : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, ℝ) ∞ H) :
    ContMDiff 𝓘(ℝ, E × (ℝ × ℝ)) 𝓘(ℝ, ℝ) ∞ (fun p : S × KTorus => H p.1) :=
  hH.comp (Prod.contMDiff_fst_self (E := E) (F := ℝ × ℝ) (M := S) (N := KTorus))

theorem zero_periodic : Function.Periodic (fun _ : ℝ => (0 : ℝ)) 1 := fun _ => rfl

/-! ### The step coupled to the new torus's first angle -/

/-- **The energy with one more torus, coupled through a window of its first angle**:
`H(s) + G(s) w(ψ₁)`. -/
def stepEnergyFst (H G : S → ℝ) (hw : Function.Periodic w 1) (p : S × KTorus) : ℝ :=
  H p.1 + G p.1 * torusWindow hw p.2

omit [TopologicalSpace S] [ChartedSpace E S] [IsManifold 𝓘(ℝ, E) ∞ S] in
theorem stepEnergyFst_eq (H G : S → ℝ) (hw : Function.Periodic w 1) :
    stepEnergyFst H G hw
      = (fun p : S × KTorus => H p.1) + fun p : S × KTorus => G p.1 * torusWindow hw p.2 :=
  rfl

omit [IsManifold 𝓘(ℝ, E) ∞ S] in
theorem contMDiff_stepEnergyFst {H G : S → ℝ} (hH : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, ℝ) ∞ H)
    (hG : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, ℝ) ∞ G) (hw : Function.Periodic w 1)
    (hcw : ContDiff ℝ ∞ w) :
    ContMDiff 𝓘(ℝ, E × (ℝ × ℝ)) 𝓘(ℝ, ℝ) ∞ (stepEnergyFst H G hw) := by
  rw [stepEnergyFst_eq]
  exact (contMDiff_fstEnergy hH).add (contMDiff_windowTerm hG hw hcw)

/-- **`ι_X (stepForm β) = d(stepEnergyFst H G)`** for
`X = (X_H + w(ψ₁) X_G, (0, −G w'(ψ₁)))`. -/
theorem isHamiltonianVectorField_stepFst {XH XG : ∀ s : S, TangentSpace 𝓘(ℝ, E) s}
    {H G : S → ℝ} (hH : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, ℝ) ∞ H) (hG : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, ℝ) ∞ G)
    (hXH : IsHamiltonianVectorField (fun s => β s) XH H)
    (hXG : IsHamiltonianVectorField (fun s => β s) XG G) (hw : Function.Periodic w 1)
    (hcw : ContDiff ℝ ∞ w) :
    IsHamiltonianVectorField (fun p => stepForm β p)
      (fun p : S × KTorus =>
        (((XH p.1 + torusWindow hw p.2 • XG p.1 : E),
          ((0, -(G p.1 * hw.deriv_periodic.lift p.2.1)) : ℝ × ℝ)) :
          TangentSpace 𝓘(ℝ, E × (ℝ × ℝ)) p))
      (stepEnergyFst H G hw) := by
  have hL := isHamiltonianVectorField_stepLift (β := β) hH hXH
  have hO := isHamiltonianVectorField_windowTerm (β := β) hG hXG hw
    (hcw.differentiable (by simp))
  have hdiffL : ∀ p : S × KTorus, MDifferentiableAt 𝓘(ℝ, E × (ℝ × ℝ)) 𝓘(ℝ, ℝ)
      (fun p : S × KTorus => H p.1) p := fun p =>
    (contMDiff_fstEnergy hH p).mdifferentiableAt (by simp)
  have hdiffO : ∀ p : S × KTorus, MDifferentiableAt 𝓘(ℝ, E × (ℝ × ℝ)) 𝓘(ℝ, ℝ)
      (fun p : S × KTorus => G p.1 * torusWindow hw p.2) p := fun p =>
    (contMDiff_windowTerm hG hw hcw p).mdifferentiableAt (by simp)
  have hfield : (fun p : S × KTorus =>
        (((XH p.1 + torusWindow hw p.2 • XG p.1 : E),
          ((0, -(G p.1 * hw.deriv_periodic.lift p.2.1)) : ℝ × ℝ)) :
          TangentSpace 𝓘(ℝ, E × (ℝ × ℝ)) p))
      = fun p : S × KTorus =>
        ((XH p.1, (0 : ℝ × ℝ)) : TangentSpace 𝓘(ℝ, E × (ℝ × ℝ)) p)
          + (((torusWindow hw p.2 • XG p.1 : E),
            ((0, -(G p.1 * hw.deriv_periodic.lift p.2.1)) : ℝ × ℝ)) :
            TangentSpace 𝓘(ℝ, E × (ℝ × ℝ)) p) := by
    funext p
    show (((XH p.1 + torusWindow hw p.2 • XG p.1 : E),
          ((0, -(G p.1 * hw.deriv_periodic.lift p.2.1)) : ℝ × ℝ)) : E × (ℝ × ℝ))
      = (((XH p.1 : E), (0 : ℝ × ℝ)) : E × (ℝ × ℝ))
        + (((torusWindow hw p.2 • XG p.1 : E),
          ((0, -(G p.1 * hw.deriv_periodic.lift p.2.1)) : ℝ × ℝ)) : E × (ℝ × ℝ))
    exact Prod.ext rfl (Prod.ext (zero_add _).symm (zero_add _).symm)
  rw [hfield, stepEnergyFst_eq]
  exact hL.add hO hdiffL hdiffO

variable [FiniteDimensional ℝ E] [CompactSpace S] [T2Space S]

/-- **An energy of the base, on the arena with one more torus**: the base moves by its own flow
and the new torus does not move. -/
theorem hamiltonianFlow_fstEnergy (hβ : β.IsSymplectic) {H : S → ℝ}
    (hH : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, ℝ) ∞ H) (t : ℝ) (s : S) (ψ : KTorus) :
    (stepForm_isSymplectic hβ).hamiltonianFlow (contMDiff_fstEnergy hH) t (s, ψ)
      = (hβ.hamiltonianFlow hH t s, ψ) := by
  rw [hamiltonianFlow_congr (stepForm_isSymplectic hβ)
      (H' := stepEnergy H (fun _ => 0) zero_periodic) (by funext p; simp [stepEnergy]) _
      (contMDiff_stepEnergy hH contMDiff_const zero_periodic contDiff_const),
    hamiltonianFlow_stepEnergy hβ hH contMDiff_const zero_periodic contDiff_const t s ψ,
    hamiltonianFlow_congr hβ (H' := H) (by funext p; simp) _ hH]
  simp

/-- ★★ **The flow of the step coupled to the new torus's first angle.** The base moves by the
base's flow of `H + w(ψ₁) G`, `ψ₁` is fixed, and `ψ₂` moves back by `w'(ψ₁)` times the
accumulated `G` along that orbit. -/
theorem hamiltonianFlow_stepEnergyFst (hβ : β.IsSymplectic) {H G : S → ℝ}
    (hH : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, ℝ) ∞ H) (hG : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, ℝ) ∞ G)
    (hw : Function.Periodic w 1) (hcw : ContDiff ℝ ∞ w) (t : ℝ) (s : S) (ψ : KTorus) :
    (stepForm_isSymplectic hβ).hamiltonianFlow (contMDiff_stepEnergyFst hH hG hw hcw) t (s, ψ)
      = (hβ.hamiltonianFlow (contMDiff_add_const_smul hH hG (hw.lift ψ.1)) t s,
          (ψ.1, ψ.2 - ((hw.deriv_periodic.lift ψ.1 * ∫ u in (0 : ℝ)..t,
              G (hβ.hamiltonianFlow (contMDiff_add_const_smul hH hG (hw.lift ψ.1)) u s) : ℝ) :
            AddCircle (1 : ℝ)))) := by
  obtain ⟨b₀, hb₀⟩ := QuotientAddGroup.mk_surjective ψ.2
  set c : ℝ := hw.lift ψ.1 with hc
  have hHd : ∀ x : S, MDifferentiableAt 𝓘(ℝ, E) 𝓘(ℝ, ℝ) H x := fun x =>
    (hH x).mdifferentiableAt (by simp)
  have hGd : ∀ x : S, MDifferentiableAt 𝓘(ℝ, E) 𝓘(ℝ, ℝ) G x := fun x =>
    (hG x).mdifferentiableAt (by simp)
  have hcGd : ∀ x : S, MDifferentiableAt 𝓘(ℝ, E) 𝓘(ℝ, ℝ) (c • G) x := fun x =>
    have h : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, ℝ) ∞ (fun s : S => c * G s) := contMDiff_const.mul hG
    (h x).mdifferentiableAt (by simp)
  have hXH := hβ.hamiltonianVectorField_isHamiltonianVectorField H
  have hXG := hβ.hamiltonianVectorField_isHamiltonianVectorField G
  have hbase : (fun x : S => hβ.hamiltonianVectorField H x + c • hβ.hamiltonianVectorField G x)
      = hβ.hamiltonianVectorField (H + c • G) :=
    (hXH.add (hXG.smul c hGd) hHd hcGd).eq_isSymplectic_hamiltonianVectorField hβ
  have hΦ : IsMIntegralCurve
      (fun u : ℝ => hβ.hamiltonianFlow (contMDiff_add_const_smul hH hG c) u s)
      (hβ.hamiltonianVectorField (H + c • G)) :=
    isMIntegralCurve_integralFlow _ s
  rw [← hbase] at hΦ
  have hΦc : Continuous fun u : ℝ =>
      hβ.hamiltonianFlow (contMDiff_add_const_smul hH hG c) u s :=
    continuous_iff_continuousAt.2 fun u => (hΦ u).continuousAt
  have hGc : Continuous fun u : ℝ =>
      G (hβ.hamiltonianFlow (contMDiff_add_const_smul hH hG c) u s) :=
    hG.continuous.comp hΦc
  have hacc : ∀ r : ℝ, HasDerivAt
      (fun r : ℝ => ∫ u in (0 : ℝ)..r,
        G (hβ.hamiltonianFlow (contMDiff_add_const_smul hH hG c) u s))
      (G (hβ.hamiltonianFlow (contMDiff_add_const_smul hH hG c) r s)) r := fun r =>
    intervalIntegral.integral_hasDerivAt_right (hGc.intervalIntegrable 0 r)
      (hGc.stronglyMeasurableAtFilter volume _) hGc.continuousAt
  have hγ : IsMIntegralCurve
      (fun r : ℝ => ((hβ.hamiltonianFlow (contMDiff_add_const_smul hH hG c) r s,
        (ψ.1, (((b₀ - hw.deriv_periodic.lift ψ.1 * ∫ u in (0 : ℝ)..r,
          G (hβ.hamiltonianFlow (contMDiff_add_const_smul hH hG c) u s) : ℝ) :
          AddCircle (1 : ℝ))))) : S × KTorus))
      ((stepForm_isSymplectic hβ).hamiltonianVectorField (stepEnergyFst H G hw)) := by
    rw [← (isHamiltonianVectorField_stepFst (β := β) hH hG hXH hXG hw
      hcw).eq_isSymplectic_hamiltonianVectorField (stepForm_isSymplectic hβ)]
    intro r
    have hS := hΦ r
    have hψ₁ : HasMFDerivAt 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ) (fun _ : ℝ => ψ.1) r
        (0 : TangentSpace 𝓘(ℝ, ℝ) r →L[ℝ] TangentSpace 𝓘(ℝ, ℝ) ψ.1) :=
      hasMFDerivAt_const ψ.1 r
    have hψ₂ : HasMFDerivAt 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ)
        (fun r : ℝ => (((b₀ - hw.deriv_periodic.lift ψ.1 * ∫ u in (0 : ℝ)..r,
          G (hβ.hamiltonianFlow (contMDiff_add_const_smul hH hG c) u s) : ℝ) :
          AddCircle (1 : ℝ)))) r
        ((1 : ℝ →L[ℝ] ℝ).smulRight (-(hw.deriv_periodic.lift ψ.1
          * G (hβ.hamiltonianFlow (contMDiff_add_const_smul hH hG c) r s)))) :=
      AddCircle.hasMFDerivAt_coe_comp (((hacc r).const_mul _).const_sub b₀)
    have h := hS.prodMk_self (hψ₁.prodMk_self hψ₂)
    refine h.congr_deriv ?_
    refine ContinuousLinearMap.ext fun a => Prod.ext ?_ (Prod.ext ?_ ?_)
    · rfl
    · show (0 : ℝ) = ((1 : ℝ →L[ℝ] ℝ) a) • (0 : ℝ)
      rw [smul_zero]
    · show ((1 : ℝ →L[ℝ] ℝ) a) • (-(hw.deriv_periodic.lift ψ.1
          * G (hβ.hamiltonianFlow (contMDiff_add_const_smul hH hG c) r s)))
        = ((1 : ℝ →L[ℝ] ℝ) a) • (-(G (hβ.hamiltonianFlow (contMDiff_add_const_smul hH hG c) r s)
          * hw.deriv_periodic.lift ψ.1))
      rw [mul_comm]
  have h0 : ((hβ.hamiltonianFlow (contMDiff_add_const_smul hH hG c) 0 s,
      (ψ.1, (((b₀ - hw.deriv_periodic.lift ψ.1 * ∫ u in (0 : ℝ)..(0 : ℝ),
        G (hβ.hamiltonianFlow (contMDiff_add_const_smul hH hG c) u s) : ℝ) :
        AddCircle (1 : ℝ))))) : S × KTorus) = (s, ψ) := by
    rw [intervalIntegral.integral_same, mul_zero, sub_zero, hb₀]
    exact Prod.ext (integralFlow_zero (hβ.contMDiff_hamiltonianVectorField_tangent
      (contMDiff_add_const_smul hH hG c)) s) rfl
  have h := integralFlow_eq_of_isMIntegralCurve
    ((stepForm_isSymplectic hβ).contMDiff_hamiltonianVectorField_tangent
      (contMDiff_stepEnergyFst hH hG hw hcw)) hγ h0
  rw [IsSymplectic.hamiltonianFlow, ← congrFun h t, AddCircle.coe_sub, hb₀]

/-! ### Finite compositions of Hamiltonian flows -/

/-- **A finite composition of Hamiltonian flows** of smooth energies of one symplectic arena. -/
inductive IsFlowComposite (hβ : β.IsSymplectic) : (S → S) → Prop
  | id : IsFlowComposite hβ id
  | flow {H : S → ℝ} (hH : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, ℝ) ∞ H) (t : ℝ) {Φ : S → S} :
      IsFlowComposite hβ Φ → IsFlowComposite hβ (hβ.hamiltonianFlow hH t ∘ Φ)

theorem IsFlowComposite.comp {hβ : β.IsSymplectic} {Ψ Φ : S → S}
    (hΨ : IsFlowComposite hβ Ψ) (hΦ : IsFlowComposite hβ Φ) : IsFlowComposite hβ (Ψ ∘ Φ) := by
  induction hΨ with
  | id => exact hΦ
  | flow hH t _ ih => exact IsFlowComposite.flow hH t ih

/-- ★ **A composition of flows of the base is one on the arena with one more torus**, acting as
itself on the base and as the identity on the new torus. -/
theorem IsFlowComposite.prodMap {hβ : β.IsSymplectic} {Φ : S → S}
    (hΦ : IsFlowComposite hβ Φ) :
    IsFlowComposite (stepForm_isSymplectic hβ) (Prod.map Φ (_root_.id : KTorus → KTorus)) := by
  induction hΦ with
  | id =>
    rw [Prod.map_id]
    exact IsFlowComposite.id
  | @flow H hH t Φ _ ih =>
    have h : Prod.map (hβ.hamiltonianFlow hH t ∘ Φ) (_root_.id : KTorus → KTorus)
        = (stepForm_isSymplectic hβ).hamiltonianFlow (contMDiff_fstEnergy hH) t
          ∘ Prod.map Φ (_root_.id : KTorus → KTorus) := by
      funext p
      exact (hamiltonianFlow_fstEnergy hβ hH t (Φ p.1) p.2).symm
    rw [h]
    exact IsFlowComposite.flow _ t ih

end Generic

/-! ### The arena with `n + 1` pointer tori -/

section Tower

variable (N : ℕ)

/-- The model space of the arena with `n + 1` tori. -/
def TModel : ℕ → Type
  | 0 => ArenaModel N
  | n + 1 => TModel n × (ℝ × ℝ)

/-- **The arena with `n + 1` pointer tori**: `ℂℙᴺ × T²` with `n` more tori. -/
def Tower : ℕ → Type
  | 0 => KSigma (N + 1)
  | n + 1 => Tower n × KTorus

instance instNormedAddCommGroupTModel : ∀ n, NormedAddCommGroup (TModel N n)
  | 0 => inferInstanceAs (NormedAddCommGroup (ArenaModel N))
  | n + 1 => letI := instNormedAddCommGroupTModel n
    inferInstanceAs (NormedAddCommGroup (TModel N n × (ℝ × ℝ)))

instance instNormedSpaceTModel : ∀ n, NormedSpace ℝ (TModel N n)
  | 0 => inferInstanceAs (NormedSpace ℝ (ArenaModel N))
  | n + 1 => letI := instNormedSpaceTModel n
    inferInstanceAs (NormedSpace ℝ (TModel N n × (ℝ × ℝ)))

instance instFiniteDimensionalTModel : ∀ n, FiniteDimensional ℝ (TModel N n)
  | 0 => inferInstanceAs (FiniteDimensional ℝ (ArenaModel N))
  | n + 1 => letI := instFiniteDimensionalTModel n
    inferInstanceAs (FiniteDimensional ℝ (TModel N n × (ℝ × ℝ)))

instance instTopologicalSpaceTower : ∀ n, TopologicalSpace (Tower N n)
  | 0 => inferInstanceAs (TopologicalSpace (KSigma (N + 1)))
  | n + 1 => letI := instTopologicalSpaceTower n
    inferInstanceAs (TopologicalSpace (Tower N n × KTorus))

instance instChartedSpaceTower : ∀ n, ChartedSpace (TModel N n) (Tower N n)
  | 0 => inferInstanceAs (ChartedSpace (ArenaModel N) (KSigma (N + 1)))
  | n + 1 => letI := instChartedSpaceTower n
    inferInstanceAs (ChartedSpace (TModel N n × (ℝ × ℝ)) (Tower N n × KTorus))

instance instIsManifoldTower : ∀ n, IsManifold 𝓘(ℝ, TModel N n) ∞ (Tower N n)
  | 0 => inferInstanceAs (IsManifold 𝓘(ℝ, ArenaModel N) ∞ (KSigma (N + 1)))
  | n + 1 => letI := instIsManifoldTower n
    inferInstanceAs (IsManifold 𝓘(ℝ, TModel N n × (ℝ × ℝ)) ∞ (Tower N n × KTorus))

instance instCompactSpaceTower : ∀ n, CompactSpace (Tower N n)
  | 0 => inferInstanceAs (CompactSpace (KSigma (N + 1)))
  | n + 1 => letI := instCompactSpaceTower n
    inferInstanceAs (CompactSpace (Tower N n × KTorus))

instance instT2SpaceTower : ∀ n, T2Space (Tower N n)
  | 0 => inferInstanceAs (T2Space (KSigma (N + 1)))
  | n + 1 => letI := instT2SpaceTower n
    inferInstanceAs (T2Space (Tower N n × KTorus))

/-- **The form of the arena with `n + 1` tori**: the arena's form and `dψ₁ ∧ dψ₂` for each added
torus. -/
def towerForm : ∀ n, DifferentialForm 𝓘(ℝ, TModel N n) (Tower N n) ∞ (Fin 2) ℝ
  | 0 => arenaForm N
  | n + 1 => stepForm (towerForm n)

/-- ★ **The arena with `n + 1` tori is symplectic.** -/
theorem towerForm_isSymplectic : ∀ n, (towerForm N n).IsSymplectic
  | 0 => arenaForm_isSymplectic N
  | n + 1 => stepForm_isSymplectic (towerForm_isSymplectic n)

/-! ### The carrier and the pointers -/

/-- The carrier's ray. -/
def towerCarrier : ∀ n, Tower N n → CPN (N + 1)
  | 0 => fun z => (z : KSigma (N + 1)).1
  | n + 1 => fun z => towerCarrier n (z : Tower N n × KTorus).1

/-- The point with the carrier's ray replaced and every torus kept. -/
def setCarrier : ∀ n, CPN (N + 1) → Tower N n → Tower N n
  | 0 => fun x z => ((x, (z : KSigma (N + 1)).2) : KSigma (N + 1))
  | n + 1 => fun x z =>
    ((setCarrier n x (z : Tower N n × KTorus).1, (z : Tower N n × KTorus).2) :
      Tower N n × KTorus)

/-- The `n + 1` pointer pairs, the oldest first. -/
def towerPointers : ∀ n, Tower N n → Fin (n + 1) → KTorus
  | 0 => fun z _ => (z : KSigma (N + 1)).2
  | n + 1 => fun z =>
    Fin.snoc (α := fun _ => KTorus) (towerPointers n (z : Tower N n × KTorus).1)
      (z : Tower N n × KTorus).2

theorem towerCarrier_setCarrier : ∀ (n : ℕ) (x : CPN (N + 1)) (z : Tower N n),
    towerCarrier N n (setCarrier N n x z) = x
  | 0, _, _ => rfl
  | n + 1, x, z => towerCarrier_setCarrier n x (z : Tower N n × KTorus).1

theorem setCarrier_setCarrier : ∀ (n : ℕ) (x y : CPN (N + 1)) (z : Tower N n),
    setCarrier N n x (setCarrier N n y z) = setCarrier N n x z
  | 0, _, _, _ => rfl
  | n + 1, x, y, z =>
    congrArg (fun a : Tower N n => ((a, (z : Tower N n × KTorus).2) : Tower N n × KTorus))
      (setCarrier_setCarrier n x y (z : Tower N n × KTorus).1)

theorem towerPointers_setCarrier : ∀ (n : ℕ) (x : CPN (N + 1)) (z : Tower N n),
    towerPointers N n (setCarrier N n x z) = towerPointers N n z
  | 0, _, _ => rfl
  | n + 1, x, z =>
    congrArg (fun p : Fin (n + 1) → KTorus =>
        Fin.snoc (α := fun _ => KTorus) p (z : Tower N n × KTorus).2)
      (towerPointers_setCarrier n x (z : Tower N n × KTorus).1)

/-! ### Energies of the carrier alone -/

variable {N}

/-- **An energy of the carrier alone**, `−2⟨A⟩`, on the arena with `n + 1` tori. -/
def carrierEnergy (A : Matrix (Fin (N + 1)) (Fin (N + 1)) ℂ) (n : ℕ) (z : Tower N n) : ℝ :=
  schrodingerHamiltonian A (towerCarrier N n z)

theorem carrierEnergy_setCarrier (A : Matrix (Fin (N + 1)) (Fin (N + 1)) ℂ) (n : ℕ)
    (x : CPN (N + 1)) (z : Tower N n) :
    carrierEnergy A n (setCarrier N n x z) = schrodingerHamiltonian A x := by
  rw [carrierEnergy, towerCarrier_setCarrier]

theorem contMDiff_carrierEnergy (A : Matrix (Fin (N + 1)) (Fin (N + 1)) ℂ) :
    ∀ n, ContMDiff 𝓘(ℝ, TModel N n) 𝓘(ℝ, ℝ) ∞ (carrierEnergy A n)
  | 0 => contMDiff_sectorEnergy (contMDiff_schrodingerHamiltonian A)
  | n + 1 => contMDiff_fstEnergy (contMDiff_carrierEnergy A n)

/-- ★★ **An energy of the carrier alone moves the carrier by its unitary and no torus**, at
every level. -/
theorem hamiltonianFlow_carrierEnergy {A : Matrix (Fin (N + 1)) (Fin (N + 1)) ℂ}
    (hA : A.IsHermitian) (t : ℝ) : ∀ (n : ℕ) (z : Tower N n),
    (towerForm_isSymplectic N n).hamiltonianFlow (contMDiff_carrierEnergy A n) t z
      = setCarrier N n (Matrix.schrodingerUnitary hA t • towerCarrier N n z) z
  | 0, z => hamiltonianFlow_sectorEnergy_schrodinger hA t (z : KSigma (N + 1)).1
      (z : KSigma (N + 1)).2
  | n + 1, z => by
    have h := hamiltonianFlow_fstEnergy (towerForm_isSymplectic N n)
      (contMDiff_carrierEnergy A n) t (z : Tower N n × KTorus).1 (z : Tower N n × KTorus).2
    rw [hamiltonianFlow_carrierEnergy hA t n] at h
    exact h

/-- The carrier's energy with a multiple of a second one is the energy of the combined
matrix. -/
theorem carrierEnergy_add_smul (A B : Matrix (Fin (N + 1)) (Fin (N + 1)) ℂ) {f : ℝ → ℝ}
    (hf : Function.Periodic f 1) (φ : AddCircle (1 : ℝ)) (n : ℕ) :
    carrierEnergy A n + hf.lift φ • carrierEnergy B n
      = carrierEnergy (coupledMatrix A B hf φ) n := by
  funext z
  show schrodingerHamiltonian A (towerCarrier N n z)
      + hf.lift φ * schrodingerHamiltonian B (towerCarrier N n z)
    = schrodingerHamiltonian (A + ((hf.lift φ : ℝ) : ℂ) • B) (towerCarrier N n z)
  rw [schrodingerHamiltonian, schrodingerHamiltonian, schrodingerHamiltonian, expectation_add,
    expectation_real_smul]
  ring

/-! ### The two couplings to the newest torus -/

variable {f : ℝ → ℝ}

/-- **The carrier coupled to the newest torus's second angle**: `−2⟨A⟩ − 2⟨B⟩ f(ψ₂)`. -/
def towerCoupledEnergy (A B : Matrix (Fin (N + 1)) (Fin (N + 1)) ℂ)
    (hf : Function.Periodic f 1) (n : ℕ) : Tower N (n + 1) → ℝ :=
  stepEnergy (carrierEnergy A n) (carrierEnergy B n) hf

theorem contMDiff_towerCoupledEnergy (A B : Matrix (Fin (N + 1)) (Fin (N + 1)) ℂ)
    (hf : Function.Periodic f 1) (hc : ContDiff ℝ ∞ f) (n : ℕ) :
    ContMDiff 𝓘(ℝ, TModel N (n + 1)) 𝓘(ℝ, ℝ) ∞ (towerCoupledEnergy A B hf n) :=
  contMDiff_stepEnergy (contMDiff_carrierEnergy A n) (contMDiff_carrierEnergy B n) hf hc

/-- **The carrier coupled to the newest torus's first angle**: `−2⟨A⟩ − 2⟨B⟩ f(ψ₁)`. -/
def towerCoupledEnergyFst (A B : Matrix (Fin (N + 1)) (Fin (N + 1)) ℂ)
    (hf : Function.Periodic f 1) (n : ℕ) : Tower N (n + 1) → ℝ :=
  stepEnergyFst (carrierEnergy A n) (carrierEnergy B n) hf

theorem contMDiff_towerCoupledEnergyFst (A B : Matrix (Fin (N + 1)) (Fin (N + 1)) ℂ)
    (hf : Function.Periodic f 1) (hc : ContDiff ℝ ∞ f) (n : ℕ) :
    ContMDiff 𝓘(ℝ, TModel N (n + 1)) 𝓘(ℝ, ℝ) ∞ (towerCoupledEnergyFst A B hf n) :=
  contMDiff_stepEnergyFst (contMDiff_carrierEnergy A n) (contMDiff_carrierEnergy B n) hf hc

/-- ★★★ **The coupling to the newest torus's second angle, at every level.** On the carrier and
the newest torus the flow is the flow of the same energy on the arena with one torus. Every
other torus is left alone. -/
theorem hamiltonianFlow_towerCoupled {A B : Matrix (Fin (N + 1)) (Fin (N + 1)) ℂ}
    (hA : A.IsHermitian) (hB : B.IsHermitian) (hf : Function.Periodic f 1)
    (hc : ContDiff ℝ ∞ f) (t : ℝ) (n : ℕ) (s : Tower N n) (ψ : KTorus) :
    (towerForm_isSymplectic N (n + 1)).hamiltonianFlow
        (contMDiff_towerCoupledEnergy A B hf hc n) t ((s, ψ) : Tower N n × KTorus)
      = ((setCarrier N n ((arenaForm_isSymplectic N).hamiltonianFlow
            (contMDiff_coupledEnergy A B hf hc) t (towerCarrier N n s, ψ)).1 s,
          ((arenaForm_isSymplectic N).hamiltonianFlow
            (contMDiff_coupledEnergy A B hf hc) t (towerCarrier N n s, ψ)).2) :
          Tower N n × KTorus) := by
  rw [hamiltonianFlow_coupledEnergy hA hB hf hc t (towerCarrier N n s) ψ]
  have h := hamiltonianFlow_stepEnergy (towerForm_isSymplectic N n)
    (contMDiff_carrierEnergy A n) (contMDiff_carrierEnergy B n) hf hc t s ψ
  rw [hamiltonianFlow_congr (towerForm_isSymplectic N n) (carrierEnergy_add_smul A B hf ψ.2 n)
    _ (contMDiff_carrierEnergy (coupledMatrix A B hf ψ.2) n)] at h
  simp_rw [hamiltonianFlow_carrierEnergy (coupledMatrix_isHermitian hA hB hf ψ.2),
    carrierEnergy_setCarrier] at h
  exact h

/-- ★★★ **The coupling to the newest torus's first angle, at every level.** On the carrier and
the newest torus the flow is the flow of the same energy on the arena with one torus. Every
other torus is left alone. -/
theorem hamiltonianFlow_towerCoupledFst {A B : Matrix (Fin (N + 1)) (Fin (N + 1)) ℂ}
    (hA : A.IsHermitian) (hB : B.IsHermitian) (hf : Function.Periodic f 1)
    (hc : ContDiff ℝ ∞ f) (t : ℝ) (n : ℕ) (s : Tower N n) (ψ : KTorus) :
    (towerForm_isSymplectic N (n + 1)).hamiltonianFlow
        (contMDiff_towerCoupledEnergyFst A B hf hc n) t ((s, ψ) : Tower N n × KTorus)
      = ((setCarrier N n ((arenaForm_isSymplectic N).hamiltonianFlow
            (contMDiff_coupledEnergyFst A B hf hc) t (towerCarrier N n s, ψ)).1 s,
          ((arenaForm_isSymplectic N).hamiltonianFlow
            (contMDiff_coupledEnergyFst A B hf hc) t (towerCarrier N n s, ψ)).2) :
          Tower N n × KTorus) := by
  rw [hamiltonianFlow_coupledEnergyFst hA hB hf hc t (towerCarrier N n s) ψ]
  have h := hamiltonianFlow_stepEnergyFst (towerForm_isSymplectic N n)
    (contMDiff_carrierEnergy A n) (contMDiff_carrierEnergy B n) hf hc t s ψ
  rw [hamiltonianFlow_congr (towerForm_isSymplectic N n) (carrierEnergy_add_smul A B hf ψ.1 n)
    _ (contMDiff_carrierEnergy (coupledMatrix A B hf ψ.1) n)] at h
  simp_rw [hamiltonianFlow_carrierEnergy (coupledMatrix_isHermitian hA hB hf ψ.1),
    carrierEnergy_setCarrier] at h
  exact h

end Tower

end

end LF4
end CSD
