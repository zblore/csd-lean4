/-
Copyright (c) 2026 Zayn Blore. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zayn Blore
-/
module

public import CsdLean4.LF4.PointerStep
public import CsdLean4.LF4.EchoCoupledFlow
public import CsdLean4.LF4.ArenaVolume
public import CsdLean4.Mathlib.Geometry.Manifold.WedgePowTorusStep
public import CsdLean4.Mathlib.Geometry.Manifold.TopFormMeasureOpenPos

/-!
# Liouville on the arena with one added pointer, for every smooth energy

**TERM-SCOPE(Hamiltonian)** — this module uses the *restricted* sense of "Hamiltonian";
`specs/TERMS.md` records what is backed and what is not.

**Category:** 3-Local (the Kähler arena). BACKLOG #437 (obligation UO-26; the term of UA-20
over an added pointer; contracts UD-292, UD-294).

`map_hamiltonianFlow_stepEnergy` (`LF4/PointerStep.lean`) carries a measure through one
pointer step when every flow of the base preserves it. For the base `ℂℙᴺ × T²` that is
`kMuL_map_hamiltonianFlow`. A term of UA-20 that reads the moving angle of an **added**
pointer needs the same on `(ℂℙᴺ × T²) × T²`, for an energy that is not of the step form.
This module supplies it for the symplectic volume of that arena.

* `echoChartCover`, `echoBasis`, `echoModelHaar` — the chart cover, the basis and the Haar
  measure of the model `ArenaModel N × (ℝ × ℝ)`;
* `echoVolume` — the top-form measure of `(stepForm (arenaForm N))^(N+2)`;
* `isFiniteMeasure_echoVolume`;
* ★★ `echoVolume_map_hamiltonianFlow` — **the Hamiltonian flow of every smooth energy on
  the arena with one added pointer preserves `echoVolume`**;
* `localRep_stepForm_arenaForm`, ★★ `wedgePow_echoModelForm_echoBasis`,
  `localRep_echoTopForm_ne_zero` — the coefficient of the top power on the basis at every
  chart point: `(-4)ᴺ (N + 2)! (1 + ‖w‖²)^{-(N+1)}`;
* ★★★ `isOpenPosMeasure_echoVolume` — **`echoVolume` charges every nonempty open set**
  (UD-294); ★ `echoVolume_ne_zero`.

## Honest scope

⚠️ **`echoVolume` is not identified with `μ_FS ⊗ vol ⊗ vol`.** For the arena without the
added pointer the identification is `arenaVolume_eq_ofReal_smul_kMuL`
(`LF4/ArenaVolume.lean`), by invariance under `U(N+1)` and the torus translations and one
chart computation. The invariance argument is not redone here. What is proved is weaker and
is what the record layer uses: the chart density is nowhere zero, so every nonempty open
set has positive measure. The total mass is not computed.

⚠️ **Liouville is an instance of a general theorem.** Its content is
`IsSymplectic.map_hamiltonianFlow_topFormMeasure_wedgePow`
(`Geometry/Manifold/HamiltonianFlowVolume.lean`); this module only names its objects for
this arena.

References: `specs/BACKLOG.md` #437; `specs/unified-record-spacetime-plan.md` (UA-15, UA-20,
UO-26, UD-292, UD-294); `Geometry/Manifold/WedgePowTorusStep.lean`
(`wedgePow_prodSum_areaForm_basis`); `Geometry/Manifold/TopFormMeasureOpenPos.lean`
(`isOpenPosMeasure_topFormMeasure`); `LF4/ArenaSymplectic.lean` (`arenaVolume`,
`arenaVolume_map_hamiltonianFlow`: the one-torus case); `LF4/ArenaVolume.lean` (`arenaVolume_eq_ofReal_smul_kMuL`,
`kMuL_map_hamiltonianFlow`); `LF4/PointerStep.lean` (`stepForm`, `stepForm_isSymplectic`,
`map_hamiltonianFlow_stepEnergy`); `LF4/EchoCoupledFlow.lean` (`EchoSigma`, `EchoModel`);
`LF4/ControlledStep.lean` (the term of UA-20 over the arena's own pointer);
`specs/future-work.md`.
-/

@[expose] public section

noncomputable section

open Projectivization DifferentialForm MeasureTheory ContinuousAlternatingMap
open scoped Manifold ContDiff LinearAlgebra.Projectivization

namespace CSD
namespace LF4

/-- A finite cover of the arena with one added pointer by chart domains. -/
def echoChartCover (N : ℕ) : ChartCover (EchoModel N) (EchoSigma N) :=
  (arenaChartCover N).prod
    (AddCircle.translationChartCover.prod AddCircle.translationChartCover)

/-- A real basis of the model, indexed by `Fin (2 * (N + 1 + 1))`: the arena's basis
followed by the two coordinate vectors of the added torus. -/
def echoBasis (N : ℕ) : Module.Basis (Fin (2 * (N + 1 + 1))) ℝ (EchoModel N) :=
  ((arenaBasis N).prod (Module.Basis.finTwoProd ℝ)).reindex (DifferentialForm.powEquiv (N + 1))

/-- The Haar measure on the model, as the explicit product of the factors' measures. -/
def echoModelHaar (N : ℕ) : Measure (EchoModel N) :=
  (arenaModelHaar N).prod ((volume : Measure ℝ).prod (volume : Measure ℝ))

instance instIsAddHaarMeasure_echoModelHaar (N : ℕ) : (echoModelHaar N).IsAddHaarMeasure :=
  Measure.prod.instIsAddHaarMeasure _ _

/-- **The symplectic volume of the arena with one added pointer**: the top-form measure of
`(stepForm (arenaForm N))^(N+2)`. -/
def echoVolume (N : ℕ) : Measure (EchoSigma N) :=
  topFormMeasure (echoModelHaar N) (echoBasis N)
    (fun x => wedgePow (stepForm (arenaForm N)) (N + 1 + 1) x) (echoChartCover N)

set_option synthInstance.maxSize 1024 in
/-- The symplectic volume is a finite measure. -/
instance isFiniteMeasure_echoVolume (N : ℕ) : IsFiniteMeasure (echoVolume N) :=
  isFiniteMeasure_topFormMeasure (echoModelHaar N) (echoBasis N) _
    (wedgePow (stepForm (arenaForm N)) (N + 1 + 1)).contMDiff_toFun (echoChartCover N)

set_option synthInstance.maxSize 1024 in
/-- ★★ **Liouville on the arena with one added pointer.** The Hamiltonian flow of every
smooth energy on `(ℂℙᴺ × T²) × T²` preserves its symplectic volume. -/
theorem echoVolume_map_hamiltonianFlow {N : ℕ} {H : EchoSigma N → ℝ}
    (hH : ContMDiff 𝓘(ℝ, EchoModel N) 𝓘(ℝ, ℝ) ∞ H) (t : ℝ) :
    Measure.map ((stepForm_isSymplectic (arenaForm_isSymplectic N)).hamiltonianFlow hH t)
        (echoVolume N)
      = echoVolume N :=
  (stepForm_isSymplectic (arenaForm_isSymplectic N)).map_hamiltonianFlow_topFormMeasure_wedgePow
    (echoModelHaar N) hH (N + 1 + 1) (echoBasis N) (echoChartCover N) t

/-! ### The symplectic volume charges open sets -/

/-- The local representative of the form of the arena with one added pointer, in a product
chart: the Fubini–Study model form plus the two torus area forms. -/
theorem localRep_stepForm_arenaForm (N : ℕ) (p : EchoSigma N) {w : EchoModel N}
    (hw : w ∈ (chartAt (EchoModel N) p).target) :
    localRep (fun q => stepForm (arenaForm N) q) p w
      = prodSum (prodSum (fsModelForm w.1.1) TorusForm.areaForm) TorusForm.areaForm := by
  obtain ⟨⟨x₀, y₀⟩, y₁⟩ := p
  obtain ⟨⟨w₁, w₂⟩, w₃⟩ := w
  have hw' : ((w₁, w₂), w₃) ∈ ((chartAt (ArenaModel N) (x₀, y₀)).target
      ×ˢ (chartAt (ℝ × ℝ) y₁).target) := by
    rw [← Prod.chartAt_prod_target]
    exact hw
  have hw₁₂ : (w₁, w₂) ∈ (chartAt (ArenaModel N) (x₀, y₀)).target := hw'.1
  have hw₃ : w₃ ∈ (chartAt (ℝ × ℝ) y₁).target := hw'.2
  have hw₂ : w₂ ∈ (chartAt (ℝ × ℝ) y₀).target := by
    have h := hw₁₂
    rw [Prod.chartAt_prod_target] at h
    exact h.2
  rw [show (fun q => stepForm (arenaForm N) q)
      = prodFamily (fun x => arenaForm N x)
        (fun y => AddCircle.torusAreaForm (T := 1) (T' := 1) y) from rfl,
    localRep_prodFamily _ _ (x₀, y₀) y₁ hw]
  congr 1
  · rw [show (fun x => arenaForm N x)
        = prodFamily (fun x => fsForm (n := N) x)
          (fun y => AddCircle.torusAreaForm (T := 1) (T' := 1) y) from rfl,
      localRep_prodFamily _ _ x₀ y₀ hw₁₂]
    congr 1
    · exact localRep_fsSection' x₀ w₁
    · exact localRep_constFamily _ y₀ hw₂
  · exact localRep_constFamily _ y₁ hw₃

/-- ★★ **The coefficient of the top power on the basis, at every chart point**:
`(-4)ᴺ (N + 2)! (1 + ‖w‖²)^{-(N+1)}`. The model form at `w` is the pullback of the model form
at the origin along a map of that determinant, and at the origin the basis is paired by the
form with the weights `-4` on the sector pairs and `1` on the two torus pairs. -/
theorem wedgePow_echoModelForm_echoBasis (N : ℕ) (w : Fin N → ℂ) :
    wedgePow (prodSum (prodSum (fsModelForm w) TorusForm.areaForm) TorusForm.areaForm)
        (N + 1 + 1) (echoBasis N)
      = (-4 : ℝ) ^ N * (N + 1 + 1).factorial * ((1 + ‖toLpCLM w‖ ^ 2)⁻¹) ^ (N + 1) := by
  obtain ⟨L, hL, hdet⟩ := fsModelForm_eq_comp w
  have hid : TorusForm.areaForm
      = TorusForm.areaForm.compContinuousLinearMap (ContinuousLinearMap.id ℝ (ℝ × ℝ)) :=
    ContinuousAlternatingMap.ext fun _ => rfl
  have hdet' : ((L.prodMap (ContinuousLinearMap.id ℝ (ℝ × ℝ))).prodMap
      (ContinuousLinearMap.id ℝ (ℝ × ℝ))).det = L.det := by
    simp only [ContinuousLinearMap.det, ContinuousLinearMap.coe_prodMap,
      ContinuousLinearMap.coe_id, LinearMap.det_prodMap, LinearMap.det_id, mul_one]
  have h0 : wedgePow (prodSum (prodSum ((-4 : ℝ) • stdForm N) TorusForm.areaForm)
      TorusForm.areaForm) (N + 1 + 1) (echoBasis N)
      = ((N + 1 + 1).factorial : ℝ) * (-4 : ℝ) ^ N := by
    rw [← prod_prodTorusWeight]
    exact wedgePow_prodSum_areaForm_basis (isWeightedPairTuple_prodTorusBasis (n := N))
  have hpull : prodSum (prodSum (fsModelForm w) TorusForm.areaForm) TorusForm.areaForm
      = (prodSum (prodSum (fsModelForm 0) TorusForm.areaForm)
          TorusForm.areaForm).compContinuousLinearMap
        ((L.prodMap (ContinuousLinearMap.id ℝ (ℝ × ℝ))).prodMap
          (ContinuousLinearMap.id ℝ (ℝ × ℝ))) := by
    rw [prodSum_compContinuousLinearMap_prodMap, prodSum_compContinuousLinearMap_prodMap,
      ← hL, ← hid]
  rw [hpull, ← wedgePow_compContinuousLinearMap, compContinuousLinearMap_apply_basis, hdet',
    hdet, fsModelForm_zero, h0]
  ring

/-- The top power's coefficient does not vanish at any chart point. -/
theorem localRep_echoTopForm_ne_zero (N : ℕ) (p : EchoSigma N) :
    localRep (fun x => wedgePow (stepForm (arenaForm N)) (N + 1 + 1) x) p
      (chartAt (EchoModel N) p p) (echoBasis N) ≠ 0 := by
  rw [localRep_wedgePow _ _ (mem_chart_target (EchoModel N) p),
    localRep_stepForm_arenaForm N p (mem_chart_target (EchoModel N) p),
    wedgePow_echoModelForm_echoBasis]
  exact mul_ne_zero (mul_ne_zero (pow_ne_zero _ (by norm_num))
    (Nat.cast_ne_zero.2 (Nat.factorial_ne_zero _))) (pow_ne_zero _ (inv_ne_zero (by positivity)))

set_option synthInstance.maxSize 1024 in
/-- ★★★ **The symplectic volume of the arena with one added pointer charges every nonempty
open set.** -/
instance isOpenPosMeasure_echoVolume (N : ℕ) : (echoVolume N).IsOpenPosMeasure :=
  isOpenPosMeasure_topFormMeasure (echoModelHaar N) (echoBasis N) _
    (wedgePow (stepForm (arenaForm N)) (N + 1 + 1)).contMDiff_toFun (echoChartCover N)
    (localRep_echoTopForm_ne_zero N)

/-- ★ The symplectic volume is nonzero. -/
theorem echoVolume_ne_zero (N : ℕ) : echoVolume N ≠ 0 := fun h => by
  have hpos := (isOpen_univ (X := EchoSigma N)).measure_pos (echoVolume N)
    ⟨((origin 0, 0), 0), Set.mem_univ _⟩
  rw [h, Measure.coe_zero, Pi.zero_apply] at hpos
  exact lt_irrefl _ hpos

end LF4
end CSD

end
