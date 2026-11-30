/-
Copyright (c) 2026 Zayn Blore. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zayn Blore
-/
module

public import CsdLean4.LF4.PointerStep
public import CsdLean4.LF4.EchoCoupledFlow
public import CsdLean4.LF4.ArenaVolume

/-!
# Liouville on the arena with one added pointer, for every smooth energy

**TERM-SCOPE(Hamiltonian)** — this module uses the *restricted* sense of "Hamiltonian";
`specs/TERMS.md` records what is backed and what is not.

**Category:** 3-Local (the Kähler arena). BACKLOG #437 (obligation UO-26; the term of UA-20
over an added pointer; contract UD-292).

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
  the arena with one added pointer preserves `echoVolume`**.

## Honest scope

⚠️ **`echoVolume` is not identified with `μ_FS ⊗ vol ⊗ vol`.** For the arena without the
added pointer the identification is `arenaVolume_eq_ofReal_smul_kMuL`
(`LF4/ArenaVolume.lean`), by invariance under `U(N+1)` and the torus translations and one
chart computation. Neither is redone here.

⚠️ **`echoVolume` is not shown to be nonzero.** That needs the top power's coefficient at
one chart point (`topFormMeasure_ne_zero_of_localRep_ne_zero`), which is not computed here.
Nothing in this module depends on it.

⚠️ **An instance of a general theorem.** The content is
`IsSymplectic.map_hamiltonianFlow_topFormMeasure_wedgePow`
(`Geometry/Manifold/HamiltonianFlowVolume.lean`); this module only names its objects for
this arena.

References: `specs/BACKLOG.md` #437; `specs/unified-record-spacetime-plan.md` (UA-15, UA-20,
UO-26, UD-292); `LF4/ArenaSymplectic.lean` (`arenaVolume`, `arenaVolume_map_hamiltonianFlow`:
the one-torus case); `LF4/ArenaVolume.lean` (`arenaVolume_eq_ofReal_smul_kMuL`,
`kMuL_map_hamiltonianFlow`); `LF4/PointerStep.lean` (`stepForm`, `stepForm_isSymplectic`,
`map_hamiltonianFlow_stepEnergy`); `LF4/EchoCoupledFlow.lean` (`EchoSigma`, `EchoModel`);
`LF4/ControlledStep.lean` (the term of UA-20 over the arena's own pointer);
`specs/future-work.md`.
-/

@[expose] public section

noncomputable section

open Projectivization DifferentialForm MeasureTheory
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

end LF4
end CSD

end
