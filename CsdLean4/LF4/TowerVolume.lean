/-
Copyright (c) 2026 Zayn Blore. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zayn Blore
-/
module

public import CsdLean4.LF4.PointerTower
public import CsdLean4.LF4.EchoLiouville

/-!
# The symplectic volume of the arena with `n + 1` pointer tori

**TERM-SCOPE(Hamiltonian)** — this module uses the *restricted* sense of "Hamiltonian";
`specs/TERMS.md` records what is backed and what is not.

**Category:** 3-Local (the Kähler arena). BACKLOG #445 (the author's programme of 2026-12-13,
"Physical origin of quantum measurement", Task 4: the chain of runs on one arena).

`LF4/PointerTower.lean` defines the arena `Tower N n` with `n + 1` pointer tori and its form
`towerForm`. This module gives it a measure.

* `towerVolume N n` is the top-form measure of `towerForm^(N+1+n)`: the symplectic volume.
* It is finite, and it charges every nonempty open set.
* **Liouville at every level**: the Hamiltonian flow of every smooth energy of `Tower N n`
  preserves it. So does every finite composition of such flows.
* **It is a product.** `towerVolume N n` is its total mass times
  `μ_FS ⊗ vol_{T²} ⊗ … ⊗ vol_{T²}` (`towerMu`). The proof is by invariance: the unitary group on
  the carrier and the translations of each torus preserve the form in charts, and a finite
  measure invariant under all of them is a multiple of the product.
* **In the coordinates carrier, pointers** the product is `μ_FS ⊗ vol` on
  `ℂℙᴺ × (Fin (n + 1) → T²)` (`measurePreserving_towerCoords`). So the symplectic volume of a set of
  the arena is the mass times the `μ_FS`-integral, over the carrier, of the Haar volume of the
  pointer lists at that carrier (`towerVolume_coords_preimage`).

## Main results

* `towerChartCover`, `towerBasis`, `towerModelHaar`, `towerVolume`, `towerVolume_zero` (level
  `0` is `arenaVolume`).
* ★★ `towerVolume_map_hamiltonianFlow`, `measurePreserving_tower_hamiltonianFlow`,
  ★★ `IsFlowComposite.measurePreserving_towerVolume`.
* `localRep_towerForm`, ★ `wedgePow_towerModelForm_towerBasis` — the coefficient of the top
  power at every chart point, `(-4)ᴺ (N + 1 + n)! (1 + ‖w‖²)^{-(N+1)}`.
* ★★ `isOpenPosMeasure_towerVolume`, `towerVolume_univ_ne_zero`.
* `prod_volume_of_map_addLeft` — a finite measure on `X × T²` invariant under the translations
  of the torus is its marginal times Haar.
* `towerSym`, `preservesLocalRep_towerForm`, `towerVolume_map_towerSym`.
* `towerMu`, ★★★ `towerVolume_eq_smul_towerMu`, ★★ `towerMu_map_hamiltonianFlow`.
* `towerDens`, `towerChartInt`, `towerVolume_chartAt_source`, ★★ `towerVolume_univ_succ`,
  ★★★ `towerVolume_univ` — the total mass is `(4π)ᴺ (N + 1 + n)! / N!`; one more torus
  multiplies it by `N + n + 2`.
* `towerCoords`, ★★ `measurePreserving_towerCoords`, `map_towerCoords_towerMu`,
  ★★★ `towerVolume_coords_preimage`, `towerVolume_carrier_pointers`, `towerVolume_carrier_pi`.

## Exact scope

* The identification with the product of `μ_FS` and the Haar volumes is by uniqueness of the
  invariant measure.
* The total mass is read off one chart domain of full product measure, through the
  identification. The chart integral of the density is not evaluated here: the step from level
  `n` to level `n + 1` compares two chart integrals, and level `0` is `arenaVolume_univ`.
* `towerVolume_coords_preimage` is the product formula for a measurable set. It says nothing
  about which sets are realised by which histories; that is the record layer's.
* `towerVolume N 1` and `echoVolume N` (`LF4/EchoLiouville.lean`) are built from the same
  form, cover, basis and Haar measure, but their equality is not stated here: `rfl` does not
  close it within the default limits, and nothing below needs it.
* The general product identity for top-power measures is still not proved
  (`ProductForm.lean`, honest scope): this module is about `Tower N n` only.

## References

`LF4/PointerTower.lean` (`Tower`, `towerForm`, `IsFlowComposite`);
`LF4/ArenaSymplectic.lean` (`arenaVolume`, level `0`); `LF4/ArenaVolume.lean`
(`arenaVolume_eq_smul_kMuL`: the same argument at level `0`); `LF4/EchoLiouville.lean`
(`echoVolume`: level `1`); `Geometry/Manifold/HamiltonianFlowVolume.lean`
(`IsSymplectic.map_hamiltonianFlow_topFormMeasure_wedgePow`);
`Geometry/Manifold/FormInvariance.lean` (`PreservesLocalRep`);
`Geometry/Manifold/WedgePowTorusStep.lean` (`IsWeightedPairTuple.prodSum_areaForm_basis`);
`LinearAlgebra/Projectivization/FubiniStudyUnique.lean` (`fsMeasure_unique`);
`specs/BACKLOG.md` #445; `specs/future-work.md`.
-/

@[expose] public section

noncomputable section

open Projectivization DifferentialForm MeasureTheory ContinuousAlternatingMap
open Matrix.UnitaryGroup
open scoped Manifold ContDiff LinearAlgebra.Projectivization ENNReal

namespace CSD
namespace LF4

variable (N : ℕ)

/-! ### Measurable structure at every level -/

instance instMeasurableSpaceTModel : ∀ n, MeasurableSpace (TModel N n)
  | 0 => inferInstanceAs (MeasurableSpace (ArenaModel N))
  | n + 1 => letI := instMeasurableSpaceTModel n
    inferInstanceAs (MeasurableSpace (TModel N n × (ℝ × ℝ)))

instance instSecondCountableTModel : ∀ n, SecondCountableTopology (TModel N n)
  | 0 => inferInstanceAs (SecondCountableTopology (ArenaModel N))
  | n + 1 => letI := instSecondCountableTModel n
    inferInstanceAs (SecondCountableTopology (TModel N n × (ℝ × ℝ)))

instance instBorelSpaceTModel : ∀ n, BorelSpace (TModel N n)
  | 0 => inferInstanceAs (BorelSpace (ArenaModel N))
  | n + 1 => letI := instBorelSpaceTModel n
    inferInstanceAs (BorelSpace (TModel N n × (ℝ × ℝ)))

instance instMeasurableSpaceTower : ∀ n, MeasurableSpace (Tower N n)
  | 0 => inferInstanceAs (MeasurableSpace (KSigma (N + 1)))
  | n + 1 => letI := instMeasurableSpaceTower n
    inferInstanceAs (MeasurableSpace (Tower N n × KTorus))

instance instSecondCountableTower : ∀ n, SecondCountableTopology (Tower N n)
  | 0 => inferInstanceAs (SecondCountableTopology (KSigma (N + 1)))
  | n + 1 => letI := instSecondCountableTower n
    inferInstanceAs (SecondCountableTopology (Tower N n × KTorus))

instance instBorelSpaceTower : ∀ n, BorelSpace (Tower N n)
  | 0 => inferInstanceAs (BorelSpace (KSigma (N + 1)))
  | n + 1 => letI := instBorelSpaceTower n
    inferInstanceAs (BorelSpace (Tower N n × KTorus))

/-! ### The cover, the basis, the Haar measure and the volume -/

/-- A finite cover of the arena with `n + 1` tori by chart domains. -/
def towerChartCover : ∀ n, ChartCover (TModel N n) (Tower N n)
  | 0 => arenaChartCover N
  | n + 1 => (towerChartCover n).prod
      (AddCircle.translationChartCover.prod AddCircle.translationChartCover)

/-- A real basis of the model: the arena's basis followed by the two coordinate vectors of each
added torus. -/
def towerBasis : ∀ n, Module.Basis (Fin (2 * (N + 1 + n))) ℝ (TModel N n)
  | 0 => arenaBasis N
  | n + 1 => ((towerBasis n).prod (Module.Basis.finTwoProd ℝ)).reindex
      (DifferentialForm.powEquiv (N + 1 + n))

/-- The Haar measure on the model, as the explicit product of the factors' measures. -/
def towerModelHaar : ∀ n, Measure (TModel N n)
  | 0 => arenaModelHaar N
  | n + 1 => (towerModelHaar n).prod ((volume : Measure ℝ).prod (volume : Measure ℝ))

instance instIsAddHaarMeasure_towerModelHaar : ∀ n, (towerModelHaar N n).IsAddHaarMeasure
  | 0 => instIsAddHaarMeasure_arenaModelHaar N
  | n + 1 => letI := instIsAddHaarMeasure_towerModelHaar n
    Measure.prod.instIsAddHaarMeasure (towerModelHaar N n)
      ((volume : Measure ℝ).prod (volume : Measure ℝ))

/-- **The symplectic volume of the arena with `n + 1` tori**: the top-form measure of
`towerForm^(N+1+n)`. -/
def towerVolume (n : ℕ) : Measure (Tower N n) :=
  topFormMeasure (towerModelHaar N n) (towerBasis N n)
    (fun x => wedgePow (towerForm N n) (N + 1 + n) x) (towerChartCover N n)

theorem towerVolume_zero : towerVolume N 0 = arenaVolume N := rfl

/-- The symplectic volume is a finite measure. -/
instance isFiniteMeasure_towerVolume (n : ℕ) : IsFiniteMeasure (towerVolume N n) :=
  isFiniteMeasure_topFormMeasure (towerModelHaar N n) (towerBasis N n) _
    (wedgePow (towerForm N n) (N + 1 + n)).contMDiff_toFun (towerChartCover N n)

variable {N}

/-- ★★ **Liouville at every level.** The Hamiltonian flow of every smooth energy of the arena
with `n + 1` tori preserves its symplectic volume. -/
theorem towerVolume_map_hamiltonianFlow {n : ℕ} {H : Tower N n → ℝ}
    (hH : ContMDiff 𝓘(ℝ, TModel N n) 𝓘(ℝ, ℝ) ∞ H) (t : ℝ) :
    Measure.map ((towerForm_isSymplectic N n).hamiltonianFlow hH t) (towerVolume N n)
      = towerVolume N n :=
  (towerForm_isSymplectic N n).map_hamiltonianFlow_topFormMeasure_wedgePow
    (towerModelHaar N n) hH (N + 1 + n) (towerBasis N n) (towerChartCover N n) t

theorem measurePreserving_tower_hamiltonianFlow {n : ℕ} {H : Tower N n → ℝ}
    (hH : ContMDiff 𝓘(ℝ, TModel N n) 𝓘(ℝ, ℝ) ∞ H) (t : ℝ) :
    MeasurePreserving ((towerForm_isSymplectic N n).hamiltonianFlow hH t)
      (towerVolume N n) (towerVolume N n) :=
  ⟨((towerForm_isSymplectic N n).continuous_hamiltonianFlow hH t).measurable,
    towerVolume_map_hamiltonianFlow hH t⟩

/-- ★★ **Every finite composition of Hamiltonian flows of the arena preserves its symplectic
volume.** -/
theorem IsFlowComposite.measurePreserving_towerVolume {n : ℕ} {Φ : Tower N n → Tower N n}
    (hΦ : IsFlowComposite (towerForm_isSymplectic N n) Φ) :
    MeasurePreserving Φ (towerVolume N n) (towerVolume N n) := by
  induction hΦ with
  | id => exact MeasurePreserving.id _
  | flow hH t _ ih => exact (measurePreserving_tower_hamiltonianFlow hH t).comp ih

/-! ### The coefficient of the top power in charts -/

section StepRep

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {S : Type*} [TopologicalSpace S] [ChartedSpace E S] [IsManifold 𝓘(ℝ, E) ∞ S]

omit [NormedSpace ℝ E] [IsManifold 𝓘(ℝ, E) ∞ S] in
theorem fst_mem_chart_target {p : S × KTorus} {w : E × (ℝ × ℝ)}
    (hw : w ∈ (chartAt (E × (ℝ × ℝ)) p).target) : w.1 ∈ (chartAt E p.1).target := by
  rw [Prod.chartAt_prod_target] at hw
  exact hw.1

/-- The local representative of the form with one more torus: the base's, plus the area form
of the new torus. -/
theorem localRep_stepForm (β : DifferentialForm 𝓘(ℝ, E) S ∞ (Fin 2) ℝ) (p : S × KTorus)
    {w : E × (ℝ × ℝ)} (hw : w ∈ (chartAt (E × (ℝ × ℝ)) p).target) :
    localRep (fun q => stepForm β q) p w
      = prodSum (localRep (fun s => β s) p.1 w.1) TorusForm.areaForm := by
  obtain ⟨x₀, y₀⟩ := p
  have hw' := hw
  rw [Prod.chartAt_prod_target] at hw'
  rw [show (fun q => stepForm β q)
      = prodFamily (fun x => β x)
        (fun y => AddCircle.torusAreaForm (T := 1) (T' := 1) y) from rfl,
    localRep_prodFamily _ _ x₀ y₀ hw]
  congr 1
  exact localRep_constFamily _ y₀ hw'.2

end StepRep

theorem det_prodMap_id {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    [FiniteDimensional ℝ F] (L : F →L[ℝ] F) :
    (L.prodMap (ContinuousLinearMap.id ℝ (ℝ × ℝ))).det = L.det := by
  simp only [ContinuousLinearMap.det, ContinuousLinearMap.coe_prodMap,
    ContinuousLinearMap.coe_id, LinearMap.det_prodMap, LinearMap.det_id, mul_one]

variable (N)

/-- The carrier's chart coordinate. -/
def tmodelCarrier : ∀ n, TModel N n → (Fin N → ℂ)
  | 0 => fun w => (w : ArenaModel N).1
  | n + 1 => fun w => tmodelCarrier n (w : TModel N n × (ℝ × ℝ)).1

/-- A form of the carrier's model, with the area form of each torus added. -/
def towerModelForm (α : (Fin N → ℂ) [⋀^Fin 2]→L[ℝ] ℝ) : ∀ n, TModel N n [⋀^Fin 2]→L[ℝ] ℝ
  | 0 => prodSum α TorusForm.areaForm
  | n + 1 => prodSum (towerModelForm α n) TorusForm.areaForm

theorem localRep_arenaForm (p : KSigma (N + 1)) {w : ArenaModel N}
    (hw : w ∈ (chartAt (ArenaModel N) p).target) :
    localRep (fun q => arenaForm N q) p w = prodSum (fsModelForm w.1) TorusForm.areaForm := by
  obtain ⟨x₀, y₀⟩ := p
  have hw' := hw
  rw [Prod.chartAt_prod_target] at hw'
  rw [show (fun x => arenaForm N x)
      = prodFamily (fun x => fsForm (n := N) x)
        (fun y => AddCircle.torusAreaForm (T := 1) (T' := 1) y) from rfl,
    localRep_prodFamily _ _ x₀ y₀ hw]
  congr 1
  · exact localRep_fsSection' x₀ w.1
  · exact localRep_constFamily _ y₀ hw'.2

/-- **The form of the arena with `n + 1` tori, in a chart**: the Fubini–Study model form at the
carrier's coordinate, plus the area form of each torus. -/
theorem localRep_towerForm : ∀ (n : ℕ) (p : Tower N n) {w : TModel N n},
    w ∈ (chartAt (TModel N n) p).target →
    localRep (fun q => towerForm N n q) p w
      = towerModelForm N (fsModelForm (tmodelCarrier N n w)) n
  | 0, p, _, hw => localRep_arenaForm N p hw
  | n + 1, p, w, hw => by
    have h := localRep_stepForm (towerForm N n) (p : Tower N n × KTorus) hw
    rw [localRep_towerForm n (p : Tower N n × KTorus).1 (fst_mem_chart_target hw)] at h
    exact h

/-- The weights of the basis: `-4` on the carrier's pairs, `1` on each torus pair. -/
def towerWeight : ∀ n, Fin (N + 1 + n) → ℝ
  | 0 => prodTorusWeight N
  | n + 1 => Fin.snoc (α := fun _ => ℝ) (towerWeight n) 1

theorem prod_towerWeight : ∀ n, ∏ j, towerWeight N n j = (-4 : ℝ) ^ N
  | 0 => prod_prodTorusWeight N
  | n + 1 => by
    show ∏ j : Fin (N + 1 + n + 1), Fin.snoc (α := fun _ => ℝ) (towerWeight N n) 1 j = _
    rw [Fin.prod_univ_castSucc]
    simp only [Fin.snoc_castSucc, Fin.snoc_last, mul_one]
    exact prod_towerWeight n

/-- The basis is paired by the model form at the origin. -/
theorem isWeightedPairTuple_towerBasis : ∀ n,
    IsWeightedPairTuple (towerModelForm N ((-4 : ℝ) • stdForm N) n) (towerWeight N n)
      (towerBasis N n)
  | 0 => isWeightedPairTuple_prodTorusBasis
  | n + 1 => (isWeightedPairTuple_towerBasis n).prodSum_areaForm_basis

/-- A linear map of the carrier's model, acting as the identity on every torus. -/
def towerLin (L : (Fin N → ℂ) →L[ℝ] (Fin N → ℂ)) : ∀ n, TModel N n →L[ℝ] TModel N n
  | 0 => L.prodMap (ContinuousLinearMap.id ℝ (ℝ × ℝ))
  | n + 1 => (towerLin L n).prodMap (ContinuousLinearMap.id ℝ (ℝ × ℝ))

theorem det_towerLin (L : (Fin N → ℂ) →L[ℝ] (Fin N → ℂ)) : ∀ n, (towerLin N L n).det = L.det
  | 0 => det_prodMap_id L
  | n + 1 => (det_prodMap_id (towerLin N L n)).trans (det_towerLin L n)

theorem towerModelForm_comp {α α₀ : (Fin N → ℂ) [⋀^Fin 2]→L[ℝ] ℝ}
    {L : (Fin N → ℂ) →L[ℝ] (Fin N → ℂ)} (h : α = α₀.compContinuousLinearMap L) : ∀ n,
    towerModelForm N α n
      = (towerModelForm N α₀ n).compContinuousLinearMap (towerLin N L n)
  | 0 => by
    have hid : TorusForm.areaForm
        = TorusForm.areaForm.compContinuousLinearMap (ContinuousLinearMap.id ℝ (ℝ × ℝ)) :=
      ContinuousAlternatingMap.ext fun _ => rfl
    show prodSum α TorusForm.areaForm
      = (prodSum α₀ TorusForm.areaForm).compContinuousLinearMap
        (L.prodMap (ContinuousLinearMap.id ℝ (ℝ × ℝ)))
    rw [prodSum_compContinuousLinearMap_prodMap, ← h, ← hid]
  | n + 1 => by
    have hid : TorusForm.areaForm
        = TorusForm.areaForm.compContinuousLinearMap (ContinuousLinearMap.id ℝ (ℝ × ℝ)) :=
      ContinuousAlternatingMap.ext fun _ => rfl
    show prodSum (towerModelForm N α n) TorusForm.areaForm
      = (prodSum (towerModelForm N α₀ n) TorusForm.areaForm).compContinuousLinearMap
        ((towerLin N L n).prodMap (ContinuousLinearMap.id ℝ (ℝ × ℝ)))
    rw [prodSum_compContinuousLinearMap_prodMap, ← towerModelForm_comp h n, ← hid]

/-- ★ **The coefficient of the top power on the basis, at every chart point**:
`(-4)ᴺ (N + 1 + n)! (1 + ‖v‖²)^{-(N+1)}`, with `v` the carrier's coordinate. -/
theorem wedgePow_towerModelForm_towerBasis (n : ℕ) (v : Fin N → ℂ) :
    wedgePow (towerModelForm N (fsModelForm v) n) (N + 1 + n) (towerBasis N n)
      = (-4 : ℝ) ^ N * (N + 1 + n).factorial * ((1 + ‖toLpCLM v‖ ^ 2)⁻¹) ^ (N + 1) := by
  obtain ⟨L, hL, hdet⟩ := fsModelForm_eq_comp v
  have h0 : wedgePow (towerModelForm N ((-4 : ℝ) • stdForm N) n) (N + 1 + n) (towerBasis N n)
      = ((N + 1 + n).factorial : ℝ) * (-4 : ℝ) ^ N := by
    rw [wedgePow_apply_of_isWeightedPairTuple _ _ _ _ (isWeightedPairTuple_towerBasis N n),
      prod_towerWeight]
  rw [towerModelForm_comp N hL n, ← wedgePow_compContinuousLinearMap,
    compContinuousLinearMap_apply_basis, det_towerLin, hdet, fsModelForm_zero, h0]
  ring

/-- The top power's coefficient does not vanish at any chart point. -/
theorem localRep_towerTopForm_ne_zero (n : ℕ) (p : Tower N n) :
    localRep (fun x => wedgePow (towerForm N n) (N + 1 + n) x) p
      (chartAt (TModel N n) p p) (towerBasis N n) ≠ 0 := by
  rw [localRep_wedgePow _ _ (mem_chart_target (TModel N n) p),
    localRep_towerForm N n p (mem_chart_target (TModel N n) p),
    wedgePow_towerModelForm_towerBasis]
  exact mul_ne_zero (mul_ne_zero (pow_ne_zero _ (by norm_num))
    (Nat.cast_ne_zero.2 (Nat.factorial_ne_zero _))) (pow_ne_zero _ (inv_ne_zero (by positivity)))

/-- ★★ **The symplectic volume charges every nonempty open set**, at every level. -/
instance isOpenPosMeasure_towerVolume (n : ℕ) : (towerVolume N n).IsOpenPosMeasure :=
  isOpenPosMeasure_topFormMeasure (towerModelHaar N n) (towerBasis N n) _
    (wedgePow (towerForm N n) (N + 1 + n)).contMDiff_toFun (towerChartCover N n)
    (localRep_towerTopForm_ne_zero N n)

/-- A point of the arena. -/
def towerOrigin : ∀ n, Tower N n
  | 0 => ((origin 0, 0) : KSigma (N + 1))
  | n + 1 => ((towerOrigin n, 0) : Tower N n × KTorus)

/-- The total symplectic volume is not zero. -/
theorem towerVolume_univ_ne_zero (n : ℕ) : towerVolume N n Set.univ ≠ 0 :=
  ((isOpen_univ (X := Tower N n)).measure_pos (towerVolume N n)
    ⟨towerOrigin N n, Set.mem_univ _⟩).ne'

theorem towerVolume_univ_ne_top (n : ℕ) : towerVolume N n Set.univ ≠ ⊤ :=
  measure_ne_top _ _

/-! ### A finite measure invariant under the translations of a torus -/

/-- **A finite measure on `X × T²` invariant under the translations of the torus is its marginal
times Haar.** -/
theorem prod_volume_of_map_addLeft {X : Type*} [MeasurableSpace X] (ν : Measure (X × KTorus))
    [IsFiniteMeasure ν]
    (hν : ∀ θ : KTorus, Measure.map (fun p : X × KTorus => (p.1, θ + p.2)) ν = ν) :
    (ν.map Prod.fst).prod (volume : Measure KTorus) = ν := by
  have : Measure.IsAddHaarMeasure (volume : Measure KTorus) :=
    Measure.prod.instIsAddHaarMeasure (volume : Measure (AddCircle (1 : ℝ)))
      (volume : Measure (AddCircle (1 : ℝ)))
  have hmeas : ∀ θ : KTorus, Measurable (fun p : X × KTorus => (p.1, θ + p.2)) := fun θ =>
    measurable_fst.prodMk ((measurable_const_add θ).comp measurable_snd)
  refine Measure.prod_eq fun A B hA hB => ?_
  set σ : Measure KTorus := (ν.restrict (A ×ˢ Set.univ)).map Prod.snd with hσ
  have hσB : ∀ B : Set KTorus, MeasurableSet B → σ B = ν (A ×ˢ B) := fun B hB => by
    rw [hσ, Measure.map_apply measurable_snd hB, Measure.restrict_apply (measurable_snd hB)]
    congr 1
    ext ⟨x, y⟩
    simp [and_comm]
  have : σ.IsAddLeftInvariant := ⟨fun θ => by
    have h1 : ((fun y : KTorus => θ + y) ∘ Prod.snd)
        = Prod.snd ∘ (fun p : X × KTorus => (p.1, θ + p.2)) := rfl
    have h2 : (ν.restrict (A ×ˢ Set.univ)).map (fun p : X × KTorus => (p.1, θ + p.2))
        = ν.restrict (A ×ˢ Set.univ) := by
      have h3 : (fun p : X × KTorus => (p.1, θ + p.2)) ⁻¹' (A ×ˢ Set.univ)
          = A ×ˢ Set.univ := by
        ext ⟨x, y⟩
        simp
      conv_lhs => rw [← h3]
      rw [← Measure.restrict_map (hmeas θ) (hA.prod MeasurableSet.univ), hν θ]
    rw [hσ, Measure.map_map (measurable_const_add θ) measurable_snd, h1,
      ← Measure.map_map measurable_snd (hmeas θ), h2]⟩
  have hσ_eq := Measure.isAddInvariant_eq_smul_of_compactSpace σ volume
  have hσuniv : σ Set.univ = (ν.map Prod.fst) A := by
    rw [hσB _ MeasurableSet.univ, Measure.map_apply measurable_fst hA, Set.prod_univ]
  rw [← hσB B hB, ← hσuniv, hσ_eq, Measure.smul_apply, Measure.smul_apply, measure_univ,
    ENNReal.smul_def, ENNReal.smul_def, smul_eq_mul, smul_eq_mul, mul_one]

/-- A finite measure on `ℂℙᴺ` invariant under the unitary group is its mass times the
Fubini–Study measure. -/
theorem eq_smul_fsMeasure (p₀ : CPN (N + 1)) (μ : Measure (CPN (N + 1))) [IsFiniteMeasure μ]
    (hμ : ∀ U : Matrix.unitaryGroup (Fin (N + 1)) ℂ, Measure.map (fun x => U • x) μ = μ) :
    μ = μ Set.univ • fsMeasure p₀ := by
  by_cases h0 : μ Set.univ = 0
  · rw [h0, zero_smul]
    exact Measure.measure_univ_eq_zero.1 h0
  have hct : μ Set.univ ≠ ⊤ := measure_ne_top _ _
  set ν : Measure (CPN (N + 1)) := (μ Set.univ)⁻¹ • μ with hν
  have : IsProbabilityMeasure ν :=
    ⟨by rw [hν, Measure.smul_apply, smul_eq_mul, ENNReal.inv_mul_cancel h0 hct]⟩
  have hνU : ∀ U : Matrix.unitaryGroup (Fin (N + 1)) ℂ,
      Measure.map (fun x => U • x) ν = ν := fun U => by
    rw [hν, Measure.map_smul _ (continuous_const_smul U).measurable.aemeasurable, hμ U]
  rw [← fsMeasure_unique p₀ ν hνU, hν, smul_smul, ENNReal.mul_inv_cancel h0 hct, one_smul]

/-- **One more torus.** If the finite measures of `X` invariant under a set of homeomorphisms
are the multiples of `μ`, then a finite measure of `X × T²` invariant under their lifts and under
the translations of the torus is its mass times `μ ⊗ vol`. -/
theorem eq_smul_prod_step {X : Type*} [TopologicalSpace X] [MeasurableSpace X] [BorelSpace X]
    (μ : Measure X) (G : Set (X ≃ₜ X))
    (huniq : ∀ ρ : Measure X, IsFiniteMeasure ρ → (∀ g ∈ G, Measure.map g ρ = ρ) →
      ρ = ρ Set.univ • μ)
    (ν : Measure (X × KTorus)) (hfin : IsFiniteMeasure ν)
    (hG : ∀ g ∈ G, Measure.map (g.prodCongr (Homeomorph.refl KTorus)) ν = ν)
    (hθ : ∀ θ : KTorus,
      Measure.map ((Homeomorph.refl X).prodCongr (Homeomorph.addLeft θ)) ν = ν) :
    ν = ν Set.univ • μ.prod (volume : Measure KTorus) := by
  have hprod := prod_volume_of_map_addLeft ν fun θ => hθ θ
  have hinv : ∀ g ∈ G, Measure.map g (ν.map Prod.fst) = ν.map Prod.fst := fun g hg => by
    have hgm : Measurable (g : X → X) := g.continuous.measurable
    have hc : ((g : X → X) ∘ Prod.fst)
        = Prod.fst ∘ (Prod.map g id : X × KTorus → X × KTorus) := rfl
    have hνg : Measure.map (Prod.map g id : X × KTorus → X × KTorus) ν = ν := hG g hg
    rw [Measure.map_map hgm measurable_fst, hc,
      ← Measure.map_map measurable_fst (hgm.prodMap measurable_id), hνg]
  have hIH := huniq (ν.map Prod.fst) inferInstance hinv
  have huniv : (ν.map Prod.fst) Set.univ = ν Set.univ := by
    rw [Measure.map_apply measurable_fst MeasurableSet.univ, Set.preimage_univ]
  rw [huniv] at hIH
  calc ν = (ν.map Prod.fst).prod (volume : Measure KTorus) := hprod.symm
    _ = (ν Set.univ • μ).prod (volume : Measure KTorus) :=
        congrArg (fun ρ : Measure X => ρ.prod (volume : Measure KTorus)) hIH
    _ = ν Set.univ • μ.prod (volume : Measure KTorus) := Measure.prod_smul_left _

/-! ### The symmetries of the arena that the identification uses -/

/-- **The symmetries used**: the unitary group on the carrier and the translations of each
torus, each acting as the identity on the other factors. -/
def towerSym : ∀ n, Set (Tower N n ≃ₜ Tower N n)
  | 0 => {g : KSigma (N + 1) ≃ₜ KSigma (N + 1) |
      (∃ U : Matrix.unitaryGroup (Fin (N + 1)) ℂ,
        g = (Homeomorph.smul U).prodCongr (Homeomorph.refl KTorus))
      ∨ ∃ θ : KTorus, g = (Homeomorph.refl (CPN (N + 1))).prodCongr (Homeomorph.addLeft θ)}
  | n + 1 => {g : Tower N n × KTorus ≃ₜ Tower N n × KTorus |
      (∃ h ∈ towerSym n, g = h.prodCongr (Homeomorph.refl KTorus))
      ∨ ∃ θ : KTorus, g = (Homeomorph.refl (Tower N n)).prodCongr (Homeomorph.addLeft θ)}

/-- Each symmetry preserves the form in charts. -/
theorem preservesLocalRep_towerForm : ∀ (n : ℕ) (g : Tower N n ≃ₜ Tower N n),
    g ∈ towerSym N n → PreservesLocalRep (fun p => towerForm N n p) g
  | 0, g, hg => by
    have hg' : (∃ U : Matrix.unitaryGroup (Fin (N + 1)) ℂ,
          g = (Homeomorph.smul U).prodCongr (Homeomorph.refl KTorus))
        ∨ ∃ θ : KTorus, g = (Homeomorph.refl (CPN (N + 1))).prodCongr (Homeomorph.addLeft θ) :=
      hg
    rcases hg' with ⟨U, rfl⟩ | ⟨θ, rfl⟩
    · exact preservesLocalRep_arenaForm_smul N U
    · exact preservesLocalRep_arenaForm_addLeft N θ
  | n + 1, g, hg => by
    have hg' : (∃ h ∈ towerSym N n, g = h.prodCongr (Homeomorph.refl KTorus))
        ∨ ∃ θ : KTorus, g = (Homeomorph.refl (Tower N n)).prodCongr (Homeomorph.addLeft θ) :=
      hg
    rcases hg' with ⟨h, hh, rfl⟩ | ⟨θ, rfl⟩
    · exact PreservesLocalRep.prodMap (α := fun x => towerForm N n x)
        (β := fun y => AddCircle.torusAreaForm (T := 1) (T' := 1) y)
        (preservesLocalRep_towerForm n h hh) (preservesLocalRep_id _)
    · exact PreservesLocalRep.prodMap (α := fun x => towerForm N n x)
        (β := fun y => AddCircle.torusAreaForm (T := 1) (T' := 1) y)
        (preservesLocalRep_id _)
        (preservesLocalRep_constFamily TorusForm.areaForm
          ((AddCircle.isChartTranslation_addLeft θ.1).prodMap
            (AddCircle.isChartTranslation_addLeft θ.2)))

/-- Each symmetry preserves the symplectic volume. -/
theorem towerVolume_map_towerSym (n : ℕ) (g : Tower N n ≃ₜ Tower N n)
    (hg : g ∈ towerSym N n) : Measure.map g (towerVolume N n) = towerVolume N n :=
  PreservesLocalRep.map_topFormMeasure (towerModelHaar N n) (towerBasis N n)
    (towerChartCover N n) g ((preservesLocalRep_towerForm N n g hg).wedgePow (N + 1 + n))

/-! ### The product measure, and the identification -/

/-- **The product measure of the arena with `n + 1` tori**: `μ_FS ⊗ vol_{T²} ⊗ … ⊗ vol_{T²}`. -/
def towerMu (p₀ : CPN (N + 1)) : ∀ n, Measure (Tower N n)
  | 0 => kMuL p₀
  | n + 1 => (towerMu p₀ n).prod (volume : Measure KTorus)

instance instProbTowerMu (p₀ : CPN (N + 1)) : ∀ n, IsProbabilityMeasure (towerMu N p₀ n)
  | 0 => instProbKMuL p₀
  | n + 1 => letI := instProbTowerMu p₀ n
    inferInstanceAs (IsProbabilityMeasure ((towerMu N p₀ n).prod (volume : Measure KTorus)))

/-- **A finite measure of the arena invariant under the symmetries is its mass times the
product measure.** -/
theorem eq_smul_towerMu (p₀ : CPN (N + 1)) : ∀ (n : ℕ) (ν : Measure (Tower N n)),
    IsFiniteMeasure ν → (∀ g ∈ towerSym N n, Measure.map g ν = ν) →
    ν = ν Set.univ • towerMu N p₀ n
  | 0, ν, inst, h =>
    eq_smul_prod_step (X := CPN (N + 1)) (fsMeasure p₀)
      (Set.range fun U : Matrix.unitaryGroup (Fin (N + 1)) ℂ => Homeomorph.smul U)
      (fun ρ hρ hinv => @eq_smul_fsMeasure N p₀ ρ hρ fun U =>
        hinv (Homeomorph.smul U) ⟨U, rfl⟩)
      ν inst
      (by
        rintro _ ⟨U, rfl⟩
        exact h ((Homeomorph.smul U).prodCongr (Homeomorph.refl KTorus)) (Or.inl ⟨U, rfl⟩))
      (fun θ => h ((Homeomorph.refl (CPN (N + 1))).prodCongr (Homeomorph.addLeft θ))
        (Or.inr ⟨θ, rfl⟩))
  | n + 1, ν, inst, h =>
    eq_smul_prod_step (X := Tower N n) (towerMu N p₀ n) (towerSym N n)
      (fun ρ hρ hinv => eq_smul_towerMu p₀ n ρ hρ hinv) ν inst
      (fun g hg => h (g.prodCongr (Homeomorph.refl KTorus)) (Or.inl ⟨g, hg, rfl⟩))
      (fun θ => h ((Homeomorph.refl (Tower N n)).prodCongr (Homeomorph.addLeft θ))
        (Or.inr ⟨θ, rfl⟩))

/-- ★★★ **The symplectic volume of the arena with `n + 1` tori is its mass times
`μ_FS ⊗ vol_{T²} ⊗ … ⊗ vol_{T²}`**, for every base point `p₀`. -/
theorem towerVolume_eq_smul_towerMu (p₀ : CPN (N + 1)) (n : ℕ) :
    towerVolume N n = towerVolume N n Set.univ • towerMu N p₀ n :=
  eq_smul_towerMu N p₀ n (towerVolume N n) (isFiniteMeasure_towerVolume N n)
    (towerVolume_map_towerSym N n)

variable {N}

/-- ★★ **Liouville for the product measure, at every level**: the Hamiltonian flow of every
smooth energy of the arena preserves `μ_FS ⊗ vol_{T²} ⊗ … ⊗ vol_{T²}`. -/
theorem towerMu_map_hamiltonianFlow (p₀ : CPN (N + 1)) {n : ℕ} {H : Tower N n → ℝ}
    (hH : ContMDiff 𝓘(ℝ, TModel N n) 𝓘(ℝ, ℝ) ∞ H) (t : ℝ) :
    Measure.map ((towerForm_isSymplectic N n).hamiltonianFlow hH t) (towerMu N p₀ n)
      = towerMu N p₀ n := by
  have h := towerVolume_map_hamiltonianFlow hH t
  rw [towerVolume_eq_smul_towerMu N p₀ n, Measure.map_smul _
    ((towerForm_isSymplectic N n).continuous_hamiltonianFlow hH t).measurable.aemeasurable] at h
  ext s hs
  have hs' := congrArg (fun μ : Measure (Tower N n) => μ s) h
  simp only [Measure.smul_apply, smul_eq_mul] at hs'
  exact (ENNReal.mul_right_inj (towerVolume_univ_ne_zero N n) (towerVolume_univ_ne_top N n)).1 hs'

/-! ### The coordinates carrier, pointers -/

/-- Appending one torus to a list of `n + 1` is measure preserving. -/
theorem measurePreserving_snoc (n : ℕ) :
    MeasurePreserving
      (fun q : (Fin (n + 1) → KTorus) × KTorus =>
        (Fin.snoc (α := fun _ => KTorus) q.1 q.2 : Fin (n + 1 + 1) → KTorus))
      ((volume : Measure (Fin (n + 1) → KTorus)).prod (volume : Measure KTorus)) volume := by
  have h := (volume_preserving_piFinSuccAbove (fun _ : Fin (n + 1 + 1) => KTorus)
    (Fin.last (n + 1))).symm
  have hs := Measure.measurePreserving_swap (μ := (volume : Measure (Fin (n + 1) → KTorus)))
    (ν := (volume : Measure KTorus))
  have hfun : (fun q : (Fin (n + 1) → KTorus) × KTorus =>
        (Fin.snoc (α := fun _ => KTorus) q.1 q.2 : Fin (n + 1 + 1) → KTorus))
      = (MeasurableEquiv.piFinSuccAbove (fun _ : Fin (n + 1 + 1) => KTorus)
          (Fin.last (n + 1))).symm ∘ Prod.swap := by
    funext q
    exact (Fin.insertNth_last' q.2 q.1).symm
  rw [hfun]
  exact h.comp hs

variable (N)

/-- The coordinates of the arena with one torus. -/
theorem measurePreserving_coords_zero (p₀ : CPN (N + 1)) :
    MeasurePreserving
      (fun z : KSigma (N + 1) => ((z.1, fun _ : Fin 1 => z.2) : CPN (N + 1) × (Fin 1 → KTorus)))
      (kMuL p₀) ((fsMeasure p₀).prod volume) :=
  (MeasurePreserving.id (fsMeasure p₀)).prod
    (volume_preserving_funUnique (Fin 1) KTorus).symm

/-- The coordinates with one more torus. -/
theorem measurePreserving_coords_step {X : Type*} [MeasurableSpace X] {μ : Measure X}
    [SFinite μ] (p₀ : CPN (N + 1)) {n : ℕ} {c : X → CPN (N + 1) × (Fin (n + 1) → KTorus)}
    (hc : MeasurePreserving c μ ((fsMeasure p₀).prod volume)) :
    MeasurePreserving
      (fun p : X × KTorus =>
        (((c p.1).1, (Fin.snoc (α := fun _ => KTorus) (c p.1).2 p.2 : Fin (n + 1 + 1) → KTorus)) :
          CPN (N + 1) × (Fin (n + 1 + 1) → KTorus)))
      (μ.prod (volume : Measure KTorus)) ((fsMeasure p₀).prod volume) :=
  (((MeasurePreserving.id (fsMeasure p₀)).prod (measurePreserving_snoc n)).comp
    (measurePreserving_prodAssoc (fsMeasure p₀) (volume : Measure (Fin (n + 1) → KTorus))
      (volume : Measure KTorus))).comp
    (hc.prod (MeasurePreserving.id (volume : Measure KTorus)))

/-- **The coordinates of the arena**: the carrier's ray and the list of `n + 1` pointer
pairs. -/
def towerCoords (n : ℕ) (z : Tower N n) : CPN (N + 1) × (Fin (n + 1) → KTorus) :=
  (towerCarrier N n z, towerPointers N n z)

/-- ★★ **In the coordinates carrier, pointers the product measure is `μ_FS ⊗ vol`** on
`ℂℙᴺ × (Fin (n + 1) → T²)`. -/
theorem measurePreserving_towerCoords (p₀ : CPN (N + 1)) : ∀ n,
    MeasurePreserving (towerCoords N n) (towerMu N p₀ n) ((fsMeasure p₀).prod volume)
  | 0 => measurePreserving_coords_zero N p₀
  | n + 1 => measurePreserving_coords_step N p₀ (measurePreserving_towerCoords p₀ n)

theorem map_towerCoords_towerMu (p₀ : CPN (N + 1)) (n : ℕ) :
    Measure.map (towerCoords N n) (towerMu N p₀ n) = (fsMeasure p₀).prod volume :=
  (measurePreserving_towerCoords N p₀ n).map_eq

theorem towerVolume_apply (p₀ : CPN (N + 1)) (n : ℕ) (A : Set (Tower N n)) :
    towerVolume N n A = towerVolume N n Set.univ * towerMu N p₀ n A := by
  conv_lhs => rw [towerVolume_eq_smul_towerMu N p₀ n]
  rw [Measure.smul_apply, smul_eq_mul]

/-- ★★★ **The symplectic volume of a set of the arena** is the total mass times the
`μ_FS`-integral, over the carrier, of the Haar volume of the pointer lists at that carrier. -/
theorem towerVolume_coords_preimage (p₀ : CPN (N + 1)) (n : ℕ)
    {E : Set (CPN (N + 1) × (Fin (n + 1) → KTorus))} (hE : MeasurableSet E) :
    towerVolume N n (towerCoords N n ⁻¹' E)
      = towerVolume N n Set.univ * ∫⁻ x, volume (Prod.mk x ⁻¹' E) ∂fsMeasure p₀ := by
  rw [towerVolume_apply N p₀,
    (measurePreserving_towerCoords N p₀ n).measure_preimage hE.nullMeasurableSet,
    Measure.prod_apply hE]

/-- **A set of carriers and a set of pointer lists**: the symplectic volume is the mass times
the product of their volumes. -/
theorem towerVolume_carrier_pointers (p₀ : CPN (N + 1)) (n : ℕ) {K : Set (CPN (N + 1))}
    (hK : MeasurableSet K) {A : Set (Fin (n + 1) → KTorus)} (hA : MeasurableSet A) :
    towerVolume N n {z | towerCarrier N n z ∈ K ∧ towerPointers N n z ∈ A}
      = towerVolume N n Set.univ * (fsMeasure p₀ K * volume A) := by
  have h : {z : Tower N n | towerCarrier N n z ∈ K ∧ towerPointers N n z ∈ A}
      = towerCoords N n ⁻¹' (K ×ˢ A) := rfl
  rw [h, towerVolume_apply N p₀,
    (measurePreserving_towerCoords N p₀ n).measure_preimage (hK.prod hA).nullMeasurableSet,
    Measure.prod_prod]

/-- **A set of carriers and one set for each pointer**: the symplectic volume is the mass times
the carriers' Fubini–Study measure times the product of the pointer sets' Haar volumes. -/
theorem towerVolume_carrier_pi (p₀ : CPN (N + 1)) (n : ℕ) {K : Set (CPN (N + 1))}
    (hK : MeasurableSet K) {B : Fin (n + 1) → Set KTorus} (hB : ∀ i, MeasurableSet (B i)) :
    towerVolume N n {z | towerCarrier N n z ∈ K ∧ ∀ i, towerPointers N n z i ∈ B i}
      = towerVolume N n Set.univ * (fsMeasure p₀ K * ∏ i, volume (B i)) := by
  have h : {z : Tower N n | towerCarrier N n z ∈ K ∧ ∀ i, towerPointers N n z i ∈ B i}
      = {z | towerCarrier N n z ∈ K ∧ towerPointers N n z ∈ Set.pi Set.univ B} := by
    ext z
    exact and_congr_right fun _ => (Set.mem_univ_pi).symm
  rw [h, towerVolume_carrier_pointers N p₀ n hK (MeasurableSet.univ_pi hB), volume_pi_pi]

/-! ### The total mass -/

section MassStep

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [MeasurableSpace E]
  {S : Type*} [TopologicalSpace S] [ChartedSpace E S]

omit [NormedSpace ℝ E] in
/-- A chart integral of a function of the base, over a chart with one more torus. -/
theorem setLIntegral_chartAt_target_fst (μ : Measure E) [SFinite μ] {f : E → ℝ≥0∞}
    (hf : Measurable f) (p : S × KTorus) :
    ∫⁻ w in (chartAt (E × (ℝ × ℝ)) p).target, f w.1
        ∂(μ.prod ((volume : Measure ℝ).prod (volume : Measure ℝ)))
      = ∫⁻ w in (chartAt E p.1).target, f w ∂μ := by
  rw [Prod.chartAt_prod_target, ← Measure.prod_restrict]
  have hg : AEMeasurable (fun _ : ℝ × ℝ => (1 : ℝ≥0∞))
      (((volume : Measure ℝ).prod volume).restrict (chartAt (ℝ × ℝ) p.2).target) :=
    aemeasurable_const
  have hprod := lintegral_prod_mul
    (hf.aemeasurable (μ := μ.restrict (chartAt E p.1).target)) hg
  simp only [mul_one] at hprod
  rw [hprod, lintegral_one, Measure.restrict_apply_univ, volume_prod_chartAt_target,
    ENNReal.ofReal_one, mul_one, mul_one]

omit [NormedSpace ℝ E] [MeasurableSpace E] in
/-- The chart domain with one more torus has the product measure of the base's chart domain. -/
theorem prod_volume_chartAt_source [MeasurableSpace S] (μ : Measure S)
    (p : S × KTorus) :
    (μ.prod (volume : Measure KTorus)) (chartAt (E × (ℝ × ℝ)) p).source
      = μ (chartAt E p.1).source := by
  obtain ⟨x, y₁, y₂⟩ := p
  rw [Prod.chartAt_prod_source, Measure.prod_prod, Prod.chartAt_prod_source,
    Measure.volume_eq_prod, Measure.prod_prod, AddCircle.chartAt_eq, AddCircle.chartAt_eq,
    AddCircle.translationChart_source, AddCircle.translationChart_source,
    AddCircle.volume_compl_singleton, AddCircle.volume_compl_singleton, ENNReal.ofReal_one,
    mul_one, mul_one]

end MassStep

theorem measurable_tmodelCarrier : ∀ n, Measurable (tmodelCarrier N n)
  | 0 => measurable_fst
  | n + 1 => (measurable_tmodelCarrier n).comp measurable_fst

/-- The density of the symplectic volume in a chart, without the factorial: a function of the
carrier's coordinate alone. -/
def towerDens (v : Fin N → ℂ) : ℝ≥0∞ :=
  ENNReal.ofReal ((4 : ℝ) ^ N * ((1 + ‖toLpCLM v‖ ^ 2)⁻¹) ^ (N + 1))

theorem measurable_towerDens : Measurable (towerDens N) := by
  have hc : Continuous fun v : Fin N → ℂ =>
      (4 : ℝ) ^ N * ((1 + ‖toLpCLM v‖ ^ 2)⁻¹) ^ (N + 1) :=
    continuous_const.mul (((continuous_const.add
      ((toLpCLM (n := N)).continuous.norm.pow 2)).inv₀
      fun v => (by positivity : (1 : ℝ) + ‖toLpCLM v‖ ^ 2 ≠ 0)).pow _)
  exact ENNReal.measurable_ofReal.comp hc.measurable

/-- The integral of the density over a chart's target. -/
def towerChartInt (n : ℕ) (p : Tower N n) : ℝ≥0∞ :=
  ∫⁻ w in (chartAt (TModel N n) p).target, towerDens N (tmodelCarrier N n w) ∂towerModelHaar N n

/-- One more torus does not change the chart integral: the torus chart has area `1`. -/
theorem towerChartInt_succ (n : ℕ) (p : Tower N n × KTorus) :
    towerChartInt N (n + 1) p = towerChartInt N n p.1 :=
  setLIntegral_chartAt_target_fst (towerModelHaar N n)
    ((measurable_towerDens N).comp (measurable_tmodelCarrier N n)) p

/-- **The symplectic volume of a chart domain**: `(N + 1 + n)!` times the chart integral of the
density. -/
theorem towerVolume_chartAt_source (n : ℕ) (p : Tower N n) :
    towerVolume N n (chartAt (TModel N n) p).source
      = ENNReal.ofReal (N + 1 + n).factorial * towerChartInt N n p := by
  have hS : MeasurableSet (chartAt (TModel N n) p).source :=
    (chartAt (TModel N n) p).open_source.measurableSet
  have hT₀ : (chartAt (TModel N n) p).target
      ∩ (chartAt (TModel N n) p).symm ⁻¹' (chartAt (TModel N n) p).source
      = (chartAt (TModel N n) p).target :=
    Set.inter_eq_left.2 fun w hw => (chartAt (TModel N n) p).map_target hw
  unfold towerVolume
  rw [topFormMeasure_apply_of_subset_source _ _ _ _ p hS subset_rfl,
    chartMeasure_apply _ _ _ _ hS, hT₀, towerChartInt,
    ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  refine setLIntegral_congr_fun (chartAt (TModel N n) p).open_target.measurableSet
    fun w hw => ?_
  show ENNReal.ofReal |localRep (fun x => wedgePow (towerForm N n) (N + 1 + n) x) p w
      (towerBasis N n)| = _
  rw [localRep_wedgePow _ _ hw, localRep_towerForm N n p hw,
    wedgePow_towerModelForm_towerBasis, towerDens,
    ← ENNReal.ofReal_mul (Nat.cast_nonneg _)]
  congr 1
  have hc : (0 : ℝ) ≤ ((1 + ‖toLpCLM (tmodelCarrier N n w)‖ ^ 2)⁻¹) ^ (N + 1) := by positivity
  rw [abs_mul, abs_mul, abs_pow, abs_neg, abs_of_nonneg hc, Nat.abs_cast,
    abs_of_pos (by norm_num : (0 : ℝ) < 4)]
  ring

/-- The chart domain at the origin has full product measure. -/
theorem towerMu_chartAt_source (p₀ : CPN (N + 1)) : ∀ n,
    towerMu N p₀ n (chartAt (TModel N n) (towerOrigin N n)).source = 1
  | 0 => kMuL_chartAt_source N p₀ 0
  | n + 1 =>
    (prod_volume_chartAt_source (E := TModel N n) (towerMu N p₀ n)
      ((towerOrigin N n, 0) : Tower N n × KTorus)).trans (towerMu_chartAt_source p₀ n)

theorem towerVolume_univ_eq_chartInt (n : ℕ) :
    towerVolume N n Set.univ
      = ENNReal.ofReal (N + 1 + n).factorial * towerChartInt N n (towerOrigin N n) := by
  have h := towerVolume_chartAt_source N n (towerOrigin N n)
  rw [towerVolume_apply N (origin 0) n, towerMu_chartAt_source, mul_one] at h
  exact h

/-- ★★ **One more torus multiplies the total symplectic volume by `N + n + 2`.** -/
theorem towerVolume_univ_succ (n : ℕ) :
    towerVolume N (n + 1) Set.univ = ENNReal.ofReal (N + n + 2) * towerVolume N n Set.univ := by
  rw [towerVolume_univ_eq_chartInt N (n + 1), towerVolume_univ_eq_chartInt N n,
    show towerChartInt N (n + 1) (towerOrigin N (n + 1)) = towerChartInt N n (towerOrigin N n)
      from towerChartInt_succ N n ((towerOrigin N n, 0) : Tower N n × KTorus),
    ← mul_assoc, ← ENNReal.ofReal_mul (by positivity)]
  congr 2
  rw [show N + 1 + (n + 1) = (N + 1 + n) + 1 from rfl, Nat.factorial_succ]
  push_cast
  ring

/-- ★★★ **The total symplectic volume of the arena with `n + 1` tori**:
`(4π)ᴺ (N + 1 + n)! / N!`. -/
theorem towerVolume_univ : ∀ n, towerVolume N n Set.univ
    = ENNReal.ofReal ((4 * Real.pi) ^ N * (N + 1 + n).factorial / N.factorial)
  | 0 => by
    refine (arenaVolume_univ N).trans ?_
    congr 1
    have hN : (N.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (Nat.factorial_ne_zero N)
    rw [show N + 1 + 0 = N + 1 from rfl, Nat.factorial_succ]
    push_cast
    field_simp
  | n + 1 => by
    rw [towerVolume_univ_succ, towerVolume_univ n, ← ENNReal.ofReal_mul (by positivity)]
    congr 1
    rw [show N + 1 + (n + 1) = (N + 1 + n) + 1 from rfl, Nat.factorial_succ]
    push_cast
    ring

end LF4
end CSD

end
