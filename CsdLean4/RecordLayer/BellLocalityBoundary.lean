/-
Copyright (c) 2026 Zayn Blore. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zayn Blore
-/
module

public import CsdLean4.RecordLayer.LocalityClassification
public import CsdLean4.LF6.NudgeLocality

/-!
# The assumption of Bell's that fails, for outcomes read after the local measurement chain

**Category:** 7-SigmaLayer (the record layer). The author's programme "Completion of emergent
spacetime and resolution of locality" (2026-12-27), SP0.4, with the part of SP0.3 that the
corpus's chain supports; `specs/operational-spacetime-architecture.md` §9. No new
assumption.

`RecordLayer/LocalityClassification.lean` (UD-493) classified a model whose outcome maps
are cut out of `Σ` by volume. Here the outcome maps are read off the corpus's measurement
chain. The underlying state of one run is `(p₀, θ)`: the prepared ray `p₀`, the same in
every run, and the fibre point `θ`, unknown, with Haar volume. For the pair of settings
`(a, b)` the chain carries the ray to `p_{a,b}`; in the corpus that is the product of two
wing-local maps applied to the singlet (`LF6.localMeasurementChain_factorises`), and it
leaves `θ` alone. The record is the basin of `Σ` that holds `(p_{a,b}, θ)`; the basins are
fixed by the apparatus and mention neither preparation nor setting
(`RecordLayer/GlobalBasin.lean`).

* `basinSlice`, `basinReadout`, `basinModel` — the outcome maps on the shared space of
  fibre points;
* `basinReadout_eq_of_mem`, `setOf_basinReadout_eq`, `measurable_basinReadout`,
  ★★ `volume_basinReadout`;
* ★★ `locality_of_table` — **any** deterministic model with one probability measure and
  the singlet's table at every pair of settings does not signal, and is not parameter
  independent for the single state, not response-local, not Bell-factorisable;
* ★★★ `localChain_bell_locality` — **for the outcomes read after the local chain**:
  one measure on the shared states (Haar on the fibre, whatever the settings); the
  singlet's table at every pair of settings; no signalling; **parameter independence for
  the single state fails**.

## What this says about where the dependence on the remote setting sits

The interaction is a product of two wing-local maps. The measure on the underlying states
does not depend on the settings. Given the state the outcomes are determined. What fails
is that wing A's record at the state `(p₀, θ)` is a function of `a` alone. It is read from
the basin of `(p_{a,b}, θ)`, and the basins' arcs on the fibre are set by the weights of
the joint ray `p_{a,b}`, which has no part belonging to wing A. The dependence on the
remote setting enters through the state not being a pair of states (L2 of §9), at the
reading of the record, and not through an interaction between the wings.

## Exact scope

* **The rays `p_{a,b}` enter as the vectors of `LF6.localDeisolation_pointer_volume_local`**
  (the dilated image of `localNudgeVec a b`). That each is the image of one prepared ray
  under a flow of the arena which is a product of wing-local flows is the content of
  `LF6/NudgeLocality.lean` and `LF6/LocalDeisolationFlow.lean` at the level of the
  matrices; a single flow on `Σ` with the settings as part of the state (setting
  mechanisms) is not constructed, and the wings are not placed in the spacetime arena
  (SP0.3 proper).
* **Which wing's record changes, at which states, and on what volume is not computed.** The
  theorem is that not both wings are parameter independent.
* The record rule is the corpus's (the context-fixed basin); it is used, not derived.
* One measurement on each wing.

References: `specs/future-work.md` (records to spacetime); `specs/BACKLOG.md` #448;
`specs/operational-spacetime-architecture.md` (§9);
`specs/unified-record-spacetime-plan.md` (UD-493, UD-494);
`RecordLayer/LocalityClassification.lean` (`ResponseLocal.not_reproducesSingletAtCHSH`);
`LF6/NudgeLocality.lean` (`localDeisolation_pointer_volume_local`,
`localMeasurementChain_factorises`); `RecordLayer/GlobalBasin.lean` (`globalBasin`,
`epistemicMeasure`, `globalBasin_ae_total`); `LF6/C1BellConsistency.lean`
(`integral_wing_mul_of_table`, `wingA_marginal_of_table`).
-/

@[expose] public section

noncomputable section

open MeasureTheory Set
open CSD.LF3 CSD.LF4 CSD.LF6 CSD.Empirical

namespace CSD.RecordLayer

/-! ### Any model with the table -/

/-- ★★ **Any deterministic model with one probability measure and the singlet's table.** -/
theorem locality_of_table {Λ : Type*} [MeasurableSpace Λ] (μ : Measure Λ)
    [IsProbabilityMeasure μ] (S : SharedContextOutcomeMaps Λ)
    (hS : MeasurableSharedContextOutcomeMaps S)
    (htab : ∀ C, ReproducesSingletTableAt μ S C) :
    OperationalNoSignalling μ S ∧ ¬ OnticParamIndep S ∧ ¬ ResponseLocal S
      ∧ ¬ BellFactorisable S := by
  have hnot : ¬ ResponseLocal S := fun h =>
    h.not_reproducesSingletAtCHSH hS μ fun i j =>
      integral_wing_mul_of_table μ S (chshContext i j) (hS _) (htab _)
  refine ⟨⟨fun a b b' s => ?_, fun a a' b t => ?_⟩,
    fun h => hnot ((responseLocal_iff_onticParamIndep _).2 h), hnot,
    fun h => hnot ((bellFactorisable_iff_responseLocal _).1 h)⟩
  · rw [wingA_marginal_of_table S ⟨a, b⟩ (hS _) (htab _) s,
      wingA_marginal_of_table S ⟨a, b'⟩ (hS _) (htab _) s]
  · rw [wingB_marginal_of_table S ⟨a, b⟩ (hS _) (htab _) t,
      wingB_marginal_of_table S ⟨a', b⟩ (hS _) (htab _) t]

/-! ### Outcomes read from the basins -/

variable {M : ℕ}

/-- The fibre points whose state over the ray `p` lies in the basin of pointer value `n` and
outcome `st`. -/
def basinSlice (p : CPN (M + 1)) (e : Fin 4 × Fin 4 ≃ Fin (M + 1)) (st : Sign × Sign)
    (n : Fin 4) : Set KTorus :=
  Prod.mk p ⁻¹' globalBasin (momentContext (M + 1)) (e (n, stIdx st))

theorem measurableSet_basinSlice (p : CPN (M + 1)) (e : Fin 4 × Fin 4 ≃ Fin (M + 1))
    (st : Sign × Sign) (n : Fin 4) : MeasurableSet (basinSlice p e st n) :=
  measurable_prodMk_left (measurableSet_globalBasin _ _)

theorem basinSlice_unique {p : CPN (M + 1)} {e : Fin 4 × Fin 4 ≃ Fin (M + 1)}
    {st st' : Sign × Sign} {n n' : Fin 4} {θ : KTorus} (h : θ ∈ basinSlice p e st n)
    (h' : θ ∈ basinSlice p e st' n') : n = n' ∧ st = st' := by
  by_contra hne
  have hidx : e (n, stIdx st) ≠ e (n', stIdx st') := fun heq => by
    have := e.injective heq
    rw [Prod.mk.injEq] at this
    exact hne ⟨this.1, stIdx.injective this.2⟩
  exact Set.disjoint_left.mp (globalBasin_pairwiseDisjoint (momentContext (M + 1)) hidx) h h'

open scoped Classical in
/-- **The outcome read from the basins** at the fibre point `θ`, over the ray `p`. -/
def basinReadout (p : CPN (M + 1)) (e : Fin 4 × Fin 4 ≃ Fin (M + 1)) (θ : KTorus) :
    Sign × Sign :=
  if h : ∃ st : Sign × Sign, ∃ n, θ ∈ basinSlice p e st n then h.choose
  else (Sign.plus, Sign.plus)

theorem basinReadout_eq_of_mem {p : CPN (M + 1)} {e : Fin 4 × Fin 4 ≃ Fin (M + 1)}
    {st : Sign × Sign} {n : Fin 4} {θ : KTorus} (h : θ ∈ basinSlice p e st n) :
    basinReadout p e θ = st := by
  unfold basinReadout
  split
  · rename_i hex
    obtain ⟨n', hn'⟩ := hex.choose_spec
    exact (basinSlice_unique hn' h).2
  · rename_i hex
    exact absurd ⟨st, n, h⟩ hex

/-- The set of fibre points read as `st`. -/
theorem setOf_basinReadout_eq (p : CPN (M + 1)) (e : Fin 4 × Fin 4 ≃ Fin (M + 1))
    (st : Sign × Sign) :
    {θ | basinReadout p e θ = st}
      = (⋃ n, basinSlice p e st n)
        ∪ ((⋃ st', ⋃ n, basinSlice p e st' n)ᶜ ∩ {_θ | (Sign.plus, Sign.plus) = st}) := by
  ext θ
  simp only [Set.mem_ofPred_eq, mem_union, mem_iUnion, mem_inter_iff, mem_compl_iff]
  constructor
  · intro h
    by_cases hex : ∃ st' : Sign × Sign, ∃ n, θ ∈ basinSlice p e st' n
    · obtain ⟨st', n, hn⟩ := hex
      rw [basinReadout_eq_of_mem hn] at h
      exact Or.inl ⟨n, h ▸ hn⟩
    · refine Or.inr ⟨hex, ?_⟩
      simp only [basinReadout, hex, ↓reduceDIte] at h
      exact h
  · rintro (⟨n, hn⟩ | ⟨hex, h⟩)
    · exact basinReadout_eq_of_mem hn
    · simp only [basinReadout, hex, ↓reduceDIte]
      exact h

theorem measurable_basinReadout (p : CPN (M + 1)) (e : Fin 4 × Fin 4 ≃ Fin (M + 1)) :
    Measurable (basinReadout p e) := by
  refine measurable_to_countable' fun st => ?_
  have : basinReadout p e ⁻¹' {st} = {θ | basinReadout p e θ = st} := rfl
  rw [this, setOf_basinReadout_eq]
  exact (MeasurableSet.iUnion fun n => measurableSet_basinSlice p e st n).union
    ((MeasurableSet.iUnion fun st' => MeasurableSet.iUnion fun n =>
      measurableSet_basinSlice p e st' n).compl.inter (MeasurableSet.const _))

/-- The fibre points over `p` that lie in no basin have volume zero. -/
theorem volume_compl_basinSlices (p : CPN (M + 1)) (e : Fin 4 × Fin 4 ≃ Fin (M + 1)) :
    (volume : Measure KTorus) (⋃ st', ⋃ n, basinSlice p e st' n)ᶜ = 0 := by
  have h0 := globalBasin_ae_total (momentContext (M + 1)) p
  have hm : MeasurableSet (univ \ ⋃ i, globalBasin (momentContext (M + 1)) i) :=
    MeasurableSet.univ.diff (MeasurableSet.iUnion fun i => measurableSet_globalBasin _ i)
  rw [show epistemicMeasure p = Measure.map (Prod.mk p) (volume : Measure KTorus) from
      Measure.dirac_prod p, Measure.map_apply measurable_prodMk_left hm] at h0
  refine measure_mono_null (fun θ hθ => ?_) h0
  simp only [mem_compl_iff, mem_iUnion, not_exists] at hθ
  simp only [mem_preimage, Set.mem_sdiff, mem_univ, true_and, mem_iUnion, not_exists]
  intro i hi
  refine hθ (stIdx.symm (e.symm i).2) (e.symm i).1 ?_
  show (p, θ) ∈ globalBasin (momentContext (M + 1)) (e ((e.symm i).1, stIdx (stIdx.symm _)))
  rw [Equiv.apply_symm_apply, Prod.mk.eta, Equiv.apply_symm_apply]
  exact hi

/-- ★★ **The volume read as `st`** is the sum of the volumes of its basins. -/
theorem volume_basinReadout (p : CPN (M + 1)) (e : Fin 4 × Fin 4 ≃ Fin (M + 1))
    (st : Sign × Sign) :
    (volume : Measure KTorus) {θ | basinReadout p e θ = st}
      = ∑ n : Fin 4,
        epistemicMeasure p (globalBasin (momentContext (M + 1)) (e (n, stIdx st))) := by
  have hA : (volume : Measure KTorus) (⋃ n, basinSlice p e st n)
      = ∑ n : Fin 4,
        epistemicMeasure p (globalBasin (momentContext (M + 1)) (e (n, stIdx st))) := by
    rw [measure_iUnion (fun n n' hnn' => Set.disjoint_left.mpr fun θ h h' =>
        hnn' (basinSlice_unique h h').1) (fun n => measurableSet_basinSlice p e st n),
      tsum_fintype]
    refine Finset.sum_congr rfl fun n _ => ?_
    rw [show epistemicMeasure p = Measure.map (Prod.mk p) (volume : Measure KTorus) from
        Measure.dirac_prod p,
      Measure.map_apply measurable_prodMk_left (measurableSet_globalBasin _ _)]
    rfl
  rw [← hA, setOf_basinReadout_eq]
  refine le_antisymm ?_ (measure_mono subset_union_left)
  refine (measure_union_le _ _).trans ?_
  rw [measure_mono_null inter_subset_left (volume_compl_basinSlices p e), add_zero]

/-- **The outcome maps read after the chain**, on the shared space of fibre points. -/
def basinModel (p : MeasurementContext → CPN (M + 1)) (e : Fin 4 × Fin 4 ≃ Fin (M + 1)) :
    SharedContextOutcomeMaps KTorus :=
  ⟨fun C θ => basinReadout (p C) e θ⟩

/-- ★★★ **Outcomes read after the local chain: which assumption of Bell's fails.** -/
theorem localChain_bell_locality (e : Fin 4 × Fin 4 ≃ Fin (M + 1))
    (ψ' : MeasurementContext → EuclideanSpace ℂ (Fin (M + 1)))
    (hψ'eq : ∀ C, ψ' C = LinearIsometryEquiv.piLpCongrLeft 2 ℂ ℂ e
        (Matrix.toEuclideanLin localDeisolationV (localNudgeVec C.a C.b)))
    (hψ'0 : ∀ C, ψ' C ≠ 0) :
    (∀ C, ReproducesSingletTableAt (volume : Measure KTorus)
        (basinModel (fun C => Projectivization.mk ℂ (ψ' C) (hψ'0 C)) e) C)
      ∧ OperationalNoSignalling (volume : Measure KTorus)
        (basinModel (fun C => Projectivization.mk ℂ (ψ' C) (hψ'0 C)) e)
      ∧ ¬ OnticParamIndep (basinModel (fun C => Projectivization.mk ℂ (ψ' C) (hψ'0 C)) e)
      ∧ ¬ ResponseLocal (basinModel (fun C => Projectivization.mk ℂ (ψ' C) (hψ'0 C)) e)
      ∧ ¬ BellFactorisable
        (basinModel (fun C => Projectivization.mk ℂ (ψ' C) (hψ'0 C)) e) := by
  have htab : ∀ C, ReproducesSingletTableAt (volume : Measure KTorus)
      (basinModel (fun C => Projectivization.mk ℂ (ψ' C) (hψ'0 C)) e) C := by
    intro C s t
    show (volume : Measure KTorus) {θ | basinReadout _ e θ = (s, t)} = _
    rw [volume_basinReadout, ← localDeisolation_pointer_volume_local C.a C.b e (ψ' C)
      (hψ'eq C) (hψ'0 C) s t, ENNReal.ofReal_sum_of_nonneg fun n _ => ENNReal.toReal_nonneg]
    exact Finset.sum_congr rfl fun n _ => (ENNReal.ofReal_toReal (measure_ne_top _ _)).symm
  exact ⟨htab, locality_of_table _ _ (fun C => measurable_basinReadout _ e) htab⟩

end CSD.RecordLayer

end
