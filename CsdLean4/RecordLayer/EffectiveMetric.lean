/-
Copyright (c) 2026 Zayn Blore. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zayn Blore
-/
module

public import CsdLean4.RecordLayer.RecordHolonomy
public import CsdLean4.RecordLayer.BoostComposition

/-!
# Space-time charts as an atlas: transitions read from records, the flat family, an interval

**Category:** 7-SigmaLayer (the record layer). BACKLOG #447, RS11, tasks 4, 5, 6 and 8, owed
items (a) and (d) of block (29); the architecture is
`specs/operational-spacetime-architecture.md` §8 (nodes C4, C6, C8). No assumption: chart
kinematics only, no flow in this file.

`RecordLayer/LocalOperationalChart.lean` has plane charts, where the comparison of two charts
is one number. Space-time charts take values in a vector space `V` (for the corpus,
`ℝ × E`), and the comparison of two charts is a linear map. Here that map is read from the
separations of events both groups record, the flatness test is proved for the group of
linear maps, the test is given with errors for a triangle of groups, the corpus's observer
groups are shown to form a flat atlas, and the condition for the charts to define one
interval is stated.

* `SpacetimeAtlas`, `IsTransition`, `sepSet`;
* ★★ `transition_unique` — **the linear map between two charts is fixed by the records, once
  the separations both groups record span `V`**;
* `IsLinearFlat`, ★★★ `holonomy_eq_one_of_flat`, `not_flat_of_holonomy` — **the test in
  space-time: in a flat atlas the transitions around every closed chain of charts with
  spanning overlaps compose to the identity**;
* ★★ `triangle_defect_le`, ★★★ `holonomy_separation_defect_le` — **with errors**: if three
  groups' chart points of each event agree through the transitions within `η₁, η₂, η₃`, the
  composed transition moves the separation of any two such events by at most
  `2 (η₁ + ‖T₁‖ η₂ + ‖T₁‖ ‖T₂‖ η₃)`. A holonomy that moves a recorded separation by more
  than that is detected;
* `boostLin`, `boostEquiv`, `boostAtlas`, ★★★ `boostAtlas_isLinearFlat` — **the flat family
  as an atlas**: observer groups at any velocities `v i` along directions `n i`, each with
  its boosted chart of the resting frame's events, form a flat atlas;
* `HasInterval`, ★★ `hasInterval_of_transitions`, ★★★ `boostAtlas_hasInterval` — **an
  effective metric at the level of records**: the charts assign one interval to every pair
  of events exactly when the form is invariant under the transitions; for the flat family
  the Minkowski square is.

## Exact scope

* **The errors of the corpus's charts enter through `η₁, η₂, η₃`**, which
  `three_groups_charts_linear` (UD-448) and its companions bound by constants times the
  readings' error. The composed transition of three boosts between the family's groups is
  the identity, so for the family the test passes with nothing to spare: this is the flat
  case, and no curved case is produced.
* **`boostAtlas` uses the ideal charts** (the boosts themselves), on all events. The charts
  the flow gives are within the stated errors of these; they are not packaged here as an
  atlas with domains.
* **A metric field is not built.** `HasInterval` is one form for all charts. A form that
  varies from chart to chart with agreement to second order on overlaps, which is what a
  metric field needs, is not treated.
* Linear parts only: the origins of the charts play no part in the holonomy.

References: `specs/future-work.md` (records to spacetime); `specs/BACKLOG.md` #447;
`specs/operational-spacetime-architecture.md` (§8, C4, C6, C8);
`specs/unified-record-spacetime-plan.md` (UD-432, UD-448, UD-460, UD-465, UD-472, UD-473,
UD-474); `RecordLayer/RecordHolonomy.lean` (`chainProd_coboundary_closed`);
`RecordLayer/LorentzKinematics.lean` (`boostD`, `minkowskiSqD_boostD`);
`RecordLayer/BoostComposition.lean` (`boostD_neg_boostD`, `norm_boostD_le`);
`RecordLayer/ThreeGroupsFamily.lean` (`three_groups_charts_linear`).
-/

@[expose] public section

open RealInnerProductSpace

noncomputable section

namespace CSD.RecordLayer

/-- **Space-time charts on overlapping sets of events**, with values in `V`. -/
structure SpacetimeAtlas (X ι V : Type*) where
  /-- The events the group `i` reads. -/
  dom : ι → Set X
  /-- The group's chart. -/
  chart : ι → X → V

namespace SpacetimeAtlas

variable {X ι V : Type*} [AddCommGroup V] [Module ℝ V] (A : SpacetimeAtlas X ι V)

/-- `T` carries the separations of the chart `j` to those of the chart `i` on their overlap. -/
def IsTransition (i j : ι) (T : V ≃ₗ[ℝ] V) : Prop :=
  ∀ x y, x ∈ A.dom i → x ∈ A.dom j → y ∈ A.dom i → y ∈ A.dom j →
    A.chart i x - A.chart i y = T (A.chart j x - A.chart j y)

/-- The separations, in the chart `j`, of the pairs of events both groups read. -/
def sepSet (i j : ι) : Set V :=
  {d | ∃ x y, x ∈ A.dom i ∧ x ∈ A.dom j ∧ y ∈ A.dom i ∧ y ∈ A.dom j
    ∧ d = A.chart j x - A.chart j y}

/-- ★★ **The transition is fixed by the records** when the recorded separations span. -/
theorem transition_unique {i j : ι} {T T' : V ≃ₗ[ℝ] V} (hT : A.IsTransition i j T)
    (hT' : A.IsTransition i j T') (hspan : Submodule.span ℝ (A.sepSet i j) = ⊤) : T = T' := by
  apply LinearEquiv.toLinearMap_injective
  refine LinearMap.ext_on hspan ?_
  rintro d ⟨x, y, hx1, hx2, hy1, hy2, rfl⟩
  show T _ = T' _
  rw [← hT x y hx1 hx2 hy1 hy2, ← hT' x y hx1 hx2 hy1 hy2]

/-- **Flat**: every chart is a linear image of one global chart, up to its origin. -/
def IsLinearFlat : Prop :=
  ∃ (Φ : X → V) (L : ι → V ≃ₗ[ℝ] V) (b : ι → V),
    ∀ i x, x ∈ A.dom i → A.chart i x = L i (Φ x) + b i

theorem isTransition_of_flat {Φ : X → V} {L : ι → V ≃ₗ[ℝ] V} {b : ι → V}
    (hf : ∀ i x, x ∈ A.dom i → A.chart i x = L i (Φ x) + b i) (i j : ι) :
    A.IsTransition i j (L i * (L j)⁻¹) := by
  intro x y hx1 hx2 hy1 hy2
  rw [hf i x hx1, hf i y hy1, hf j x hx2, hf j y hy2]
  show _ = L i ((L j).symm _)
  rw [show L j (Φ x) + b j - (L j (Φ y) + b j) = L j (Φ x - Φ y) by rw [map_sub]; abel,
    LinearEquiv.symm_apply_apply, map_sub]
  abel

/-- ★★★ **The test in space-time.** In a flat atlas the transitions around every closed
chain of charts with spanning overlaps compose to the identity. -/
theorem holonomy_eq_one_of_flat (hF : A.IsLinearFlat) {T : ι → ι → V ≃ₗ[ℝ] V} {i : ι}
    {l : List ι}
    (hc : ChainAdj (fun a b => A.IsTransition a b (T a b)
      ∧ Submodule.span ℝ (A.sepSet a b) = ⊤) i l)
    (hcl : chainEnd i l = i) : chainProd T i l = 1 := by
  obtain ⟨Φ, L, b, hf⟩ := hF
  refine chainProd_coboundary_closed (h := fun i => (L i)⁻¹) (fun a c hac => ?_) hc hcl
  rw [inv_inv]
  exact A.transition_unique hac.1 (A.isTransition_of_flat hf a c) hac.2

/-- ★★★ **A closed chain whose transitions do not compose to the identity: not flat.** -/
theorem not_flat_of_holonomy {T : ι → ι → V ≃ₗ[ℝ] V} {i : ι} {l : List ι}
    (hc : ChainAdj (fun a b => A.IsTransition a b (T a b)
      ∧ Submodule.span ℝ (A.sepSet a b) = ⊤) i l)
    (hcl : chainEnd i l = i) (hne : chainProd T i l ≠ 1) : ¬ A.IsLinearFlat :=
  fun hF => hne (A.holonomy_eq_one_of_flat hF hc hcl)

/-- **One interval for all charts**: the form `Q` of a separation does not depend on the
chart that reads it. -/
def HasInterval (Q : V → ℝ) : Prop :=
  ∀ i j x y, x ∈ A.dom i → x ∈ A.dom j → y ∈ A.dom i → y ∈ A.dom j →
    Q (A.chart i x - A.chart i y) = Q (A.chart j x - A.chart j y)

/-- ★★ **Transitions that keep the form give one interval.** -/
theorem hasInterval_of_transitions {Q : V → ℝ} {T : ι → ι → V ≃ₗ[ℝ] V}
    (hT : ∀ i j, A.IsTransition i j (T i j)) (hQ : ∀ i j v, Q (T i j v) = Q v) :
    A.HasInterval Q := fun i j x y hx1 hx2 hy1 hy2 => by
  rw [hT i j x y hx1 hx2 hy1 hy2, hQ]

end SpacetimeAtlas

/-! ### With errors: a triangle of groups -/

section Errors

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]

/-- ★★ **A triangle of approximate transitions.** `p₀, p₁, p₂` are three groups' chart points
of one event; if each transition carries the next group's point to within `η` of the
group's own, the composed transition returns `p₀` to within
`η₁ + ‖T₁‖ η₂ + ‖T₁‖ ‖T₂‖ η₃`. -/
theorem triangle_defect_le (T₁ T₂ T₃ : V →L[ℝ] V) {p₀ p₁ p₂ : V} {η₁ η₂ η₃ : ℝ}
    (h1 : ‖T₁ p₁ - p₀‖ ≤ η₁) (h2 : ‖T₂ p₂ - p₁‖ ≤ η₂) (h3 : ‖T₃ p₀ - p₂‖ ≤ η₃) :
    ‖T₁ (T₂ (T₃ p₀)) - p₀‖ ≤ η₁ + ‖T₁‖ * η₂ + ‖T₁‖ * ‖T₂‖ * η₃ := by
  have e : T₁ (T₂ (T₃ p₀)) - p₀
      = T₁ (T₂ (T₃ p₀ - p₂)) + T₁ (T₂ p₂ - p₁) + (T₁ p₁ - p₀) := by
    simp only [map_sub]
    abel
  have a1 : ‖T₁ (T₂ (T₃ p₀ - p₂))‖ ≤ ‖T₁‖ * ‖T₂‖ * η₃ := by
    calc ‖T₁ (T₂ (T₃ p₀ - p₂))‖ ≤ ‖T₁‖ * ‖T₂ (T₃ p₀ - p₂)‖ := T₁.le_opNorm _
      _ ≤ ‖T₁‖ * (‖T₂‖ * ‖T₃ p₀ - p₂‖) :=
          mul_le_mul_of_nonneg_left (T₂.le_opNorm _) (norm_nonneg _)
      _ ≤ ‖T₁‖ * (‖T₂‖ * η₃) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left h3 (norm_nonneg _))
            (norm_nonneg _)
      _ = ‖T₁‖ * ‖T₂‖ * η₃ := by ring
  have a2 : ‖T₁ (T₂ p₂ - p₁)‖ ≤ ‖T₁‖ * η₂ :=
    (T₁.le_opNorm _).trans (mul_le_mul_of_nonneg_left h2 (norm_nonneg _))
  rw [e]
  refine (norm_add_le _ _).trans ?_
  have := norm_add_le (T₁ (T₂ (T₃ p₀ - p₂))) (T₁ (T₂ p₂ - p₁))
  linarith

/-- ★★★ **The test with errors.** Two events, each read by three groups whose chart points
agree through the transitions within `η₁, η₂, η₃`: the composed transition moves the
separation of the two events, in the first group's chart, by at most
`2 (η₁ + ‖T₁‖ η₂ + ‖T₁‖ ‖T₂‖ η₃)`. -/
theorem holonomy_separation_defect_le (T₁ T₂ T₃ : V →L[ℝ] V) {p₀ p₁ p₂ q₀ q₁ q₂ : V}
    {η₁ η₂ η₃ : ℝ} (hp1 : ‖T₁ p₁ - p₀‖ ≤ η₁) (hp2 : ‖T₂ p₂ - p₁‖ ≤ η₂)
    (hp3 : ‖T₃ p₀ - p₂‖ ≤ η₃) (hq1 : ‖T₁ q₁ - q₀‖ ≤ η₁) (hq2 : ‖T₂ q₂ - q₁‖ ≤ η₂)
    (hq3 : ‖T₃ q₀ - q₂‖ ≤ η₃) :
    ‖T₁ (T₂ (T₃ (p₀ - q₀))) - (p₀ - q₀)‖
      ≤ 2 * (η₁ + ‖T₁‖ * η₂ + ‖T₁‖ * ‖T₂‖ * η₃) := by
  have hp := triangle_defect_le T₁ T₂ T₃ hp1 hp2 hp3
  have hq := triangle_defect_le T₁ T₂ T₃ hq1 hq2 hq3
  have e : T₁ (T₂ (T₃ (p₀ - q₀))) - (p₀ - q₀)
      = (T₁ (T₂ (T₃ p₀)) - p₀) - (T₁ (T₂ (T₃ q₀)) - q₀) := by
    simp only [map_sub]
    abel
  rw [e]
  refine (norm_sub_le _ _).trans ?_
  linarith

end Errors

/-! ### The flat family as an atlas -/

section Boosts

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- The boost as a linear map. -/
def boostLin (n : E) (v : ℝ) : (ℝ × E) →ₗ[ℝ] (ℝ × E) where
  toFun := boostD n v
  map_add' e f := by
    refine Prod.ext ?_ ?_
    · simp only [boostD, Prod.fst_add, Prod.snd_add, inner_add_right]
      ring
    · simp only [boostD, Prod.fst_add, Prod.snd_add, inner_add_right]
      module
  map_smul' c e := by
    refine Prod.ext ?_ ?_
    · simp only [boostD, Prod.smul_fst, Prod.smul_snd, inner_smul_right, smul_eq_mul,
        RingHom.id_apply]
      ring
    · simp only [boostD, Prod.smul_fst, Prod.smul_snd, inner_smul_right, smul_eq_mul,
        RingHom.id_apply]
      module

/-- The boost as a linear equivalence, for a unit direction and a speed below `1`. -/
def boostEquiv {n : E} (hn : ‖n‖ = 1) {v : ℝ} (hv : |v| < 1) : (ℝ × E) ≃ₗ[ℝ] (ℝ × E) :=
  LinearEquiv.ofLinearMap (boostLin n v) (boostLin n (-v))
    (LinearMap.ext fun e => by
      have h := boostD_neg_boostD hn (v := -v) (by rwa [abs_neg]) e
      rw [neg_neg] at h
      exact h)
    (LinearMap.ext fun e => boostD_neg_boostD hn hv e)

theorem boostEquiv_apply {n : E} (hn : ‖n‖ = 1) {v : ℝ} (hv : |v| < 1) (e : ℝ × E) :
    boostEquiv hn hv e = boostD n v e := rfl

variable {ι : Type*}

/-- **The flat family's observer groups as an atlas**: the group `i` moves at `v i` along
`n i` and charts every event of the resting frame by its boost. -/
def boostAtlas (n : ι → E) (v : ι → ℝ) : SpacetimeAtlas (ℝ × E) ι (ℝ × E) where
  dom _ := Set.univ
  chart i := boostD (n i) (v i)

/-- ★★★ **The flat family is a flat atlas.** -/
theorem boostAtlas_isLinearFlat {n : ι → E} {v : ι → ℝ} (hn : ∀ i, ‖n i‖ = 1)
    (hv : ∀ i, |v i| < 1) : (boostAtlas n v).IsLinearFlat :=
  ⟨id, fun i => boostEquiv (hn i) (hv i), fun _ => 0, fun i x _ => by
    simp [boostAtlas, boostEquiv_apply]⟩

/-- ★★★ **The flat family's charts define one interval**, the Minkowski square. -/
theorem boostAtlas_hasInterval {n : ι → E} {v : ι → ℝ} (hn : ∀ i, ‖n i‖ = 1)
    (hv : ∀ i, |v i| < 1) : (boostAtlas n v).HasInterval minkowskiSqD := by
  intro i j x y _ _ _ _
  show minkowskiSqD (boostD (n i) (v i) x - boostD (n i) (v i) y)
    = minkowskiSqD (boostD (n j) (v j) x - boostD (n j) (v j) y)
  rw [← boostD_sub, ← boostD_sub, minkowskiSqD_boostD (hn i) (hv i),
    minkowskiSqD_boostD (hn j) (hv j)]

end Boosts

end CSD.RecordLayer

end
