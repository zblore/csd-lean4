/-
Copyright (c) 2026 Zayn Blore. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zayn Blore
-/
module

public import CsdLean4.RecordLayer.EffectiveMetric
public import CsdLean4.RecordLayer.OperationalCurvature

/-!
# Conditions for a metric: how many events, units from chart to chart, area, and species

**Category:** 7-SigmaLayer (the record layer). BACKLOG #447, RS11, tasks 4, 8, 9, 10 and 11,
owed items (c), (d) and (e) of block (30); the architecture is
`specs/operational-spacetime-architecture.md` §8 (nodes C4, C8, C9, C10). No assumption:
chart kinematics and algebra, no flow in this file.

Four conditions that a metric read from records has to meet, each with the statement that
shows it is needed.

* ★★ `transition_not_unique`, ★★★ `twoEvent_transitions` — **two events do not fix the map
  between two charts.** If a linear map other than the identity fixes every separation both
  groups record, the transition is not determined; for two events in a plane the identity
  and a mirror are both transitions. So the corpus's family, whose groups share two events,
  has charts from which no holonomy can be read: `transition_unique` (UD-474) needs
  separations that span, which in space-time is five events in general position.
* `HasMetricField`, ★★ `hasMetricField_of_scale`, ★★★ `scale_chainProd`,
  `scale_holonomy_eq_one` — **a form that varies from chart to chart.** If each transition
  multiplies the form by the ratio `σ i / σ j` of the two charts' units, the charts carry a
  metric field (`Q / σ i` in the chart `i`). In general the form picks up, around a chain,
  the product of the factors; around a closed chain of a flat atlas that product is `1`.
* ★★★ `fanProd_const`, `chainProd_closed_const` — **the area law in its discrete form**: if
  every triangle of a chain's fan has the same holonomy `ω`, the holonomy of the closed
  chain is `ω` to the number of triangles.
* `minkowskiSqC`, ★★★ `minkowskiSqC_boostD_ne` — **two species need one limiting speed.**
  The boosts that keep the interval of a species with limiting speed `1` do not keep the
  interval `t² − ‖x‖²/c²` of a species with limiting speed `c`, unless `c² = 1`.

## Exact scope

* **The family is not given more events here.** That five events in general position, each
  read by every group, would fix the transitions is `transition_unique`; such runs are not
  built, so no holonomy is read from the family's fitted charts.
* **The area law is for equal triangles.** That a small triangle's holonomy is proportional
  to its area, with a coefficient that is a tensor, needs a limit and is not built.
* **The species' condition is necessary, not sufficient.** On the lattice the limiting speed
  is `2J` (`torus_family_round_cone`), so two species with different hopping strengths do
  not share an interval. That species with one `J` and different rest energies share the
  geometry when it is not flat is not shown; no two species are run on one configuration.
* `HasMetricField` is one form up to a factor in each chart (a conformal class with units);
  a form whose shape varies from chart to chart is not treated.

References: `specs/future-work.md` (records to spacetime); `specs/BACKLOG.md` #447;
`specs/operational-spacetime-architecture.md` (§8, C4, C8 to C10);
`specs/unified-record-spacetime-plan.md` (UD-474, UD-476, UD-481);
`RecordLayer/EffectiveMetric.lean` (`transition_unique`, `HasInterval`,
`boostAtlas_hasInterval`); `RecordLayer/OperationalCurvature.lean` (`fanProd`,
`chainProd_eq_fanProd`); `RecordLayer/LorentzKinematics.lean` (`boostD`, `minkowskiSqD`);
`RecordLayer/TwoGroupsLimitingSpeed.lean` (`torus_family_round_cone`).
-/

@[expose] public section

open RealInnerProductSpace

noncomputable section

namespace CSD.RecordLayer

/-! ### How many events -/

namespace SpacetimeAtlas

variable {X ι V : Type*} [AddCommGroup V] [Module ℝ V] (A : SpacetimeAtlas X ι V)

/-- ★★ **A map that fixes the recorded separations can be slipped into the transition.** -/
theorem transition_not_unique {i j : ι} {T R : V ≃ₗ[ℝ] V} (hT : A.IsTransition i j T)
    (hR : ∀ d ∈ A.sepSet i j, R d = d) : A.IsTransition i j (T * R) := by
  intro x y hx1 hx2 hy1 hy2
  rw [hT x y hx1 hx2 hy1 hy2]
  show T _ = T (R _)
  rw [hR _ ⟨x, y, hx1, hx2, hy1, hy2, rfl⟩]

/-- **A form up to a factor in each chart**: the chart `i` uses the form `Qc i`, and the
charts agree on every separation both record. -/
def HasMetricField (Qc : ι → V → ℝ) : Prop :=
  ∀ i j x y, x ∈ A.dom i → x ∈ A.dom j → y ∈ A.dom i → y ∈ A.dom j →
    Qc i (A.chart i x - A.chart i y) = Qc j (A.chart j x - A.chart j y)

/-- ★★ **Transitions that scale the form by the ratio of the charts' units give a metric
field.** -/
theorem hasMetricField_of_scale {Q : V → ℝ} {T : ι → ι → V ≃ₗ[ℝ] V} {σ : ι → ℝ}
    (hσ : ∀ i, σ i ≠ 0) (hT : ∀ i j, A.IsTransition i j (T i j))
    (hQ : ∀ i j v, Q (T i j v) = σ i / σ j * Q v) :
    A.HasMetricField fun i v => Q v / σ i := by
  intro i j x y hx1 hx2 hy1 hy2
  have hi := hσ i
  have hj := hσ j
  show Q _ / σ i = Q _ / σ j
  rw [hT i j x y hx1 hx2 hy1 hy2, hQ]
  field_simp

end SpacetimeAtlas

section Scale

variable {ι V : Type*} [AddCommGroup V] [Module ℝ V]

/-- ★★★ **Around a chain the form picks up the product of the factors.** -/
theorem scale_chainProd {Q : V → ℝ} {T : ι → ι → V ≃ₗ[ℝ] V} {s : ι → ι → ℝ}
    (hQ : ∀ i j v, Q (T i j v) = s i j * Q v) (i : ι) (l : List ι) (v : V) :
    Q (chainProd T i l v) = chainProd s i l * Q v := by
  induction l generalizing i with
  | nil => simp [chainProd]
  | cons j l ih =>
    rw [chainProd, chainProd]
    show Q (T i j (chainProd T j l v)) = _
    rw [hQ, ih, mul_assoc]

/-- **No holonomy, no factor**: where the transitions around a chain compose to the identity
and the form does not vanish, the factors multiply to `1`. -/
theorem scale_holonomy_eq_one {Q : V → ℝ} {T : ι → ι → V ≃ₗ[ℝ] V} {s : ι → ι → ℝ}
    (hQ : ∀ i j v, Q (T i j v) = s i j * Q v) {i : ι} {l : List ι}
    (hhol : chainProd T i l = 1) {v : V} (hv : Q v ≠ 0) : chainProd s i l = 1 := by
  have h := scale_chainProd hQ i l v
  rw [hhol] at h
  have h2 : Q v = chainProd s i l * Q v := h
  exact (mul_right_cancel₀ hv (by rw [one_mul]; exact h2)).symm

end Scale

/-- Two events in a plane, read by two groups with the same chart. -/
def twoEventAtlas : SpacetimeAtlas (ℝ × ℝ) (Fin 2) (ℝ × ℝ) where
  dom _ := {(0, 0), (1, 0)}
  chart _ := id

/-- The mirror of the second coordinate. -/
def planeMirror : (ℝ × ℝ) ≃ₗ[ℝ] (ℝ × ℝ) :=
  LinearEquiv.prodCongr (LinearEquiv.refl ℝ ℝ) (LinearEquiv.neg ℝ)

/-- ★★★ **Two events do not fix the map between two charts**: the identity and the mirror
are both transitions, and they differ. -/
theorem twoEvent_transitions :
    twoEventAtlas.IsTransition 0 1 1 ∧ twoEventAtlas.IsTransition 0 1 planeMirror
      ∧ (1 : (ℝ × ℝ) ≃ₗ[ℝ] (ℝ × ℝ)) ≠ planeMirror := by
  refine ⟨fun x y _ _ _ _ => rfl, ?_, ?_⟩
  · intro x y hx _ hy _
    have hx2 : x.2 = 0 := by
      rcases hx with rfl | rfl <;> rfl
    have hy2 : y.2 = 0 := by
      rcases hy with rfl | rfl <;> rfl
    refine Prod.ext rfl ?_
    show x.2 - y.2 = -(x.2 - y.2)
    rw [hx2, hy2]
    simp
  · intro h
    have h2 := congrArg (fun T : (ℝ × ℝ) ≃ₗ[ℝ] (ℝ × ℝ) => (T (0, 1)).2) h
    simp [planeMirror] at h2
    linarith

/-! ### Area -/

section Area

variable {ι G : Type*} [Group G] {g : ι → ι → G}

/-- ★★★ **Equal triangles: the holonomy is `ω` to the number of triangles.** -/
theorem fanProd_const {i₀ : ι} {ω : G} (a : ι) (l : List ι)
    (h : ChainAdj (fun a b => triHol g i₀ a b = ω) a l) : fanProd g i₀ a l = ω ^ l.length := by
  induction l generalizing a with
  | nil => simp [fanProd]
  | cons b l ih =>
    obtain ⟨h1, h2⟩ := h
    rw [fanProd, h1, ih b h2, List.length_cons, pow_succ']

theorem chainProd_closed_const {i₀ : ι} {ω : G} (hinv : ∀ a, g a i₀ * g i₀ a = 1)
    (hself : g i₀ i₀ = 1) (a : ι) (l : List ι) (hcl : chainEnd a l = i₀)
    (h : ChainAdj (fun a b => triHol g i₀ a b = ω) a l) :
    chainProd g i₀ (a :: l) = ω ^ l.length := by
  rw [chainProd_eq_fanProd hinv hself a l hcl, fanProd_const a l h]

end Area

/-! ### Species -/

section Species

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- **The interval of a species with limiting speed `c`.** -/
def minkowskiSqC (c : ℝ) (e : ℝ × E) : ℝ := e.1 ^ 2 - ‖e.2‖ ^ 2 / c ^ 2

theorem minkowskiSqC_one (e : ℝ × E) : minkowskiSqC 1 e = minkowskiSqD e := by
  rw [minkowskiSqC, minkowskiSqD_eq]
  simp

/-- ★★★ **A boost of the species with limiting speed `1` does not keep the interval of a
species with another limiting speed.** -/
theorem minkowskiSqC_boostD_ne {n : E} (hn : ‖n‖ = 1) {v : ℝ} (hv : |v| < 1) (hv0 : v ≠ 0)
    {c : ℝ} (hc : c ≠ 0) (hc1 : c ^ 2 ≠ 1) :
    minkowskiSqC c (boostD n v ((1 : ℝ), (0 : E))) ≠ minkowskiSqC c ((1 : ℝ), (0 : E)) := by
  have hγ := boostGamma_sq_mul hv
  have hγ0 := (boostGamma_pos hv).ne'
  have hb : boostD n v ((1 : ℝ), (0 : E)) = (boostGamma v, -(boostGamma v * v) • n) := by
    simp [boostD]
  rw [hb]
  simp only [minkowskiSqC, norm_smul, hn, mul_one, norm_zero, Real.norm_eq_abs, abs_neg,
    sq_abs]
  intro h
  have hc2 : c ^ 2 ≠ 0 := pow_ne_zero 2 hc
  have h2 : boostGamma v ^ 2 * c ^ 2 - (boostGamma v * v) ^ 2 = c ^ 2 := by
    field_simp at h
    linarith
  have h3 : boostGamma v ^ 2 * (c ^ 2 - 1) = c ^ 2 - 1 := by nlinarith
  have h4 : (boostGamma v ^ 2 - 1) * (c ^ 2 - 1) = 0 := by linarith
  rcases mul_eq_zero.1 h4 with h5 | h5
  · have h6 : boostGamma v ^ 2 * v ^ 2 = 0 := by nlinarith
    rcases mul_eq_zero.1 h6 with h7 | h7
    · exact hγ0 ((pow_eq_zero_iff (two_ne_zero)).1 h7)
    · exact hv0 ((pow_eq_zero_iff (two_ne_zero)).1 h7)
  · exact hc1 (by linarith)

end Species

end CSD.RecordLayer

end
