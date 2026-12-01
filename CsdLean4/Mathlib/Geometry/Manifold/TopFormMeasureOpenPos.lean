/-
Copyright (c) 2026 Zayn Blore. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zayn Blore
-/
module

public import CsdLean4.Mathlib.Geometry.Manifold.TopFormMeasure

/-!
# The measure of a nowhere-vanishing top form charges every open set

**Category:** 1-Mathlib (CSD-free; upstream target `Mathlib.Geometry.Manifold`).

`topFormMeasure_ne_zero_of_localRep_ne_zero` (`TopFormMeasure.lean`) shows that a smooth top
form whose coefficient does not vanish at one chart point has nonzero measure. The same
argument at every point gives more: if the coefficient does not vanish at the centre of each
chart, every nonempty open set has positive measure.

* ★ `topFormMeasure_pos_of_isOpen` — a nonempty open set containing a point at whose chart
  centre the coefficient does not vanish has positive measure;
* ★★ `isOpenPosMeasure_topFormMeasure` — **a smooth top form whose coefficient vanishes at no
  chart centre gives an open-positive measure**.

## Honest scope

⚠️ The hypothesis is on the coefficient against the chosen basis in each point's own chart.
It is not derived here from a pointwise condition on the form (that the form is nonzero as
an alternating map at each point); for a top form the two agree, and the consumer supplies
the chart computation.

References: `Geometry/Manifold/TopFormMeasure.lean` (`topFormMeasure`, `chartMeasure_apply`,
`topFormMeasure_apply_of_subset_source`, `topFormMeasure_ne_zero_of_localRep_ne_zero`);
`Mathlib/MeasureTheory/Measure/OpenPos.lean` (`Measure.IsOpenPosMeasure`).
-/

@[expose] public section

open Bundle Filter Topology Set MeasureTheory Function
open scoped Manifold Bundle Topology ContDiff ENNReal

noncomputable section

namespace DifferentialForm

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]
  {M : Type*} [TopologicalSpace M] [ChartedSpace E M]
  [IsManifold (𝓘(ℝ, E)) ∞ M] [MeasurableSpace M] [BorelSpace M]
  {ι : Type*} [Fintype ι] [DecidableEq ι]
  (μ : Measure E) [μ.IsAddHaarMeasure] (e : Module.Basis ι ℝ E)
  (s : ∀ x : M, TangentSpace (𝓘(ℝ, E)) x [⋀^ι]→L[ℝ] Bundle.Trivial M ℝ x)

/-- ★ **An open set has positive measure when the coefficient does not vanish at the chart
centre of one of its points.** The density is continuous, so it is bounded below by a
positive constant on a ball around the centre inside the chart image of the set. -/
theorem topFormMeasure_pos_of_isOpen
    (hs : ContMDiff (𝓘(ℝ, E))
      ((𝓘(ℝ, E)).prod (𝓘(ℝ, E [⋀^ι]→L[ℝ] ℝ))) ∞
      (fun x : M => TotalSpace.mk' (E [⋀^ι]→L[ℝ] ℝ) x (s x)))
    (c : ChartCover E M) {U : Set M} (hU : IsOpen U) {x : M} (hx : x ∈ U)
    (hne : localRep s x (chartAt E x x) e ≠ 0) : 0 < topFormMeasure μ e s c U := by
  set V : Set M := U ∩ (chartAt E x).source with hV
  have hVo : IsOpen V := hU.inter (chartAt E x).open_source
  have hxV : x ∈ V := ⟨hx, mem_chart_source E x⟩
  refine lt_of_lt_of_le ?_ (measure_mono (inter_subset_left : V ⊆ U))
  rw [topFormMeasure_apply_of_subset_source μ e s c x hVo.measurableSet inter_subset_right,
    chartMeasure_apply μ e s x hVo.measurableSet]
  set w₀ : E := chartAt E x x with hw₀def
  have hw₀ : w₀ ∈ (chartAt E x).target := mem_chart_target E x
  have hWo : IsOpen ((chartAt E x).target ∩ (chartAt E x).symm ⁻¹' V) :=
    (chartAt E x).isOpen_inter_preimage_symm hVo
  have hw₀W : w₀ ∈ (chartAt E x).target ∩ (chartAt E x).symm ⁻¹' V := by
    refine ⟨hw₀, ?_⟩
    rw [mem_preimage, hw₀def, (chartAt E x).left_inv (mem_chart_source E x)]
    exact hxV
  have hcont : ContinuousAt (fun w => |localRep s x w e|) w₀ :=
    ((continuous_eval_const (⇑e)).continuousAt.comp
      (contDiffAt_localRep s hs x hw₀).continuousAt).abs
  set c₀ : ℝ := |localRep s x w₀ e| / 2 with hc₀
  have habs : 0 < |localRep s x w₀ e| := abs_pos.2 hne
  have hc₀pos : 0 < c₀ := by rw [hc₀]; positivity
  have hlow : ∀ᶠ w in 𝓝 w₀, c₀ < |localRep s x w e| :=
    continuousAt_const.eventually_lt hcont (by rw [hc₀]; linarith)
  obtain ⟨r, hr, hball⟩ := Metric.eventually_nhds_iff.1 (hlow.and (hWo.mem_nhds hw₀W))
  have hsub : Metric.ball w₀ r ⊆ (chartAt E x).target ∩ (chartAt E x).symm ⁻¹' V :=
    fun w hw => (hball hw).2
  calc (0 : ℝ≥0∞) < ENNReal.ofReal c₀ * μ (Metric.ball w₀ r) :=
        ENNReal.mul_pos (ENNReal.ofReal_pos.2 hc₀pos).ne' (Metric.measure_ball_pos μ w₀ hr).ne'
    _ = ∫⁻ _ in Metric.ball w₀ r, ENNReal.ofReal c₀ ∂μ := (setLIntegral_const _ _).symm
    _ ≤ ∫⁻ w in Metric.ball w₀ r, chartDensity e s x w ∂μ := by
        refine lintegral_mono_ae ((ae_restrict_iff' Metric.isOpen_ball.measurableSet).2
          (Filter.Eventually.of_forall fun w hw => ?_))
        exact ENNReal.ofReal_le_ofReal (le_of_lt (hball hw).1)
    _ ≤ ∫⁻ w in (chartAt E x).target ∩ (chartAt E x).symm ⁻¹' V, chartDensity e s x w ∂μ :=
        lintegral_mono_set hsub

/-- ★★ **A smooth top form whose coefficient vanishes at no chart centre gives a measure that
charges every nonempty open set.** -/
theorem isOpenPosMeasure_topFormMeasure
    (hs : ContMDiff (𝓘(ℝ, E))
      ((𝓘(ℝ, E)).prod (𝓘(ℝ, E [⋀^ι]→L[ℝ] ℝ))) ∞
      (fun x : M => TotalSpace.mk' (E [⋀^ι]→L[ℝ] ℝ) x (s x)))
    (c : ChartCover E M) (hne : ∀ x : M, localRep s x (chartAt E x x) e ≠ 0) :
    (topFormMeasure μ e s c).IsOpenPosMeasure :=
  ⟨fun _ hU ⟨x, hx⟩ => (topFormMeasure_pos_of_isOpen μ e s hs c hU hx (hne x)).ne'⟩

end DifferentialForm

end
