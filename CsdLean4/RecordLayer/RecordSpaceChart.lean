/-
Copyright (c) 2026 Zayn Blore. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zayn Blore
-/
module

public import CsdLean4.RecordLayer.LorentzKinematics
public import CsdLean4.RecordLayer.InternalObserver

/-!
# The chart from records in `2 + 1` and `3 + 1`, and one transformation tested on many events

**Category:** 7-SigmaLayer (the record layer). BACKLOG #447, RS8 ("Operational reconstruction of
coordinates"), tasks 8 and 10; obligations UO-29 and UO-30 at the level of records. No
assumption of the plan is used: this module has no arena.

In more than one dimension of space an observer's two counts do not say where an event is. The
third thing it holds is **the direction from which the return arrived**, read off which of its
own detectors received it. A record is then two counts and a vector of the observer's own
apparatus (`SpaceRecord`). The space `E` of directions is any real inner product space, so
`2 + 1` and `3 + 1` are the cases `E = ℝ²`, `E = ℝ³`.

* `SpaceRecord`, `SpaceRecord.chart` — the time `(emit + ret)/2` and the place
  `((ret − emit)/2) · dir`; ★ `SpaceRecord.time_sq_sub_norm_sq` (the interval is the product of
  the two counts, for a unit direction);
* `latentSpaceRecord`, ★★ `latentSpaceRecord_chart` — **the comparison**: the chart of the
  record of the latent event `(t, x)` is `(t/τ, x/τ)`;
* `ChartsRelated` — two logs are logs of the same events when one affine map carries the first
  observer's chart of every event to the second's;
* ★★★ `ChartsRelated.predict` — **fit on a subset, predict the rest**: if the first observer's
  charts of a set of events span the whole space affinely, then **any** affine map that fits
  those events gives the second observer's chart of every event. In `d + 1` dimensions `d + 2`
  events in general position are enough;
* ★★ `ChartsRelated.unique` — the transformation is unique;
* ★★ `ChartsRelated.apply_eq_iff` — **identity of the other events**: with the map fitted, the
  label of the second observer that names the event of `i` is the one whose chart is the image
  of `i`'s chart;
* `boostDLin`, `latentMap`, ★★★ `latent_chartsRelated` — **the comparison**: an observer at
  rest with tick `τ` and an observer of velocity `v` along the unit vector `n`, with tick `τ'`
  and counts that start at any event, hold logs related by one affine map;
* `velocityRead`, ★★★ `velocityRead_latentMap` — **the velocity, as a vector, read from the
  fitted map** is `v · n`;
* ★★★ `minkowskiInner_latentMap_linear` — the fitted map multiplies the interval by the square
  of the tick ratio `τ/τ'`, so the ratio is read from any pair of events of non-zero interval;
* ★★ `latentSpaceRecord_counts_of_norm_eq` — **two counts do not give a direction**: events at
  one time and one distance, in any two directions, have the same two counts;
* `pairInterval`, `intervalKey`, ★★ `ChartsRelated.intervalKey_eq`,
  ★★★ `ChartsRelated.apply_eq_iff_intervalKey` — **the identity of every event, the fitting ones
  included, from the intervals alone**: an event's key is the sum of its intervals to all the
  events over the sum of all the intervals; it is the same for both observers, and where the
  keys differ it names the event;
* `mirrorAt`, `minkowskiInner_mirrorLin`, ★★★ `ChartsRelated.mirror_fits` — **events whose
  places lie in one hyperplane do not fix the transformation**: the mirror in that hyperplane
  keeps the interval and those events, and changes every event off it. In `d` dimensions of
  space any `d` places lie in a hyperplane;
* ★★★ `eq_id_or_mirrorLin` — **and the mirror is the only freedom**: a map that keeps the
  interval and fixes every vector whose place is orthogonal to `m` is the identity or the
  mirror;
* ★★ `ChartsRelated.comp_symmetry` — a symmetry of the configuration that permutes the events
  gives a second matching.

## Exact scope

* **The direction is supplied by the observer's own detectors.** How the detectors of an
  observer are arranged, so that "which detector" is a vector, is an assumption about its
  apparatus and is listed as one. It is not a place of an event, a place in a group, or a
  velocity. It cannot be dropped: the two counts do not determine a direction
  (`latentSpaceRecord_counts_of_norm_eq`).
* **The identity of the events needs the keys to differ.** In `1 + 1` the ranks of the counts
  give the identity (`RecordLayer/RecordEventIdentity.lean`); in more dimensions the order of
  an observer's outgoing counts is not the same for two observers, and the identity is read
  from the intervals (`ChartsRelated.apply_eq_iff_intervalKey`). Two events exchanged by a
  symmetry of the configuration cannot be told apart by any records
  (`ChartsRelated.comp_symmetry`).
* **How many events fix the transformation.** `d + 2` events in general position do
  (`ChartsRelated.predict`). `d` events never do (`ChartsRelated.mirror_fits`). Events that span
  a hyperplane containing the direction of time fix it up to the mirror in that hyperplane
  (`eq_id_or_mirrorLin`); a hyperplane in any other position is not treated.
* **The second observer's apparatus is taken parallel to the first's.** A rotation between the
  two is a further affine map and changes nothing in `ChartsRelated.predict`; it is not put in
  the comparison.
* **No arena.** The charts of the corpus's arenas in `3 + 1` are those of
  `RecordLayer/ReceptionChart.lean`, with the places in a group and its velocity supplied.

References: `specs/BACKLOG.md` #447 (RS8), #298; `specs/unified-record-spacetime-plan.md` (UO-29,
UO-30, §9.6); `RecordLayer/LorentzKinematics.lean` (`boostD`, `minkowskiInner`,
`minkowskiInner_boostD`); `RecordLayer/InternalObserver.lean`;
`RecordLayer/RecordCoordinateReconstruction.lean` (the same in `1 + 1`, by counts alone);
`RecordLayer/ReceptionChart.lean` (`reception_charts_boost`); `specs/future-work.md`.
-/

@[expose] public section

open RealInnerProductSpace

noncomputable section

namespace CSD.RecordLayer

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- **What an internal observer holds of one event, in any dimension**: the two counts, and the
direction of its own apparatus from which the return arrived. -/
structure SpaceRecord (E : Type*) where
  /-- The observer's count when the signal left. -/
  emit : ℝ
  /-- The observer's count when the return arrived. -/
  ret : ℝ
  /-- The direction, in the observer's apparatus, from which the return arrived. -/
  dir : E

namespace SpaceRecord

/-- **The radar chart**: the time `(emit + ret)/2` and the place `((ret − emit)/2) · dir`. -/
def chart (r : SpaceRecord E) : ℝ × E := ((r.emit + r.ret) / 2, ((r.ret - r.emit) / 2) • r.dir)

/-- ★ **The interval is the product of the two counts**, for a unit direction. -/
theorem time_sq_sub_norm_sq (r : SpaceRecord E) (h : ‖r.dir‖ = 1) :
    r.chart.1 ^ 2 - ‖r.chart.2‖ ^ 2 = r.emit * r.ret := by
  show ((r.emit + r.ret) / 2) ^ 2 - ‖((r.ret - r.emit) / 2) • r.dir‖ ^ 2 = _
  rw [norm_smul, h, mul_one, Real.norm_eq_abs, sq_abs]
  ring

end SpaceRecord

/-- **The record that an observer at rest at the origin, with tick `τ`, holds of the latent
event `p = (t, x)`**, for signals of speed `1`. -/
def latentSpaceRecord (τ : ℝ) (p : ℝ × E) : SpaceRecord E :=
  ⟨(p.1 - ‖p.2‖) / τ, (p.1 + ‖p.2‖) / τ, ‖p.2‖⁻¹ • p.2⟩

/-- ★★ **The comparison**: the chart of the record is the event's time and place over the
tick. -/
theorem latentSpaceRecord_chart (τ : ℝ) (p : ℝ × E) :
    (latentSpaceRecord τ p).chart = (p.1 / τ, τ⁻¹ • p.2) := by
  unfold latentSpaceRecord SpaceRecord.chart
  refine Prod.ext ?_ ?_
  · show ((p.1 - ‖p.2‖) / τ + (p.1 + ‖p.2‖) / τ) / 2 = p.1 / τ
    ring
  · show (((p.1 + ‖p.2‖) / τ - (p.1 - ‖p.2‖) / τ) / 2) • (‖p.2‖⁻¹ • p.2) = τ⁻¹ • p.2
    rw [smul_smul]
    by_cases hx : p.2 = 0
    · rw [hx]
      simp
    · have hn : ‖p.2‖ ≠ 0 := norm_ne_zero_iff.2 hx
      congr 1
      field_simp
      ring

/-! ### One affine map on all the events -/

/-- **The two logs are logs of the same events**: one affine map carries the first observer's
chart of every event to the second's. -/
def ChartsRelated {ι ι' : Type*} (F : (ℝ × E) →ᵃ[ℝ] (ℝ × E)) (L : ι → SpaceRecord E)
    (L' : ι' → SpaceRecord E) (σ : ι ≃ ι') : Prop :=
  ∀ i, (L' (σ i)).chart = F (L i).chart

section Fit

variable {ι ι' : Type*} {F : (ℝ × E) →ᵃ[ℝ] (ℝ × E)} {L : ι → SpaceRecord E}
  {L' : ι' → SpaceRecord E} {σ : ι ≃ ι'}

/-- ★★★ **Fit on a subset, predict the rest.** If the first observer's charts of the events of
`s` span the space affinely, any affine map that fits the events of `s` gives the second
observer's chart of every event. -/
theorem ChartsRelated.predict (h : ChartsRelated F L L' σ) {s : Set ι}
    (hs : affineSpan ℝ ((fun i => (L i).chart) '' s) = ⊤) {G : (ℝ × E) →ᵃ[ℝ] (ℝ × E)}
    (hG : ∀ i ∈ s, (L' (σ i)).chart = G (L i).chart) (j : ι) :
    (L' (σ j)).chart = G (L j).chart := by
  have hFG : F = G := AffineMap.ext_on hs (by
    rintro _ ⟨i, hi, rfl⟩
    exact (h i).symm.trans (hG i hi))
  rw [← hFG]
  exact h j

/-- ★★ **The transformation is unique.** -/
theorem ChartsRelated.unique {G : (ℝ × E) →ᵃ[ℝ] (ℝ × E)} (h : ChartsRelated F L L' σ)
    (hG : ChartsRelated G L L' σ) (hs : affineSpan ℝ (Set.range fun i => (L i).chart) = ⊤) :
    F = G :=
  AffineMap.ext_on hs (by
    rintro _ ⟨i, rfl⟩
    exact (h i).symm.trans (hG i))

/-- ★★ **Identity of the events, once the map is fitted**: if no two of the second observer's
charts coincide, the label that names the event of `i` is the one whose chart is the image of
`i`'s chart. -/
theorem ChartsRelated.apply_eq_iff (h : ChartsRelated F L L' σ)
    (hinj : Function.Injective fun j => (L' j).chart) (i : ι) (j : ι') :
    σ i = j ↔ (L' j).chart = F (L i).chart := by
  constructor
  · rintro rfl
    exact h i
  · intro hj
    exact hinj ((h i).trans hj.symm)

end Fit

/-! ### The comparison: two inertial observers -/

theorem boostD_add (n : E) (v : ℝ) (e f : ℝ × E) :
    boostD n v (e + f) = boostD n v e + boostD n v f := by
  have h := boostD_sub n v (e + f) f
  rw [add_sub_cancel_right] at h
  rw [h, sub_add_cancel]

theorem boostD_smul (n : E) (v c : ℝ) (e : ℝ × E) : boostD n v (c • e) = c • boostD n v e := by
  simp only [boostD, Prod.smul_fst, Prod.smul_snd, inner_smul_right, smul_eq_mul, Prod.smul_mk]
  refine Prod.ext ?_ ?_
  · show boostGamma v * (c * e.1 - v * (c * ⟪n, e.2⟫)) = c * (boostGamma v * (e.1 - v * ⟪n, e.2⟫))
    ring
  · show c • e.2 + ((boostGamma v - 1) * (c * ⟪n, e.2⟫) - boostGamma v * v * (c * e.1)) • n
      = c • (e.2 + ((boostGamma v - 1) * ⟪n, e.2⟫ - boostGamma v * v * e.1) • n)
    rw [smul_add, smul_smul]
    congr 2
    ring

/-- The boost along `n` as a linear map. -/
def boostDLin (n : E) (v : ℝ) : (ℝ × E) →ₗ[ℝ] (ℝ × E) where
  toFun := boostD n v
  map_add' := boostD_add n v
  map_smul' := boostD_smul n v

/-- **The map between the two observers' charts**: `y ↦ (τ/τ') · boost(y) − (1/τ') · boost(o)`,
for the second observer of velocity `v` along `n`, tick `τ'`, and counts started at `o`. -/
def latentMap (n : E) (v τ τ' : ℝ) (o : ℝ × E) : (ℝ × E) →ᵃ[ℝ] (ℝ × E) :=
  ((τ / τ') • boostDLin n v).toAffineMap + AffineMap.const ℝ (ℝ × E) (-(τ'⁻¹ • boostD n v o))

theorem latentMap_apply (n : E) (v τ τ' : ℝ) (o y : ℝ × E) :
    latentMap n v τ τ' o y = (τ / τ') • boostD n v y - τ'⁻¹ • boostD n v o := by
  show (τ / τ') • boostD n v y + -(τ'⁻¹ • boostD n v o) = _
  rw [sub_eq_add_neg]

theorem latentMap_linear (n : E) (v τ τ' : ℝ) (o e : ℝ × E) :
    (latentMap n v τ τ' o).linear e = (τ / τ') • boostD n v e := by
  show ((τ / τ') • boostDLin n v) e + (0 : (ℝ × E) →ₗ[ℝ] (ℝ × E)) e = _
  simp [boostDLin]

/-- ★★★ **The comparison**: an observer at rest with tick `τ` and an observer of velocity `v`
along `n` with tick `τ'`, whose counts start at the latent event `o` and whose labels are
permuted by `σ`, hold logs related by one affine map. The latent coordinates occur here
only. -/
theorem latent_chartsRelated {ι ι' : Type*} (n : E) (v : ℝ) {τ τ' : ℝ} (hτ : τ ≠ 0)
    (o : ℝ × E) (p : ι → ℝ × E) (σ : ι ≃ ι') :
    ChartsRelated (latentMap n v τ τ' o) (fun i => latentSpaceRecord τ (p i))
      (fun j => latentSpaceRecord τ' (boostD n v (p (σ.symm j) - o))) σ := fun i => by
  show (latentSpaceRecord τ' (boostD n v (p (σ.symm (σ i)) - o))).chart
    = latentMap n v τ τ' o (latentSpaceRecord τ (p i)).chart
  rw [Equiv.symm_apply_apply, latentSpaceRecord_chart, latentSpaceRecord_chart, latentMap_apply,
    boostD_sub]
  have e1 : ((p i).1 / τ, τ⁻¹ • (p i).2) = τ⁻¹ • p i := by
    refine Prod.ext ?_ rfl
    show (p i).1 / τ = τ⁻¹ * (p i).1
    ring
  have e2 : ((boostD n v (p i) - boostD n v o).1 / τ',
      τ'⁻¹ • (boostD n v (p i) - boostD n v o).2) = τ'⁻¹ • (boostD n v (p i) - boostD n v o) := by
    refine Prod.ext ?_ rfl
    show (boostD n v (p i) - boostD n v o).1 / τ' = τ'⁻¹ * (boostD n v (p i) - boostD n v o).1
    ring
  rw [e1, e2, boostD_smul, smul_smul, smul_sub]
  congr 2
  field_simp

/-- **The velocity, as a vector, read from a fitted map**: minus the place over the time of the
image of the first observer's unit of time. -/
def velocityRead (F : (ℝ × E) →ᵃ[ℝ] (ℝ × E)) : E :=
  -(((F.linear (1, 0)).1)⁻¹ • (F.linear (1, 0)).2)

/-- ★★★ **The velocity read from the fitted map is the velocity** `v · n`. -/
theorem velocityRead_latentMap {n : E} {v τ τ' : ℝ} (hv : |v| < 1) (hτ : τ ≠ 0)
    (hτ' : τ' ≠ 0) (o : ℝ × E) : velocityRead (latentMap n v τ τ' o) = v • n := by
  have hγ : boostGamma v ≠ 0 := (boostGamma_pos hv).ne'
  unfold velocityRead
  rw [latentMap_linear]
  simp only [boostD, Prod.smul_fst, Prod.smul_snd, inner_zero_right, mul_zero, sub_zero,
    mul_one, zero_add, zero_sub, smul_eq_mul]
  rw [smul_smul, smul_smul, ← neg_smul]
  congr 1
  field_simp

/-- ★★★ **The fitted map multiplies the interval by the square of the tick ratio.** -/
theorem minkowskiInner_latentMap_linear {n : E} (hn : ‖n‖ = 1) {v : ℝ} (hv : |v| < 1)
    (τ τ' : ℝ) (o e f : ℝ × E) :
    minkowskiInner ((latentMap n v τ τ' o).linear e) ((latentMap n v τ τ' o).linear f)
      = (τ / τ') ^ 2 * minkowskiInner e f := by
  rw [latentMap_linear, latentMap_linear, ← minkowskiInner_boostD hn hv e f]
  simp only [minkowskiInner, Prod.smul_fst, Prod.smul_snd, smul_eq_mul, inner_smul_left,
    inner_smul_right, RCLike.conj_to_real]
  ring

/-! ### Direction is not a function of the two counts -/

/-- ★★ **Two counts do not give a direction.** Two latent events at one time and at one distance
from the observer, in any two directions, have the same two counts. So the direction of the
return is a further datum, and without it an observer cannot place an event. -/
theorem latentSpaceRecord_counts_of_norm_eq (τ : ℝ) {t : ℝ} {x y : E} (h : ‖x‖ = ‖y‖) :
    (latentSpaceRecord τ (t, x)).emit = (latentSpaceRecord τ (t, y)).emit
      ∧ (latentSpaceRecord τ (t, x)).ret = (latentSpaceRecord τ (t, y)).ret := by
  unfold latentSpaceRecord
  simp [h]

/-! ### Which events are which, from the intervals alone -/

section Key

variable {ι ι' : Type*} [Fintype ι] [Fintype ι']

/-- The interval between two events in an observer's chart. -/
def pairInterval (L : ι → SpaceRecord E) (i k : ι) : ℝ :=
  minkowskiSqD ((L k).chart - (L i).chart)

/-- **The key of an event**: the sum of its intervals to all the events, over the sum of all
the intervals. A function of the observer's own records. -/
def intervalKey (L : ι → SpaceRecord E) (i : ι) : ℝ :=
  (∑ k, pairInterval L i k) / ∑ i', ∑ k, pairInterval L i' k

variable {F : (ℝ × E) →ᵃ[ℝ] (ℝ × E)} {L : ι → SpaceRecord E} {L' : ι' → SpaceRecord E}
  {σ : ι ≃ ι'}

omit [Fintype ι] [Fintype ι'] in
theorem ChartsRelated.pairInterval_eq (h : ChartsRelated F L L' σ) {ρ2 : ℝ}
    (hconf : ∀ e f, minkowskiInner (F.linear e) (F.linear f) = ρ2 * minkowskiInner e f)
    (i k : ι) : pairInterval L' (σ i) (σ k) = ρ2 * pairInterval L i k := by
  unfold pairInterval minkowskiSqD
  rw [h k, h i]
  have e : F (L k).chart - F (L i).chart = F.linear ((L k).chart - (L i).chart) :=
    (F.linearMap_vsub _ _).symm
  rw [e, hconf]

/-- ★★ **The key is the same for both observers.** -/
theorem ChartsRelated.intervalKey_eq (h : ChartsRelated F L L' σ) {ρ2 : ℝ} (hρ : ρ2 ≠ 0)
    (hconf : ∀ e f, minkowskiInner (F.linear e) (F.linear f) = ρ2 * minkowskiInner e f)
    (i : ι) : intervalKey L' (σ i) = intervalKey L i := by
  have hrow : ∀ i, ∑ k', pairInterval L' (σ i) k' = ρ2 * ∑ k, pairInterval L i k := fun i => by
    rw [← Equiv.sum_comp σ, Finset.mul_sum]
    exact Finset.sum_congr rfl fun k _ => h.pairInterval_eq hconf i k
  unfold intervalKey
  rw [hrow i, ← Equiv.sum_comp σ (fun i' => ∑ k, pairInterval L' i' k)]
  simp only [hrow]
  rw [← Finset.mul_sum, mul_div_mul_left _ _ hρ]

/-- ★★★ **The identity of every event, the fitting ones included, from the intervals alone.**
If the transformation multiplies the interval by a non-zero number and no two events of the
second observer have the same key, the label that names the event of `i` is the one with the
same key. No fitted map, no order of counts and no dimension enters. -/
theorem ChartsRelated.apply_eq_iff_intervalKey (h : ChartsRelated F L L' σ) {ρ2 : ℝ}
    (hρ : ρ2 ≠ 0)
    (hconf : ∀ e f, minkowskiInner (F.linear e) (F.linear f) = ρ2 * minkowskiInner e f)
    (hinj : Function.Injective (intervalKey L')) (i : ι) (j : ι') :
    σ i = j ↔ intervalKey L' j = intervalKey L i := by
  constructor
  · rintro rfl
    exact h.intervalKey_eq hρ hconf i
  · intro hj
    exact hinj ((h.intervalKey_eq hρ hconf i).trans hj.symm)

end Key

/-! ### Events in a hyperplane do not fix the transformation -/

/-- The mirror of space in the hyperplane orthogonal to `m`, as a linear map of `ℝ × E`. -/
def mirrorLin (m : E) : (ℝ × E) →ₗ[ℝ] (ℝ × E) :=
  LinearMap.prodMap LinearMap.id
    ((ContinuousLinearMap.id ℝ E - (2 : ℝ) • (innerSL ℝ m).smulRight m).toLinearMap)

theorem mirrorLin_apply (m : E) (e : ℝ × E) :
    mirrorLin m e = (e.1, e.2 - (2 * ⟪m, e.2⟫) • m) := by
  refine Prod.ext rfl ?_
  show e.2 - (2 : ℝ) • (⟪m, e.2⟫ • m) = e.2 - (2 * ⟪m, e.2⟫) • m
  rw [smul_smul]

/-- **The mirror in the hyperplane through the place `x₀` orthogonal to `m`.** -/
def mirrorAt (m x₀ : E) : (ℝ × E) →ᵃ[ℝ] (ℝ × E) :=
  (mirrorLin m).toAffineMap + AffineMap.const ℝ (ℝ × E) ((0 : ℝ), (2 * ⟪m, x₀⟫) • m)

theorem mirrorAt_apply (m x₀ : E) (e : ℝ × E) :
    mirrorAt m x₀ e = (e.1, e.2 - (2 * ⟪m, e.2 - x₀⟫) • m) := by
  show mirrorLin m e + ((0 : ℝ), (2 * ⟪m, x₀⟫) • m) = _
  rw [mirrorLin_apply]
  refine Prod.ext (by simp) ?_
  show e.2 - (2 * ⟪m, e.2⟫) • m + (2 * ⟪m, x₀⟫) • m = e.2 - (2 * ⟪m, e.2 - x₀⟫) • m
  rw [inner_sub_right, mul_sub, sub_smul]
  abel

/-- The mirror keeps the interval. -/
theorem minkowskiInner_mirrorLin {m : E} (hm : ‖m‖ = 1) (e f : ℝ × E) :
    minkowskiInner (mirrorLin m e) (mirrorLin m f) = minkowskiInner e f := by
  have hmm : ⟪m, m⟫ = 1 := by rw [real_inner_self_eq_norm_sq, hm, one_pow]
  rw [mirrorLin_apply, mirrorLin_apply]
  simp only [minkowskiInner, inner_sub_left, inner_sub_right, real_inner_smul_left,
    real_inner_smul_right, hmm, real_inner_comm m e.2]
  ring

/-- ★★★ **Events whose places lie in one hyperplane do not fix the transformation.** If the
first observer's places of the events of `s` are all in the hyperplane through `x₀` orthogonal
to `m`, then the transformation followed after the mirror in that hyperplane fits the events of
`s` as well; and for an event off the hyperplane, with `m ≠ 0` and an injective
transformation, it gives a different chart. In `d` dimensions of space any `d` places lie in a
hyperplane, so `d` events never fix the transformation. -/
theorem ChartsRelated.mirror_fits {ι ι' : Type*} {F : (ℝ × E) →ᵃ[ℝ] (ℝ × E)}
    {L : ι → SpaceRecord E} {L' : ι' → SpaceRecord E} {σ : ι ≃ ι'}
    (h : ChartsRelated F L L' σ) (m x₀ : E) {s : Set ι}
    (hs : ∀ i ∈ s, ⟪m, (L i).chart.2 - x₀⟫ = 0) :
    (∀ i ∈ s, (L' (σ i)).chart = (F.comp (mirrorAt m x₀)) (L i).chart)
      ∧ ∀ j, m ≠ 0 → Function.Injective F → ⟪m, (L j).chart.2 - x₀⟫ ≠ 0 →
        (F.comp (mirrorAt m x₀)) (L j).chart ≠ (L' (σ j)).chart := by
  refine ⟨fun i hi => ?_, fun j hm hF hj hcon => ?_⟩
  · show _ = F (mirrorAt m x₀ (L i).chart)
    rw [mirrorAt_apply, hs i hi, mul_zero, zero_smul, sub_zero]
    exact h i
  · have e : F (mirrorAt m x₀ (L j).chart) = F (L j).chart := hcon.trans (h j)
    have e2 := congrArg Prod.snd (hF e)
    rw [mirrorAt_apply] at e2
    have e3 : (2 * ⟪m, (L j).chart.2 - x₀⟫) • m = 0 := by
      have : (L j).chart.2 - (2 * ⟪m, (L j).chart.2 - x₀⟫) • m = (L j).chart.2 := e2
      exact sub_eq_self.1 this
    rcases smul_eq_zero.1 e3 with h0 | h0
    · exact hj (by linarith)
    · exact hm h0

/-! ### What `d + 1` events leave open, and events that cannot be told apart -/

/-- ★★★ **Events that span a hyperplane fix the transformation up to the mirror in it.** A
linear map of `ℝ × E` that keeps the interval and fixes every vector whose place is orthogonal
to the unit vector `m` is the identity or the mirror. So two transformations that agree on
events spanning such a hyperplane agree, or differ by its mirror, and one further event off the
hyperplane decides. -/
theorem eq_id_or_mirrorLin {m : E} (hm : ‖m‖ = 1) (K : (ℝ × E) →ₗ[ℝ] (ℝ × E))
    (hfix : ∀ h : ℝ × E, ⟪m, h.2⟫ = 0 → K h = h)
    (hform : ∀ e f, minkowskiInner (K e) (K f) = minkowskiInner e f) :
    K = LinearMap.id ∨ K = mirrorLin m := by
  have hmm : ⟪m, m⟫ = 1 := by rw [real_inner_self_eq_norm_sq, hm, one_pow]
  obtain ⟨y, hy⟩ : ∃ y : ℝ × E, y = K ((0 : ℝ), m) := ⟨_, rfl⟩
  -- the time part of the image of the normal vanishes
  have hs : y.1 = 0 := by
    have h1 := hform ((0 : ℝ), m) ((1 : ℝ), (0 : E))
    rw [hfix ((1 : ℝ), (0 : E)) (by simp), ← hy] at h1
    simpa [minkowskiInner] using h1
  -- its place is along `m`
  have hx0 : ⟪m, y.2 - ⟪m, y.2⟫ • m⟫ = 0 := by
    rw [inner_sub_right, real_inner_smul_right, hmm]
    ring
  have hyx : ⟪y.2, y.2 - ⟪m, y.2⟫ • m⟫ = 0 := by
    have h1 := hform ((0 : ℝ), m) ((0 : ℝ), y.2 - ⟪m, y.2⟫ • m)
    rw [hfix ((0 : ℝ), y.2 - ⟪m, y.2⟫ • m) hx0, ← hy] at h1
    simp only [minkowskiInner, mul_zero, zero_sub, neg_inj] at h1
    rw [h1, hx0]
  have hxx : y.2 - ⟪m, y.2⟫ • m = 0 := by
    have : ⟪y.2 - ⟪m, y.2⟫ • m, y.2 - ⟪m, y.2⟫ • m⟫ = 0 := by
      rw [inner_sub_left, real_inner_smul_left, hyx, hx0]
      ring
    exact inner_self_eq_zero.1 this
  have hy2 : y.2 = ⟪m, y.2⟫ • m := sub_eq_zero.1 hxx
  -- and the coefficient is `±1`
  have hc : ⟪m, y.2⟫ ^ 2 = 1 := by
    have h1 := hform ((0 : ℝ), m) ((0 : ℝ), m)
    rw [← hy] at h1
    simp only [minkowskiInner, hs, mul_zero, zero_sub, neg_inj, hmm] at h1
    rw [hy2, real_inner_smul_left, real_inner_smul_right, hmm] at h1
    nlinarith
  -- every vector is one fixed vector plus a multiple of the normal
  have hdec : ∀ e : ℝ × E, K e = (e.1, e.2 - ⟪m, e.2⟫ • m) + ⟪m, e.2⟫ • y := fun e => by
    have e1 : e = (e.1, e.2 - ⟪m, e.2⟫ • m) + ⟪m, e.2⟫ • ((0 : ℝ), m) := by
      refine Prod.ext ?_ ?_
      · simp
      · simp
    have hfx : ⟪m, e.2 - ⟪m, e.2⟫ • m⟫ = 0 := by
      rw [inner_sub_right, real_inner_smul_right, hmm]
      ring
    conv_lhs => rw [e1]
    rw [map_add, map_smul, hfix (e.1, e.2 - ⟪m, e.2⟫ • m) hfx, ← hy]
  have hy' : y = ((0 : ℝ), ⟪m, y.2⟫ • m) := Prod.ext hs hy2
  rcases mul_self_eq_one_iff.1 (show ⟪m, y.2⟫ * ⟪m, y.2⟫ = 1 by nlinarith) with h1 | h1
  · left
    refine LinearMap.ext fun e => ?_
    rw [hdec e, hy', h1, one_smul]
    refine Prod.ext ?_ ?_
    · simp
    · simp
  · right
    refine LinearMap.ext fun e => ?_
    rw [hdec e, hy', h1, mirrorLin_apply]
    refine Prod.ext ?_ ?_
    · simp
    · show e.2 - ⟪m, e.2⟫ • m + ⟪m, e.2⟫ • ((-1 : ℝ) • m) = e.2 - (2 * ⟪m, e.2⟫) • m
      rw [smul_smul, two_mul, add_smul]
      simp only [mul_neg, mul_one, neg_smul]
      abel

/-- ★★ **A symmetry of the configuration makes two matchings.** If an affine map carries the
first observer's chart of every event to its chart of another event, by the permutation `π`,
then the transformation after that map relates the logs through the other matching. The
records cannot tell the events of an orbit of `π` apart. -/
theorem ChartsRelated.comp_symmetry {ι ι' : Type*} {F M : (ℝ × E) →ᵃ[ℝ] (ℝ × E)}
    {L : ι → SpaceRecord E} {L' : ι' → SpaceRecord E} {σ : ι ≃ ι'}
    (h : ChartsRelated F L L' σ) (π : ι ≃ ι) (hM : ∀ i, (L (π i)).chart = M (L i).chart) :
    ChartsRelated (F.comp M) L L' (π.trans σ) := fun i => by
  show (L' (σ (π i))).chart = F (M (L i).chart)
  rw [h (π i), hM i]

end CSD.RecordLayer

end
