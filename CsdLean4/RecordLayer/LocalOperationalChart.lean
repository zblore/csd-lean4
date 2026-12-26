/-
Copyright (c) 2026 Zayn Blore. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zayn Blore
-/
module

public import CsdLean4.RecordLayer.RecordHolonomy
public import Mathlib.Data.ZMod.Basic
public import Mathlib.Analysis.Complex.Basic

/-!
# Overlapping local charts, a holonomy read from their records, and a test for flatness

**Category:** 7-SigmaLayer (the record layer). BACKLOG #447, RS11, tasks 3 to 7 and 12, the
controlled example; the architecture is `specs/operational-spacetime-architecture.md` §8
(nodes C4 to C7). No assumption: kinematics of charts only, no flow in this file.

The flat construction gives each observer group a chart of the events it reads. Here several
groups have charts on overlapping sets of events, with values in a plane (written as `ℂ`).
Two charts are compared on their overlap by the ratio of the separations they assign to one
pair of events: a complex number whose modulus compares their units and whose argument is the
turn between their axes. The product of these ratios around a closed chain of overlapping
charts is a holonomy read from records.

* `OperationalAtlas` — domains and charts; `recordRatio`, `Separated`;
* ★★ `recordRatio_of_transition` — where one chart is a similarity of the other on the
  overlap, the ratio is the similarity's linear part, whatever pair of events is used;
* `IsSimilarityFlat` — **flat**: every chart is a similarity of one global chart;
* ★★★ `recordHolonomy_eq_one_of_flat`, `not_flat_of_recordHolonomy` — **the test: in a flat
  atlas the holonomy of every closed chain of overlapping charts is `1`; so one closed chain
  with holonomy other than `1` shows that no global chart exists**;
* ★★★ `recordHolonomy_rechart` — **the holonomy of a closed chain does not change when every
  group changes its unit, its axes and its origin** (`rechart`);
* `coneAtlas`, `stepList`, ★★★ `cone_recordHolonomy`, ★★★ `cone_not_flat`,
  `cone_flat_of_one` — **the controlled example.** `n` sheets, the chart `i` covering the
  sheets `i` and `i + 1` and turning the second by `ω`. Each chart is exact, every overlap is
  a rotation, and the chain of the `n` charts once around has holonomy `ωⁿ`. **If `ωⁿ ≠ 1`
  the atlas is not flat; if `ω = 1` it is.** With the sheet a wedge of angle `α` at the
  origin and `ω = e^{iα}` this is the cone of total angle `n α`: flat off its apex, with a
  deficit that only a loop around the apex detects.

## Exact scope

* **Two dimensions, similarities.** The charts are plane charts and "flat" means similar to
  one global chart. Space-time charts and the Lorentz group, where the comparison of two
  charts is not one number, are not built; the algebra for them is the group version of
  `RecordLayer/RecordHolonomy.lean`.
* **Exact charts.** The readings' errors are not carried: a holonomy near `1` within errors
  is not treated. Curvature spread over a region, where no two charts are exactly similar,
  is not treated; the example has its curvature at one point.
* **Kinematics.** No flow produces these charts here. That a configuration of Σ gives an
  atlas with a holonomy other than `1` is not shown, and nothing in the corpus's homogeneous
  family does. No field equation is involved: a cone is a geometry, not a law for it.
* **The holonomy is a conjugacy-free number here** because the plane similarities' linear
  parts commute. In space-time it is defined up to conjugation
  (`chainProd_gauge_closed`).

References: `specs/future-work.md` (records to spacetime); `specs/BACKLOG.md` #447;
`specs/operational-spacetime-architecture.md` (§8, C4 to C7);
`specs/unified-record-spacetime-plan.md` (UD-472, UD-473);
`RecordLayer/RecordHolonomy.lean` (`chainProd`, `chainProd_div_closed`,
`chainProd_gauge_field`, `rate_chain_closed`); `RecordLayer/ReceptionChartLinear.lean`
(`FitsFive`, the flat charts of the observer groups); `RecordLayer/BoostRotation.lean`
(the turn left by two boosts, in flat space-time).
-/

@[expose] public section

namespace CSD.RecordLayer

/-- **Overlapping local charts**: each observer group `i` has a set of events it reads and a
plane chart of them. -/
structure OperationalAtlas (X ι : Type*) where
  /-- The events the group `i` reads. -/
  dom : ι → Set X
  /-- The group's chart. -/
  chart : ι → X → ℂ

namespace OperationalAtlas

variable {X ι : Type*} (A : OperationalAtlas X ι)

/-- **The comparison of two charts read from two events**: the ratio of the separations the
two charts assign to the pair. -/
noncomputable def recordRatio (i j : ι) (x y : X) : ℂ :=
  (A.chart i x - A.chart i y) / (A.chart j x - A.chart j y)

/-- Two events read by both groups, which the second group's chart tells apart. -/
def Separated (i j : ι) (x y : X) : Prop :=
  x ∈ A.dom i ∧ x ∈ A.dom j ∧ y ∈ A.dom i ∧ y ∈ A.dom j ∧ A.chart j x ≠ A.chart j y

/-- ★★ **The ratio is the linear part of the map between the charts**, whatever pair of
events is used. -/
theorem recordRatio_of_transition {i j : ι} {a b : ℂ}
    (h : ∀ x, x ∈ A.dom i → x ∈ A.dom j → A.chart i x = a * A.chart j x + b) {x y : X}
    (hs : A.Separated i j x y) : A.recordRatio i j x y = a := by
  obtain ⟨hx1, hx2, hy1, hy2, hne⟩ := hs
  have h0 : A.chart j x - A.chart j y ≠ 0 := sub_ne_zero.2 hne
  rw [recordRatio, h x hx1 hx2, h y hy1 hy2,
    show a * A.chart j x + b - (a * A.chart j y + b) = a * (A.chart j x - A.chart j y) by ring,
    mul_div_assoc, div_self h0, mul_one]

/-- **Flat**: every chart is a similarity of one global chart. -/
def IsSimilarityFlat : Prop :=
  ∃ (Φ : X → ℂ) (α β : ι → ℂ), (∀ i, α i ≠ 0)
    ∧ ∀ i x, x ∈ A.dom i → A.chart i x = α i * Φ x + β i

/-- In a flat atlas the ratio of two charts is the ratio of their scales. -/
theorem recordRatio_of_flat {Φ : X → ℂ} {α β : ι → ℂ}
    (hf : ∀ i x, x ∈ A.dom i → A.chart i x = α i * Φ x + β i) {i j : ι} {x y : X}
    (hs : A.Separated i j x y) : A.recordRatio i j x y = α i / α j := by
  obtain ⟨hx1, hx2, hy1, hy2, hne⟩ := hs
  have hΦ : Φ x - Φ y ≠ 0 := by
    intro h0
    apply hne
    rw [hf j x hx2, hf j y hy2, sub_eq_zero.1 h0]
  rw [recordRatio, hf i x hx1, hf i y hy1, hf j x hx2, hf j y hy2,
    show α i * Φ x + β i - (α i * Φ y + β i) = α i * (Φ x - Φ y) by ring,
    show α j * Φ x + β j - (α j * Φ y + β j) = α j * (Φ x - Φ y) by ring,
    mul_div_mul_right _ _ hΦ]

/-- **The holonomy read from records** along a chain of charts, the pair of events used for
each step given by `w`. -/
noncomputable def recordHolonomy (w : ι → ι → X × X) (i : ι) (l : List ι) : ℂ :=
  chainProd (fun a b => A.recordRatio a b (w a b).1 (w a b).2) i l

/-- ★★★ **The test.** In a flat atlas the holonomy of every closed chain of overlapping
charts is `1`. -/
theorem recordHolonomy_eq_one_of_flat (hF : A.IsSimilarityFlat) {w : ι → ι → X × X} {i : ι}
    {l : List ι} (hc : ChainAdj (fun a b => A.Separated a b (w a b).1 (w a b).2) i l)
    (hcl : chainEnd i l = i) : A.recordHolonomy w i l = 1 := by
  obtain ⟨Φ, α, β, hα, hf⟩ := hF
  exact chainProd_div_closed hα (fun a b hab => A.recordRatio_of_flat hf hab) hc hcl

/-- ★★★ **A closed chain with holonomy other than `1` shows that no global chart exists.** -/
theorem not_flat_of_recordHolonomy {w : ι → ι → X × X} {i : ι} {l : List ι}
    (hc : ChainAdj (fun a b => A.Separated a b (w a b).1 (w a b).2) i l)
    (hcl : chainEnd i l = i) (hne : A.recordHolonomy w i l ≠ 1) : ¬ A.IsSimilarityFlat :=
  fun hF => hne (A.recordHolonomy_eq_one_of_flat hF hc hcl)

/-- **A change of every group's unit, axes and origin.** -/
def rechart (c d : ι → ℂ) : OperationalAtlas X ι where
  dom := A.dom
  chart i x := c i * A.chart i x + d i

/-- ★★★ **The holonomy of a closed chain does not depend on the groups' units, axes and
origins.** -/
theorem recordHolonomy_rechart {c : ι → ℂ} (hc0 : ∀ i, c i ≠ 0) (d : ι → ℂ)
    (w : ι → ι → X × X) {i : ι} {l : List ι} (hcl : chainEnd i l = i) :
    (A.rechart c d).recordHolonomy w i l = A.recordHolonomy w i l := by
  have hg : ∀ a b, (fun _ _ : ι => True) a b →
      (A.rechart c d).recordRatio a b (w a b).1 (w a b).2
        = c a * A.recordRatio a b (w a b).1 (w a b).2 / c b := by
    intro a b _
    have := hc0 b
    simp only [recordRatio, rechart]
    rw [show c a * A.chart a (w a b).1 + d a - (c a * A.chart a (w a b).2 + d a)
        = c a * (A.chart a (w a b).1 - A.chart a (w a b).2) by ring,
      show c b * A.chart b (w a b).1 + d b - (c b * A.chart b (w a b).2 + d b)
        = c b * (A.chart b (w a b).1 - A.chart b (w a b).2) by ring, mul_div_mul_comm]
    ring
  rw [recordHolonomy, chainProd_gauge_field hc0 hg i l (chainAdj_true i l), hcl,
    mul_div_cancel_left₀ _ (hc0 i), recordHolonomy]

end OperationalAtlas

/-! ### The controlled example: sheets joined around a point -/

section Cone

open OperationalAtlas

variable {n : ℕ}

/-- **`n` sheets joined around a point.** An event is a sheet and a place on it; the chart
`i` reads the sheets `i` and `i + 1`, the second turned by `ω`. -/
def coneAtlas (n : ℕ) (ω : ℂ) (W : Set ℂ) : OperationalAtlas (ZMod n × ℂ) (ZMod n) where
  dom i := {p | (p.1 = i ∨ p.1 = i + 1) ∧ p.2 ∈ W}
  chart i p := if p.1 = i then p.2 else ω * p.2

/-- The pair of events used to compare two charts: two places on the second chart's sheet. -/
def coneWitness (z₁ z₂ : ℂ) (_ j : ZMod n) : (ZMod n × ℂ) × (ZMod n × ℂ) :=
  ((j, z₁), (j, z₂))

/-- The chain `i + 1, i + 2, …, i + m`. -/
def stepList : ZMod n → ℕ → List (ZMod n)
  | _, 0 => []
  | i, m + 1 => (i + 1) :: stepList (i + 1) m

theorem chainEnd_stepList (i : ZMod n) (m : ℕ) : chainEnd i (stepList i m) = i + m := by
  induction m generalizing i with
  | zero => simp [stepList, chainEnd]
  | succ m ih =>
    rw [stepList, chainEnd, ih]
    push_cast
    ring

variable [Fact (1 < n)] {ω z₁ z₂ : ℂ} {W : Set ℂ}

omit [Fact (1 < n)] in
theorem cone_separated (hz : z₁ ≠ z₂) (h1 : z₁ ∈ W) (h2 : z₂ ∈ W) (i : ZMod n) :
    (coneAtlas n ω W).Separated i (i + 1) (i + 1, z₁) (i + 1, z₂) := by
  refine ⟨⟨Or.inr rfl, h1⟩, ⟨Or.inl rfl, h1⟩, ⟨Or.inr rfl, h2⟩, ⟨Or.inl rfl, h2⟩, ?_⟩
  simpa [coneAtlas] using hz

/-- Each chart is the next one turned by `ω`, read from two events of their common sheet. -/
theorem cone_recordRatio (hz : z₁ ≠ z₂) (i : ZMod n) :
    (coneAtlas n ω W).recordRatio i (i + 1) (i + 1, z₁) (i + 1, z₂) = ω := by
  have hne : i + 1 ≠ i := by simp
  have h0 : z₁ - z₂ ≠ 0 := sub_ne_zero.2 hz
  simp only [recordRatio, coneAtlas, hne, ↓reduceIte]
  rw [← mul_sub, mul_div_assoc, div_self h0, mul_one]

theorem cone_recordHolonomy_step (hz : z₁ ≠ z₂) (i : ZMod n) (m : ℕ) :
    (coneAtlas n ω W).recordHolonomy (coneWitness z₁ z₂) i (stepList i m) = ω ^ m := by
  induction m generalizing i with
  | zero => simp [recordHolonomy, stepList, chainProd]
  | succ m ih =>
    have h := ih (i + 1)
    rw [recordHolonomy] at h ⊢
    rw [stepList, chainProd, h, pow_succ']
    congr 1
    exact cone_recordRatio hz i

omit [Fact (1 < n)] in
theorem cone_chainAdj (hz : z₁ ≠ z₂) (h1 : z₁ ∈ W) (h2 : z₂ ∈ W) (i : ZMod n) (m : ℕ) :
    ChainAdj (fun a b => (coneAtlas n ω W).Separated a b (coneWitness z₁ z₂ a b).1
      (coneWitness z₁ z₂ a b).2) i (stepList i m) := by
  induction m generalizing i with
  | zero => trivial
  | succ m ih => exact ⟨cone_separated hz h1 h2 i, ih (i + 1)⟩

/-- ★★★ **Once around the point the holonomy is `ωⁿ`.** The chain of the `n` charts from the
chart `0` back to it is closed, and its holonomy read from records is `ωⁿ`. -/
theorem cone_recordHolonomy (hz : z₁ ≠ z₂) :
    chainEnd (0 : ZMod n) (stepList 0 n) = 0
      ∧ (coneAtlas n ω W).recordHolonomy (coneWitness z₁ z₂) 0 (stepList 0 n) = ω ^ n :=
  ⟨by rw [chainEnd_stepList, ZMod.natCast_self, add_zero], cone_recordHolonomy_step hz 0 n⟩

/-- ★★★ **If `ωⁿ ≠ 1` there is no global chart**: the sheets joined around the point are not
flat, though every chart is exact and every overlap is a rotation. -/
theorem cone_not_flat (hz : z₁ ≠ z₂) (h1 : z₁ ∈ W) (h2 : z₂ ∈ W) (hω : ω ^ n ≠ 1) :
    ¬ (coneAtlas n ω W).IsSimilarityFlat := by
  obtain ⟨hcl, hhol⟩ := cone_recordHolonomy (n := n) (ω := ω) (W := W) hz
  exact not_flat_of_recordHolonomy _ (cone_chainAdj hz h1 h2 0 n) hcl (by rw [hhol]; exact hω)

omit [Fact (1 < n)] in
/-- **The control**: with no turn the sheets are flat. -/
theorem cone_flat_of_one : (coneAtlas n 1 W).IsSimilarityFlat :=
  ⟨Prod.snd, fun _ => 1, fun _ => 0, fun _ => one_ne_zero, fun i x _ => by simp [coneAtlas]⟩

end Cone

end CSD.RecordLayer
