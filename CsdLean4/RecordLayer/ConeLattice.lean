/-
Copyright (c) 2026 Zayn Blore. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zayn Blore
-/
module

public import CsdLean4.RecordLayer.LocalOperationalChart

/-!
# A square lattice with a disclination: flat in every chart, with a holonomy

**Category:** 7-SigmaLayer (the record layer). BACKLOG #447, RS11, task 7, owed item (c) of
block (29); the architecture is `specs/operational-spacetime-architecture.md` §8 (node C7).
No assumption: a configuration of sites and charts, no flow in this file.

Can a comparison carried around a closed loop come back changed when everything local is as
in the flat fabric? Here is a configuration for which it does. `n` quadrants of the square
lattice are joined around a point, each to the next by a quarter turn. In every chart the
sites are sites of the square lattice and the nearest-neighbour relation is the square
lattice's; where two charts overlap they agree on which sites are neighbours. The holonomy
of the chain of charts once around the point is `iⁿ`.

* `IsUnitStep`, `isUnitStep_I_mul` — a step between nearest neighbours, and its invariance
  under a quarter turn;
* `gaussQuadrant`, `squareCone` — the quadrant of lattice sites and the atlas of `n`
  quadrants;
* ★★ `squareCone_chart_injOn` — each chart tells apart the sites it reads;
* ★★ `squareCone_step_consistent` — **two overlapping charts agree on which sites are
  nearest neighbours**: the local structure is one lattice's, not a convention of a chart;
* ★★★ `squareCone_recordHolonomy` — the holonomy once around is `iⁿ`;
* ★★★ `squareCone_three_not_flat`, `squareCone_five_not_flat` — **with three quadrants (a
  deficit of a quarter turn) or five (an excess of one) there is no global chart**;
  `squareCone_not_flat` for any `n` with `iⁿ ≠ 1`.

## Exact scope

* **A configuration, not a run.** The sites and their neighbour relation are given; no
  carrier is put on this lattice and no clock or messenger is run on it. That charts read
  from records of a flow on this lattice are the charts used here is not proved. So this
  answers "can a loop comparison other than `1` come from a configuration whose local
  structure is the flat one's" with yes, and leaves "from the flow" open.
* **The holonomy is concentrated at one point** and takes the values `i, −1, −i` only: a
  lattice disclination. A curvature spread over a region does not arise this way.
* With four quadrants the holonomy is `1` and the configuration is the plane's; that case is
  `cone_recordHolonomy` with `i⁴ = 1` and is not separately stated.

References: `specs/future-work.md` (records to spacetime); `specs/BACKLOG.md` #447;
`specs/operational-spacetime-architecture.md` (§8, C7);
`specs/unified-record-spacetime-plan.md` (UD-473, UD-477);
`RecordLayer/LocalOperationalChart.lean` (`coneAtlas`, `cone_recordHolonomy`,
`cone_not_flat`).
-/

@[expose] public section

namespace CSD.RecordLayer

open OperationalAtlas

/-- **A step between nearest neighbours of the square lattice.** -/
def IsUnitStep (d : ℂ) : Prop := d = 1 ∨ d = -1 ∨ d = Complex.I ∨ d = -Complex.I

/-- A quarter turn carries steps to steps. -/
theorem isUnitStep_I_mul {d : ℂ} : IsUnitStep (Complex.I * d) ↔ IsUnitStep d := by
  have hd : d = -Complex.I * (Complex.I * d) := by
    rw [← mul_assoc, neg_mul, Complex.I_mul_I, neg_neg, one_mul]
  constructor
  · rintro (h | h | h | h)
    · exact Or.inr (Or.inr (Or.inr (by rw [hd, h, mul_one])))
    · exact Or.inr (Or.inr (Or.inl (by rw [hd, h]; ring)))
    · exact Or.inl (by rw [hd, h, neg_mul, Complex.I_mul_I, neg_neg])
    · exact Or.inr (Or.inl (by rw [hd, h, neg_mul_neg, Complex.I_mul_I]))
  · rintro (h | h | h | h)
    · exact Or.inr (Or.inr (Or.inl (by rw [h, mul_one])))
    · exact Or.inr (Or.inr (Or.inr (by rw [h]; ring)))
    · exact Or.inr (Or.inl (by rw [h, Complex.I_mul_I]))
    · exact Or.inl (by rw [h, mul_neg, Complex.I_mul_I, neg_neg])

/-- **The quadrant of lattice sites** `a + b i`, `a > 0`, `b ≥ 0`. -/
def gaussQuadrant : Set ℂ := {z | ∃ a b : ℤ, 0 < a ∧ 0 ≤ b ∧ z = a + b * Complex.I}

/-- **`n` quadrants of the square lattice joined around a point**, each to the next by a
quarter turn. -/
def squareCone (n : ℕ) : OperationalAtlas (ZMod n × ℂ) (ZMod n) :=
  coneAtlas n Complex.I gaussQuadrant

theorem one_mem_gaussQuadrant : (1 : ℂ) ∈ gaussQuadrant :=
  ⟨1, 0, by norm_num, le_rfl, by simp⟩

theorem two_mem_gaussQuadrant : (2 : ℂ) ∈ gaussQuadrant :=
  ⟨2, 0, by norm_num, le_rfl, by simp⟩

variable {n : ℕ} [Fact (1 < n)]

/-- A site of the quadrant is not a quarter turn of a site of the quadrant. -/
theorem gaussQuadrant_ne_I_mul {z w : ℂ} (hz : z ∈ gaussQuadrant) (hw : w ∈ gaussQuadrant) :
    z ≠ Complex.I * w := by
  obtain ⟨a, b, ha, -, rfl⟩ := hz
  obtain ⟨a', b', -, hb', rfl⟩ := hw
  intro h
  have h2 := congrArg Complex.re h
  simp at h2
  have h3 : (0 : ℝ) < a := by exact_mod_cast ha
  have h4 : (0 : ℝ) ≤ b' := by exact_mod_cast hb'
  linarith

/-- ★★ **Each chart tells apart the sites it reads.** -/
theorem squareCone_chart_injOn (i : ZMod n) :
    Set.InjOn ((squareCone n).chart i) ((squareCone n).dom i) := by
  have hne : i + 1 ≠ i := by simp
  rintro ⟨u, z⟩ ⟨hu, hz⟩ ⟨v, w⟩ ⟨hv, hw⟩ h
  simp only [squareCone, coneAtlas] at h hu hv hz hw
  rcases hu with rfl | rfl <;> rcases hv with rfl | rfl
  · simp only [↓reduceIte] at h
    rw [h]
  · simp only [↓reduceIte, hne] at h
    exact absurd h (gaussQuadrant_ne_I_mul hz hw)
  · simp only [↓reduceIte, hne] at h
    exact absurd h.symm (gaussQuadrant_ne_I_mul hw hz)
  · simp only [hne, ↓reduceIte] at h
    rw [mul_left_cancel₀ Complex.I_ne_zero h]

/-- ★★ **Two overlapping charts agree on which sites are nearest neighbours.** -/
theorem squareCone_step_consistent (i : ZMod n) {p q : ZMod n × ℂ} (hp : p.1 = i + 1)
    (hq : q.1 = i + 1) :
    IsUnitStep ((squareCone n).chart i p - (squareCone n).chart i q)
      ↔ IsUnitStep ((squareCone n).chart (i + 1) p - (squareCone n).chart (i + 1) q) := by
  have hne : i + 1 ≠ i := by simp
  simp only [squareCone, coneAtlas, hp, hq, hne, ↓reduceIte]
  rw [← mul_sub]
  exact isUnitStep_I_mul

/-- ★★★ **Once around, the holonomy is `iⁿ`.** -/
theorem squareCone_recordHolonomy :
    chainEnd (0 : ZMod n) (stepList 0 n) = 0
      ∧ (squareCone n).recordHolonomy (coneWitness 1 2) 0 (stepList 0 n) = Complex.I ^ n :=
  cone_recordHolonomy (by norm_num)

/-- ★★★ **No global chart when `iⁿ ≠ 1`.** -/
theorem squareCone_not_flat (h : Complex.I ^ n ≠ 1) : ¬ (squareCone n).IsSimilarityFlat :=
  cone_not_flat (by norm_num) one_mem_gaussQuadrant two_mem_gaussQuadrant h

omit [Fact (1 < n)] in
/-- ★★★ **Three quadrants: a deficit of a quarter turn, and no global chart.** -/
theorem squareCone_three_not_flat : ¬ (squareCone 3).IsSimilarityFlat := by
  have : Fact (1 < 3) := ⟨by norm_num⟩
  refine squareCone_not_flat ?_
  intro h
  have := congrArg Complex.im h
  simp [pow_succ] at this

omit [Fact (1 < n)] in
/-- ★★★ **Five quadrants: an excess of a quarter turn, and no global chart.** -/
theorem squareCone_five_not_flat : ¬ (squareCone 5).IsSimilarityFlat := by
  have : Fact (1 < 5) := ⟨by norm_num⟩
  refine squareCone_not_flat ?_
  intro h
  have := congrArg Complex.im h
  simp [pow_succ] at this

end CSD.RecordLayer
