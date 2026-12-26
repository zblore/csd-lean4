/-
Copyright (c) 2026 Zayn Blore. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zayn Blore
-/
module

public import CsdLean4.RecordLayer.LocalOperationalChart

/-!
# Curvature as the holonomy of triangles, and species that share a geometry

**Category:** 7-SigmaLayer (the record layer). BACKLOG #447, RS11, tasks 9, 10 and 11, owed
items (d) and (e) of block (29); the architecture is
`specs/operational-spacetime-architecture.md` §8 (nodes C9, C10, C11). No assumption: algebra
and chart kinematics only, no flow in this file.

A connection, at the level of records, is the family of comparisons `g i j` between
neighbouring observers. Its curvature is what the comparisons fail to do around the smallest
closed chains, the triangles. This file proves the discrete form of Stokes' theorem for
them, and gives the test for whether two carrier species see one geometry.

* `triHol`, `fanProd` — the holonomy of the triangle `i₀, a, b`, and the ordered product of
  the triangles of the fan from `i₀` over a chain;
* ★★★ `fanProd_eq`, `chainProd_eq_fanProd` — **the holonomy of a closed chain through `i₀`
  is the ordered product of the holonomies of the triangles of its fan from `i₀`**, for
  comparisons with `g a i₀ · g i₀ a = 1` and `g i₀ i₀ = 1`;
* ★★ `chainProd_eq_one_of_triangles` — **if every triangle through `i₀` has holonomy `1`,
  every closed chain through `i₀` has**: curvature zero on the triangles is flatness on the
  chains;
* `ChartwiseSimilar` — two species' atlases on the same events whose charts differ, group by
  group, by a similarity;
* ★★★ `recordHolonomy_eq_of_chartwiseSimilar`, `not_chartwiseSimilar_of_recordHolonomy` —
  **species whose charts agree group by group up to units, axes and origins have the same
  holonomy on every closed chain; so two species with different holonomies on one closed
  chain do not share a geometry**;
* ★★★ `cone_species_not_similar` — **the counterexample to universality being automatic**:
  two species on the same sheets, one turning by `ω` and one by `ω'` with `ωⁿ ≠ ω'ⁿ`. Each
  has exact charts and a well-defined holonomy; no change of units, axes and origins group
  by group carries one species' charts to the other's.

## Exact scope

* **No area and no limit.** The curvature here is the holonomy of a triangle of charts. That
  it is proportional to an enclosed area for small triangles, which is what makes it a
  tensor field, needs charts with a notion of size and is not built.
* **The order of the product matters** unless the group is commutative; the fan fixes it.
* **Universality is a hypothesis to be tested, not a consequence.** The corpus's flat family
  has one interval for two clock architectures and a class of response laws (UD-441,
  UD-454); nothing here shows that carriers of different kinds must agree when the geometry
  is not flat. The equivalence principle needs that agreement and, besides, charts in which
  every species' free motion is straight to first order at one event; neither is derived.
* Plane charts and similarities for the species' test, as
  `RecordLayer/LocalOperationalChart.lean`.

References: `specs/future-work.md` (records to spacetime); `specs/BACKLOG.md` #447;
`specs/operational-spacetime-architecture.md` (§8, C9 to C11);
`specs/unified-record-spacetime-plan.md` (UD-441, UD-454, UD-472, UD-473, UD-476);
`RecordLayer/RecordHolonomy.lean` (`chainProd`, `coboundary_of_triangles`);
`RecordLayer/LocalOperationalChart.lean` (`recordHolonomy_rechart`, `cone_recordHolonomy`).
-/

@[expose] public section

namespace CSD.RecordLayer

section Fan

variable {ι G : Type*} [Group G] {g : ι → ι → G}

/-- **The holonomy of the triangle** `i₀ → a → b → i₀`. -/
def triHol (g : ι → ι → G) (i₀ a b : ι) : G := g i₀ a * g a b * g b i₀

/-- The ordered product of the triangles of the fan from `i₀` over the chain that starts at
`a`. -/
def fanProd (g : ι → ι → G) (i₀ : ι) : ι → List ι → G
  | _, [] => 1
  | a, b :: l => triHol g i₀ a b * fanProd g i₀ b l

/-- ★★★ **The fan's triangles multiply to the chain's product**, carried to `i₀` and back. -/
theorem fanProd_eq {i₀ : ι} (hinv : ∀ a, g a i₀ * g i₀ a = 1) (a : ι) (l : List ι) :
    fanProd g i₀ a l * g i₀ (chainEnd a l) = g i₀ a * chainProd g a l := by
  induction l generalizing a with
  | nil => simp [fanProd, chainProd, chainEnd]
  | cons b l ih =>
    rw [fanProd, chainEnd, chainProd, mul_assoc, ih b, triHol]
    have h := hinv b
    calc g i₀ a * g a b * g b i₀ * (g i₀ b * chainProd g b l)
        = g i₀ a * g a b * (g b i₀ * g i₀ b) * chainProd g b l := by group
      _ = g i₀ a * (g a b * chainProd g b l) := by rw [h]; group

/-- ★★★ **Stokes for comparisons.** The holonomy of a closed chain through `i₀` is the
ordered product of the holonomies of the triangles of its fan from `i₀`. -/
theorem chainProd_eq_fanProd {i₀ : ι} (hinv : ∀ a, g a i₀ * g i₀ a = 1)
    (hself : g i₀ i₀ = 1) (a : ι) (l : List ι) (hcl : chainEnd a l = i₀) :
    chainProd g i₀ (a :: l) = fanProd g i₀ a l := by
  have h := fanProd_eq hinv a l
  rw [hcl, hself, mul_one] at h
  rw [chainProd, h]

/-- ★★ **No curvature on the triangles, no holonomy on the chains.** -/
theorem chainProd_eq_one_of_triangles {i₀ : ι} (hinv : ∀ a, g a i₀ * g i₀ a = 1)
    (hself : g i₀ i₀ = 1) (htri : ∀ a b, triHol g i₀ a b = 1) (a : ι) (l : List ι)
    (hcl : chainEnd a l = i₀) : chainProd g i₀ (a :: l) = 1 := by
  rw [chainProd_eq_fanProd hinv hself a l hcl]
  clear hcl
  induction l generalizing a with
  | nil => rfl
  | cons b l ih => rw [fanProd, htri, one_mul, ih]

end Fan

/-! ### Two species -/

namespace OperationalAtlas

variable {X ι : Type*}

/-- **Two species' atlases agree group by group up to units, axes and origins.** -/
def ChartwiseSimilar (A B : OperationalAtlas X ι) : Prop :=
  ∃ c d : ι → ℂ, (∀ i, c i ≠ 0) ∧ ∀ i x, B.chart i x = c i * A.chart i x + d i

/-- ★★★ **Species that agree group by group have the same holonomy on every closed
chain.** -/
theorem recordHolonomy_eq_of_chartwiseSimilar {A B : OperationalAtlas X ι}
    (h : ChartwiseSimilar A B) (w : ι → ι → X × X) {i : ι} {l : List ι}
    (hcl : chainEnd i l = i) : B.recordHolonomy w i l = A.recordHolonomy w i l := by
  obtain ⟨c, d, hc, hB⟩ := h
  rw [← A.recordHolonomy_rechart hc d w hcl]
  have e : ∀ a b x y, B.recordRatio a b x y = (A.rechart c d).recordRatio a b x y := by
    intro a b x y
    simp only [recordRatio, rechart, hB]
  simp only [recordHolonomy, e]

/-- ★★★ **Different holonomies on one closed chain: the species do not share a geometry.** -/
theorem not_chartwiseSimilar_of_recordHolonomy {A B : OperationalAtlas X ι}
    (w : ι → ι → X × X) {i : ι} {l : List ι} (hcl : chainEnd i l = i)
    (hne : B.recordHolonomy w i l ≠ A.recordHolonomy w i l) : ¬ ChartwiseSimilar A B :=
  fun h => hne (recordHolonomy_eq_of_chartwiseSimilar h w hcl)

end OperationalAtlas

/-- ★★★ **Two species on the same sheets that turn by different amounts do not share a
geometry.** -/
theorem cone_species_not_similar {n : ℕ} [Fact (1 < n)] {ω ω' z₁ z₂ : ℂ} {W : Set ℂ}
    (hz : z₁ ≠ z₂) (hω : ω ^ n ≠ ω' ^ n) :
    ¬ OperationalAtlas.ChartwiseSimilar (coneAtlas n ω W) (coneAtlas n ω' W) := by
  obtain ⟨hcl, h1⟩ := cone_recordHolonomy (n := n) (ω := ω) (W := W) hz
  obtain ⟨-, h2⟩ := cone_recordHolonomy (n := n) (ω := ω') (W := W) hz
  refine OperationalAtlas.not_chartwiseSimilar_of_recordHolonomy (coneWitness z₁ z₂) hcl ?_
  rw [h1, h2]
  exact fun h => hω h.symm

end CSD.RecordLayer
