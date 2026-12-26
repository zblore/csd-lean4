/-
Copyright (c) 2026 Zayn Blore. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zayn Blore
-/
module

public import Mathlib.Analysis.InnerProductSpace.Basic
public import Mathlib.Tactic.Group

/-!
# Comparisons carried around a closed chain

**Category:** 7-SigmaLayer (the record layer). BACKLOG #447, RS11, tasks 3, 5, 6 and 12; the
architecture is `specs/operational-spacetime-architecture.md` §8 (nodes C5 and C6). No
assumption: algebra only, no flow in this file.

A comparison between two neighbouring observers (a ratio of clock rates, a turn between their
axes, the map between their charts) is an element `g i j` of a group. Carried along a chain
of neighbours the comparisons multiply. Around a closed chain the product is the chain's
**holonomy**. This file has the algebra that any record-based holonomy must obey.

* `chainProd`, `chainEnd`, `ChainAdj` — the product of the comparisons along a chain, the
  chain's end, and "each step is between neighbours";
* ★★ `chainProd_coboundary`, `chainProd_coboundary_closed` — **if every comparison is the
  quotient of two local settings, `g i j = (h i)⁻¹ h j`, the product along a chain depends on
  its ends only, and around a closed chain it is `1`**;
* ★★ `chainProd_gauge`, `chainProd_gauge_closed`, `chainProd_gauge_closed_eq_one_iff` — **a
  change of every observer's convention, `g' i j = (c i)⁻¹ g i j (c j)`, conjugates the
  holonomy of a closed chain; so whether it is `1` does not depend on conventions**;
* ★★ `coboundary_of_triangles` — **conversely, if the comparisons are reciprocal and every
  triangle through one observer `i₀` has holonomy `1`, they are quotients of local settings**;
* `chainProd_div`, `chainProd_div_closed`, `chainProd_gauge_field` — the same in a field;
* ★★★ `rate_chain_closed` — **a field of clock rates gives no holonomy: with the comparison of
  `i` and `j` the ratio `r i / r j` of two rates that depend on the place only, the product
  around every closed chain is `1`.**

## Exact scope

* **What the last theorem rules out.** A position-dependent clock rate, or a
  position-dependent propagation speed compared in the same way, is a quotient of local
  settings. It is indistinguishable, by comparisons around closed chains, from a choice of
  units at each place. It is not evidence of curvature, and nothing about gravity follows
  from it.
* **Algebra only.** Which comparisons a physical run produces, and that they form a chain of
  neighbours, is not here: `RecordLayer/LocalOperationalChart.lean` reads them from charts.
* The group is arbitrary. For chart transitions it is the group of the maps between charts;
  the order of the product is that of `chart i = g i j (chart j)`.

References: `specs/future-work.md` (records to spacetime); `specs/BACKLOG.md` #447;
`specs/operational-spacetime-architecture.md` (§8, C5, C6);
`specs/unified-record-spacetime-plan.md` (UD-472);
`RecordLayer/LocalOperationalChart.lean` (`recordHolonomy`, `not_flat_of_recordHolonomy`).
-/

@[expose] public section

namespace CSD.RecordLayer

variable {ι G : Type*}

/-- **The product of the comparisons along a chain** that starts at `i` and visits the
members of the list in order. -/
def chainProd [Monoid G] (g : ι → ι → G) : ι → List ι → G
  | _, [] => 1
  | i, j :: l => g i j * chainProd g j l

/-- The end of a chain that starts at `i`. -/
def chainEnd : ι → List ι → ι
  | i, [] => i
  | _, j :: l => chainEnd j l

/-- Each step of the chain is between two members related by `R`. -/
def ChainAdj (R : ι → ι → Prop) : ι → List ι → Prop
  | _, [] => True
  | i, j :: l => R i j ∧ ChainAdj R j l

section Group

variable [Group G] {g g' : ι → ι → G} {R : ι → ι → Prop}

/-- ★★ **Quotients of local settings multiply to the quotient of the ends.** -/
theorem chainProd_coboundary {h : ι → G} (hg : ∀ i j, R i j → g i j = (h i)⁻¹ * h j)
    (i : ι) (l : List ι) (hc : ChainAdj R i l) :
    chainProd g i l = (h i)⁻¹ * h (chainEnd i l) := by
  induction l generalizing i with
  | nil => simp [chainProd, chainEnd]
  | cons j l ih =>
    obtain ⟨h1, h2⟩ := hc
    rw [chainProd, chainEnd, hg i j h1, ih j h2]
    group

/-- ★★ **Quotients of local settings have no holonomy.** -/
theorem chainProd_coboundary_closed {h : ι → G} (hg : ∀ i j, R i j → g i j = (h i)⁻¹ * h j)
    {i : ι} {l : List ι} (hc : ChainAdj R i l) (hcl : chainEnd i l = i) :
    chainProd g i l = 1 := by
  rw [chainProd_coboundary hg i l hc, hcl, inv_mul_cancel]

/-- ★★ **A change of conventions along a chain.** -/
theorem chainProd_gauge {c : ι → G} (hg : ∀ i j, R i j → g' i j = (c i)⁻¹ * g i j * c j)
    (i : ι) (l : List ι) (hc : ChainAdj R i l) :
    chainProd g' i l = (c i)⁻¹ * chainProd g i l * c (chainEnd i l) := by
  induction l generalizing i with
  | nil => simp [chainProd, chainEnd]
  | cons j l ih =>
    obtain ⟨h1, h2⟩ := hc
    rw [chainProd, chainProd, chainEnd, hg i j h1, ih j h2]
    group

/-- ★★ **A change of conventions conjugates the holonomy of a closed chain.** -/
theorem chainProd_gauge_closed {c : ι → G}
    (hg : ∀ i j, R i j → g' i j = (c i)⁻¹ * g i j * c j) {i : ι} {l : List ι}
    (hc : ChainAdj R i l) (hcl : chainEnd i l = i) :
    chainProd g' i l = (c i)⁻¹ * chainProd g i l * c i := by
  rw [chainProd_gauge hg i l hc, hcl]

/-- ★★ **Whether a closed chain has holonomy does not depend on conventions.** -/
theorem chainProd_gauge_closed_eq_one_iff {c : ι → G}
    (hg : ∀ i j, R i j → g' i j = (c i)⁻¹ * g i j * c j) {i : ι} {l : List ι}
    (hc : ChainAdj R i l) (hcl : chainEnd i l = i) :
    chainProd g' i l = 1 ↔ chainProd g i l = 1 := by
  rw [chainProd_gauge_closed hg hc hcl]
  constructor
  · intro h
    have h2 : chainProd g i l = c i * ((c i)⁻¹ * chainProd g i l * c i) * (c i)⁻¹ := by group
    rw [h2, h]
    group
  · intro h
    rw [h]
    group

/-- ★★ **Reciprocal comparisons with no holonomy on the triangles through one observer are
quotients of local settings**: the setting of `i` is its comparison with `i₀`. -/
theorem coboundary_of_triangles {i₀ : ι} (hinv : ∀ i j, g j i = (g i j)⁻¹)
    (htri : ∀ i j, g i₀ i * g i j * g j i₀ = 1) (i j : ι) :
    g i j = (g i₀ i)⁻¹ * g i₀ j := by
  have h := htri i j
  rw [hinv i₀ j] at h
  have h2 : g i j = (g i₀ i)⁻¹ * (g i₀ i * g i j * (g i₀ j)⁻¹) * g i₀ j := by group
  rw [h2, h]
  group

end Group

section Field

variable {K : Type*} [Field K] {g g' : ι → ι → K} {R : ι → ι → Prop}

/-- Ratios of local settings multiply to the ratio of the ends. -/
theorem chainProd_div {h : ι → K} (hh : ∀ i, h i ≠ 0) (hg : ∀ i j, R i j → g i j = h i / h j)
    (i : ι) (l : List ι) (hc : ChainAdj R i l) :
    chainProd g i l = h i / h (chainEnd i l) := by
  induction l generalizing i with
  | nil => simp [chainProd, chainEnd, hh i]
  | cons j l ih =>
    obtain ⟨h1, h2⟩ := hc
    rw [chainProd, chainEnd, hg i j h1, ih j h2]
    have := hh j
    field_simp

/-- Ratios of local settings have no holonomy. -/
theorem chainProd_div_closed {h : ι → K} (hh : ∀ i, h i ≠ 0)
    (hg : ∀ i j, R i j → g i j = h i / h j) {i : ι} {l : List ι} (hc : ChainAdj R i l)
    (hcl : chainEnd i l = i) : chainProd g i l = 1 := by
  rw [chainProd_div hh hg i l hc, hcl, div_self (hh i)]

/-- A change of every setting by a factor, along a chain. -/
theorem chainProd_gauge_field {c : ι → K} (hc0 : ∀ i, c i ≠ 0)
    (hg : ∀ i j, R i j → g' i j = c i * g i j / c j) (i : ι) (l : List ι)
    (hc : ChainAdj R i l) :
    chainProd g' i l = c i * chainProd g i l / c (chainEnd i l) := by
  induction l generalizing i with
  | nil => simp [chainProd, chainEnd, hc0 i]
  | cons j l ih =>
    obtain ⟨h1, h2⟩ := hc
    rw [chainProd, chainProd, chainEnd, hg i j h1, ih j h2]
    have := hc0 j
    field_simp

end Field

/-- Every chain is a chain for the relation that always holds. -/
theorem chainAdj_true (i : ι) (l : List ι) : ChainAdj (fun _ _ : ι => True) i l := by
  induction l generalizing i with
  | nil => trivial
  | cons j l ih => exact ⟨trivial, ih j⟩

/-- ★★★ **A field of clock rates gives no holonomy.** If the comparison of two observers is
the ratio of rates that depend on the observer only, the product of the comparisons around
every closed chain is `1`. -/
theorem rate_chain_closed {r : ι → ℝ} (hr : ∀ i, r i ≠ 0) {i : ι} {l : List ι}
    (hcl : chainEnd i l = i) : chainProd (fun a b => r a / r b) i l = 1 := by
  exact chainProd_div_closed hr (fun _ _ _ => rfl) (chainAdj_true i l) hcl

end CSD.RecordLayer
