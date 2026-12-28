/-
Copyright (c) 2026 Zayn Blore. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zayn Blore
-/
module

public import CsdLean4.RecordLayer.GraphCone

/-!
# Distance in `Σ`'s interaction structure, and what an extra connection would show

**Category:** 7-SigmaLayer (the record layer). The author's programme "Completion of emergent
spacetime and resolution of locality" (2026-12-27), SP0.2;
`specs/operational-spacetime-architecture.md` §9. No new assumption.

Three distances have to be kept apart: `dΣ`, the number of interaction steps between two
sites, read off the energy; `dR`, the distance observers reconstruct from records; `dM`,
the distance of the effective metric. Here `dΣ` is defined from the energy itself, and the
question "would a hidden extra connection show" is answered at first order in time.

* `interactionAdj` — **the interaction graph**: two indices are joined when the energy has a
  nonzero entry between them;
* `hopsG_interactionAdj`, `hopsG_smul_interactionAdj` — every energy hops along its own
  graph, so every propagation bound of #439 holds with `dΣ` and no graph supplied;
* `growIterG_mono_adj` — **more connections can only shorten `dΣ`**;
* ★★ `interactionAdj_smul` — **`dΣ` does not see strengths**: the graph of `c H`, `c ≠ 0`, is
  the graph of `H`;
* `occupationAt`, `firstOrder`, `firstOrder_apply`,
  `hasDerivAt_commutator_occupationAt` — the rate, at time `0`, of the commutator of the
  evolved occupation of `x` with the occupation of `y`;
* ★★★ `firstOrder_eq_zero_iff` — **two sites influence one another at first order in time
  exactly when the energy joins them**;
* ★★★ `shortcut_detectable` — **an extra connection shows**: if `S` does not join `x` and `y`
  and `S'` does, the first-order rate is `0` under `S` and not `0` under `S'`, however far
  apart `x` and `y` are in the graph of `S`.

## What this establishes for SP0.2

1. *Neighbours in `Σ` are operationally near*: a direct connection acts at first order.
2. *Far sites cannot exchange information through short paths*: with `dΣ > d` the influence
   is bounded by the propagation factor (`RecordLayer/EmergentMicrocausality.lean`).
3. *Different underlying configurations, same `dΣ`*: `interactionAdj_smul`. Since the
   strengths set the speeds, `dΣ` does not determine `dR`: two energies with one graph and
   different strengths give different reconstructed distances between the same sites,
   unless the change is one uniform factor, which no record shows
   (`RecordLayer/UniformStrengthScaling.lean`).
4. *A hidden shortcut is detectable*: `shortcut_detectable`. So agreement of `dR` with the
   lattice's `dΣ`, where the corpus proves it (the torus family), excludes extra connections
   between the sites the records visit, at the precision of those records.
5. *Inherited or emergent?* Operational locality is inherited from the interaction graph
   (items 1, 2, 4), and the metric distance is not: it needs the strengths (item 3).

## Exact scope

* **First order in time, for the occupations of two sites.** A connection through an
  intermediate site acts at second order; the order at which a path of length `k` first
  acts is not computed.
* "Detectable" is a nonzero rate of an operator; turning it into a count of records with
  explicit errors is the work of the family's readings, and is not done for a shortcut.
* `dR` and `dM` are not defined here; items 3 to 5 cite where the corpus reads distances.
* The entangled pair of SP0.3 is not a pair of sites: its nonseparability is not an edge
  of this graph (UA-26, UD-494).

References: `specs/future-work.md` (records to spacetime); `specs/BACKLOG.md` #448, #439;
`specs/operational-spacetime-architecture.md` (§9);
`specs/unified-record-spacetime-plan.md` (UD-475, UD-499, UD-500);
`RecordLayer/GraphCone.lean` (`HopsG`, `growIterG`, `norm_commutator_graph_le`);
`RecordLayer/EmergentMicrocausality.lean` (`norm_commutator_le_exp_neg`);
`RecordLayer/UniformStrengthScaling.lean` (`hasTicks_time_scale`);
`CV/LiebRobinson.lean` (`heisenbergFlow`, `hasDerivAt_heisenbergFlow`).
-/

@[expose] public section

noncomputable section

open CSD.CV Matrix
open scoped Matrix.Norms.L2Operator

namespace CSD.RecordLayer

variable {n : Type*}

/-- **The interaction graph of an energy.** -/
def interactionAdj (H : Matrix n n ℂ) (p q : n) : Prop := H p q ≠ 0

/-- Every energy hops along its own graph. -/
theorem hopsG_interactionAdj (H : Matrix n n ℂ) : HopsG (interactionAdj H) (id : n → n) H :=
  fun _ _ h => Or.inr h

/-- So does every multiple of it. -/
theorem hopsG_smul_interactionAdj (H : Matrix n n ℂ) (c : ℂ) :
    HopsG (interactionAdj H) (id : n → n) (c • H) :=
  (hopsG_interactionAdj H).smul c

/-- ★★ **The graph does not see strengths.** -/
theorem interactionAdj_smul (H : Matrix n n ℂ) {c : ℂ} (hc : c ≠ 0) :
    interactionAdj (c • H) = interactionAdj H := by
  funext p q
  simp [interactionAdj, hc]

/-- **More connections can only shorten the distance.** -/
theorem growIterG_mono_adj {V : Type*} {adj adj' : V → V → Prop}
    (h : ∀ a b, adj a b → adj' a b) (X : Set V) (d : ℕ) :
    growIterG adj X d ⊆ growIterG adj' X d := by
  induction d with
  | zero => exact subset_rfl
  | succ d ih =>
    rintro a (ha | ⟨b, hb, hab⟩)
    · exact Or.inl (ih ha)
    · exact Or.inr ⟨b, ih hb, hab.imp (h a b) (h b a)⟩

variable [Fintype n] [DecidableEq n]

/-- The occupation of the index `x`. -/
def occupationAt (x : n) : Matrix n n ℂ := Matrix.diagonal (Pi.single x 1)

theorem occupationAt_mul_occupationAt {x y : n} (hxy : x ≠ y) :
    occupationAt x * occupationAt y = 0 := by
  rw [occupationAt, occupationAt, Matrix.diagonal_mul_diagonal]
  have : (fun i => (Pi.single x 1 : n → ℂ) i * (Pi.single y 1 : n → ℂ) i) = 0 := by
    funext i
    by_cases h : i = x
    · subst h
      simp [hxy]
    · simp [h]
  rw [this]
  exact Matrix.diagonal_zero

/-- **The first-order rate**: the derivative at time `0` of the commutator of the evolved
occupation of `x` with the occupation of `y`. -/
def firstOrder (S : Matrix n n ℂ) (x y : n) : Matrix n n ℂ :=
  (occupationAt x * S - S * occupationAt x) * occupationAt y
    - occupationAt y * (occupationAt x * S - S * occupationAt x)

theorem firstOrder_eq (S : Matrix n n ℂ) {x y : n} (hxy : x ≠ y) :
    firstOrder S x y
      = occupationAt x * S * occupationAt y + occupationAt y * S * occupationAt x := by
  have h1 := occupationAt_mul_occupationAt hxy
  have h2 := occupationAt_mul_occupationAt (Ne.symm hxy)
  have e1 : S * occupationAt x * occupationAt y = 0 := by rw [Matrix.mul_assoc, h1, Matrix.mul_zero]
  have e2 : occupationAt y * (occupationAt x * S) = 0 := by
    rw [← Matrix.mul_assoc, h2, Matrix.zero_mul]
  rw [firstOrder, Matrix.sub_mul, Matrix.mul_sub, e1, e2, sub_zero, zero_sub, sub_neg_eq_add,
    Matrix.mul_assoc (occupationAt y)]

theorem firstOrder_apply (S : Matrix n n ℂ) {x y : n} (hxy : x ≠ y) (i j : n) :
    firstOrder S x y i j
      = (Pi.single x 1 : n → ℂ) i * S i j * (Pi.single y 1 : n → ℂ) j
        + (Pi.single y 1 : n → ℂ) i * S i j * (Pi.single x 1 : n → ℂ) j := by
  rw [firstOrder_eq S hxy]
  simp only [occupationAt, Matrix.add_apply, Matrix.mul_diagonal, Matrix.diagonal_mul]

/-- ★★★ **Two sites influence one another at first order exactly when the energy joins
them.** -/
theorem firstOrder_eq_zero_iff (S : Matrix n n ℂ) {x y : n} (hxy : x ≠ y) :
    firstOrder S x y = 0 ↔ S x y = 0 ∧ S y x = 0 := by
  constructor
  · intro h
    have a := congrFun (congrFun h x) y
    have b := congrFun (congrFun h y) x
    rw [firstOrder_apply S hxy] at a b
    simp [hxy, Ne.symm hxy] at a b
    exact ⟨a, b⟩
  · rintro ⟨h1, h2⟩
    ext i j
    rw [firstOrder_apply S hxy, Matrix.zero_apply]
    by_cases hi : i = x
    · subst hi
      by_cases hj : j = y
      · subst hj
        simp [h1, hxy]
      · simp [hj, hxy]
    · by_cases hi' : i = y
      · subst hi'
        by_cases hj : j = x
        · subst hj
          simp [h2, hi]
        · simp [hj, hi]
      · simp [hi, hi']

/-- The first-order rate is the derivative of the commutator at time `0`. -/
theorem hasDerivAt_commutator_occupationAt (S : Matrix n n ℂ) (x y : n) :
    HasDerivAt (fun t : ℝ => heisenbergFlow S t (occupationAt x) * occupationAt y
        - occupationAt y * heisenbergFlow S t (occupationAt x)) (firstOrder S x y) 0 := by
  have h := hasDerivAt_heisenbergFlow S (occupationAt x) 0
  rw [heisenbergFlow_zero] at h
  exact (h.mul_const (occupationAt y)).sub (h.const_mul (occupationAt y))

/-- ★★★ **An extra connection shows**, however far apart the two sites are without it. -/
theorem shortcut_detectable {S S' : Matrix n n ℂ} {x y : n} (hxy : x ≠ y)
    (hS : ¬ interactionAdj S x y ∧ ¬ interactionAdj S y x)
    (hS' : interactionAdj S' x y ∨ interactionAdj S' y x) :
    firstOrder S x y = 0 ∧ firstOrder S' x y ≠ 0 := by
  refine ⟨(firstOrder_eq_zero_iff S hxy).2 ⟨not_not.1 hS.1, not_not.1 hS.2⟩, fun h => ?_⟩
  obtain ⟨h1, h2⟩ := (firstOrder_eq_zero_iff S' hxy).1 h
  exact hS'.elim (fun e => e h1) (fun e => e h2)

end CSD.RecordLayer

end
