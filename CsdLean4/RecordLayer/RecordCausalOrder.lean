/-
Copyright (c) 2026 Zayn Blore. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zayn Blore
-/
module

public import CsdLean4.RecordLayer.RecordEventDependence

/-!
# The order of recorded events, and why it has no cycles

**Category:** 7-SigmaLayer (the record layer). BACKLOG #447, RS7 ("Causally generated event
networks"), task 10, for any dynamics with a tick readout. No new assumption.

`RecordLayer/RecordEventDependence.lean` has the relation "pointer `j` is held by pointer `i` on
the starts `S`": while `i` has not displayed, `j` rests. Here the order of the events is derived
from it. No time order is put in: the hypothesis speaks of one run and says where `j` is while
`i` waits. The one further hypothesis is about the readout, not the flow: a resting state is
not a limit of displaying states (`Separated`).

* `firstDisplay` — the infimum of the flow times `u ≥ 0` at which pointer `i` displays;
* `Separated` — for every pointer, the resting set does not meet the closure of the displaying
  set;
* ★★★ `HeldBy.exists_lt_firstDisplay` — **if `j` ever displays, `i` displays at a time strictly
  before the first display of `j`**;
* ★★ `HeldBy.firstDisplay_lt` — so the first display of `i` is strictly before that of `j`;
* ★★★ `HeldBy.never_of_self` — **a pointer held by itself never displays**: a closed loop of
  such couplings does not fire from any start of `S`;
* `Feeds` — `j` is held by `i` on `S`, and `j` does display from some start of `S`;
* ★ `Feeds.trans`, ★★ `transGen_feeds`, ★★★ `not_transGen_feeds_self` — **the relation has no
  cycles**, of any length;
* ★ `isStrictOrder_feeds` — it is a strict partial order on the pointers.

## Exact scope

* **What is derived is the order of first displays in the flow time of the one run.** The flow
  time is the parameter of the trajectory in Σ. No coordinate time of a spacetime is used, and
  nothing is said about clocks reading these times.
* **`Separated` is needed.** Without it a pointer could rest at the infimum of its displaying
  times. For the arcs of the corpus (`readyArc 2`, `displayArc`) it holds
  (`RecordLayer/CausalRecordNetwork.lean`).
* **A cycle is excluded for events that occur.** A loop of held couplings can be written into an
  energy; the theorem says that none of its pointers ever displays from `S`.
* **Nothing here bounds the gap** between the two first displays; for the instance see
  `fullStart_firstDisplay_gaps` in `RecordLayer/CausalRecordNetworkRun.lean`.

References: `specs/BACKLOG.md` #447 (RS7); `specs/unified-record-spacetime-plan.md` (UO-27: "that
a later encounter is read later at the other clock, from the flow");
`RecordLayer/RecordEventDependence.lean` (`TickReadout.HeldBy`, `TickReadout.HeldBy.trans`);
`RecordLayer/CausalRecordNetwork.lean` (the instance); `specs/future-work.md`.
-/

@[expose] public section

noncomputable section

open CSD.SigmaLayer Set
open scoped Topology

namespace CSD.RecordLayer

namespace TickReadout

variable {X : Type*} [TopologicalSpace X] [MeasurableSpace X]
  {D : ConstraintDynamics X} {ι : Type*} (A : TickReadout D ι)

/-- **The first display of pointer `i`** in the run from `z`: the infimum of the flow times
`u ≥ 0` at which it displays. -/
def firstDisplay (i : ι) (z : X) : ℝ := sInf {u | 0 ≤ u ∧ D.flow u z ∈ A.disp i}

/-- **The readout is separated**: no resting state is a limit of displaying states. -/
def Separated : Prop := ∀ i, Disjoint (A.rest i) (closure (A.disp i))

variable {A}

/-- ★★★ **If `j` ever displays, `i` displays strictly before the first display of `j`.** -/
theorem HeldBy.exists_lt_firstDisplay {S : Set X} {i j : ι} (h : A.HeldBy S i j)
    (hsep : A.Separated) {z : X} (hz : z ∈ S) (hj : ∃ t, 0 ≤ t ∧ D.flow t z ∈ A.disp j) :
    ∃ u, 0 ≤ u ∧ D.flow u z ∈ A.disp i ∧ u < A.firstDisplay j z := by
  obtain ⟨t₀, ht₀, hd₀⟩ := hj
  have hne : {u | 0 ≤ u ∧ D.flow u z ∈ A.disp j}.Nonempty := ⟨t₀, ht₀, hd₀⟩
  have hbdd : BddBelow {u | 0 ≤ u ∧ D.flow u z ∈ A.disp j} := ⟨0, fun _ hu => hu.1⟩
  have hτ0 : 0 ≤ A.firstDisplay j z := le_csInf hne fun _ hu => hu.1
  by_contra hcon
  have hrest : D.flow (A.firstDisplay j z) z ∈ A.rest j :=
    h z hz _ hτ0 fun u h0 hu hi => hcon ⟨u, h0, hi, hu⟩
  have hcont : Continuous fun u : ℝ => D.flow u z :=
    A.continuous_flow.comp (continuous_id.prodMk continuous_const)
  have hopen : IsOpen {u : ℝ | D.flow u z ∈ (closure (A.disp j))ᶜ} :=
    isClosed_closure.isOpen_compl.preimage hcont
  have hmem : A.firstDisplay j z ∈ {u : ℝ | D.flow u z ∈ (closure (A.disp j))ᶜ} :=
    Set.disjoint_left.1 (hsep j) hrest
  obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.1 hopen _ hmem
  obtain ⟨u, ⟨hu0, hud⟩, hlt⟩ := exists_lt_of_csInf_lt hne
    (show sInf {u | 0 ≤ u ∧ D.flow u z ∈ A.disp j} < A.firstDisplay j z + ε from
      lt_add_of_pos_right _ hε)
  have hge : A.firstDisplay j z ≤ u := csInf_le hbdd ⟨hu0, hud⟩
  have hin : u ∈ Metric.ball (A.firstDisplay j z) ε := by
    rw [Metric.mem_ball, Real.dist_eq, abs_of_nonneg (sub_nonneg.2 hge)]
    linarith
  exact hball hin (subset_closure hud)

/-- ★★ **The first display of `i` is strictly before the first display of `j`**, in every run
from `S` in which `j` displays. -/
theorem HeldBy.firstDisplay_lt {S : Set X} {i j : ι} (h : A.HeldBy S i j) (hsep : A.Separated)
    {z : X} (hz : z ∈ S) (hj : ∃ t, 0 ≤ t ∧ D.flow t z ∈ A.disp j) :
    A.firstDisplay i z < A.firstDisplay j z := by
  obtain ⟨u, h0, hi, hlt⟩ := h.exists_lt_firstDisplay hsep hz hj
  have hle : A.firstDisplay i z ≤ u :=
    csInf_le (s := {u | 0 ≤ u ∧ D.flow u z ∈ A.disp i}) ⟨0, fun _ hu => hu.1⟩ ⟨h0, hi⟩
  exact hle.trans_lt hlt

/-- ★★★ **A pointer held by itself never displays.** -/
theorem HeldBy.never_of_self {S : Set X} {i : ι} (h : A.HeldBy S i i) (hsep : A.Separated)
    {z : X} (hz : z ∈ S) {t : ℝ} (ht : 0 ≤ t) : D.flow t z ∉ A.disp i := fun hd =>
  lt_irrefl _ (h.firstDisplay_lt hsep hz ⟨t, ht, hd⟩)

variable (A) in
/-- **`i` feeds `j` on the starts `S`**: `j` is held by `i`, and `j` displays from some start
of `S`. -/
def Feeds (S : Set X) (i j : ι) : Prop :=
  A.HeldBy S i j ∧ ∃ z ∈ S, ∃ t, 0 ≤ t ∧ D.flow t z ∈ A.disp j

theorem Feeds.trans {S : Set X} {i j k : ι} (hij : A.Feeds S i j) (hjk : A.Feeds S j k) :
    A.Feeds S i k := ⟨hij.1.trans hjk.1, hjk.2⟩

/-- ★★ A chain of feeds is a feed. -/
theorem transGen_feeds {S : Set X} {i j : ι} (h : Relation.TransGen (A.Feeds S) i j) :
    A.Feeds S i j := by
  induction h with
  | single h => exact h
  | tail _ h ih => exact ih.trans h

/-- ★★★ **No cycles**: no chain of feeds returns to its first pointer. -/
theorem not_transGen_feeds_self (hsep : A.Separated) (S : Set X) (i : ι) :
    ¬ Relation.TransGen (A.Feeds S) i i := fun h => by
  obtain ⟨hh, z, hz, t, ht, hd⟩ := transGen_feeds h
  exact hh.never_of_self hsep hz ht hd

/-- ★ **A strict partial order on the pointers.** -/
theorem isStrictOrder_feeds (hsep : A.Separated) (S : Set X) : IsStrictOrder ι (A.Feeds S) where
  irrefl i h := not_transGen_feeds_self hsep S i (Relation.TransGen.single h)
  trans _ _ _ := Feeds.trans

end TickReadout

end CSD.RecordLayer

end
