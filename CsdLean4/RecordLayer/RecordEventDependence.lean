/-
Copyright (c) 2026 Zayn Blore. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zayn Blore
-/
module

public import CsdLean4.RecordLayer.DistinguishableArrival

/-!
# Dependence between recorded events, from what the flow does

**Category:** 7-SigmaLayer (the record layer). BACKLOG #447, RS7 ("Causally generated event
networks"), tasks 7, 8, 9 and 11, for any dynamics with a tick readout. No new assumption.

An event here is "pointer `i` has displayed by the flow time `t`" in the run from a start `z`.
The relation between two pointers is a property of the flow on a set `S` of starts:

> **`j` is held by `i` on `S`**: from every start of `S`, at every time `t ≥ 0`, if pointer `i`
> has not displayed at any time before `t`, then pointer `j` rests at `t`.

It is a statement about one run at a time, with no second run and no time order in it. It is
what a coupling through a window of `i`'s angle gives (`RecordLayer/CausalRecordNetwork.lean`
proves it there from the energy). From it:

* `Displayed`, `Displayed.mono`, `HeldBy`, `HeldBy.mono`;
* ★★ `HeldBy.exists_earlier` — **if `j` displays at `t` then `i` displayed strictly before
  `t`**;
* ★ `HeldBy.displayed`, ★★ `HeldBy.removal` — **a start from which `i` has not displayed by `t`
  is a start from which `j` has not** (task 7);
* ★★★ `HeldBy.trans` — **the relation is transitive** (task 9): no further hypothesis is
  needed, because "held" already says that `j` rests while it waits;
* `DependsOn`, ★★ `DependsOn.counterfactual`, ★★ `DependsOn.trans` — **operational dependence**
  (task 8): `j` is held by `i` on `S`, some start of `S` has `j` displayed by `t`, and some
  start of `S` has `i` not displayed by `t`. Then there are two starts of `S`, one with both
  events and one with neither;
* `Unrelated`, `Unrelated.symm`, ★★ `Unrelated.not_heldBy` — **unrelated events** (task 11):
  all four combinations of the two events occur among the starts of `S`. Then neither is held
  by the other;
* ★ `displayed_of_count_succ`, ★ `not_displayed_of_count_zero`, ★ `displayed_iff_not_count_zero`
  — the events in terms of the recorded counts.

## Exact scope

* **`HeldBy` is a hypothesis here.** Nothing in this module produces it. It is proved for the
  network of `RecordLayer/CausalRecordNetwork.lean` from the form of the energy.
* **Dependence is relative to the set `S` of starts.** A larger `S` can break it: a start with
  the carrier already at the detector displays `j` without `i`. `HeldBy.mono` goes to smaller
  sets only.
* **`DependsOn` has one direction because `HeldBy` has.** Two starts, one with both events and
  one with neither, do not give a direction, and none is claimed from them.
* **The flow time is the parameter of the one trajectory in Σ.** It is not a coordinate time
  of a spacetime, and no such time is used.

References: `specs/BACKLOG.md` #447 (RS7); `specs/unified-record-spacetime-plan.md` (UO-26,
UO-27); `RecordLayer/UnifiedRecordHistoryBridge.lean` (`TickReadout`,
`TickReadout.mem_event_startFact`); `RecordLayer/UnifiedDiracClockTicks.lean` (`HasTicks`,
`IsTickCount`); `RecordLayer/PhysicalRecordArchitecture.lean` (`RecordApparatus.Requires`, the
same idea for facts); `RecordLayer/RecordCausalOrder.lean` (the order);
`RecordLayer/CausalRecordNetwork.lean` (the instance); `specs/future-work.md`.
-/

@[expose] public section

noncomputable section

open CSD.SigmaLayer Set

namespace CSD.RecordLayer

namespace TickReadout

variable {X : Type*} [TopologicalSpace X] [MeasurableSpace X]
  {D : ConstraintDynamics X} {ι : Type*} (A : TickReadout D ι)

/-- **Pointer `i` has displayed by the flow time `t`** in the run from `z`. -/
def Displayed (i : ι) (z : X) (t : ℝ) : Prop :=
  ∃ u, 0 ≤ u ∧ u ≤ t ∧ D.flow u z ∈ A.disp i

variable {A} in
theorem Displayed.mono {i : ι} {z : X} {t t' : ℝ} (h : A.Displayed i z t) (htt : t ≤ t') :
    A.Displayed i z t' := by
  obtain ⟨u, h0, hu, hd⟩ := h
  exact ⟨u, h0, hu.trans htt, hd⟩

/-- **Pointer `j` is held by pointer `i` on the starts `S`**: while `i` has not displayed, `j`
rests. -/
def HeldBy (S : Set X) (i j : ι) : Prop :=
  ∀ z ∈ S, ∀ t, 0 ≤ t → (∀ u, 0 ≤ u → u < t → D.flow u z ∉ A.disp i) → D.flow t z ∈ A.rest j

variable {A}

theorem HeldBy.mono {S S' : Set X} {i j : ι} (h : A.HeldBy S i j) (hS : S' ⊆ S) :
    A.HeldBy S' i j := fun z hz => h z (hS hz)

/-- ★★ **If `j` displays at `t`, then `i` displayed strictly before `t`.** -/
theorem HeldBy.exists_earlier {S : Set X} {i j : ι} (h : A.HeldBy S i j) {z : X} (hz : z ∈ S)
    {t : ℝ} (ht : 0 ≤ t) (hd : D.flow t z ∈ A.disp j) :
    ∃ u, 0 ≤ u ∧ u < t ∧ D.flow u z ∈ A.disp i := by
  by_contra hne
  have hrest := h z hz t ht fun u h0 hu hi => hne ⟨u, h0, hu, hi⟩
  exact Set.disjoint_left.1 (A.disjoint j) hrest hd

/-- ★ If `j` has displayed by `t`, so has `i`. -/
theorem HeldBy.displayed {S : Set X} {i j : ι} (h : A.HeldBy S i j) {z : X} (hz : z ∈ S)
    {t : ℝ} (hj : A.Displayed j z t) : A.Displayed i z t := by
  obtain ⟨u, h0, hu, hd⟩ := hj
  obtain ⟨v, hv0, hvu, hvi⟩ := h.exists_earlier hz h0 hd
  exact ⟨v, hv0, hvu.le.trans hu, hvi⟩

/-- ★★ **Remove `i` and `j` goes too**: a start of `S` from which `i` has not displayed by `t`
is one from which `j` has not. -/
theorem HeldBy.removal {S : Set X} {i j : ι} (h : A.HeldBy S i j) {z : X} (hz : z ∈ S)
    {t : ℝ} (hi : ¬ A.Displayed i z t) : ¬ A.Displayed j z t :=
  fun hj => hi (h.displayed hz hj)

/-- ★★★ **Held is transitive.** -/
theorem HeldBy.trans {S : Set X} {i j k : ι} (hij : A.HeldBy S i j) (hjk : A.HeldBy S j k) :
    A.HeldBy S i k := fun z hz t ht hi =>
  hjk z hz t ht fun u h0 hu hd =>
    Set.disjoint_left.1 (A.disjoint j)
      (hij z hz u h0 fun v hv0 hvu => hi v hv0 (hvu.trans hu)) hd

variable (A) in
/-- **Operational dependence of `j` on `i`, on the starts `S`, by the time `t`**: `j` is held by
`i`; from some start of `S` pointer `j` has displayed by `t`; from some start of `S` pointer
`i` has not. -/
def DependsOn (S : Set X) (i j : ι) (t : ℝ) : Prop :=
  A.HeldBy S i j ∧ (∃ z ∈ S, A.Displayed j z t) ∧ ∃ z ∈ S, ¬ A.Displayed i z t

/-- ★★ **The counterfactual pair**: a start of `S` with both events and a start of `S` with
neither. -/
theorem DependsOn.counterfactual {S : Set X} {i j : ι} {t : ℝ} (h : A.DependsOn S i j t) :
    ∃ z ∈ S, ∃ z' ∈ S, A.Displayed i z t ∧ A.Displayed j z t
      ∧ ¬ A.Displayed i z' t ∧ ¬ A.Displayed j z' t := by
  obtain ⟨hh, ⟨z, hz, hj⟩, z', hz', hi⟩ := h
  exact ⟨z, hz, z', hz', hh.displayed hz hj, hj, hi, hh.removal hz' hi⟩

/-- ★★ **Dependence is transitive.** -/
theorem DependsOn.trans {S : Set X} {i j k : ι} {t : ℝ} (hij : A.DependsOn S i j t)
    (hjk : A.DependsOn S j k t) : A.DependsOn S i k t :=
  ⟨hij.1.trans hjk.1, hjk.2.1, hij.2.2⟩

variable (A) in
/-- **Unrelated events on the starts `S`, by the time `t`**: each of the four combinations of
"`i` has displayed" and "`j` has displayed" holds from some start of `S`. -/
def Unrelated (S : Set X) (i j : ι) (t : ℝ) : Prop :=
  (∃ z ∈ S, A.Displayed i z t ∧ A.Displayed j z t)
    ∧ (∃ z ∈ S, A.Displayed i z t ∧ ¬ A.Displayed j z t)
    ∧ (∃ z ∈ S, ¬ A.Displayed i z t ∧ A.Displayed j z t)
    ∧ ∃ z ∈ S, ¬ A.Displayed i z t ∧ ¬ A.Displayed j z t

theorem Unrelated.symm {S : Set X} {i j : ι} {t : ℝ} (h : A.Unrelated S i j t) :
    A.Unrelated S j i t := by
  obtain ⟨⟨a, ha, h1, h2⟩, ⟨b, hb, h3, h4⟩, ⟨c, hc, h5, h6⟩, d, hd, h7, h8⟩ := h
  exact ⟨⟨a, ha, h2, h1⟩, ⟨c, hc, h6, h5⟩, ⟨b, hb, h4, h3⟩, d, hd, h8, h7⟩

/-- ★★ **Unrelated events are not held by one another.** -/
theorem Unrelated.not_heldBy {S : Set X} {i j : ι} {t : ℝ} (h : A.Unrelated S i j t) :
    ¬ A.HeldBy S i j ∧ ¬ A.HeldBy S j i := by
  obtain ⟨-, ⟨b, hb, h3, h4⟩, ⟨c, hc, h5, h6⟩, -⟩ := h
  exact ⟨fun hh => h5 (hh.displayed hc h6), fun hh => h4 (hh.displayed hb h3)⟩

/-! ### The events in terms of the recorded counts -/

section Counts

variable [OpensMeasurableSpace X]

variable (A) in
/-- ★ A recorded count of at least one is a display. -/
theorem displayed_of_count_succ (i : ι) {z : X} {t : ℝ} {N : ℕ}
    (h : z ∈ A.semantics.event (startFact i t (N + 1))) : A.Displayed i z t := by
  obtain ⟨⟨a, b, hab, -⟩, -⟩ := (A.mem_event_startFact i t (N + 1) z).1 h
  obtain ⟨h0, hlt, hb, -, hd⟩ := hab 0 (Nat.succ_pos N)
  exact ⟨b 0, h0.trans hlt.le, hb, hd⟩

variable (A) in
/-- ★ From a start at rest, a recorded count of zero is no display. -/
theorem not_displayed_of_count_zero (i : ι) {z : X} (hz : z ∈ A.rest i) {t : ℝ}
    (h : z ∈ A.semantics.event (startFact i t 0)) : ¬ A.Displayed i z t := by
  rintro ⟨u, h0, hu, hd⟩
  have hne : u ≠ 0 := fun e => by
    rw [e, D.flow_zero] at hd
    exact Set.disjoint_left.1 (A.disjoint i) hz hd
  refine ((A.mem_event_startFact i t 0 z).1 h).2 ⟨fun _ => 0, fun _ => u, fun k _ => ?_,
    fun k hk => absurd hk (by omega)⟩
  refine ⟨le_rfl, lt_of_le_of_ne h0 (Ne.symm hne), hu, ?_, hd⟩
  show D.flow 0 z ∈ A.rest i
  rw [D.flow_zero]
  exact hz

variable (A) in
/-- ★ From a start at rest with a recorded count `N` at `t`: the pointer has displayed by `t`
exactly when `N ≠ 0`. -/
theorem displayed_iff_not_count_zero (i : ι) {z : X} (hz : z ∈ A.rest i) {t : ℝ} {N : ℕ}
    (h : z ∈ A.semantics.event (startFact i t N)) : A.Displayed i z t ↔ N ≠ 0 := by
  constructor
  · rintro hd rfl
    exact A.not_displayed_of_count_zero i hz h hd
  · intro hN
    obtain ⟨M, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hN
    exact A.displayed_of_count_succ i h

end Counts

end TickReadout

end CSD.RecordLayer

end
