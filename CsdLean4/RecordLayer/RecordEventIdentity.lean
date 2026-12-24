/-
Copyright (c) 2026 Zayn Blore. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zayn Blore
-/
module

public import CsdLean4.RecordLayer.InternalObserver

/-!
# Which record belongs to which event, from the records

**Category:** 7-SigmaLayer (the record layer). BACKLOG #447, RS8 ("Operational reconstruction of
coordinates"), task 2; obligation UO-27 and criterion 4 of §9.6 at the level of records. No
assumption of the plan is used: this module has no arena.

Two observers hold logs over their own labels, `L : ι → RadarRecord` and
`L' : ι' → RadarRecord`. Nothing tells them which of their labels name one event. What relates
the two logs, when they are logs of the same events, is a map of the two counts of each
record: the outgoing count is multiplied by `a > 0` and shifted, the incoming count by `b > 0`
and shifted (`nullMap`). `RecordLayer/RecordCoordinateReconstruction.lean` shows that this is
the form a change of inertial observer takes, and finds `a`, `b` from records. Here only the
signs of `a` and `b` are used.

* `nullMap`, `LogsRelated` — the logs are related through a matching `σ : ι ≃ ι'`;
* `emitRank` — the number of an observer's records whose outgoing count is smaller;
* ★★ `LogsRelated.emitRank_eq` — **the matching keeps the rank**;
* ★★★ `LogsRelated.apply_eq_iff` — **event identity from records**: if no two events share an
  outgoing count, then `σ i = j` exactly when the two ranks agree. The matching is a function
  of the two logs;
* ★★ `LogsRelated.matching_unique` — any two matchings, for any two positive scalings, are
  equal;
* ★★ `not_unique_of_equal_records` — **where it fails**: two labels with the same record can
  be exchanged, so identity is not recoverable for them;
* ★ `lt_iff_of_near` — **with errors**: counts read within `δ` of counts that are more than
  `2δ` apart are in the same order, so the ranks are the same;
* `keyRank`, `nullRank`, `MonoRelated`, ★★★ `MonoRelated.apply_eq_iff` — **identity for any two
  observers, inertial or not, and for events that share an outgoing count**: each count of one
  is a strictly increasing function of the same count of the other, and the matching keeps the
  rank of (outgoing, incoming);
* ★★ `MonoRelated.interval_pos_iff` — the causal character of a pair of events is the same for
  both;
* ★★★ `LogsRelated.apply_eq_iff_of_near` — **identity for logs read with errors**: the matching
  is that of the ranks of the read counts, when the counts are more than twice the error
  apart.

## Exact scope

* **With errors the order used is that of the outgoing counts**, which must be more than twice
  the error apart. Without errors, events with equal outgoing counts are separated by the
  incoming counts (`nullRank`).
* **`a > 0` and `b > 0` are hypotheses**: the two observers order their own counts along the
  same direction of flow time and agree on which detector is forward. An observer with the
  detectors exchanged has the two counts exchanged.
* **Nothing is said about encounters of a flow.** That a record is the record of an encounter
  is what an arena proves; here a record is given.

References: `specs/BACKLOG.md` #447 (RS8), #443; `specs/unified-record-spacetime-plan.md` (UO-27,
§9.6 criterion 4); `RecordLayer/InternalObserver.lean` (`RadarRecord`, `ObserverLog`);
`RecordLayer/UnifiedTwoRelays.lean` (`readings_order_iff`, `readings_match_iff`, the same idea
for two clocks whose events the flow orders alike); 
`RecordLayer/RecordCoordinateReconstruction.lean`; `specs/future-work.md`.
-/

@[expose] public section

noncomputable section

namespace CSD.RecordLayer

/-- The map of the two counts of a record under a change of observer. -/
def nullMap (a b c d : ℝ) (n : ℝ × ℝ) : ℝ × ℝ := (a * n.1 + c, b * n.2 + d)

/-- **The two logs are logs of the same events**, matched by `σ`, with the scalings `a`, `b`
and the shifts `c`, `d`. -/
def LogsRelated {ι ι' : Type*} (a b c d : ℝ) (L : ObserverLog ι) (L' : ObserverLog ι')
    (σ : ι ≃ ι') : Prop :=
  ∀ i, (L' (σ i)).null = nullMap a b c d (L i).null

/-- **The rank of a record in its log**: the number of records with a smaller outgoing
count. -/
def emitRank {ι : Type*} [Fintype ι] (L : ObserverLog ι) (i : ι) : ℕ := by
  classical
  exact (Finset.univ.filter fun k => (L k).null.1 < (L i).null.1).card

section Identity

variable {ι ι' : Type*} [Fintype ι] [Fintype ι'] {a b c d : ℝ} {L : ObserverLog ι}
  {L' : ObserverLog ι'} {σ : ι ≃ ι'}

omit [Fintype ι] [Fintype ι'] in
theorem LogsRelated.lt_iff (h : LogsRelated a b c d L L' σ) (ha : 0 < a) (i k : ι) :
    (L' (σ k)).null.1 < (L' (σ i)).null.1 ↔ (L k).null.1 < (L i).null.1 := by
  rw [h k, h i]
  show a * (L k).null.1 + c < a * (L i).null.1 + c ↔ _
  constructor
  · intro hlt
    by_contra hc
    have := mul_le_mul_of_nonneg_left (not_lt.1 hc) ha.le
    linarith
  · intro hlt
    have := mul_lt_mul_of_pos_left hlt ha
    linarith

/-- ★★ **The matching keeps the rank.** -/
theorem LogsRelated.emitRank_eq (h : LogsRelated a b c d L L' σ) (ha : 0 < a) (i : ι) :
    emitRank L' (σ i) = emitRank L i := by
  classical
  unfold emitRank
  refine (Finset.card_bij (fun k _ => σ k) (fun k hk => ?_) (fun k _ k' _ e => σ.injective e)
    (fun j hj => ⟨σ.symm j, ?_, by simp⟩)).symm
  · rw [Finset.mem_filter] at hk ⊢
    exact ⟨Finset.mem_univ _, (h.lt_iff ha i k).2 hk.2⟩
  · rw [Finset.mem_filter] at hj ⊢
    refine ⟨Finset.mem_univ _, (h.lt_iff ha i (σ.symm j)).1 ?_⟩
    rw [Equiv.apply_symm_apply]
    exact hj.2

/-- A record with a smaller outgoing count has a smaller rank. -/
theorem emitRank_lt_of_lt {i j : ι} (hlt : (L i).null.1 < (L j).null.1) :
    emitRank L i < emitRank L j := by
  classical
  unfold emitRank
  refine Finset.card_lt_card ⟨fun k hk => ?_, fun hsub => ?_⟩
  · rw [Finset.mem_filter] at hk ⊢
    exact ⟨Finset.mem_univ _, hk.2.trans hlt⟩
  · have hi : i ∈ Finset.univ.filter fun k => (L k).null.1 < (L j).null.1 :=
      Finset.mem_filter.2 ⟨Finset.mem_univ _, hlt⟩
    exact lt_irrefl _ (Finset.mem_filter.1 (hsub hi)).2

/-- With distinct outgoing counts the rank determines the label. -/
theorem emitRank_injective (hinj : Function.Injective fun i => (L i).null.1) :
    Function.Injective (emitRank L) := fun i j hij => by
  by_contra hne
  rcases lt_or_gt_of_ne (fun e => hne (hinj e)) with hlt | hlt
  · exact absurd hij (emitRank_lt_of_lt hlt).ne
  · exact absurd hij (emitRank_lt_of_lt hlt).ne'

/-- ★★★ **Event identity from records.** If no two events share an outgoing count, the
matching sends `i` to the one label of the other log with the same rank. -/
theorem LogsRelated.apply_eq_iff (h : LogsRelated a b c d L L' σ) (ha : 0 < a)
    (hinj : Function.Injective fun i => (L i).null.1) (i : ι) (j : ι') :
    σ i = j ↔ emitRank L' j = emitRank L i := by
  have hinj' : Function.Injective fun j => (L' j).null.1 := fun j₁ j₂ e => by
    have e' : (L' (σ (σ.symm j₁))).null.1 = (L' (σ (σ.symm j₂))).null.1 := by
      simpa using e
    rw [h (σ.symm j₁), h (σ.symm j₂)] at e'
    have e'' : a * (L (σ.symm j₁)).null.1 + c = a * (L (σ.symm j₂)).null.1 + c := e'
    have e3 : (L (σ.symm j₁)).null.1 = (L (σ.symm j₂)).null.1 :=
      mul_left_cancel₀ ha.ne' (by linarith)
    exact σ.symm.injective (hinj e3)
  constructor
  · rintro rfl
    exact h.emitRank_eq ha i
  · intro hr
    exact emitRank_injective hinj' ((h.emitRank_eq ha i).trans hr.symm)

/-- ★★ **The matching is unique**: any two matchings of the two logs, for any positive
scalings of the outgoing count, are equal. -/
theorem LogsRelated.matching_unique {a₂ b₂ c₂ d₂ : ℝ} {σ₂ : ι ≃ ι'}
    (h : LogsRelated a b c d L L' σ) (h₂ : LogsRelated a₂ b₂ c₂ d₂ L L' σ₂) (ha : 0 < a)
    (ha₂ : 0 < a₂) (hinj : Function.Injective fun i => (L i).null.1) : σ = σ₂ :=
  Equiv.ext fun i => (h.apply_eq_iff ha hinj i (σ₂ i)).2 (h₂.emitRank_eq ha₂ i)

omit [Fintype ι] [Fintype ι'] in
/-- ★★ **Where identity is not recoverable**: two labels with the same record can be
exchanged. -/
theorem not_unique_of_equal_records [DecidableEq ι] (h : LogsRelated a b c d L L' σ)
    {i₁ i₂ : ι} (he : L i₁ = L i₂) :
    LogsRelated a b c d L L' ((Equiv.swap i₁ i₂).trans σ) := fun i => by
  show (L' (σ (Equiv.swap i₁ i₂ i))).null = _
  rw [h (Equiv.swap i₁ i₂ i)]
  by_cases h1 : i = i₁
  · rw [h1, Equiv.swap_apply_left, he]
  · by_cases h2 : i = i₂
    · rw [h2, Equiv.swap_apply_right, he]
    · rw [Equiv.swap_apply_of_ne_of_ne h1 h2]

end Identity

/-- ★ **The order survives errors smaller than half the gap.** -/
theorem lt_iff_of_near {u v u' v' δ : ℝ} (hu : |u' - u| ≤ δ) (hv : |v' - v| ≤ δ)
    (hsep : 2 * δ < |u - v|) : u' < v' ↔ u < v := by
  have a1 := abs_le.1 hu
  have a2 := abs_le.1 hv
  rcases lt_or_ge u v with h | h
  · rw [abs_of_neg (by linarith)] at hsep
    exact ⟨fun _ => h, fun _ => by linarith⟩
  · rw [abs_of_nonneg (by linarith)] at hsep
    exact ⟨fun h' => by linarith, fun h' => absurd h' (not_lt.2 h)⟩

/-! ### The rank for any key; events that share an outgoing count; observers that are not
inertial; logs read with errors -/

/-- The rank of a label for a key with values in a linear order. -/
def keyRank {ι α : Type*} [Fintype ι] [LinearOrder α] (key : ι → α) (i : ι) : ℕ := by
  classical
  exact (Finset.univ.filter fun k => key k < key i).card

section KeyRank

variable {ι ι' α β : Type*} [Fintype ι] [Fintype ι'] [LinearOrder α] [LinearOrder β]

theorem keyRank_lt_of_lt {key : ι → α} {i j : ι} (hlt : key i < key j) :
    keyRank key i < keyRank key j := by
  classical
  unfold keyRank
  refine Finset.card_lt_card ⟨fun k hk => ?_, fun hsub => ?_⟩
  · rw [Finset.mem_filter] at hk ⊢
    exact ⟨Finset.mem_univ _, hk.2.trans hlt⟩
  · have hi : i ∈ Finset.univ.filter fun k => key k < key j :=
      Finset.mem_filter.2 ⟨Finset.mem_univ _, hlt⟩
    exact lt_irrefl _ (Finset.mem_filter.1 (hsub hi)).2

theorem keyRank_injective {key : ι → α} (hinj : Function.Injective key) :
    Function.Injective (keyRank key) := fun i j hij => by
  by_contra hne
  rcases lt_or_gt_of_ne (fun e => hne (hinj e)) with hlt | hlt
  · exact absurd hij (keyRank_lt_of_lt hlt).ne
  · exact absurd hij (keyRank_lt_of_lt hlt).ne'

/-- A matching that keeps the order of the keys keeps the rank. -/
theorem keyRank_apply_eq {key : ι → α} {key' : ι' → β} (σ : ι ≃ ι')
    (h : ∀ i k, key' (σ k) < key' (σ i) ↔ key k < key i) (i : ι) :
    keyRank key' (σ i) = keyRank key i := by
  classical
  unfold keyRank
  refine (Finset.card_bij (fun k _ => σ k) (fun k hk => ?_) (fun k _ k' _ e => σ.injective e)
    (fun j hj => ⟨σ.symm j, ?_, by simp⟩)).symm
  · rw [Finset.mem_filter] at hk ⊢
    exact ⟨Finset.mem_univ _, (h i k).2 hk.2⟩
  · rw [Finset.mem_filter] at hj ⊢
    refine ⟨Finset.mem_univ _, (h i (σ.symm j)).1 ?_⟩
    rw [Equiv.apply_symm_apply]
    exact hj.2

omit [Fintype ι'] [LinearOrder β] in
/-- Two keys with the same order give the same rank. -/
theorem keyRank_congr {key₁ key₂ : ι → α} (h : ∀ i k, key₁ k < key₁ i ↔ key₂ k < key₂ i)
    (i : ι) : keyRank key₁ i = keyRank key₂ i := by
  classical
  unfold keyRank
  exact congrArg Finset.card (Finset.filter_congr fun k _ => h i k)

/-- The matching is fixed by the ranks, for any keys whose order it keeps. -/
theorem apply_eq_iff_keyRank {key : ι → α} {key' : ι' → β} (σ : ι ≃ ι')
    (h : ∀ i k, key' (σ k) < key' (σ i) ↔ key k < key i) (hinj' : Function.Injective key')
    (i : ι) (j : ι') : σ i = j ↔ keyRank key' j = keyRank key i := by
  constructor
  · rintro rfl
    exact keyRank_apply_eq σ h i
  · intro hr
    exact keyRank_injective hinj' ((keyRank_apply_eq σ h i).trans hr.symm)

end KeyRank

/-- **The two logs are logs of the same events for observers that need not be inertial**: each
count of the second is an increasing function of the same count of the first. -/
def MonoRelated {ι ι' : Type*} (φ ψ : ℝ → ℝ) (L : ObserverLog ι) (L' : ObserverLog ι')
    (σ : ι ≃ ι') : Prop :=
  ∀ i, (L' (σ i)).null = (φ (L i).null.1, ψ (L i).null.2)

/-- The rank of a record by its outgoing count and then its incoming count. -/
def nullRank {ι : Type*} [Fintype ι] (L : ObserverLog ι) (i : ι) : ℕ :=
  keyRank (fun k => toLex (L k).null) i

section Mono

variable {ι ι' : Type*} [Fintype ι] [Fintype ι'] {φ ψ : ℝ → ℝ} {L : ObserverLog ι}
  {L' : ObserverLog ι'} {σ : ι ≃ ι'}

omit [Fintype ι] [Fintype ι'] in
theorem LogsRelated.monoRelated {a b c d : ℝ} (h : LogsRelated a b c d L L' σ) :
    MonoRelated (fun u => a * u + c) (fun w => b * w + d) L L' σ := h

/-- ★★★ **Event identity for any two observers, inertial or not, and for events that share an
outgoing count.** If each count of the second observer is a strictly increasing function of
the same count of the first, and no two events have the same pair of counts, the matching
sends `i` to the one label with the same rank of (outgoing, incoming). -/
theorem MonoRelated.apply_eq_iff (h : MonoRelated φ ψ L L' σ) (hφ : StrictMono φ)
    (hψ : StrictMono ψ) (hinj : Function.Injective fun i => (L i).null) (i : ι) (j : ι') :
    σ i = j ↔ nullRank L' j = nullRank L i := by
  have hord : ∀ i k, toLex (L' (σ k)).null < toLex (L' (σ i)).null
      ↔ toLex (L k).null < toLex (L i).null := fun i k => by
    rw [h k, h i, Prod.Lex.toLex_lt_toLex, Prod.Lex.toLex_lt_toLex]
    simp only [hφ.lt_iff_lt, hψ.lt_iff_lt, hφ.injective.eq_iff]
  have hinj' : Function.Injective fun j => toLex (L' j).null := fun j₁ j₂ e => by
    have e' : (L' (σ (σ.symm j₁))).null = (L' (σ (σ.symm j₂))).null := by
      simpa using e
    rw [h (σ.symm j₁), h (σ.symm j₂), Prod.mk.injEq] at e'
    have e3 : (L (σ.symm j₁)).null = (L (σ.symm j₂)).null :=
      Prod.ext (hφ.injective e'.1) (hψ.injective e'.2)
    exact σ.symm.injective (hinj e3)
  exact apply_eq_iff_keyRank σ hord hinj' i j

omit [Fintype ι] [Fintype ι'] in
/-- ★★ **The causal character of a pair of events is the same for both observers**, inertial or
not: the product of the differences of the two counts has the same sign. -/
theorem MonoRelated.interval_pos_iff (h : MonoRelated φ ψ L L' σ) (hφ : StrictMono φ)
    (hψ : StrictMono ψ) (i k : ι) :
    0 < ((L' (σ k)).null.1 - (L' (σ i)).null.1) * ((L' (σ k)).null.2 - (L' (σ i)).null.2)
      ↔ 0 < ((L k).null.1 - (L i).null.1) * ((L k).null.2 - (L i).null.2) := by
  rw [h k, h i]
  simp only [mul_pos_iff, sub_pos, sub_neg, hφ.lt_iff_lt, hψ.lt_iff_lt]

end Mono

/-- ★★★ **Event identity for logs read with errors.** The true logs are related with positive
scales. The first observer reads its outgoing counts within `δ` and they are more than `2δ`
apart; the second reads within `δ'` and its are more than `2δ'` apart. Then the matching is
the matching of the ranks of the **read** counts. -/
theorem LogsRelated.apply_eq_iff_of_near {ι ι' : Type*} [Fintype ι] [Fintype ι'] {a b c d : ℝ}
    {L M : ObserverLog ι} {L' M' : ObserverLog ι'} {σ : ι ≃ ι'} {δ δ' : ℝ}
    (h : LogsRelated a b c d L L' σ) (ha : 0 < a)
    (hM : ∀ i, |(M i).null.1 - (L i).null.1| ≤ δ)
    (hsep : ∀ i k, i ≠ k → 2 * δ < |(L k).null.1 - (L i).null.1|)
    (hM' : ∀ j, |(M' j).null.1 - (L' j).null.1| ≤ δ')
    (hsep' : ∀ j l, j ≠ l → 2 * δ' < |(L' l).null.1 - (L' j).null.1|) (i : ι) (j : ι') :
    σ i = j ↔ emitRank M' j = emitRank M i := by
  have hδ : 0 ≤ δ := (abs_nonneg _).trans (hM i)
  have hinj : Function.Injective fun i => (L i).null.1 := fun i k e => by
    by_contra hne
    have := hsep i k hne
    rw [show (L k).null.1 - (L i).null.1 = 0 from sub_eq_zero.2 e.symm, abs_zero] at this
    linarith
  have r1 : ∀ i, emitRank M i = emitRank L i := fun i =>
    keyRank_congr (fun i k => by
      by_cases hik : i = k
      · rw [hik]
        simp
      · exact lt_iff_of_near (hM k) (hM i) (hsep i k hik)) i
  have r2 : ∀ j, emitRank M' j = emitRank L' j := fun j =>
    keyRank_congr (fun j l => by
      by_cases hjl : j = l
      · rw [hjl]
        simp
      · exact lt_iff_of_near (hM' l) (hM' j) (hsep' j l hjl)) j
  rw [r1, r2]
  exact h.apply_eq_iff ha hinj i j

end CSD.RecordLayer

end
