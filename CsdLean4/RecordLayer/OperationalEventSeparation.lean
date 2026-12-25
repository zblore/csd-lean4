/-
Copyright (c) 2026 Zayn Blore. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zayn Blore
-/
module

public import CsdLean4.RecordLayer.ProperTimeSeparation
public import CsdLean4.RecordLayer.HyperbolicNormModels

/-!
# The operational time separation: the largest reading among admissible clock histories

**Category:** 7-SigmaLayer (the record layer; the geometry half of records→spacetime).
BACKLOG #447 (RS9, tasks 1 to 4) and #446; `specs/unified-record-spacetime-plan.md`, UD-417.

A clock carried between two events reads a number. That number belongs to the route. This file
defines the separation of two events from all admissible routes and says which properties it has
by construction and which it takes from the clocks.

## What is proved

**Histories and the separation** (a commutative group of events, a set `F` of admissible
displacements, a reading `r a b` for a clock carried from `a` to `b`):

* `HistoryReading F r n a b x` — `x` is the sum of the readings of `n` legs from `a` to `b`, each
  leg's displacement in `F`; `HistoryReading.trans` (two histories sharing an event make one);
* `opSep F r a b` — the supremum of the readings of the histories from `a` to `b`;
  `ReadingsBounded`; `readingsBounded_of_dominated`;
* ★★ `HistoryReading.le_opSep`, `leg_le_opSep` — **one route's reading is at most the
  separation**;
* ★★★ `opSep_add_le` — **the reverse triangle inequality holds for the separation with no
  hypothesis on the clocks beyond boundedness**;
* `opSep_nonneg`, ★★ `opSep_translate`, ★★ `opSep_smul` — nonnegativity, translation invariance
  and positive homogeneity pass from the clocks to the separation;
* ★★★ `opSep_eq_leg_of_superadditive` — if the single-clock reading already obeys the reverse
  triangle inequality, the separation is the straight clock's reading;
* ★★★ `isEventSeparation_opSep` — the separation is an `IsEventSeparation`.

**Any number of legs, any velocities, finite resolution** (`τ` a hyperbolic norm on `F`):

* ★★★ `HistoryReading.le_of_near` — if each leg reads at most `τ` of its displacement plus `δ`,
  a history of `n` legs reads at most `τ` of the whole displacement plus `n δ`;
* ★★ `HistoryReading.le_straight` — if every reading is within `δ` of `τ`, a history of `n` legs
  reads at most the straight clock's reading plus `(n + 1) δ`;
* `opSep_ge_of_near`, `deficit_ge_first_corner`.

**The two model clocks.**

* ★★★ `opSep_properLeg` — with clocks that read proper time, the separation is the proper time
  of the displacement, in every dimension;
* ★★★ `bent_reading_lt` — two legs read strictly less than the straight clock unless one leg is
  a nonnegative multiple of the other;
* ★★ `historyReading_elapsed` — for clocks that read elapsed time every history between two
  events reads the same, so that reading cannot tell a route from the separation;
* ★★★ `opSep_properLeg_lorentzian` — the validation witness: the separation of proper-time
  clocks is an event separation whose square is the Minkowski form of the displacement.

## What this says and does not say

* A history here is a finite chain of uniformly carried clocks. A clock whose velocity varies
  continuously is not treated; the bound for `n` legs is uniform in the legs' directions and
  lengths but grows as `n δ` with the number of legs.
* Boundedness of the readings is a hypothesis of the general statements. It holds when the
  readings are dominated by a superadditive function (`readingsBounded_of_dominated`).
* Translation invariance and homogeneity are properties of the clocks' readings, taken as
  hypotheses. For the packet clocks of this library they hold within errors, on the legs the
  family theorems treat (`torus_family_triangle_placed_clocks`), not for all displacements.
* No random field of records is used anywhere (the author's decision of 2026-12-18 on L3 and L5
  of #446).

References: `specs/BACKLOG.md` #447, #446, #298;
`RecordLayer/ProperTimeSeparation.lean` (`IsEventSeparation`, `eventSeparation_lorentzian`,
`strictlyHyperbolic_properTime`), `RecordLayer/HyperbolicNormModels.lean`
(`elapsed_fails_only_strict`), `RecordLayer/ClockReadingTrianglePlacedClocks.lean`
(`torus_family_triangle_placed_clocks`), `RecordLayer/RecordLorentzianForm.lean`
(`opSep_lorentzian`); arXiv:2508.17052; `specs/future-work.md`.
-/

@[expose] public section

open RealInnerProductSpace

noncomputable section

namespace CSD.RecordLayer

/-! ### Admissible clock histories and their readings -/

section Histories

variable {V : Type*} [AddCommGroup V] {F : Set V} {r : V → V → ℝ}

/-- **`x` is the reading of an admissible clock history of `n` legs from the event `a` to the
event `b`.** A history is a finite chain of events; on each leg the displacement is in the cone
`F` and a clock carried along the leg reads `r` of its two ends; the reading of the history is the
sum of its legs' readings. -/
inductive HistoryReading (F : Set V) (r : V → V → ℝ) : ℕ → V → V → ℝ → Prop
  | leg {a b : V} (h : b - a ∈ F) : HistoryReading F r 1 a b (r a b)
  | cons {n : ℕ} {a b c : V} {x : ℝ} (h : b - a ∈ F) (hr : HistoryReading F r n b c x) :
      HistoryReading F r (n + 1) a c (r a b + x)

/-- Two histories that share an event make one history. -/
theorem HistoryReading.trans {n m : ℕ} {a b c : V} {x y : ℝ} (h1 : HistoryReading F r n a b x)
    (h2 : HistoryReading F r m b c y) : HistoryReading F r (n + m) a c (x + y) := by
  induction h1 with
  | leg h =>
    rw [add_comm 1 m]
    exact HistoryReading.cons h h2
  | @cons n a b c x h _ ih =>
    have e1 : n + 1 + m = n + m + 1 := by omega
    have e2 : r a b + x + y = r a b + (x + y) := by ring
    rw [e1, e2]
    exact HistoryReading.cons h (ih h2)

/-- The displacement of a history is in the cone. -/
theorem HistoryReading.sub_mem (hadd : ∀ {v w : V}, v ∈ F → w ∈ F → v + w ∈ F) {n : ℕ} {a b : V}
    {x : ℝ} (h : HistoryReading F r n a b x) : b - a ∈ F := by
  induction h with
  | leg h => exact h
  | @cons n a b c x h _ ih =>
    have e : c - a = (b - a) + (c - b) := by abel
    rw [e]
    exact hadd h ih

/-- A history has at least one leg. -/
theorem HistoryReading.pos {n : ℕ} {a b : V} {x : ℝ} (h : HistoryReading F r n a b x) :
    1 ≤ n := by
  cases h with
  | leg _ => exact le_rfl
  | cons _ _ => exact Nat.le_add_left 1 _

/-- **A reading dominated by a superadditive function.** If every leg's reading is at most `M`
of its ends, and `M` obeys the reverse triangle inequality on ordered triples, every history's
reading is at most `M` of its ends. -/
theorem HistoryReading.le_of_dominated (hadd : ∀ {v w : V}, v ∈ F → w ∈ F → v + w ∈ F)
    {M : V → V → ℝ} (hM : ∀ a b, b - a ∈ F → r a b ≤ M a b)
    (hsup : ∀ a b c, b - a ∈ F → c - b ∈ F → M a b + M b c ≤ M a c) {n : ℕ} {a b : V} {x : ℝ}
    (h : HistoryReading F r n a b x) : x ≤ M a b := by
  induction h with
  | leg h => exact hM _ _ h
  | @cons n a b c x h hr ih =>
    have h1 := hM a b h
    have h2 := hsup a b c h (hr.sub_mem hadd)
    linarith only [h1, h2, ih]

/-- **The operational time separation** of two events: the largest reading among the admissible
clock histories between them. -/
def opSep (F : Set V) (r : V → V → ℝ) (a b : V) : ℝ :=
  sSup {x | ∃ n, HistoryReading F r n a b x}

/-- The readings between two events are bounded above. -/
def ReadingsBounded (F : Set V) (r : V → V → ℝ) : Prop :=
  ∀ a b : V, BddAbove {x | ∃ n, HistoryReading F r n a b x}

/-- Readings dominated by a superadditive function are bounded. -/
theorem readingsBounded_of_dominated (hadd : ∀ {v w : V}, v ∈ F → w ∈ F → v + w ∈ F)
    {M : V → V → ℝ} (hM : ∀ a b, b - a ∈ F → r a b ≤ M a b)
    (hsup : ∀ a b c, b - a ∈ F → c - b ∈ F → M a b + M b c ≤ M a c) : ReadingsBounded F r :=
  fun a b => ⟨M a b, fun _ ⟨_, hx⟩ => hx.le_of_dominated hadd hM hsup⟩

/-- ★★ **A reading along one route is at most the separation.** -/
theorem HistoryReading.le_opSep (hbd : ReadingsBounded F r) {n : ℕ} {a b : V} {x : ℝ}
    (h : HistoryReading F r n a b x) : x ≤ opSep F r a b :=
  le_csSup (hbd a b) ⟨n, h⟩

/-- A single clock's reading is at most the separation. -/
theorem leg_le_opSep (hbd : ReadingsBounded F r) {a b : V} (h : b - a ∈ F) :
    r a b ≤ opSep F r a b :=
  (HistoryReading.leg h).le_opSep hbd

/-- ★★★ **The reverse triangle inequality holds for the operational separation, with no
hypothesis on the clocks**: a history from `a` to `b` followed by one from `b` to `c` is a
history from `a` to `c`. -/
theorem opSep_add_le (hbd : ReadingsBounded F r) {a b c : V} (hab : b - a ∈ F)
    (hbc : c - b ∈ F) : opSep F r a b + opSep F r b c ≤ opSep F r a c := by
  have key : ∀ x, (∃ n, HistoryReading F r n a b x) → ∀ y, (∃ m, HistoryReading F r m b c y) →
      x + y ≤ opSep F r a c := fun x ⟨_, hx⟩ y ⟨_, hy⟩ => (hx.trans hy).le_opSep hbd
  have h1 : ∀ x, (∃ n, HistoryReading F r n a b x) → opSep F r b c ≤ opSep F r a c - x :=
    fun x hx => csSup_le ⟨_, 1, HistoryReading.leg hbc⟩ fun y hy => by
      linarith only [key x hx y hy]
  have h2 : opSep F r a b ≤ opSep F r a c - opSep F r b c :=
    csSup_le ⟨_, 1, HistoryReading.leg hab⟩ fun x hx => by linarith only [h1 x hx]
  linarith only [h2]

/-- **Nonnegative clocks give a nonnegative separation.** -/
theorem opSep_nonneg (hbd : ReadingsBounded F r) (hr0 : ∀ a b, b - a ∈ F → 0 ≤ r a b) {a b : V}
    (h : b - a ∈ F) : 0 ≤ opSep F r a b :=
  (hr0 a b h).trans (leg_le_opSep hbd h)

/-- A history moved by a displacement, for clocks that read the same after the move. -/
theorem HistoryReading.translate (ht : ∀ w a b, r (a + w) (b + w) = r a b) (w : V) {n : ℕ}
    {a b : V} {x : ℝ} (h : HistoryReading F r n a b x) :
    HistoryReading F r n (a + w) (b + w) x := by
  induction h with
  | @leg a b h =>
    have e : (b + w) - (a + w) = b - a := by abel
    have := HistoryReading.leg (F := F) (r := r) (a := a + w) (b := b + w) (by rw [e]; exact h)
    rwa [ht] at this
  | @cons n a b c x h _ ih =>
    have e : (b + w) - (a + w) = b - a := by abel
    have := HistoryReading.cons (F := F) (r := r) (a := a + w) (b := b + w)
      (by rw [e]; exact h) ih
    rwa [ht] at this

/-- ★★ **Translation invariance in the homogeneous regime.** If every clock reads the same when
its two events are moved by the same displacement, so does the operational separation. -/
theorem opSep_translate (ht : ∀ w a b, r (a + w) (b + w) = r a b) (w a b : V) :
    opSep F r (a + w) (b + w) = opSep F r a b := by
  unfold opSep
  congr 1
  ext x
  constructor
  · rintro ⟨n, h⟩
    have := h.translate ht (-w)
    rw [add_neg_cancel_right, add_neg_cancel_right] at this
    exact ⟨n, this⟩
  · rintro ⟨n, h⟩
    exact ⟨n, h.translate ht w⟩

/-- ★★★ **The straight clock is the longest exactly when the clocks obey the reverse triangle
inequality.** If the single-clock reading is superadditive on ordered triples, the operational
separation of two events is the reading of the one clock carried straight between them. -/
theorem opSep_eq_leg_of_superadditive (hadd : ∀ {v w : V}, v ∈ F → w ∈ F → v + w ∈ F)
    (hsup : ∀ a b c, b - a ∈ F → c - b ∈ F → r a b + r b c ≤ r a c) {a b : V} (h : b - a ∈ F) :
    opSep F r a b = r a b :=
  le_antisymm
    (csSup_le ⟨_, 1, HistoryReading.leg h⟩ fun _ ⟨_, hx⟩ =>
      hx.le_of_dominated hadd (fun _ _ _ => le_rfl) hsup)
    (leg_le_opSep (readingsBounded_of_dominated hadd (fun _ _ _ => le_rfl) hsup) h)

variable [Module ℝ V]

/-- A history scaled by `c ≥ 0`, for clocks whose readings scale. -/
theorem HistoryReading.smul (hsm : ∀ {c : ℝ} {v : V}, 0 ≤ c → v ∈ F → c • v ∈ F)
    (hs : ∀ c : ℝ, 0 ≤ c → ∀ a b, r (c • a) (c • b) = c * r a b) {c : ℝ} (hc : 0 ≤ c) {n : ℕ}
    {a b : V} {x : ℝ} (h : HistoryReading F r n a b x) :
    HistoryReading F r n (c • a) (c • b) (c * x) := by
  induction h with
  | @leg a b h =>
    have := HistoryReading.leg (F := F) (r := r) (a := c • a) (b := c • b)
      (by rw [← smul_sub]; exact hsm hc h)
    rwa [hs c hc] at this
  | @cons n a b c' x h _ ih =>
    have := HistoryReading.cons (F := F) (r := r) (a := c • a) (b := c • b)
      (by rw [← smul_sub]; exact hsm hc h) ih
    rwa [hs c hc, ← mul_add] at this

/-- ★★ **Positive homogeneity.** If every clock's reading scales with its two events, so does the
operational separation. -/
theorem opSep_smul (hsm : ∀ {c : ℝ} {v : V}, 0 ≤ c → v ∈ F → c • v ∈ F)
    (hs : ∀ c : ℝ, 0 ≤ c → ∀ a b, r (c • a) (c • b) = c * r a b) {c : ℝ} (hc : 0 < c) (a b : V) :
    opSep F r (c • a) (c • b) = c * opSep F r a b := by
  unfold opSep
  rw [← smul_eq_mul, ← Real.sSup_smul_of_nonneg hc.le]
  congr 1
  ext x
  rw [Set.mem_smul_set]
  constructor
  · rintro ⟨n, h⟩
    have := h.smul hsm hs (c := c⁻¹) (inv_nonneg.2 hc.le)
    rw [inv_smul_smul₀ hc.ne', inv_smul_smul₀ hc.ne'] at this
    exact ⟨c⁻¹ * x, ⟨n, this⟩, by rw [smul_eq_mul, mul_inv_cancel_left₀ hc.ne']⟩
  · rintro ⟨y, ⟨n, h⟩, rfl⟩
    exact ⟨n, h.smul hsm hs hc.le⟩

/-- ★★★ **The operational separation is an event separation.** On a cone `F`, for clocks whose
readings are nonnegative, bounded between any two events, unchanged by translation and scaling
with the events: the largest reading among admissible histories is nonnegative, translation
invariant, superadditive and positively homogeneous. The reverse triangle inequality is by
construction; the other three are inherited from the clocks. -/
theorem isEventSeparation_opSep (hF0 : (0 : V) ∈ F)
    (hadd : ∀ {v w : V}, v ∈ F → w ∈ F → v + w ∈ F)
    (hsm : ∀ {c : ℝ} {v : V}, 0 ≤ c → v ∈ F → c • v ∈ F) (hbd : ReadingsBounded F r)
    (hr0 : ∀ a b, b - a ∈ F → 0 ≤ r a b) (ht : ∀ w a b, r (a + w) (b + w) = r a b)
    (hs : ∀ c : ℝ, 0 ≤ c → ∀ a b, r (c • a) (c • b) = c * r a b) :
    IsEventSeparation F (opSep F r) where
  zero_mem := hF0
  add_mem := hadd
  smul_mem := hsm
  nonneg := fun h => opSep_nonneg hbd hr0 h
  translate := fun a e₁ e₂ => opSep_translate ht a e₁ e₂
  add_le := fun h1 h2 => opSep_add_le hbd h1 h2
  scale := fun {c v} hc _ => by
    rcases eq_or_lt_of_le hc with h0 | h0
    · rw [← h0, zero_smul, zero_mul]
      have h2 := opSep_smul (F := F) hsm hs (c := 2) (by norm_num) (0 : V) 0
      rw [smul_zero] at h2
      linarith only [h2]
    · have h2 := opSep_smul (F := F) hsm hs h0 (0 : V) v
      rw [smul_zero] at h2
      exact h2

end Histories

/-! ### Histories at finite resolution -/

section Resolution

variable {V : Type*} [AddCommGroup V] [Module ℝ V] {F : Set V} {r : V → V → ℝ} {τ : V → ℝ}

/-- ★★★ **Any admissible history against the straight separation, at finite resolution.** Let
`τ` be a hyperbolic norm on `F` and let every leg's reading be at most `τ` of its displacement
plus `δ`. Then a history of `n` legs reads at most `τ` of its whole displacement plus `n δ`,
whatever the legs' directions and lengths. With three events this is the three-clock
inequality; here the legs are any finite number and their velocities need not be equal. -/
theorem HistoryReading.le_of_near (h : IsHyperbolicNorm F τ) {δ : ℝ}
    (hδ : ∀ a b, b - a ∈ F → r a b ≤ τ (b - a) + δ) {n : ℕ} {a b : V} {x : ℝ}
    (hx : HistoryReading F r n a b x) : x ≤ τ (b - a) + n * δ := by
  induction hx with
  | leg hl =>
    have := hδ _ _ hl
    simpa using this
  | @cons n a b c x hl hr ih =>
    have h1 := hδ a b hl
    have h2 := h.add_le hl (hr.sub_mem h.add_mem)
    have e : (b - a) + (c - b) = c - a := by abel
    rw [e] at h2
    push_cast
    linarith only [h1, h2, ih]

/-- ★★ **The clock that stays reads at least any history's reading less `(n + 1) δ`.** If
every clock's reading is within `δ` of `τ` of its displacement, a history of `n` legs from `a`
to `c` reads at most the straight clock's reading plus `(n + 1) δ`. -/
theorem HistoryReading.le_straight (h : IsHyperbolicNorm F τ) {δ : ℝ}
    (hδ : ∀ a b, b - a ∈ F → |r a b - τ (b - a)| ≤ δ) {n : ℕ} {a c : V} {x : ℝ}
    (hx : HistoryReading F r n a c x) : x ≤ r a c + (n + 1) * δ := by
  have h1 := hx.le_of_near h (fun a b hab => by linarith only [(abs_le.1 (hδ a b hab)).2])
  have h2 := (abs_le.1 (hδ a c (hx.sub_mem h.add_mem))).1
  linarith only [h1, h2]

omit [Module ℝ V] in
/-- ★★ **The reverse triangle inequality of the operational separation at finite resolution.**
If every clock's reading is within `δ` of a hyperbolic norm `τ` of its displacement, the
operational separation is at least `τ − δ`, and a history of `n` legs reads at most `τ + n δ`. -/
theorem opSep_ge_of_near (hbd : ReadingsBounded F r) {δ : ℝ}
    (hδ : ∀ a b, b - a ∈ F → |r a b - τ (b - a)| ≤ δ) {a b : V} (hab : b - a ∈ F) :
    τ (b - a) - δ ≤ opSep F r a b :=
  le_trans (by linarith only [(abs_le.1 (hδ a b hab)).1]) (leg_le_opSep hbd hab)

/-- **The deficit of a bent route is at least the deficit of its first corner.** For a
hyperbolic norm, `τ (u + v + w) − τ u − τ v − τ w ≥ τ (u + v) − τ u − τ v`. -/
theorem deficit_ge_first_corner (h : IsHyperbolicNorm F τ) {u v w : V} (hu : u ∈ F) (hv : v ∈ F)
    (hw : w ∈ F) : τ (u + v) - τ u - τ v ≤ τ (u + v + w) - τ u - τ v - τ w := by
  have := h.add_le (h.add_mem hu hv) hw
  linarith only [this]

end Resolution

/-! ### The two model clocks: proper time and elapsed time -/

section Models

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- Proper time scales with its displacement, inside and outside the cone. -/
theorem properTime_smul_of_nonneg {c : ℝ} (hc : 0 ≤ c) (v : ℝ × E) :
    properTime (c • v) = c * properTime v := by
  have e : minkowskiSqD (c • v) = c ^ 2 * minkowskiSqD v := by
    rw [minkowskiSqD_eq, minkowskiSqD_eq]
    show (c * v.1) ^ 2 - ‖c • v.2‖ ^ 2 = _
    rw [norm_smul, Real.norm_of_nonneg hc]
    ring
  unfold properTime
  rw [e, Real.sqrt_mul (sq_nonneg c), Real.sqrt_sq hc]

/-- The reading of a clock carried uniformly between two events: the proper time of the
displacement. -/
def properLeg (a b : ℝ × E) : ℝ := properTime (b - a)

/-- ★★★ **With carried clocks that read proper time, the operational separation is the proper
time of the displacement**, in every dimension: the clock carried straight reads the most. -/
theorem opSep_properLeg {a b : ℝ × E} (h : b - a ∈ futureCone) :
    opSep futureCone properLeg a b = properTime (b - a) :=
  opSep_eq_leg_of_superadditive add_mem_futureCone
    (fun a b c hab hbc => by
      have := isHyperbolicNorm_properTime.add_le hab hbc
      have e : (b - a) + (c - b) = c - a := by abel
      rw [e] at this
      exact this) h

/-- ★★★ **A bent route reads strictly less, unless it is straight.** Two legs in the future
cone: the sum of the two carried clocks' readings equals the proper time of the whole
displacement only if one leg is a nonnegative multiple of the other. -/
theorem bent_reading_lt {v w : ℝ × E} (hv : v ∈ futureCone) (hw : w ∈ futureCone)
    (hne : ¬ ∃ c : ℝ, 0 ≤ c ∧ (v = c • w ∨ w = c • v)) :
    properTime v + properTime w < properTime (v + w) :=
  lt_of_le_of_ne (isHyperbolicNorm_properTime.add_le hv hw)
    fun heq => hne (strictlyHyperbolic_properTime hv hw heq.symm)

omit [InnerProductSpace ℝ E] in
/-- ★★ **Elapsed time does not tell routes apart.** For clocks that read the elapsed time of a
leg, every admissible history between two events reads the same. The record order's own
distance is of this kind (`elapsed_fails_only_strict`); the distinction between one route's
reading and the separation is invisible to it. -/
theorem historyReading_elapsed {n : ℕ} {a b : ℝ × E} {x : ℝ}
    (h : HistoryReading futureCone (fun a b : ℝ × E => (b - a).1) n a b x) : x = (b - a).1 := by
  induction h with
  | leg _ => rfl
  | @cons n a b c x _ _ ih =>
    rw [ih]
    show (b - a).1 + (c - b).1 = (c - a).1
    simp only [Prod.fst_sub]
    ring

/-- ★★★ **The operational separation of carried clocks is Lorentzian** (the validation
witness). With clocks that read proper time, the operational separation of `ℝ × E` is an event
separation whose square is the Minkowski form of the displacement. -/
theorem opSep_properLeg_lorentzian :
    IsEventSeparation (futureCone (E := E)) (opSep futureCone properLeg)
      ∧ ∀ a b : ℝ × E, b - a ∈ futureCone →
        opSep futureCone properLeg a b ^ 2 = minkowskiForm (b - a) (b - a) := by
  refine ⟨isEventSeparation_opSep isHyperbolicNorm_properTime.zero_mem add_mem_futureCone
    isHyperbolicNorm_properTime.smul_mem
    (readingsBounded_of_dominated add_mem_futureCone (fun _ _ _ => le_rfl)
      (fun a b c hab hbc => by
        have := isHyperbolicNorm_properTime.add_le hab hbc
        have e : (b - a) + (c - b) = c - a := by abel
        rw [e] at this
        exact this))
    (fun _ _ _ => properTime_nonneg _)
    (fun w a b => by
      show properTime (b + w - (a + w)) = properTime (b - a)
      rw [add_sub_add_right_eq_sub])
    (fun c hc a b => by
      show properTime (c • b - c • a) = c * properTime (b - a)
      rw [← smul_sub]
      by_cases hab : b - a ∈ futureCone
      · exact isHyperbolicNorm_properTime.map_smul hc hab
      · exact properTime_smul_of_nonneg hc (b - a)), fun a b h => ?_⟩
  rw [opSep_properLeg h, properTime_sq h, minkowskiSqD_eq_form]

end Models

end CSD.RecordLayer

end
