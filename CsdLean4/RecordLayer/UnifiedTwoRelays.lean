/-
Copyright (c) 2026 Zayn Blore. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zayn Blore
-/
module

public import CsdLean4.RecordLayer.UnifiedSharedGeometry

/-!
# Two events at one clock: which reading is of which event, and one boost for both

**Category:** 7-SigmaLayer (the record layer). BACKLOG #443 (obligations UO-27 and UO-30;
links L3 and L4 of the skeleton, `specs/unified-record-spacetime-plan.md` §9.1; criteria 4
and 5 of §9.6).

The second event of BACKLOG #443 is settled here by the geometry, at the author's
instruction of 2026-12-05. On the walled chain the messenger does not stop after its
return: it meets the far clock again. So the second event is a second meeting of the same
messenger with the same clock, in the same run. No carrier is added and no assumption. Both
events then lie on the rest clock's line through the meeting of the two clocks, and the
relations between the records are fixed by that:

* **Which reading is of which event (criterion 4).** A clock's count does not decrease
  along the flow, and it has advanced when a tick lies between two readings. So for readings
  of one clock with different counts, the order of the counts is the order of the events in
  the flow. The readings of two clocks are then matched by the rank of their counts, when
  the flow orders the two clocks' events alike. The assignment is a function of the counts.
* **One boost for both (criterion 5).** For two events at the rest clock's place, with
  times `T₁`, `T₂` there and radar pairs `p₁`, `p₂` on the moving clock, the two tests of
  `sharedChart_iff` are: the two radar velocities agree (`p₁ × p₂ = t₁ t₂ (u₂ − u₁)`), and
  `⟨p₁, p₂⟩ = T₁ T₂`, which three intervals give. If each radar velocity is within its error
  of one number, as UD-305 proves for the wall run's relay event, the first test holds
  within a stated error, and no velocity is compared with a supplied one.

## Declarations

* ★ `IsTickCount.mono`, `HasTicks.succ_of_passage`, ★ `IsTickCount.lt_of_passage`,
  ★★ `IsTickCount.lt_iff_of_ne` — the count of one clock orders its readings as the flow
  does;
* ★★★ `readings_order_iff` — **for any family of readings of one clock with different
  counts, the order of the counts is the order of the flow times**;
* ★★★ `readings_match_iff` — **two clocks whose events the flow orders alike: the rank of
  the count matches the readings of one with those of the other**;
* `radarCross_eq_velocity`, ★ `abs_radarCross_le_of_velocity`,
  ★ `abs_radarInner_sub_le_of_intervals` — the two tests in terms of read velocities and of
  intervals;
* ★★★ `two_relays_shared_boost` — **the boost that carries the first event at the rest
  clock's place carries the second within a stated error**.

## Honest scope

⚠️ **No run.** No theorem here is about the walled chain. That the messenger of UD-201
meets the far clock a second time inside a reading window, that the pointers of UA-18 (d)
hold a second reading (each reads the first open period of its gate), and the errors of a
second relay, whose packets have spread for longer, are all owed. Criteria 4 and 5 are not
met; the statements say what that run's records have to satisfy, and that it is enough.

⚠️ **Criterion 4 is answered for readings of one count.** `readings_order_iff` is about one
history and one pair of arcs: one pointer read at several flow times. The five readings of
UA-18 are on five pointers. A run with two relays read by one pointer of each clock is the
case covered. The counts must differ: two events with no tick between them are not told
apart, and nothing here bounds how close two events may be.

⚠️ **The matching across two clocks supposes that the flow orders their events alike.** For
a messenger that goes out and comes back it is the statement that a later relay returns
later. It is a hypothesis of `readings_match_iff`, not a consequence of the flow here.

⚠️ **`two_relays_shared_boost` keeps `⟨p₁, p₂⟩` against `T₁ T₂` as a hypothesis.** By
`abs_radarInner_sub_le_of_intervals` it follows from three interval comparisons: each
event's interval, which the Lorentz statement of that event gives, and the interval between
the two events, which is the moving clock's radar of the time between the two relays. The
third is not proved for any run.

⚠️ **`1 + 1`, a common origin, the limiting speed the literal `1`, the unit supplied**, as
UD-309.

No new assumption.

References: `specs/BACKLOG.md` #443, ~~#402~~, ~~#432~~; `specs/unified-record-spacetime-plan.md`
(UA-18 (d), UO-27, UO-28, UO-30, UD-201, UD-305, UD-309; §9.1, §9.6);
`RecordLayer/UnifiedSharedGeometry.lean` (`radarInner`, `radarCross`, `sharedChart_iff`,
`lorentzBoost_sub_le_of_records`); `RecordLayer/UnifiedRadarVelocity.lean`
(`radarVelocity`, `csd_operational_lorentz_velocity_read`);
`RecordLayer/UnifiedDiracClockTicks.lean` (`HasTicks`, `IsTickCount`,
`isTickCount_comp_orderIso`); `RecordLayer/UnifiedTwoCounts.lean`
(`IsTickCount.le_succ_of_no_passage`); `specs/future-work.md`.
-/

@[expose] public section

noncomputable section

namespace CSD.RecordLayer

/-! ### The count of one clock orders its readings -/

section Order

variable {X : Type*} {rest disp : Set X} {γ : ℝ → X}

/-- ★ **A count does not decrease along the flow.** -/
theorem IsTickCount.mono {s T : ℝ} {Ns NT : ℕ} (hsT : s ≤ T)
    (hs : IsTickCount rest disp γ s Ns) (hT : IsTickCount rest disp γ T NT) : Ns ≤ NT := by
  by_contra h
  rw [not_le] at h
  exact hT.2 ((hs.1.mono_time hsT).mono_count h)

/-- One more tick from a passage after the earlier time. -/
theorem HasTicks.succ_of_passage {s T : ℝ} {n : ℕ} (h : HasTicks rest disp γ s n) {a b : ℝ}
    (ha0 : 0 ≤ a) (ha : s < a) (hab : a < b) (hb : b ≤ T) (har : γ a ∈ rest)
    (hbd : γ b ∈ disp) : HasTicks rest disp γ T (n + 1) := by
  obtain ⟨α, β, h1, h2⟩ := h
  refine ⟨fun i => if i < n then α i else a, fun i => if i < n then β i else b,
    fun i _ => ?_, fun i hi => ?_⟩
  · by_cases hin : i < n
    · simp only [hin, ↓reduceIte]
      obtain ⟨p1, p2, p3, p4, p5⟩ := h1 i hin
      exact ⟨p1, p2, (p3.trans ha.le).trans (hab.le.trans hb), p4, p5⟩
    · simp only [hin, ↓reduceIte]
      exact ⟨ha0, hab, hb, har, hbd⟩
  · have hin : i < n := by omega
    by_cases hin' : i + 1 < n
    · simp only [hin, hin', ↓reduceIte]
      exact h2 i hin'
    · simp only [hin, hin', ↓reduceIte]
      exact lt_of_le_of_lt (h1 i hin).2.2.1 ha

/-- ★ **A tick between two readings advances the count.** -/
theorem IsTickCount.lt_of_passage {s T : ℝ} {Ns NT : ℕ} (hs : IsTickCount rest disp γ s Ns)
    (hT : IsTickCount rest disp γ T NT) {a b : ℝ} (ha0 : 0 ≤ a) (ha : s < a) (hab : a < b)
    (hb : b ≤ T) (har : γ a ∈ rest) (hbd : γ b ∈ disp) : Ns < NT := by
  by_contra h
  rw [not_lt] at h
  exact hT.2 ((hs.1.succ_of_passage ha0 ha hab hb har hbd).mono_count (by omega))

/-- ★★ **Two readings of one clock with different counts: the smaller count is the earlier
reading.** -/
theorem IsTickCount.lt_iff_of_ne {s₁ s₂ : ℝ} {N₁ N₂ : ℕ}
    (h₁ : IsTickCount rest disp γ s₁ N₁) (h₂ : IsTickCount rest disp γ s₂ N₂)
    (hne : N₁ ≠ N₂) : N₁ < N₂ ↔ s₁ < s₂ := by
  constructor
  · intro h
    by_contra hs
    exact absurd (IsTickCount.mono (not_lt.1 hs) h₂ h₁) (not_le.2 h)
  · intro h
    exact lt_of_le_of_ne (IsTickCount.mono h.le h₁ h₂) hne

/-- ★★★ **Which reading is of which event, from the counts.** A family of readings of one
clock, at the flow times `s i`, with counts `N i` that are all different. Then the order of
the counts is the order of the flow times: the reading with the `k`-th smallest count is the
reading of the `k`-th event. The flow times are not used to make the assignment. -/
theorem readings_order_iff {ι : Type*} (s : ι → ℝ) (N : ι → ℕ)
    (h : ∀ i, IsTickCount rest disp γ (s i) (N i)) (hN : Function.Injective N) (i j : ι) :
    N i < N j ↔ s i < s j := by
  by_cases hij : i = j
  · subst hij
    simp
  · exact IsTickCount.lt_iff_of_ne (h i) (h j) (hN.ne hij)

end Order

/-- ★★★ **Matching the readings of two clocks.** Two clocks, each with a family of readings
of the same events `i`: flow times `s i`, `s' i`, counts `N i`, `N' i`, all different on
each clock. If the flow orders the two clocks' readings alike (a later event at the first
is read later at the second), then the counts order them alike: the reading of the first
clock with the `k`-th smallest count and the reading of the second with the `k`-th smallest
count are of one event. -/
theorem readings_match_iff {X Y ι : Type*} {rest disp : Set X} {rest' disp' : Set Y}
    {γ : ℝ → X} {γ' : ℝ → Y} (s s' : ι → ℝ) (N N' : ι → ℕ)
    (h : ∀ i, IsTickCount rest disp γ (s i) (N i))
    (h' : ∀ i, IsTickCount rest' disp' γ' (s' i) (N' i)) (hN : Function.Injective N)
    (hN' : Function.Injective N') (hord : ∀ i j, s i < s j ↔ s' i < s' j) (i j : ι) :
    N i < N j ↔ N' i < N' j := by
  rw [readings_order_iff s N h hN, readings_order_iff s' N' h' hN', hord]

/-! ### The two tests, for events at the rest clock's place -/

/-- The cross product of two radar pairs is the difference of their velocities, times the
two times. -/
theorem radarCross_eq_velocity {p q : ℝ × ℝ} (hp : p.1 ≠ 0) (hq : q.1 ≠ 0) :
    radarCross p q = p.1 * q.1 * (radarVelocity q - radarVelocity p) := by
  simp only [radarCross, radarVelocity]
  field_simp

/-- ★ **Two radar velocities within their errors of one number: the first test, with its
error.** -/
theorem abs_radarCross_le_of_velocity {p q : ℝ × ℝ} {v ε ε' : ℝ} (hp : p.1 ≠ 0)
    (hq : q.1 ≠ 0) (h1 : |radarVelocity p - v| ≤ ε) (h2 : |radarVelocity q - v| ≤ ε') :
    |radarCross p q| ≤ |p.1| * |q.1| * (ε + ε') := by
  rw [radarCross_eq_velocity hp hq, abs_mul, abs_mul]
  refine mul_le_mul_of_nonneg_left ?_ (mul_nonneg (abs_nonneg _) (abs_nonneg _))
  have h3 := abs_sub_le (radarVelocity q) v (radarVelocity p)
  rw [abs_sub_comm v] at h3
  linarith only [h1, h2, h3]

/-- ★ **The second test from three intervals.** If the two charts' intervals of two events
and of their difference agree within `e₁`, `e₂`, `e₃`, the products agree within
`(e₁ + e₂ + e₃)/2`. -/
theorem abs_radarInner_sub_le_of_intervals {a b a' b' : ℝ × ℝ} {e₁ e₂ e₃ : ℝ}
    (h1 : |radarInterval a - radarInterval a'| ≤ e₁)
    (h2 : |radarInterval b - radarInterval b'| ≤ e₂)
    (h3 : |radarInterval (a - b) - radarInterval (a' - b')| ≤ e₃) :
    |radarInner a b - radarInner a' b'| ≤ (e₁ + e₂ + e₃) / 2 := by
  rw [radarInner_eq_intervals, radarInner_eq_intervals]
  obtain ⟨l1, u1⟩ := abs_le.1 h1
  obtain ⟨l2, u2⟩ := abs_le.1 h2
  obtain ⟨l3, u3⟩ := abs_le.1 h3
  rw [abs_le]
  constructor <;> linarith only [l1, u1, l2, u2, l3, u3]

/-- ★★★ **One boost for two events at the rest clock's place.** The rest clock's times of
the two events, from the meeting, are `T₁`, `T₂`; the moving clock's radar pairs are `p₁`,
`p₂`. If a boost by `v` carries `(T₁, 0)` within `η` of `p₁` (for the relay event of the
wall run: UD-305, with `v` the negative of the velocity read from `p₁`), `⟨p₁, p₂⟩` is
within `δ₁` of `T₁ T₂`, and `|p₁ × p₂| ≤ δ₂`, then the same boost carries `(T₂, 0)` to
`p₂` within the bound of `lorentzBoost_sub_le_of_records`. -/
theorem two_relays_shared_boost {v : ℝ} (hv : |v| < 1) {T₁ T₂ : ℝ} {p₁ p₂ : ℝ × ℝ}
    {η δ₁ δ₂ : ℝ} (hp : 0 < radarInterval p₁)
    (hr1 : |(lorentzBoost 1 v (T₁, 0)).1 - p₁.1| ≤ η)
    (hr2 : |(lorentzBoost 1 v (T₁, 0)).2 - p₁.2| ≤ η)
    (h1 : |T₁ * T₂ - radarInner p₁ p₂| ≤ δ₁) (h2 : |radarCross p₁ p₂| ≤ δ₂) :
    |(lorentzBoost 1 v (T₂, 0)).1 - p₂.1|
        ≤ (|p₁.1| * (δ₁ + η * (|(lorentzBoost 1 v (T₂, 0)).1| + |(lorentzBoost 1 v (T₂, 0)).2|))
            + |p₁.2| * (δ₂ + η * (|(lorentzBoost 1 v (T₂, 0)).2|
              + |(lorentzBoost 1 v (T₂, 0)).1|))) / radarInterval p₁
      ∧ |(lorentzBoost 1 v (T₂, 0)).2 - p₂.2|
        ≤ (|p₁.2| * (δ₁ + η * (|(lorentzBoost 1 v (T₂, 0)).1| + |(lorentzBoost 1 v (T₂, 0)).2|))
            + |p₁.1| * (δ₂ + η * (|(lorentzBoost 1 v (T₂, 0)).2|
              + |(lorentzBoost 1 v (T₂, 0)).1|))) / radarInterval p₁ := by
  refine lorentzBoost_sub_le_of_records hv hp hr1 hr2 ?_ ?_
  · have e : radarInner (T₁, 0) (T₂, 0) = T₁ * T₂ := by simp [radarInner]
    rw [e]
    exact h1
  · have e : radarCross (T₁, 0) (T₂, 0) = 0 := by simp [radarCross]
    rw [e, zero_sub, abs_neg]
    exact h2

end CSD.RecordLayer

end
