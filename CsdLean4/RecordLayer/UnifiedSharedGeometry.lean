/-
Copyright (c) 2026 Zayn Blore. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zayn Blore
-/
module

public import CsdLean4.RecordLayer.UnifiedRadarVelocity

/-!
# One transformation on several events: the shared geometry, from the top

**Category:** 7-SigmaLayer (the record layer). BACKLOG #443 (obligation UO-30, a shared
operational geometry; link L4 of the skeleton, `specs/unified-record-spacetime-plan.md` §9.1;
criterion 5 of §9.6).

`csd_operational_lorentz_from_records` (UD-201) and its form with the velocity read
(UD-305) compare two observers' coordinates of **one** event. With one event the velocity
is fixed by the event and nothing is left to test it. UO-30 asks for one transformation on
more events than fix it. No arena of the corpus has a second event that both observers
read, and this file builds none. It states, with no arena, what the two observers' radar
coordinates of further events have to satisfy, and proves that this is enough: the method
of `UnifiedRadarSkeleton.lean` (BACKLOG ~~#402~~), applied to L4.

The setting is `1 + 1` with the limiting speed `1`, and both charts take their origin at
one common event (in the wall run, the meeting of the two clocks). A chart is a pair
(time, place), as `restEvent` and `movingEvent` are.

* **Two products.** `radarInner p q = p₁ q₁ − p₂ q₂` and `radarCross p q = p₁ q₂ − p₂ q₁`.
  The first is fixed by three intervals, `(I(p) + I(q) − I(p − q))/2`. The second is fixed
  by the first and the intervals up to its sign, `⟨p, q⟩² − (p × q)² = I(p) I(q)`; its sign
  says on which side of `p`'s line `q` lies.
* **One event fixes the boost.** For a reference event with the same positive interval in
  both charts and the same sign of time, the boost by `−(a × a')/⟨a, a'⟩` carries `a` to
  `a'`. For `a = (T, 0)` this velocity is `−x'/t'`, that of UD-305.
* **Every other event tests it, with two numbers.** That boost carries `b` to `b'` exactly
  when the two products of `b` with the reference event are the same in both charts. In
  intervals: the interval of `b`, its interval from the reference event, and one sign.
* **With errors.** If the boost carries the reference event within `η` and the products
  agree within `δ₁`, `δ₂`, the boost carries `b` to `b'` within an explicit bound, linear in
  `η`, `δ₁`, `δ₂` and divided by the reference event's interval.

## Declarations

* `radarInner`, `radarCross`, `radarInner_self`, `radarInner_eq_intervals`,
  `radarInner_sq_sub_radarCross_sq`, `radarInterval_mul_fst`, `radarInterval_mul_snd`,
  ★ `eq_of_radarInner_radarCross` — a pair is fixed by its two products with one event of
  non-zero interval;
* `lorentzBoost_sub`, ★ `lorentzBoost_radarInner`, ★ `lorentzBoost_radarCross`,
  `radarInterval_lorentzBoost_sub` — a boost keeps both products and every interval between
  two events;
* `radarInner_pos`, `lorentzBoost_neg_div`, `sharedVelocity`, `abs_sharedVelocity_lt_one`,
  ★★ `lorentzBoost_sharedVelocity_reference`, `sharedVelocity_own_place` — the boost that one
  event fixes;
* ★★★ `lorentzBoost_sharedVelocity_eq` — **the boost fixed by the reference event carries
  every event whose two products with it agree in the two charts**;
* ★★ `lorentzBoost_sharedVelocity_eq_of_intervals` — the same from two intervals and a sign;
* ★★★ `sharedChart_iff` — **for any family of events: one boost on all of them, if and only
  if the products with the reference event agree**; ★ `sharedChart_intervals` — then every
  interval between two events of the family is the same in both charts;
* `abs_mul_sub_mul_le`, ★★ `abs_sub_le_of_radarInner_radarCross`,
  ★★★ `lorentzBoost_sub_le_of_records` — **the statement with errors**.

## Honest scope

⚠️ **No arena and no second event.** Every statement here is about pairs of real numbers.
The wall run supplies the reference event (the relay event, UD-201 and UD-305) and nothing
else: it has one messenger and one relay. A run with a second event that both observers
read is owed, and with it UO-27 (which readings belong to that event). Nothing of UO-30 is
met by this file; it has its first Lean statement.

⚠️ **The hypotheses on the further events are the test, not a derivation.** That the two
products agree in the two charts is what a run has to deliver. In the exact form it is
equivalent to the conclusion (`sharedChart_iff`), so the theorem is a characterisation: of
the two equations an event gives, both are tests once one event has fixed the boost. The
count of UO-30 in `1 + 1` with a common origin: one parameter, two equations an event.

⚠️ **A common origin is supposed.** Both charts subtract their readings at one event. A
transformation with a translation (three parameters in `1 + 1`) is not treated; nor are
two groups whose members do not meet.

⚠️ **The sign of `radarCross` is the charts' orientation.** Intervals alone fix an event up
to the reflection in the reference event's line. `lorentzBoost_sharedVelocity_eq_of_intervals`
takes the sign as a hypothesis: that the two observers place the event on the same side.
Whether a run's records hold that sign is not addressed.

⚠️ **The error form takes the errors of the products, not of the intervals.** Near
`radarCross = 0` the passage from intervals to the cross product is a square root and is
not stable; no bound through it is proved. The reference event's interval divides the
bound, so an event near the light cone of the origin is a poor reference.

⚠️ **`1 + 1`, the limiting speed the literal `1`** (UO-32), the unit of both clocks supplied
(UO-28). For `d ≥ 2` the corresponding statement is `trilateration_chart_boostD`, which is
kinematic.

No new assumption.

References: `specs/BACKLOG.md` #443, ~~#402~~, ~~#432~~; `specs/unified-record-spacetime-plan.md`
(UO-27, UO-28, UO-30, UO-32, UD-201, UD-202, UD-305; §9.1, L4; §9.6);
`RecordLayer/UnifiedRadarGeometry.lean` (`restEvent`, `movingEvent`, `radarInterval`,
`lorentzBoost_interval`, `csd_operational_lorentz_from_records`);
`RecordLayer/UnifiedRadarVelocity.lean` (`radarVelocity`, `boost_radarVelocity_sub_le`,
`csd_operational_lorentz_velocity_read`); `RecordLayer/GalileanTransformation.lean`
(`lorentzBoost`); `RecordLayer/UnifiedRadarSkeleton.lean` (`radar_lorentz_of_histories`);
`RecordLayer/LorentzKinematics.lean` (`minkowskiInner`, `trilateration_chart_boostD`);
`specs/future-work.md`.
-/

@[expose] public section

noncomputable section

namespace CSD.RecordLayer

/-! ### Two products of radar pairs -/

/-- **The product of two radar pairs** (time, place) with the limiting speed `1`:
`p₁ q₁ − p₂ q₂`. -/
def radarInner (p q : ℝ × ℝ) : ℝ := p.1 * q.1 - p.2 * q.2

/-- **The cross product of two radar pairs**: `p₁ q₂ − p₂ q₁`. Its sign says on which side
of the line of `p` the pair `q` lies. -/
def radarCross (p q : ℝ × ℝ) : ℝ := p.1 * q.2 - p.2 * q.1

/-- The product of a pair with itself is its interval. -/
theorem radarInner_self (p : ℝ × ℝ) : radarInner p p = radarInterval p := by
  simp only [radarInner, radarInterval]
  ring

/-- **The product from three intervals**: `⟨p, q⟩ = (I(p) + I(q) − I(p − q))/2`. -/
theorem radarInner_eq_intervals (p q : ℝ × ℝ) :
    radarInner p q = (radarInterval p + radarInterval q - radarInterval (p - q)) / 2 := by
  simp only [radarInner, radarInterval, Prod.fst_sub, Prod.snd_sub]
  ring

/-- **The cross product up to its sign, from intervals**: `⟨p, q⟩² − (p × q)² = I(p) I(q)`. -/
theorem radarInner_sq_sub_radarCross_sq (p q : ℝ × ℝ) :
    radarInner p q ^ 2 - radarCross p q ^ 2 = radarInterval p * radarInterval q := by
  simp only [radarInner, radarCross, radarInterval]
  ring

/-- The time of a pair, from its two products with an event. -/
theorem radarInterval_mul_fst (a d : ℝ × ℝ) :
    radarInterval a * d.1 = a.1 * radarInner a d + a.2 * radarCross a d := by
  simp only [radarInner, radarCross, radarInterval]
  ring

/-- The place of a pair, from its two products with an event. -/
theorem radarInterval_mul_snd (a d : ℝ × ℝ) :
    radarInterval a * d.2 = a.2 * radarInner a d + a.1 * radarCross a d := by
  simp only [radarInner, radarCross, radarInterval]
  ring

/-- ★ **A pair is fixed by its two products with one event of non-zero interval.** -/
theorem eq_of_radarInner_radarCross {a p q : ℝ × ℝ} (ha : radarInterval a ≠ 0)
    (h1 : radarInner a p = radarInner a q) (h2 : radarCross a p = radarCross a q) : p = q := by
  refine Prod.ext (mul_left_cancel₀ ha ?_) (mul_left_cancel₀ ha ?_)
  · rw [radarInterval_mul_fst, radarInterval_mul_fst, h1, h2]
  · rw [radarInterval_mul_snd, radarInterval_mul_snd, h1, h2]

/-! ### A boost keeps both products -/

/-- A boost is additive. -/
theorem lorentzBoost_sub (v : ℝ) (p q : ℝ × ℝ) :
    lorentzBoost 1 v (p - q) = lorentzBoost 1 v p - lorentzBoost 1 v q := by
  simp only [lorentzBoost, Prod.fst_sub, Prod.snd_sub, Prod.mk_sub_mk, Prod.mk.injEq]
  constructor <;> ring

/-- ★ **A boost keeps the product of two pairs.** -/
theorem lorentzBoost_radarInner {v : ℝ} (hv : |v| < 1) (p q : ℝ × ℝ) :
    radarInner (lorentzBoost 1 v p) (lorentzBoost 1 v q) = radarInner p q := by
  have hv2 : v ^ 2 < 1 := (sq_lt_one_iff_abs_lt_one v).2 hv
  have h2 : Real.sqrt (1 - v ^ 2 / 1 ^ 2) ^ 2 = 1 - v ^ 2 := by
    rw [one_pow, div_one, Real.sq_sqrt (by linarith only [hv2])]
  have h1 : (1 : ℝ) - v ^ 2 ≠ 0 := by linarith only [hv2]
  simp only [radarInner, lorentzBoost]
  rw [div_mul_div_comm, div_mul_div_comm, ← sub_div,
    ← pow_two (Real.sqrt (1 - v ^ 2 / 1 ^ 2)), h2, div_eq_iff h1]
  ring

/-- ★ **A boost keeps the cross product of two pairs**, and so the side on which one lies of
the other. -/
theorem lorentzBoost_radarCross {v : ℝ} (hv : |v| < 1) (p q : ℝ × ℝ) :
    radarCross (lorentzBoost 1 v p) (lorentzBoost 1 v q) = radarCross p q := by
  have hv2 : v ^ 2 < 1 := (sq_lt_one_iff_abs_lt_one v).2 hv
  have h2 : Real.sqrt (1 - v ^ 2 / 1 ^ 2) ^ 2 = 1 - v ^ 2 := by
    rw [one_pow, div_one, Real.sq_sqrt (by linarith only [hv2])]
  have h1 : (1 : ℝ) - v ^ 2 ≠ 0 := by linarith only [hv2]
  simp only [radarCross, lorentzBoost]
  rw [div_mul_div_comm, div_mul_div_comm, ← sub_div,
    ← pow_two (Real.sqrt (1 - v ^ 2 / 1 ^ 2)), h2, div_eq_iff h1]
  ring

/-- A boost keeps the interval between two events. -/
theorem radarInterval_lorentzBoost_sub {v : ℝ} (hv : |v| < 1) (p q : ℝ × ℝ) :
    radarInterval (lorentzBoost 1 v p - lorentzBoost 1 v q) = radarInterval (p - q) := by
  rw [← lorentzBoost_sub, ← radarInner_self, lorentzBoost_radarInner hv, radarInner_self]

/-! ### The boost that one event fixes -/

/-- Two events inside the light cone of the origin with times of one sign have a positive
product. -/
theorem radarInner_pos {a a' : ℝ × ℝ} (hI : 0 < radarInterval a) (hI' : 0 < radarInterval a')
    (ht : 0 < a.1 * a'.1) : 0 < radarInner a a' := by
  simp only [radarInterval] at hI hI'
  have h : (a.2 * a'.2) ^ 2 < (a.1 * a'.1) ^ 2 := by
    rw [mul_pow, mul_pow]
    exact mul_lt_mul'' (by linarith only [hI]) (by linarith only [hI']) (sq_nonneg _)
      (sq_nonneg _)
  have h' := (abs_lt.1 (abs_lt_of_sq_lt_sq h ht.le)).2
  simp only [radarInner]
  linarith only [h']

/-- The boost by `−c/n` in closed form, for `n² − c² = I²` with `n`, `I` positive. -/
theorem lorentzBoost_neg_div {n c I : ℝ} (hn : 0 < n) (hI : 0 < I) (h : n ^ 2 - c ^ 2 = I ^ 2)
    (p : ℝ × ℝ) :
    lorentzBoost 1 (-(c / n)) p = ((n * p.1 + c * p.2) / I, (n * p.2 + c * p.1) / I) := by
  have hn2 : n ^ 2 ≠ 0 := pow_ne_zero 2 hn.ne'
  have hs : Real.sqrt (1 - (-(c / n)) ^ 2 / 1 ^ 2) = I / n := by
    have e : 1 - (-(c / n)) ^ 2 / 1 ^ 2 = (I / n) ^ 2 := by
      rw [one_pow, div_one, neg_sq, div_pow, div_pow, ← h, eq_div_iff hn2, sub_mul, one_mul,
        div_mul_cancel₀ _ hn2]
    rw [e, Real.sqrt_sq (div_pos hI hn).le]
  simp only [lorentzBoost]
  rw [hs, Prod.mk.injEq]
  constructor
  · rw [div_eq_div_iff (div_pos hI hn).ne' hI.ne']
    field_simp
    ring
  · rw [div_eq_div_iff (div_pos hI hn).ne' hI.ne']
    field_simp
    ring

/-- **The velocity that a reference event fixes**: from the event's pairs `a`, `a'` in the
two charts, `(a × a')/⟨a, a'⟩`. The boost that carries `a` to `a'` is the boost by its
negative. -/
def sharedVelocity (a a' : ℝ × ℝ) : ℝ := radarCross a a' / radarInner a a'

/-- For a reference event at the first observer's own place the velocity is the radar
velocity of the second observer's pair, that of UD-305. -/
theorem sharedVelocity_own_place {T : ℝ} (hT : T ≠ 0) (a' : ℝ × ℝ) :
    sharedVelocity (T, 0) a' = radarVelocity a' := by
  simp only [sharedVelocity, radarCross, radarInner, radarVelocity, zero_mul, sub_zero]
  exact mul_div_mul_left _ _ hT

/-- The velocity that a reference event fixes is below the limiting speed. -/
theorem abs_sharedVelocity_lt_one {a a' : ℝ × ℝ} (hI : 0 < radarInterval a)
    (hII : radarInterval a' = radarInterval a) (hn : 0 < radarInner a a') :
    |-(sharedVelocity a a')| < 1 := by
  have h := radarInner_sq_sub_radarCross_sq a a'
  rw [hII] at h
  have hc : radarCross a a' ^ 2 < radarInner a a' ^ 2 := by
    nlinarith only [h, mul_pos hI hI]
  rw [abs_neg, sharedVelocity, abs_div, abs_of_pos hn, div_lt_one hn]
  exact abs_lt_of_sq_lt_sq hc hn.le

/-- ★★ **One event fixes the boost.** If an event has the same positive interval in both
charts and a positive product (times of one sign), the boost by the negative of its
velocity carries its first pair to its second. -/
theorem lorentzBoost_sharedVelocity_reference {a a' : ℝ × ℝ} (hI : 0 < radarInterval a)
    (hII : radarInterval a' = radarInterval a) (hn : 0 < radarInner a a') :
    lorentzBoost 1 (-(sharedVelocity a a')) a = a' := by
  have h := radarInner_sq_sub_radarCross_sq a a'
  rw [hII, ← pow_two] at h
  rw [sharedVelocity, lorentzBoost_neg_div hn hI h]
  refine Prod.ext ?_ ?_
  · show (radarInner a a' * a.1 + radarCross a a' * a.2) / radarInterval a = a'.1
    rw [div_eq_iff hI.ne']
    simp only [radarInner, radarCross, radarInterval]
    ring
  · show (radarInner a a' * a.2 + radarCross a a' * a.1) / radarInterval a = a'.2
    rw [div_eq_iff hI.ne']
    simp only [radarInner, radarCross, radarInterval]
    ring

/-! ### Every other event tests it -/

/-- ★★★ **The boost fixed by the reference event carries every event whose two products
with it agree in the two charts.** `a`, `a'` are the reference event's pairs, `b`, `b'`
another event's. -/
theorem lorentzBoost_sharedVelocity_eq {a a' b b' : ℝ × ℝ} (hI : 0 < radarInterval a)
    (hII : radarInterval a' = radarInterval a) (hn : 0 < radarInner a a')
    (h1 : radarInner a' b' = radarInner a b) (h2 : radarCross a' b' = radarCross a b) :
    lorentzBoost 1 (-(sharedVelocity a a')) b = b' := by
  have hv := abs_sharedVelocity_lt_one hI hII hn
  have hr := lorentzBoost_sharedVelocity_reference hI hII hn
  refine eq_of_radarInner_radarCross (a := a') (by rw [hII]; exact hI.ne') ?_ ?_
  · rw [h1, ← lorentzBoost_radarInner hv a b, hr]
  · rw [h2, ← lorentzBoost_radarCross hv a b, hr]

/-- ★★ **The same from intervals and one sign.** If an event has the same interval in both
charts, the same interval from the reference event, and lies on the same side of the
reference event's line, the boost fixed by the reference event carries it. -/
theorem lorentzBoost_sharedVelocity_eq_of_intervals {a a' b b' : ℝ × ℝ}
    (hI : 0 < radarInterval a) (hII : radarInterval a' = radarInterval a)
    (hn : 0 < radarInner a a') (hb : radarInterval b' = radarInterval b)
    (hab : radarInterval (a' - b') = radarInterval (a - b))
    (hside : 0 ≤ radarCross a b * radarCross a' b') :
    lorentzBoost 1 (-(sharedVelocity a a')) b = b' := by
  have h1 : radarInner a' b' = radarInner a b := by
    rw [radarInner_eq_intervals, radarInner_eq_intervals, hII, hb, hab]
  have e := radarInner_sq_sub_radarCross_sq a b
  have e' := radarInner_sq_sub_radarCross_sq a' b'
  rw [h1, hII, hb] at e'
  have hsq : radarCross a' b' ^ 2 = radarCross a b ^ 2 := by linarith only [e, e']
  refine lorentzBoost_sharedVelocity_eq hI hII hn h1 ?_
  rcases sq_eq_sq_iff_eq_or_eq_neg.1 hsq with h | h
  · exact h
  · rw [h] at hside
    have h0 : radarCross a b ^ 2 = 0 :=
      le_antisymm (by nlinarith only [hside]) (sq_nonneg _)
    have h0' : radarCross a b = 0 := (pow_eq_zero_iff two_ne_zero).1 h0
    rw [h, h0', neg_zero]

/-- ★★★ **One boost on a family of events, if and only if the products with the reference
event agree.** Events `e i` in the first chart and `e' i` in the second; the reference
event `i₀` has the same positive interval in both and a positive product. Then the boost
that `i₀` fixes carries every `e i` to `e' i` exactly when, for every `i`, the two products
of the event with the reference event are the same in the two charts. One event fixes the
transformation and every other event tests it with two numbers. -/
theorem sharedChart_iff {ι : Type*} (e e' : ι → ℝ × ℝ) (i₀ : ι)
    (hI : 0 < radarInterval (e i₀)) (hII : radarInterval (e' i₀) = radarInterval (e i₀))
    (hn : 0 < radarInner (e i₀) (e' i₀)) :
    (∀ i, lorentzBoost 1 (-(sharedVelocity (e i₀) (e' i₀))) (e i) = e' i)
      ↔ ∀ i, radarInner (e' i₀) (e' i) = radarInner (e i₀) (e i)
          ∧ radarCross (e' i₀) (e' i) = radarCross (e i₀) (e i) := by
  have hv := abs_sharedVelocity_lt_one hI hII hn
  constructor
  · intro h i
    rw [← h i₀, ← h i]
    exact ⟨lorentzBoost_radarInner hv _ _, lorentzBoost_radarCross hv _ _⟩
  · intro h i
    exact lorentzBoost_sharedVelocity_eq hI hII hn (h i).1 (h i).2

/-- ★ **Then every interval between two events of the family is the same in both charts.** -/
theorem sharedChart_intervals {ι : Type*} (e e' : ι → ℝ × ℝ) (i₀ : ι)
    (hI : 0 < radarInterval (e i₀)) (hII : radarInterval (e' i₀) = radarInterval (e i₀))
    (hn : 0 < radarInner (e i₀) (e' i₀))
    (h : ∀ i, radarInner (e' i₀) (e' i) = radarInner (e i₀) (e i)
      ∧ radarCross (e' i₀) (e' i) = radarCross (e i₀) (e i)) (i j : ι) :
    radarInterval (e' i - e' j) = radarInterval (e i - e j) := by
  have hb := (sharedChart_iff e e' i₀ hI hII hn).2 h
  rw [← hb i, ← hb j]
  exact radarInterval_lorentzBoost_sub (abs_sharedVelocity_lt_one hI hII hn) _ _

/-! ### With errors -/

/-- `|x u − y w| ≤ η (|u| + |w|)` for `|x|, |y| ≤ η`. -/
theorem abs_mul_sub_mul_le {x y u w η : ℝ} (hx : |x| ≤ η) (hy : |y| ≤ η) :
    |x * u - y * w| ≤ η * (|u| + |w|) := by
  have h1 : |x * u| ≤ η * |u| := by
    rw [abs_mul]
    exact mul_le_mul_of_nonneg_right hx (abs_nonneg _)
  have h2 : |y * w| ≤ η * |w| := by
    rw [abs_mul]
    exact mul_le_mul_of_nonneg_right hy (abs_nonneg _)
  have h3 := abs_sub (x * u) (y * w)
  linarith only [h1, h2, h3]

/-- ★★ **A pair is fixed by its two products with an event, stably.** For an event `a` of
positive interval: two pairs whose products with `a` are within `δ₁`, `δ₂` are within
`(|a₁| δ₁ + |a₂| δ₂)/I(a)` in time and `(|a₂| δ₁ + |a₁| δ₂)/I(a)` in place. -/
theorem abs_sub_le_of_radarInner_radarCross {a p q : ℝ × ℝ} {δ₁ δ₂ : ℝ}
    (ha : 0 < radarInterval a) (h1 : |radarInner a p - radarInner a q| ≤ δ₁)
    (h2 : |radarCross a p - radarCross a q| ≤ δ₂) :
    |p.1 - q.1| ≤ (|a.1| * δ₁ + |a.2| * δ₂) / radarInterval a
      ∧ |p.2 - q.2| ≤ (|a.2| * δ₁ + |a.1| * δ₂) / radarInterval a := by
  have e1 : radarInterval a * (p.1 - q.1)
      = a.1 * (radarInner a p - radarInner a q) + a.2 * (radarCross a p - radarCross a q) := by
    rw [mul_sub, radarInterval_mul_fst, radarInterval_mul_fst]
    ring
  have e2 : radarInterval a * (p.2 - q.2)
      = a.2 * (radarInner a p - radarInner a q) + a.1 * (radarCross a p - radarCross a q) := by
    rw [mul_sub, radarInterval_mul_snd, radarInterval_mul_snd]
    ring
  have b1 : |a.1 * (radarInner a p - radarInner a q)| ≤ |a.1| * δ₁ := by
    rw [abs_mul]
    exact mul_le_mul_of_nonneg_left h1 (abs_nonneg _)
  have b2 : |a.2 * (radarCross a p - radarCross a q)| ≤ |a.2| * δ₂ := by
    rw [abs_mul]
    exact mul_le_mul_of_nonneg_left h2 (abs_nonneg _)
  have b3 : |a.2 * (radarInner a p - radarInner a q)| ≤ |a.2| * δ₁ := by
    rw [abs_mul]
    exact mul_le_mul_of_nonneg_left h1 (abs_nonneg _)
  have b4 : |a.1 * (radarCross a p - radarCross a q)| ≤ |a.1| * δ₂ := by
    rw [abs_mul]
    exact mul_le_mul_of_nonneg_left h2 (abs_nonneg _)
  have hx : radarInterval a * |p.1 - q.1| ≤ |a.1| * δ₁ + |a.2| * δ₂ := by
    rw [← abs_of_pos ha, ← abs_mul, e1]
    exact (abs_add_le _ _).trans (add_le_add b1 b2)
  have hy : radarInterval a * |p.2 - q.2| ≤ |a.2| * δ₁ + |a.1| * δ₂ := by
    rw [← abs_of_pos ha, ← abs_mul, e2]
    exact (abs_add_le _ _).trans (add_le_add b3 b4)
  refine ⟨(le_div_iff₀ ha).2 ?_, (le_div_iff₀ ha).2 ?_⟩
  · linarith only [hx]
  · linarith only [hy]

/-- ★★★ **One boost on a second event, with errors.** `a`, `a'` are the two charts' pairs of
a reference event and `b`, `b'` those of another. If a boost by `v` carries `a` within `η`
of `a'` in both components (for the wall run: UD-201, or UD-305 with the velocity read),
and the two products of the other event with the reference event agree in the two charts
within `δ₁` and `δ₂`, then the same boost carries `b` to `b'` within

`(|a'₁| (δ₁ + η S) + |a'₂| (δ₂ + η S)) / I(a')` in time and
`(|a'₂| (δ₁ + η S) + |a'₁| (δ₂ + η S)) / I(a')` in place,

`S` the sum of the two components of the boosted `b` in absolute value. -/
theorem lorentzBoost_sub_le_of_records {v : ℝ} (hv : |v| < 1) {a a' b b' : ℝ × ℝ}
    {η δ₁ δ₂ : ℝ} (ha' : 0 < radarInterval a')
    (hr1 : |(lorentzBoost 1 v a).1 - a'.1| ≤ η) (hr2 : |(lorentzBoost 1 v a).2 - a'.2| ≤ η)
    (h1 : |radarInner a b - radarInner a' b'| ≤ δ₁)
    (h2 : |radarCross a b - radarCross a' b'| ≤ δ₂) :
    |(lorentzBoost 1 v b).1 - b'.1|
        ≤ (|a'.1| * (δ₁ + η * (|(lorentzBoost 1 v b).1| + |(lorentzBoost 1 v b).2|))
            + |a'.2| * (δ₂ + η * (|(lorentzBoost 1 v b).2| + |(lorentzBoost 1 v b).1|)))
          / radarInterval a'
      ∧ |(lorentzBoost 1 v b).2 - b'.2|
        ≤ (|a'.2| * (δ₁ + η * (|(lorentzBoost 1 v b).1| + |(lorentzBoost 1 v b).2|))
            + |a'.1| * (δ₂ + η * (|(lorentzBoost 1 v b).2| + |(lorentzBoost 1 v b).1|)))
          / radarInterval a' := by
  have hin := lorentzBoost_radarInner hv a b
  have hcr := lorentzBoost_radarCross hv a b
  obtain ⟨r, hr⟩ : ∃ r : ℝ × ℝ, r = lorentzBoost 1 v a := ⟨_, rfl⟩
  obtain ⟨q, hq⟩ : ∃ q : ℝ × ℝ, q = lorentzBoost 1 v b := ⟨_, rfl⟩
  rw [← hr] at hr1 hr2 hin hcr
  rw [← hq] at hin hcr ⊢
  refine abs_sub_le_of_radarInner_radarCross ha' ?_ ?_
  · have e : radarInner a' q - radarInner a' b'
        = (radarInner a b - radarInner a' b') - ((r.1 - a'.1) * q.1 - (r.2 - a'.2) * q.2) := by
      rw [← hin]
      simp only [radarInner]
      ring
    rw [e]
    have h3 := abs_mul_sub_mul_le (u := q.1) (w := q.2) hr1 hr2
    have h4 := abs_sub (radarInner a b - radarInner a' b')
      ((r.1 - a'.1) * q.1 - (r.2 - a'.2) * q.2)
    linarith only [h1, h3, h4]
  · have e : radarCross a' q - radarCross a' b'
        = (radarCross a b - radarCross a' b') - ((r.1 - a'.1) * q.2 - (r.2 - a'.2) * q.1) := by
      rw [← hcr]
      simp only [radarCross]
      ring
    rw [e]
    have h3 := abs_mul_sub_mul_le (u := q.2) (w := q.1) hr1 hr2
    have h4 := abs_sub (radarCross a b - radarCross a' b')
      ((r.1 - a'.1) * q.2 - (r.2 - a'.2) * q.1)
    linarith only [h2, h3, h4]

end CSD.RecordLayer

end
