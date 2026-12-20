/-
Copyright (c) 2026 Zayn Blore. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zayn Blore
-/
module

public import CsdLean4.RecordLayer.ClockReadingAnySpeed

/-!
# An event's time and distance from three clock readings

**Category:** 7-SigmaLayer (the record layer; the geometry half of records→spacetime).
BACKLOG #446 (towards #298; the cone route, the events' times and places from records). No new
assumption; this module is geometry of `ℝ × E` and real arithmetic.

Three events `p`, `q`, `s`, with one clock resting from `p` to `s`, one going from `p` to `q`
and one from `q` to `s`. The three proper times `a` (of `q − p`), `b` (of `s − q`) and `c` (of
`s − p`) fix where `q` is in the resting clock's frame: its time after `p` is
`(c² + a² − b²)/(2c)` and its distance from the resting clock is `√(time² − a²)`. No signal
between the clocks is used: the three numbers are readings of clocks that meet.

* `eventTime`, `eventDist` — the two formulas;
* ★★ `event_of_properTimes` — **for a resting clock from `p` to `s` and `q` in the future of
  `p` and the past of `s`, the time and the distance of `q` are `eventTime` and `eventDist` of
  the three proper times**;
* ★ `abs_eventTime_sub_le` — the time from readings whose squares are within `e_a`, `e_b` of
  `a²`, `b²` and whose third is within `e_c` of `c`;
* `abs_sqrt_sub_sqrt_le_div` — `|√x − √y| ≤ |x − y|/√y`.

## Exact scope

* **The time and the distance, not the direction.** Three readings do not tell in which
  direction `q` lies from the resting clock.
* **The frame is the resting clock's**: `s − p` has no spatial part. The unit of length is the
  one in which the limiting speed is `1`.
* **Exact geometry and an error bound**; which readings are available is not part of this
  module.

References: `specs/BACKLOG.md` #446, #298; `specs/unified-record-spacetime-plan.md` (UD-238);
`RecordLayer/LorentzKinematics.lean` (`properTime`, `minkowskiSqD_eq`);
`RecordLayer/ProperTimeSeparation.lean` (`futureCone`, `properTime_sq`);
`RecordLayer/ClockReadingAnySpeed.lean` (`twin_readings_gap`); `specs/future-work.md`.
-/

@[expose] public section

noncomputable section

namespace CSD.RecordLayer

/-- **The time of the middle event after the first, on the resting clock**, from the three
proper times: `(c² + a² − b²)/(2c)`. -/
def eventTime (a b c : ℝ) : ℝ := (c ^ 2 + a ^ 2 - b ^ 2) / (2 * c)

/-- **The distance of the middle event from the resting clock**: `√(time² − a²)`. -/
def eventDist (a b c : ℝ) : ℝ := Real.sqrt (eventTime a b c ^ 2 - a ^ 2)

/-- `|√x − √y| ≤ |x − y|/√y` for `y > 0`. -/
theorem abs_sqrt_sub_sqrt_le_div (x : ℝ) {y : ℝ} (hy : 0 < y) :
    |Real.sqrt x - Real.sqrt y| ≤ |x - y| / Real.sqrt y := by
  have hsy := Real.sqrt_pos.2 hy
  rw [le_div_iff₀ hsy]
  rcases le_or_gt 0 x with hx | hx
  · have h1 : (Real.sqrt x - Real.sqrt y) * (Real.sqrt x + Real.sqrt y) = x - y := by
      nlinarith [Real.sq_sqrt hx, Real.sq_sqrt hy.le]
    rw [← h1, abs_mul, abs_of_nonneg (add_nonneg (Real.sqrt_nonneg x) hsy.le)]
    exact mul_le_mul_of_nonneg_left (le_add_of_nonneg_left (Real.sqrt_nonneg x)) (abs_nonneg _)
  · rw [Real.sqrt_eq_zero_of_nonpos hx.le, zero_sub, abs_neg, abs_of_pos hsy,
      Real.mul_self_sqrt hy.le, abs_of_neg (by linarith)]
    linarith

/-- ★ **The time from three readings.** If the squares of `a'`, `b'` are within `e_a`, `e_b` of
those of `a`, `b` and `c'` is within `e_c` of `c`, the times differ by at most
`e_c/2 + (e_a + e_b)/(2c') + |a² − b²| e_c/(2 c c')`. -/
theorem abs_eventTime_sub_le {a b c a' b' c' ea eb ec : ℝ} (hc : 0 < c) (hc' : 0 < c')
    (ha : |a' ^ 2 - a ^ 2| ≤ ea) (hb : |b' ^ 2 - b ^ 2| ≤ eb) (hcc : |c' - c| ≤ ec) :
    |eventTime a' b' c' - eventTime a b c|
      ≤ ec / 2 + (ea + eb) / (2 * c') + |a ^ 2 - b ^ 2| * ec / (2 * c * c') := by
  have hid : eventTime a' b' c' - eventTime a b c
      = (c' - c) / 2 + ((a' ^ 2 - a ^ 2) - (b' ^ 2 - b ^ 2)) / (2 * c')
        + (a ^ 2 - b ^ 2) * (c - c') / (2 * c * c') := by
    unfold eventTime
    field_simp
    ring
  have h1 : |(c' - c) / 2| ≤ ec / 2 := by
    rw [abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
    exact div_le_div_of_nonneg_right hcc (by norm_num)
  have h2 : |((a' ^ 2 - a ^ 2) - (b' ^ 2 - b ^ 2)) / (2 * c')| ≤ (ea + eb) / (2 * c') := by
    rw [abs_div, abs_of_pos (by positivity : (0 : ℝ) < 2 * c')]
    exact div_le_div_of_nonneg_right ((abs_sub _ _).trans (add_le_add ha hb)) (by positivity)
  have h3 : |(a ^ 2 - b ^ 2) * (c - c') / (2 * c * c')|
      ≤ |a ^ 2 - b ^ 2| * ec / (2 * c * c') := by
    rw [abs_div, abs_of_pos (by positivity : (0 : ℝ) < 2 * c * c'), abs_mul]
    exact div_le_div_of_nonneg_right
      (mul_le_mul_of_nonneg_left (by rwa [abs_sub_comm]) (abs_nonneg _)) (by positivity)
  rw [hid]
  exact (abs_add_three _ _ _).trans (add_le_add (add_le_add h1 h2) h3)

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- ★★ **The middle event from the three proper times.** A clock rests from `p` to `s`
(`s − p` has no spatial part and a positive time); `q` is in the future of `p` and the past of
`s`. Then the time of `q` after `p` is `eventTime` of the proper times of `q − p`, `s − q` and
`s − p`, and the distance of `q` from the resting clock is their `eventDist`. -/
theorem event_of_properTimes {p q s : ℝ × E} (hc : 0 < (s - p).1) (h0 : (s - p).2 = 0)
    (hpq : q - p ∈ futureCone) (hqs : s - q ∈ futureCone) :
    (q - p).1 = eventTime (properTime (q - p)) (properTime (s - q)) (properTime (s - p))
      ∧ ‖(q - p).2‖
        = eventDist (properTime (q - p)) (properTime (s - q)) (properTime (s - p)) := by
  have hc2 : properTime (s - p) = (s - p).1 := by
    rw [properTime, minkowskiSqD_eq, h0, norm_zero,
      show (s - p).1 ^ 2 - (0 : ℝ) ^ 2 = (s - p).1 ^ 2 by ring, Real.sqrt_sq hc.le]
  have ha := properTime_sq hpq
  have hb := properTime_sq hqs
  rw [minkowskiSqD_eq] at ha hb
  have e1 : (s - q).1 = (s - p).1 - (q - p).1 := by simp
  have e2 : ‖(s - q).2‖ = ‖(q - p).2‖ := by
    have h : (s - q).2 = -(q - p).2 := by
      have h' : (s - q).2 = (s - p).2 - (q - p).2 := by simp
      rw [h', h0, zero_sub]
    rw [h, norm_neg]
  rw [e1, e2] at hb
  have ht : (q - p).1
      = eventTime (properTime (q - p)) (properTime (s - q)) (properTime (s - p)) := by
    rw [eventTime, ha, hb, hc2]
    field_simp
    ring
  refine ⟨ht, ?_⟩
  rw [eventDist, ← ht, ha]
  rw [show (q - p).1 ^ 2 - ((q - p).1 ^ 2 - ‖(q - p).2‖ ^ 2) = ‖(q - p).2‖ ^ 2 by ring,
    Real.sqrt_sq (norm_nonneg _)]

end CSD.RecordLayer
