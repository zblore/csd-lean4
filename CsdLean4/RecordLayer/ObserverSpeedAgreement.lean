/-
Copyright (c) 2026 Zayn Blore. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zayn Blore
-/
module

public import CsdLean4.RecordLayer.RadarTrilateration
public import CsdLean4.RecordLayer.UnifiedTorusTwoEvents

/-!
# Two groups of observers and the limiting speed

**Category:** 7-SigmaLayer (the record layer). BACKLOG #447, RS6 ("The limiting speed of
physical information"), Task D, "independent observer groups"; obligation UO-32, the part
"measured consistently by the specified observers"; node N10 of
`specs/operational-spacetime-architecture.md`. No new assumption, and no arena: these are
statements about charts.

`null_future_boostD` says that a boost keeps a separation at the limiting speed at the
limiting speed. Two things are added here: the same with errors in the second group's chart,
and what a Galilean change of frame would give in its place.

* ★★ `abs_norm_sub_time_le_of_near_null` — a separation within `e` in time and in place of a
  future null one has `|distance − time| ≤ 2e`;
* ★★★ `abs_speed_sub_one_le_of_boost` — **the second group reads the limiting speed.** If the
  first group's separation `Δ` of two events is future null and the second group's read
  separation `Δ'` is within `e`, in time and in place, of the boost of `Δ`, then
  `|distance/time − 1| ≤ 2e/time` in the second group's chart;
* ★★ `galileoD_null` — **a Galilean change of frame does not keep it**: the separation
  `(T, T n)` at the limiting speed along `n` is carried to time `T` and distance `|1 − v| |T|`:
  the speed `|1 − v|`.

## Exact scope

* **Charts, not flows.** The hypotheses are about chart points. That the two groups' charts
  on the torus family are related by a boost within stated errors is
  `torus_two_groups_family` and its limit; the two events there are timelike-separated
  (interval `3072²`). **No pair of events at the limiting speed is read by both groups from
  tick counts in the corpus**, so the consistency of the measured limiting speed across groups
  is not established from flows. What is established: if the charts are boost-related within
  `e`, the read speeds agree within `2e/time`; and a Galilean relation would give `|1 − v|`.
* **The unit.** The speed `1` here is the speed supplied to the charts (the messengers'). On
  the torus family the messengers move within `148/(10⁷ k²)` of `2J` in their four directions
  (`abs_groupVelD_fam_sub_le`), so the supplied unit is the band's top speed, and along the
  axes it is the speed of the cone of `RecordLayer/UniversalRecordSpeed.lean`. Off the axes
  the cone proved there is wider than `2|J|`.

References: `specs/BACKLOG.md` #447 (RS6); `specs/unified-record-spacetime-plan.md` (§9.7,
UO-32, UO-28, UO-30, UD-338, UD-346, UD-375, UD-377);
`specs/operational-spacetime-architecture.md` (N10, F6); `RecordLayer/RadarTrilateration.lean`
(`null_future_boostD`, `null_future_time_eq`); `RecordLayer/LorentzKinematics.lean` (`boostD`,
`minkowskiSqD`); `RecordLayer/UnifiedTorusTwoEvents.lean` (`galileoD`);
`RecordLayer/UnifiedTorusFamilyLimit.lean` (`torus_two_groups_family_tendsto`);
`specs/future-work.md`.
-/

@[expose] public section

noncomputable section

open scoped RealInnerProductSpace

namespace CSD.RecordLayer

section Charts

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- ★★ A separation within `e`, in time and in place, of a future null one has
`|distance − time| ≤ 2e`. -/
theorem abs_norm_sub_time_le_of_near_null {Δ Δ' : ℝ × E} (h : minkowskiSqD Δ = 0)
    (h0 : 0 ≤ Δ.1) {e : ℝ} (ht : |Δ'.1 - Δ.1| ≤ e) (hx : ‖Δ'.2 - Δ.2‖ ≤ e) :
    |‖Δ'.2‖ - Δ'.1| ≤ 2 * e := by
  have h1 := null_future_time_eq h h0
  have h2 := abs_norm_sub_norm_le Δ'.2 Δ.2
  have a1 := abs_le.1 ht
  have a2 := abs_le.1 (h2.trans hx)
  rw [abs_le]
  constructor <;> linarith

/-- ★★★ **The second group reads the limiting speed.** The first group's separation `Δ` is
future null; the second group's read separation `Δ'` is within `e`, in time and in place, of
the boost of `Δ` by `v` along `n`. Then in the second group's chart
`|distance/time − 1| ≤ 2e/time`. -/
theorem abs_speed_sub_one_le_of_boost {n : E} (hn : ‖n‖ = 1) {v : ℝ} (hv : |v| < 1)
    {Δ Δ' : ℝ × E} (h : minkowskiSqD Δ = 0) (h0 : 0 ≤ Δ.1) {e : ℝ}
    (ht : |Δ'.1 - (boostD n v Δ).1| ≤ e) (hx : ‖Δ'.2 - (boostD n v Δ).2‖ ≤ e)
    (hpos : 0 < Δ'.1) : |‖Δ'.2‖ / Δ'.1 - 1| ≤ 2 * e / Δ'.1 := by
  obtain ⟨hb, hb0⟩ := null_future_boostD hn hv h h0
  have hk := abs_norm_sub_time_le_of_near_null hb hb0 ht hx
  have e1 : ‖Δ'.2‖ / Δ'.1 - 1 = (‖Δ'.2‖ - Δ'.1) / Δ'.1 := by
    field_simp
  rw [e1, abs_div, abs_of_pos hpos]
  exact div_le_div_of_nonneg_right hk hpos.le

end Charts

/-- ★★ **A Galilean change of frame does not keep the limiting speed.** The separation
`(T, T n)` along a unit `n` is carried to the time `T` and the distance `|1 − v| |T|`. -/
theorem galileoD_null {n : EuclideanSpace ℝ (Fin 3)} (hn : ‖n‖ = 1) (v T : ℝ) :
    (galileoD n v (T, T • n)).1 = T
      ∧ ‖(galileoD n v (T, T • n)).2‖ = |1 - v| * |T| := by
  refine ⟨rfl, ?_⟩
  have e : (galileoD n v (T, T • n)).2 = ((1 - v) * T) • n := by
    show T • n - (v * T) • n = ((1 - v) * T) • n
    rw [← sub_smul]
    congr 1
    ring
  rw [e, norm_smul, hn, mul_one, Real.norm_eq_abs, abs_mul]

end CSD.RecordLayer

end
