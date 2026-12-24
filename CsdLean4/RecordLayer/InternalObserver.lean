/-
Copyright (c) 2026 Zayn Blore. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zayn Blore
-/
module

public import CsdLean4.RecordLayer.GalileanTransformation

/-!
# What an internal observer holds, and the chart it can make of it

**Category:** 7-SigmaLayer (the record layer). BACKLOG #447, RS8 ("Operational reconstruction of
coordinates"), tasks 1, 3, 4, 6 and 8 in `1 + 1`, and the comparison half of task 15. No
assumption of the plan is used: this module has no arena.

**The information of an internal observer** (task 1). Of one event an observer holds three
things, all read off its own apparatus:

* the count of its own clock when it sent the signal that reached the event (`emit`);
* the count of its own clock when the return from the event arrived (`ret`);
* which of its two detectors the return arrived at (`fwd`).

An observer's whole information is a family of such records over **its own** labels
(`ObserverLog`). It holds no lattice coordinate, no speed of any carrier, no place of any
event, no label of another observer, and no unit but its own tick.

From a record, with no further input:

* `RadarRecord.time`, `RadarRecord.dist` — half the sum and half the difference of the two
  counts (tasks 3 and 4);
* `RadarRecord.null`, `RadarRecord.place` — the two counts put in the order (outgoing, incoming)
  by the detector, and the signed place (task 8, in `1 + 1`);
* `RadarRecord.interval` — the product of the two counts, with ★ `time_sq_sub_place_sq`;
* `RadarRecord.chartEps` — **the chart for the synchronisation `ε`** (task 6): the time
  `(1 − ε) emit + ε ret`. ★★ `chartEps_eq_iff_chart` (every `ε` gives a chart with the same
  information), ★ `chartEps_eq_chart_shear` (two such charts differ by a shear),
  ★★ `eps_out_add_back` (**in the `ε`-chart a signal takes `2ε` a unit of distance on the way
  out and `2(1 − ε)` on the way back; the sum is `2` for every `ε`**). So the records fix the
  two-way speed and leave the one-way speeds free.

**The comparison** (task 15). `latentRecord τ p` is the record that an observer at rest at the
origin, with tick `τ`, holds of the event `p = (t, x)` when signals have speed `1`:
★★ `latentRecord_chart` (**its chart is `(t/τ, x/τ)`**), `latentRecord_null`,
★ `latentRecord_own` (an event on its own line has `emit = ret`, the elapsed time over the
tick). The latent coordinates `t`, `x` occur in these theorems only.

## Exact scope

* **`1 + 1`.** One clock and two detectors. Direction in more dimensions needs more detectors
  (`RecordLayer/ReceptionChart.lean`); see `RecordLayer/SharedObserverGeometry.lean`.
* **Counts are real numbers here.** A physical count is a natural number less the count at the
  observer's chosen origin; rounding enters in the theorems with errors of
  `RecordLayer/RecordCoordinateReconstruction.lean`.
* **The signal's speed is the unit of length.** Distance is in ticks. That is a convention and
  is listed as one; nothing here says that the signal's speed is a limiting speed (UO-32).
* **No dynamics.** That a clock's count is the elapsed flow time over its tick, within an error,
  is what the arenas prove (`RecordLayer/UnifiedRadarGeometry.lean`).

References: `specs/BACKLOG.md` #447 (RS8), #443; `specs/unified-record-spacetime-plan.md` (UO-27,
UO-28, §9.6); `RecordLayer/GalileanTransformation.lean` (`lorentzBoost`);
`RecordLayer/UnifiedRadarGeometry.lean` (`restEvent`, `movingEvent`, `radarInterval`);
`RecordLayer/RecordEventIdentity.lean`; `RecordLayer/RecordCoordinateReconstruction.lean`;
`specs/future-work.md`.
-/

@[expose] public section

noncomputable section

namespace CSD.RecordLayer

/-- **What an internal observer holds of one event**: the count at which it sent the signal, the
count at which the return arrived, and the detector at which it arrived. -/
structure RadarRecord where
  /-- The observer's count when the signal left. -/
  emit : ℝ
  /-- The observer's count when the return arrived. -/
  ret : ℝ
  /-- The return arrived at the forward detector. -/
  fwd : Bool

/-- **An observer's whole information**: a record for each of its own labels. -/
abbrev ObserverLog (ι : Type*) := ι → RadarRecord

namespace RadarRecord

/-- The two counts in the order (outgoing, incoming) along the forward direction. -/
def null (r : RadarRecord) : ℝ × ℝ := if r.fwd then (r.emit, r.ret) else (r.ret, r.emit)

/-- The radar time: half the sum of the counts. -/
def time (r : RadarRecord) : ℝ := (r.emit + r.ret) / 2

/-- The radar distance: half the difference of the counts. -/
def dist (r : RadarRecord) : ℝ := (r.ret - r.emit) / 2

/-- The signed place. -/
def place (r : RadarRecord) : ℝ := (r.null.2 - r.null.1) / 2

/-- **The radar chart.** -/
def chart (r : RadarRecord) : ℝ × ℝ := (r.time, r.place)

/-- The interval from the origin of the counts: the product of the two counts. -/
def interval (r : RadarRecord) : ℝ := r.emit * r.ret

/-- **The chart for the synchronisation `ε`.** -/
def chartEps (ε : ℝ) (r : RadarRecord) : ℝ × ℝ := ((1 - ε) * r.emit + ε * r.ret, r.place)

theorem time_eq_null (r : RadarRecord) : r.time = (r.null.1 + r.null.2) / 2 := by
  unfold time null
  cases r.fwd <;> simp [add_comm]

theorem place_of_fwd {r : RadarRecord} (h : r.fwd = true) : r.place = r.dist := by
  simp [place, null, dist, h]

theorem place_of_not_fwd {r : RadarRecord} (h : r.fwd = false) : r.place = -r.dist := by
  simp [place, null, dist, h]
  ring

theorem abs_place (r : RadarRecord) (h : r.emit ≤ r.ret) : |r.place| = r.dist := by
  have hd : 0 ≤ r.dist := by
    unfold dist
    linarith
  cases hf : r.fwd
  · rw [place_of_not_fwd hf, abs_neg, abs_of_nonneg hd]
  · rw [place_of_fwd hf, abs_of_nonneg hd]

/-- ★ **The interval is a function of the two counts**: `time² − place² = emit · ret`. -/
theorem time_sq_sub_place_sq (r : RadarRecord) : r.time ^ 2 - r.place ^ 2 = r.interval := by
  unfold time place null interval
  cases r.fwd <;> simp <;> ring

theorem chartEps_half (r : RadarRecord) : r.chartEps (1 / 2) = r.chart := by
  unfold chartEps chart time
  congr 1
  ring

/-- ★ **Two synchronisations differ by a shear.** -/
theorem chartEps_eq_chart_shear (ε : ℝ) (r : RadarRecord) :
    r.chartEps ε = (r.time + (2 * ε - 1) * r.dist, r.place) := by
  unfold chartEps time dist
  congr 1
  ring

/-- ★★ **Every synchronisation gives a chart with the same information**: two records with
`emit ≤ ret` have the same `ε`-chart exactly when they have the same radar chart. -/
theorem chartEps_eq_iff_chart (ε : ℝ) {r s : RadarRecord} (hr : r.emit ≤ r.ret)
    (hs : s.emit ≤ s.ret) : r.chartEps ε = s.chartEps ε ↔ r.chart = s.chart := by
  rw [chartEps_eq_chart_shear, chartEps_eq_chart_shear, chart, chart, Prod.mk.injEq,
    Prod.mk.injEq]
  constructor
  · rintro ⟨h1, h2⟩
    have hd : r.dist = s.dist := by rw [← abs_place r hr, ← abs_place s hs, h2]
    rw [hd] at h1
    exact ⟨by linarith, h2⟩
  · rintro ⟨h1, h2⟩
    have hd : r.dist = s.dist := by rw [← abs_place r hr, ← abs_place s hs, h2]
    rw [hd, h1]
    exact ⟨rfl, h2⟩

/-- ★★ **The records fix the two-way speed and no more.** In the `ε`-chart, an event that the
signal sent at the count `s` reaches is at the time `s + 2ε · dist`, and the return reaches the
observer at `2(1 − ε) · dist` after the event's time. The two add to `2 · dist` for every
`ε`. -/
theorem eps_out_add_back (ε : ℝ) (r : RadarRecord) :
    (r.chartEps ε).1 - r.emit = 2 * ε * r.dist
      ∧ r.ret - (r.chartEps ε).1 = 2 * (1 - ε) * r.dist
      ∧ ((r.chartEps ε).1 - r.emit) + (r.ret - (r.chartEps ε).1) = 2 * r.dist := by
  unfold chartEps dist
  refine ⟨by ring, by ring, by ring⟩

end RadarRecord

/-! ### The comparison with a latent event -/

/-- **The record that an observer at rest at the origin, with tick `τ`, holds of the event
`p = (t, x)`** when signals have speed `1`. The latent coordinates are used here only. -/
def latentRecord (τ : ℝ) (p : ℝ × ℝ) : RadarRecord :=
  ⟨(p.1 - |p.2|) / τ, (p.1 + |p.2|) / τ, decide (0 ≤ p.2)⟩

theorem latentRecord_null (τ : ℝ) (p : ℝ × ℝ) :
    (latentRecord τ p).null = ((p.1 - p.2) / τ, (p.1 + p.2) / τ) := by
  unfold latentRecord RadarRecord.null
  by_cases h : 0 ≤ p.2
  · simp [h, abs_of_nonneg h]
  · have h' : p.2 < 0 := not_le.1 h
    simp [h, abs_of_neg h']
    ring

/-- ★★ **The comparison**: the radar chart of the record is the event's time and place over the
tick. -/
theorem latentRecord_chart (τ : ℝ) (p : ℝ × ℝ) :
    (latentRecord τ p).chart = (p.1 / τ, p.2 / τ) := by
  rw [RadarRecord.chart, RadarRecord.time_eq_null, RadarRecord.place, latentRecord_null]
  refine Prod.ext ?_ ?_
  · show ((p.1 - p.2) / τ + (p.1 + p.2) / τ) / 2 = p.1 / τ
    ring
  · show ((p.1 + p.2) / τ - (p.1 - p.2) / τ) / 2 = p.2 / τ
    ring

theorem latentRecord_emit_le_ret {τ : ℝ} (hτ : 0 < τ) (p : ℝ × ℝ) :
    (latentRecord τ p).emit ≤ (latentRecord τ p).ret := by
  show (p.1 - |p.2|) / τ ≤ (p.1 + |p.2|) / τ
  exact div_le_div_of_nonneg_right (by linarith [abs_nonneg p.2]) hτ.le

/-- ★ **Elapsed time from counts**: an event on the observer's own line has `emit = ret`, the
elapsed time over the tick. -/
theorem latentRecord_own (τ t : ℝ) :
    (latentRecord τ (t, 0)).emit = t / τ ∧ (latentRecord τ (t, 0)).ret = t / τ := by
  simp [latentRecord]

end CSD.RecordLayer

end
