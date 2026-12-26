/-
Copyright (c) 2026 Zayn Blore. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zayn Blore
-/
module

public import CsdLean4.RecordLayer.ReceptionChartLinear

/-!
# The reception chart and the radar chart of one event agree within their errors

**Category:** 7-SigmaLayer (the record layer; the geometry half of records→spacetime).
BACKLOG #447, RS10, tasks 1 and 3, owed item (b). No new assumption; kinematics.

The library has two ways for a group of observers to place an event. By reception (UD-334,
UD-346): five clocks of the group record when a messenger from the event reaches them, and the
event is a point that fits the five readings. By radar (UD-415, #425): one observer records
when it sent a messenger and when the messenger came back. This file says that the two, applied
to one event, give the same time and the same distance within their errors.

* ★★★ `reception_and_radar_charts_agree` — **for an event at the group's origin: every point
  that fits five receptions within `e` has its time within `6 e + η` of the radar time and its
  distance from the radar observer within `18 e + η` of the radar distance**, `η` the error of
  the two radar readings.

## Exact scope

* **Kinematics, and not one run.** The five reception readings and the two radar readings are
  hypotheses here. A run on the torus family in which one event is read both ways, by the
  resting group and with the emission at the start of the flow, is
  `torus_reception_and_radar_one_run` (`RecordLayer/RadarReceptionOneRun.lean`, UD-449); it
  is for the resting group's places, not for the moving group's of this file.
* **The moving group's five places of UD-334**, the event at its origin, the radar observer at
  rest in the group.

References: `specs/BACKLOG.md` #447; `specs/unified-record-spacetime-plan.md` (UD-334, UD-346,
UD-415, UD-441); `RecordLayer/ReceptionChartLinear.lean` (`moving_chart_linear`, `FitsFive`,
`FiveReadingsNear`, `movPlaces`); `RecordLayer/RadarTrilateration.lean` (`radar_boostD`);
`RecordLayer/ReleasedRadarOpen.lean` (`released_radar_open`); `specs/future-work.md`.
-/

@[expose] public section

noncomputable section

namespace CSD.RecordLayer

/-- ★★★ **Two architectures, one event.** A group reads an event at its origin, at its time
`T₀`, in two ways. By reception: five clocks at the places `movPlaces Q` have readings within
`e ≤ 52 Q` of `T₀` plus their distances. By radar: an observer at the place `q` has an emission
reading within `η` of `T₀ − ‖q‖` and a return reading within `η` of `T₀ + ‖q‖`. Then for every
point `(T, y)` that fits the five receptions within `e`, the radar time `(τe + τr)/2` is within
`6 e + η` of `T` and the radar distance `(τr − τe)/2` is within `18 e + η` of the distance from
`y` to the observer. -/
theorem reception_and_radar_charts_agree {Q T T₀ e η τe τr : ℝ} {σ : Fin 5 → ℝ}
    {y q : EuclideanSpace ℝ (Fin 3)} (hQ : 0 < Q) (he : e ≤ 52 * Q)
    (hσ : FiveReadingsNear σ (movDists Q) T₀ e) (hf : FitsFive (movPlaces Q) σ e T y)
    (hτe : |τe - (T₀ - ‖q‖)| ≤ η) (hτr : |τr - (T₀ + ‖q‖)| ≤ η) :
    |(τe + τr) / 2 - T| ≤ 6 * e + η ∧ |(τr - τe) / 2 - ‖y - q‖| ≤ 18 * e + η := by
  obtain ⟨hy, hT⟩ := moving_chart_linear hQ he hσ hf
  have a := abs_le.1 hτe
  have b := abs_le.1 hτr
  have c := abs_le.1 hT
  have h1 : ‖y - q‖ ≤ ‖y‖ + ‖q‖ := norm_sub_le y q
  have h2 : ‖q‖ - ‖y‖ ≤ ‖y - q‖ := by
    have := norm_sub_norm_le q y
    rwa [norm_sub_rev] at this
  constructor <;> rw [abs_le] <;> constructor <;> linarith [a.1, a.2, b.1, b.2, c.1, c.2]

end CSD.RecordLayer

end
