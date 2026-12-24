/-
Copyright (c) 2026 Zayn Blore. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zayn Blore
-/
module

public import CsdLean4.RecordLayer.SharedObserverGeometry
public import CsdLean4.RecordLayer.RecordSignalSpeed

/-!
# The test of the unit on an arena: the wall run's two clocks

**Category:** 7-SigmaLayer (the record layer). BACKLOG #447, RS8 ("Operational reconstruction of
coordinates"): the test of the unit read off a run. Obligations UO-28 and UO-32. Assumptions of
the wall run (UA-4, UA-7, UA-8, UA-12, UA-18); no new assumption.

`RecordLayer/RecordSignalSpeed.lean` shows, against a latent model, that two clocks of one
construction in relative motion are found to tick alike by the exchange of records exactly
when the signal used has the limiting speed. The wall run of #423 has two such clocks (both
count in the unit `2π/R₀`), in relative motion, one signal (the messenger), and one event read
by both with their meeting as the common start of the counts. Here the test is read off it.

With a common start of the counts, the two scales of
`RecordLayer/RecordCoordinateReconstruction.lean` are the ratios of the two observers' outgoing
counts and of their incoming counts, and their product, the square of the tick ratio read, is
the ratio of the two intervals (`wall_scales_mul`).

* `wallRest`, `wallMoving` — the two observers' records of the relay event, made of the run's
  five tick counts;
* ★ `radarInterval_restEvent`, ★ `radarInterval_movingEvent` — the two intervals of the wall
  run are those records' intervals in the unit `2π/R₀`;
* ★ `wall_scales_mul` — the product of the two scales is the ratio of the two intervals;
* ★★★ `WallRadarGeometry.unit_test` — **for every run that satisfies the wall run's geometry
  statement, the square of the tick ratio read from the two clocks' records of the relay event
  is within `Err / I` of `1`**, where `I` is the rest clock's interval and `Err` the bound of
  the geometry statement. `csd_operational_lorentz_from_records` with
  `WallRadarLorentz.geometry` gives such runs, with `Err / I` tending to `0` along the family
  (`radar_interval_error_relative`).

## Exact scope

* **One event.** With the meeting as the common start of the counts, the one event fixes the
  two scales and nothing is left to test them. What is read is that their product is `1`
  within the error: the two clocks of one construction tick alike when compared through the
  messenger. By `medium_tickRatio_eq_iff` that is what a signal at the limiting speed gives;
  the converse on the arena, a bound on the messenger's speed from this reading, is not drawn.
* **The statement is conditional on the geometry statement** of the wall run, which the corpus
  proves for the family of UD-201 to UD-205.
* **The relay event of the wall run** is the messenger's reflection at the wall; criterion 2 of
  §9.6 is not met by it.

References: `specs/BACKLOG.md` #447 (RS8), #423; `specs/unified-record-spacetime-plan.md` (UO-28,
UO-32, §9.6, §9.7, UD-201 to UD-205, UD-305); `RecordLayer/UnifiedRadarGeometry.lean`
(`WallRadarGeometry`, `WallRadarLorentz.geometry`, `csd_operational_lorentz_from_records`,
`radar_interval_error_relative`); `RecordLayer/SharedObserverGeometry.lean`
(`restEvent_eq_chart`, `movingEvent_eq_chart`); `RecordLayer/RecordSignalSpeed.lean`
(`medium_tickRatio_eq_iff`); `specs/future-work.md`.
-/

@[expose] public section

noncomputable section

open CSD.LF4

namespace CSD.RecordLayer

/-- The rest clock's record of the relay event: both counts are `N_ρ − N_m`. -/
def wallRest (Nρ Nm : ℕ) : RadarRecord := ⟨(Nρ : ℝ) - Nm, (Nρ : ℝ) - Nm, true⟩

/-- The moving clock's record of the relay event: the counts `N_e − N_μ` and
`N_e + N_r − N_μ`, received at the backward detector. -/
def wallMoving (Ne Nr Nμ : ℕ) : RadarRecord := ⟨(Ne : ℝ) - Nμ, (Ne : ℝ) + Nr - Nμ, false⟩

/-- ★ The rest clock's interval of the wall run is its record's interval in the unit `2π/R₀`. -/
theorem radarInterval_restEvent (R₀ : ℝ) (Nρ Nm : ℕ) :
    radarInterval (restEvent R₀ Nρ Nm) = (2 * Real.pi / R₀) ^ 2 * (wallRest Nρ Nm).interval := by
  unfold radarInterval restEvent wallRest RadarRecord.interval
  simp only
  ring

/-- ★ The moving clock's interval of the wall run is its record's interval in the unit
`2π/R₀`. -/
theorem radarInterval_movingEvent (R₀ : ℝ) (Ne Nr Nμ : ℕ) :
    radarInterval (movingEvent R₀ Ne Nr Nμ)
      = (2 * Real.pi / R₀) ^ 2 * (wallMoving Ne Nr Nμ).interval := by
  unfold radarInterval movingEvent wallMoving RadarRecord.interval
  simp only
  ring

/-- ★ **With a common start of the counts, the product of the two scales is the ratio of the two
intervals.** -/
theorem wall_scales_mul (r r' : RadarRecord) :
    (r'.null.1 / r.null.1) * (r'.null.2 / r.null.2) = r'.interval / r.interval := by
  unfold RadarRecord.null RadarRecord.interval
  cases r.fwd <;> cases r'.fwd <;> simp <;> ring

/-- A ratio is near `1` when the two numbers, in one unit, are near each other. -/
theorem abs_ratio_sub_one_le_of_unit {lam2 x y Err : ℝ} (h : |lam2 * y - lam2 * x| ≤ Err)
    (hpos : 0 < lam2 * x) : |y / x - 1| ≤ Err / (lam2 * x) := by
  have hx : x ≠ 0 := fun e => by
    rw [e, mul_zero] at hpos
    exact lt_irrefl _ hpos
  have hl : lam2 ≠ 0 := fun e => by
    rw [e, zero_mul] at hpos
    exact lt_irrefl _ hpos
  have e : y / x - 1 = (lam2 * y - lam2 * x) / (lam2 * x) := by
    field_simp
  rw [e, abs_div, abs_of_pos hpos]
  exact div_le_div_of_nonneg_right h hpos.le

/-- ★★★ **The test of the unit on the wall run.** For every run that satisfies the wall run's
geometry statement, at every choice of the five reading times there are five tick counts such
that, when the rest clock's interval `I` of the relay event is positive, the ratio of the two
clocks' record intervals (the square of the tick ratio read) is within `Err / I` of `1`. -/
theorem WallRadarGeometry.unit_test {M : ℕ}
    {run : ∀ {D : ℕ}, ((ZMod (M + 1) × Fin 2) × (((ZMod (M + 1) × Fin 2) × Fin 2)
      × ((ZMod (M + 1) × Fin 2) × Fin 2)) ≃ Fin (D + 1)) → ℝ → PentaSigma D}
    {R₀ v tb t3 t4 t5 tbM tcM tbR tcR E₁ E₂ T₀ B : ℝ}
    (H : WallRadarGeometry M run R₀ v tb t3 t4 t5 tbM tcM tbR tcR E₁ E₂ T₀ B) :
    ∀ (D : ℕ) (e : (ZMod (M + 1) × Fin 2) × (((ZMod (M + 1) × Fin 2) × Fin 2)
        × ((ZMod (M + 1) × Fin 2) × Fin 2)) ≃ Fin (D + 1)),
      ∀ se, tb ≤ se → se ≤ t3 → ∀ sr, t4 ≤ sr → sr ≤ t5 → ∀ sμ, tbM ≤ sμ → sμ ≤ tcM →
      ∀ sρ, tbR ≤ sρ → sρ ≤ tcR → ∀ sm, tbM ≤ sm → sm ≤ tcM →
      ∃ Ne Nr Nμ Nρ Nm : ℕ,
        IsTickCount {x : PentaSigma D | x.1.1.1.1.2 ∈ readyArc 2}
            {x : PentaSigma D | x.1.1.1.1.2 ∈ displayArc} (run e) se Ne
          ∧ IsTickCount {x : PentaSigma D | x.1.1.1.2 ∈ readyArc 2}
            {x : PentaSigma D | x.1.1.1.2 ∈ displayArc} (run e) sr Nr
          ∧ IsTickCount {x : PentaSigma D | x.1.1.2 ∈ readyArc 2}
            {x : PentaSigma D | x.1.1.2 ∈ displayArc} (run e) sμ Nμ
          ∧ IsTickCount {x : PentaSigma D | x.1.2 ∈ readyArc 2}
            {x : PentaSigma D | x.1.2 ∈ displayArc} (run e) sρ Nρ
          ∧ IsTickCount {x : PentaSigma D | x.2 ∈ readyArc 2}
            {x : PentaSigma D | x.2 ∈ displayArc} (run e) sm Nm
          ∧ (0 < radarInterval (restEvent R₀ Nρ Nm) →
            |(wallMoving Ne Nr Nμ).interval / (wallRest Nρ Nm).interval - 1|
              ≤ (E₁ * (2 * ((|T₀| + B) / Real.sqrt (1 - v ^ 2)) + E₁)
                  + E₂ * (2 * ((|T₀| + B) / Real.sqrt (1 - v ^ 2)) + E₂))
                / radarInterval (restEvent R₀ Nρ Nm)) := by
  intro D e se a1 a2 sr a3 a4 sμ a5 a6 sρ a7 a8 sm a9 a10
  obtain ⟨Ne, Nr, Nμ, Nρ, Nm, c1, c2, c3, c4, c5, -, -, -, c9⟩ :=
    H D e se a1 a2 sr a3 a4 sμ a5 a6 sρ a7 a8 sm a9 a10
  refine ⟨Ne, Nr, Nμ, Nρ, Nm, c1, c2, c3, c4, c5, fun hpos => ?_⟩
  rw [radarInterval_movingEvent, radarInterval_restEvent] at c9
  rw [radarInterval_restEvent] at hpos ⊢
  exact abs_ratio_sub_one_le_of_unit c9 hpos

end CSD.RecordLayer

end
