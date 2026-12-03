/-
Copyright (c) 2026 Zayn Blore. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zayn Blore
-/
module

public import CsdLean4.RecordLayer.UnifiedRadarGeometry

/-!
# The relative velocity read from radar counts, on the wall run

**Category:** 7-SigmaLayer (the record layer). BACKLOG #437 (obligation UO-28, the relative
velocity from records; links L3 and L4 of the skeleton,
`specs/unified-record-spacetime-plan.md` §9.1; route (γ8o) of the task plans; contract
UD-305).

In `csd_operational_lorentz_from_records` (UD-201, UD-202) the Lorentz statement compares
two observers' coordinates of one event for the velocity `v = vRel 1 1 (1/2)`, the band
velocity of the moving clock's prepared momentum. That number is the arena's and no record
holds it. But the five counts of that run already contain a radar reading of one clock by
the other at **two events**: the meeting of the two clocks, which both read, and the relay
event at the rest clock's place, which the moving clock reads by radar (emission and return).
The moving observer's coordinates of the relay event, taken from the meeting, are
`movingEvent`: a time and a distance on its own clock. Their ratio is the rest clock's
velocity as the moving clock reads it. Here that ratio, a function of three counts, takes the
place of `v`:

* it is within `107/k` of `v` (**the reading agrees with the band velocity, as a theorem**);
* the boost by it of the rest observer's coordinates of the relay event is within
  `2400 K/k` of the moving observer's radar coordinates, in both components (**the Lorentz
  statement with no velocity supplied**).

The second is the equality of the two observers' intervals, which UD-202 has, read as a
statement about a boost: with the velocity taken from the radar pair `(t', x')` itself, the
boost of `(T, 0)` is `(t', x')` exactly when `T² = t'² − x'²`.

* `radarVelocity` — distance over time of a radar pair;
* ★★ `radarVelocity_sub_le` — if the boost by `v` of `(T, 0)` is within `E₁`, `E₂` of
  `(t', x')` and `|T| ≥ L > E₁`, then `|t'| ≥ L − E₁`, `T` and `t'` have one sign, and
  `x'/t'` is within `(E₁ + E₂)/(L − E₁)` of `v`;
* ★★ `boost_radarVelocity_sub_le` — if `t'² − x'²` is within `EI` of `T²`, `|T| ≥ L`, `T`
  and `t'` have one sign and `|x'/t'| ≤ w < 1`, then the boost by `x'/t'` of `(T, 0)` is
  within `EI/(L (1 − w²))` of `(t', x')` in both components;
* `WallRadarRead` — the statement for a run on the walled chain: five counts, the read
  velocity within `ε` of `v`, the boost by the read velocity within `δ`;
* ★★ `WallRadarGeometry.readVelocity` — from the operational geometry of a run;
* ★★★ `csd_operational_lorentz_velocity_read` — for the family of UD-201 with `k ≥ 1000`,
  from every start of the same open set of positive measure: the read velocity is within
  `107/k` of `vRel 1 1 (1/2)`, and the boost by the read velocity of the rest observer's
  coordinates is within `2400 K/k` of the moving observer's;
* `radar_read_error_relative`, `tendsto_radar_velocity_error`,
  `tendsto_radar_read_error_relative` — `2400 K/k` is `2400/(π k)` of the distance `π K`;
  both errors tend to `0` along the family.

## Honest scope

⚠️ **The wall run, not the released return.** The run is UD-201's: a messenger reflected by
a wall, a clock at rest at the far wall, a moving clock. It is not the arena of UD-303 or
UD-304. The `3/5` of those two is still supplied: UA-12's device there is in one momentum
mode and has no place, so no radar can be run on it.

⚠️ **The velocity is read from one meeting and one event.** The two events are the meeting
of the two clocks and the relay event. The meeting is where the two worldlines cross, and
both clocks' readings there are subtracted (`restEvent`, `movingEvent`); no clock is assumed
to read zero there. There is no second relay event, so the reading is one ratio and is not
checked against another.

⚠️ **It is the moving clock that reads.** The rest clock runs no radar in this run: its two
counts are at its own place. So there is no reciprocity statement: the velocity of the
moving clock as the rest clock would read it is not in the run.

⚠️ **The second statement is the common interval again.** With the velocity read from the
radar pair, the two components of the boost carry the content of one equation,
`T² = t'² − x'²`. The first statement, that the reading agrees with the band velocity, is
the other equation of UD-202's pair. Nothing is proved here that UD-201 and UD-202 do not
imply; what changes is that no number of the arena appears in the Lorentz statement.

⚠️ **The clock's unit is still supplied.** `restEvent` and `movingEvent` convert counts with
`2π/R₀`, `R₀` the rest clock's rate, a number of the arena. The read velocity is a ratio and
does not depend on it; the boost's two components do, by a common factor.

⚠️ **`k ≥ 1000`**, against `k ≥ 100` in UD-201: the reading's error `302/(3k − 151)` must
leave the read velocity below `3/5`. **One family, one velocity, one distance**; a wall;
`1 + 1`; flow times in the windows; everything else as UD-201 to UD-205.

No new assumption: the statement is a consequence of `csd_operational_lorentz_from_records`.

References: `specs/BACKLOG.md` #437, #402, #432; `specs/unified-record-spacetime-plan.md`
(UA-18, UO-28, UO-30, UD-201, UD-202, UD-203, UD-305; §9.1, L3, L4);
`specs/unified-records-spacetime-task-plans.md` (§9, route (γ8o));
`RecordLayer/UnifiedRadarGeometry.lean` (`restEvent`, `movingEvent`, `radarInterval`,
`WallRadarGeometry`, `csd_operational_lorentz_from_records`, `radar_rest_time_ge`,
`radar_interval_error_le`); `RecordLayer/GalileanTransformation.lean` (`lorentzBoost`);
`RecordLayer/UnifiedEmissionValues.lean` (`vRel_half_one`); `specs/future-work.md`.
-/

@[expose] public section

noncomputable section

open CSD.CV CSD.LF4 Filter Topology

namespace CSD.RecordLayer

/-! ### The velocity of a radar pair -/

/-- **The velocity read from a radar pair** (time, place): the place over the time. -/
def radarVelocity (p : ℝ × ℝ) : ℝ := p.2 / p.1

/-- The boost by `−v` of an event at the observer's own place. -/
theorem lorentzBoost_neg_own_place {v : ℝ} (T : ℝ) :
    lorentzBoost 1 (-v) (T, 0)
      = (T / Real.sqrt (1 - v ^ 2), v * (T / Real.sqrt (1 - v ^ 2))) := by
  simp only [lorentzBoost]
  rw [show (1 : ℝ) - (-v) ^ 2 / 1 ^ 2 = 1 - v ^ 2 by ring]
  refine Prod.ext ?_ ?_
  · show (T - -v * 0 / 1 ^ 2) / Real.sqrt (1 - v ^ 2) = T / Real.sqrt (1 - v ^ 2)
    ring
  · show (0 - -v * T) / Real.sqrt (1 - v ^ 2) = v * (T / Real.sqrt (1 - v ^ 2))
    ring

/-- ★★ **The velocity read from the radar pair is the velocity of the boost, within the
errors.** If the boost by `v` of `(T, 0)` is within `E₁`, `E₂` of `(t', x')`, and
`|T| ≥ L > E₁`: then `|t'| ≥ L − E₁`, `T` and `t'` have one sign, and `x'/t'` is within
`(E₁ + E₂)/(L − E₁)` of `v`. -/
theorem radarVelocity_sub_le {T t' x' v E₁ E₂ L : ℝ} (hv : |v| < 1) (hL : L ≤ |T|)
    (hE : E₁ < L)
    (h1 : |(lorentzBoost 1 (-v) (T, 0)).1 - t'| ≤ E₁)
    (h2 : |(lorentzBoost 1 (-v) (T, 0)).2 - x'| ≤ E₂) :
    L - E₁ ≤ |t'| ∧ 0 < T * t' ∧ |x' / t' - v| ≤ (E₁ + E₂) / (L - E₁) := by
  have hv2 : v ^ 2 < 1 := (sq_lt_one_iff_abs_lt_one v).2 hv
  have hσ : 0 < Real.sqrt (1 - v ^ 2) := Real.sqrt_pos.2 (by linarith only [hv2])
  have hσ1 : Real.sqrt (1 - v ^ 2) ≤ 1 :=
    (Real.sqrt_le_sqrt (by nlinarith only [sq_nonneg v] : 1 - v ^ 2 ≤ 1)).trans_eq
      Real.sqrt_one
  rw [lorentzBoost_neg_own_place] at h1 h2
  obtain ⟨a, ha⟩ : ∃ a : ℝ, a = T / Real.sqrt (1 - v ^ 2) := ⟨_, rfl⟩
  rw [← ha] at h1 h2
  change |a - t'| ≤ E₁ at h1
  change |v * a - x'| ≤ E₂ at h2
  have hT : T = a * Real.sqrt (1 - v ^ 2) := by
    rw [ha, div_mul_cancel₀ _ hσ.ne']
  have haL : L ≤ |a| := by
    rw [ha, abs_div, abs_of_pos hσ]
    exact hL.trans ((le_div_iff₀ hσ).2 (mul_le_of_le_one_right (abs_nonneg T) hσ1))
  have hE0 : 0 ≤ E₁ := (abs_nonneg _).trans h1
  have hE2 : 0 ≤ E₂ := (abs_nonneg _).trans h2
  have ht : L - E₁ ≤ |t'| := by
    have h := abs_sub_abs_le_abs_sub a t'
    linarith only [h, h1, haL]
  have ht0 : 0 < |t'| := lt_of_lt_of_le (by linarith only [hE]) ht
  obtain ⟨p1, p2⟩ := abs_le.1 h1
  have hat : 0 < a * t' := by
    rcases abs_cases a with ⟨e, h0⟩ | ⟨e, h0⟩
    · have ha0 : 0 < a := by linarith only [e, haL, hE, hE0]
      exact mul_pos ha0 (by linarith only [e, haL, hE, p2])
    · exact mul_pos_of_neg_of_neg h0 (by linarith only [e, haL, hE, p1])
  refine ⟨ht, ?_, ?_⟩
  · rw [hT, mul_right_comm]
    exact mul_pos hat hσ
  · have ht' : t' ≠ 0 := abs_pos.1 ht0
    have e : x' / t' - v = (x' - v * t') / t' := by
      field_simp
    have hnum : |x' - v * t'| ≤ E₁ + E₂ := by
      have e2 : x' - v * t' = -(v * a - x') + v * (a - t') := by ring
      rw [e2]
      refine (abs_add_le _ _).trans ?_
      rw [abs_neg, abs_mul]
      have h3 : |v| * |a - t'| ≤ 1 * E₁ := mul_le_mul hv.le h1 (abs_nonneg _) zero_le_one
      linarith only [h2, h3]
    rw [e, abs_div]
    exact div_le_div₀ (by linarith only [hE0, hE2]) hnum (by linarith only [hE]) ht

/-- ★★ **The boost by the read velocity.** If `t'² − x'²` is within `EI` of `T²`,
`|T| ≥ L > 0`, `T` and `t'` have one sign and `|x'/t'| ≤ w < 1`: then the boost by `x'/t'`
of `(T, 0)` is within `EI/(L (1 − w²))` of `(t', x')`, in both components. -/
theorem boost_radarVelocity_sub_le {T t' x' w EI L : ℝ} (hL0 : 0 < L) (hL : L ≤ |T|)
    (hs : 0 < T * t') (hu : |x' / t'| ≤ w) (hw : w < 1)
    (hI : |t' ^ 2 - x' ^ 2 - T ^ 2| ≤ EI) :
    |(lorentzBoost 1 (-(x' / t')) (T, 0)).1 - t'| ≤ EI / (L * (1 - w ^ 2))
      ∧ |(lorentzBoost 1 (-(x' / t')) (T, 0)).2 - x'| ≤ EI / (L * (1 - w ^ 2)) := by
  have ht' : t' ≠ 0 := fun h => by
    rw [h, mul_zero] at hs
    exact lt_irrefl _ hs
  obtain ⟨u, hud⟩ : ∃ u : ℝ, u = x' / t' := ⟨_, rfl⟩
  rw [← hud] at hu ⊢
  have hx : x' = u * t' := by
    rw [hud, div_mul_cancel₀ _ ht']
  have hw0 : 0 ≤ w := (abs_nonneg _).trans hu
  have hu2 : u ^ 2 ≤ w ^ 2 := by
    rw [← sq_abs u]
    exact pow_le_pow_left₀ (abs_nonneg u) hu 2
  have hw2 : w ^ 2 < 1 := by nlinarith only [hw, hw0]
  have hu1 : |u| < 1 := lt_of_le_of_lt hu hw
  have hσ : 0 < Real.sqrt (1 - u ^ 2) := Real.sqrt_pos.2 (by linarith only [hu2, hw2])
  have hσ1 : Real.sqrt (1 - u ^ 2) ≤ 1 :=
    (Real.sqrt_le_sqrt (by nlinarith only [sq_nonneg u] : 1 - u ^ 2 ≤ 1)).trans_eq
      Real.sqrt_one
  have hσ2 : Real.sqrt (1 - u ^ 2) ^ 2 = 1 - u ^ 2 :=
    Real.sq_sqrt (by linarith only [hu2, hw2])
  have hσw : 1 - w ^ 2 ≤ Real.sqrt (1 - u ^ 2) := by
    nlinarith only [hσ, hσ1, hσ2, hu2]
  have hEI : 0 ≤ EI := (abs_nonneg _).trans hI
  rw [lorentzBoost_neg_own_place]
  obtain ⟨P, hP⟩ : ∃ P : ℝ, P = t' * Real.sqrt (1 - u ^ 2) := ⟨_, rfl⟩
  have hTP : 0 < T * P := by
    rw [hP, ← mul_assoc]
    exact mul_pos hs hσ
  have hprod : (T - P) * (T + P) = -(t' ^ 2 - x' ^ 2 - T ^ 2) := by
    have e : P ^ 2 = t' ^ 2 * (1 - u ^ 2) := by
      rw [hP, mul_pow, hσ2]
    rw [hx]
    linear_combination -e
  have hsum : |T| ≤ |T + P| := by
    rw [← sq_le_sq]
    nlinarith only [hTP, sq_nonneg P]
  have hdiff : |T - P| ≤ EI / L := by
    rw [le_div_iff₀ hL0]
    have h := congrArg abs hprod
    rw [abs_mul, abs_neg] at h
    calc |T - P| * L ≤ |T - P| * |T + P| :=
          mul_le_mul_of_nonneg_left (hL.trans hsum) (abs_nonneg _)
      _ = |t' ^ 2 - x' ^ 2 - T ^ 2| := h
      _ ≤ EI := hI
  have hF : |T / Real.sqrt (1 - u ^ 2) - t'| ≤ EI / (L * (1 - w ^ 2)) := by
    have e : T / Real.sqrt (1 - u ^ 2) - t' = (T - P) / Real.sqrt (1 - u ^ 2) := by
      rw [hP]
      field_simp
    rw [e, abs_div, abs_of_pos hσ, ← div_div]
    exact div_le_div₀ (div_nonneg hEI hL0.le) hdiff (by linarith only [hw2]) hσw
  refine ⟨hF, ?_⟩
  show |u * (T / Real.sqrt (1 - u ^ 2)) - x'| ≤ EI / (L * (1 - w ^ 2))
  have e : u * (T / Real.sqrt (1 - u ^ 2)) - x'
      = u * (T / Real.sqrt (1 - u ^ 2) - t') := by
    rw [hx]
    ring
  rw [e, abs_mul]
  calc |u| * |T / Real.sqrt (1 - u ^ 2) - t'|
      ≤ 1 * |T / Real.sqrt (1 - u ^ 2) - t'| :=
        mul_le_mul_of_nonneg_right hu1.le (abs_nonneg _)
    _ ≤ EI / (L * (1 - w ^ 2)) := by
        rw [one_mul]
        exact hF

/-! ### The read velocity on the walled chain -/

/-- **The Lorentz statement of a run on the walled chain with the velocity read from the
counts.** For every labelling of the carrier's basis and every choice of flow times in the
five reading windows, the five pointers of `run` have counts such that: the velocity read
from the moving observer's radar coordinates of the relay event (`radarVelocity` of
`movingEvent`) is within `ε` of `v`; and the boost by the read velocity of the rest
observer's coordinates of the relay event (`restEvent`) is within `δ` of the moving
observer's radar coordinates, component by component. -/
def WallRadarRead (M : ℕ)
    (run : ∀ {D : ℕ}, ((ZMod (M + 1) × Fin 2) × (((ZMod (M + 1) × Fin 2) × Fin 2)
      × ((ZMod (M + 1) × Fin 2) × Fin 2)) ≃ Fin (D + 1)) → ℝ → PentaSigma D)
    (R₀ v tb t3 t4 t5 tbM tcM tbR tcR ε δ : ℝ) : Prop :=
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
      ∧ |radarVelocity (movingEvent R₀ Ne Nr Nμ) - v| ≤ ε
      ∧ |(lorentzBoost 1 (-radarVelocity (movingEvent R₀ Ne Nr Nμ)) (restEvent R₀ Nρ Nm)).1
          - (movingEvent R₀ Ne Nr Nμ).1| ≤ δ
      ∧ |(lorentzBoost 1 (-radarVelocity (movingEvent R₀ Ne Nr Nμ)) (restEvent R₀ Nρ Nm)).2
          - (movingEvent R₀ Ne Nr Nμ).2| ≤ δ

/-- ★★ **From the operational geometry of a run to the read velocity.** If the rest
observer's time is at least `L > E₁` in size whenever it is within `B` of `T₀`, the reading's
error `(E₁ + E₂)/(L − E₁)` is at most `ε`, `|v| + ε ≤ w < 1`, and the interval's error is at
most `EI` with `EI/(L (1 − w²)) ≤ δ`: the run has the Lorentz statement with the velocity
read from its counts. -/
theorem WallRadarGeometry.readVelocity {M : ℕ}
    {run : ∀ {D : ℕ}, ((ZMod (M + 1) × Fin 2) × (((ZMod (M + 1) × Fin 2) × Fin 2)
      × ((ZMod (M + 1) × Fin 2) × Fin 2)) ≃ Fin (D + 1)) → ℝ → PentaSigma D}
    {R₀ v tb t3 t4 t5 tbM tcM tbR tcR E₁ E₂ T₀ B : ℝ}
    (H : WallRadarGeometry M run R₀ v tb t3 t4 t5 tbM tcM tbR tcR E₁ E₂ T₀ B) (hv : |v| < 1)
    {L w ε δ EI : ℝ} (hL0 : 0 < L) (hL : ∀ T : ℝ, |T - T₀| ≤ B → L ≤ |T|) (hE : E₁ < L)
    (hε : (E₁ + E₂) / (L - E₁) ≤ ε) (hw : |v| + ε ≤ w) (hw1 : w < 1)
    (hEI : E₁ * (2 * ((|T₀| + B) / Real.sqrt (1 - v ^ 2)) + E₁)
      + E₂ * (2 * ((|T₀| + B) / Real.sqrt (1 - v ^ 2)) + E₂) ≤ EI)
    (hδ : EI / (L * (1 - w ^ 2)) ≤ δ) :
    WallRadarRead M run R₀ v tb t3 t4 t5 tbM tcM tbR tcR ε δ := by
  intro D e se a1 a2 sr a3 a4 sμ a5 a6 sρ a7 a8 sm a9 a10
  obtain ⟨Ne, Nr, Nμ, Nρ, Nm, c1, c2, c3, c4, c5, d6, d7, d0, d8⟩ :=
    H D e se a1 a2 sr a3 a4 sμ a5 a6 sρ a7 a8 sm a9 a10
  refine ⟨Ne, Nr, Nμ, Nρ, Nm, c1, c2, c3, c4, c5, ?_⟩
  have er : restEvent R₀ Nρ Nm = ((restEvent R₀ Nρ Nm).1, 0) := rfl
  obtain ⟨T, hT⟩ : ∃ T : ℝ, T = (restEvent R₀ Nρ Nm).1 := ⟨_, rfl⟩
  obtain ⟨t', ht'⟩ : ∃ t' : ℝ, t' = (movingEvent R₀ Ne Nr Nμ).1 := ⟨_, rfl⟩
  obtain ⟨x', hx'⟩ : ∃ x' : ℝ, x' = (movingEvent R₀ Ne Nr Nμ).2 := ⟨_, rfl⟩
  rw [er, ← hT, ← ht'] at d6
  rw [er, ← hT, ← hx'] at d7
  rw [← hT] at d0
  have hI : |t' ^ 2 - x' ^ 2 - T ^ 2| ≤ EI := by
    refine le_trans (le_of_eq ?_) (d8.trans hEI)
    unfold radarInterval
    rw [er, ← hT, ← ht', ← hx']
    congr 1
    show t' ^ 2 - x' ^ 2 - T ^ 2 = t' ^ 2 - x' ^ 2 - (T ^ 2 - (0 : ℝ) ^ 2)
    ring
  have hLT := hL T d0
  obtain ⟨-, hs, hread⟩ := radarVelocity_sub_le hv hLT hE d6 d7
  have hread' : |x' / t' - v| ≤ ε := hread.trans hε
  have hu : |x' / t'| ≤ w := by
    have h := abs_sub_abs_le_abs_sub (x' / t') v
    linarith only [h, hread', hw]
  obtain ⟨b1, b2⟩ := boost_radarVelocity_sub_le hL0 hLT hs hu hw1 hI
  have ev : radarVelocity (movingEvent R₀ Ne Nr Nμ) = x' / t' := by
    rw [radarVelocity, ← ht', ← hx']
  rw [ev, er, ← hT, ← ht', ← hx']
  exact ⟨hread', b1.trans hδ, b2.trans hδ⟩

/-- ★★★ **The Lorentz statement from records with the velocity read from the counts.** For
every `k ≥ 1000` and every ring with an even number `M + 1 = 2H` of sites,
`M ≥ 210000 N³`, `N = 10¹⁶ k⁴`: the walled chain's run of
`csd_operational_lorentz_from_records`, with its strengths and its open set `U` of the five
pointers' angles, of positive measure and containing the start `(1/12, 0)` of every pointer.
From every point of `U`, at every choice of flow times in the five reading windows, the five
pointers have counts such that: the velocity read from the moving observer's radar
coordinates of the relay event, the distance over the time, both taken from the meeting, is
within `107/k` of `vRel 1 1 (1/2)`; and the boost by that read velocity of the rest
observer's coordinates of the relay event is within `2400 K/k` of the moving observer's
radar coordinates, in both components. -/
theorem csd_operational_lorentz_velocity_read {k : ℕ} (hk : 1000 ≤ k) {M H : ℕ}
    (hM : 210000 * wallN k ^ 2 * wallN k ≤ M) (hH : M + 1 = 2 * H) :
    ∃ (hψ : oddWall (L := M + 1) 1 (wallMu k) (ringLen (1200 * wallN k * wallN k))
          (Finset.Ico (600 * (wallN k : ℤ) * wallN k) (600 * (wallN k : ℤ) * wallN k + wallN k))
          (flatAmpN (wallN k)) (radarRateB k * radarTau k M / radarRateA k) ≠ 0)
      (gA gB : ℝ)
      (hΨA : devicePacket (L := M + 1) (ringHop (1200 * wallN k * wallN k) M) 1
        (1 + wallGap k) (wallWindow (wallN k) ∪ negWin (wallWindow (wallN k)))
        (oddExt (wallWindow (wallN k)) (flatAmpN (wallN k)))
        (-(Real.pi / (2 * ringRate (1200 * wallN k * wallN k) M 0 (wallGap k)))) ≠ 0)
      (hΨB : devicePacket (L := M + 1) (ringHop (1200 * wallN k * wallN k) M) 1
        (1 + wallGap k) (flatWindow (wallN k) (wallN k) ∪ negWin (flatWindow (wallN k) (wallN k)))
        (oddExt (flatWindow (wallN k) (wallN k)) (flatAmpN (wallN k)))
        (-(Real.pi / (2 * ringRate (1200 * wallN k * wallN k) M (1 / 2) (wallGap k)))) ≠ 0)
      (U : Set (KTorus × KTorus × KTorus × KTorus × KTorus)),
      IsOpen U ∧ 0 < MeasureTheory.volume U
      ∧ (((((1 / 12 : ℝ) : CircleFibre)), (0 : AddCircle (1 : ℝ))),
          ((((1 / 12 : ℝ) : CircleFibre)), (0 : AddCircle (1 : ℝ))),
          ((((1 / 12 : ℝ) : CircleFibre)), (0 : AddCircle (1 : ℝ))),
          ((((1 / 12 : ℝ) : CircleFibre)), (0 : AddCircle (1 : ℝ))),
          ((((1 / 12 : ℝ) : CircleFibre)), (0 : AddCircle (1 : ℝ)))) ∈ U
      ∧ ∀ Θ ∈ U, WallRadarRead M
          (fun e => wallRunAt (wallN k) (wallN k) M (wallMu k) (wallGap k) (3 * wallDelta k)
            gA gB e (chainRay _ hψ)
            (deviceRay (deviceShift (H : ZMod (M + 1)) _)
              (deviceShift_ne_zero (H : ZMod (M + 1)) hΨA)) (deviceRay _ hΨB)
            Θ.1 Θ.2.1 Θ.2.2.1 Θ.2.2.2.1 Θ.2.2.2.2)
          (ringRate (1200 * wallN k * wallN k) M 0 (wallGap k)) (vRel 1 1 (1 / 2))
          (famTb k) (famT3 k) (famT4 k) (famT5 k) (famTbM k M) (famTcM k M) (famTbR k M)
          (famTcR k M) (107 / (k : ℝ)) (2400 * (wallK k / k)) := by
  have hk' : 100 ≤ k := by omega
  obtain ⟨hψ, gA, gB, hΨA, hΨB, U, -, -, -, -, hU, hpos, hmem, -, hgeo⟩ :=
    csd_operational_lorentz_from_records hk' hM hH
  refine ⟨hψ, gA, gB, hΨA, hΨB, U, hU, hpos, hmem, fun Θ hΘ => ?_⟩
  have hK0 : 0 < wallK k := (radar_family_rates hk' 0).1
  have hX : (1000 : ℝ) ≤ k := by exact_mod_cast hk
  have hX0 : (0 : ℝ) < k := by linarith only [hX]
  have hv := vRel_half_one
  obtain ⟨q, hq⟩ : ∃ q : ℝ, q = wallK k / k := ⟨_, rfl⟩
  have hq0 : 0 < q := by
    rw [hq]
    exact div_pos hK0 hX0
  have hqK : 1000 * q ≤ wallK k := by
    rw [hq, mul_div_assoc']
    rw [div_le_iff₀ hX0]
    nlinarith only [hX, hK0]
  have hqk : q / k ≤ q / 1000 := div_le_div_of_nonneg_left hq0.le (by norm_num) hX
  have h107 : 107 / (k : ℝ) ≤ 107 / 1000 :=
    div_le_div_of_nonneg_left (by norm_num) (by norm_num) hX
  refine (hgeo Θ hΘ).readVelocity (L := 3 * wallK k) (w := 3 / 5)
    (EI := 4600 * (wallK k ^ 2 / k))
    (by rw [abs_of_pos hv.1]; linarith only [hv.2]) (by linarith only [hK0])
    (fun T hT => (radar_rest_time_ge hk' hT).1) ?_ ?_ ?_ (by norm_num)
    (radar_interval_error_le hk') ?_
  · rw [← hq]
    linarith only [hqK, hq0]
  · rw [← hq, div_le_iff₀ (by linarith only [hqK, hq0])]
    have e : 107 / (k : ℝ) * (3 * wallK k - 151 * q) = 321 * q - 16157 * (q / k) := by
      rw [hq]
      field_simp
      ring
    rw [e]
    linarith only [hqk, hq0]
  · rw [abs_of_pos hv.1]
    linarith only [hv.2, h107]
  · rw [div_le_iff₀ (by nlinarith only [hK0])]
    have e : 2400 * (wallK k / k) * (3 * wallK k * (1 - (3 / 5 : ℝ) ^ 2))
        = 4608 * (wallK k ^ 2 / k) := by
      field_simp
      ring
    rw [e]
    have hp : 0 ≤ wallK k ^ 2 / k := by positivity
    linarith only [hp]

/-- The error `2400 K/k` is `2400/(π k)` of the distance `π K`. -/
theorem radar_read_error_relative {k : ℕ} (hk : 1 ≤ k) :
    2400 * (wallK k / k) = 2400 / (Real.pi * k) * (Real.pi * wallK k) := by
  have hk' : (k : ℝ) ≠ 0 := by
    have : (1 : ℝ) ≤ k := by exact_mod_cast hk
    linarith only [this]
  have hπ := Real.pi_ne_zero
  field_simp

/-- The read velocity's error `107/k` tends to `0` along the family. -/
theorem tendsto_radar_velocity_error :
    Tendsto (fun k : ℕ => 107 / (k : ℝ)) atTop (𝓝 0) :=
  tendsto_const_div_atTop_nhds_zero_nat 107

/-- The relative error `2400/(π k)` tends to `0` along the family. -/
theorem tendsto_radar_read_error_relative :
    Tendsto (fun k : ℕ => 2400 / (Real.pi * (k : ℝ))) atTop (𝓝 0) :=
  (tendsto_const_div_atTop_nhds_zero_nat (2400 / Real.pi)).congr fun k => by rw [div_div]

end CSD.RecordLayer

end
