/-
Copyright (c) 2026 Zayn Blore. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zayn Blore
-/
module

public import CsdLean4.RecordLayer.TwoGroupsLimitingSpeed
public import CsdLean4.RecordLayer.FamilyFittingPoints

/-!
# The same records give the interval and the limiting speed

**Category:** 7-SigmaLayer (the record layer). The author's programme "Completion of emergent
spacetime and resolution of locality" (2026-12-27), SP3, task 5; BACKLOG #448 block (6),
item (d); `specs/operational-spacetime-architecture.md` §10. No new assumption.

SP3 asks that common physical records contribute both to the metric reconstruction and to
the measurement of the limiting speed. In the corpus the two are separate statements, each
with its own "there are tick counts": the charts and the interval
(`two_groups_charts_linear` with `torus_family_counts_readings`) and the speed
(`torus_two_groups_read_limiting_speed`). Here they are one statement about one set of
twenty tick counts.

* `speed_of_fiveReadingsNear` — two of five readings give the speed between their clocks;
* ★★★ `torus_family_same_records_interval_and_speed` — **for every member with `k ≥ 3` there
  are twenty tick counts, from the flow, such that**
  1. each group's two clocks on the axis read the messengers' speed as `1`, within
     `1/(38 k)` (resting) and `1/(23 k)` (moving), at both events;
  2. each of the four charts made from the same readings has a fitting point;
  3. for all fitting points, the boost at `3/5` carries the resting group's chart of the
     first event to the moving group's;
  4. for all fitting points, the squared interval between the two events read by the two
     groups, each from its own charts, agree within `504000 · Q k · 52 Q`.

  The readings of the clocks `0` and `4` of each group enter both 1 and 2 to 4.

## Exact scope

* **One set of records, twenty flows.** Each tick count is a recorded fact of its own flow, a
  messenger with one clock. The twenty are not one arena; the one arena of conjunct 14 of
  `operationalSpacetime_from_sigma` has the metric's clocks and the speed's clocks as
  different clocks. So this is SP3's task 5 for the records, not for one energy.
* The interval is the quantity of the metric that these readings fix; the form on `3 + 1`
  dimensions is read from the six triangles, other records.
* On the fibre where the pointer profiles vanish, as the family's reception readings are.

References: `specs/future-work.md` (records to spacetime); `specs/BACKLOG.md` #448, #447;
`specs/operational-spacetime-architecture.md` (§10);
`specs/unified-record-spacetime-plan.md` (UA-25, UD-346, UD-509, UD-513, UD-515);
`RecordLayer/TwoGroupsLimitingSpeed.lean` (`torus_two_groups_read_limiting_speed`,
`abs_div_sub_one_le`, `speed_error_le`); `RecordLayer/ReceptionChartLinear.lean`
(`two_groups_charts_linear`); `RecordLayer/FamilyFittingPoints.lean`
(`fitsFive_zero_of_readingsNear`); `RecordLayer/UnifiedTorusFamilyLimit.lean`
(`torus_family_counts_readings`).
-/

@[expose] public section

noncomputable section

namespace CSD.RecordLayer

/-- Two of five readings within `52 Q` give the speed between their clocks. -/
theorem speed_of_fiveReadingsNear {Q k : ℝ} (hQ : 0 < Q) (hk : 1 ≤ k) {σ d : Fin 5 → ℝ}
    {T₀ : ℝ} (i j : Fin 5) {D C : ℝ} (h : FiveReadingsNear σ d T₀ (52 * Q))
    (hd : d i - d j = D * Q * k) (hC : 0 < C) (hD : 104 + 104 * C ≤ D) :
    |D * Q * k / (σ i - σ j) - 1| ≤ 1 / (C * k) := by
  have h1 := abs_sub_sub_le_of_fiveReadingsNear h i j
  rw [hd] at h1
  have hk0 : 0 < k := by linarith
  have hlt : 2 * (52 * Q) < D * Q * k := by
    nlinarith [mul_pos hQ hC, mul_pos hQ hk0, mul_pos (mul_pos hQ hC) hk0]
  exact (abs_div_sub_one_le h1 (by positivity) hlt).trans (speed_error_le hQ hk hC hD)

set_option maxHeartbeats 800000 in
/-- ★★★ **The same records give the interval and the limiting speed.** -/
theorem torus_family_same_records_interval_and_speed {L : ℕ} [NeZero L] {a b Q k : ℕ}
    (hk : 3 ≤ k) (hQ : 10 ^ 40 * k ^ 8 ≤ Q) (hL : L = 65536 * Q * k)
    (e₁ : (Fin 3 → ZMod L) × (Fin 2 × Fin 2) ≃ Fin (a + 1))
    (e₂ : ((Fin 3 → ZMod L) × (Fin 2 × Fin 2)) × Fin 2 ≃ Fin (b + 1))
    {t₁ t₂ s₁ s₂ : Fin 4 → ℝ} {tE₁ tE₂ sF₁ sF₂ : ℝ}
    (hw : FamilyWindows Q k t₁ t₂ s₁ s₂ tE₁ tE₂ sF₁ sF₂) :
    ∃ (N₁ N₂ M₁ M₂ : Fin 4 → ℕ) (NE₁ NE₂ MF₁ MF₂ : ℕ),
      FamilyTickCounts (by omega : 1 ≤ k) hQ hL e₁ e₂ t₁ t₂ s₁ s₂ tE₁ tE₂ sF₁ sF₂ N₁ N₂ M₁ M₂
        NE₁ NE₂ MF₁ MF₂
      -- 1. the speed
      ∧ |4096 * (Q : ℝ) * k / (famRestReadings Q M₁ MF₁ 0 - famRestReadings Q M₁ MF₁ 4) - 1|
          ≤ 1 / (38 * (k : ℝ))
      ∧ |4096 * (Q : ℝ) * k / (famRestReadings Q M₂ MF₂ 0 - famRestReadings Q M₂ MF₂ 4) - 1|
          ≤ 1 / (38 * (k : ℝ))
      ∧ |2560 * (Q : ℝ) * k / (famMovReadings Q k N₁ NE₁ 4 - famMovReadings Q k N₁ NE₁ 0) - 1|
          ≤ 1 / (23 * (k : ℝ))
      ∧ |2560 * (Q : ℝ) * k / (famMovReadings Q k N₂ NE₂ 4 - famMovReadings Q k N₂ NE₂ 0) - 1|
          ≤ 1 / (23 * (k : ℝ))
      -- 2. fitting points exist
      ∧ FitsFive (movPlaces ((Q : ℝ) * k)) (famMovReadings Q k N₁ NE₁) (52 * Q) 0 0
      ∧ FitsFive (movPlaces ((Q : ℝ) * k)) (famMovReadings Q k N₂ NE₂) (52 * Q)
          (3072 * ((Q : ℝ) * k)) 0
      ∧ FitsFive (restPlacesFirst ((Q : ℝ) * k)) (famRestReadings Q M₁ MF₁) (52 * Q) 0 0
      ∧ FitsFive (restPlacesSecond ((Q : ℝ) * k)) (famRestReadings Q M₂ MF₂) (52 * Q)
          (3840 * ((Q : ℝ) * k)) 0
      -- 3. the boost carries the first event's charts
      ∧ (∀ T y T' y',
          FitsFive (restPlacesFirst ((Q : ℝ) * k)) (famRestReadings Q M₁ MF₁) (52 * Q) T y →
          FitsFive (movPlaces ((Q : ℝ) * k)) (famMovReadings Q k N₁ NE₁) (52 * Q) T' y' →
          |(boostD fiveDir (3 / 5) (T, y)).1 - T'| ≤ 34 * (52 * (Q : ℝ))
            ∧ ‖(boostD fiveDir (3 / 5) (T, y)).2 - y'‖ ≤ 53 * (52 * (Q : ℝ)))
      -- 4. the two groups read one interval
      ∧ (∀ T₁ y₁ T₂ z₂ T₁' y₁' T₂' y₂',
          FitsFive (restPlacesFirst ((Q : ℝ) * k)) (famRestReadings Q M₁ MF₁) (52 * Q) T₁ y₁ →
          FitsFive (restPlacesSecond ((Q : ℝ) * k)) (famRestReadings Q M₂ MF₂) (52 * Q) T₂ z₂ →
          FitsFive (movPlaces ((Q : ℝ) * k)) (famMovReadings Q k N₁ NE₁) (52 * Q) T₁' y₁' →
          FitsFive (movPlaces ((Q : ℝ) * k)) (famMovReadings Q k N₂ NE₂) (52 * Q) T₂' y₂' →
          |((T₂ - T₁) ^ 2 - ‖fivePlace ((Q : ℝ) * k) (9 / 4) 0 0 + z₂ - y₁‖ ^ 2)
            - ((T₂' - T₁') ^ 2 - ‖y₂' - y₁'‖ ^ 2)|
            ≤ 504000 * ((Q : ℝ) * k) * (52 * (Q : ℝ))) := by
  obtain ⟨N₁, N₂, M₁, M₂, NE₁, NE₂, MF₁, MF₂, hc, hm₁, hm₂, hr₁, hr₂⟩ :=
    torus_family_counts_readings (a := a) (b := b) (by omega : 1 ≤ k) hQ hL e₁ e₂ hw
  have hk3 : (3 : ℝ) ≤ k := by exact_mod_cast hk
  have hk1 : (1 : ℝ) ≤ k := by linarith
  have hQ0 : (0 : ℝ) < Q := by
    have : (0 : ℕ) < Q := lt_of_lt_of_le (by positivity) hQ
    exact_mod_cast this
  have hQk : (0 : ℝ) < (Q : ℝ) * k := by positivity
  have he : 52 * (Q : ℝ) ≤ 24 * ((Q : ℝ) * k) := by nlinarith
  have dR1 : restDistsFirst ((Q : ℝ) * k) 0 - restDistsFirst ((Q : ℝ) * k) 4
      = 4096 * (Q : ℝ) * k := by
    simp [restDistsFirst]
    ring
  have dR2 : restDistsSecond ((Q : ℝ) * k) 0 - restDistsSecond ((Q : ℝ) * k) 4
      = 4096 * (Q : ℝ) * k := by
    simp [restDistsSecond]
    ring
  have dM : movDists ((Q : ℝ) * k) 4 - movDists ((Q : ℝ) * k) 0 = 2560 * (Q : ℝ) * k := by
    simp [movDists]
    ring
  obtain ⟨-, -, -, -, c5, -, -, c8⟩ := two_groups_charts_linear hQk he hm₁ hm₂ hr₁ hr₂
  exact ⟨N₁, N₂, M₁, M₂, NE₁, NE₂, MF₁, MF₂, hc,
    speed_of_fiveReadingsNear hQ0 hk1 0 4 hr₁ dR1 (by norm_num) (by norm_num),
    speed_of_fiveReadingsNear hQ0 hk1 0 4 hr₂ dR2 (by norm_num) (by norm_num),
    speed_of_fiveReadingsNear hQ0 hk1 4 0 hm₁ dM (by norm_num) (by norm_num),
    speed_of_fiveReadingsNear hQ0 hk1 4 0 hm₂ dM (by norm_num) (by norm_num),
    fitsFive_zero_of_readingsNear (norm_movPlaces hQk.le) hm₁,
    fitsFive_zero_of_readingsNear (norm_movPlaces hQk.le) hm₂,
    fitsFive_zero_of_readingsNear (norm_restPlacesFirst hQk.le) hr₁,
    fitsFive_zero_of_readingsNear (norm_restPlacesSecond hQk.le) hr₂, c5, c8⟩

end CSD.RecordLayer

end
