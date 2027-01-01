/-
Copyright (c) 2026 Zayn Blore. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zayn Blore
-/
module

public import CsdLean4.RecordLayer.TwoGroupsLimitingSpeed
public import CsdLean4.RecordLayer.InternalObserver

/-!
# The fabric's synchronisation of a moving group: what its counts read without the offsets

**Category:** 7-SigmaLayer (the record layer). The author's programme "Emergence of
Lorentzian Spacetime and Relativistic Causality from Sigma" (2026-12-31), item M4 of
`specs/lorentzian-causality-programme.md` §7; BACKLOG #449. No new assumption; UA-25 keeps
its status (the clocks are set by the fabric, not by signals).

**What was there** (the survey is §16 of the specification). An observer's radar records
give a chart for every synchronisation `ε`, and out and back together do not depend on it
(`chartEps_eq_iff_chart`, `eps_out_add_back`). A clock of a moving group that was started
in the resting frame reads the group's own time plus `v ⟪n, q⟫` (`boostD_started_worldline`).
A moving clock reads an event by its own round trip in one flow
(`torus_moving_radar_one_run`). Both groups read the speed `1` between two of their clocks,
the moving group's readings corrected by the Lorentz offsets
(`torus_two_groups_read_limiting_speed`). That the same counts without the offsets do not
read `1` was said in prose (`specs/operational-spacetime-architecture.md` §11) and not
proved.

**What is here.**

* `groupReading v κ τ x = τ + (v − κ) x` — the reading, at an event of the group's own time
  `τ` and place `x` along the motion, of clocks started together in the resting frame and
  corrected by `κ x`;
* `groupReading_out`, `groupReading_back` — a messenger of speed `1` between two clocks `d`
  apart takes `d (1 + v − κ)` one way and `d (1 − v + κ)` the other;
* ★★ `groupReading_round_trip` — **the round trip read on one clock is `2 d` for every
  `κ`**;
* ★★ `groupReading_out_eq_back_iff` — the two ways take equal readings exactly when `κ = v`;
* `groupEps`, `groupReading_out_eq_eps` — the correction `κ` is the synchronisation
  `ε = (1 + v − κ)/2` of `RadarRecord.chartEps`: the fabric's start is `ε = (1 + v)/2`, the
  Lorentz offsets are `ε = 1/2`;
* `famMovRaw`, `famMovRaw_sub` — the moving group's readings without the offsets;
* ★★★ `torus_moving_group_raw_counts` — **from the flow: the same tick counts that read the
  speed `1` with the Lorentz offsets read `5/8` without them** (`2.5` against `4` in the
  lattice's units), each within a stated error, for every member of the torus family.

## What this establishes

The moving group's reading of the limiting speed between two of its clocks is not a fact of
its counts alone. The counts fix the readings as the fabric started the clocks; those read
`1/(1 + v)`. The value `1` comes with the choice `κ = v`, which is the choice `ε = 1/2`.
What does not depend on the choice is the round trip on one clock.

## Exact scope

* **The first part is kinematics along the line of the motion**, real arithmetic with the
  messenger's speed `1`; `boostD_started_worldline` is the statement in `3 + 1` it is the
  one-dimensional form of. No flow is in it.
* **The flow statement is one way, along the axis of the motion, at the first event**, with
  the two clocks of `torus_two_groups_read_limiting_speed`. The other way and the round
  trip are not read there; the round trip of a moving clock is `torus_moving_radar_one_run`.
* **The distance `2560 Q k` between the two clocks is the configuration's** (UA-25), not
  read.
* **No synchronisation is obtained from records here.** By UA-25 the clocks are set by the
  fabric; a radar synchronisation stays a comparison.

References: `specs/future-work.md` (records to spacetime); `specs/BACKLOG.md` #449, #447;
`specs/lorentzian-causality-programme.md` (§7 M4, §16);
`specs/unified-record-spacetime-plan.md` (UA-25, UD-334, UD-381, UD-456, UD-552);
`RecordLayer/InternalObserver.lean` (`RadarRecord.chartEps`, `eps_out_add_back`,
`chartEps_eq_iff_chart`); `RecordLayer/ReceptionChart.lean` (`boostD_started_worldline`);
`RecordLayer/TwoGroupsLimitingSpeed.lean` (`torus_two_groups_read_limiting_speed`,
`abs_div_sub_one_le`, `speed_error_le`); `RecordLayer/UnifiedTorusFamilyLimit.lean`
(`torus_family_counts_readings`); `RecordLayer/UnifiedTorusMovingChart.lean`
(`movReading`); `RecordLayer/MovingRadarOneRun.lean` (`torus_moving_radar_one_run`).
-/

@[expose] public section

noncomputable section

open CSD.CV CSD.LF4

namespace CSD.RecordLayer

/-! ### Readings of a group whose clocks the fabric started together -/

/-- **The reading of a moving group's clock at an event**, the clocks started together in
the resting frame and corrected by `κ x`: `τ` the group's own time of the event, `x` its
place along the motion, `v` the group's speed. -/
def groupReading (v κ τ x : ℝ) : ℝ := τ + (v - κ) * x

/-- A messenger of speed `1` from the clock at `x` to the clock at `x + d`. -/
theorem groupReading_out (v κ τ x d : ℝ) :
    groupReading v κ (τ + d) (x + d) - groupReading v κ τ x = d * (1 + v - κ) := by
  unfold groupReading
  ring

/-- And back, from the clock at `x + d` to the clock at `x`. -/
theorem groupReading_back (v κ τ x d : ℝ) :
    groupReading v κ (τ + d) x - groupReading v κ τ (x + d) = d * (1 - v + κ) := by
  unfold groupReading
  ring

/-- ★★ **The round trip read on one clock is `2 d` for every correction.** -/
theorem groupReading_round_trip (v κ τ x d : ℝ) :
    groupReading v κ (τ + 2 * d) x - groupReading v κ τ x = 2 * d := by
  unfold groupReading
  ring

/-- ★★ **The two ways take equal readings exactly when the correction is the Lorentz
offset.** -/
theorem groupReading_out_eq_back_iff (v κ τ τ' x d : ℝ) (hd : d ≠ 0) :
    groupReading v κ (τ + d) (x + d) - groupReading v κ τ x
        = groupReading v κ (τ' + d) x - groupReading v κ τ' (x + d)
      ↔ κ = v := by
  rw [groupReading_out, groupReading_back]
  constructor
  · intro h
    have h2 : d * (2 * (v - κ)) = 0 := by linarith
    have h3 := (mul_eq_zero.1 h2).resolve_left hd
    linarith
  · rintro rfl
    ring

/-- The synchronisation `ε` of `RadarRecord.chartEps` that the correction `κ` is. -/
def groupEps (v κ : ℝ) : ℝ := (1 + v - κ) / 2

/-- The way out takes `2 ε d`, as in `RadarRecord.eps_out_add_back`. -/
theorem groupReading_out_eq_eps (v κ τ x d : ℝ) :
    groupReading v κ (τ + d) (x + d) - groupReading v κ τ x = 2 * groupEps v κ * d := by
  rw [groupReading_out, groupEps]
  ring

theorem groupEps_lorentz (v : ℝ) : groupEps v v = 1 / 2 := by
  unfold groupEps
  ring

theorem groupEps_fabric (v : ℝ) : groupEps v 0 = (1 + v) / 2 := by
  unfold groupEps
  ring

/-! ### The torus family's moving group without the offsets -/

/-- **The moving group's five readings without the offsets**: four times each count times
the rest tick. -/
def famMovRaw (Q : ℕ) (N : Fin 4 → ℕ) (NE : ℕ) : Fin 5 → ℝ :=
  ![4 * ((N 0 : ℝ) * (2 * Real.pi / (16 / (Q : ℝ)))),
    4 * ((N 1 : ℝ) * (2 * Real.pi / (16 / (Q : ℝ)))),
    4 * ((N 2 : ℝ) * (2 * Real.pi / (16 / (Q : ℝ)))),
    4 * ((N 3 : ℝ) * (2 * Real.pi / (16 / (Q : ℝ)))),
    4 * ((NE : ℝ) * (2 * Real.pi / (16 / (Q : ℝ))))]

/-- Between the two clocks on the axis the offsets differ by `1536 Q k`. -/
theorem famMovRaw_sub (Q k : ℕ) (N : Fin 4 → ℕ) (NE : ℕ) :
    famMovRaw Q N NE 4 - famMovRaw Q N NE 0
      = (famMovReadings Q k N NE 4 - famMovReadings Q k N NE 0) + 1536 * ((Q : ℝ) * k) := by
  simp [famMovRaw, famMovReadings, movReading]
  ring

/-- ★★★ **The same counts, with and without the offsets.** For every member `(Q, k)` of
the torus family there are tick counts of the twenty flows with which the moving group's
two clocks on the axis, `2560 Q k` apart in its own places, read the messenger's speed

* within `1/(23 k)` of `1` with the Lorentz offsets, and
* within `1/(60 k)` of `5/8` without them. -/
theorem torus_moving_group_raw_counts {L : ℕ} [NeZero L] {a b Q k : ℕ} (hk : 1 ≤ k)
    (hQ : 10 ^ 40 * k ^ 8 ≤ Q) (hL : L = 65536 * Q * k)
    (e₁ : (Fin 3 → ZMod L) × (Fin 2 × Fin 2) ≃ Fin (a + 1))
    (e₂ : ((Fin 3 → ZMod L) × (Fin 2 × Fin 2)) × Fin 2 ≃ Fin (b + 1))
    {t₁ t₂ s₁ s₂ : Fin 4 → ℝ} {tE₁ tE₂ sF₁ sF₂ : ℝ}
    (hw : FamilyWindows Q k t₁ t₂ s₁ s₂ tE₁ tE₂ sF₁ sF₂) :
    ∃ (N₁ N₂ M₁ M₂ : Fin 4 → ℕ) (NE₁ NE₂ MF₁ MF₂ : ℕ),
      FamilyTickCounts hk hQ hL e₁ e₂ t₁ t₂ s₁ s₂ tE₁ tE₂ sF₁ sF₂ N₁ N₂ M₁ M₂ NE₁ NE₂ MF₁ MF₂
      ∧ |2560 * (Q : ℝ) * k / (famMovReadings Q k N₁ NE₁ 4 - famMovReadings Q k N₁ NE₁ 0) - 1|
          ≤ 1 / (23 * (k : ℝ))
      ∧ |2560 * (Q : ℝ) * k / (famMovRaw Q N₁ NE₁ 4 - famMovRaw Q N₁ NE₁ 0) - 5 / 8|
          ≤ 1 / (60 * (k : ℝ)) := by
  obtain ⟨N₁, N₂, M₁, M₂, NE₁, NE₂, MF₁, MF₂, hc, hm₁, -, -, -⟩ :=
    torus_family_counts_readings hk hQ hL e₁ e₂ hw
  have hk1 : (1 : ℝ) ≤ k := by exact_mod_cast hk
  have hQr : (10 : ℝ) ^ 40 * (k : ℝ) ^ 8 ≤ Q := by exact_mod_cast hQ
  have hQ0 : (0 : ℝ) < Q := lt_of_lt_of_le (by positivity) hQr
  have hk0 : (0 : ℝ) < k := by linarith
  have he : (0 : ℝ) ≤ 52 * Q := by positivity
  have dM : movDists ((Q : ℝ) * k) 4 - movDists ((Q : ℝ) * k) 0 = 2560 * (Q : ℝ) * k := by
    simp [movDists]
    ring
  have h1 := abs_sub_sub_le_of_fiveReadingsNear hm₁ 4 0
  rw [dM] at h1
  -- with the offsets
  have hlt : 2 * (52 * (Q : ℝ)) < 2560 * (Q : ℝ) * k := by nlinarith
  have hcorr := (abs_div_sub_one_le h1 he hlt).trans
    (speed_error_le (D := 2560) (C := 23) hQ0 hk1 (by norm_num) (by norm_num))
  -- without them
  have h2 : |(famMovRaw Q N₁ NE₁ 4 - famMovRaw Q N₁ NE₁ 0) - 4096 * (Q : ℝ) * k|
      ≤ 2 * (52 * Q) := by
    rw [famMovRaw_sub Q k]
    have e : famMovReadings Q k N₁ NE₁ 4 - famMovReadings Q k N₁ NE₁ 0
          + 1536 * ((Q : ℝ) * k) - 4096 * (Q : ℝ) * k
        = famMovReadings Q k N₁ NE₁ 4 - famMovReadings Q k N₁ NE₁ 0 - 2560 * (Q : ℝ) * k := by
      ring
    rw [e]
    exact h1
  have hlt2 : 2 * (52 * (Q : ℝ)) < 4096 * (Q : ℝ) * k := by nlinarith
  have hraw := (abs_div_sub_one_le h2 he hlt2).trans
    (speed_error_le (D := 4096) (C := 38) hQ0 hk1 (by norm_num) (by norm_num))
  refine ⟨N₁, N₂, M₁, M₂, NE₁, NE₂, MF₁, MF₂, hc, hcorr, ?_⟩
  have e : 2560 * (Q : ℝ) * k / (famMovRaw Q N₁ NE₁ 4 - famMovRaw Q N₁ NE₁ 0) - 5 / 8
      = 5 / 8 * (4096 * (Q : ℝ) * k / (famMovRaw Q N₁ NE₁ 4 - famMovRaw Q N₁ NE₁ 0) - 1) := by
    ring
  rw [e, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 5 / 8)]
  have h38 : (1 : ℝ) / (38 * k) = 1 / 38 * (1 / k) := by
    field_simp
  have h60 : (1 : ℝ) / (60 * k) = 1 / 60 * (1 / k) := by
    field_simp
  have hk' : (0 : ℝ) < 1 / k := by positivity
  rw [h38] at hraw
  rw [h60]
  nlinarith

end CSD.RecordLayer

end
