/-
Copyright (c) 2026 Zayn Blore. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zayn Blore
-/
module

public import CsdLean4.RecordLayer.UnifiedTorusFamilyLimit
public import CsdLean4.RecordLayer.TorusRoundCone

/-!
# Two groups read the messengers' speed from their counts

**Category:** 7-SigmaLayer (the record layer). BACKLOG #447, RS6 ("The limiting speed of
physical information"), Task D, "independent observer groups", from flows; obligation UO-32,
the part "measured consistently by the specified observers"; nodes N4 and N10 of
`specs/operational-spacetime-architecture.md`. No new assumption.

In the torus family each group of five clocks has two clocks on the axis of the relative
motion, on one ray from the event: the resting group at `24` and `20` units (first event) and at
`81/4` and `65/4` (second event), the moving group at `15/2` and `10` in its own places (the unit
is `1024 Q k`). A messenger sent along that axis from the event is received by both clocks of
a group. The two receptions are two events on the messenger's path, and the group reads the
messenger's speed between them from two tick counts: the distance between its two clocks over
the difference of their readings.

* `abs_sub_sub_le_of_fiveReadingsNear` — two readings within `e` of `T₀` plus their distances
  differ by the difference of the distances within `2e`;
* `abs_div_sub_one_le` — a distance over a time within `2e` of it is within `2e/(distance − 2e)`
  of `1`;
* ★★ `torus_family_axis_cone` — the cone of `RecordLayer/UniversalRecordSpeed.lean` for the
  family's carrier (hop `2`, the Clifford family `cliffordThree`): along each axis the
  amplitude to move a coordinate from ring distance `d₀` to `d₁` is at most
  `exp(−λ (d₁ − d₀) + 4 sinh(λ) t)`, so the rate is `2J = 4` sites per unit of flow time;
* ★★★ `torus_family_round_cone` — the same in every direction: for every `n` with `n_i ≥ 0`
  and `Σ_i n_i² ≤ 1`, the amplitude is at most
  `exp(−λ (Σ_i n_i dist(q_i) − Σ_i n_i dist(p_i)) + 4 sinh(λ) t)`
  (`RecordLayer/TorusRoundCone.lean`);
* ★★★ `torus_two_groups_read_limiting_speed` — **both groups read the speed `1`, at both
  events.** For every member `(Q, k)` of the family, `k ≥ 1`, there are tick counts of the twenty
  flows whose readings give: for the resting group, at each event,
  `|4096 Q k / (reading at the far clock − reading at the near clock) − 1| ≤ 1/(38 k)`; for the
  moving group, at each event,
  `|2560 Q k / (reading at the far clock − reading at the near clock) − 1| ≤ 1/(23 k)`.

## Exact scope

* **What is read and what is supplied.** The two readings are tick counts of the flows times
  the rest tick (with the moving group's offsets). The distance between a group's two clocks
  is the configuration's: the clocks' places are the fabric's, by the author's decision of
  2026-12-09, and for the moving group they are the numbers of its frame. So this is the
  one-way speed between two placed and synchronised clocks, not a speed from records alone.
* **The speed `1` is `2J`.** The unit of the places is the messengers' speed; on the lattice
  the messengers move within `148/(10⁷ k²)` of `2J` (`abs_groupVelD_fam_sub_le`), which is the
  rate of the cone in every direction (`torus_family_round_cone`).
* **The two groups read two different pairs of receptions**, of messengers sent along the
  same axis from the same event. No single pair of events is read by both groups.
* **Along the axis of the relative motion only.** The other three messengers of each group
  have one clock each.
* **A Galilean change of frame would give the moving group `2/5`** for a messenger along the
  motion (`galileoD_null` of `RecordLayer/ObserverSpeedAgreement.lean` with `v = 3/5`), against
  the `1 ± 1/(23 k)` it reads.
* **Twenty flows for each member, on the fibre where the profiles vanish**, as
  `torus_family_counts_readings`.

References: `specs/BACKLOG.md` #447 (RS6), #444; `specs/unified-record-spacetime-plan.md`
(§9.7, UO-32, UO-28, UD-343 to UD-346, UD-375, UD-377, UD-378);
`specs/operational-spacetime-architecture.md` (N4, N10);
`RecordLayer/UnifiedTorusFamilyLimit.lean` (`torus_family_counts_readings`,
`FamilyReadingsNear`); `RecordLayer/ReceptionChartLinear.lean` (`FiveReadingsNear`,
`movDists`, `restDistsFirst`, `restDistsSecond`); `specs/future-work.md`.
-/

@[expose] public section

noncomputable section

open CSD.CV NormedSpace
open scoped Matrix Matrix.Norms.L2Operator Kronecker

namespace CSD.RecordLayer

/-- Two readings within `e` of `T₀` plus their distances differ by the difference of the
distances within `2e`. -/
theorem abs_sub_sub_le_of_fiveReadingsNear {σ d : Fin 5 → ℝ} {T₀ e : ℝ}
    (h : FiveReadingsNear σ d T₀ e) (i j : Fin 5) :
    |(σ i - σ j) - (d i - d j)| ≤ 2 * e := by
  have h1 := abs_le.1 (h i)
  have h2 := abs_le.1 (h j)
  rw [abs_le]
  constructor <;> linarith

/-- A distance over a time within `2e` of it is within `2e/(distance − 2e)` of `1`. -/
theorem abs_div_sub_one_le {Δd Δσ e : ℝ} (h : |Δσ - Δd| ≤ 2 * e) (he : 0 ≤ e)
    (hd : 2 * e < Δd) : |Δd / Δσ - 1| ≤ 2 * e / (Δd - 2 * e) := by
  have h' := abs_le.1 h
  have hσ : 0 < Δσ := by linarith
  have hpos : 0 < Δd - 2 * e := by linarith
  have e1 : Δd / Δσ - 1 = (Δd - Δσ) / Δσ := by
    field_simp
  rw [e1, abs_div, abs_of_pos hσ, abs_sub_comm]
  calc |Δσ - Δd| / Δσ ≤ 2 * e / Δσ := div_le_div_of_nonneg_right h hσ.le
    _ ≤ 2 * e / (Δd - 2 * e) :=
        div_le_div_of_nonneg_left (by linarith) hpos (by linarith)

/-- The bound `2e/(Δd − 2e)` for `e = 52 Q` and `Δd = D Q k`, `D ≥ 104 + 104 C`: at most
`1/(C k)`. -/
theorem speed_error_le {Q k D C : ℝ} (hQ : 0 < Q) (hk : 1 ≤ k) (hC : 0 < C)
    (hD : 104 + 104 * C ≤ D) : 2 * (52 * Q) / (D * Q * k - 2 * (52 * Q)) ≤ 1 / (C * k) := by
  have hk0 : 0 < k := by linarith
  have hpos : 0 < D * Q * k - 2 * (52 * Q) := by nlinarith [mul_pos hQ hk0, mul_pos hQ hC]
  rw [div_le_div_iff₀ hpos (by positivity)]
  nlinarith [mul_pos hQ hk0, mul_pos hQ hC, mul_pos (mul_pos hQ hC) hk0]

set_option maxHeartbeats 800000 in
/-- ★★★ **Both groups read the messengers' speed from their counts, at both events.** For
every member `(Q, k)` of the torus family and reading times in the family's windows, there are
tick counts of the twenty flows such that, with the readings `famRestReadings` and
`famMovReadings` of the two groups at the two events:

* the resting group's two clocks on the axis, `4096 Q k` apart, give
  `|4096 Q k / (σ 0 − σ 4) − 1| ≤ 1/(38 k)` at each event;
* the moving group's two clocks on the axis, `2560 Q k` apart in its own places, give
  `|2560 Q k / (σ 4 − σ 0) − 1| ≤ 1/(23 k)` at each event. -/
theorem torus_two_groups_read_limiting_speed {L : ℕ} [NeZero L] {a b Q k : ℕ} (hk : 1 ≤ k)
    (hQ : 10 ^ 40 * k ^ 8 ≤ Q) (hL : L = 65536 * Q * k)
    (e₁ : (Fin 3 → ZMod L) × (Fin 2 × Fin 2) ≃ Fin (a + 1))
    (e₂ : ((Fin 3 → ZMod L) × (Fin 2 × Fin 2)) × Fin 2 ≃ Fin (b + 1))
    {t₁ t₂ s₁ s₂ : Fin 4 → ℝ} {tE₁ tE₂ sF₁ sF₂ : ℝ}
    (hw : FamilyWindows Q k t₁ t₂ s₁ s₂ tE₁ tE₂ sF₁ sF₂) :
    ∃ (N₁ N₂ M₁ M₂ : Fin 4 → ℕ) (NE₁ NE₂ MF₁ MF₂ : ℕ),
      FamilyTickCounts hk hQ hL e₁ e₂ t₁ t₂ s₁ s₂ tE₁ tE₂ sF₁ sF₂ N₁ N₂ M₁ M₂ NE₁ NE₂ MF₁ MF₂
      ∧ |4096 * (Q : ℝ) * k / (famRestReadings Q M₁ MF₁ 0 - famRestReadings Q M₁ MF₁ 4) - 1|
          ≤ 1 / (38 * (k : ℝ))
      ∧ |4096 * (Q : ℝ) * k / (famRestReadings Q M₂ MF₂ 0 - famRestReadings Q M₂ MF₂ 4) - 1|
          ≤ 1 / (38 * (k : ℝ))
      ∧ |2560 * (Q : ℝ) * k / (famMovReadings Q k N₁ NE₁ 4 - famMovReadings Q k N₁ NE₁ 0) - 1|
          ≤ 1 / (23 * (k : ℝ))
      ∧ |2560 * (Q : ℝ) * k / (famMovReadings Q k N₂ NE₂ 4 - famMovReadings Q k N₂ NE₂ 0) - 1|
          ≤ 1 / (23 * (k : ℝ)) := by
  obtain ⟨N₁, N₂, M₁, M₂, NE₁, NE₂, MF₁, MF₂, hc, hm₁, hm₂, hr₁, hr₂⟩ :=
    torus_family_counts_readings hk hQ hL e₁ e₂ hw
  have hk1 : (1 : ℝ) ≤ k := by exact_mod_cast hk
  have hQr : (10 : ℝ) ^ 40 * (k : ℝ) ^ 8 ≤ Q := by exact_mod_cast hQ
  have hQ0 : (0 : ℝ) < Q := lt_of_lt_of_le (by positivity) hQr
  have hk0 : (0 : ℝ) < k := by linarith
  have hQk : (0 : ℝ) < (Q : ℝ) * k := mul_pos hQ0 hk0
  have he : (0 : ℝ) ≤ 52 * Q := by positivity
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
  have key : ∀ {σ d : Fin 5 → ℝ} {T₀ : ℝ} (i j : Fin 5) {D C : ℝ},
      FiveReadingsNear σ d T₀ (52 * Q) → d i - d j = D * (Q : ℝ) * k → 0 < C →
      104 + 104 * C ≤ D → |D * (Q : ℝ) * k / (σ i - σ j) - 1| ≤ 1 / (C * (k : ℝ)) :=
    fun {σ d T₀} i j {D C} h hd hC hD => by
      have h1 := abs_sub_sub_le_of_fiveReadingsNear h i j
      rw [hd] at h1
      have hlt : 2 * (52 * (Q : ℝ)) < D * (Q : ℝ) * k := by
        nlinarith [mul_pos hQ0 hC]
      exact (abs_div_sub_one_le h1 he hlt).trans (speed_error_le hQ0 hk1 hC hD)
  exact ⟨N₁, N₂, M₁, M₂, NE₁, NE₂, MF₁, MF₂, hc,
    key 0 4 hr₁ dR1 (by norm_num) (by norm_num), key 0 4 hr₂ dR2 (by norm_num) (by norm_num),
    key 4 0 hm₁ dM (by norm_num) (by norm_num), key 4 0 hm₂ dM (by norm_num) (by norm_num)⟩

/-- ★★ **The cone of the family's carrier along an axis.** The lattice Dirac field of the torus
family (hop `2`, any rest energy): for every axis `i₀`, `λ ≥ 0` and `t ≥ 0`, the amplitude
between two indices is at most
`exp(−λ (dist(q_{i₀}) − dist(p_{i₀})) + 4 sinh(λ) t)`, `dist` the ring distance from `0`. -/
theorem torus_family_axis_cone {L : ℕ} [NeZero L] (μ : ℝ) (i₀ : Fin 3) {lam : ℝ}
    (hlam : 0 ≤ lam) {t : ℝ} (ht : 0 ≤ t) (q p : (Fin 3 → ZMod L) × (Fin 2 × Fin 2)) :
    ‖(exp (t • ((-Complex.I) • latticeDiracHam (L := L) (fun i : Fin 3 => pauli 0 ⊗ₖ pauli i)
          (pauli 2 ⊗ₖ (1 : Matrix (Fin 2) (Fin 2) ℂ)) 2 μ)) :
        Matrix ((Fin 3 → ZMod L) × (Fin 2 × Fin 2)) ((Fin 3 → ZMod L) × (Fin 2 × Fin 2)) ℂ)
          q p‖
      ≤ Real.exp (-lam * (ringDist0 L (q.1 i₀) - ringDist0 L (p.1 i₀))
          + 4 * Real.sinh lam * t) := by
  have h := norm_torus_propagator_apply_le_axis (L := L) cliffordThree 2 μ i₀ hlam ht q p
  rwa [abs_of_pos (by norm_num : (0 : ℝ) < 2), show (2 : ℝ) * 2 = 4 by norm_num] at h

/-- ★★★ **The cone of the family's carrier in every direction.** The lattice Dirac field of the
torus family (hop `2`, any rest energy): for every `n` with `n_i ≥ 0` and `Σ_i n_i² ≤ 1`,
`λ ≥ 0` and `t ≥ 0`, the amplitude between two indices is at most
`exp(−λ (Σ_i n_i dist(q_i) − Σ_i n_i dist(p_i)) + 4 sinh(λ) t)`. -/
theorem torus_family_round_cone {L : ℕ} [NeZero L] (μ : ℝ) {n : Fin 3 → ℝ}
    (hn : ∀ i, 0 ≤ n i) (hn1 : ∑ i, n i ^ 2 ≤ 1) {lam : ℝ} (hlam : 0 ≤ lam) {t : ℝ}
    (ht : 0 ≤ t) (q p : (Fin 3 → ZMod L) × (Fin 2 × Fin 2)) :
    ‖(exp (t • ((-Complex.I) • latticeDiracHam (L := L) (fun i : Fin 3 => pauli 0 ⊗ₖ pauli i)
          (pauli 2 ⊗ₖ (1 : Matrix (Fin 2) (Fin 2) ℂ)) 2 μ)) :
        Matrix ((Fin 3 → ZMod L) × (Fin 2 × Fin 2)) ((Fin 3 → ZMod L) × (Fin 2 × Fin 2)) ℂ)
          q p‖
      ≤ Real.exp (-lam * (coordWeight L n q.1 - coordWeight L n p.1)
          + 4 * Real.sinh lam * t) := by
  have h := norm_torus_propagator_apply_le_dir (L := L) cliffordThree 2 μ hn hn1 hlam ht q p
  rwa [abs_of_pos (by norm_num : (0 : ℝ) < 2), show (2 : ℝ) * 2 = 4 by norm_num] at h

end CSD.RecordLayer

end
