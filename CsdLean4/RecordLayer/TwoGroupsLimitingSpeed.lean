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

* `boostD_fiveDir_null`, ★★★ `torus_two_groups_read_same_pair` — **one pair of events read
  by both groups.** The messenger along the axis from the first event is at one point at the
  flow time `5120 Q k`, where each group's fifth clock is, and at another at `5760 Q k`. With a
  resting clock and a moving clock added at the second point (two more flows), the resting
  group reads `|2560 Q k/(ρ − σ₄) − 1| ≤ 1/(23 k)` and the moving group
  `|1280 Q k/(ρ' − σ'₄) − 1| ≤ 1/(11 k)`, and the boost carries the resting group's times and
  places of the two events to the moving group's.

* `abs_div_sub_rate_le`, `boostD_fiveDir_transverse`, `norm_fivePlace_sub`,
  ★★★ `torus_two_groups_read_transverse_pair` — **one pair of events off the axis of the
  motion, read by both groups at the cone's rate.** The messenger sent across the motion is
  at two points at the flow times `5120 Q k` and `5760 Q k`; two resting and two moving
  clocks are there (four flows). The resting group's distance `2560 Q k` over its elapsed
  clock time is within `4/(23 k)` of `2 · 2`, the moving group's distance `3200 Q k` over its
  elapsed time within `4/(29 k)` of `2 · 2`; the boost carries one group's times and places
  to the other's, and the two distances are the norms of the differences of the places.
  `2 · 2` is the rate `2 J` of `torus_family_round_cone`.

## Exact scope

* **What is read and what is supplied.** The two readings are tick counts of the flows times
  the rest tick (with the moving group's offsets). The distance between a group's two clocks
  is the configuration's: the clocks' places are the fabric's, by the author's decision of
  2026-12-09, and for the moving group they are the numbers of its frame. So this is the
  one-way speed between two placed and synchronised clocks, not a speed from records alone.
* **The speed `1` is `2J`.** The unit of the places is the messengers' speed; on the lattice
  the messengers move within `148/(10⁷ k²)` of `2J` (`abs_groupVelD_fam_sub_le`), which is the
  rate of the cone in every direction (`torus_family_round_cone`).
* **In `torus_two_groups_read_limiting_speed` the two groups read two different pairs of
  receptions.** In `torus_two_groups_read_same_pair` they read the same two. That the two
  receptions of each group are at the same two points of the model is the configuration's
  (the clocks' places, and the boost identities of the statement); each reception is its own
  flow of a messenger and one clock, so no flow contains both groups.
* **Along the axis of the relative motion, and across it.** The first two theorems are along
  the axis; `torus_two_groups_read_transverse_pair` is for the messenger sent along the
  second axis, which the moving group sees in the direction `(−3, 4, 0)/5`. The messenger in
  the direction `(2, 2, 1)/3` has one clock of each group, at `τ = 6144`: the family's
  estimate for a resting clock needs `τ n̂ ≥ 12288` on one axis, which leaves no second time.
* **The moving group's elapsed time is a quarter of the difference of its readings**, which
  carry its offsets (`movReading`); the resting group's is the difference of its tick counts
  times the tick.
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

open CSD.CV CSD.LF4 Projectivization Matrix.UnitaryGroup MeasureTheory NormedSpace Set
open scoped Manifold ContDiff Matrix Matrix.Norms.L2Operator LinearAlgebra.Projectivization
open scoped Topology Kronecker RealInnerProductSpace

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

/-! ### One pair of events read by both groups -/

/-- The boost of velocity `3/5` along the first axis carries the point at the time `1024 U a`
and the place `1024 U (a, 0, 0)`, on the path of a messenger from the origin, to the time
`1024 U (a/2)` and the place `1024 U (a/2, 0, 0)`. -/
theorem boostD_fiveDir_null (U a : ℝ) :
    boostD fiveDir (3 / 5) (1024 * U * a, fivePlace U a 0 0)
      = (1024 * U * (a / 2), fivePlace U (a / 2) 0 0) := by
  obtain ⟨b1, b2⟩ := boostD_fiveDir_coords (1024 * U * a) (fivePlace U a 0 0)
  refine Prod.ext ?_ ?_
  · rw [b1, fivePlace_zero]
    ring
  · rw [b2, fivePlace_zero]
    ext i
    fin_cases i <;> simp [fivePlace, fiveDir]
    ring

set_option maxHeartbeats 1600000 in
/-- ★★★ **One pair of events, read by both groups.** A messenger sent along the axis of the
relative motion from the first event passes the points at the flow times `5120 Q k` and
`5760 Q k`. At the first each group already has a clock (its fifth). Add a resting clock at
`23040 Q k` sites on the axis and a moving clock started `9216 Q k` sites ahead: they are at the
second. For every member `(Q, k)` and reading times in the windows, there are tick counts of the
family's twenty flows and of the two added flows such that:

* the resting group reads `|2560 Q k / (ρ − σ₄) − 1| ≤ 1/(23 k)`, `ρ` its added clock's reading
  and `σ₄` its fifth clock's;
* the moving group reads `|1280 Q k / (ρ' − σ'₄) − 1| ≤ 1/(11 k)`, `ρ'` its added clock's reading
  and `σ'₄` its fifth clock's;
* the two events are the same for both groups: the boost carries the resting group's times and
  places `(20, 20)` and `(45/2, 45/2)` to the moving group's `(10, 10)` and `(45/4, 45/4)`, in
  the unit `1024 Q k`. -/
theorem torus_two_groups_read_same_pair {L : ℕ} [NeZero L] {a b Q k : ℕ} (hk : 1 ≤ k)
    (hQ : 10 ^ 40 * k ^ 8 ≤ Q) (hL : L = 65536 * Q * k)
    (e₁ : (Fin 3 → ZMod L) × (Fin 2 × Fin 2) ≃ Fin (a + 1))
    (e₂ : ((Fin 3 → ZMod L) × (Fin 2 × Fin 2)) × Fin 2 ≃ Fin (b + 1))
    {t₁ t₂ s₁ s₂ : Fin 4 → ℝ} {tE₁ tE₂ sF₁ sF₂ : ℝ}
    (hw : FamilyWindows Q k t₁ t₂ s₁ s₂ tE₁ tE₂ sF₁ sF₂) {tG tH : ℝ}
    (htG1 : ((5760 : ℕ) : ℝ) * Q * k - ((5760 : ℕ) : ℝ) * Q * k / (46000 * k) ≤ tG)
    (htG2 : tG ≤ ((5760 : ℕ) : ℝ) * Q * k + ((5760 : ℕ) : ℝ) * Q * k / (46000 * k))
    (htH1 : ((5760 : ℕ) : ℝ) * Q * k - ((5760 : ℕ) : ℝ) * Q * k / (((32000 : ℕ) : ℝ) * k) ≤ tH)
    (htH2 : tH ≤ ((5760 : ℕ) : ℝ) * Q * k
      + ((5760 : ℕ) : ℝ) * Q * k / (((32000 : ℕ) : ℝ) * k)) :
    ∃ (N₁ N₂ M₁ M₂ : Fin 4 → ℕ) (NE₁ NE₂ MF₁ MF₂ MG NH : ℕ),
      FamilyTickCounts hk hQ hL e₁ e₂ t₁ t₂ s₁ s₂ tE₁ tE₂ sF₁ sF₂ N₁ N₂ M₁ M₂ NE₁ NE₂ MF₁ MF₂
      ∧ IsTickCount {x : EchoSigma (a * (1 + 1) + 1) | x.2 ∈ readyArc 2}
          {x : EchoSigma (a * (1 + 1) + 1) | x.2 ∈ displayArc}
          (fun s => coincFlow e₁ (Equiv.refl (Fin 2))
            (latticeDiracHam (L := L) (fun i : Fin 3 => pauli 0 ⊗ₖ pauli i)
              (pauli 2 ⊗ₖ (1 : Matrix (Fin 2) (Fin 2) ℂ)) 2 (famMu k))
            (tickClockH (50 / (Q : ℝ))) 0
            (gateOp (Prod.fst : (Fin 3 → ZMod L) × (Fin 2 × Fin 2) → Fin 3 → ZMod L)
              (fun _ : Fin 2 => famSite L Q k (![23040, 0, 0] : Fin 3 → ℕ))
              (fun k' k'' => ¬ torusNear L (fun _ => Real.pi / (20000 * k)) k' k'') tickClockY)
            trainF_periodic (scaledTrainF_periodic (50 / (8 * (Q : ℝ)))) contDiff_trainF
            (contDiff_scaledTrainF (50 / (8 * (Q : ℝ)))) s
            ((idxArenaEquiv (prodIdx e₁ (Equiv.refl (Fin 2)))
              (prodRay (Projectivization.mk ℂ _ (famPacket_ne_zero hk hQ hL 0))
                (Projectivization.mk ℂ tickClockVec tickClockVec_ne_zero)), arrivalFibre),
              ((((1 / 12 : ℝ) : CircleFibre)), (0 : AddCircle (1 : ℝ)))))
          tG MG
      ∧ IsTickCount {x : EchoSigma (a * (b + 1) + b) | x.2 ∈ readyArc 2}
          {x : EchoSigma (a * (b + 1) + b) | x.2 ∈ displayArc}
          (fun s => coincFlow e₁ e₂
            (latticeDiracHam (L := L) (fun i : Fin 3 => pauli 0 ⊗ₖ pauli i)
              (pauli 2 ⊗ₖ (1 : Matrix (Fin 2) (Fin 2) ℂ)) 2 (famMu k))
            (deviceHamD (L := L) (fun i : Fin 3 => pauli 0 ⊗ₖ pauli i)
              (pauli 2 ⊗ₖ (1 : Matrix (Fin 2) (Fin 2) ℂ)) 2 (famMovMu k)
              (famMovMu k + 16 / (Q : ℝ))) 0
            (gateOp (Prod.fst : (Fin 3 → ZMod L) × (Fin 2 × Fin 2) → Fin 3 → ZMod L)
              (shiftedDeviceSiteD (S := Fin 2 × Fin 2)
                (famMovSite L Q k (![9216, 0, 0] : Fin 3 → ℤ)))
              (fun k' k'' => ¬ torusNear L (fun _ => Real.pi / (20000 * k)) k' k'')
              (levelSwap ((Fin 3 → ZMod L) × (Fin 2 × Fin 2))))
            trainF_periodic (scaledTrainF_periodic (16 / (10 * (Q : ℝ)))) contDiff_trainF
            (contDiff_scaledTrainF (16 / (10 * (Q : ℝ)))) s
            ((idxArenaEquiv (prodIdx e₁ e₂)
              (prodRay (Projectivization.mk ℂ _ (famPacket_ne_zero hk hQ hL 0))
                (Projectivization.mk ℂ _ (famMovDevice_ne_zero hk hQ hL))), arrivalFibre),
              ((((1 / 12 : ℝ) : CircleFibre)), (0 : AddCircle (1 : ℝ)))))
          tH NH
      ∧ |2560 * (Q : ℝ) * k / (restReading Q MG - famRestReadings Q M₁ MF₁ 4) - 1|
          ≤ 1 / (23 * (k : ℝ))
      ∧ |1280 * (Q : ℝ) * k
            / (movReading ((Q : ℝ) * k) ((NH : ℝ) * (2 * Real.pi / (16 / (Q : ℝ)))) 9
              - famMovReadings Q k N₁ NE₁ 4) - 1|
          ≤ 1 / (11 * (k : ℝ))
      ∧ boostD fiveDir (3 / 5) (1024 * ((Q : ℝ) * k) * 20, fivePlace ((Q : ℝ) * k) 20 0 0)
          = (1024 * ((Q : ℝ) * k) * (20 / 2), fivePlace ((Q : ℝ) * k) (20 / 2) 0 0)
      ∧ boostD fiveDir (3 / 5)
            (1024 * ((Q : ℝ) * k) * (45 / 2), fivePlace ((Q : ℝ) * k) (45 / 2) 0 0)
          = (1024 * ((Q : ℝ) * k) * (45 / 2 / 2), fivePlace ((Q : ℝ) * k) (45 / 2 / 2) 0 0) := by
  obtain ⟨N₁, N₂, M₁, M₂, NE₁, NE₂, MF₁, MF₂, hc, hm₁, -, hr₁, -⟩ :=
    torus_family_counts_readings hk hQ hL e₁ e₂ hw
  have hk1 : (1 : ℝ) ≤ k := by exact_mod_cast hk
  have hQr : (10 : ℝ) ^ 40 * (k : ℝ) ^ 8 ≤ Q := by exact_mod_cast hQ
  have hQ0 : (0 : ℝ) < Q := lt_of_lt_of_le (by positivity) hQr
  have he : (0 : ℝ) ≤ 52 * Q := by positivity
  obtain ⟨MG, hMG, hMGb⟩ := torus_family_count (τ := 5760) hk hQ hL e₁ 0
    (![23040, 0, 0] : Fin 3 → ℕ) (fun l => by fin_cases l <;> decide) (by norm_num) 0
    (by decide) htG1 htG2
  have hrG : |restReading Q MG - 4 * (((5760 : ℕ) : ℝ) * Q * k)| ≤ 24 * Q :=
    family_reading_le hk hQ0 (by norm_num) hMGb
  have hE9 : ∀ l, famRelV 0 l * ((5760 : ℕ) : ℝ)
      = (((![9216, 0, 0] : Fin 3 → ℤ) l : ℤ) : ℝ) := by
    intro l
    fin_cases l <;> norm_num [famRelV, isoDir]
  obtain ⟨NH, hNH, hNHb⟩ := torus_family_moving_count (τ := 5760) (D := 2800) (W := 32000)
    hk hQ hL 0 e₁ e₂ (![9216, 0, 0] : Fin 3 → ℤ) (by norm_num) (by norm_num) hE9
    (fun l => by fin_cases l <;> norm_num)
    0 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) htH1 htH2
  have hB : famMovB ((5760 : ℕ) : ℝ) ((2800 : ℕ) : ℝ) ((32000 : ℕ) : ℝ) ≤ 13 := by
    have hπ := Real.pi_lt_d2
    unfold famMovB
    norm_num
    linarith
  have hrH := family_mov_reading_le (k := k) hQ0 9 hB hNHb
  have h4R := abs_le.1 (hr₁ 4)
  have h4M := abs_le.1 (hm₁ 4)
  have dR : restDistsFirst ((Q : ℝ) * k) 4 = 20480 * (Q : ℝ) * k := by
    simp [restDistsFirst]
    ring
  have dM : movDists ((Q : ℝ) * k) 4 = 10240 * (Q : ℝ) * k := by
    simp [movDists]
    ring
  rw [dR] at h4R
  rw [dM] at h4M
  have hG' := abs_le.1 hrG
  have hH' := abs_le.1 hrH
  refine ⟨N₁, N₂, M₁, M₂, NE₁, NE₂, MF₁, MF₂, MG, NH, hc, hMG, hNH, ?_, ?_,
    boostD_fiveDir_null _ _, boostD_fiveDir_null _ _⟩
  · have h1 : |(restReading Q MG - famRestReadings Q M₁ MF₁ 4) - 2560 * (Q : ℝ) * k|
        ≤ 2 * (52 * Q) := by
      push_cast at hG'
      rw [abs_le]
      constructor <;> linarith [hG'.1, hG'.2, h4R.1, h4R.2]
    have hlt : 2 * (52 * (Q : ℝ)) < 2560 * (Q : ℝ) * k := by nlinarith
    exact (abs_div_sub_one_le h1 he hlt).trans
      (speed_error_le hQ0 hk1 (by norm_num) (by norm_num))
  · have h1 : |(movReading ((Q : ℝ) * k) ((NH : ℝ) * (2 * Real.pi / (16 / (Q : ℝ)))) 9
          - famMovReadings Q k N₁ NE₁ 4) - 1280 * (Q : ℝ) * k| ≤ 2 * (52 * Q) := by
      push_cast at hH'
      rw [abs_le]
      constructor <;> linarith [hH'.1, hH'.2, h4M.1, h4M.2]
    have hlt : 2 * (52 * (Q : ℝ)) < 1280 * (Q : ℝ) * k := by nlinarith
    exact (abs_div_sub_one_le h1 he hlt).trans
      (speed_error_le hQ0 hk1 (by norm_num) (by norm_num))

/-! ### One pair of events off the axis of the motion, read by both groups at the cone's rate -/

/-- A speed read as `1` in lengths that are four times the elapsed time is the rate `2 · 2`
of the cone. -/
theorem abs_div_sub_rate_le {d Δ e : ℝ} (h : |d / (4 * Δ) - 1| ≤ e) :
    |d / Δ - 2 * 2| ≤ 4 * e := by
  by_cases hΔ : Δ = 0
  · rw [hΔ, mul_zero, div_zero, zero_sub, abs_neg, abs_one] at h
    rw [hΔ, div_zero, zero_sub, abs_neg, abs_of_pos (by norm_num : (0 : ℝ) < 2 * 2)]
    linarith
  · have e1 : d / Δ - 2 * 2 = 4 * (d / (4 * Δ) - 1) := by
      field_simp
      ring
    rw [e1, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 4)]
    linarith

/-- The boost of velocity `3/5` along the first axis carries the point at the time `1024 U a`
and the place `1024 U (0, a, 0)`, on the path of a messenger sent from the origin across the
motion, to the time `1024 U (5a/4)` and the place `1024 U (−3a/4, a, 0)`. -/
theorem boostD_fiveDir_transverse (U a : ℝ) :
    boostD fiveDir (3 / 5) (1024 * U * a, fivePlace U 0 a 0)
      = (1024 * U * (5 / 4 * a), fivePlace U (-(3 / 4 * a)) a 0) := by
  obtain ⟨b1, b2⟩ := boostD_fiveDir_coords (1024 * U * a) (fivePlace U 0 a 0)
  refine Prod.ext ?_ ?_
  · rw [b1, fivePlace_zero]
    ring
  · rw [b2, fivePlace_zero]
    ext i
    fin_cases i <;> simp [fivePlace, fiveDir]
    ring

/-- The distance between two places in the unit `1024 U`. -/
theorem norm_fivePlace_sub {U a b a' b' r : ℝ} (hU : 0 ≤ U) (hr : 0 ≤ r)
    (h : (a - a') ^ 2 + (b - b') ^ 2 = r ^ 2) :
    ‖fivePlace U a b 0 - fivePlace U a' b' 0‖ = 1024 * U * r := by
  have h0 : (0 : ℝ) ≤ 1024 * U * r := by positivity
  rw [← sq_eq_sq₀ (norm_nonneg _) h0, EuclideanSpace.norm_eq, Real.sq_sqrt (by positivity),
    Fin.sum_univ_three]
  simp only [PiLp.sub_apply, fivePlace, Real.norm_eq_abs, sq_abs]
  simp
  linear_combination (1024 * U) ^ 2 * h

set_option maxHeartbeats 1600000 in
/-- ★★★ **One pair of events off the axis of the motion, read by both groups at the cone's
rate.** The family's messenger sent from the first event along the second axis, across the
relative motion, is at the flow times `5120 Q k` and `5760 Q k` at two points. Two resting
clocks, at `20480 Q k` and `23040 Q k` sites on the second axis, and two moving clocks, started
at `Q k (−12288, 20480, 0)` and `Q k (−13824, 23040, 0)`, are at those points: four flows of
the messenger and one clock. For every member `(Q, k)` and reading times in the windows there
are tick counts of the four flows such that:

* the resting group's distance `2560 Q k` over its elapsed clock time is within `4/(23 k)` of
  `2 · 2`;
* the moving group's distance `3200 Q k` over its elapsed time, a quarter of the difference
  of its two readings, is within `4/(29 k)` of `2 · 2`;
* the two events are the same for both groups: the boost carries the resting group's times
  `20`, `45/2` and places `(0, 20, 0)`, `(0, 45/2, 0)` to the moving group's times `25`,
  `225/8` and places `(−15, 20, 0)`, `(−135/8, 45/2, 0)`, in the unit `1024 Q k`, and the
  distances between the two places are `2560 Q k` and `3200 Q k`.

`2 · 2` is the rate `2 J` of `torus_family_round_cone`, `J = 2` the hop of the messenger's
energy in the four flows. -/
theorem torus_two_groups_read_transverse_pair {L : ℕ} [NeZero L] {a b Q k : ℕ} (hk : 1 ≤ k)
    (hQ : 10 ^ 40 * k ^ 8 ≤ Q) (hL : L = 65536 * Q * k)
    (e₁ : (Fin 3 → ZMod L) × (Fin 2 × Fin 2) ≃ Fin (a + 1))
    (e₂ : ((Fin 3 → ZMod L) × (Fin 2 × Fin 2)) × Fin 2 ≃ Fin (b + 1)) {tA tB sA sB : ℝ}
    (htA1 : ((5120 : ℕ) : ℝ) * Q * k - ((5120 : ℕ) : ℝ) * Q * k / (46000 * k) ≤ tA)
    (htA2 : tA ≤ ((5120 : ℕ) : ℝ) * Q * k + ((5120 : ℕ) : ℝ) * Q * k / (46000 * k))
    (htB1 : ((5760 : ℕ) : ℝ) * Q * k - ((5760 : ℕ) : ℝ) * Q * k / (46000 * k) ≤ tB)
    (htB2 : tB ≤ ((5760 : ℕ) : ℝ) * Q * k + ((5760 : ℕ) : ℝ) * Q * k / (46000 * k))
    (hsA1 : ((5120 : ℕ) : ℝ) * Q * k - ((5120 : ℕ) : ℝ) * Q * k / (((64000 : ℕ) : ℝ) * k) ≤ sA)
    (hsA2 : sA ≤ ((5120 : ℕ) : ℝ) * Q * k
      + ((5120 : ℕ) : ℝ) * Q * k / (((64000 : ℕ) : ℝ) * k))
    (hsB1 : ((5760 : ℕ) : ℝ) * Q * k - ((5760 : ℕ) : ℝ) * Q * k / (((64000 : ℕ) : ℝ) * k) ≤ sB)
    (hsB2 : sB ≤ ((5760 : ℕ) : ℝ) * Q * k
      + ((5760 : ℕ) : ℝ) * Q * k / (((64000 : ℕ) : ℝ) * k)) :
    ∃ MA MB NA NB : ℕ,
      IsTickCount {x : EchoSigma (a * (1 + 1) + 1) | x.2 ∈ readyArc 2}
          {x : EchoSigma (a * (1 + 1) + 1) | x.2 ∈ displayArc}
          (fun s => coincFlow e₁ (Equiv.refl (Fin 2))
            (latticeDiracHam (L := L) (fun i : Fin 3 => pauli 0 ⊗ₖ pauli i)
              (pauli 2 ⊗ₖ (1 : Matrix (Fin 2) (Fin 2) ℂ)) 2 (famMu k))
            (tickClockH (50 / (Q : ℝ))) 0
            (gateOp (Prod.fst : (Fin 3 → ZMod L) × (Fin 2 × Fin 2) → Fin 3 → ZMod L)
              (fun _ : Fin 2 => famSite L Q k (![0, 20480, 0] : Fin 3 → ℕ))
              (fun k' k'' => ¬ torusNear L (fun _ => Real.pi / (20000 * k)) k' k'') tickClockY)
            trainF_periodic (scaledTrainF_periodic (50 / (8 * (Q : ℝ)))) contDiff_trainF
            (contDiff_scaledTrainF (50 / (8 * (Q : ℝ)))) s
            ((idxArenaEquiv (prodIdx e₁ (Equiv.refl (Fin 2)))
              (prodRay (Projectivization.mk ℂ _ (famPacket_ne_zero hk hQ hL 1))
                (Projectivization.mk ℂ tickClockVec tickClockVec_ne_zero)), arrivalFibre),
              ((((1 / 12 : ℝ) : CircleFibre)), (0 : AddCircle (1 : ℝ)))))
          tA MA
      ∧ IsTickCount {x : EchoSigma (a * (1 + 1) + 1) | x.2 ∈ readyArc 2}
          {x : EchoSigma (a * (1 + 1) + 1) | x.2 ∈ displayArc}
          (fun s => coincFlow e₁ (Equiv.refl (Fin 2))
            (latticeDiracHam (L := L) (fun i : Fin 3 => pauli 0 ⊗ₖ pauli i)
              (pauli 2 ⊗ₖ (1 : Matrix (Fin 2) (Fin 2) ℂ)) 2 (famMu k))
            (tickClockH (50 / (Q : ℝ))) 0
            (gateOp (Prod.fst : (Fin 3 → ZMod L) × (Fin 2 × Fin 2) → Fin 3 → ZMod L)
              (fun _ : Fin 2 => famSite L Q k (![0, 23040, 0] : Fin 3 → ℕ))
              (fun k' k'' => ¬ torusNear L (fun _ => Real.pi / (20000 * k)) k' k'') tickClockY)
            trainF_periodic (scaledTrainF_periodic (50 / (8 * (Q : ℝ)))) contDiff_trainF
            (contDiff_scaledTrainF (50 / (8 * (Q : ℝ)))) s
            ((idxArenaEquiv (prodIdx e₁ (Equiv.refl (Fin 2)))
              (prodRay (Projectivization.mk ℂ _ (famPacket_ne_zero hk hQ hL 1))
                (Projectivization.mk ℂ tickClockVec tickClockVec_ne_zero)), arrivalFibre),
              ((((1 / 12 : ℝ) : CircleFibre)), (0 : AddCircle (1 : ℝ)))))
          tB MB
      ∧ IsTickCount {x : EchoSigma (a * (b + 1) + b) | x.2 ∈ readyArc 2}
          {x : EchoSigma (a * (b + 1) + b) | x.2 ∈ displayArc}
          (fun s => coincFlow e₁ e₂
            (latticeDiracHam (L := L) (fun i : Fin 3 => pauli 0 ⊗ₖ pauli i)
              (pauli 2 ⊗ₖ (1 : Matrix (Fin 2) (Fin 2) ℂ)) 2 (famMu k))
            (deviceHamD (L := L) (fun i : Fin 3 => pauli 0 ⊗ₖ pauli i)
              (pauli 2 ⊗ₖ (1 : Matrix (Fin 2) (Fin 2) ℂ)) 2 (famMovMu k)
              (famMovMu k + 16 / (Q : ℝ))) 0
            (gateOp (Prod.fst : (Fin 3 → ZMod L) × (Fin 2 × Fin 2) → Fin 3 → ZMod L)
              (shiftedDeviceSiteD (S := Fin 2 × Fin 2)
                (famMovSite L Q k (![-12288, 20480, 0] : Fin 3 → ℤ)))
              (fun k' k'' => ¬ torusNear L (fun _ => Real.pi / (20000 * k)) k' k'')
              (levelSwap ((Fin 3 → ZMod L) × (Fin 2 × Fin 2))))
            trainF_periodic (scaledTrainF_periodic (16 / (10 * (Q : ℝ)))) contDiff_trainF
            (contDiff_scaledTrainF (16 / (10 * (Q : ℝ)))) s
            ((idxArenaEquiv (prodIdx e₁ e₂)
              (prodRay (Projectivization.mk ℂ _ (famPacket_ne_zero hk hQ hL 1))
                (Projectivization.mk ℂ _ (famMovDevice_ne_zero hk hQ hL))), arrivalFibre),
              ((((1 / 12 : ℝ) : CircleFibre)), (0 : AddCircle (1 : ℝ)))))
          sA NA
      ∧ IsTickCount {x : EchoSigma (a * (b + 1) + b) | x.2 ∈ readyArc 2}
          {x : EchoSigma (a * (b + 1) + b) | x.2 ∈ displayArc}
          (fun s => coincFlow e₁ e₂
            (latticeDiracHam (L := L) (fun i : Fin 3 => pauli 0 ⊗ₖ pauli i)
              (pauli 2 ⊗ₖ (1 : Matrix (Fin 2) (Fin 2) ℂ)) 2 (famMu k))
            (deviceHamD (L := L) (fun i : Fin 3 => pauli 0 ⊗ₖ pauli i)
              (pauli 2 ⊗ₖ (1 : Matrix (Fin 2) (Fin 2) ℂ)) 2 (famMovMu k)
              (famMovMu k + 16 / (Q : ℝ))) 0
            (gateOp (Prod.fst : (Fin 3 → ZMod L) × (Fin 2 × Fin 2) → Fin 3 → ZMod L)
              (shiftedDeviceSiteD (S := Fin 2 × Fin 2)
                (famMovSite L Q k (![-13824, 23040, 0] : Fin 3 → ℤ)))
              (fun k' k'' => ¬ torusNear L (fun _ => Real.pi / (20000 * k)) k' k'')
              (levelSwap ((Fin 3 → ZMod L) × (Fin 2 × Fin 2))))
            trainF_periodic (scaledTrainF_periodic (16 / (10 * (Q : ℝ)))) contDiff_trainF
            (contDiff_scaledTrainF (16 / (10 * (Q : ℝ)))) s
            ((idxArenaEquiv (prodIdx e₁ e₂)
              (prodRay (Projectivization.mk ℂ _ (famPacket_ne_zero hk hQ hL 1))
                (Projectivization.mk ℂ _ (famMovDevice_ne_zero hk hQ hL))), arrivalFibre),
              ((((1 / 12 : ℝ) : CircleFibre)), (0 : AddCircle (1 : ℝ)))))
          sB NB
      ∧ |2560 * (Q : ℝ) * k
            / ((MB : ℝ) * (2 * Real.pi / (50 / (Q : ℝ)))
              - (MA : ℝ) * (2 * Real.pi / (50 / (Q : ℝ)))) - 2 * 2|
          ≤ 4 / (23 * (k : ℝ))
      ∧ |3200 * (Q : ℝ) * k
            / ((movReading ((Q : ℝ) * k) ((NB : ℝ) * (2 * Real.pi / (16 / (Q : ℝ)))) (-(27 / 2))
              - movReading ((Q : ℝ) * k) ((NA : ℝ) * (2 * Real.pi / (16 / (Q : ℝ)))) (-12))
                / 4) - 2 * 2|
          ≤ 4 / (29 * (k : ℝ))
      ∧ boostD fiveDir (3 / 5) (1024 * ((Q : ℝ) * k) * 20, fivePlace ((Q : ℝ) * k) 0 20 0)
          = (1024 * ((Q : ℝ) * k) * (5 / 4 * 20),
              fivePlace ((Q : ℝ) * k) (-(3 / 4 * 20)) 20 0)
      ∧ boostD fiveDir (3 / 5)
            (1024 * ((Q : ℝ) * k) * (45 / 2), fivePlace ((Q : ℝ) * k) 0 (45 / 2) 0)
          = (1024 * ((Q : ℝ) * k) * (5 / 4 * (45 / 2)),
              fivePlace ((Q : ℝ) * k) (-(3 / 4 * (45 / 2))) (45 / 2) 0)
      ∧ ‖fivePlace ((Q : ℝ) * k) 0 (45 / 2) 0 - fivePlace ((Q : ℝ) * k) 0 20 0‖
          = 1024 * ((Q : ℝ) * k) * (5 / 2)
      ∧ ‖fivePlace ((Q : ℝ) * k) (-(3 / 4 * (45 / 2))) (45 / 2) 0
            - fivePlace ((Q : ℝ) * k) (-(3 / 4 * 20)) 20 0‖
          = 1024 * ((Q : ℝ) * k) * (25 / 8) := by
  have hk1 : (1 : ℝ) ≤ k := by exact_mod_cast hk
  have hQr : (10 : ℝ) ^ 40 * (k : ℝ) ^ 8 ≤ Q := by exact_mod_cast hQ
  have hQ0 : (0 : ℝ) < Q := lt_of_lt_of_le (by positivity) hQr
  have hQk : (0 : ℝ) ≤ (Q : ℝ) * k := by positivity
  have he : (0 : ℝ) ≤ 52 * Q := by positivity
  obtain ⟨MA, hMA, hMAb⟩ := torus_family_count (τ := 5120) hk hQ hL e₁ 1
    (![0, 20480, 0] : Fin 3 → ℕ) (fun l => by fin_cases l <;> decide) (by norm_num) 1
    (by decide) htA1 htA2
  obtain ⟨MB, hMB, hMBb⟩ := torus_family_count (τ := 5760) hk hQ hL e₁ 1
    (![0, 23040, 0] : Fin 3 → ℕ) (fun l => by fin_cases l <;> decide) (by norm_num) 1
    (by decide) htB1 htB2
  have hrA : |restReading Q MA - 4 * (((5120 : ℕ) : ℝ) * Q * k)| ≤ 24 * Q :=
    family_reading_le hk hQ0 (by norm_num) hMAb
  have hrB : |restReading Q MB - 4 * (((5760 : ℕ) : ℝ) * Q * k)| ≤ 24 * Q :=
    family_reading_le hk hQ0 (by norm_num) hMBb
  have hEA : ∀ l, famRelV 1 l * ((5120 : ℕ) : ℝ)
      = (((![-12288, 20480, 0] : Fin 3 → ℤ) l : ℤ) : ℝ) := by
    intro l
    fin_cases l <;> norm_num [famRelV, isoDir]
  have hEB : ∀ l, famRelV 1 l * ((5760 : ℕ) : ℝ)
      = (((![-13824, 23040, 0] : Fin 3 → ℤ) l : ℤ) : ℝ) := by
    intro l
    fin_cases l <;> norm_num [famRelV, isoDir]
  obtain ⟨NA, hNA, hNAb⟩ := torus_family_moving_count (τ := 5120) (D := 7000) (W := 64000)
    hk hQ hL 1 e₁ e₂ (![-12288, 20480, 0] : Fin 3 → ℤ) (by norm_num) (by norm_num) hEA
    (fun l => by fin_cases l <;> norm_num)
    1 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) hsA1 hsA2
  obtain ⟨NB, hNB, hNBb⟩ := torus_family_moving_count (τ := 5760) (D := 8000) (W := 64000)
    hk hQ hL 1 e₁ e₂ (![-13824, 23040, 0] : Fin 3 → ℤ) (by norm_num) (by norm_num) hEB
    (fun l => by fin_cases l <;> norm_num)
    1 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) hsB1 hsB2
  have hBA : famMovB ((5120 : ℕ) : ℝ) ((7000 : ℕ) : ℝ) ((64000 : ℕ) : ℝ) ≤ 13 := by
    have hπ := Real.pi_lt_d2
    unfold famMovB
    norm_num
    linarith
  have hBB : famMovB ((5760 : ℕ) : ℝ) ((8000 : ℕ) : ℝ) ((64000 : ℕ) : ℝ) ≤ 13 := by
    have hπ := Real.pi_lt_d2
    unfold famMovB
    norm_num
    linarith
  have hmA := abs_le.1 (family_mov_reading_le (k := k) hQ0 (-12) hBA hNAb)
  have hmB := abs_le.1 (family_mov_reading_le (k := k) hQ0 (-(27 / 2)) hBB hNBb)
  have hA' := abs_le.1 hrA
  have hB' := abs_le.1 hrB
  refine ⟨MA, MB, NA, NB, hMA, hMB, hNA, hNB, ?_, ?_, boostD_fiveDir_transverse _ _,
    boostD_fiveDir_transverse _ _, norm_fivePlace_sub hQk (by norm_num) (by norm_num),
    norm_fivePlace_sub hQk (by norm_num) (by norm_num)⟩
  · have h1 : |(restReading Q MB - restReading Q MA) - 2560 * (Q : ℝ) * k| ≤ 2 * (52 * Q) := by
      push_cast at hA' hB'
      rw [abs_le]
      constructor <;> linarith [hA'.1, hA'.2, hB'.1, hB'.2]
    have hlt : 2 * (52 * (Q : ℝ)) < 2560 * (Q : ℝ) * k := by nlinarith
    have h2 := (abs_div_sub_one_le h1 he hlt).trans
      (speed_error_le hQ0 hk1 (by norm_num : (0 : ℝ) < 23) (by norm_num))
    have e4 : restReading Q MB - restReading Q MA
        = 4 * ((MB : ℝ) * (2 * Real.pi / (50 / (Q : ℝ)))
          - (MA : ℝ) * (2 * Real.pi / (50 / (Q : ℝ)))) := by
      unfold restReading
      ring
    rw [e4] at h2
    exact (abs_div_sub_rate_le h2).trans (le_of_eq (by ring))
  · have h1 : |(movReading ((Q : ℝ) * k) ((NB : ℝ) * (2 * Real.pi / (16 / (Q : ℝ)))) (-(27 / 2))
          - movReading ((Q : ℝ) * k) ((NA : ℝ) * (2 * Real.pi / (16 / (Q : ℝ)))) (-12))
        - 3200 * (Q : ℝ) * k| ≤ 2 * (52 * Q) := by
      push_cast at hmA hmB
      rw [abs_le]
      constructor <;> linarith [hmA.1, hmA.2, hmB.1, hmB.2]
    have hlt : 2 * (52 * (Q : ℝ)) < 3200 * (Q : ℝ) * k := by nlinarith
    have h2 := (abs_div_sub_one_le h1 he hlt).trans
      (speed_error_le hQ0 hk1 (by norm_num : (0 : ℝ) < 29) (by norm_num))
    have e4 : movReading ((Q : ℝ) * k) ((NB : ℝ) * (2 * Real.pi / (16 / (Q : ℝ)))) (-(27 / 2))
          - movReading ((Q : ℝ) * k) ((NA : ℝ) * (2 * Real.pi / (16 / (Q : ℝ)))) (-12)
        = 4 * ((movReading ((Q : ℝ) * k) ((NB : ℝ) * (2 * Real.pi / (16 / (Q : ℝ))))
              (-(27 / 2))
            - movReading ((Q : ℝ) * k) ((NA : ℝ) * (2 * Real.pi / (16 / (Q : ℝ)))) (-12))
              / 4) := by
      ring
    rw [e4] at h2
    exact (abs_div_sub_rate_le h2).trans (le_of_eq (by ring))

end CSD.RecordLayer

end
