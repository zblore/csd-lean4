/-
Copyright (c) 2026 Zayn Blore. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zayn Blore
-/
module

public import CsdLean4.RecordLayer.TriangleVelocityFamily

/-!
# The triangle at a second speed: `5/13` of the lattice's

**Category:** 7-SigmaLayer (the record layer; the geometry half of records→spacetime).
BACKLOG #447 (RS2, task 9), towards #298 and #446. No new assumption.

`torus_family_triangle_dir` has its moving clocks at `3/5` of the lattice's speed. Here the same
clock, the same gate and the same pointer read a triangle whose moving clocks go at `5/13` of the
lattice's speed, with rate `12/13` of the rest rate. The momentum is `(π/(98304 k)) d` for an
integer vector `d` with `d₀² + d₁² + d₂² = 25`: the three axes and `(4, 3, 0)` with its
permutations, with any signs; thirty directions. Its size is `5/9` of the out clock's of the
first speed. It is a window of the lattice when `3` divides `Q`: the window is `(Q/3) · d`.

* `spdLo`, `spdMom`, `spdMom_eq_angle`, `spd_dir_examples`, `spdMom_sq_sum`, `spdSinSq`,
  `latticeED_spdMom_sq`, `spdSinSq_bounds`;
* ★★ `spdRate_mem` — **the clock's rate is between `12/13` and `12/13 + 10⁻⁶/k` of its rest
  rate, whatever the direction**;
* ★★ `spd_vel_sub_le` — **its velocity is `(4/13) d`**, `20/13` along `d/5`, within `3/(10⁷ k)`
  on each axis; six relative velocities;
* ★★★ `torus_spd_passes_rest`, `torus_rest_passed_by_spd`, `torus_spdBack_meets_spd`,
  `torus_spd_meets_spdBack`, `torus_spdBack_passes_rest`, `torus_rest_passed_by_spdBack` — the
  six counts, read by gates between two clocks, within `11 Q`, `11 Q`, `7 Q`, `7 Q`, `12 Q`,
  `12 Q`;
* ★ `speed_triangle_bounds` — the triangle's inequalities at speed `5/13` from six readings
  with any errors;
* ★★★ `torus_family_triangle_speed` — **at `5/13` of the lattice's speed, in every such
  direction, the three readings are within `18 Q`, `19 Q`, `23 Q` of the proper times of the
  three sides, and the resting clock's exceeds the sum of the other two by at least
  `400 Q k − 60 Q`.**

## Exact scope

* **The same detector and the same reading convention as at `3/5`.** The clocks, the gate "not
  within `π/(20000 k)` on every axis", the pointer's strength `16/(10 Q)`, the rest tick
  `2π/(16/Q)` and the form of the reading windows are those of `torus_family_triangle_dir`. The
  meeting times differ: `780 Q k`, `3380 Q k`, `5980 Q k`, each leg `2600 Q k`, so that the
  starting offsets `(4/13) d τ`, `(8/13) d τ` are lattice vectors. The clocks close more slowly,
  so the time up to which two clocks are known to be apart is `T − T/(D k)` with `D = 349`,
  `2990`, `2600` and the errors are larger than at `3/5`.
* **`3` divides `Q`.** The family is `k ≥ 1`, `Q ≥ 10⁴⁰ k⁸`, `3 ∣ Q`, `L = 65536 Q k`; for
  every `k` there are such `Q`, and on them the triangle at `3/5` holds too. For every `Q`
  this speed is not available: a window of the lattice for every `Q` has momentum
  `(π/(32768 k)) d` with `d` an integer vector and rate `4/√(16 + |d|²)`, which is rational
  only for `|d|² = 9, 20, 33, 48, …`, and of these only `9` gives a rate of at least `4/5`.
* **Only rates between `4/5` and `1`.** `torus_family_meeting_count` needs the read clock's
  rate at least `4/5` of its rest rate, because the pointer's strength is fitted to it: the
  swing ratio `2 · (16/(10 Q)) / R` must stay at most `1/4`. A faster clock (rate `2/3`,
  `1/2`) is not read by this detector with this theorem.
* **Six runs, each with one pointer, on the fibre where the profiles vanish**, as
  `torus_family_triangle_dir`. The one flow, the placed starts and the open set of starts are
  not repeated here.
* **The events are supplied**; `n` is any unit vector. An axis `i₀` with `|d i₀| ≥ 4` is
  supplied; every such `d` has one.

References: `specs/BACKLOG.md` #447, #446, #298; `specs/operational-spacetime-architecture.md`
(N6, N8); `RecordLayer/TriangleVelocityFamily.lean` (`torus_family_triangle_dir`,
`sin_sq_bounds`, `six_le_151`); `RecordLayer/UnifiedTorusMeetingFamily.lean`
(`torus_family_meeting_count`, `IsMeetCount`); `RecordLayer/UnifiedTorusRestMeeting.lean`
(`restRate_mem`, `groupVelD_zero_mom`); `RecordLayer/UnifiedTorusChartIsotropic.lean`
(`abs_groupVelD_sub_cont_le`); `RecordLayer/LorentzKinematics.lean` (`properTime_worldline`);
`RecordLayer/ClockReadingTriangle.lean` (`properTime_out_back`); `specs/future-work.md`.
-/

@[expose] public section

noncomputable section

open CSD.CV CSD.LF4 Projectivization Matrix.UnitaryGroup MeasureTheory NormedSpace Set
open scoped Manifold ContDiff Matrix Matrix.Norms.L2Operator LinearAlgebra.Projectivization
open scoped Topology Kronecker RealInnerProductSpace

namespace CSD.RecordLayer

/-! ### A momentum of `5/9` of the out clock's size in a lattice direction -/

/-- The window of a clock at the second speed along `d/5`: `(Q/3) · d`. -/
def spdLo (Q : ℕ) (d : Fin 3 → ℤ) : Fin 3 → ℤ := fun l => ((Q / 3 : ℕ) : ℤ) * d l

/-- **The momentum of a clock at the second speed along `d/5`**: `(π/(98304 k)) d`. For
`d₀² + d₁² + d₂² = 25` it has `5/9` of the size `κ/k` of the out clock's. -/
def spdMom (k : ℕ) (d : Fin 3 → ℤ) : Fin 3 → ℝ := fun l => Real.pi * (d l : ℝ) / (98304 * k)

theorem spdMom_eq_angle {L Q k : ℕ} (hk : 1 ≤ k) (hQ : 1 ≤ Q) (hQ3 : 3 ∣ Q)
    (hL : L = 65536 * Q * k) (d : Fin 3 → ℤ) (l : Fin 3) :
    spdMom k d l = 2 * Real.pi * ((spdLo Q d l : ℤ) : ℝ) / L := by
  obtain ⟨m, rfl⟩ := hQ3
  have hk1 : (1 : ℝ) ≤ k := by exact_mod_cast hk
  have hm : (1 : ℝ) ≤ m := by
    have : 1 ≤ m := by omega
    exact_mod_cast this
  have hLr : (L : ℝ) = 65536 * (3 * m) * k := by rw [hL]; push_cast; ring
  have hdiv : 3 * m / 3 = m := Nat.mul_div_cancel_left m (by norm_num)
  simp only [spdMom, spdLo, hLr, hdiv]
  push_cast
  field_simp
  ring

/-- Its components are a ninth of `κ/k` times `d`. -/
theorem spdMom_eq (k : ℕ) (d : Fin 3 → ℤ) (l : Fin 3) :
    spdMom k d l = (d l : ℝ) / 9 * (fastK / k) := by
  unfold spdMom fastK
  by_cases hk : (k : ℝ) = 0
  · simp [hk]
  · field_simp
    ring

theorem sq_sum_neg25 {d : Fin 3 → ℤ} (hd : ∑ l, ((d l : ℤ) : ℝ) ^ 2 = 25) :
    ∑ l, (((-d) l : ℤ) : ℝ) ^ 2 = 25 := by
  simpa using hd

/-- Each component of a direction of length `5` is at most `5` in size. -/
theorem spd_abs_le {d : Fin 3 → ℤ} (hd : ∑ l, ((d l : ℤ) : ℝ) ^ 2 = 25) (l : Fin 3) :
    |((d l : ℤ) : ℝ)| ≤ 5 := by
  have h : ((d l : ℤ) : ℝ) ^ 2 ≤ 25 := by
    rw [← hd]
    exact Finset.single_le_sum (f := fun l => ((d l : ℤ) : ℝ) ^ 2) (fun _ _ => sq_nonneg _)
      (Finset.mem_univ l)
  exact abs_le.2 ⟨by nlinarith, by nlinarith⟩

/-- Two of the thirty directions: an axis and `(4, 3, 0)`; each has an axis on which the
direction is at least `4` in size. -/
theorem spd_dir_examples :
    (∑ l, (((![5, 0, 0] : Fin 3 → ℤ) l : ℤ) : ℝ) ^ 2 = 25
        ∧ 4 ≤ |(((![5, 0, 0] : Fin 3 → ℤ) 0 : ℤ) : ℝ)|)
      ∧ (∑ l, (((![4, 3, 0] : Fin 3 → ℤ) l : ℤ) : ℝ) ^ 2 = 25
        ∧ 4 ≤ |(((![4, 3, 0] : Fin 3 → ℤ) 0 : ℤ) : ℝ)|) := by
  refine ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩⟩ <;> simp [Fin.sum_univ_three] <;> norm_num

/-- The squared size of the momentum is `25/81` of `(κ/k)²`. -/
theorem spdMom_sq_sum (k : ℕ) {d : Fin 3 → ℤ} (hd : ∑ l, ((d l : ℤ) : ℝ) ^ 2 = 25) :
    ∑ l, spdMom k d l ^ 2 = 25 / 81 * (fastK / k) ^ 2 := by
  simp only [spdMom_eq, mul_pow, div_pow]
  rw [← Finset.sum_mul, ← Finset.sum_div, hd]
  ring

theorem abs_spdMom_le {k : ℕ} (hk : 1 ≤ k) {d : Fin 3 → ℤ}
    (hd : ∑ l, ((d l : ℤ) : ℝ) ^ 2 = 25) (l : Fin 3) : |spdMom k d l| ≤ fastK / k := by
  have hk1 : (1 : ℝ) ≤ k := by exact_mod_cast hk
  have hK : 0 ≤ fastK / k := div_nonneg fastK_pos.le (by linarith)
  have h := spd_abs_le hd l
  rw [spdMom_eq, abs_mul, abs_div, abs_of_nonneg hK, abs_of_pos (by norm_num : (0 : ℝ) < 9)]
  nlinarith

/-- **The sum of the squared sines of the momentum.** -/
def spdSinSq (k : ℕ) (d : Fin 3 → ℤ) : ℝ := ∑ l, Real.sin (spdMom k d l) ^ 2

theorem latticeED_spdMom_sq (k : ℕ) (d : Fin 3 → ℤ) (μ : ℝ) :
    latticeED 2 μ (spdMom k d) ^ 2 = μ ^ 2 + 16 * spdSinSq k d := by
  rw [latticeED_sq, spdSinSq, Finset.mul_sum]
  congr 1
  exact Finset.sum_congr rfl fun l _ => by ring

/-- The squared sines are between `(25/81) K² (1 − K²/2)` and `(25/81) K²`, `K = κ/k`. -/
theorem spdSinSq_bounds {k : ℕ} (hk : 1 ≤ k) {d : Fin 3 → ℤ}
    (hd : ∑ l, ((d l : ℤ) : ℝ) ^ 2 = 25) :
    spdSinSq k d ≤ 25 / 81 * (fastK / k) ^ 2
      ∧ 25 / 81 * (fastK / k) ^ 2 * (1 - (fastK / k) ^ 2 / 2) ≤ spdSinSq k d := by
  have hk1 : (1 : ℝ) ≤ k := by exact_mod_cast hk
  have hk0 : (0 : ℝ) < k := by linarith
  have hκ := fastK_pos
  obtain ⟨-, hκ2⟩ := fastK_sq_bounds
  have hK : 0 < fastK / k := div_pos hκ hk0
  have hK2 : (fastK / k) ^ 2 ≤ 83 / 10 ^ 9 := by
    rw [div_pow]
    exact (div_le_self (sq_nonneg _) (by nlinarith)).trans hκ2
  have hK1 : fastK / k ≤ 1 := by nlinarith
  have hb := fun l => sin_sq_bounds (abs_spdMom_le hk hd l) hK1
  constructor
  · rw [spdSinSq, ← spdMom_sq_sum k hd]
    exact Finset.sum_le_sum fun l _ => (hb l).1
  · have e := spdMom_sq_sum k hd
    calc 25 / 81 * (fastK / k) ^ 2 * (1 - (fastK / k) ^ 2 / 2)
        = (∑ l, spdMom k d l ^ 2) * (1 - (fastK / k) ^ 2 / 2) := by rw [e]
      _ = ∑ l, spdMom k d l ^ 2 * (1 - (fastK / k) ^ 2 / 2) := Finset.sum_mul _ _ _
      _ ≤ spdSinSq k d := Finset.sum_le_sum fun l _ => (hb l).2

set_option maxHeartbeats 800000 in
/-- ★★ **The rate of a clock at the second speed**: for `0 < Δ ≤ μ₀/(10⁹ k)` the splitting of
the levels of rest energies `μ₀ = π/(2048 k)` and `μ₀ + Δ` at the momentum `spdMom k d` is
between `(12/13) Δ` and `(12/13 + 10⁻⁶/k) Δ`, whatever the direction. -/
theorem spdRate_mem {k : ℕ} (hk : 1 ≤ k) {dv : Fin 3 → ℤ}
    (hdv : ∑ l, ((dv l : ℤ) : ℝ) ^ 2 = 25) {Δ : ℝ} (hΔ0 : 0 < Δ)
    (hΔ : Δ ≤ famMovMu k / (10 ^ 9 * k)) :
    12 / 13 * Δ
        ≤ latticeED 2 (famMovMu k + Δ) (spdMom k dv) - latticeED 2 (famMovMu k) (spdMom k dv)
      ∧ latticeED 2 (famMovMu k + Δ) (spdMom k dv) - latticeED 2 (famMovMu k) (spdMom k dv)
        ≤ (12 / 13 + 1 / (10 ^ 6 * k)) * Δ := by
  have hk1 : (1 : ℝ) ≤ k := by exact_mod_cast hk
  have hk0 : (0 : ℝ) < k := by linarith
  have hκ := fastK_pos
  obtain ⟨-, hκ2⟩ := fastK_sq_bounds
  have hμ := famMovMu_pos hk
  have hE0μ : famMovMu k ≤ latticeED 2 (famMovMu k) (spdMom k dv) := le_dispE _ _
  have hE1μ : famMovMu k + Δ ≤ latticeED 2 (famMovMu k + Δ) (spdMom k dv) := le_dispE _ _
  have hE0 : 0 < latticeED 2 (famMovMu k) (spdMom k dv) := lt_of_lt_of_le hμ hE0μ
  have hE1 : 0 < latticeED 2 (famMovMu k + Δ) (spdMom k dv) := by linarith
  have hsq0 := latticeED_spdMom_sq k dv (famMovMu k)
  have hsq1 := latticeED_spdMom_sq k dv (famMovMu k + Δ)
  obtain ⟨hS1, hS2⟩ := spdSinSq_bounds hk hdv
  obtain ⟨hlo, hhi⟩ := levelClockRateD_mem hμ (by linarith : famMovMu k ≤ famMovMu k + Δ) 2
    (spdMom k dv)
  rw [add_sub_cancel_left] at hlo hhi
  have hμe := famMovMu_eq k
  -- the small parameter `d = 10⁻⁶/k` and the momentum scale `K = κ/k`
  have hd0 : 0 < 1 / (10 ^ 6 * (k : ℝ)) := by positivity
  have hd1 : 1 / (10 ^ 6 * (k : ℝ)) ≤ 1 / 10 ^ 6 :=
    div_le_div_of_nonneg_left (by norm_num) (by norm_num) (by nlinarith)
  have hK2d : (fastK / k) ^ 2 ≤ 83 / 1000 * (1 / (10 ^ 6 * (k : ℝ))) := by
    have h1 : (fastK / k) ^ 2 ≤ 83 / 10 ^ 9 / (k : ℝ) ^ 2 := by
      rw [div_pow]
      exact div_le_div_of_nonneg_right hκ2 (by positivity)
    have h2 : 83 / 10 ^ 9 / (k : ℝ) ^ 2 ≤ 83 / 10 ^ 9 / k :=
      div_le_div_of_nonneg_left (by norm_num) hk0 (by nlinarith)
    have e : (83 : ℝ) / 10 ^ 9 / k = 83 / 1000 * (1 / (10 ^ 6 * (k : ℝ))) := by
      field_simp
      ring
    linarith
  have hΔd : Δ ≤ famMovMu k * (1 / (10 ^ 6 * (k : ℝ))) / 1000 := by
    have e : famMovMu k / (10 ^ 9 * k) = famMovMu k * (1 / (10 ^ 6 * (k : ℝ))) / 1000 := by
      field_simp
      ring
    linarith
  have hK : 0 < fastK / k := div_pos hκ hk0
  generalize hKdef : fastK / (k : ℝ) = K at hsq0 hsq1 hμe hK2d hK hS1 hS2
  generalize hSdef : spdSinSq k dv = S at hsq0 hsq1 hS1 hS2
  generalize hddef : 1 / (10 ^ 6 * (k : ℝ)) = d at hd0 hd1 hK2d hΔd ⊢
  constructor
  · -- `μ₀/E⁰ ≥ 12/13`
    refine le_trans ?_ hlo
    rw [mul_comm]
    refine mul_le_mul_of_nonneg_left ?_ hΔ0.le
    rw [le_div_iff₀ hE0]
    have h4 : (12 / 13 * latticeED 2 (famMovMu k) (spdMom k dv)) ^ 2 ≤ famMovMu k ^ 2 := by
      rw [mul_pow, hsq0, hμe]
      nlinarith
    exact (le_abs_self _).trans (abs_le_of_sq_le_sq h4 hμ.le)
  · -- `μ₁/E¹ ≤ 12/13 + d`
    refine hhi.trans ?_
    rw [mul_comm (12 / 13 + d : ℝ) Δ]
    refine mul_le_mul_of_nonneg_left ?_ hΔ0.le
    rw [div_le_iff₀ hE1]
    have hμ1 : famMovMu k + Δ ≤ 16 * K / 3 * (1 + d / 1000) := by
      rw [hμe] at hΔd ⊢
      linarith
    have hμsq : (famMovMu k + Δ) ^ 2 ≤ 256 / 9 * K ^ 2 * (1 + d / 1000) ^ 2 := by
      have h6 := mul_self_le_mul_self (by linarith : (0 : ℝ) ≤ famMovMu k + Δ) hμ1
      calc (famMovMu k + Δ) ^ 2 = (famMovMu k + Δ) * (famMovMu k + Δ) := sq _
        _ ≤ 16 * K / 3 * (1 + d / 1000) * (16 * K / 3 * (1 + d / 1000)) := h6
        _ = 256 / 9 * K ^ 2 * (1 + d / 1000) ^ 2 := by ring
    have hs2 : 25 / 81 * K ^ 2 * (1 - K ^ 2 / 2) ≤ S := hS2
    have hc0 : 0 ≤ 1 - (12 / 13 + d) ^ 2 := by nlinarith
    have key : (1 - (12 / 13 + d) ^ 2) * (256 / 9 * (1 + d / 1000) ^ 2) + 1 / 2 * d
        ≤ 16 * (12 / 13 + d) ^ 2 * (25 / 81) := by
      nlinarith [pow_nonneg hd0.le 2, pow_nonneg hd0.le 3, pow_nonneg hd0.le 4]
    have t1 : (1 - (12 / 13 + d) ^ 2) * (famMovMu k + Δ) ^ 2
        ≤ (1 - (12 / 13 + d) ^ 2) * (256 / 9 * K ^ 2 * (1 + d / 1000) ^ 2) :=
      mul_le_mul_of_nonneg_left hμsq hc0
    have t2 : K ^ 2 * ((1 - (12 / 13 + d) ^ 2) * (256 / 9 * (1 + d / 1000) ^ 2))
        ≤ K ^ 2 * (16 * (12 / 13 + d) ^ 2 * (25 / 81) - 1 / 2 * d) :=
      mul_le_mul_of_nonneg_left (by linarith) (sq_nonneg K)
    have t3 : 16 * (12 / 13 + d) ^ 2 * (25 / 81 * K ^ 2 * (1 - K ^ 2 / 2))
        ≤ 16 * (12 / 13 + d) ^ 2 * S :=
      mul_le_mul_of_nonneg_left hs2 (by positivity)
    have hc2 : (12 / 13 + d) ^ 2 ≤ 1 := by nlinarith
    have hcK : 8 * (12 / 13 + d) ^ 2 * (25 / 81 * K ^ 2) ≤ 1 / 2 * d := by
      have := mul_le_mul hc2 hK2d (sq_nonneg K) (by norm_num)
      nlinarith
    have t4 : 8 * (12 / 13 + d) ^ 2 * (25 / 81 * K ^ 2) * K ^ 2 ≤ 1 / 2 * d * K ^ 2 :=
      mul_le_mul_of_nonneg_right hcK (sq_nonneg K)
    have h4 : (famMovMu k + Δ) ^ 2
        ≤ ((12 / 13 + d) * latticeED 2 (famMovMu k + Δ) (spdMom k dv)) ^ 2 := by
      rw [mul_pow, hsq1]
      nlinarith [t1, t2, t3, t4]
    exact (le_abs_self _).trans (abs_le_of_sq_le_sq h4 (by positivity))

/-- ★★ **The velocity of a clock at the second speed is `(4/13) d`**, `20/13` along `d/5`,
within `3/(10⁷ k)` on each axis. -/
theorem spd_vel_sub_le {k : ℕ} (hk : 1 ≤ k) {d : Fin 3 → ℤ}
    (hd : ∑ l, ((d l : ℤ) : ℝ) ^ 2 = 25) (i : Fin 3) :
    |groupVelD 2 (famMovMu k) (spdMom k d) i - 4 / 13 * (d i : ℝ)| ≤ 3 / (10 ^ 7 * k) := by
  have hk1 : (1 : ℝ) ≤ k := by exact_mod_cast hk
  have hk0 : (0 : ℝ) < k := by linarith
  have hK := fastK_pos
  obtain ⟨-, hK2⟩ := fastK_sq_bounds
  have hKk : 0 < fastK / k := div_pos hK hk0
  have hKk2 : (fastK / k) ^ 2 ≤ 83 / 10 ^ 9 := by
    rw [div_pow]
    exact (div_le_self (sq_nonneg _) (by nlinarith)).trans hK2
  have hpi := abs_spdMom_le hk hd i
  have habs : ∀ l, |spdMom k d l| ≤ 1 / 2 := fun l =>
    (abs_spdMom_le hk hd l).trans (by nlinarith)
  have h := abs_groupVelD_sub_cont_le (J := 2) (famMovMu_pos hk) (spdMom k d) habs i
  rw [spdMom_sq_sum k hd, famMovMu_eq] at h
  have hsq : Real.sqrt ((16 * (fastK / k) / 3) ^ 2 + 4 * 2 ^ 2 * (25 / 81 * (fastK / k) ^ 2))
      = 52 * (fastK / k) / 9 := by
    rw [show (16 * (fastK / k) / 3) ^ 2 + 4 * 2 ^ 2 * (25 / 81 * (fastK / k) ^ 2)
        = (52 * (fastK / k) / 9) ^ 2 by ring]
    exact Real.sqrt_sq (by positivity)
  have e1 : 4 * (2 : ℝ) ^ 2 * spdMom k d i / (52 * (fastK / k) / 9) = 4 / 13 * (d i : ℝ) := by
    rw [spdMom_eq]
    field_simp
    ring
  have hB0 : 0 ≤ 4 * 2 ^ 2 * (25 / 81 * (fastK / k) ^ 2) / (16 * (fastK / k) / 3)
      + 4 * 2 ^ 4 * (25 / 81 * (fastK / k) ^ 2) ^ 2 / (16 * (fastK / k) / 3) ^ 3 := by positivity
  have e2 : fastK / k * (4 * 2 ^ 2 * (25 / 81 * (fastK / k) ^ 2) / (16 * (fastK / k) / 3)
      + 4 * 2 ^ 4 * (25 / 81 * (fastK / k) ^ 2) ^ 2 / (16 * (fastK / k) / 3) ^ 3)
      = 15025 / 15552 * fastK ^ 2 / (k : ℝ) ^ 2 := by
    field_simp
    ring
  rw [hsq, e1] at h
  rw [famMovMu_eq]
  refine h.trans ((mul_le_mul_of_nonneg_right hpi hB0).trans ?_)
  rw [e2]
  have e3 : (3 : ℝ) / (10 ^ 7 * k) = 3 / 10 ^ 7 / k := by field_simp
  have h4 : 15025 / 15552 * fastK ^ 2 / (k : ℝ) ^ 2 ≤ 3 / 10 ^ 7 / (k : ℝ) ^ 2 :=
    div_le_div_of_nonneg_right (by nlinarith) (by positivity)
  have h5 : (3 : ℝ) / 10 ^ 7 / (k : ℝ) ^ 2 ≤ 3 / 10 ^ 7 / k :=
    div_le_div_of_nonneg_left (by norm_num) hk0 (by nlinarith)
  rw [e3]
  linarith

/-- The velocity along `−d/5` is `−(4/13) d`. -/
theorem spd_vel_neg_sub_le {k : ℕ} (hk : 1 ≤ k) {d : Fin 3 → ℤ}
    (hd : ∑ l, ((d l : ℤ) : ℝ) ^ 2 = 25) (i : Fin 3) :
    |groupVelD 2 (famMovMu k) (spdMom k (-d)) i - -(4 / 13) * (d i : ℝ)|
      ≤ 3 / (10 ^ 7 * k) := by
  have h := spd_vel_sub_le hk (sq_sum_neg25 hd) i
  simp only [Pi.neg_apply, Int.cast_neg] at h
  rwa [show (4 : ℝ) / 13 * -(d i : ℝ) = -(4 / 13) * (d i : ℝ) by ring] at h

section Rel

variable {k : ℕ} (hk : 1 ≤ k) {d : Fin 3 → ℤ} (hd : ∑ l, ((d l : ℤ) : ℝ) ^ 2 = 25)
include hk hd

/-- The resting clock gains on the moving clock at `−(4/13) d`. -/
theorem rest_spd_rel_le (i : Fin 3) :
    |groupVelD 2 (famMovMu k) (0 : Fin 3 → ℝ) i - groupVelD 2 (famMovMu k) (spdMom k d) i
      - -(4 / 13) * (d i : ℝ)| ≤ 151 / (10 ^ 7 * k) := by
  have h := abs_le.1 (spd_vel_sub_le hk hd i)
  have h3 := six_le_151 hk
  have h0 : (0 : ℝ) ≤ 3 / (10 ^ 7 * (k : ℝ)) := by positivity
  rw [groupVelD_zero_mom, abs_le]
  constructor <;> linarith [h.1, h.2]

/-- The moving clock gains on the resting clock at `(4/13) d`. -/
theorem spd_rest_rel_le (i : Fin 3) :
    |groupVelD 2 (famMovMu k) (spdMom k d) i - groupVelD 2 (famMovMu k) (0 : Fin 3 → ℝ) i
      - 4 / 13 * (d i : ℝ)| ≤ 151 / (10 ^ 7 * k) := by
  have h := abs_le.1 (spd_vel_sub_le hk hd i)
  have h3 := six_le_151 hk
  have h0 : (0 : ℝ) ≤ 3 / (10 ^ 7 * (k : ℝ)) := by positivity
  rw [groupVelD_zero_mom, abs_le]
  constructor <;> linarith [h.1, h.2]

/-- The returning clock gains on the moving clock at `−(8/13) d`. -/
theorem spdBack_spd_rel_le (i : Fin 3) :
    |groupVelD 2 (famMovMu k) (spdMom k (-d)) i - groupVelD 2 (famMovMu k) (spdMom k d) i
      - -(8 / 13) * (d i : ℝ)| ≤ 151 / (10 ^ 7 * k) := by
  have h := abs_le.1 (spd_vel_sub_le hk hd i)
  have h' := abs_le.1 (spd_vel_neg_sub_le hk hd i)
  have h3 := six_le_151 hk
  rw [abs_le]
  constructor <;> linarith [h.1, h.2, h'.1, h'.2]

/-- The moving clock gains on the returning clock at `(8/13) d`. -/
theorem spd_spdBack_rel_le (i : Fin 3) :
    |groupVelD 2 (famMovMu k) (spdMom k d) i - groupVelD 2 (famMovMu k) (spdMom k (-d)) i
      - 8 / 13 * (d i : ℝ)| ≤ 151 / (10 ^ 7 * k) := by
  have h := abs_le.1 (spd_vel_sub_le hk hd i)
  have h' := abs_le.1 (spd_vel_neg_sub_le hk hd i)
  have h3 := six_le_151 hk
  rw [abs_le]
  constructor <;> linarith [h.1, h.2, h'.1, h'.2]

/-- The resting clock gains on the returning clock at `(4/13) d`. -/
theorem rest_spdBack_rel_le (i : Fin 3) :
    |groupVelD 2 (famMovMu k) (0 : Fin 3 → ℝ) i - groupVelD 2 (famMovMu k) (spdMom k (-d)) i
      - 4 / 13 * (d i : ℝ)| ≤ 151 / (10 ^ 7 * k) := by
  have h' := abs_le.1 (spd_vel_neg_sub_le hk hd i)
  have h3 := six_le_151 hk
  have h0 : (0 : ℝ) ≤ 3 / (10 ^ 7 * (k : ℝ)) := by positivity
  rw [groupVelD_zero_mom, abs_le]
  constructor <;> linarith [h'.1, h'.2]

/-- The returning clock gains on the resting clock at `−(4/13) d`. -/
theorem spdBack_rest_rel_le (i : Fin 3) :
    |groupVelD 2 (famMovMu k) (spdMom k (-d)) i - groupVelD 2 (famMovMu k) (0 : Fin 3 → ℝ) i
      - -(4 / 13) * (d i : ℝ)| ≤ 151 / (10 ^ 7 * k) := by
  have h' := abs_le.1 (spd_vel_neg_sub_le hk hd i)
  have h3 := six_le_151 hk
  have h0 : (0 : ℝ) ≤ 3 / (10 ^ 7 * (k : ℝ)) := by positivity
  rw [groupVelD_zero_mom, abs_le]
  constructor <;> linarith [h'.1, h'.2]

end Rel

/-! ### The bounds -/

theorem famMovB_spd_p : famMovB 780 349 2250 + (12 / 13 - 4 / 5) * (780 / 349) ≤ 11 := by
  have hπ := Real.pi_lt_d2
  unfold famMovB
  norm_num
  linarith

theorem famMovB_spd_p_rest : famMovB 780 349 2250 + (1 - 4 / 5) * (780 / 349) ≤ 11 := by
  have hπ := Real.pi_lt_d2
  unfold famMovB
  norm_num
  linarith

theorem famMovB_spd_q : famMovB 3380 2990 21050 + (12 / 13 - 4 / 5) * (3380 / 2990) ≤ 7 := by
  have hπ := Real.pi_lt_d2
  unfold famMovB
  norm_num
  linarith

theorem famMovB_spd_s : famMovB 5980 2600 20250 + (12 / 13 - 4 / 5) * (5980 / 2600) ≤ 12 := by
  have hπ := Real.pi_lt_d2
  unfold famMovB
  norm_num
  linarith

theorem famMovB_spd_s_rest : famMovB 5980 2600 20250 + (1 - 4 / 5) * (5980 / 2600) ≤ 12 := by
  have hπ := Real.pi_lt_d2
  unfold famMovB
  norm_num
  linarith

section Counts

variable {L : ℕ} [NeZero L] {a b : ℕ}

set_option maxHeartbeats 800000 in
/-- ★★★ **The moving clock's count up to the event `p`**, at the second speed along `d/5`: at any
reading time within `780 Q k/(2250 k)` of `780 Q k` the pointer has a tick count whose product
with the rest tick is within `11 Q` of `(12 / 13) · 780 Q k`. -/
theorem torus_spd_passes_rest {Q k : ℕ} (hk : 1 ≤ k) (hQ : 10 ^ 40 * k ^ 8 ≤ Q) (hQ3 : 3 ∣ Q)
    (hL : L = 65536 * Q * k) {d : Fin 3 → ℤ} (hd : ∑ l, ((d l : ℤ) : ℝ) ^ 2 = 25) {i₀ : Fin 3}
    (hi₀ : 4 ≤ |((d i₀ : ℤ) : ℝ)|)
    (e₁ : ((Fin 3 → ZMod L) × (Fin 2 × Fin 2)) × Fin 2 ≃ Fin (a + 1))
    (e₂ : ((Fin 3 → ZMod L) × (Fin 2 × Fin 2)) × Fin 2 ≃ Fin (b + 1)) {t : ℝ}
    (ht1 : 780 * (Q : ℝ) * k - 780 * Q * k / (2250 * k) ≤ t)
    (ht2 : t ≤ 780 * (Q : ℝ) * k + 780 * Q * k / (2250 * k)) :
    ∃ N : ℕ, IsMeetCount hk hQ hL e₁ e₂ 0 (spdLo Q d) (fun l => -240 * d l) t N
      ∧ |(N : ℝ) * (2 * Real.pi / (16 / (Q : ℝ))) - 12 / 13 * (780 * (Q : ℝ) * k)|
          ≤ (11 : ℝ) * Q := by
  have hQ0 : (0 : ℝ) ≤ Q := Nat.cast_nonneg _
  have hQ1 : 1 ≤ Q := by
    have : 1 ≤ 10 ^ 40 * k ^ 8 := Nat.one_le_iff_ne_zero.2 (by positivity)
    omega
  have hc3 : ∀ l, |((((fun l => -240 * d l) : Fin 3 → ℤ) l : ℤ) : ℝ)| ≤ 1200 := fun l => by
    have h := spd_abs_le hd l
    push_cast
    rw [abs_mul]
    norm_num
    linarith
  have hc2 : 960 ≤ |((((fun l => -240 * d l) : Fin 3 → ℤ) i₀ : ℤ) : ℝ)| := by
    push_cast
    rw [abs_mul]
    norm_num
    linarith
  obtain ⟨N, hN, hb⟩ := torus_family_meeting_count (τ := 780) (D := 349) (W := 2250)
    hk hQ hL e₁ e₂ 0 (spdLo Q d) 0 (spdMom k d)
    (fun l => by simp)
    (fun l => spdMom_eq_angle hk hQ1 hQ3 hL d l)
    (12 / 13) (by norm_num) (by norm_num)
    (fun h1 h2 => spdRate_mem hk hd h1 h2) (fun i => -(4 / 13) * (d i : ℝ))
    (rest_spd_rel_le hk hd) (fun l => -240 * d l) (by norm_num) (by norm_num)
    (fun l => by push_cast; ring)
    (fun l => by
      have h2 := div_le_div_of_nonneg_right (hc3 l) (by norm_num : (0 : ℝ) ≤ 2250)
      push_cast at h2 ⊢
      linarith)
    i₀ ((hc3 i₀).trans (by norm_num)) (by norm_num) (by norm_num) (by norm_num)
    (by
      have h2 := div_le_div_of_nonneg_right hc2 (by norm_num : (0 : ℝ) ≤ 349)
      push_cast at h2 ⊢
      linarith)
    (by have := ht1; push_cast at this ⊢; exact this)
    (by have := ht2; push_cast at this ⊢; exact this)
  refine ⟨N, hN, ?_⟩
  have hB := mul_le_mul_of_nonneg_left famMovB_spd_p hQ0
  push_cast at hb
  linarith

set_option maxHeartbeats 800000 in
/-- ★★★ **The resting clock's count up to the event `p`**, at the second speed along `d/5`: at any
reading time within `780 Q k/(2250 k)` of `780 Q k` the pointer has a tick count whose product
with the rest tick is within `11 Q` of `(1) · 780 Q k`. -/
theorem torus_rest_passed_by_spd {Q k : ℕ} (hk : 1 ≤ k) (hQ : 10 ^ 40 * k ^ 8 ≤ Q) (hQ3 : 3 ∣ Q)
    (hL : L = 65536 * Q * k) {d : Fin 3 → ℤ} (hd : ∑ l, ((d l : ℤ) : ℝ) ^ 2 = 25) {i₀ : Fin 3}
    (hi₀ : 4 ≤ |((d i₀ : ℤ) : ℝ)|)
    (e₁ : ((Fin 3 → ZMod L) × (Fin 2 × Fin 2)) × Fin 2 ≃ Fin (a + 1))
    (e₂ : ((Fin 3 → ZMod L) × (Fin 2 × Fin 2)) × Fin 2 ≃ Fin (b + 1)) {t : ℝ}
    (ht1 : 780 * (Q : ℝ) * k - 780 * Q * k / (2250 * k) ≤ t)
    (ht2 : t ≤ 780 * (Q : ℝ) * k + 780 * Q * k / (2250 * k)) :
    ∃ N : ℕ, IsMeetCount hk hQ hL e₁ e₂ (spdLo Q d) 0 (fun l => 240 * d l) t N
      ∧ |(N : ℝ) * (2 * Real.pi / (16 / (Q : ℝ))) - 1 * (780 * (Q : ℝ) * k)|
          ≤ (11 : ℝ) * Q := by
  have hQ0 : (0 : ℝ) ≤ Q := Nat.cast_nonneg _
  have hQ1 : 1 ≤ Q := by
    have : 1 ≤ 10 ^ 40 * k ^ 8 := Nat.one_le_iff_ne_zero.2 (by positivity)
    omega
  have hc3 : ∀ l, |((((fun l => 240 * d l) : Fin 3 → ℤ) l : ℤ) : ℝ)| ≤ 1200 := fun l => by
    have h := spd_abs_le hd l
    push_cast
    rw [abs_mul]
    norm_num
    linarith
  have hc2 : 960 ≤ |((((fun l => 240 * d l) : Fin 3 → ℤ) i₀ : ℤ) : ℝ)| := by
    push_cast
    rw [abs_mul]
    norm_num
    linarith
  obtain ⟨N, hN, hb⟩ := torus_family_meeting_count (τ := 780) (D := 349) (W := 2250)
    hk hQ hL e₁ e₂ (spdLo Q d) 0 (spdMom k d) 0
    (fun l => spdMom_eq_angle hk hQ1 hQ3 hL d l)
    (fun l => by simp)
    1 (by norm_num) le_rfl
    (fun h1 _ => restRate_mem hk h1) (fun i => 4 / 13 * (d i : ℝ))
    (spd_rest_rel_le hk hd) (fun l => 240 * d l) (by norm_num) (by norm_num)
    (fun l => by push_cast; ring)
    (fun l => by
      have h2 := div_le_div_of_nonneg_right (hc3 l) (by norm_num : (0 : ℝ) ≤ 2250)
      push_cast at h2 ⊢
      linarith)
    i₀ ((hc3 i₀).trans (by norm_num)) (by norm_num) (by norm_num) (by norm_num)
    (by
      have h2 := div_le_div_of_nonneg_right hc2 (by norm_num : (0 : ℝ) ≤ 349)
      push_cast at h2 ⊢
      linarith)
    (by have := ht1; push_cast at this ⊢; exact this)
    (by have := ht2; push_cast at this ⊢; exact this)
  refine ⟨N, hN, ?_⟩
  have hB := mul_le_mul_of_nonneg_left famMovB_spd_p_rest hQ0
  push_cast at hb
  rw [one_mul] at hb ⊢
  linarith

set_option maxHeartbeats 800000 in
/-- ★★★ **The moving clock's count up to the event `q`**, at the second speed along `d/5`: at any
reading time within `3380 Q k/(21050 k)` of `3380 Q k` the pointer has a tick count whose product
with the rest tick is within `7 Q` of `(12 / 13) · 3380 Q k`. -/
theorem torus_spdBack_meets_spd {Q k : ℕ} (hk : 1 ≤ k) (hQ : 10 ^ 40 * k ^ 8 ≤ Q) (hQ3 : 3 ∣ Q)
    (hL : L = 65536 * Q * k) {d : Fin 3 → ℤ} (hd : ∑ l, ((d l : ℤ) : ℝ) ^ 2 = 25) {i₀ : Fin 3}
    (hi₀ : 4 ≤ |((d i₀ : ℤ) : ℝ)|)
    (e₁ : ((Fin 3 → ZMod L) × (Fin 2 × Fin 2)) × Fin 2 ≃ Fin (a + 1))
    (e₂ : ((Fin 3 → ZMod L) × (Fin 2 × Fin 2)) × Fin 2 ≃ Fin (b + 1)) {t : ℝ}
    (ht1 : 3380 * (Q : ℝ) * k - 3380 * Q * k / (21050 * k) ≤ t)
    (ht2 : t ≤ 3380 * (Q : ℝ) * k + 3380 * Q * k / (21050 * k)) :
    ∃ N : ℕ, IsMeetCount hk hQ hL e₁ e₂ (spdLo Q (-d)) (spdLo Q d) (fun l => -2080 * d l) t N
      ∧ |(N : ℝ) * (2 * Real.pi / (16 / (Q : ℝ))) - 12 / 13 * (3380 * (Q : ℝ) * k)|
          ≤ (7 : ℝ) * Q := by
  have hQ0 : (0 : ℝ) ≤ Q := Nat.cast_nonneg _
  have hQ1 : 1 ≤ Q := by
    have : 1 ≤ 10 ^ 40 * k ^ 8 := Nat.one_le_iff_ne_zero.2 (by positivity)
    omega
  have hc3 : ∀ l, |((((fun l => -2080 * d l) : Fin 3 → ℤ) l : ℤ) : ℝ)| ≤ 10400 := fun l => by
    have h := spd_abs_le hd l
    push_cast
    rw [abs_mul]
    norm_num
    linarith
  have hc2 : 8320 ≤ |((((fun l => -2080 * d l) : Fin 3 → ℤ) i₀ : ℤ) : ℝ)| := by
    push_cast
    rw [abs_mul]
    norm_num
    linarith
  obtain ⟨N, hN, hb⟩ := torus_family_meeting_count (τ := 3380) (D := 2990) (W := 21050)
    hk hQ hL e₁ e₂ (spdLo Q (-d)) (spdLo Q d) (spdMom k (-d)) (spdMom k d)
    (fun l => spdMom_eq_angle hk hQ1 hQ3 hL (-d) l)
    (fun l => spdMom_eq_angle hk hQ1 hQ3 hL d l)
    (12 / 13) (by norm_num) (by norm_num)
    (fun h1 h2 => spdRate_mem hk hd h1 h2) (fun i => -(8 / 13) * (d i : ℝ))
    (spdBack_spd_rel_le hk hd) (fun l => -2080 * d l) (by norm_num) (by norm_num)
    (fun l => by push_cast; ring)
    (fun l => by
      have h2 := div_le_div_of_nonneg_right (hc3 l) (by norm_num : (0 : ℝ) ≤ 21050)
      push_cast at h2 ⊢
      linarith)
    i₀ ((hc3 i₀).trans (by norm_num)) (by norm_num) (by norm_num) (by norm_num)
    (by
      have h2 := div_le_div_of_nonneg_right hc2 (by norm_num : (0 : ℝ) ≤ 2990)
      push_cast at h2 ⊢
      linarith)
    (by have := ht1; push_cast at this ⊢; exact this)
    (by have := ht2; push_cast at this ⊢; exact this)
  refine ⟨N, hN, ?_⟩
  have hB := mul_le_mul_of_nonneg_left famMovB_spd_q hQ0
  push_cast at hb
  linarith

set_option maxHeartbeats 800000 in
/-- ★★★ **The returning clock's count up to the event `q`**, at the second speed along `d/5`: at any
reading time within `3380 Q k/(21050 k)` of `3380 Q k` the pointer has a tick count whose product
with the rest tick is within `7 Q` of `(12 / 13) · 3380 Q k`. -/
theorem torus_spd_meets_spdBack {Q k : ℕ} (hk : 1 ≤ k) (hQ : 10 ^ 40 * k ^ 8 ≤ Q) (hQ3 : 3 ∣ Q)
    (hL : L = 65536 * Q * k) {d : Fin 3 → ℤ} (hd : ∑ l, ((d l : ℤ) : ℝ) ^ 2 = 25) {i₀ : Fin 3}
    (hi₀ : 4 ≤ |((d i₀ : ℤ) : ℝ)|)
    (e₁ : ((Fin 3 → ZMod L) × (Fin 2 × Fin 2)) × Fin 2 ≃ Fin (a + 1))
    (e₂ : ((Fin 3 → ZMod L) × (Fin 2 × Fin 2)) × Fin 2 ≃ Fin (b + 1)) {t : ℝ}
    (ht1 : 3380 * (Q : ℝ) * k - 3380 * Q * k / (21050 * k) ≤ t)
    (ht2 : t ≤ 3380 * (Q : ℝ) * k + 3380 * Q * k / (21050 * k)) :
    ∃ N : ℕ, IsMeetCount hk hQ hL e₁ e₂ (spdLo Q d) (spdLo Q (-d)) (fun l => 2080 * d l) t N
      ∧ |(N : ℝ) * (2 * Real.pi / (16 / (Q : ℝ))) - 12 / 13 * (3380 * (Q : ℝ) * k)|
          ≤ (7 : ℝ) * Q := by
  have hQ0 : (0 : ℝ) ≤ Q := Nat.cast_nonneg _
  have hQ1 : 1 ≤ Q := by
    have : 1 ≤ 10 ^ 40 * k ^ 8 := Nat.one_le_iff_ne_zero.2 (by positivity)
    omega
  have hc3 : ∀ l, |((((fun l => 2080 * d l) : Fin 3 → ℤ) l : ℤ) : ℝ)| ≤ 10400 := fun l => by
    have h := spd_abs_le hd l
    push_cast
    rw [abs_mul]
    norm_num
    linarith
  have hc2 : 8320 ≤ |((((fun l => 2080 * d l) : Fin 3 → ℤ) i₀ : ℤ) : ℝ)| := by
    push_cast
    rw [abs_mul]
    norm_num
    linarith
  obtain ⟨N, hN, hb⟩ := torus_family_meeting_count (τ := 3380) (D := 2990) (W := 21050)
    hk hQ hL e₁ e₂ (spdLo Q d) (spdLo Q (-d)) (spdMom k d) (spdMom k (-d))
    (fun l => spdMom_eq_angle hk hQ1 hQ3 hL d l)
    (fun l => spdMom_eq_angle hk hQ1 hQ3 hL (-d) l)
    (12 / 13) (by norm_num) (by norm_num)
    (fun h1 h2 => spdRate_mem hk (sq_sum_neg25 hd) h1 h2) (fun i => 8 / 13 * (d i : ℝ))
    (spd_spdBack_rel_le hk hd) (fun l => 2080 * d l) (by norm_num) (by norm_num)
    (fun l => by push_cast; ring)
    (fun l => by
      have h2 := div_le_div_of_nonneg_right (hc3 l) (by norm_num : (0 : ℝ) ≤ 21050)
      push_cast at h2 ⊢
      linarith)
    i₀ ((hc3 i₀).trans (by norm_num)) (by norm_num) (by norm_num) (by norm_num)
    (by
      have h2 := div_le_div_of_nonneg_right hc2 (by norm_num : (0 : ℝ) ≤ 2990)
      push_cast at h2 ⊢
      linarith)
    (by have := ht1; push_cast at this ⊢; exact this)
    (by have := ht2; push_cast at this ⊢; exact this)
  refine ⟨N, hN, ?_⟩
  have hB := mul_le_mul_of_nonneg_left famMovB_spd_q hQ0
  push_cast at hb
  linarith

set_option maxHeartbeats 800000 in
/-- ★★★ **The returning clock's count up to the event `s`**, at the second speed along `d/5`: at any
reading time within `5980 Q k/(20250 k)` of `5980 Q k` the pointer has a tick count whose product
with the rest tick is within `12 Q` of `(12 / 13) · 5980 Q k`. -/
theorem torus_spdBack_passes_rest {Q k : ℕ} (hk : 1 ≤ k) (hQ : 10 ^ 40 * k ^ 8 ≤ Q) (hQ3 : 3 ∣ Q)
    (hL : L = 65536 * Q * k) {d : Fin 3 → ℤ} (hd : ∑ l, ((d l : ℤ) : ℝ) ^ 2 = 25) {i₀ : Fin 3}
    (hi₀ : 4 ≤ |((d i₀ : ℤ) : ℝ)|)
    (e₁ : ((Fin 3 → ZMod L) × (Fin 2 × Fin 2)) × Fin 2 ≃ Fin (a + 1))
    (e₂ : ((Fin 3 → ZMod L) × (Fin 2 × Fin 2)) × Fin 2 ≃ Fin (b + 1)) {t : ℝ}
    (ht1 : 5980 * (Q : ℝ) * k - 5980 * Q * k / (20250 * k) ≤ t)
    (ht2 : t ≤ 5980 * (Q : ℝ) * k + 5980 * Q * k / (20250 * k)) :
    ∃ N : ℕ, IsMeetCount hk hQ hL e₁ e₂ 0 (spdLo Q (-d)) (fun l => 1840 * d l) t N
      ∧ |(N : ℝ) * (2 * Real.pi / (16 / (Q : ℝ))) - 12 / 13 * (5980 * (Q : ℝ) * k)|
          ≤ (12 : ℝ) * Q := by
  have hQ0 : (0 : ℝ) ≤ Q := Nat.cast_nonneg _
  have hQ1 : 1 ≤ Q := by
    have : 1 ≤ 10 ^ 40 * k ^ 8 := Nat.one_le_iff_ne_zero.2 (by positivity)
    omega
  have hc3 : ∀ l, |((((fun l => 1840 * d l) : Fin 3 → ℤ) l : ℤ) : ℝ)| ≤ 9200 := fun l => by
    have h := spd_abs_le hd l
    push_cast
    rw [abs_mul]
    norm_num
    linarith
  have hc2 : 7360 ≤ |((((fun l => 1840 * d l) : Fin 3 → ℤ) i₀ : ℤ) : ℝ)| := by
    push_cast
    rw [abs_mul]
    norm_num
    linarith
  obtain ⟨N, hN, hb⟩ := torus_family_meeting_count (τ := 5980) (D := 2600) (W := 20250)
    hk hQ hL e₁ e₂ 0 (spdLo Q (-d)) 0 (spdMom k (-d))
    (fun l => by simp)
    (fun l => spdMom_eq_angle hk hQ1 hQ3 hL (-d) l)
    (12 / 13) (by norm_num) (by norm_num)
    (fun h1 h2 => spdRate_mem hk (sq_sum_neg25 hd) h1 h2) (fun i => 4 / 13 * (d i : ℝ))
    (rest_spdBack_rel_le hk hd) (fun l => 1840 * d l) (by norm_num) (by norm_num)
    (fun l => by push_cast; ring)
    (fun l => by
      have h2 := div_le_div_of_nonneg_right (hc3 l) (by norm_num : (0 : ℝ) ≤ 20250)
      push_cast at h2 ⊢
      linarith)
    i₀ ((hc3 i₀).trans (by norm_num)) (by norm_num) (by norm_num) (by norm_num)
    (by
      have h2 := div_le_div_of_nonneg_right hc2 (by norm_num : (0 : ℝ) ≤ 2600)
      push_cast at h2 ⊢
      linarith)
    (by have := ht1; push_cast at this ⊢; exact this)
    (by have := ht2; push_cast at this ⊢; exact this)
  refine ⟨N, hN, ?_⟩
  have hB := mul_le_mul_of_nonneg_left famMovB_spd_s hQ0
  push_cast at hb
  linarith

set_option maxHeartbeats 800000 in
/-- ★★★ **The resting clock's count up to the event `s`**, at the second speed along `d/5`: at any
reading time within `5980 Q k/(20250 k)` of `5980 Q k` the pointer has a tick count whose product
with the rest tick is within `12 Q` of `(1) · 5980 Q k`. -/
theorem torus_rest_passed_by_spdBack {Q k : ℕ} (hk : 1 ≤ k) (hQ : 10 ^ 40 * k ^ 8 ≤ Q) (hQ3 : 3 ∣ Q)
    (hL : L = 65536 * Q * k) {d : Fin 3 → ℤ} (hd : ∑ l, ((d l : ℤ) : ℝ) ^ 2 = 25) {i₀ : Fin 3}
    (hi₀ : 4 ≤ |((d i₀ : ℤ) : ℝ)|)
    (e₁ : ((Fin 3 → ZMod L) × (Fin 2 × Fin 2)) × Fin 2 ≃ Fin (a + 1))
    (e₂ : ((Fin 3 → ZMod L) × (Fin 2 × Fin 2)) × Fin 2 ≃ Fin (b + 1)) {t : ℝ}
    (ht1 : 5980 * (Q : ℝ) * k - 5980 * Q * k / (20250 * k) ≤ t)
    (ht2 : t ≤ 5980 * (Q : ℝ) * k + 5980 * Q * k / (20250 * k)) :
    ∃ N : ℕ, IsMeetCount hk hQ hL e₁ e₂ (spdLo Q (-d)) 0 (fun l => -1840 * d l) t N
      ∧ |(N : ℝ) * (2 * Real.pi / (16 / (Q : ℝ))) - 1 * (5980 * (Q : ℝ) * k)|
          ≤ (12 : ℝ) * Q := by
  have hQ0 : (0 : ℝ) ≤ Q := Nat.cast_nonneg _
  have hQ1 : 1 ≤ Q := by
    have : 1 ≤ 10 ^ 40 * k ^ 8 := Nat.one_le_iff_ne_zero.2 (by positivity)
    omega
  have hc3 : ∀ l, |((((fun l => -1840 * d l) : Fin 3 → ℤ) l : ℤ) : ℝ)| ≤ 9200 := fun l => by
    have h := spd_abs_le hd l
    push_cast
    rw [abs_mul]
    norm_num
    linarith
  have hc2 : 7360 ≤ |((((fun l => -1840 * d l) : Fin 3 → ℤ) i₀ : ℤ) : ℝ)| := by
    push_cast
    rw [abs_mul]
    norm_num
    linarith
  obtain ⟨N, hN, hb⟩ := torus_family_meeting_count (τ := 5980) (D := 2600) (W := 20250)
    hk hQ hL e₁ e₂ (spdLo Q (-d)) 0 (spdMom k (-d)) 0
    (fun l => spdMom_eq_angle hk hQ1 hQ3 hL (-d) l)
    (fun l => by simp)
    1 (by norm_num) le_rfl
    (fun h1 _ => restRate_mem hk h1) (fun i => -(4 / 13) * (d i : ℝ))
    (spdBack_rest_rel_le hk hd) (fun l => -1840 * d l) (by norm_num) (by norm_num)
    (fun l => by push_cast; ring)
    (fun l => by
      have h2 := div_le_div_of_nonneg_right (hc3 l) (by norm_num : (0 : ℝ) ≤ 20250)
      push_cast at h2 ⊢
      linarith)
    i₀ ((hc3 i₀).trans (by norm_num)) (by norm_num) (by norm_num) (by norm_num)
    (by
      have h2 := div_le_div_of_nonneg_right hc2 (by norm_num : (0 : ℝ) ≤ 2600)
      push_cast at h2 ⊢
      linarith)
    (by have := ht1; push_cast at this ⊢; exact this)
    (by have := ht2; push_cast at this ⊢; exact this)
  refine ⟨N, hN, ?_⟩
  have hB := mul_le_mul_of_nonneg_left famMovB_spd_s_rest hQ0
  push_cast at hb
  rw [one_mul] at hb ⊢
  linarith

end Counts

/-! ### The triangle -/

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

theorem sqrt_one_sub_five_thirteenths_sq : Real.sqrt (1 - (5 / 13 : ℝ) ^ 2) = 12 / 13 := by
  rw [show (1 : ℝ) - (5 / 13) ^ 2 = (12 / 13) ^ 2 by norm_num]
  exact Real.sqrt_sq (by norm_num)

/-- ★ **The triangle's inequalities at speed `5/13` from six readings with any errors.** The
out clock's readings within `a_p Q`, `a_q Q` of `(12/13) · 780 Q k`, `(12/13) · 3380 Q k`; the
returning clock's within `b_q Q`, `b_s Q` of `(12/13) · 3380 Q k`, `(12/13) · 5980 Q k`; the
resting clock's within `c_p Q`, `c_s Q` of `780 Q k`, `5980 Q k`. -/
theorem speed_triangle_bounds {Q k : ℝ} (hQ : 0 < Q) (hk : 0 < k) {n : E} (hn : ‖n‖ = 1)
    {p q s : ℝ × E} (hpq : q - p = (2600 * Q * k, (2600 * Q * k) • ((5 / 13 : ℝ) • n)))
    (hqs : s - q = (2600 * Q * k, (2600 * Q * k) • (-((5 / 13 : ℝ) • n))))
    {aP aQ bQ bS cP cS ap aq bq bs cp cs : ℝ}
    (hAp : |aP - 12 / 13 * (780 * Q * k)| ≤ ap * Q)
    (hAq : |aQ - 12 / 13 * (3380 * Q * k)| ≤ aq * Q)
    (hBq : |bQ - 12 / 13 * (3380 * Q * k)| ≤ bq * Q)
    (hBs : |bS - 12 / 13 * (5980 * Q * k)| ≤ bs * Q)
    (hCp : |cP - 780 * Q * k| ≤ cp * Q) (hCs : |cS - 5980 * Q * k| ≤ cs * Q) :
    |(aQ - aP) - properTime (q - p)| ≤ (ap + aq) * Q
      ∧ |(bS - bQ) - properTime (s - q)| ≤ (bq + bs) * Q
      ∧ |(cS - cP) - properTime (s - p)| ≤ (cp + cs) * Q
      ∧ 400 * Q * k - (ap + aq + bq + bs + cp + cs) * Q
          ≤ (cS - cP) - (aQ - aP) - (bS - bQ) := by
  have hT : (0 : ℝ) < 2600 * Q * k := by positivity
  have a1 := abs_le.1 hAp
  have a2 := abs_le.1 hAq
  have a3 := abs_le.1 hBq
  have a4 := abs_le.1 hBs
  have a5 := abs_le.1 hCp
  have a6 := abs_le.1 hCs
  have hu : ‖(5 / 13 : ℝ) • n‖ = 5 / 13 := by
    rw [norm_smul, hn, mul_one, Real.norm_eq_abs, abs_of_pos (by norm_num)]
  have pt1 : properTime (q - p) = 12 / 13 * (2600 * Q * k) := by
    rw [hpq, properTime_worldline _ hT.le, hu, sqrt_one_sub_five_thirteenths_sq]
  have pt2 : properTime (s - q) = 12 / 13 * (2600 * Q * k) := by
    rw [hqs, properTime_worldline _ hT.le, norm_neg, hu, sqrt_one_sub_five_thirteenths_sq]
  have pt3 := properTime_out_back hT.le hpq hqs
  rw [pt1, pt2, pt3]
  refine ⟨?_, ?_, ?_, by linarith⟩
  · rw [abs_le]
    constructor <;> linarith
  · rw [abs_le]
    constructor <;> linarith
  · rw [abs_le]
    constructor <;> linarith

section Run

variable {L : ℕ} [NeZero L] {a b : ℕ}

/-- ★★★ **The triangle at a second speed.** The family `k ≥ 1`, `L = 65536 Q k`,
`Q ≥ 10⁴⁰ k⁸`, `3 ∣ Q`; `d` an integer vector with `d₀² + d₁² + d₂² = 25` (an axis, or
`(±4, ±3, 0)` and its permutations); three copies of one clock, at rest, at `5/13` of the lattice
speed along `d/5`, and at its reverse; `n` a unit vector, events with `q − p = (T, T • (5/13) n)`
and `s − q = (T, −T • (5/13) n)`, `T = 2600 Q k`. Six pairs of clocks, each with a pointer gated
by "the two clocks are near" that reads the second clock, at the flow times `780 Q k`,
`3380 Q k`, `5980 Q k`. The six pointers have tick counts; with the rest tick `2π/(16/Q)`, the
moving clock's reading, the returning clock's and the resting clock's are within `18 Q`, `19 Q`
and `23 Q` of the proper times of `q − p`, `s − q` and `s − p`, and the third exceeds the sum of
the first two by at least `400 Q k − 60 Q`. -/
theorem torus_family_triangle_speed {Q k : ℕ} (hk : 1 ≤ k) (hQ : 10 ^ 40 * k ^ 8 ≤ Q)
    (hQ3 : 3 ∣ Q) (hL : L = 65536 * Q * k) {d : Fin 3 → ℤ}
    (hd : ∑ l, ((d l : ℤ) : ℝ) ^ 2 = 25) {i₀ : Fin 3} (hi₀ : 4 ≤ |((d i₀ : ℤ) : ℝ)|)
    (e₁ : ((Fin 3 → ZMod L) × (Fin 2 × Fin 2)) × Fin 2 ≃ Fin (a + 1))
    (e₂ : ((Fin 3 → ZMod L) × (Fin 2 × Fin 2)) × Fin 2 ≃ Fin (b + 1))
    {tAp tCp tAq tBq tBs tCs : ℝ}
    (hAp : |tAp - 780 * (Q : ℝ) * k| ≤ 780 * Q * k / (2250 * k))
    (hCp : |tCp - 780 * (Q : ℝ) * k| ≤ 780 * Q * k / (2250 * k))
    (hAq : |tAq - 3380 * (Q : ℝ) * k| ≤ 3380 * Q * k / (21050 * k))
    (hBq : |tBq - 3380 * (Q : ℝ) * k| ≤ 3380 * Q * k / (21050 * k))
    (hBs : |tBs - 5980 * (Q : ℝ) * k| ≤ 5980 * Q * k / (20250 * k))
    (hCs : |tCs - 5980 * (Q : ℝ) * k| ≤ 5980 * Q * k / (20250 * k)) {n : E} (hn : ‖n‖ = 1)
    {p q s : ℝ × E}
    (hpq : q - p = (2600 * (Q : ℝ) * k, (2600 * (Q : ℝ) * k) • ((5 / 13 : ℝ) • n)))
    (hqs : s - q = (2600 * (Q : ℝ) * k, (2600 * (Q : ℝ) * k) • (-((5 / 13 : ℝ) • n)))) :
    ∃ NAp NCp NAq NBq NBs NCs : ℕ,
      IsMeetCount hk hQ hL e₁ e₂ 0 (spdLo Q d) (fun l => -240 * d l) tAp NAp
      ∧ IsMeetCount hk hQ hL e₁ e₂ (spdLo Q d) 0 (fun l => 240 * d l) tCp NCp
      ∧ IsMeetCount hk hQ hL e₁ e₂ (spdLo Q (-d)) (spdLo Q d)
          (fun l => -2080 * d l) tAq NAq
      ∧ IsMeetCount hk hQ hL e₁ e₂ (spdLo Q d) (spdLo Q (-d))
          (fun l => 2080 * d l) tBq NBq
      ∧ IsMeetCount hk hQ hL e₁ e₂ 0 (spdLo Q (-d)) (fun l => 1840 * d l) tBs NBs
      ∧ IsMeetCount hk hQ hL e₁ e₂ (spdLo Q (-d)) 0 (fun l => -1840 * d l) tCs NCs
      ∧ (|((NAq : ℝ) * (2 * Real.pi / (16 / (Q : ℝ))) - (NAp : ℝ) * (2 * Real.pi / (16 / (Q : ℝ))))
            - properTime (q - p)| ≤ (18 : ℝ) * Q)
      ∧ (|((NBs : ℝ) * (2 * Real.pi / (16 / (Q : ℝ))) - (NBq : ℝ) * (2 * Real.pi / (16 / (Q : ℝ))))
            - properTime (s - q)| ≤ (19 : ℝ) * Q)
      ∧ (|((NCs : ℝ) * (2 * Real.pi / (16 / (Q : ℝ))) - (NCp : ℝ) * (2 * Real.pi / (16 / (Q : ℝ))))
            - properTime (s - p)| ≤ (23 : ℝ) * Q)
      ∧ (400 * (Q : ℝ) * k - 60 * Q
          ≤ ((NCs : ℝ) * (2 * Real.pi / (16 / (Q : ℝ)))
              - (NCp : ℝ) * (2 * Real.pi / (16 / (Q : ℝ))))
            - ((NAq : ℝ) * (2 * Real.pi / (16 / (Q : ℝ)))
              - (NAp : ℝ) * (2 * Real.pi / (16 / (Q : ℝ))))
            - ((NBs : ℝ) * (2 * Real.pi / (16 / (Q : ℝ)))
              - (NBq : ℝ) * (2 * Real.pi / (16 / (Q : ℝ))))) := by
  have hk1 : (1 : ℝ) ≤ k := by exact_mod_cast hk
  have hk0 : (0 : ℝ) < k := by linarith
  have hQr : (10 : ℝ) ^ 40 * (k : ℝ) ^ 8 ≤ Q := by exact_mod_cast hQ
  have hQ0 : (0 : ℝ) < Q := lt_of_lt_of_le (by positivity) hQr
  have wAp := abs_le.1 hAp
  have wCp := abs_le.1 hCp
  have wAq := abs_le.1 hAq
  have wBq := abs_le.1 hBq
  have wBs := abs_le.1 hBs
  have wCs := abs_le.1 hCs
  obtain ⟨NAp, hNAp, bAp⟩ := torus_spd_passes_rest hk hQ hQ3 hL hd hi₀ e₁ e₂ (t := tAp)
    (by linarith [wAp.1]) (by linarith [wAp.2])
  obtain ⟨NCp, hNCp, bCp⟩ := torus_rest_passed_by_spd hk hQ hQ3 hL hd hi₀ e₁ e₂ (t := tCp)
    (by linarith [wCp.1]) (by linarith [wCp.2])
  obtain ⟨NAq, hNAq, bAq⟩ := torus_spdBack_meets_spd hk hQ hQ3 hL hd hi₀ e₁ e₂ (t := tAq)
    (by linarith [wAq.1]) (by linarith [wAq.2])
  obtain ⟨NBq, hNBq, bBq⟩ := torus_spd_meets_spdBack hk hQ hQ3 hL hd hi₀ e₁ e₂ (t := tBq)
    (by linarith [wBq.1]) (by linarith [wBq.2])
  obtain ⟨NBs, hNBs, bBs⟩ := torus_spdBack_passes_rest hk hQ hQ3 hL hd hi₀ e₁ e₂ (t := tBs)
    (by linarith [wBs.1]) (by linarith [wBs.2])
  obtain ⟨NCs, hNCs, bCs⟩ := torus_rest_passed_by_spdBack hk hQ hQ3 hL hd hi₀ e₁ e₂ (t := tCs)
    (by linarith [wCs.1]) (by linarith [wCs.2])
  rw [one_mul] at bCp bCs
  obtain ⟨b1, b2, b3, b4⟩ := speed_triangle_bounds hQ0 hk0 hn hpq hqs bAp bAq bBq bBs bCp bCs
  exact ⟨NAp, NCp, NAq, NBq, NBs, NCs, hNAp, hNCp, hNAq, hNBq, hNBs, hNCs,
    b1.trans (le_of_eq (by ring)), b2.trans (le_of_eq (by ring)),
    b3.trans (le_of_eq (by ring)), (le_of_eq (by ring)).trans b4⟩

end Run

end CSD.RecordLayer
