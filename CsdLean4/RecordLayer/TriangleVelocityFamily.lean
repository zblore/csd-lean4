/-
Copyright (c) 2026 Zayn Blore. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zayn Blore
-/
module

public import CsdLean4.RecordLayer.UnifiedTorusRestMeeting
public import CsdLean4.RecordLayer.ClockReadingTriangleGates

/-!
# The triangle with clocks that move obliquely on the lattice

**Category:** 7-SigmaLayer (the record layer; the geometry half of records→spacetime).
BACKLOG #447 (RS2, tasks 10 and 11; work package 2), towards #298 and #446. No new assumption.

`torus_family_triangle_gates` has its moving clocks along the first axis of the lattice. Here
they move along `(2, 2, 1)/3`, at the same `3/5` of the lattice's speed: the momentum
`(π/(32768 k)) (2, 2, 1)` has the size `κ/k` of the out clock's, and its window `Q · (2, 2, 1)`
is a window of the lattice for every `Q`.

* `oblDir`, `oblLo`, `oblMom`, `oblBackLo`, `oblBackMom`, `oblMom_eq_angle`, `oblMom_sq_sum`,
  `oblSinSq`, `latticeED_oblMom_sq`, `oblSinSq_bounds`;
* ★★ `oblRate_mem`, `oblBackRate_mem` — **the oblique clock's rate is between `4/5` and
  `4/5 + 10⁻⁶/k` of its rest rate**, as the out clock's;
* ★★ `obl_vel_sub_le` — **its velocity is `(4/5)(2, 2, 1)`**, `12/5` along `(2, 2, 1)/3`, within
  `3/(10⁷ k)` on each axis; six relative velocities (`rest_obl_rel_le` …);
* ★★★ `torus_obl_passes_rest`, `torus_rest_passed_by_obl`, `torus_oblBack_meets_obl`,
  `torus_obl_meets_oblBack`, `torus_oblBack_passes_rest`, `torus_rest_passed_by_oblBack` — the
  six counts, read by gates between two clocks, within `9 Q`, `9 Q`, `6 Q`, `6 Q`, `10 Q`,
  `10 Q`;
* ★ `gate_triangle_bounds_gen` — the triangle's inequalities from six readings with any errors;
* ★★★ `torus_family_triangle_oblique` — **the three readings are within `15 Q`, `16 Q`, `19 Q`
  of the proper times of the three sides, and the resting clock's exceeds the sum of the other
  two by at least `1024 Q k − 50 Q`.**

## Exact scope

* **The same detector and the same reading convention.** The clocks, the gate "not within
  `π/(20000 k)` on every axis", the pointer's strength, the rest tick and the reading windows
  are those of the axis triangle. What changes is the time up to which the two clocks are
  known to be apart: along `(2, 2, 1)/3` each axis closes at `2/3` or `1/3` of the speed, so the
  gate's "apart on one axis" holds only up to `T − T/(D k)` with a smaller `D` (`580`, `4000`,
  `3400` against `870`, `6100`, `5200`), and the errors are larger (`15 Q`, `16 Q`, `19 Q`
  against `10 Q`, `11 Q`, `14 Q`). The gap still grows as `k`.
* **One oblique direction and the same speed.** Another speed is not here: with this clock a
  momentum along an axis that is a window of the lattice for every `Q` has `4 p/μ` in
  `{1/4, 1/2, 3/4}`, and the first two give rates `4/√17`, `2/√5` that are not rational.
* **Six runs, each with one pointer, on the fibre where the profiles vanish**, as
  `torus_family_triangle_gates`. The one flow, the placed starts and the open set of starts are
  not repeated for this direction.
* **The events are supplied**; `n` is any unit vector, as in the axis triangle: the statement
  compares readings with proper times and does not use the lattice's direction.

References: `specs/BACKLOG.md` #447, #446, #298; `specs/operational-spacetime-architecture.md`
(N6, N8); `RecordLayer/UnifiedTorusMeetingFamily.lean` (`torus_family_meeting_count`,
`IsMeetCount`); `RecordLayer/UnifiedTorusMovingFamily.lean` (`famMovRate_mem`,
`abs_groupVelD_famMov_sub_le`, `famMovB`); `RecordLayer/UnifiedTorusRestMeeting.lean`
(`restRate_mem`, `groupVelD_zero_mom`); `RecordLayer/UnifiedTorusChartIsotropic.lean`
(`abs_groupVelD_sub_cont_le`); `RecordLayer/ClockReadingTriangleGates.lean`
(`torus_family_triangle_gates`, `gate_triangle_bounds`); `specs/future-work.md`.
-/

@[expose] public section

noncomputable section

open CSD.CV CSD.LF4 Projectivization Matrix.UnitaryGroup MeasureTheory NormedSpace Set
open scoped Manifold ContDiff Matrix Matrix.Norms.L2Operator LinearAlgebra.Projectivization
open scoped Topology Kronecker RealInnerProductSpace

namespace CSD.RecordLayer

/-! ### The oblique momentum -/

/-- The oblique direction `(2, 2, 1)`, of length `3`. -/
def oblDir : Fin 3 → ℤ := ![2, 2, 1]

/-- The window of the oblique clock: `Q · (2, 2, 1)`. -/
def oblLo (Q : ℕ) : Fin 3 → ℤ := fun l => (Q : ℤ) * oblDir l

/-- **The oblique clock's momentum**: `(π/(32768 k)) (2, 2, 1)`, of the size `κ/k` of the out
clock's. -/
def oblMom (k : ℕ) : Fin 3 → ℝ := fun l => Real.pi * (oblDir l : ℝ) / (32768 * k)

/-- The returning oblique clock's window and momentum. -/
def oblBackLo (Q : ℕ) : Fin 3 → ℤ := fun l => -oblLo Q l

/-- The returning oblique clock's momentum. -/
def oblBackMom (k : ℕ) : Fin 3 → ℝ := fun l => -oblMom k l

theorem oblMom_eq_angle {L Q k : ℕ} (hk : 1 ≤ k) (hQ : 1 ≤ Q) (hL : L = 65536 * Q * k)
    (l : Fin 3) : oblMom k l = 2 * Real.pi * ((oblLo Q l : ℤ) : ℝ) / L := by
  have hk1 : (1 : ℝ) ≤ k := by exact_mod_cast hk
  have hQ1 : (1 : ℝ) ≤ Q := by exact_mod_cast hQ
  have hLr : (L : ℝ) = 65536 * Q * k := by rw [hL]; push_cast; ring
  simp only [oblMom, oblLo, hLr]
  push_cast
  field_simp
  ring

theorem oblBackMom_eq_angle {L Q k : ℕ} (hk : 1 ≤ k) (hQ : 1 ≤ Q) (hL : L = 65536 * Q * k)
    (l : Fin 3) : oblBackMom k l = 2 * Real.pi * ((oblBackLo Q l : ℤ) : ℝ) / L := by
  unfold oblBackMom oblBackLo
  rw [oblMom_eq_angle hk hQ hL l]
  push_cast
  ring

/-- Its components are a third of `κ/k` times `(2, 2, 1)`. -/
theorem oblMom_eq (k : ℕ) (l : Fin 3) : oblMom k l = (oblDir l : ℝ) / 3 * (fastK / k) := by
  unfold oblMom fastK
  by_cases hk : (k : ℝ) = 0
  · simp [hk]
  · field_simp

theorem oblDir_sq_sum : ∑ l, ((oblDir l : ℤ) : ℝ) ^ 2 = 9 := by
  rw [Fin.sum_univ_three]
  simp [oblDir]
  norm_num

/-- The oblique momentum has the size `κ/k`. -/
theorem oblMom_sq_sum (k : ℕ) : ∑ l, oblMom k l ^ 2 = (fastK / k) ^ 2 := by
  simp only [oblMom_eq, mul_pow, div_pow]
  rw [← Finset.sum_mul, ← Finset.sum_div, oblDir_sq_sum]
  ring

theorem oblDir_bounds (l : Fin 3) : (0 : ℝ) ≤ (oblDir l : ℝ) ∧ ((oblDir l : ℤ) : ℝ) ≤ 3 := by
  fin_cases l <;> simp [oblDir] <;> norm_num

/-- **The sum of the squared sines of the oblique momentum.** -/
def oblSinSq (k : ℕ) : ℝ := ∑ l, Real.sin (oblMom k l) ^ 2

theorem latticeED_oblMom_sq (k : ℕ) (μ : ℝ) :
    latticeED 2 μ (oblMom k) ^ 2 = μ ^ 2 + 16 * oblSinSq k := by
  rw [latticeED_sq, oblSinSq, Finset.mul_sum]
  congr 1
  exact Finset.sum_congr rfl fun l _ => by ring

/-- The squared sines are between `K² (1 − K²/2)` and `K²`, `K = κ/k`. -/
theorem oblSinSq_bounds {k : ℕ} (hk : 1 ≤ k) :
    oblSinSq k ≤ (fastK / k) ^ 2
      ∧ (fastK / k) ^ 2 * (1 - (fastK / k) ^ 2 / 2) ≤ oblSinSq k := by
  have hk1 : (1 : ℝ) ≤ k := by exact_mod_cast hk
  have hk0 : (0 : ℝ) < k := by linarith
  have hκ := fastK_pos
  obtain ⟨-, hκ2⟩ := fastK_sq_bounds
  have hK : 0 < fastK / k := div_pos hκ hk0
  have hK2 : (fastK / k) ^ 2 ≤ 83 / 10 ^ 9 := by
    rw [div_pow]
    exact (div_le_self (sq_nonneg _) (by nlinarith)).trans hκ2
  have hK1 : fastK / k ≤ 1 := by nlinarith
  have hx : ∀ l, 0 ≤ oblMom k l ∧ oblMom k l ≤ fastK / k := fun l => by
    obtain ⟨d0, d3⟩ := oblDir_bounds l
    rw [oblMom_eq]
    constructor
    · positivity
    · nlinarith
  have hlo : ∀ l, oblMom k l ^ 2 * (1 - (fastK / k) ^ 2 / 2) ≤ Real.sin (oblMom k l) ^ 2 :=
    fun l => by
      obtain ⟨x0, xK⟩ := hx l
      rcases x0.eq_or_lt with h0 | hpos
      · rw [← h0]
        simp
      · have h1 : oblMom k l - oblMom k l ^ 3 / 6 < Real.sin (oblMom k l) :=
          Real.sin_gt_sub_cube hpos
        have h7 : oblMom k l * (1 - oblMom k l ^ 2 / 4) ≤ Real.sin (oblMom k l) := by
          nlinarith
        have h8 : 0 ≤ oblMom k l * (1 - oblMom k l ^ 2 / 4) :=
          mul_nonneg x0 (by nlinarith)
        have h9 := mul_self_le_mul_self h8 h7
        have h10 : oblMom k l ^ 2 ≤ (fastK / k) ^ 2 := by nlinarith
        nlinarith [sq_nonneg (oblMom k l ^ 2), sq_nonneg (oblMom k l)]
  have hhi : ∀ l, Real.sin (oblMom k l) ^ 2 ≤ oblMom k l ^ 2 := fun l => by
    obtain ⟨x0, -⟩ := hx l
    have h1 : Real.sin (oblMom k l) ≤ oblMom k l := Real.sin_le x0
    have h2 : 0 ≤ Real.sin (oblMom k l) :=
      Real.sin_nonneg_of_nonneg_of_le_pi x0 (by
        have := Real.pi_gt_three
        linarith [(hx l).2])
    nlinarith
  constructor
  · rw [oblSinSq, ← oblMom_sq_sum]
    exact Finset.sum_le_sum fun l _ => hhi l
  · have e := oblMom_sq_sum k
    calc (fastK / k) ^ 2 * (1 - (fastK / k) ^ 2 / 2)
        = (∑ l, oblMom k l ^ 2) * (1 - (fastK / k) ^ 2 / 2) := by rw [e]
      _ = ∑ l, oblMom k l ^ 2 * (1 - (fastK / k) ^ 2 / 2) := Finset.sum_mul _ _ _
      _ ≤ oblSinSq k := Finset.sum_le_sum fun l _ => hlo l

set_option maxHeartbeats 800000 in
/-- ★★ **The oblique clock's rate**: for `0 < Δ ≤ μ₀/(10⁹ k)` the splitting of the levels of rest
energies `μ₀ = π/(2048 k)` and `μ₀ + Δ` at the oblique momentum is between `(4/5) Δ` and
`(4/5 + 10⁻⁶/k) Δ`, as the out clock's. -/
theorem oblRate_mem {k : ℕ} (hk : 1 ≤ k) {Δ : ℝ} (hΔ0 : 0 < Δ)
    (hΔ : Δ ≤ famMovMu k / (10 ^ 9 * k)) :
    4 / 5 * Δ ≤ latticeED 2 (famMovMu k + Δ) (oblMom k) - latticeED 2 (famMovMu k) (oblMom k)
      ∧ latticeED 2 (famMovMu k + Δ) (oblMom k) - latticeED 2 (famMovMu k) (oblMom k)
        ≤ (4 / 5 + 1 / (10 ^ 6 * k)) * Δ := by
  have hk1 : (1 : ℝ) ≤ k := by exact_mod_cast hk
  have hk0 : (0 : ℝ) < k := by linarith
  have hκ := fastK_pos
  obtain ⟨-, hκ2⟩ := fastK_sq_bounds
  have hμ := famMovMu_pos hk
  have hE0μ : famMovMu k ≤ latticeED 2 (famMovMu k) (oblMom k) := le_dispE _ _
  have hE1μ : famMovMu k + Δ ≤ latticeED 2 (famMovMu k + Δ) (oblMom k) := le_dispE _ _
  have hE0 : 0 < latticeED 2 (famMovMu k) (oblMom k) := lt_of_lt_of_le hμ hE0μ
  have hE1 : 0 < latticeED 2 (famMovMu k + Δ) (oblMom k) := by linarith
  have hsq0 := latticeED_oblMom_sq k (famMovMu k)
  have hsq1 := latticeED_oblMom_sq k (famMovMu k + Δ)
  obtain ⟨hS1, hS2⟩ := oblSinSq_bounds hk
  obtain ⟨hlo, hhi⟩ := levelClockRateD_mem hμ (by linarith : famMovMu k ≤ famMovMu k + Δ) 2
    (oblMom k)
  rw [add_sub_cancel_left] at hlo hhi
  have hμe := famMovMu_eq k
  -- the small parameter `d = 10⁻⁶/k` and the momentum `K = κ/k`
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
  have hK1 : fastK / k ≤ 1 := by
    have : (fastK / k) ^ 2 ≤ 1 := by
      have : (83 : ℝ) / 1000 * (1 / (10 ^ 6 * (k : ℝ))) ≤ 1 := by
        have := mul_le_mul_of_nonneg_left hd1 (by norm_num : (0 : ℝ) ≤ 83 / 1000)
        linarith
      linarith
    nlinarith
  generalize hKdef : fastK / (k : ℝ) = K at hsq0 hsq1 hμe hK2d hK hK1 hS1 hS2
  generalize hSdef : oblSinSq k = S at hsq0 hsq1 hS1 hS2
  generalize hddef : 1 / (10 ^ 6 * (k : ℝ)) = d at hd0 hd1 hK2d hΔd ⊢
  constructor
  · -- `μ₀/E⁰ ≥ 4/5`
    refine le_trans ?_ hlo
    rw [mul_comm]
    refine mul_le_mul_of_nonneg_left ?_ hΔ0.le
    rw [le_div_iff₀ hE0]
    have h4 : (4 / 5 * latticeED 2 (famMovMu k) (oblMom k)) ^ 2 ≤ famMovMu k ^ 2 := by
      rw [mul_pow, hsq0, hμe]
      nlinarith
    exact (le_abs_self _).trans (abs_le_of_sq_le_sq h4 hμ.le)
  · -- `μ₁/E¹ ≤ 4/5 + d`
    refine hhi.trans ?_
    rw [mul_comm (4 / 5 + d : ℝ) Δ]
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
    have hs2 : K ^ 2 * (1 - K ^ 2 / 2) ≤ S := hS2
    have hc0 : 0 ≤ 1 - (4 / 5 + d) ^ 2 := by nlinarith
    have key : (1 - (4 / 5 + d) ^ 2) * (256 / 9 * (1 + d / 1000) ^ 2) + 1 / 2 * d
        ≤ 16 * (4 / 5 + d) ^ 2 := by
      nlinarith [pow_nonneg hd0.le 2, pow_nonneg hd0.le 3, pow_nonneg hd0.le 4]
    have t1 : (1 - (4 / 5 + d) ^ 2) * (famMovMu k + Δ) ^ 2
        ≤ (1 - (4 / 5 + d) ^ 2) * (256 / 9 * K ^ 2 * (1 + d / 1000) ^ 2) :=
      mul_le_mul_of_nonneg_left hμsq hc0
    have t2 : K ^ 2 * ((1 - (4 / 5 + d) ^ 2) * (256 / 9 * (1 + d / 1000) ^ 2))
        ≤ K ^ 2 * (16 * (4 / 5 + d) ^ 2 - 1 / 2 * d) :=
      mul_le_mul_of_nonneg_left (by linarith) (sq_nonneg K)
    have t3 : 16 * (4 / 5 + d) ^ 2 * (K ^ 2 * (1 - K ^ 2 / 2))
        ≤ 16 * (4 / 5 + d) ^ 2 * S :=
      mul_le_mul_of_nonneg_left hs2 (by positivity)
    have hc2 : (4 / 5 + d) ^ 2 ≤ 6561 / 10000 := by nlinarith
    have hcK : 8 * (4 / 5 + d) ^ 2 * K ^ 2 ≤ 1 / 2 * d := by
      have := mul_le_mul hc2 hK2d (sq_nonneg K) (by norm_num)
      nlinarith
    have t4 : 8 * (4 / 5 + d) ^ 2 * K ^ 2 * K ^ 2 ≤ 1 / 2 * d * K ^ 2 :=
      mul_le_mul_of_nonneg_right hcK (sq_nonneg K)
    have h4 : (famMovMu k + Δ) ^ 2
        ≤ ((4 / 5 + d) * latticeED 2 (famMovMu k + Δ) (oblMom k)) ^ 2 := by
      rw [mul_pow, hsq1]
      nlinarith [t1, t2, t3, t4]
    exact (le_abs_self _).trans (abs_le_of_sq_le_sq h4 (by positivity))

theorem latticeED_oblBackMom (k : ℕ) (μ : ℝ) :
    latticeED 2 μ (oblBackMom k) = latticeED 2 μ (oblMom k) := latticeED_neg 2 μ _

theorem groupVelD_oblBackMom (k : ℕ) (μ : ℝ) (i : Fin 3) :
    groupVelD 2 μ (oblBackMom k) i = -groupVelD 2 μ (oblMom k) i := groupVelD_neg 2 μ _ i

/-- The returning oblique clock's rate is the oblique clock's. -/
theorem oblBackRate_mem {k : ℕ} (hk : 1 ≤ k) {Δ : ℝ} (hΔ0 : 0 < Δ)
    (hΔ : Δ ≤ famMovMu k / (10 ^ 9 * k)) :
    4 / 5 * Δ ≤ latticeED 2 (famMovMu k + Δ) (oblBackMom k)
        - latticeED 2 (famMovMu k) (oblBackMom k)
      ∧ latticeED 2 (famMovMu k + Δ) (oblBackMom k) - latticeED 2 (famMovMu k) (oblBackMom k)
        ≤ (4 / 5 + 1 / (10 ^ 6 * k)) * Δ := by
  rw [latticeED_oblBackMom, latticeED_oblBackMom]
  exact oblRate_mem hk hΔ0 hΔ

/-- ★★ **The oblique clock's velocity is `(4/5)(2, 2, 1)`**, that is `12/5` along `(2, 2, 1)/3`,
within `3/(10⁷ k)` on each axis. -/
theorem obl_vel_sub_le {k : ℕ} (hk : 1 ≤ k) (i : Fin 3) :
    |groupVelD 2 (famMovMu k) (oblMom k) i - 4 / 5 * (oblDir i : ℝ)| ≤ 3 / (10 ^ 7 * k) := by
  have hk1 : (1 : ℝ) ≤ k := by exact_mod_cast hk
  have hk0 : (0 : ℝ) < k := by linarith
  have hK := fastK_pos
  obtain ⟨-, hK2⟩ := fastK_sq_bounds
  have hKk : 0 < fastK / k := div_pos hK hk0
  have hKk2 : (fastK / k) ^ 2 ≤ 83 / 10 ^ 9 := by
    rw [div_pow]
    exact (div_le_self (sq_nonneg _) (by nlinarith)).trans hK2
  obtain ⟨d0, d3⟩ := oblDir_bounds i
  have hpi : |oblMom k i| ≤ fastK / k := by
    rw [oblMom_eq, abs_of_nonneg (by positivity)]
    nlinarith
  have habs : ∀ l, |oblMom k l| ≤ 1 / 2 := fun l => by
    obtain ⟨e0, e3⟩ := oblDir_bounds l
    rw [oblMom_eq, abs_of_nonneg (by positivity)]
    nlinarith
  have h := abs_groupVelD_sub_cont_le (J := 2) (famMovMu_pos hk) (oblMom k) habs i
  rw [oblMom_sq_sum, famMovMu_eq] at h
  have hsq : Real.sqrt ((16 * (fastK / k) / 3) ^ 2 + 4 * 2 ^ 2 * (fastK / k) ^ 2)
      = 20 * (fastK / k) / 3 := by
    rw [show (16 * (fastK / k) / 3) ^ 2 + 4 * 2 ^ 2 * (fastK / k) ^ 2
        = (20 * (fastK / k) / 3) ^ 2 by ring]
    exact Real.sqrt_sq (by positivity)
  have e1 : 4 * (2 : ℝ) ^ 2 * oblMom k i / (20 * (fastK / k) / 3) = 4 / 5 * (oblDir i : ℝ) := by
    rw [oblMom_eq]
    field_simp
    ring
  have hB0 : 0 ≤ 4 * 2 ^ 2 * (fastK / k) ^ 2 / (16 * (fastK / k) / 3)
      + 4 * 2 ^ 4 * ((fastK / k) ^ 2) ^ 2 / (16 * (fastK / k) / 3) ^ 3 := by positivity
  have e2 : fastK / k * (4 * 2 ^ 2 * (fastK / k) ^ 2 / (16 * (fastK / k) / 3)
      + 4 * 2 ^ 4 * ((fastK / k) ^ 2) ^ 2 / (16 * (fastK / k) / 3) ^ 3)
      = 219 / 64 * fastK ^ 2 / (k : ℝ) ^ 2 := by
    field_simp
    ring
  rw [hsq, e1] at h
  rw [famMovMu_eq]
  refine h.trans ((mul_le_mul_of_nonneg_right hpi hB0).trans ?_)
  rw [e2]
  have e3 : (3 : ℝ) / (10 ^ 7 * k) = 3 / 10 ^ 7 / k := by field_simp
  have h4 : 219 / 64 * fastK ^ 2 / (k : ℝ) ^ 2 ≤ 3 / 10 ^ 7 / (k : ℝ) ^ 2 :=
    div_le_div_of_nonneg_right (by nlinarith) (by positivity)
  have h5 : (3 : ℝ) / 10 ^ 7 / (k : ℝ) ^ 2 ≤ 3 / 10 ^ 7 / k :=
    div_le_div_of_nonneg_left (by norm_num) hk0 (by nlinarith)
  rw [e3]
  linarith

theorem three_le_151 {k : ℕ} (hk : 1 ≤ k) : 2 * (3 / (10 ^ 7 * (k : ℝ))) ≤ 151 / (10 ^ 7 * k) := by
  have hk1 : (1 : ℝ) ≤ k := by exact_mod_cast hk
  have e : 2 * (3 / (10 ^ 7 * (k : ℝ))) = 6 / (10 ^ 7 * k) := by ring
  rw [e]
  exact div_le_div_of_nonneg_right (by norm_num) (by positivity)

/-- The resting clock gains on the oblique clock at `−(4/5)(2, 2, 1)`. -/
theorem rest_obl_rel_le {k : ℕ} (hk : 1 ≤ k) (i : Fin 3) :
    |groupVelD 2 (famMovMu k) (0 : Fin 3 → ℝ) i - groupVelD 2 (famMovMu k) (oblMom k) i
      - -(4 / 5) * (oblDir i : ℝ)| ≤ 151 / (10 ^ 7 * k) := by
  have h := abs_le.1 (obl_vel_sub_le hk i)
  have h3 := three_le_151 hk
  have h0 : (0 : ℝ) ≤ 3 / (10 ^ 7 * (k : ℝ)) := by positivity
  rw [groupVelD_zero_mom, abs_le]
  constructor <;> linarith [h.1, h.2]

/-- The oblique clock gains on the resting clock at `(4/5)(2, 2, 1)`. -/
theorem obl_rest_rel_le {k : ℕ} (hk : 1 ≤ k) (i : Fin 3) :
    |groupVelD 2 (famMovMu k) (oblMom k) i - groupVelD 2 (famMovMu k) (0 : Fin 3 → ℝ) i
      - 4 / 5 * (oblDir i : ℝ)| ≤ 151 / (10 ^ 7 * k) := by
  have h := abs_le.1 (obl_vel_sub_le hk i)
  have h3 := three_le_151 hk
  have h0 : (0 : ℝ) ≤ 3 / (10 ^ 7 * (k : ℝ)) := by positivity
  rw [groupVelD_zero_mom, abs_le]
  constructor <;> linarith [h.1, h.2]

/-- The returning oblique clock gains on the oblique clock at `−(8/5)(2, 2, 1)`. -/
theorem oblBack_obl_rel_le {k : ℕ} (hk : 1 ≤ k) (i : Fin 3) :
    |groupVelD 2 (famMovMu k) (oblBackMom k) i - groupVelD 2 (famMovMu k) (oblMom k) i
      - -(8 / 5) * (oblDir i : ℝ)| ≤ 151 / (10 ^ 7 * k) := by
  have h := abs_le.1 (obl_vel_sub_le hk i)
  have h3 := three_le_151 hk
  rw [groupVelD_oblBackMom, abs_le]
  constructor <;> linarith [h.1, h.2]

/-- The oblique clock gains on the returning oblique clock at `(8/5)(2, 2, 1)`. -/
theorem obl_oblBack_rel_le {k : ℕ} (hk : 1 ≤ k) (i : Fin 3) :
    |groupVelD 2 (famMovMu k) (oblMom k) i - groupVelD 2 (famMovMu k) (oblBackMom k) i
      - 8 / 5 * (oblDir i : ℝ)| ≤ 151 / (10 ^ 7 * k) := by
  have h := abs_le.1 (obl_vel_sub_le hk i)
  have h3 := three_le_151 hk
  rw [groupVelD_oblBackMom, abs_le]
  constructor <;> linarith [h.1, h.2]

/-- The resting clock gains on the returning oblique clock at `(4/5)(2, 2, 1)`. -/
theorem rest_oblBack_rel_le {k : ℕ} (hk : 1 ≤ k) (i : Fin 3) :
    |groupVelD 2 (famMovMu k) (0 : Fin 3 → ℝ) i - groupVelD 2 (famMovMu k) (oblBackMom k) i
      - 4 / 5 * (oblDir i : ℝ)| ≤ 151 / (10 ^ 7 * k) := by
  have h := abs_le.1 (obl_vel_sub_le hk i)
  have h3 := three_le_151 hk
  have h0 : (0 : ℝ) ≤ 3 / (10 ^ 7 * (k : ℝ)) := by positivity
  rw [groupVelD_zero_mom, groupVelD_oblBackMom, abs_le]
  constructor <;> linarith [h.1, h.2]

/-- The returning oblique clock gains on the resting clock at `−(4/5)(2, 2, 1)`. -/
theorem oblBack_rest_rel_le {k : ℕ} (hk : 1 ≤ k) (i : Fin 3) :
    |groupVelD 2 (famMovMu k) (oblBackMom k) i - groupVelD 2 (famMovMu k) (0 : Fin 3 → ℝ) i
      - -(4 / 5) * (oblDir i : ℝ)| ≤ 151 / (10 ^ 7 * k) := by
  have h := abs_le.1 (obl_vel_sub_le hk i)
  have h3 := three_le_151 hk
  have h0 : (0 : ℝ) ≤ 3 / (10 ^ 7 * (k : ℝ)) := by positivity
  rw [groupVelD_zero_mom, groupVelD_oblBackMom, abs_le]
  constructor <;> linarith [h.1, h.2]

/-! ### The bounds -/

theorem famMovB_obl_p : famMovB 1000 580 4600 + (1 - 4 / 5) * (1000 / 580) ≤ 9 := by
  have hπ := Real.pi_lt_d2
  unfold famMovB
  norm_num
  linarith

theorem famMovB_obl_q : famMovB 3560 4000 35000 ≤ 6 := by
  have hπ := Real.pi_lt_d2
  unfold famMovB
  norm_num
  linarith

theorem famMovB_obl_s : famMovB 6120 3400 32500 + (1 - 4 / 5) * (6120 / 3400) ≤ 10 := by
  have hπ := Real.pi_lt_d2
  unfold famMovB
  norm_num
  linarith

section Counts

variable {L : ℕ} [NeZero L] {a b : ℕ}

set_option maxHeartbeats 800000 in
/-- ★★★ **The oblique clock's count up to the event `p`**, for clocks that
move along `(2, 2, 1)/3`: at any reading time within
`1000 Q k/(4600 k)` of `1000 Q k` the pointer has a tick count whose product with the rest
tick is within `9 Q` of `(4 / 5) · 1000 Q k`. -/
theorem torus_obl_passes_rest {Q k : ℕ} (hk : 1 ≤ k) (hQ : 10 ^ 40 * k ^ 8 ≤ Q)
    (hL : L = 65536 * Q * k)
    (e₁ : ((Fin 3 → ZMod L) × (Fin 2 × Fin 2)) × Fin 2 ≃ Fin (a + 1))
    (e₂ : ((Fin 3 → ZMod L) × (Fin 2 × Fin 2)) × Fin 2 ≃ Fin (b + 1)) {t : ℝ}
    (ht1 : 1000 * (Q : ℝ) * k - 1000 * Q * k / (4600 * k) ≤ t)
    (ht2 : t ≤ 1000 * (Q : ℝ) * k + 1000 * Q * k / (4600 * k)) :
    ∃ N : ℕ, IsMeetCount hk hQ hL e₁ e₂ 0 (oblLo Q) ![-1600, -1600, -800] t N
      ∧ |(N : ℝ) * (2 * Real.pi / (16 / (Q : ℝ))) - 4 / 5 * (1000 * (Q : ℝ) * k)|
          ≤ (9 : ℝ) * Q := by
  have hQ0 : (0 : ℝ) ≤ Q := Nat.cast_nonneg _
  have hQ1 : 1 ≤ Q := by
    have : 1 ≤ 10 ^ 40 * k ^ 8 := Nat.one_le_iff_ne_zero.2 (by positivity)
    omega
  obtain ⟨N, hN, hb⟩ := torus_family_meeting_count (τ := 1000) (D := 580) (W := 4600)
    hk hQ hL e₁ e₂ 0 (oblLo Q) 0 (oblMom k)
    (fun l => by simp) (fun l => oblMom_eq_angle hk hQ1 hL l)
    (4 / 5) le_rfl (by norm_num)
    (fun h1 h2 => oblRate_mem hk h1 h2) (fun i => -(4 / 5) * (oblDir i : ℝ))
    (rest_obl_rel_le hk) (![-1600, -1600, -800] : Fin 3 → ℤ) (by norm_num) (by norm_num)
    (fun l => by fin_cases l <;> simp [oblDir] <;> norm_num)
    (fun l => by fin_cases l <;> simp <;> norm_num)
    0 (by simp; norm_num) (by norm_num) (by norm_num) (by norm_num) (by simp; norm_num)
    (by have := ht1; push_cast at this ⊢; exact this)
    (by have := ht2; push_cast at this ⊢; exact this)
  refine ⟨N, hN, ?_⟩
  have hB := mul_le_mul_of_nonneg_left famMovB_obl_p hQ0
  have h0 : (0 : ℝ) ≤ (1 - 4 / 5) * (1000 / 580) := by norm_num
  rw [sub_self, zero_mul, add_zero] at hb
  push_cast at hb
  nlinarith

set_option maxHeartbeats 800000 in
/-- ★★★ **The resting clock's count up to the event `p`**, for clocks that
move along `(2, 2, 1)/3`: at any reading time within
`1000 Q k/(4600 k)` of `1000 Q k` the pointer has a tick count whose product with the rest
tick is within `9 Q` of `(1) · 1000 Q k`. -/
theorem torus_rest_passed_by_obl {Q k : ℕ} (hk : 1 ≤ k) (hQ : 10 ^ 40 * k ^ 8 ≤ Q)
    (hL : L = 65536 * Q * k)
    (e₁ : ((Fin 3 → ZMod L) × (Fin 2 × Fin 2)) × Fin 2 ≃ Fin (a + 1))
    (e₂ : ((Fin 3 → ZMod L) × (Fin 2 × Fin 2)) × Fin 2 ≃ Fin (b + 1)) {t : ℝ}
    (ht1 : 1000 * (Q : ℝ) * k - 1000 * Q * k / (4600 * k) ≤ t)
    (ht2 : t ≤ 1000 * (Q : ℝ) * k + 1000 * Q * k / (4600 * k)) :
    ∃ N : ℕ, IsMeetCount hk hQ hL e₁ e₂ (oblLo Q) 0 ![1600, 1600, 800] t N
      ∧ |(N : ℝ) * (2 * Real.pi / (16 / (Q : ℝ))) - 1 * (1000 * (Q : ℝ) * k)|
          ≤ (9 : ℝ) * Q := by
  have hQ0 : (0 : ℝ) ≤ Q := Nat.cast_nonneg _
  have hQ1 : 1 ≤ Q := by
    have : 1 ≤ 10 ^ 40 * k ^ 8 := Nat.one_le_iff_ne_zero.2 (by positivity)
    omega
  obtain ⟨N, hN, hb⟩ := torus_family_meeting_count (τ := 1000) (D := 580) (W := 4600)
    hk hQ hL e₁ e₂ (oblLo Q) 0 (oblMom k) 0
    (fun l => oblMom_eq_angle hk hQ1 hL l) (fun l => by simp)
    1 (by norm_num) le_rfl
    (fun h1 _ => restRate_mem hk h1) (fun i => 4 / 5 * (oblDir i : ℝ))
    (obl_rest_rel_le hk) (![1600, 1600, 800] : Fin 3 → ℤ) (by norm_num) (by norm_num)
    (fun l => by fin_cases l <;> simp [oblDir] <;> norm_num)
    (fun l => by fin_cases l <;> simp <;> norm_num)
    0 (by simp; norm_num) (by norm_num) (by norm_num) (by norm_num) (by simp; norm_num)
    (by have := ht1; push_cast at this ⊢; exact this)
    (by have := ht2; push_cast at this ⊢; exact this)
  refine ⟨N, hN, ?_⟩
  have hB := mul_le_mul_of_nonneg_left famMovB_obl_p hQ0
  push_cast at hb
  rw [one_mul] at hb ⊢
  linarith

set_option maxHeartbeats 800000 in
/-- ★★★ **The oblique clock's count up to the event `q`**, for clocks that
move along `(2, 2, 1)/3`: at any reading time within
`3560 Q k/(35000 k)` of `3560 Q k` the pointer has a tick count whose product with the rest
tick is within `6 Q` of `(4 / 5) · 3560 Q k`. -/
theorem torus_oblBack_meets_obl {Q k : ℕ} (hk : 1 ≤ k) (hQ : 10 ^ 40 * k ^ 8 ≤ Q)
    (hL : L = 65536 * Q * k)
    (e₁ : ((Fin 3 → ZMod L) × (Fin 2 × Fin 2)) × Fin 2 ≃ Fin (a + 1))
    (e₂ : ((Fin 3 → ZMod L) × (Fin 2 × Fin 2)) × Fin 2 ≃ Fin (b + 1)) {t : ℝ}
    (ht1 : 3560 * (Q : ℝ) * k - 3560 * Q * k / (35000 * k) ≤ t)
    (ht2 : t ≤ 3560 * (Q : ℝ) * k + 3560 * Q * k / (35000 * k)) :
    ∃ N : ℕ, IsMeetCount hk hQ hL e₁ e₂ (oblBackLo Q) (oblLo Q) ![-11392, -11392, -5696] t N
      ∧ |(N : ℝ) * (2 * Real.pi / (16 / (Q : ℝ))) - 4 / 5 * (3560 * (Q : ℝ) * k)|
          ≤ (6 : ℝ) * Q := by
  have hQ0 : (0 : ℝ) ≤ Q := Nat.cast_nonneg _
  have hQ1 : 1 ≤ Q := by
    have : 1 ≤ 10 ^ 40 * k ^ 8 := Nat.one_le_iff_ne_zero.2 (by positivity)
    omega
  obtain ⟨N, hN, hb⟩ := torus_family_meeting_count (τ := 3560) (D := 4000) (W := 35000)
    hk hQ hL e₁ e₂ (oblBackLo Q) (oblLo Q) (oblBackMom k) (oblMom k)
    (fun l => oblBackMom_eq_angle hk hQ1 hL l) (fun l => oblMom_eq_angle hk hQ1 hL l)
    (4 / 5) le_rfl (by norm_num)
    (fun h1 h2 => oblRate_mem hk h1 h2) (fun i => -(8 / 5) * (oblDir i : ℝ))
    (oblBack_obl_rel_le hk) (![-11392, -11392, -5696] : Fin 3 → ℤ) (by norm_num) (by norm_num)
    (fun l => by fin_cases l <;> simp [oblDir] <;> norm_num)
    (fun l => by fin_cases l <;> simp <;> norm_num)
    0 (by simp; norm_num) (by norm_num) (by norm_num) (by norm_num) (by simp; norm_num)
    (by have := ht1; push_cast at this ⊢; exact this)
    (by have := ht2; push_cast at this ⊢; exact this)
  refine ⟨N, hN, ?_⟩
  have hB := mul_le_mul_of_nonneg_left famMovB_obl_q hQ0
  rw [sub_self, zero_mul, add_zero] at hb
  push_cast at hb
  linarith

set_option maxHeartbeats 800000 in
/-- ★★★ **The returning oblique clock's count up to the event `q`**, for clocks that
move along `(2, 2, 1)/3`: at any reading time within
`3560 Q k/(35000 k)` of `3560 Q k` the pointer has a tick count whose product with the rest
tick is within `6 Q` of `(4 / 5) · 3560 Q k`. -/
theorem torus_obl_meets_oblBack {Q k : ℕ} (hk : 1 ≤ k) (hQ : 10 ^ 40 * k ^ 8 ≤ Q)
    (hL : L = 65536 * Q * k)
    (e₁ : ((Fin 3 → ZMod L) × (Fin 2 × Fin 2)) × Fin 2 ≃ Fin (a + 1))
    (e₂ : ((Fin 3 → ZMod L) × (Fin 2 × Fin 2)) × Fin 2 ≃ Fin (b + 1)) {t : ℝ}
    (ht1 : 3560 * (Q : ℝ) * k - 3560 * Q * k / (35000 * k) ≤ t)
    (ht2 : t ≤ 3560 * (Q : ℝ) * k + 3560 * Q * k / (35000 * k)) :
    ∃ N : ℕ, IsMeetCount hk hQ hL e₁ e₂ (oblLo Q) (oblBackLo Q) ![11392, 11392, 5696] t N
      ∧ |(N : ℝ) * (2 * Real.pi / (16 / (Q : ℝ))) - 4 / 5 * (3560 * (Q : ℝ) * k)|
          ≤ (6 : ℝ) * Q := by
  have hQ0 : (0 : ℝ) ≤ Q := Nat.cast_nonneg _
  have hQ1 : 1 ≤ Q := by
    have : 1 ≤ 10 ^ 40 * k ^ 8 := Nat.one_le_iff_ne_zero.2 (by positivity)
    omega
  obtain ⟨N, hN, hb⟩ := torus_family_meeting_count (τ := 3560) (D := 4000) (W := 35000)
    hk hQ hL e₁ e₂ (oblLo Q) (oblBackLo Q) (oblMom k) (oblBackMom k)
    (fun l => oblMom_eq_angle hk hQ1 hL l) (fun l => oblBackMom_eq_angle hk hQ1 hL l)
    (4 / 5) le_rfl (by norm_num)
    (fun h1 h2 => oblBackRate_mem hk h1 h2) (fun i => 8 / 5 * (oblDir i : ℝ))
    (obl_oblBack_rel_le hk) (![11392, 11392, 5696] : Fin 3 → ℤ) (by norm_num) (by norm_num)
    (fun l => by fin_cases l <;> simp [oblDir] <;> norm_num)
    (fun l => by fin_cases l <;> simp <;> norm_num)
    0 (by simp; norm_num) (by norm_num) (by norm_num) (by norm_num) (by simp; norm_num)
    (by have := ht1; push_cast at this ⊢; exact this)
    (by have := ht2; push_cast at this ⊢; exact this)
  refine ⟨N, hN, ?_⟩
  have hB := mul_le_mul_of_nonneg_left famMovB_obl_q hQ0
  rw [sub_self, zero_mul, add_zero] at hb
  push_cast at hb
  linarith

set_option maxHeartbeats 800000 in
/-- ★★★ **The returning oblique clock's count up to the event `s`**, for clocks that
move along `(2, 2, 1)/3`: at any reading time within
`6120 Q k/(32500 k)` of `6120 Q k` the pointer has a tick count whose product with the rest
tick is within `10 Q` of `(4 / 5) · 6120 Q k`. -/
theorem torus_oblBack_passes_rest {Q k : ℕ} (hk : 1 ≤ k) (hQ : 10 ^ 40 * k ^ 8 ≤ Q)
    (hL : L = 65536 * Q * k)
    (e₁ : ((Fin 3 → ZMod L) × (Fin 2 × Fin 2)) × Fin 2 ≃ Fin (a + 1))
    (e₂ : ((Fin 3 → ZMod L) × (Fin 2 × Fin 2)) × Fin 2 ≃ Fin (b + 1)) {t : ℝ}
    (ht1 : 6120 * (Q : ℝ) * k - 6120 * Q * k / (32500 * k) ≤ t)
    (ht2 : t ≤ 6120 * (Q : ℝ) * k + 6120 * Q * k / (32500 * k)) :
    ∃ N : ℕ, IsMeetCount hk hQ hL e₁ e₂ 0 (oblBackLo Q) ![9792, 9792, 4896] t N
      ∧ |(N : ℝ) * (2 * Real.pi / (16 / (Q : ℝ))) - 4 / 5 * (6120 * (Q : ℝ) * k)|
          ≤ (10 : ℝ) * Q := by
  have hQ0 : (0 : ℝ) ≤ Q := Nat.cast_nonneg _
  have hQ1 : 1 ≤ Q := by
    have : 1 ≤ 10 ^ 40 * k ^ 8 := Nat.one_le_iff_ne_zero.2 (by positivity)
    omega
  obtain ⟨N, hN, hb⟩ := torus_family_meeting_count (τ := 6120) (D := 3400) (W := 32500)
    hk hQ hL e₁ e₂ 0 (oblBackLo Q) 0 (oblBackMom k)
    (fun l => by simp) (fun l => oblBackMom_eq_angle hk hQ1 hL l)
    (4 / 5) le_rfl (by norm_num)
    (fun h1 h2 => oblBackRate_mem hk h1 h2) (fun i => 4 / 5 * (oblDir i : ℝ))
    (rest_oblBack_rel_le hk) (![9792, 9792, 4896] : Fin 3 → ℤ) (by norm_num) (by norm_num)
    (fun l => by fin_cases l <;> simp [oblDir] <;> norm_num)
    (fun l => by fin_cases l <;> simp <;> norm_num)
    0 (by simp; norm_num) (by norm_num) (by norm_num) (by norm_num) (by simp; norm_num)
    (by have := ht1; push_cast at this ⊢; exact this)
    (by have := ht2; push_cast at this ⊢; exact this)
  refine ⟨N, hN, ?_⟩
  have hB := mul_le_mul_of_nonneg_left famMovB_obl_s hQ0
  have h0 : (0 : ℝ) ≤ (1 - 4 / 5) * (6120 / 3400) := by norm_num
  rw [sub_self, zero_mul, add_zero] at hb
  push_cast at hb
  nlinarith

set_option maxHeartbeats 800000 in
/-- ★★★ **The resting clock's count up to the event `s`**, for clocks that
move along `(2, 2, 1)/3`: at any reading time within
`6120 Q k/(32500 k)` of `6120 Q k` the pointer has a tick count whose product with the rest
tick is within `10 Q` of `(1) · 6120 Q k`. -/
theorem torus_rest_passed_by_oblBack {Q k : ℕ} (hk : 1 ≤ k) (hQ : 10 ^ 40 * k ^ 8 ≤ Q)
    (hL : L = 65536 * Q * k)
    (e₁ : ((Fin 3 → ZMod L) × (Fin 2 × Fin 2)) × Fin 2 ≃ Fin (a + 1))
    (e₂ : ((Fin 3 → ZMod L) × (Fin 2 × Fin 2)) × Fin 2 ≃ Fin (b + 1)) {t : ℝ}
    (ht1 : 6120 * (Q : ℝ) * k - 6120 * Q * k / (32500 * k) ≤ t)
    (ht2 : t ≤ 6120 * (Q : ℝ) * k + 6120 * Q * k / (32500 * k)) :
    ∃ N : ℕ, IsMeetCount hk hQ hL e₁ e₂ (oblBackLo Q) 0 ![-9792, -9792, -4896] t N
      ∧ |(N : ℝ) * (2 * Real.pi / (16 / (Q : ℝ))) - 1 * (6120 * (Q : ℝ) * k)|
          ≤ (10 : ℝ) * Q := by
  have hQ0 : (0 : ℝ) ≤ Q := Nat.cast_nonneg _
  have hQ1 : 1 ≤ Q := by
    have : 1 ≤ 10 ^ 40 * k ^ 8 := Nat.one_le_iff_ne_zero.2 (by positivity)
    omega
  obtain ⟨N, hN, hb⟩ := torus_family_meeting_count (τ := 6120) (D := 3400) (W := 32500)
    hk hQ hL e₁ e₂ (oblBackLo Q) 0 (oblBackMom k) 0
    (fun l => oblBackMom_eq_angle hk hQ1 hL l) (fun l => by simp)
    1 (by norm_num) le_rfl
    (fun h1 _ => restRate_mem hk h1) (fun i => -(4 / 5) * (oblDir i : ℝ))
    (oblBack_rest_rel_le hk) (![-9792, -9792, -4896] : Fin 3 → ℤ) (by norm_num) (by norm_num)
    (fun l => by fin_cases l <;> simp [oblDir] <;> norm_num)
    (fun l => by fin_cases l <;> simp <;> norm_num)
    0 (by simp; norm_num) (by norm_num) (by norm_num) (by norm_num) (by simp; norm_num)
    (by have := ht1; push_cast at this ⊢; exact this)
    (by have := ht2; push_cast at this ⊢; exact this)
  refine ⟨N, hN, ?_⟩
  have hB := mul_le_mul_of_nonneg_left famMovB_obl_s hQ0
  push_cast at hb
  rw [one_mul] at hb ⊢
  linarith

end Counts

/-! ### The triangle -/

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- ★ **The triangle's inequalities from six readings with any errors.** The out clock's
readings within `a_p Q`, `a_q Q` of `(4/5) · 1000 Q k`, `(4/5) · 3560 Q k`; the returning clock's
within `b_q Q`, `b_s Q` of `(4/5) · 3560 Q k`, `(4/5) · 6120 Q k`; the resting clock's within
`c_p Q`, `c_s Q` of `1000 Q k`, `6120 Q k`. -/
theorem gate_triangle_bounds_gen {Q k : ℝ} (hQ : 0 < Q) (hk : 0 < k) {n : E} (hn : ‖n‖ = 1)
    {p q s : ℝ × E} (hpq : q - p = (2560 * Q * k, (2560 * Q * k) • ((3 / 5 : ℝ) • n)))
    (hqs : s - q = (2560 * Q * k, (2560 * Q * k) • (-((3 / 5 : ℝ) • n))))
    {aP aQ bQ bS cP cS ap aq bq bs cp cs : ℝ}
    (hAp : |aP - 4 / 5 * (1000 * Q * k)| ≤ ap * Q) (hAq : |aQ - 4 / 5 * (3560 * Q * k)| ≤ aq * Q)
    (hBq : |bQ - 4 / 5 * (3560 * Q * k)| ≤ bq * Q) (hBs : |bS - 4 / 5 * (6120 * Q * k)| ≤ bs * Q)
    (hCp : |cP - 1000 * Q * k| ≤ cp * Q) (hCs : |cS - 6120 * Q * k| ≤ cs * Q) :
    |(aQ - aP) - properTime (q - p)| ≤ (ap + aq) * Q
      ∧ |(bS - bQ) - properTime (s - q)| ≤ (bq + bs) * Q
      ∧ |(cS - cP) - properTime (s - p)| ≤ (cp + cs) * Q
      ∧ 1024 * Q * k - (ap + aq + bq + bs + cp + cs) * Q
          ≤ (cS - cP) - (aQ - aP) - (bS - bQ) := by
  have hT : (0 : ℝ) < 2560 * Q * k := by positivity
  have a1 := abs_le.1 hAp
  have a2 := abs_le.1 hAq
  have a3 := abs_le.1 hBq
  have a4 := abs_le.1 hBs
  have a5 := abs_le.1 hCp
  have a6 := abs_le.1 hCs
  have hA : |(aQ - aP) - 4 / 5 * (2560 * Q * k)| ≤ (ap + aq) * Q := by
    rw [abs_le]
    constructor <;> linarith
  have hB : |(bS - bQ) - 4 / 5 * (2560 * Q * k)| ≤ (bq + bs) * Q := by
    rw [abs_le]
    constructor <;> linarith
  have h1 := (slowed_reading_interval hn hT hpq hA).2.1
  have hqs' : s - q = (2560 * Q * k, (2560 * Q * k) • ((3 / 5 : ℝ) • (-n))) := by
    rw [hqs, smul_neg (3 / 5 : ℝ) n]
  have h2 := (slowed_reading_interval (by rwa [norm_neg]) hT hqs' hB).2.1
  have hps := properTime_out_back hT.le hpq hqs
  have h3 : |(cS - cP) - properTime (s - p)| ≤ (cp + cs) * Q := by
    rw [hps, abs_le]
    constructor <;> linarith
  have hgap := twin_readings_gap hT.le hpq hqs h1 h2 h3
  have hu : ‖(3 / 5 : ℝ) • n‖ = 3 / 5 := by
    rw [norm_smul, hn, mul_one, Real.norm_eq_abs, abs_of_pos (by norm_num)]
  rw [hu, sqrt_one_sub_three_fifths_sq] at hgap
  exact ⟨h1, h2, h3, by linarith⟩

section Run

variable {L : ℕ} [NeZero L] {a b : ℕ}

/-- ★★★ **The triangle with clocks that move obliquely on the lattice.** The family `k ≥ 1`,
`L = 65536 Q k`, `Q ≥ 10⁴⁰ k⁸`; three copies of one clock, at rest, at `3/5` of the lattice speed
along `(2, 2, 1)/3`, and at its reverse; `n` a unit vector, events with
`q − p = (T, T • (3/5) n)` and `s − q = (T, −T • (3/5) n)`, `T = 2560 Q k`. Six pairs of clocks,
each with a pointer gated by "the two clocks are near" that reads the second clock, at the flow
times `1000 Q k`, `3560 Q k`, `6120 Q k`. The six pointers have tick counts; with the rest tick
`2π/(16/Q)`, the oblique clock's reading, the returning clock's and the resting clock's are
within `15 Q`, `16 Q` and `19 Q` of the proper times of `q − p`, `s − q` and `s − p`, and the
third exceeds the sum of the first two by at least `1024 Q k − 50 Q`. -/
theorem torus_family_triangle_oblique {Q k : ℕ} (hk : 1 ≤ k) (hQ : 10 ^ 40 * k ^ 8 ≤ Q)
    (hL : L = 65536 * Q * k)
    (e₁ : ((Fin 3 → ZMod L) × (Fin 2 × Fin 2)) × Fin 2 ≃ Fin (a + 1))
    (e₂ : ((Fin 3 → ZMod L) × (Fin 2 × Fin 2)) × Fin 2 ≃ Fin (b + 1))
    {tAp tCp tAq tBq tBs tCs : ℝ}
    (hAp : |tAp - 1000 * (Q : ℝ) * k| ≤ 1000 * Q * k / (4600 * k))
    (hCp : |tCp - 1000 * (Q : ℝ) * k| ≤ 1000 * Q * k / (4600 * k))
    (hAq : |tAq - 3560 * (Q : ℝ) * k| ≤ 3560 * Q * k / (35000 * k))
    (hBq : |tBq - 3560 * (Q : ℝ) * k| ≤ 3560 * Q * k / (35000 * k))
    (hBs : |tBs - 6120 * (Q : ℝ) * k| ≤ 6120 * Q * k / (32500 * k))
    (hCs : |tCs - 6120 * (Q : ℝ) * k| ≤ 6120 * Q * k / (32500 * k)) {n : E} (hn : ‖n‖ = 1)
    {p q s : ℝ × E}
    (hpq : q - p = (2560 * (Q : ℝ) * k, (2560 * (Q : ℝ) * k) • ((3 / 5 : ℝ) • n)))
    (hqs : s - q = (2560 * (Q : ℝ) * k, (2560 * (Q : ℝ) * k) • (-((3 / 5 : ℝ) • n)))) :
    ∃ NAp NCp NAq NBq NBs NCs : ℕ,
      IsMeetCount hk hQ hL e₁ e₂ 0 (oblLo Q) ![-1600, -1600, -800] tAp NAp
      ∧ IsMeetCount hk hQ hL e₁ e₂ (oblLo Q) 0 ![1600, 1600, 800] tCp NCp
      ∧ IsMeetCount hk hQ hL e₁ e₂ (oblBackLo Q) (oblLo Q) ![-11392, -11392, -5696] tAq NAq
      ∧ IsMeetCount hk hQ hL e₁ e₂ (oblLo Q) (oblBackLo Q) ![11392, 11392, 5696] tBq NBq
      ∧ IsMeetCount hk hQ hL e₁ e₂ 0 (oblBackLo Q) ![9792, 9792, 4896] tBs NBs
      ∧ IsMeetCount hk hQ hL e₁ e₂ (oblBackLo Q) 0 ![-9792, -9792, -4896] tCs NCs
      ∧ (|((NAq : ℝ) * (2 * Real.pi / (16 / (Q : ℝ))) - (NAp : ℝ) * (2 * Real.pi / (16 / (Q : ℝ))))
            - properTime (q - p)| ≤ (15 : ℝ) * Q)
      ∧ (|((NBs : ℝ) * (2 * Real.pi / (16 / (Q : ℝ))) - (NBq : ℝ) * (2 * Real.pi / (16 / (Q : ℝ))))
            - properTime (s - q)| ≤ (16 : ℝ) * Q)
      ∧ (|((NCs : ℝ) * (2 * Real.pi / (16 / (Q : ℝ))) - (NCp : ℝ) * (2 * Real.pi / (16 / (Q : ℝ))))
            - properTime (s - p)| ≤ (19 : ℝ) * Q)
      ∧ (1024 * (Q : ℝ) * k - 50 * Q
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
  obtain ⟨NAp, hNAp, bAp⟩ := torus_obl_passes_rest hk hQ hL e₁ e₂ (t := tAp)
    (by linarith [wAp.1]) (by linarith [wAp.2])
  obtain ⟨NCp, hNCp, bCp⟩ := torus_rest_passed_by_obl hk hQ hL e₁ e₂ (t := tCp)
    (by linarith [wCp.1]) (by linarith [wCp.2])
  obtain ⟨NAq, hNAq, bAq⟩ := torus_oblBack_meets_obl hk hQ hL e₁ e₂ (t := tAq)
    (by linarith [wAq.1]) (by linarith [wAq.2])
  obtain ⟨NBq, hNBq, bBq⟩ := torus_obl_meets_oblBack hk hQ hL e₁ e₂ (t := tBq)
    (by linarith [wBq.1]) (by linarith [wBq.2])
  obtain ⟨NBs, hNBs, bBs⟩ := torus_oblBack_passes_rest hk hQ hL e₁ e₂ (t := tBs)
    (by linarith [wBs.1]) (by linarith [wBs.2])
  obtain ⟨NCs, hNCs, bCs⟩ := torus_rest_passed_by_oblBack hk hQ hL e₁ e₂ (t := tCs)
    (by linarith [wCs.1]) (by linarith [wCs.2])
  rw [one_mul] at bCp bCs
  obtain ⟨b1, b2, b3, b4⟩ := gate_triangle_bounds_gen hQ0 hk0 hn hpq hqs bAp bAq bBq bBs bCp bCs
  exact ⟨NAp, NCp, NAq, NBq, NBs, NCs, hNAp, hNCp, hNAq, hNBq, hNBs, hNCs,
    b1.trans (le_of_eq (by ring)), b2.trans (le_of_eq (by ring)),
    b3.trans (le_of_eq (by ring)), (le_of_eq (by ring)).trans b4⟩

end Run

end CSD.RecordLayer
