/-
Copyright (c) 2026 Zayn Blore. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zayn Blore
-/
module

public import CsdLean4.RecordLayer.FamilyDeviceCount
public import CsdLean4.RecordLayer.ClockReadingAnySpeed

/-!
# A clock moving along a diagonal between two axes

**Category:** 7-SigmaLayer (the record layer; the geometry half of records→spacetime).
BACKLOG #446 remainder (vi)(a), #447 (RS9). No new assumption: values for
`torus_family_device_count` (UD-426).

`torus_family_triangle_turned_axis` (UD-422) gives clocks along the three axes, by the
lattice's symmetry. No symmetry of the lattice carries an axis to a diagonal, so a clock along
a diagonal is a different run. Here it is: the flat device with the momentum `κ/k`,
`κ = 3π/32768`, along each of two axes (with either sign on each), and the lower rest energy
`7κ/k`. In the continuum its energy is `√(49 + 32) κ/k = 9κ/k`, its velocity `16/9` along each
of the two axes, which is `4/9` of the lattice's speed `4`, and its rate `7/9`; and
`1 − 2 (4/9)² = (7/9)²`.

* `IsFaceDiagonal`, `diagMu`, `diagMom`, `diagLo`, `diagMom_eq_angle`, `diagMom_sq_sum`,
  `latticeED_diagMom_sq` — the momentum, an angle of the lattice, and the energy there;
* ★ `abs_groupVelD_diag_sub_le` — **the velocity is `16/9` along each axis of the diagonal
  within `45/(10⁸ k²)`**; `abs_clockVel_diag_sub_le` — in units of the lattice's speed;
* ★★ `diagRate_mem` — **the splitting of the levels is between `7/9` and `7/9 + 10⁻⁶/k` of the
  rest splitting**;
* `diagRelV`, `diagStart`, `diag_rel_le` — the fourth messenger of the family, along
  `(2, 2, 1)/3`, gains on the clock at `4 (2, 2, 1)/3 − (16/9) dg` within `151/(10⁷ k)`;
* `diagVel`, `norm_diagVel_sq`, ★ `properTime_diag` — the displacement `(T, T · (4/9) dg)` has
  the proper time `(7/9) T`;
* ★★★ `torus_diagonal_clock_reading` — **for each of the twelve face diagonals: at every
  reading time within `3600 Q k/(40000 k)` of the meeting at `3600 Q k`, the pointer's count
  times the rest tick is within `18 Q` of `2800 Q k`, the proper time of the clock's
  displacement along the diagonal.**

## Exact scope

* **A different clock from the axis clocks.** Its lower rest energy is `7κ/k`, not
  `16κ/(3k)`; its speed is `4√2/9` of the lattice's, not `3/5`; its rate is `7/9`, not `4/5`.
  The rest splitting `16/Q`, and so the rest tick, are the same.
* **One run, one clock, one messenger.** No triangle, no second clock in the run, and the two
  events are not read from records. The reading is of `t_a`; flow times (UA-7).
* **The displacement is the ideal one**, `4/9` per axis; the lower level's velocity is within
  `45/(4 · 10⁸ k²)` of it (`abs_clockVel_diag_sub_le`).
* **Absolute error `18 Q` against `2800 Q k`**: a fraction `9/(1400 k)` of the reading.
* **Face diagonals only.** The body diagonal and a general direction are not treated; the
  general count `torus_family_device_count` would take them given a rate and a velocity.
* The start `Q k · diagStart dg` is supplied, chosen from the two velocities so that the
  messenger and the clock meet.

References: `specs/future-work.md` (records to spacetime); `specs/BACKLOG.md` #446, #447;
`specs/unified-record-spacetime-plan.md` (UD-345, UD-422, UD-426, UD-427);
`RecordLayer/FamilyDeviceCount.lean` (`torus_family_device_count`);
`RecordLayer/UnifiedTorusMovingFamily.lean` (`famMovRate_mem`, `torus_family_moving_count`);
`RecordLayer/UnifiedTorusChartIsotropic.lean` (`abs_groupVelD_sub_cont_le`, `isoDir`);
`RecordLayer/ClockReadingAnySpeed.lean` (`clockVel`, `clock_reading_interval`);
`RecordLayer/RecordFormDiagonal.lean` (`form_cross_of_diagonal_legs`);
`RecordLayer/SecondAxisClocks.lean` (`torus_family_triangle_turned_axis`).
-/

@[expose] public section

noncomputable section

open CSD.CV CSD.LF4 Projectivization Matrix.UnitaryGroup MeasureTheory NormedSpace Set
open scoped Manifold ContDiff Matrix Matrix.Norms.L2Operator LinearAlgebra.Projectivization
open scoped Topology Kronecker RealInnerProductSpace

namespace CSD.RecordLayer

/-! ### The momentum along a face diagonal -/

/-- A face diagonal of the lattice: entries `0`, `1` and `−1`, two of them not zero. -/
def IsFaceDiagonal (dg : Fin 3 → ℤ) : Prop :=
  (∀ l, dg l = 0 ∨ dg l = 1 ∨ dg l = -1) ∧ ∑ l, dg l ^ 2 = 2

/-- The diagonal clock's lower rest energy: `7κ/k`. -/
def diagMu (k : ℕ) : ℝ := 7 * (fastK / k)

/-- The diagonal clock's momentum: `κ/k` along each axis of the diagonal, with its sign. -/
def diagMom (k : ℕ) (dg : Fin 3 → ℤ) : Fin 3 → ℝ := fun l => fastK / k * (dg l : ℝ)

/-- The first mode of the diagonal clock's window: `3Q` along each axis of the diagonal. -/
def diagLo (Q : ℕ) (dg : Fin 3 → ℤ) : Fin 3 → ℤ := fun l => 3 * (Q : ℤ) * dg l

theorem diagMu_pos {k : ℕ} (hk : 1 ≤ k) : 0 < diagMu k := by
  have hk1 : (1 : ℝ) ≤ k := by exact_mod_cast hk
  have := fastK_pos
  unfold diagMu
  positivity

theorem one_div_le_diagMu {k : ℕ} (hk : 1 ≤ k) : 1 / (1000 * (k : ℝ)) ≤ diagMu k := by
  have hk1 : (1 : ℝ) ≤ k := by exact_mod_cast hk
  have hk0 : (0 : ℝ) < k := by linarith
  have hπ := Real.pi_gt_three
  have e : 1 / (1000 * (k : ℝ)) = 1 / 1000 / k := by field_simp
  have e2 : diagMu k = 7 * fastK / k := by unfold diagMu; ring
  rw [e, e2]
  refine div_le_div_of_nonneg_right ?_ hk0.le
  unfold fastK
  linarith

theorem diagMom_eq_angle {L Q k : ℕ} (hk : 1 ≤ k) (hQ : 1 ≤ Q) (hL : L = 65536 * Q * k)
    (dg : Fin 3 → ℤ) (l : Fin 3) :
    diagMom k dg l = 2 * Real.pi * ((diagLo Q dg l : ℤ) : ℝ) / L := by
  have hk1 : (1 : ℝ) ≤ k := by exact_mod_cast hk
  have hQ1 : (1 : ℝ) ≤ Q := by exact_mod_cast hQ
  have hLr : (L : ℝ) = 65536 * Q * k := by rw [hL]; push_cast; ring
  simp only [diagMom, diagLo, fastK, hLr]
  push_cast
  field_simp
  ring

theorem IsFaceDiagonal.cast_sq_sum {dg : Fin 3 → ℤ} (h : IsFaceDiagonal dg) :
    ∑ l, (dg l : ℝ) ^ 2 = 2 := by
  have := h.2
  exact_mod_cast this

theorem IsFaceDiagonal.abs_le_one {dg : Fin 3 → ℤ} (h : IsFaceDiagonal dg) (l : Fin 3) :
    |(dg l : ℝ)| ≤ 1 := by
  rcases h.1 l with h0 | h0 | h0 <;> rw [h0] <;> norm_num

theorem IsFaceDiagonal.sin_sq {dg : Fin 3 → ℤ} (h : IsFaceDiagonal dg) (K : ℝ) (l : Fin 3) :
    Real.sin (K * (dg l : ℝ)) ^ 2 = (dg l : ℝ) ^ 2 * Real.sin K ^ 2 := by
  rcases h.1 l with h0 | h0 | h0 <;> rw [h0] <;> simp

theorem diagMom_sq_sum (k : ℕ) {dg : Fin 3 → ℤ} (h : IsFaceDiagonal dg) :
    ∑ l, diagMom k dg l ^ 2 = 2 * (fastK / k) ^ 2 := by
  simp only [diagMom, mul_pow]
  rw [← Finset.mul_sum, h.cast_sq_sum]
  ring

theorem latticeED_diagMom_sq (k : ℕ) {dg : Fin 3 → ℤ} (h : IsFaceDiagonal dg) (μ : ℝ) :
    latticeED 2 μ (diagMom k dg) ^ 2 = μ ^ 2 + 32 * Real.sin (fastK / k) ^ 2 := by
  rw [latticeED_sq]
  have e : ∀ l, (2 * 2 * Real.sin (diagMom k dg l)) ^ 2
      = 16 * Real.sin (fastK / k) ^ 2 * (dg l : ℝ) ^ 2 := fun l => by
    rw [mul_pow, diagMom, h.sin_sq]
    ring
  rw [Finset.sum_congr rfl fun l _ => e l, ← Finset.mul_sum, h.cast_sq_sum]
  ring

/-- ★ **The diagonal clock's velocity is `16/9` along each axis of the diagonal within
`45/(10⁸ k²)`.** -/
theorem abs_groupVelD_diag_sub_le {k : ℕ} (hk : 1 ≤ k) {dg : Fin 3 → ℤ}
    (h : IsFaceDiagonal dg) (i : Fin 3) :
    |groupVelD 2 (diagMu k) (diagMom k dg) i - 16 * (dg i : ℝ) / 9|
      ≤ 45 / (10 ^ 8 * (k : ℝ) ^ 2) := by
  have hk1 : (1 : ℝ) ≤ k := by exact_mod_cast hk
  have hk0 : (0 : ℝ) < k := by linarith
  have hK := fastK_pos
  obtain ⟨-, hK2⟩ := fastK_sq_bounds
  have hKk : 0 < fastK / k := div_pos hK hk0
  have hKk1 : fastK / k ≤ 1 / 2 := by
    rw [div_le_iff₀ hk0]
    nlinarith
  have habs : ∀ l, |diagMom k dg l| ≤ 1 / 2 := fun l => by
    rw [diagMom, abs_mul, abs_of_pos hKk]
    exact (mul_le_of_le_one_right hKk.le (h.abs_le_one l)).trans hKk1
  have hb := abs_groupVelD_sub_cont_le (J := 2) (diagMu_pos hk) (diagMom k dg) habs i
  rw [diagMom_sq_sum k h] at hb
  have hsq : Real.sqrt (diagMu k ^ 2 + 4 * 2 ^ 2 * (2 * (fastK / k) ^ 2)) = 9 * (fastK / k) := by
    rw [show diagMu k ^ 2 + 4 * 2 ^ 2 * (2 * (fastK / k) ^ 2) = (9 * (fastK / k)) ^ 2 by
      unfold diagMu; ring]
    exact Real.sqrt_sq (by positivity)
  have e1 : 4 * (2 : ℝ) ^ 2 * diagMom k dg i / (9 * (fastK / k)) = 16 * (dg i : ℝ) / 9 := by
    unfold diagMom
    field_simp
    ring
  have e2 : 4 * 2 ^ 2 * (2 * (fastK / k) ^ 2) / diagMu k
      + 4 * 2 ^ 4 * (2 * (fastK / k) ^ 2) ^ 2 / diagMu k ^ 3
      = 1824 / 343 * fastK ^ 2 / (k : ℝ) ^ 2 * (fastK / k)⁻¹ := by
    unfold diagMu
    field_simp
    ring
  rw [hsq, e1, e2] at hb
  refine hb.trans ?_
  have e3 : |diagMom k dg i| * (1824 / 343 * fastK ^ 2 / (k : ℝ) ^ 2 * (fastK / k)⁻¹)
      = |(dg i : ℝ)| * (1824 / 343 * fastK ^ 2 / (k : ℝ) ^ 2) := by
    rw [diagMom, abs_mul, abs_of_pos hKk]
    field_simp
  rw [e3]
  have h0 : 0 ≤ 1824 / 343 * fastK ^ 2 / (k : ℝ) ^ 2 := by positivity
  refine (mul_le_of_le_one_left h0 (h.abs_le_one i)).trans ?_
  have e4 : (45 : ℝ) / (10 ^ 8 * (k : ℝ) ^ 2) = 45 / 10 ^ 8 / (k : ℝ) ^ 2 := by field_simp
  rw [e4]
  exact div_le_div_of_nonneg_right (by nlinarith) (by positivity)

set_option maxHeartbeats 800000 in
/-- ★★ **The diagonal clock's rate**: for `0 < Δ ≤ μ₀/(10⁹ k)` the splitting of the levels of
rest energies `μ₀ = 7κ/k` and `μ₀ + Δ` at the momentum `κ/k` along each axis of a face diagonal
is between `(7/9) Δ` and `(7/9 + 10⁻⁶/k) Δ`. -/
theorem diagRate_mem {k : ℕ} (hk : 1 ≤ k) {dg : Fin 3 → ℤ} (h : IsFaceDiagonal dg) {Δ : ℝ}
    (hΔ0 : 0 < Δ) (hΔ : Δ ≤ diagMu k / (10 ^ 9 * k)) :
    7 / 9 * Δ ≤ latticeED 2 (diagMu k + Δ) (diagMom k dg) - latticeED 2 (diagMu k) (diagMom k dg)
      ∧ latticeED 2 (diagMu k + Δ) (diagMom k dg) - latticeED 2 (diagMu k) (diagMom k dg)
        ≤ (7 / 9 + 1 / (10 ^ 6 * k)) * Δ := by
  have hk1 : (1 : ℝ) ≤ k := by exact_mod_cast hk
  have hk0 : (0 : ℝ) < k := by linarith
  have hκ := fastK_pos
  obtain ⟨-, hκ2⟩ := fastK_sq_bounds
  have hμ := diagMu_pos hk
  have hE0μ : diagMu k ≤ latticeED 2 (diagMu k) (diagMom k dg) := le_dispE _ _
  have hE1μ : diagMu k + Δ ≤ latticeED 2 (diagMu k + Δ) (diagMom k dg) := le_dispE _ _
  have hE0 : 0 < latticeED 2 (diagMu k) (diagMom k dg) := lt_of_lt_of_le hμ hE0μ
  have hE1 : 0 < latticeED 2 (diagMu k + Δ) (diagMom k dg) := by linarith
  have hsq0 := latticeED_diagMom_sq k h (diagMu k)
  have hsq1 := latticeED_diagMom_sq k h (diagMu k + Δ)
  obtain ⟨hlo, hhi⟩ := levelClockRateD_mem hμ (by linarith : diagMu k ≤ diagMu k + Δ) 2
    (diagMom k dg)
  rw [add_sub_cancel_left] at hlo hhi
  have hμe : diagMu k = 7 * (fastK / k) := rfl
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
  have hΔd : Δ ≤ diagMu k * (1 / (10 ^ 6 * (k : ℝ))) / 1000 := by
    have e : diagMu k / (10 ^ 9 * k) = diagMu k * (1 / (10 ^ 6 * (k : ℝ))) / 1000 := by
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
  generalize hKdef : fastK / (k : ℝ) = K at hsq0 hsq1 hμe hK2d hK hK1
  generalize hddef : 1 / (10 ^ 6 * (k : ℝ)) = d at hd0 hd1 hK2d hΔd ⊢
  have hsin0 : 0 ≤ Real.sin K := (Real.sin_pos_of_pos_of_lt_pi hK (by
    have := Real.pi_gt_three
    linarith)).le
  have hsin1 : Real.sin K ≤ K := Real.sin_le hK.le
  have hsin2 : K - K ^ 3 / 6 < Real.sin K := Real.sin_gt_sub_cube hK
  constructor
  · refine le_trans ?_ hlo
    rw [mul_comm]
    refine mul_le_mul_of_nonneg_left ?_ hΔ0.le
    rw [le_div_iff₀ hE0]
    have h4 : (7 / 9 * latticeED 2 (diagMu k) (diagMom k dg)) ^ 2 ≤ diagMu k ^ 2 := by
      rw [mul_pow, hsq0, hμe]
      nlinarith [mul_self_le_mul_self hsin0 hsin1]
    exact (le_abs_self _).trans (abs_le_of_sq_le_sq h4 hμ.le)
  · refine hhi.trans ?_
    rw [mul_comm (7 / 9 + d : ℝ) Δ]
    refine mul_le_mul_of_nonneg_left ?_ hΔ0.le
    rw [div_le_iff₀ hE1]
    have hμ1 : diagMu k + Δ ≤ 7 * K * (1 + d / 1000) := by
      rw [hμe] at hΔd ⊢
      linarith
    have hμsq : (diagMu k + Δ) ^ 2 ≤ 49 * K ^ 2 * (1 + d / 1000) ^ 2 := by
      have h6 := mul_self_le_mul_self (by linarith : (0 : ℝ) ≤ diagMu k + Δ) hμ1
      calc (diagMu k + Δ) ^ 2 = (diagMu k + Δ) * (diagMu k + Δ) := sq _
        _ ≤ 7 * K * (1 + d / 1000) * (7 * K * (1 + d / 1000)) := h6
        _ = 49 * K ^ 2 * (1 + d / 1000) ^ 2 := by ring
    have hs2 : K ^ 2 * (1 - K ^ 2 / 2) ≤ Real.sin K ^ 2 := by
      have h7 : K * (1 - K ^ 2 / 4) ≤ Real.sin K := by nlinarith
      have h8 : 0 ≤ K * (1 - K ^ 2 / 4) := mul_nonneg hK.le (by nlinarith)
      have h9 := mul_self_le_mul_self h8 h7
      nlinarith [sq_nonneg (K ^ 2)]
    have hc0 : 0 ≤ 1 - (7 / 9 + d) ^ 2 := by nlinarith
    have key : (1 - (7 / 9 + d) ^ 2) * (49 * (1 + d / 1000) ^ 2) + d
        ≤ 32 * (7 / 9 + d) ^ 2 := by
      nlinarith [pow_nonneg hd0.le 2, pow_nonneg hd0.le 3, pow_nonneg hd0.le 4]
    have t1 : (1 - (7 / 9 + d) ^ 2) * (diagMu k + Δ) ^ 2
        ≤ (1 - (7 / 9 + d) ^ 2) * (49 * K ^ 2 * (1 + d / 1000) ^ 2) :=
      mul_le_mul_of_nonneg_left hμsq hc0
    have t2 : K ^ 2 * ((1 - (7 / 9 + d) ^ 2) * (49 * (1 + d / 1000) ^ 2))
        ≤ K ^ 2 * (32 * (7 / 9 + d) ^ 2 - d) :=
      mul_le_mul_of_nonneg_left (by linarith) (sq_nonneg K)
    have t3 : 32 * (7 / 9 + d) ^ 2 * (K ^ 2 * (1 - K ^ 2 / 2))
        ≤ 32 * (7 / 9 + d) ^ 2 * Real.sin K ^ 2 :=
      mul_le_mul_of_nonneg_left hs2 (by positivity)
    have hc2 : (7 / 9 + d) ^ 2 ≤ 61 / 100 := by nlinarith
    have hcK : 16 * (7 / 9 + d) ^ 2 * K ^ 2 ≤ d := by
      have := mul_le_mul hc2 hK2d (sq_nonneg K) (by norm_num)
      nlinarith
    have t4 : 16 * (7 / 9 + d) ^ 2 * K ^ 2 * K ^ 2 ≤ d * K ^ 2 :=
      mul_le_mul_of_nonneg_right hcK (sq_nonneg K)
    have h4 : (diagMu k + Δ) ^ 2
        ≤ ((7 / 9 + d) * latticeED 2 (diagMu k + Δ) (diagMom k dg)) ^ 2 := by
      rw [mul_pow, hsq1]
      nlinarith [t1, t2, t3, t4]
    exact (le_abs_self _).trans (abs_le_of_sq_le_sq h4 (by positivity))

/-! ### The messenger `(2, 2, 1)/3` and the diagonal clock -/

/-- The ideal velocity at which the fourth messenger of the family gains on the diagonal
clock: `4 (2, 2, 1)/3 − (16/9) dg`. -/
def diagRelV (dg : Fin 3 → ℤ) (i : Fin 3) : ℝ :=
  4 * (isoDir 3 i : ℝ) / 3 - 16 * (dg i : ℝ) / 9

/-- The diagonal clock's start in units of `Q k` sites: `diagRelV · 3600`. -/
def diagStart (dg : Fin 3 → ℤ) : Fin 3 → ℤ := fun l => 4800 * (isoDir 3 l : ℤ) - 6400 * dg l

theorem diagRelV_mul (dg : Fin 3 → ℤ) (l : Fin 3) :
    diagRelV dg l * (3600 : ℕ) = (diagStart dg l : ℝ) := by
  unfold diagRelV diagStart
  push_cast
  ring

theorem isoDir_three_cast_le (i : Fin 3) : (isoDir 3 i : ℝ) ≤ 2 := by
  fin_cases i <;> simp [isoDir]

/-- **The fourth messenger gains on the diagonal clock at `diagRelV`** within `151/(10⁷ k)`. -/
theorem diag_rel_le {k : ℕ} (hk : 1 ≤ k) {dg : Fin 3 → ℤ} (h : IsFaceDiagonal dg) (i : Fin 3) :
    |groupVelD 2 (famMu k) (famMom k 3) i - groupVelD 2 (diagMu k) (diagMom k dg) i
      - diagRelV dg i| ≤ 151 / (10 ^ 7 * k) := by
  have hk1 : (1 : ℝ) ≤ k := by exact_mod_cast hk
  have hk0 : (0 : ℝ) < k := by linarith
  have hm := abs_le.1 (abs_groupVelD_fam_sub_le hk 3 i)
  have hu := abs_le.1 (abs_groupVelD_diag_sub_le hk h i)
  have hn2 := isoDir_three_cast_le i
  have hn0 : (0 : ℝ) ≤ isoDir 3 i := Nat.cast_nonneg _
  have hq0 : 0 ≤ 148 / 10 ^ 7 / (k : ℝ) ^ 2 := by positivity
  have hmn : (isoDir 3 i : ℝ) / 3 * (148 / 10 ^ 7 / (k : ℝ) ^ 2)
      ≤ 2 / 3 * (148 / 10 ^ 7 / (k : ℝ) ^ 2) :=
    mul_le_mul_of_nonneg_right (by linarith) hq0
  have hk2 : (k : ℝ) ≤ (k : ℝ) ^ 2 := by nlinarith
  have hq : 2 / 3 * (148 / 10 ^ 7 / (k : ℝ) ^ 2) + 45 / (10 ^ 8 * (k : ℝ) ^ 2)
      ≤ 151 / (10 ^ 7 * k) := by
    have e : 2 / 3 * (148 / 10 ^ 7 / (k : ℝ) ^ 2) + 45 / (10 ^ 8 * (k : ℝ) ^ 2)
        = (2 / 3 * 148 / 10 ^ 7 + 45 / 10 ^ 8) / (k : ℝ) ^ 2 := by
      field_simp
    have e' : (151 : ℝ) / (10 ^ 7 * k) = 151 / 10 ^ 7 / k := by field_simp
    rw [e, e']
    refine (div_le_div_of_nonneg_right (by norm_num : (2 / 3 * 148 / 10 ^ 7 + 45 / 10 ^ 8 : ℝ)
      ≤ 151 / 10 ^ 7) (by positivity)).trans ?_
    exact div_le_div_of_nonneg_left (by norm_num) hk0 hk2
  rw [diagRelV, abs_le]
  constructor <;> linarith [hm.1, hm.2, hu.1, hu.2]

theorem abs_diagStart_le {dg : Fin 3 → ℤ} (h : IsFaceDiagonal dg) (l : Fin 3) :
    |(diagStart dg l : ℝ)| ≤ 16000 := by
  have h1 := abs_le.1 (h.abs_le_one l)
  have h2 := isoDir_three_cast_le l
  have h3 : (0 : ℝ) ≤ isoDir 3 l := Nat.cast_nonneg _
  unfold diagStart
  push_cast
  rw [abs_le]
  constructor <;> linarith [h1.1, h1.2]

theorem le_abs_diagStart_zero {dg : Fin 3 → ℤ} (h : IsFaceDiagonal dg) :
    3200 ≤ |(diagStart dg 0 : ℝ)| := by
  have h1 := abs_le.1 (h.abs_le_one 0)
  have h2 : (isoDir 3 0 : ℝ) = 2 := by simp [isoDir]
  refine le_trans ?_ (le_abs_self _)
  unfold diagStart
  push_cast
  rw [h2]
  linarith [h1.2]

/-! ### The diagonal displacement -/

/-- The diagonal clock's ideal velocity in units of the lattice's speed: `4/9` along each axis
of the diagonal. Its size is `4√2/9`. -/
def diagVel (dg : Fin 3 → ℤ) : EuclideanSpace ℝ (Fin 3) :=
  WithLp.toLp 2 fun l => 4 / 9 * (dg l : ℝ)

theorem norm_diagVel_sq {dg : Fin 3 → ℤ} (h : IsFaceDiagonal dg) :
    ‖diagVel dg‖ ^ 2 = 32 / 81 := by
  rw [EuclideanSpace.norm_eq, Real.sq_sqrt (Finset.sum_nonneg fun i _ => sq_nonneg _)]
  simp only [diagVel, Real.norm_eq_abs, sq_abs, mul_pow]
  rw [← Finset.mul_sum, h.cast_sq_sum]
  norm_num

/-- ★ **The proper time of the diagonal displacement is `7/9` of its duration.** -/
theorem properTime_diag {dg : Fin 3 → ℤ} (h : IsFaceDiagonal dg) {T : ℝ} (hT : 0 ≤ T) :
    properTime ((T, T • diagVel dg) : ℝ × EuclideanSpace ℝ (Fin 3)) = 7 / 9 * T := by
  rw [properTime_worldline _ hT, norm_diagVel_sq h,
    show (1 : ℝ) - 32 / 81 = (7 / 9) ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]

/-- **The diagonal clock's velocity in units of the lattice's speed is `diagVel`** within
`45/(4 · 10⁸ k²)` on each axis. -/
theorem abs_clockVel_diag_sub_le {k : ℕ} (hk : 1 ≤ k) {dg : Fin 3 → ℤ}
    (h : IsFaceDiagonal dg) (i : Fin 3) :
    |clockVel 2 (diagMu k) (diagMom k dg) i - diagVel dg i|
      ≤ 45 / (4 * (10 ^ 8 * (k : ℝ) ^ 2)) := by
  have hb := abs_groupVelD_diag_sub_le hk h i
  have e : clockVel 2 (diagMu k) (diagMom k dg) i - diagVel dg i
      = (groupVelD 2 (diagMu k) (diagMom k dg) i - 16 * (dg i : ℝ) / 9) / 4 := by
    simp only [clockVel, diagVel]
    ring
  rw [e, abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 4), div_le_iff₀ (by norm_num)]
  refine hb.trans (le_of_eq ?_)
  have hk1 : (1 : ℝ) ≤ k := by exact_mod_cast hk
  have hk0 : (0 : ℝ) < k := by linarith
  field_simp

/-! ### The count -/

theorem movDevB_diag : movDevB (7 / 9) 3600 1000 40000 ≤ 18 := by
  have hπ := Real.pi_lt_d2
  unfold movDevB
  norm_num
  linarith

section Count

variable {L : ℕ} [NeZero L] {a b : ℕ}

set_option maxHeartbeats 1000000 in
/-- ★★★ **A clock moving along a face diagonal reads the interval of its own displacement,
from the flow.** The lattice `L = 65536 Q k`, `Q ≥ 10⁴⁰ k⁸`, and any of the twelve face
diagonals `dg`. The clock is the flat device with the momentum `κ/k` along each axis of the
diagonal, the rest energies `7κ/k` and `7κ/k + 16/Q`, and `10²⁰ k³` momenta per axis; it is
started at `Q k · diagStart dg` and met by the family's fourth messenger at the flow time
`3600 Q k`; the gate is "not within `π/(20000 k)` on every axis" times the level swap. At
every reading time within `3600 Q k/(40000 k)` of `3600 Q k` the pointer has a tick count `N`
whose product with the rest tick `2π/(16/Q)` is within `18 Q` of `2800 Q k`, which is the
proper time of the displacement `(3600 Q k, 3600 Q k · diagVel dg)`. -/
theorem torus_diagonal_clock_reading {Q k : ℕ} (hk : 1 ≤ k) (hQ : 10 ^ 40 * k ^ 8 ≤ Q)
    (hL : L = 65536 * Q * k) {dg : Fin 3 → ℤ} (h : IsFaceDiagonal dg)
    (e₁ : (Fin 3 → ZMod L) × (Fin 2 × Fin 2) ≃ Fin (a + 1))
    (e₂ : ((Fin 3 → ZMod L) × (Fin 2 × Fin 2)) × Fin 2 ≃ Fin (b + 1)) {t : ℝ}
    (ht1 : (3600 : ℝ) * Q * k - 3600 * Q * k / (40000 * k) ≤ t)
    (ht2 : t ≤ (3600 : ℝ) * Q * k + 3600 * Q * k / (40000 * k)) :
    ∃ N : ℕ, IsTickCount {x : EchoSigma (a * (b + 1) + b) | x.2 ∈ readyArc 2}
        {x : EchoSigma (a * (b + 1) + b) | x.2 ∈ displayArc}
        (fun s => coincFlow e₁ e₂
          (latticeDiracHam (L := L) (fun i : Fin 3 => pauli 0 ⊗ₖ pauli i)
            (pauli 2 ⊗ₖ (1 : Matrix (Fin 2) (Fin 2) ℂ)) 2 (famMu k))
          (deviceHamD (L := L) (fun i : Fin 3 => pauli 0 ⊗ₖ pauli i)
            (pauli 2 ⊗ₖ (1 : Matrix (Fin 2) (Fin 2) ℂ)) 2 (diagMu k)
            (diagMu k + 16 / (Q : ℝ))) 0
          (gateOp (Prod.fst : (Fin 3 → ZMod L) × (Fin 2 × Fin 2) → Fin 3 → ZMod L)
            (shiftedDeviceSiteD (S := Fin 2 × Fin 2) (famMovSite L Q k (diagStart dg)))
            (fun k' k'' => ¬ torusNear L (fun _ => Real.pi / (20000 * k)) k' k'')
            (levelSwap ((Fin 3 → ZMod L) × (Fin 2 × Fin 2))))
          trainF_periodic (scaledTrainF_periodic (16 / (10 * (Q : ℝ)))) contDiff_trainF
          (contDiff_scaledTrainF (16 / (10 * (Q : ℝ)))) s
          ((idxArenaEquiv (prodIdx e₁ e₂)
            (prodRay (Projectivization.mk ℂ _ (famPacket_ne_zero hk hQ hL 3))
              (Projectivization.mk ℂ _
                (famDevice_ne_zero hk hQ hL (diagMu_pos hk) (diagLo Q dg)))), arrivalFibre),
            ((((1 / 12 : ℝ) : CircleFibre)), (0 : AddCircle (1 : ℝ))))) t N
      ∧ |(N : ℝ) * (2 * Real.pi / (16 / (Q : ℝ))) - 2800 * Q * k| ≤ 18 * Q
      ∧ |(N : ℝ) * (2 * Real.pi / (16 / (Q : ℝ)))
          - properTime (((3600 : ℝ) * Q * k, ((3600 : ℝ) * Q * k) • diagVel dg) :
            ℝ × EuclideanSpace ℝ (Fin 3))| ≤ 18 * Q := by
  have hk1 : (1 : ℝ) ≤ k := by exact_mod_cast hk
  have hk0 : (0 : ℝ) < k := by linarith
  have hQr : (10 : ℝ) ^ 40 * (k : ℝ) ^ 8 ≤ Q := by exact_mod_cast hQ
  have hk8 : (1 : ℝ) ≤ (k : ℝ) ^ 8 := one_le_pow₀ hk1
  have hQ0 : (0 : ℝ) < Q := lt_of_lt_of_le (by positivity) hQr
  have hQ1 : 1 ≤ Q := by
    have : 1 ≤ 10 ^ 40 * k ^ 8 := Nat.one_le_iff_ne_zero.2 (by positivity)
    omega
  have hΔ0 : (0 : ℝ) < 16 / (Q : ℝ) := by positivity
  have hΔμ : 16 / (Q : ℝ) ≤ 1 / (10 ^ 12 * (k : ℝ) ^ 2) := by
    rw [div_le_div_iff₀ hQ0 (by positivity)]
    have : (k : ℝ) ^ 2 ≤ (k : ℝ) ^ 8 := pow_le_pow_right₀ hk1 (by norm_num)
    nlinarith
  have hΔ : 16 / (Q : ℝ) ≤ diagMu k / (10 ^ 9 * k) := by
    have h1 : 1 / (10 ^ 12 * (k : ℝ) ^ 2) = 1 / (1000 * (k : ℝ)) / (10 ^ 9 * k) := by
      field_simp
      ring
    have h2 : 1 / (1000 * (k : ℝ)) / (10 ^ 9 * k) ≤ diagMu k / (10 ^ 9 * k) :=
      div_le_div_of_nonneg_right (one_div_le_diagMu hk) (by positivity)
    linarith
  have h16 := fun l => abs_diagStart_le h l
  have h32 := le_abs_diagStart_zero h
  obtain ⟨N, hN, hb⟩ := torus_family_device_count (τ := 3600) (D := 1000) (W := 40000) hk hQ hL 3
    e₁ e₂ (diagMu_pos hk) (one_div_le_diagMu hk) (diagLo Q dg)
    (fun l => diagMom_eq_angle hk hQ1 hL dg l) (r := 7 / 9) (by norm_num) (by norm_num)
    (diagRate_mem hk h hΔ0 hΔ) (diagRelV dg) (diag_rel_le hk h) (diagStart dg) (by norm_num)
    (by norm_num) (diagRelV_mul dg)
    (fun l => by
      have := h16 l
      push_cast
      linarith)
    0 (by linarith [h16 0]) (by norm_num) (by norm_num) (by norm_num)
    (by
      push_cast
      linarith)
    (t := t) (by push_cast; linarith) (by push_cast; linarith)
  refine ⟨N, hN, ?_⟩
  push_cast at hb
  have hB := mul_le_mul_of_nonneg_left movDevB_diag hQ0.le
  have e : (7 : ℝ) / 9 * (3600 * Q * k) = 2800 * Q * k := by ring
  rw [e] at hb
  have hfin : |(N : ℝ) * (2 * Real.pi / (16 / (Q : ℝ))) - 2800 * Q * k| ≤ 18 * Q := by
    linarith
  refine ⟨hfin, ?_⟩
  rw [properTime_diag h (by positivity), e]
  exact hfin

end Count

end CSD.RecordLayer

end
