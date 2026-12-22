/-
Copyright (c) 2026 Zayn Blore. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zayn Blore
-/
module

public import CsdLean4.RecordLayer.UnifiedTorusRestMeeting
public import CsdLean4.RecordLayer.ClockReadingTriangleGates

/-!
# The triangle with clocks that move along any lattice direction

**Category:** 7-SigmaLayer (the record layer; the geometry half of records→spacetime).
BACKLOG #447 (RS2, tasks 10 and 11; work package 2), towards #298 and #446. No new assumption.

`torus_family_triangle_gates` has its moving clocks along the first axis of the lattice. Here
they move along `d/3` for any integer vector `d` with `d₀² + d₁² + d₂² = 9`: the three axes,
`(2, 2, 1)` and its permutations, with any signs; thirty directions. The momentum
`(π/(32768 k)) d` has the size `κ/k` of the out clock's whatever `d`, so the speed is the same
`3/5` of the lattice's, and its window `Q · d` is a window of the lattice for every `Q`. The
returning clock is the clock along `−d/3`.

* `dirLo`, `dirMom`, `dirMom_eq_angle`, `dirMom_sq_sum`, `dirSinSq`, `latticeED_dirMom_sq`,
  `sin_sq_bounds`, `dirSinSq_bounds`;
* ★★ `dirRate_mem` — **the clock's rate is between `4/5` and `4/5 + 10⁻⁶/k` of its rest rate,
  whatever the direction**;
* ★★ `dir_vel_sub_le` — **its velocity is `(4/5) d`**, `12/5` along `d/3`, within `3/(10⁷ k)` on
  each axis; six relative velocities (`rest_dir_rel_le` …);
* ★★★ `torus_dir_passes_rest`, `torus_rest_passed_by_dir`, `torus_dirBack_meets_dir`,
  `torus_dir_meets_dirBack`, `torus_dirBack_passes_rest`, `torus_rest_passed_by_dirBack` — the
  six counts, read by gates between two clocks, within `9 Q`, `9 Q`, `6 Q`, `6 Q`, `10 Q`,
  `10 Q`;
* ★ `gate_triangle_bounds_gen` — the triangle's inequalities from six readings with any errors;
* ★★★ `torus_family_triangle_dir` — **for every such direction the three readings are within
  `15 Q`, `16 Q`, `19 Q` of the proper times of the three sides, and the resting clock's exceeds
  the sum of the other two by at least `1024 Q k − 50 Q`.**

## Exact scope

* **The same detector and the same reading convention in every direction.** The clocks, the
  gate "not within `π/(20000 k)` on every axis", the pointer's strength, the rest tick and the
  reading windows are those of the axis triangle. The time up to which two clocks are known to
  be apart is the one that serves the slowest case, an axis on which `|d i₀| = 2`: the apart
  condition holds up to `T − T/(D k)` with `D = 580`, `4000`, `3400` (against `870`, `6100`,
  `5200` in `torus_family_triangle_gates`), so the errors are `15 Q`, `16 Q`, `19 Q` in every
  direction, the axes included (against `10 Q`, `11 Q`, `14 Q` there). The gap grows as `k`.
* **One speed.** Another speed is not here: with this clock a momentum along an axis that is a
  window of the lattice for every `Q` has `4 p/μ` in `{1/4, 1/2, 3/4}`, and the first two give
  rates `4/√17`, `2/√5` that are not rational. A second speed, `5/13` with rate `12/13`, is in
  `RecordLayer/TriangleSecondSpeed.lean`, for `Q` divisible by `3`.
* **Six runs, each with one pointer, on the fibre where the profiles vanish**, as
  `torus_family_triangle_gates`. The one flow, the placed starts and the open set of starts are
  not repeated here.
* **The events are supplied**; `n` is any unit vector: the statement compares readings with
  proper times and does not use the lattice's direction. An axis `i₀` with `|d i₀| ≥ 2` is
  supplied; every such `d` has one.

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

/-! ### A momentum of the out clock's size in any lattice direction -/

/-- The window of a clock that moves along `d/3`: `Q · d`. -/
def dirLo (Q : ℕ) (d : Fin 3 → ℤ) : Fin 3 → ℤ := fun l => (Q : ℤ) * d l

/-- **The momentum of a clock that moves along `d/3`**: `(π/(32768 k)) d`. For
`d₀² + d₁² + d₂² = 9` it has the size `κ/k` of the out clock's. -/
def dirMom (k : ℕ) (d : Fin 3 → ℤ) : Fin 3 → ℝ := fun l => Real.pi * (d l : ℝ) / (32768 * k)

theorem dirMom_eq_angle {L Q k : ℕ} (hk : 1 ≤ k) (hQ : 1 ≤ Q) (hL : L = 65536 * Q * k)
    (d : Fin 3 → ℤ) (l : Fin 3) :
    dirMom k d l = 2 * Real.pi * ((dirLo Q d l : ℤ) : ℝ) / L := by
  have hk1 : (1 : ℝ) ≤ k := by exact_mod_cast hk
  have hQ1 : (1 : ℝ) ≤ Q := by exact_mod_cast hQ
  have hLr : (L : ℝ) = 65536 * Q * k := by rw [hL]; push_cast; ring
  simp only [dirMom, dirLo, hLr]
  push_cast
  field_simp
  ring

/-- Its components are a third of `κ/k` times `d`. -/
theorem dirMom_eq (k : ℕ) (d : Fin 3 → ℤ) (l : Fin 3) :
    dirMom k d l = (d l : ℝ) / 3 * (fastK / k) := by
  unfold dirMom fastK
  by_cases hk : (k : ℝ) = 0
  · simp [hk]
  · field_simp

theorem dirMom_neg (k : ℕ) (d : Fin 3 → ℤ) : dirMom k (-d) = fun l => -dirMom k d l := by
  funext l
  simp only [dirMom, Pi.neg_apply, Int.cast_neg]
  ring

theorem sq_sum_neg {d : Fin 3 → ℤ} (hd : ∑ l, ((d l : ℤ) : ℝ) ^ 2 = 9) :
    ∑ l, (((-d) l : ℤ) : ℝ) ^ 2 = 9 := by
  simpa using hd

/-- Each component of a direction of length `3` is at most `3` in size. -/
theorem dir_abs_le {d : Fin 3 → ℤ} (hd : ∑ l, ((d l : ℤ) : ℝ) ^ 2 = 9) (l : Fin 3) :
    |((d l : ℤ) : ℝ)| ≤ 3 := by
  have h : ((d l : ℤ) : ℝ) ^ 2 ≤ 9 := by
    rw [← hd]
    exact Finset.single_le_sum (f := fun l => ((d l : ℤ) : ℝ) ^ 2) (fun _ _ => sq_nonneg _)
      (Finset.mem_univ l)
  exact abs_le.2 ⟨by nlinarith, by nlinarith⟩

/-- The momentum has the size `κ/k`. -/
theorem dirMom_sq_sum (k : ℕ) {d : Fin 3 → ℤ} (hd : ∑ l, ((d l : ℤ) : ℝ) ^ 2 = 9) :
    ∑ l, dirMom k d l ^ 2 = (fastK / k) ^ 2 := by
  simp only [dirMom_eq, mul_pow, div_pow]
  rw [← Finset.sum_mul, ← Finset.sum_div, hd]
  ring

theorem abs_dirMom_le {k : ℕ} (hk : 1 ≤ k) {d : Fin 3 → ℤ}
    (hd : ∑ l, ((d l : ℤ) : ℝ) ^ 2 = 9) (l : Fin 3) : |dirMom k d l| ≤ fastK / k := by
  have hk1 : (1 : ℝ) ≤ k := by exact_mod_cast hk
  have hK : 0 ≤ fastK / k := div_nonneg fastK_pos.le (by linarith)
  have h := dir_abs_le hd l
  rw [dirMom_eq, abs_mul, abs_div, abs_of_nonneg hK, abs_of_pos (by norm_num : (0 : ℝ) < 3)]
  nlinarith

/-- **The sum of the squared sines of the momentum.** -/
def dirSinSq (k : ℕ) (d : Fin 3 → ℤ) : ℝ := ∑ l, Real.sin (dirMom k d l) ^ 2

theorem latticeED_dirMom_sq (k : ℕ) (d : Fin 3 → ℤ) (μ : ℝ) :
    latticeED 2 μ (dirMom k d) ^ 2 = μ ^ 2 + 16 * dirSinSq k d := by
  rw [latticeED_sq, dirSinSq, Finset.mul_sum]
  congr 1
  exact Finset.sum_congr rfl fun l _ => by ring

/-- For `|x| ≤ K ≤ 1`: `x² (1 − K²/2) ≤ sin² x ≤ x²`. -/
theorem sin_sq_bounds {x K : ℝ} (hx : |x| ≤ K) (hK1 : K ≤ 1) :
    Real.sin x ^ 2 ≤ x ^ 2 ∧ x ^ 2 * (1 - K ^ 2 / 2) ≤ Real.sin x ^ 2 := by
  have key : ∀ y : ℝ, 0 ≤ y → y ≤ K →
      Real.sin y ^ 2 ≤ y ^ 2 ∧ y ^ 2 * (1 - K ^ 2 / 2) ≤ Real.sin y ^ 2 := by
    intro y y0 yK
    have h1 : Real.sin y ≤ y := Real.sin_le y0
    have h2 : 0 ≤ Real.sin y := Real.sin_nonneg_of_nonneg_of_le_pi y0 (by
      have := Real.pi_gt_three
      linarith)
    refine ⟨by nlinarith, ?_⟩
    rcases y0.eq_or_lt with h0 | hpos
    · rw [← h0]
      simp
    · have h3 : y - y ^ 3 / 6 < Real.sin y := Real.sin_gt_sub_cube hpos
      have h7 : y * (1 - y ^ 2 / 4) ≤ Real.sin y := by nlinarith
      have h8 : 0 ≤ y * (1 - y ^ 2 / 4) := mul_nonneg y0 (by nlinarith)
      have h9 := mul_self_le_mul_self h8 h7
      have h10 : y ^ 2 ≤ K ^ 2 := by nlinarith
      nlinarith [sq_nonneg (y ^ 2), sq_nonneg y]
  have h := key |x| (abs_nonneg x) hx
  have e1 : Real.sin |x| ^ 2 = Real.sin x ^ 2 := by
    rcases abs_cases x with ⟨h1, -⟩ | ⟨h1, -⟩
    · rw [h1]
    · rw [h1, Real.sin_neg, neg_sq]
  rwa [e1, sq_abs] at h

/-- The squared sines are between `K² (1 − K²/2)` and `K²`, `K = κ/k`. -/
theorem dirSinSq_bounds {k : ℕ} (hk : 1 ≤ k) {d : Fin 3 → ℤ}
    (hd : ∑ l, ((d l : ℤ) : ℝ) ^ 2 = 9) :
    dirSinSq k d ≤ (fastK / k) ^ 2
      ∧ (fastK / k) ^ 2 * (1 - (fastK / k) ^ 2 / 2) ≤ dirSinSq k d := by
  have hk1 : (1 : ℝ) ≤ k := by exact_mod_cast hk
  have hk0 : (0 : ℝ) < k := by linarith
  have hκ := fastK_pos
  obtain ⟨-, hκ2⟩ := fastK_sq_bounds
  have hK : 0 < fastK / k := div_pos hκ hk0
  have hK2 : (fastK / k) ^ 2 ≤ 83 / 10 ^ 9 := by
    rw [div_pow]
    exact (div_le_self (sq_nonneg _) (by nlinarith)).trans hκ2
  have hK1 : fastK / k ≤ 1 := by nlinarith
  have hb := fun l => sin_sq_bounds (abs_dirMom_le hk hd l) hK1
  constructor
  · rw [dirSinSq, ← dirMom_sq_sum k hd]
    exact Finset.sum_le_sum fun l _ => (hb l).1
  · have e := dirMom_sq_sum k hd
    calc (fastK / k) ^ 2 * (1 - (fastK / k) ^ 2 / 2)
        = (∑ l, dirMom k d l ^ 2) * (1 - (fastK / k) ^ 2 / 2) := by rw [e]
      _ = ∑ l, dirMom k d l ^ 2 * (1 - (fastK / k) ^ 2 / 2) := Finset.sum_mul _ _ _
      _ ≤ dirSinSq k d := Finset.sum_le_sum fun l _ => (hb l).2

set_option maxHeartbeats 800000 in
/-- ★★ **The rate of a clock that moves along `d/3`**: for `0 < Δ ≤ μ₀/(10⁹ k)` the splitting of
the levels of rest energies `μ₀ = π/(2048 k)` and `μ₀ + Δ` at the momentum `dirMom k d` is
between `(4/5) Δ` and `(4/5 + 10⁻⁶/k) Δ`, whatever the direction. -/
theorem dirRate_mem {k : ℕ} (hk : 1 ≤ k) {dv : Fin 3 → ℤ}
    (hdv : ∑ l, ((dv l : ℤ) : ℝ) ^ 2 = 9) {Δ : ℝ} (hΔ0 : 0 < Δ)
    (hΔ : Δ ≤ famMovMu k / (10 ^ 9 * k)) :
    4 / 5 * Δ ≤ latticeED 2 (famMovMu k + Δ) (dirMom k dv) - latticeED 2 (famMovMu k) (dirMom k dv)
      ∧ latticeED 2 (famMovMu k + Δ) (dirMom k dv) - latticeED 2 (famMovMu k) (dirMom k dv)
        ≤ (4 / 5 + 1 / (10 ^ 6 * k)) * Δ := by
  have hk1 : (1 : ℝ) ≤ k := by exact_mod_cast hk
  have hk0 : (0 : ℝ) < k := by linarith
  have hκ := fastK_pos
  obtain ⟨-, hκ2⟩ := fastK_sq_bounds
  have hμ := famMovMu_pos hk
  have hE0μ : famMovMu k ≤ latticeED 2 (famMovMu k) (dirMom k dv) := le_dispE _ _
  have hE1μ : famMovMu k + Δ ≤ latticeED 2 (famMovMu k + Δ) (dirMom k dv) := le_dispE _ _
  have hE0 : 0 < latticeED 2 (famMovMu k) (dirMom k dv) := lt_of_lt_of_le hμ hE0μ
  have hE1 : 0 < latticeED 2 (famMovMu k + Δ) (dirMom k dv) := by linarith
  have hsq0 := latticeED_dirMom_sq k dv (famMovMu k)
  have hsq1 := latticeED_dirMom_sq k dv (famMovMu k + Δ)
  obtain ⟨hS1, hS2⟩ := dirSinSq_bounds hk hdv
  obtain ⟨hlo, hhi⟩ := levelClockRateD_mem hμ (by linarith : famMovMu k ≤ famMovMu k + Δ) 2
    (dirMom k dv)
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
  generalize hSdef : dirSinSq k dv = S at hsq0 hsq1 hS1 hS2
  generalize hddef : 1 / (10 ^ 6 * (k : ℝ)) = d at hd0 hd1 hK2d hΔd ⊢
  constructor
  · -- `μ₀/E⁰ ≥ 4/5`
    refine le_trans ?_ hlo
    rw [mul_comm]
    refine mul_le_mul_of_nonneg_left ?_ hΔ0.le
    rw [le_div_iff₀ hE0]
    have h4 : (4 / 5 * latticeED 2 (famMovMu k) (dirMom k dv)) ^ 2 ≤ famMovMu k ^ 2 := by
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
        ≤ ((4 / 5 + d) * latticeED 2 (famMovMu k + Δ) (dirMom k dv)) ^ 2 := by
      rw [mul_pow, hsq1]
      nlinarith [t1, t2, t3, t4]
    exact (le_abs_self _).trans (abs_le_of_sq_le_sq h4 (by positivity))

/-- ★★ **The velocity of a clock that moves along `d/3` is `(4/5) d`**, `12/5` along `d/3`,
within `3/(10⁷ k)` on each axis. -/
theorem dir_vel_sub_le {k : ℕ} (hk : 1 ≤ k) {d : Fin 3 → ℤ}
    (hd : ∑ l, ((d l : ℤ) : ℝ) ^ 2 = 9) (i : Fin 3) :
    |groupVelD 2 (famMovMu k) (dirMom k d) i - 4 / 5 * (d i : ℝ)| ≤ 3 / (10 ^ 7 * k) := by
  have hk1 : (1 : ℝ) ≤ k := by exact_mod_cast hk
  have hk0 : (0 : ℝ) < k := by linarith
  have hK := fastK_pos
  obtain ⟨-, hK2⟩ := fastK_sq_bounds
  have hKk : 0 < fastK / k := div_pos hK hk0
  have hKk2 : (fastK / k) ^ 2 ≤ 83 / 10 ^ 9 := by
    rw [div_pow]
    exact (div_le_self (sq_nonneg _) (by nlinarith)).trans hK2
  have hpi := abs_dirMom_le hk hd i
  have habs : ∀ l, |dirMom k d l| ≤ 1 / 2 := fun l =>
    (abs_dirMom_le hk hd l).trans (by nlinarith)
  have h := abs_groupVelD_sub_cont_le (J := 2) (famMovMu_pos hk) (dirMom k d) habs i
  rw [dirMom_sq_sum k hd, famMovMu_eq] at h
  have hsq : Real.sqrt ((16 * (fastK / k) / 3) ^ 2 + 4 * 2 ^ 2 * (fastK / k) ^ 2)
      = 20 * (fastK / k) / 3 := by
    rw [show (16 * (fastK / k) / 3) ^ 2 + 4 * 2 ^ 2 * (fastK / k) ^ 2
        = (20 * (fastK / k) / 3) ^ 2 by ring]
    exact Real.sqrt_sq (by positivity)
  have e1 : 4 * (2 : ℝ) ^ 2 * dirMom k d i / (20 * (fastK / k) / 3) = 4 / 5 * (d i : ℝ) := by
    rw [dirMom_eq]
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

/-- The velocity along `−d/3` is `−(4/5) d`. -/
theorem dir_vel_neg_sub_le {k : ℕ} (hk : 1 ≤ k) {d : Fin 3 → ℤ}
    (hd : ∑ l, ((d l : ℤ) : ℝ) ^ 2 = 9) (i : Fin 3) :
    |groupVelD 2 (famMovMu k) (dirMom k (-d)) i - -(4 / 5) * (d i : ℝ)| ≤ 3 / (10 ^ 7 * k) := by
  have h := dir_vel_sub_le hk (sq_sum_neg hd) i
  simp only [Pi.neg_apply, Int.cast_neg] at h
  rwa [show (4 : ℝ) / 5 * -(d i : ℝ) = -(4 / 5) * (d i : ℝ) by ring] at h

theorem six_le_151 {k : ℕ} (hk : 1 ≤ k) : 2 * (3 / (10 ^ 7 * (k : ℝ))) ≤ 151 / (10 ^ 7 * k) := by
  have hk1 : (1 : ℝ) ≤ k := by exact_mod_cast hk
  have e : 2 * (3 / (10 ^ 7 * (k : ℝ))) = 6 / (10 ^ 7 * k) := by ring
  rw [e]
  exact div_le_div_of_nonneg_right (by norm_num) (by positivity)

section Rel

variable {k : ℕ} (hk : 1 ≤ k) {d : Fin 3 → ℤ} (hd : ∑ l, ((d l : ℤ) : ℝ) ^ 2 = 9)
include hk hd

/-- The resting clock gains on the moving clock at `−(4/5) d`. -/
theorem rest_dir_rel_le (i : Fin 3) :
    |groupVelD 2 (famMovMu k) (0 : Fin 3 → ℝ) i - groupVelD 2 (famMovMu k) (dirMom k d) i
      - -(4 / 5) * (d i : ℝ)| ≤ 151 / (10 ^ 7 * k) := by
  have h := abs_le.1 (dir_vel_sub_le hk hd i)
  have h3 := six_le_151 hk
  have h0 : (0 : ℝ) ≤ 3 / (10 ^ 7 * (k : ℝ)) := by positivity
  rw [groupVelD_zero_mom, abs_le]
  constructor <;> linarith [h.1, h.2]

/-- The moving clock gains on the resting clock at `(4/5) d`. -/
theorem dir_rest_rel_le (i : Fin 3) :
    |groupVelD 2 (famMovMu k) (dirMom k d) i - groupVelD 2 (famMovMu k) (0 : Fin 3 → ℝ) i
      - 4 / 5 * (d i : ℝ)| ≤ 151 / (10 ^ 7 * k) := by
  have h := abs_le.1 (dir_vel_sub_le hk hd i)
  have h3 := six_le_151 hk
  have h0 : (0 : ℝ) ≤ 3 / (10 ^ 7 * (k : ℝ)) := by positivity
  rw [groupVelD_zero_mom, abs_le]
  constructor <;> linarith [h.1, h.2]

/-- The returning clock gains on the moving clock at `−(8/5) d`. -/
theorem dirBack_dir_rel_le (i : Fin 3) :
    |groupVelD 2 (famMovMu k) (dirMom k (-d)) i - groupVelD 2 (famMovMu k) (dirMom k d) i
      - -(8 / 5) * (d i : ℝ)| ≤ 151 / (10 ^ 7 * k) := by
  have h := abs_le.1 (dir_vel_sub_le hk hd i)
  have h' := abs_le.1 (dir_vel_neg_sub_le hk hd i)
  have h3 := six_le_151 hk
  rw [abs_le]
  constructor <;> linarith [h.1, h.2, h'.1, h'.2]

/-- The moving clock gains on the returning clock at `(8/5) d`. -/
theorem dir_dirBack_rel_le (i : Fin 3) :
    |groupVelD 2 (famMovMu k) (dirMom k d) i - groupVelD 2 (famMovMu k) (dirMom k (-d)) i
      - 8 / 5 * (d i : ℝ)| ≤ 151 / (10 ^ 7 * k) := by
  have h := abs_le.1 (dir_vel_sub_le hk hd i)
  have h' := abs_le.1 (dir_vel_neg_sub_le hk hd i)
  have h3 := six_le_151 hk
  rw [abs_le]
  constructor <;> linarith [h.1, h.2, h'.1, h'.2]

/-- The resting clock gains on the returning clock at `(4/5) d`. -/
theorem rest_dirBack_rel_le (i : Fin 3) :
    |groupVelD 2 (famMovMu k) (0 : Fin 3 → ℝ) i - groupVelD 2 (famMovMu k) (dirMom k (-d)) i
      - 4 / 5 * (d i : ℝ)| ≤ 151 / (10 ^ 7 * k) := by
  have h' := abs_le.1 (dir_vel_neg_sub_le hk hd i)
  have h3 := six_le_151 hk
  have h0 : (0 : ℝ) ≤ 3 / (10 ^ 7 * (k : ℝ)) := by positivity
  rw [groupVelD_zero_mom, abs_le]
  constructor <;> linarith [h'.1, h'.2]

/-- The returning clock gains on the resting clock at `−(4/5) d`. -/
theorem dirBack_rest_rel_le (i : Fin 3) :
    |groupVelD 2 (famMovMu k) (dirMom k (-d)) i - groupVelD 2 (famMovMu k) (0 : Fin 3 → ℝ) i
      - -(4 / 5) * (d i : ℝ)| ≤ 151 / (10 ^ 7 * k) := by
  have h' := abs_le.1 (dir_vel_neg_sub_le hk hd i)
  have h3 := six_le_151 hk
  have h0 : (0 : ℝ) ≤ 3 / (10 ^ 7 * (k : ℝ)) := by positivity
  rw [groupVelD_zero_mom, abs_le]
  constructor <;> linarith [h'.1, h'.2]

end Rel

/-! ### The bounds -/

theorem famMovB_dir_p : famMovB 1000 580 4600 + (1 - 4 / 5) * (1000 / 580) ≤ 9 := by
  have hπ := Real.pi_lt_d2
  unfold famMovB
  norm_num
  linarith

theorem famMovB_dir_q : famMovB 3560 4000 35000 ≤ 6 := by
  have hπ := Real.pi_lt_d2
  unfold famMovB
  norm_num
  linarith

theorem famMovB_dir_s : famMovB 6120 3400 32500 + (1 - 4 / 5) * (6120 / 3400) ≤ 10 := by
  have hπ := Real.pi_lt_d2
  unfold famMovB
  norm_num
  linarith

section Counts

variable {L : ℕ} [NeZero L] {a b : ℕ}

set_option maxHeartbeats 800000 in
/-- ★★★ **The moving clock's count up to the event `p`**, for clocks that move
along `d/3`: at any reading time within `1000 Q k/(4600 k)` of `1000 Q k` the pointer has a tick count whose product with
the rest tick is within `9 Q` of `(4 / 5) · 1000 Q k`. -/
theorem torus_dir_passes_rest {Q k : ℕ} (hk : 1 ≤ k) (hQ : 10 ^ 40 * k ^ 8 ≤ Q)
    (hL : L = 65536 * Q * k) {d : Fin 3 → ℤ} (hd : ∑ l, ((d l : ℤ) : ℝ) ^ 2 = 9) {i₀ : Fin 3}
    (hi₀ : 2 ≤ |((d i₀ : ℤ) : ℝ)|)
    (e₁ : ((Fin 3 → ZMod L) × (Fin 2 × Fin 2)) × Fin 2 ≃ Fin (a + 1))
    (e₂ : ((Fin 3 → ZMod L) × (Fin 2 × Fin 2)) × Fin 2 ≃ Fin (b + 1)) {t : ℝ}
    (ht1 : 1000 * (Q : ℝ) * k - 1000 * Q * k / (4600 * k) ≤ t)
    (ht2 : t ≤ 1000 * (Q : ℝ) * k + 1000 * Q * k / (4600 * k)) :
    ∃ N : ℕ, IsMeetCount hk hQ hL e₁ e₂ 0 (dirLo Q d) (fun l => -800 * d l) t N
      ∧ |(N : ℝ) * (2 * Real.pi / (16 / (Q : ℝ))) - 4 / 5 * (1000 * (Q : ℝ) * k)|
          ≤ (9 : ℝ) * Q := by
  have hQ0 : (0 : ℝ) ≤ Q := Nat.cast_nonneg _
  have hQ1 : 1 ≤ Q := by
    have : 1 ≤ 10 ^ 40 * k ^ 8 := Nat.one_le_iff_ne_zero.2 (by positivity)
    omega
  have hc3 : ∀ l, |((((fun l => -800 * d l) : Fin 3 → ℤ) l : ℤ) : ℝ)| ≤ 2400 := fun l => by
    have h := dir_abs_le hd l
    push_cast
    rw [abs_mul]
    norm_num
    linarith
  have hc2 : 1600 ≤ |((((fun l => -800 * d l) : Fin 3 → ℤ) i₀ : ℤ) : ℝ)| := by
    push_cast
    rw [abs_mul]
    norm_num
    linarith
  obtain ⟨N, hN, hb⟩ := torus_family_meeting_count (τ := 1000) (D := 580) (W := 4600)
    hk hQ hL e₁ e₂ 0 (dirLo Q d) 0 (dirMom k d)
    (fun l => by simp) (fun l => dirMom_eq_angle hk hQ1 hL d l)
    (4 / 5) le_rfl (by norm_num)
    (fun h1 h2 => dirRate_mem hk hd h1 h2) (fun i => -(4 / 5) * (d i : ℝ))
    (rest_dir_rel_le hk hd) (fun l => -800 * d l) (by norm_num) (by norm_num)
    (fun l => by push_cast; ring)
    (fun l => by
      have h2 := div_le_div_of_nonneg_right (hc3 l) (by norm_num : (0 : ℝ) ≤ 4600)
      push_cast at h2 ⊢
      linarith)
    i₀ ((hc3 i₀).trans (by norm_num)) (by norm_num) (by norm_num) (by norm_num)
    (by
      have h2 := div_le_div_of_nonneg_right hc2 (by norm_num : (0 : ℝ) ≤ 580)
      push_cast at h2 ⊢
      linarith)
    (by have := ht1; push_cast at this ⊢; exact this)
    (by have := ht2; push_cast at this ⊢; exact this)
  refine ⟨N, hN, ?_⟩
  have hB := mul_le_mul_of_nonneg_left famMovB_dir_p hQ0
  have h0 : (0 : ℝ) ≤ (1 - 4 / 5) * (1000 / 580) := by norm_num
  rw [sub_self, zero_mul, add_zero] at hb
  push_cast at hb
  nlinarith

set_option maxHeartbeats 800000 in
/-- ★★★ **The resting clock's count up to the event `p`**, for clocks that move
along `d/3`: at any reading time within `1000 Q k/(4600 k)` of `1000 Q k` the pointer has a tick count whose product with
the rest tick is within `9 Q` of `(1) · 1000 Q k`. -/
theorem torus_rest_passed_by_dir {Q k : ℕ} (hk : 1 ≤ k) (hQ : 10 ^ 40 * k ^ 8 ≤ Q)
    (hL : L = 65536 * Q * k) {d : Fin 3 → ℤ} (hd : ∑ l, ((d l : ℤ) : ℝ) ^ 2 = 9) {i₀ : Fin 3}
    (hi₀ : 2 ≤ |((d i₀ : ℤ) : ℝ)|)
    (e₁ : ((Fin 3 → ZMod L) × (Fin 2 × Fin 2)) × Fin 2 ≃ Fin (a + 1))
    (e₂ : ((Fin 3 → ZMod L) × (Fin 2 × Fin 2)) × Fin 2 ≃ Fin (b + 1)) {t : ℝ}
    (ht1 : 1000 * (Q : ℝ) * k - 1000 * Q * k / (4600 * k) ≤ t)
    (ht2 : t ≤ 1000 * (Q : ℝ) * k + 1000 * Q * k / (4600 * k)) :
    ∃ N : ℕ, IsMeetCount hk hQ hL e₁ e₂ (dirLo Q d) 0 (fun l => 800 * d l) t N
      ∧ |(N : ℝ) * (2 * Real.pi / (16 / (Q : ℝ))) - 1 * (1000 * (Q : ℝ) * k)|
          ≤ (9 : ℝ) * Q := by
  have hQ0 : (0 : ℝ) ≤ Q := Nat.cast_nonneg _
  have hQ1 : 1 ≤ Q := by
    have : 1 ≤ 10 ^ 40 * k ^ 8 := Nat.one_le_iff_ne_zero.2 (by positivity)
    omega
  have hc3 : ∀ l, |((((fun l => 800 * d l) : Fin 3 → ℤ) l : ℤ) : ℝ)| ≤ 2400 := fun l => by
    have h := dir_abs_le hd l
    push_cast
    rw [abs_mul]
    norm_num
    linarith
  have hc2 : 1600 ≤ |((((fun l => 800 * d l) : Fin 3 → ℤ) i₀ : ℤ) : ℝ)| := by
    push_cast
    rw [abs_mul]
    norm_num
    linarith
  obtain ⟨N, hN, hb⟩ := torus_family_meeting_count (τ := 1000) (D := 580) (W := 4600)
    hk hQ hL e₁ e₂ (dirLo Q d) 0 (dirMom k d) 0
    (fun l => dirMom_eq_angle hk hQ1 hL d l) (fun l => by simp)
    1 (by norm_num) le_rfl
    (fun h1 _ => restRate_mem hk h1) (fun i => 4 / 5 * (d i : ℝ))
    (dir_rest_rel_le hk hd) (fun l => 800 * d l) (by norm_num) (by norm_num)
    (fun l => by push_cast; ring)
    (fun l => by
      have h2 := div_le_div_of_nonneg_right (hc3 l) (by norm_num : (0 : ℝ) ≤ 4600)
      push_cast at h2 ⊢
      linarith)
    i₀ ((hc3 i₀).trans (by norm_num)) (by norm_num) (by norm_num) (by norm_num)
    (by
      have h2 := div_le_div_of_nonneg_right hc2 (by norm_num : (0 : ℝ) ≤ 580)
      push_cast at h2 ⊢
      linarith)
    (by have := ht1; push_cast at this ⊢; exact this)
    (by have := ht2; push_cast at this ⊢; exact this)
  refine ⟨N, hN, ?_⟩
  have hB := mul_le_mul_of_nonneg_left famMovB_dir_p hQ0
  push_cast at hb
  rw [one_mul] at hb ⊢
  linarith

set_option maxHeartbeats 800000 in
/-- ★★★ **The moving clock's count up to the event `q`**, for clocks that move
along `d/3`: at any reading time within `3560 Q k/(35000 k)` of `3560 Q k` the pointer has a tick count whose product with
the rest tick is within `6 Q` of `(4 / 5) · 3560 Q k`. -/
theorem torus_dirBack_meets_dir {Q k : ℕ} (hk : 1 ≤ k) (hQ : 10 ^ 40 * k ^ 8 ≤ Q)
    (hL : L = 65536 * Q * k) {d : Fin 3 → ℤ} (hd : ∑ l, ((d l : ℤ) : ℝ) ^ 2 = 9) {i₀ : Fin 3}
    (hi₀ : 2 ≤ |((d i₀ : ℤ) : ℝ)|)
    (e₁ : ((Fin 3 → ZMod L) × (Fin 2 × Fin 2)) × Fin 2 ≃ Fin (a + 1))
    (e₂ : ((Fin 3 → ZMod L) × (Fin 2 × Fin 2)) × Fin 2 ≃ Fin (b + 1)) {t : ℝ}
    (ht1 : 3560 * (Q : ℝ) * k - 3560 * Q * k / (35000 * k) ≤ t)
    (ht2 : t ≤ 3560 * (Q : ℝ) * k + 3560 * Q * k / (35000 * k)) :
    ∃ N : ℕ, IsMeetCount hk hQ hL e₁ e₂ (dirLo Q (-d)) (dirLo Q d) (fun l => -5696 * d l) t N
      ∧ |(N : ℝ) * (2 * Real.pi / (16 / (Q : ℝ))) - 4 / 5 * (3560 * (Q : ℝ) * k)|
          ≤ (6 : ℝ) * Q := by
  have hQ0 : (0 : ℝ) ≤ Q := Nat.cast_nonneg _
  have hQ1 : 1 ≤ Q := by
    have : 1 ≤ 10 ^ 40 * k ^ 8 := Nat.one_le_iff_ne_zero.2 (by positivity)
    omega
  have hc3 : ∀ l, |((((fun l => -5696 * d l) : Fin 3 → ℤ) l : ℤ) : ℝ)| ≤ 17088 := fun l => by
    have h := dir_abs_le hd l
    push_cast
    rw [abs_mul]
    norm_num
    linarith
  have hc2 : 11392 ≤ |((((fun l => -5696 * d l) : Fin 3 → ℤ) i₀ : ℤ) : ℝ)| := by
    push_cast
    rw [abs_mul]
    norm_num
    linarith
  obtain ⟨N, hN, hb⟩ := torus_family_meeting_count (τ := 3560) (D := 4000) (W := 35000)
    hk hQ hL e₁ e₂ (dirLo Q (-d)) (dirLo Q d) (dirMom k (-d)) (dirMom k d)
    (fun l => dirMom_eq_angle hk hQ1 hL (-d) l) (fun l => dirMom_eq_angle hk hQ1 hL d l)
    (4 / 5) le_rfl (by norm_num)
    (fun h1 h2 => dirRate_mem hk hd h1 h2) (fun i => -(8 / 5) * (d i : ℝ))
    (dirBack_dir_rel_le hk hd) (fun l => -5696 * d l) (by norm_num) (by norm_num)
    (fun l => by push_cast; ring)
    (fun l => by
      have h2 := div_le_div_of_nonneg_right (hc3 l) (by norm_num : (0 : ℝ) ≤ 35000)
      push_cast at h2 ⊢
      linarith)
    i₀ ((hc3 i₀).trans (by norm_num)) (by norm_num) (by norm_num) (by norm_num)
    (by
      have h2 := div_le_div_of_nonneg_right hc2 (by norm_num : (0 : ℝ) ≤ 4000)
      push_cast at h2 ⊢
      linarith)
    (by have := ht1; push_cast at this ⊢; exact this)
    (by have := ht2; push_cast at this ⊢; exact this)
  refine ⟨N, hN, ?_⟩
  have hB := mul_le_mul_of_nonneg_left famMovB_dir_q hQ0
  rw [sub_self, zero_mul, add_zero] at hb
  push_cast at hb
  linarith

set_option maxHeartbeats 800000 in
/-- ★★★ **The returning clock's count up to the event `q`**, for clocks that move
along `d/3`: at any reading time within `3560 Q k/(35000 k)` of `3560 Q k` the pointer has a tick count whose product with
the rest tick is within `6 Q` of `(4 / 5) · 3560 Q k`. -/
theorem torus_dir_meets_dirBack {Q k : ℕ} (hk : 1 ≤ k) (hQ : 10 ^ 40 * k ^ 8 ≤ Q)
    (hL : L = 65536 * Q * k) {d : Fin 3 → ℤ} (hd : ∑ l, ((d l : ℤ) : ℝ) ^ 2 = 9) {i₀ : Fin 3}
    (hi₀ : 2 ≤ |((d i₀ : ℤ) : ℝ)|)
    (e₁ : ((Fin 3 → ZMod L) × (Fin 2 × Fin 2)) × Fin 2 ≃ Fin (a + 1))
    (e₂ : ((Fin 3 → ZMod L) × (Fin 2 × Fin 2)) × Fin 2 ≃ Fin (b + 1)) {t : ℝ}
    (ht1 : 3560 * (Q : ℝ) * k - 3560 * Q * k / (35000 * k) ≤ t)
    (ht2 : t ≤ 3560 * (Q : ℝ) * k + 3560 * Q * k / (35000 * k)) :
    ∃ N : ℕ, IsMeetCount hk hQ hL e₁ e₂ (dirLo Q d) (dirLo Q (-d)) (fun l => 5696 * d l) t N
      ∧ |(N : ℝ) * (2 * Real.pi / (16 / (Q : ℝ))) - 4 / 5 * (3560 * (Q : ℝ) * k)|
          ≤ (6 : ℝ) * Q := by
  have hQ0 : (0 : ℝ) ≤ Q := Nat.cast_nonneg _
  have hQ1 : 1 ≤ Q := by
    have : 1 ≤ 10 ^ 40 * k ^ 8 := Nat.one_le_iff_ne_zero.2 (by positivity)
    omega
  have hc3 : ∀ l, |((((fun l => 5696 * d l) : Fin 3 → ℤ) l : ℤ) : ℝ)| ≤ 17088 := fun l => by
    have h := dir_abs_le hd l
    push_cast
    rw [abs_mul]
    norm_num
    linarith
  have hc2 : 11392 ≤ |((((fun l => 5696 * d l) : Fin 3 → ℤ) i₀ : ℤ) : ℝ)| := by
    push_cast
    rw [abs_mul]
    norm_num
    linarith
  obtain ⟨N, hN, hb⟩ := torus_family_meeting_count (τ := 3560) (D := 4000) (W := 35000)
    hk hQ hL e₁ e₂ (dirLo Q d) (dirLo Q (-d)) (dirMom k d) (dirMom k (-d))
    (fun l => dirMom_eq_angle hk hQ1 hL d l) (fun l => dirMom_eq_angle hk hQ1 hL (-d) l)
    (4 / 5) le_rfl (by norm_num)
    (fun h1 h2 => dirRate_mem hk (sq_sum_neg hd) h1 h2) (fun i => 8 / 5 * (d i : ℝ))
    (dir_dirBack_rel_le hk hd) (fun l => 5696 * d l) (by norm_num) (by norm_num)
    (fun l => by push_cast; ring)
    (fun l => by
      have h2 := div_le_div_of_nonneg_right (hc3 l) (by norm_num : (0 : ℝ) ≤ 35000)
      push_cast at h2 ⊢
      linarith)
    i₀ ((hc3 i₀).trans (by norm_num)) (by norm_num) (by norm_num) (by norm_num)
    (by
      have h2 := div_le_div_of_nonneg_right hc2 (by norm_num : (0 : ℝ) ≤ 4000)
      push_cast at h2 ⊢
      linarith)
    (by have := ht1; push_cast at this ⊢; exact this)
    (by have := ht2; push_cast at this ⊢; exact this)
  refine ⟨N, hN, ?_⟩
  have hB := mul_le_mul_of_nonneg_left famMovB_dir_q hQ0
  rw [sub_self, zero_mul, add_zero] at hb
  push_cast at hb
  linarith

set_option maxHeartbeats 800000 in
/-- ★★★ **The returning clock's count up to the event `s`**, for clocks that move
along `d/3`: at any reading time within `6120 Q k/(32500 k)` of `6120 Q k` the pointer has a tick count whose product with
the rest tick is within `10 Q` of `(4 / 5) · 6120 Q k`. -/
theorem torus_dirBack_passes_rest {Q k : ℕ} (hk : 1 ≤ k) (hQ : 10 ^ 40 * k ^ 8 ≤ Q)
    (hL : L = 65536 * Q * k) {d : Fin 3 → ℤ} (hd : ∑ l, ((d l : ℤ) : ℝ) ^ 2 = 9) {i₀ : Fin 3}
    (hi₀ : 2 ≤ |((d i₀ : ℤ) : ℝ)|)
    (e₁ : ((Fin 3 → ZMod L) × (Fin 2 × Fin 2)) × Fin 2 ≃ Fin (a + 1))
    (e₂ : ((Fin 3 → ZMod L) × (Fin 2 × Fin 2)) × Fin 2 ≃ Fin (b + 1)) {t : ℝ}
    (ht1 : 6120 * (Q : ℝ) * k - 6120 * Q * k / (32500 * k) ≤ t)
    (ht2 : t ≤ 6120 * (Q : ℝ) * k + 6120 * Q * k / (32500 * k)) :
    ∃ N : ℕ, IsMeetCount hk hQ hL e₁ e₂ 0 (dirLo Q (-d)) (fun l => 4896 * d l) t N
      ∧ |(N : ℝ) * (2 * Real.pi / (16 / (Q : ℝ))) - 4 / 5 * (6120 * (Q : ℝ) * k)|
          ≤ (10 : ℝ) * Q := by
  have hQ0 : (0 : ℝ) ≤ Q := Nat.cast_nonneg _
  have hQ1 : 1 ≤ Q := by
    have : 1 ≤ 10 ^ 40 * k ^ 8 := Nat.one_le_iff_ne_zero.2 (by positivity)
    omega
  have hc3 : ∀ l, |((((fun l => 4896 * d l) : Fin 3 → ℤ) l : ℤ) : ℝ)| ≤ 14688 := fun l => by
    have h := dir_abs_le hd l
    push_cast
    rw [abs_mul]
    norm_num
    linarith
  have hc2 : 9792 ≤ |((((fun l => 4896 * d l) : Fin 3 → ℤ) i₀ : ℤ) : ℝ)| := by
    push_cast
    rw [abs_mul]
    norm_num
    linarith
  obtain ⟨N, hN, hb⟩ := torus_family_meeting_count (τ := 6120) (D := 3400) (W := 32500)
    hk hQ hL e₁ e₂ 0 (dirLo Q (-d)) 0 (dirMom k (-d))
    (fun l => by simp) (fun l => dirMom_eq_angle hk hQ1 hL (-d) l)
    (4 / 5) le_rfl (by norm_num)
    (fun h1 h2 => dirRate_mem hk (sq_sum_neg hd) h1 h2) (fun i => 4 / 5 * (d i : ℝ))
    (rest_dirBack_rel_le hk hd) (fun l => 4896 * d l) (by norm_num) (by norm_num)
    (fun l => by push_cast; ring)
    (fun l => by
      have h2 := div_le_div_of_nonneg_right (hc3 l) (by norm_num : (0 : ℝ) ≤ 32500)
      push_cast at h2 ⊢
      linarith)
    i₀ ((hc3 i₀).trans (by norm_num)) (by norm_num) (by norm_num) (by norm_num)
    (by
      have h2 := div_le_div_of_nonneg_right hc2 (by norm_num : (0 : ℝ) ≤ 3400)
      push_cast at h2 ⊢
      linarith)
    (by have := ht1; push_cast at this ⊢; exact this)
    (by have := ht2; push_cast at this ⊢; exact this)
  refine ⟨N, hN, ?_⟩
  have hB := mul_le_mul_of_nonneg_left famMovB_dir_s hQ0
  have h0 : (0 : ℝ) ≤ (1 - 4 / 5) * (6120 / 3400) := by norm_num
  rw [sub_self, zero_mul, add_zero] at hb
  push_cast at hb
  nlinarith

set_option maxHeartbeats 800000 in
/-- ★★★ **The resting clock's count up to the event `s`**, for clocks that move
along `d/3`: at any reading time within `6120 Q k/(32500 k)` of `6120 Q k` the pointer has a tick count whose product with
the rest tick is within `10 Q` of `(1) · 6120 Q k`. -/
theorem torus_rest_passed_by_dirBack {Q k : ℕ} (hk : 1 ≤ k) (hQ : 10 ^ 40 * k ^ 8 ≤ Q)
    (hL : L = 65536 * Q * k) {d : Fin 3 → ℤ} (hd : ∑ l, ((d l : ℤ) : ℝ) ^ 2 = 9) {i₀ : Fin 3}
    (hi₀ : 2 ≤ |((d i₀ : ℤ) : ℝ)|)
    (e₁ : ((Fin 3 → ZMod L) × (Fin 2 × Fin 2)) × Fin 2 ≃ Fin (a + 1))
    (e₂ : ((Fin 3 → ZMod L) × (Fin 2 × Fin 2)) × Fin 2 ≃ Fin (b + 1)) {t : ℝ}
    (ht1 : 6120 * (Q : ℝ) * k - 6120 * Q * k / (32500 * k) ≤ t)
    (ht2 : t ≤ 6120 * (Q : ℝ) * k + 6120 * Q * k / (32500 * k)) :
    ∃ N : ℕ, IsMeetCount hk hQ hL e₁ e₂ (dirLo Q (-d)) 0 (fun l => -4896 * d l) t N
      ∧ |(N : ℝ) * (2 * Real.pi / (16 / (Q : ℝ))) - 1 * (6120 * (Q : ℝ) * k)|
          ≤ (10 : ℝ) * Q := by
  have hQ0 : (0 : ℝ) ≤ Q := Nat.cast_nonneg _
  have hQ1 : 1 ≤ Q := by
    have : 1 ≤ 10 ^ 40 * k ^ 8 := Nat.one_le_iff_ne_zero.2 (by positivity)
    omega
  have hc3 : ∀ l, |((((fun l => -4896 * d l) : Fin 3 → ℤ) l : ℤ) : ℝ)| ≤ 14688 := fun l => by
    have h := dir_abs_le hd l
    push_cast
    rw [abs_mul]
    norm_num
    linarith
  have hc2 : 9792 ≤ |((((fun l => -4896 * d l) : Fin 3 → ℤ) i₀ : ℤ) : ℝ)| := by
    push_cast
    rw [abs_mul]
    norm_num
    linarith
  obtain ⟨N, hN, hb⟩ := torus_family_meeting_count (τ := 6120) (D := 3400) (W := 32500)
    hk hQ hL e₁ e₂ (dirLo Q (-d)) 0 (dirMom k (-d)) 0
    (fun l => dirMom_eq_angle hk hQ1 hL (-d) l) (fun l => by simp)
    1 (by norm_num) le_rfl
    (fun h1 _ => restRate_mem hk h1) (fun i => -(4 / 5) * (d i : ℝ))
    (dirBack_rest_rel_le hk hd) (fun l => -4896 * d l) (by norm_num) (by norm_num)
    (fun l => by push_cast; ring)
    (fun l => by
      have h2 := div_le_div_of_nonneg_right (hc3 l) (by norm_num : (0 : ℝ) ≤ 32500)
      push_cast at h2 ⊢
      linarith)
    i₀ ((hc3 i₀).trans (by norm_num)) (by norm_num) (by norm_num) (by norm_num)
    (by
      have h2 := div_le_div_of_nonneg_right hc2 (by norm_num : (0 : ℝ) ≤ 3400)
      push_cast at h2 ⊢
      linarith)
    (by have := ht1; push_cast at this ⊢; exact this)
    (by have := ht2; push_cast at this ⊢; exact this)
  refine ⟨N, hN, ?_⟩
  have hB := mul_le_mul_of_nonneg_left famMovB_dir_s hQ0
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

/-- ★★★ **The triangle with clocks that move along any lattice direction of length `3`.** The
family `k ≥ 1`, `L = 65536 Q k`, `Q ≥ 10⁴⁰ k⁸`; `d` an integer vector with
`d₀² + d₁² + d₂² = 9` (an axis, or `(±2, ±2, ±1)` and its permutations); three copies of one
clock, at rest, at `3/5` of the lattice speed along `d/3`, and at its reverse; `n` a unit
vector, events with `q − p = (T, T • (3/5) n)` and `s − q = (T, −T • (3/5) n)`, `T = 2560 Q k`.
Six pairs of clocks, each with a pointer gated by "the two clocks are near" that reads the
second clock, at the flow times `1000 Q k`, `3560 Q k`, `6120 Q k`. The six pointers have tick
counts; with the rest tick `2π/(16/Q)`, the moving clock's reading, the returning clock's and
the resting clock's are within `15 Q`, `16 Q` and `19 Q` of the proper times of `q − p`, `s − q`
and `s − p`, and the third exceeds the sum of the first two by at least `1024 Q k − 50 Q`. -/
theorem torus_family_triangle_dir {Q k : ℕ} (hk : 1 ≤ k) (hQ : 10 ^ 40 * k ^ 8 ≤ Q)
    (hL : L = 65536 * Q * k) {d : Fin 3 → ℤ} (hd : ∑ l, ((d l : ℤ) : ℝ) ^ 2 = 9) {i₀ : Fin 3}
    (hi₀ : 2 ≤ |((d i₀ : ℤ) : ℝ)|)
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
      IsMeetCount hk hQ hL e₁ e₂ 0 (dirLo Q d) (fun l => -800 * d l) tAp NAp
      ∧ IsMeetCount hk hQ hL e₁ e₂ (dirLo Q d) 0 (fun l => 800 * d l) tCp NCp
      ∧ IsMeetCount hk hQ hL e₁ e₂ (dirLo Q (-d)) (dirLo Q d)
          (fun l => -5696 * d l) tAq NAq
      ∧ IsMeetCount hk hQ hL e₁ e₂ (dirLo Q d) (dirLo Q (-d))
          (fun l => 5696 * d l) tBq NBq
      ∧ IsMeetCount hk hQ hL e₁ e₂ 0 (dirLo Q (-d)) (fun l => 4896 * d l) tBs NBs
      ∧ IsMeetCount hk hQ hL e₁ e₂ (dirLo Q (-d)) 0 (fun l => -4896 * d l) tCs NCs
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
  obtain ⟨NAp, hNAp, bAp⟩ := torus_dir_passes_rest hk hQ hL hd hi₀ e₁ e₂ (t := tAp)
    (by linarith [wAp.1]) (by linarith [wAp.2])
  obtain ⟨NCp, hNCp, bCp⟩ := torus_rest_passed_by_dir hk hQ hL hd hi₀ e₁ e₂ (t := tCp)
    (by linarith [wCp.1]) (by linarith [wCp.2])
  obtain ⟨NAq, hNAq, bAq⟩ := torus_dirBack_meets_dir hk hQ hL hd hi₀ e₁ e₂ (t := tAq)
    (by linarith [wAq.1]) (by linarith [wAq.2])
  obtain ⟨NBq, hNBq, bBq⟩ := torus_dir_meets_dirBack hk hQ hL hd hi₀ e₁ e₂ (t := tBq)
    (by linarith [wBq.1]) (by linarith [wBq.2])
  obtain ⟨NBs, hNBs, bBs⟩ := torus_dirBack_passes_rest hk hQ hL hd hi₀ e₁ e₂ (t := tBs)
    (by linarith [wBs.1]) (by linarith [wBs.2])
  obtain ⟨NCs, hNCs, bCs⟩ := torus_rest_passed_by_dirBack hk hQ hL hd hi₀ e₁ e₂ (t := tCs)
    (by linarith [wCs.1]) (by linarith [wCs.2])
  rw [one_mul] at bCp bCs
  obtain ⟨b1, b2, b3, b4⟩ := gate_triangle_bounds_gen hQ0 hk0 hn hpq hqs bAp bAq bBq bBs bCp bCs
  exact ⟨NAp, NCp, NAq, NBq, NBs, NCs, hNAp, hNCp, hNAq, hNBq, hNBs, hNCs,
    b1.trans (le_of_eq (by ring)), b2.trans (le_of_eq (by ring)),
    b3.trans (le_of_eq (by ring)), (le_of_eq (by ring)).trans b4⟩

end Run

end CSD.RecordLayer
