/-
Copyright (c) 2026 Zayn Blore. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zayn Blore
-/
module

public import CsdLean4.RecordLayer.UnifiedTorusMovingClock
public import CsdLean4.RecordLayer.UnifiedTorusChartFast

/-!
# A moving clock on the torus, with values: the count is `4/5` of the flow time

**Category:** 7-SigmaLayer (the record layer). BACKLOG #444, seventeenth brick: values for
`torus_moving_clock_reading` (UD-328); statement S2 of
[`specs/unified-m7-feasibility.md`](../../specs/unified-m7-feasibility.md) §5, obligations UO-17
and UO-29. No new assumption beyond UA-12 and UA-18.

The lattice of UD-321: three axes, `L = 65536 Q` sites per axis, `Q ≥ 10⁴⁰`, `J = 2`. The
messenger is UD-321's first: rest energy `10⁻⁶`, momentum `κ = 3π/32768` along the first axis,
speed `4` within `148/10⁷`. The clock is the flat device with the same momentum and the rest
energies `μ₀ = π/2048 = 16κ/3` and `μ₁ = μ₀ + 16/Q`. In the continuum a carrier of rest energy
`16κ/3` and momentum `κ` at `J = 2` has the speed `12/5`, which is `3/5` of the lattice's
speed `4`, and `√(1 − (3/5)²) = 4/5`.

* `abs_groupVelD_levels_sub_le` — the two levels' group velocities differ by at most
  `2|J| (μ₁ − μ₀)/μ₀`;
* `movMu`, `fastMom_zero_zero`, `fastMom_zero_one`, `fastMom_zero_two`,
  `groupVelD_fastMom_zero_one`, `groupVelD_fastMom_zero_two`;
* ★★ `abs_groupVelD_mov_sub_le` — **the clock's speed is `12/5` within `3/10⁷`**;
* `abs_groupVelD_mess_sub_le` — the messenger's is `4` within `148/10⁷`;
* ★★ `movRate_mem` — **the splitting of the clock's levels is between `4/5` and
  `4/5 + 10⁻⁶` of the rest splitting `Δ`**, for `0 < Δ ≤ μ₀/10⁹`;
* `flatTailD_mov_le` — the tail of a flat packet of `10²⁰` momenta per axis with rest energy
  at least `1/1000` and the half-angle `π/120000` is at most `10⁻⁶` up to `7000 Q`.

The count itself is `torus_moving_clock_instance`.

## Exact scope

* **One run, one clock, one messenger, motion along one axis.** The clock and the messenger
  both move along the first axis of the three-dimensional lattice. No motion at an angle, no
  second clock, no chart.
* **The factor `4/5` is of this clock at this momentum.** It is the ratio of the splitting
  of the levels to the rest splitting, `μ₀/E⁰` to `10⁻⁶`. That it equals `√(1 − u²/(2J)²)`
  for the clock's speed `u` is checked here only as the two numbers `12/5` and `4/5`.
* **The reading is of `t_a`.** All times are flow times (UA-7). UO-17 and UO-29 are not met.

References: `specs/future-work.md` (records to spacetime); `specs/BACKLOG.md` #444;
`specs/unified-record-spacetime-plan.md` (UA-12, UA-18, UO-17, UO-29, UD-238, UD-321, UD-328);
`RecordLayer/UnifiedTorusMovingClock.lean` (`torus_moving_clock_reading`);
`RecordLayer/UnifiedTorusChartFast.lean` (`fastMom`, `fastK`, `abs_groupVelD_fast_sub_le`,
`flatTailD_fast_le`); `RecordLayer/UnifiedTorusChartIsotropic.lean`
(`abs_groupVelD_sub_cont_le`); `CV/DiracClockDilationD.lean` (`levelClockRateD_mem`).
-/

@[expose] public section

noncomputable section

open CSD.CV CSD.LF4 Projectivization Matrix.UnitaryGroup MeasureTheory NormedSpace Set
open scoped Manifold ContDiff Matrix Matrix.Norms.L2Operator LinearAlgebra.Projectivization
open scoped Topology Kronecker RealInnerProductSpace

namespace CSD.RecordLayer

/-! ### The two levels move together -/

/-- The group velocities of two levels at one momentum differ by at most
`2|J| (μ₁ − μ₀)/μ₀`. -/
theorem abs_groupVelD_levels_sub_le {ι : Type*} [Fintype ι] {μ₀ μ₁ : ℝ} (h0 : 0 < μ₀)
    (h01 : μ₀ ≤ μ₁) (J : ℝ) (k : ι → ℝ) (i : ι) :
    |groupVelD J μ₁ k i - groupVelD J μ₀ k i| ≤ 2 * |J| * (μ₁ - μ₀) / μ₀ := by
  have h1 : 0 < μ₁ := lt_of_lt_of_le h0 h01
  have hE0μ : μ₀ ≤ latticeED J μ₀ k := le_dispE μ₀ _
  have hE1μ : μ₁ ≤ latticeED J μ₁ k := le_dispE μ₁ _
  have hE0 : 0 < latticeED J μ₀ k := lt_of_lt_of_le h0 hE0μ
  have hE1 : 0 < latticeED J μ₁ k := lt_of_lt_of_le h1 hE1μ
  obtain ⟨hlo, hhi⟩ := levelClockRateD_mem h0 h01 J k
  have hR0 : 0 ≤ latticeED J μ₁ k - latticeED J μ₀ k :=
    (mul_nonneg (by linarith) (div_nonneg h0.le hE0.le)).trans hlo
  have hR1 : latticeED J μ₁ k - latticeED J μ₀ k ≤ μ₁ - μ₀ := by
    refine hhi.trans ?_
    have : μ₁ / latticeED J μ₁ k ≤ 1 := (div_le_one hE1).2 hE1μ
    nlinarith
  have hs : |sinS J k i| ≤ latticeED J μ₀ k := by
    refine abs_le_of_sq_le_sq ?_ hE0.le
    rw [latticeED_sq]
    have hterm : sinS J k i ^ 2 ≤ ∑ j, (2 * J * Real.sin (k j)) ^ 2 :=
      Finset.single_le_sum (f := fun j => (2 * J * Real.sin (k j)) ^ 2)
        (fun j _ => sq_nonneg _) (Finset.mem_univ i)
    nlinarith [sq_nonneg μ₀]
  have ha : |2 * J * sinS J k i * Real.cos (k i)| ≤ 2 * |J| * latticeED J μ₀ k := by
    rw [abs_mul, abs_mul, abs_mul, abs_two]
    calc 2 * |J| * |sinS J k i| * |Real.cos (k i)|
        ≤ 2 * |J| * latticeED J μ₀ k * 1 := by
          gcongr
          exact Real.abs_cos_le_one _
      _ = 2 * |J| * latticeED J μ₀ k := mul_one _
  have e : groupVelD J μ₁ k i - groupVelD J μ₀ k i
      = 2 * J * sinS J k i * Real.cos (k i) * (latticeED J μ₀ k - latticeED J μ₁ k)
        / (latticeED J μ₀ k * latticeED J μ₁ k) := by
    unfold groupVelD
    field_simp
  rw [e, abs_div, abs_mul, abs_of_pos (mul_pos hE0 hE1), abs_sub_comm (latticeED J μ₀ k),
    abs_of_nonneg hR0, div_le_div_iff₀ (mul_pos hE0 hE1) h0]
  calc |2 * J * sinS J k i * Real.cos (k i)| * (latticeED J μ₁ k - latticeED J μ₀ k) * μ₀
      ≤ 2 * |J| * latticeED J μ₀ k * (μ₁ - μ₀) * latticeED J μ₁ k := by
        gcongr
        exact h01.trans hE1μ
    _ = 2 * |J| * (μ₁ - μ₀) * (latticeED J μ₀ k * latticeED J μ₁ k) := by ring

/-! ### The clock's momentum, speed and rate -/

/-- The clock's lower rest energy: `π/2048 = 16κ/3`. -/
def movMu : ℝ := Real.pi / 2048

theorem movMu_eq : movMu = 16 * fastK / 3 := by
  unfold movMu fastK
  ring

theorem movMu_bounds : 1 / 1000 ≤ movMu ∧ movMu ≤ 2 / 1000 := by
  have h1 := Real.pi_gt_d2
  have h2 := Real.pi_lt_d2
  unfold movMu
  constructor
  · rw [le_div_iff₀ (by norm_num)]
    linarith
  · rw [div_le_iff₀ (by norm_num)]
    linarith

theorem movMu_pos : 0 < movMu := lt_of_lt_of_le (by norm_num) movMu_bounds.1

theorem fastMom_zero_zero : fastMom 0 0 = fastK := by
  simp [fastMom, fastMult, isoDir, fastK]
  ring

theorem fastMom_zero_one : fastMom 0 1 = 0 := by
  simp [fastMom, fastMult, isoDir]

theorem fastMom_zero_two : fastMom 0 2 = 0 := by
  simp [fastMom, fastMult, isoDir]

theorem groupVelD_fastMom_zero_one (J μ : ℝ) : groupVelD J μ (fastMom 0) 1 = 0 := by
  simp [groupVelD, sinS, fastMom_zero_one]

theorem groupVelD_fastMom_zero_two (J μ : ℝ) : groupVelD J μ (fastMom 0) 2 = 0 := by
  simp [groupVelD, sinS, fastMom_zero_two]

theorem fastMom_zero_of_ne {i : Fin 3} (hi : i ≠ 0) : fastMom 0 i = 0 := by
  fin_cases i
  · exact absurd rfl hi
  · exact fastMom_zero_one
  · exact fastMom_zero_two

theorem groupVelD_fastMom_zero_of_ne (J μ : ℝ) {i : Fin 3} (hi : i ≠ 0) :
    groupVelD J μ (fastMom 0) i = 0 := by
  simp [groupVelD, sinS, fastMom_zero_of_ne hi]

theorem fastMom_zero_sq_sum : ∑ l, fastMom 0 l ^ 2 = fastK ^ 2 := by
  rw [Fin.sum_univ_three, fastMom_zero_zero, fastMom_zero_one, fastMom_zero_two]
  ring

/-- ★★ **The clock's speed is `12/5` within `3/10⁷`**: `3/5` of the lattice's `4`. -/
theorem abs_groupVelD_mov_sub_le : |groupVelD 2 movMu (fastMom 0) 0 - 12 / 5| ≤ 3 / 10 ^ 7 := by
  have hK := fastK_pos
  obtain ⟨-, hK2⟩ := fastK_sq_bounds
  have h := abs_groupVelD_sub_cont_le (J := 2) movMu_pos (fastMom 0) (abs_fastMom_le 0) 0
  rw [fastMom_zero_sq_sum, fastMom_zero_zero, movMu_eq, abs_of_pos hK] at h
  have hsq : Real.sqrt ((16 * fastK / 3) ^ 2 + 4 * 2 ^ 2 * fastK ^ 2) = 20 * fastK / 3 := by
    rw [show (16 * fastK / 3) ^ 2 + 4 * 2 ^ 2 * fastK ^ 2 = (20 * fastK / 3) ^ 2 by ring]
    exact Real.sqrt_sq (by positivity)
  have e1 : 4 * (2 : ℝ) ^ 2 * fastK / (20 * fastK / 3) = 12 / 5 := by
    field_simp
    ring
  have e2 : fastK * (4 * 2 ^ 2 * fastK ^ 2 / (16 * fastK / 3)
      + 4 * 2 ^ 4 * (fastK ^ 2) ^ 2 / (16 * fastK / 3) ^ 3) = 219 / 64 * fastK ^ 2 := by
    field_simp
    ring
  rw [hsq, e1, e2] at h
  rw [movMu_eq]
  refine h.trans ?_
  nlinarith

/-- The messenger's speed along the first axis is `4` within `148/10⁷`. -/
theorem abs_groupVelD_mess_sub_le : |groupVelD 2 fastMu (fastMom 0) 0 - 4| ≤ 148 / 10 ^ 7 := by
  have h := abs_groupVelD_fast_sub_le 0 0
  have e : ((isoDir 0 0 : ℕ) : ℝ) = 3 := by simp [isoDir]
  rw [e] at h
  norm_num at h ⊢
  exact h

/-- The square of the lattice energy at the clock's momentum. -/
theorem latticeED_fastMom_zero_sq (μ : ℝ) :
    latticeED 2 μ (fastMom 0) ^ 2 = μ ^ 2 + 16 * Real.sin fastK ^ 2 := by
  rw [latticeED_sq, Fin.sum_univ_three, fastMom_zero_zero, fastMom_zero_one, fastMom_zero_two]
  simp only [Real.sin_zero]
  ring

/-- ★★ **The clock's rate is `4/5` of its rest rate**: for `0 < Δ ≤ μ₀/10⁹` the splitting of
the levels of rest energies `μ₀` and `μ₀ + Δ` at the clock's momentum is between `(4/5) Δ` and
`(4/5 + 10⁻⁶) Δ`. -/
theorem movRate_mem {Δ : ℝ} (hΔ0 : 0 < Δ) (hΔ : Δ ≤ movMu / 10 ^ 9) :
    4 / 5 * Δ ≤ latticeED 2 (movMu + Δ) (fastMom 0) - latticeED 2 movMu (fastMom 0)
      ∧ latticeED 2 (movMu + Δ) (fastMom 0) - latticeED 2 movMu (fastMom 0)
        ≤ (4 / 5 + 1 / 10 ^ 6) * Δ := by
  have hK := fastK_pos
  obtain ⟨-, hK2⟩ := fastK_sq_bounds
  have hμ := movMu_pos
  have hK1 : fastK ≤ 1 := by nlinarith
  have hsin0 : 0 ≤ Real.sin fastK := (Real.sin_pos_of_pos_of_lt_pi hK (by
    have := Real.pi_gt_three
    linarith)).le
  have hsin1 : Real.sin fastK ≤ fastK := Real.sin_le hK.le
  have hsin2 : fastK - fastK ^ 3 / 4 < Real.sin fastK :=
    lt_of_le_of_lt (by nlinarith [pow_pos hK 3]) (Real.sin_gt_sub_cube hK)
  have hE0μ : movMu ≤ latticeED 2 movMu (fastMom 0) := le_dispE _ _
  have hE1μ : movMu + Δ ≤ latticeED 2 (movMu + Δ) (fastMom 0) := le_dispE _ _
  have hE0 : 0 < latticeED 2 movMu (fastMom 0) := lt_of_lt_of_le hμ hE0μ
  have hE1 : 0 < latticeED 2 (movMu + Δ) (fastMom 0) := by linarith
  have hsq0 := latticeED_fastMom_zero_sq movMu
  have hsq1 := latticeED_fastMom_zero_sq (movMu + Δ)
  obtain ⟨hlo, hhi⟩ := levelClockRateD_mem hμ (by linarith : movMu ≤ movMu + Δ) 2 (fastMom 0)
  rw [add_sub_cancel_left] at hlo hhi
  constructor
  · -- `μ₀/E⁰ ≥ 4/5`
    refine le_trans ?_ hlo
    rw [mul_comm]
    refine mul_le_mul_of_nonneg_left ?_ hΔ0.le
    rw [le_div_iff₀ hE0]
    have h4 : (4 / 5 * latticeED 2 movMu (fastMom 0)) ^ 2 ≤ movMu ^ 2 := by
      rw [mul_pow, hsq0, movMu_eq]
      nlinarith [mul_self_le_mul_self hsin0 hsin1]
    exact (le_abs_self _).trans (abs_le_of_sq_le_sq h4 hμ.le)
  · -- `μ₁/E¹ ≤ 4/5 + 10⁻⁶`
    refine hhi.trans ?_
    rw [mul_comm (4 / 5 + 1 / 10 ^ 6 : ℝ) Δ]
    refine mul_le_mul_of_nonneg_left ?_ hΔ0.le
    rw [div_le_iff₀ hE1]
    have hμ1 : (movMu + Δ) ^ 2 ≤ 256 / 9 * fastK ^ 2 * (1 + 1 / 10 ^ 9) ^ 2 := by
      have h5 : movMu + Δ ≤ movMu * (1 + 1 / 10 ^ 9) := by linarith
      have h6 := mul_self_le_mul_self (by linarith : (0 : ℝ) ≤ movMu + Δ) h5
      rw [movMu_eq] at h6 ⊢
      nlinarith
    have hs2 : fastK ^ 2 * (1 - 5 / 10 ^ 8) ≤ Real.sin fastK ^ 2 := by
      have h7 : fastK * (1 - fastK ^ 2 / 4) ≤ Real.sin fastK := by nlinarith
      have h8 : 0 ≤ fastK * (1 - fastK ^ 2 / 4) :=
        mul_nonneg hK.le (by nlinarith)
      have h9 := mul_self_le_mul_self h8 h7
      nlinarith [sq_nonneg (fastK ^ 2)]
    have h4 : (movMu + Δ) ^ 2
        ≤ ((4 / 5 + 1 / 10 ^ 6) * latticeED 2 (movMu + Δ) (fastMom 0)) ^ 2 := by
      rw [mul_pow, hsq1]
      have hK0 : 0 ≤ fastK ^ 2 := sq_nonneg _
      nlinarith
    exact (le_abs_self _).trans (abs_le_of_sq_le_sq h4 (by positivity))

/-! ### The tail of the clock's packets -/

/-- With `L = 65536 Q`, `Q ≥ 10⁴⁰`, `J = 2`, a rest energy of at least `1/1000`, `10²⁰`
momenta per axis and the half-angle `π/120000`, the tail of the flat packet is at most `10⁻⁶`
up to the flow time `7000 Q`. -/
theorem flatTailD_mov_le {L Q : ℕ} (hL : L = 65536 * Q) (hQ : 10 ^ 40 ≤ Q) {μ τ : ℝ}
    (hμ : 1 / 1000 ≤ μ) (hτ : τ ≤ 7000 * Q) :
    flatTailD L 2 μ (fun _ : Fin 3 => 10 ^ 20)
        (fun _ => (10 ^ 20 : ℕ) * (2 * Real.pi / L))
        (fun _ => Real.cos (Real.pi / 120000)) τ ≤ 1 / 10 ^ 6 := by
  have hQr : (10 ^ 40 : ℝ) ≤ Q := by exact_mod_cast hQ
  have hQ0 : (0 : ℝ) < Q := by linarith [show (0 : ℝ) < 10 ^ 40 by positivity]
  have hLr : (L : ℝ) = 65536 * Q := by rw [hL, Nat.cast_mul]; norm_num
  have hπ := Real.pi_lt_d2
  have hπ1 := Real.pi_gt_d2
  have hπ0 := Real.pi_pos
  have hμ0 : 0 < μ := lt_of_lt_of_le (by norm_num) hμ
  have hinv : 1 / μ ≤ 1000 := by
    rw [div_le_iff₀ hμ0]
    linarith
  have hh : 2 * Real.pi / (L : ℝ) * Q = Real.pi / 32768 := by
    rw [hLr]
    field_simp
    ring
  have hcos := sq_div_four_le_one_sub_cos (δ := Real.pi / 120000)
    (by rw [abs_of_pos (by positivity)]; linarith)
  have hδ2 : (6 : ℝ) / 10 ^ 10 ≤ (Real.pi / 120000) ^ 2 := by
    rw [div_pow, div_le_div_iff₀ (by positivity) (by positivity)]
    nlinarith
  have hden : (0 : ℝ) < 1 - Real.cos (Real.pi / 120000) := by
    have : (0 : ℝ) < 6 / 10 ^ 10 := by positivity
    linarith
  simp only [flatTailD, alignDefect, windowStepErrD, Fin.sum_univ_three, abs_two]
  push_cast
  have hL0 : (0 : ℝ) < L := by rw [hLr]; positivity
  have hv0 : 0 ≤ 1 / μ := by positivity
  have e : 2 * Real.pi * 2 / ((L : ℝ) * μ) = 2 * (2 * Real.pi / L) * (1 / μ) := by
    field_simp
  have e2 : (4 : ℝ) * 2 ^ 2 / μ = 16 * (1 / μ) := by ring
  rw [e, e2]
  generalize 2 * Real.pi / (L : ℝ) = x at hh ⊢
  generalize 1 / μ = v at hinv hv0 ⊢
  have hpos : 0 < x := by
    by_contra hx
    rw [not_lt] at hx
    nlinarith
  have h5 : x * 10 ^ 40 ≤ x * Q := mul_le_mul_of_nonneg_left hQr hpos.le
  have hs : x ≤ 1 / 10 ^ 44 := by
    rw [le_div_iff₀ (by positivity)]
    linarith
  have hτx : τ * x ≤ 1 := by
    calc τ * x ≤ 7000 * Q * x := mul_le_mul_of_nonneg_right hτ hpos.le
      _ = 7000 * (x * Q) := by ring
      _ ≤ 1 := by
          rw [hh]
          linarith
  have hgoal : ∀ a : ℝ, a ≤ 1 / 10 ^ 6 / 3 → a + a + a ≤ 1 / 10 ^ 6 := fun a h => by linarith
  refine hgoal _ ?_
  generalize hEq : 2 * 2 * (100000000000000000000 * x + x)
      + 16 * v * (100000000000000000000 * x + x
        + (100000000000000000000 * x + 100000000000000000000 * x + 100000000000000000000 * x
          + x)) = E
  have hE0 : 0 ≤ E := by
    rw [← hEq]
    positivity
  have hE : E ≤ 10 ^ 25 * x := by
    rw [← hEq]
    have h6 : v * x ≤ 1000 * x := mul_le_mul_of_nonneg_right hinv hpos.le
    nlinarith
  have f1 : (2 * x * v) ^ 2 ≤ 1 / 10 ^ 20 := by
    have h7 : 2 * x * v ≤ 2 * (1 / 10 ^ 44) * 1000 := by
      have := mul_le_mul hs hinv hv0 (by positivity : (0 : ℝ) ≤ 1 / 10 ^ 44)
      linarith
    have h8 : 0 ≤ 2 * x * v := by positivity
    calc (2 * x * v) ^ 2 ≤ (2 * (1 / 10 ^ 44) * 1000) ^ 2 := pow_le_pow_left₀ h8 h7 2
      _ ≤ 1 / 10 ^ 20 := by norm_num
  have f2 : τ * (x * E) ≤ 1 / 10 ^ 19 := by
    calc τ * (x * E) = τ * x * E := by ring
      _ ≤ 1 * E := mul_le_mul_of_nonneg_right hτx hE0
      _ ≤ 1 / 10 ^ 19 := by linarith
  rw [div_le_iff₀ hden]
  linarith

/-! ### The count -/

section Instance

variable {L : ℕ} [NeZero L] {a b : ℕ}

/-- The place of the clock at the start: `8192 Q` sites along the first axis. -/
def movSite (L Q : ℕ) : Fin 3 → ZMod L :=
  fun l => ((8192 * Q * (if l = 0 then 1 else 0) : ℕ) : ZMod L)

/-- The clock's packet is not zero. -/
theorem movDevice_ne_zero {Q : ℕ} (hQ : 10 ^ 40 ≤ Q) (hL : L = 65536 * Q) :
    (WithLp.toLp 2 (devicePacketD (L := L) (fun i : Fin 3 => pauli 0 ⊗ₖ pauli i)
      (pauli 2 ⊗ₖ (1 : Matrix (Fin 2) (Fin 2) ℂ)) 2 movMu (movMu + 16 / (Q : ℝ)) chartSpinor
      (boxWindowD (fastLo Q 0) (fun _ : Fin 3 => 10 ^ 20))
      (flatDeviceAmpD L 2 movMu (movMu + 16 / (Q : ℝ)) (fastLo Q 0)
        (fun _ : Fin 3 => 10 ^ 20)) 0) :
        EuclideanSpace ℂ (((Fin 3 → ZMod L) × (Fin 2 × Fin 2)) × Fin 2)) ≠ 0 :=
  flatDevicePacketD_ne_zero cliffordThree chartSpinor_fixed star_chartSpinor_dotProduct
    movMu_pos (add_pos_of_pos_of_nonneg movMu_pos (by positivity)) _
    (fun _ => by positivity) (fun _ => by
      have : 10 ^ 20 < 10 ^ 40 := by norm_num
      omega) 0

set_option maxHeartbeats 1600000 in
/-- ★★★ **A moving clock on the torus counts `4/5` of the flow time.** Three axes,
`L = 65536 Q` sites per axis with `Q ≥ 10⁴⁰`, `J = 2`, the Clifford family `σ_x ⊗ σ_i` with
`σ_z ⊗ 1`. The messenger is UD-321's first: rest energy `10⁻⁶`, `10¹⁶` momenta per axis about
`κ = 3π/32768` on the first axis, started at the origin; its speed is `4` within `148/10⁷`.
The clock is the flat device with `10²⁰` momenta per axis about the same momentum and the
rest energies `π/2048` and `π/2048 + 16/Q`, started `8192 Q` sites ahead on the first axis; its
speed is `12/5` within `3/10⁷`. The pointer has the profile `(16/(10 Q)) · trainF`, starts at
`(1/12, 0)` and is coupled to the gate "not within `π/20000` on every axis" times the level
swap. The messenger reaches the clock at the flow time `5120 Q`. At any reading time within
`5120 Q/20000` of it the pointer has a tick count `N` whose product with the rest tick
`2π/(16/Q)` is within `17 Q` of `4096 Q = (4/5) · 5120 Q`. -/
theorem torus_moving_clock_instance {Q : ℕ} (hL : L = 65536 * Q) (hQ : 10 ^ 40 ≤ Q)
    (e₁ : (Fin 3 → ZMod L) × (Fin 2 × Fin 2) ≃ Fin (a + 1))
    (e₂ : ((Fin 3 → ZMod L) × (Fin 2 × Fin 2)) × Fin 2 ≃ Fin (b + 1)) {t : ℝ}
    (ht1 : 5120 * (Q : ℝ) - 5120 * Q / 20000 ≤ t)
    (ht2 : t ≤ 5120 * (Q : ℝ) + 5120 * Q / 20000) :
    ∃ N : ℕ, IsTickCount {x : EchoSigma (a * (b + 1) + b) | x.2 ∈ readyArc 2}
        {x : EchoSigma (a * (b + 1) + b) | x.2 ∈ displayArc}
        (fun s => coincFlow e₁ e₂
          (latticeDiracHam (L := L) (fun i : Fin 3 => pauli 0 ⊗ₖ pauli i)
            (pauli 2 ⊗ₖ (1 : Matrix (Fin 2) (Fin 2) ℂ)) 2 fastMu)
          (deviceHamD (L := L) (fun i : Fin 3 => pauli 0 ⊗ₖ pauli i)
            (pauli 2 ⊗ₖ (1 : Matrix (Fin 2) (Fin 2) ℂ)) 2 movMu (movMu + 16 / (Q : ℝ))) 0
          (gateOp (Prod.fst : (Fin 3 → ZMod L) × (Fin 2 × Fin 2) → Fin 3 → ZMod L)
            (shiftedDeviceSiteD (S := Fin 2 × Fin 2) (movSite L Q))
            (fun k k' => ¬ torusNear L (fun _ => Real.pi / 20000) k k')
            (levelSwap ((Fin 3 → ZMod L) × (Fin 2 × Fin 2))))
          trainF_periodic (scaledTrainF_periodic (16 / (10 * (Q : ℝ)))) contDiff_trainF
          (contDiff_scaledTrainF (16 / (10 * (Q : ℝ)))) s
          ((idxArenaEquiv (prodIdx e₁ e₂)
            (prodRay (Projectivization.mk ℂ _ (fastPacket_ne_zero hQ hL 0))
              (Projectivization.mk ℂ _ (movDevice_ne_zero hQ hL))), arrivalFibre),
            ((((1 / 12 : ℝ) : CircleFibre)), (0 : AddCircle (1 : ℝ))))) t N
      ∧ |(N : ℝ) * (2 * Real.pi / (16 / (Q : ℝ))) - 4096 * Q| ≤ 17 * Q := by
  have hQr : (10 ^ 40 : ℝ) ≤ Q := by exact_mod_cast hQ
  have hQ0 : (0 : ℝ) < Q := by linarith [show (0 : ℝ) < 10 ^ 40 by positivity]
  have hLr : (L : ℝ) = 65536 * Q := by rw [hL, Nat.cast_mul]; norm_num
  have hπ := Real.pi_lt_d2
  have hπ1 := Real.pi_gt_d2
  have hπ0 := Real.pi_pos
  obtain ⟨hμlo, hμhi⟩ := movMu_bounds
  have hμ := movMu_pos
  -- the rest splitting and the profile
  have hΔ0 : (0 : ℝ) < 16 / (Q : ℝ) := by positivity
  have hΔQ : 16 / (Q : ℝ) * Q = 16 := by field_simp
  have hΔs : 16 / (Q : ℝ) ≤ 16 / 10 ^ 40 := div_le_div_of_nonneg_left (by norm_num)
    (by positivity) hQr
  have hΔ : 16 / (Q : ℝ) ≤ movMu / 10 ^ 9 := by
    have : (16 : ℝ) / 10 ^ 40 ≤ 1 / 1000 / 10 ^ 9 := by norm_num
    have h2 : (1 : ℝ) / 1000 / 10 ^ 9 ≤ movMu / 10 ^ 9 :=
      div_le_div_of_nonneg_right hμlo (by positivity)
    linarith
  have hg0 : (0 : ℝ) < 16 / (10 * (Q : ℝ)) := by positivity
  have hgΔ : 16 / (10 * (Q : ℝ)) = 16 / (Q : ℝ) / 10 := by
    field_simp
  obtain ⟨hRlo, hRhi⟩ := movRate_mem hΔ0 hΔ
  have hR : 0 < latticeED 2 (movMu + 16 / (Q : ℝ)) (fastMom 0)
      - latticeED 2 movMu (fastMom 0) := by linarith
  -- the lattice spacing in angle
  have hx0 : 0 < 2 * Real.pi / (L : ℝ) := by rw [hLr]; positivity
  have hxQ : 2 * Real.pi / (L : ℝ) * Q = Real.pi / 32768 := by
    rw [hLr]
    field_simp
    ring
  have hxs : 2 * Real.pi / (L : ℝ) ≤ 1 / 10 ^ 44 := by
    rw [le_div_iff₀ (by positivity)]
    have h5 := mul_le_mul_of_nonneg_left hQr hx0.le
    linarith
  -- the speeds
  have hvm := abs_le.1 abs_groupVelD_mess_sub_le
  have hvu := abs_le.1 abs_groupVelD_mov_sub_le
  -- cosines
  have hγ : Real.cos (Real.pi / 60000) < 1 := by
    have h1 := sq_div_four_le_one_sub_cos (δ := Real.pi / 60000)
      (by rw [abs_of_pos (by positivity)]; linarith)
    have h2 : 0 < (Real.pi / 60000) ^ 2 / 4 := by positivity
    linarith
  have hγd : Real.cos (Real.pi / 120000) < 1 := by
    have h1 := sq_div_four_le_one_sub_cos (δ := Real.pi / 120000)
      (by rw [abs_of_pos (by positivity)]; linarith)
    have h2 : 0 < (Real.pi / 120000) ^ 2 / 4 := by positivity
    linarith
  -- the windows
  have hwk := abs_angleZD_window_le (L := L) (fastLo Q 0) (fastMom 0) (fun l => by
    simp only [fastMom, fastLo]
    rw [hLr]
    push_cast
    field_simp
    ring) (10 ^ 16)
  have hwd := abs_angleZD_window_le (L := L) (fastLo Q 0) (fastMom 0) (fun l => by
    simp only [fastMom, fastLo]
    rw [hLr]
    push_cast
    field_simp
    ring) (10 ^ 20)
  -- the alignment
  obtain ⟨hAlo, hAhi⟩ := flatAlignD_mem (L := L) cliffordThree chartSpinor_fixed
    star_chartSpinor_dotProduct (J := 2) hμ (by linarith : movMu ≤ movMu + 16 / (Q : ℝ))
    (fastLo Q 0) (Nw := fun _ : Fin 3 => 10 ^ 20) (fun _ => by positivity) (fun _ => by
      have : 10 ^ 20 < 10 ^ 40 := by norm_num
      omega)
  have hA99 : 99 / 100 ≤ flatAlignD (fun i : Fin 3 => pauli 0 ⊗ₖ pauli i)
      (pauli 2 ⊗ₖ (1 : Matrix (Fin 2) (Fin 2) ℂ)) L 2 movMu (movMu + 16 / (Q : ℝ)) chartSpinor
      (fastLo Q 0) (fun _ : Fin 3 => 10 ^ 20) := by
    refine le_trans ?_ hAlo
    rw [add_sub_cancel_left]
    have h3 : 16 / (Q : ℝ) / movMu ≤ 1 / 10 ^ 9 := by
      rw [div_le_iff₀ hμ]
      linarith
    have h4 : 0 ≤ 16 / (Q : ℝ) / movMu := by positivity
    nlinarith
  -- the site of the clock
  have hsite0 : (movSite L Q 0).val = 8192 * Q := by
    have : movSite L Q 0 = ((8192 * Q : ℕ) : ZMod L) := by simp [movSite]
    rw [this]
    exact ZMod.val_natCast_of_lt (by omega)
  have hsite1 : (movSite L Q 1).val = 0 := by simp [movSite]
  have hsite2 : (movSite L Q 2).val = 0 := by simp [movSite]
  have harg0 : 2 * Real.pi * ((movSite L Q 0).val : ℝ) / L = Real.pi / 4 := by
    rw [hsite0, hLr]
    push_cast
    field_simp
    ring
  -- the times
  have hta0 : (0 : ℝ) ≤ 5120 * Q - 5120 * Q / 1500 := by linarith
  have htc7 : 5120 * (Q : ℝ) + 5120 * Q / 20000 ≤ 7000 * Q := by linarith
  -- the relative angle on the first axis, as a multiple of `x s`
  have hrel : ∀ s : ℝ, 2 * Real.pi / L * groupVelD 2 fastMu (fastMom 0) 0 * s
      - (2 * Real.pi / L * groupVelD 2 movMu (fastMom 0) 0 * s
        + 2 * Real.pi * ((movSite L Q 0).val : ℝ) / L)
      = (groupVelD 2 fastMu (fastMom 0) 0 - groupVelD 2 movMu (fastMom 0) 0)
        * (2 * Real.pi / L * s) - Real.pi / 4 := fun s => by
    rw [harg0]
    ring
  have hxs' : ∀ s : ℝ, 2 * Real.pi / (L : ℝ) * s = Real.pi / 32768 * (s / Q) := fun s => by
    rw [← hxQ]
    field_simp
  obtain ⟨N, hN, hb⟩ := torus_moving_clock_reading e₁ e₂ cliffordThree chartSpinor_fixed
    star_chartSpinor_dotProduct (J := 2) (μ := fastMu) fastMu_pos (Jd := 2) (μ₀ := movMu)
    (μ₁ := movMu + 16 / (Q : ℝ)) hμ (by linarith) (G₁ := 0) Matrix.isHermitian_zero
    trainF_periodic (scaledTrainF_periodic (16 / (10 * (Q : ℝ)))) contDiff_trainF
    (contDiff_scaledTrainF (16 / (10 * (Q : ℝ))))
    (fastLo Q 0) (Nw := fun _ => 10 ^ 16) (fun _ => by positivity)
    (fun _ => by
      have : 10 ^ 16 < 10 ^ 40 := by norm_num
      omega)
    (fastMom 0) (wk := fun _ => ((10 ^ 16 : ℕ) : ℝ) * (2 * Real.pi / L))
    (fun _ => by positivity) hwk (fastPacket_ne_zero hQ hL 0)
    (fastLo Q 0) (Nd := fun _ => 10 ^ 20) (fun _ => by positivity)
    (fun _ => by
      have : 10 ^ 20 < 10 ^ 40 := by norm_num
      omega)
    (fastMom 0) (wd := fun _ => ((10 ^ 20 : ℕ) : ℝ) * (2 * Real.pi / L))
    (fun _ => by positivity) hwd
    (wsum := 3 * (((10 ^ 20 : ℕ) : ℝ) * (2 * Real.pi / L)))
    (fun m hm => by
      rw [Fin.sum_univ_three]
      linarith [hwd m hm 0, hwd m hm 1, hwd m hm 2])
    (movSite L Q) hR
    (θ := arrivalFibre) (ψ := ((((1 / 12 : ℝ) : CircleFibre)), (0 : AddCircle (1 : ℝ))))
    trainF_lift_zero (scaledTrainF_lift_zero _)
    (by rw [scaledTrainF_deriv_lift_zero]; linarith)
    (w := fun _ => Real.pi / 20000) (δ' := fun _ => Real.pi / 60000)
    (δd := fun _ => Real.pi / 120000)
    (c := fun s i => 2 * Real.pi / L * groupVelD 2 movMu (fastMom 0) i * s)
    (fun _ => by positivity) (fun _ => hγd) (fun _ => by linarith) (fun _ => hγ)
    (fun _ => by linarith) (fun _ => by linarith)
    (δ₀ := 1 / 1000) (ε := 2 / 10 ^ 6) (ta := 5120 * Q - 5120 * Q / 1500)
    (tb := 5120 * Q - 5120 * Q / 20000) (tc := 5120 * Q + 5120 * Q / 20000)
    (by norm_num)
    (by
      have a1 := flatTailD_fast_le hL hQ htc7
      have a2 := flatTailD_mov_le hL hQ (μ := movMu) hμlo htc7
      have a3 := flatTailD_mov_le hL hQ (μ := movMu + 16 / (Q : ℝ)) (by linarith) htc7
      linarith)
    hta0 (by linarith) (by linarith)
    (by
      rw [scaledTrainF_deriv_lift_zero, abs_neg, abs_of_pos hg0, add_sub_cancel_left]
      have hc20 : ((10 ^ 20 : ℕ) : ℝ) = 10 ^ 20 := by norm_num
      have hμ2 : 1 ≤ 10 ^ 6 * movMu ^ 2 := by nlinarith
      have h1 : 4 * 2 ^ 2 * (16 / (Q : ℝ)) / movMu ^ 2 ≤ 16 * (16 / (Q : ℝ)) * 10 ^ 6 := by
        rw [div_le_iff₀ (pow_pos hμ 2)]
        calc 4 * 2 ^ 2 * (16 / (Q : ℝ)) = 16 * (16 / (Q : ℝ)) * 1 := by ring
          _ ≤ 16 * (16 / (Q : ℝ)) * (10 ^ 6 * movMu ^ 2) :=
              mul_le_mul_of_nonneg_left hμ2 (by positivity)
          _ = 16 * (16 / (Q : ℝ)) * 10 ^ 6 * movMu ^ 2 := by ring
      have h2 : 4 * 2 ^ 2 * (16 / (Q : ℝ)) / movMu ^ 2
            * (3 * (((10 ^ 20 : ℕ) : ℝ) * (2 * Real.pi / L)))
          ≤ 16 * (16 / (Q : ℝ)) * 10 ^ 6 * (3 * (10 ^ 20 * (1 / 10 ^ 44))) :=
        mul_le_mul h1 (by rw [hc20]; linarith) (by positivity) (by positivity)
      have h3 := mul_le_mul hAhi h2 (by positivity) zero_le_one
      have h4 : (5120 * (Q : ℝ) - 5120 * Q / 1500) ^ 2 ≤ (5120 * Q) ^ 2 :=
        pow_le_pow_left₀ hta0 (by linarith) 2
      have h5 := mul_le_mul (mul_le_mul_of_nonneg_left h3 hg0.le) h4 (sq_nonneg _)
        (by positivity)
      refine h5.trans ?_
      have h6 : 16 / (10 * (Q : ℝ)) * (1 * (16 * (16 / (Q : ℝ)) * 10 ^ 6
            * (3 * (10 ^ 20 * (1 / 10 ^ 44))))) * (5120 * Q) ^ 2
          = (16 / (Q : ℝ) * Q) ^ 2 * (16 / 10 * 10 ^ 6 * (3 * (10 ^ 20 * (1 / 10 ^ 44)))
            * 5120 ^ 2) := by
        rw [hgΔ]
        ring
      rw [h6, hΔQ]
      norm_num)
    (fun s _ _ i => by
      simp only [sub_self, Real.cos_zero]
      exact Real.cos_le_one _)
    (fun s hs0 hs i => by
      have hd := abs_groupVelD_levels_sub_le hμ (by linarith : movMu ≤ movMu + 16 / (Q : ℝ))
        2 (fastMom 0) i
      rw [abs_two, add_sub_cancel_left] at hd
      have hd' : |groupVelD 2 (movMu + 16 / (Q : ℝ)) (fastMom 0) i
          - groupVelD 2 movMu (fastMom 0) i| ≤ 1 / 10 ^ 30 := by
        refine hd.trans ?_
        rw [div_le_iff₀ hμ]
        linarith
      have hxs1 : 2 * Real.pi / (L : ℝ) * s ≤ 1 := by
        rw [hxs' s]
        have : s / (Q : ℝ) ≤ 7000 := by
          rw [div_le_iff₀ hQ0]
          linarith
        nlinarith
      have hxs0 : 0 ≤ 2 * Real.pi / (L : ℝ) * s := mul_nonneg hx0.le hs0
      show Real.cos (Real.pi / 60000 - Real.pi / 120000)
        ≤ Real.cos (2 * Real.pi / L * groupVelD 2 (movMu + 16 / (Q : ℝ)) (fastMom 0) i * s
          - 2 * Real.pi / L * groupVelD 2 movMu (fastMom 0) i * s)
      rw [← Real.cos_abs (2 * Real.pi / L * groupVelD 2 (movMu + 16 / (Q : ℝ)) (fastMom 0) i * s
          - 2 * Real.pi / L * groupVelD 2 movMu (fastMom 0) i * s)]
      refine Real.cos_le_cos_of_nonneg_of_le_pi (abs_nonneg _) (by linarith) ?_
      rw [show 2 * Real.pi / L * groupVelD 2 (movMu + 16 / (Q : ℝ)) (fastMom 0) i * s
            - 2 * Real.pi / L * groupVelD 2 movMu (fastMom 0) i * s
          = 2 * Real.pi / L * s * (groupVelD 2 (movMu + 16 / (Q : ℝ)) (fastMom 0) i
            - groupVelD 2 movMu (fastMom 0) i) by ring, abs_mul, abs_of_nonneg hxs0]
      have h9 := mul_le_mul hxs1 hd' (abs_nonneg _) zero_le_one
      have h10 : (1 : ℝ) * (1 / 10 ^ 30) ≤ Real.pi / 60000 - Real.pi / 120000 := by
        have : (1 : ℝ) * (1 / 10 ^ 30) ≤ 3 / 120000 := by norm_num
        linarith
      linarith)
    (fun s hs0 hs => ⟨0, by
      have hr0 : 0 ≤ s / (Q : ℝ) := div_nonneg hs0 hQ0.le
      have hr1 : s / (Q : ℝ) ≤ 5120 * 1499 / 1500 := by
        rw [div_le_iff₀ hQ0]
        linarith
      have hb0 : 0 ≤ Real.pi / 32768 * (s / (Q : ℝ)) := by positivity
      have hb1 : Real.pi / 32768 * (s / (Q : ℝ)) ≤ Real.pi / 32768 * (5120 * 1499 / 1500) :=
        mul_le_mul_of_nonneg_left hr1 (by positivity)
      have hv0 : 0 ≤ groupVelD 2 fastMu (fastMom 0) 0 - groupVelD 2 movMu (fastMom 0) 0 := by
        linarith [hvm.1, hvu.2]
      have hv1 : groupVelD 2 fastMu (fastMom 0) 0 - groupVelD 2 movMu (fastMom 0) 0
          ≤ 8 / 5 + 151 / 10 ^ 7 := by linarith [hvm.2, hvu.1]
      have hp0 := mul_nonneg hv0 hb0
      have hp1 := mul_le_mul hv1 hb1 hb0 (by norm_num)
      have hp2 : (8 / 5 + 151 / 10 ^ 7) * (Real.pi / 32768 * (5120 * 1499 / 1500))
          ≤ Real.pi / 4 - Real.pi / 11000 := by
        have e : (8 / 5 + 151 / 10 ^ 7) * (Real.pi / 32768 * (5120 * 1499 / 1500))
            = Real.pi * ((8 / 5 + 151 / 10 ^ 7) * (5120 * 1499 / 1500) / 32768) := by ring
        have e2 : Real.pi / 4 - Real.pi / 11000 = Real.pi * (1 / 4 - 1 / 11000) := by ring
        rw [e, e2]
        exact mul_le_mul_of_nonneg_left (by norm_num) hπ0.le
      show Real.cos (2 * Real.pi / L * groupVelD 2 fastMu (fastMom 0) 0 * s
          - (2 * Real.pi / L * groupVelD 2 movMu (fastMom 0) 0 * s
            + 2 * Real.pi * ((movSite L Q 0).val : ℝ) / L))
        < Real.cos (Real.pi / 20000 + 2 * (Real.pi / 60000))
      rw [hrel s, hxs' s, ← Real.cos_abs
        ((groupVelD 2 fastMu (fastMom 0) 0 - groupVelD 2 movMu (fastMom 0) 0)
          * (Real.pi / 32768 * (s / (Q : ℝ))) - Real.pi / 4),
        abs_of_nonpos (by linarith)]
      exact Real.cos_lt_cos_of_nonneg_of_le_pi (by positivity) (by linarith) (by linarith)⟩)
    (fun s hbs hs i => by
      by_cases hi : i = 0
      · subst hi
        have hr0 : 5120 * (1 - 1 / 20000) ≤ s / (Q : ℝ) := by
          rw [le_div_iff₀ hQ0]
          linarith
        have hr1 : s / (Q : ℝ) ≤ 5120 * (1 + 1 / 20000) := by
          rw [div_le_iff₀ hQ0]
          linarith
        have hb0 : Real.pi / 32768 * (5120 * (1 - 1 / 20000))
            ≤ Real.pi / 32768 * (s / (Q : ℝ)) :=
          mul_le_mul_of_nonneg_left hr0 (by positivity)
        have hb1 : Real.pi / 32768 * (s / (Q : ℝ))
            ≤ Real.pi / 32768 * (5120 * (1 + 1 / 20000)) :=
          mul_le_mul_of_nonneg_left hr1 (by positivity)
        have hbpos : 0 ≤ Real.pi / 32768 * (s / (Q : ℝ)) :=
          le_trans (by positivity) hb0
        have hv0 : 8 / 5 - 151 / 10 ^ 7
            ≤ groupVelD 2 fastMu (fastMom 0) 0 - groupVelD 2 movMu (fastMom 0) 0 := by
          linarith [hvm.1, hvu.2]
        have hv1 : groupVelD 2 fastMu (fastMom 0) 0 - groupVelD 2 movMu (fastMom 0) 0
            ≤ 8 / 5 + 151 / 10 ^ 7 := by linarith [hvm.2, hvu.1]
        have hp0 := mul_le_mul hv0 hb0 (by positivity) (by linarith)
        have hp1 := mul_le_mul hv1 hb1 hbpos (by norm_num)
        have hq0 : Real.pi / 4 - Real.pi / 60000
            ≤ (8 / 5 - 151 / 10 ^ 7) * (Real.pi / 32768 * (5120 * (1 - 1 / 20000))) := by
          have e : (8 / 5 - 151 / 10 ^ 7) * (Real.pi / 32768 * (5120 * (1 - 1 / 20000)))
              = Real.pi * ((8 / 5 - 151 / 10 ^ 7) * (5120 * (1 - 1 / 20000)) / 32768) := by
            ring
          have e2 : Real.pi / 4 - Real.pi / 60000 = Real.pi * (1 / 4 - 1 / 60000) := by ring
          rw [e, e2]
          exact mul_le_mul_of_nonneg_left (by norm_num) hπ0.le
        have hq1 : (8 / 5 + 151 / 10 ^ 7) * (Real.pi / 32768 * (5120 * (1 + 1 / 20000)))
            ≤ Real.pi / 4 + Real.pi / 60000 := by
          have e : (8 / 5 + 151 / 10 ^ 7) * (Real.pi / 32768 * (5120 * (1 + 1 / 20000)))
              = Real.pi * ((8 / 5 + 151 / 10 ^ 7) * (5120 * (1 + 1 / 20000)) / 32768) := by
            ring
          have e2 : Real.pi / 4 + Real.pi / 60000 = Real.pi * (1 / 4 + 1 / 60000) := by ring
          rw [e, e2]
          exact mul_le_mul_of_nonneg_left (by norm_num) hπ0.le
        show Real.cos (Real.pi / 20000 - 2 * (Real.pi / 60000))
          ≤ Real.cos (2 * Real.pi / L * groupVelD 2 fastMu (fastMom 0) 0 * s
            - (2 * Real.pi / L * groupVelD 2 movMu (fastMom 0) 0 * s
              + 2 * Real.pi * ((movSite L Q 0).val : ℝ) / L))
        rw [hrel s, hxs' s, ← Real.cos_abs
          ((groupVelD 2 fastMu (fastMom 0) 0 - groupVelD 2 movMu (fastMom 0) 0)
            * (Real.pi / 32768 * (s / (Q : ℝ))) - Real.pi / 4)]
        refine Real.cos_le_cos_of_nonneg_of_le_pi (abs_nonneg _) (by linarith) ?_
        rw [abs_le]
        constructor <;> linarith
      · have hval : (movSite L Q i).val = 0 := by simp [movSite, hi]
        show Real.cos (Real.pi / 20000 - 2 * (Real.pi / 60000))
          ≤ Real.cos (2 * Real.pi / L * groupVelD 2 fastMu (fastMom 0) i * s
            - (2 * Real.pi / L * groupVelD 2 movMu (fastMom 0) i * s
              + 2 * Real.pi * ((movSite L Q i).val : ℝ) / L))
        rw [groupVelD_fastMom_zero_of_ne _ _ hi, groupVelD_fastMom_zero_of_ne _ _ hi, hval]
        simp only [Nat.cast_zero, mul_zero, zero_mul, zero_div, add_zero, sub_self,
          Real.cos_zero]
        exact Real.cos_le_one _)
    (by
      rw [scaledTrainF_deriv_lift_zero, abs_neg, abs_of_pos hg0]
      have e : 2 * (16 / (10 * (Q : ℝ))) * (2 / 10 ^ 6)
            * (5120 * Q + 5120 * Q / 20000 - (5120 * Q - 5120 * Q / 20000))
          = 16 / (Q : ℝ) * Q * (2 / 10 * (2 / 10 ^ 6) * (5120 / 10000)) := by
        rw [hgΔ]
        ring
      rw [e, hΔQ]
      norm_num)
    (by
      rw [scaledTrainF_deriv_lift_zero, abs_neg, abs_of_pos hg0,
        rep_coe_of_mem_Ioc ⟨by norm_num, by norm_num⟩]
      have e : 2 * (16 / (10 * (Q : ℝ))) * (2 / 10 ^ 6) * (5120 * Q - 5120 * Q / 1500)
          = 16 / (Q : ℝ) * Q * (2 / 10 * (2 / 10 ^ 6) * (5120 * 1499 / 1500)) := by
        rw [hgΔ]
        ring
      rw [e, hΔQ]
      norm_num)
    (by
      rw [scaledTrainF_deriv_lift_zero, abs_neg, abs_of_pos hg0,
        rep_coe_of_mem_Ioc ⟨by norm_num, by norm_num⟩]
      have e : 2 * (16 / (10 * (Q : ℝ))) * (2 / 10 ^ 6) * (5120 * Q - 5120 * Q / 1500)
          = 16 / (Q : ℝ) * Q * (2 / 10 * (2 / 10 ^ 6) * (5120 * 1499 / 1500)) := by
        rw [hgΔ]
        ring
      rw [e, hΔQ]
      norm_num)
    (by
      rw [scaledTrainF_deriv_lift_zero, abs_neg, abs_of_pos hg0,
        rep_coe_of_mem_Ioc ⟨by norm_num, by norm_num⟩]
      have e : 2 * (16 / (10 * (Q : ℝ))) * (2 / 10 ^ 6) * (5120 * Q - 5120 * Q / 1500)
          = 16 / (Q : ℝ) * Q * (2 / 10 * (2 / 10 ^ 6) * (5120 * 1499 / 1500)) := by
        rw [hgΔ]
        ring
      rw [e, hΔQ]
      have hAl : 6 / 25 ≤ -2 * -(16 / (10 * (Q : ℝ)))
          * flatAlignD (fun i : Fin 3 => pauli 0 ⊗ₖ pauli i)
            (pauli 2 ⊗ₖ (1 : Matrix (Fin 2) (Fin 2) ℂ)) L 2 movMu (movMu + 16 / (Q : ℝ))
            chartSpinor (fastLo Q 0) (fun _ : Fin 3 => 10 ^ 20)
          / (latticeED 2 (movMu + 16 / (Q : ℝ)) (fastMom 0)
            - latticeED 2 movMu (fastMom 0)) := by
        rw [le_div_iff₀ hR, hgΔ]
        have := mul_le_mul_of_nonneg_left hA99 hΔ0.le
        nlinarith
      linarith)
    (by
      rw [scaledTrainF_deriv_lift_zero, abs_neg, abs_of_pos hg0,
        rep_coe_of_mem_Ioc ⟨by norm_num, by norm_num⟩]
      have e : 2 * (16 / (10 * (Q : ℝ))) * (2 / 10 ^ 6) * (5120 * Q - 5120 * Q / 1500)
          = 16 / (Q : ℝ) * Q * (2 / 10 * (2 / 10 ^ 6) * (5120 * 1499 / 1500)) := by
        rw [hgΔ]
        ring
      rw [e, hΔQ]
      have hAu : -2 * -(16 / (10 * (Q : ℝ)))
          * flatAlignD (fun i : Fin 3 => pauli 0 ⊗ₖ pauli i)
            (pauli 2 ⊗ₖ (1 : Matrix (Fin 2) (Fin 2) ℂ)) L 2 movMu (movMu + 16 / (Q : ℝ))
            chartSpinor (fastLo Q 0) (fun _ : Fin 3 => 10 ^ 20)
          / (latticeED 2 (movMu + 16 / (Q : ℝ)) (fastMom 0)
            - latticeED 2 movMu (fastMom 0)) ≤ 1 / 4 := by
        rw [div_le_iff₀ hR, hgΔ]
        have := mul_le_mul_of_nonneg_left hAhi hΔ0.le
        nlinarith
      linarith)
    t ht1 ht2
  refine ⟨N, hN, ?_⟩
  rw [scaledTrainF_deriv_lift_zero, abs_neg, abs_of_pos hg0] at hb
  have hΔta : 16 / (Q : ℝ) * (5120 * Q - 5120 * Q / 1500)
      = 16 / (Q : ℝ) * Q * (5120 * 1499 / 1500) := by ring
  rw [hΔQ] at hΔta
  have hRt0 := mul_le_mul_of_nonneg_right hRlo hta0
  have hRt1 := mul_le_mul_of_nonneg_right hRhi hta0
  rw [mul_assoc, hΔta] at hRt0 hRt1
  have hbnd : 2 * Real.pi * (6 * (16 / (10 * (Q : ℝ)))
        * (5120 * Q - 5120 * Q / 20000 - (5120 * Q - 5120 * Q / 1500)) + 7 / 2) ≤ 214 := by
    have e : 6 * (16 / (10 * (Q : ℝ)))
          * (5120 * Q - 5120 * Q / 20000 - (5120 * Q - 5120 * Q / 1500))
        = 16 / (Q : ℝ) * Q * (6 / 10 * 5120 * (1 / 1500 - 1 / 20000)) := by
      rw [hgΔ]
      ring
    rw [e, hΔQ]
    nlinarith
  have hb2 := abs_le.1 (hb.trans hbnd)
  have e : (N : ℝ) * (2 * Real.pi / (16 / (Q : ℝ))) - 4096 * Q
      = ((N : ℝ) * (2 * Real.pi) - 65536) * (Q / 16) := by
    field_simp
    ring
  rw [e, abs_mul, abs_of_pos (by positivity : (0 : ℝ) < Q / 16)]
  have h258 : |(N : ℝ) * (2 * Real.pi) - 65536| ≤ 258 := by
    rw [abs_le]
    constructor <;> nlinarith [hb2.1, hb2.2, hRt0, hRt1]
  nlinarith [mul_le_mul_of_nonneg_right h258 (by positivity : (0 : ℝ) ≤ Q / 16)]

end Instance

end CSD.RecordLayer

end
