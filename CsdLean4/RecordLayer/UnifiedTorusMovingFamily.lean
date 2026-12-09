/-
Copyright (c) 2026 Zayn Blore. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zayn Blore
-/
module

public import CsdLean4.RecordLayer.UnifiedTorusRestFamily
public import CsdLean4.RecordLayer.UnifiedTorusMovingChart

/-!
# The moving group's chart along the family whose readings improve

**Category:** 7-SigmaLayer (the record layer). BACKLOG #444, thirty-third brick: the second
part of the dynamical half of obligation UO-31, for the moving group of UD-334 and the first
event. No new assumption: the arena, the slowed clock and the coupling are those of UD-329.

The family of UD-343, indexed by `k ≥ 1`: `L = 65536 Q k` sites, the messengers' momenta `1/k`
of UD-321's and their rest energy `10⁻⁶/k²`, gates and boxes `1/k` as wide. The moving clock
of UD-329 is rescaled the same way: its momentum `κ/k` and its lower rest energy `π/(2048 k)`,
so its speed stays `12/5` and its slowing `4/5`, both now with errors falling with `k`; its
rest splitting `16/Q` is unchanged, so its rest tick is unchanged. Its window holds
`10²⁰ k³` momenta per axis. The five clocks of the moving group start at `1024 Q k` times the
places of UD-334 and are met at the flow times `3840 Q k` and `5120 Q k`.

* `famMovMu`, `famMom_zero_zero`, `famMom_zero_of_ne`, `groupVelD_famMom_zero_of_ne`,
  `famMom_zero_sq_sum`, `latticeED_famMom_zero_sq`;
* ★ `abs_groupVelD_famMov_sub_le` — **the moving clock's speed is `12/5` within
  `3/(10⁷ k²)`**;
* ★★ `famMovRate_mem` — **its rate is between `4/5` and `4/5 + 10⁻⁶/k` of its rest rate**;
* `famRelV`, `fam_rel_le` — the messenger `j` gains on the clock at `famRelV j` within
  `151/(10⁷ k)`;
* `famDevN`, `famDevN_lt`, ★ `flatTailD_famDev_le` — the clock's packets keep their tails below
  `10⁻⁶/k`; `famMovDevice_ne_zero`, `famMovSite`;
* `fam_near_bound`, `fam_apart_bound` — the gate's geometry along the family, for a clock
  started at any site `Q k · c` and a reading window `T/(W k)`;
* `famMovB`, ★★ `torus_family_moving_count` — **one moving clock of the family: its count
  times the rest tick is within `Q · famMovB τ D W` of `(4/5) τ Q k`** (generalised to any
  start and window for the second event, UD-345);
* `family_mov_reading_le`;
* ★★★ `torus_moving_family_chart` — **the moving group's chart of the first event along the
  family: five readings within `52 Q` of distances `k` times UD-334's, and every point that
  fits them within `936 Q` of the event in place and `312 Q` in time.**

## Exact scope

* **The moving group and the first event only.** The second event along the family is owed.
* **Absolute error fixed, distances growing**, as in UD-343: `52 Q` against distances between
  `7680 Q k` and `19200 Q k`.
* **`Q ≥ 10⁴⁰ k⁸`**; **ten flows, not one arena**; the event is the common start of the
  packets; flow times (UA-7); the group's velocity `3/5`, the places and the offsets are
  supplied (the places are the fabric's, the author's decision under UO-28).

References: `specs/future-work.md` (records to spacetime); `specs/BACKLOG.md` #444;
`specs/unified-record-spacetime-plan.md` (UO-31, UD-329, UD-333, UD-334, UD-342, UD-343);
`RecordLayer/UnifiedTorusMovingClockInstance.lean` (`torus_moving_clock_instance`,
`movRate_mem`); `RecordLayer/UnifiedTorusReceptions.lean` (`torus_reception_clock_instance`);
`RecordLayer/UnifiedTorusMovingClock.lean` (`torus_moving_clock_reading`);
`RecordLayer/UnifiedTorusRestFamily.lean` (`torus_rest_family_chart`);
`RecordLayer/ReceptionChartLinear.lean` (`moving_chart_linear`).
-/

@[expose] public section

noncomputable section

open CSD.CV CSD.LF4 Projectivization Matrix.UnitaryGroup MeasureTheory NormedSpace Set
open scoped Manifold ContDiff Matrix Matrix.Norms.L2Operator LinearAlgebra.Projectivization
open scoped Topology Kronecker RealInnerProductSpace

namespace CSD.RecordLayer

/-! ### The moving clock along the family -/

/-- The family's lower rest energy of the moving clock: `π/(2048 k)`. -/
def famMovMu (k : ℕ) : ℝ := movMu / k

theorem famMovMu_pos {k : ℕ} (hk : 1 ≤ k) : 0 < famMovMu k := by
  have : (0 : ℝ) < k := by
    have : (1 : ℝ) ≤ k := by exact_mod_cast hk
    linarith
  exact div_pos movMu_pos this

theorem famMovMu_eq (k : ℕ) : famMovMu k = 16 * (fastK / k) / 3 := by
  unfold famMovMu
  rw [movMu_eq]
  ring

theorem one_div_le_famMovMu {k : ℕ} (hk : 1 ≤ k) : 1 / (1000 * (k : ℝ)) ≤ famMovMu k := by
  have hk0 : (0 : ℝ) < k := by
    have : (1 : ℝ) ≤ k := by exact_mod_cast hk
    linarith
  have e : 1 / (1000 * (k : ℝ)) = 1 / 1000 / k := by field_simp
  rw [e]
  exact div_le_div_of_nonneg_right movMu_bounds.1 hk0.le

theorem famMom_zero_zero (k : ℕ) : famMom k 0 0 = fastK / k := by
  show fastMom 0 0 / k = fastK / k
  rw [fastMom_zero_zero]

theorem famMom_zero_of_ne (k : ℕ) {i : Fin 3} (hi : i ≠ 0) : famMom k 0 i = 0 := by
  show fastMom 0 i / k = 0
  rw [fastMom_zero_of_ne hi, zero_div]

theorem groupVelD_famMom_zero_of_ne (k : ℕ) (J μ : ℝ) {i : Fin 3} (hi : i ≠ 0) :
    groupVelD J μ (famMom k 0) i = 0 := by
  simp [groupVelD, sinS, famMom_zero_of_ne k hi]

theorem famMom_zero_sq_sum (k : ℕ) : ∑ l, famMom k 0 l ^ 2 = (fastK / k) ^ 2 := by
  rw [Fin.sum_univ_three, famMom_zero_zero, famMom_zero_of_ne k (by decide : (1 : Fin 3) ≠ 0),
    famMom_zero_of_ne k (by decide : (2 : Fin 3) ≠ 0)]
  ring

theorem latticeED_famMom_zero_sq (k : ℕ) (μ : ℝ) :
    latticeED 2 μ (famMom k 0) ^ 2 = μ ^ 2 + 16 * Real.sin (fastK / k) ^ 2 := by
  rw [latticeED_sq, Fin.sum_univ_three, famMom_zero_zero,
    famMom_zero_of_ne k (by decide : (1 : Fin 3) ≠ 0),
    famMom_zero_of_ne k (by decide : (2 : Fin 3) ≠ 0)]
  simp only [Real.sin_zero]
  ring

/-- ★ **The moving clock's speed along the family is `12/5` within `3/(10⁷ k²)`.** -/
theorem abs_groupVelD_famMov_sub_le {k : ℕ} (hk : 1 ≤ k) :
    |groupVelD 2 (famMovMu k) (famMom k 0) 0 - 12 / 5| ≤ 3 / (10 ^ 7 * (k : ℝ) ^ 2) := by
  have hk1 : (1 : ℝ) ≤ k := by exact_mod_cast hk
  have hk0 : (0 : ℝ) < k := by linarith
  have hK := fastK_pos
  obtain ⟨-, hK2⟩ := fastK_sq_bounds
  have hKk : 0 < fastK / k := div_pos hK hk0
  have habs : ∀ l, |famMom k 0 l| ≤ 1 / 2 := fun l => by
    have h := abs_fastMom_le 0 l
    show |fastMom 0 l / k| ≤ 1 / 2
    rw [abs_div, abs_of_pos hk0, div_le_iff₀ hk0]
    nlinarith [abs_nonneg (fastMom 0 l)]
  have h := abs_groupVelD_sub_cont_le (J := 2) (famMovMu_pos hk) (famMom k 0) habs 0
  rw [famMom_zero_sq_sum, famMom_zero_zero, famMovMu_eq, abs_of_pos hKk] at h
  have hsq : Real.sqrt ((16 * (fastK / k) / 3) ^ 2 + 4 * 2 ^ 2 * (fastK / k) ^ 2)
      = 20 * (fastK / k) / 3 := by
    rw [show (16 * (fastK / k) / 3) ^ 2 + 4 * 2 ^ 2 * (fastK / k) ^ 2
        = (20 * (fastK / k) / 3) ^ 2 by ring]
    exact Real.sqrt_sq (by positivity)
  have e1 : 4 * (2 : ℝ) ^ 2 * (fastK / k) / (20 * (fastK / k) / 3) = 12 / 5 := by
    field_simp
    ring
  have e2 : fastK / k * (4 * 2 ^ 2 * (fastK / k) ^ 2 / (16 * (fastK / k) / 3)
      + 4 * 2 ^ 4 * ((fastK / k) ^ 2) ^ 2 / (16 * (fastK / k) / 3) ^ 3)
      = 219 / 64 * fastK ^ 2 / (k : ℝ) ^ 2 := by
    field_simp
    ring
  rw [hsq, e1, e2] at h
  rw [famMovMu_eq]
  refine h.trans ?_
  have e3 : (3 : ℝ) / (10 ^ 7 * (k : ℝ) ^ 2) = 3 / 10 ^ 7 / (k : ℝ) ^ 2 := by field_simp
  rw [e3]
  exact div_le_div_of_nonneg_right (by nlinarith) (by positivity)

set_option maxHeartbeats 800000 in
/-- ★★ **The moving clock's rate along the family**: for `0 < Δ ≤ μ₀/(10⁹ k)` the splitting of
the levels of rest energies `μ₀ = π/(2048 k)` and `μ₀ + Δ` at the momentum `κ/k` is between
`(4/5) Δ` and `(4/5 + 10⁻⁶/k) Δ`. -/
theorem famMovRate_mem {k : ℕ} (hk : 1 ≤ k) {Δ : ℝ} (hΔ0 : 0 < Δ)
    (hΔ : Δ ≤ famMovMu k / (10 ^ 9 * k)) :
    4 / 5 * Δ ≤ latticeED 2 (famMovMu k + Δ) (famMom k 0) - latticeED 2 (famMovMu k) (famMom k 0)
      ∧ latticeED 2 (famMovMu k + Δ) (famMom k 0) - latticeED 2 (famMovMu k) (famMom k 0)
        ≤ (4 / 5 + 1 / (10 ^ 6 * k)) * Δ := by
  have hk1 : (1 : ℝ) ≤ k := by exact_mod_cast hk
  have hk0 : (0 : ℝ) < k := by linarith
  have hκ := fastK_pos
  obtain ⟨-, hκ2⟩ := fastK_sq_bounds
  have hμ := famMovMu_pos hk
  have hE0μ : famMovMu k ≤ latticeED 2 (famMovMu k) (famMom k 0) := le_dispE _ _
  have hE1μ : famMovMu k + Δ ≤ latticeED 2 (famMovMu k + Δ) (famMom k 0) := le_dispE _ _
  have hE0 : 0 < latticeED 2 (famMovMu k) (famMom k 0) := lt_of_lt_of_le hμ hE0μ
  have hE1 : 0 < latticeED 2 (famMovMu k + Δ) (famMom k 0) := by linarith
  have hsq0 := latticeED_famMom_zero_sq k (famMovMu k)
  have hsq1 := latticeED_famMom_zero_sq k (famMovMu k + Δ)
  obtain ⟨hlo, hhi⟩ := levelClockRateD_mem hμ (by linarith : famMovMu k ≤ famMovMu k + Δ) 2
    (famMom k 0)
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
  generalize hKdef : fastK / (k : ℝ) = K at hsq0 hsq1 hμe hK2d hK hK1
  generalize hddef : 1 / (10 ^ 6 * (k : ℝ)) = d at hd0 hd1 hK2d hΔd ⊢
  have hsin0 : 0 ≤ Real.sin K := (Real.sin_pos_of_pos_of_lt_pi hK (by
    have := Real.pi_gt_three
    linarith)).le
  have hsin1 : Real.sin K ≤ K := Real.sin_le hK.le
  have hsin2 : K - K ^ 3 / 6 < Real.sin K := Real.sin_gt_sub_cube hK
  constructor
  · -- `μ₀/E⁰ ≥ 4/5`
    refine le_trans ?_ hlo
    rw [mul_comm]
    refine mul_le_mul_of_nonneg_left ?_ hΔ0.le
    rw [le_div_iff₀ hE0]
    have h4 : (4 / 5 * latticeED 2 (famMovMu k) (famMom k 0)) ^ 2 ≤ famMovMu k ^ 2 := by
      rw [mul_pow, hsq0, hμe]
      nlinarith [mul_self_le_mul_self hsin0 hsin1]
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
    have hs2 : K ^ 2 * (1 - K ^ 2 / 2) ≤ Real.sin K ^ 2 := by
      have h7 : K * (1 - K ^ 2 / 4) ≤ Real.sin K := by nlinarith
      have h8 : 0 ≤ K * (1 - K ^ 2 / 4) := mul_nonneg hK.le (by nlinarith)
      have h9 := mul_self_le_mul_self h8 h7
      nlinarith [sq_nonneg (K ^ 2)]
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
        ≤ 16 * (4 / 5 + d) ^ 2 * Real.sin K ^ 2 :=
      mul_le_mul_of_nonneg_left hs2 (by positivity)
    have hc2 : (4 / 5 + d) ^ 2 ≤ 6561 / 10000 := by nlinarith
    have hcK : 8 * (4 / 5 + d) ^ 2 * K ^ 2 ≤ 1 / 2 * d := by
      have := mul_le_mul hc2 hK2d (sq_nonneg K) (by norm_num)
      nlinarith
    have t4 : 8 * (4 / 5 + d) ^ 2 * K ^ 2 * K ^ 2 ≤ 1 / 2 * d * K ^ 2 :=
      mul_le_mul_of_nonneg_right hcK (sq_nonneg K)
    have h4 : (famMovMu k + Δ) ^ 2
        ≤ ((4 / 5 + d) * latticeED 2 (famMovMu k + Δ) (famMom k 0)) ^ 2 := by
      rw [mul_pow, hsq1]
      nlinarith [t1, t2, t3, t4]
    exact (le_abs_self _).trans (abs_le_of_sq_le_sq h4 (by positivity))

/-- The ideal velocity at which the messenger `j` gains on the moving clock:
`4 n̂_j/3 − (12/5, 0, 0)`. -/
def famRelV (j : Fin 4) (i : Fin 3) : ℝ := (20 * (isoDir j i : ℝ) - if i = 0 then 36 else 0) / 15

/-- **The messenger `j` gains on the moving clock at `famRelV j`** within `151/(10⁷ k)`. -/
theorem fam_rel_le {k : ℕ} (hk : 1 ≤ k) (j : Fin 4) (i : Fin 3) :
    |groupVelD 2 (famMu k) (famMom k j) i - groupVelD 2 (famMovMu k) (famMom k 0) i
      - famRelV j i| ≤ 151 / (10 ^ 7 * k) := by
  have hk1 : (1 : ℝ) ≤ k := by exact_mod_cast hk
  have hk0 : (0 : ℝ) < k := by linarith
  have hm := abs_le.1 (abs_groupVelD_fam_sub_le hk j i)
  have hn3 := isoDir_cast_le j i
  have hn0 : (0 : ℝ) ≤ isoDir j i := Nat.cast_nonneg _
  have hq : 148 / 10 ^ 7 / (k : ℝ) ^ 2 ≤ 148 / (10 ^ 7 * k) := by
    rw [div_div]
    exact div_le_div_of_nonneg_left (by norm_num) (by positivity) (by nlinarith)
  have hq0 : 0 ≤ 148 / 10 ^ 7 / (k : ℝ) ^ 2 := by positivity
  have hmn : (isoDir j i : ℝ) / 3 * (148 / 10 ^ 7 / (k : ℝ) ^ 2) ≤ 148 / (10 ^ 7 * k) :=
    (mul_le_of_le_one_left hq0 (by linarith)).trans hq
  by_cases hi : i = 0
  · subst hi
    have hu := abs_le.1 (abs_groupVelD_famMov_sub_le hk)
    have hq3 : 3 / (10 ^ 7 * (k : ℝ) ^ 2) ≤ 3 / (10 ^ 7 * k) :=
      div_le_div_of_nonneg_left (by norm_num) (by positivity) (by nlinarith)
    have ec : famRelV j 0 = 4 * (isoDir j 0 : ℝ) / 3 - 12 / 5 := by
      rw [famRelV, ite_eq_left rfl]
      ring
    have e151 : (151 : ℝ) / (10 ^ 7 * k) = 148 / (10 ^ 7 * k) + 3 / (10 ^ 7 * k) := by ring
    rw [ec, abs_le, e151]
    constructor <;> linarith [hm.1, hm.2, hu.1, hu.2]
  · have ec : famRelV j i = 4 * (isoDir j i : ℝ) / 3 := by
      rw [famRelV, ite_eq_right hi]
      ring
    have h151 : (148 : ℝ) / (10 ^ 7 * k) ≤ 151 / (10 ^ 7 * k) :=
      div_le_div_of_nonneg_right (by norm_num) (by positivity)
    rw [ec, groupVelD_famMom_zero_of_ne k _ _ hi, abs_le]
    constructor <;> linarith [hm.1, hm.2]

/-! ### The moving clock's packets -/

/-- The family's number of the moving clock's momenta per axis: `10²⁰ k³`. -/
def famDevN (k : ℕ) : ℕ := 10 ^ 20 * k ^ 3

theorem famDevN_lt {L Q k : ℕ} (hk : 1 ≤ k) (hQ : 10 ^ 40 * k ^ 8 ≤ Q)
    (hL : L = 65536 * Q * k) : famDevN k < L := by
  have h1 : k ^ 3 ≤ k ^ 8 := Nat.pow_le_pow_right hk (by norm_num)
  have h2 : 1 ≤ k ^ 8 := Nat.one_le_pow _ _ hk
  have h3 : Q ≤ L := by
    rw [hL]
    calc Q = 1 * Q * 1 := by ring
      _ ≤ 65536 * Q * k := Nat.mul_le_mul (Nat.mul_le_mul_right _ (by norm_num)) hk
  unfold famDevN
  calc 10 ^ 20 * k ^ 3 ≤ 10 ^ 20 * k ^ 8 := Nat.mul_le_mul_left _ h1
    _ < 10 ^ 40 * k ^ 8 := Nat.mul_lt_mul_of_pos_right (by norm_num) (by omega)
    _ ≤ Q := hQ
    _ ≤ L := h3

set_option maxHeartbeats 800000 in
/-- ★ **The moving clock's packets keep their tails below `10⁻⁶/k`** up to the flow time
`7000 Q k`, outside the box of half-angle `π/(120000 k)`, for a rest energy at least
`1/(1000 k)` and `Q ≥ 10⁴⁰ k⁸`. -/
theorem flatTailD_famDev_le {L Q k : ℕ} (hk : 1 ≤ k) (hQ : 10 ^ 40 * k ^ 8 ≤ Q)
    (hL : L = 65536 * Q * k) {μ τ : ℝ} (hμ : 1 / (1000 * (k : ℝ)) ≤ μ) (hτ0 : 0 ≤ τ)
    (hτ : τ ≤ 7000 * Q * k) :
    flatTailD L 2 μ (fun _ : Fin 3 => famDevN k)
        (fun _ => (famDevN k : ℕ) * (2 * Real.pi / L))
        (fun _ => Real.cos (Real.pi / (120000 * k))) τ ≤ 1 / (10 ^ 6 * k) := by
  have hk1 : (1 : ℝ) ≤ k := by exact_mod_cast hk
  have hk0 : (0 : ℝ) < k := by linarith
  have hQr : (10 : ℝ) ^ 40 * (k : ℝ) ^ 8 ≤ Q := by exact_mod_cast hQ
  have hLr : (L : ℝ) = 65536 * Q * k := by rw [hL]; push_cast; ring
  have hπ := Real.pi_lt_d2
  have hπ1 := Real.pi_gt_d2
  have hπ0 := Real.pi_pos
  have hμ0 : 0 < μ := lt_of_lt_of_le (by positivity) hμ
  rw [flatTailD_two_eq]
  have hn : ((famDevN k : ℕ) : ℝ) = 10 ^ 20 * (k : ℝ) ^ 3 := by unfold famDevN; push_cast; ring
  rw [hn]
  have hK : (10 : ℝ) ^ 40 * (k : ℝ) ^ 9 ≤ Q * k := by
    have := mul_le_mul_of_nonneg_right hQr hk0.le
    linarith [show (10 : ℝ) ^ 40 * (k : ℝ) ^ 8 * k = 10 ^ 40 * (k : ℝ) ^ 9 by ring]
  have hQk0 : (0 : ℝ) < Q * k := lt_of_lt_of_le (by positivity) hK
  have hQ0 : (0 : ℝ) < Q := lt_of_lt_of_le (by positivity) hQr
  have hQne : (Q : ℝ) ≠ 0 := hQ0.ne'
  have hkne : (k : ℝ) ≠ 0 := hk0.ne'
  have hL0 : (L : ℝ) ≠ 0 := by
    rw [hLr]
    have : (0 : ℝ) < 65536 * Q * k := by linarith
    exact this.ne'
  have hxK : 2 * Real.pi / (L : ℝ) * (Q * k) = Real.pi / 32768 := by
    rw [hLr]
    field_simp
    ring
  have eB : 2 * Real.pi * 2 / ((L : ℝ) * μ) = 2 * (2 * Real.pi / L) * (1 / μ) := by
    field_simp
  have eC : (16 : ℝ) / μ = 16 * (1 / μ) := by ring
  rw [eB, eC]
  have hv : 1 / μ ≤ 1000 * k := by
    rw [div_le_iff₀ hμ0]
    have := mul_le_mul_of_nonneg_left hμ (by positivity : (0 : ℝ) ≤ 1000 * k)
    have e : 1000 * (k : ℝ) * (1 / (1000 * k)) = 1 := by field_simp
    linarith
  have hv0 : 0 ≤ 1 / μ := by positivity
  generalize hx : 2 * Real.pi / (L : ℝ) = x at hxK ⊢
  generalize hvd : 1 / μ = v at hv hv0 ⊢
  have hx0 : 0 < x := by
    by_contra h
    rw [not_lt] at h
    have : x * (Q * k) ≤ 0 :=
      mul_nonpos_of_nonpos_of_nonneg h (le_trans (by positivity) hK)
    linarith
  have hx9 : x * (k : ℝ) ^ 9 ≤ 1 / 10 ^ 44 := by
    have h1 : x * (10 ^ 40 * (k : ℝ) ^ 9) ≤ x * (Q * k) := mul_le_mul_of_nonneg_left hK hx0.le
    rw [hxK] at h1
    have h2 : Real.pi / 32768 ≤ 1 / 10 ^ 4 := by
      rw [div_le_div_iff₀ (by norm_num) (by norm_num)]
      linarith
    nlinarith
  have hk9 : (1 : ℝ) ≤ (k : ℝ) ^ 9 := one_le_pow₀ hk1
  have hxs : x ≤ 1 / 10 ^ 44 := by nlinarith
  -- the three terms, times `k³`
  have hA : (k : ℝ) ^ 3 * (1 / (10 ^ 20 * (k : ℝ) ^ 3)) = 1 / 10 ^ 20 := by
    field_simp
  have hB : (k : ℝ) ^ 3 * (2 * x * v) ^ 2 ≤ 1 / 10 ^ 40 := by
    have h1 : x * v ≤ x * (1000 * k) := mul_le_mul_of_nonneg_left hv hx0.le
    have h2 : (2 * x * v) ^ 2 ≤ (2 * (x * (1000 * k))) ^ 2 :=
      pow_le_pow_left₀ (by positivity) (by linarith) 2
    have h3 : (k : ℝ) ^ 3 * (2 * (x * (1000 * k))) ^ 2 = 4 * 10 ^ 6 * ((x * (k : ℝ) ^ 5) * x) := by
      ring
    have h4 : x * (k : ℝ) ^ 5 ≤ 1 / 10 ^ 44 := by
      have : (k : ℝ) ^ 5 ≤ (k : ℝ) ^ 9 := pow_le_pow_right₀ hk1 (by norm_num)
      have := mul_le_mul_of_nonneg_left this hx0.le
      linarith
    have h5 : (x * (k : ℝ) ^ 5) * x ≤ 1 / 10 ^ 44 * (1 / 10 ^ 44) :=
      mul_le_mul h4 hxs hx0.le (by norm_num)
    have h6 := mul_le_mul_of_nonneg_left h2 (by positivity : (0 : ℝ) ≤ (k : ℝ) ^ 3)
    rw [h3] at h6
    have h7 : (4 : ℝ) * 10 ^ 6 * (1 / 10 ^ 44 * (1 / 10 ^ 44)) ≤ 1 / 10 ^ 40 := by norm_num
    linarith
  have hτx : τ * x ^ 2 ≤ 7 / 10 * x := by
    have h1 : τ * x ^ 2 ≤ 7000 * (Q * k) * x ^ 2 := by
      have := mul_le_mul_of_nonneg_right hτ (sq_nonneg x)
      linarith [show (7000 : ℝ) * Q * k * x ^ 2 = 7000 * (Q * k) * x ^ 2 by ring]
    have h2 : 7000 * (Q * k) * x ^ 2 = 7000 * (Real.pi / 32768) * x := by
      rw [← hxK]
      ring
    have h3 : 7000 * (Real.pi / 32768) ≤ 7 / 10 := by linarith
    calc τ * x ^ 2 ≤ 7000 * (Q * k) * x ^ 2 := h1
      _ = 7000 * (Real.pi / 32768) * x := h2
      _ ≤ 7 / 10 * x := mul_le_mul_of_nonneg_right h3 hx0.le
  have hbr : 4 * (10 ^ 20 * (k : ℝ) ^ 3) + 4 + 16 * v * (4 * (10 ^ 20 * (k : ℝ) ^ 3) + 2)
      ≤ 10 ^ 25 * (k : ℝ) ^ 4 := by
    have hk3 : (1 : ℝ) ≤ (k : ℝ) ^ 3 := one_le_pow₀ hk1
    have hk34 : (k : ℝ) ^ 3 ≤ (k : ℝ) ^ 4 := pow_le_pow_right₀ hk1 (by norm_num)
    have hk14 : (1 : ℝ) ≤ (k : ℝ) ^ 4 := one_le_pow₀ hk1
    have hk4 : (k : ℝ) ≤ (k : ℝ) ^ 4 := by
      calc (k : ℝ) = (k : ℝ) ^ 1 := (pow_one _).symm
        _ ≤ (k : ℝ) ^ 4 := pow_le_pow_right₀ hk1 (by norm_num)
    have h1 : 16 * v * (4 * (10 ^ 20 * (k : ℝ) ^ 3) + 2)
        ≤ 16 * (1000 * k) * (4 * (10 ^ 20 * (k : ℝ) ^ 3) + 2) :=
      mul_le_mul_of_nonneg_right (by linarith) (by positivity)
    have e : 16 * (1000 * (k : ℝ)) * (4 * (10 ^ 20 * (k : ℝ) ^ 3) + 2)
        = 64 * 10 ^ 23 * (k : ℝ) ^ 4 + 32000 * k := by ring
    linarith
  have hC : (k : ℝ) ^ 3 * (τ * x ^ 2 * (4 * (10 ^ 20 * (k : ℝ) ^ 3) + 4
      + 16 * v * (4 * (10 ^ 20 * (k : ℝ) ^ 3) + 2))) ≤ 7 / 10 ^ 20 := by
    have hb0 : 0 ≤ 4 * (10 ^ 20 * (k : ℝ) ^ 3) + 4
        + 16 * v * (4 * (10 ^ 20 * (k : ℝ) ^ 3) + 2) := by positivity
    have h1 := mul_le_mul hτx hbr hb0 (by positivity)
    have h2 : (k : ℝ) ^ 3 * (7 / 10 * x * (10 ^ 25 * (k : ℝ) ^ 4))
        = 7 * 10 ^ 24 * (x * (k : ℝ) ^ 9) / (k : ℝ) ^ 2 := by
      field_simp
    have h3 : 7 * 10 ^ 24 * (x * (k : ℝ) ^ 9) / (k : ℝ) ^ 2 ≤ 7 * 10 ^ 24 * (x * (k : ℝ) ^ 9) :=
      div_le_self (by positivity) (one_le_pow₀ hk1)
    have h4 := mul_le_mul_of_nonneg_left h1 (by positivity : (0 : ℝ) ≤ (k : ℝ) ^ 3)
    calc _ ≤ (k : ℝ) ^ 3 * (7 / 10 * x * (10 ^ 25 * (k : ℝ) ^ 4)) := h4
      _ = 7 * 10 ^ 24 * (x * (k : ℝ) ^ 9) / (k : ℝ) ^ 2 := h2
      _ ≤ 7 * 10 ^ 24 * (x * (k : ℝ) ^ 9) := h3
      _ ≤ 7 * 10 ^ 24 * (1 / 10 ^ 44) := mul_le_mul_of_nonneg_left hx9 (by norm_num)
      _ = 7 / 10 ^ 20 := by norm_num
  -- the denominator
  have hcos := sq_div_four_le_one_sub_cos (δ := Real.pi / (120000 * k))
    (by
      rw [abs_of_pos (by positivity), div_le_iff₀ (by positivity)]
      nlinarith)
  have hδ2 : (68 : ℝ) / 10 ^ 11 ≤ (Real.pi / (120000 * k)) ^ 2 * (k : ℝ) ^ 2 := by
    have e : (Real.pi / (120000 * k)) ^ 2 * (k : ℝ) ^ 2 = Real.pi ^ 2 / 14400000000 := by
      field_simp
      ring
    rw [e]
    have : (9.8596 : ℝ) ≤ Real.pi ^ 2 := by nlinarith
    linarith
  have hD : (68 : ℝ) / 10 ^ 11 / 4 ≤ (1 - Real.cos (Real.pi / (120000 * k))) * (k : ℝ) ^ 2 := by
    have := mul_le_mul_of_nonneg_right hcos (by positivity : (0 : ℝ) ≤ (k : ℝ) ^ 2)
    have e : (Real.pi / (120000 * k)) ^ 2 / 4 * (k : ℝ) ^ 2
        = (Real.pi / (120000 * k)) ^ 2 * (k : ℝ) ^ 2 / 4 := by ring
    linarith
  have hDpos : 0 < 1 - Real.cos (Real.pi / (120000 * k)) := by
    have h0 : 0 < (1 - Real.cos (Real.pi / (120000 * k))) * (k : ℝ) ^ 2 :=
      lt_of_lt_of_le (by norm_num) hD
    exact (mul_pos_iff_of_pos_right (by positivity)).1 h0
  rw [← mul_div_assoc, div_le_div_iff₀ hDpos (by positivity)]
  have hk2 : (0 : ℝ) < (k : ℝ) ^ 2 := by positivity
  refine le_of_mul_le_mul_right ?_ hk2
  have hsum : (k : ℝ) ^ 3 * (1 / (10 ^ 20 * (k : ℝ) ^ 3) + (2 * x * v) ^ 2
      + τ * x ^ 2 * (4 * (10 ^ 20 * (k : ℝ) ^ 3) + 4
        + 16 * v * (4 * (10 ^ 20 * (k : ℝ) ^ 3) + 2)))
      ≤ 1 / 10 ^ 20 + 1 / 10 ^ 40 + 7 / 10 ^ 20 := by
    rw [mul_add, mul_add, hA]
    linarith
  have e : 3 * (1 / (10 ^ 20 * (k : ℝ) ^ 3) + (2 * x * v) ^ 2
      + τ * x ^ 2 * (4 * (10 ^ 20 * (k : ℝ) ^ 3) + 4
        + 16 * v * (4 * (10 ^ 20 * (k : ℝ) ^ 3) + 2)))
        * (10 ^ 6 * k) * (k : ℝ) ^ 2
      = 3 * 10 ^ 6 * ((k : ℝ) ^ 3 * (1 / (10 ^ 20 * (k : ℝ) ^ 3) + (2 * x * v) ^ 2
      + τ * x ^ 2 * (4 * (10 ^ 20 * (k : ℝ) ^ 3) + 4
        + 16 * v * (4 * (10 ^ 20 * (k : ℝ) ^ 3) + 2)))) := by
    ring
  rw [e]
  linarith

/-! ### The gate's geometry along the family -/

/-- **Near the meeting** every axis is within the inner gate. In units of `Q k` sites and of
the angle `π/32768` per unit: if the clock's relative start is `c = r τ`, the reading time `y`
is within `τ/(W k)` of the meeting time `τ`, the velocity's error is `d`, and
`60000 (|c|/W + 152 τ/10⁷) ≤ 32768`, then the relative angle is at most `π/(60000 k)`. -/
theorem fam_near_bound {k d r c τ y W : ℝ} (hk : 1 ≤ k) (hd : |d| ≤ 151 / (10 ^ 7 * k))
    (hr : r * τ = c) (hτ0 : 0 < τ) (hW : 1000 ≤ W)
    (hc : 60000 * (|c| / W + 152 * τ / 10 ^ 7) ≤ 32768) (hy : |y - τ| ≤ τ / (W * k)) :
    |d * (Real.pi / 32768 * y) + r * (Real.pi / 32768 * (y - τ))|
      ≤ Real.pi / (20000 * k) - 2 * (Real.pi / (60000 * k)) := by
  have hk0 : 0 < k := by linarith
  have hW0 : 0 < W := by linarith
  have hπ := Real.pi_pos
  have hτk : τ / (W * k) ≤ τ / 1000 :=
    div_le_div_of_nonneg_left hτ0.le (by norm_num) (by nlinarith)
  have hy1 : y ≤ τ + τ / 1000 := by linarith [(abs_le.1 hy).2]
  have hy0 : 0 ≤ y := by linarith [(abs_le.1 hy).1]
  have hA : |d * (Real.pi / 32768 * y)|
      ≤ 151 / (10 ^ 7 * k) * (Real.pi / 32768 * (τ + τ / 1000)) := by
    rw [abs_mul, abs_of_nonneg (by positivity : 0 ≤ Real.pi / 32768 * y)]
    exact mul_le_mul hd (mul_le_mul_of_nonneg_left hy1 (by positivity)) (by positivity)
      (by positivity)
  have hrτ : |r| * τ = |c| := by
    rw [← abs_of_pos hτ0, ← abs_mul, hr]
  have hB : |r * (Real.pi / 32768 * (y - τ))| ≤ Real.pi * |c| / (32768 * W * k) := by
    rw [abs_mul, abs_mul, abs_of_pos (by positivity : (0 : ℝ) < Real.pi / 32768)]
    calc |r| * (Real.pi / 32768 * |y - τ|) ≤ |r| * (Real.pi / 32768 * (τ / (W * k))) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hy (by positivity))
            (abs_nonneg _)
      _ = Real.pi * (|r| * τ) / (32768 * W * k) := by
          field_simp
      _ = Real.pi * |c| / (32768 * W * k) := by rw [hrτ]
  refine (abs_add_le _ _).trans ?_
  have e1 : 151 / (10 ^ 7 * k) * (Real.pi / 32768 * (τ + τ / 1000))
      = Real.pi / k * (151 * 1001 / (10 ^ 7 * 32768 * 1000) * τ) := by
    field_simp
    ring
  have e2 : Real.pi * |c| / (32768 * W * k) = Real.pi / k * (|c| / W / 32768) := by
    field_simp
  have e3 : Real.pi / (20000 * k) - 2 * (Real.pi / (60000 * k)) = Real.pi / k * (1 / 60000) := by
    field_simp
    ring
  rw [e1] at hA
  rw [e2] at hB
  rw [e3]
  have hnum : 151 * 1001 / (10 ^ 7 * 32768 * 1000) * τ + |c| / W / 32768 ≤ 1 / 60000 := by
    linarith
  have := mul_le_mul_of_nonneg_left hnum (by positivity : 0 ≤ Real.pi / k)
  linarith

/-- **Before the meeting** one axis is outside the outer gate: for `0 ≤ y ≤ τ − τ/(D k)`,
`|c| ≤ 30000` and `32768 < 12000 (|c|/D − 151 τ/10⁷)`, the relative angle is more than
`π/(12000 k)` and at most `π`. -/
theorem fam_apart_bound {k d r c τ y D : ℝ} (hk : 1 ≤ k) (hd : |d| ≤ 151 / (10 ^ 7 * k))
    (hr : r * τ = c) (hτ0 : 0 < τ) (hτ : τ ≤ 6144) (hc : |c| ≤ 30000) (hD1 : 1 ≤ D)
    (hap : 32768 < 12000 * (|c| / D - 151 * τ / 10 ^ 7)) (hy0 : 0 ≤ y)
    (hy : y ≤ τ - τ / (D * k)) :
    Real.pi / (20000 * k) + 2 * (Real.pi / (60000 * k))
        < |d * (Real.pi / 32768 * y) + r * (Real.pi / 32768 * (y - τ))|
      ∧ |d * (Real.pi / 32768 * y) + r * (Real.pi / 32768 * (y - τ))| ≤ Real.pi := by
  have hk0 : 0 < k := by linarith
  have hπ := Real.pi_pos
  have hD0 : 0 < D := by linarith
  have hDk : 0 < D * k := by positivity
  have hyτ : y ≤ τ := hy.trans (by
    have : 0 ≤ τ / (D * k) := by positivity
    linarith)
  have hA : |d * (Real.pi / 32768 * y)| ≤ 151 / (10 ^ 7 * k) * (Real.pi / 32768 * τ) := by
    rw [abs_mul, abs_of_nonneg (by positivity : 0 ≤ Real.pi / 32768 * y)]
    exact mul_le_mul hd (mul_le_mul_of_nonneg_left hyτ (by positivity))
      (by positivity) (by positivity)
  have hrτ : |r| * τ = |c| := by
    rw [← abs_of_pos hτ0, ← abs_mul, hr]
  have hBe : |r * (Real.pi / 32768 * (y - τ))| = |r| * (Real.pi / 32768 * (τ - y)) := by
    rw [abs_mul, abs_mul, abs_of_pos (by positivity : (0 : ℝ) < Real.pi / 32768), abs_sub_comm,
      abs_of_nonneg (by linarith : (0 : ℝ) ≤ τ - y)]
  have hB0 : Real.pi / k * (|c| / D / 32768) ≤ |r| * (Real.pi / 32768 * (τ - y)) := by
    calc Real.pi / k * (|c| / D / 32768) = Real.pi * (|r| * τ) / (32768 * (D * k)) := by
          rw [hrτ]
          field_simp
      _ = |r| * (Real.pi / 32768 * (τ / (D * k))) := by
          field_simp
      _ ≤ |r| * (Real.pi / 32768 * (τ - y)) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (by linarith) (by positivity))
            (abs_nonneg _)
  have hB1 : |r| * (Real.pi / 32768 * (τ - y)) ≤ Real.pi * 30000 / 32768 := by
    calc |r| * (Real.pi / 32768 * (τ - y)) ≤ |r| * (Real.pi / 32768 * τ) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (by linarith) (by positivity))
            (abs_nonneg _)
      _ = Real.pi / 32768 * (|r| * τ) := by ring
      _ = Real.pi / 32768 * |c| := by rw [hrτ]
      _ ≤ Real.pi / 32768 * 30000 := mul_le_mul_of_nonneg_left hc (by positivity)
      _ = Real.pi * 30000 / 32768 := by ring
  have hlow := abs_sub_abs_le_abs_sub (r * (Real.pi / 32768 * (y - τ)))
    (-(d * (Real.pi / 32768 * y)))
  rw [abs_neg, sub_neg_eq_add, add_comm (r * (Real.pi / 32768 * (y - τ)))] at hlow
  have hup := abs_add_le (d * (Real.pi / 32768 * y)) (r * (Real.pi / 32768 * (y - τ)))
  have eA : 151 / (10 ^ 7 * k) * (Real.pi / 32768 * τ)
      = Real.pi / k * (151 * τ / (10 ^ 7 * 32768)) := by
    field_simp
  have eW : Real.pi / (20000 * k) + 2 * (Real.pi / (60000 * k)) = Real.pi / k * (1 / 12000) := by
    field_simp
    ring
  rw [eA] at hA
  rw [hBe] at hlow hup
  have hπk : 0 < Real.pi / k := by positivity
  have hX : 1 / 12000 < (|c| / D - 151 * τ / 10 ^ 7) / 32768 := by
    rw [lt_div_iff₀ (by norm_num)]
    linarith
  have h2 := mul_lt_mul_of_pos_left hX hπk
  have e2 : Real.pi / k * ((|c| / D - 151 * τ / 10 ^ 7) / 32768)
      = Real.pi / k * (|c| / D / 32768) - Real.pi / k * (151 * τ / (10 ^ 7 * 32768)) := by ring
  have h3 : Real.pi / k * (151 * τ / (10 ^ 7 * 32768))
      ≤ Real.pi * (151 * 6144 / (10 ^ 7 * 32768)) :=
    mul_le_mul (div_le_self hπ.le hk) (by
      have : 151 * τ ≤ 151 * 6144 := by linarith
      exact div_le_div_of_nonneg_right this (by norm_num)) (by positivity) hπ.le
  refine ⟨?_, ?_⟩
  · rw [eW]
    linarith
  · have h4 : Real.pi * 30000 / 32768 + Real.pi * (151 * 6144 / (10 ^ 7 * 32768)) ≤ Real.pi := by
      have e : Real.pi * 30000 / 32768 + Real.pi * (151 * 6144 / (10 ^ 7 * 32768))
          = Real.pi * (30000 / 32768 + 151 * 6144 / (10 ^ 7 * 32768)) := by ring
      rw [e]
      exact mul_le_of_le_one_right hπ.le (by norm_num)
    linarith

/-! ### One moving clock of the family -/

/-- The bound, in units of `Q`, on a moving clock's count of the family: the gate's crossing,
three and a half ticks, the window before the meeting and the rate's error. -/
def famMovB (τ D W : ℝ) : ℝ :=
  2 * Real.pi * (6 * (16 / 10) * τ * (1 / D - 1 / W) + 7 / 2) / 16 + 4 / 5 * τ / D
    + τ / 10 ^ 6

theorem famMovB_reception : famMovB 3840 1500 32000 ≤ 13 := by
  have hπ := Real.pi_lt_d2
  unfold famMovB
  norm_num
  linarith

theorem famMovB_fifth : famMovB 5120 2800 32000 ≤ 13 := by
  have hπ := Real.pi_lt_d2
  unfold famMovB
  norm_num
  linarith

section Count

variable {L : ℕ} [NeZero L] {a b : ℕ}

/-- The site `Q k · c` of a moving clock of the family. -/
def famMovSite (L Q k : ℕ) (c : Fin 3 → ℤ) : Fin 3 → ZMod L :=
  fun l => ((((Q * k : ℕ) : ℤ) * c l : ℤ) : ZMod L)

/-- The family's moving clock's packet is not zero. -/
theorem famMovDevice_ne_zero {Q k : ℕ} (hk : 1 ≤ k) (hQ : 10 ^ 40 * k ^ 8 ≤ Q)
    (hL : L = 65536 * Q * k) :
    (WithLp.toLp 2 (devicePacketD (L := L) (fun i : Fin 3 => pauli 0 ⊗ₖ pauli i)
      (pauli 2 ⊗ₖ (1 : Matrix (Fin 2) (Fin 2) ℂ)) 2 (famMovMu k) (famMovMu k + 16 / (Q : ℝ))
      chartSpinor (boxWindowD (fastLo Q 0) (fun _ : Fin 3 => famDevN k))
      (flatDeviceAmpD L 2 (famMovMu k) (famMovMu k + 16 / (Q : ℝ)) (fastLo Q 0)
        (fun _ : Fin 3 => famDevN k)) 0) :
        EuclideanSpace ℂ (((Fin 3 → ZMod L) × (Fin 2 × Fin 2)) × Fin 2)) ≠ 0 :=
  flatDevicePacketD_ne_zero cliffordThree chartSpinor_fixed star_chartSpinor_dotProduct
    (famMovMu_pos hk) (add_pos_of_pos_of_nonneg (famMovMu_pos hk) (by positivity)) _
    (fun _ => by unfold famDevN; positivity) (fun _ => famDevN_lt hk hQ hL) 0

set_option maxHeartbeats 4000000 in
/-- ★★ **One moving clock of the family.** The lattice `L = 65536 Q k`, `Q ≥ 10⁴⁰ k⁸`; the
messenger `j` of the family (UD-343); the moving clock of UD-329 rescaled (momentum `κ/k`, rest
energies `π/(2048 k)` and `π/(2048 k) + 16/Q`, `10²⁰ k³` momenta per axis), started at
`Q k · c` where `famRelV j · τ = c`, so the messenger meets it at `T = τ Q k`; the gate "not
within `π/(20000 k)` on every axis" times the level swap. The window `W` and the lead `D` are
constrained by the gate's geometry (`fam_near_bound`, `fam_apart_bound`). At every reading time
within `T/(W k)` of `T` the pointer has a tick count `N` whose product with the rest tick
`2π/(16/Q)` is within `Q · famMovB τ D W` of `(4/5) T`. -/
theorem torus_family_moving_count {Q k τ D W : ℕ} (hk : 1 ≤ k) (hQ : 10 ^ 40 * k ^ 8 ≤ Q)
    (hL : L = 65536 * Q * k) (j : Fin 4) (e₁ : (Fin 3 → ZMod L) × (Fin 2 × Fin 2) ≃ Fin (a + 1))
    (e₂ : ((Fin 3 → ZMod L) × (Fin 2 × Fin 2)) × Fin 2 ≃ Fin (b + 1)) (cv : Fin 3 → ℤ)
    (hτ0 : 0 < τ) (hτ : τ ≤ 6144) (hcv : ∀ l, famRelV j l * τ = (cv l : ℝ))
    (hsn : ∀ l, 60000 * (|(cv l : ℝ)| / W + 152 * τ / 10 ^ 7) ≤ 32768)
    (i₀ : Fin 3) (hci : |(cv i₀ : ℝ)| ≤ 30000) (hD1 : 1 ≤ D) (hDW : D ≤ W) (hW : 1000 ≤ W)
    (hap : 32768 < 12000 * (|(cv i₀ : ℝ)| / D - 151 * τ / 10 ^ 7)) {t : ℝ}
    (ht1 : (τ : ℝ) * Q * k - (τ : ℝ) * Q * k / (W * k) ≤ t)
    (ht2 : t ≤ (τ : ℝ) * Q * k + (τ : ℝ) * Q * k / (W * k)) :
    ∃ N : ℕ, IsTickCount {x : EchoSigma (a * (b + 1) + b) | x.2 ∈ readyArc 2}
        {x : EchoSigma (a * (b + 1) + b) | x.2 ∈ displayArc}
        (fun s => coincFlow e₁ e₂
          (latticeDiracHam (L := L) (fun i : Fin 3 => pauli 0 ⊗ₖ pauli i)
            (pauli 2 ⊗ₖ (1 : Matrix (Fin 2) (Fin 2) ℂ)) 2 (famMu k))
          (deviceHamD (L := L) (fun i : Fin 3 => pauli 0 ⊗ₖ pauli i)
            (pauli 2 ⊗ₖ (1 : Matrix (Fin 2) (Fin 2) ℂ)) 2 (famMovMu k)
            (famMovMu k + 16 / (Q : ℝ))) 0
          (gateOp (Prod.fst : (Fin 3 → ZMod L) × (Fin 2 × Fin 2) → Fin 3 → ZMod L)
            (shiftedDeviceSiteD (S := Fin 2 × Fin 2) (famMovSite L Q k cv))
            (fun k' k'' => ¬ torusNear L (fun _ => Real.pi / (20000 * k)) k' k'')
            (levelSwap ((Fin 3 → ZMod L) × (Fin 2 × Fin 2))))
          trainF_periodic (scaledTrainF_periodic (16 / (10 * (Q : ℝ)))) contDiff_trainF
          (contDiff_scaledTrainF (16 / (10 * (Q : ℝ)))) s
          ((idxArenaEquiv (prodIdx e₁ e₂)
            (prodRay (Projectivization.mk ℂ _ (famPacket_ne_zero hk hQ hL j))
              (Projectivization.mk ℂ _ (famMovDevice_ne_zero hk hQ hL))), arrivalFibre),
            ((((1 / 12 : ℝ) : CircleFibre)), (0 : AddCircle (1 : ℝ))))) t N
      ∧ |(N : ℝ) * (2 * Real.pi / (16 / (Q : ℝ))) - 4 / 5 * ((τ : ℝ) * Q * k)|
          ≤ Q * famMovB τ D W := by
  have hk1 : (1 : ℝ) ≤ k := by exact_mod_cast hk
  have hk0 : (0 : ℝ) < k := by linarith
  have hQr : (10 : ℝ) ^ 40 * (k : ℝ) ^ 8 ≤ Q := by exact_mod_cast hQ
  have hk8 : (1 : ℝ) ≤ (k : ℝ) ^ 8 := one_le_pow₀ hk1
  have hQ0 : (0 : ℝ) < Q := lt_of_lt_of_le (by positivity) hQr
  have hQk : (0 : ℝ) < Q * k := by positivity
  have hQ1 : 1 ≤ Q := by
    have : 1 ≤ 10 ^ 40 * k ^ 8 := Nat.one_le_iff_ne_zero.2 (by positivity)
    omega
  have hLr : (L : ℝ) = 65536 * Q * k := by rw [hL]; push_cast; ring
  have hL0 : (L : ℝ) ≠ 0 := by rw [hLr]; positivity
  have hπ := Real.pi_lt_d2
  have hπ1 := Real.pi_gt_d2
  have hπ0 := Real.pi_pos
  have hτr : (τ : ℝ) ≤ 6144 := by exact_mod_cast hτ
  have hτ0r : (0 : ℝ) < τ := by exact_mod_cast hτ0
  have hD1r : (1 : ℝ) ≤ D := by exact_mod_cast hD1
  have hDk : (0 : ℝ) < D * k := by positivity
  have hWr : (1000 : ℝ) ≤ W := by exact_mod_cast hW
  have hDWr : (D : ℝ) ≤ W := by exact_mod_cast hDW
  have hWk : (1000 : ℝ) ≤ W * k := by nlinarith
  set T : ℝ := (τ : ℝ) * Q * k with hT
  have hT0 : 0 < T := by positivity
  have hμ := famMovMu_pos hk
  have hμlo := one_div_le_famMovMu hk
  -- the rest splitting and the profile
  have hΔ0 : (0 : ℝ) < 16 / (Q : ℝ) := by positivity
  have hΔQ : 16 / (Q : ℝ) * Q = 16 := by field_simp
  have hΔμ : 16 / (Q : ℝ) ≤ 1 / (10 ^ 12 * (k : ℝ) ^ 2) := by
    rw [div_le_div_iff₀ hQ0 (by positivity)]
    have : (k : ℝ) ^ 2 ≤ (k : ℝ) ^ 8 := pow_le_pow_right₀ hk1 (by norm_num)
    nlinarith
  have hΔ : 16 / (Q : ℝ) ≤ famMovMu k / (10 ^ 9 * k) := by
    have h1 : 1 / (10 ^ 12 * (k : ℝ) ^ 2) = 1 / (1000 * (k : ℝ)) / (10 ^ 9 * k) := by
      field_simp
      ring
    have h2 : 1 / (1000 * (k : ℝ)) / (10 ^ 9 * k) ≤ famMovMu k / (10 ^ 9 * k) :=
      div_le_div_of_nonneg_right hμlo (by positivity)
    linarith
  have hΔμ9 : 16 / (Q : ℝ) / famMovMu k ≤ 1 / 10 ^ 9 := by
    rw [div_le_iff₀ hμ]
    have : famMovMu k / (10 ^ 9 * k) ≤ famMovMu k / 10 ^ 9 :=
      div_le_div_of_nonneg_left hμ.le (by norm_num) (by nlinarith)
    have e : 1 / 10 ^ 9 * famMovMu k = famMovMu k / 10 ^ 9 := by ring
    linarith
  have hg0 : (0 : ℝ) < 16 / (10 * (Q : ℝ)) := by positivity
  have hgΔ : 16 / (10 * (Q : ℝ)) = 16 / (Q : ℝ) / 10 := by
    field_simp
  obtain ⟨hRlo, hRhi⟩ := famMovRate_mem hk hΔ0 hΔ
  have hR : 0 < latticeED 2 (famMovMu k + 16 / (Q : ℝ)) (famMom k 0)
      - latticeED 2 (famMovMu k) (famMom k 0) := by linarith
  have hd6 : 1 / (10 ^ 6 * (k : ℝ)) ≤ 1 / 10 ^ 6 :=
    div_le_div_of_nonneg_left (by norm_num) (by norm_num) (by nlinarith)
  have hR81 : latticeED 2 (famMovMu k + 16 / (Q : ℝ)) (famMom k 0)
      - latticeED 2 (famMovMu k) (famMom k 0) ≤ 81 / 100 * (16 / (Q : ℝ)) := by
    have := mul_le_mul_of_nonneg_right hd6 hΔ0.le
    nlinarith
  -- the lattice spacing in angle
  have hx0 : 0 < 2 * Real.pi / (L : ℝ) := by rw [hLr]; positivity
  have hxQ : 2 * Real.pi / (L : ℝ) * (Q * k) = Real.pi / 32768 := by
    rw [hLr]
    field_simp
    ring
  have hxs' : ∀ s : ℝ, 2 * Real.pi / (L : ℝ) * s = Real.pi / 32768 * (s / (Q * k)) :=
    fun s => by
      rw [← hxQ]
      field_simp
  have hK : (10 : ℝ) ^ 40 * (k : ℝ) ^ 9 ≤ Q * k := by
    have := mul_le_mul_of_nonneg_right hQr hk0.le
    linarith [show (10 : ℝ) ^ 40 * (k : ℝ) ^ 8 * k = 10 ^ 40 * (k : ℝ) ^ 9 by ring]
  have hx9 : 2 * Real.pi / (L : ℝ) * (k : ℝ) ^ 9 ≤ 1 / 10 ^ 44 := by
    have h1 : 2 * Real.pi / (L : ℝ) * (10 ^ 40 * (k : ℝ) ^ 9)
        ≤ 2 * Real.pi / (L : ℝ) * (Q * k) := mul_le_mul_of_nonneg_left hK hx0.le
    rw [hxQ] at h1
    have h2 : Real.pi / 32768 ≤ 1 / 10 ^ 4 := by
      rw [div_le_div_iff₀ (by norm_num) (by norm_num)]
      linarith
    nlinarith
  -- cosines and widths
  have hδ1 : Real.pi / (120000 * k) ≤ 1 := by
    rw [div_le_iff₀ (by positivity)]
    nlinarith
  have hδ1' : Real.pi / (60000 * k) ≤ 1 := by
    rw [div_le_iff₀ (by positivity)]
    nlinarith
  have hγd : Real.cos (Real.pi / (120000 * k)) < 1 := by
    have h1 := sq_div_four_le_one_sub_cos (δ := Real.pi / (120000 * k))
      (by rw [abs_of_pos (by positivity)]; exact hδ1)
    have h2 : 0 < (Real.pi / (120000 * k)) ^ 2 / 4 := by positivity
    linarith
  have hγ : Real.cos (Real.pi / (60000 * k)) < 1 := by
    have h1 := sq_div_four_le_one_sub_cos (δ := Real.pi / (60000 * k))
      (by rw [abs_of_pos (by positivity)]; exact hδ1')
    have h2 : 0 < (Real.pi / (60000 * k)) ^ 2 / 4 := by positivity
    linarith
  have hδ'd : Real.pi / (120000 * k) ≤ Real.pi / (60000 * k) :=
    div_le_div_of_nonneg_left hπ0.le (by positivity) (by nlinarith)
  have hw2 : 2 * (Real.pi / (60000 * k)) ≤ Real.pi / (20000 * k) := by
    have e : 2 * (Real.pi / (60000 * k)) = Real.pi / (20000 * k) * (2 / 3) := by
      field_simp
      ring
    rw [e]
    have : 0 < Real.pi / (20000 * k) := by positivity
    linarith
  have hwπ : Real.pi / (20000 * k) + 2 * (Real.pi / (60000 * k)) ≤ Real.pi := by
    have a1 : Real.pi / (20000 * k) ≤ Real.pi / 20000 :=
      div_le_div_of_nonneg_left hπ0.le (by norm_num) (by linarith)
    have a2 : Real.pi / (60000 * k) ≤ Real.pi / 60000 :=
      div_le_div_of_nonneg_left hπ0.le (by norm_num) (by linarith)
    linarith
  have hwπ' : Real.pi / (20000 * k) - 2 * (Real.pi / (60000 * k)) ≤ Real.pi := by
    have : 0 ≤ Real.pi / (60000 * k) := by positivity
    linarith
  -- the windows
  have hwk := abs_angleZD_window_le (L := L) (fastLo Q j) (famMom k j)
    (fun l => famMom_eq_angle hk hQ1 hL j l) (famN k)
  have hwd := abs_angleZD_window_le (L := L) (fastLo Q 0) (famMom k 0)
    (fun l => famMom_eq_angle hk hQ1 hL 0 l) (famDevN k)
  -- the alignment
  obtain ⟨hAlo, hAhi⟩ := flatAlignD_mem (L := L) cliffordThree chartSpinor_fixed
    star_chartSpinor_dotProduct (J := 2) hμ
    (by linarith : famMovMu k ≤ famMovMu k + 16 / (Q : ℝ))
    (fastLo Q 0) (Nw := fun _ : Fin 3 => famDevN k) (fun _ => by unfold famDevN; positivity)
    (fun _ => famDevN_lt hk hQ hL)
  have hA99 : 99 / 100 ≤ flatAlignD (fun i : Fin 3 => pauli 0 ⊗ₖ pauli i)
      (pauli 2 ⊗ₖ (1 : Matrix (Fin 2) (Fin 2) ℂ)) L 2 (famMovMu k)
      (famMovMu k + 16 / (Q : ℝ)) chartSpinor (fastLo Q 0) (fun _ : Fin 3 => famDevN k) := by
    refine le_trans ?_ hAlo
    rw [add_sub_cancel_left]
    have h4 : 0 ≤ 16 / (Q : ℝ) / famMovMu k := by positivity
    nlinarith
  -- the relative velocity and the site
  have hcosval : ∀ (θ : ℝ) (i : Fin 3),
      Real.cos (θ - 2 * Real.pi * ((famMovSite L Q k cv i).val : ℝ) / L)
        = Real.cos (θ - 2 * Real.pi * ((((Q * k : ℕ) : ℤ) * cv i : ℤ) : ℝ) / L) :=
    fun θ i => cos_sub_intCast_val _ θ
  have hrel : ∀ (s : ℝ) (i : Fin 3),
      2 * Real.pi / L * groupVelD 2 (famMu k) (famMom k j) i * s
        - 2 * Real.pi / L * groupVelD 2 (famMovMu k) (famMom k 0) i * s
        - 2 * Real.pi * ((((Q * k : ℕ) : ℤ) * cv i : ℤ) : ℝ) / L
      = (groupVelD 2 (famMu k) (famMom k j) i - groupVelD 2 (famMovMu k) (famMom k 0) i
            - famRelV j i) * (Real.pi / 32768 * (s / (Q * k)))
        + famRelV j i * (Real.pi / 32768 * (s / (Q * k) - τ)) := fun s i => by
    have e1a : 2 * Real.pi * ((((Q * k : ℕ) : ℤ) * cv i : ℤ) : ℝ) / L
        = Real.pi / 32768 * (cv i : ℝ) := by
      rw [hLr]
      push_cast
      field_simp
      ring
    have e1 : 2 * Real.pi * ((((Q * k : ℕ) : ℤ) * cv i : ℤ) : ℝ) / L
        = famRelV j i * (Real.pi / 32768 * τ) := by
      rw [e1a, ← hcv i]
      ring
    rw [e1]
    linear_combination (groupVelD 2 (famMu k) (famMom k j) i
      - groupVelD 2 (famMovMu k) (famMom k 0) i) * hxs' s
  have hsplit : ∀ (s : ℝ) (i : Fin 3),
      2 * Real.pi / L * groupVelD 2 (famMu k) (famMom k j) i * s
        - (2 * Real.pi / L * groupVelD 2 (famMovMu k) (famMom k 0) i * s
          + 2 * Real.pi * ((famMovSite L Q k cv i).val : ℝ) / L)
      = 2 * Real.pi / L * groupVelD 2 (famMu k) (famMom k j) i * s
        - 2 * Real.pi / L * groupVelD 2 (famMovMu k) (famMom k 0) i * s
        - 2 * Real.pi * ((famMovSite L Q k cv i).val : ℝ) / L := fun s i => by ring
  -- the times
  have hTD0 : T / (W * k) ≤ T / (D * k) :=
    div_le_div_of_nonneg_left hT0.le hDk (by nlinarith)
  have hTDT : T / (D * k) ≤ T := div_le_self hT0.le (by nlinarith)
  have hta0 : (0 : ℝ) ≤ T - T / (D * k) := by linarith
  have hTle : T ≤ 6144 * (Q * k) := by
    rw [hT]
    have := mul_le_mul_of_nonneg_right hτr hQk.le
    linarith [show (τ : ℝ) * Q * k = τ * (Q * k) by ring]
  have hTW : T / (W * k) ≤ T / 1000 := div_le_div_of_nonneg_left hT0.le (by norm_num) hWk
  have htc7 : T + T / (W * k) ≤ 7000 * Q * k := by
    have : (7000 : ℝ) * Q * k = 7000 * (Q * k) := by ring
    linarith
  -- the clock's drift error
  have hεta : 2 * (16 / (10 * (Q : ℝ))) * (2 / (10 ^ 6 * k)) * (T - T / (D * k)) ≤ 40 / 1000 := by
    have e : 2 * (16 / (10 * (Q : ℝ))) * (2 / (10 ^ 6 * k)) * T = 64 / 10 ^ 7 * τ := by
      rw [hT]
      field_simp
      ring
    have h1 : 2 * (16 / (10 * (Q : ℝ))) * (2 / (10 ^ 6 * k)) * (T - T / (D * k))
        ≤ 2 * (16 / (10 * (Q : ℝ))) * (2 / (10 ^ 6 * k)) * T :=
      mul_le_mul_of_nonneg_left (by linarith) (by positivity)
    linarith
  have hεta0 : 0 ≤ 2 * (16 / (10 * (Q : ℝ))) * (2 / (10 ^ 6 * k)) * (T - T / (D * k)) := by
    positivity
  have hAl : 6 / 25 ≤ -2 * -(16 / (10 * (Q : ℝ)))
      * flatAlignD (fun i : Fin 3 => pauli 0 ⊗ₖ pauli i)
        (pauli 2 ⊗ₖ (1 : Matrix (Fin 2) (Fin 2) ℂ)) L 2 (famMovMu k)
        (famMovMu k + 16 / (Q : ℝ)) chartSpinor (fastLo Q 0) (fun _ : Fin 3 => famDevN k)
      / (latticeED 2 (famMovMu k + 16 / (Q : ℝ)) (famMom k 0)
        - latticeED 2 (famMovMu k) (famMom k 0)) := by
    rw [le_div_iff₀ hR, hgΔ]
    have := mul_le_mul_of_nonneg_left hA99 hΔ0.le
    nlinarith
  have hAu : -2 * -(16 / (10 * (Q : ℝ)))
      * flatAlignD (fun i : Fin 3 => pauli 0 ⊗ₖ pauli i)
        (pauli 2 ⊗ₖ (1 : Matrix (Fin 2) (Fin 2) ℂ)) L 2 (famMovMu k)
        (famMovMu k + 16 / (Q : ℝ)) chartSpinor (fastLo Q 0) (fun _ : Fin 3 => famDevN k)
      / (latticeED 2 (famMovMu k + 16 / (Q : ℝ)) (famMom k 0)
        - latticeED 2 (famMovMu k) (famMom k 0)) ≤ 1 / 4 := by
    rw [div_le_iff₀ hR, hgΔ]
    have := mul_le_mul_of_nonneg_left hAhi hΔ0.le
    nlinarith
  obtain ⟨N, hN, hb⟩ := torus_moving_clock_reading e₁ e₂ cliffordThree chartSpinor_fixed
    star_chartSpinor_dotProduct (J := 2) (μ := famMu k) (famMu_pos hk) (Jd := 2)
    (μ₀ := famMovMu k) (μ₁ := famMovMu k + 16 / (Q : ℝ)) hμ (by linarith) (G₁ := 0)
    Matrix.isHermitian_zero
    trainF_periodic (scaledTrainF_periodic (16 / (10 * (Q : ℝ)))) contDiff_trainF
    (contDiff_scaledTrainF (16 / (10 * (Q : ℝ))))
    (fastLo Q j) (Nw := fun _ => famN k) (fun _ => by unfold famN; positivity)
    (fun _ => famN_lt hk hQ hL)
    (famMom k j) (wk := fun _ => ((famN k : ℕ) : ℝ) * (2 * Real.pi / L))
    (fun _ => by positivity) hwk (famPacket_ne_zero hk hQ hL j)
    (fastLo Q 0) (Nd := fun _ => famDevN k) (fun _ => by unfold famDevN; positivity)
    (fun _ => famDevN_lt hk hQ hL)
    (famMom k 0) (wd := fun _ => ((famDevN k : ℕ) : ℝ) * (2 * Real.pi / L))
    (fun _ => by positivity) hwd
    (wsum := 3 * (((famDevN k : ℕ) : ℝ) * (2 * Real.pi / L)))
    (fun m hm => by
      rw [Fin.sum_univ_three]
      linarith [hwd m hm 0, hwd m hm 1, hwd m hm 2])
    (famMovSite L Q k cv) hR
    (θ := arrivalFibre) (ψ := ((((1 / 12 : ℝ) : CircleFibre)), (0 : AddCircle (1 : ℝ))))
    trainF_lift_zero (scaledTrainF_lift_zero _)
    (by rw [scaledTrainF_deriv_lift_zero]; linarith)
    (w := fun _ => Real.pi / (20000 * k)) (δ' := fun _ => Real.pi / (60000 * k))
    (δd := fun _ => Real.pi / (120000 * k))
    (c := fun s i => 2 * Real.pi / L * groupVelD 2 (famMovMu k) (famMom k 0) i * s)
    (fun _ => by positivity) (fun _ => hγd) (fun _ => hδ'd) (fun _ => hγ)
    (fun _ => hw2) (fun _ => hwπ)
    (δ₀ := 1 / 1000) (ε := 2 / (10 ^ 6 * k)) (ta := T - T / (D * k))
    (tb := T - T / (W * k)) (tc := T + T / (W * k))
    (by positivity)
    (by
      have a1 := flatTailD_fam_le hk hQ hL (by positivity) htc7
      have a2 := flatTailD_famDev_le hk hQ hL (μ := famMovMu k) hμlo (by positivity) htc7
      have a3 := flatTailD_famDev_le hk hQ hL (μ := famMovMu k + 16 / (Q : ℝ))
        (by linarith) (by positivity) htc7
      have e : (2 : ℝ) / (10 ^ 6 * k) = 1 / (10 ^ 6 * k) + 1 / (10 ^ 6 * k) := by ring
      rw [e]
      linarith)
    hta0 (by linarith) (by
      have : 0 ≤ T / (W * k) := by positivity
      linarith)
    (by
      rw [scaledTrainF_deriv_lift_zero, abs_neg, abs_of_pos hg0, add_sub_cancel_left]
      have hμ2 : 1 ≤ 10 ^ 6 * (k : ℝ) ^ 2 * famMovMu k ^ 2 := by
        have h1 : 1 ≤ 1000 * (k : ℝ) * famMovMu k := by
          have := mul_le_mul_of_nonneg_left hμlo (by positivity : (0 : ℝ) ≤ 1000 * k)
          have e : 1000 * (k : ℝ) * (1 / (1000 * k)) = 1 := by field_simp
          linarith
        nlinarith
      have h1 : 4 * 2 ^ 2 * (16 / (Q : ℝ)) / famMovMu k ^ 2
          ≤ 16 * (16 / (Q : ℝ)) * (10 ^ 6 * (k : ℝ) ^ 2) := by
        rw [div_le_iff₀ (pow_pos hμ 2)]
        calc 4 * 2 ^ 2 * (16 / (Q : ℝ)) = 16 * (16 / (Q : ℝ)) * 1 := by ring
          _ ≤ 16 * (16 / (Q : ℝ)) * (10 ^ 6 * (k : ℝ) ^ 2 * famMovMu k ^ 2) :=
              mul_le_mul_of_nonneg_left hμ2 (by positivity)
          _ = 16 * (16 / (Q : ℝ)) * (10 ^ 6 * (k : ℝ) ^ 2) * famMovMu k ^ 2 := by ring
      have hn : ((famDevN k : ℕ) : ℝ) = 10 ^ 20 * (k : ℝ) ^ 3 := by
        unfold famDevN
        push_cast
        ring
      have h2 : 4 * 2 ^ 2 * (16 / (Q : ℝ)) / famMovMu k ^ 2
            * (3 * (((famDevN k : ℕ) : ℝ) * (2 * Real.pi / L)))
          ≤ 16 * (16 / (Q : ℝ)) * (10 ^ 6 * (k : ℝ) ^ 2)
            * (3 * (10 ^ 20 * (k : ℝ) ^ 3 * (2 * Real.pi / L))) := by
        rw [hn]
        exact mul_le_mul h1 le_rfl (by positivity) (by positivity)
      have h3 := mul_le_mul hAhi h2 (by positivity) zero_le_one
      have h4 : (T - T / (D * k)) ^ 2 ≤ T ^ 2 := pow_le_pow_left₀ hta0 (by linarith) 2
      have h5 := mul_le_mul (mul_le_mul_of_nonneg_left h3 hg0.le) h4 (sq_nonneg _)
        (by positivity)
      refine h5.trans ?_
      have h6 : 16 / (10 * (Q : ℝ)) * (1 * (16 * (16 / (Q : ℝ)) * (10 ^ 6 * (k : ℝ) ^ 2)
            * (3 * (10 ^ 20 * (k : ℝ) ^ 3 * (2 * Real.pi / L))))) * T ^ 2
          = 16 / 10 * 16 * 16 * 10 ^ 6 * 3 * 10 ^ 20 * (τ : ℝ) ^ 2
            * (2 * Real.pi / L * (k : ℝ) ^ 7) := by
        rw [hT]
        field_simp
      rw [h6]
      have h7 : 2 * Real.pi / L * (k : ℝ) ^ 7 ≤ 1 / 10 ^ 44 := by
        have : (k : ℝ) ^ 7 ≤ (k : ℝ) ^ 9 := pow_le_pow_right₀ hk1 (by norm_num)
        nlinarith
      have h8 : (τ : ℝ) ^ 2 ≤ 6144 ^ 2 := pow_le_pow_left₀ hτ0r.le hτr 2
      have h9 := mul_le_mul h8 h7 (by positivity) (by positivity)
      nlinarith)
    (fun s _ _ i => by
      simp only [sub_self, Real.cos_zero]
      exact Real.cos_le_one _)
    (fun s hs0 hs i => by
      have hd := abs_groupVelD_levels_sub_le hμ
        (by linarith : famMovMu k ≤ famMovMu k + 16 / (Q : ℝ)) 2 (famMom k 0) i
      rw [abs_two, add_sub_cancel_left] at hd
      have hd' : |groupVelD 2 (famMovMu k + 16 / (Q : ℝ)) (famMom k 0) i
          - groupVelD 2 (famMovMu k) (famMom k 0) i| ≤ 4 / (10 ^ 9 * k) := by
        refine hd.trans ?_
        rw [div_le_iff₀ hμ]
        have : 4 / (10 ^ 9 * k) * famMovMu k = 4 * (famMovMu k / (10 ^ 9 * k)) := by ring
        linarith
      have hxs1 : 2 * Real.pi / (L : ℝ) * s ≤ 1 := by
        rw [hxs' s]
        have : s / ((Q : ℝ) * k) ≤ 7000 := by
          rw [div_le_iff₀ hQk]
          linarith
        nlinarith
      have hxs0 : 0 ≤ 2 * Real.pi / (L : ℝ) * s := mul_nonneg hx0.le hs0
      show Real.cos (Real.pi / (60000 * k) - Real.pi / (120000 * k))
        ≤ Real.cos (2 * Real.pi / L * groupVelD 2 (famMovMu k + 16 / (Q : ℝ)) (famMom k 0) i * s
          - 2 * Real.pi / L * groupVelD 2 (famMovMu k) (famMom k 0) i * s)
      rw [← Real.cos_abs (2 * Real.pi / L * groupVelD 2 (famMovMu k + 16 / (Q : ℝ))
          (famMom k 0) i * s - 2 * Real.pi / L * groupVelD 2 (famMovMu k) (famMom k 0) i * s)]
      refine Real.cos_le_cos_of_nonneg_of_le_pi (abs_nonneg _) (by
        have : 0 ≤ Real.pi / (120000 * k) := by positivity
        have : Real.pi / (60000 * k) ≤ Real.pi / 60000 :=
          div_le_div_of_nonneg_left hπ0.le (by norm_num) (by linarith)
        linarith) ?_
      rw [show 2 * Real.pi / L * groupVelD 2 (famMovMu k + 16 / (Q : ℝ)) (famMom k 0) i * s
            - 2 * Real.pi / L * groupVelD 2 (famMovMu k) (famMom k 0) i * s
          = 2 * Real.pi / L * s * (groupVelD 2 (famMovMu k + 16 / (Q : ℝ)) (famMom k 0) i
            - groupVelD 2 (famMovMu k) (famMom k 0) i) by ring, abs_mul, abs_of_nonneg hxs0]
      have h9 := mul_le_mul hxs1 hd' (abs_nonneg _) zero_le_one
      have h10 : (1 : ℝ) * (4 / (10 ^ 9 * k)) ≤ Real.pi / (60000 * k) - Real.pi / (120000 * k) := by
        have e : Real.pi / (60000 * k) - Real.pi / (120000 * k) = Real.pi / 120000 / k := by
          field_simp
          ring
        have e2 : (1 : ℝ) * (4 / (10 ^ 9 * k)) = 4 / 10 ^ 9 / k := by
          field_simp
        rw [e, e2]
        exact div_le_div_of_nonneg_right (by linarith) hk0.le
      linarith)
    (fun s hs0 hs => ⟨i₀, by
      have hy0 : 0 ≤ s / ((Q : ℝ) * k) := div_nonneg hs0 hQk.le
      have hy : s / ((Q : ℝ) * k) ≤ τ - τ / (D * k) := by
        rw [div_le_iff₀ hQk]
        have e : ((τ : ℝ) - τ / (D * k)) * (Q * k) = T - T / (D * k) := by
          rw [hT]
          ring
        linarith
      obtain ⟨h1, h2⟩ := fam_apart_bound hk1 (fam_rel_le hk j i₀) (hcv i₀) hτ0r hτr
        hci hD1r hap hy0 hy
      show Real.cos (2 * Real.pi / L * groupVelD 2 (famMu k) (famMom k j) i₀ * s
          - (2 * Real.pi / L * groupVelD 2 (famMovMu k) (famMom k 0) i₀ * s
            + 2 * Real.pi * ((famMovSite L Q k cv i₀).val : ℝ) / L))
        < Real.cos (Real.pi / (20000 * k) + 2 * (Real.pi / (60000 * k)))
      rw [hsplit, hcosval, hrel s i₀, ← Real.cos_abs
        ((groupVelD 2 (famMu k) (famMom k j) i₀ - groupVelD 2 (famMovMu k) (famMom k 0) i₀
            - famRelV j i₀) * (Real.pi / 32768 * (s / (Q * k)))
          + famRelV j i₀ * (Real.pi / 32768 * (s / (Q * k) - τ)))]
      exact Real.cos_lt_cos_of_nonneg_of_le_pi (by positivity) h2 h1⟩)
    (fun s hbs hs i => by
      have hy : |s / ((Q : ℝ) * k) - τ| ≤ τ / (W * k) := by
        have e : s / ((Q : ℝ) * k) - τ = (s - T) / (Q * k) := by
          rw [hT]
          field_simp
        have e2 : (τ : ℝ) / (W * k) * (Q * k) = T / (W * k) := by
          rw [hT]
          ring
        rw [e, abs_div, abs_of_pos hQk, div_le_iff₀ hQk, e2, abs_le]
        constructor <;> linarith
      have h1 := fam_near_bound hk1 (fam_rel_le hk j i) (hcv i) hτ0r hWr (hsn i) hy
      show Real.cos (Real.pi / (20000 * k) - 2 * (Real.pi / (60000 * k)))
        ≤ Real.cos (2 * Real.pi / L * groupVelD 2 (famMu k) (famMom k j) i * s
          - (2 * Real.pi / L * groupVelD 2 (famMovMu k) (famMom k 0) i * s
            + 2 * Real.pi * ((famMovSite L Q k cv i).val : ℝ) / L))
      rw [hsplit, hcosval, hrel s i, ← Real.cos_abs
        ((groupVelD 2 (famMu k) (famMom k j) i - groupVelD 2 (famMovMu k) (famMom k 0) i
            - famRelV j i) * (Real.pi / 32768 * (s / (Q * k)))
          + famRelV j i * (Real.pi / 32768 * (s / (Q * k) - τ)))]
      exact Real.cos_le_cos_of_nonneg_of_le_pi (abs_nonneg _) hwπ' h1)
    (by
      rw [scaledTrainF_deriv_lift_zero, abs_neg, abs_of_pos hg0]
      have e : 2 * (16 / (10 * (Q : ℝ))) * (2 / (10 ^ 6 * k))
            * (T + T / (W * k) - (T - T / (W * k)))
          = 128 / 10 ^ 7 * τ / (W * (k : ℝ)) := by
        rw [hT]
        field_simp
        ring
      rw [e, div_le_iff₀ (by positivity)]
      nlinarith)
    (by
      rw [scaledTrainF_deriv_lift_zero, abs_neg, abs_of_pos hg0,
        rep_coe_of_mem_Ioc ⟨by norm_num, by norm_num⟩]
      linarith)
    (by
      rw [scaledTrainF_deriv_lift_zero, abs_neg, abs_of_pos hg0,
        rep_coe_of_mem_Ioc ⟨by norm_num, by norm_num⟩]
      linarith)
    (by
      rw [scaledTrainF_deriv_lift_zero, abs_neg, abs_of_pos hg0,
        rep_coe_of_mem_Ioc ⟨by norm_num, by norm_num⟩]
      linarith)
    (by
      rw [scaledTrainF_deriv_lift_zero, abs_neg, abs_of_pos hg0,
        rep_coe_of_mem_Ioc ⟨by norm_num, by norm_num⟩]
      linarith)
    t ht1 ht2
  refine ⟨N, hN, ?_⟩
  rw [scaledTrainF_deriv_lift_zero, abs_neg, abs_of_pos hg0] at hb
  -- from the swing count to the reading
  set R := latticeED 2 (famMovMu k + 16 / (Q : ℝ)) (famMom k 0)
    - latticeED 2 (famMovMu k) (famMom k 0) with hRdef
  set ta := T - T / (D * k) with hta
  have hTDe : T / (D * k) = τ * Q / D := by
    rw [hT]
    field_simp
  have hT6 : T / (10 ^ 6 * k) = τ * Q / 10 ^ 6 := by
    rw [hT]
    field_simp
  have hr1 : 4 / 5 ≤ R / (16 / (Q : ℝ)) := by rw [le_div_iff₀ hΔ0]; linarith
  have hr2 : R / (16 / (Q : ℝ)) ≤ 4 / 5 + 1 / (10 ^ 6 * k) := by
    rw [div_le_iff₀ hΔ0]; linarith
  have k1 : |((N : ℝ) * (2 * Real.pi) - R * ta) / (16 / (Q : ℝ))|
      ≤ 2 * Real.pi * (6 * (16 / (10 * (Q : ℝ))) * (T - T / (W * k) - ta) + 7 / 2)
        / (16 / (Q : ℝ)) := by
    rw [abs_div, abs_of_pos hΔ0]
    exact div_le_div_of_nonneg_right hb hΔ0.le
  have hB1 : 2 * Real.pi * (6 * (16 / (10 * (Q : ℝ))) * (T - T / (W * k) - ta) + 7 / 2)
        / (16 / (Q : ℝ))
      = Q * (2 * Real.pi * (6 * (16 / 10) * τ * (1 / D - 1 / W) + 7 / 2) / 16) := by
    rw [hta, hT]
    field_simp
    ring
  have p1 := mul_le_mul_of_nonneg_right hr1 hta0
  have p2 := mul_le_mul_of_nonneg_right hr2 hta0
  rw [add_mul] at p2
  have p3 : 1 / (10 ^ 6 * (k : ℝ)) * ta ≤ 1 / (10 ^ 6 * k) * T :=
    mul_le_mul_of_nonneg_left (by linarith) (by positivity)
  have p4 : 1 / (10 ^ 6 * (k : ℝ)) * T = τ * Q / 10 ^ 6 := by
    rw [← hT6]
    ring
  have k2 : |R / (16 / (Q : ℝ)) * ta - 4 / 5 * T| ≤ 4 / 5 * (τ * Q / D) + τ * Q / 10 ^ 6 := by
    have e : T - ta = τ * Q / D := by rw [hta, hTDe]; ring
    rw [abs_le]
    constructor <;> linarith
  have eX : (N : ℝ) * (2 * Real.pi / (16 / (Q : ℝ))) - 4 / 5 * T
      = ((N : ℝ) * (2 * Real.pi) - R * ta) / (16 / (Q : ℝ))
        + (R / (16 / (Q : ℝ)) * ta - 4 / 5 * T) := by
    field_simp
    ring
  rw [eX]
  refine (abs_add_le _ _).trans ?_
  have eB : (Q : ℝ) * famMovB τ D W
      = Q * (2 * Real.pi * (6 * (16 / 10) * τ * (1 / D - 1 / W) + 7 / 2) / 16)
        + (4 / 5 * (τ * Q / D) + τ * Q / 10 ^ 6) := by
    unfold famMovB
    field_simp
    ring
  rw [eB, ← hB1]
  linarith

/-- **A moving reading of the family, as a length**: within `52 Q` of
`4 · (4/5) τ Q k − (3/4) c₀ · 1024 Q k` when `famMovB τ D W ≤ 13`. -/
theorem family_mov_reading_le {Q k τ D W N : ℕ} (hQ : 0 < (Q : ℝ)) (c₀ : ℝ)
    (hB : famMovB τ D W ≤ 13)
    (h : |(N : ℝ) * (2 * Real.pi / (16 / (Q : ℝ))) - 4 / 5 * ((τ : ℝ) * Q * k)|
      ≤ Q * famMovB τ D W) :
    |movReading ((Q : ℝ) * k) ((N : ℝ) * (2 * Real.pi / (16 / (Q : ℝ)))) c₀
      - (16 / 5 * ((τ : ℝ) * Q * k) - 3 / 4 * c₀ * (1024 * ((Q : ℝ) * k)))| ≤ 52 * Q := by
  have e : movReading ((Q : ℝ) * k) ((N : ℝ) * (2 * Real.pi / (16 / (Q : ℝ)))) c₀
      - (16 / 5 * ((τ : ℝ) * Q * k) - 3 / 4 * c₀ * (1024 * ((Q : ℝ) * k)))
      = 4 * ((N : ℝ) * (2 * Real.pi / (16 / (Q : ℝ))) - 4 / 5 * ((τ : ℝ) * Q * k)) := by
    unfold movReading
    ring
  rw [e, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 4)]
  have := mul_le_mul_of_nonneg_left hB hQ.le
  linarith

/-! ### The moving group's chart along the family -/

set_option maxHeartbeats 3200000 in
/-- ★★★ **The moving group's chart of the first event along the family.** For `k ≥ 1`,
`Q ≥ 10⁴⁰ k⁸`, `L = 65536 Q k`: the four moving clocks of UD-333 started at `1024 Q k · recC j`
and the fifth of UD-329 at `8192 Q k` on the first axis, with the family's messengers. At
reading times within `1/(32000 k)` of the meeting times `3840 Q k` and `5120 Q k` there are tick
counts `N j`, `NE`, each of its own flow, whose corrected readings
`movReading (Q k) (N · 2π/(16/Q)) c₀` are within `52 Q` of the five distances of UD-334's places,
`k` times as large; and every point `(T, y)` of the group's frame that fits them within `52 Q`
has `‖y‖ ≤ 936 Q` and `|T| ≤ 312 Q`. The distances grow as `k`, the bounds do not. -/
theorem torus_moving_family_chart {L : ℕ} [NeZero L] {a b Q k : ℕ} (hk : 1 ≤ k)
    (hQ : 10 ^ 40 * k ^ 8 ≤ Q) (hL : L = 65536 * Q * k)
    (e₁ : (Fin 3 → ZMod L) × (Fin 2 × Fin 2) ≃ Fin (a + 1))
    (e₂ : ((Fin 3 → ZMod L) × (Fin 2 × Fin 2)) × Fin 2 ≃ Fin (b + 1)) (t : Fin 4 → ℝ)
    (ht1 : ∀ j, (3840 : ℕ) * (Q : ℝ) * k - (3840 : ℕ) * (Q : ℝ) * k / (32000 * k) ≤ t j)
    (ht2 : ∀ j, t j ≤ (3840 : ℕ) * (Q : ℝ) * k + (3840 : ℕ) * (Q : ℝ) * k / (32000 * k))
    {tE : ℝ}
    (htE1 : (5120 : ℕ) * (Q : ℝ) * k - (5120 : ℕ) * (Q : ℝ) * k / (32000 * k) ≤ tE)
    (htE2 : tE ≤ (5120 : ℕ) * (Q : ℝ) * k + (5120 : ℕ) * (Q : ℝ) * k / (32000 * k)) :
    ∃ (N : Fin 4 → ℕ) (NE : ℕ),
      (∀ j, IsTickCount {x : EchoSigma (a * (b + 1) + b) | x.2 ∈ readyArc 2}
        {x : EchoSigma (a * (b + 1) + b) | x.2 ∈ displayArc}
        (fun s => coincFlow e₁ e₂
          (latticeDiracHam (L := L) (fun i : Fin 3 => pauli 0 ⊗ₖ pauli i)
            (pauli 2 ⊗ₖ (1 : Matrix (Fin 2) (Fin 2) ℂ)) 2 (famMu k))
          (deviceHamD (L := L) (fun i : Fin 3 => pauli 0 ⊗ₖ pauli i)
            (pauli 2 ⊗ₖ (1 : Matrix (Fin 2) (Fin 2) ℂ)) 2 (famMovMu k)
            (famMovMu k + 16 / (Q : ℝ))) 0
          (gateOp (Prod.fst : (Fin 3 → ZMod L) × (Fin 2 × Fin 2) → Fin 3 → ZMod L)
            (shiftedDeviceSiteD (S := Fin 2 × Fin 2) (famMovSite L Q k (fun l => 1024 * recC j l)))
            (fun k' k'' => ¬ torusNear L (fun _ => Real.pi / (20000 * k)) k' k'')
            (levelSwap ((Fin 3 → ZMod L) × (Fin 2 × Fin 2))))
          trainF_periodic (scaledTrainF_periodic (16 / (10 * (Q : ℝ)))) contDiff_trainF
          (contDiff_scaledTrainF (16 / (10 * (Q : ℝ)))) s
          ((idxArenaEquiv (prodIdx e₁ e₂)
            (prodRay (Projectivization.mk ℂ _ (famPacket_ne_zero hk hQ hL j))
              (Projectivization.mk ℂ _ (famMovDevice_ne_zero hk hQ hL))), arrivalFibre),
            ((((1 / 12 : ℝ) : CircleFibre)), (0 : AddCircle (1 : ℝ))))) (t j) (N j))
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
              (famMovSite L Q k (![8192, 0, 0] : Fin 3 → ℤ)))
            (fun k' k'' => ¬ torusNear L (fun _ => Real.pi / (20000 * k)) k' k'')
            (levelSwap ((Fin 3 → ZMod L) × (Fin 2 × Fin 2))))
          trainF_periodic (scaledTrainF_periodic (16 / (10 * (Q : ℝ)))) contDiff_trainF
          (contDiff_scaledTrainF (16 / (10 * (Q : ℝ)))) s
          ((idxArenaEquiv (prodIdx e₁ e₂)
            (prodRay (Projectivization.mk ℂ _ (famPacket_ne_zero hk hQ hL 0))
              (Projectivization.mk ℂ _ (famMovDevice_ne_zero hk hQ hL))), arrivalFibre),
            ((((1 / 12 : ℝ) : CircleFibre)), (0 : AddCircle (1 : ℝ))))) tE NE
      ∧ FiveReadingsNear
          ![movReading ((Q : ℝ) * k) ((N 0 : ℝ) * (2 * Real.pi / (16 / (Q : ℝ)))) 6,
            movReading ((Q : ℝ) * k) ((N 1 : ℝ) * (2 * Real.pi / (16 / (Q : ℝ)))) (-9),
            movReading ((Q : ℝ) * k) ((N 2 : ℝ) * (2 * Real.pi / (16 / (Q : ℝ)))) (-9),
            movReading ((Q : ℝ) * k) ((N 3 : ℝ) * (2 * Real.pi / (16 / (Q : ℝ)))) 1,
            movReading ((Q : ℝ) * k) ((NE : ℝ) * (2 * Real.pi / (16 / (Q : ℝ)))) 8]
          (movDists ((Q : ℝ) * k)) 0 (52 * Q)
      ∧ ∀ T y, FitsFive (movPlaces ((Q : ℝ) * k))
          ![movReading ((Q : ℝ) * k) ((N 0 : ℝ) * (2 * Real.pi / (16 / (Q : ℝ)))) 6,
            movReading ((Q : ℝ) * k) ((N 1 : ℝ) * (2 * Real.pi / (16 / (Q : ℝ)))) (-9),
            movReading ((Q : ℝ) * k) ((N 2 : ℝ) * (2 * Real.pi / (16 / (Q : ℝ)))) (-9),
            movReading ((Q : ℝ) * k) ((N 3 : ℝ) * (2 * Real.pi / (16 / (Q : ℝ)))) 1,
            movReading ((Q : ℝ) * k) ((NE : ℝ) * (2 * Real.pi / (16 / (Q : ℝ)))) 8]
          (52 * Q) T y →
          ‖y‖ ≤ 936 * Q ∧ |T| ≤ 312 * Q := by
  have hk1 : (1 : ℝ) ≤ k := by exact_mod_cast hk
  have hQr : (10 : ℝ) ^ 40 * (k : ℝ) ^ 8 ≤ Q := by exact_mod_cast hQ
  have hk8 : (1 : ℝ) ≤ (k : ℝ) ^ 8 := one_le_pow₀ hk1
  have hQ0 : (0 : ℝ) < Q := lt_of_lt_of_le (by positivity) hQr
  have hQk : (0 : ℝ) < Q * k := by positivity
  have hrec : ∀ j l, famRelV j l * ((3840 : ℕ) : ℝ) = (((1024 * recC j l : ℤ)) : ℝ) := by
    intro j l
    fin_cases j <;> fin_cases l <;> norm_num [famRelV, recC, isoDir]
  have hcl : ∀ j l, |(((1024 * recC j l : ℤ)) : ℝ)| ≤ 15360 := fun j l => by
    have := abs_recC_le j l
    have h : |((recC j l : ℤ) : ℝ)| ≤ 15 := by exact_mod_cast this
    push_cast
    rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 1024)]
    linarith
  have hc5 : ∀ j, (5120 : ℝ) ≤ |(((1024 * recC j (recAx j) : ℤ)) : ℝ)| := fun j => by
    have := le_abs_recC_recAx j
    have h : (5 : ℝ) ≤ |((recC j (recAx j) : ℤ) : ℝ)| := by exact_mod_cast this
    push_cast
    rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 1024)]
    linarith
  have hcount := fun j => torus_family_moving_count (τ := 3840) (D := 1500) (W := 32000)
    hk hQ hL j e₁ e₂ (fun l => 1024 * recC j l) (by norm_num) (by norm_num) (hrec j)
    (fun l => by
      have := hcl j l
      push_cast at this ⊢
      linarith)
    (recAx j) ((hcl j _).trans (by norm_num)) (by norm_num) (by norm_num) (by norm_num)
    (by
      have := hc5 j
      push_cast at this ⊢
      linarith)
    (by have := ht1 j; push_cast at this ⊢; exact this)
    (by have := ht2 j; push_cast at this ⊢; exact this)
  choose N hN using hcount
  have hE8 : ∀ l, famRelV 0 l * ((5120 : ℕ) : ℝ)
      = (((![8192, 0, 0] : Fin 3 → ℤ) l : ℤ) : ℝ) := by
    intro l
    fin_cases l <;> norm_num [famRelV, isoDir]
  obtain ⟨NE, hNE, hNEb⟩ := torus_family_moving_count (τ := 5120) (D := 2800) (W := 32000)
    hk hQ hL 0 e₁ e₂ (![8192, 0, 0] : Fin 3 → ℤ) (by norm_num) (by norm_num) hE8
    (fun l => by fin_cases l <;> norm_num)
    0 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by have := htE1; push_cast at this ⊢; exact this)
    (by have := htE2; push_cast at this ⊢; exact this)
  have hr : ∀ (j : Fin 4) (c₀ : ℝ),
      |movReading ((Q : ℝ) * k) ((N j : ℝ) * (2 * Real.pi / (16 / (Q : ℝ)))) c₀
        - (16 / 5 * (((3840 : ℕ) : ℝ) * Q * k) - 3 / 4 * c₀ * (1024 * ((Q : ℝ) * k)))|
        ≤ 52 * Q := fun j c₀ =>
    family_mov_reading_le hQ0 c₀ (by
      have := famMovB_reception
      push_cast
      exact this) (hN j).2
  have hrE : |movReading ((Q : ℝ) * k) ((NE : ℝ) * (2 * Real.pi / (16 / (Q : ℝ)))) 8
      - (16 / 5 * (((5120 : ℕ) : ℝ) * Q * k) - 3 / 4 * 8 * (1024 * ((Q : ℝ) * k)))| ≤ 52 * Q :=
    family_mov_reading_le hQ0 8 (by
      have := famMovB_fifth
      push_cast
      exact this) hNEb
  have hnear : FiveReadingsNear
      ![movReading ((Q : ℝ) * k) ((N 0 : ℝ) * (2 * Real.pi / (16 / (Q : ℝ)))) 6,
        movReading ((Q : ℝ) * k) ((N 1 : ℝ) * (2 * Real.pi / (16 / (Q : ℝ)))) (-9),
        movReading ((Q : ℝ) * k) ((N 2 : ℝ) * (2 * Real.pi / (16 / (Q : ℝ)))) (-9),
        movReading ((Q : ℝ) * k) ((N 3 : ℝ) * (2 * Real.pi / (16 / (Q : ℝ)))) 1,
        movReading ((Q : ℝ) * k) ((NE : ℝ) * (2 * Real.pi / (16 / (Q : ℝ)))) 8]
      (movDists ((Q : ℝ) * k)) 0 (52 * Q) := by
    intro i
    fin_cases i
    · exact (show |movReading ((Q : ℝ) * k) ((N 0 : ℝ) * (2 * Real.pi / (16 / (Q : ℝ)))) 6
          - 0 - 1024 * ((Q : ℝ) * k) * (15 / 2)| ≤ 52 * Q by
        convert hr 0 6 using 2
        push_cast
        ring)
    · exact (show |movReading ((Q : ℝ) * k) ((N 1 : ℝ) * (2 * Real.pi / (16 / (Q : ℝ)))) (-9)
          - 0 - 1024 * ((Q : ℝ) * k) * (75 / 4)| ≤ 52 * Q by
        convert hr 1 (-9) using 2
        push_cast
        ring)
    · exact (show |movReading ((Q : ℝ) * k) ((N 2 : ℝ) * (2 * Real.pi / (16 / (Q : ℝ)))) (-9)
          - 0 - 1024 * ((Q : ℝ) * k) * (75 / 4)| ≤ 52 * Q by
        convert hr 2 (-9) using 2
        push_cast
        ring)
    · exact (show |movReading ((Q : ℝ) * k) ((N 3 : ℝ) * (2 * Real.pi / (16 / (Q : ℝ)))) 1
          - 0 - 1024 * ((Q : ℝ) * k) * (45 / 4)| ≤ 52 * Q by
        convert hr 3 1 using 2
        push_cast
        ring)
    · exact (show |movReading ((Q : ℝ) * k) ((NE : ℝ) * (2 * Real.pi / (16 / (Q : ℝ)))) 8
          - 0 - 1024 * ((Q : ℝ) * k) * 10| ≤ 52 * Q by
        convert hrE using 2
        push_cast
        ring)
  refine ⟨N, NE, fun j => (hN j).1, hNE, hnear, fun T y hf => ?_⟩
  have he : 52 * (Q : ℝ) ≤ 52 * ((Q : ℝ) * k) := by nlinarith
  have := moving_chart_linear hQk he hnear hf
  rw [sub_zero] at this
  exact ⟨this.1.trans (by linarith), this.2.trans (by linarith)⟩

end Count

end CSD.RecordLayer

end
