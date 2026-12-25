/-
Copyright (c) 2026 Zayn Blore. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zayn Blore
-/
module

public import CsdLean4.RecordLayer.DiagonalClock

/-!
# Two clocks of different rest energies on one displacement, from the flow

**Category:** 7-SigmaLayer (the record layer). BACKLOG #447, RS10, tasks 2 and 3, owed item
(c). No new assumption: values for `torus_family_device_count` (UD-426).

A clock with twice the rest energy of the family's moving clock, at twice its momentum, has
the same velocity `3/5` of the lattice's speed and the same rate `4/5`. It is a different
device: other levels, another window of momenta. Started at the same site and met by the same
messenger, it travels the same displacement.

* `heavyMu`, `heavyMom`, `heavyLo`, `heavyStart`, `heavyMom_eq_angle`, `latticeED_heavyMom_sq`;
* ★ `abs_groupVelD_heavy_sub_le` — its speed is `12/5` within `114/(10⁸ k²)`;
* ★★ `heavyRate_mem` — its rate is between `4/5` and `4/5 + 10⁻⁶/k` of its rest rate;
* `heavy_rel_le` — the fourth messenger gains on it at the velocity at which it gains on the
  family's clock;
* ★★★ `torus_two_rest_energies_agree` — **the family's moving clock and the heavy clock, each
  in its own run from the same start, met by the same messenger at `3840 Q k`: both counts
  times the rest tick are within `13 Q` of `3072 Q k`, and they differ by at most `26 Q`.**

## Exact scope

* **Two runs.** The two clocks are not two carriers of one run; each run has one clock, one
  messenger and one pointer. Sharing two events means here: the same start site, the same
  messenger and the same meeting time.
* **The same rest splitting `16/Q`**, so the same rest tick. The lower rest energies are
  `16κ/(3k)` and `32κ/(3k)`.
* **One pair of rest energies, one velocity.** `26 Q` against `3072 Q k`.
* The reading is of `t_a`; flow times (UA-7).

References: `specs/future-work.md` (records to spacetime); `specs/BACKLOG.md` #447;
`specs/unified-record-spacetime-plan.md` (UD-345, UD-426, UD-433, UD-436);
`RecordLayer/FamilyDeviceCount.lean` (`torus_family_device_count`);
`RecordLayer/UnifiedTorusMovingFamily.lean` (`torus_family_moving_count`, `famMovRate_mem`,
`famRelV`); `RecordLayer/DiagonalClock.lean` (`isoDir_three_cast_le`);
`RecordLayer/ObserverUniversality.lean` (`two_clocks_one_displacement`).
-/

@[expose] public section

noncomputable section

open CSD.CV CSD.LF4 Projectivization Matrix.UnitaryGroup MeasureTheory NormedSpace Set
open scoped Manifold ContDiff Matrix Matrix.Norms.L2Operator LinearAlgebra.Projectivization
open scoped Topology Kronecker RealInnerProductSpace

namespace CSD.RecordLayer

/-! ### The heavy clock: twice the rest energy at twice the momentum -/

/-- The heavy clock's lower rest energy: twice the family's moving clock's. -/
def heavyMu (k : ℕ) : ℝ := 16 * (2 * (fastK / k)) / 3

/-- The heavy clock's momentum: twice the family's moving clock's, along the first axis. -/
def heavyMom (k : ℕ) : Fin 3 → ℝ := fun l => 2 * famMom k 0 l

/-- The first mode of the heavy clock's window. -/
def heavyLo (Q : ℕ) : Fin 3 → ℤ := fun l => 2 * fastLo Q 0 l

/-- The start of both clocks in units of `Q k` sites: `famRelV 3 · 3840`. -/
def heavyStart : Fin 3 → ℤ := ![1024, 10240, 5120]

theorem heavyMu_eq (k : ℕ) : heavyMu k = 2 * famMovMu k := by
  rw [heavyMu, famMovMu_eq]
  ring

theorem heavyMu_pos {k : ℕ} (hk : 1 ≤ k) : 0 < heavyMu k := by
  rw [heavyMu_eq]
  linarith [famMovMu_pos hk]

theorem one_div_le_heavyMu {k : ℕ} (hk : 1 ≤ k) : 1 / (1000 * (k : ℝ)) ≤ heavyMu k := by
  rw [heavyMu_eq]
  linarith [one_div_le_famMovMu hk, famMovMu_pos hk]

theorem heavyMom_eq_angle {L Q k : ℕ} (hk : 1 ≤ k) (hQ : 1 ≤ Q) (hL : L = 65536 * Q * k)
    (l : Fin 3) : heavyMom k l = 2 * Real.pi * ((heavyLo Q l : ℤ) : ℝ) / L := by
  have h := famMom_eq_angle hk hQ hL 0 l
  simp only [heavyMom, heavyLo, h]
  push_cast
  ring

theorem heavyMom_zero (k : ℕ) : heavyMom k 0 = 2 * (fastK / k) := by
  rw [heavyMom, famMom_zero_zero]

theorem heavyMom_of_ne (k : ℕ) {i : Fin 3} (hi : i ≠ 0) : heavyMom k i = 0 := by
  rw [heavyMom, famMom_zero_of_ne k hi, mul_zero]

theorem groupVelD_heavyMom_of_ne (k : ℕ) (J μ : ℝ) {i : Fin 3} (hi : i ≠ 0) :
    groupVelD J μ (heavyMom k) i = 0 := by
  simp [groupVelD, sinS, heavyMom_of_ne k hi]

theorem heavyMom_sq_sum (k : ℕ) : ∑ l, heavyMom k l ^ 2 = (2 * (fastK / k)) ^ 2 := by
  rw [Fin.sum_univ_three, heavyMom_zero, heavyMom_of_ne k (by decide : (1 : Fin 3) ≠ 0),
    heavyMom_of_ne k (by decide : (2 : Fin 3) ≠ 0)]
  ring

theorem latticeED_heavyMom_sq (k : ℕ) (μ : ℝ) :
    latticeED 2 μ (heavyMom k) ^ 2 = μ ^ 2 + 16 * Real.sin (2 * (fastK / k)) ^ 2 := by
  rw [latticeED_sq, Fin.sum_univ_three, heavyMom_zero,
    heavyMom_of_ne k (by decide : (1 : Fin 3) ≠ 0),
    heavyMom_of_ne k (by decide : (2 : Fin 3) ≠ 0)]
  simp only [Real.sin_zero]
  ring

/-- ★ **The heavy clock's speed is `12/5` within `114/(10⁸ k²)`**: the family's moving clock's
speed. -/
theorem abs_groupVelD_heavy_sub_le {k : ℕ} (hk : 1 ≤ k) :
    |groupVelD 2 (heavyMu k) (heavyMom k) 0 - 12 / 5| ≤ 114 / (10 ^ 8 * (k : ℝ) ^ 2) := by
  have hk1 : (1 : ℝ) ≤ k := by exact_mod_cast hk
  have hk0 : (0 : ℝ) < k := by linarith
  have hK := fastK_pos
  obtain ⟨-, hK2⟩ := fastK_sq_bounds
  have hKk : 0 < 2 * (fastK / k) := by positivity
  have habs : ∀ l, |heavyMom k l| ≤ 1 / 2 := fun l => by
    by_cases hl : l = 0
    · subst hl
      rw [heavyMom_zero, abs_of_pos hKk]
      have : fastK / k ≤ fastK := div_le_self hK.le hk1
      nlinarith
    · rw [heavyMom_of_ne k hl]
      norm_num
  have h := abs_groupVelD_sub_cont_le (J := 2) (heavyMu_pos hk) (heavyMom k) habs 0
  rw [heavyMom_sq_sum, heavyMom_zero, abs_of_pos hKk] at h
  have hsq : Real.sqrt (heavyMu k ^ 2 + 4 * 2 ^ 2 * (2 * (fastK / k)) ^ 2)
      = 20 * (2 * (fastK / k)) / 3 := by
    rw [show heavyMu k ^ 2 + 4 * 2 ^ 2 * (2 * (fastK / k)) ^ 2
        = (20 * (2 * (fastK / k)) / 3) ^ 2 by unfold heavyMu; ring]
    exact Real.sqrt_sq (by positivity)
  have e1 : 4 * (2 : ℝ) ^ 2 * (2 * (fastK / k)) / (20 * (2 * (fastK / k)) / 3) = 12 / 5 := by
    field_simp
    ring
  have e2 : 2 * (fastK / k) * (4 * 2 ^ 2 * (2 * (fastK / k)) ^ 2 / heavyMu k
      + 4 * 2 ^ 4 * ((2 * (fastK / k)) ^ 2) ^ 2 / heavyMu k ^ 3)
      = 219 / 16 * fastK ^ 2 / (k : ℝ) ^ 2 := by
    unfold heavyMu
    field_simp
    ring
  rw [hsq, e1, e2] at h
  refine h.trans ?_
  have e3 : (114 : ℝ) / (10 ^ 8 * (k : ℝ) ^ 2) = 114 / 10 ^ 8 / (k : ℝ) ^ 2 := by field_simp
  rw [e3]
  exact div_le_div_of_nonneg_right (by nlinarith) (by positivity)

set_option maxHeartbeats 800000 in
/-- ★★ **The heavy clock's rate**: for `0 < Δ ≤ μ₀/(10⁹ k)` the splitting of the levels of rest
energies `μ₀ = heavyMu k` and `μ₀ + Δ` at the heavy clock's momentum is between `(4/5) Δ` and
`(4/5 + 10⁻⁶/k) Δ`: the family's moving clock's rate. -/
theorem heavyRate_mem {k : ℕ} (hk : 1 ≤ k) {Δ : ℝ} (hΔ0 : 0 < Δ)
    (hΔ : Δ ≤ heavyMu k / (10 ^ 9 * k)) :
    4 / 5 * Δ ≤ latticeED 2 (heavyMu k + Δ) (heavyMom k) - latticeED 2 (heavyMu k) (heavyMom k)
      ∧ latticeED 2 (heavyMu k + Δ) (heavyMom k) - latticeED 2 (heavyMu k) (heavyMom k)
        ≤ (4 / 5 + 1 / (10 ^ 6 * k)) * Δ := by
  have hk1 : (1 : ℝ) ≤ k := by exact_mod_cast hk
  have hk0 : (0 : ℝ) < k := by linarith
  have hκ := fastK_pos
  obtain ⟨-, hκ2⟩ := fastK_sq_bounds
  have hμ := heavyMu_pos hk
  have hE0μ : heavyMu k ≤ latticeED 2 (heavyMu k) (heavyMom k) := le_dispE _ _
  have hE1μ : heavyMu k + Δ ≤ latticeED 2 (heavyMu k + Δ) (heavyMom k) := le_dispE _ _
  have hE0 : 0 < latticeED 2 (heavyMu k) (heavyMom k) := lt_of_lt_of_le hμ hE0μ
  have hE1 : 0 < latticeED 2 (heavyMu k + Δ) (heavyMom k) := by linarith
  have hsq0 := latticeED_heavyMom_sq k (heavyMu k)
  have hsq1 := latticeED_heavyMom_sq k (heavyMu k + Δ)
  obtain ⟨hlo, hhi⟩ := levelClockRateD_mem hμ (by linarith : heavyMu k ≤ heavyMu k + Δ) 2
    (heavyMom k)
  rw [add_sub_cancel_left] at hlo hhi
  have hμe : heavyMu k = 16 * (2 * (fastK / k)) / 3 := rfl
  have hd0 : 0 < 1 / (10 ^ 6 * (k : ℝ)) := by positivity
  have hd1 : 1 / (10 ^ 6 * (k : ℝ)) ≤ 1 / 10 ^ 6 :=
    div_le_div_of_nonneg_left (by norm_num) (by norm_num) (by nlinarith)
  have hK2d : (2 * (fastK / k)) ^ 2 ≤ 332 / 1000 * (1 / (10 ^ 6 * (k : ℝ))) := by
    have h1 : (fastK / k) ^ 2 ≤ 83 / 10 ^ 9 / (k : ℝ) ^ 2 := by
      rw [div_pow]
      exact div_le_div_of_nonneg_right hκ2 (by positivity)
    have h2 : 83 / 10 ^ 9 / (k : ℝ) ^ 2 ≤ 83 / 10 ^ 9 / k :=
      div_le_div_of_nonneg_left (by norm_num) hk0 (by nlinarith)
    have e : (83 : ℝ) / 10 ^ 9 / k = 83 / 1000 * (1 / (10 ^ 6 * (k : ℝ))) := by
      field_simp
      ring
    nlinarith
  have hΔd : Δ ≤ heavyMu k * (1 / (10 ^ 6 * (k : ℝ))) / 1000 := by
    have e : heavyMu k / (10 ^ 9 * k) = heavyMu k * (1 / (10 ^ 6 * (k : ℝ))) / 1000 := by
      field_simp
      ring
    linarith
  have hK : 0 < 2 * (fastK / k) := by positivity
  have hK1 : 2 * (fastK / k) ≤ 1 := by
    have : (2 * (fastK / k)) ^ 2 ≤ 1 := by
      have : (332 : ℝ) / 1000 * (1 / (10 ^ 6 * (k : ℝ))) ≤ 1 := by
        have := mul_le_mul_of_nonneg_left hd1 (by norm_num : (0 : ℝ) ≤ 332 / 1000)
        linarith
      linarith
    nlinarith
  generalize hKdef : 2 * (fastK / (k : ℝ)) = K at hsq0 hsq1 hμe hK2d hK hK1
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
    have h4 : (4 / 5 * latticeED 2 (heavyMu k) (heavyMom k)) ^ 2 ≤ heavyMu k ^ 2 := by
      rw [mul_pow, hsq0, hμe]
      nlinarith [mul_self_le_mul_self hsin0 hsin1]
    exact (le_abs_self _).trans (abs_le_of_sq_le_sq h4 hμ.le)
  · refine hhi.trans ?_
    rw [mul_comm (4 / 5 + d : ℝ) Δ]
    refine mul_le_mul_of_nonneg_left ?_ hΔ0.le
    rw [div_le_iff₀ hE1]
    have hμ1 : heavyMu k + Δ ≤ 16 * K / 3 * (1 + d / 1000) := by
      rw [hμe] at hΔd ⊢
      linarith
    have hμsq : (heavyMu k + Δ) ^ 2 ≤ 256 / 9 * K ^ 2 * (1 + d / 1000) ^ 2 := by
      have h6 := mul_self_le_mul_self (by linarith : (0 : ℝ) ≤ heavyMu k + Δ) hμ1
      calc (heavyMu k + Δ) ^ 2 = (heavyMu k + Δ) * (heavyMu k + Δ) := sq _
        _ ≤ 16 * K / 3 * (1 + d / 1000) * (16 * K / 3 * (1 + d / 1000)) := h6
        _ = 256 / 9 * K ^ 2 * (1 + d / 1000) ^ 2 := by ring
    have hs2 : K ^ 2 * (1 - K ^ 2 / 2) ≤ Real.sin K ^ 2 := by
      have h7 : K * (1 - K ^ 2 / 4) ≤ Real.sin K := by nlinarith
      have h8 : 0 ≤ K * (1 - K ^ 2 / 4) := mul_nonneg hK.le (by nlinarith)
      have h9 := mul_self_le_mul_self h8 h7
      nlinarith [sq_nonneg (K ^ 2)]
    have hc0 : 0 ≤ 1 - (4 / 5 + d) ^ 2 := by nlinarith
    have key : (1 - (4 / 5 + d) ^ 2) * (256 / 9 * (1 + d / 1000) ^ 2) + 2 * d
        ≤ 16 * (4 / 5 + d) ^ 2 := by
      nlinarith [pow_nonneg hd0.le 2, pow_nonneg hd0.le 3, pow_nonneg hd0.le 4]
    have t1 : (1 - (4 / 5 + d) ^ 2) * (heavyMu k + Δ) ^ 2
        ≤ (1 - (4 / 5 + d) ^ 2) * (256 / 9 * K ^ 2 * (1 + d / 1000) ^ 2) :=
      mul_le_mul_of_nonneg_left hμsq hc0
    have t2 : K ^ 2 * ((1 - (4 / 5 + d) ^ 2) * (256 / 9 * (1 + d / 1000) ^ 2))
        ≤ K ^ 2 * (16 * (4 / 5 + d) ^ 2 - 2 * d) :=
      mul_le_mul_of_nonneg_left (by linarith) (sq_nonneg K)
    have t3 : 16 * (4 / 5 + d) ^ 2 * (K ^ 2 * (1 - K ^ 2 / 2))
        ≤ 16 * (4 / 5 + d) ^ 2 * Real.sin K ^ 2 :=
      mul_le_mul_of_nonneg_left hs2 (by positivity)
    have hc2 : (4 / 5 + d) ^ 2 ≤ 6561 / 10000 := by nlinarith
    have hcK : 8 * (4 / 5 + d) ^ 2 * K ^ 2 ≤ 2 * d := by
      have := mul_le_mul hc2 hK2d (sq_nonneg K) (by norm_num)
      nlinarith
    have t4 : 8 * (4 / 5 + d) ^ 2 * K ^ 2 * K ^ 2 ≤ 2 * d * K ^ 2 :=
      mul_le_mul_of_nonneg_right hcK (sq_nonneg K)
    have h4 : (heavyMu k + Δ) ^ 2
        ≤ ((4 / 5 + d) * latticeED 2 (heavyMu k + Δ) (heavyMom k)) ^ 2 := by
      rw [mul_pow, hsq1]
      nlinarith [t1, t2, t3, t4]
    exact (le_abs_self _).trans (abs_le_of_sq_le_sq h4 (by positivity))

/-- **The fourth messenger gains on the heavy clock at `famRelV 3`** within `151/(10⁷ k)`: the
velocity at which it gains on the family's moving clock. -/
theorem heavy_rel_le {k : ℕ} (hk : 1 ≤ k) (i : Fin 3) :
    |groupVelD 2 (famMu k) (famMom k 3) i - groupVelD 2 (heavyMu k) (heavyMom k) i
      - famRelV 3 i| ≤ 151 / (10 ^ 7 * k) := by
  have hk1 : (1 : ℝ) ≤ k := by exact_mod_cast hk
  have hk0 : (0 : ℝ) < k := by linarith
  have hm := abs_le.1 (abs_groupVelD_fam_sub_le hk 3 i)
  have hn2 := isoDir_three_cast_le i
  have hn0 : (0 : ℝ) ≤ isoDir 3 i := Nat.cast_nonneg _
  have hq0 : 0 ≤ 148 / 10 ^ 7 / (k : ℝ) ^ 2 := by positivity
  have hmn : (isoDir 3 i : ℝ) / 3 * (148 / 10 ^ 7 / (k : ℝ) ^ 2)
      ≤ 2 / 3 * (148 / 10 ^ 7 / (k : ℝ) ^ 2) :=
    mul_le_mul_of_nonneg_right (by linarith) hq0
  have hk2 : (k : ℝ) ≤ (k : ℝ) ^ 2 := by nlinarith
  have hq : 2 / 3 * (148 / 10 ^ 7 / (k : ℝ) ^ 2) + 114 / (10 ^ 8 * (k : ℝ) ^ 2)
      ≤ 151 / (10 ^ 7 * k) := by
    have e : 2 / 3 * (148 / 10 ^ 7 / (k : ℝ) ^ 2) + 114 / (10 ^ 8 * (k : ℝ) ^ 2)
        = (2 / 3 * 148 / 10 ^ 7 + 114 / 10 ^ 8) / (k : ℝ) ^ 2 := by
      field_simp
    have e' : (151 : ℝ) / (10 ^ 7 * k) = 151 / 10 ^ 7 / k := by field_simp
    rw [e, e']
    refine (div_le_div_of_nonneg_right (by norm_num : (2 / 3 * 148 / 10 ^ 7 + 114 / 10 ^ 8 : ℝ)
      ≤ 151 / 10 ^ 7) (by positivity)).trans ?_
    exact div_le_div_of_nonneg_left (by norm_num) hk0 hk2
  have h0q : 0 ≤ 114 / (10 ^ 8 * (k : ℝ) ^ 2) := by positivity
  by_cases hi : i = 0
  · subst hi
    have hu := abs_le.1 (abs_groupVelD_heavy_sub_le hk)
    have ec : famRelV 3 0 = 4 * (isoDir 3 0 : ℝ) / 3 - 12 / 5 := by
      rw [famRelV, ite_eq_left rfl]
      ring
    rw [ec, abs_le]
    constructor <;> linarith [hm.1, hm.2, hu.1, hu.2]
  · have ec : famRelV 3 i = 4 * (isoDir 3 i : ℝ) / 3 := by
      rw [famRelV, ite_eq_right hi]
      ring
    rw [ec, groupVelD_heavyMom_of_ne k _ _ hi, abs_le]
    constructor <;> linarith [hm.1, hm.2]

theorem movDevB_eq_famMovB (τ D W : ℝ) : movDevB (4 / 5) τ D W = famMovB τ D W := by
  unfold movDevB famMovB
  ring

theorem famRelV_three_mul (l : Fin 3) :
    famRelV 3 l * ((3840 : ℕ) : ℝ) = (heavyStart l : ℝ) := by
  fin_cases l <;> norm_num [famRelV, heavyStart, isoDir]

/-! ### The two clocks on one displacement -/

section Run

variable {L : ℕ} [NeZero L] {a b : ℕ}

set_option maxHeartbeats 1000000 in
/-- ★★★ **Two clocks of different rest energies on one displacement, from the flow.** The
lattice `L = 65536 Q k`, `Q ≥ 10⁴⁰ k⁸`. The family's moving clock (rest energy `16κ/(3k)`,
momentum `κ/k`) and the heavy clock (twice both), each in its own run, started at the same site
`Q k · (1024, 10240, 5120)` and met by the same messenger, the family's fourth, at the flow time
`3840 Q k`, through the same gate, with the same pointer. Both move at `3/5` of the lattice's
speed along the first axis. At every reading time within `3840 Q k/(32000 k)` of the meeting,
both pointers have tick counts; each count times the rest tick is within `13 Q` of
`3072 Q k = (4/5) · 3840 Q k`, and the two differ by at most `26 Q`. -/
theorem torus_two_rest_energies_agree {Q k : ℕ} (hk : 1 ≤ k) (hQ : 10 ^ 40 * k ^ 8 ≤ Q)
    (hL : L = 65536 * Q * k) (e₁ : (Fin 3 → ZMod L) × (Fin 2 × Fin 2) ≃ Fin (a + 1))
    (e₂ : ((Fin 3 → ZMod L) × (Fin 2 × Fin 2)) × Fin 2 ≃ Fin (b + 1)) {t : ℝ}
    (ht1 : (3840 : ℝ) * Q * k - 3840 * Q * k / (32000 * k) ≤ t)
    (ht2 : t ≤ (3840 : ℝ) * Q * k + 3840 * Q * k / (32000 * k)) :
    ∃ N N' : ℕ,
      IsTickCount {x : EchoSigma (a * (b + 1) + b) | x.2 ∈ readyArc 2}
        {x : EchoSigma (a * (b + 1) + b) | x.2 ∈ displayArc}
        (fun s => coincFlow e₁ e₂
          (latticeDiracHam (L := L) (fun i : Fin 3 => pauli 0 ⊗ₖ pauli i)
            (pauli 2 ⊗ₖ (1 : Matrix (Fin 2) (Fin 2) ℂ)) 2 (famMu k))
          (deviceHamD (L := L) (fun i : Fin 3 => pauli 0 ⊗ₖ pauli i)
            (pauli 2 ⊗ₖ (1 : Matrix (Fin 2) (Fin 2) ℂ)) 2 (famMovMu k)
            (famMovMu k + 16 / (Q : ℝ))) 0
          (gateOp (Prod.fst : (Fin 3 → ZMod L) × (Fin 2 × Fin 2) → Fin 3 → ZMod L)
            (shiftedDeviceSiteD (S := Fin 2 × Fin 2) (famMovSite L Q k heavyStart))
            (fun k' k'' => ¬ torusNear L (fun _ => Real.pi / (20000 * k)) k' k'')
            (levelSwap ((Fin 3 → ZMod L) × (Fin 2 × Fin 2))))
          trainF_periodic (scaledTrainF_periodic (16 / (10 * (Q : ℝ)))) contDiff_trainF
          (contDiff_scaledTrainF (16 / (10 * (Q : ℝ)))) s
          ((idxArenaEquiv (prodIdx e₁ e₂)
            (prodRay (Projectivization.mk ℂ _ (famPacket_ne_zero hk hQ hL 3))
              (Projectivization.mk ℂ _ (famMovDevice_ne_zero hk hQ hL))), arrivalFibre),
            ((((1 / 12 : ℝ) : CircleFibre)), (0 : AddCircle (1 : ℝ))))) t N
      ∧
      IsTickCount {x : EchoSigma (a * (b + 1) + b) | x.2 ∈ readyArc 2}
        {x : EchoSigma (a * (b + 1) + b) | x.2 ∈ displayArc}
        (fun s => coincFlow e₁ e₂
          (latticeDiracHam (L := L) (fun i : Fin 3 => pauli 0 ⊗ₖ pauli i)
            (pauli 2 ⊗ₖ (1 : Matrix (Fin 2) (Fin 2) ℂ)) 2 (famMu k))
          (deviceHamD (L := L) (fun i : Fin 3 => pauli 0 ⊗ₖ pauli i)
            (pauli 2 ⊗ₖ (1 : Matrix (Fin 2) (Fin 2) ℂ)) 2 (heavyMu k)
            (heavyMu k + 16 / (Q : ℝ))) 0
          (gateOp (Prod.fst : (Fin 3 → ZMod L) × (Fin 2 × Fin 2) → Fin 3 → ZMod L)
            (shiftedDeviceSiteD (S := Fin 2 × Fin 2) (famMovSite L Q k heavyStart))
            (fun k' k'' => ¬ torusNear L (fun _ => Real.pi / (20000 * k)) k' k'')
            (levelSwap ((Fin 3 → ZMod L) × (Fin 2 × Fin 2))))
          trainF_periodic (scaledTrainF_periodic (16 / (10 * (Q : ℝ)))) contDiff_trainF
          (contDiff_scaledTrainF (16 / (10 * (Q : ℝ)))) s
          ((idxArenaEquiv (prodIdx e₁ e₂)
            (prodRay (Projectivization.mk ℂ _ (famPacket_ne_zero hk hQ hL 3))
              (Projectivization.mk ℂ _
                (famDevice_ne_zero hk hQ hL (heavyMu_pos hk) (heavyLo Q)))), arrivalFibre),
            ((((1 / 12 : ℝ) : CircleFibre)), (0 : AddCircle (1 : ℝ))))) t N'
      ∧ |(N : ℝ) * (2 * Real.pi / (16 / (Q : ℝ))) - 3072 * Q * k| ≤ 13 * Q
      ∧ |(N' : ℝ) * (2 * Real.pi / (16 / (Q : ℝ))) - 3072 * Q * k| ≤ 13 * Q
      ∧ |(N : ℝ) * (2 * Real.pi / (16 / (Q : ℝ))) - (N' : ℝ) * (2 * Real.pi / (16 / (Q : ℝ)))|
          ≤ 26 * Q := by
  have hk1 : (1 : ℝ) ≤ k := by exact_mod_cast hk
  have hk0 : (0 : ℝ) < k := by linarith
  have hQr : (10 : ℝ) ^ 40 * (k : ℝ) ^ 8 ≤ Q := by exact_mod_cast hQ
  have hQ0 : (0 : ℝ) < Q := lt_of_lt_of_le (by positivity) hQr
  have hQ1 : 1 ≤ Q := by
    have : 1 ≤ 10 ^ 40 * k ^ 8 := Nat.one_le_iff_ne_zero.2 (by positivity)
    omega
  have hΔ0 : (0 : ℝ) < 16 / (Q : ℝ) := by positivity
  have hΔμ : 16 / (Q : ℝ) ≤ 1 / (10 ^ 12 * (k : ℝ) ^ 2) := by
    rw [div_le_div_iff₀ hQ0 (by positivity)]
    have : (k : ℝ) ^ 2 ≤ (k : ℝ) ^ 8 := pow_le_pow_right₀ hk1 (by norm_num)
    have hk8 : (1 : ℝ) ≤ (k : ℝ) ^ 8 := one_le_pow₀ hk1
    nlinarith
  have hΔ : 16 / (Q : ℝ) ≤ heavyMu k / (10 ^ 9 * k) := by
    have h1 : 1 / (10 ^ 12 * (k : ℝ) ^ 2) = 1 / (1000 * (k : ℝ)) / (10 ^ 9 * k) := by
      field_simp
      ring
    have h2 : 1 / (1000 * (k : ℝ)) / (10 ^ 9 * k) ≤ heavyMu k / (10 ^ 9 * k) :=
      div_le_div_of_nonneg_right (one_div_le_heavyMu hk) (by positivity)
    linarith
  have hsn : ∀ l, 60000 * (|(heavyStart l : ℝ)| / ((32000 : ℕ) : ℝ)
      + 152 * ((3840 : ℕ) : ℝ) / 10 ^ 7) ≤ 32768 := fun l => by
    fin_cases l <;> norm_num [heavyStart]
  have hci : |(heavyStart 1 : ℝ)| ≤ 30000 := by norm_num [heavyStart]
  have hap : (32768 : ℝ) < 12000 * (|(heavyStart 1 : ℝ)| / ((1500 : ℕ) : ℝ)
      - 151 * ((3840 : ℕ) : ℝ) / 10 ^ 7) := by norm_num [heavyStart]
  obtain ⟨N, hN, hb⟩ := torus_family_moving_count (τ := 3840) (D := 1500) (W := 32000) hk hQ hL 3
    e₁ e₂ heavyStart (by norm_num) (by norm_num) famRelV_three_mul hsn 1 hci (by norm_num)
    (by norm_num) (by norm_num) hap (t := t) (by push_cast; linarith) (by push_cast; linarith)
  obtain ⟨N', hN', hb'⟩ := torus_family_device_count (τ := 3840) (D := 1500) (W := 32000) hk hQ
    hL 3 e₁ e₂ (heavyMu_pos hk) (one_div_le_heavyMu hk) (heavyLo Q)
    (fun l => heavyMom_eq_angle hk hQ1 hL l) (r := 4 / 5) (by norm_num) (by norm_num)
    (heavyRate_mem hk hΔ0 hΔ) (famRelV 3) (heavy_rel_le hk) heavyStart (by norm_num)
    (by norm_num) famRelV_three_mul hsn 1 hci (by norm_num) (by norm_num) (by norm_num) hap
    (t := t) (by push_cast; linarith) (by push_cast; linarith)
  rw [movDevB_eq_famMovB] at hb'
  push_cast at hb hb'
  have hB := mul_le_mul_of_nonneg_left famMovB_reception hQ0.le
  have e : (4 : ℝ) / 5 * (3840 * Q * k) = 3072 * Q * k := by ring
  rw [e] at hb hb'
  have c1 : |(N : ℝ) * (2 * Real.pi / (16 / (Q : ℝ))) - 3072 * Q * k| ≤ 13 * Q := by linarith
  have c2 : |(N' : ℝ) * (2 * Real.pi / (16 / (Q : ℝ))) - 3072 * Q * k| ≤ 13 * Q := by linarith
  refine ⟨N, N', hN, hN', c1, c2, ?_⟩
  have a1 := abs_le.1 c1
  have a2 := abs_le.1 c2
  rw [abs_le]
  constructor <;> linarith [a1.1, a1.2, a2.1, a2.2]

end Run

end CSD.RecordLayer

end
