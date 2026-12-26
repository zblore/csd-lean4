/-
Copyright (c) 2026 Zayn Blore. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zayn Blore
-/
module

public import CsdLean4.RecordLayer.FamilyDeviceBand
public import CsdLean4.RecordLayer.HeavyClock

/-!
# A clock at four fifths of the lattice's speed, outside the detector's band

**Category:** 7-SigmaLayer (the record layer). BACKLOG #447, RS10, tasks 2, 5 and 13, owed item
(d). No new assumption.

The clocks read so far run at rates between `3/4` and `1` of their rest rate. Here is a clock
at the rate `3/5`: rest energy `3 K`, momentum `K = 2κ/k` along the first axis (the heavy
clock's momentum, UD-436), so that its energy is `5 K`, its speed `16/5`, which is `4/5` of
the lattice's `4`, and its rate `3/5`. It is read by a pointer of profile `6/(5 Q)`
(`torus_family_device_count_band`, `r₀ = 3/5`).

* `swiftMu`, `swiftStart`, `swiftRelV`, `swiftMu_eq`, `swiftMu_pos`, `one_div_le_swiftMu`;
* ★ `abs_groupVelD_swift_sub_le` — its speed is `16/5` within `256/(10⁸ k²)`;
* ★★ `swiftRate_mem` — **its rate is between `3/5` and `3/5 + 10⁻⁶/k` of its rest rate**;
* `swift_rel_le`, `swiftRelV_mul`, `bandDevB_swift_le`;
* ★★★ `torus_swift_clock_reading` — **started at `Q k · (−2048, 10240, 5120)` and met by the
  family's fourth messenger at the flow time `3840 Q k`, its count times the rest tick is
  within `10 Q` of `2304 Q k = (3/5) · 3840 Q k`**, the proper time of its displacement.

## Exact scope

* **One clock, one speed outside the band**, along the first axis. The pointer's profile
  `6/(5 Q)` is fitted to the rate `3/5`; the family's pointer `16/(10 Q)` is not shown to read
  this clock.
* **One run, one messenger, one gate; the reading is of `t_a`; flow times (UA-7).** The start
  is supplied, chosen from the two velocities so that the two meet.
* The rest tick `2π/(16/Q)` is that of the family's clocks: the rest splitting is the same.

References: `specs/future-work.md` (records to spacetime); `specs/BACKLOG.md` #447;
`specs/unified-record-spacetime-plan.md` (UD-345, UD-426, UD-436, UD-443);
`RecordLayer/FamilyDeviceBand.lean` (`torus_family_device_count_band`, `bandDevB`);
`RecordLayer/HeavyClock.lean` (`heavyMom`, `heavyLo`, `heavyRate_mem`);
`RecordLayer/UnifiedTorusChartIsotropic.lean` (`abs_groupVelD_sub_cont_le`);
`CV/DiracClockDilationD.lean` (`levelClockRateD_mem`).
-/

@[expose] public section

noncomputable section

open CSD.CV CSD.LF4 Projectivization Matrix.UnitaryGroup MeasureTheory NormedSpace Set
open scoped Manifold ContDiff Matrix Matrix.Norms.L2Operator LinearAlgebra.Projectivization
open scoped Topology Kronecker RealInnerProductSpace

namespace CSD.RecordLayer

/-! ### The swift clock -/

/-- The swift clock's lower rest energy: three times its momentum `2κ/k`. -/
def swiftMu (k : ℕ) : ℝ := 3 * (2 * (fastK / k))

/-- The start of the swift clock in units of `Q k` sites: `swiftRelV · 3840`. -/
def swiftStart : Fin 3 → ℤ := ![-2048, 10240, 5120]

/-- The velocity at which the family's fourth messenger gains on the swift clock. -/
def swiftRelV (i : Fin 3) : ℝ := 4 * (isoDir 3 i : ℝ) / 3 - if i = 0 then 16 / 5 else 0

theorem swiftMu_eq (k : ℕ) : swiftMu k = 9 / 8 * famMovMu k := by
  rw [swiftMu, famMovMu_eq]
  ring

theorem swiftMu_pos {k : ℕ} (hk : 1 ≤ k) : 0 < swiftMu k := by
  rw [swiftMu_eq]
  linarith [famMovMu_pos hk]

theorem one_div_le_swiftMu {k : ℕ} (hk : 1 ≤ k) : 1 / (1000 * (k : ℝ)) ≤ swiftMu k := by
  rw [swiftMu_eq]
  linarith [one_div_le_famMovMu hk, famMovMu_pos hk]

/-- ★ **The swift clock's speed is `16/5` within `256/(10⁸ k²)`**: four fifths of the
lattice's. -/
theorem abs_groupVelD_swift_sub_le {k : ℕ} (hk : 1 ≤ k) :
    |groupVelD 2 (swiftMu k) (heavyMom k) 0 - 16 / 5| ≤ 256 / (10 ^ 8 * (k : ℝ) ^ 2) := by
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
  have h := abs_groupVelD_sub_cont_le (J := 2) (swiftMu_pos hk) (heavyMom k) habs 0
  rw [heavyMom_sq_sum, heavyMom_zero, abs_of_pos hKk] at h
  have hsq : Real.sqrt (swiftMu k ^ 2 + 4 * 2 ^ 2 * (2 * (fastK / k)) ^ 2)
      = 5 * (2 * (fastK / k)) := by
    rw [show swiftMu k ^ 2 + 4 * 2 ^ 2 * (2 * (fastK / k)) ^ 2
        = (5 * (2 * (fastK / k))) ^ 2 by unfold swiftMu; ring]
    exact Real.sqrt_sq (by positivity)
  have e1 : 4 * (2 : ℝ) ^ 2 * (2 * (fastK / k)) / (5 * (2 * (fastK / k))) = 16 / 5 := by
    field_simp
    ring
  have e2 : 2 * (fastK / k) * (4 * 2 ^ 2 * (2 * (fastK / k)) ^ 2 / swiftMu k
      + 4 * 2 ^ 4 * ((2 * (fastK / k)) ^ 2) ^ 2 / swiftMu k ^ 3)
      = 832 / 27 * fastK ^ 2 / (k : ℝ) ^ 2 := by
    unfold swiftMu
    field_simp
    ring
  rw [hsq, e1, e2] at h
  refine h.trans ?_
  have e3 : (256 : ℝ) / (10 ^ 8 * (k : ℝ) ^ 2) = 256 / 10 ^ 8 / (k : ℝ) ^ 2 := by field_simp
  rw [e3]
  exact div_le_div_of_nonneg_right (by nlinarith) (by positivity)

set_option maxHeartbeats 800000 in
/-- ★★ **The swift clock's rate**: for `0 < Δ ≤ μ₀/(10⁹ k)` the splitting of the levels of rest
energies `μ₀ = swiftMu k` and `μ₀ + Δ` at the swift clock's momentum is between `(3/5) Δ` and
`(3/5 + 10⁻⁶/k) Δ`. -/
theorem swiftRate_mem {k : ℕ} (hk : 1 ≤ k) {Δ : ℝ} (hΔ0 : 0 < Δ)
    (hΔ : Δ ≤ swiftMu k / (10 ^ 9 * k)) :
    3 / 5 * Δ ≤ latticeED 2 (swiftMu k + Δ) (heavyMom k) - latticeED 2 (swiftMu k) (heavyMom k)
      ∧ latticeED 2 (swiftMu k + Δ) (heavyMom k) - latticeED 2 (swiftMu k) (heavyMom k)
        ≤ (3 / 5 + 1 / (10 ^ 6 * k)) * Δ := by
  have hk1 : (1 : ℝ) ≤ k := by exact_mod_cast hk
  have hk0 : (0 : ℝ) < k := by linarith
  have hκ := fastK_pos
  obtain ⟨-, hκ2⟩ := fastK_sq_bounds
  have hμ := swiftMu_pos hk
  have hE0μ : swiftMu k ≤ latticeED 2 (swiftMu k) (heavyMom k) := le_dispE _ _
  have hE1μ : swiftMu k + Δ ≤ latticeED 2 (swiftMu k + Δ) (heavyMom k) := le_dispE _ _
  have hE0 : 0 < latticeED 2 (swiftMu k) (heavyMom k) := lt_of_lt_of_le hμ hE0μ
  have hE1 : 0 < latticeED 2 (swiftMu k + Δ) (heavyMom k) := by linarith
  have hsq0 := latticeED_heavyMom_sq k (swiftMu k)
  have hsq1 := latticeED_heavyMom_sq k (swiftMu k + Δ)
  obtain ⟨hlo, hhi⟩ := levelClockRateD_mem hμ (by linarith : swiftMu k ≤ swiftMu k + Δ) 2
    (heavyMom k)
  rw [add_sub_cancel_left] at hlo hhi
  have hμe : swiftMu k = 3 * (2 * (fastK / k)) := rfl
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
  have hΔd : Δ ≤ swiftMu k * (1 / (10 ^ 6 * (k : ℝ))) / 1000 := by
    have e : swiftMu k / (10 ^ 9 * k) = swiftMu k * (1 / (10 ^ 6 * (k : ℝ))) / 1000 := by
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
    have h4 : (3 / 5 * latticeED 2 (swiftMu k) (heavyMom k)) ^ 2 ≤ swiftMu k ^ 2 := by
      rw [mul_pow, hsq0, hμe]
      nlinarith [mul_self_le_mul_self hsin0 hsin1]
    exact (le_abs_self _).trans (abs_le_of_sq_le_sq h4 hμ.le)
  · refine hhi.trans ?_
    rw [mul_comm (3 / 5 + d : ℝ) Δ]
    refine mul_le_mul_of_nonneg_left ?_ hΔ0.le
    rw [div_le_iff₀ hE1]
    have hμ1 : swiftMu k + Δ ≤ 3 * K * (1 + d / 1000) := by
      rw [hμe] at hΔd ⊢
      linarith
    have hμsq : (swiftMu k + Δ) ^ 2 ≤ 9 * K ^ 2 * (1 + d / 1000) ^ 2 := by
      have h6 := mul_self_le_mul_self (by linarith : (0 : ℝ) ≤ swiftMu k + Δ) hμ1
      calc (swiftMu k + Δ) ^ 2 = (swiftMu k + Δ) * (swiftMu k + Δ) := sq _
        _ ≤ 3 * K * (1 + d / 1000) * (3 * K * (1 + d / 1000)) := h6
        _ = 9 * K ^ 2 * (1 + d / 1000) ^ 2 := by ring
    have hs2 : K ^ 2 * (1 - K ^ 2 / 2) ≤ Real.sin K ^ 2 := by
      have h7 : K * (1 - K ^ 2 / 4) ≤ Real.sin K := by nlinarith
      have h8 : 0 ≤ K * (1 - K ^ 2 / 4) := mul_nonneg hK.le (by nlinarith)
      have h9 := mul_self_le_mul_self h8 h7
      nlinarith [sq_nonneg (K ^ 2)]
    have hc0 : 0 ≤ 1 - (3 / 5 + d) ^ 2 := by nlinarith
    have key : (1 - (3 / 5 + d) ^ 2) * (9 * (1 + d / 1000) ^ 2) + 2 * d
        ≤ 16 * (3 / 5 + d) ^ 2 := by
      nlinarith [pow_nonneg hd0.le 2, pow_nonneg hd0.le 3, pow_nonneg hd0.le 4]
    have t1 : (1 - (3 / 5 + d) ^ 2) * (swiftMu k + Δ) ^ 2
        ≤ (1 - (3 / 5 + d) ^ 2) * (9 * K ^ 2 * (1 + d / 1000) ^ 2) :=
      mul_le_mul_of_nonneg_left hμsq hc0
    have t2 : K ^ 2 * ((1 - (3 / 5 + d) ^ 2) * (9 * (1 + d / 1000) ^ 2))
        ≤ K ^ 2 * (16 * (3 / 5 + d) ^ 2 - 2 * d) :=
      mul_le_mul_of_nonneg_left (by linarith) (sq_nonneg K)
    have t3 : 16 * (3 / 5 + d) ^ 2 * (K ^ 2 * (1 - K ^ 2 / 2))
        ≤ 16 * (3 / 5 + d) ^ 2 * Real.sin K ^ 2 :=
      mul_le_mul_of_nonneg_left hs2 (by positivity)
    have hc2 : (3 / 5 + d) ^ 2 ≤ 6561 / 10000 := by nlinarith
    have hcK : 8 * (3 / 5 + d) ^ 2 * K ^ 2 ≤ 2 * d := by
      have := mul_le_mul hc2 hK2d (sq_nonneg K) (by norm_num)
      nlinarith
    have t4 : 8 * (3 / 5 + d) ^ 2 * K ^ 2 * K ^ 2 ≤ 2 * d * K ^ 2 :=
      mul_le_mul_of_nonneg_right hcK (sq_nonneg K)
    have h4 : (swiftMu k + Δ) ^ 2
        ≤ ((3 / 5 + d) * latticeED 2 (swiftMu k + Δ) (heavyMom k)) ^ 2 := by
      rw [mul_pow, hsq1]
      nlinarith [t1, t2, t3, t4]
    exact (le_abs_self _).trans (abs_le_of_sq_le_sq h4 (by positivity))

/-- **The fourth messenger gains on the swift clock at `swiftRelV`** within `151/(10⁷ k)`. -/
theorem swift_rel_le {k : ℕ} (hk : 1 ≤ k) (i : Fin 3) :
    |groupVelD 2 (famMu k) (famMom k 3) i - groupVelD 2 (swiftMu k) (heavyMom k) i
      - swiftRelV i| ≤ 151 / (10 ^ 7 * k) := by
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
  have hq : 2 / 3 * (148 / 10 ^ 7 / (k : ℝ) ^ 2) + 256 / (10 ^ 8 * (k : ℝ) ^ 2)
      ≤ 151 / (10 ^ 7 * k) := by
    have e : 2 / 3 * (148 / 10 ^ 7 / (k : ℝ) ^ 2) + 256 / (10 ^ 8 * (k : ℝ) ^ 2)
        = (2 / 3 * 148 / 10 ^ 7 + 256 / 10 ^ 8) / (k : ℝ) ^ 2 := by
      field_simp
    have e' : (151 : ℝ) / (10 ^ 7 * k) = 151 / 10 ^ 7 / k := by field_simp
    rw [e, e']
    refine (div_le_div_of_nonneg_right (by norm_num : (2 / 3 * 148 / 10 ^ 7 + 256 / 10 ^ 8 : ℝ)
      ≤ 151 / 10 ^ 7) (by positivity)).trans ?_
    exact div_le_div_of_nonneg_left (by norm_num) hk0 hk2
  have h0q : 0 ≤ 256 / (10 ^ 8 * (k : ℝ) ^ 2) := by positivity
  by_cases hi : i = 0
  · subst hi
    have hu := abs_le.1 (abs_groupVelD_swift_sub_le hk)
    have ec : swiftRelV 0 = 4 * (isoDir 3 0 : ℝ) / 3 - 16 / 5 := by
      simp [swiftRelV]
    rw [ec, abs_le]
    constructor <;> linarith [hm.1, hm.2, hu.1, hu.2]
  · have ec : swiftRelV i = 4 * (isoDir 3 i : ℝ) / 3 := by
      simp [swiftRelV, hi]
    rw [ec, groupVelD_heavyMom_of_ne k _ _ hi, abs_le]
    constructor <;> linarith [hm.1, hm.2]

theorem swiftRelV_mul (l : Fin 3) :
    swiftRelV l * ((3840 : ℕ) : ℝ) = (swiftStart l : ℝ) := by
  fin_cases l <;> norm_num [swiftRelV, swiftStart, isoDir]

theorem bandDevB_swift_le :
    bandDevB (3 / 5) (3 / 5) ((3840 : ℕ) : ℝ) ((1500 : ℕ) : ℝ) ((32000 : ℕ) : ℝ) ≤ 10 := by
  have hπ := Real.pi_lt_d2
  unfold bandDevB
  norm_num
  linarith

/-! ### The reading -/

section Run

variable {L : ℕ} [NeZero L] {a b : ℕ}

set_option maxHeartbeats 1000000 in
/-- ★★★ **A clock at four fifths of the lattice's speed, from the flow.** The lattice
`L = 65536 Q k`, `Q ≥ 10⁴⁰ k⁸`. The swift clock (rest energy `6κ/k`, momentum `2κ/k` along the
first axis, rest splitting `16/Q`), started at the site `Q k · (−2048, 10240, 5120)` and met by
the family's fourth messenger at the flow time `3840 Q k`, through the family's gate, with a
pointer of profile `6/(5 Q)`. At every reading time within `3840 Q k/(32000 k)` of the meeting
the pointer has a tick count whose product with the rest tick `2π/(16/Q)` is within `10 Q` of
`2304 Q k = (3/5) · 3840 Q k`. -/
theorem torus_swift_clock_reading {Q k : ℕ} (hk : 1 ≤ k) (hQ : 10 ^ 40 * k ^ 8 ≤ Q)
    (hL : L = 65536 * Q * k) (e₁ : (Fin 3 → ZMod L) × (Fin 2 × Fin 2) ≃ Fin (a + 1))
    (e₂ : ((Fin 3 → ZMod L) × (Fin 2 × Fin 2)) × Fin 2 ≃ Fin (b + 1)) {t : ℝ}
    (ht1 : (3840 : ℝ) * Q * k - 3840 * Q * k / (32000 * k) ≤ t)
    (ht2 : t ≤ (3840 : ℝ) * Q * k + 3840 * Q * k / (32000 * k)) :
    ∃ N : ℕ,
      IsTickCount {x : EchoSigma (a * (b + 1) + b) | x.2 ∈ readyArc 2}
        {x : EchoSigma (a * (b + 1) + b) | x.2 ∈ displayArc}
        (fun s => coincFlow e₁ e₂
          (latticeDiracHam (L := L) (fun i : Fin 3 => pauli 0 ⊗ₖ pauli i)
            (pauli 2 ⊗ₖ (1 : Matrix (Fin 2) (Fin 2) ℂ)) 2 (famMu k))
          (deviceHamD (L := L) (fun i : Fin 3 => pauli 0 ⊗ₖ pauli i)
            (pauli 2 ⊗ₖ (1 : Matrix (Fin 2) (Fin 2) ℂ)) 2 (swiftMu k)
            (swiftMu k + 16 / (Q : ℝ))) 0
          (gateOp (Prod.fst : (Fin 3 → ZMod L) × (Fin 2 × Fin 2) → Fin 3 → ZMod L)
            (shiftedDeviceSiteD (S := Fin 2 × Fin 2) (famMovSite L Q k swiftStart))
            (fun k' k'' => ¬ torusNear L (fun _ => Real.pi / (20000 * k)) k' k'')
            (levelSwap ((Fin 3 → ZMod L) × (Fin 2 × Fin 2))))
          trainF_periodic (scaledTrainF_periodic (2 * (3 / 5) / (Q : ℝ))) contDiff_trainF
          (contDiff_scaledTrainF (2 * (3 / 5) / (Q : ℝ))) s
          ((idxArenaEquiv (prodIdx e₁ e₂)
            (prodRay (Projectivization.mk ℂ _ (famPacket_ne_zero hk hQ hL 3))
              (Projectivization.mk ℂ _
                (famDevice_ne_zero hk hQ hL (swiftMu_pos hk) (heavyLo Q)))), arrivalFibre),
            ((((1 / 12 : ℝ) : CircleFibre)), (0 : AddCircle (1 : ℝ))))) t N
      ∧ |(N : ℝ) * (2 * Real.pi / (16 / (Q : ℝ))) - 2304 * Q * k| ≤ 10 * Q := by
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
  have hΔ : 16 / (Q : ℝ) ≤ swiftMu k / (10 ^ 9 * k) := by
    have h1 : 1 / (10 ^ 12 * (k : ℝ) ^ 2) = 1 / (1000 * (k : ℝ)) / (10 ^ 9 * k) := by
      field_simp
      ring
    have h2 : 1 / (1000 * (k : ℝ)) / (10 ^ 9 * k) ≤ swiftMu k / (10 ^ 9 * k) :=
      div_le_div_of_nonneg_right (one_div_le_swiftMu hk) (by positivity)
    linarith
  have hsn : ∀ l, 60000 * (|(swiftStart l : ℝ)| / ((32000 : ℕ) : ℝ)
      + 152 * ((3840 : ℕ) : ℝ) / 10 ^ 7) ≤ 32768 := fun l => by
    fin_cases l <;> norm_num [swiftStart]
  have hci : |(swiftStart 1 : ℝ)| ≤ 30000 := by norm_num [swiftStart]
  have hap : (32768 : ℝ) < 12000 * (|(swiftStart 1 : ℝ)| / ((1500 : ℕ) : ℝ)
      - 151 * ((3840 : ℕ) : ℝ) / 10 ^ 7) := by norm_num [swiftStart]
  obtain ⟨N, hN, hb⟩ := torus_family_device_count_band (τ := 3840) (D := 1500) (W := 32000)
    hk hQ hL 3 e₁ e₂ (swiftMu_pos hk) (one_div_le_swiftMu hk) (heavyLo Q)
    (fun l => heavyMom_eq_angle hk hQ1 hL l) (r := 3 / 5) (r₀ := 3 / 5) (by norm_num)
    (by norm_num) (by norm_num) le_rfl (by norm_num)
    (swiftRate_mem hk hΔ0 hΔ) swiftRelV (swift_rel_le hk) swiftStart (by norm_num)
    (by norm_num) swiftRelV_mul hsn 1 hci (by norm_num) (by norm_num) (by norm_num) hap
    (t := t) (by push_cast; linarith) (by push_cast; linarith)
  refine ⟨N, hN, ?_⟩
  have hB := mul_le_mul_of_nonneg_left bandDevB_swift_le hQ0.le
  push_cast at hb hB
  have e : (3 : ℝ) / 5 * (3840 * Q * k) = 2304 * Q * k := by ring
  rw [e] at hb
  linarith

end Run

end CSD.RecordLayer

end
