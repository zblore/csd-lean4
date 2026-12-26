/-
Copyright (c) 2026 Zayn Blore. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zayn Blore
-/
module

public import CsdLean4.RecordLayer.SwiftGroupChart
public import CsdLean4.RecordLayer.SwiftClock

/-!
# A group of five clocks at four fifths of the lattice's speed, from the flow

**Category:** 7-SigmaLayer (the record layer). BACKLOG #447, RS10, tasks 9, 11, 12 and 13, owed
item (c) of block (26): a group at another speed against the resting group; obligations UO-28,
UO-30, UO-31. No new assumption.

`torus_swift_clock_reading` (UD-443) is one clock at `4/5` of the lattice's speed met by the
family's fourth messenger. Here five such clocks are met by the family's four messengers, for
each of two events, and their readings give the chart of `RecordLayer/SwiftGroupChart.lean`.

* `swiftGroupRelV`, ★ `swift_group_rel_le` — each of the family's messengers gains on a swift
  clock at its supplied relative velocity;
* `swC`, `swAx`, `swD₁`, `swW₁`, `swD₂`, `swW₂` and the conditions `swift_cond_*`,
  `swift_fifth_band₁`, `swift_fifth_band₂` — each run's numbers, and each bound at most `13`;
* `swiftGroupRun`, ★★ `torus_swift_group_count` — one swift clock met by any of the four
  messengers: the count is within `Q · bandDevB (3/5) (3/5) τ D W` of `(3/5) τ Q k`;
* `SwiftWindows`, `SwiftTickCounts`, `swiftReading`, `swiftReadingsFirst`,
  `swiftReadingsSecond`;
* ★★★ `torus_swift_family_charts` — **ten tick counts, each of its own flow, whose corrected
  readings are within `52 Q` of the swift group's distances from the first event and of
  `3328 Q k` plus those distances from the second**;
* ★★★ `torus_swift_groups_family` — **for `k ≥ 3`, thirty tick counts (the resting group, the
  group at `3/5`, the group at `4/5`) whose readings give the comparisons of
  `swift_groups_charts_linear` with `e = 52 Q`: the boost at `4/5` between the resting and the
  swift charts, the boost at `5/13` between the two moving groups' charts, and one interval.**

## Exact scope

* **A second speed against the resting group, `4/5`, with the clock rate `3/5`** (UD-443), on
  the same line as the group at `3/5`. A group off the axes is not built.
* **The first messenger overtakes a swift clock at one fifth of the lattice's speed**, so its
  two runs (and the fifth clock's) have their own fractions `D` and `W`; the reading windows
  of those runs are wider (`W` between `6400` and `10800`).
* **Ten flows, not one arena**; each run has its messenger started at the origin of the
  lattice; the second event is read by five further clocks of the group.
* **The velocity, the places and the offsets are supplied.** The offsets, in units of
  `1024 Q k`, are `4, −16, −16, −8/3, 6` for the first event and `3, −17, −17, −11/3, 7/2` for
  the second. Flow times (UA-7); `Q ≥ 10⁴⁰ k⁸`.

References: `specs/future-work.md` (records to spacetime); `specs/BACKLOG.md` #447, #444;
`specs/unified-record-spacetime-plan.md` (UO-28, UO-30, UO-31, UD-346, UD-443, UD-460,
UD-464, UD-465); `RecordLayer/SwiftClock.lean` (`swiftMu`, `swiftRate_mem`,
`torus_swift_clock_reading`); `RecordLayer/FamilyDeviceBand.lean`
(`torus_family_device_count_band`, `bandDevB`); `RecordLayer/SwiftGroupChart.lean`
(`swift_chart_linear`, `swift_groups_charts_linear`); `RecordLayer/TwoSpeedsFamily.lean`
(`torus_opposite_groups_family`, the same for the group at `−3/5`);
`RecordLayer/UnifiedTorusFamilyLimit.lean` (`torus_family_counts_readings`).
-/

@[expose] public section

noncomputable section

open CSD.CV CSD.LF4 Projectivization Matrix.UnitaryGroup MeasureTheory NormedSpace Set
open scoped Manifold ContDiff Matrix Matrix.Norms.L2Operator LinearAlgebra.Projectivization
open scoped Topology Kronecker RealInnerProductSpace

namespace CSD.RecordLayer

/-! ### The swift clocks met by the family's four messengers -/

/-- The velocity at which the family's messenger `j` gains on a swift clock. -/
def swiftGroupRelV (j : Fin 4) (i : Fin 3) : ℝ :=
  4 * (isoDir j i : ℝ) / 3 - if i = 0 then 16 / 5 else 0

/-- ★ **The messenger `j` gains on a swift clock at `swiftGroupRelV j`**, within
`151/(10⁷ k)`, for `k ≥ 2`. -/
theorem swift_group_rel_le {k : ℕ} (hk2 : 2 ≤ k) (j : Fin 4) (i : Fin 3) :
    |groupVelD 2 (famMu k) (famMom k j) i - groupVelD 2 (swiftMu k) (heavyMom k) i
      - swiftGroupRelV j i| ≤ 151 / (10 ^ 7 * k) := by
  have hk : 1 ≤ k := le_trans (by norm_num) hk2
  have hk1 : (1 : ℝ) ≤ k := by exact_mod_cast hk
  have hkr : (2 : ℝ) ≤ k := by exact_mod_cast hk2
  have hk0 : (0 : ℝ) < k := by linarith
  have hm := abs_le.1 (abs_groupVelD_fam_sub_le hk j i)
  have hn2 : (isoDir j i : ℝ) ≤ 3 := by exact_mod_cast isoDir_le j i
  have hn0 : (0 : ℝ) ≤ isoDir j i := Nat.cast_nonneg _
  have hq0 : 0 ≤ 148 / 10 ^ 7 / (k : ℝ) ^ 2 := by positivity
  have hmn : (isoDir j i : ℝ) / 3 * (148 / 10 ^ 7 / (k : ℝ) ^ 2)
      ≤ 3 / 3 * (148 / 10 ^ 7 / (k : ℝ) ^ 2) :=
    mul_le_mul_of_nonneg_right (by linarith) hq0
  have hq : 3 / 3 * (148 / 10 ^ 7 / (k : ℝ) ^ 2) + 256 / (10 ^ 8 * (k : ℝ) ^ 2)
      ≤ 151 / (10 ^ 7 * k) := by
    have e : 3 / 3 * (148 / 10 ^ 7 / (k : ℝ) ^ 2) + 256 / (10 ^ 8 * (k : ℝ) ^ 2)
        = (3 / 3 * 148 / 10 ^ 7 + 256 / 10 ^ 8) / (k : ℝ) ^ 2 := by
      field_simp
    have e' : (151 : ℝ) / (10 ^ 7 * k) = 151 / 10 ^ 7 / k := by field_simp
    rw [e, e']
    rw [div_le_div_iff₀ (by positivity) hk0]
    have h9 : (3 / 3 * 148 / 10 ^ 7 + 256 / 10 ^ 8 : ℝ) ≤ 151 / 10 ^ 7 * k := by linarith
    have := mul_le_mul_of_nonneg_right h9 hk0.le
    nlinarith
  have h0q : 0 ≤ 256 / (10 ^ 8 * (k : ℝ) ^ 2) := by positivity
  by_cases hi : i = 0
  · subst hi
    have hu := abs_le.1 (abs_groupVelD_swift_sub_le hk)
    have ec : swiftGroupRelV j 0 = 4 * (isoDir j 0 : ℝ) / 3 - 16 / 5 := by
      simp [swiftGroupRelV]
    rw [ec, abs_le]
    constructor <;> linarith [hm.1, hm.2, hu.1, hu.2]
  · have ec : swiftGroupRelV j i = 4 * (isoDir j i : ℝ) / 3 := by
      simp [swiftGroupRelV, hi]
    rw [ec, groupVelD_heavyMom_of_ne k _ _ hi, abs_le]
    constructor <;> linarith [hm.1, hm.2]

/-- The starts of the swift group's clocks, in units of `1024 Q k` sites for the first event
and `1280 Q k` for the second: `5 n̂ − 12 e₁`. -/
def swC (j : Fin 4) (i : Fin 3) : ℤ := 5 * (isoDir j i : ℤ) - (if i = 0 then 12 else 0)

/-- An axis on which the messenger `j` and its clock start well apart. -/
def swAx : Fin 4 → Fin 3 := ![0, 1, 2, 1]

/-- The fractions of the meeting time before which each first-event run is apart. -/
def swD₁ : Fin 4 → ℕ := ![1050, 1500, 1500, 1500]

/-- The fractions of the meeting time that set each first-event reading window. -/
def swW₁ : Fin 4 → ℕ := ![6400, 32000, 32000, 32000]

/-- The same for the second event. -/
def swD₂ : Fin 4 → ℕ := ![1300, 2000, 2000, 2000]

/-- The same for the second event. -/
def swW₂ : Fin 4 → ℕ := ![8200, 48000, 48000, 48000]

theorem swift_cond_cv₁ (j : Fin 4) (l : Fin 3) :
    swiftGroupRelV j l * ((3840 : ℕ) : ℝ) = (((1024 * swC j l : ℤ)) : ℝ) := by
  fin_cases j <;> fin_cases l <;> norm_num [swiftGroupRelV, swC, isoDir]

theorem swift_cond_sn₁ (j : Fin 4) (l : Fin 3) :
    60000 * (|(((1024 * swC j l : ℤ)) : ℝ)| / ((swW₁ j : ℕ) : ℝ)
      + 152 * ((3840 : ℕ) : ℝ) / 10 ^ 7) ≤ 32768 := by
  fin_cases j <;> fin_cases l <;> norm_num [swC, isoDir, swW₁]

theorem swift_cond_ci₁ (j : Fin 4) :
    |(((1024 * swC j (swAx j) : ℤ)) : ℝ)| ≤ 30000 := by
  fin_cases j <;> norm_num [swC, isoDir, swAx]

theorem swift_cond_D₁ (j : Fin 4) : 1 ≤ swD₁ j ∧ swD₁ j ≤ swW₁ j ∧ 1000 ≤ swW₁ j := by
  fin_cases j <;> norm_num [swD₁, swW₁]

theorem swift_cond_ap₁ (j : Fin 4) :
    (32768 : ℝ) < 12000 * (|(((1024 * swC j (swAx j) : ℤ)) : ℝ)| / ((swD₁ j : ℕ) : ℝ)
      - 151 * ((3840 : ℕ) : ℝ) / 10 ^ 7) := by
  fin_cases j <;> norm_num [swC, isoDir, swAx, swD₁]

theorem swift_cond_band₁ (j : Fin 4) :
    bandDevB (3 / 5) (3 / 5) ((3840 : ℕ) : ℝ) ((swD₁ j : ℕ) : ℝ) ((swW₁ j : ℕ) : ℝ)
      ≤ 13 := by
  have hπ := Real.pi_lt_d2
  fin_cases j <;> (unfold bandDevB; norm_num [swD₁, swW₁]; linarith)

theorem swift_cond_cv₂ (j : Fin 4) (l : Fin 3) :
    swiftGroupRelV j l * ((4800 : ℕ) : ℝ) = (((1280 * swC j l : ℤ)) : ℝ) := by
  fin_cases j <;> fin_cases l <;> norm_num [swiftGroupRelV, swC, isoDir]

theorem swift_cond_sn₂ (j : Fin 4) (l : Fin 3) :
    60000 * (|(((1280 * swC j l : ℤ)) : ℝ)| / ((swW₂ j : ℕ) : ℝ)
      + 152 * ((4800 : ℕ) : ℝ) / 10 ^ 7) ≤ 32768 := by
  fin_cases j <;> fin_cases l <;> norm_num [swC, isoDir, swW₂]

theorem swift_cond_ci₂ (j : Fin 4) :
    |(((1280 * swC j (swAx j) : ℤ)) : ℝ)| ≤ 30000 := by
  fin_cases j <;> norm_num [swC, isoDir, swAx]

theorem swift_cond_D₂ (j : Fin 4) : 1 ≤ swD₂ j ∧ swD₂ j ≤ swW₂ j ∧ 1000 ≤ swW₂ j := by
  fin_cases j <;> norm_num [swD₂, swW₂]

theorem swift_cond_ap₂ (j : Fin 4) :
    (32768 : ℝ) < 12000 * (|(((1280 * swC j (swAx j) : ℤ)) : ℝ)| / ((swD₂ j : ℕ) : ℝ)
      - 151 * ((4800 : ℕ) : ℝ) / 10 ^ 7) := by
  fin_cases j <;> norm_num [swC, isoDir, swAx, swD₂]

theorem swift_cond_band₂ (j : Fin 4) :
    bandDevB (3 / 5) (3 / 5) ((4800 : ℕ) : ℝ) ((swD₂ j : ℕ) : ℝ) ((swW₂ j : ℕ) : ℝ)
      ≤ 13 := by
  have hπ := Real.pi_lt_d2
  fin_cases j <;> (unfold bandDevB; norm_num [swD₂, swW₂]; linarith)

theorem swift_fifth_band₁ :
    bandDevB (3 / 5) (3 / 5) ((5760 : ℕ) : ℝ) ((1600 : ℕ) : ℝ) ((10100 : ℕ) : ℝ) ≤ 13 := by
  have hπ := Real.pi_lt_d2
  unfold bandDevB
  norm_num
  linarith

theorem swift_fifth_band₂ :
    bandDevB (3 / 5) (3 / 5) ((6080 : ℕ) : ℝ) ((1650 : ℕ) : ℝ) ((10800 : ℕ) : ℝ) ≤ 13 := by
  have hπ := Real.pi_lt_d2
  unfold bandDevB
  norm_num
  linarith

section Runs

variable {L : ℕ} [NeZero L] {a b : ℕ}

/-- **The run of one clock of the swift group**: the family's messenger `j`, started at the
origin, and the swift clock (rest energy `6κ/k`, momentum `2κ/k` along the first axis),
started at `Q k · cv`, with the family's gate and a pointer of profile `6/(5 Q)`. -/
def swiftGroupRun {Q k : ℕ} (hk : 1 ≤ k) (hQ : 10 ^ 40 * k ^ 8 ≤ Q) (hL : L = 65536 * Q * k)
    (j : Fin 4) (e₁ : (Fin 3 → ZMod L) × (Fin 2 × Fin 2) ≃ Fin (a + 1))
    (e₂ : ((Fin 3 → ZMod L) × (Fin 2 × Fin 2)) × Fin 2 ≃ Fin (b + 1)) (cv : Fin 3 → ℤ)
    (s : ℝ) : EchoSigma (a * (b + 1) + b) :=
  coincFlow e₁ e₂
    (latticeDiracHam (L := L) (fun i : Fin 3 => pauli 0 ⊗ₖ pauli i)
      (pauli 2 ⊗ₖ (1 : Matrix (Fin 2) (Fin 2) ℂ)) 2 (famMu k))
    (deviceHamD (L := L) (fun i : Fin 3 => pauli 0 ⊗ₖ pauli i)
      (pauli 2 ⊗ₖ (1 : Matrix (Fin 2) (Fin 2) ℂ)) 2 (swiftMu k)
      (swiftMu k + 16 / (Q : ℝ))) 0
    (gateOp (Prod.fst : (Fin 3 → ZMod L) × (Fin 2 × Fin 2) → Fin 3 → ZMod L)
      (shiftedDeviceSiteD (S := Fin 2 × Fin 2) (famMovSite L Q k cv))
      (fun k' k'' => ¬ torusNear L (fun _ => Real.pi / (20000 * k)) k' k'')
      (levelSwap ((Fin 3 → ZMod L) × (Fin 2 × Fin 2))))
    trainF_periodic (scaledTrainF_periodic (2 * (3 / 5) / (Q : ℝ))) contDiff_trainF
    (contDiff_scaledTrainF (2 * (3 / 5) / (Q : ℝ))) s
    ((idxArenaEquiv (prodIdx e₁ e₂)
      (prodRay (Projectivization.mk ℂ _ (famPacket_ne_zero hk hQ hL j))
        (Projectivization.mk ℂ _
          (famDevice_ne_zero hk hQ hL (swiftMu_pos hk) (heavyLo Q)))), arrivalFibre),
      ((((1 / 12 : ℝ) : CircleFibre)), (0 : AddCircle (1 : ℝ))))

/-- ★★ **One clock of the swift group, from the flow.** The lattice `L = 65536 Q k`,
`Q ≥ 10⁴⁰ k⁸`; the family's messenger `j` and a swift clock started at `Q k · cv` where
`swiftGroupRelV j · τ = cv`. At every reading time within `τ Q k/(W k)` of the meeting
`τ Q k` the pointer has a tick count whose product with the rest tick is within
`Q · bandDevB (3/5) (3/5) τ D W` of `(3/5) τ Q k`. -/
theorem torus_swift_group_count {Q k τ D W : ℕ} (hk : 1 ≤ k) (hk2 : 2 ≤ k) (hQ : 10 ^ 40 * k ^ 8
    ≤ Q)
    (hL : L = 65536 * Q * k) (j : Fin 4) (e₁ : (Fin 3 → ZMod L) × (Fin 2 × Fin 2) ≃ Fin (a + 1))
    (e₂ : ((Fin 3 → ZMod L) × (Fin 2 × Fin 2)) × Fin 2 ≃ Fin (b + 1)) (cv : Fin 3 → ℤ)
    (hτ0 : 0 < τ) (hτ : τ ≤ 6144) (hcv : ∀ l, swiftGroupRelV j l * τ = (cv l : ℝ))
    (hsn : ∀ l, 60000 * (|(cv l : ℝ)| / W + 152 * τ / 10 ^ 7) ≤ 32768)
    (i₀ : Fin 3) (hci : |(cv i₀ : ℝ)| ≤ 30000) (hD1 : 1 ≤ D) (hDW : D ≤ W) (hW : 1000 ≤ W)
    (hap : 32768 < 12000 * (|(cv i₀ : ℝ)| / D - 151 * τ / 10 ^ 7)) {t : ℝ}
    (ht1 : (τ : ℝ) * Q * k - (τ : ℝ) * Q * k / (W * k) ≤ t)
    (ht2 : t ≤ (τ : ℝ) * Q * k + (τ : ℝ) * Q * k / (W * k)) :
    ∃ N : ℕ, IsTickCount {x : EchoSigma (a * (b + 1) + b) | x.2 ∈ readyArc 2}
      {x : EchoSigma (a * (b + 1) + b) | x.2 ∈ displayArc}
        (swiftGroupRun hk hQ hL j e₁ e₂ cv) t N
      ∧ |(N : ℝ) * (2 * Real.pi / (16 / (Q : ℝ))) - 3 / 5 * ((τ : ℝ) * Q * k)|
          ≤ Q * bandDevB (3 / 5) (3 / 5) τ D W := by
  have hk1 : (1 : ℝ) ≤ k := by exact_mod_cast hk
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
  have hΔ : 16 / (Q : ℝ) ≤ swiftMu k / (10 ^ 9 * k) := by
    have h1 : 1 / (10 ^ 12 * (k : ℝ) ^ 2) = 1 / (1000 * (k : ℝ)) / (10 ^ 9 * k) := by
      field_simp
      ring
    have h2 : 1 / (1000 * (k : ℝ)) / (10 ^ 9 * k) ≤ swiftMu k / (10 ^ 9 * k) :=
      div_le_div_of_nonneg_right (one_div_le_swiftMu hk) (by positivity)
    linarith
  have hτr : (τ : ℝ) ≤ 6144 := by exact_mod_cast hτ
  exact torus_family_device_count_band hk hQ hL j e₁ e₂ (swiftMu_pos hk)
    (one_div_le_swiftMu hk) (heavyLo Q) (fun l => heavyMom_eq_angle hk hQ1 hL l)
    (r := 3 / 5) (r₀ := 3 / 5) (by norm_num) (by norm_num) (by norm_num) le_rfl (by linarith)
    (swiftRate_mem hk hΔ0 hΔ) (swiftGroupRelV j) (swift_group_rel_le hk2 j) cv hτ0 hτ hcv hsn
    i₀ hci hD1 hDW hW hap ht1 ht2

/-- **The swift group's reading windows**: each reading time within the meeting time divided
by `W k` of its meeting. -/
def SwiftWindows (Q k : ℕ) (u₁ u₂ : Fin 4 → ℝ) (uE₁ uE₂ : ℝ) : Prop :=
  (∀ j, (((3840 : ℕ) : ℝ) * Q * k - ((3840 : ℕ) : ℝ) * Q * k / (((swW₁ j : ℕ) : ℝ) * k) ≤ u₁ j
      ∧ u₁ j ≤ ((3840 : ℕ) : ℝ) * Q * k + ((3840 : ℕ) : ℝ) * Q * k / (((swW₁ j : ℕ) : ℝ) * k)))
  ∧ (((5760 : ℕ) : ℝ) * Q * k - ((5760 : ℕ) : ℝ) * Q * k / (((10100 : ℕ) : ℝ) * k) ≤ uE₁
    ∧ uE₁ ≤ ((5760 : ℕ) : ℝ) * Q * k + ((5760 : ℕ) : ℝ) * Q * k / (((10100 : ℕ) : ℝ) * k))
  ∧ (∀ j, (((4800 : ℕ) : ℝ) * Q * k - ((4800 : ℕ) : ℝ) * Q * k / (((swW₂ j : ℕ) : ℝ) * k) ≤ u₂ j
      ∧ u₂ j ≤ ((4800 : ℕ) : ℝ) * Q * k + ((4800 : ℕ) : ℝ) * Q * k / (((swW₂ j : ℕ) : ℝ) * k)))
  ∧ (((6080 : ℕ) : ℝ) * Q * k - ((6080 : ℕ) : ℝ) * Q * k / (((10800 : ℕ) : ℝ) * k) ≤ uE₂
    ∧ uE₂ ≤ ((6080 : ℕ) : ℝ) * Q * k + ((6080 : ℕ) : ℝ) * Q * k / (((10800 : ℕ) : ℝ) * k))

/-- **The ten tick counts** of the swift group, each of its own flow: for each event the four
clocks met by the family's four messengers and a fifth met by the first. -/
def SwiftTickCounts {Q k : ℕ} (hk : 1 ≤ k) (hQ : 10 ^ 40 * k ^ 8 ≤ Q)
    (hL : L = 65536 * Q * k) (e₁ : (Fin 3 → ZMod L) × (Fin 2 × Fin 2) ≃ Fin (a + 1))
    (e₂ : ((Fin 3 → ZMod L) × (Fin 2 × Fin 2)) × Fin 2 ≃ Fin (b + 1))
    (u₁ u₂ : Fin 4 → ℝ) (uE₁ uE₂ : ℝ) (C₁ C₂ : Fin 4 → ℕ) (CE₁ CE₂ : ℕ) : Prop :=
  (∀ j, IsTickCount {x : EchoSigma (a * (b + 1) + b) | x.2 ∈ readyArc 2}
      {x : EchoSigma (a * (b + 1) + b) | x.2 ∈ displayArc}
      (swiftGroupRun hk hQ hL j e₁ e₂ (fun l => 1024 * swC j l)) (u₁ j) (C₁ j))
  ∧ IsTickCount {x : EchoSigma (a * (b + 1) + b) | x.2 ∈ readyArc 2}
      {x : EchoSigma (a * (b + 1) + b) | x.2 ∈ displayArc}
      (swiftGroupRun hk hQ hL 0 e₁ e₂ (![4608, 0, 0] : Fin 3 → ℤ)) uE₁ CE₁
  ∧ (∀ j, IsTickCount {x : EchoSigma (a * (b + 1) + b) | x.2 ∈ readyArc 2}
      {x : EchoSigma (a * (b + 1) + b) | x.2 ∈ displayArc}
      (swiftGroupRun hk hQ hL j e₁ e₂ (fun l => 1280 * swC j l)) (u₂ j) (C₂ j))
  ∧ IsTickCount {x : EchoSigma (a * (b + 1) + b) | x.2 ∈ readyArc 2}
      {x : EchoSigma (a * (b + 1) + b) | x.2 ∈ displayArc}
      (swiftGroupRun hk hQ hL 0 e₁ e₂ (![4864, 0, 0] : Fin 3 → ℤ)) uE₂ CE₂

end Runs

/-- **A swift clock's corrected reading**: four times the count's time less the clock's
offset, in units of `1024 Q`. -/
def swiftReading (Q X off : ℝ) : ℝ := 4 * X - off * (1024 * Q)

/-- **The swift group's corrected readings of the first event.** -/
def swiftReadingsFirst (Q k : ℕ) (C : Fin 4 → ℕ) (CE : ℕ) : Fin 5 → ℝ :=
  ![swiftReading ((Q : ℝ) * k) ((C 0 : ℝ) * (2 * Real.pi / (16 / (Q : ℝ)))) 4,
    swiftReading ((Q : ℝ) * k) ((C 1 : ℝ) * (2 * Real.pi / (16 / (Q : ℝ)))) (-16),
    swiftReading ((Q : ℝ) * k) ((C 2 : ℝ) * (2 * Real.pi / (16 / (Q : ℝ)))) (-16),
    swiftReading ((Q : ℝ) * k) ((C 3 : ℝ) * (2 * Real.pi / (16 / (Q : ℝ)))) (-8 / 3),
    swiftReading ((Q : ℝ) * k) ((CE : ℝ) * (2 * Real.pi / (16 / (Q : ℝ)))) 6]

/-- **The swift group's corrected readings of the second event.** -/
def swiftReadingsSecond (Q k : ℕ) (C : Fin 4 → ℕ) (CE : ℕ) : Fin 5 → ℝ :=
  ![swiftReading ((Q : ℝ) * k) ((C 0 : ℝ) * (2 * Real.pi / (16 / (Q : ℝ)))) 3,
    swiftReading ((Q : ℝ) * k) ((C 1 : ℝ) * (2 * Real.pi / (16 / (Q : ℝ)))) (-17),
    swiftReading ((Q : ℝ) * k) ((C 2 : ℝ) * (2 * Real.pi / (16 / (Q : ℝ)))) (-17),
    swiftReading ((Q : ℝ) * k) ((C 3 : ℝ) * (2 * Real.pi / (16 / (Q : ℝ)))) (-11 / 3),
    swiftReading ((Q : ℝ) * k) ((CE : ℝ) * (2 * Real.pi / (16 / (Q : ℝ)))) (7 / 2)]

section Charts

variable {L : ℕ} [NeZero L] {a b : ℕ}

set_option maxHeartbeats 3200000 in
/-- ★★★ **The swift group's readings of both events, from the flow.** For `k ≥ 2`,
`Q ≥ 10⁴⁰ k⁸`, `L = 65536 Q k`, and reading times in the ten windows: there are ten tick
counts, each of its own flow, such that the corrected readings of the first event are within
`52 Q` of the group's five distances, and those of the second within `52 Q` of `3328 Q k` plus
the same distances. -/
theorem torus_swift_family_charts {Q k : ℕ} (hk : 1 ≤ k) (hk2 : 2 ≤ k) (hQ : 10 ^ 40 * k ^ 8 ≤ Q)
    (hL : L = 65536 * Q * k) (e₁ : (Fin 3 → ZMod L) × (Fin 2 × Fin 2) ≃ Fin (a + 1))
    (e₂ : ((Fin 3 → ZMod L) × (Fin 2 × Fin 2)) × Fin 2 ≃ Fin (b + 1))
    {u₁ u₂ : Fin 4 → ℝ} {uE₁ uE₂ : ℝ} (hw : SwiftWindows Q k u₁ u₂ uE₁ uE₂) :
    ∃ (C₁ C₂ : Fin 4 → ℕ) (CE₁ CE₂ : ℕ),
      SwiftTickCounts hk hQ hL e₁ e₂ u₁ u₂ uE₁ uE₂ C₁ C₂ CE₁ CE₂
      ∧ FiveReadingsNear (swiftReadingsFirst Q k C₁ CE₁) (swiftDists ((Q : ℝ) * k)) 0 (52 * Q)
      ∧ FiveReadingsNear (swiftReadingsSecond Q k C₂ CE₂) (swiftDists ((Q : ℝ) * k))
          (3328 * ((Q : ℝ) * k)) (52 * Q) := by
  obtain ⟨hu₁, huE₁, hu₂, huE₂⟩ := hw
  have hk1 : (1 : ℝ) ≤ k := by exact_mod_cast hk
  have hQr : (10 : ℝ) ^ 40 * (k : ℝ) ^ 8 ≤ Q := by exact_mod_cast hQ
  have hk8 : (1 : ℝ) ≤ (k : ℝ) ^ 8 := one_le_pow₀ hk1
  have hQ0 : (0 : ℝ) < Q := lt_of_lt_of_le (by positivity) hQr
  have key : ∀ {N τ : ℕ} {B : ℝ},
      |(N : ℝ) * (2 * Real.pi / (16 / (Q : ℝ))) - 3 / 5 * ((τ : ℝ) * Q * k)| ≤ Q * B → B ≤ 13 →
      ∀ {off c : ℝ}, 4 * (3 / 5) * (τ : ℝ) - off * 1024 = c →
      |swiftReading ((Q : ℝ) * k) ((N : ℝ) * (2 * Real.pi / (16 / (Q : ℝ)))) off - c * ((Q : ℝ)
          * k)| ≤ 52 * Q := by
    intro N τ B h hB off c hc
    have e : swiftReading ((Q : ℝ) * k) ((N : ℝ) * (2 * Real.pi / (16 / (Q : ℝ)))) off - c * ((Q
        : ℝ) * k)
        = 4 * ((N : ℝ) * (2 * Real.pi / (16 / (Q : ℝ))) - 3 / 5 * ((τ : ℝ) * Q * k)) := by
      unfold swiftReading
      rw [← hc]
      ring
    rw [e, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 4)]
    have := mul_le_mul_of_nonneg_left hB hQ0.le
    linarith
  have hcount₁ := fun j => torus_swift_group_count (τ := 3840) (D := swD₁ j) (W := swW₁ j)
    hk hk2 hQ hL j e₁ e₂ (fun l => 1024 * swC j l) (by norm_num) (by norm_num) (swift_cond_cv₁ j)
    (swift_cond_sn₁ j) (swAx j) (swift_cond_ci₁ j) (swift_cond_D₁ j).1
    (swift_cond_D₁ j).2.1 (swift_cond_D₁ j).2.2 (swift_cond_ap₁ j)
    (hu₁ j).1 (hu₁ j).2
  choose C₁ hC₁ using hcount₁
  obtain ⟨CE₁, hCE₁, hCE₁b⟩ := torus_swift_group_count (τ := 5760) (D := 1600) (W := 10100)
    hk hk2 hQ hL 0 e₁ e₂ (![4608, 0, 0] : Fin 3 → ℤ) (by norm_num) (by norm_num)
    (fun l => by fin_cases l <;> norm_num [swiftGroupRelV, isoDir])
    (fun l => by fin_cases l <;> norm_num)
    0 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    huE₁.1 huE₁.2
  have hcount₂ := fun j => torus_swift_group_count (τ := 4800) (D := swD₂ j) (W := swW₂ j)
    hk hk2 hQ hL j e₁ e₂ (fun l => 1280 * swC j l) (by norm_num) (by norm_num) (swift_cond_cv₂ j)
    (swift_cond_sn₂ j) (swAx j) (swift_cond_ci₂ j) (swift_cond_D₂ j).1
    (swift_cond_D₂ j).2.1 (swift_cond_D₂ j).2.2 (swift_cond_ap₂ j)
    (hu₂ j).1 (hu₂ j).2
  choose C₂ hC₂ using hcount₂
  obtain ⟨CE₂, hCE₂, hCE₂b⟩ := torus_swift_group_count (τ := 6080) (D := 1650) (W := 10800)
    hk hk2 hQ hL 0 e₁ e₂ (![4864, 0, 0] : Fin 3 → ℤ) (by norm_num) (by norm_num)
    (fun l => by fin_cases l <;> norm_num [swiftGroupRelV, isoDir])
    (fun l => by fin_cases l <;> norm_num)
    0 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    huE₂.1 huE₂.2
  have hnear₁ : FiveReadingsNear
      ![swiftReading ((Q : ℝ) * k) ((C₁ 0 : ℝ) * (2 * Real.pi / (16 / (Q : ℝ)))) 4,
        swiftReading ((Q : ℝ) * k) ((C₁ 1 : ℝ) * (2 * Real.pi / (16 / (Q : ℝ)))) (-16),
        swiftReading ((Q : ℝ) * k) ((C₁ 2 : ℝ) * (2 * Real.pi / (16 / (Q : ℝ)))) (-16),
        swiftReading ((Q : ℝ) * k) ((C₁ 3 : ℝ) * (2 * Real.pi / (16 / (Q : ℝ)))) (-8 / 3),
        swiftReading ((Q : ℝ) * k) ((CE₁ : ℝ) * (2 * Real.pi / (16 / (Q : ℝ)))) 6]
      (swiftDists ((Q : ℝ) * k)) 0 (52 * Q) := by
    intro i
    fin_cases i
    · exact (show |swiftReading ((Q : ℝ) * k) ((C₁ 0 : ℝ) * (2 * Real.pi / (16 / (Q : ℝ)))) 4
          - 0 - 1024 * ((Q : ℝ) * k) * 5| ≤ 52 * Q by
        have h := key (hC₁ 0).2 (swift_cond_band₁ 0) (off := 4) (c := 5120) (by norm_num)
        convert h using 2
        ring)
    · exact (show |swiftReading ((Q : ℝ) * k) ((C₁ 1 : ℝ) * (2 * Real.pi / (16 / (Q : ℝ)))) (-16)
          - 0 - 1024 * ((Q : ℝ) * k) * 25| ≤ 52 * Q by
        have h := key (hC₁ 1).2 (swift_cond_band₁ 1) (off := (-16)) (c := 25600) (by norm_num)
        convert h using 2
        ring)
    · exact (show |swiftReading ((Q : ℝ) * k) ((C₁ 2 : ℝ) * (2 * Real.pi / (16 / (Q : ℝ)))) (-16)
          - 0 - 1024 * ((Q : ℝ) * k) * 25| ≤ 52 * Q by
        have h := key (hC₁ 2).2 (swift_cond_band₁ 2) (off := (-16)) (c := 25600) (by norm_num)
        convert h using 2
        ring)
    · exact (show |swiftReading ((Q : ℝ) * k) ((C₁ 3 : ℝ) * (2 * Real.pi / (16 / (Q : ℝ)))) (-8 / 3)
          - 0 - 1024 * ((Q : ℝ) * k) * (35 / 3)| ≤ 52 * Q by
        have h := key (hC₁ 3).2 (swift_cond_band₁ 3) (off := (-8 / 3)) (c := (35840 / 3)) (by
            norm_num)
        convert h using 2
        ring)
    · exact (show |swiftReading ((Q : ℝ) * k) ((CE₁ : ℝ) * (2 * Real.pi / (16 / (Q : ℝ)))) 6
          - 0 - 1024 * ((Q : ℝ) * k) * (15 / 2)| ≤ 52 * Q by
        have h := key hCE₁b swift_fifth_band₁ (off := 6) (c := 7680) (by norm_num)
        convert h using 2
        ring)
  have hnear₂ : FiveReadingsNear
      ![swiftReading ((Q : ℝ) * k) ((C₂ 0 : ℝ) * (2 * Real.pi / (16 / (Q : ℝ)))) 3,
        swiftReading ((Q : ℝ) * k) ((C₂ 1 : ℝ) * (2 * Real.pi / (16 / (Q : ℝ)))) (-17),
        swiftReading ((Q : ℝ) * k) ((C₂ 2 : ℝ) * (2 * Real.pi / (16 / (Q : ℝ)))) (-17),
        swiftReading ((Q : ℝ) * k) ((C₂ 3 : ℝ) * (2 * Real.pi / (16 / (Q : ℝ)))) (-11 / 3),
        swiftReading ((Q : ℝ) * k) ((CE₂ : ℝ) * (2 * Real.pi / (16 / (Q : ℝ)))) (7 / 2)]
      (swiftDists ((Q : ℝ) * k)) (3328 * ((Q : ℝ) * k)) (52 * Q) := by
    intro i
    fin_cases i
    · exact (show |swiftReading ((Q : ℝ) * k) ((C₂ 0 : ℝ) * (2 * Real.pi / (16 / (Q : ℝ)))) 3
          - 3328 * ((Q : ℝ) * k) - 1024 * ((Q : ℝ) * k) * 5| ≤ 52 * Q by
        have h := key (hC₂ 0).2 (swift_cond_band₂ 0) (off := 3) (c := 8448) (by norm_num)
        convert h using 2
        ring)
    · exact (show |swiftReading ((Q : ℝ) * k) ((C₂ 1 : ℝ) * (2 * Real.pi / (16 / (Q : ℝ)))) (-17)
          - 3328 * ((Q : ℝ) * k) - 1024 * ((Q : ℝ) * k) * 25| ≤ 52 * Q by
        have h := key (hC₂ 1).2 (swift_cond_band₂ 1) (off := (-17)) (c := 28928) (by norm_num)
        convert h using 2
        ring)
    · exact (show |swiftReading ((Q : ℝ) * k) ((C₂ 2 : ℝ) * (2 * Real.pi / (16 / (Q : ℝ)))) (-17)
          - 3328 * ((Q : ℝ) * k) - 1024 * ((Q : ℝ) * k) * 25| ≤ 52 * Q by
        have h := key (hC₂ 2).2 (swift_cond_band₂ 2) (off := (-17)) (c := 28928) (by norm_num)
        convert h using 2
        ring)
    · exact (show |swiftReading ((Q : ℝ) * k) ((C₂ 3 : ℝ) * (2 * Real.pi / (16 / (Q : ℝ)))) (-11
        / 3)
          - 3328 * ((Q : ℝ) * k) - 1024 * ((Q : ℝ) * k) * (35 / 3)| ≤ 52 * Q by
        have h := key (hC₂ 3).2 (swift_cond_band₂ 3) (off := (-11 / 3)) (c := (45824 / 3)) (by
            norm_num)
        convert h using 2
        ring)
    · exact (show |swiftReading ((Q : ℝ) * k) ((CE₂ : ℝ) * (2 * Real.pi / (16 / (Q : ℝ)))) (7 / 2)
          - 3328 * ((Q : ℝ) * k) - 1024 * ((Q : ℝ) * k) * (15 / 2)| ≤ 52 * Q by
        have h := key hCE₂b swift_fifth_band₂ (off := (7 / 2)) (c := 11008) (by norm_num)
        convert h using 2
        ring)
  exact ⟨C₁, C₂, CE₁, CE₂, ⟨fun j => (hC₁ j).1, hCE₁, fun j => (hC₂ j).1, hCE₂⟩, hnear₁, hnear₂⟩

end Charts

/-- ★★★ **A group at `4/5`, a group at `3/5` and the resting group, from the flow.** For
`k ≥ 3`, `Q ≥ 10⁴⁰ k⁸`, `L = 65536 Q k`, and reading times in the windows: there are thirty
tick counts, each of its own flow (the twenty of UD-346 and the ten of the swift group), such
that for any points fitting the three groups' readings of the two events within `52 Q`, every
conclusion of `swift_groups_charts_linear` holds with `e = 52 Q` in the unit `Q k`. -/
theorem torus_swift_groups_family {L a b Q k : ℕ} [NeZero L] (hk3 : 3 ≤ k)
    (hQ : 10 ^ 40 * k ^ 8 ≤ Q) (hL : L = 65536 * Q * k)
    (e₁ : (Fin 3 → ZMod L) × (Fin 2 × Fin 2) ≃ Fin (a + 1))
    (e₂ : ((Fin 3 → ZMod L) × (Fin 2 × Fin 2)) × Fin 2 ≃ Fin (b + 1))
    {t₁ t₂ s₁ s₂ u₁ u₂ : Fin 4 → ℝ} {tE₁ tE₂ sF₁ sF₂ uE₁ uE₂ : ℝ}
    (hw : FamilyWindows Q k t₁ t₂ s₁ s₂ tE₁ tE₂ sF₁ sF₂)
    (hwc : SwiftWindows Q k u₁ u₂ uE₁ uE₂) :
    ∃ (N₁ N₂ M₁ M₂ C₁ C₂ : Fin 4 → ℕ) (NE₁ NE₂ MF₁ MF₂ CE₁ CE₂ : ℕ),
      FamilyTickCounts (le_trans (by norm_num) hk3) hQ hL e₁ e₂ t₁ t₂ s₁ s₂ tE₁ tE₂ sF₁ sF₂
        N₁ N₂ M₁ M₂ NE₁ NE₂ MF₁ MF₂
      ∧ SwiftTickCounts (le_trans (by norm_num) hk3) hQ hL e₁ e₂ u₁ u₂ uE₁ uE₂ C₁ C₂ CE₁ CE₂
      ∧ ∀ {T₁ T₂ T₁' T₂' T₁c T₂c : ℝ} {y₁ z₂ y₁' y₂' y₁c y₂c : EuclideanSpace ℝ (Fin 3)},
        FitsFive (restPlacesFirst ((Q : ℝ) * k)) (famRestReadings Q M₁ MF₁) (52 * Q) T₁ y₁ →
        FitsFive (restPlacesSecond ((Q : ℝ) * k)) (famRestReadings Q M₂ MF₂) (52 * Q) T₂ z₂ →
        FitsFive (movPlaces ((Q : ℝ) * k)) (famMovReadings Q k N₁ NE₁) (52 * Q) T₁' y₁' →
        FitsFive (movPlaces ((Q : ℝ) * k)) (famMovReadings Q k N₂ NE₂) (52 * Q) T₂' y₂' →
        FitsFive (swiftPlaces ((Q : ℝ) * k)) (swiftReadingsFirst Q k C₁ CE₁) (52 * Q)
          T₁c y₁c →
        FitsFive (fun i => swiftEvent ((Q : ℝ) * k) + swiftPlaces ((Q : ℝ) * k) i)
          (swiftReadingsSecond Q k C₂ CE₂) (52 * Q) T₂c y₂c →
        (‖y₁c‖ ≤ 26 * (52 * Q) ∧ |T₁c| ≤ 11 * (52 * Q))
        ∧ (‖y₂c - swiftEvent ((Q : ℝ) * k)‖ ≤ 26 * (52 * Q)
          ∧ |T₂c - 3328 * ((Q : ℝ) * k)| ≤ 11 * (52 * Q))
        ∧ ‖boostD fiveDir (4 / 5) (T₁, y₁) - (T₁c, y₁c)‖ ≤ 92 * (52 * Q)
        ∧ ‖boostD fiveDir (4 / 5) (T₂, fivePlace ((Q : ℝ) * k) (9 / 4) 0 0 + z₂)
            - (T₂c, y₂c)‖ ≤ 92 * (52 * Q)
        ∧ ‖boostD fiveDir (5 / 13) (T₁', y₁') - (T₁c, y₁c)‖
            ≤ 410 * (52 * Q)
        ∧ ‖boostD fiveDir (5 / 13) (T₂', y₂') - (T₂c, y₂c)‖
            ≤ 410 * (52 * Q)
        ∧ |((T₂c - T₁c) ^ 2 - ‖y₂c - y₁c‖ ^ 2) - ((T₂' - T₁') ^ 2 - ‖y₂' - y₁'‖ ^ 2)|
            ≤ 465000 * ((Q : ℝ) * k) * (52 * Q)
        ∧ |((T₂c - T₁c) ^ 2 - ‖y₂c - y₁c‖ ^ 2)
            - ((T₂ - T₁) ^ 2 - ‖fivePlace ((Q : ℝ) * k) (9 / 4) 0 0 + z₂ - y₁‖ ^ 2)|
            ≤ 969000 * ((Q : ℝ) * k) * (52 * Q) := by
  have hk1 : 1 ≤ k := le_trans (by norm_num) hk3
  obtain ⟨N₁, N₂, M₁, M₂, NE₁, NE₂, MF₁, MF₂, hc, hrn⟩ :=
    torus_family_counts_readings (a := a) (b := b) hk1 hQ hL e₁ e₂ hw
  obtain ⟨hm₁, hm₂, hr₁, hr₂⟩ := hrn
  obtain ⟨C₁, C₂, CE₁, CE₂, hcc, hn₁, hn₂⟩ :=
    torus_swift_family_charts (a := a) (b := b) hk1 (le_trans (by norm_num) hk3) hQ hL e₁ e₂ hwc
  refine ⟨N₁, N₂, M₁, M₂, C₁, C₂, NE₁, NE₂, MF₁, MF₂, CE₁, CE₂, hc, hcc, ?_⟩
  intro T₁ T₂ T₁' T₂' T₁c T₂c y₁ z₂ y₁' y₂' y₁c y₂c f₁ f₂ f₁' f₂' fc₁ fc₂
  have hQ0 : (0 : ℝ) < Q := by
    have : 0 < Q := lt_of_lt_of_le (Nat.mul_pos (by norm_num) (pow_pos (by omega) 8)) hQ
    exact_mod_cast this
  have hk3r : (3 : ℝ) ≤ k := by exact_mod_cast hk3
  have hu : (0 : ℝ) < (Q : ℝ) * k := by positivity
  have he : 52 * (Q : ℝ) ≤ 24 * ((Q : ℝ) * k) := by nlinarith
  exact swift_groups_charts_linear hu he hm₁ hm₂ hr₁ hr₂ hn₁ hn₂ f₁ f₂ f₁' f₂' fc₁ fc₂

end CSD.RecordLayer

end
