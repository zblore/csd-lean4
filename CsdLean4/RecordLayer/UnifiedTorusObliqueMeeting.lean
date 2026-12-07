/-
Copyright (c) 2026 Zayn Blore. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zayn Blore
-/
module

public import CsdLean4.RecordLayer.UnifiedTorusMovingClockInstance

/-!
# A moving clock met by a messenger at an angle

**Category:** 7-SigmaLayer (the record layer). BACKLOG #444, twentieth brick: statement S2 of
[`specs/unified-m7-feasibility.md`](../../specs/unified-m7-feasibility.md) §5 and §6 item 2 (the
readings for motion at an angle), obligations UO-17 and UO-29. Values for
`torus_moving_clock_reading` (UD-328) with the messenger and the clock on different lines. No
new assumption.

In UD-329 the messenger and the clock move along one axis. Here the clock is the same, moving
along the first axis at `12/5`, and the messenger is UD-321's fourth: momentum `4κ` along
`(2, 2, 1)/3`, velocity `(8/3, 8/3, 4/3)` within `148/10⁷`. Their relative velocity is
`(4/15, 8/3, 4/3)`, so with the clock started at the site `(1024 Q, 10240 Q, 5120 Q)` they
meet at the flow time `3840 Q`, on every axis at once. The gate "not near" opens on all three
axes and closes when the two are within `π/20000` on every axis.

* `abs_rate_mul_sub_le` — a product `v (ρ y)` against `r (ρ Y)` when `v` is near `r` and `y`
  near `Y`;
* `oblC`, `oblSite`, `obl_rel_zero`, `obl_rel_one`, `obl_rel_two` — the relative velocity is
  `(4/15, 8/3, 4/3)` within `11/10⁶` on each axis;
* ★★★ `torus_oblique_meeting_clock_instance` — **the count**: at any reading time within
  `3840 Q/30000` of `3840 Q` the pointer has a tick count `N` with
  `|N · 2π/(16/Q) − 3072 Q| ≤ 7 Q`, and `3072 Q = (4/5) · 3840 Q`.

## Exact scope

* **The clock still moves along an axis.** What is at an angle is the messenger, and so the
  relative motion: the two approach on three axes at three rates. A clock whose own velocity
  is off the axes is not treated.
* **One run, one clock, one messenger; the factor is of this clock at this momentum**, as in
  UD-329. The start `(1024 Q, 10240 Q, 5120 Q)` is supplied, chosen from the lattice's speeds
  so that the two meet.
* **The reading is of `t_a = 3840 Q (1 − 1/3000)`.** Flow times (UA-7). UO-17 and UO-29 are
  not met.

References: `specs/future-work.md` (records to spacetime); `specs/BACKLOG.md` #444;
`specs/unified-record-spacetime-plan.md` (UA-12, UA-18, UO-17, UO-29, UD-321, UD-328, UD-329);
`specs/unified-m7-feasibility.md` (§6 item 2);
`RecordLayer/UnifiedTorusMovingClock.lean` (`torus_moving_clock_reading`);
`RecordLayer/UnifiedTorusMovingClockInstance.lean` (`torus_moving_clock_instance`, `movMu`,
`movRate_mem`, `flatTailD_mov_le`, `movDevice_ne_zero`);
`RecordLayer/UnifiedTorusChartFast.lean` (`fastMom`, `abs_groupVelD_fast_sub_le`,
`fastPacket_ne_zero`).
-/

@[expose] public section

noncomputable section

open CSD.CV CSD.LF4 Projectivization Matrix.UnitaryGroup MeasureTheory NormedSpace Set
open scoped Manifold ContDiff Matrix Matrix.Norms.L2Operator LinearAlgebra.Projectivization
open scoped Topology Kronecker RealInnerProductSpace

namespace CSD.RecordLayer

/-- A product `v (ρ y)` is within `ρ (r d + e (Y + d))` of `r (ρ Y)` when `v` is within `e` of
`r ≥ 0` and `y ≥ 0` within `d` of `Y`. -/
theorem abs_rate_mul_sub_le {v r e ρ y Y d : ℝ} (hv : |v - r| ≤ e) (hr : 0 ≤ r) (hρ : 0 ≤ ρ)
    (hy0 : 0 ≤ y) (hy : |y - Y| ≤ d) :
    |v * (ρ * y) - r * (ρ * Y)| ≤ ρ * (r * d + e * (Y + d)) := by
  have he : 0 ≤ e := (abs_nonneg _).trans hv
  have hyY : y ≤ Y + d := by linarith [(abs_le.1 hy).2]
  rw [show v * (ρ * y) - r * (ρ * Y) = ρ * ((v - r) * y + r * (y - Y)) by ring, abs_mul,
    abs_of_nonneg hρ]
  refine mul_le_mul_of_nonneg_left ?_ hρ
  calc |(v - r) * y + r * (y - Y)| ≤ |(v - r) * y| + |r * (y - Y)| := abs_add_le _ _
    _ = |v - r| * y + r * |y - Y| := by
        rw [abs_mul, abs_mul, abs_of_nonneg hy0, abs_of_nonneg hr]
    _ ≤ e * (Y + d) + r * d :=
        add_le_add (mul_le_mul hv hyY hy0 he) (mul_le_mul_of_nonneg_left hy hr)
    _ = r * d + e * (Y + d) := by ring

/-- The clock's start, in units of `1024 Q` sites: `(1, 10, 5)`. -/
def oblC : Fin 3 → ℕ := ![1, 10, 5]

theorem oblC_le : ∀ l, oblC l ≤ 10 := by decide

/-- The clock's start: the site `(1024 Q, 10240 Q, 5120 Q)`. -/
def oblSite (L Q : ℕ) : Fin 3 → ZMod L := fun l => ((1024 * Q * oblC l : ℕ) : ZMod L)

/-- On the first axis the messenger gains on the clock at `4/15` within `11/10⁶`. -/
theorem obl_rel_zero : |groupVelD 2 fastMu (fastMom 3) 0 - groupVelD 2 movMu (fastMom 0) 0
    - 4 * ((oblC 0 : ℕ) : ℝ) / 15| ≤ 11 / 10 ^ 6 := by
  have h := abs_le.1 (abs_groupVelD_fast_sub_le 3 0)
  have hu := abs_le.1 abs_groupVelD_mov_sub_le
  have e : ((isoDir 3 0 : ℕ) : ℝ) = 2 := by simp [isoDir]
  have ec : ((oblC 0 : ℕ) : ℝ) = 1 := by simp [oblC]
  rw [e] at h
  rw [ec, abs_le]
  constructor <;> linarith [h.1, h.2, hu.1, hu.2]

/-- On the second axis at `8/3`. -/
theorem obl_rel_one : |groupVelD 2 fastMu (fastMom 3) 1 - groupVelD 2 movMu (fastMom 0) 1
    - 4 * ((oblC 1 : ℕ) : ℝ) / 15| ≤ 11 / 10 ^ 6 := by
  have h := abs_le.1 (abs_groupVelD_fast_sub_le 3 1)
  have e : ((isoDir 3 1 : ℕ) : ℝ) = 2 := by simp [isoDir]
  have ec : ((oblC 1 : ℕ) : ℝ) = 10 := by simp [oblC]
  rw [e] at h
  rw [ec, groupVelD_fastMom_zero_one, abs_le]
  constructor <;> linarith [h.1, h.2]

/-- On the third axis at `4/3`. -/
theorem obl_rel_two : |groupVelD 2 fastMu (fastMom 3) 2 - groupVelD 2 movMu (fastMom 0) 2
    - 4 * ((oblC 2 : ℕ) : ℝ) / 15| ≤ 11 / 10 ^ 6 := by
  have h := abs_le.1 (abs_groupVelD_fast_sub_le 3 2)
  have e : ((isoDir 3 2 : ℕ) : ℝ) = 1 := by simp [isoDir]
  have ec : ((oblC 2 : ℕ) : ℝ) = 5 := by simp [oblC]
  rw [e] at h
  rw [ec, groupVelD_fastMom_zero_two, abs_le]
  constructor <;> linarith [h.1, h.2]

section Instance

variable {L : ℕ} [NeZero L] {a b : ℕ}

set_option maxHeartbeats 1600000 in
/-- ★★★ **A moving clock met by a messenger at an angle counts `4/5` of the flow time.** The
lattice and the clock of UD-329, with the clock started at the site
`(1024 Q, 10240 Q, 5120 Q)`, and UD-321's fourth messenger, of momentum `4κ` along
`(2, 2, 1)/3`, started at the origin. They meet at the flow time `3840 Q`. At any reading time
within `3840 Q/30000` of it the pointer has a tick count `N` whose product with the rest tick
`2π/(16/Q)` is within `7 Q` of `3072 Q = (4/5) · 3840 Q`. -/
theorem torus_oblique_meeting_clock_instance {Q : ℕ} (hL : L = 65536 * Q) (hQ : 10 ^ 40 ≤ Q)
    (e₁ : (Fin 3 → ZMod L) × (Fin 2 × Fin 2) ≃ Fin (a + 1))
    (e₂ : ((Fin 3 → ZMod L) × (Fin 2 × Fin 2)) × Fin 2 ≃ Fin (b + 1)) {t : ℝ}
    (ht1 : 3840 * (Q : ℝ) - 3840 * Q / 30000 ≤ t)
    (ht2 : t ≤ 3840 * (Q : ℝ) + 3840 * Q / 30000) :
    ∃ N : ℕ, IsTickCount {x : EchoSigma (a * (b + 1) + b) | x.2 ∈ readyArc 2}
        {x : EchoSigma (a * (b + 1) + b) | x.2 ∈ displayArc}
        (fun s => coincFlow e₁ e₂
          (latticeDiracHam (L := L) (fun i : Fin 3 => pauli 0 ⊗ₖ pauli i)
            (pauli 2 ⊗ₖ (1 : Matrix (Fin 2) (Fin 2) ℂ)) 2 fastMu)
          (deviceHamD (L := L) (fun i : Fin 3 => pauli 0 ⊗ₖ pauli i)
            (pauli 2 ⊗ₖ (1 : Matrix (Fin 2) (Fin 2) ℂ)) 2 movMu (movMu + 16 / (Q : ℝ))) 0
          (gateOp (Prod.fst : (Fin 3 → ZMod L) × (Fin 2 × Fin 2) → Fin 3 → ZMod L)
            (shiftedDeviceSiteD (S := Fin 2 × Fin 2) (oblSite L Q))
            (fun k k' => ¬ torusNear L (fun _ => Real.pi / 20000) k k')
            (levelSwap ((Fin 3 → ZMod L) × (Fin 2 × Fin 2))))
          trainF_periodic (scaledTrainF_periodic (16 / (10 * (Q : ℝ)))) contDiff_trainF
          (contDiff_scaledTrainF (16 / (10 * (Q : ℝ)))) s
          ((idxArenaEquiv (prodIdx e₁ e₂)
            (prodRay (Projectivization.mk ℂ _ (fastPacket_ne_zero hQ hL 3))
              (Projectivization.mk ℂ _ (movDevice_ne_zero hQ hL))), arrivalFibre),
            ((((1 / 12 : ℝ) : CircleFibre)), (0 : AddCircle (1 : ℝ))))) t N
      ∧ |(N : ℝ) * (2 * Real.pi / (16 / (Q : ℝ))) - 3072 * Q| ≤ 7 * Q := by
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
  have hwk := abs_angleZD_window_le (L := L) (fastLo Q 3) (fastMom 3) (fun l => by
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
  -- the site of the clock and the relative velocity
  have hval : ∀ l, (oblSite L Q l).val = 1024 * Q * oblC l := fun l => by
    refine ZMod.val_natCast_of_lt ?_
    calc 1024 * Q * oblC l ≤ 1024 * Q * 10 := Nat.mul_le_mul_left _ (oblC_le l)
      _ < L := by omega
  have hc10 : ∀ l, ((oblC l : ℕ) : ℝ) ≤ 10 := fun l => by exact_mod_cast oblC_le l
  have hc0 : ∀ l, (0 : ℝ) ≤ ((oblC l : ℕ) : ℝ) := fun l => Nat.cast_nonneg _
  have hrelv : ∀ i : Fin 3, |groupVelD 2 fastMu (fastMom 3) i
      - groupVelD 2 movMu (fastMom 0) i - 4 * ((oblC i : ℕ) : ℝ) / 15| ≤ 11 / 10 ^ 6 := by
    intro i
    fin_cases i
    · exact obl_rel_zero
    · exact obl_rel_one
    · exact obl_rel_two
  have hρ0 : (0 : ℝ) ≤ Real.pi / 32768 := by positivity
  -- the times
  have hta0 : (0 : ℝ) ≤ 3840 * Q - 3840 * Q / 3000 := by linarith
  have htc7 : 3840 * (Q : ℝ) + 3840 * Q / 30000 ≤ 7000 * Q := by linarith
  have hxs' : ∀ s : ℝ, 2 * Real.pi / (L : ℝ) * s = Real.pi / 32768 * (s / Q) := fun s => by
    rw [← hxQ]
    field_simp
  -- the relative angle on each axis
  have hrel : ∀ (s : ℝ) (i : Fin 3), 2 * Real.pi / L * groupVelD 2 fastMu (fastMom 3) i * s
      - (2 * Real.pi / L * groupVelD 2 movMu (fastMom 0) i * s
        + 2 * Real.pi * ((oblSite L Q i).val : ℝ) / L)
      = (groupVelD 2 fastMu (fastMom 3) i - groupVelD 2 movMu (fastMom 0) i)
          * (Real.pi / 32768 * (s / Q))
        - 4 * ((oblC i : ℕ) : ℝ) / 15 * (Real.pi / 32768 * 3840) := fun s i => by
    have e1 : 2 * Real.pi * ((oblSite L Q i).val : ℝ) / L
        = 4 * ((oblC i : ℕ) : ℝ) / 15 * (Real.pi / 32768 * 3840) := by
      rw [hval, hLr]
      push_cast
      field_simp
      ring
    rw [e1, ← hxs' s]
    ring
  obtain ⟨N, hN, hb⟩ := torus_moving_clock_reading e₁ e₂ cliffordThree chartSpinor_fixed
    star_chartSpinor_dotProduct (J := 2) (μ := fastMu) fastMu_pos (Jd := 2) (μ₀ := movMu)
    (μ₁ := movMu + 16 / (Q : ℝ)) hμ (by linarith) (G₁ := 0) Matrix.isHermitian_zero
    trainF_periodic (scaledTrainF_periodic (16 / (10 * (Q : ℝ)))) contDiff_trainF
    (contDiff_scaledTrainF (16 / (10 * (Q : ℝ))))
    (fastLo Q 3) (Nw := fun _ => 10 ^ 16) (fun _ => by positivity)
    (fun _ => by
      have : 10 ^ 16 < 10 ^ 40 := by norm_num
      omega)
    (fastMom 3) (wk := fun _ => ((10 ^ 16 : ℕ) : ℝ) * (2 * Real.pi / L))
    (fun _ => by positivity) hwk (fastPacket_ne_zero hQ hL 3)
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
    (oblSite L Q) hR
    (θ := arrivalFibre) (ψ := ((((1 / 12 : ℝ) : CircleFibre)), (0 : AddCircle (1 : ℝ))))
    trainF_lift_zero (scaledTrainF_lift_zero _)
    (by rw [scaledTrainF_deriv_lift_zero]; linarith)
    (w := fun _ => Real.pi / 20000) (δ' := fun _ => Real.pi / 60000)
    (δd := fun _ => Real.pi / 120000)
    (c := fun s i => 2 * Real.pi / L * groupVelD 2 movMu (fastMom 0) i * s)
    (fun _ => by positivity) (fun _ => hγd) (fun _ => by linarith) (fun _ => hγ)
    (fun _ => by linarith) (fun _ => by linarith)
    (δ₀ := 1 / 1000) (ε := 2 / 10 ^ 6) (ta := 3840 * Q - 3840 * Q / 3000)
    (tb := 3840 * Q - 3840 * Q / 30000) (tc := 3840 * Q + 3840 * Q / 30000)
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
      have h4 : (3840 * (Q : ℝ) - 3840 * Q / 3000) ^ 2 ≤ (3840 * Q) ^ 2 :=
        pow_le_pow_left₀ hta0 (by linarith) 2
      have h5 := mul_le_mul (mul_le_mul_of_nonneg_left h3 hg0.le) h4 (sq_nonneg _)
        (by positivity)
      refine h5.trans ?_
      have h6 : 16 / (10 * (Q : ℝ)) * (1 * (16 * (16 / (Q : ℝ)) * 10 ^ 6
            * (3 * (10 ^ 20 * (1 / 10 ^ 44))))) * (3840 * Q) ^ 2
          = (16 / (Q : ℝ) * Q) ^ 2 * (16 / 10 * 10 ^ 6 * (3 * (10 ^ 20 * (1 / 10 ^ 44)))
            * 3840 ^ 2) := by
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
    (fun s hs0 hs => ⟨1, by
      have hr0 : 0 ≤ s / (Q : ℝ) := div_nonneg hs0 hQ0.le
      have hr1 : s / (Q : ℝ) ≤ 3840 * 2999 / 3000 := by
        rw [div_le_iff₀ hQ0]
        linarith
      have hb0 : 0 ≤ Real.pi / 32768 * (s / (Q : ℝ)) := by positivity
      have hb1 : Real.pi / 32768 * (s / (Q : ℝ)) ≤ Real.pi / 32768 * (3840 * 2999 / 3000) :=
        mul_le_mul_of_nonneg_left hr1 (by positivity)
      have ec : ((oblC 1 : ℕ) : ℝ) = 10 := by simp [oblC]
      have hv := abs_le.1 (hrelv 1)
      rw [ec] at hv
      have hv0 : 0 ≤ groupVelD 2 fastMu (fastMom 3) 1 - groupVelD 2 movMu (fastMom 0) 1 := by
        linarith [hv.1]
      have hv1 : groupVelD 2 fastMu (fastMom 3) 1 - groupVelD 2 movMu (fastMom 0) 1
          ≤ 8 / 3 + 11 / 10 ^ 6 := by linarith [hv.2]
      have hp0 := mul_nonneg hv0 hb0
      have hp1 := mul_le_mul hv1 hb1 hb0 (by norm_num)
      have hp2 : (8 / 3 + 11 / 10 ^ 6) * (Real.pi / 32768 * (3840 * 2999 / 3000))
          ≤ 4 * (10 : ℝ) / 15 * (Real.pi / 32768 * 3840) - Real.pi / 11000 := by
        have e : (8 / 3 + 11 / 10 ^ 6) * (Real.pi / 32768 * (3840 * 2999 / 3000))
            = Real.pi * ((8 / 3 + 11 / 10 ^ 6) * (3840 * 2999 / 3000) / 32768) := by ring
        have e2 : 4 * (10 : ℝ) / 15 * (Real.pi / 32768 * 3840) - Real.pi / 11000
            = Real.pi * (4 * 10 / 15 * 3840 / 32768 - 1 / 11000) := by ring
        rw [e, e2]
        exact mul_le_mul_of_nonneg_left (by norm_num) hπ0.le
      have hp3 : 4 * (10 : ℝ) / 15 * (Real.pi / 32768 * 3840) ≤ Real.pi := by
        have e2 : 4 * (10 : ℝ) / 15 * (Real.pi / 32768 * 3840)
            = Real.pi * (4 * 10 / 15 * 3840 / 32768) := by ring
        rw [e2]
        nlinarith
      show Real.cos (2 * Real.pi / L * groupVelD 2 fastMu (fastMom 3) 1 * s
          - (2 * Real.pi / L * groupVelD 2 movMu (fastMom 0) 1 * s
            + 2 * Real.pi * ((oblSite L Q 1).val : ℝ) / L))
        < Real.cos (Real.pi / 20000 + 2 * (Real.pi / 60000))
      rw [hrel s 1, ec, ← Real.cos_abs
        ((groupVelD 2 fastMu (fastMom 3) 1 - groupVelD 2 movMu (fastMom 0) 1)
          * (Real.pi / 32768 * (s / (Q : ℝ))) - 4 * (10 : ℝ) / 15 * (Real.pi / 32768 * 3840)),
        abs_of_nonpos (by linarith)]
      exact Real.cos_lt_cos_of_nonneg_of_le_pi (by positivity) (by linarith) (by linarith)⟩)
    (fun s hbs hs i => by
      have hs0 : 0 ≤ s := by linarith
      have hy0 : 0 ≤ s / (Q : ℝ) := div_nonneg hs0 hQ0.le
      have hy : |s / (Q : ℝ) - 3840| ≤ 3840 / 30000 := by
        rw [abs_le]
        constructor
        · rw [le_sub_iff_add_le, le_div_iff₀ hQ0]
          linarith
        · rw [sub_le_iff_le_add, div_le_iff₀ hQ0]
          linarith
      have hr : (0 : ℝ) ≤ 4 * ((oblC i : ℕ) : ℝ) / 15 := by
        have := hc0 i
        positivity
      have hr8 : 4 * ((oblC i : ℕ) : ℝ) / 15 ≤ 8 / 3 := by
        have := hc10 i
        linarith
      have hmain := abs_rate_mul_sub_le (hrelv i) hr hρ0 hy0 hy
      have hbd : Real.pi / 32768 * (4 * ((oblC i : ℕ) : ℝ) / 15 * (3840 / 30000)
          + 11 / 10 ^ 6 * (3840 + 3840 / 30000)) ≤ Real.pi / 20000 - 2 * (Real.pi / 60000) := by
        have h1 : 4 * ((oblC i : ℕ) : ℝ) / 15 * (3840 / 30000)
            + 11 / 10 ^ 6 * (3840 + 3840 / 30000)
            ≤ 8 / 3 * (3840 / 30000) + 11 / 10 ^ 6 * (3840 + 3840 / 30000) := by
          have := mul_le_mul_of_nonneg_right hr8 (by norm_num : (0 : ℝ) ≤ 3840 / 30000)
          linarith
        have h2 := mul_le_mul_of_nonneg_left h1 hρ0
        have e : Real.pi / 32768 * (8 / 3 * (3840 / 30000)
            + 11 / 10 ^ 6 * (3840 + 3840 / 30000))
            = Real.pi * ((8 / 3 * (3840 / 30000) + 11 / 10 ^ 6 * (3840 + 3840 / 30000))
              / 32768) := by ring
        have e2 : Real.pi / 20000 - 2 * (Real.pi / 60000) = Real.pi * (1 / 60000) := by ring
        rw [e] at h2
        rw [e2]
        exact h2.trans (mul_le_mul_of_nonneg_left (by norm_num) hπ0.le)
      show Real.cos (Real.pi / 20000 - 2 * (Real.pi / 60000))
        ≤ Real.cos (2 * Real.pi / L * groupVelD 2 fastMu (fastMom 3) i * s
          - (2 * Real.pi / L * groupVelD 2 movMu (fastMom 0) i * s
            + 2 * Real.pi * ((oblSite L Q i).val : ℝ) / L))
      rw [hrel s i, ← Real.cos_abs
        ((groupVelD 2 fastMu (fastMom 3) i - groupVelD 2 movMu (fastMom 0) i)
          * (Real.pi / 32768 * (s / (Q : ℝ)))
          - 4 * ((oblC i : ℕ) : ℝ) / 15 * (Real.pi / 32768 * 3840))]
      exact Real.cos_le_cos_of_nonneg_of_le_pi (abs_nonneg _) (by linarith)
        (hmain.trans hbd))
    (by
      rw [scaledTrainF_deriv_lift_zero, abs_neg, abs_of_pos hg0]
      have e : 2 * (16 / (10 * (Q : ℝ))) * (2 / 10 ^ 6)
            * (3840 * Q + 3840 * Q / 30000 - (3840 * Q - 3840 * Q / 30000))
          = 16 / (Q : ℝ) * Q * (2 / 10 * (2 / 10 ^ 6) * (2 * 3840 / 30000)) := by
        rw [hgΔ]
        ring
      rw [e, hΔQ]
      norm_num)
    (by
      rw [scaledTrainF_deriv_lift_zero, abs_neg, abs_of_pos hg0,
        rep_coe_of_mem_Ioc ⟨by norm_num, by norm_num⟩]
      have e : 2 * (16 / (10 * (Q : ℝ))) * (2 / 10 ^ 6) * (3840 * Q - 3840 * Q / 3000)
          = 16 / (Q : ℝ) * Q * (2 / 10 * (2 / 10 ^ 6) * (3840 * 2999 / 3000)) := by
        rw [hgΔ]
        ring
      rw [e, hΔQ]
      norm_num)
    (by
      rw [scaledTrainF_deriv_lift_zero, abs_neg, abs_of_pos hg0,
        rep_coe_of_mem_Ioc ⟨by norm_num, by norm_num⟩]
      have e : 2 * (16 / (10 * (Q : ℝ))) * (2 / 10 ^ 6) * (3840 * Q - 3840 * Q / 3000)
          = 16 / (Q : ℝ) * Q * (2 / 10 * (2 / 10 ^ 6) * (3840 * 2999 / 3000)) := by
        rw [hgΔ]
        ring
      rw [e, hΔQ]
      norm_num)
    (by
      rw [scaledTrainF_deriv_lift_zero, abs_neg, abs_of_pos hg0,
        rep_coe_of_mem_Ioc ⟨by norm_num, by norm_num⟩]
      have e : 2 * (16 / (10 * (Q : ℝ))) * (2 / 10 ^ 6) * (3840 * Q - 3840 * Q / 3000)
          = 16 / (Q : ℝ) * Q * (2 / 10 * (2 / 10 ^ 6) * (3840 * 2999 / 3000)) := by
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
      have e : 2 * (16 / (10 * (Q : ℝ))) * (2 / 10 ^ 6) * (3840 * Q - 3840 * Q / 3000)
          = 16 / (Q : ℝ) * Q * (2 / 10 * (2 / 10 ^ 6) * (3840 * 2999 / 3000)) := by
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
  have hΔta : 16 / (Q : ℝ) * (3840 * Q - 3840 * Q / 3000)
      = 16 / (Q : ℝ) * Q * (3840 * 2999 / 3000) := by ring
  rw [hΔQ] at hΔta
  have hRt0 := mul_le_mul_of_nonneg_right hRlo hta0
  have hRt1 := mul_le_mul_of_nonneg_right hRhi hta0
  rw [mul_assoc, hΔta] at hRt0 hRt1
  have hbnd : 2 * Real.pi * (6 * (16 / (10 * (Q : ℝ)))
        * (3840 * Q - 3840 * Q / 30000 - (3840 * Q - 3840 * Q / 3000)) + 7 / 2) ≤ 92 := by
    have e : 6 * (16 / (10 * (Q : ℝ)))
          * (3840 * Q - 3840 * Q / 30000 - (3840 * Q - 3840 * Q / 3000))
        = 16 / (Q : ℝ) * Q * (6 / 10 * 3840 * (1 / 3000 - 1 / 30000)) := by
      rw [hgΔ]
      ring
    rw [e, hΔQ]
    nlinarith
  have hb2 := abs_le.1 (hb.trans hbnd)
  have e : (N : ℝ) * (2 * Real.pi / (16 / (Q : ℝ))) - 3072 * Q
      = ((N : ℝ) * (2 * Real.pi) - 49152) * (Q / 16) := by
    field_simp
    ring
  rw [e, abs_mul, abs_of_pos (by positivity : (0 : ℝ) < Q / 16)]
  have h109 : |(N : ℝ) * (2 * Real.pi) - 49152| ≤ 109 := by
    rw [abs_le]
    constructor <;> nlinarith [hb2.1, hb2.2, hRt0, hRt1]
  nlinarith [mul_le_mul_of_nonneg_right h109 (by positivity : (0 : ℝ) ≤ Q / 16)]

end Instance

end CSD.RecordLayer

end
