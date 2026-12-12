/-
Copyright (c) 2026 Zayn Blore. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zayn Blore
-/
module

public import CsdLean4.RecordLayer.UnifiedTorusLawClock
public import CsdLean4.RecordLayer.UnifiedLawFlowInstance
public import CsdLean4.RecordLayer.UnifiedTorusMovingClockInstance

/-!
# A moving clock read through the squares law, with values: the count is `4/5` of the flow time

**Category:** 7-SigmaLayer (the record layer). BACKLOG #444, fifty-second brick: values for
`torus_moving_clock_law_reading`, the run of UD-329 with the squares law in place of the
linear coupling, for the rate-law comparison of obligation UO-18. No new assumption.

The lattice, the messenger, the clock, the gate and the times are those of
`torus_moving_clock_instance` (UD-329). The last pointer is coupled through the law
`halfSqLaw x = sqLaw (x/2)`: the squares law `2y/(1 + y²)` of the swap reading normalised to
`[−1, 1]`. Its profile has the strength `(11/100) · 16/Q`, it starts at `13/100` of a turn, and
the thresholds are `43/100` and `−9/10`.

* `halfSqLaw`, `contDiff_halfSqLaw`, `halfSqLaw_neg`, `halfSqLaw_nonneg`,
  `halfSqLaw_lipschitz` — the law is `C^∞`, odd, nonnegative on `[0, ∞)`, and Lipschitz with
  constant `1`;
* `lawProfile_sqLaw_bounds`, `lawProfile_halfSqLaw` — the profile of the squares law at an
  amplitude `A ≤ 1` lies between `A (1 − c)` and `2 A (1 − c)`;
* ★★★ `torus_moving_clock_law_instance` — **the moving clock read through the squares law
  counts `4/5` of the flow time**: at any reading time within `5120 Q/20000` of the arrival at
  `5120 Q`, the pointer has a tick count `N` whose product with the rest tick `2π/(16/Q)` is
  within `18 Q` of `4096 Q = (4/5) · 5120 Q`.

## Exact scope

* **One run, one clock, one messenger, motion along one axis**, as UD-329. The linear law's
  run gives `17 Q` in place of `18 Q`, with another profile strength and start.
* **One law, at one normalisation.** `sqLaw (x/2)`; the law's argument is the swap reading,
  not a difference of the moment map's coordinates, so this is not `sqContext`'s cell law.
  Bounds on its profile, no closed form.
* **No chart and no five-clock check.** One reading; the readings of a group of moving clocks
  through this law, and their fit to a chart, are not derived here.
* **The reading is of `t_a`.** All times are flow times (UA-7). UO-18 is not met.

References: `specs/future-work.md` (records to spacetime); `specs/BACKLOG.md` #444;
`specs/unified-record-spacetime-plan.md` (UA-5, UA-12, UA-18, UO-18, UD-321, UD-329, UD-359,
UD-362); `RecordLayer/UnifiedTorusLawClock.lean` (`torus_moving_clock_law_reading`);
`RecordLayer/UnifiedTorusMovingClockInstance.lean` (`torus_moving_clock_instance`, `movMu`,
`movRate_mem`, `movSite`, `movDevice_ne_zero`); `RecordLayer/UnifiedLawGate.lean`
(`sqLaw_lipschitz`); `RecordLayer/UnifiedLawFlowInstance.lean` (`contDiff_sqLaw`, `le_sqLaw`,
`sqLaw_le`).
-/

@[expose] public section

noncomputable section

open CSD.CV CSD.LF4 Projectivization Matrix.UnitaryGroup MeasureTheory NormedSpace Set
open scoped Manifold ContDiff Matrix Matrix.Norms.L2Operator LinearAlgebra.Projectivization
open scoped Topology Kronecker RealInnerProductSpace

namespace CSD.RecordLayer

/-! ### The squares law of the normalised reading -/

/-- The squares law of half the reading: `sqLaw (x/2)`. -/
def halfSqLaw (x : ℝ) : ℝ := sqLaw (x / 2)

theorem contDiff_halfSqLaw : ContDiff ℝ ∞ halfSqLaw :=
  contDiff_sqLaw.comp (contDiff_id.div_const 2)

theorem halfSqLaw_neg (x : ℝ) : halfSqLaw (-x) = -halfSqLaw x := by
  unfold halfSqLaw
  rw [neg_div, sqLaw_neg]

theorem halfSqLaw_nonneg {x : ℝ} (hx : 0 ≤ x) : 0 ≤ halfSqLaw x :=
  sqLaw_nonneg (by positivity)

/-- The law is Lipschitz with constant `1`. -/
theorem halfSqLaw_lipschitz (x y : ℝ) : |halfSqLaw x - halfSqLaw y| ≤ 1 * |x - y| := by
  have h := sqLaw_lipschitz (x / 2) (y / 2)
  rw [show x / 2 - y / 2 = (x - y) / 2 by ring, abs_div, abs_two] at h
  unfold halfSqLaw
  linarith

/-- The profile of the squares law at an amplitude `A ≤ 1` lies between the identity's and
twice it. -/
theorem lawProfile_sqLaw_bounds {A c : ℝ} (hA0 : 0 ≤ A) (hA1 : A ≤ 1) (h1 : -1 ≤ c)
    (h2 : c ≤ 1) :
    A * (1 - c) ≤ lawProfile sqLaw A c ∧ lawProfile sqLaw A c ≤ 2 * A * (1 - c) := by
  have h0 : (0 : ℝ) ≤ Real.arccos c := Real.arccos_nonneg c
  have hs : ∀ u ∈ Icc (0 : ℝ) (Real.arccos c), 0 ≤ Real.sin u := fun u hu =>
    Real.sin_nonneg_of_nonneg_of_le_pi hu.1 (hu.2.trans (Real.arccos_le_pi c))
  have hi : IntervalIntegrable (fun u : ℝ => sqLaw (A * Real.sin u)) volume 0 (Real.arccos c) :=
    (continuous_sqLaw.comp (continuous_const.mul Real.continuous_sin)).intervalIntegrable _ _
  have hsin : ∫ u in (0 : ℝ)..Real.arccos c, Real.sin u = 1 - c := by
    rw [integral_sin, Real.cos_zero, Real.cos_arccos h1 h2]
  unfold lawProfile lawPhase
  constructor
  · rw [← hsin, ← intervalIntegral.integral_const_mul]
    refine intervalIntegral.integral_mono_on h0
      ((continuous_const.mul Real.continuous_sin).intervalIntegrable _ _) hi fun u hu => ?_
    exact le_sqLaw (mul_nonneg hA0 (hs u hu))
      ((mul_le_mul hA1 (Real.sin_le_one u) (hs u hu) zero_le_one).trans (by norm_num))
  · rw [← hsin, mul_assoc, ← intervalIntegral.integral_const_mul,
      ← intervalIntegral.integral_const_mul]
    refine intervalIntegral.integral_mono_on h0 hi
      ((continuous_const.mul (continuous_const.mul Real.continuous_sin)).intervalIntegrable
        _ _) fun u hu => ?_
    exact sqLaw_le (mul_nonneg hA0 (hs u hu))

/-- The profile of `halfSqLaw` at the amplitude `2 A` is the squares law's at `A`. -/
theorem lawProfile_halfSqLaw (A c : ℝ) :
    lawProfile halfSqLaw (2 * A) c = lawProfile sqLaw A c := by
  unfold lawProfile lawPhase halfSqLaw
  refine intervalIntegral.integral_congr fun u _ => ?_
  show sqLaw (2 * A * Real.sin u / 2) = sqLaw (A * Real.sin u)
  congr 1
  ring

/-! ### The run -/

section Instance

variable {L : ℕ} [NeZero L] {a b : ℕ}

set_option maxHeartbeats 1600000 in
/-- ★★★ **A moving clock read through the squares law counts `4/5` of the flow time.** The
lattice, the messenger, the clock, the gate and the times of `torus_moving_clock_instance`.
The last pointer has the profile `(44/(25 Q)) · trainF`, starts at `(13/100, 0)` and is coupled
through the law `halfSqLaw` to the gate "not within `π/20000` on every axis" times the level
swap. At any reading time within `5120 Q/20000` of the arrival at `5120 Q` the pointer has a
tick count `N` whose product with the rest tick `2π/(16/Q)` is within `18 Q` of
`4096 Q = (4/5) · 5120 Q`. -/
theorem torus_moving_clock_law_instance {Q : ℕ} (hL : L = 65536 * Q) (hQ : 10 ^ 40 ≤ Q)
    (e₁ : (Fin 3 → ZMod L) × (Fin 2 × Fin 2) ≃ Fin (a + 1))
    (e₂ : ((Fin 3 → ZMod L) × (Fin 2 × Fin 2)) × Fin 2 ≃ Fin (b + 1)) {t : ℝ}
    (ht1 : 5120 * (Q : ℝ) - 5120 * Q / 20000 ≤ t)
    (ht2 : t ≤ 5120 * (Q : ℝ) + 5120 * Q / 20000) :
    ∃ N : ℕ, IsTickCount {x : EchoSigma (a * (b + 1) + b) | x.2 ∈ readyArc 2}
        {x : EchoSigma (a * (b + 1) + b) | x.2 ∈ displayArc}
        (fun s => coincLawFlow e₁ e₂
          (latticeDiracHam (L := L) (fun i : Fin 3 => pauli 0 ⊗ₖ pauli i)
            (pauli 2 ⊗ₖ (1 : Matrix (Fin 2) (Fin 2) ℂ)) 2 fastMu)
          (deviceHamD (L := L) (fun i : Fin 3 => pauli 0 ⊗ₖ pauli i)
            (pauli 2 ⊗ₖ (1 : Matrix (Fin 2) (Fin 2) ℂ)) 2 movMu (movMu + 16 / (Q : ℝ))) 0
          (gateOp (Prod.fst : (Fin 3 → ZMod L) × (Fin 2 × Fin 2) → Fin 3 → ZMod L)
            (shiftedDeviceSiteD (S := Fin 2 × Fin 2) (movSite L Q))
            (fun k k' => ¬ torusNear L (fun _ => Real.pi / 20000) k k')
            (levelSwap ((Fin 3 → ZMod L) × (Fin 2 × Fin 2))))
          contDiff_halfSqLaw
          trainF_periodic (scaledTrainF_periodic (44 / (25 * (Q : ℝ)))) contDiff_trainF
          (contDiff_scaledTrainF (44 / (25 * (Q : ℝ)))) s
          ((idxArenaEquiv (prodIdx e₁ e₂)
            (prodRay (Projectivization.mk ℂ _ (fastPacket_ne_zero hQ hL 0))
              (Projectivization.mk ℂ _ (movDevice_ne_zero hQ hL))), arrivalFibre),
            ((((13 / 100 : ℝ) : CircleFibre)), (0 : AddCircle (1 : ℝ))))) t N
      ∧ |(N : ℝ) * (2 * Real.pi / (16 / (Q : ℝ))) - 4096 * Q| ≤ 18 * Q := by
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
  have hg0 : (0 : ℝ) < 44 / (25 * (Q : ℝ)) := by positivity
  have hgΔ : 44 / (25 * (Q : ℝ)) = 16 / (Q : ℝ) * (11 / 100) := by
    rw [div_mul_div_comm, div_eq_div_iff (by positivity) (by positivity)]
    ring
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
  -- the profile's strength against the rate
  have hkq1 : 1374 / 10000
      ≤ - -(44 / (25 * (Q : ℝ))) / (latticeED 2 (movMu + 16 / (Q : ℝ)) (fastMom 0)
        - latticeED 2 movMu (fastMom 0)) := by
    rw [neg_neg, le_div_iff₀ hR, hgΔ]
    nlinarith
  have hkq2 : - -(44 / (25 * (Q : ℝ))) / (latticeED 2 (movMu + 16 / (Q : ℝ)) (fastMom 0)
        - latticeED 2 movMu (fastMom 0)) ≤ 11 / 80 := by
    rw [neg_neg, div_le_iff₀ hR, hgΔ]
    nlinarith
  have hkq0 : 0 ≤ - -(44 / (25 * (Q : ℝ))) / (latticeED 2 (movMu + 16 / (Q : ℝ)) (fastMom 0)
        - latticeED 2 movMu (fastMom 0)) := le_trans (by norm_num) hkq1
  -- the profile
  have hA0' : 0 ≤ flatAlignD
      (fun i : Fin 3 => pauli 0 ⊗ₖ pauli i)
      (pauli 2 ⊗ₖ (1 : Matrix (Fin 2) (Fin 2) ℂ)) L 2 movMu (movMu + 16 / (Q : ℝ)) chartSpinor
      (fastLo Q 0) (fun _ : Fin 3 => 10 ^ 20) := le_trans (by norm_num) hA99
  have hprof : ∀ c : ℝ, -1 ≤ c → c ≤ 1 →
      99 / 100 * (1 - c)
        ≤ lawProfile halfSqLaw (2 * flatAlignD
      (fun i : Fin 3 => pauli 0 ⊗ₖ pauli i)
      (pauli 2 ⊗ₖ (1 : Matrix (Fin 2) (Fin 2) ℂ)) L 2 movMu (movMu + 16 / (Q : ℝ)) chartSpinor
      (fastLo Q 0) (fun _ : Fin 3 => 10 ^ 20)) (c)
      ∧ lawProfile halfSqLaw (2 * flatAlignD
      (fun i : Fin 3 => pauli 0 ⊗ₖ pauli i)
      (pauli 2 ⊗ₖ (1 : Matrix (Fin 2) (Fin 2) ℂ)) L 2 movMu (movMu + 16 / (Q : ℝ)) chartSpinor
      (fastLo Q 0) (fun _ : Fin 3 => 10 ^ 20)) (c)
        ≤ 2 * (1 - c) := fun c h1 h2 => by
    rw [lawProfile_halfSqLaw]
    obtain ⟨hlo, hhi⟩ := lawProfile_sqLaw_bounds hA0' hAhi h1 h2
    have hc0 : 0 ≤ 1 - c := by linarith
    constructor
    · exact (mul_le_mul_of_nonneg_right hA99 hc0).trans hlo
    · refine hhi.trans ?_
      nlinarith [mul_le_mul_of_nonneg_right hAhi hc0]
  obtain ⟨hPc1, hPc2⟩ := hprof (43 / 100) (by norm_num) (by norm_num)
  obtain ⟨hPd1, -⟩ := hprof (-9 / 10) (by norm_num) (by norm_num)
  obtain ⟨-, hPe2⟩ := hprof (-1) (by norm_num) (by norm_num)
  have m3 := mul_le_mul hkq1 hPc1 (by norm_num) hkq0
  have m4 := mul_le_mul hkq2 hPc2 (le_trans (by norm_num) hPc1) (by norm_num)
  have m5 := mul_le_mul hkq1 hPd1 (by norm_num) hkq0
  have m6 := mul_le_mul hkq2 hPe2 (le_trans (by norm_num) (hprof (-1) (by norm_num)
    (by norm_num)).1) (by norm_num)
  -- the reading's error
  have hδe : 44 / (25 * (Q : ℝ)) * 1 * (2 * (2 / 10 ^ 6) + 1 / 10 ^ 9)
        * (5120 * Q - 5120 * Q / 1500)
      = 16 / (Q : ℝ) * Q * (11 / 100 * 1 * (2 * (2 / 10 ^ 6) + 1 / 10 ^ 9)
        * (5120 * 1499 / 1500)) := by
    rw [hgΔ]
    ring
  obtain ⟨N, hN, hb⟩ := torus_moving_clock_law_reading e₁ e₂ cliffordThree chartSpinor_fixed
    star_chartSpinor_dotProduct (J := 2) (μ := fastMu) fastMu_pos (Jd := 2) (μ₀ := movMu)
    (μ₁ := movMu + 16 / (Q : ℝ)) hμ (by linarith) (G₁ := 0) Matrix.isHermitian_zero
    contDiff_halfSqLaw halfSqLaw_neg (K := 1) halfSqLaw_lipschitz
    (fun x hx => halfSqLaw_nonneg hx)
    trainF_periodic (scaledTrainF_periodic (44 / (25 * (Q : ℝ)))) contDiff_trainF
    (contDiff_scaledTrainF (44 / (25 * (Q : ℝ))))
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
    (θ := arrivalFibre) (ψ := ((((13 / 100 : ℝ) : CircleFibre)), (0 : AddCircle (1 : ℝ))))
    trainF_lift_zero (scaledTrainF_lift_zero _)
    (by rw [scaledTrainF_deriv_lift_zero]; linarith)
    (w := fun _ => Real.pi / 20000) (δ' := fun _ => Real.pi / 60000)
    (δd := fun _ => Real.pi / 120000)
    (c := fun s i => 2 * Real.pi / L * groupVelD 2 movMu (fastMom 0) i * s)
    (fun _ => by positivity) (fun _ => hγd) (fun _ => by linarith) (fun _ => hγ)
    (fun _ => by linarith) (fun _ => by linarith)
    (c₁ := 43 / 100) (d₁ := -9 / 10) (η := 1 / 10 ^ 9) (ε := 2 / 10 ^ 6)
    (ta := 5120 * Q - 5120 * Q / 1500)
    (tb := 5120 * Q - 5120 * Q / 20000) (tc := 5120 * Q + 5120 * Q / 20000)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by
      have a1 := flatTailD_fast_le hL hQ htc7
      have a2 := flatTailD_mov_le hL hQ (μ := movMu) hμlo htc7
      have a3 := flatTailD_mov_le hL hQ (μ := movMu + 16 / (Q : ℝ)) (by linarith) htc7
      linarith)
    hta0 (by linarith) (by linarith)
    (by
      rw [add_sub_cancel_left]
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
      have h4 : 2 * (5120 * (Q : ℝ) - 5120 * Q / 1500) ≤ 2 * (5120 * Q) := by linarith
      have h5 := mul_le_mul h4 h3 (mul_nonneg hA0' (by positivity)) (by positivity)
      refine h5.trans ?_
      have h6 : 2 * (5120 * (Q : ℝ)) * (1 * (16 * (16 / (Q : ℝ)) * 10 ^ 6
            * (3 * (10 ^ 20 * (1 / 10 ^ 44)))))
          = 16 / (Q : ℝ) * Q * (2 * 5120 * (16 * 10 ^ 6 * (3 * (10 ^ 20 * (1 / 10 ^ 44))))) := by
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
      have e : 2 * 1 * (44 / (25 * (Q : ℝ))) * (2 / 10 ^ 6)
            * (5120 * Q + 5120 * Q / 20000 - (5120 * Q - 5120 * Q / 20000))
          = 16 / (Q : ℝ) * Q * (2 * (11 / 100) * (2 / 10 ^ 6) * (5120 / 10000)) := by
        rw [hgΔ]
        ring
      rw [e, hΔQ]
      norm_num)
    (by
      rw [scaledTrainF_deriv_lift_zero, abs_neg, abs_of_pos hg0,
        rep_coe_of_mem_Ioc ⟨by norm_num, by norm_num⟩, hδe, hΔQ]
      norm_num)
    (by
      rw [scaledTrainF_deriv_lift_zero, abs_neg, abs_of_pos hg0,
        rep_coe_of_mem_Ioc ⟨by norm_num, by norm_num⟩, hδe, hΔQ]
      norm_num)
    (by
      rw [scaledTrainF_deriv_lift_zero, abs_neg, abs_of_pos hg0,
        rep_coe_of_mem_Ioc ⟨by norm_num, by norm_num⟩, hδe, hΔQ]
      linarith [m3])
    (by
      rw [scaledTrainF_deriv_lift_zero, abs_neg, abs_of_pos hg0,
        rep_coe_of_mem_Ioc ⟨by norm_num, by norm_num⟩, hδe, hΔQ]
      linarith [m4])
    (by
      rw [scaledTrainF_deriv_lift_zero, abs_neg, abs_of_pos hg0,
        rep_coe_of_mem_Ioc ⟨by norm_num, by norm_num⟩, hδe, hΔQ]
      linarith [m5])
    (by
      rw [scaledTrainF_deriv_lift_zero, abs_neg, abs_of_pos hg0,
        rep_coe_of_mem_Ioc ⟨by norm_num, by norm_num⟩, hδe, hΔQ]
      linarith [m6])
    t ht1 ht2
  refine ⟨N, hN, ?_⟩
  rw [scaledTrainF_deriv_lift_zero, abs_neg, abs_of_pos hg0] at hb
  have hΔta : 16 / (Q : ℝ) * (5120 * Q - 5120 * Q / 1500)
      = 16 / (Q : ℝ) * Q * (5120 * 1499 / 1500) := by ring
  rw [hΔQ] at hΔta
  have hRt0 := mul_le_mul_of_nonneg_right hRlo hta0
  have hRt1 := mul_le_mul_of_nonneg_right hRhi hta0
  rw [mul_assoc, hΔta] at hRt0 hRt1
  have hbnd : 2 * Real.pi * (6 * 1 * (44 / (25 * (Q : ℝ)))
        * (5120 * Q - 5120 * Q / 20000 - (5120 * Q - 5120 * Q / 1500)) + 7 / 2) ≤ 233 := by
    have e : 6 * 1 * (44 / (25 * (Q : ℝ)))
          * (5120 * Q - 5120 * Q / 20000 - (5120 * Q - 5120 * Q / 1500))
        = 16 / (Q : ℝ) * Q * (6 * (11 / 100) * 5120 * (1 / 1500 - 1 / 20000)) := by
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
  have h277 : |(N : ℝ) * (2 * Real.pi) - 65536| ≤ 277 := by
    rw [abs_le]
    constructor <;> nlinarith [hb2.1, hb2.2, hRt0, hRt1]
  nlinarith [mul_le_mul_of_nonneg_right h277 (by positivity : (0 : ℝ) ≤ Q / 16)]

end Instance

end CSD.RecordLayer

end
