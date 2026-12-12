/-
Copyright (c) 2026 Zayn Blore. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zayn Blore
-/
module

public import CsdLean4.RecordLayer.UnifiedTorusLawClockInstance
public import CsdLean4.RecordLayer.UnifiedTorusMovingChart

/-!
# A moving group read through the squares law: the five-clock chart

**Category:** 7-SigmaLayer (the record layer). BACKLOG #444, fifty-third brick: the five-clock
check of UD-334 for clocks read through the squares law of UD-363, the rate-law comparison of
obligation UO-18 for one alternative law at one event. No new assumption.

The five clocks, the messengers, the gates and the reading times are those of
`torus_moving_group_chart` (UD-334). Each last pointer is coupled through
`halfSqLaw x = sqLaw (x/2)`, with the profile `(16/(10 Q)) · trainF`, the start
`(1339/10000, 0)` and the thresholds `2/5` and `−19/20` of UD-363.

* ★★★ `torus_reception_clock_law_instance` — **each of the four clocks met at `3840 Q`,
  read through the squares law, counts `4/5` of the flow time**: the count times the rest tick
  is within `13 Q` of `3072 Q`, the linear law's bound (UD-333);
* ★★★ `torus_moving_group_law_chart` — **the five readings through the squares law pass the
  five-clock check**: the origin at the time `0` fits the five corrected readings within
  `52 Q` (`68 Q` for the fifth), and every time `T` and place `y` of the group's frame that
  fit them within those tolerances have `‖y‖ ≤ 537 Q` and `|T| ≤ 264 Q`.

## Exact scope

* **One alternative law, at one normalisation, at one event.** The law is `sqLaw (x/2)` of
  the swap reading (not `sqContext`'s cell law). The event is the common start at the origin,
  whose boost is `(0, 0)`, as in UD-334: the transformation is tested at one event only.
* **The same tolerances as the linear law's chart**, because the same profile strength was
  kept; the start and the thresholds were chosen for the law.
* **Five runs.** Each clock has its own flow; the five are not in one arena. Supplied to the
  observers: what UD-334 supplies.
* **Not the family, the second event, or the two-group comparison** (UD-343 to UD-347 and
  later): those are not redone for this law. UO-18 is not met.

References: `specs/future-work.md` (records to spacetime); `specs/BACKLOG.md` #444;
`specs/unified-record-spacetime-plan.md` (UA-5, UA-12, UA-18, UO-18, UD-323, UD-333, UD-334,
UD-362, UD-363); `RecordLayer/UnifiedTorusLawClock.lean` (`torus_moving_clock_law_reading`);
`RecordLayer/UnifiedTorusLawClockInstance.lean` (`torus_moving_clock_law_instance`,
`halfSqLaw`); `RecordLayer/UnifiedTorusReceptions.lean` (`torus_reception_clock_instance`,
`recSite`, `rec_rel`); `RecordLayer/UnifiedTorusMovingChart.lean` (`torus_moving_group_chart`,
`movReading`); `RecordLayer/ReceptionChartFive.lean` (`five_receptions_chart`, `fivePlace`).
-/

@[expose] public section

noncomputable section

open CSD.CV CSD.LF4 Projectivization Matrix.UnitaryGroup MeasureTheory NormedSpace Set
open scoped Manifold ContDiff Matrix Matrix.Norms.L2Operator LinearAlgebra.Projectivization
open scoped Topology Kronecker RealInnerProductSpace

namespace CSD.RecordLayer

section Instance

variable {L : ℕ} [NeZero L] {a b : ℕ}

set_option maxHeartbeats 1600000 in
/-- ★★★ **Each of four clocks of a moving group, read through the squares law, counts `4/5`
of the flow time at which its messenger arrives.** The carriers, the gate and the times of
`torus_reception_clock_instance`, the last pointer of `torus_moving_clock_law_instance`. At
any reading time within `3840 Q/32000` of `3840 Q` the pointer has a tick count `N` whose
product with the rest tick `2π/(16/Q)` is within `13 Q` of `3072 Q = (4/5) · 3840 Q`. -/
theorem torus_reception_clock_law_instance {Q : ℕ} (hL : L = 65536 * Q) (hQ : 10 ^ 40 ≤ Q)
    (j : Fin 4) (e₁ : (Fin 3 → ZMod L) × (Fin 2 × Fin 2) ≃ Fin (a + 1))
    (e₂ : ((Fin 3 → ZMod L) × (Fin 2 × Fin 2)) × Fin 2 ≃ Fin (b + 1)) {t : ℝ}
    (ht1 : 3840 * (Q : ℝ) - 3840 * Q / 32000 ≤ t)
    (ht2 : t ≤ 3840 * (Q : ℝ) + 3840 * Q / 32000) :
    ∃ N : ℕ, IsTickCount {x : EchoSigma (a * (b + 1) + b) | x.2 ∈ readyArc 2}
        {x : EchoSigma (a * (b + 1) + b) | x.2 ∈ displayArc}
        (fun s => coincLawFlow e₁ e₂
          (latticeDiracHam (L := L) (fun i : Fin 3 => pauli 0 ⊗ₖ pauli i)
            (pauli 2 ⊗ₖ (1 : Matrix (Fin 2) (Fin 2) ℂ)) 2 fastMu)
          (deviceHamD (L := L) (fun i : Fin 3 => pauli 0 ⊗ₖ pauli i)
            (pauli 2 ⊗ₖ (1 : Matrix (Fin 2) (Fin 2) ℂ)) 2 movMu (movMu + 16 / (Q : ℝ))) 0
          (gateOp (Prod.fst : (Fin 3 → ZMod L) × (Fin 2 × Fin 2) → Fin 3 → ZMod L)
            (shiftedDeviceSiteD (S := Fin 2 × Fin 2) (recSite L Q j))
            (fun k k' => ¬ torusNear L (fun _ => Real.pi / 20000) k k')
            (levelSwap ((Fin 3 → ZMod L) × (Fin 2 × Fin 2))))
          contDiff_halfSqLaw
          trainF_periodic (scaledTrainF_periodic (16 / (10 * (Q : ℝ)))) contDiff_trainF
          (contDiff_scaledTrainF (16 / (10 * (Q : ℝ)))) s
          ((idxArenaEquiv (prodIdx e₁ e₂)
            (prodRay (Projectivization.mk ℂ _ (fastPacket_ne_zero hQ hL j))
              (Projectivization.mk ℂ _ (movDevice_ne_zero hQ hL))), arrivalFibre),
            ((((1339 / 10000 : ℝ) : CircleFibre)), (0 : AddCircle (1 : ℝ))))) t N
      ∧ |(N : ℝ) * (2 * Real.pi / (16 / (Q : ℝ))) - 3072 * Q| ≤ 13 * Q := by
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
  have hwk := abs_angleZD_window_le (L := L) (fastLo Q j) (fastMom j) (fun l => by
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
  have hc15 : ∀ i, |((recC j i : ℤ) : ℝ)| ≤ 15 := fun i => by
    exact_mod_cast abs_recC_le j i
  have hc5 : (5 : ℝ) ≤ |((recC j (recAx j) : ℤ) : ℝ)| := by
    exact_mod_cast le_abs_recC_recAx j
  have hrelv := fun i => rec_rel j i
  have hcosval : ∀ (θ : ℝ) (i : Fin 3),
      Real.cos (θ - 2 * Real.pi * ((recSite L Q j i).val : ℝ) / L)
        = Real.cos (θ - 2 * Real.pi * ((((1024 * Q : ℕ) : ℤ) * recC j i : ℤ) : ℝ) / L) :=
    fun θ i => cos_sub_intCast_val _ θ
  have hρ0 : (0 : ℝ) ≤ Real.pi / 32768 := by positivity
  -- the times
  have hta0 : (0 : ℝ) ≤ 3840 * Q - 3840 * Q / 1500 := by linarith
  have htc7 : 3840 * (Q : ℝ) + 3840 * Q / 32000 ≤ 7000 * Q := by linarith
  have hxs' : ∀ s : ℝ, 2 * Real.pi / (L : ℝ) * s = Real.pi / 32768 * (s / Q) := fun s => by
    rw [← hxQ]
    field_simp
  -- the relative angle on each axis
  have hrel : ∀ (s : ℝ) (i : Fin 3), 2 * Real.pi / L * groupVelD 2 fastMu (fastMom j) i * s
      - 2 * Real.pi / L * groupVelD 2 movMu (fastMom 0) i * s
      - 2 * Real.pi * ((((1024 * Q : ℕ) : ℤ) * recC j i : ℤ) : ℝ) / L
      = (groupVelD 2 fastMu (fastMom j) i - groupVelD 2 movMu (fastMom 0) i
            - 4 * ((recC j i : ℤ) : ℝ) / 15) * (Real.pi / 32768 * (s / Q))
        + 4 * ((recC j i : ℤ) : ℝ) / 15 * (Real.pi / 32768 * (s / Q - 3840)) := fun s i => by
    have e1 : 2 * Real.pi * ((((1024 * Q : ℕ) : ℤ) * recC j i : ℤ) : ℝ) / L
        = 4 * ((recC j i : ℤ) : ℝ) / 15 * (Real.pi / 32768 * 3840) := by
      rw [hLr]
      push_cast
      field_simp
      ring
    rw [e1]
    linear_combination (groupVelD 2 fastMu (fastMom j) i
      - groupVelD 2 movMu (fastMom 0) i) * hxs' s
  have hsplit : ∀ (s : ℝ) (i : Fin 3), 2 * Real.pi / L * groupVelD 2 fastMu (fastMom j) i * s
      - (2 * Real.pi / L * groupVelD 2 movMu (fastMom 0) i * s
        + 2 * Real.pi * ((recSite L Q j i).val : ℝ) / L)
      = 2 * Real.pi / L * groupVelD 2 fastMu (fastMom j) i * s
        - 2 * Real.pi / L * groupVelD 2 movMu (fastMom 0) i * s
        - 2 * Real.pi * ((recSite L Q j i).val : ℝ) / L := fun s i => by ring
  -- the profile's strength against the rate
  have hkq1 : 1249 / 10000
      ≤ - -(16 / (10 * (Q : ℝ))) / (latticeED 2 (movMu + 16 / (Q : ℝ)) (fastMom 0)
        - latticeED 2 movMu (fastMom 0)) := by
    rw [neg_neg, le_div_iff₀ hR, hgΔ]
    nlinarith
  have hkq2 : - -(16 / (10 * (Q : ℝ))) / (latticeED 2 (movMu + 16 / (Q : ℝ)) (fastMom 0)
        - latticeED 2 movMu (fastMom 0)) ≤ 1 / 8 := by
    rw [neg_neg, div_le_iff₀ hR, hgΔ]
    nlinarith
  have hkq0 : 0 ≤ - -(16 / (10 * (Q : ℝ))) / (latticeED 2 (movMu + 16 / (Q : ℝ)) (fastMom 0)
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
  obtain ⟨hPc1, hPc2⟩ := hprof (2 / 5) (by norm_num) (by norm_num)
  obtain ⟨hPd1, -⟩ := hprof (-19 / 20) (by norm_num) (by norm_num)
  obtain ⟨-, hPe2⟩ := hprof (-1) (by norm_num) (by norm_num)
  have m3 := mul_le_mul hkq1 hPc1 (by norm_num) hkq0
  have m4 := mul_le_mul hkq2 hPc2 (le_trans (by norm_num) hPc1) (by norm_num)
  have m5 := mul_le_mul hkq1 hPd1 (by norm_num) hkq0
  have m6 := mul_le_mul hkq2 hPe2 (le_trans (by norm_num) (hprof (-1) (by norm_num)
    (by norm_num)).1) (by norm_num)
  -- the reading's error
  have hδe : 16 / (10 * (Q : ℝ)) * 1 * (2 * (2 / 10 ^ 6) + 1 / 10 ^ 9)
        * (3840 * Q - 3840 * Q / 1500)
      = 16 / (Q : ℝ) * Q * (1 / 10 * 1 * (2 * (2 / 10 ^ 6) + 1 / 10 ^ 9)
        * (3840 * 1499 / 1500)) := by
    rw [hgΔ]
    ring
  obtain ⟨N, hN, hb⟩ := torus_moving_clock_law_reading e₁ e₂ cliffordThree chartSpinor_fixed
    star_chartSpinor_dotProduct (J := 2) (μ := fastMu) fastMu_pos (Jd := 2) (μ₀ := movMu)
    (μ₁ := movMu + 16 / (Q : ℝ)) hμ (by linarith) (G₁ := 0) Matrix.isHermitian_zero
    contDiff_halfSqLaw halfSqLaw_neg (K := 1) halfSqLaw_lipschitz
    (fun x hx => halfSqLaw_nonneg hx)
    trainF_periodic (scaledTrainF_periodic (16 / (10 * (Q : ℝ)))) contDiff_trainF
    (contDiff_scaledTrainF (16 / (10 * (Q : ℝ))))
    (fastLo Q j) (Nw := fun _ => 10 ^ 16) (fun _ => by positivity)
    (fun _ => by
      have : 10 ^ 16 < 10 ^ 40 := by norm_num
      omega)
    (fastMom j) (wk := fun _ => ((10 ^ 16 : ℕ) : ℝ) * (2 * Real.pi / L))
    (fun _ => by positivity) hwk (fastPacket_ne_zero hQ hL j)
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
    (recSite L Q j) hR
    (θ := arrivalFibre)
    (ψ := ((((1339 / 10000 : ℝ) : CircleFibre)), (0 : AddCircle (1 : ℝ))))
    trainF_lift_zero (scaledTrainF_lift_zero _)
    (by rw [scaledTrainF_deriv_lift_zero]; linarith)
    (w := fun _ => Real.pi / 20000) (δ' := fun _ => Real.pi / 60000)
    (δd := fun _ => Real.pi / 120000)
    (c := fun s i => 2 * Real.pi / L * groupVelD 2 movMu (fastMom 0) i * s)
    (fun _ => by positivity) (fun _ => hγd) (fun _ => by linarith) (fun _ => hγ)
    (fun _ => by linarith) (fun _ => by linarith)
    (c₁ := 2 / 5) (d₁ := -19 / 20) (η := 1 / 10 ^ 9) (ε := 2 / 10 ^ 6)
    (ta := 3840 * Q - 3840 * Q / 1500)
    (tb := 3840 * Q - 3840 * Q / 32000) (tc := 3840 * Q + 3840 * Q / 32000)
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
      have h4 : 2 * (3840 * (Q : ℝ) - 3840 * Q / 1500) ≤ 2 * (3840 * Q) := by linarith
      have h5 := mul_le_mul h4 h3 (mul_nonneg hA0' (by positivity)) (by positivity)
      refine h5.trans ?_
      have h6 : 2 * (3840 * (Q : ℝ)) * (1 * (16 * (16 / (Q : ℝ)) * 10 ^ 6
            * (3 * (10 ^ 20 * (1 / 10 ^ 44)))))
          = 16 / (Q : ℝ) * Q * (2 * 3840 * (16 * 10 ^ 6 * (3 * (10 ^ 20 * (1 / 10 ^ 44))))) := by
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
    (fun s hs0 hs => ⟨recAx j, by
      have hy0 : 0 ≤ s / (Q : ℝ) := div_nonneg hs0 hQ0.le
      have hy1 : s / (Q : ℝ) ≤ 3840 * 1499 / 1500 := by
        rw [div_le_iff₀ hQ0]
        linarith
      have hA : |(groupVelD 2 fastMu (fastMom j) (recAx j)
            - groupVelD 2 movMu (fastMom 0) (recAx j)
            - 4 * ((recC j (recAx j) : ℤ) : ℝ) / 15) * (Real.pi / 32768 * (s / Q))|
          ≤ 16 / 10 ^ 6 * (Real.pi / 32768 * 3840) := by
        rw [abs_mul, abs_of_nonneg (by positivity : (0 : ℝ) ≤ Real.pi / 32768 * (s / Q))]
        exact mul_le_mul (hrelv (recAx j)) (mul_le_mul_of_nonneg_left (by linarith) hρ0)
          (by positivity) (by norm_num)
      have hBeq : |4 * ((recC j (recAx j) : ℤ) : ℝ) / 15
            * (Real.pi / 32768 * (s / Q - 3840))|
          = 4 * |((recC j (recAx j) : ℤ) : ℝ)| / 15 * (Real.pi / 32768 * (3840 - s / Q)) := by
        rw [abs_mul, abs_div, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 4),
          abs_of_pos (by norm_num : (0 : ℝ) < 15), abs_mul,
          abs_of_nonneg hρ0, abs_sub_comm, abs_of_nonneg (by linarith : (0 : ℝ) ≤ 3840 - s / Q)]
      have hB0 : 4 * (5 : ℝ) / 15 * (Real.pi / 32768 * (3840 / 1500))
          ≤ 4 * |((recC j (recAx j) : ℤ) : ℝ)| / 15 * (Real.pi / 32768 * (3840 - s / Q)) :=
        mul_le_mul (by linarith) (mul_le_mul_of_nonneg_left (by linarith) hρ0)
          (by positivity) (by positivity)
      have hB1 : 4 * |((recC j (recAx j) : ℤ) : ℝ)| / 15 * (Real.pi / 32768 * (3840 - s / Q))
          ≤ 4 * (15 : ℝ) / 15 * (Real.pi / 32768 * 3840) :=
        mul_le_mul (by linarith [hc15 (recAx j)])
          (mul_le_mul_of_nonneg_left (by linarith) hρ0) (by
            have : (0 : ℝ) ≤ 3840 - s / Q := by linarith
            positivity) (by norm_num)
      have hlow := abs_sub_abs_le_abs_sub
        (4 * ((recC j (recAx j) : ℤ) : ℝ) / 15 * (Real.pi / 32768 * (s / Q - 3840)))
        (-((groupVelD 2 fastMu (fastMom j) (recAx j)
            - groupVelD 2 movMu (fastMom 0) (recAx j)
            - 4 * ((recC j (recAx j) : ℤ) : ℝ) / 15) * (Real.pi / 32768 * (s / Q))))
      rw [abs_neg, sub_neg_eq_add, add_comm] at hlow
      have hup := abs_add_le
        ((groupVelD 2 fastMu (fastMom j) (recAx j)
            - groupVelD 2 movMu (fastMom 0) (recAx j)
            - 4 * ((recC j (recAx j) : ℤ) : ℝ) / 15) * (Real.pi / 32768 * (s / Q)))
        (4 * ((recC j (recAx j) : ℤ) : ℝ) / 15 * (Real.pi / 32768 * (s / Q - 3840)))
      have hn1 : Real.pi / 20000 + 2 * (Real.pi / 60000)
          < 4 * (5 : ℝ) / 15 * (Real.pi / 32768 * (3840 / 1500))
            - 16 / 10 ^ 6 * (Real.pi / 32768 * 3840) := by
        have e : 4 * (5 : ℝ) / 15 * (Real.pi / 32768 * (3840 / 1500))
              - 16 / 10 ^ 6 * (Real.pi / 32768 * 3840) - (Real.pi / 20000 + 2 * (Real.pi / 60000))
            = Real.pi * (4 * 5 / 15 * (3840 / 1500) / 32768 - 16 / 10 ^ 6 * 3840 / 32768
              - (1 / 20000 + 2 / 60000)) := by ring
        have h0 : (0 : ℝ) < 4 * 5 / 15 * (3840 / 1500) / 32768 - 16 / 10 ^ 6 * 3840 / 32768
            - (1 / 20000 + 2 / 60000) := by norm_num
        have := mul_pos hπ0 h0
        linarith
      have hn2 : 16 / 10 ^ 6 * (Real.pi / 32768 * 3840)
          + 4 * (15 : ℝ) / 15 * (Real.pi / 32768 * 3840) ≤ Real.pi := by
        have e : 16 / 10 ^ 6 * (Real.pi / 32768 * 3840)
            + 4 * (15 : ℝ) / 15 * (Real.pi / 32768 * 3840)
            = Real.pi * (16 / 10 ^ 6 * 3840 / 32768 + 4 * 15 / 15 * 3840 / 32768) := by ring
        rw [e]
        nlinarith
      show Real.cos (2 * Real.pi / L * groupVelD 2 fastMu (fastMom j) (recAx j) * s
          - (2 * Real.pi / L * groupVelD 2 movMu (fastMom 0) (recAx j) * s
            + 2 * Real.pi * ((recSite L Q j (recAx j)).val : ℝ) / L))
        < Real.cos (Real.pi / 20000 + 2 * (Real.pi / 60000))
      rw [hsplit, hcosval, hrel s (recAx j), ← Real.cos_abs
        ((groupVelD 2 fastMu (fastMom j) (recAx j) - groupVelD 2 movMu (fastMom 0) (recAx j)
            - 4 * ((recC j (recAx j) : ℤ) : ℝ) / 15) * (Real.pi / 32768 * (s / Q))
          + 4 * ((recC j (recAx j) : ℤ) : ℝ) / 15 * (Real.pi / 32768 * (s / Q - 3840)))]
      refine Real.cos_lt_cos_of_nonneg_of_le_pi (by positivity) ?_ ?_
      · linarith
      · linarith⟩)
    (fun s hbs hs i => by
      have hs0 : 0 ≤ s := by linarith
      have hy0 : 0 ≤ s / (Q : ℝ) := div_nonneg hs0 hQ0.le
      have hy : |s / (Q : ℝ) - 3840| ≤ 3840 / 32000 := by
        rw [abs_le]
        constructor
        · rw [le_sub_iff_add_le, le_div_iff₀ hQ0]
          linarith
        · rw [sub_le_iff_le_add, div_le_iff₀ hQ0]
          linarith
      have hyY : s / (Q : ℝ) ≤ 3840 + 3840 / 32000 := by linarith [(abs_le.1 hy).2]
      have hA : |(groupVelD 2 fastMu (fastMom j) i - groupVelD 2 movMu (fastMom 0) i
            - 4 * ((recC j i : ℤ) : ℝ) / 15) * (Real.pi / 32768 * (s / Q))|
          ≤ 16 / 10 ^ 6 * (Real.pi / 32768 * (3840 + 3840 / 32000)) := by
        rw [abs_mul, abs_of_nonneg (by positivity : (0 : ℝ) ≤ Real.pi / 32768 * (s / Q))]
        exact mul_le_mul (hrelv i) (mul_le_mul_of_nonneg_left hyY hρ0)
          (by positivity) (by norm_num)
      have hB : |4 * ((recC j i : ℤ) : ℝ) / 15 * (Real.pi / 32768 * (s / Q - 3840))|
          ≤ 4 * (15 : ℝ) / 15 * (Real.pi / 32768 * (3840 / 32000)) := by
        rw [abs_mul, abs_div, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 4),
          abs_of_pos (by norm_num : (0 : ℝ) < 15), abs_mul, abs_of_nonneg hρ0]
        exact mul_le_mul (by linarith [hc15 i]) (mul_le_mul_of_nonneg_left hy hρ0)
          (by positivity) (by norm_num)
      have hup := abs_add_le
        ((groupVelD 2 fastMu (fastMom j) i - groupVelD 2 movMu (fastMom 0) i
            - 4 * ((recC j i : ℤ) : ℝ) / 15) * (Real.pi / 32768 * (s / Q)))
        (4 * ((recC j i : ℤ) : ℝ) / 15 * (Real.pi / 32768 * (s / Q - 3840)))
      have hn : 16 / 10 ^ 6 * (Real.pi / 32768 * (3840 + 3840 / 32000))
          + 4 * (15 : ℝ) / 15 * (Real.pi / 32768 * (3840 / 32000))
          ≤ Real.pi / 20000 - 2 * (Real.pi / 60000) := by
        have e : Real.pi / 20000 - 2 * (Real.pi / 60000)
            - (16 / 10 ^ 6 * (Real.pi / 32768 * (3840 + 3840 / 32000))
              + 4 * (15 : ℝ) / 15 * (Real.pi / 32768 * (3840 / 32000)))
            = Real.pi * (1 / 60000 - (16 / 10 ^ 6 * (3840 + 3840 / 32000) / 32768
              + 4 * 15 / 15 * (3840 / 32000) / 32768)) := by ring
        have h0 : (0 : ℝ) ≤ 1 / 60000 - (16 / 10 ^ 6 * (3840 + 3840 / 32000) / 32768
            + 4 * 15 / 15 * (3840 / 32000) / 32768) := by norm_num
        have := mul_nonneg hπ0.le h0
        linarith
      show Real.cos (Real.pi / 20000 - 2 * (Real.pi / 60000))
        ≤ Real.cos (2 * Real.pi / L * groupVelD 2 fastMu (fastMom j) i * s
          - (2 * Real.pi / L * groupVelD 2 movMu (fastMom 0) i * s
            + 2 * Real.pi * ((recSite L Q j i).val : ℝ) / L))
      rw [hsplit, hcosval, hrel s i, ← Real.cos_abs
        ((groupVelD 2 fastMu (fastMom j) i - groupVelD 2 movMu (fastMom 0) i
            - 4 * ((recC j i : ℤ) : ℝ) / 15) * (Real.pi / 32768 * (s / Q))
          + 4 * ((recC j i : ℤ) : ℝ) / 15 * (Real.pi / 32768 * (s / Q - 3840)))]
      exact Real.cos_le_cos_of_nonneg_of_le_pi (abs_nonneg _) (by linarith) (by linarith))
    (by
      rw [scaledTrainF_deriv_lift_zero, abs_neg, abs_of_pos hg0]
      have e : 2 * 1 * (16 / (10 * (Q : ℝ))) * (2 / 10 ^ 6)
            * (3840 * Q + 3840 * Q / 32000 - (3840 * Q - 3840 * Q / 32000))
          = 16 / (Q : ℝ) * Q * (2 / 10 * (2 / 10 ^ 6) * (2 * 3840 / 32000)) := by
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
  have hΔta : 16 / (Q : ℝ) * (3840 * Q - 3840 * Q / 1500)
      = 16 / (Q : ℝ) * Q * (3840 * 1499 / 1500) := by ring
  rw [hΔQ] at hΔta
  have hRt0 := mul_le_mul_of_nonneg_right hRlo hta0
  have hRt1 := mul_le_mul_of_nonneg_right hRhi hta0
  rw [mul_assoc, hΔta] at hRt0 hRt1
  have hbnd : 2 * Real.pi * (6 * 1 * (16 / (10 * (Q : ℝ)))
        * (3840 * Q - 3840 * Q / 32000 - (3840 * Q - 3840 * Q / 1500)) + 7 / 2) ≤ 170 := by
    have e : 6 * 1 * (16 / (10 * (Q : ℝ)))
          * (3840 * Q - 3840 * Q / 32000 - (3840 * Q - 3840 * Q / 1500))
        = 16 / (Q : ℝ) * Q * (6 / 10 * 3840 * (1 / 1500 - 1 / 32000)) := by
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
  have h203 : |(N : ℝ) * (2 * Real.pi) - 49152| ≤ 203 := by
    rw [abs_le]
    constructor <;> nlinarith [hb2.1, hb2.2, hRt0, hRt1]
  nlinarith [mul_le_mul_of_nonneg_right h203 (by positivity : (0 : ℝ) ≤ Q / 16)]

end Instance

section Chart

variable {L : ℕ} [NeZero L] {a b : ℕ}

set_option maxHeartbeats 1600000 in
/-- ★★★ **A moving group's chart of an event from five tick counts read through the squares
law.** The five clocks, messengers, gates and reading times of `torus_moving_group_chart`,
each last pointer coupled through `halfSqLaw` as in `torus_moving_clock_law_instance`. There
are tick counts `N j` and `NE`, each of its own flow, such that, with the corrected readings
`σ = movReading Q (N · 2π/(16/Q)) c₀`: the origin at the time `0` fits the five readings within
`52 Q` (`68 Q` for the fifth), and every `T` and `y` that fit them within those tolerances
have `‖y‖ ≤ 537 Q` and `|T| ≤ 264 Q`. -/
theorem torus_moving_group_law_chart {Q : ℕ} (hL : L = 65536 * Q) (hQ : 10 ^ 40 ≤ Q)
    (e₁ : (Fin 3 → ZMod L) × (Fin 2 × Fin 2) ≃ Fin (a + 1))
    (e₂ : ((Fin 3 → ZMod L) × (Fin 2 × Fin 2)) × Fin 2 ≃ Fin (b + 1)) (t : Fin 4 → ℝ)
    (ht1 : ∀ j, 3840 * (Q : ℝ) - 3840 * Q / 32000 ≤ t j)
    (ht2 : ∀ j, t j ≤ 3840 * (Q : ℝ) + 3840 * Q / 32000) {tE : ℝ}
    (htE1 : 5120 * (Q : ℝ) - 5120 * Q / 20000 ≤ tE)
    (htE2 : tE ≤ 5120 * (Q : ℝ) + 5120 * Q / 20000) :
    ∃ (N : Fin 4 → ℕ) (NE : ℕ),
      (∀ j, IsTickCount {x : EchoSigma (a * (b + 1) + b) | x.2 ∈ readyArc 2}
        {x : EchoSigma (a * (b + 1) + b) | x.2 ∈ displayArc}
        (fun s => coincLawFlow e₁ e₂
          (latticeDiracHam (L := L) (fun i : Fin 3 => pauli 0 ⊗ₖ pauli i)
            (pauli 2 ⊗ₖ (1 : Matrix (Fin 2) (Fin 2) ℂ)) 2 fastMu)
          (deviceHamD (L := L) (fun i : Fin 3 => pauli 0 ⊗ₖ pauli i)
            (pauli 2 ⊗ₖ (1 : Matrix (Fin 2) (Fin 2) ℂ)) 2 movMu (movMu + 16 / (Q : ℝ))) 0
          (gateOp (Prod.fst : (Fin 3 → ZMod L) × (Fin 2 × Fin 2) → Fin 3 → ZMod L)
            (shiftedDeviceSiteD (S := Fin 2 × Fin 2) (recSite L Q j))
            (fun k k' => ¬ torusNear L (fun _ => Real.pi / 20000) k k')
            (levelSwap ((Fin 3 → ZMod L) × (Fin 2 × Fin 2))))
          contDiff_halfSqLaw
          trainF_periodic (scaledTrainF_periodic (16 / (10 * (Q : ℝ)))) contDiff_trainF
          (contDiff_scaledTrainF (16 / (10 * (Q : ℝ)))) s
          ((idxArenaEquiv (prodIdx e₁ e₂)
            (prodRay (Projectivization.mk ℂ _ (fastPacket_ne_zero hQ hL j))
              (Projectivization.mk ℂ _ (movDevice_ne_zero hQ hL))), arrivalFibre),
            ((((1339 / 10000 : ℝ) : CircleFibre)), (0 : AddCircle (1 : ℝ))))) (t j) (N j))
      ∧ IsTickCount {x : EchoSigma (a * (b + 1) + b) | x.2 ∈ readyArc 2}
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
          trainF_periodic (scaledTrainF_periodic (16 / (10 * (Q : ℝ)))) contDiff_trainF
          (contDiff_scaledTrainF (16 / (10 * (Q : ℝ)))) s
          ((idxArenaEquiv (prodIdx e₁ e₂)
            (prodRay (Projectivization.mk ℂ _ (fastPacket_ne_zero hQ hL 0))
              (Projectivization.mk ℂ _ (movDevice_ne_zero hQ hL))), arrivalFibre),
            ((((1339 / 10000 : ℝ) : CircleFibre)), (0 : AddCircle (1 : ℝ))))) tE NE
      ∧ (|‖(0 : EuclideanSpace ℝ (Fin 3)) - fivePlace Q (15 / 2) 0 0‖
            - (movReading Q ((N 0 : ℝ) * (2 * Real.pi / (16 / (Q : ℝ)))) 6 - 0)| ≤ 52 * Q
        ∧ |‖(0 : EuclideanSpace ℝ (Fin 3)) - fivePlace Q (-45 / 4) 15 0‖
            - (movReading Q ((N 1 : ℝ) * (2 * Real.pi / (16 / (Q : ℝ)))) (-9) - 0)| ≤ 52 * Q
        ∧ |‖(0 : EuclideanSpace ℝ (Fin 3)) - fivePlace Q (-45 / 4) 0 15‖
            - (movReading Q ((N 2 : ℝ) * (2 * Real.pi / (16 / (Q : ℝ)))) (-9) - 0)| ≤ 52 * Q
        ∧ |‖(0 : EuclideanSpace ℝ (Fin 3)) - fivePlace Q (5 / 4) 10 5‖
            - (movReading Q ((N 3 : ℝ) * (2 * Real.pi / (16 / (Q : ℝ)))) 1 - 0)| ≤ 52 * Q
        ∧ |‖(0 : EuclideanSpace ℝ (Fin 3)) - fivePlace Q 10 0 0‖
            - (movReading Q ((NE : ℝ) * (2 * Real.pi / (16 / (Q : ℝ)))) 8 - 0)| ≤ 68 * Q)
      ∧ ∀ (T : ℝ) (y : EuclideanSpace ℝ (Fin 3)),
        |‖y - fivePlace Q (15 / 2) 0 0‖
          - (movReading Q ((N 0 : ℝ) * (2 * Real.pi / (16 / (Q : ℝ)))) 6 - T)| ≤ 52 * Q →
        |‖y - fivePlace Q (-45 / 4) 15 0‖
          - (movReading Q ((N 1 : ℝ) * (2 * Real.pi / (16 / (Q : ℝ)))) (-9) - T)| ≤ 52 * Q →
        |‖y - fivePlace Q (-45 / 4) 0 15‖
          - (movReading Q ((N 2 : ℝ) * (2 * Real.pi / (16 / (Q : ℝ)))) (-9) - T)| ≤ 52 * Q →
        |‖y - fivePlace Q (5 / 4) 10 5‖
          - (movReading Q ((N 3 : ℝ) * (2 * Real.pi / (16 / (Q : ℝ)))) 1 - T)| ≤ 52 * Q →
        |‖y - fivePlace Q 10 0 0‖
          - (movReading Q ((NE : ℝ) * (2 * Real.pi / (16 / (Q : ℝ)))) 8 - T)| ≤ 68 * Q →
        ‖y‖ ≤ 537 * Q ∧ |T| ≤ 264 * Q := by
  have hQr : (10 ^ 40 : ℝ) ≤ Q := by exact_mod_cast hQ
  have hQ0 : (0 : ℝ) < Q := by linarith [show (0 : ℝ) < 10 ^ 40 by positivity]
  choose N hN hX using fun j =>
    torus_reception_clock_law_instance (a := a) (b := b) hL hQ j e₁ e₂ (ht1 j) (ht2 j)
  obtain ⟨NE, hNE, hXE⟩ := torus_moving_clock_law_instance (a := a) (b := b) hL hQ e₁ e₂
    htE1 htE2
  have h0 := abs_le.1 (hX 0)
  have h1 := abs_le.1 (hX 1)
  have h2 := abs_le.1 (hX 2)
  have h3 := abs_le.1 (hX 3)
  have hE := abs_le.1 hXE
  have hσA : |movReading Q ((N 0 : ℝ) * (2 * Real.pi / (16 / (Q : ℝ)))) 6
      - 1024 * Q * (15 / 2)| ≤ 52 * Q := by
    rw [movReading, abs_le]
    constructor <;> linarith [h0.1, h0.2]
  have hσB : |movReading Q ((N 1 : ℝ) * (2 * Real.pi / (16 / (Q : ℝ)))) (-9)
      - 1024 * Q * (75 / 4)| ≤ 52 * Q := by
    rw [movReading, abs_le]
    constructor <;> linarith [h1.1, h1.2]
  have hσC : |movReading Q ((N 2 : ℝ) * (2 * Real.pi / (16 / (Q : ℝ)))) (-9)
      - 1024 * Q * (75 / 4)| ≤ 52 * Q := by
    rw [movReading, abs_le]
    constructor <;> linarith [h2.1, h2.2]
  have hσD : |movReading Q ((N 3 : ℝ) * (2 * Real.pi / (16 / (Q : ℝ)))) 1
      - 1024 * Q * (45 / 4)| ≤ 52 * Q := by
    rw [movReading, abs_le]
    constructor <;> linarith [h3.1, h3.2]
  have hσE : |movReading Q ((NE : ℝ) * (2 * Real.pi / (16 / (Q : ℝ)))) 8
      - 1024 * Q * 10| ≤ 68 * Q := by
    rw [movReading, abs_le]
    constructor <;> linarith [hE.1, hE.2]
  obtain ⟨hfit, hchart⟩ := five_receptions_chart hQ0 hσA hσB hσC hσD hσE
  exact ⟨N, NE, hN, hNE, hfit, hchart⟩

end Chart

end CSD.RecordLayer

end
