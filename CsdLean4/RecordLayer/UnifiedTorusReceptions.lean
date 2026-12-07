/-
Copyright (c) 2026 Zayn Blore. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zayn Blore
-/
module

public import CsdLean4.RecordLayer.UnifiedTorusObliqueMeeting

/-!
# Four clocks of a moving group each receive a messenger from one place

**Category:** 7-SigmaLayer (the record layer). BACKLOG #444, twenty-first brick: statement S2
of [`specs/unified-m7-feasibility.md`](../../specs/unified-m7-feasibility.md) §5, obligations
UO-17 and UO-29; the record side of `RecordLayer/ReceptionChart.lean` (UD-323). Values for
`torus_moving_clock_reading` (UD-328), for each of UD-321's four messengers. No new
assumption.

UD-332 has one clock of UD-329's kind met by the messenger along `(2, 2, 1)/3`. Here the same
is done for each of the four messengers `j` of UD-321, which leave the origin along
`(1, 0, 0)`, `(0, 1, 0)`, `(0, 0, 1)` and `(2, 2, 1)/3`. Every clock moves along the first
axis at `12/5`. The clock that the messenger `j` meets at the flow time `3840 Q` starts at
`1024 Q · recC j`, with `recC j = 5 n̂_j − (9, 0, 0)`: `(6, 0, 0)`, `(−9, 15, 0)`,
`(−9, 0, 15)`, `(1, 10, 5)`. Two of the starts are behind the origin on the first axis; a
site is a residue modulo `L`, and the gate only sees cosines of angles.

* `cos_sub_intCast_val` — the angle of the site of an integer, in a cosine, is the integer's;
* `recC`, `recAx`, `abs_recC_le`, `le_abs_recC_recAx`, `recSite`;
* ★★ `rec_rel` — **the messenger `j` gains on the clock at `4 recC j / 15` on each axis**,
  within `16/10⁶`;
* ★★★ `torus_reception_clock_instance` — **for each `j`**: at any reading time within
  `3840 Q/32000` of `3840 Q` the pointer of the clock started at `recSite L Q j` has a tick
  count `N` with `|N · 2π/(16/Q) − 3072 Q| ≤ 13 Q`.

## Exact scope

* **Four runs, one for each `j`.** Each clock has its own flow. The four are not put in one
  arena here, and no chart is drawn from the four counts.
* **All four are read at one flow time `3840 Q`**, so their reception events do not span
  spacetime in the group's frame; a fifth reception at another time is UD-329's.
* **Each clock's own velocity is along the first axis.** The starts are supplied, chosen
  from the lattice's speeds. The count is of `t_a = 3840 Q (1 − 1/1500)`, and the bound
  `13 Q` holds that offset; it is wider than UD-332's `7 Q` because the slowest approach
  needs a longer lead.
* **Flow times (UA-7).** UO-17 and UO-29 are not met.

References: `specs/future-work.md` (records to spacetime); `specs/BACKLOG.md` #444;
`specs/unified-record-spacetime-plan.md` (UA-12, UA-18, UO-17, UO-29, UD-321, UD-323, UD-328,
UD-329, UD-332); `RecordLayer/UnifiedTorusMovingClock.lean` (`torus_moving_clock_reading`);
`RecordLayer/UnifiedTorusObliqueMeeting.lean` (`torus_oblique_meeting_clock_instance`);
`RecordLayer/UnifiedTorusChartFast.lean` (`fastMom`, `abs_groupVelD_fast_sub_le`);
`RecordLayer/UnifiedRingShift.lean` (`cos_site_sub`, the ring's form of the first lemma).
-/

@[expose] public section

noncomputable section

open CSD.CV CSD.LF4 Projectivization Matrix.UnitaryGroup MeasureTheory NormedSpace Set
open scoped Manifold ContDiff Matrix Matrix.Norms.L2Operator LinearAlgebra.Projectivization
open scoped Topology Kronecker RealInnerProductSpace

namespace CSD.RecordLayer

/-- In a cosine, the angle of the site of an integer `z` on the ring of `L` sites is
`2π z/L`. -/
theorem cos_sub_intCast_val {L : ℕ} [NeZero L] (z : ℤ) (θ : ℝ) :
    Real.cos (θ - 2 * Real.pi * (((z : ZMod L)).val : ℝ) / L)
      = Real.cos (θ - 2 * Real.pi * (z : ℝ) / L) := by
  have hL0 : (L : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (NeZero.ne L)
  have h : (((z : ZMod L)).val : ℤ) = z % (L : ℤ) := ZMod.val_intCast z
  have h2 : ((((z : ZMod L)).val : ℕ) : ℝ) = (z : ℝ) - (L : ℝ) * ((z / (L : ℤ) : ℤ) : ℝ) := by
    have h3 := congrArg (fun w : ℤ => (w : ℝ)) h
    simp only [Int.cast_natCast] at h3
    rw [h3, Int.emod_def]
    push_cast
    ring
  rw [h2, show θ - 2 * Real.pi * ((z : ℝ) - (L : ℝ) * ((z / (L : ℤ) : ℤ) : ℝ)) / L
      = θ - 2 * Real.pi * (z : ℝ) / L + ((z / (L : ℤ) : ℤ) : ℝ) * (2 * Real.pi) by
    field_simp
    ring, Real.cos_add_int_mul_two_pi]

/-- The start of the clock that the messenger `j` meets, in units of `1024 Q` sites:
`5 n̂_j − (9, 0, 0)`. -/
def recC (j : Fin 4) (i : Fin 3) : ℤ := 5 * (isoDir j i : ℤ) - (if i = 0 then 9 else 0)

/-- An axis on which the messenger `j` and its clock start well apart. -/
def recAx : Fin 4 → Fin 3 := ![0, 1, 2, 1]

theorem abs_recC_le : ∀ j i, |recC j i| ≤ 15 := by decide

theorem le_abs_recC_recAx : ∀ j, 5 ≤ |recC j (recAx j)| := by decide

/-- The start of the clock that the messenger `j` meets: the site `1024 Q · recC j`. -/
def recSite (L Q : ℕ) (j : Fin 4) : Fin 3 → ZMod L :=
  fun l => ((((1024 * Q : ℕ) : ℤ) * recC j l : ℤ) : ZMod L)

/-- ★★ **The messenger `j` gains on the clock at `4 recC j / 15` on each axis**, within
`16/10⁶`. -/
theorem rec_rel (j : Fin 4) (i : Fin 3) :
    |groupVelD 2 fastMu (fastMom j) i - groupVelD 2 movMu (fastMom 0) i
      - 4 * ((recC j i : ℤ) : ℝ) / 15| ≤ 16 / 10 ^ 6 := by
  have h := abs_le.1 (abs_groupVelD_fast_sub_le j i)
  have hn3 := isoDir_cast_le j i
  have hn0 : (0 : ℝ) ≤ isoDir j i := Nat.cast_nonneg _
  by_cases hi : i = 0
  · subst hi
    have hu := abs_le.1 abs_groupVelD_mov_sub_le
    have ec : ((recC j 0 : ℤ) : ℝ) = 5 * (isoDir j 0 : ℝ) - 9 := by simp [recC]
    rw [ec, abs_le]
    constructor <;> linarith [h.1, h.2, hu.1, hu.2]
  · have ec : ((recC j i : ℤ) : ℝ) = 5 * (isoDir j i : ℝ) := by simp [recC, hi]
    rw [ec, groupVelD_fastMom_zero_of_ne _ _ hi, abs_le]
    constructor <;> linarith [h.1, h.2]

section Instance

variable {L : ℕ} [NeZero L] {a b : ℕ}

set_option maxHeartbeats 1600000 in
/-- ★★★ **Each of four clocks of a moving group counts `4/5` of the flow time at which its
messenger arrives.** The lattice and the clock of UD-329; for each `j`, the clock started at
the site `1024 Q · recC j` and UD-321's messenger `j` from the origin. They meet at the flow
time `3840 Q`. At any reading time within `3840 Q/32000` of it the pointer has a tick count
`N` whose product with the rest tick `2π/(16/Q)` is within `13 Q` of
`3072 Q = (4/5) · 3840 Q`. -/
theorem torus_reception_clock_instance {Q : ℕ} (hL : L = 65536 * Q) (hQ : 10 ^ 40 ≤ Q)
    (j : Fin 4) (e₁ : (Fin 3 → ZMod L) × (Fin 2 × Fin 2) ≃ Fin (a + 1))
    (e₂ : ((Fin 3 → ZMod L) × (Fin 2 × Fin 2)) × Fin 2 ≃ Fin (b + 1)) {t : ℝ}
    (ht1 : 3840 * (Q : ℝ) - 3840 * Q / 32000 ≤ t)
    (ht2 : t ≤ 3840 * (Q : ℝ) + 3840 * Q / 32000) :
    ∃ N : ℕ, IsTickCount {x : EchoSigma (a * (b + 1) + b) | x.2 ∈ readyArc 2}
        {x : EchoSigma (a * (b + 1) + b) | x.2 ∈ displayArc}
        (fun s => coincFlow e₁ e₂
          (latticeDiracHam (L := L) (fun i : Fin 3 => pauli 0 ⊗ₖ pauli i)
            (pauli 2 ⊗ₖ (1 : Matrix (Fin 2) (Fin 2) ℂ)) 2 fastMu)
          (deviceHamD (L := L) (fun i : Fin 3 => pauli 0 ⊗ₖ pauli i)
            (pauli 2 ⊗ₖ (1 : Matrix (Fin 2) (Fin 2) ℂ)) 2 movMu (movMu + 16 / (Q : ℝ))) 0
          (gateOp (Prod.fst : (Fin 3 → ZMod L) × (Fin 2 × Fin 2) → Fin 3 → ZMod L)
            (shiftedDeviceSiteD (S := Fin 2 × Fin 2) (recSite L Q j))
            (fun k k' => ¬ torusNear L (fun _ => Real.pi / 20000) k k')
            (levelSwap ((Fin 3 → ZMod L) × (Fin 2 × Fin 2))))
          trainF_periodic (scaledTrainF_periodic (16 / (10 * (Q : ℝ)))) contDiff_trainF
          (contDiff_scaledTrainF (16 / (10 * (Q : ℝ)))) s
          ((idxArenaEquiv (prodIdx e₁ e₂)
            (prodRay (Projectivization.mk ℂ _ (fastPacket_ne_zero hQ hL j))
              (Projectivization.mk ℂ _ (movDevice_ne_zero hQ hL))), arrivalFibre),
            ((((1 / 12 : ℝ) : CircleFibre)), (0 : AddCircle (1 : ℝ))))) t N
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
  obtain ⟨N, hN, hb⟩ := torus_moving_clock_reading e₁ e₂ cliffordThree chartSpinor_fixed
    star_chartSpinor_dotProduct (J := 2) (μ := fastMu) fastMu_pos (Jd := 2) (μ₀ := movMu)
    (μ₁ := movMu + 16 / (Q : ℝ)) hμ (by linarith) (G₁ := 0) Matrix.isHermitian_zero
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
    (θ := arrivalFibre) (ψ := ((((1 / 12 : ℝ) : CircleFibre)), (0 : AddCircle (1 : ℝ))))
    trainF_lift_zero (scaledTrainF_lift_zero _)
    (by rw [scaledTrainF_deriv_lift_zero]; linarith)
    (w := fun _ => Real.pi / 20000) (δ' := fun _ => Real.pi / 60000)
    (δd := fun _ => Real.pi / 120000)
    (c := fun s i => 2 * Real.pi / L * groupVelD 2 movMu (fastMom 0) i * s)
    (fun _ => by positivity) (fun _ => hγd) (fun _ => by linarith) (fun _ => hγ)
    (fun _ => by linarith) (fun _ => by linarith)
    (δ₀ := 1 / 1000) (ε := 2 / 10 ^ 6) (ta := 3840 * Q - 3840 * Q / 1500)
    (tb := 3840 * Q - 3840 * Q / 32000) (tc := 3840 * Q + 3840 * Q / 32000)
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
      have h4 : (3840 * (Q : ℝ) - 3840 * Q / 1500) ^ 2 ≤ (3840 * Q) ^ 2 :=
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
      have e : 2 * (16 / (10 * (Q : ℝ))) * (2 / 10 ^ 6)
            * (3840 * Q + 3840 * Q / 32000 - (3840 * Q - 3840 * Q / 32000))
          = 16 / (Q : ℝ) * Q * (2 / 10 * (2 / 10 ^ 6) * (2 * 3840 / 32000)) := by
        rw [hgΔ]
        ring
      rw [e, hΔQ]
      norm_num)
    (by
      rw [scaledTrainF_deriv_lift_zero, abs_neg, abs_of_pos hg0,
        rep_coe_of_mem_Ioc ⟨by norm_num, by norm_num⟩]
      have e : 2 * (16 / (10 * (Q : ℝ))) * (2 / 10 ^ 6) * (3840 * Q - 3840 * Q / 1500)
          = 16 / (Q : ℝ) * Q * (2 / 10 * (2 / 10 ^ 6) * (3840 * 1499 / 1500)) := by
        rw [hgΔ]
        ring
      rw [e, hΔQ]
      norm_num)
    (by
      rw [scaledTrainF_deriv_lift_zero, abs_neg, abs_of_pos hg0,
        rep_coe_of_mem_Ioc ⟨by norm_num, by norm_num⟩]
      have e : 2 * (16 / (10 * (Q : ℝ))) * (2 / 10 ^ 6) * (3840 * Q - 3840 * Q / 1500)
          = 16 / (Q : ℝ) * Q * (2 / 10 * (2 / 10 ^ 6) * (3840 * 1499 / 1500)) := by
        rw [hgΔ]
        ring
      rw [e, hΔQ]
      norm_num)
    (by
      rw [scaledTrainF_deriv_lift_zero, abs_neg, abs_of_pos hg0,
        rep_coe_of_mem_Ioc ⟨by norm_num, by norm_num⟩]
      have e : 2 * (16 / (10 * (Q : ℝ))) * (2 / 10 ^ 6) * (3840 * Q - 3840 * Q / 1500)
          = 16 / (Q : ℝ) * Q * (2 / 10 * (2 / 10 ^ 6) * (3840 * 1499 / 1500)) := by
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
      have e : 2 * (16 / (10 * (Q : ℝ))) * (2 / 10 ^ 6) * (3840 * Q - 3840 * Q / 1500)
          = 16 / (Q : ℝ) * Q * (2 / 10 * (2 / 10 ^ 6) * (3840 * 1499 / 1500)) := by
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
  have hΔta : 16 / (Q : ℝ) * (3840 * Q - 3840 * Q / 1500)
      = 16 / (Q : ℝ) * Q * (3840 * 1499 / 1500) := by ring
  rw [hΔQ] at hΔta
  have hRt0 := mul_le_mul_of_nonneg_right hRlo hta0
  have hRt1 := mul_le_mul_of_nonneg_right hRhi hta0
  rw [mul_assoc, hΔta] at hRt0 hRt1
  have hbnd : 2 * Real.pi * (6 * (16 / (10 * (Q : ℝ)))
        * (3840 * Q - 3840 * Q / 32000 - (3840 * Q - 3840 * Q / 1500)) + 7 / 2) ≤ 170 := by
    have e : 6 * (16 / (10 * (Q : ℝ)))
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

end CSD.RecordLayer

end
