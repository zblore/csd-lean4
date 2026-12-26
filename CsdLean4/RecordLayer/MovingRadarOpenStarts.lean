/-
Copyright (c) 2026 Zayn Blore. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zayn Blore
-/
module

public import CsdLean4.RecordLayer.MovingRadarOneRun
public import CsdLean4.RecordLayer.ThirdGroupOpenStarts

/-!
# The moving radar clock's return from starts of non-zero measure

**Category:** 7-SigmaLayer (the record layer). BACKLOG #447, RS10, owed item (a) of block (27);
work package 4; node N1 and item F7 of `specs/operational-spacetime-architecture.md`. No new
assumption.

`torus_moving_radar_one_run` (UD-456) reads the return at a moving radar clock on the fibre
where the pointers' profiles vanish, from a product ray. Here the return's own run (the
returning messenger, the moving clock, the gated pointer) starts anywhere in a set of
non-zero measure, as the third group's runs of UD-458.

* ★★★ `torus_movRadar_history` — the history of the pointer that reads the returning messenger
  at a moving clock;
* `movRadarRunFrom`, ★★★ `torus_movRadar_count_open` — a tick count within `14 Q` of
  `(4/5) τ Q k`;
* `movRadarStartSet`, ★★ `echoMuL_movRadarStartSet_pos` — the set of those starts has non-zero
  measure;
* ★★★ `torus_moving_radar_reading_open` — **the moving radar clock's return reading is within
  `56 Q` of `4992 Q k` from every start of the set.**

## Exact scope

* **The return's own arena, with two pointers; not the six-pointer arena of UD-456.** The
  six-pointer flow is solved in the corpus only on the fibre where the six profiles vanish
  (`sixCoupledFlow_of_lift_eq_zero`); off that fibre it is not built, so the one run of
  UD-456 from starts of non-zero measure is not proved. The same holds for UD-449.
* **The resting radar clock of UD-449** (a tick clock met by the returning messenger) off the
  fibre is not built here.
* The sets shrink along the family; the messenger starts at the origin of the lattice and the
  clock at `Q k · (−7680, 0, 0)`; flow times (UA-7).

References: `specs/future-work.md` (records to spacetime); `specs/BACKLOG.md` #447;
`specs/operational-spacetime-architecture.md` (N1, F7);
`specs/unified-record-spacetime-plan.md` (UA-18, UD-449, UD-456, UD-458, UD-469);
`RecordLayer/MovingRadarOneRun.lean` (`torus_family_device_return_count`, `radarRelV`,
`radar_rel_le`, `torus_moving_radar_one_run`); `RecordLayer/ThirdGroupOpenStarts.lean`
(`coincFlow_fibre_snd`, `torus_cross_count_open`); `RecordLayer/TorusReceptionHistory.lean`
(`torus_family_moving_history`); `RecordLayer/UnifiedHexaRun.lean`
(`sixCoupledFlow_of_lift_eq_zero`).
-/

@[expose] public section

noncomputable section

open CSD.CV CSD.LF4 Projectivization Matrix.UnitaryGroup MeasureTheory NormedSpace Set
open scoped Manifold ContDiff Matrix Matrix.Norms.L2Operator LinearAlgebra.Projectivization
open scoped Topology Kronecker RealInnerProductSpace

namespace CSD.RecordLayer

section Runs

variable {L : ℕ} [NeZero L] {a b : ℕ}

set_option maxHeartbeats 4000000 in
/-- ★★★ **The history of the pointer that reads the returning messenger at a moving clock.**
The statement of `torus_family_moving_history` for the messenger of reversed momentum
(`backMom`) and the family's moving clock, started at `Q k · c` with `radarRelV · τ = c`. -/
theorem torus_movRadar_history {Q k τ D W : ℕ} (hk : 1 ≤ k) (hQ : 10 ^ 40 * k ^ 8 ≤ Q)
    (hL : L = 65536 * Q * k) (cv : Fin 3 → ℤ)
    (hτ0 : 0 < τ) (hτ : τ ≤ 6144) (hcv : ∀ l, radarRelV l * τ = (cv l : ℝ))
    (hsn : ∀ l, 60000 * (|(cv l : ℝ)| / W + 152 * τ / 10 ^ 7) ≤ 32768)
    (i₀ : Fin 3) (hci : |(cv i₀ : ℝ)| ≤ 30000) (hD1 : 1 ≤ D) (hDW : D ≤ W) (hW : 1000 ≤ W)
    (hap : 32768 < 12000 * (|(cv i₀ : ℝ)| / D - 151 * τ / 10 ^ 7)) :
    ∃ R A : ℝ, 0 < R ∧ 4 / 5 * (16 / (Q : ℝ)) ≤ R
      ∧ R ≤ (4 / 5 + 1 / (10 ^ 6 * (k : ℝ))) * (16 / (Q : ℝ))
      ∧ 19 / 100 ≤ A ∧ A ≤ 1 / 4
      ∧ (∀ t, 0 ≤ t → t ≤ (τ : ℝ) * Q * k - (τ : ℝ) * Q * k / (D * k) →
          |coincShift (latticeDiracHam_isHermitian (L := L) cliffordThree 2 (famMu k))
              (deviceHamD_isHermitian (L := L) cliffordThree 2 (famMovMu k)
                (famMovMu k + 16 / (Q : ℝ)))
              (gateOp (Prod.fst : (Fin 3 → ZMod L) × (Fin 2 × Fin 2) → Fin 3 → ZMod L)
                (shiftedDeviceSiteD (S := Fin 2 × Fin 2) (famMovSite L Q k cv))
                (fun k' k'' => ¬ torusNear L (fun _ => Real.pi / (20000 * k)) k' k'')
                (levelSwap ((Fin 3 → ZMod L) × (Fin 2 × Fin 2))))
              (-(16 / (10 * (Q : ℝ))))
              (Projectivization.mk ℂ _ (backPacket_ne_zero hk hQ hL))
              (Projectivization.mk ℂ _ (famMovDevice_ne_zero hk hQ hL)) t
              - A * (1 - Real.cos (R * t))| ≤ 41 / 1000)
      ∧ ∀ s t, (τ : ℝ) * Q * k - (τ : ℝ) * Q * k / (W * k) ≤ s → s ≤ t →
          t ≤ (τ : ℝ) * Q * k + (τ : ℝ) * Q * k / (W * k) →
          |coincShift (latticeDiracHam_isHermitian (L := L) cliffordThree 2 (famMu k))
              (deviceHamD_isHermitian (L := L) cliffordThree 2 (famMovMu k)
                (famMovMu k + 16 / (Q : ℝ)))
              (gateOp (Prod.fst : (Fin 3 → ZMod L) × (Fin 2 × Fin 2) → Fin 3 → ZMod L)
                (shiftedDeviceSiteD (S := Fin 2 × Fin 2) (famMovSite L Q k cv))
                (fun k' k'' => ¬ torusNear L (fun _ => Real.pi / (20000 * k)) k' k'')
                (levelSwap ((Fin 3 → ZMod L) × (Fin 2 × Fin 2))))
              (-(16 / (10 * (Q : ℝ))))
              (Projectivization.mk ℂ _ (backPacket_ne_zero hk hQ hL))
              (Projectivization.mk ℂ _ (famMovDevice_ne_zero hk hQ hL)) t
              - coincShift (latticeDiracHam_isHermitian (L := L) cliffordThree 2 (famMu k))
              (deviceHamD_isHermitian (L := L) cliffordThree 2 (famMovMu k)
                (famMovMu k + 16 / (Q : ℝ)))
              (gateOp (Prod.fst : (Fin 3 → ZMod L) × (Fin 2 × Fin 2) → Fin 3 → ZMod L)
                (shiftedDeviceSiteD (S := Fin 2 × Fin 2) (famMovSite L Q k cv))
                (fun k' k'' => ¬ torusNear L (fun _ => Real.pi / (20000 * k)) k' k'')
                (levelSwap ((Fin 3 → ZMod L) × (Fin 2 × Fin 2))))
              (-(16 / (10 * (Q : ℝ))))
              (Projectivization.mk ℂ _ (backPacket_ne_zero hk hQ hL))
              (Projectivization.mk ℂ _ (famMovDevice_ne_zero hk hQ hL)) s| ≤ 1 / 1000 := by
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
  have hwk := abs_angleZD_window_le (L := L) (backLo Q) (backMom k)
    (fun l => backMom_eq_angle hk hQ1 hL l) (famN k)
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
      2 * Real.pi / L * groupVelD 2 (famMu k) (backMom k) i * s
        - 2 * Real.pi / L * groupVelD 2 (famMovMu k) (famMom k 0) i * s
        - 2 * Real.pi * ((((Q * k : ℕ) : ℤ) * cv i : ℤ) : ℝ) / L
      = (groupVelD 2 (famMu k) (backMom k) i - groupVelD 2 (famMovMu k) (famMom k 0) i
            - radarRelV i) * (Real.pi / 32768 * (s / (Q * k)))
        + radarRelV i * (Real.pi / 32768 * (s / (Q * k) - τ)) := fun s i => by
    have e1a : 2 * Real.pi * ((((Q * k : ℕ) : ℤ) * cv i : ℤ) : ℝ) / L
        = Real.pi / 32768 * (cv i : ℝ) := by
      rw [hLr]
      push_cast
      field_simp
      ring
    have e1 : 2 * Real.pi * ((((Q * k : ℕ) : ℤ) * cv i : ℤ) : ℝ) / L
        = radarRelV i * (Real.pi / 32768 * τ) := by
      rw [e1a, ← hcv i]
      ring
    rw [e1]
    linear_combination (groupVelD 2 (famMu k) (backMom k) i
      - groupVelD 2 (famMovMu k) (famMom k 0) i) * hxs' s
  have hsplit : ∀ (s : ℝ) (i : Fin 3),
      2 * Real.pi / L * groupVelD 2 (famMu k) (backMom k) i * s
        - (2 * Real.pi / L * groupVelD 2 (famMovMu k) (famMom k 0) i * s
          + 2 * Real.pi * ((famMovSite L Q k cv i).val : ℝ) / L)
      = 2 * Real.pi / L * groupVelD 2 (famMu k) (backMom k) i * s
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
  have hTDk0 : (0 : ℝ) ≤ T / (D * k) := by positivity
  have hTWk0 : (0 : ℝ) ≤ T / (W * k) := by positivity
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
  obtain ⟨hS, hC⟩ := torus_moving_clock_history cliffordThree chartSpinor_fixed
    star_chartSpinor_dotProduct (J := 2) (μ := famMu k) (famMu_pos hk) (Jd := 2)
    (μ₀ := famMovMu k) (μ₁ := famMovMu k + 16 / (Q : ℝ)) hμ (by linarith)
    (backLo Q) (Nw := fun _ => famN k) (fun _ => by unfold famN; positivity)
    (fun _ => famN_lt hk hQ hL)
    (backMom k) (wk := fun _ => ((famN k : ℕ) : ℝ) * (2 * Real.pi / L))
    (fun _ => by positivity) hwk (backPacket_ne_zero hk hQ hL)
    (fastLo Q 0) (Nd := fun _ => famDevN k) (fun _ => by unfold famDevN; positivity)
    (fun _ => famDevN_lt hk hQ hL)
    (famMom k 0) (wd := fun _ => ((famDevN k : ℕ) : ℝ) * (2 * Real.pi / L))
    (fun _ => by positivity) hwd
    (wsum := 3 * (((famDevN k : ℕ) : ℝ) * (2 * Real.pi / L)))
    (fun m hm => by
      rw [Fin.sum_univ_three]
      linarith [hwd m hm 0, hwd m hm 1, hwd m hm 2])
    (famMovSite L Q k cv) hR
    (-(16 / (10 * (Q : ℝ))))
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
      rw [abs_neg, abs_of_pos hg0, add_sub_cancel_left]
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
      obtain ⟨h1, h2⟩ := fam_apart_bound hk1 (radar_rel_le hk i₀) (hcv i₀) hτ0r hτr
        hci hD1r hap hy0 hy
      show Real.cos (2 * Real.pi / L * groupVelD 2 (famMu k) (backMom k) i₀ * s
          - (2 * Real.pi / L * groupVelD 2 (famMovMu k) (famMom k 0) i₀ * s
            + 2 * Real.pi * ((famMovSite L Q k cv i₀).val : ℝ) / L))
        < Real.cos (Real.pi / (20000 * k) + 2 * (Real.pi / (60000 * k)))
      rw [hsplit, hcosval, hrel s i₀, ← Real.cos_abs
        ((groupVelD 2 (famMu k) (backMom k) i₀ - groupVelD 2 (famMovMu k) (famMom k 0) i₀
            - radarRelV i₀) * (Real.pi / 32768 * (s / (Q * k)))
          + radarRelV i₀ * (Real.pi / 32768 * (s / (Q * k) - τ)))]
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
      have h1 := fam_near_bound hk1 (radar_rel_le hk i) (hcv i) hτ0r hWr (hsn i) hy
      show Real.cos (Real.pi / (20000 * k) - 2 * (Real.pi / (60000 * k)))
        ≤ Real.cos (2 * Real.pi / L * groupVelD 2 (famMu k) (backMom k) i * s
          - (2 * Real.pi / L * groupVelD 2 (famMovMu k) (famMom k 0) i * s
            + 2 * Real.pi * ((famMovSite L Q k cv i).val : ℝ) / L))
      rw [hsplit, hcosval, hrel s i, ← Real.cos_abs
        ((groupVelD 2 (famMu k) (backMom k) i - groupVelD 2 (famMovMu k) (famMom k 0) i
            - radarRelV i) * (Real.pi / 32768 * (s / (Q * k)))
          + radarRelV i * (Real.pi / 32768 * (s / (Q * k) - τ)))]
      exact Real.cos_le_cos_of_nonneg_of_le_pi (abs_nonneg _) hwπ' h1)
  refine ⟨_, _, hR, hRlo, hRhi, le_trans (by norm_num) hAl, hAu,
    fun t ht0 hta' => ?_, fun s t hs hst ht => ?_⟩
  · have h1 := hS t ht0 hta'
    rw [abs_neg, abs_of_pos hg0] at h1
    linarith
  · have h1 := hC s t hs hst ht
    rw [abs_neg, abs_of_pos hg0] at h1
    have e : 2 * (16 / (10 * (Q : ℝ))) * (2 / (10 ^ 6 * k))
          * (T + T / (W * k) - (T - T / (W * k)))
        = 128 / 10 ^ 7 * τ / (W * (k : ℝ)) := by
      rw [hT]
      field_simp
      ring
    have h2 : 128 / 10 ^ 7 * (τ : ℝ) / (W * (k : ℝ)) ≤ 1 / 1000 := by
      rw [div_le_iff₀ (by positivity)]
      nlinarith
    linarith

/-- **The run of the moving radar clock from any start**: the two carriers' ray turned by
the unitary `V`, the first pointer at `θ` and the gated pointer at `ψ`. -/
def movRadarRunFrom {Q k : ℕ} (hk : 1 ≤ k) (hQ : 10 ^ 40 * k ^ 8 ≤ Q)
    (hL : L = 65536 * Q * k)
    (e₁ : (Fin 3 → ZMod L) × (Fin 2 × Fin 2) ≃ Fin (a + 1))
    (e₂ : ((Fin 3 → ZMod L) × (Fin 2 × Fin 2)) × Fin 2 ≃ Fin (b + 1)) (cv : Fin 3 → ℤ)
    (V : Matrix.unitaryGroup (((Fin 3 → ZMod L) × (Fin 2 × Fin 2)) × (((Fin 3 → ZMod L) × (Fin 2
        × Fin 2)) × Fin 2)) ℂ) (θ ψ : KTorus) (s : ℝ) :
    EchoSigma (a * (b + 1) + b) :=
  coincFlow e₁ e₂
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
      (arenaKick V (prodRay (Projectivization.mk ℂ _ (backPacket_ne_zero hk hQ hL))
        (Projectivization.mk ℂ _
          (famMovDevice_ne_zero hk hQ hL)))), θ), ψ)

set_option maxHeartbeats 3200000 in
/-- ★★★ **The moving radar clock, from a set of starts of non-zero measure.** Under the
hypotheses of `torus_family_device_return_count` with `famMovB τ D W ≤ 13`: from the two
    carriers' ray turned
by any unitary within `1/(5 · 10⁶ k)` of the identity, the gated pointer within
`1/(2 · 10¹¹ k²)` of `(1/12, 0)` and the first pointer anywhere, at every reading time within
`T/(W k)` of `T = τ Q k` the gated pointer has a tick count whose product with the rest tick is
within `14 Q` of `(4/5) T`. -/
theorem torus_movRadar_count_open {Q k τ D W : ℕ} (hk : 1 ≤ k) (hQ : 10 ^ 40 * k ^ 8 ≤ Q)
    (hL : L = 65536 * Q * k)
    (e₁ : (Fin 3 → ZMod L) × (Fin 2 × Fin 2) ≃ Fin (a + 1))
    (e₂ : ((Fin 3 → ZMod L) × (Fin 2 × Fin 2)) × Fin 2 ≃ Fin (b + 1)) (cv : Fin 3 → ℤ)
    (hτ0 : 0 < τ) (hτ : τ ≤ 6144) (hcv : ∀ l, radarRelV l * τ = (cv l : ℝ))
    (hsn : ∀ l, 60000 * (|(cv l : ℝ)| / W + 152 * τ / 10 ^ 7) ≤ 32768)
    (i₀ : Fin 3) (hci : |(cv i₀ : ℝ)| ≤ 30000) (hD1 : 1 ≤ D) (hDW : D ≤ W) (hW : 1000 ≤ W)
    (hap : 32768 < 12000 * (|(cv i₀ : ℝ)| / D - 151 * τ / 10 ^ 7))
    (hB : famMovB τ D W ≤ 13) {θ ψ : KTorus}
    (hψ : NearStart (1 / (2 * 10 ^ 11 * (k : ℝ) ^ 2)) ψ)
    (V : Matrix.unitaryGroup (((Fin 3 → ZMod L) × (Fin 2 × Fin 2)) × (((Fin 3 → ZMod L) × (Fin 2
        × Fin 2)) × Fin 2)) ℂ)
    (hV : ‖V.val - 1‖ ≤ 1 / (5 * 10 ^ 6 * (k : ℝ))) {t : ℝ}
    (ht : |t - (τ : ℝ) * Q * k| ≤ (τ : ℝ) * Q * k / (W * k)) :
    ∃ N : ℕ, IsTickCount {x : EchoSigma (a * (b + 1) + b) | x.2 ∈ readyArc 2}
        {x : EchoSigma (a * (b + 1) + b) | x.2 ∈ displayArc}
        (movRadarRunFrom hk hQ hL e₁ e₂ cv V θ ψ) t N
      ∧ |(N : ℝ) * (2 * Real.pi / (16 / (Q : ℝ))) - 4 / 5 * ((τ : ℝ) * Q * k)| ≤ 14 * Q := by
  obtain ⟨η₁, x₁, hη₁, hx₁, hψ1, hψ2⟩ := hψ
  have hk1 : (1 : ℝ) ≤ k := by exact_mod_cast hk
  have hk0 : (0 : ℝ) < k := by linarith
  have hQr : (10 : ℝ) ^ 40 * (k : ℝ) ^ 8 ≤ Q := by exact_mod_cast hQ
  have hQ0 : (0 : ℝ) < Q := lt_of_lt_of_le (by positivity) hQr
  have hτr : (τ : ℝ) ≤ 6144 := by exact_mod_cast hτ
  have hτ0r : (0 : ℝ) < τ := by exact_mod_cast hτ0
  have hD1r : (1 : ℝ) ≤ D := by exact_mod_cast hD1
  have hDWr : (D : ℝ) ≤ W := by exact_mod_cast hDW
  have hWr : (1000 : ℝ) ≤ W := by exact_mod_cast hW
  obtain ⟨g, hg⟩ : ∃ g : ℝ, g = 16 / (10 * (Q : ℝ)) := ⟨_, rfl⟩
  have hg0 : 0 < g := by rw [hg]; positivity
  obtain ⟨ρ, hρ⟩ : ∃ ρ : ℝ, ρ = 1 / (2 * 10 ^ 11 * (k : ℝ) ^ 2) := ⟨_, rfl⟩
  have hρ0 : 0 < ρ := by rw [hρ]; positivity
  have hk2 : (1 : ℝ) ≤ (k : ℝ) ^ 2 := one_le_pow₀ hk1
  have hρ1000 : ρ ≤ 1 / 1000 := by
    rw [hρ, div_le_div_iff₀ (by positivity) (by norm_num)]
    nlinarith
  rw [← hρ] at hη₁ hx₁
  obtain ⟨r, hr⟩ : ∃ r : ℝ, r = 1 / (5 * 10 ^ 6 * (k : ℝ)) := ⟨_, rfl⟩
  have hr0 : 0 < r := by rw [hr]; positivity
  rw [← hr] at hV
  have aψ := scaledTrainF_near (g := g) hψ2 (abs_of_pos hg0).le hx₁.le
  rw [hg] at aψ
  have hD := latticeDiracHam_isHermitian (L := L) cliffordThree 2 (famMu k)
  have hDev := deviceHamD_isHermitian (L := L) cliffordThree 2 (famMovMu k)
    (famMovMu k + 16 / (Q : ℝ))
  have hP := compositeH_isHermitian hD hDev
  have hGh : (gateOp (Prod.fst : (Fin 3 → ZMod L) × (Fin 2 × Fin 2) → Fin 3 → ZMod L)
      (shiftedDeviceSiteD (S := Fin 2 × Fin 2) (famMovSite L Q k cv))
      (fun k' k'' => ¬ torusNear L (fun _ => Real.pi / (20000 * k)) k' k'')
      (levelSwap ((Fin 3 → ZMod L) × (Fin 2 × Fin 2)))).IsHermitian :=
    gateOp_isHermitian _ _ _ (levelSwap_isHermitian _) (fun i j hij => by
      have h1 : i.1 ≠ j.1 := fun h => hij (by simp only [shiftedDeviceSiteD, h])
      simp [levelSwap, h1])
  have hGn := norm_levelGate_le_one (L := L) (Prod.fst)
    (famMovSite L Q k cv) (Real.pi / (20000 * k))
  obtain ⟨R, A, hR, hr1, hr2, hAl, hAu, hS, hC⟩ := torus_movRadar_history (τ := τ) (D := D)
    (W := W) hk hQ hL cv hτ0 hτ hcv hsn i₀ hci hD1 hDW hW hap
  simp only [coincShift_eq_freeShift] at hS hC
  have hH' := idxCoupledH_isHermitian hP hGh
    (scaledTrainF_periodic (16 / (10 * (Q : ℝ)))) ψ.2
  -- the back-reaction
  have hE : ‖idxCoupledH (compositeH
        (latticeDiracHam (L := L) (fun i : Fin 3 => pauli 0 ⊗ₖ pauli i)
          (pauli 2 ⊗ₖ (1 : Matrix (Fin 2) (Fin 2) ℂ)) 2 (famMu k))
        (deviceHamD (L := L) (fun i : Fin 3 => pauli 0 ⊗ₖ pauli i)
          (pauli 2 ⊗ₖ (1 : Matrix (Fin 2) (Fin 2) ℂ)) 2 (famMovMu k)
          (famMovMu k + 16 / (Q : ℝ))))
        (gateOp (Prod.fst : (Fin 3 → ZMod L) × (Fin 2 × Fin 2) → Fin 3 → ZMod L)
          (shiftedDeviceSiteD (S := Fin 2 × Fin 2) (famMovSite L Q k cv))
          (fun k' k'' => ¬ torusNear L (fun _ => Real.pi / (20000 * k)) k' k'')
          (levelSwap ((Fin 3 → ZMod L) × (Fin 2 × Fin 2))))
        (scaledTrainF_periodic (16 / (10 * (Q : ℝ)))) ψ.2
      - compositeH
        (latticeDiracHam (L := L) (fun i : Fin 3 => pauli 0 ⊗ₖ pauli i)
          (pauli 2 ⊗ₖ (1 : Matrix (Fin 2) (Fin 2) ℂ)) 2 (famMu k))
        (deviceHamD (L := L) (fun i : Fin 3 => pauli 0 ⊗ₖ pauli i)
          (pauli 2 ⊗ₖ (1 : Matrix (Fin 2) (Fin 2) ℂ)) 2 (famMovMu k)
          (famMovMu k + 16 / (Q : ℝ)))‖ ≤ 16 / (10 * (Q : ℝ)) * ρ := by
    rw [idxCoupledH, add_sub_cancel_left, norm_smul, Complex.norm_real, Real.norm_eq_abs]
    calc _ ≤ 16 / (10 * (Q : ℝ)) * ρ * 1 :=
          mul_le_mul aψ.1 hGn (norm_nonneg _) (by positivity)
      _ = 16 / (10 * (Q : ℝ)) * ρ := mul_one _
  -- the times
  obtain ⟨T, hT⟩ : ∃ T : ℝ, T = (τ : ℝ) * Q * k := ⟨_, rfl⟩
  have hT0 : 0 < T := by rw [hT]; positivity
  have hWk : (1000 : ℝ) ≤ W * k := by nlinarith
  have hTW : T / (W * k) ≤ T / 1000 := div_le_div_of_nonneg_left hT0.le (by norm_num) hWk
  have hTle : T ≤ 6144 * (Q * k) := by
    rw [hT]
    have := mul_le_mul_of_nonneg_right hτr (by positivity : (0 : ℝ) ≤ Q * k)
    linarith [show (τ : ℝ) * Q * k = τ * (Q * k) by ring]
  have htc0 : 0 ≤ T + T / (W * k) := by positivity
  have htcU : T + T / (W * k) ≤ 6200 * (Q * k) := by
    have : (0 : ℝ) < Q * k := by positivity
    linarith
  -- the drift rate
  obtain ⟨lam, hlam⟩ : ∃ lam : ℝ,
      lam = ρ * (4 * g ^ 2 * (6200 * ((Q : ℝ) * k)) + 14 * g) + 4 * g * r := ⟨_, rfl⟩
  have hlam0 : 0 ≤ lam := by rw [hlam]; positivity
  have hgU : g * (6200 * ((Q : ℝ) * k)) = 9920 * k := by
    rw [hg]
    field_simp
    ring
  have hρk2 : ρ * (k : ℝ) ^ 2 = 1 / (2 * 10 ^ 11) := by
    rw [hρ]
    field_simp
  have hρk : ρ * (k : ℝ) ≤ 1 / (2 * 10 ^ 11) := by
    have : ρ * (k : ℝ) ≤ ρ * (k : ℝ) ^ 2 := mul_le_mul_of_nonneg_left (by nlinarith) hρ0.le
    linarith
  have hrk : r * (k : ℝ) = 1 / (5 * 10 ^ 6) := by
    rw [hr]
    field_simp
  have hlamT : lam * (T + T / (W * k)) ≤ 1 / 50 := by
    have h1 : lam * (T + T / (W * k)) ≤ lam * (6200 * ((Q : ℝ) * k)) :=
      mul_le_mul_of_nonneg_left htcU hlam0
    have e : lam * (6200 * ((Q : ℝ) * k))
        = ρ * (4 * (g * (6200 * ((Q : ℝ) * k))) ^ 2 + 14 * (g * (6200 * ((Q : ℝ) * k))))
          + 4 * (g * (6200 * ((Q : ℝ) * k))) * r := by
      rw [hlam]
      ring
    have e2 : ρ * (4 * (9920 * (k : ℝ)) ^ 2 + 14 * (9920 * (k : ℝ))) + 4 * (9920 * (k : ℝ)) * r
        = 4 * 9920 ^ 2 * (ρ * (k : ℝ) ^ 2) + 14 * 9920 * (ρ * (k : ℝ))
          + 4 * 9920 * (r * (k : ℝ)) := by ring
    rw [e, hgU, e2, hρk2, hrk] at h1
    linarith
  have hz' := aψ.2.1
  have hzz := aψ.2.2
  have hlam' : 4 * |(scaledTrainF_periodic (16 / (10 * (Q : ℝ)))).deriv_periodic.lift ψ.2|
        * ‖gateOp (Prod.fst : (Fin 3 → ZMod L) × (Fin 2 × Fin 2) → Fin 3 → ZMod L)
          (shiftedDeviceSiteD (S := Fin 2 × Fin 2) (famMovSite L Q k cv))
          (fun k' k'' => ¬ torusNear L (fun _ => Real.pi / (20000 * k)) k' k'')
          (levelSwap ((Fin 3 → ZMod L) × (Fin 2 × Fin 2)))‖
        * ((τ : ℝ) * Q * k + (τ : ℝ) * Q * k / (W * k))
        * ‖idxCoupledH (compositeH
          (latticeDiracHam (L := L) (fun i : Fin 3 => pauli 0 ⊗ₖ pauli i)
            (pauli 2 ⊗ₖ (1 : Matrix (Fin 2) (Fin 2) ℂ)) 2 (famMu k))
          (deviceHamD (L := L) (fun i : Fin 3 => pauli 0 ⊗ₖ pauli i)
            (pauli 2 ⊗ₖ (1 : Matrix (Fin 2) (Fin 2) ℂ)) 2 (famMovMu k)
            (famMovMu k + 16 / (Q : ℝ))))
          (gateOp (Prod.fst : (Fin 3 → ZMod L) × (Fin 2 × Fin 2) → Fin 3 → ZMod L)
            (shiftedDeviceSiteD (S := Fin 2 × Fin 2) (famMovSite L Q k cv))
            (fun k' k'' => ¬ torusNear L (fun _ => Real.pi / (20000 * k)) k' k'')
            (levelSwap ((Fin 3 → ZMod L) × (Fin 2 × Fin 2))))
          (scaledTrainF_periodic (16 / (10 * (Q : ℝ)))) ψ.2
        - compositeH
          (latticeDiracHam (L := L) (fun i : Fin 3 => pauli 0 ⊗ₖ pauli i)
            (pauli 2 ⊗ₖ (1 : Matrix (Fin 2) (Fin 2) ℂ)) 2 (famMu k))
          (deviceHamD (L := L) (fun i : Fin 3 => pauli 0 ⊗ₖ pauli i)
            (pauli 2 ⊗ₖ (1 : Matrix (Fin 2) (Fin 2) ℂ)) 2 (famMovMu k)
            (famMovMu k + 16 / (Q : ℝ)))‖
      + 2 * |(scaledTrainF_periodic (16 / (10 * (Q : ℝ)))).deriv_periodic.lift ψ.2
          - -(16 / (10 * (Q : ℝ)))|
        * ‖gateOp (Prod.fst : (Fin 3 → ZMod L) × (Fin 2 × Fin 2) → Fin 3 → ZMod L)
          (shiftedDeviceSiteD (S := Fin 2 × Fin 2) (famMovSite L Q k cv))
          (fun k' k'' => ¬ torusNear L (fun _ => Real.pi / (20000 * k)) k' k'')
          (levelSwap ((Fin 3 → ZMod L) × (Fin 2 × Fin 2)))‖
      + 4 * (16 / (10 * (Q : ℝ)))
        * ‖gateOp (Prod.fst : (Fin 3 → ZMod L) × (Fin 2 × Fin 2) → Fin 3 → ZMod L)
          (shiftedDeviceSiteD (S := Fin 2 × Fin 2) (famMovSite L Q k cv))
          (fun k' k'' => ¬ torusNear L (fun _ => Real.pi / (20000 * k)) k' k'')
          (levelSwap ((Fin 3 → ZMod L) × (Fin 2 × Fin 2)))‖ * ‖V.val - 1‖ ≤ lam := by
    rw [← hT, ← hg] at *
    have hG0 := norm_nonneg (gateOp (Prod.fst : (Fin 3 → ZMod L) × (Fin 2 × Fin 2)
        → Fin 3 → ZMod L)
      (shiftedDeviceSiteD (S := Fin 2 × Fin 2) (famMovSite L Q k cv))
      (fun k' k'' => ¬ torusNear L (fun _ => Real.pi / (20000 * k)) k' k'')
      (levelSwap ((Fin 3 → ZMod L) × (Fin 2 × Fin 2))))
    have s1 := mul_le_mul hz' hGn hG0 hg0.le
    have s2 := mul_le_mul s1 htcU htc0 (by positivity)
    have s3 := mul_le_mul s2 hE (norm_nonneg _) (by positivity)
    have s4 := mul_le_mul hzz hGn hG0 (by positivity)
    have s5 := mul_le_mul (mul_le_mul_of_nonneg_left hGn hg0.le) hV (norm_nonneg _)
      (by positivity)
    rw [hlam]
    nlinarith [s3, s4, s5]
  have hη : |η₁| ≤ 1 / 1000 := by linarith
  obtain ⟨N, hN, hb⟩ := family_pointer_robust_reading hP hH' _
    (prodRay (Projectivization.mk ℂ _ (backPacket_ne_zero hk hQ hL))
      (Projectivization.mk ℂ _
        (famMovDevice_ne_zero hk hQ hL))) V
    (π := fun x : EchoSigma (a * (b + 1) + b) => x.2)
    (γ := movRadarRunFrom hk hQ hL e₁ e₂ cv V θ ψ) (θ := ψ)
    (Q := (Q : ℝ)) (k := (k : ℝ)) (τ := (τ : ℝ)) (D := (D : ℝ)) (W := (W : ℝ))
    (η := η₁) (ρ := 4 / 5) (R := R) (A := A) (lam := lam) (cB := 13)
    hQ0 hk1 hτ0r hD1r hDWr
    (fun t => coincFlow_fibre_snd e₁ e₂ hD hDev hGh trainF_periodic
      (scaledTrainF_periodic (16 / (10 * (Q : ℝ)))) contDiff_trainF
      (contDiff_scaledTrainF (16 / (10 * (Q : ℝ)))) _ θ ψ t)
    hψ1 hGn hR hr1 hr2 le_rfl hAl hAu hS hC hlam' hη (by rw [← hT]; exact hlamT)
    (by rw [sub_self, zero_mul, add_zero]; exact hB) ht
  exact ⟨N, hN, hb.trans (by norm_num)⟩

/-- **The set of starts of one run**: the two carriers' ray turned by a unitary within `r` of
the identity, the first pointer anywhere, the gated pointer within `ρ` of `(1/12, 0)`. -/
def movRadarStartSet {Q k : ℕ} (hk : 1 ≤ k) (hQ : 10 ^ 40 * k ^ 8 ≤ Q) (hL : L = 65536 * Q * k)
    (e₁ : (Fin 3 → ZMod L) × (Fin 2 × Fin 2) ≃ Fin (a + 1))
    (e₂ : ((Fin 3 → ZMod L) × (Fin 2 × Fin 2)) × Fin 2 ≃ Fin (b + 1)) (r ρ : ℝ) :
    Set (EchoSigma (a * (b + 1) + b)) :=
  {z | ∃ V : Matrix.unitaryGroup (((Fin 3 → ZMod L) × (Fin 2 × Fin 2)) × (((Fin 3 → ZMod L) ×
      (Fin 2 × Fin 2)) × Fin 2)) ℂ, ‖V.val - 1‖ < r ∧ ∃ θ ψ : KTorus, NearStart ρ ψ
    ∧ z = ((idxArenaEquiv (prodIdx e₁ e₂)
      (arenaKick V (prodRay (Projectivization.mk ℂ _ (backPacket_ne_zero hk hQ hL))
        (Projectivization.mk ℂ _
          (famMovDevice_ne_zero hk hQ hL)))), θ), ψ)}

/-- ★★ **The set of starts has non-zero measure in the run's arena**, for `μ_FS ⊗ vol²`. -/
theorem echoMuL_movRadarStartSet_pos {Q k : ℕ} (hk : 1 ≤ k) (hQ : 10 ^ 40 * k ^ 8 ≤ Q)
    (hL : L = 65536 * Q * k)
    (e₁ : (Fin 3 → ZMod L) × (Fin 2 × Fin 2) ≃ Fin (a + 1))
    (e₂ : ((Fin 3 → ZMod L) × (Fin 2 × Fin 2)) × Fin 2 ≃ Fin (b + 1))
    (p₀ : CPN (a * (b + 1) + b + 1)) {r ρ : ℝ} (hr : 0 < r) (hρ : 0 < ρ) :
    0 < echoMuL p₀ (movRadarStartSet hk hQ hL e₁ e₂ r ρ) := by
  have hsub : ((idxArenaEquiv (prodIdx e₁ e₂) '' turnedRays
        (prodRay (Projectivization.mk ℂ _ (backPacket_ne_zero hk hQ hL))
          (Projectivization.mk ℂ _
            (famMovDevice_ne_zero hk hQ hL))) r)
      ×ˢ (Set.univ : Set KTorus)) ×ˢ {ψ : KTorus | NearStart ρ ψ}
      ⊆ movRadarStartSet hk hQ hL e₁ e₂ r ρ := by
    rintro ⟨⟨x, θ⟩, ψ⟩ ⟨⟨⟨y, ⟨V, hV, rfl⟩, rfl⟩, -⟩, hψ⟩
    exact ⟨V, hV, θ, ψ, hψ, rfl⟩
  have hpos : (volume : Measure KTorus).IsOpenPosMeasure := isOpenPosMeasure_volume_prod
  have hB : (volume : Measure KTorus) {ψ : KTorus | NearStart ρ ψ} ≠ 0 :=
    ((isOpen_nearStart ρ).measure_pos volume ⟨_, nearStart_start hρ⟩).ne'
  have hU : (volume : Measure KTorus) Set.univ ≠ 0 :=
    (isOpen_univ.measure_pos volume ⟨((((1 / 12 : ℝ) : CircleFibre)), 0), trivial⟩).ne'
  have hA := (fsMeasure_image_turnedRays_pos (prodIdx e₁ e₂) p₀
    (prodRay (Projectivization.mk ℂ _ (backPacket_ne_zero hk hQ hL))
      (Projectivization.mk ℂ _
        (famMovDevice_ne_zero hk hQ hL))) hr).ne'
  refine lt_of_lt_of_le ?_ (measure_mono hsub)
  rw [echoMuL, Measure.prod_prod, kMuL, Measure.prod_prod]
  exact ENNReal.mul_pos (ENNReal.mul_pos hA hU).ne' hB


set_option maxHeartbeats 1600000 in
/-- ★★★ **The moving radar clock's return reading, from a set of starts of non-zero
measure.** The returning messenger and the family's moving clock started at
`Q k · (−7680, 0, 0)`, from the two carriers' ray turned by any unitary within `1/(5 · 10⁶ k)`
of the identity, the gated pointer within `1/(2 · 10¹¹ k²)` of `(1/12, 0)` and the first
pointer anywhere: at every reading time within `1200 Q k/(16000 k)` of `1200 Q k` the pointer
has a tick count whose corrected reading is within `56 Q` of `4992 Q k`, the radar return
reading of UD-456. -/
theorem torus_moving_radar_reading_open {Q k : ℕ} (hk : 1 ≤ k) (hQ : 10 ^ 40 * k ^ 8 ≤ Q)
    (hL : L = 65536 * Q * k)
    (e₁ : (Fin 3 → ZMod L) × (Fin 2 × Fin 2) ≃ Fin (a + 1))
    (e₂ : ((Fin 3 → ZMod L) × (Fin 2 × Fin 2)) × Fin 2 ≃ Fin (b + 1)) {θ ψ : KTorus}
    (hψ : NearStart (1 / (2 * 10 ^ 11 * (k : ℝ) ^ 2)) ψ)
    (V : Matrix.unitaryGroup (((Fin 3 → ZMod L) × (Fin 2 × Fin 2)) × (((Fin 3 → ZMod L) × (Fin 2
        × Fin 2)) × Fin 2)) ℂ)
    (hV : ‖V.val - 1‖ ≤ 1 / (5 * 10 ^ 6 * (k : ℝ))) {t : ℝ}
    (ht : |t - ((1200 : ℕ) : ℝ) * Q * k|
      ≤ ((1200 : ℕ) : ℝ) * Q * k / (((16000 : ℕ) : ℝ) * k)) :
    ∃ N : ℕ, IsTickCount {x : EchoSigma (a * (b + 1) + b) | x.2 ∈ readyArc 2}
        {x : EchoSigma (a * (b + 1) + b) | x.2 ∈ displayArc}
        (movRadarRunFrom hk hQ hL e₁ e₂ (![-7680, 0, 0] : Fin 3 → ℤ) V θ ψ) t N
      ∧ |movReading ((Q : ℝ) * k) ((N : ℝ) * (2 * Real.pi / (16 / (Q : ℝ)))) (-3 / 2)
          - 4992 * ((Q : ℝ) * k)| ≤ 56 * Q := by
  have hB : famMovB ((1200 : ℕ) : ℝ) ((2000 : ℕ) : ℝ) ((16000 : ℕ) : ℝ) ≤ 13 := by
    have h := movDevB_radar_le
    have e : movDevB (4 / 5) ((1200 : ℕ) : ℝ) ((2000 : ℕ) : ℝ) ((16000 : ℕ) : ℝ)
        = famMovB ((1200 : ℕ) : ℝ) ((2000 : ℕ) : ℝ) ((16000 : ℕ) : ℝ) := by
      unfold movDevB famMovB
      ring
    rw [← e]
    exact h.trans (by norm_num)
  obtain ⟨N, hN, hb⟩ := torus_movRadar_count_open (τ := 1200) (D := 2000) (W := 16000) hk hQ hL
    e₁ e₂ (![-7680, 0, 0] : Fin 3 → ℤ) (by norm_num) (by norm_num)
    (fun l => by fin_cases l <;> norm_num [radarRelV])
    (fun l => by fin_cases l <;> norm_num) 0 (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) hB (θ := θ) hψ V hV ht
  refine ⟨N, hN, ?_⟩
  have e : movReading ((Q : ℝ) * k) ((N : ℝ) * (2 * Real.pi / (16 / (Q : ℝ)))) (-3 / 2)
      - 4992 * ((Q : ℝ) * k)
      = 4 * ((N : ℝ) * (2 * Real.pi / (16 / (Q : ℝ)))
        - 4 / 5 * (((1200 : ℕ) : ℝ) * Q * k)) := by
    unfold movReading
    push_cast
    ring
  rw [e, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 4)]
  linarith

end Runs

end CSD.RecordLayer

end
