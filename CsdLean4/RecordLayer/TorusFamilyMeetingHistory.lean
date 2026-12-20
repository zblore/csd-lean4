/-
Copyright (c) 2026 Zayn Blore. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zayn Blore
-/
module

public import CsdLean4.RecordLayer.UnifiedTorusMeetingHistory
public import CsdLean4.RecordLayer.UnifiedTorusMeetingFamily

/-!
# The history of the pointer that reads a clock of the family at a meeting

**Category:** 7-SigmaLayer (the record layer). BACKLOG #447 (RS2, step (a); work package 4). No
new assumption.

`torus_family_meeting_count` with its pointer's history as the conclusion
(`torus_clock_meeting_history`): for two clocks of the family of UD-344 under the same
hypotheses, the displacement of the pointer of strength `16/(10 Q)` along the uncoupled orbit
of the two packets.

* ★★★ `torus_family_meeting_history` — **there are a rate `R` between `ρ` and
  `ρ + 10⁻⁶/k` of the rest rate `16/Q` and an amplitude `A` between `19/100` and `1/4` such that
  the displacement is within `41/1000` of `A (1 − cos R t)` up to `T − T/(D k)` and changes by
  at most `1/1000` inside `[T − T/(W k), T + T/(W k)]`.**

## Exact scope

* **The estimates of `torus_family_meeting_count`, read before the count is taken.** Nothing
  new is estimated.
* **The slack.** With the pointer started at `1/12` the count needs the swing's error below
  `1/12` and the turning points inside the arcs; `41/1000` leaves about `0.04`.

References: `specs/BACKLOG.md` #447; `RecordLayer/UnifiedTorusMeetingFamily.lean`
(`torus_family_meeting_count`); `RecordLayer/UnifiedTorusMeetingHistory.lean`
(`torus_clock_meeting_history`); `specs/future-work.md`.
-/

@[expose] public section

noncomputable section

open CSD.CV CSD.LF4 Projectivization Matrix.UnitaryGroup MeasureTheory NormedSpace Set
open scoped Manifold ContDiff Matrix Matrix.Norms.L2Operator LinearAlgebra.Projectivization
open scoped Topology Kronecker RealInnerProductSpace

namespace CSD.RecordLayer

section History

variable {L : ℕ} [NeZero L]

set_option maxHeartbeats 4000000 in
/-- ★★★ **The history of the pointer that reads a clock of the family at a meeting.** Two moving
clocks of the family under the hypotheses of `torus_family_meeting_count`, meeting at
`T = τ Q k`. Along the uncoupled orbit of the two packets, the displacement of the pointer of
strength `16/(10 Q)` coupled to "the two clocks are not near" times the second clock's level
swap is within `41/1000` of `A (1 − cos R t)` up to `T − T/(D k)`, with `R` between `ρ` and
`ρ + 10⁻⁶/k` of `16/Q` and `19/100 ≤ A ≤ 1/4`, and changes by at most `1/1000` inside
`[T − T/(W k), T + T/(W k)]`. -/
theorem torus_family_meeting_history {Q k τ D W : ℕ} (hk : 1 ≤ k) (hQ : 10 ^ 40 * k ^ 8 ≤ Q)
    (hL : L = 65536 * Q * k)
    (lo₁ lo₂ : Fin 3 → ℤ) (k₁ k₂ : Fin 3 → ℝ)
    (hk₁ : ∀ l, k₁ l = 2 * Real.pi * ((lo₁ l : ℤ) : ℝ) / L)
    (hk₂ : ∀ l, k₂ l = 2 * Real.pi * ((lo₂ l : ℤ) : ℝ) / L)
    (ρ : ℝ) (hρ1 : 4 / 5 ≤ ρ) (hρ2 : ρ ≤ 1)
    (hrate : ∀ {Δ : ℝ}, 0 < Δ → Δ ≤ famMovMu k / (10 ^ 9 * k) →
      ρ * Δ ≤ latticeED 2 (famMovMu k + Δ) k₂ - latticeED 2 (famMovMu k) k₂
        ∧ latticeED 2 (famMovMu k + Δ) k₂ - latticeED 2 (famMovMu k) k₂
          ≤ (ρ + 1 / (10 ^ 6 * k)) * Δ)
    (relV : Fin 3 → ℝ)
    (hvel : ∀ i, |groupVelD 2 (famMovMu k) k₁ i - groupVelD 2 (famMovMu k) k₂ i - relV i|
      ≤ 151 / (10 ^ 7 * k))
    (cv : Fin 3 → ℤ)
    (hτ0 : 0 < τ) (hτ : τ ≤ 6144) (hcv : ∀ l, relV l * τ = (cv l : ℝ))
    (hsn : ∀ l, 60000 * (|(cv l : ℝ)| / W + 152 * τ / 10 ^ 7) ≤ 32768)
    (i₀ : Fin 3) (hci : |(cv i₀ : ℝ)| ≤ 30000) (hD1 : 1 ≤ D) (hDW : D ≤ W) (hW : 1000 ≤ W)
    (hap : 32768 < 12000 * (|(cv i₀ : ℝ)| / D - 151 * τ / 10 ^ 7)) :
    ∃ R A : ℝ, 0 < R ∧ ρ * (16 / (Q : ℝ)) ≤ R ∧ R ≤ (ρ + 1 / (10 ^ 6 * (k : ℝ))) * (16 / (Q : ℝ))
      ∧ 19 / 100 ≤ A ∧ A ≤ 1 / 4
      ∧ (∀ t, 0 ≤ t → t ≤ (τ : ℝ) * Q * k - (τ : ℝ) * Q * k / (D * k) →
          |coincShift
              (deviceHamD_isHermitian (L := L) cliffordThree 2 (famMovMu k)
                (famMovMu k + 16 / (Q : ℝ)))
              (deviceHamD_isHermitian (L := L) cliffordThree 2 (famMovMu k)
                (famMovMu k + 16 / (Q : ℝ)))
              (gateOp (deviceSiteD (ι := Fin 3) (S := Fin 2 × Fin 2) (L := L))
                (shiftedDeviceSiteD (S := Fin 2 × Fin 2) (famMovSite L Q k cv))
                (fun k' k'' => ¬ torusNear L (fun _ => Real.pi / (20000 * k)) k' k'')
                (levelSwap ((Fin 3 → ZMod L) × (Fin 2 × Fin 2))))
              (-(16 / (10 * (Q : ℝ))))
              (Projectivization.mk ℂ _ (famLoDevice_ne_zero hk hQ hL lo₁))
              (Projectivization.mk ℂ _ (famLoDevice_ne_zero hk hQ hL lo₂)) t
              - A * (1 - Real.cos (R * t))| ≤ 41 / 1000)
      ∧ ∀ s t, (τ : ℝ) * Q * k - (τ : ℝ) * Q * k / (W * k) ≤ s → s ≤ t →
          t ≤ (τ : ℝ) * Q * k + (τ : ℝ) * Q * k / (W * k) →
          |coincShift
              (deviceHamD_isHermitian (L := L) cliffordThree 2 (famMovMu k)
                (famMovMu k + 16 / (Q : ℝ)))
              (deviceHamD_isHermitian (L := L) cliffordThree 2 (famMovMu k)
                (famMovMu k + 16 / (Q : ℝ)))
              (gateOp (deviceSiteD (ι := Fin 3) (S := Fin 2 × Fin 2) (L := L))
                (shiftedDeviceSiteD (S := Fin 2 × Fin 2) (famMovSite L Q k cv))
                (fun k' k'' => ¬ torusNear L (fun _ => Real.pi / (20000 * k)) k' k'')
                (levelSwap ((Fin 3 → ZMod L) × (Fin 2 × Fin 2))))
              (-(16 / (10 * (Q : ℝ))))
              (Projectivization.mk ℂ _ (famLoDevice_ne_zero hk hQ hL lo₁))
              (Projectivization.mk ℂ _ (famLoDevice_ne_zero hk hQ hL lo₂)) t
              - coincShift
              (deviceHamD_isHermitian (L := L) cliffordThree 2 (famMovMu k)
                (famMovMu k + 16 / (Q : ℝ)))
              (deviceHamD_isHermitian (L := L) cliffordThree 2 (famMovMu k)
                (famMovMu k + 16 / (Q : ℝ)))
              (gateOp (deviceSiteD (ι := Fin 3) (S := Fin 2 × Fin 2) (L := L))
                (shiftedDeviceSiteD (S := Fin 2 × Fin 2) (famMovSite L Q k cv))
                (fun k' k'' => ¬ torusNear L (fun _ => Real.pi / (20000 * k)) k' k'')
                (levelSwap ((Fin 3 → ZMod L) × (Fin 2 × Fin 2))))
              (-(16 / (10 * (Q : ℝ))))
              (Projectivization.mk ℂ _ (famLoDevice_ne_zero hk hQ hL lo₁))
              (Projectivization.mk ℂ _ (famLoDevice_ne_zero hk hQ hL lo₂)) s| ≤ 1 / 1000 := by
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
  obtain ⟨hRlo, hRhi⟩ := hrate hΔ0 hΔ
  have hρΔ : 4 / 5 * (16 / (Q : ℝ)) ≤ ρ * (16 / (Q : ℝ)) :=
    mul_le_mul_of_nonneg_right hρ1 hΔ0.le
  have hρΔ1 : ρ * (16 / (Q : ℝ)) ≤ 16 / (Q : ℝ) := by
    have := mul_le_mul_of_nonneg_right hρ2 hΔ0.le
    linarith
  have hR : 0 < latticeED 2 (famMovMu k + 16 / (Q : ℝ)) (k₂)
      - latticeED 2 (famMovMu k) (k₂) := by linarith
  have hd6 : 1 / (10 ^ 6 * (k : ℝ)) ≤ 1 / 10 ^ 6 :=
    div_le_div_of_nonneg_left (by norm_num) (by norm_num) (by nlinarith)
  have hR81 : latticeED 2 (famMovMu k + 16 / (Q : ℝ)) (k₂)
      - latticeED 2 (famMovMu k) (k₂) ≤ 101 / 100 * (16 / (Q : ℝ)) := by
    have h1 := mul_le_mul_of_nonneg_right hd6 hΔ0.le
    have e : (ρ + 1 / (10 ^ 6 * (k : ℝ))) * (16 / (Q : ℝ))
        = ρ * (16 / (Q : ℝ)) + 1 / (10 ^ 6 * (k : ℝ)) * (16 / (Q : ℝ)) := by ring
    linarith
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
  have hγd : Real.cos (Real.pi / (120000 * k)) < 1 := by
    have h1 := sq_div_four_le_one_sub_cos (δ := Real.pi / (120000 * k))
      (by rw [abs_of_pos (by positivity)]; exact hδ1)
    have h2 : 0 < (Real.pi / (120000 * k)) ^ 2 / 4 := by positivity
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
  have hwp := abs_angleZD_window_le (L := L) lo₁ k₁ hk₁ (famDevN k)
  have hwd := abs_angleZD_window_le (L := L) lo₂ k₂ hk₂ (famDevN k)
  -- the alignment
  obtain ⟨hAlo, hAhi⟩ := flatAlignD_mem (L := L) cliffordThree chartSpinor_fixed
    star_chartSpinor_dotProduct (J := 2) hμ
    (by linarith : famMovMu k ≤ famMovMu k + 16 / (Q : ℝ))
    (lo₂) (Nw := fun _ : Fin 3 => famDevN k) (fun _ => by unfold famDevN; positivity)
    (fun _ => famDevN_lt hk hQ hL)
  have hA99 : 99 / 100 ≤ flatAlignD (fun i : Fin 3 => pauli 0 ⊗ₖ pauli i)
      (pauli 2 ⊗ₖ (1 : Matrix (Fin 2) (Fin 2) ℂ)) L 2 (famMovMu k)
      (famMovMu k + 16 / (Q : ℝ)) chartSpinor (lo₂) (fun _ : Fin 3 => famDevN k) := by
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
      2 * Real.pi / L * groupVelD 2 (famMovMu k) k₁ i * s
        - 2 * Real.pi / L * groupVelD 2 (famMovMu k) (k₂) i * s
        - 2 * Real.pi * ((((Q * k : ℕ) : ℤ) * cv i : ℤ) : ℝ) / L
      = (groupVelD 2 (famMovMu k) k₁ i - groupVelD 2 (famMovMu k) (k₂) i
            - relV i) * (Real.pi / 32768 * (s / (Q * k)))
        + relV i * (Real.pi / 32768 * (s / (Q * k) - τ)) := fun s i => by
    have e1a : 2 * Real.pi * ((((Q * k : ℕ) : ℤ) * cv i : ℤ) : ℝ) / L
        = Real.pi / 32768 * (cv i : ℝ) := by
      rw [hLr]
      push_cast
      field_simp
      ring
    have e1 : 2 * Real.pi * ((((Q * k : ℕ) : ℤ) * cv i : ℤ) : ℝ) / L
        = relV i * (Real.pi / 32768 * τ) := by
      rw [e1a, ← hcv i]
      ring
    rw [e1]
    linear_combination (groupVelD 2 (famMovMu k) k₁ i
      - groupVelD 2 (famMovMu k) (k₂) i) * hxs' s
  have hsplit : ∀ (s : ℝ) (i : Fin 3),
      2 * Real.pi / L * groupVelD 2 (famMovMu k) k₁ i * s
        - (2 * Real.pi / L * groupVelD 2 (famMovMu k) (k₂) i * s
          + 2 * Real.pi * ((famMovSite L Q k cv i).val : ℝ) / L)
      = 2 * Real.pi / L * groupVelD 2 (famMovMu k) k₁ i * s
        - 2 * Real.pi / L * groupVelD 2 (famMovMu k) (k₂) i * s
        - 2 * Real.pi * ((famMovSite L Q k cv i).val : ℝ) / L := fun s i => by ring
  -- the times
  have hTD0 : T / (W * k) ≤ T / (D * k) :=
    div_le_div_of_nonneg_left hT0.le hDk (by nlinarith)
  have hTDpos : 0 ≤ T / (D * k) := by positivity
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
  have hAl : 19 / 100 ≤ -2 * -(16 / (10 * (Q : ℝ)))
      * flatAlignD (fun i : Fin 3 => pauli 0 ⊗ₖ pauli i)
        (pauli 2 ⊗ₖ (1 : Matrix (Fin 2) (Fin 2) ℂ)) L 2 (famMovMu k)
        (famMovMu k + 16 / (Q : ℝ)) chartSpinor (lo₂) (fun _ : Fin 3 => famDevN k)
      / (latticeED 2 (famMovMu k + 16 / (Q : ℝ)) (k₂)
        - latticeED 2 (famMovMu k) (k₂)) := by
    rw [le_div_iff₀ hR, hgΔ]
    have := mul_le_mul_of_nonneg_left hA99 hΔ0.le
    nlinarith
  have hAu : -2 * -(16 / (10 * (Q : ℝ)))
      * flatAlignD (fun i : Fin 3 => pauli 0 ⊗ₖ pauli i)
        (pauli 2 ⊗ₖ (1 : Matrix (Fin 2) (Fin 2) ℂ)) L 2 (famMovMu k)
        (famMovMu k + 16 / (Q : ℝ)) chartSpinor (lo₂) (fun _ : Fin 3 => famDevN k)
      / (latticeED 2 (famMovMu k + 16 / (Q : ℝ)) (k₂)
        - latticeED 2 (famMovMu k) (k₂)) ≤ 1 / 4 := by
    rw [div_le_iff₀ hR, hgΔ]
    have := mul_le_mul_of_nonneg_left hAhi hΔ0.le
    nlinarith
  have hlevG : ∀ (kk : Fin 3 → ℝ) (s : ℝ), 0 ≤ s → s ≤ T + T / (W * k) → ∀ i : Fin 3,
      Real.cos (Real.pi / (60000 * k) - Real.pi / (120000 * k))
        ≤ Real.cos (2 * Real.pi / L * groupVelD 2 (famMovMu k + 16 / (Q : ℝ)) kk i * s
          - 2 * Real.pi / L * groupVelD 2 (famMovMu k) kk i * s) := by
    intro kk s hs0 hs i
    have hd := abs_groupVelD_levels_sub_le hμ
      (by linarith : famMovMu k ≤ famMovMu k + 16 / (Q : ℝ)) 2 (kk) i
    rw [abs_two, add_sub_cancel_left] at hd
    have hd' : |groupVelD 2 (famMovMu k + 16 / (Q : ℝ)) (kk) i
        - groupVelD 2 (famMovMu k) (kk) i| ≤ 4 / (10 ^ 9 * k) := by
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
      ≤ Real.cos (2 * Real.pi / L * groupVelD 2 (famMovMu k + 16 / (Q : ℝ)) (kk) i * s
        - 2 * Real.pi / L * groupVelD 2 (famMovMu k) (kk) i * s)
    rw [← Real.cos_abs (2 * Real.pi / L * groupVelD 2 (famMovMu k + 16 / (Q : ℝ))
        (kk) i * s - 2 * Real.pi / L * groupVelD 2 (famMovMu k) (kk) i * s)]
    refine Real.cos_le_cos_of_nonneg_of_le_pi (abs_nonneg _) (by
      have : 0 ≤ Real.pi / (120000 * k) := by positivity
      have : Real.pi / (60000 * k) ≤ Real.pi / 60000 :=
        div_le_div_of_nonneg_left hπ0.le (by norm_num) (by linarith)
      linarith) ?_
    rw [show 2 * Real.pi / L * groupVelD 2 (famMovMu k + 16 / (Q : ℝ)) (kk) i * s
          - 2 * Real.pi / L * groupVelD 2 (famMovMu k) (kk) i * s
        = 2 * Real.pi / L * s * (groupVelD 2 (famMovMu k + 16 / (Q : ℝ)) (kk) i
          - groupVelD 2 (famMovMu k) (kk) i) by ring, abs_mul, abs_of_nonneg hxs0]
    have h9 := mul_le_mul hxs1 hd' (abs_nonneg _) zero_le_one
    have h10 : (1 : ℝ) * (4 / (10 ^ 9 * k)) ≤ Real.pi / (60000 * k) - Real.pi / (120000 * k) := by
      have e : Real.pi / (60000 * k) - Real.pi / (120000 * k) = Real.pi / 120000 / k := by
        field_simp
        ring
      have e2 : (1 : ℝ) * (4 / (10 ^ 9 * k)) = 4 / 10 ^ 9 / k := by
        field_simp
      rw [e, e2]
      exact div_le_div_of_nonneg_right (by linarith) hk0.le
    linarith
  obtain ⟨hS, hC⟩ := torus_clock_meeting_history cliffordThree chartSpinor_fixed
    star_chartSpinor_dotProduct (Jp := 2) (ν₀ := famMovMu k) (ν₁ := famMovMu k + 16 / (Q : ℝ))
    hμ (by linarith) (Jd := 2)
    (μ₀ := famMovMu k) (μ₁ := famMovMu k + 16 / (Q : ℝ)) hμ (by linarith)
    lo₁ (Np := fun _ => famDevN k) (fun _ => by unfold famDevN; positivity)
    (fun _ => famDevN_lt hk hQ hL)
    k₁ (wp := fun _ => ((famDevN k : ℕ) : ℝ) * (2 * Real.pi / L))
    (fun _ => by positivity) hwp
    lo₂ (Nd := fun _ => famDevN k) (fun _ => by unfold famDevN; positivity)
    (fun _ => famDevN_lt hk hQ hL)
    k₂ (wd := fun _ => ((famDevN k : ℕ) : ℝ) * (2 * Real.pi / L))
    (fun _ => by positivity) hwd
    (wsum := 3 * (((famDevN k : ℕ) : ℝ) * (2 * Real.pi / L)))
    (fun m hm => by
      rw [Fin.sum_univ_three]
      linarith [hwd m hm 0, hwd m hm 1, hwd m hm 2])
    (famMovSite L Q k cv) hR
    (-(16 / (10 * (Q : ℝ))))
    (w := fun _ => Real.pi / (20000 * k)) (δ' := fun _ => Real.pi / (60000 * k))
    (δd := fun _ => Real.pi / (120000 * k))
    (c₁ := fun s i => 2 * Real.pi / L * groupVelD 2 (famMovMu k) k₁ i * s)
    (c := fun s i => 2 * Real.pi / L * groupVelD 2 (famMovMu k) k₂ i * s)
    (fun _ => by positivity) (fun _ => hγd) (fun _ => hδ'd)
    (fun _ => hw2) (fun _ => hwπ)
    (δ₀ := 1 / 1000) (ε := 2 / (10 ^ 6 * k)) (ta := T - T / (D * k))
    (tb := T - T / (W * k)) (tc := T + T / (W * k))
    (by positivity)
    (by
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
    (fun s hs0 hs i => hlevG k₁ s hs0 hs i)
    (fun s _ _ i => by
      simp only [sub_self, Real.cos_zero]
      exact Real.cos_le_one _)
    (fun s hs0 hs i => hlevG k₂ s hs0 hs i)
    (fun s hs0 hs => ⟨i₀, by
      have hy0 : 0 ≤ s / ((Q : ℝ) * k) := div_nonneg hs0 hQk.le
      have hy : s / ((Q : ℝ) * k) ≤ τ - τ / (D * k) := by
        rw [div_le_iff₀ hQk]
        have e : ((τ : ℝ) - τ / (D * k)) * (Q * k) = T - T / (D * k) := by
          rw [hT]
          ring
        linarith
      obtain ⟨h1, h2⟩ := fam_apart_bound hk1 (hvel i₀) (hcv i₀) hτ0r hτr
        hci hD1r hap hy0 hy
      show Real.cos (2 * Real.pi / L * groupVelD 2 (famMovMu k) k₁ i₀ * s
          - (2 * Real.pi / L * groupVelD 2 (famMovMu k) (k₂) i₀ * s
            + 2 * Real.pi * ((famMovSite L Q k cv i₀).val : ℝ) / L))
        < Real.cos (Real.pi / (20000 * k) + 2 * (Real.pi / (60000 * k)))
      rw [hsplit, hcosval, hrel s i₀, ← Real.cos_abs
        ((groupVelD 2 (famMovMu k) k₁ i₀ - groupVelD 2 (famMovMu k) (k₂) i₀
            - relV i₀) * (Real.pi / 32768 * (s / (Q * k)))
          + relV i₀ * (Real.pi / 32768 * (s / (Q * k) - τ)))]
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
      have h1 := fam_near_bound hk1 (hvel i) (hcv i) hτ0r hWr (hsn i) hy
      show Real.cos (Real.pi / (20000 * k) - 2 * (Real.pi / (60000 * k)))
        ≤ Real.cos (2 * Real.pi / L * groupVelD 2 (famMovMu k) k₁ i * s
          - (2 * Real.pi / L * groupVelD 2 (famMovMu k) (k₂) i * s
            + 2 * Real.pi * ((famMovSite L Q k cv i).val : ℝ) / L))
      rw [hsplit, hcosval, hrel s i, ← Real.cos_abs
        ((groupVelD 2 (famMovMu k) k₁ i - groupVelD 2 (famMovMu k) (k₂) i
            - relV i) * (Real.pi / 32768 * (s / (Q * k)))
          + relV i * (Real.pi / 32768 * (s / (Q * k) - τ)))]
      exact Real.cos_le_cos_of_nonneg_of_le_pi (abs_nonneg _) hwπ' h1)
  refine ⟨_, _, hR, hRlo, hRhi, hAl, hAu, fun t ht0 hta' => ?_, fun s t hs hst ht => ?_⟩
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

end History

end CSD.RecordLayer
