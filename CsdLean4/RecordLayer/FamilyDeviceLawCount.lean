/-
Copyright (c) 2026 Zayn Blore. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zayn Blore
-/
module

public import CsdLean4.RecordLayer.FamilyDeviceCount
public import CsdLean4.RecordLayer.UnifiedTorusLawClockInstance

/-!
# The family's moving clocks read through the squares law

**Category:** 7-SigmaLayer (the record layer). BACKLOG #447, RS10, tasks 4 and 5, owed item
(f); obligation UO-18's rate-law comparison. No new assumption.

`torus_moving_clock_law_instance` (UD-363) reads one moving clock through the squares law on
UD-321's lattice. Here the same law reads the clocks of the whole family `k ≥ 1`, at any
momentum, with the bound of the linear coupling.

* ★★★ `torus_family_device_law_count` — **the count of `torus_family_device_count` (UD-426)
  with the pointer coupled through `halfSqLaw`**: any device of rate `r`, `3/4 ≤ r ≤ 4/5`,
  meeting times `τ Q k` with `τ ≤ 5120`, the start `1338/10000` of a turn and the thresholds
  `2/5` and `−19/20`;
* ★★★ `torus_family_device_law_count_long` — the same for `r = 4/5` and `τ ≤ 6144`, the start
  `127/1000` and the thresholds `1/3` and `−99/100`.

## Exact scope

* **One law other than the linear one**: `sqLaw (x/2)` of the swap reading, as UD-363.
* **Two sets of starts and thresholds.** The squares law's profile is known between the
  identity's and twice it, so the six conditions of UD-359 leave little room: the first set
  serves every rate of the detector's band up to `τ = 5120`, the second the family's rate up to
  `τ = 6144`. No one set is shown to serve both.
* **The same bound `Q · movDevB r τ D W` as the linear coupling**, because the profile's
  strength `16/(10 Q)` is kept and the law's Lipschitz constant is `1`.
* The rate and the relative velocity are hypotheses, as in UD-426. One run, one clock, one
  messenger; the reading is of `t_a`; flow times (UA-7).

References: `specs/future-work.md` (records to spacetime); `specs/BACKLOG.md` #447, #444;
`specs/unified-record-spacetime-plan.md` (UO-18, UD-345, UD-359, UD-362, UD-363, UD-426,
UD-439); `RecordLayer/FamilyDeviceCount.lean` (`torus_family_device_count`);
`RecordLayer/UnifiedTorusLawClock.lean` (`torus_moving_clock_law_reading`);
`RecordLayer/UnifiedTorusLawClockInstance.lean` (`halfSqLaw`, `lawProfile_halfSqLaw`,
`lawProfile_sqLaw_bounds`).
-/

@[expose] public section

noncomputable section

open CSD.CV CSD.LF4 Projectivization Matrix.UnitaryGroup MeasureTheory NormedSpace Set
open scoped Manifold ContDiff Matrix Matrix.Norms.L2Operator LinearAlgebra.Projectivization
open scoped Topology Kronecker RealInnerProductSpace

namespace CSD.RecordLayer

section Count

variable {L : ℕ} [NeZero L] {a b : ℕ}

set_option maxHeartbeats 8000000 in
/-- ★★★ **One moving clock of the family read through the squares law, at any momentum.** The
run of `torus_family_device_count` with the last pointer coupled through `halfSqLaw`, started at
`1338/10000` of a turn, for a meeting time `τ Q k` with `τ ≤ 5120`. At every reading time
within `T/(W k)` of `T` the pointer has a tick count `N` whose product with the rest tick
`2π/(16/Q)` is within `Q · movDevB r τ D W` of `r T`: the linear coupling's bound. -/
theorem torus_family_device_law_count {Q k τ D W : ℕ} (hk : 1 ≤ k) (hQ : 10 ^ 40 * k ^ 8 ≤ Q)
    (hL : L = 65536 * Q * k) (j : Fin 4) (e₁ : (Fin 3 → ZMod L) × (Fin 2 × Fin 2) ≃ Fin (a + 1))
    (e₂ : ((Fin 3 → ZMod L) × (Fin 2 × Fin 2)) × Fin 2 ≃ Fin (b + 1))
    {μd r : ℝ} (hμ : 0 < μd) (hμlo : 1 / (1000 * (k : ℝ)) ≤ μd) {kd : Fin 3 → ℝ}
    (lod : Fin 3 → ℤ) (hkd : ∀ l, kd l = 2 * Real.pi * ((lod l : ℤ) : ℝ) / L)
    (hrl : 3 / 4 ≤ r) (hru : r ≤ 4 / 5)
    (hrate : r * (16 / (Q : ℝ)) ≤ latticeED 2 (μd + 16 / (Q : ℝ)) kd - latticeED 2 μd kd
      ∧ latticeED 2 (μd + 16 / (Q : ℝ)) kd - latticeED 2 μd kd
        ≤ (r + 1 / (10 ^ 6 * k)) * (16 / (Q : ℝ)))
    (rv : Fin 3 → ℝ)
    (hrv : ∀ i, |groupVelD 2 (famMu k) (famMom k j) i - groupVelD 2 μd kd i - rv i|
      ≤ 151 / (10 ^ 7 * k))
    (cv : Fin 3 → ℤ)
    (hτ0 : 0 < τ) (hτ : τ ≤ 5120) (hcv : ∀ l, rv l * τ = (cv l : ℝ))
    (hsn : ∀ l, 60000 * (|(cv l : ℝ)| / W + 152 * τ / 10 ^ 7) ≤ 32768)
    (i₀ : Fin 3) (hci : |(cv i₀ : ℝ)| ≤ 30000) (hD1 : 1 ≤ D) (hDW : D ≤ W) (hW : 1000 ≤ W)
    (hap : 32768 < 12000 * (|(cv i₀ : ℝ)| / D - 151 * τ / 10 ^ 7)) {t : ℝ}
    (ht1 : (τ : ℝ) * Q * k - (τ : ℝ) * Q * k / (W * k) ≤ t)
    (ht2 : t ≤ (τ : ℝ) * Q * k + (τ : ℝ) * Q * k / (W * k)) :
    ∃ N : ℕ, IsTickCount {x : EchoSigma (a * (b + 1) + b) | x.2 ∈ readyArc 2}
        {x : EchoSigma (a * (b + 1) + b) | x.2 ∈ displayArc}
        (fun s => coincLawFlow e₁ e₂
          (latticeDiracHam (L := L) (fun i : Fin 3 => pauli 0 ⊗ₖ pauli i)
            (pauli 2 ⊗ₖ (1 : Matrix (Fin 2) (Fin 2) ℂ)) 2 (famMu k))
          (deviceHamD (L := L) (fun i : Fin 3 => pauli 0 ⊗ₖ pauli i)
            (pauli 2 ⊗ₖ (1 : Matrix (Fin 2) (Fin 2) ℂ)) 2 μd (μd + 16 / (Q : ℝ))) 0
          (gateOp (Prod.fst : (Fin 3 → ZMod L) × (Fin 2 × Fin 2) → Fin 3 → ZMod L)
            (shiftedDeviceSiteD (S := Fin 2 × Fin 2) (famMovSite L Q k cv))
            (fun k' k'' => ¬ torusNear L (fun _ => Real.pi / (20000 * k)) k' k'')
            (levelSwap ((Fin 3 → ZMod L) × (Fin 2 × Fin 2))))
          contDiff_halfSqLaw
          trainF_periodic (scaledTrainF_periodic (16 / (10 * (Q : ℝ)))) contDiff_trainF
          (contDiff_scaledTrainF (16 / (10 * (Q : ℝ)))) s
          ((idxArenaEquiv (prodIdx e₁ e₂)
            (prodRay (Projectivization.mk ℂ _ (famPacket_ne_zero hk hQ hL j))
              (Projectivization.mk ℂ _ (famDevice_ne_zero hk hQ hL hμ lod))), arrivalFibre),
            ((((1338 / 10000 : ℝ) : CircleFibre)), (0 : AddCircle (1 : ℝ))))) t N
      ∧ |(N : ℝ) * (2 * Real.pi / (16 / (Q : ℝ))) - r * ((τ : ℝ) * Q * k)|
          ≤ Q * movDevB r τ D W := by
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
  have hτr5 : (τ : ℝ) ≤ 5120 := by exact_mod_cast hτ
  have hτr : (τ : ℝ) ≤ 6144 := by linarith
  have hτ0r : (0 : ℝ) < τ := by exact_mod_cast hτ0
  have hD1r : (1 : ℝ) ≤ D := by exact_mod_cast hD1
  have hDk : (0 : ℝ) < D * k := by positivity
  have hWr : (1000 : ℝ) ≤ W := by exact_mod_cast hW
  have hDWr : (D : ℝ) ≤ W := by exact_mod_cast hDW
  have hWk : (1000 : ℝ) ≤ W * k := by nlinarith
  set T : ℝ := (τ : ℝ) * Q * k with hT
  have hT0 : 0 < T := by positivity
  -- the rest splitting and the profile
  have hΔ0 : (0 : ℝ) < 16 / (Q : ℝ) := by positivity
  have hΔQ : 16 / (Q : ℝ) * Q = 16 := by field_simp
  have hΔμ : 16 / (Q : ℝ) ≤ 1 / (10 ^ 12 * (k : ℝ) ^ 2) := by
    rw [div_le_div_iff₀ hQ0 (by positivity)]
    have : (k : ℝ) ^ 2 ≤ (k : ℝ) ^ 8 := pow_le_pow_right₀ hk1 (by norm_num)
    nlinarith
  have hΔ : 16 / (Q : ℝ) ≤ μd / (10 ^ 9 * k) := by
    have h1 : 1 / (10 ^ 12 * (k : ℝ) ^ 2) = 1 / (1000 * (k : ℝ)) / (10 ^ 9 * k) := by
      field_simp
      ring
    have h2 : 1 / (1000 * (k : ℝ)) / (10 ^ 9 * k) ≤ μd / (10 ^ 9 * k) :=
      div_le_div_of_nonneg_right hμlo (by positivity)
    linarith
  have hΔμ9 : 16 / (Q : ℝ) / μd ≤ 1 / 10 ^ 9 := by
    rw [div_le_iff₀ hμ]
    have : μd / (10 ^ 9 * k) ≤ μd / 10 ^ 9 :=
      div_le_div_of_nonneg_left hμ.le (by norm_num) (by nlinarith)
    have e : 1 / 10 ^ 9 * μd = μd / 10 ^ 9 := by ring
    linarith
  have hg0 : (0 : ℝ) < 16 / (10 * (Q : ℝ)) := by positivity
  have hgΔ : 16 / (10 * (Q : ℝ)) = 16 / (Q : ℝ) / 10 := by
    field_simp
  obtain ⟨hRlo, hRhi⟩ := hrate
  have hrΔl := mul_le_mul_of_nonneg_right hrl hΔ0.le
  have hrΔu := mul_le_mul_of_nonneg_right hru hΔ0.le
  have hR : 0 < latticeED 2 (μd + 16 / (Q : ℝ)) (kd)
      - latticeED 2 (μd) (kd) := by linarith
  have hd6 : 1 / (10 ^ 6 * (k : ℝ)) ≤ 1 / 10 ^ 6 :=
    div_le_div_of_nonneg_left (by norm_num) (by norm_num) (by nlinarith)
  have hR81 : latticeED 2 (μd + 16 / (Q : ℝ)) (kd)
      - latticeED 2 (μd) (kd) ≤ 81 / 100 * (16 / (Q : ℝ)) := by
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
  have hwd := abs_angleZD_window_le (L := L) (lod) (kd)
    hkd (famDevN k)
  -- the alignment
  obtain ⟨hAlo, hAhi⟩ := flatAlignD_mem (L := L) cliffordThree chartSpinor_fixed
    star_chartSpinor_dotProduct (J := 2) hμ
    (by linarith : μd ≤ μd + 16 / (Q : ℝ))
    (lod) (Nw := fun _ : Fin 3 => famDevN k) (fun _ => by unfold famDevN; positivity)
    (fun _ => famDevN_lt hk hQ hL)
  have hA99 : 99 / 100 ≤ flatAlignD (fun i : Fin 3 => pauli 0 ⊗ₖ pauli i)
      (pauli 2 ⊗ₖ (1 : Matrix (Fin 2) (Fin 2) ℂ)) L 2 (μd)
      (μd + 16 / (Q : ℝ)) chartSpinor (lod) (fun _ : Fin 3 => famDevN k) := by
    refine le_trans ?_ hAlo
    rw [add_sub_cancel_left]
    have h4 : 0 ≤ 16 / (Q : ℝ) / μd := by positivity
    nlinarith
  -- the relative velocity and the site
  have hcosval : ∀ (θ : ℝ) (i : Fin 3),
      Real.cos (θ - 2 * Real.pi * ((famMovSite L Q k cv i).val : ℝ) / L)
        = Real.cos (θ - 2 * Real.pi * ((((Q * k : ℕ) : ℤ) * cv i : ℤ) : ℝ) / L) :=
    fun θ i => cos_sub_intCast_val _ θ
  have hrel : ∀ (s : ℝ) (i : Fin 3),
      2 * Real.pi / L * groupVelD 2 (famMu k) (famMom k j) i * s
        - 2 * Real.pi / L * groupVelD 2 (μd) (kd) i * s
        - 2 * Real.pi * ((((Q * k : ℕ) : ℤ) * cv i : ℤ) : ℝ) / L
      = (groupVelD 2 (famMu k) (famMom k j) i - groupVelD 2 (μd) (kd) i
            - rv i) * (Real.pi / 32768 * (s / (Q * k)))
        + rv i * (Real.pi / 32768 * (s / (Q * k) - τ)) := fun s i => by
    have e1a : 2 * Real.pi * ((((Q * k : ℕ) : ℤ) * cv i : ℤ) : ℝ) / L
        = Real.pi / 32768 * (cv i : ℝ) := by
      rw [hLr]
      push_cast
      field_simp
      ring
    have e1 : 2 * Real.pi * ((((Q * k : ℕ) : ℤ) * cv i : ℤ) : ℝ) / L
        = rv i * (Real.pi / 32768 * τ) := by
      rw [e1a, ← hcv i]
      ring
    rw [e1]
    linear_combination (groupVelD 2 (famMu k) (famMom k j) i
      - groupVelD 2 (μd) (kd) i) * hxs' s
  have hsplit : ∀ (s : ℝ) (i : Fin 3),
      2 * Real.pi / L * groupVelD 2 (famMu k) (famMom k j) i * s
        - (2 * Real.pi / L * groupVelD 2 (μd) (kd) i * s
          + 2 * Real.pi * ((famMovSite L Q k cv i).val : ℝ) / L)
      = 2 * Real.pi / L * groupVelD 2 (famMu k) (famMom k j) i * s
        - 2 * Real.pi / L * groupVelD 2 (μd) (kd) i * s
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
        (pauli 2 ⊗ₖ (1 : Matrix (Fin 2) (Fin 2) ℂ)) L 2 (μd)
        (μd + 16 / (Q : ℝ)) chartSpinor (lod) (fun _ : Fin 3 => famDevN k)
      / (latticeED 2 (μd + 16 / (Q : ℝ)) (kd)
        - latticeED 2 (μd) (kd)) := by
    rw [le_div_iff₀ hR, hgΔ]
    have := mul_le_mul_of_nonneg_left hA99 hΔ0.le
    nlinarith
  have hAu : -2 * -(16 / (10 * (Q : ℝ)))
      * flatAlignD (fun i : Fin 3 => pauli 0 ⊗ₖ pauli i)
        (pauli 2 ⊗ₖ (1 : Matrix (Fin 2) (Fin 2) ℂ)) L 2 (μd)
        (μd + 16 / (Q : ℝ)) chartSpinor (lod) (fun _ : Fin 3 => famDevN k)
      / (latticeED 2 (μd + 16 / (Q : ℝ)) (kd)
        - latticeED 2 (μd) (kd)) ≤ 4 / 15 := by
    rw [div_le_iff₀ hR, hgΔ]
    have := mul_le_mul_of_nonneg_left hAhi hΔ0.le
    nlinarith
  have hA0' : 0 ≤ flatAlignD (fun i : Fin 3 => pauli 0 ⊗ₖ pauli i)
      (pauli 2 ⊗ₖ (1 : Matrix (Fin 2) (Fin 2) ℂ)) L 2 (μd)
      (μd + 16 / (Q : ℝ)) chartSpinor (lod) (fun _ : Fin 3 => famDevN k) :=
    le_trans (by norm_num) hA99
  have hkq1 : 1249 / 10000 ≤ - -(16 / (10 * (Q : ℝ))) / (latticeED 2 (μd + 16 / (Q : ℝ)) (kd)
        - latticeED 2 (μd) (kd)) := by
    rw [neg_neg, le_div_iff₀ hR, hgΔ]
    have := mul_le_mul_of_nonneg_right hd6 hΔ0.le
    nlinarith
  have hkq2 : - -(16 / (10 * (Q : ℝ))) / (latticeED 2 (μd + 16 / (Q : ℝ)) (kd)
        - latticeED 2 (μd) (kd)) ≤ 2 / 15 := by
    rw [neg_neg, div_le_iff₀ hR, hgΔ]
    nlinarith
  have hkq0 : 0 ≤ - -(16 / (10 * (Q : ℝ))) / (latticeED 2 (μd + 16 / (Q : ℝ)) (kd)
        - latticeED 2 (μd) (kd)) := le_trans (by norm_num) hkq1
  have hprof : ∀ c : ℝ, -1 ≤ c → c ≤ 1 →
      99 / 100 * (1 - c)
        ≤ lawProfile halfSqLaw (2 * flatAlignD (fun i : Fin 3 => pauli 0 ⊗ₖ pauli i)
      (pauli 2 ⊗ₖ (1 : Matrix (Fin 2) (Fin 2) ℂ)) L 2 (μd)
      (μd + 16 / (Q : ℝ)) chartSpinor (lod) (fun _ : Fin 3 => famDevN k)) c
      ∧ lawProfile halfSqLaw (2 * flatAlignD (fun i : Fin 3 => pauli 0 ⊗ₖ pauli i)
      (pauli 2 ⊗ₖ (1 : Matrix (Fin 2) (Fin 2) ℂ)) L 2 (μd)
      (μd + 16 / (Q : ℝ)) chartSpinor (lod) (fun _ : Fin 3 => famDevN k)) c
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
  obtain ⟨hPe1, hPe2⟩ := hprof (-1) (by norm_num) (by norm_num)
  have m3 := mul_le_mul hkq1 hPc1 (by norm_num) hkq0
  have m4 := mul_le_mul hkq2 hPc2 (le_trans (by norm_num) hPc1) (by norm_num)
  have m5 := mul_le_mul hkq1 hPd1 (by norm_num) hkq0
  have m6 := mul_le_mul hkq2 hPe2 (le_trans (by norm_num) hPe1) (by norm_num)
  have hδe0 : 0 ≤ 16 / (10 * (Q : ℝ)) * 1 * (2 * (2 / (10 ^ 6 * k)) + 1 / (10 ^ 9 * k))
      * (T - T / (D * k)) := by positivity
  have hδe : 16 / (10 * (Q : ℝ)) * 1 * (2 * (2 / (10 ^ 6 * k)) + 1 / (10 ^ 9 * k))
      * (T - T / (D * k)) ≤ 3278 / 100000 := by
    have e : 16 / (10 * (Q : ℝ)) * 1 * (2 * (2 / (10 ^ 6 * k)) + 1 / (10 ^ 9 * k)) * T
        = 16 / 10 * (4 / 10 ^ 6 + 1 / 10 ^ 9) * τ := by
      rw [hT]
      field_simp
      ring
    have h1 : 16 / (10 * (Q : ℝ)) * 1 * (2 * (2 / (10 ^ 6 * k)) + 1 / (10 ^ 9 * k))
          * (T - T / (D * k))
        ≤ 16 / (10 * (Q : ℝ)) * 1 * (2 * (2 / (10 ^ 6 * k)) + 1 / (10 ^ 9 * k)) * T :=
      mul_le_mul_of_nonneg_left (by linarith) (by positivity)
    linarith
  obtain ⟨N, hN, hb⟩ := torus_moving_clock_law_reading e₁ e₂ cliffordThree chartSpinor_fixed
    star_chartSpinor_dotProduct (J := 2) (μ := famMu k) (famMu_pos hk) (Jd := 2)
    (μ₀ := μd) (μ₁ := μd + 16 / (Q : ℝ)) hμ (by linarith) (G₁ := 0)
    Matrix.isHermitian_zero
    contDiff_halfSqLaw halfSqLaw_neg (K := 1) halfSqLaw_lipschitz
    (fun x hx => halfSqLaw_nonneg hx)
    trainF_periodic (scaledTrainF_periodic (16 / (10 * (Q : ℝ)))) contDiff_trainF
    (contDiff_scaledTrainF (16 / (10 * (Q : ℝ))))
    (fastLo Q j) (Nw := fun _ => famN k) (fun _ => by unfold famN; positivity)
    (fun _ => famN_lt hk hQ hL)
    (famMom k j) (wk := fun _ => ((famN k : ℕ) : ℝ) * (2 * Real.pi / L))
    (fun _ => by positivity) hwk (famPacket_ne_zero hk hQ hL j)
    (lod) (Nd := fun _ => famDevN k) (fun _ => by unfold famDevN; positivity)
    (fun _ => famDevN_lt hk hQ hL)
    (kd) (wd := fun _ => ((famDevN k : ℕ) : ℝ) * (2 * Real.pi / L))
    (fun _ => by positivity) hwd
    (wsum := 3 * (((famDevN k : ℕ) : ℝ) * (2 * Real.pi / L)))
    (fun m hm => by
      rw [Fin.sum_univ_three]
      linarith [hwd m hm 0, hwd m hm 1, hwd m hm 2])
    (famMovSite L Q k cv) hR
    (θ := arrivalFibre)
    (ψ := ((((1338 / 10000 : ℝ) : CircleFibre)), (0 : AddCircle (1 : ℝ))))
    trainF_lift_zero (scaledTrainF_lift_zero _)
    (by rw [scaledTrainF_deriv_lift_zero]; linarith)
    (w := fun _ => Real.pi / (20000 * k)) (δ' := fun _ => Real.pi / (60000 * k))
    (δd := fun _ => Real.pi / (120000 * k))
    (c := fun s i => 2 * Real.pi / L * groupVelD 2 (μd) (kd) i * s)
    (fun _ => by positivity) (fun _ => hγd) (fun _ => hδ'd) (fun _ => hγ)
    (fun _ => hw2) (fun _ => hwπ)
    (c₁ := 2 / 5) (d₁ := -19 / 20) (η := 1 / (10 ^ 9 * k)) (ε := 2 / (10 ^ 6 * k))
    (ta := T - T / (D * k)) (tb := T - T / (W * k)) (tc := T + T / (W * k))
    (by norm_num) (by norm_num) (by norm_num) (by positivity)
    (by
      have a1 := flatTailD_fam_le hk hQ hL (by positivity) htc7
      have a2 := flatTailD_famDev_le hk hQ hL (μ := μd) hμlo (by positivity) htc7
      have a3 := flatTailD_famDev_le hk hQ hL (μ := μd + 16 / (Q : ℝ))
        (by linarith) (by positivity) htc7
      have e : (2 : ℝ) / (10 ^ 6 * k) = 1 / (10 ^ 6 * k) + 1 / (10 ^ 6 * k) := by ring
      rw [e]
      linarith)
    hta0 (by linarith) (by
      have : 0 ≤ T / (W * k) := by positivity
      linarith)
    (by
      rw [add_sub_cancel_left]
      have hμ2 : 1 ≤ 10 ^ 6 * (k : ℝ) ^ 2 * μd ^ 2 := by
        have h1 : 1 ≤ 1000 * (k : ℝ) * μd := by
          have := mul_le_mul_of_nonneg_left hμlo (by positivity : (0 : ℝ) ≤ 1000 * k)
          have e : 1000 * (k : ℝ) * (1 / (1000 * k)) = 1 := by field_simp
          linarith
        nlinarith
      have h1 : 4 * 2 ^ 2 * (16 / (Q : ℝ)) / μd ^ 2
          ≤ 16 * (16 / (Q : ℝ)) * (10 ^ 6 * (k : ℝ) ^ 2) := by
        rw [div_le_iff₀ (pow_pos hμ 2)]
        calc 4 * 2 ^ 2 * (16 / (Q : ℝ)) = 16 * (16 / (Q : ℝ)) * 1 := by ring
          _ ≤ 16 * (16 / (Q : ℝ)) * (10 ^ 6 * (k : ℝ) ^ 2 * μd ^ 2) :=
              mul_le_mul_of_nonneg_left hμ2 (by positivity)
          _ = 16 * (16 / (Q : ℝ)) * (10 ^ 6 * (k : ℝ) ^ 2) * μd ^ 2 := by ring
      have hn : ((famDevN k : ℕ) : ℝ) = 10 ^ 20 * (k : ℝ) ^ 3 := by
        unfold famDevN
        push_cast
        ring
      have h2 : 4 * 2 ^ 2 * (16 / (Q : ℝ)) / μd ^ 2
            * (3 * (((famDevN k : ℕ) : ℝ) * (2 * Real.pi / L)))
          ≤ 16 * (16 / (Q : ℝ)) * (10 ^ 6 * (k : ℝ) ^ 2)
            * (3 * (10 ^ 20 * (k : ℝ) ^ 3 * (2 * Real.pi / L))) := by
        rw [hn]
        exact mul_le_mul h1 le_rfl (by positivity) (by positivity)
      have h3 := mul_le_mul hAhi h2 (by positivity) zero_le_one
      have h4 : 2 * (T - T / (D * k)) ≤ 2 * T := by linarith
      have h5 := mul_le_mul h4 h3 (mul_nonneg hA0' (by positivity)) (by positivity)
      refine h5.trans ?_
      have h6 : 2 * T * (1 * (16 * (16 / (Q : ℝ)) * (10 ^ 6 * (k : ℝ) ^ 2)
            * (3 * (10 ^ 20 * (k : ℝ) ^ 3 * (2 * Real.pi / L)))))
          = 2 * 16 * 16 * 10 ^ 6 * 3 * 10 ^ 20 * (τ : ℝ) * (2 * Real.pi / L * (k : ℝ) ^ 6) := by
        rw [hT]
        field_simp
      rw [h6, le_div_iff₀ (by positivity)]
      have h7 : 2 * Real.pi / L * (k : ℝ) ^ 6 * k ≤ 1 / 10 ^ 44 := by
        have : (k : ℝ) ^ 7 ≤ (k : ℝ) ^ 9 := pow_le_pow_right₀ hk1 (by norm_num)
        have e : 2 * Real.pi / L * (k : ℝ) ^ 6 * k = 2 * Real.pi / L * (k : ℝ) ^ 7 := by ring
        rw [e]
        nlinarith
      have h70 : 0 ≤ 2 * Real.pi / L * (k : ℝ) ^ 6 * k := by positivity
      have h9 := mul_le_mul hτr5 h7 h70 (by norm_num)
      nlinarith)
    (fun s _ _ i => by
      simp only [sub_self, Real.cos_zero]
      exact Real.cos_le_one _)
    (fun s hs0 hs i => by
      have hd := abs_groupVelD_levels_sub_le hμ
        (by linarith : μd ≤ μd + 16 / (Q : ℝ)) 2 (kd) i
      rw [abs_two, add_sub_cancel_left] at hd
      have hd' : |groupVelD 2 (μd + 16 / (Q : ℝ)) (kd) i
          - groupVelD 2 (μd) (kd) i| ≤ 4 / (10 ^ 9 * k) := by
        refine hd.trans ?_
        rw [div_le_iff₀ hμ]
        have : 4 / (10 ^ 9 * k) * μd = 4 * (μd / (10 ^ 9 * k)) := by ring
        linarith
      have hxs1 : 2 * Real.pi / (L : ℝ) * s ≤ 1 := by
        rw [hxs' s]
        have : s / ((Q : ℝ) * k) ≤ 7000 := by
          rw [div_le_iff₀ hQk]
          linarith
        nlinarith
      have hxs0 : 0 ≤ 2 * Real.pi / (L : ℝ) * s := mul_nonneg hx0.le hs0
      show Real.cos (Real.pi / (60000 * k) - Real.pi / (120000 * k))
        ≤ Real.cos (2 * Real.pi / L * groupVelD 2 (μd + 16 / (Q : ℝ)) (kd) i * s
          - 2 * Real.pi / L * groupVelD 2 (μd) (kd) i * s)
      rw [← Real.cos_abs (2 * Real.pi / L * groupVelD 2 (μd + 16 / (Q : ℝ))
          (kd) i * s - 2 * Real.pi / L * groupVelD 2 (μd) (kd) i * s)]
      refine Real.cos_le_cos_of_nonneg_of_le_pi (abs_nonneg _) (by
        have : 0 ≤ Real.pi / (120000 * k) := by positivity
        have : Real.pi / (60000 * k) ≤ Real.pi / 60000 :=
          div_le_div_of_nonneg_left hπ0.le (by norm_num) (by linarith)
        linarith) ?_
      rw [show 2 * Real.pi / L * groupVelD 2 (μd + 16 / (Q : ℝ)) (kd) i * s
            - 2 * Real.pi / L * groupVelD 2 (μd) (kd) i * s
          = 2 * Real.pi / L * s * (groupVelD 2 (μd + 16 / (Q : ℝ)) (kd) i
            - groupVelD 2 (μd) (kd) i) by ring, abs_mul, abs_of_nonneg hxs0]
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
      obtain ⟨h1, h2⟩ := fam_apart_bound hk1 (hrv i₀) (hcv i₀) hτ0r hτr
        hci hD1r hap hy0 hy
      show Real.cos (2 * Real.pi / L * groupVelD 2 (famMu k) (famMom k j) i₀ * s
          - (2 * Real.pi / L * groupVelD 2 (μd) (kd) i₀ * s
            + 2 * Real.pi * ((famMovSite L Q k cv i₀).val : ℝ) / L))
        < Real.cos (Real.pi / (20000 * k) + 2 * (Real.pi / (60000 * k)))
      rw [hsplit, hcosval, hrel s i₀, ← Real.cos_abs
        ((groupVelD 2 (famMu k) (famMom k j) i₀ - groupVelD 2 (μd) (kd) i₀
            - rv i₀) * (Real.pi / 32768 * (s / (Q * k)))
          + rv i₀ * (Real.pi / 32768 * (s / (Q * k) - τ)))]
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
      have h1 := fam_near_bound hk1 (hrv i) (hcv i) hτ0r hWr (hsn i) hy
      show Real.cos (Real.pi / (20000 * k) - 2 * (Real.pi / (60000 * k)))
        ≤ Real.cos (2 * Real.pi / L * groupVelD 2 (famMu k) (famMom k j) i * s
          - (2 * Real.pi / L * groupVelD 2 (μd) (kd) i * s
            + 2 * Real.pi * ((famMovSite L Q k cv i).val : ℝ) / L))
      rw [hsplit, hcosval, hrel s i, ← Real.cos_abs
        ((groupVelD 2 (famMu k) (famMom k j) i - groupVelD 2 (μd) (kd) i
            - rv i) * (Real.pi / 32768 * (s / (Q * k)))
          + rv i * (Real.pi / 32768 * (s / (Q * k) - τ)))]
      exact Real.cos_le_cos_of_nonneg_of_le_pi (abs_nonneg _) hwπ' h1)
    (by
      rw [scaledTrainF_deriv_lift_zero, abs_neg, abs_of_pos hg0]
      have e : 2 * 1 * (16 / (10 * (Q : ℝ))) * (2 / (10 ^ 6 * k))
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
      linarith [m3])
    (by
      rw [scaledTrainF_deriv_lift_zero, abs_neg, abs_of_pos hg0,
        rep_coe_of_mem_Ioc ⟨by norm_num, by norm_num⟩]
      linarith [m4])
    (by
      rw [scaledTrainF_deriv_lift_zero, abs_neg, abs_of_pos hg0,
        rep_coe_of_mem_Ioc ⟨by norm_num, by norm_num⟩]
      linarith [m5])
    (by
      rw [scaledTrainF_deriv_lift_zero, abs_neg, abs_of_pos hg0,
        rep_coe_of_mem_Ioc ⟨by norm_num, by norm_num⟩]
      linarith [m6])
    t ht1 ht2
  refine ⟨N, hN, ?_⟩
  rw [scaledTrainF_deriv_lift_zero, abs_neg, abs_of_pos hg0, mul_one] at hb
  -- from the swing count to the reading
  set R := latticeED 2 (μd + 16 / (Q : ℝ)) (kd)
    - latticeED 2 (μd) (kd) with hRdef
  set ta := T - T / (D * k) with hta
  have hTDe : T / (D * k) = τ * Q / D := by
    rw [hT]
    field_simp
  have hT6 : T / (10 ^ 6 * k) = τ * Q / 10 ^ 6 := by
    rw [hT]
    field_simp
  have hr1 : r ≤ R / (16 / (Q : ℝ)) := by rw [le_div_iff₀ hΔ0]; linarith
  have hr2 : R / (16 / (Q : ℝ)) ≤ r + 1 / (10 ^ 6 * k) := by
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
  have k2 : |R / (16 / (Q : ℝ)) * ta - r * T| ≤ r * (τ * Q / D) + τ * Q / 10 ^ 6 := by
    have e : T - ta = τ * Q / D := by rw [hta, hTDe]; ring
    have e' : r * T - r * ta = r * (τ * Q / D) := by rw [← e]; ring
    have e0 : 0 ≤ r * ((τ : ℝ) * Q / D) := mul_nonneg (by linarith) (by positivity)
    rw [abs_le]
    constructor <;> linarith
  have eX : (N : ℝ) * (2 * Real.pi / (16 / (Q : ℝ))) - r * T
      = ((N : ℝ) * (2 * Real.pi) - R * ta) / (16 / (Q : ℝ))
        + (R / (16 / (Q : ℝ)) * ta - r * T) := by
    field_simp
    ring
  rw [eX]
  refine (abs_add_le _ _).trans ?_
  have eB : (Q : ℝ) * movDevB r τ D W
      = Q * (2 * Real.pi * (6 * (16 / 10) * τ * (1 / D - 1 / W) + 7 / 2) / 16)
        + (r * (τ * Q / D) + τ * Q / 10 ^ 6) := by
    unfold movDevB
    field_simp
    ring
  rw [eB, ← hB1]
  linarith


set_option maxHeartbeats 8000000 in
/-- ★★★ **The same for the family's rate and meeting times up to `6144 Q k`.** A clock whose
levels' splitting is between `4/5` and `4/5 + 10⁻⁶/k` of the rest splitting, read through
`halfSqLaw` from the start `127/1000` of a turn, with the thresholds `1/3` and `−99/100`: at
every reading time within `T/(W k)` of `T = τ Q k`, `τ ≤ 6144`, the pointer has a tick count `N`
whose product with the rest tick is within `Q · movDevB r τ D W` of `r T`. -/
theorem torus_family_device_law_count_long {Q k τ D W : ℕ} (hk : 1 ≤ k) (hQ : 10 ^ 40 * k ^ 8 ≤ Q)
    (hL : L = 65536 * Q * k) (j : Fin 4) (e₁ : (Fin 3 → ZMod L) × (Fin 2 × Fin 2) ≃ Fin (a + 1))
    (e₂ : ((Fin 3 → ZMod L) × (Fin 2 × Fin 2)) × Fin 2 ≃ Fin (b + 1))
    {μd r : ℝ} (hμ : 0 < μd) (hμlo : 1 / (1000 * (k : ℝ)) ≤ μd) {kd : Fin 3 → ℝ}
    (lod : Fin 3 → ℤ) (hkd : ∀ l, kd l = 2 * Real.pi * ((lod l : ℤ) : ℝ) / L)
    (hrl : 4 / 5 ≤ r) (hru : r ≤ 4 / 5)
    (hrate : r * (16 / (Q : ℝ)) ≤ latticeED 2 (μd + 16 / (Q : ℝ)) kd - latticeED 2 μd kd
      ∧ latticeED 2 (μd + 16 / (Q : ℝ)) kd - latticeED 2 μd kd
        ≤ (r + 1 / (10 ^ 6 * k)) * (16 / (Q : ℝ)))
    (rv : Fin 3 → ℝ)
    (hrv : ∀ i, |groupVelD 2 (famMu k) (famMom k j) i - groupVelD 2 μd kd i - rv i|
      ≤ 151 / (10 ^ 7 * k))
    (cv : Fin 3 → ℤ)
    (hτ0 : 0 < τ) (hτ : τ ≤ 6144) (hcv : ∀ l, rv l * τ = (cv l : ℝ))
    (hsn : ∀ l, 60000 * (|(cv l : ℝ)| / W + 152 * τ / 10 ^ 7) ≤ 32768)
    (i₀ : Fin 3) (hci : |(cv i₀ : ℝ)| ≤ 30000) (hD1 : 1 ≤ D) (hDW : D ≤ W) (hW : 1000 ≤ W)
    (hap : 32768 < 12000 * (|(cv i₀ : ℝ)| / D - 151 * τ / 10 ^ 7)) {t : ℝ}
    (ht1 : (τ : ℝ) * Q * k - (τ : ℝ) * Q * k / (W * k) ≤ t)
    (ht2 : t ≤ (τ : ℝ) * Q * k + (τ : ℝ) * Q * k / (W * k)) :
    ∃ N : ℕ, IsTickCount {x : EchoSigma (a * (b + 1) + b) | x.2 ∈ readyArc 2}
        {x : EchoSigma (a * (b + 1) + b) | x.2 ∈ displayArc}
        (fun s => coincLawFlow e₁ e₂
          (latticeDiracHam (L := L) (fun i : Fin 3 => pauli 0 ⊗ₖ pauli i)
            (pauli 2 ⊗ₖ (1 : Matrix (Fin 2) (Fin 2) ℂ)) 2 (famMu k))
          (deviceHamD (L := L) (fun i : Fin 3 => pauli 0 ⊗ₖ pauli i)
            (pauli 2 ⊗ₖ (1 : Matrix (Fin 2) (Fin 2) ℂ)) 2 μd (μd + 16 / (Q : ℝ))) 0
          (gateOp (Prod.fst : (Fin 3 → ZMod L) × (Fin 2 × Fin 2) → Fin 3 → ZMod L)
            (shiftedDeviceSiteD (S := Fin 2 × Fin 2) (famMovSite L Q k cv))
            (fun k' k'' => ¬ torusNear L (fun _ => Real.pi / (20000 * k)) k' k'')
            (levelSwap ((Fin 3 → ZMod L) × (Fin 2 × Fin 2))))
          contDiff_halfSqLaw
          trainF_periodic (scaledTrainF_periodic (16 / (10 * (Q : ℝ)))) contDiff_trainF
          (contDiff_scaledTrainF (16 / (10 * (Q : ℝ)))) s
          ((idxArenaEquiv (prodIdx e₁ e₂)
            (prodRay (Projectivization.mk ℂ _ (famPacket_ne_zero hk hQ hL j))
              (Projectivization.mk ℂ _ (famDevice_ne_zero hk hQ hL hμ lod))), arrivalFibre),
            ((((127 / 1000 : ℝ) : CircleFibre)), (0 : AddCircle (1 : ℝ))))) t N
      ∧ |(N : ℝ) * (2 * Real.pi / (16 / (Q : ℝ))) - r * ((τ : ℝ) * Q * k)|
          ≤ Q * movDevB r τ D W := by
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
  have hτr5 : (τ : ℝ) ≤ 6144 := by exact_mod_cast hτ
  have hτr : (τ : ℝ) ≤ 6144 := hτr5
  have hτ0r : (0 : ℝ) < τ := by exact_mod_cast hτ0
  have hD1r : (1 : ℝ) ≤ D := by exact_mod_cast hD1
  have hDk : (0 : ℝ) < D * k := by positivity
  have hWr : (1000 : ℝ) ≤ W := by exact_mod_cast hW
  have hDWr : (D : ℝ) ≤ W := by exact_mod_cast hDW
  have hWk : (1000 : ℝ) ≤ W * k := by nlinarith
  set T : ℝ := (τ : ℝ) * Q * k with hT
  have hT0 : 0 < T := by positivity
  -- the rest splitting and the profile
  have hΔ0 : (0 : ℝ) < 16 / (Q : ℝ) := by positivity
  have hΔQ : 16 / (Q : ℝ) * Q = 16 := by field_simp
  have hΔμ : 16 / (Q : ℝ) ≤ 1 / (10 ^ 12 * (k : ℝ) ^ 2) := by
    rw [div_le_div_iff₀ hQ0 (by positivity)]
    have : (k : ℝ) ^ 2 ≤ (k : ℝ) ^ 8 := pow_le_pow_right₀ hk1 (by norm_num)
    nlinarith
  have hΔ : 16 / (Q : ℝ) ≤ μd / (10 ^ 9 * k) := by
    have h1 : 1 / (10 ^ 12 * (k : ℝ) ^ 2) = 1 / (1000 * (k : ℝ)) / (10 ^ 9 * k) := by
      field_simp
      ring
    have h2 : 1 / (1000 * (k : ℝ)) / (10 ^ 9 * k) ≤ μd / (10 ^ 9 * k) :=
      div_le_div_of_nonneg_right hμlo (by positivity)
    linarith
  have hΔμ9 : 16 / (Q : ℝ) / μd ≤ 1 / 10 ^ 9 := by
    rw [div_le_iff₀ hμ]
    have : μd / (10 ^ 9 * k) ≤ μd / 10 ^ 9 :=
      div_le_div_of_nonneg_left hμ.le (by norm_num) (by nlinarith)
    have e : 1 / 10 ^ 9 * μd = μd / 10 ^ 9 := by ring
    linarith
  have hg0 : (0 : ℝ) < 16 / (10 * (Q : ℝ)) := by positivity
  have hgΔ : 16 / (10 * (Q : ℝ)) = 16 / (Q : ℝ) / 10 := by
    field_simp
  obtain ⟨hRlo, hRhi⟩ := hrate
  have hrΔl := mul_le_mul_of_nonneg_right hrl hΔ0.le
  have hrΔu := mul_le_mul_of_nonneg_right hru hΔ0.le
  have hR : 0 < latticeED 2 (μd + 16 / (Q : ℝ)) (kd)
      - latticeED 2 (μd) (kd) := by linarith
  have hd6 : 1 / (10 ^ 6 * (k : ℝ)) ≤ 1 / 10 ^ 6 :=
    div_le_div_of_nonneg_left (by norm_num) (by norm_num) (by nlinarith)
  have hR81 : latticeED 2 (μd + 16 / (Q : ℝ)) (kd)
      - latticeED 2 (μd) (kd) ≤ 81 / 100 * (16 / (Q : ℝ)) := by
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
  have hwd := abs_angleZD_window_le (L := L) (lod) (kd)
    hkd (famDevN k)
  -- the alignment
  obtain ⟨hAlo, hAhi⟩ := flatAlignD_mem (L := L) cliffordThree chartSpinor_fixed
    star_chartSpinor_dotProduct (J := 2) hμ
    (by linarith : μd ≤ μd + 16 / (Q : ℝ))
    (lod) (Nw := fun _ : Fin 3 => famDevN k) (fun _ => by unfold famDevN; positivity)
    (fun _ => famDevN_lt hk hQ hL)
  have hA99 : 99 / 100 ≤ flatAlignD (fun i : Fin 3 => pauli 0 ⊗ₖ pauli i)
      (pauli 2 ⊗ₖ (1 : Matrix (Fin 2) (Fin 2) ℂ)) L 2 (μd)
      (μd + 16 / (Q : ℝ)) chartSpinor (lod) (fun _ : Fin 3 => famDevN k) := by
    refine le_trans ?_ hAlo
    rw [add_sub_cancel_left]
    have h4 : 0 ≤ 16 / (Q : ℝ) / μd := by positivity
    nlinarith
  -- the relative velocity and the site
  have hcosval : ∀ (θ : ℝ) (i : Fin 3),
      Real.cos (θ - 2 * Real.pi * ((famMovSite L Q k cv i).val : ℝ) / L)
        = Real.cos (θ - 2 * Real.pi * ((((Q * k : ℕ) : ℤ) * cv i : ℤ) : ℝ) / L) :=
    fun θ i => cos_sub_intCast_val _ θ
  have hrel : ∀ (s : ℝ) (i : Fin 3),
      2 * Real.pi / L * groupVelD 2 (famMu k) (famMom k j) i * s
        - 2 * Real.pi / L * groupVelD 2 (μd) (kd) i * s
        - 2 * Real.pi * ((((Q * k : ℕ) : ℤ) * cv i : ℤ) : ℝ) / L
      = (groupVelD 2 (famMu k) (famMom k j) i - groupVelD 2 (μd) (kd) i
            - rv i) * (Real.pi / 32768 * (s / (Q * k)))
        + rv i * (Real.pi / 32768 * (s / (Q * k) - τ)) := fun s i => by
    have e1a : 2 * Real.pi * ((((Q * k : ℕ) : ℤ) * cv i : ℤ) : ℝ) / L
        = Real.pi / 32768 * (cv i : ℝ) := by
      rw [hLr]
      push_cast
      field_simp
      ring
    have e1 : 2 * Real.pi * ((((Q * k : ℕ) : ℤ) * cv i : ℤ) : ℝ) / L
        = rv i * (Real.pi / 32768 * τ) := by
      rw [e1a, ← hcv i]
      ring
    rw [e1]
    linear_combination (groupVelD 2 (famMu k) (famMom k j) i
      - groupVelD 2 (μd) (kd) i) * hxs' s
  have hsplit : ∀ (s : ℝ) (i : Fin 3),
      2 * Real.pi / L * groupVelD 2 (famMu k) (famMom k j) i * s
        - (2 * Real.pi / L * groupVelD 2 (μd) (kd) i * s
          + 2 * Real.pi * ((famMovSite L Q k cv i).val : ℝ) / L)
      = 2 * Real.pi / L * groupVelD 2 (famMu k) (famMom k j) i * s
        - 2 * Real.pi / L * groupVelD 2 (μd) (kd) i * s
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
        (pauli 2 ⊗ₖ (1 : Matrix (Fin 2) (Fin 2) ℂ)) L 2 (μd)
        (μd + 16 / (Q : ℝ)) chartSpinor (lod) (fun _ : Fin 3 => famDevN k)
      / (latticeED 2 (μd + 16 / (Q : ℝ)) (kd)
        - latticeED 2 (μd) (kd)) := by
    rw [le_div_iff₀ hR, hgΔ]
    have := mul_le_mul_of_nonneg_left hA99 hΔ0.le
    nlinarith
  have hAu : -2 * -(16 / (10 * (Q : ℝ)))
      * flatAlignD (fun i : Fin 3 => pauli 0 ⊗ₖ pauli i)
        (pauli 2 ⊗ₖ (1 : Matrix (Fin 2) (Fin 2) ℂ)) L 2 (μd)
        (μd + 16 / (Q : ℝ)) chartSpinor (lod) (fun _ : Fin 3 => famDevN k)
      / (latticeED 2 (μd + 16 / (Q : ℝ)) (kd)
        - latticeED 2 (μd) (kd)) ≤ 4 / 15 := by
    rw [div_le_iff₀ hR, hgΔ]
    have := mul_le_mul_of_nonneg_left hAhi hΔ0.le
    nlinarith
  have hA0' : 0 ≤ flatAlignD (fun i : Fin 3 => pauli 0 ⊗ₖ pauli i)
      (pauli 2 ⊗ₖ (1 : Matrix (Fin 2) (Fin 2) ℂ)) L 2 (μd)
      (μd + 16 / (Q : ℝ)) chartSpinor (lod) (fun _ : Fin 3 => famDevN k) :=
    le_trans (by norm_num) hA99
  have hkq1 : 1249 / 10000 ≤ - -(16 / (10 * (Q : ℝ))) / (latticeED 2 (μd + 16 / (Q : ℝ)) (kd)
        - latticeED 2 (μd) (kd)) := by
    rw [neg_neg, le_div_iff₀ hR, hgΔ]
    have := mul_le_mul_of_nonneg_right hd6 hΔ0.le
    nlinarith
  have hkq2 : - -(16 / (10 * (Q : ℝ))) / (latticeED 2 (μd + 16 / (Q : ℝ)) (kd)
        - latticeED 2 (μd) (kd)) ≤ 1 / 8 := by
    rw [neg_neg, div_le_iff₀ hR, hgΔ]
    nlinarith
  have hkq0 : 0 ≤ - -(16 / (10 * (Q : ℝ))) / (latticeED 2 (μd + 16 / (Q : ℝ)) (kd)
        - latticeED 2 (μd) (kd)) := le_trans (by norm_num) hkq1
  have hprof : ∀ c : ℝ, -1 ≤ c → c ≤ 1 →
      99 / 100 * (1 - c)
        ≤ lawProfile halfSqLaw (2 * flatAlignD (fun i : Fin 3 => pauli 0 ⊗ₖ pauli i)
      (pauli 2 ⊗ₖ (1 : Matrix (Fin 2) (Fin 2) ℂ)) L 2 (μd)
      (μd + 16 / (Q : ℝ)) chartSpinor (lod) (fun _ : Fin 3 => famDevN k)) c
      ∧ lawProfile halfSqLaw (2 * flatAlignD (fun i : Fin 3 => pauli 0 ⊗ₖ pauli i)
      (pauli 2 ⊗ₖ (1 : Matrix (Fin 2) (Fin 2) ℂ)) L 2 (μd)
      (μd + 16 / (Q : ℝ)) chartSpinor (lod) (fun _ : Fin 3 => famDevN k)) c
        ≤ 2 * (1 - c) := fun c h1 h2 => by
    rw [lawProfile_halfSqLaw]
    obtain ⟨hlo, hhi⟩ := lawProfile_sqLaw_bounds hA0' hAhi h1 h2
    have hc0 : 0 ≤ 1 - c := by linarith
    constructor
    · exact (mul_le_mul_of_nonneg_right hA99 hc0).trans hlo
    · refine hhi.trans ?_
      nlinarith [mul_le_mul_of_nonneg_right hAhi hc0]
  obtain ⟨hPc1, hPc2⟩ := hprof (1 / 3) (by norm_num) (by norm_num)
  obtain ⟨hPd1, -⟩ := hprof (-99 / 100) (by norm_num) (by norm_num)
  obtain ⟨hPe1, hPe2⟩ := hprof (-1) (by norm_num) (by norm_num)
  have m3 := mul_le_mul hkq1 hPc1 (by norm_num) hkq0
  have m4 := mul_le_mul hkq2 hPc2 (le_trans (by norm_num) hPc1) (by norm_num)
  have m5 := mul_le_mul hkq1 hPd1 (by norm_num) hkq0
  have m6 := mul_le_mul hkq2 hPe2 (le_trans (by norm_num) hPe1) (by norm_num)
  have hδe0 : 0 ≤ 16 / (10 * (Q : ℝ)) * 1 * (2 * (2 / (10 ^ 6 * k)) + 1 / (10 ^ 9 * k))
      * (T - T / (D * k)) := by positivity
  have hδe : 16 / (10 * (Q : ℝ)) * 1 * (2 * (2 / (10 ^ 6 * k)) + 1 / (10 ^ 9 * k))
      * (T - T / (D * k)) ≤ 3934 / 100000 := by
    have e : 16 / (10 * (Q : ℝ)) * 1 * (2 * (2 / (10 ^ 6 * k)) + 1 / (10 ^ 9 * k)) * T
        = 16 / 10 * (4 / 10 ^ 6 + 1 / 10 ^ 9) * τ := by
      rw [hT]
      field_simp
      ring
    have h1 : 16 / (10 * (Q : ℝ)) * 1 * (2 * (2 / (10 ^ 6 * k)) + 1 / (10 ^ 9 * k))
          * (T - T / (D * k))
        ≤ 16 / (10 * (Q : ℝ)) * 1 * (2 * (2 / (10 ^ 6 * k)) + 1 / (10 ^ 9 * k)) * T :=
      mul_le_mul_of_nonneg_left (by linarith) (by positivity)
    linarith
  obtain ⟨N, hN, hb⟩ := torus_moving_clock_law_reading e₁ e₂ cliffordThree chartSpinor_fixed
    star_chartSpinor_dotProduct (J := 2) (μ := famMu k) (famMu_pos hk) (Jd := 2)
    (μ₀ := μd) (μ₁ := μd + 16 / (Q : ℝ)) hμ (by linarith) (G₁ := 0)
    Matrix.isHermitian_zero
    contDiff_halfSqLaw halfSqLaw_neg (K := 1) halfSqLaw_lipschitz
    (fun x hx => halfSqLaw_nonneg hx)
    trainF_periodic (scaledTrainF_periodic (16 / (10 * (Q : ℝ)))) contDiff_trainF
    (contDiff_scaledTrainF (16 / (10 * (Q : ℝ))))
    (fastLo Q j) (Nw := fun _ => famN k) (fun _ => by unfold famN; positivity)
    (fun _ => famN_lt hk hQ hL)
    (famMom k j) (wk := fun _ => ((famN k : ℕ) : ℝ) * (2 * Real.pi / L))
    (fun _ => by positivity) hwk (famPacket_ne_zero hk hQ hL j)
    (lod) (Nd := fun _ => famDevN k) (fun _ => by unfold famDevN; positivity)
    (fun _ => famDevN_lt hk hQ hL)
    (kd) (wd := fun _ => ((famDevN k : ℕ) : ℝ) * (2 * Real.pi / L))
    (fun _ => by positivity) hwd
    (wsum := 3 * (((famDevN k : ℕ) : ℝ) * (2 * Real.pi / L)))
    (fun m hm => by
      rw [Fin.sum_univ_three]
      linarith [hwd m hm 0, hwd m hm 1, hwd m hm 2])
    (famMovSite L Q k cv) hR
    (θ := arrivalFibre)
    (ψ := ((((127 / 1000 : ℝ) : CircleFibre)), (0 : AddCircle (1 : ℝ))))
    trainF_lift_zero (scaledTrainF_lift_zero _)
    (by rw [scaledTrainF_deriv_lift_zero]; linarith)
    (w := fun _ => Real.pi / (20000 * k)) (δ' := fun _ => Real.pi / (60000 * k))
    (δd := fun _ => Real.pi / (120000 * k))
    (c := fun s i => 2 * Real.pi / L * groupVelD 2 (μd) (kd) i * s)
    (fun _ => by positivity) (fun _ => hγd) (fun _ => hδ'd) (fun _ => hγ)
    (fun _ => hw2) (fun _ => hwπ)
    (c₁ := 1 / 3) (d₁ := -99 / 100) (η := 1 / (10 ^ 9 * k)) (ε := 2 / (10 ^ 6 * k))
    (ta := T - T / (D * k)) (tb := T - T / (W * k)) (tc := T + T / (W * k))
    (by norm_num) (by norm_num) (by norm_num) (by positivity)
    (by
      have a1 := flatTailD_fam_le hk hQ hL (by positivity) htc7
      have a2 := flatTailD_famDev_le hk hQ hL (μ := μd) hμlo (by positivity) htc7
      have a3 := flatTailD_famDev_le hk hQ hL (μ := μd + 16 / (Q : ℝ))
        (by linarith) (by positivity) htc7
      have e : (2 : ℝ) / (10 ^ 6 * k) = 1 / (10 ^ 6 * k) + 1 / (10 ^ 6 * k) := by ring
      rw [e]
      linarith)
    hta0 (by linarith) (by
      have : 0 ≤ T / (W * k) := by positivity
      linarith)
    (by
      rw [add_sub_cancel_left]
      have hμ2 : 1 ≤ 10 ^ 6 * (k : ℝ) ^ 2 * μd ^ 2 := by
        have h1 : 1 ≤ 1000 * (k : ℝ) * μd := by
          have := mul_le_mul_of_nonneg_left hμlo (by positivity : (0 : ℝ) ≤ 1000 * k)
          have e : 1000 * (k : ℝ) * (1 / (1000 * k)) = 1 := by field_simp
          linarith
        nlinarith
      have h1 : 4 * 2 ^ 2 * (16 / (Q : ℝ)) / μd ^ 2
          ≤ 16 * (16 / (Q : ℝ)) * (10 ^ 6 * (k : ℝ) ^ 2) := by
        rw [div_le_iff₀ (pow_pos hμ 2)]
        calc 4 * 2 ^ 2 * (16 / (Q : ℝ)) = 16 * (16 / (Q : ℝ)) * 1 := by ring
          _ ≤ 16 * (16 / (Q : ℝ)) * (10 ^ 6 * (k : ℝ) ^ 2 * μd ^ 2) :=
              mul_le_mul_of_nonneg_left hμ2 (by positivity)
          _ = 16 * (16 / (Q : ℝ)) * (10 ^ 6 * (k : ℝ) ^ 2) * μd ^ 2 := by ring
      have hn : ((famDevN k : ℕ) : ℝ) = 10 ^ 20 * (k : ℝ) ^ 3 := by
        unfold famDevN
        push_cast
        ring
      have h2 : 4 * 2 ^ 2 * (16 / (Q : ℝ)) / μd ^ 2
            * (3 * (((famDevN k : ℕ) : ℝ) * (2 * Real.pi / L)))
          ≤ 16 * (16 / (Q : ℝ)) * (10 ^ 6 * (k : ℝ) ^ 2)
            * (3 * (10 ^ 20 * (k : ℝ) ^ 3 * (2 * Real.pi / L))) := by
        rw [hn]
        exact mul_le_mul h1 le_rfl (by positivity) (by positivity)
      have h3 := mul_le_mul hAhi h2 (by positivity) zero_le_one
      have h4 : 2 * (T - T / (D * k)) ≤ 2 * T := by linarith
      have h5 := mul_le_mul h4 h3 (mul_nonneg hA0' (by positivity)) (by positivity)
      refine h5.trans ?_
      have h6 : 2 * T * (1 * (16 * (16 / (Q : ℝ)) * (10 ^ 6 * (k : ℝ) ^ 2)
            * (3 * (10 ^ 20 * (k : ℝ) ^ 3 * (2 * Real.pi / L)))))
          = 2 * 16 * 16 * 10 ^ 6 * 3 * 10 ^ 20 * (τ : ℝ) * (2 * Real.pi / L * (k : ℝ) ^ 6) := by
        rw [hT]
        field_simp
      rw [h6, le_div_iff₀ (by positivity)]
      have h7 : 2 * Real.pi / L * (k : ℝ) ^ 6 * k ≤ 1 / 10 ^ 44 := by
        have : (k : ℝ) ^ 7 ≤ (k : ℝ) ^ 9 := pow_le_pow_right₀ hk1 (by norm_num)
        have e : 2 * Real.pi / L * (k : ℝ) ^ 6 * k = 2 * Real.pi / L * (k : ℝ) ^ 7 := by ring
        rw [e]
        nlinarith
      have h70 : 0 ≤ 2 * Real.pi / L * (k : ℝ) ^ 6 * k := by positivity
      have h9 := mul_le_mul hτr5 h7 h70 (by norm_num)
      nlinarith)
    (fun s _ _ i => by
      simp only [sub_self, Real.cos_zero]
      exact Real.cos_le_one _)
    (fun s hs0 hs i => by
      have hd := abs_groupVelD_levels_sub_le hμ
        (by linarith : μd ≤ μd + 16 / (Q : ℝ)) 2 (kd) i
      rw [abs_two, add_sub_cancel_left] at hd
      have hd' : |groupVelD 2 (μd + 16 / (Q : ℝ)) (kd) i
          - groupVelD 2 (μd) (kd) i| ≤ 4 / (10 ^ 9 * k) := by
        refine hd.trans ?_
        rw [div_le_iff₀ hμ]
        have : 4 / (10 ^ 9 * k) * μd = 4 * (μd / (10 ^ 9 * k)) := by ring
        linarith
      have hxs1 : 2 * Real.pi / (L : ℝ) * s ≤ 1 := by
        rw [hxs' s]
        have : s / ((Q : ℝ) * k) ≤ 7000 := by
          rw [div_le_iff₀ hQk]
          linarith
        nlinarith
      have hxs0 : 0 ≤ 2 * Real.pi / (L : ℝ) * s := mul_nonneg hx0.le hs0
      show Real.cos (Real.pi / (60000 * k) - Real.pi / (120000 * k))
        ≤ Real.cos (2 * Real.pi / L * groupVelD 2 (μd + 16 / (Q : ℝ)) (kd) i * s
          - 2 * Real.pi / L * groupVelD 2 (μd) (kd) i * s)
      rw [← Real.cos_abs (2 * Real.pi / L * groupVelD 2 (μd + 16 / (Q : ℝ))
          (kd) i * s - 2 * Real.pi / L * groupVelD 2 (μd) (kd) i * s)]
      refine Real.cos_le_cos_of_nonneg_of_le_pi (abs_nonneg _) (by
        have : 0 ≤ Real.pi / (120000 * k) := by positivity
        have : Real.pi / (60000 * k) ≤ Real.pi / 60000 :=
          div_le_div_of_nonneg_left hπ0.le (by norm_num) (by linarith)
        linarith) ?_
      rw [show 2 * Real.pi / L * groupVelD 2 (μd + 16 / (Q : ℝ)) (kd) i * s
            - 2 * Real.pi / L * groupVelD 2 (μd) (kd) i * s
          = 2 * Real.pi / L * s * (groupVelD 2 (μd + 16 / (Q : ℝ)) (kd) i
            - groupVelD 2 (μd) (kd) i) by ring, abs_mul, abs_of_nonneg hxs0]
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
      obtain ⟨h1, h2⟩ := fam_apart_bound hk1 (hrv i₀) (hcv i₀) hτ0r hτr
        hci hD1r hap hy0 hy
      show Real.cos (2 * Real.pi / L * groupVelD 2 (famMu k) (famMom k j) i₀ * s
          - (2 * Real.pi / L * groupVelD 2 (μd) (kd) i₀ * s
            + 2 * Real.pi * ((famMovSite L Q k cv i₀).val : ℝ) / L))
        < Real.cos (Real.pi / (20000 * k) + 2 * (Real.pi / (60000 * k)))
      rw [hsplit, hcosval, hrel s i₀, ← Real.cos_abs
        ((groupVelD 2 (famMu k) (famMom k j) i₀ - groupVelD 2 (μd) (kd) i₀
            - rv i₀) * (Real.pi / 32768 * (s / (Q * k)))
          + rv i₀ * (Real.pi / 32768 * (s / (Q * k) - τ)))]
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
      have h1 := fam_near_bound hk1 (hrv i) (hcv i) hτ0r hWr (hsn i) hy
      show Real.cos (Real.pi / (20000 * k) - 2 * (Real.pi / (60000 * k)))
        ≤ Real.cos (2 * Real.pi / L * groupVelD 2 (famMu k) (famMom k j) i * s
          - (2 * Real.pi / L * groupVelD 2 (μd) (kd) i * s
            + 2 * Real.pi * ((famMovSite L Q k cv i).val : ℝ) / L))
      rw [hsplit, hcosval, hrel s i, ← Real.cos_abs
        ((groupVelD 2 (famMu k) (famMom k j) i - groupVelD 2 (μd) (kd) i
            - rv i) * (Real.pi / 32768 * (s / (Q * k)))
          + rv i * (Real.pi / 32768 * (s / (Q * k) - τ)))]
      exact Real.cos_le_cos_of_nonneg_of_le_pi (abs_nonneg _) hwπ' h1)
    (by
      rw [scaledTrainF_deriv_lift_zero, abs_neg, abs_of_pos hg0]
      have e : 2 * 1 * (16 / (10 * (Q : ℝ))) * (2 / (10 ^ 6 * k))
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
      linarith [m3])
    (by
      rw [scaledTrainF_deriv_lift_zero, abs_neg, abs_of_pos hg0,
        rep_coe_of_mem_Ioc ⟨by norm_num, by norm_num⟩]
      linarith [m4])
    (by
      rw [scaledTrainF_deriv_lift_zero, abs_neg, abs_of_pos hg0,
        rep_coe_of_mem_Ioc ⟨by norm_num, by norm_num⟩]
      linarith [m5])
    (by
      rw [scaledTrainF_deriv_lift_zero, abs_neg, abs_of_pos hg0,
        rep_coe_of_mem_Ioc ⟨by norm_num, by norm_num⟩]
      linarith [m6])
    t ht1 ht2
  refine ⟨N, hN, ?_⟩
  rw [scaledTrainF_deriv_lift_zero, abs_neg, abs_of_pos hg0, mul_one] at hb
  -- from the swing count to the reading
  set R := latticeED 2 (μd + 16 / (Q : ℝ)) (kd)
    - latticeED 2 (μd) (kd) with hRdef
  set ta := T - T / (D * k) with hta
  have hTDe : T / (D * k) = τ * Q / D := by
    rw [hT]
    field_simp
  have hT6 : T / (10 ^ 6 * k) = τ * Q / 10 ^ 6 := by
    rw [hT]
    field_simp
  have hr1 : r ≤ R / (16 / (Q : ℝ)) := by rw [le_div_iff₀ hΔ0]; linarith
  have hr2 : R / (16 / (Q : ℝ)) ≤ r + 1 / (10 ^ 6 * k) := by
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
  have k2 : |R / (16 / (Q : ℝ)) * ta - r * T| ≤ r * (τ * Q / D) + τ * Q / 10 ^ 6 := by
    have e : T - ta = τ * Q / D := by rw [hta, hTDe]; ring
    have e' : r * T - r * ta = r * (τ * Q / D) := by rw [← e]; ring
    have e0 : 0 ≤ r * ((τ : ℝ) * Q / D) := mul_nonneg (by linarith) (by positivity)
    rw [abs_le]
    constructor <;> linarith
  have eX : (N : ℝ) * (2 * Real.pi / (16 / (Q : ℝ))) - r * T
      = ((N : ℝ) * (2 * Real.pi) - R * ta) / (16 / (Q : ℝ))
        + (R / (16 / (Q : ℝ)) * ta - r * T) := by
    field_simp
    ring
  rw [eX]
  refine (abs_add_le _ _).trans ?_
  have eB : (Q : ℝ) * movDevB r τ D W
      = Q * (2 * Real.pi * (6 * (16 / 10) * τ * (1 / D - 1 / W) + 7 / 2) / 16)
        + (r * (τ * Q / D) + τ * Q / 10 ^ 6) := by
    unfold movDevB
    field_simp
    ring
  rw [eB, ← hB1]
  linarith


end Count

end CSD.RecordLayer

end
