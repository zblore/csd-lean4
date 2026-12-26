/-
Copyright (c) 2026 Zayn Blore. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zayn Blore
-/
module

public import CsdLean4.RecordLayer.RadarReceptionOneRun
public import CsdLean4.RecordLayer.FamilyDeviceCount
public import CsdLean4.RecordLayer.UnifiedTorusFamilyTwoGroups
public import CsdLean4.RecordLayer.TwoArchitectures

/-!
# A radar observer that moves: the moving group reads the event by reception and by radar

**Category:** 7-SigmaLayer (the record layer). BACKLOG #447, RS10, tasks 1, 3 and 9, owed item
(b) of block (24). No new assumption: the six-pointer arena of UA-18.

`torus_reception_and_radar_one_run` (UD-449) has a radar clock at rest. Here the radar clock
is a clock of the moving group, at `3/5` of the lattice's speed. It starts where the second
event's first messenger is prepared; that messenger leaves it at the flow time `0` and reaches
the event; the messenger of reversed momentum that crosses the event meets the moving clock at
the flow time `1200 Q k`, when the clock has counted `960 Q k` of its own time. In the group's
frame the clock stands `1920 Q k` from the event, its corrected reading at the emission is
`1152 Q k` and at the return `4992 Q k`, and the event's time is `3072 Q k`.

* ★★ `torus_family_device_return_count` — a moving clock of the family met by the returning
  messenger, from the flow; `radarRelV`, `radar_rel_le`, `movDevB_radar_le`;
* `devGate_isHermitian`, `movLaterGate`, `movFifthLaterGate`, `movRadarStart`, `movRadarGate`,
  `movingRadarRun`;
* ★★★ `torus_moving_radar_one_run` — **in one flow line: the moving group's five clocks read
  the second event by reception (within `52 Q`), and a sixth moving clock reads it by radar
  (its return reading within `16 Q` of `4992 Q k`); every point that fits the five receptions
  has its time within `328 Q` of the radar time and its distance from the radar clock within
  `952 Q` of the radar distance.**

## Exact scope

* **The emission is the start of the flow**, as in UD-449: the radar clock's corrected reading
  there is its offset `1152 Q k`, a supplied number (`3/4` of its coordinate along the motion),
  and no record of the emission is written. The returning messenger is a separate carrier
  prepared so that it crosses the event.
* **The comparison is `reception_and_radar_charts_agree`** (UD-441), now with readings from
  one flow.
* Twelve carriers, each on its own copy of the lattice index; the fibre where the six profiles
  vanish and product starts, a null set; each count read in its own window; one radar
  observer, moving along the first axis; flow times (UA-7).

References: `specs/future-work.md` (records to spacetime); `specs/BACKLOG.md` #447, #444;
`specs/unified-record-spacetime-plan.md` (UA-18, UD-334, UD-344, UD-426, UD-441, UD-449,
UD-456); `RecordLayer/FamilyDeviceCount.lean` (`torus_family_device_count`);
`RecordLayer/RadarReceptionOneRun.lean` (`backPacket_ne_zero`, `sixPair_tickCounts`);
`RecordLayer/UnifiedTorusFamilySecondEvent.lean` (`torus_moving_family_second_event`);
`RecordLayer/TwoArchitectures.lean` (`reception_and_radar_charts_agree`);
`RecordLayer/UnifiedTorusBackFamily.lean` (`backMom`, `groupVelD_backMom`).
-/

@[expose] public section

noncomputable section

open CSD.CV CSD.LF4 Projectivization Matrix.UnitaryGroup MeasureTheory NormedSpace Set
open scoped Manifold ContDiff Matrix Matrix.Norms.L2Operator LinearAlgebra.Projectivization
open scoped Topology Kronecker RealInnerProductSpace

namespace CSD.RecordLayer

/-! ### A moving clock met by the returning messenger -/

section Count

variable {L : ℕ} [NeZero L] {a b : ℕ}

set_option maxHeartbeats 4000000 in
/-- ★★ **One moving clock of the family met by the returning messenger.** The statement of
`torus_family_device_count` with the family's first messenger's momentum reversed (`backMom`,
window `backLo`): the device's rate between `r` and `r + 10⁻⁶/k` of the rest rate,
`3/4 ≤ r ≤ 4/5`, the returning messenger gaining on it at `rv` within `151/(10⁷ k)`; started at
`Q k · cv` with `rv · τ = cv`. At every reading time within `T/(W k)` of `T = τ Q k` the pointer
has a tick count whose product with the rest tick is within `Q · movDevB r τ D W` of `r T`. -/
theorem torus_family_device_return_count {Q k τ D W : ℕ} (hk : 1 ≤ k) (hQ : 10 ^ 40 * k ^ 8 ≤ Q)
    (hL : L = 65536 * Q * k) (e₁ : (Fin 3 → ZMod L) × (Fin 2 × Fin 2) ≃ Fin (a + 1))
    (e₂ : ((Fin 3 → ZMod L) × (Fin 2 × Fin 2)) × Fin 2 ≃ Fin (b + 1))
    {μd r : ℝ} (hμ : 0 < μd) (hμlo : 1 / (1000 * (k : ℝ)) ≤ μd) {kd : Fin 3 → ℝ}
    (lod : Fin 3 → ℤ) (hkd : ∀ l, kd l = 2 * Real.pi * ((lod l : ℤ) : ℝ) / L)
    (hrl : 3 / 4 ≤ r) (hru : r ≤ 4 / 5)
    (hrate : r * (16 / (Q : ℝ)) ≤ latticeED 2 (μd + 16 / (Q : ℝ)) kd - latticeED 2 μd kd
      ∧ latticeED 2 (μd + 16 / (Q : ℝ)) kd - latticeED 2 μd kd
        ≤ (r + 1 / (10 ^ 6 * k)) * (16 / (Q : ℝ)))
    (rv : Fin 3 → ℝ)
    (hrv : ∀ i, |groupVelD 2 (famMu k) (backMom k) i - groupVelD 2 μd kd i - rv i|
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
        (fun s => coincFlow e₁ e₂
          (latticeDiracHam (L := L) (fun i : Fin 3 => pauli 0 ⊗ₖ pauli i)
            (pauli 2 ⊗ₖ (1 : Matrix (Fin 2) (Fin 2) ℂ)) 2 (famMu k))
          (deviceHamD (L := L) (fun i : Fin 3 => pauli 0 ⊗ₖ pauli i)
            (pauli 2 ⊗ₖ (1 : Matrix (Fin 2) (Fin 2) ℂ)) 2 μd (μd + 16 / (Q : ℝ))) 0
          (gateOp (Prod.fst : (Fin 3 → ZMod L) × (Fin 2 × Fin 2) → Fin 3 → ZMod L)
            (shiftedDeviceSiteD (S := Fin 2 × Fin 2) (famMovSite L Q k cv))
            (fun k' k'' => ¬ torusNear L (fun _ => Real.pi / (20000 * k)) k' k'')
            (levelSwap ((Fin 3 → ZMod L) × (Fin 2 × Fin 2))))
          trainF_periodic (scaledTrainF_periodic (16 / (10 * (Q : ℝ)))) contDiff_trainF
          (contDiff_scaledTrainF (16 / (10 * (Q : ℝ)))) s
          ((idxArenaEquiv (prodIdx e₁ e₂)
            (prodRay (Projectivization.mk ℂ _ (backPacket_ne_zero hk hQ hL))
              (Projectivization.mk ℂ _ (famDevice_ne_zero hk hQ hL hμ lod))), arrivalFibre),
            ((((1 / 12 : ℝ) : CircleFibre)), (0 : AddCircle (1 : ℝ))))) t N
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
  have hτr : (τ : ℝ) ≤ 6144 := by exact_mod_cast hτ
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
  have hwk := abs_angleZD_window_le (L := L) (backLo Q) (backMom k)
    (fun l => backMom_eq_angle hk hQ1 hL l) (famN k)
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
      2 * Real.pi / L * groupVelD 2 (famMu k) (backMom k) i * s
        - 2 * Real.pi / L * groupVelD 2 (μd) (kd) i * s
        - 2 * Real.pi * ((((Q * k : ℕ) : ℤ) * cv i : ℤ) : ℝ) / L
      = (groupVelD 2 (famMu k) (backMom k) i - groupVelD 2 (μd) (kd) i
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
    linear_combination (groupVelD 2 (famMu k) (backMom k) i
      - groupVelD 2 (μd) (kd) i) * hxs' s
  have hsplit : ∀ (s : ℝ) (i : Fin 3),
      2 * Real.pi / L * groupVelD 2 (famMu k) (backMom k) i * s
        - (2 * Real.pi / L * groupVelD 2 (μd) (kd) i * s
          + 2 * Real.pi * ((famMovSite L Q k cv i).val : ℝ) / L)
      = 2 * Real.pi / L * groupVelD 2 (famMu k) (backMom k) i * s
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
  obtain ⟨N, hN, hb⟩ := torus_moving_clock_reading e₁ e₂ cliffordThree chartSpinor_fixed
    star_chartSpinor_dotProduct (J := 2) (μ := famMu k) (famMu_pos hk) (Jd := 2)
    (μ₀ := μd) (μ₁ := μd + 16 / (Q : ℝ)) hμ (by linarith) (G₁ := 0)
    Matrix.isHermitian_zero
    trainF_periodic (scaledTrainF_periodic (16 / (10 * (Q : ℝ)))) contDiff_trainF
    (contDiff_scaledTrainF (16 / (10 * (Q : ℝ))))
    (backLo Q) (Nw := fun _ => famN k) (fun _ => by unfold famN; positivity)
    (fun _ => famN_lt hk hQ hL)
    (backMom k) (wk := fun _ => ((famN k : ℕ) : ℝ) * (2 * Real.pi / L))
    (fun _ => by positivity) hwk (backPacket_ne_zero hk hQ hL)
    (lod) (Nd := fun _ => famDevN k) (fun _ => by unfold famDevN; positivity)
    (fun _ => famDevN_lt hk hQ hL)
    (kd) (wd := fun _ => ((famDevN k : ℕ) : ℝ) * (2 * Real.pi / L))
    (fun _ => by positivity) hwd
    (wsum := 3 * (((famDevN k : ℕ) : ℝ) * (2 * Real.pi / L)))
    (fun m hm => by
      rw [Fin.sum_univ_three]
      linarith [hwd m hm 0, hwd m hm 1, hwd m hm 2])
    (famMovSite L Q k cv) hR
    (θ := arrivalFibre) (ψ := ((((1 / 12 : ℝ) : CircleFibre)), (0 : AddCircle (1 : ℝ))))
    trainF_lift_zero (scaledTrainF_lift_zero _)
    (by rw [scaledTrainF_deriv_lift_zero]; linarith)
    (w := fun _ => Real.pi / (20000 * k)) (δ' := fun _ => Real.pi / (60000 * k))
    (δd := fun _ => Real.pi / (120000 * k))
    (c := fun s i => 2 * Real.pi / L * groupVelD 2 (μd) (kd) i * s)
    (fun _ => by positivity) (fun _ => hγd) (fun _ => hδ'd) (fun _ => hγ)
    (fun _ => hw2) (fun _ => hwπ)
    (δ₀ := 1 / 1000) (ε := 2 / (10 ^ 6 * k)) (ta := T - T / (D * k))
    (tb := T - T / (W * k)) (tc := T + T / (W * k))
    (by positivity)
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
      rw [scaledTrainF_deriv_lift_zero, abs_neg, abs_of_pos hg0, add_sub_cancel_left]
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
      show Real.cos (2 * Real.pi / L * groupVelD 2 (famMu k) (backMom k) i₀ * s
          - (2 * Real.pi / L * groupVelD 2 (μd) (kd) i₀ * s
            + 2 * Real.pi * ((famMovSite L Q k cv i₀).val : ℝ) / L))
        < Real.cos (Real.pi / (20000 * k) + 2 * (Real.pi / (60000 * k)))
      rw [hsplit, hcosval, hrel s i₀, ← Real.cos_abs
        ((groupVelD 2 (famMu k) (backMom k) i₀ - groupVelD 2 (μd) (kd) i₀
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
        ≤ Real.cos (2 * Real.pi / L * groupVelD 2 (famMu k) (backMom k) i * s
          - (2 * Real.pi / L * groupVelD 2 (μd) (kd) i * s
            + 2 * Real.pi * ((famMovSite L Q k cv i).val : ℝ) / L))
      rw [hsplit, hcosval, hrel s i, ← Real.cos_abs
        ((groupVelD 2 (famMu k) (backMom k) i - groupVelD 2 (μd) (kd) i
            - rv i) * (Real.pi / 32768 * (s / (Q * k)))
          + rv i * (Real.pi / 32768 * (s / (Q * k) - τ)))]
      exact Real.cos_le_cos_of_nonneg_of_le_pi (abs_nonneg _) hwπ' h1)
    (by
      rw [scaledTrainF_deriv_lift_zero, abs_neg, abs_of_pos hg0]
      have e : 2 * (16 / (10 * (Q : ℝ))) * (2 / (10 ^ 6 * k))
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
      linarith)
    (by
      rw [scaledTrainF_deriv_lift_zero, abs_neg, abs_of_pos hg0,
        rep_coe_of_mem_Ioc ⟨by norm_num, by norm_num⟩]
      linarith)
    t ht1 ht2
  refine ⟨N, hN, ?_⟩
  rw [scaledTrainF_deriv_lift_zero, abs_neg, abs_of_pos hg0] at hb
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

/-- The velocity at which the returning messenger gains on the family's moving clock:
`−32/5` along the first axis. -/
def radarRelV (i : Fin 3) : ℝ := if i = 0 then -(32 / 5) else 0

/-- **The returning messenger gains on the moving clock at `radarRelV`**, within
`151/(10⁷ k)`. -/
theorem radar_rel_le {k : ℕ} (hk : 1 ≤ k) (i : Fin 3) :
    |groupVelD 2 (famMu k) (backMom k) i - groupVelD 2 (famMovMu k) (famMom k 0) i
      - radarRelV i| ≤ 151 / (10 ^ 7 * k) := by
  have hk1 : (1 : ℝ) ≤ k := by exact_mod_cast hk
  have hk0 : (0 : ℝ) < k := by linarith
  rw [groupVelD_backMom]
  by_cases hi : i = 0
  · subst hi
    have hm := abs_le.1 (abs_groupVelD_fam_sub_le hk 0 0)
    have hu := abs_le.1 (abs_groupVelD_famMov_sub_le hk)
    have e3 : (isoDir 0 0 : ℝ) = 3 := by simp [isoDir]
    rw [e3] at hm
    have hq : 148 / 10 ^ 7 / (k : ℝ) ^ 2 ≤ 148 / (10 ^ 7 * k) := by
      rw [div_div]
      exact div_le_div_of_nonneg_left (by norm_num) (by positivity) (by nlinarith)
    have hq3 : 3 / (10 ^ 7 * (k : ℝ) ^ 2) ≤ 3 / (10 ^ 7 * k) :=
      div_le_div_of_nonneg_left (by norm_num) (by positivity) (by nlinarith)
    have e151 : (151 : ℝ) / (10 ^ 7 * k) = 148 / (10 ^ 7 * k) + 3 / (10 ^ 7 * k) := by ring
    have ec : radarRelV 0 = -(32 / 5) := by simp [radarRelV]
    rw [ec, abs_le, e151]
    constructor <;> linarith [hm.1, hm.2, hu.1, hu.2]
  · have ec : radarRelV i = 0 := by simp [radarRelV, hi]
    rw [ec, groupVelD_famMom_zero_of_ne k _ _ hi, groupVelD_famMom_zero_of_ne k _ _ hi]
    simp only [neg_zero, sub_zero, abs_zero]
    positivity

theorem movDevB_radar_le :
    movDevB (4 / 5) ((1200 : ℕ) : ℝ) ((2000 : ℕ) : ℝ) ((16000 : ℕ) : ℝ) ≤ 4 := by
  have hπ := Real.pi_lt_d2
  unfold movDevB
  norm_num
  linarith

/-! ### The moving group's receptions and a moving radar clock in one run -/

section Run

variable {L : ℕ} [NeZero L]

/-- A gate of a messenger and a two-level device, through the device's level swap, is
Hermitian. -/
theorem devGate_isHermitian (σ : (Fin 3 → ZMod L) × (Fin 2 × Fin 2) → Fin 3 → ZMod L)
    (c : Fin 3 → ZMod L) (w : ℝ) :
    (gateOp σ (shiftedDeviceSiteD (S := Fin 2 × Fin 2) c)
      (fun k' k'' => ¬ torusNear L (fun _ => w) k' k'')
      (levelSwap ((Fin 3 → ZMod L) × (Fin 2 × Fin 2)))).IsHermitian :=
  gateOp_isHermitian _ _ _ (levelSwap_isHermitian _) (fun i j hij => by
    have h1 : i.1 ≠ j.1 := fun h => hij (by simp only [shiftedDeviceSiteD, h])
    simp [levelSwap, h1])

/-- The gate of the moving clock `j` and the second event's messenger `j` (UD-344). -/
def movLaterGate (L : ℕ) [NeZero L] (Q k : ℕ) (j : Fin 4) : Matrix (MovIdx L) (MovIdx L) ℂ :=
  gateOp (fun p : (Fin 3 → ZMod L) × (Fin 2 × Fin 2) => p.1 + famLaterStart L Q k j)
    (shiftedDeviceSiteD (S := Fin 2 × Fin 2) (famMovSite L Q k (fun l => 1024 * recC j l)))
    (fun k' k'' => ¬ torusNear L (fun _ => Real.pi / (20000 * k)) k' k'')
    (levelSwap ((Fin 3 → ZMod L) × (Fin 2 × Fin 2)))

/-- The gate of the moving group's fifth clock for the second event. -/
def movFifthLaterGate (L : ℕ) [NeZero L] (Q k : ℕ) : Matrix (MovIdx L) (MovIdx L) ℂ :=
  gateOp (fun p : (Fin 3 → ZMod L) × (Fin 2 × Fin 2) => p.1 + famMovLaterStart L Q k)
    (shiftedDeviceSiteD (S := Fin 2 × Fin 2) (famMovSite L Q k (![8192, 0, 0] : Fin 3 → ℤ)))
    (fun k' k'' => ¬ torusNear L (fun _ => Real.pi / (20000 * k)) k' k'')
    (levelSwap ((Fin 3 → ZMod L) × (Fin 2 × Fin 2)))

/-- Where the returning messenger is prepared for the moving radar clock: `7680 Q k` sites up
the first axis from the clock's start, which is `famLaterStart L Q k 0`. -/
def movRadarStart (L Q k : ℕ) : Fin 3 → ZMod L :=
  famLaterStart L Q k 0 - famMovSite L Q k (![-7680, 0, 0] : Fin 3 → ℤ)

/-- The gate of the moving radar clock and the returning messenger. -/
def movRadarGate (L : ℕ) [NeZero L] (Q k : ℕ) : Matrix (MovIdx L) (MovIdx L) ℂ :=
  gateOp (fun p : (Fin 3 → ZMod L) × (Fin 2 × Fin 2) => p.1 + movRadarStart L Q k)
    (shiftedDeviceSiteD (S := Fin 2 × Fin 2) (famLaterStart L Q k 0))
    (fun k' k'' => ¬ torusNear L (fun _ => Real.pi / (20000 * k)) k' k'')
    (levelSwap ((Fin 3 → ZMod L) × (Fin 2 × Fin 2)))

/-- **The one run**: the moving group's five clocks of the second event with their messengers
(UD-344) and a sixth moving clock with the returning messenger, twelve carriers in one
composite with six gated pointers. -/
def movingRadarRun {Q k : ℕ} (hk : 1 ≤ k) (hQ : 10 ^ 40 * k ^ 8 ≤ Q)
    (hL : L = 65536 * Q * k) {n : ℕ}
    (e : ((MovIdx L × MovIdx L) × (MovIdx L × MovIdx L)) × (MovIdx L × MovIdx L)
      ≃ Fin (n + 1)) (s : ℝ) : HexaSigma n :=
  sixPairRun e
    (latticeDiracHam (L := L) (fun i : Fin 3 => pauli 0 ⊗ₖ pauli i)
      (pauli 2 ⊗ₖ (1 : Matrix (Fin 2) (Fin 2) ℂ)) 2 (famMu k))
    (latticeDiracHam (L := L) (fun i : Fin 3 => pauli 0 ⊗ₖ pauli i)
      (pauli 2 ⊗ₖ (1 : Matrix (Fin 2) (Fin 2) ℂ)) 2 (famMu k))
    (latticeDiracHam (L := L) (fun i : Fin 3 => pauli 0 ⊗ₖ pauli i)
      (pauli 2 ⊗ₖ (1 : Matrix (Fin 2) (Fin 2) ℂ)) 2 (famMu k))
    (latticeDiracHam (L := L) (fun i : Fin 3 => pauli 0 ⊗ₖ pauli i)
      (pauli 2 ⊗ₖ (1 : Matrix (Fin 2) (Fin 2) ℂ)) 2 (famMu k))
    (latticeDiracHam (L := L) (fun i : Fin 3 => pauli 0 ⊗ₖ pauli i)
      (pauli 2 ⊗ₖ (1 : Matrix (Fin 2) (Fin 2) ℂ)) 2 (famMu k))
    (latticeDiracHam (L := L) (fun i : Fin 3 => pauli 0 ⊗ₖ pauli i)
      (pauli 2 ⊗ₖ (1 : Matrix (Fin 2) (Fin 2) ℂ)) 2 (famMu k))
    (deviceHamD (L := L) (fun i : Fin 3 => pauli 0 ⊗ₖ pauli i)
      (pauli 2 ⊗ₖ (1 : Matrix (Fin 2) (Fin 2) ℂ)) 2 (famMovMu k) (famMovMu k + 16 / (Q : ℝ)))
    (deviceHamD (L := L) (fun i : Fin 3 => pauli 0 ⊗ₖ pauli i)
      (pauli 2 ⊗ₖ (1 : Matrix (Fin 2) (Fin 2) ℂ)) 2 (famMovMu k) (famMovMu k + 16 / (Q : ℝ)))
    (deviceHamD (L := L) (fun i : Fin 3 => pauli 0 ⊗ₖ pauli i)
      (pauli 2 ⊗ₖ (1 : Matrix (Fin 2) (Fin 2) ℂ)) 2 (famMovMu k) (famMovMu k + 16 / (Q : ℝ)))
    (deviceHamD (L := L) (fun i : Fin 3 => pauli 0 ⊗ₖ pauli i)
      (pauli 2 ⊗ₖ (1 : Matrix (Fin 2) (Fin 2) ℂ)) 2 (famMovMu k) (famMovMu k + 16 / (Q : ℝ)))
    (deviceHamD (L := L) (fun i : Fin 3 => pauli 0 ⊗ₖ pauli i)
      (pauli 2 ⊗ₖ (1 : Matrix (Fin 2) (Fin 2) ℂ)) 2 (famMovMu k) (famMovMu k + 16 / (Q : ℝ)))
    (deviceHamD (L := L) (fun i : Fin 3 => pauli 0 ⊗ₖ pauli i)
      (pauli 2 ⊗ₖ (1 : Matrix (Fin 2) (Fin 2) ℂ)) 2 (famMovMu k) (famMovMu k + 16 / (Q : ℝ)))
    (movLaterGate L Q k 0) (movLaterGate L Q k 1) (movLaterGate L Q k 2)
    (movLaterGate L Q k 3) (movFifthLaterGate L Q k) (movRadarGate L Q k)
    (16 / (10 * (Q : ℝ))) (16 / (10 * (Q : ℝ))) (16 / (10 * (Q : ℝ))) (16 / (10 * (Q : ℝ)))
    (16 / (10 * (Q : ℝ))) (16 / (10 * (Q : ℝ)))
    (Projectivization.mk ℂ _ (famPacket_ne_zero hk hQ hL 0))
    (Projectivization.mk ℂ _ (famPacket_ne_zero hk hQ hL 1))
    (Projectivization.mk ℂ _ (famPacket_ne_zero hk hQ hL 2))
    (Projectivization.mk ℂ _ (famPacket_ne_zero hk hQ hL 3))
    (Projectivization.mk ℂ _ (famPacket_ne_zero hk hQ hL 0))
    (Projectivization.mk ℂ _ (backPacket_ne_zero hk hQ hL))
    (Projectivization.mk ℂ _ (famMovDevice_ne_zero hk hQ hL))
    (Projectivization.mk ℂ _ (famMovDevice_ne_zero hk hQ hL))
    (Projectivization.mk ℂ _ (famMovDevice_ne_zero hk hQ hL))
    (Projectivization.mk ℂ _ (famMovDevice_ne_zero hk hQ hL))
    (Projectivization.mk ℂ _ (famMovDevice_ne_zero hk hQ hL))
    (Projectivization.mk ℂ _ (famMovDevice_ne_zero hk hQ hL)) s

set_option maxHeartbeats 3200000 in
/-- ★★★ **A moving radar observer and the moving group's receptions, in one run.** The
lattice `L = 65536 Q k`, `Q ≥ 10⁴⁰ k⁸`. In the one flow `movingRadarRun` the moving group's four
clocks of the second event are read within `4800 Q k/(48000 k)` of `4800 Q k`, its fifth within
`6080 Q k/(24000 k)` of `6080 Q k`, and the moving radar clock within `1200 Q k/(16000 k)` of
`1200 Q k`. The six pointers of that one flow line have tick counts; the five corrected
reception readings are within `52 Q` of `3072 Q k` plus the group's distances; the radar
clock's corrected return reading is within `16 Q` of `4992 Q k`; and for every `(T, y)` that
fits the five receptions within `52 Q`, the radar time (half the sum of the emission reading
`1152 Q k` and the return reading) is within `328 Q` of `T`, and the radar distance (half
their difference) within `952 Q` of the distance from `y` to the radar clock's place
`1024 Q k · (−15/8, 0, 0)`. -/
theorem torus_moving_radar_one_run {Q k : ℕ} (hk : 1 ≤ k) (hQ : 10 ^ 40 * k ^ 8 ≤ Q)
    (hL : L = 65536 * Q * k) {n : ℕ}
    (e : ((MovIdx L × MovIdx L) × (MovIdx L × MovIdx L)) × (MovIdx L × MovIdx L)
      ≃ Fin (n + 1)) (t : Fin 4 → ℝ)
    (ht1 : ∀ j, (4800 : ℕ) * (Q : ℝ) * k - (4800 : ℕ) * (Q : ℝ) * k / (48000 * k) ≤ t j)
    (ht2 : ∀ j, t j ≤ (4800 : ℕ) * (Q : ℝ) * k + (4800 : ℕ) * (Q : ℝ) * k / (48000 * k))
    {tE tR : ℝ}
    (htE1 : (6080 : ℕ) * (Q : ℝ) * k - (6080 : ℕ) * (Q : ℝ) * k / (24000 * k) ≤ tE)
    (htE2 : tE ≤ (6080 : ℕ) * (Q : ℝ) * k + (6080 : ℕ) * (Q : ℝ) * k / (24000 * k))
    (htR1 : (1200 : ℕ) * (Q : ℝ) * k - (1200 : ℕ) * (Q : ℝ) * k / ((16000 : ℕ) * (k : ℝ)) ≤ tR)
    (htR2 : tR ≤ (1200 : ℕ) * (Q : ℝ) * k + (1200 : ℕ) * (Q : ℝ) * k / ((16000 : ℕ) * (k : ℝ))) :
    ∃ (N : Fin 4 → ℕ) (NE NR : ℕ),
      IsTickCount {x : HexaSigma n | x.1.1.1.1.1.2 ∈ readyArc 2}
          {x : HexaSigma n | x.1.1.1.1.1.2 ∈ displayArc} (movingRadarRun hk hQ hL e)
          (t 0) (N 0)
        ∧ IsTickCount {x : HexaSigma n | x.1.1.1.1.2 ∈ readyArc 2}
          {x : HexaSigma n | x.1.1.1.1.2 ∈ displayArc} (movingRadarRun hk hQ hL e)
          (t 1) (N 1)
        ∧ IsTickCount {x : HexaSigma n | x.1.1.1.2 ∈ readyArc 2}
          {x : HexaSigma n | x.1.1.1.2 ∈ displayArc} (movingRadarRun hk hQ hL e)
          (t 2) (N 2)
        ∧ IsTickCount {x : HexaSigma n | x.1.1.2 ∈ readyArc 2}
          {x : HexaSigma n | x.1.1.2 ∈ displayArc} (movingRadarRun hk hQ hL e)
          (t 3) (N 3)
        ∧ IsTickCount {x : HexaSigma n | x.1.2 ∈ readyArc 2}
          {x : HexaSigma n | x.1.2 ∈ displayArc} (movingRadarRun hk hQ hL e) tE NE
        ∧ IsTickCount {x : HexaSigma n | x.2 ∈ readyArc 2}
          {x : HexaSigma n | x.2 ∈ displayArc} (movingRadarRun hk hQ hL e) tR NR
        ∧ FiveReadingsNear (famMovReadings Q k N NE) (movDists ((Q : ℝ) * k))
            (3072 * ((Q : ℝ) * k)) (52 * Q)
        ∧ |movReading ((Q : ℝ) * k) ((NR : ℝ) * (2 * Real.pi / (16 / (Q : ℝ)))) (-3 / 2)
            - 4992 * ((Q : ℝ) * k)| ≤ 16 * Q
        ∧ ∀ T y, FitsFive (movPlaces ((Q : ℝ) * k)) (famMovReadings Q k N NE) (52 * Q) T y →
            |(1152 * ((Q : ℝ) * k)
                + movReading ((Q : ℝ) * k) ((NR : ℝ) * (2 * Real.pi / (16 / (Q : ℝ))))
                  (-3 / 2)) / 2 - T| ≤ 328 * Q
              ∧ |(movReading ((Q : ℝ) * k) ((NR : ℝ) * (2 * Real.pi / (16 / (Q : ℝ))))
                    (-3 / 2) - 1152 * ((Q : ℝ) * k)) / 2
                  - ‖y - fivePlace ((Q : ℝ) * k) (-15 / 8) 0 0‖| ≤ 952 * Q := by
  have hk1 : (1 : ℝ) ≤ k := by exact_mod_cast hk
  have hQr : (10 : ℝ) ^ 40 * (k : ℝ) ^ 8 ≤ Q := by exact_mod_cast hQ
  have hk8 : (1 : ℝ) ≤ (k : ℝ) ^ 8 := one_le_pow₀ hk1
  have hQ0 : (0 : ℝ) < Q := lt_of_lt_of_le (by positivity) hQr
  have hQ1 : 1 ≤ Q := by
    have : 1 ≤ 10 ^ 40 * k ^ 8 := Nat.one_le_iff_ne_zero.2 (by positivity)
    omega
  have hu : (0 : ℝ) < (Q : ℝ) * k := by positivity
  have hΔ0 : (0 : ℝ) < 16 / (Q : ℝ) := by positivity
  have hΔμ : 16 / (Q : ℝ) ≤ 1 / (10 ^ 12 * (k : ℝ) ^ 2) := by
    rw [div_le_div_iff₀ hQ0 (by positivity)]
    have : (k : ℝ) ^ 2 ≤ (k : ℝ) ^ 8 := pow_le_pow_right₀ hk1 (by norm_num)
    nlinarith
  have hΔ : 16 / (Q : ℝ) ≤ famMovMu k / (10 ^ 9 * k) := by
    have h1 : 1 / (10 ^ 12 * (k : ℝ) ^ 2) = 1 / (1000 * (k : ℝ)) / (10 ^ 9 * k) := by
      field_simp
      ring
    have h2 : 1 / (1000 * (k : ℝ)) / (10 ^ 9 * k) ≤ famMovMu k / (10 ^ 9 * k) :=
      div_le_div_of_nonneg_right (one_div_le_famMovMu hk) (by positivity)
    linarith
  obtain ⟨a, ha⟩ := Nat.exists_eq_succ_of_ne_zero
    (Fintype.card_ne_zero (α := (Fin 3 → ZMod L) × (Fin 2 × Fin 2)))
  obtain ⟨b, hb⟩ := Nat.exists_eq_succ_of_ne_zero
    (Fintype.card_ne_zero (α := ((Fin 3 → ZMod L) × (Fin 2 × Fin 2)) × Fin 2))
  obtain ⟨N, NE, hN, hNE, hnear, -⟩ := torus_moving_family_second_event (a := a) (b := b)
    hk hQ hL (Fintype.equivFinOfCardEq ha) (Fintype.equivFinOfCardEq hb) t ht1 ht2 htE1 htE2
  have hcv : ∀ l, radarRelV l * ((1200 : ℕ) : ℝ)
      = (((![-7680, 0, 0] : Fin 3 → ℤ) l : ℤ) : ℝ) := by
    intro l
    fin_cases l <;> norm_num [radarRelV]
  obtain ⟨NR, hNR, hNRb⟩ := torus_family_device_return_count (a := a) (b := b) (τ := 1200)
    (D := 2000) (W := 16000) hk hQ hL (Fintype.equivFinOfCardEq ha)
    (Fintype.equivFinOfCardEq hb) (famMovMu_pos hk) (one_div_le_famMovMu hk) (fastLo Q 0)
    (fun l => famMom_eq_angle hk hQ1 hL 0 l) (r := 4 / 5) (by norm_num) le_rfl
    (famMovRate_mem hk hΔ0 hΔ) radarRelV (radar_rel_le hk) (![-7680, 0, 0] : Fin 3 → ℤ)
    (by norm_num) (by norm_num) hcv (fun l => by fin_cases l <;> norm_num) 0 (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) htR1 htR2
  have hNR' : IsTickCount {x : EchoSigma (a * (b + 1) + b) | x.2 ∈ readyArc 2}
      {x : EchoSigma (a * (b + 1) + b) | x.2 ∈ displayArc}
      (fun s => coincFlow (Fintype.equivFinOfCardEq ha) (Fintype.equivFinOfCardEq hb)
        (latticeDiracHam (L := L) (fun i : Fin 3 => pauli 0 ⊗ₖ pauli i)
          (pauli 2 ⊗ₖ (1 : Matrix (Fin 2) (Fin 2) ℂ)) 2 (famMu k))
        (deviceHamD (L := L) (fun i : Fin 3 => pauli 0 ⊗ₖ pauli i)
          (pauli 2 ⊗ₖ (1 : Matrix (Fin 2) (Fin 2) ℂ)) 2 (famMovMu k)
          (famMovMu k + 16 / (Q : ℝ))) 0 (movRadarGate L Q k)
        trainF_periodic (scaledTrainF_periodic (16 / (10 * (Q : ℝ)))) contDiff_trainF
        (contDiff_scaledTrainF (16 / (10 * (Q : ℝ)))) s
        ((idxArenaEquiv (prodIdx (Fintype.equivFinOfCardEq ha) (Fintype.equivFinOfCardEq hb))
          (prodRay (Projectivization.mk ℂ _ (backPacket_ne_zero hk hQ hL))
            (Projectivization.mk ℂ _ (famMovDevice_ne_zero hk hQ hL))), arrivalFibre),
          ((((1 / 12 : ℝ) : CircleFibre)), (0 : AddCircle (1 : ℝ))))) tR NR := by
    unfold movRadarGate
    rw [gateOp_translate _ _ (show famLaterStart L Q k 0
        = famMovSite L Q k (![-7680, 0, 0] : Fin 3 → ℤ) + movRadarStart L Q k by
      simp [movRadarStart])]
    exact hNR
  have hD := latticeDiracHam_isHermitian (L := L) cliffordThree 2 (famMu k)
  have hC := deviceHamD_isHermitian (L := L) cliffordThree 2 (famMovMu k)
    (famMovMu k + 16 / (Q : ℝ))
  obtain ⟨k₁, k₂, k₃, k₄, k₅, k₆⟩ := sixPair_tickCounts (Fintype.equivFinOfCardEq ha)
    (Fintype.equivFinOfCardEq hb) e hD hD hD hD hD hD hC hC hC hC hC hC
    (G₁ := movLaterGate L Q k 0) (G₂ := movLaterGate L Q k 1)
    (G₃ := movLaterGate L Q k 2) (G₄ := movLaterGate L Q k 3)
    (G₅ := movFifthLaterGate L Q k) (G₆ := movRadarGate L Q k)
    (devGate_isHermitian _ _ _) (devGate_isHermitian _ _ _) (devGate_isHermitian _ _ _)
    (devGate_isHermitian _ _ _) (devGate_isHermitian _ _ _) (devGate_isHermitian _ _ _)
    (16 / (10 * (Q : ℝ))) (16 / (10 * (Q : ℝ))) (16 / (10 * (Q : ℝ))) (16 / (10 * (Q : ℝ)))
    (16 / (10 * (Q : ℝ))) (16 / (10 * (Q : ℝ)))
    (Projectivization.mk ℂ _ (famPacket_ne_zero hk hQ hL 0))
    (Projectivization.mk ℂ _ (famPacket_ne_zero hk hQ hL 1))
    (Projectivization.mk ℂ _ (famPacket_ne_zero hk hQ hL 2))
    (Projectivization.mk ℂ _ (famPacket_ne_zero hk hQ hL 3))
    (Projectivization.mk ℂ _ (famPacket_ne_zero hk hQ hL 0))
    (Projectivization.mk ℂ _ (backPacket_ne_zero hk hQ hL))
    (Projectivization.mk ℂ _ (famMovDevice_ne_zero hk hQ hL))
    (Projectivization.mk ℂ _ (famMovDevice_ne_zero hk hQ hL))
    (Projectivization.mk ℂ _ (famMovDevice_ne_zero hk hQ hL))
    (Projectivization.mk ℂ _ (famMovDevice_ne_zero hk hQ hL))
    (Projectivization.mk ℂ _ (famMovDevice_ne_zero hk hQ hL))
    (Projectivization.mk ℂ _ (famMovDevice_ne_zero hk hQ hL))
    (hN 0) (hN 1) (hN 2) (hN 3) hNE hNR'
  have hB := mul_le_mul_of_nonneg_left movDevB_radar_le hQ0.le
  have hR : |movReading ((Q : ℝ) * k) ((NR : ℝ) * (2 * Real.pi / (16 / (Q : ℝ)))) (-3 / 2)
      - 4992 * ((Q : ℝ) * k)| ≤ 16 * Q := by
    have e : movReading ((Q : ℝ) * k) ((NR : ℝ) * (2 * Real.pi / (16 / (Q : ℝ)))) (-3 / 2)
        - 4992 * ((Q : ℝ) * k)
        = 4 * ((NR : ℝ) * (2 * Real.pi / (16 / (Q : ℝ)))
          - 4 / 5 * (((1200 : ℕ) : ℝ) * Q * k)) := by
      unfold movReading
      push_cast
      ring
    rw [e, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 4)]
    linarith
  refine ⟨N, NE, NR, k₁, k₂, k₃, k₄, k₅, k₆, hnear, hR, fun T y hf => ?_⟩
  have nq : ‖fivePlace ((Q : ℝ) * k) (-15 / 8) 0 0‖ = 1024 * ((Q : ℝ) * k) * (15 / 8) :=
    norm_fivePlace hu.le (by norm_num) (by norm_num)
  have hτe : |1152 * ((Q : ℝ) * k)
      - (3072 * ((Q : ℝ) * k) - ‖fivePlace ((Q : ℝ) * k) (-15 / 8) 0 0‖)| ≤ 16 * Q := by
    rw [nq, show 1152 * ((Q : ℝ) * k) - (3072 * ((Q : ℝ) * k)
      - 1024 * ((Q : ℝ) * k) * (15 / 8)) = 0 by ring, abs_zero]
    positivity
  have hτr : |movReading ((Q : ℝ) * k) ((NR : ℝ) * (2 * Real.pi / (16 / (Q : ℝ)))) (-3 / 2)
      - (3072 * ((Q : ℝ) * k) + ‖fivePlace ((Q : ℝ) * k) (-15 / 8) 0 0‖)| ≤ 16 * Q := by
    rw [nq, show 3072 * ((Q : ℝ) * k) + 1024 * ((Q : ℝ) * k) * (15 / 8)
      = 4992 * ((Q : ℝ) * k) by ring]
    exact hR
  have he : 52 * (Q : ℝ) ≤ 52 * ((Q : ℝ) * k) := by nlinarith
  obtain ⟨c1, c2⟩ := reception_and_radar_charts_agree hu he hnear hf hτe hτr
  exact ⟨c1.trans (by linarith), c2.trans (by linarith)⟩

end Run

end CSD.RecordLayer

end
