/-
Copyright (c) 2026 Zayn Blore. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zayn Blore
-/
module

public import CsdLean4.RecordLayer.BoostRotation
public import CsdLean4.RecordLayer.UnifiedTorusBackFamily

/-!
# A group of five clocks moving the opposite way, with its charts of both events

**Category:** 7-SigmaLayer (the record layer). BACKLOG #447, RS10, tasks 9, 11, 12 and 13, owed
item (c) of block (25): a group at another speed; obligations UO-28, UO-30, UO-31. No new
assumption.

The inversion of space through the first event carries the moving group of UD-345 to a group
that moves at `3/5` of the lattice's speed the opposite way along the first axis, with its
five clocks at the opposite places, read by messengers of the opposite momenta. The lattice
energy is even in the momentum and the group velocity is odd, so each run of the opposite group
is a run of `torus_family_device_count` (UD-426) with the messenger's and the clock's windows
of momenta reflected. Seen from the first moving group, the opposite group moves at `15/17`.

* `oppLo`, `oppMom`, `oppMom_eq_angle`, `oppPacket_ne_zero`,
  ★★ `torus_family_device_opp_count` — a clock of the family met by a messenger of reversed
  momentum, for each of the family's four messengers;
* `oppPlaces`, ★★ `opp_chart_linear`, `opp_chart_linear_at` — the opposite group's chart is
  linear in the error: the moving group's theorem carried by the inversion;
* `oppEvent`, ★ `boostD_fiveDir_neg_second_event`, `norm_oppEvent` — the second event in the
  opposite group's frame: the time `6528 Q` and the place `1024 Q · (45/8, 0, 0)`;
* `oppRelV`, ★ `opp_rel_le`, `oppClockRun`, ★★ `torus_opp_count`;
* `OppTickCounts`, `oppReadingsFirst`, `oppReadingsSecond`;
* ★★★ `torus_opp_family_charts` — **ten tick counts, each of its own flow, whose corrected
  readings are within `52 Q` of the opposite group's distances from the first event, and of
  `6528 Q k` plus those distances from the second.**

## Exact scope

* **Ten flows, not one arena.** Each run has one messenger of reversed momentum started at the
  origin of the lattice and one clock at the relative place of the configuration; the second
  event is read by five further clocks of the group in the same arrangement about the event's
  place, as for the third group (UD-447).
* **The velocity `−3/5`, the places and the offsets are supplied** (the places are the
  fabric's, the author's decision under UO-28). The offsets are `6, −9, −9, 1, 8` for the
  first event and `3/2, −27/2, −27/2, −7/2, 7/2` for the second.
* **The rate and the relative velocities are proved** (`backRate_mem`, `opp_rel_le`).
* **The same speed against the lattice.** What is new is the relative speed `15/17` between
  the two moving groups; a group at another speed against the resting group is not built.
* The reading windows are those of `CrossWindows` (UD-447). Flow times (UA-7);
  `Q ≥ 10⁴⁰ k⁸`.

References: `specs/future-work.md` (records to spacetime); `specs/BACKLOG.md` #447, #444;
`specs/unified-record-spacetime-plan.md` (UO-28, UO-30, UO-31, UD-334, UD-343 to UD-346, UD-426,
UD-447, UD-459); `RecordLayer/FamilyDeviceCount.lean` (`torus_family_device_count`);
`RecordLayer/UnifiedTorusBackFamily.lean` (`backMom`, `backLo`, `backRate_mem`,
`groupVelD_neg`); `RecordLayer/ReceptionChartLinear.lean` (`moving_chart_linear`);
`RecordLayer/UnifiedTorusMovingFamily.lean` (`fam_rel_le`, `family_mov_reading_le`);
`RecordLayer/ThirdGroupFamily.lean` (`CrossWindows`, the same construction along the second
axis); `RecordLayer/BoostRotation.lean` (`boostD_fiveDir_neg_coords`).
-/

@[expose] public section

noncomputable section

open CSD.CV CSD.LF4 Projectivization Matrix.UnitaryGroup MeasureTheory NormedSpace Set
open scoped Manifold ContDiff Matrix Matrix.Norms.L2Operator LinearAlgebra.Projectivization
open scoped Topology Kronecker RealInnerProductSpace

namespace CSD.RecordLayer

/-! ### Messengers of reversed momentum -/

/-- The window of the messenger `j` with its momentum reversed. -/
def oppLo (Q : ℕ) (j : Fin 4) : Fin 3 → ℤ := fun l => -fastLo Q j l

/-- The momentum of the messenger `j`, reversed. -/
def oppMom (k : ℕ) (j : Fin 4) : Fin 3 → ℝ := fun l => -famMom k j l

theorem oppMom_eq_angle {L Q k : ℕ} (hk : 1 ≤ k) (hQ : 1 ≤ Q) (hL : L = 65536 * Q * k)
    (j : Fin 4) (l : Fin 3) : oppMom k j l = 2 * Real.pi * ((oppLo Q j l : ℤ) : ℝ) / L := by
  unfold oppMom oppLo
  rw [famMom_eq_angle hk hQ hL j l]
  push_cast
  ring

section Count

variable {L : ℕ} [NeZero L] {a b : ℕ}

/-- The family's messenger packet `j` with its momentum reversed is not zero. -/
theorem oppPacket_ne_zero {Q k : ℕ} (hk : 1 ≤ k) (hQ : 10 ^ 40 * k ^ 8 ≤ Q)
    (hL : L = 65536 * Q * k) (j : Fin 4) :
    (WithLp.toLp 2 (packetD (L := L) (fun i : Fin 3 => pauli 0 ⊗ₖ pauli i)
      (pauli 2 ⊗ₖ (1 : Matrix (Fin 2) (Fin 2) ℂ)) 2 (famMu k) chartSpinor
      (boxWindowD (oppLo Q j) (fun _ : Fin 3 => famN k))
      (unitAmpD L 2 (famMu k) (flatAmpD (oppLo Q j) (fun _ : Fin 3 => famN k))) 0) :
        EuclideanSpace ℂ ((Fin 3 → ZMod L) × (Fin 2 × Fin 2))) ≠ 0 :=
  flatPacketD_ne_zero cliffordThree chartSpinor_fixed star_chartSpinor_dotProduct
    (famMu_pos hk) _ (fun _ => by unfold famN; positivity) (fun _ => famN_lt hk hQ hL)

set_option maxHeartbeats 4000000 in
/-- ★★ **One moving clock of the family met by a messenger of reversed momentum.** The
statement of `torus_family_device_count` with the family's messenger `j` replaced by the packet
of the opposite momentum (`oppMom`, window `oppLo`): the same count with the same bound. -/
theorem torus_family_device_opp_count {Q k τ D W : ℕ} (hk : 1 ≤ k) (hQ : 10 ^ 40 * k ^ 8 ≤ Q)
    (hL : L = 65536 * Q * k) (j : Fin 4) (e₁ : (Fin 3 → ZMod L) × (Fin 2 × Fin 2) ≃ Fin (a + 1))
    (e₂ : ((Fin 3 → ZMod L) × (Fin 2 × Fin 2)) × Fin 2 ≃ Fin (b + 1))
    {μd r : ℝ} (hμ : 0 < μd) (hμlo : 1 / (1000 * (k : ℝ)) ≤ μd) {kd : Fin 3 → ℝ}
    (lod : Fin 3 → ℤ) (hkd : ∀ l, kd l = 2 * Real.pi * ((lod l : ℤ) : ℝ) / L)
    (hrl : 3 / 4 ≤ r) (hru : r ≤ 4 / 5)
    (hrate : r * (16 / (Q : ℝ)) ≤ latticeED 2 (μd + 16 / (Q : ℝ)) kd - latticeED 2 μd kd
      ∧ latticeED 2 (μd + 16 / (Q : ℝ)) kd - latticeED 2 μd kd
        ≤ (r + 1 / (10 ^ 6 * k)) * (16 / (Q : ℝ)))
    (rv : Fin 3 → ℝ)
    (hrv : ∀ i, |groupVelD 2 (famMu k) (oppMom k j) i - groupVelD 2 μd kd i - rv i|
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
            (prodRay (Projectivization.mk ℂ _ (oppPacket_ne_zero hk hQ hL j))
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
  have hwk := abs_angleZD_window_le (L := L) (oppLo Q j) (oppMom k j)
    (fun l => oppMom_eq_angle hk hQ1 hL j l) (famN k)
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
      2 * Real.pi / L * groupVelD 2 (famMu k) (oppMom k j) i * s
        - 2 * Real.pi / L * groupVelD 2 (μd) (kd) i * s
        - 2 * Real.pi * ((((Q * k : ℕ) : ℤ) * cv i : ℤ) : ℝ) / L
      = (groupVelD 2 (famMu k) (oppMom k j) i - groupVelD 2 (μd) (kd) i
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
    linear_combination (groupVelD 2 (famMu k) (oppMom k j) i
      - groupVelD 2 (μd) (kd) i) * hxs' s
  have hsplit : ∀ (s : ℝ) (i : Fin 3),
      2 * Real.pi / L * groupVelD 2 (famMu k) (oppMom k j) i * s
        - (2 * Real.pi / L * groupVelD 2 (μd) (kd) i * s
          + 2 * Real.pi * ((famMovSite L Q k cv i).val : ℝ) / L)
      = 2 * Real.pi / L * groupVelD 2 (famMu k) (oppMom k j) i * s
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
    (oppLo Q j) (Nw := fun _ => famN k) (fun _ => by unfold famN; positivity)
    (fun _ => famN_lt hk hQ hL)
    (oppMom k j) (wk := fun _ => ((famN k : ℕ) : ℝ) * (2 * Real.pi / L))
    (fun _ => by positivity) hwk (oppPacket_ne_zero hk hQ hL j)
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
      show Real.cos (2 * Real.pi / L * groupVelD 2 (famMu k) (oppMom k j) i₀ * s
          - (2 * Real.pi / L * groupVelD 2 (μd) (kd) i₀ * s
            + 2 * Real.pi * ((famMovSite L Q k cv i₀).val : ℝ) / L))
        < Real.cos (Real.pi / (20000 * k) + 2 * (Real.pi / (60000 * k)))
      rw [hsplit, hcosval, hrel s i₀, ← Real.cos_abs
        ((groupVelD 2 (famMu k) (oppMom k j) i₀ - groupVelD 2 (μd) (kd) i₀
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
        ≤ Real.cos (2 * Real.pi / L * groupVelD 2 (famMu k) (oppMom k j) i * s
          - (2 * Real.pi / L * groupVelD 2 (μd) (kd) i * s
            + 2 * Real.pi * ((famMovSite L Q k cv i).val : ℝ) / L))
      rw [hsplit, hcosval, hrel s i, ← Real.cos_abs
        ((groupVelD 2 (famMu k) (oppMom k j) i - groupVelD 2 (μd) (kd) i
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

/-! ### The opposite group's chart -/

/-- **The opposite group's five places**: the moving group's, inverted through the origin. -/
def oppPlaces (Q : ℝ) : Fin 5 → EuclideanSpace ℝ (Fin 3) := fun i => -movPlaces Q i

/-- A point that fits readings at the opposite group's places is the opposite of one that fits
them at the moving group's. -/
theorem fitsFive_opp {Q e T : ℝ} {σ : Fin 5 → ℝ} {y : EuclideanSpace ℝ (Fin 3)}
    (h : FitsFive (oppPlaces Q) σ e T y) : FitsFive (movPlaces Q) σ e T (-y) := by
  intro i
  have h1 : |‖y - -movPlaces Q i‖ - (σ i - T)| ≤ e := h i
  rwa [show y - -movPlaces Q i = -(-y - movPlaces Q i) by abel, norm_neg] at h1

/-- ★★ **The opposite group's chart is linear in the error.** For readings within `e ≤ 52 Q`
of `T₀` plus the distances of the five places, every `(T, y)` that fits them within `e` at the
opposite group's places has `‖y‖ ≤ 18 e` and `|T − T₀| ≤ 6 e`. -/
theorem opp_chart_linear {Q T T₀ e : ℝ} {σ : Fin 5 → ℝ} {y : EuclideanSpace ℝ (Fin 3)}
    (hQ : 0 < Q) (he : e ≤ 52 * Q) (hσ : FiveReadingsNear σ (movDists Q) T₀ e)
    (hf : FitsFive (oppPlaces Q) σ e T y) : ‖y‖ ≤ 18 * e ∧ |T - T₀| ≤ 6 * e := by
  have := moving_chart_linear hQ he hσ (fitsFive_opp hf)
  rwa [norm_neg] at this

/-- The same about any place `P`. -/
theorem opp_chart_linear_at {Q T T₀ e : ℝ} {σ : Fin 5 → ℝ} {y P : EuclideanSpace ℝ (Fin 3)}
    (hQ : 0 < Q) (he : e ≤ 52 * Q) (hσ : FiveReadingsNear σ (movDists Q) T₀ e)
    (hf : FitsFive (fun i => P + oppPlaces Q i) σ e T y) :
    ‖y - P‖ ≤ 18 * e ∧ |T - T₀| ≤ 6 * e := by
  refine opp_chart_linear hQ he hσ (fun i => ?_)
  have h1 : |‖y - (P + oppPlaces Q i)‖ - (σ i - T)| ≤ e := hf i
  rwa [show y - (P + oppPlaces Q i) = y - P - oppPlaces Q i by abel] at h1

/-- The place of the second event in the opposite group's frame. -/
def oppEvent (Q : ℝ) : EuclideanSpace ℝ (Fin 3) := fivePlace Q (45 / 8) 0 0

/-- ★ **The second event in the opposite group's frame**: the boost by `−3/5` along the first
axis carries the resting time `3840 Q` and place `1024 Q · (9/4, 0, 0)` to the time `6528 Q` and
the place `1024 Q · (45/8, 0, 0)`. -/
theorem boostD_fiveDir_neg_second_event (Q : ℝ) :
    boostD fiveDir (-(3 / 5)) (3840 * Q, fivePlace Q (9 / 4) 0 0) = (6528 * Q, oppEvent Q) := by
  rw [boostD_fiveDir_neg_coords]
  refine Prod.ext ?_ ?_
  · simp [fivePlace]
    ring
  · ext k
    fin_cases k <;> (simp [fivePlace, fiveDir, oppEvent]; try ring)

theorem norm_oppEvent {Q : ℝ} (hQ : 0 ≤ Q) : ‖oppEvent Q‖ = 5760 * Q := by
  rw [oppEvent, norm_fivePlace hQ (by norm_num : (0 : ℝ) ≤ 45 / 8) (by norm_num)]
  ring

/-! ### The opposite group's clocks -/

/-- The velocity at which the reversed messenger `j` gains on a clock of the opposite group:
the opposite of `famRelV j`. -/
def oppRelV (j : Fin 4) (i : Fin 3) : ℝ := -famRelV j i

/-- ★ **The reversed messenger `j` gains on a clock of the opposite group at `oppRelV j`**,
within `151/(10⁷ k)`. -/
theorem opp_rel_le {k : ℕ} (hk : 1 ≤ k) (j : Fin 4) (i : Fin 3) :
    |groupVelD 2 (famMu k) (oppMom k j) i - groupVelD 2 (famMovMu k) (backMom k) i
      - oppRelV j i| ≤ 151 / (10 ^ 7 * k) := by
  have h := fam_rel_le hk j i
  have e1 : groupVelD 2 (famMu k) (oppMom k j) i = -groupVelD 2 (famMu k) (famMom k j) i :=
    groupVelD_neg 2 _ _ i
  rw [e1, groupVelD_backMom, oppRelV,
    show -groupVelD 2 (famMu k) (famMom k j) i - -groupVelD 2 (famMovMu k) (famMom k 0) i
        - -famRelV j i
      = -(groupVelD 2 (famMu k) (famMom k j) i - groupVelD 2 (famMovMu k) (famMom k 0) i
        - famRelV j i) by ring, abs_neg]
  exact h

section Runs

variable {L : ℕ} [NeZero L] {a b : ℕ}

/-- **The run of one clock of the opposite group**: the family's messenger `j` with its
momentum reversed, started at the origin, and the returning clock of the family, started at
`Q k · cv`, with the family's gate and pointer. -/
def oppClockRun {Q k : ℕ} (hk : 1 ≤ k) (hQ : 10 ^ 40 * k ^ 8 ≤ Q) (hL : L = 65536 * Q * k)
    (j : Fin 4) (e₁ : (Fin 3 → ZMod L) × (Fin 2 × Fin 2) ≃ Fin (a + 1))
    (e₂ : ((Fin 3 → ZMod L) × (Fin 2 × Fin 2)) × Fin 2 ≃ Fin (b + 1)) (cv : Fin 3 → ℤ)
    (s : ℝ) : EchoSigma (a * (b + 1) + b) :=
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
      (prodRay (Projectivization.mk ℂ _ (oppPacket_ne_zero hk hQ hL j))
        (Projectivization.mk ℂ _
          (famDevice_ne_zero hk hQ hL (famMovMu_pos hk) (backLo Q)))), arrivalFibre),
      ((((1 / 12 : ℝ) : CircleFibre)), (0 : AddCircle (1 : ℝ))))

set_option maxHeartbeats 1600000 in
/-- ★★ **One clock of the opposite group, from the flow.** The lattice `L = 65536 Q k`,
`Q ≥ 10⁴⁰ k⁸`; the family's messenger `j` with its momentum reversed and the returning clock
of the family, started at `Q k · cv` where `oppRelV j · τ = cv`. At every reading time within
`τ Q k/(W k)` of the meeting `τ Q k` the pointer has a tick count whose product with the rest
tick is within `Q · famMovB τ D W` of `(4/5) τ Q k`. -/
theorem torus_opp_count {Q k τ D W : ℕ} (hk : 1 ≤ k) (hQ : 10 ^ 40 * k ^ 8 ≤ Q)
    (hL : L = 65536 * Q * k) (j : Fin 4) (e₁ : (Fin 3 → ZMod L) × (Fin 2 × Fin 2) ≃ Fin (a + 1))
    (e₂ : ((Fin 3 → ZMod L) × (Fin 2 × Fin 2)) × Fin 2 ≃ Fin (b + 1)) (cv : Fin 3 → ℤ)
    (hτ0 : 0 < τ) (hτ : τ ≤ 6144) (hcv : ∀ l, oppRelV j l * τ = (cv l : ℝ))
    (hsn : ∀ l, 60000 * (|(cv l : ℝ)| / W + 152 * τ / 10 ^ 7) ≤ 32768)
    (i₀ : Fin 3) (hci : |(cv i₀ : ℝ)| ≤ 30000) (hD1 : 1 ≤ D) (hDW : D ≤ W) (hW : 1000 ≤ W)
    (hap : 32768 < 12000 * (|(cv i₀ : ℝ)| / D - 151 * τ / 10 ^ 7)) {t : ℝ}
    (ht1 : (τ : ℝ) * Q * k - (τ : ℝ) * Q * k / (W * k) ≤ t)
    (ht2 : t ≤ (τ : ℝ) * Q * k + (τ : ℝ) * Q * k / (W * k)) :
    ∃ N : ℕ, IsTickCount {x : EchoSigma (a * (b + 1) + b) | x.2 ∈ readyArc 2}
        {x : EchoSigma (a * (b + 1) + b) | x.2 ∈ displayArc}
        (oppClockRun hk hQ hL j e₁ e₂ cv) t N
      ∧ |(N : ℝ) * (2 * Real.pi / (16 / (Q : ℝ))) - 4 / 5 * ((τ : ℝ) * Q * k)|
          ≤ Q * famMovB τ D W := by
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
  have hΔ : 16 / (Q : ℝ) ≤ famMovMu k / (10 ^ 9 * k) := by
    have h1 : 1 / (10 ^ 12 * (k : ℝ) ^ 2) = 1 / (1000 * (k : ℝ)) / (10 ^ 9 * k) := by
      field_simp
      ring
    have h2 : 1 / (1000 * (k : ℝ)) / (10 ^ 9 * k) ≤ famMovMu k / (10 ^ 9 * k) :=
      div_le_div_of_nonneg_right (one_div_le_famMovMu hk) (by positivity)
    linarith
  obtain ⟨N, hN, hb⟩ := torus_family_device_opp_count hk hQ hL j e₁ e₂ (famMovMu_pos hk)
    (one_div_le_famMovMu hk) (backLo Q) (fun l => backMom_eq_angle hk hQ1 hL l)
    (r := 4 / 5) (by norm_num) le_rfl (backRate_mem hk hΔ0 hΔ) (oppRelV j) (opp_rel_le hk j)
    cv hτ0 hτ hcv hsn i₀ hci hD1 hDW hW hap ht1 ht2
  refine ⟨N, hN, ?_⟩
  have e : movDevB (4 / 5) τ D W = famMovB τ D W := by
    unfold movDevB famMovB
    ring
  rw [e] at hb
  exact hb

/-- **The ten tick counts** of the opposite group, each of its own flow: for each event the
four clocks met by the four reversed messengers and a fifth met by the first. -/
def OppTickCounts {Q k : ℕ} (hk : 1 ≤ k) (hQ : 10 ^ 40 * k ^ 8 ≤ Q)
    (hL : L = 65536 * Q * k) (e₁ : (Fin 3 → ZMod L) × (Fin 2 × Fin 2) ≃ Fin (a + 1))
    (e₂ : ((Fin 3 → ZMod L) × (Fin 2 × Fin 2)) × Fin 2 ≃ Fin (b + 1))
    (u₁ u₂ : Fin 4 → ℝ) (uE₁ uE₂ : ℝ) (C₁ C₂ : Fin 4 → ℕ) (CE₁ CE₂ : ℕ) : Prop :=
  (∀ j, IsTickCount {x : EchoSigma (a * (b + 1) + b) | x.2 ∈ readyArc 2}
      {x : EchoSigma (a * (b + 1) + b) | x.2 ∈ displayArc}
      (oppClockRun hk hQ hL j e₁ e₂ (fun l => -1024 * recC j l)) (u₁ j) (C₁ j))
  ∧ IsTickCount {x : EchoSigma (a * (b + 1) + b) | x.2 ∈ readyArc 2}
      {x : EchoSigma (a * (b + 1) + b) | x.2 ∈ displayArc}
      (oppClockRun hk hQ hL 0 e₁ e₂ (![-8192, 0, 0] : Fin 3 → ℤ)) uE₁ CE₁
  ∧ (∀ j, IsTickCount {x : EchoSigma (a * (b + 1) + b) | x.2 ∈ readyArc 2}
      {x : EchoSigma (a * (b + 1) + b) | x.2 ∈ displayArc}
      (oppClockRun hk hQ hL j e₁ e₂ (fun l => -1280 * recC j l)) (u₂ j) (C₂ j))
  ∧ IsTickCount {x : EchoSigma (a * (b + 1) + b) | x.2 ∈ readyArc 2}
      {x : EchoSigma (a * (b + 1) + b) | x.2 ∈ displayArc}
      (oppClockRun hk hQ hL 0 e₁ e₂ (![-9728, 0, 0] : Fin 3 → ℤ)) uE₂ CE₂

end Runs

/-- **The opposite group's corrected readings of the first event.** -/
def oppReadingsFirst (Q k : ℕ) (C : Fin 4 → ℕ) (CE : ℕ) : Fin 5 → ℝ :=
  ![movReading ((Q : ℝ) * k) ((C 0 : ℝ) * (2 * Real.pi / (16 / (Q : ℝ)))) 6,
    movReading ((Q : ℝ) * k) ((C 1 : ℝ) * (2 * Real.pi / (16 / (Q : ℝ)))) (-9),
    movReading ((Q : ℝ) * k) ((C 2 : ℝ) * (2 * Real.pi / (16 / (Q : ℝ)))) (-9),
    movReading ((Q : ℝ) * k) ((C 3 : ℝ) * (2 * Real.pi / (16 / (Q : ℝ)))) 1,
    movReading ((Q : ℝ) * k) ((CE : ℝ) * (2 * Real.pi / (16 / (Q : ℝ)))) 8]

/-- **The opposite group's corrected readings of the second event.** -/
def oppReadingsSecond (Q k : ℕ) (C : Fin 4 → ℕ) (CE : ℕ) : Fin 5 → ℝ :=
  ![movReading ((Q : ℝ) * k) ((C 0 : ℝ) * (2 * Real.pi / (16 / (Q : ℝ)))) (3 / 2),
    movReading ((Q : ℝ) * k) ((C 1 : ℝ) * (2 * Real.pi / (16 / (Q : ℝ)))) (-27 / 2),
    movReading ((Q : ℝ) * k) ((C 2 : ℝ) * (2 * Real.pi / (16 / (Q : ℝ)))) (-27 / 2),
    movReading ((Q : ℝ) * k) ((C 3 : ℝ) * (2 * Real.pi / (16 / (Q : ℝ)))) (-7 / 2),
    movReading ((Q : ℝ) * k) ((CE : ℝ) * (2 * Real.pi / (16 / (Q : ℝ)))) (7 / 2)]

section Charts

variable {L : ℕ} [NeZero L] {a b : ℕ}

set_option maxHeartbeats 6400000 in
/-- ★★★ **The opposite group's readings of both events, from the flow.** For `k ≥ 1`,
`Q ≥ 10⁴⁰ k⁸`, `L = 65536 Q k`, and reading times in the ten windows: there are ten tick
counts, each of its own flow, such that the corrected readings of the first event are within
`52 Q` of the group's five distances, and those of the second within `52 Q` of `6528 Q k` plus
the same distances. -/
theorem torus_opp_family_charts {Q k : ℕ} (hk : 1 ≤ k) (hQ : 10 ^ 40 * k ^ 8 ≤ Q)
    (hL : L = 65536 * Q * k) (e₁ : (Fin 3 → ZMod L) × (Fin 2 × Fin 2) ≃ Fin (a + 1))
    (e₂ : ((Fin 3 → ZMod L) × (Fin 2 × Fin 2)) × Fin 2 ≃ Fin (b + 1))
    {u₁ u₂ : Fin 4 → ℝ} {uE₁ uE₂ : ℝ} (hw : CrossWindows Q k u₁ u₂ uE₁ uE₂) :
    ∃ (C₁ C₂ : Fin 4 → ℕ) (CE₁ CE₂ : ℕ),
      OppTickCounts hk hQ hL e₁ e₂ u₁ u₂ uE₁ uE₂ C₁ C₂ CE₁ CE₂
      ∧ FiveReadingsNear (oppReadingsFirst Q k C₁ CE₁) (movDists ((Q : ℝ) * k)) 0 (52 * Q)
      ∧ FiveReadingsNear (oppReadingsSecond Q k C₂ CE₂) (movDists ((Q : ℝ) * k))
          (6528 * ((Q : ℝ) * k)) (52 * Q) := by
  obtain ⟨hu₁, huE₁, hu₂, huE₂⟩ := hw
  have hk1 : (1 : ℝ) ≤ k := by exact_mod_cast hk
  have hQr : (10 : ℝ) ^ 40 * (k : ℝ) ^ 8 ≤ Q := by exact_mod_cast hQ
  have hk8 : (1 : ℝ) ≤ (k : ℝ) ^ 8 := one_le_pow₀ hk1
  have hQ0 : (0 : ℝ) < Q := lt_of_lt_of_le (by positivity) hQr
  have hrec₁ : ∀ j l, oppRelV j l * ((3840 : ℕ) : ℝ) = (((-1024 * recC j l : ℤ)) : ℝ) := by
    intro j l
    fin_cases j <;> fin_cases l <;> norm_num [oppRelV, famRelV, recC, isoDir]
  have hcl₁ : ∀ j l, |(((-1024 * recC j l : ℤ)) : ℝ)| ≤ 15360 := fun j l => by
    have := abs_recC_le j l
    have h : |((recC j l : ℤ) : ℝ)| ≤ 15 := by exact_mod_cast this
    push_cast
    rw [abs_mul, show |(-1024 : ℝ)| = 1024 by norm_num]
    linarith
  have hc5₁ : ∀ j, (5120 : ℝ) ≤ |(((-1024 * recC j (recAx j) : ℤ)) : ℝ)| := fun j => by
    have := le_abs_recC_recAx j
    have h : (5 : ℝ) ≤ |((recC j (recAx j) : ℤ) : ℝ)| := by exact_mod_cast this
    push_cast
    rw [abs_mul, show |(-1024 : ℝ)| = 1024 by norm_num]
    linarith
  have hcount₁ := fun j => torus_opp_count (τ := 3840) (D := 1500) (W := 32000)
    hk hQ hL j e₁ e₂ (fun l => -1024 * recC j l) (by norm_num) (by norm_num) (hrec₁ j)
    (fun l => by
      have := hcl₁ j l
      push_cast at this ⊢
      linarith)
    (recAx j) ((hcl₁ j _).trans (by norm_num)) (by norm_num) (by norm_num) (by norm_num)
    (by
      have := hc5₁ j
      push_cast at this ⊢
      linarith)
    (by have := (hu₁ j).1; push_cast at this ⊢; exact this)
    (by have := (hu₁ j).2; push_cast at this ⊢; exact this)
  choose C₁ hC₁ using hcount₁
  have hE₁ : ∀ l, oppRelV 0 l * ((5120 : ℕ) : ℝ)
      = (((![-8192, 0, 0] : Fin 3 → ℤ) l : ℤ) : ℝ) := by
    intro l
    fin_cases l <;> norm_num [oppRelV, famRelV, isoDir]
  obtain ⟨CE₁, hCE₁, hCE₁b⟩ := torus_opp_count (τ := 5120) (D := 2800) (W := 32000)
    hk hQ hL 0 e₁ e₂ (![-8192, 0, 0] : Fin 3 → ℤ) (by norm_num) (by norm_num) hE₁
    (fun l => by fin_cases l <;> norm_num)
    0 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by have := huE₁.1; push_cast at this ⊢; exact this)
    (by have := huE₁.2; push_cast at this ⊢; exact this)
  have hrec₂ : ∀ j l, oppRelV j l * ((4800 : ℕ) : ℝ) = (((-1280 * recC j l : ℤ)) : ℝ) := by
    intro j l
    fin_cases j <;> fin_cases l <;> norm_num [oppRelV, famRelV, recC, isoDir]
  have hcl₂ : ∀ j l, |(((-1280 * recC j l : ℤ)) : ℝ)| ≤ 19200 := fun j l => by
    have := abs_recC_le j l
    have h : |((recC j l : ℤ) : ℝ)| ≤ 15 := by exact_mod_cast this
    push_cast
    rw [abs_mul, show |(-1280 : ℝ)| = 1280 by norm_num]
    linarith
  have hc5₂ : ∀ j, (6400 : ℝ) ≤ |(((-1280 * recC j (recAx j) : ℤ)) : ℝ)| := fun j => by
    have := le_abs_recC_recAx j
    have h : (5 : ℝ) ≤ |((recC j (recAx j) : ℤ) : ℝ)| := by exact_mod_cast this
    push_cast
    rw [abs_mul, show |(-1280 : ℝ)| = 1280 by norm_num]
    linarith
  have hcount₂ := fun j => torus_opp_count (τ := 4800) (D := 2000) (W := 48000)
    hk hQ hL j e₁ e₂ (fun l => -1280 * recC j l) (by norm_num) (by norm_num) (hrec₂ j)
    (fun l => by
      have := hcl₂ j l
      push_cast at this ⊢
      linarith)
    (recAx j) ((hcl₂ j _).trans (by norm_num)) (by norm_num) (by norm_num) (by norm_num)
    (by
      have := hc5₂ j
      push_cast at this ⊢
      linarith)
    (by have := (hu₂ j).1; push_cast at this ⊢; exact this)
    (by have := (hu₂ j).2; push_cast at this ⊢; exact this)
  choose C₂ hC₂ using hcount₂
  have hE₂ : ∀ l, oppRelV 0 l * ((6080 : ℕ) : ℝ)
      = (((![-9728, 0, 0] : Fin 3 → ℤ) l : ℤ) : ℝ) := by
    intro l
    fin_cases l <;> norm_num [oppRelV, famRelV, isoDir]
  obtain ⟨CE₂, hCE₂, hCE₂b⟩ := torus_opp_count (τ := 6080) (D := 3300) (W := 24000)
    hk hQ hL 0 e₁ e₂ (![-9728, 0, 0] : Fin 3 → ℤ) (by norm_num) (by norm_num) hE₂
    (fun l => by fin_cases l <;> norm_num)
    0 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by have := huE₂.1; push_cast at this ⊢; exact this)
    (by have := huE₂.2; push_cast at this ⊢; exact this)
  have hr₁ : ∀ (j : Fin 4) (c₀ : ℝ),
      |movReading ((Q : ℝ) * k) ((C₁ j : ℝ) * (2 * Real.pi / (16 / (Q : ℝ)))) c₀
        - (16 / 5 * (((3840 : ℕ) : ℝ) * Q * k) - 3 / 4 * c₀ * (1024 * ((Q : ℝ) * k)))|
        ≤ 52 * Q := fun j c₀ =>
    family_mov_reading_le hQ0 c₀ (by
      have := famMovB_reception
      push_cast
      exact this) (hC₁ j).2
  have hrE₁ : |movReading ((Q : ℝ) * k) ((CE₁ : ℝ) * (2 * Real.pi / (16 / (Q : ℝ)))) 8
      - (16 / 5 * (((5120 : ℕ) : ℝ) * Q * k) - 3 / 4 * 8 * (1024 * ((Q : ℝ) * k)))|
      ≤ 52 * Q :=
    family_mov_reading_le hQ0 8 (by
      have := famMovB_fifth
      push_cast
      exact this) hCE₁b
  have hr₂ : ∀ (j : Fin 4) (c₀ : ℝ),
      |movReading ((Q : ℝ) * k) ((C₂ j : ℝ) * (2 * Real.pi / (16 / (Q : ℝ)))) c₀
        - (16 / 5 * (((4800 : ℕ) : ℝ) * Q * k) - 3 / 4 * c₀ * (1024 * ((Q : ℝ) * k)))|
        ≤ 52 * Q := fun j c₀ =>
    family_mov_reading_le hQ0 c₀ (by
      have := famMovB_later_reception
      push_cast
      exact this) (hC₂ j).2
  have hrE₂ : |movReading ((Q : ℝ) * k) ((CE₂ : ℝ) * (2 * Real.pi / (16 / (Q : ℝ)))) (7 / 2)
      - (16 / 5 * (((6080 : ℕ) : ℝ) * Q * k) - 3 / 4 * (7 / 2) * (1024 * ((Q : ℝ) * k)))|
      ≤ 52 * Q :=
    family_mov_reading_le hQ0 (7 / 2) (by
      have := famMovB_later_fifth
      push_cast
      exact this) hCE₂b
  have hnear₁ : FiveReadingsNear
      ![movReading ((Q : ℝ) * k) ((C₁ 0 : ℝ) * (2 * Real.pi / (16 / (Q : ℝ)))) 6,
        movReading ((Q : ℝ) * k) ((C₁ 1 : ℝ) * (2 * Real.pi / (16 / (Q : ℝ)))) (-9),
        movReading ((Q : ℝ) * k) ((C₁ 2 : ℝ) * (2 * Real.pi / (16 / (Q : ℝ)))) (-9),
        movReading ((Q : ℝ) * k) ((C₁ 3 : ℝ) * (2 * Real.pi / (16 / (Q : ℝ)))) 1,
        movReading ((Q : ℝ) * k) ((CE₁ : ℝ) * (2 * Real.pi / (16 / (Q : ℝ)))) 8]
      (movDists ((Q : ℝ) * k)) 0 (52 * Q) := by
    intro i
    fin_cases i
    · exact (show |movReading ((Q : ℝ) * k) ((C₁ 0 : ℝ) * (2 * Real.pi / (16 / (Q : ℝ)))) 6
          - 0 - 1024 * ((Q : ℝ) * k) * (15 / 2)| ≤ 52 * Q by
        convert hr₁ 0 6 using 2
        push_cast
        ring)
    · exact (show |movReading ((Q : ℝ) * k) ((C₁ 1 : ℝ) * (2 * Real.pi / (16 / (Q : ℝ)))) (-9)
          - 0 - 1024 * ((Q : ℝ) * k) * (75 / 4)| ≤ 52 * Q by
        convert hr₁ 1 (-9) using 2
        push_cast
        ring)
    · exact (show |movReading ((Q : ℝ) * k) ((C₁ 2 : ℝ) * (2 * Real.pi / (16 / (Q : ℝ)))) (-9)
          - 0 - 1024 * ((Q : ℝ) * k) * (75 / 4)| ≤ 52 * Q by
        convert hr₁ 2 (-9) using 2
        push_cast
        ring)
    · exact (show |movReading ((Q : ℝ) * k) ((C₁ 3 : ℝ) * (2 * Real.pi / (16 / (Q : ℝ)))) 1
          - 0 - 1024 * ((Q : ℝ) * k) * (45 / 4)| ≤ 52 * Q by
        convert hr₁ 3 1 using 2
        push_cast
        ring)
    · exact (show |movReading ((Q : ℝ) * k) ((CE₁ : ℝ) * (2 * Real.pi / (16 / (Q : ℝ)))) 8
          - 0 - 1024 * ((Q : ℝ) * k) * 10| ≤ 52 * Q by
        convert hrE₁ using 2
        push_cast
        ring)
  have hnear₂ : FiveReadingsNear
      ![movReading ((Q : ℝ) * k) ((C₂ 0 : ℝ) * (2 * Real.pi / (16 / (Q : ℝ)))) (3 / 2),
        movReading ((Q : ℝ) * k) ((C₂ 1 : ℝ) * (2 * Real.pi / (16 / (Q : ℝ)))) (-27 / 2),
        movReading ((Q : ℝ) * k) ((C₂ 2 : ℝ) * (2 * Real.pi / (16 / (Q : ℝ)))) (-27 / 2),
        movReading ((Q : ℝ) * k) ((C₂ 3 : ℝ) * (2 * Real.pi / (16 / (Q : ℝ)))) (-7 / 2),
        movReading ((Q : ℝ) * k) ((CE₂ : ℝ) * (2 * Real.pi / (16 / (Q : ℝ)))) (7 / 2)]
      (movDists ((Q : ℝ) * k)) (6528 * ((Q : ℝ) * k)) (52 * Q) := by
    intro i
    fin_cases i
    · exact (show |movReading ((Q : ℝ) * k) ((C₂ 0 : ℝ) * (2 * Real.pi / (16 / (Q : ℝ)))) (3 / 2)
          - 6528 * ((Q : ℝ) * k) - 1024 * ((Q : ℝ) * k) * (15 / 2)| ≤ 52 * Q by
        convert hr₂ 0 (3 / 2) using 2
        push_cast
        ring)
    · exact (show |movReading ((Q : ℝ) * k) ((C₂ 1 : ℝ) * (2 * Real.pi / (16 / (Q : ℝ)))) (-27 / 2)
          - 6528 * ((Q : ℝ) * k) - 1024 * ((Q : ℝ) * k) * (75 / 4)| ≤ 52 * Q by
        convert hr₂ 1 (-27 / 2) using 2
        push_cast
        ring)
    · exact (show |movReading ((Q : ℝ) * k) ((C₂ 2 : ℝ) * (2 * Real.pi / (16 / (Q : ℝ)))) (-27 / 2)
          - 6528 * ((Q : ℝ) * k) - 1024 * ((Q : ℝ) * k) * (75 / 4)| ≤ 52 * Q by
        convert hr₂ 2 (-27 / 2) using 2
        push_cast
        ring)
    · exact (show |movReading ((Q : ℝ) * k) ((C₂ 3 : ℝ) * (2 * Real.pi / (16 / (Q : ℝ)))) (-7 / 2)
          - 6528 * ((Q : ℝ) * k) - 1024 * ((Q : ℝ) * k) * (45 / 4)| ≤ 52 * Q by
        convert hr₂ 3 (-7 / 2) using 2
        push_cast
        ring)
    · exact (show |movReading ((Q : ℝ) * k) ((CE₂ : ℝ) * (2 * Real.pi / (16 / (Q : ℝ)))) (7 / 2)
          - 6528 * ((Q : ℝ) * k) - 1024 * ((Q : ℝ) * k) * 10| ≤ 52 * Q by
        convert hrE₂ using 2
        push_cast
        ring)
  exact ⟨C₁, C₂, CE₁, CE₂, ⟨fun j => (hC₁ j).1, hCE₁, fun j => (hC₂ j).1, hCE₂⟩, hnear₁, hnear₂⟩

end Charts

end CSD.RecordLayer

end
