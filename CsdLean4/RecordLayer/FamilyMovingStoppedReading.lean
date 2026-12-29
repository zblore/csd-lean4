/-
Copyright (c) 2026 Zayn Blore. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zayn Blore
-/
module

public import CsdLean4.RecordLayer.FamilyRestStoppedReading

/-!
# A moving clock of the family, stopped by the record of the messenger's arrival

**Category:** 7-SigmaLayer (the record layer). BACKLOG #448 (SP2, item (b): a reading
triggered by a record, for the charts' readings), #447. Assumptions UA-18 (c′), UA-20,
UA-22 (d); no new assumption.

`torus_family_moving_count` (UD-344) reads a moving clock of the family at a flow time chosen
in a window about its meeting with the messenger. Here the same clock, started at the same
site, with the same messenger, is read by a pointer that a detector pointer switches off.

* `famMovRate`, `famMovAmp` — the moving clock's rate and the reading's amplitude;
* `famMovClock_swing` — the rate is `(4/5)(16/Q)` within one part in `10⁶ k`, the amplitude
  is in `[6/25, 1/4]`, and the reading swings within `1/1000` of `Amp (1 − cos R t)` up to
  `6144 Q k`;
* `torus_family_moving_obs` — the detector's expectation for the messenger `j` and the moving
  clock started at `Q k · c`: at most `2/(10⁶ k)` up to `T − T/(D k)`, at least
  `1 − 2/(10⁶ k)` on `[T − T/(W k), T + T/(W k)]`;
* `MovStopFacts`, `movStopFacts_translate` — the three recorded facts, and their invariance
  under a common translation;
* `famStopB` — the bound, in units of `Q`, on the stopped count;
* ★★★ `torus_family_moving_stopped_reading` — **with `T = τ Q k`, a lead `D` and a window `W`
  with `10 W ≤ 78 D` and `W ≤ 50000`: there is an open set of starts around the prepared one
  from each of which, at every `t` in `[T + T/(W k), T + (11/10) T/(W k)]`, "the detector
  pointer counted `0` at `T − T/(D k)`", "it counted `1` at `T + (11/10) T/(W k)`" and "the
  reading pointer counted `n` at `t`" are recorded facts of the one run, and `n` rest ticks
  `2π/(16/Q)` are within `Q · famStopB τ D W` of `(4/5) T`**;
* `family_stop_reading_le` — the corrected reading is then within `52 Q` when
  `famStopB τ D W ≤ 13`.

## Exact scope

* **The lead and the window must be within a factor `7.8`** for the detector pointer to show
  the record before the window can open again; UD-344's uniform `D` and `W` do not meet this,
  so each clock is given its own, with the axis `i₀` on which it starts farthest.
* **The detector's strength is `23 W/(500 τ Q)`**, chosen for the arrival time and the
  window: supplied.
* **The frozen count is stated on a stretch of length `T/(10 W k)`.**
* **One clock, one run, one arena of three pointers**; open set with no radius. The
  estimates of the gate's geometry are UD-344's, repeated for the detector.

References: `specs/BACKLOG.md` #448, #447; `specs/operational-spacetime-architecture.md`
(§10, SP2 task 3); `specs/unified-record-spacetime-plan.md` (UA-18, UA-20, UA-22, UD-344,
UD-390, UD-520, UD-521); `RecordLayer/RecordStoppedReading.lean` (`record_stops_reading`,
`torus_moving_gate_obs`); `RecordLayer/UnifiedTorusMovingFamily.lean`
(`torus_family_moving_count`, `fam_near_bound`, `fam_apart_bound`);
`RecordLayer/UnifiedTorusDeviceSwing.lean` (`flatDevice_swing`); `specs/future-work.md`.
-/

@[expose] public section

noncomputable section

open CSD.SigmaLayer
open CSD.CV CSD.LF4 CSD.LF2 Projectivization Matrix.UnitaryGroup MeasureTheory NormedSpace Set
open scoped Manifold ContDiff Matrix Matrix.Norms.L2Operator LinearAlgebra.Projectivization
open scoped Topology Kronecker RealInnerProductSpace

namespace CSD.RecordLayer

/-- **The moving clock's rate**: the splitting of its two levels at the centre of its window
of momenta. -/
def famMovRate (Q k : ℕ) : ℝ :=
  latticeED 2 (famMovMu k + 16 / (Q : ℝ)) (famMom k 0) - latticeED 2 (famMovMu k) (famMom k 0)

/-- **The amplitude of the moving clock's reading** for the strength `16/(10 Q)`. -/
def famMovAmp (L Q k : ℕ) [NeZero L] : ℝ :=
  -2 * -(16 / (10 * (Q : ℝ)))
    * flatAlignD (fun i : Fin 3 => pauli 0 ⊗ₖ pauli i)
      (pauli 2 ⊗ₖ (1 : Matrix (Fin 2) (Fin 2) ℂ)) L 2 (famMovMu k)
      (famMovMu k + 16 / (Q : ℝ)) chartSpinor (fastLo Q 0) (fun _ : Fin 3 => famDevN k)
    / famMovRate Q k

/-- The bound, in units of `Q`, on a stopped moving clock's count: the lead and the window,
three and a half ticks, the lead again at the clock's rate, and the rate's error. -/
def famStopB (τ D W : ℝ) : ℝ :=
  2 * Real.pi * (99 / 10 * τ * (1 / D + 1 / W) + 7 / 2) / 16 + 4 / 5 * τ / D + τ / 10 ^ 6

/-- **A stopped moving reading, as a length**: within `52 Q` of
`4 · (4/5) τ Q k − (3/4) c₀ · 1024 Q k` when `famStopB τ D W ≤ 13`. -/
theorem family_stop_reading_le {Q k τ D W N : ℕ} (hQ : 0 < (Q : ℝ)) (c₀ : ℝ)
    (hB : famStopB τ D W ≤ 13)
    (h : |(N : ℝ) * (2 * Real.pi / (16 / (Q : ℝ))) - 4 / 5 * ((τ : ℝ) * Q * k)|
      ≤ Q * famStopB τ D W) :
    |movReading ((Q : ℝ) * k) ((N : ℝ) * (2 * Real.pi / (16 / (Q : ℝ)))) c₀
      - (16 / 5 * ((τ : ℝ) * Q * k) - 3 / 4 * c₀ * (1024 * ((Q : ℝ) * k)))| ≤ 52 * Q := by
  have e : movReading ((Q : ℝ) * k) ((N : ℝ) * (2 * Real.pi / (16 / (Q : ℝ)))) c₀
      - (16 / 5 * ((τ : ℝ) * Q * k) - 3 / 4 * c₀ * (1024 * ((Q : ℝ) * k)))
      = 4 * ((N : ℝ) * (2 * Real.pi / (16 / (Q : ℝ))) - 4 / 5 * ((τ : ℝ) * Q * k)) := by
    unfold movReading
    ring
  rw [e, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 4)]
  have := mul_le_mul_of_nonneg_left hB hQ.le
  linarith

section Mov

variable {L : ℕ} [NeZero L]

set_option maxHeartbeats 3200000 in
/-- **The moving clock's rate, amplitude and swing.** The rate is between `(4/5)(16/Q)` and
`(4/5 + 1/(10⁶ k))(16/Q)`; the amplitude is in `[6/25, 1/4]`; up to the flow time `6144 Q k` the
reading's accumulated swing is within `1/1000` of `Amp (1 − cos R t)`. -/
theorem famMovClock_swing {Q k : ℕ} (hk : 1 ≤ k) (hQ : 10 ^ 40 * k ^ 8 ≤ Q)
    (hL : L = 65536 * Q * k) :
    4 / 5 * (16 / (Q : ℝ)) ≤ famMovRate Q k
      ∧ famMovRate Q k ≤ (4 / 5 + 1 / (10 ^ 6 * (k : ℝ))) * (16 / (Q : ℝ))
      ∧ 6 / 25 ≤ famMovAmp L Q k ∧ famMovAmp L Q k ≤ 1 / 4
      ∧ ∀ t, 0 ≤ t → t ≤ 6144 * (Q : ℝ) * k →
        |-2 * -(16 / (10 * (Q : ℝ))) * (∫ u in (0 : ℝ)..t, arenaObs (levelSwap (MsgIdx L))
              (arenaKick (idxFreeU (famClockH_isHermitian L Q k) u) (famDevRay hk hQ hL)))
          - famMovAmp L Q k * (1 - Real.cos (famMovRate Q k * t))| ≤ 1 / 1000 := by
  unfold famMovAmp famMovRate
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
  refine ⟨hRlo, hRhi, hAl, hAu, fun t ht0 htT => ?_⟩
  refine (flatDevice_swing (L := L) cliffordThree chartSpinor_fixed star_chartSpinor_dotProduct
    (J := 2) hμ (by linarith : famMovMu k ≤ famMovMu k + 16 / (Q : ℝ)) (fastLo Q 0)
    (Nw := fun _ => famDevN k) (fun _ => by unfold famDevN; positivity)
    (fun _ => famDevN_lt hk hQ hL) (famMom k 0)
    (w := 3 * (((famDevN k : ℕ) : ℝ) * (2 * Real.pi / L)))
    (fun m hm => by
      rw [Fin.sum_univ_three]
      linarith [hwd m hm 0, hwd m hm 1, hwd m hm 2])
    hR.ne' (-(16 / (10 * (Q : ℝ)))) ht0).trans ?_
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
  have h4 : t ^ 2 ≤ (6144 * (Q : ℝ) * k) ^ 2 := pow_le_pow_left₀ ht0 htT 2
  have h5 := mul_le_mul (mul_le_mul_of_nonneg_left h3 hg0.le) h4 (sq_nonneg _)
    (by positivity)
  refine h5.trans ?_
  have h6 : 16 / (10 * (Q : ℝ)) * (1 * (16 * (16 / (Q : ℝ)) * (10 ^ 6 * (k : ℝ) ^ 2)
        * (3 * (10 ^ 20 * (k : ℝ) ^ 3 * (2 * Real.pi / L))))) * (6144 * (Q : ℝ) * k) ^ 2
      = 16 / 10 * 16 * 16 * 10 ^ 6 * 3 * 10 ^ 20 * (6144 : ℝ) ^ 2
        * (2 * Real.pi / L * (k : ℝ) ^ 7) := by
    field_simp
  rw [h6]
  have h7 : 2 * Real.pi / L * (k : ℝ) ^ 7 ≤ 1 / 10 ^ 44 := by
    have : (k : ℝ) ^ 7 ≤ (k : ℝ) ^ 9 := pow_le_pow_right₀ hk1 (by norm_num)
    nlinarith
  have h9 := mul_le_mul_of_nonneg_left h7
    (by norm_num : (0 : ℝ) ≤ 16 / 10 * 16 * 16 * 10 ^ 6 * 3 * 10 ^ 20 * (6144 : ℝ) ^ 2)
  refine h9.trans ?_
  norm_num

set_option maxHeartbeats 4000000 in
/-- **The messenger `j` and a moving clock of the family, at the detector.** The clock started
at `Q k · c` with `famRelV j · τ = c`, so that they meet at `T = τ Q k`; the lead `D` and the
window `W` constrained by the gate's geometry (`fam_apart_bound`, `fam_near_bound`). The
projector "within `π/(20000 k)` on every axis" has expectation at most `2/(10⁶ k)` up to
`T − T/(D k)` and at least `1 − 2/(10⁶ k)` on `[T − T/(W k), T + T/(W k)]`. -/
theorem torus_family_moving_obs {Q k τ D W : ℕ} (hk : 1 ≤ k) (hQ : 10 ^ 40 * k ^ 8 ≤ Q)
    (hL : L = 65536 * Q * k) (j : Fin 4) (cv : Fin 3 → ℤ)
    (hτ0 : 0 < τ) (hτ : τ ≤ 6144) (hcv : ∀ l, famRelV j l * τ = (cv l : ℝ))
    (hsn : ∀ l, 60000 * (|(cv l : ℝ)| / W + 152 * τ / 10 ^ 7) ≤ 32768)
    (i₀ : Fin 3) (hci : |(cv i₀ : ℝ)| ≤ 30000) (hD1 : 1 ≤ D) (hDW : D ≤ W) (hW : 1000 ≤ W)
    (hap : 32768 < 12000 * (|(cv i₀ : ℝ)| / D - 151 * τ / 10 ^ 7)) :
    (∀ s, 0 ≤ s → s ≤ (τ : ℝ) * Q * k - (τ : ℝ) * Q * k / (D * k) →
        arenaObs (coincProj (Prod.fst : MsgIdx L → Fin 3 → ZMod L)
            (shiftedDeviceSiteD (S := Fin 2 × Fin 2) (famMovSite L Q k cv))
            (torusNear L (fun _ => Real.pi / (20000 * k))))
          (prodRay (arenaKick (idxFreeU (famMsgH_isHermitian L k) s)
              (Projectivization.mk ℂ (famVec L Q k j) (famVec_ne_zero hk hQ hL j)))
            (arenaKick (idxFreeU (famClockH_isHermitian L Q k) s) (famDevRay hk hQ hL)))
          ≤ 2 / (10 ^ 6 * (k : ℝ)))
      ∧ ∀ s, (τ : ℝ) * Q * k - (τ : ℝ) * Q * k / (W * k) ≤ s →
        s ≤ (τ : ℝ) * Q * k + (τ : ℝ) * Q * k / (W * k) →
        1 - 2 / (10 ^ 6 * (k : ℝ))
          ≤ arenaObs (coincProj (Prod.fst : MsgIdx L → Fin 3 → ZMod L)
            (shiftedDeviceSiteD (S := Fin 2 × Fin 2) (famMovSite L Q k cv))
            (torusNear L (fun _ => Real.pi / (20000 * k))))
          (prodRay (arenaKick (idxFreeU (famMsgH_isHermitian L k) s)
              (Projectivization.mk ℂ (famVec L Q k j) (famVec_ne_zero hk hQ hL j)))
            (arenaKick (idxFreeU (famClockH_isHermitian L Q k) s) (famDevRay hk hQ hL))) := by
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
  have hwd := abs_angleZD_window_le (L := L) (fastLo Q 0) (famMom k 0)
    (fun l => famMom_eq_angle hk hQ1 hL 0 l) (famDevN k)
  -- the relative velocity and the site
  have hcosval : ∀ (θ : ℝ) (i : Fin 3),
      Real.cos (θ - 2 * Real.pi * ((famMovSite L Q k cv i).val : ℝ) / L)
        = Real.cos (θ - 2 * Real.pi * ((((Q * k : ℕ) : ℤ) * cv i : ℤ) : ℝ) / L) :=
    fun θ i => cos_sub_intCast_val _ θ
  have hrel : ∀ (s : ℝ) (i : Fin 3),
      2 * Real.pi / L * groupVelD 2 (famMu k) (famMom k j) i * s
        - 2 * Real.pi / L * groupVelD 2 (famMovMu k) (famMom k 0) i * s
        - 2 * Real.pi * ((((Q * k : ℕ) : ℤ) * cv i : ℤ) : ℝ) / L
      = (groupVelD 2 (famMu k) (famMom k j) i - groupVelD 2 (famMovMu k) (famMom k 0) i
            - famRelV j i) * (Real.pi / 32768 * (s / (Q * k)))
        + famRelV j i * (Real.pi / 32768 * (s / (Q * k) - τ)) := fun s i => by
    have e1a : 2 * Real.pi * ((((Q * k : ℕ) : ℤ) * cv i : ℤ) : ℝ) / L
        = Real.pi / 32768 * (cv i : ℝ) := by
      rw [hLr]
      push_cast
      field_simp
      ring
    have e1 : 2 * Real.pi * ((((Q * k : ℕ) : ℤ) * cv i : ℤ) : ℝ) / L
        = famRelV j i * (Real.pi / 32768 * τ) := by
      rw [e1a, ← hcv i]
      ring
    rw [e1]
    linear_combination (groupVelD 2 (famMu k) (famMom k j) i
      - groupVelD 2 (famMovMu k) (famMom k 0) i) * hxs' s
  have hsplit : ∀ (s : ℝ) (i : Fin 3),
      2 * Real.pi / L * groupVelD 2 (famMu k) (famMom k j) i * s
        - (2 * Real.pi / L * groupVelD 2 (famMovMu k) (famMom k 0) i * s
          + 2 * Real.pi * ((famMovSite L Q k cv i).val : ℝ) / L)
      = 2 * Real.pi / L * groupVelD 2 (famMu k) (famMom k j) i * s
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
  have hμ1 : 0 < famMovMu k + 16 / (Q : ℝ) := by linarith
  have hδπ : Real.pi / (60000 * k) ≤ Real.pi := by
    rw [div_le_iff₀ (by positivity)]
    nlinarith
  have hlev0 : ∀ s : ℝ, 0 ≤ s → s ≤ T + T / (W * k) → ∀ i : Fin 3,
      Real.cos (Real.pi / (60000 * k) - Real.pi / (120000 * k))
        ≤ Real.cos (2 * Real.pi / L * groupVelD 2 (famMovMu k) (famMom k 0) i * s
          - 2 * Real.pi / L * groupVelD 2 (famMovMu k) (famMom k 0) i * s) := fun s _ _ i => by
    simp only [sub_self, Real.cos_zero]
    exact Real.cos_le_one _
  have hlev1 : ∀ s : ℝ, 0 ≤ s → s ≤ T + T / (W * k) → ∀ i : Fin 3,
      Real.cos (Real.pi / (60000 * k) - Real.pi / (120000 * k))
        ≤ Real.cos (2 * Real.pi / L * groupVelD 2 (famMovMu k + 16 / (Q : ℝ)) (famMom k 0) i * s
          - 2 * Real.pi / L * groupVelD 2 (famMovMu k) (famMom k 0) i * s) := fun s hs0 hs i => by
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
    linarith
  have hbox : ∀ s, 0 ≤ s → s ≤ T + T / (W * k) →
      1 - ∑ k' ∈ torusArcBox L
            (fun i => 2 * Real.pi / L * groupVelD 2 (famMovMu k) (famMom k 0) i * s
              + 2 * Real.pi * ((famMovSite L Q k cv i).val : ℝ) / L)
            (fun _ => Real.pi / (60000 * k)),
          arenaObs (siteSel (shiftedDeviceSiteD (S := Fin 2 × Fin 2) (famMovSite L Q k cv)) k')
            (arenaKick (idxFreeU (famClockH_isHermitian L Q k) s) (famDevRay hk hQ hL))
        ≤ 1 / (10 ^ 6 * (k : ℝ)) := fun s hs0 hs => by
    rw [sum_arenaObs_siteSel_shiftedDeviceSiteD]
    have hb := one_sub_sum_arenaObs_torusArcBox_flatDevice_le (L := L) cliffordThree
      chartSpinor_fixed star_chartSpinor_dotProduct (J := 2) hμ hμ1 (fastLo Q 0)
      (Nw := fun _ => famDevN k) (fun _ => by unfold famDevN; positivity)
      (fun _ => famDevN_lt hk hQ hL) (famMom k 0)
      (wk := fun _ => ((famDevN k : ℕ) : ℝ) * (2 * Real.pi / L)) (fun _ => by positivity) hwd
      (δ := fun _ => Real.pi / (120000 * k)) (δ' := fun _ => Real.pi / (60000 * k))
      (fun _ => by positivity) (fun _ => hγd) (fun _ => hδ'd) (fun _ => hδπ) hs0
      (hlev0 s hs0 hs) (hlev1 s hs0 hs)
    have a2 := flatTailD_famDev_le hk hQ hL (μ := famMovMu k) hμlo hs0 (hs.trans htc7)
    have a3 := flatTailD_famDev_le hk hQ hL (μ := famMovMu k + 16 / (Q : ℝ))
      (by linarith) hs0 (hs.trans htc7)
    exact hb.trans (by linarith)
  have hapart : ∀ s, 0 ≤ s → s ≤ T - T / (D * k) → ∃ i : Fin 3,
      Real.cos (2 * Real.pi / L * groupVelD 2 (famMu k) (famMom k j) i * s
          - (2 * Real.pi / L * groupVelD 2 (famMovMu k) (famMom k 0) i * s
            + 2 * Real.pi * ((famMovSite L Q k cv i).val : ℝ) / L))
        < Real.cos (Real.pi / (20000 * k) + 2 * (Real.pi / (60000 * k))) :=
      fun s hs0 hs => ⟨i₀, by
      have hy0 : 0 ≤ s / ((Q : ℝ) * k) := div_nonneg hs0 hQk.le
      have hy : s / ((Q : ℝ) * k) ≤ τ - τ / (D * k) := by
        rw [div_le_iff₀ hQk]
        have e : ((τ : ℝ) - τ / (D * k)) * (Q * k) = T - T / (D * k) := by
          rw [hT]
          ring
        linarith
      obtain ⟨h1, h2⟩ := fam_apart_bound hk1 (fam_rel_le hk j i₀) (hcv i₀) hτ0r hτr
        hci hD1r hap hy0 hy
      rw [hsplit, hcosval, hrel s i₀, ← Real.cos_abs
        ((groupVelD 2 (famMu k) (famMom k j) i₀ - groupVelD 2 (famMovMu k) (famMom k 0) i₀
            - famRelV j i₀) * (Real.pi / 32768 * (s / (Q * k)))
          + famRelV j i₀ * (Real.pi / 32768 * (s / (Q * k) - τ)))]
      exact Real.cos_lt_cos_of_nonneg_of_le_pi (by positivity) h2 h1⟩
  have hnear : ∀ s, T - T / (W * k) ≤ s → s ≤ T + T / (W * k) → ∀ i : Fin 3,
      Real.cos (Real.pi / (20000 * k) - 2 * (Real.pi / (60000 * k)))
        ≤ Real.cos (2 * Real.pi / L * groupVelD 2 (famMu k) (famMom k j) i * s
          - (2 * Real.pi / L * groupVelD 2 (famMovMu k) (famMom k 0) i * s
            + 2 * Real.pi * ((famMovSite L Q k cv i).val : ℝ) / L)) := fun s hbs hs i => by
    have hy : |s / ((Q : ℝ) * k) - τ| ≤ τ / (W * k) := by
      have e : s / ((Q : ℝ) * k) - τ = (s - T) / (Q * k) := by
        rw [hT]
        field_simp
      have e2 : (τ : ℝ) / (W * k) * (Q * k) = T / (W * k) := by
        rw [hT]
        ring
      rw [e, abs_div, abs_of_pos hQk, div_le_iff₀ hQk, e2, abs_le]
      constructor <;> linarith
    have h1 := fam_near_bound hk1 (fam_rel_le hk j i) (hcv i) hτ0r hWr (hsn i) hy
    rw [hsplit, hcosval, hrel s i, ← Real.cos_abs
      ((groupVelD 2 (famMu k) (famMom k j) i - groupVelD 2 (famMovMu k) (famMom k 0) i
          - famRelV j i) * (Real.pi / 32768 * (s / (Q * k)))
        + famRelV j i * (Real.pi / 32768 * (s / (Q * k) - τ)))]
    exact Real.cos_le_cos_of_nonneg_of_le_pi (abs_nonneg _) hwπ' h1
  exact torus_moving_gate_obs (shiftedDeviceSiteD (S := Fin 2 × Fin 2) (famMovSite L Q k cv))
    cliffordThree chartSpinor_fixed star_chartSpinor_dotProduct (J := 2) (μ := famMu k)
    (famMu_pos hk) (famClockH_isHermitian L Q k) (fastLo Q j) (Nw := fun _ => famN k)
    (fun _ => by unfold famN; positivity) (fun _ => famN_lt hk hQ hL) (famMom k j)
    (wk := fun _ => ((famN k : ℕ) : ℝ) * (2 * Real.pi / L)) (fun _ => by positivity) hwk
    (famPacket_ne_zero hk hQ hL j) (famDevRay hk hQ hL)
    (w := fun _ => Real.pi / (20000 * k)) (δ := fun _ => Real.pi / (60000 * k))
    (y := fun s i => 2 * Real.pi / L * groupVelD 2 (famMovMu k) (famMom k 0) i * s
      + 2 * Real.pi * ((famMovSite L Q k cv i).val : ℝ) / L)
    (fun _ => by positivity) (fun _ => hγ) (fun _ => hw2) (fun _ => hwπ)
    (ε := 2 / (10 ^ 6 * (k : ℝ))) (εc := 1 / (10 ^ 6 * (k : ℝ))) (ta := T - T / (D * k))
    (tb := T - T / (W * k)) (tc := T + T / (W * k))
    (by
      have a1 := flatTailD_fam_le hk hQ hL (τ := T + T / (W * k)) (by positivity) htc7
      have e : (2 : ℝ) / (10 ^ 6 * k) = 1 / (10 ^ 6 * k) + 1 / (10 ^ 6 * k) := by ring
      rw [e]
      linarith)
    hta0 (by linarith) (by
      have : 0 ≤ T / (W * k) := by positivity
      linarith) hbox hapart hnear

/-! ### The stopped reading -/

set_option synthInstance.maxSize 4096 in
/-- **The three recorded facts for a moving clock of the family** started at `x₀`, the
messenger's place read through `σ`, the meeting at `T = τ Q k`, the lead `D` and the window
`W`: "the detector pointer counted `0` at `T − T/(D k)`", "it counted `1` at
`T + (11/10) T/(W k)`", "the reading pointer counted `n` at `t`". The detector's strength is
`23 W/(500 τ Q)`. -/
def MovStopFacts (L Q k τ D W : ℕ) (σ : MsgIdx L → Fin 3 → ZMod L)
    (x₀ : Fin 3 → ZMod L) {N : ℕ} (e : MsgIdx L × ChartIdx L ≃ Fin (N + 1)) (z : TriSigma N)
    (t : ℝ) (n : ℕ) : Prop :=
  StopFacts e (compositeH (famMsgH L k) (famClockH L Q k))
    (coincProj σ (shiftedDeviceSiteD (S := Fin 2 × Fin 2) x₀)
      (torusNear L (fun _ => Real.pi / (20000 * k))))
    ((1 : Matrix (MsgIdx L) (MsgIdx L) ℂ) ⊗ₖ levelSwap (MsgIdx L))
    (23 * (W : ℝ) / (500 * ((τ : ℝ) * Q))) (16 / (10 * (Q : ℝ))) z
    ((τ : ℝ) * Q * k - (τ : ℝ) * Q * k / (D * k))
    ((τ : ℝ) * Q * k + 11 / 10 * ((τ : ℝ) * Q * k / (W * k))) t n

set_option synthInstance.maxSize 4096 in
/-- **A messenger prepared at `s` and the clock started at `c + s`** give the facts of the
messenger at the origin and the clock started at `c`. -/
theorem movStopFacts_translate (Q k τ D W : ℕ) {c c' s : Fin 3 → ZMod L} (h : c' = c + s)
    {N : ℕ} (e : MsgIdx L × ChartIdx L ≃ Fin (N + 1)) (z : TriSigma N) (t : ℝ) (n : ℕ) :
    MovStopFacts L Q k τ D W (fun p : MsgIdx L => p.1 + s) c' e z t n
      ↔ MovStopFacts L Q k τ D W Prod.fst c e z t n := by
  unfold MovStopFacts
  rw [coincProj_translate_sites (S := Fin 2 × Fin 2) (fun _ : Fin 3 => Real.pi / (20000 * k))
    (τ := shiftedDeviceSiteD (S := Fin 2 × Fin 2) c)
    (τ' := shiftedDeviceSiteD (S := Fin 2 × Fin 2) c') (s := s)
    (fun q => by simp only [shiftedDeviceSiteD]; rw [h, add_assoc])]

set_option maxHeartbeats 3200000 in
set_option synthInstance.maxSize 4096 in
/-- ★★★ **A moving clock of the family, stopped by the record of the meeting.** The family's
messenger `j` with the moving clock started at `Q k · c`, `famRelV j · τ = c`; a detector
pointer on "the messenger is within `π/(20000 k)` of the clock" and a reading pointer on the
clock's level swap through a window of the detector pointer's angle; one energy. The lead `D`
and the window `W` as in `torus_family_moving_obs`, with `10 W ≤ 78 D` and `W ≤ 50000`. With
`T = τ Q k` there is an open set of starts around the prepared one from each of which, at
every `t` in `[T + T/(W k), T + (11/10) T/(W k)]`, the three facts of `MovStopFacts` are
recorded in the one run for some `n`, and `n` rest ticks `2π/(16/Q)` are within
`Q · famStopB τ D W` of `(4/5) T`. -/
theorem torus_family_moving_stopped_reading {Q k τ D W : ℕ} (hk : 1 ≤ k)
    (hQ : 10 ^ 40 * k ^ 8 ≤ Q) (hL : L = 65536 * Q * k) (j : Fin 4) (cv : Fin 3 → ℤ)
    (hτ0 : 0 < τ) (hτ : τ ≤ 6144) (hcv : ∀ l, famRelV j l * τ = (cv l : ℝ))
    (hsn : ∀ l, 60000 * (|(cv l : ℝ)| / W + 152 * τ / 10 ^ 7) ≤ 32768)
    (i₀ : Fin 3) (hci : |(cv i₀ : ℝ)| ≤ 30000) (hD1 : 1 ≤ D) (hDW : D ≤ W) (hW : 1000 ≤ W)
    (hW5 : W ≤ 50000) (hWD : 10 * W ≤ 78 * D)
    (hap : 32768 < 12000 * (|(cv i₀ : ℝ)| / D - 151 * τ / 10 ^ 7)) {N : ℕ}
    (e : MsgIdx L × ChartIdx L ≃ Fin (N + 1)) :
    ∃ U : Set (TriSigma N), IsOpen U
      ∧ stopStart e (prodRay (Projectivization.mk ℂ (famVec L Q k j) (famVec_ne_zero hk hQ hL j))
          (famDevRay hk hQ hL)) ∈ U
      ∧ ∀ z ∈ U, ∀ t, (τ : ℝ) * Q * k + (τ : ℝ) * Q * k / (W * k) ≤ t →
          t ≤ (τ : ℝ) * Q * k + 11 / 10 * ((τ : ℝ) * Q * k / (W * k)) → ∃ n : ℕ,
          MovStopFacts L Q k τ D W Prod.fst (famMovSite L Q k cv) e z t n
            ∧ |(n : ℝ) * (2 * Real.pi / (16 / (Q : ℝ))) - 4 / 5 * ((τ : ℝ) * Q * k)|
              ≤ Q * famStopB τ D W := by
  have hk1 : (1 : ℝ) ≤ k := by exact_mod_cast hk
  have hk0 : (0 : ℝ) < k := by linarith
  have hQ0 : (0 : ℝ) < Q := one_Q_pos hk hQ
  have hτr : (τ : ℝ) ≤ 6144 := by exact_mod_cast hτ
  have hτ0r : (0 : ℝ) < τ := by exact_mod_cast hτ0
  have hD0 : (0 : ℝ) < D := by
    have : (1 : ℝ) ≤ D := by exact_mod_cast hD1
    linarith
  have hDWr : (D : ℝ) ≤ W := by exact_mod_cast hDW
  have hW0 : (0 : ℝ) < W := by linarith
  have hW5r : (W : ℝ) ≤ 50000 := by exact_mod_cast hW5
  have hWDr : (W : ℝ) / D ≤ 78 / 10 := by
    rw [div_le_iff₀ hD0]
    have : (10 : ℝ) * W ≤ 78 * D := by exact_mod_cast hWD
    linarith
  have hu0 : (0 : ℝ) < τ * Q := by positivity
  have huk : (τ : ℝ) * Q ≤ τ * Q * k := le_mul_of_one_le_right hu0.le hk1
  have huD : (τ : ℝ) * Q / D ≤ τ * Q := div_le_self hu0.le (by exact_mod_cast hD1)
  have huW : (0 : ℝ) < τ * Q / W := by positivity
  have huWD : (τ : ℝ) * Q / W ≤ τ * Q / D :=
    div_le_div_of_nonneg_left hu0.le hD0 hDWr
  have eD : (τ : ℝ) * Q * k / (D * k) = τ * Q / D := by field_simp
  have eW : (τ : ℝ) * Q * k / (W * k) = τ * Q / W := by field_simp
  have hΔ0 : (0 : ℝ) < 16 / (Q : ℝ) := by positivity
  obtain ⟨hRlo, hRhi, hAl, hAu, hsw⟩ := famMovClock_swing (L := L) hk hQ hL
  have hR0 : 0 < famMovRate Q k := lt_of_lt_of_le (by positivity) hRlo
  obtain ⟨hlo, hhi⟩ := torus_family_moving_obs (L := L) hk hQ hL j cv hτ0 hτ hcv hsn i₀ hci hD1
    hDW hW hap
  have hM := famMsgH_isHermitian L k
  have hDev := famClockH_isHermitian L Q k
  have hHc := compositeH_isHermitian hM hDev
  have hGh := coincProj_isHermitian (Prod.fst : MsgIdx L → Fin 3 → ZMod L)
    (shiftedDeviceSiteD (S := Fin 2 × Fin 2) (famMovSite L Q k cv))
    (torusNear L (fun _ => Real.pi / (20000 * k)))
  have hGG := coincProj_mul_self (Prod.fst : MsgIdx L → Fin 3 → ZMod L)
    (shiftedDeviceSiteD (S := Fin 2 × Fin 2) (famMovSite L Q k cv))
    (torusNear L (fun _ => Real.pi / (20000 * k)))
  have hY1 : ∀ p : GenArena (MsgIdx L × ChartIdx L),
      |arenaObs ((1 : Matrix (MsgIdx L) (MsgIdx L) ℂ) ⊗ₖ levelSwap (MsgIdx L)) p| ≤ 1 :=
    fun p => (abs_arenaObs_le_norm _ p).trans (norm_le_one_of_isHermitian_invol
      (kronecker_isHermitian Matrix.isHermitian_one (levelSwap_isHermitian _))
      (by rw [← Matrix.mul_kronecker_mul, one_mul, levelSwap_mul_self,
        Matrix.one_kronecker_one]))
  have hv : 2 * (16 / (10 * (Q : ℝ))) < 33 / (10 * (Q : ℝ)) := by
    have e1 : 2 * (16 / (10 * (Q : ℝ))) = 32 / 10 / Q := by
      field_simp
      ring
    have e2 : 33 / (10 * (Q : ℝ)) = 33 / 10 / Q := by
      field_simp
    rw [e1, e2]
    exact div_lt_div_of_pos_right (by norm_num) hQ0
  have h99 : (99 : ℝ) / 100 ≤ 1 - 2 / (10 ^ 6 * (k : ℝ)) := by
    have : 2 / (10 ^ 6 * (k : ℝ)) ≤ 2 / 10 ^ 6 :=
      div_le_div_of_nonneg_left (by norm_num) (by norm_num) (by nlinarith)
    linarith
  have h2g : (0 : ℝ) ≤ 2 * (23 * (W : ℝ) / (500 * ((τ : ℝ) * Q))) := by positivity
  have hε0 : (0 : ℝ) ≤ 2 / (10 ^ 6 * (k : ℝ)) := by positivity
  have b0 : 2 / (10 ^ 6 * (k : ℝ)) * ((τ : ℝ) * Q * k) = τ * Q * (2 / 10 ^ 6) := by field_simp
  have a1 : 2 / (10 ^ 6 * (k : ℝ)) * ((τ : ℝ) * Q * k - τ * Q / D) ≤ τ * Q * (2 / 10 ^ 6) := by
    rw [← b0]
    exact mul_le_mul_of_nonneg_left (by linarith [div_nonneg hu0.le hD0.le]) hε0
  have gu : ∀ c : ℝ, 2 * (23 * (W : ℝ) / (500 * ((τ : ℝ) * Q))) * ((τ : ℝ) * Q * c)
      = 23 * W / 250 * c := fun c => by
    field_simp
    ring
  have hta0 : (0 : ℝ) ≤ (τ : ℝ) * Q * k - τ * Q / D := by linarith
  obtain ⟨U, hU, hmem, hall⟩ := record_stops_reading e
    (A := compositeH (famMsgH L k) (famClockH L Q k))
    (G := coincProj (Prod.fst : MsgIdx L → Fin 3 → ZMod L)
      (shiftedDeviceSiteD (S := Fin 2 × Fin 2) (famMovSite L Q k cv))
      (torusNear L (fun _ => Real.pi / (20000 * k))))
    (M := (1 : Matrix (MsgIdx L) (MsgIdx L) ℂ) ⊗ₖ levelSwap (MsgIdx L)) hHc
    (fun x => arenaObs_proj_nonneg hGh hGG x) (fun x => arenaObs_proj_le_one hGh hGG x) hY1
    (prodRay (Projectivization.mk ℂ (famVec L Q k j) (famVec_ne_zero hk hQ hL j))
      (famDevRay hk hQ hL))
    (g := 23 * (W : ℝ) / (500 * ((τ : ℝ) * Q))) (c₃ := 16 / (10 * (Q : ℝ)))
    (R := famMovRate Q k) (Amp := famMovAmp L Q k)
    (δ := 1 / 1000) (ε := 2 / (10 ^ 6 * (k : ℝ))) (m := 99 / 100) (v := 33 / (10 * (Q : ℝ)))
    (ta := (τ : ℝ) * Q * k - (τ : ℝ) * Q * k / (D * k))
    (tb₀ := (τ : ℝ) * Q * k - (τ : ℝ) * Q * k / (W * k))
    (tb := (τ : ℝ) * Q * k + (τ : ℝ) * Q * k / (W * k))
    (tc := (τ : ℝ) * Q * k + 11 / 10 * ((τ : ℝ) * Q * k / (W * k)))
    (by positivity) (by positivity) hv hR0 (by linarith) (by norm_num) (by norm_num)
    (by linarith) (by linarith)
    (by rw [eD]; exact hta0) (by rw [eD, eW]; linarith) (by rw [eW]; linarith)
    (by rw [eW]; linarith)
    (fun s h0 h1 => by
      rw [arenaKick_idxFreeU_composite hM hDev]
      exact hlo s h0 h1)
    (fun s h0 h1 => by
      rw [arenaKick_idxFreeU_composite hM hDev]
      exact le_trans h99 (hhi s h0 h1))
    (by
      rw [eD]
      have a3 := mul_le_mul_of_nonneg_left a1 h2g
      rw [gu] at a3
      linarith)
    (by
      rw [eW]
      have a4 := gu (99 / 100 * (2 / W))
      have a5 : (τ : ℝ) * Q * (99 / 100 * (2 / W))
          = 99 / 100 * ((τ : ℝ) * Q * k + τ * Q / W - (τ * Q * k - τ * Q / W)) := by ring
      rw [a5] at a4
      rw [a4]
      have a6 : 23 * (W : ℝ) / 250 * (99 / 100 * (2 / W)) = 23 * 99 * 2 / (250 * 100) := by
        field_simp
      rw [a6]
      norm_num)
    (by
      rw [eD, eW]
      have a2 : 2 / (10 ^ 6 * (k : ℝ)) * ((τ : ℝ) * Q * k - τ * Q / D)
            + ((τ : ℝ) * Q * k + 11 / 10 * (τ * Q / W) - (τ * Q * k - τ * Q / D))
          ≤ (τ : ℝ) * Q * (2 / 10 ^ 6 + 11 / 10 * (1 / W) + 1 / D) := by
        have e1 : (τ : ℝ) * Q * (2 / 10 ^ 6 + 11 / 10 * (1 / W) + 1 / D)
            = τ * Q * (2 / 10 ^ 6) + 11 / 10 * (τ * Q / W) + τ * Q / D := by ring
        rw [e1]
        linarith
      have a3 := mul_le_mul_of_nonneg_left a2 h2g
      rw [gu] at a3
      refine a3.trans ?_
      have r1 : 23 * (W : ℝ) / 250 * (2 / 10 ^ 6 + 11 / 10 * (1 / W) + 1 / D)
          = 23 * W / 250 * (2 / 10 ^ 6) + 23 * 11 / 2500 + 23 / 250 * (W / D) := by
        field_simp
        ring
      rw [r1]
      linarith)
    (fun t h0 h1 => by
      simp only [arenaKick_idxFreeU_composite hM hDev, arenaObs_one_kronecker]
      refine hsw t h0 (h1.trans ?_)
      rw [eD]
      have : (τ : ℝ) * Q * k ≤ 6144 * Q * k := by
        have := mul_le_mul_of_nonneg_right hτr (mul_pos hQ0 hk0).le
        linarith [show (τ : ℝ) * Q * k = τ * (Q * k) by ring,
          show (6144 : ℝ) * Q * k = 6144 * (Q * k) by ring]
      linarith [div_nonneg hu0.le hD0.le])
  refine ⟨U, hU, hmem, fun z hz t ht1 ht2 => ?_⟩
  obtain ⟨n, hfacts, hb⟩ := hall z hz t ht1 ht2
  refine ⟨n, hfacts, ?_⟩
  rw [eD, eW] at hb
  have hr1 : 4 / 5 ≤ famMovRate Q k / (16 / (Q : ℝ)) := by
    rw [le_div_iff₀ hΔ0]
    linarith
  have hr2 : famMovRate Q k / (16 / (Q : ℝ)) ≤ 4 / 5 + 1 / (10 ^ 6 * (k : ℝ)) := by
    rw [div_le_iff₀ hΔ0]
    linarith
  have k1 : |((n : ℝ) * (2 * Real.pi) - famMovRate Q k * ((τ : ℝ) * Q * k - τ * Q / D))
        / (16 / (Q : ℝ))|
      ≤ 2 * Real.pi * (3 * (33 / (10 * (Q : ℝ)))
          * ((τ : ℝ) * Q * k + τ * Q / W - (τ * Q * k - τ * Q / D)) + 7 / 2)
        / (16 / (Q : ℝ)) := by
    rw [abs_div, abs_of_pos hΔ0]
    exact div_le_div_of_nonneg_right hb hΔ0.le
  have hB1 : 2 * Real.pi * (3 * (33 / (10 * (Q : ℝ)))
          * ((τ : ℝ) * Q * k + τ * Q / W - (τ * Q * k - τ * Q / D)) + 7 / 2)
        / (16 / (Q : ℝ))
      = Q * (2 * Real.pi * (99 / 10 * τ * (1 / D + 1 / W) + 7 / 2) / 16) := by
    field_simp
    ring
  have p1 := mul_le_mul_of_nonneg_right hr1 hta0
  have p2 := mul_le_mul_of_nonneg_right hr2 hta0
  rw [add_mul] at p2
  have p3 : 1 / (10 ^ 6 * (k : ℝ)) * ((τ : ℝ) * Q * k - τ * Q / D)
      ≤ 1 / (10 ^ 6 * (k : ℝ)) * ((τ : ℝ) * Q * k) :=
    mul_le_mul_of_nonneg_left (by linarith [div_nonneg hu0.le hD0.le]) (by positivity)
  have p4 : 1 / (10 ^ 6 * (k : ℝ)) * ((τ : ℝ) * Q * k) = τ * Q / 10 ^ 6 := by field_simp
  have k2 : |famMovRate Q k / (16 / (Q : ℝ)) * ((τ : ℝ) * Q * k - τ * Q / D)
        - 4 / 5 * ((τ : ℝ) * Q * k)|
      ≤ 4 / 5 * (τ * Q / D) + τ * Q / 10 ^ 6 := by
    rw [abs_le]
    constructor <;> linarith [div_nonneg hu0.le hD0.le]
  have eX : (n : ℝ) * (2 * Real.pi / (16 / (Q : ℝ))) - 4 / 5 * ((τ : ℝ) * Q * k)
      = ((n : ℝ) * (2 * Real.pi) - famMovRate Q k * ((τ : ℝ) * Q * k - τ * Q / D))
          / (16 / (Q : ℝ))
        + (famMovRate Q k / (16 / (Q : ℝ)) * ((τ : ℝ) * Q * k - τ * Q / D)
          - 4 / 5 * ((τ : ℝ) * Q * k)) := by
    field_simp
    ring
  rw [eX]
  refine (abs_add_le _ _).trans ?_
  have eB : (Q : ℝ) * famStopB τ D W
      = Q * (2 * Real.pi * (99 / 10 * τ * (1 / D + 1 / W) + 7 / 2) / 16)
        + (4 / 5 * (τ * Q / D) + τ * Q / 10 ^ 6) := by
    unfold famStopB
    field_simp
    ring
  rw [eB, ← hB1]
  linarith

end Mov

end CSD.RecordLayer

end
