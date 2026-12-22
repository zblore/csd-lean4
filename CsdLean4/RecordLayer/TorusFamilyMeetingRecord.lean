/-
Copyright (c) 2026 Zayn Blore. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zayn Blore
-/
module

public import CsdLean4.RecordLayer.TorusMeetingRecord
public import CsdLean4.RecordLayer.UnifiedTorusMeetingFamily

/-!
# A persistent record of a meeting of two clocks of the family

**Category:** 7-SigmaLayer (the record layer). BACKLOG #447 (work packages 3 and 5; nodes N1 and
N5 of `specs/operational-spacetime-architecture.md`), obligation UO-26. No new assumption: the
coupling is UA-18 (c′).

`torus_clock_meeting_record` (`RecordLayer/TorusMeetingRecord.lean`) with values, for two moving
clocks of the family of UD-344 (`L = 65536 Q k`, `Q ≥ 10⁴⁰ k⁸`) under the hypotheses of
`torus_family_meeting_count`: the first started at the origin, the second at `Q k · cv`, meeting
at `T = τ Q k`. The pointer has the profile `scaledTrainF (W/(8 τ Q))` and is coupled to "the
two clocks are within `π/(20000 k)` on every axis".

* ★★★ `torus_family_meeting_record` — **the pointer's count is `0` at every flow time up to
  `T − T/(D k)`, and at least `1` at every flow time from `T + T/(W k)` on;**
* `meetStrength`, ★★★ `torus_out_back_meeting_record` — **with values: the out clock and the
  returning clock of the triangle, meeting at `2560 Q k`; the count is `0` up to
  `2560 Q k − 0.64 Q` and at least `1` from `2560 Q k + 0.04 Q` on;**
* ★★★ `torus_family_no_meeting_record`, ★★★ `torus_out_back_no_meeting_record` — **the
  control: two clocks displaced by at least `3 Q k` sites on an axis along which their
  velocities agree never come near, and the count is `0` up to the horizon; with values, the
  returning clock `3 Q k` sites aside, the count `0` up to `7000 Q k`.**
* ★★★ `torus_family_together_obs` — two clocks of the family with one window of momenta,
  started at one site: before any pointer, the weight inside the gate is at least
  `1 − 2/(10⁶ k)` up to `7000 Q k` (used for the converse of
  `RecordLayer/MeetingOperationalEvent.lean`).

## Exact scope

* **The meeting, not its time.** The pointer advances only while the clocks are near; the
  record is that a meeting took place.
* **The persistence is of "at least one tick"**, at every later flow time, with no bound. If the
  clocks meet again on the torus the count grows.
* **The control has the gate's offset changed, not the start**: the offset `Q k · cv` is in the
  gate (`shiftedDeviceSiteD`), as in `torus_family_meeting_count`. The same statement with both
  clocks placed in the start and one gate is owed.
* **The control's horizon is `7000 Q k`**, the range of the packets' box bounds. Past it nothing
  is stated; on the torus the clocks come round again.
* **Only the fibre where both profiles vanish**; `W ≤ 500000`; the pointer's strength is fitted
  to the window of nearness, `W/(8 τ Q)`.

References: `specs/BACKLOG.md` #447, #446; `specs/unified-record-spacetime-plan.md`
(UA-18 (c′), UO-26, UD-344); `RecordLayer/TorusMeetingRecord.lean`
(`torus_clock_meeting_record`); `RecordLayer/UnifiedTorusMeetingFamily.lean`
(`torus_family_meeting_count`, `famLoDevice_ne_zero`);
`RecordLayer/UnifiedTorusMovingFamily.lean` (`fam_near_bound`, `fam_apart_bound`,
`famMovSite`); `specs/future-work.md`.
-/

@[expose] public section

noncomputable section

open CSD.CV CSD.LF4 Projectivization Matrix.UnitaryGroup MeasureTheory NormedSpace Set
open scoped Manifold ContDiff Matrix Matrix.Norms.L2Operator LinearAlgebra.Projectivization
open scoped Topology Kronecker RealInnerProductSpace

namespace CSD.RecordLayer

section Record

variable {L : ℕ} [NeZero L] {a b : ℕ}

set_option maxHeartbeats 4000000 in
/-- ★★★ **The weight inside the gate for two clocks of the family that meet**, before any
pointer. Two moving clocks of the family as in `torus_family_meeting_record`, meeting at
`T = τ Q k`. Along the uncoupled orbit the expectation of "the two clocks are within
`π/(20000 k)` on every axis" is at most `2/(10⁶ k)` up to `T − T/(D k)` and at least
`1 − 2/(10⁶ k)` on `[T − T/(W k), T + T/(W k)]`. -/
theorem torus_family_meeting_obs {Q k τ D W : ℕ} (hk : 1 ≤ k) (hQ : 10 ^ 40 * k ^ 8 ≤ Q)
    (hL : L = 65536 * Q * k)
    (lo₁ lo₂ : Fin 3 → ℤ) (k₁ k₂ : Fin 3 → ℝ)
    (hk₁ : ∀ l, k₁ l = 2 * Real.pi * ((lo₁ l : ℤ) : ℝ) / L)
    (hk₂ : ∀ l, k₂ l = 2 * Real.pi * ((lo₂ l : ℤ) : ℝ) / L)
    (relV : Fin 3 → ℝ)
    (hvel : ∀ i, |groupVelD 2 (famMovMu k) k₁ i - groupVelD 2 (famMovMu k) k₂ i - relV i|
      ≤ 151 / (10 ^ 7 * k))
    (cv : Fin 3 → ℤ)
    (hτ0 : 0 < τ) (hτ : τ ≤ 6144) (hcv : ∀ l, relV l * τ = (cv l : ℝ))
    (hsn : ∀ l, 60000 * (|(cv l : ℝ)| / W + 152 * τ / 10 ^ 7) ≤ 32768)
    (i₀ : Fin 3) (hci : |(cv i₀ : ℝ)| ≤ 30000) (hD1 : 1 ≤ D) (hDW : D ≤ W) (hW : 1000 ≤ W)
    (hap : 32768 < 12000 * (|(cv i₀ : ℝ)| / D - 151 * τ / 10 ^ 7)) :
    (∀ s, 0 ≤ s → s ≤ (τ : ℝ) * Q * k - (τ : ℝ) * Q * k / (D * k) →
        arenaObs (coincProj (deviceSiteD (ι := Fin 3) (S := Fin 2 × Fin 2) (L := L))
            (shiftedDeviceSiteD (S := Fin 2 × Fin 2) (famMovSite L Q k cv))
            (torusNear L (fun _ => Real.pi / (20000 * k))))
          (prodRay
            (arenaKick (idxFreeU (deviceHamD_isHermitian (L := L) cliffordThree 2 (famMovMu k)
              (famMovMu k + 16 / (Q : ℝ))) s)
              (Projectivization.mk ℂ _ (famLoDevice_ne_zero hk hQ hL lo₁)))
            (arenaKick (idxFreeU (deviceHamD_isHermitian (L := L) cliffordThree 2 (famMovMu k)
              (famMovMu k + 16 / (Q : ℝ))) s)
              (Projectivization.mk ℂ _ (famLoDevice_ne_zero hk hQ hL lo₂))))
          ≤ 2 / (10 ^ 6 * (k : ℝ)))
      ∧ ∀ s, (τ : ℝ) * Q * k - (τ : ℝ) * Q * k / (W * k) ≤ s →
        s ≤ (τ : ℝ) * Q * k + (τ : ℝ) * Q * k / (W * k) →
        1 - 2 / (10 ^ 6 * (k : ℝ)) ≤
          arenaObs (coincProj (deviceSiteD (ι := Fin 3) (S := Fin 2 × Fin 2) (L := L))
            (shiftedDeviceSiteD (S := Fin 2 × Fin 2) (famMovSite L Q k cv))
            (torusNear L (fun _ => Real.pi / (20000 * k))))
          (prodRay
            (arenaKick (idxFreeU (deviceHamD_isHermitian (L := L) cliffordThree 2 (famMovMu k)
              (famMovMu k + 16 / (Q : ℝ))) s)
              (Projectivization.mk ℂ _ (famLoDevice_ne_zero hk hQ hL lo₁)))
            (arenaKick (idxFreeU (deviceHamD_isHermitian (L := L) cliffordThree 2 (famMovMu k)
              (famMovMu k + 16 / (Q : ℝ))) s)
              (Projectivization.mk ℂ _ (famLoDevice_ne_zero hk hQ hL lo₂)))) := by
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
  have hW0 : (0 : ℝ) < W := by linarith
  have hε2 : (2 : ℝ) / (10 ^ 6 * k) ≤ 2 / 10 ^ 6 :=
    div_le_div_of_nonneg_left (by norm_num) (by norm_num) (by nlinarith)
  have hle : T - T / (D * k) ≤ T + T / (W * k) := by
    have : 0 ≤ T / (W * k) := by positivity
    linarith
  refine ⟨torus_clock_apart_obs cliffordThree chartSpinor_fixed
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
    (famMovSite L Q k cv)
    (w := fun _ => Real.pi / (20000 * k)) (δ' := fun _ => Real.pi / (60000 * k))
    (δd := fun _ => Real.pi / (120000 * k))
    (c₁ := fun s i => 2 * Real.pi / L * groupVelD 2 (famMovMu k) k₁ i * s)
    (c := fun s i => 2 * Real.pi / L * groupVelD 2 (famMovMu k) k₂ i * s)
    (fun _ => by positivity) (fun _ => hγd) (fun _ => hδ'd)
    (fun _ => hw2) (fun _ => hwπ)
    (ε := 2 / (10 ^ 6 * k)) (ta := T - T / (D * k))
    (by
      have a2 := flatTailD_famDev_le hk hQ hL (μ := famMovMu k) hμlo hta0 (hle.trans htc7)
      have a3 := flatTailD_famDev_le hk hQ hL (μ := famMovMu k + 16 / (Q : ℝ))
        (by linarith) hta0 (hle.trans htc7)
      have e : (2 : ℝ) / (10 ^ 6 * k) = 1 / (10 ^ 6 * k) + 1 / (10 ^ 6 * k) := by ring
      rw [e]
      linarith)
    (fun s _ _ i => by
      simp only [sub_self, Real.cos_zero]
      exact Real.cos_le_one _)
    (fun s hs0 hs i => hlevG k₁ s hs0 (hs.trans hle) i)
    (fun s _ _ i => by
      simp only [sub_self, Real.cos_zero]
      exact Real.cos_le_one _)
    (fun s hs0 hs i => hlevG k₂ s hs0 (hs.trans hle) i)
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
      exact Real.cos_lt_cos_of_nonneg_of_le_pi (by positivity) h2 h1⟩),
    torus_clock_near_obs cliffordThree chartSpinor_fixed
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
    (famMovSite L Q k cv)
    (w := fun _ => Real.pi / (20000 * k)) (δ' := fun _ => Real.pi / (60000 * k))
    (δd := fun _ => Real.pi / (120000 * k))
    (c₁ := fun s i => 2 * Real.pi / L * groupVelD 2 (famMovMu k) k₁ i * s)
    (c := fun s i => 2 * Real.pi / L * groupVelD 2 (famMovMu k) k₂ i * s)
    (fun _ => by positivity) (fun _ => hγd) (fun _ => hδ'd)
    (fun _ => hw2) (fun _ => hwπ)
    (ε := 2 / (10 ^ 6 * k)) (tb := T - T / (W * k)) (tc := T + T / (W * k))
    (by
      have a2 := flatTailD_famDev_le hk hQ hL (μ := famMovMu k) hμlo (by positivity) htc7
      have a3 := flatTailD_famDev_le hk hQ hL (μ := famMovMu k + 16 / (Q : ℝ))
        (by linarith) (by positivity) htc7
      have e : (2 : ℝ) / (10 ^ 6 * k) = 1 / (10 ^ 6 * k) + 1 / (10 ^ 6 * k) := by ring
      rw [e]
      linarith)
    (by linarith)
    (fun s _ _ i => by
      simp only [sub_self, Real.cos_zero]
      exact Real.cos_le_one _)
    (fun s hs0 hs i => hlevG k₁ s hs0 hs i)
    (fun s _ _ i => by
      simp only [sub_self, Real.cos_zero]
      exact Real.cos_le_one _)
    (fun s hs0 hs i => hlevG k₂ s hs0 hs i)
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
      exact Real.cos_le_cos_of_nonneg_of_le_pi (abs_nonneg _) hwπ' h1)⟩

/-- ★★★ **Two clocks of the family that meet leave a record that persists.** The lattice
`L = 65536 Q k`, `Q ≥ 10⁴⁰ k⁸`; two moving clocks of the family with windows at `lo₁`, `lo₂`
about the momenta `k₁`, `k₂`, the first started at the origin and the second at `Q k · cv`,
where `relV · τ = cv` and `relV` is the velocity of the first less that of the second within
`151/(10⁷ k)`, so they meet at `T = τ Q k`. A pointer with the profile `scaledTrainF (W/(8 τ Q))`,
started at `(1/12, 0)`, coupled to "the two clocks are within `π/(20000 k)` on every axis", has
the count `0` at every flow time up to `T − T/(D k)` and a count of at least `1` at every flow
time from `T + T/(W k)` on. -/
theorem torus_family_meeting_record {Q k τ D W : ℕ} (hk : 1 ≤ k) (hQ : 10 ^ 40 * k ^ 8 ≤ Q)
    (hL : L = 65536 * Q * k)
    (e₁ : ((Fin 3 → ZMod L) × (Fin 2 × Fin 2)) × Fin 2 ≃ Fin (a + 1))
    (e₂ : ((Fin 3 → ZMod L) × (Fin 2 × Fin 2)) × Fin 2 ≃ Fin (b + 1))
    (lo₁ lo₂ : Fin 3 → ℤ) (k₁ k₂ : Fin 3 → ℝ)
    (hk₁ : ∀ l, k₁ l = 2 * Real.pi * ((lo₁ l : ℤ) : ℝ) / L)
    (hk₂ : ∀ l, k₂ l = 2 * Real.pi * ((lo₂ l : ℤ) : ℝ) / L)
    (relV : Fin 3 → ℝ)
    (hvel : ∀ i, |groupVelD 2 (famMovMu k) k₁ i - groupVelD 2 (famMovMu k) k₂ i - relV i|
      ≤ 151 / (10 ^ 7 * k))
    (cv : Fin 3 → ℤ)
    (hτ0 : 0 < τ) (hτ : τ ≤ 6144) (hcv : ∀ l, relV l * τ = (cv l : ℝ))
    (hsn : ∀ l, 60000 * (|(cv l : ℝ)| / W + 152 * τ / 10 ^ 7) ≤ 32768)
    (i₀ : Fin 3) (hci : |(cv i₀ : ℝ)| ≤ 30000) (hD1 : 1 ≤ D) (hDW : D ≤ W) (hW : 1000 ≤ W)
    (hW5 : W ≤ 500000)
    (hap : 32768 < 12000 * (|(cv i₀ : ℝ)| / D - 151 * τ / 10 ^ 7)) :
    (∀ t, 0 ≤ t → t ≤ (τ : ℝ) * Q * k - (τ : ℝ) * Q * k / (D * k) →
        IsTickCount {x : EchoSigma (a * (b + 1) + b) | x.2 ∈ readyArc 2}
          {x : EchoSigma (a * (b + 1) + b) | x.2 ∈ displayArc}
          (fun s => coincFlow e₁ e₂
            (deviceHamD (L := L) (fun i : Fin 3 => pauli 0 ⊗ₖ pauli i)
              (pauli 2 ⊗ₖ (1 : Matrix (Fin 2) (Fin 2) ℂ)) 2 (famMovMu k)
              (famMovMu k + 16 / (Q : ℝ)))
            (deviceHamD (L := L) (fun i : Fin 3 => pauli 0 ⊗ₖ pauli i)
              (pauli 2 ⊗ₖ (1 : Matrix (Fin 2) (Fin 2) ℂ)) 2 (famMovMu k)
              (famMovMu k + 16 / (Q : ℝ))) 0
            (coincProj (deviceSiteD (ι := Fin 3) (S := Fin 2 × Fin 2) (L := L))
              (shiftedDeviceSiteD (S := Fin 2 × Fin 2) (famMovSite L Q k cv))
              (torusNear L (fun _ => Real.pi / (20000 * k))))
            trainF_periodic (scaledTrainF_periodic ((W : ℝ) / (8 * τ * Q))) contDiff_trainF
            (contDiff_scaledTrainF ((W : ℝ) / (8 * τ * Q))) s
            ((idxArenaEquiv (prodIdx e₁ e₂)
              (prodRay (Projectivization.mk ℂ _ (famLoDevice_ne_zero hk hQ hL lo₁))
                (Projectivization.mk ℂ _ (famLoDevice_ne_zero hk hQ hL lo₂))), arrivalFibre),
              ((((1 / 12 : ℝ) : CircleFibre)), (0 : AddCircle (1 : ℝ))))) t 0)
      ∧ ∀ t, (τ : ℝ) * Q * k + (τ : ℝ) * Q * k / (W * k) ≤ t →
        ∃ N : ℕ, 1 ≤ N ∧
          IsTickCount {x : EchoSigma (a * (b + 1) + b) | x.2 ∈ readyArc 2}
            {x : EchoSigma (a * (b + 1) + b) | x.2 ∈ displayArc}
            (fun s => coincFlow e₁ e₂
            (deviceHamD (L := L) (fun i : Fin 3 => pauli 0 ⊗ₖ pauli i)
              (pauli 2 ⊗ₖ (1 : Matrix (Fin 2) (Fin 2) ℂ)) 2 (famMovMu k)
              (famMovMu k + 16 / (Q : ℝ)))
            (deviceHamD (L := L) (fun i : Fin 3 => pauli 0 ⊗ₖ pauli i)
              (pauli 2 ⊗ₖ (1 : Matrix (Fin 2) (Fin 2) ℂ)) 2 (famMovMu k)
              (famMovMu k + 16 / (Q : ℝ))) 0
            (coincProj (deviceSiteD (ι := Fin 3) (S := Fin 2 × Fin 2) (L := L))
              (shiftedDeviceSiteD (S := Fin 2 × Fin 2) (famMovSite L Q k cv))
              (torusNear L (fun _ => Real.pi / (20000 * k))))
            trainF_periodic (scaledTrainF_periodic ((W : ℝ) / (8 * τ * Q))) contDiff_trainF
            (contDiff_scaledTrainF ((W : ℝ) / (8 * τ * Q))) s
            ((idxArenaEquiv (prodIdx e₁ e₂)
              (prodRay (Projectivization.mk ℂ _ (famLoDevice_ne_zero hk hQ hL lo₁))
                (Projectivization.mk ℂ _ (famLoDevice_ne_zero hk hQ hL lo₂))), arrivalFibre),
              ((((1 / 12 : ℝ) : CircleFibre)), (0 : AddCircle (1 : ℝ))))) t N := by
  obtain ⟨hlo, hhi⟩ := torus_family_meeting_obs hk hQ hL lo₁ lo₂ k₁ k₂ hk₁ hk₂ relV hvel cv
    hτ0 hτ hcv hsn i₀ hci hD1 hDW hW hap
  have hk1 : (1 : ℝ) ≤ k := by exact_mod_cast hk
  have hk0 : (0 : ℝ) < k := by linarith
  have hQr : (10 : ℝ) ^ 40 * (k : ℝ) ^ 8 ≤ Q := by exact_mod_cast hQ
  have hQ0 : (0 : ℝ) < Q := lt_of_lt_of_le (by positivity) hQr
  have hτ0r : (0 : ℝ) < τ := by exact_mod_cast hτ0
  have hD1r : (1 : ℝ) ≤ D := by exact_mod_cast hD1
  have hWr : (1000 : ℝ) ≤ W := by exact_mod_cast hW
  have hDWr : (D : ℝ) ≤ W := by exact_mod_cast hDW
  have hW5r : (W : ℝ) ≤ 500000 := by exact_mod_cast hW5
  have hW0 : (0 : ℝ) < W := by linarith
  have hg0 : (0 : ℝ) < (W : ℝ) / (8 * τ * Q) := by positivity
  set T : ℝ := (τ : ℝ) * Q * k with hT
  have hT0 : 0 < T := by positivity
  have hTW0 : 0 ≤ T / (W * k) := by positivity
  have hε2 : (2 : ℝ) / (10 ^ 6 * k) ≤ 2 / 10 ^ 6 :=
    div_le_div_of_nonneg_left (by norm_num) (by norm_num) (by nlinarith)
  have hTD0 : T / (W * k) ≤ T / (D * k) :=
    div_le_div_of_nonneg_left hT0.le (by positivity) (by nlinarith)
  have hTDT : T / (D * k) ≤ T := div_le_self hT0.le (by nlinarith)
  have hDev := deviceHamD_isHermitian (L := L) cliffordThree 2 (famMovMu k)
    (famMovMu k + 16 / (Q : ℝ))
  exact ⟨coinc_count_zero_of_obs e₁ e₂ _ _ _ hDev hDev Matrix.isHermitian_zero
    trainF_periodic (scaledTrainF_periodic ((W : ℝ) / (8 * τ * Q))) contDiff_trainF
    (contDiff_scaledTrainF ((W : ℝ) / (8 * τ * Q))) _ _
    trainF_lift_zero (scaledTrainF_lift_zero _)
    (by rw [scaledTrainF_deriv_lift_zero]; linarith)
    (rep_coe_of_mem_Ioc ⟨by norm_num, by norm_num⟩)
    (ε := 2 / (10 ^ 6 * k)) (by positivity) hlo
    (by
      rw [scaledTrainF_deriv_lift_zero, abs_neg, abs_of_pos hg0]
      have e : 2 * ((W : ℝ) / (8 * τ * Q)) * (2 / (10 ^ 6 * k)) * T = W / (2 * 10 ^ 6) := by
        rw [hT]
        field_simp
        ring
      have h1 : 2 * ((W : ℝ) / (8 * τ * Q)) * (2 / (10 ^ 6 * k)) * (T - T / (D * k))
          ≤ 2 * ((W : ℝ) / (8 * τ * Q)) * (2 / (10 ^ 6 * k)) * T :=
        mul_le_mul_of_nonneg_left (by
          have : 0 ≤ T / (D * k) := by positivity
          linarith) (by positivity)
      have h2 : (W : ℝ) / (2 * 10 ^ 6) ≤ 1 / 4 := by
        rw [div_le_iff₀ (by norm_num)]
        linarith
      linarith),
    coinc_one_le_count_of_obs e₁ e₂ _ _ _ hDev hDev Matrix.isHermitian_zero
    trainF_periodic (scaledTrainF_periodic ((W : ℝ) / (8 * τ * Q))) contDiff_trainF
    (contDiff_scaledTrainF ((W : ℝ) / (8 * τ * Q))) _ _
    trainF_lift_zero (scaledTrainF_lift_zero _)
    (by rw [scaledTrainF_deriv_lift_zero]; linarith)
    (rep_coe_of_mem_Ioc ⟨by norm_num, by norm_num⟩)
    (ε := 2 / (10 ^ 6 * k)) (by linarith) (by linarith) hhi
    (by
      rw [scaledTrainF_deriv_lift_zero, abs_neg, abs_of_pos hg0]
      have e : 2 * ((W : ℝ) / (8 * τ * Q)) * (1 - 2 / (10 ^ 6 * k))
            * (T + T / (W * k) - (T - T / (W * k)))
          = (1 - 2 / (10 ^ 6 * k)) / 2 := by
        rw [hT]
        field_simp
        ring
      rw [e]
      linarith)⟩

/-- **The strength of the meeting pointer** for a meeting at `τ Q k` read with the window
`W`: `W/(8 τ Q)`. -/
def meetStrength (τ W Q : ℕ) : ℝ := (W : ℝ) / (8 * τ * Q)

/-- ★★★ **The out clock and the returning clock meet, and the record stays.** The out clock at
the origin and the returning clock `12288 Q k` sites ahead on the first axis, as in
`torus_out_meets_back`: they meet at the flow time `2560 Q k`. The meeting pointer has the count
`0` at every flow time up to `2560 Q k − 2560 Q k/(4000 k)` and a count of at least `1` at every
flow time from `2560 Q k + 2560 Q k/(64000 k)` on. -/
theorem torus_out_back_meeting_record {Q k : ℕ} (hk : 1 ≤ k) (hQ : 10 ^ 40 * k ^ 8 ≤ Q)
    (hL : L = 65536 * Q * k)
    (e₁ : ((Fin 3 → ZMod L) × (Fin 2 × Fin 2)) × Fin 2 ≃ Fin (a + 1))
    (e₂ : ((Fin 3 → ZMod L) × (Fin 2 × Fin 2)) × Fin 2 ≃ Fin (b + 1)) :
    (∀ t, 0 ≤ t → t ≤ 2560 * (Q : ℝ) * k - 2560 * Q * k / (4000 * k) →
        IsTickCount {x : EchoSigma (a * (b + 1) + b) | x.2 ∈ readyArc 2}
          {x : EchoSigma (a * (b + 1) + b) | x.2 ∈ displayArc}
          (fun s => coincFlow e₁ e₂
            (deviceHamD (L := L) (fun i : Fin 3 => pauli 0 ⊗ₖ pauli i)
              (pauli 2 ⊗ₖ (1 : Matrix (Fin 2) (Fin 2) ℂ)) 2 (famMovMu k)
              (famMovMu k + 16 / (Q : ℝ)))
            (deviceHamD (L := L) (fun i : Fin 3 => pauli 0 ⊗ₖ pauli i)
              (pauli 2 ⊗ₖ (1 : Matrix (Fin 2) (Fin 2) ℂ)) 2 (famMovMu k)
              (famMovMu k + 16 / (Q : ℝ))) 0
            (coincProj (deviceSiteD (ι := Fin 3) (S := Fin 2 × Fin 2) (L := L))
              (shiftedDeviceSiteD (S := Fin 2 × Fin 2) (famMovSite L Q k ![12288, 0, 0]))
              (torusNear L (fun _ => Real.pi / (20000 * k))))
            trainF_periodic (scaledTrainF_periodic (meetStrength 2560 64000 Q)) contDiff_trainF
            (contDiff_scaledTrainF (meetStrength 2560 64000 Q)) s
            ((idxArenaEquiv (prodIdx e₁ e₂)
              (prodRay (Projectivization.mk ℂ _ (famLoDevice_ne_zero hk hQ hL (fastLo Q 0)))
                (Projectivization.mk ℂ _ (famLoDevice_ne_zero hk hQ hL (backLo Q)))),
                arrivalFibre),
              ((((1 / 12 : ℝ) : CircleFibre)), (0 : AddCircle (1 : ℝ))))) t 0)
      ∧ ∀ t, 2560 * (Q : ℝ) * k + 2560 * Q * k / (64000 * k) ≤ t →
        ∃ N : ℕ, 1 ≤ N ∧
          IsTickCount {x : EchoSigma (a * (b + 1) + b) | x.2 ∈ readyArc 2}
            {x : EchoSigma (a * (b + 1) + b) | x.2 ∈ displayArc}
            (fun s => coincFlow e₁ e₂
            (deviceHamD (L := L) (fun i : Fin 3 => pauli 0 ⊗ₖ pauli i)
              (pauli 2 ⊗ₖ (1 : Matrix (Fin 2) (Fin 2) ℂ)) 2 (famMovMu k)
              (famMovMu k + 16 / (Q : ℝ)))
            (deviceHamD (L := L) (fun i : Fin 3 => pauli 0 ⊗ₖ pauli i)
              (pauli 2 ⊗ₖ (1 : Matrix (Fin 2) (Fin 2) ℂ)) 2 (famMovMu k)
              (famMovMu k + 16 / (Q : ℝ))) 0
            (coincProj (deviceSiteD (ι := Fin 3) (S := Fin 2 × Fin 2) (L := L))
              (shiftedDeviceSiteD (S := Fin 2 × Fin 2) (famMovSite L Q k ![12288, 0, 0]))
              (torusNear L (fun _ => Real.pi / (20000 * k))))
            trainF_periodic (scaledTrainF_periodic (meetStrength 2560 64000 Q)) contDiff_trainF
            (contDiff_scaledTrainF (meetStrength 2560 64000 Q)) s
            ((idxArenaEquiv (prodIdx e₁ e₂)
              (prodRay (Projectivization.mk ℂ _ (famLoDevice_ne_zero hk hQ hL (fastLo Q 0)))
                (Projectivization.mk ℂ _ (famLoDevice_ne_zero hk hQ hL (backLo Q)))),
                arrivalFibre),
              ((((1 / 12 : ℝ) : CircleFibre)), (0 : AddCircle (1 : ℝ))))) t N := by
  have hQ1 : 1 ≤ Q := by
    have : 1 ≤ 10 ^ 40 * k ^ 8 := Nat.one_le_iff_ne_zero.2 (by positivity)
    omega
  have h := torus_family_meeting_record (τ := 2560) (D := 4000) (W := 64000)
    hk hQ hL e₁ e₂ (fastLo Q 0) (backLo Q) (famMom k 0) (backMom k)
    (fun l => famMom_eq_angle hk hQ1 hL 0 l) (fun l => backMom_eq_angle hk hQ1 hL l)
    (fun i => if i = 0 then 24 / 5 else 0)
    (fwd_back_rel_le hk) (![12288, 0, 0] : Fin 3 → ℤ) (by norm_num) (by norm_num)
    (fun l => by fin_cases l <;> norm_num)
    (fun l => by fin_cases l <;> norm_num)
    0 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  refine ⟨fun t ht0 ht => h.1 t ht0 (by push_cast; exact ht),
    fun t ht => h.2 t (by push_cast; exact ht)⟩

set_option maxHeartbeats 4000000 in
/-- ★★★ **The weight inside the gate for two clocks of the family that pass at a distance**,
before any pointer. As in `torus_family_no_meeting_record`: along the uncoupled orbit the
expectation of "the two clocks are within `π/(20000 k)` on every axis" is at most `2/(10⁶ k)`
at every flow time up to a horizon `T₁ ≤ 7000 Q k`. -/
theorem torus_family_no_meeting_obs {Q k : ℕ} (hk : 1 ≤ k) (hQ : 10 ^ 40 * k ^ 8 ≤ Q)
    (hL : L = 65536 * Q * k)
    (lo₁ lo₂ : Fin 3 → ℤ) (k₁ k₂ : Fin 3 → ℝ)
    (hk₁ : ∀ l, k₁ l = 2 * Real.pi * ((lo₁ l : ℤ) : ℝ) / L)
    (hk₂ : ∀ l, k₂ l = 2 * Real.pi * ((lo₂ l : ℤ) : ℝ) / L)
    (cv : Fin 3 → ℤ) (i₀ : Fin 3)
    (hvel : |groupVelD 2 (famMovMu k) k₁ i₀ - groupVelD 2 (famMovMu k) k₂ i₀|
      ≤ 151 / (10 ^ 7 * k))
    (hc3 : 3 ≤ |(cv i₀ : ℝ)|) (hci : |(cv i₀ : ℝ)| ≤ 30000)
    {T₁ : ℝ} (hT0 : 0 ≤ T₁) (hT1 : T₁ ≤ 7000 * Q * k) :
    ∀ s, 0 ≤ s → s ≤ T₁ →
        arenaObs (coincProj (deviceSiteD (ι := Fin 3) (S := Fin 2 × Fin 2) (L := L))
            (shiftedDeviceSiteD (S := Fin 2 × Fin 2) (famMovSite L Q k cv))
            (torusNear L (fun _ => Real.pi / (20000 * k))))
          (prodRay
            (arenaKick (idxFreeU (deviceHamD_isHermitian (L := L) cliffordThree 2 (famMovMu k)
              (famMovMu k + 16 / (Q : ℝ))) s)
              (Projectivization.mk ℂ _ (famLoDevice_ne_zero hk hQ hL lo₁)))
            (arenaKick (idxFreeU (deviceHamD_isHermitian (L := L) cliffordThree 2 (famMovMu k)
              (famMovMu k + 16 / (Q : ℝ))) s)
              (Projectivization.mk ℂ _ (famLoDevice_ne_zero hk hQ hL lo₂))))
          ≤ 2 / (10 ^ 6 * (k : ℝ)) := by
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
  -- the windows
  have hwp := abs_angleZD_window_le (L := L) lo₁ k₁ hk₁ (famDevN k)
  have hwd := abs_angleZD_window_le (L := L) lo₂ k₂ hk₂ (famDevN k)
  -- the relative velocity and the site
  have hcosval : ∀ (θ : ℝ) (i : Fin 3),
      Real.cos (θ - 2 * Real.pi * ((famMovSite L Q k cv i).val : ℝ) / L)
        = Real.cos (θ - 2 * Real.pi * ((((Q * k : ℕ) : ℤ) * cv i : ℤ) : ℝ) / L) :=
    fun θ i => cos_sub_intCast_val _ θ
  have htc7 : T₁ ≤ 7000 * Q * k := hT1
  have hlevG : ∀ (kk : Fin 3 → ℝ) (s : ℝ), 0 ≤ s → s ≤ T₁ → ∀ i : Fin 3,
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
  exact torus_clock_apart_obs cliffordThree chartSpinor_fixed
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
    (famMovSite L Q k cv)
    (w := fun _ => Real.pi / (20000 * k)) (δ' := fun _ => Real.pi / (60000 * k))
    (δd := fun _ => Real.pi / (120000 * k))
    (c₁ := fun s i => 2 * Real.pi / L * groupVelD 2 (famMovMu k) k₁ i * s)
    (c := fun s i => 2 * Real.pi / L * groupVelD 2 (famMovMu k) k₂ i * s)
    (fun _ => by positivity) (fun _ => hγd) (fun _ => hδ'd)
    (fun _ => hw2) (fun _ => hwπ)
    (ε := 2 / (10 ^ 6 * k)) (ta := T₁)
    (by
      have a2 := flatTailD_famDev_le hk hQ hL (μ := famMovMu k) hμlo hT0 htc7
      have a3 := flatTailD_famDev_le hk hQ hL (μ := famMovMu k + 16 / (Q : ℝ))
        (by linarith) hT0 htc7
      have e : (2 : ℝ) / (10 ^ 6 * k) = 1 / (10 ^ 6 * k) + 1 / (10 ^ 6 * k) := by ring
      rw [e]
      linarith)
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
      have hy : s / ((Q : ℝ) * k) ≤ 7000 := by
        rw [div_le_iff₀ hQk]
        linarith
      have e1a : 2 * Real.pi * ((((Q * k : ℕ) : ℤ) * cv i₀ : ℤ) : ℝ) / L
          = Real.pi / 32768 * (cv i₀ : ℝ) := by
        rw [hLr]
        push_cast
        field_simp
        ring
      have eang : 2 * Real.pi / L * groupVelD 2 (famMovMu k) k₁ i₀ * s
            - (2 * Real.pi / L * groupVelD 2 (famMovMu k) k₂ i₀ * s
              + 2 * Real.pi * ((((Q * k : ℕ) : ℤ) * cv i₀ : ℤ) : ℝ) / L)
          = Real.pi / 32768 * ((groupVelD 2 (famMovMu k) k₁ i₀
              - groupVelD 2 (famMovMu k) k₂ i₀) * (s / (Q * k)) - (cv i₀ : ℝ)) := by
        rw [e1a]
        linear_combination (groupVelD 2 (famMovMu k) k₁ i₀
          - groupVelD 2 (famMovMu k) k₂ i₀) * hxs' s
      have hsmall : |(groupVelD 2 (famMovMu k) k₁ i₀ - groupVelD 2 (famMovMu k) k₂ i₀)
          * (s / (Q * k))| ≤ 151 / 10 ^ 7 * 7000 := by
        rw [abs_mul, abs_of_nonneg hy0]
        have h151 : 151 / (10 ^ 7 * (k : ℝ)) ≤ 151 / 10 ^ 7 :=
          div_le_div_of_nonneg_left (by norm_num) (by norm_num) (by nlinarith)
        exact mul_le_mul (hvel.trans h151) hy hy0 (by norm_num)
      have hlow : 289 / 100 ≤ |(groupVelD 2 (famMovMu k) k₁ i₀
            - groupVelD 2 (famMovMu k) k₂ i₀) * (s / (Q * k)) - (cv i₀ : ℝ)| := by
        have h1 := abs_sub_abs_le_abs_sub (cv i₀ : ℝ) ((groupVelD 2 (famMovMu k) k₁ i₀
            - groupVelD 2 (famMovMu k) k₂ i₀) * (s / (Q * k)))
        rw [abs_sub_comm] at h1
        linarith
      have hupp : |(groupVelD 2 (famMovMu k) k₁ i₀
            - groupVelD 2 (famMovMu k) k₂ i₀) * (s / (Q * k)) - (cv i₀ : ℝ)| ≤ 30001 := by
        have h1 := abs_sub ((groupVelD 2 (famMovMu k) k₁ i₀
            - groupVelD 2 (famMovMu k) k₂ i₀) * (s / (Q * k))) (cv i₀ : ℝ)
        linarith
      show Real.cos (2 * Real.pi / L * groupVelD 2 (famMovMu k) k₁ i₀ * s
          - (2 * Real.pi / L * groupVelD 2 (famMovMu k) (k₂) i₀ * s
            + 2 * Real.pi * ((famMovSite L Q k cv i₀).val : ℝ) / L))
        < Real.cos (Real.pi / (20000 * k) + 2 * (Real.pi / (60000 * k)))
      rw [show 2 * Real.pi / L * groupVelD 2 (famMovMu k) k₁ i₀ * s
            - (2 * Real.pi / L * groupVelD 2 (famMovMu k) (k₂) i₀ * s
              + 2 * Real.pi * ((famMovSite L Q k cv i₀).val : ℝ) / L)
          = 2 * Real.pi / L * groupVelD 2 (famMovMu k) k₁ i₀ * s
            - 2 * Real.pi / L * groupVelD 2 (famMovMu k) (k₂) i₀ * s
            - 2 * Real.pi * ((famMovSite L Q k cv i₀).val : ℝ) / L by ring, hcosval,
        show 2 * Real.pi / L * groupVelD 2 (famMovMu k) k₁ i₀ * s
            - 2 * Real.pi / L * groupVelD 2 (famMovMu k) (k₂) i₀ * s
            - 2 * Real.pi * ((((Q * k : ℕ) : ℤ) * cv i₀ : ℤ) : ℝ) / L
          = 2 * Real.pi / L * groupVelD 2 (famMovMu k) k₁ i₀ * s
            - (2 * Real.pi / L * groupVelD 2 (famMovMu k) k₂ i₀ * s
              + 2 * Real.pi * ((((Q * k : ℕ) : ℤ) * cv i₀ : ℤ) : ℝ) / L) by ring, eang,
        ← Real.cos_abs (Real.pi / 32768 * _), abs_mul,
        abs_of_pos (by positivity : (0 : ℝ) < Real.pi / 32768)]
      refine Real.cos_lt_cos_of_nonneg_of_le_pi (by positivity) ?_ ?_
      · have : Real.pi / 32768 * 30001 ≤ Real.pi := by nlinarith
        exact (mul_le_mul_of_nonneg_left hupp (by positivity)).trans this
      · have e12 : Real.pi / (20000 * k) + 2 * (Real.pi / (60000 * k))
            = Real.pi / 12000 / k := by
          field_simp
          ring
        have hk12 : Real.pi / 12000 / k ≤ Real.pi / 12000 :=
          div_le_self (by positivity) hk1
        have h289 : Real.pi / 12000 < Real.pi / 32768 * (289 / 100) := by nlinarith
        have := mul_le_mul_of_nonneg_left hlow (by positivity : (0 : ℝ) ≤ Real.pi / 32768)
        rw [e12]
        linarith⟩)

set_option maxHeartbeats 4000000 in
/-- ★★★ **The weight inside the gate for two clocks of the family that move together**, before
any pointer. Two clocks of the family with the same window of momenta, started at one site:
along the uncoupled orbit the expectation of "the two clocks are within `π/(20000 k)` on every
axis" is at least `1 − 2/(10⁶ k)` at every flow time up to a horizon `T₁ ≤ 7000 Q k`. -/
theorem torus_family_together_obs {Q k : ℕ} (hk : 1 ≤ k) (hQ : 10 ^ 40 * k ^ 8 ≤ Q)
    (hL : L = 65536 * Q * k) (lo : Fin 3 → ℤ) (k₀ : Fin 3 → ℝ)
    (hk₀ : ∀ l, k₀ l = 2 * Real.pi * ((lo l : ℤ) : ℝ) / L)
    {T₁ : ℝ} (hT0 : 0 ≤ T₁) (hT1 : T₁ ≤ 7000 * Q * k) :
    ∀ s, 0 ≤ s → s ≤ T₁ →
        1 - 2 / (10 ^ 6 * (k : ℝ)) ≤
          arenaObs (coincProj (deviceSiteD (ι := Fin 3) (S := Fin 2 × Fin 2) (L := L))
            (shiftedDeviceSiteD (S := Fin 2 × Fin 2) (famMovSite L Q k 0))
            (torusNear L (fun _ => Real.pi / (20000 * k))))
          (prodRay
            (arenaKick (idxFreeU (deviceHamD_isHermitian (L := L) cliffordThree 2 (famMovMu k)
              (famMovMu k + 16 / (Q : ℝ))) s)
              (Projectivization.mk ℂ _ (famLoDevice_ne_zero hk hQ hL lo)))
            (arenaKick (idxFreeU (deviceHamD_isHermitian (L := L) cliffordThree 2 (famMovMu k)
              (famMovMu k + 16 / (Q : ℝ))) s)
              (Projectivization.mk ℂ _ (famLoDevice_ne_zero hk hQ hL lo)))) := by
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
  -- the windows
  have hwp := abs_angleZD_window_le (L := L) lo k₀ hk₀ (famDevN k)
  have htc7 : T₁ ≤ 7000 * Q * k := hT1
  have hlevG : ∀ (kk : Fin 3 → ℝ) (s : ℝ), 0 ≤ s → s ≤ T₁ → ∀ i : Fin 3,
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
  have hval0 : ∀ i, (famMovSite L Q k (0 : Fin 3 → ℤ) i).val = 0 := fun i => by
    simp [famMovSite]
  exact torus_clock_near_obs cliffordThree chartSpinor_fixed
    star_chartSpinor_dotProduct (Jp := 2) (ν₀ := famMovMu k) (ν₁ := famMovMu k + 16 / (Q : ℝ))
    hμ (by linarith) (Jd := 2)
    (μ₀ := famMovMu k) (μ₁ := famMovMu k + 16 / (Q : ℝ)) hμ (by linarith)
    lo (Np := fun _ => famDevN k) (fun _ => by unfold famDevN; positivity)
    (fun _ => famDevN_lt hk hQ hL)
    k₀ (wp := fun _ => ((famDevN k : ℕ) : ℝ) * (2 * Real.pi / L))
    (fun _ => by positivity) hwp
    lo (Nd := fun _ => famDevN k) (fun _ => by unfold famDevN; positivity)
    (fun _ => famDevN_lt hk hQ hL)
    k₀ (wd := fun _ => ((famDevN k : ℕ) : ℝ) * (2 * Real.pi / L))
    (fun _ => by positivity) hwp
    (famMovSite L Q k 0)
    (w := fun _ => Real.pi / (20000 * k)) (δ' := fun _ => Real.pi / (60000 * k))
    (δd := fun _ => Real.pi / (120000 * k))
    (c₁ := fun s i => 2 * Real.pi / L * groupVelD 2 (famMovMu k) k₀ i * s)
    (c := fun s i => 2 * Real.pi / L * groupVelD 2 (famMovMu k) k₀ i * s)
    (fun _ => by positivity) (fun _ => hγd) (fun _ => hδ'd)
    (fun _ => hw2) (fun _ => hwπ)
    (ε := 2 / (10 ^ 6 * k)) (tb := 0) (tc := T₁)
    (by
      have a2 := flatTailD_famDev_le hk hQ hL (μ := famMovMu k) hμlo hT0 htc7
      have a3 := flatTailD_famDev_le hk hQ hL (μ := famMovMu k + 16 / (Q : ℝ))
        (by linarith) hT0 htc7
      have e : (2 : ℝ) / (10 ^ 6 * k) = 1 / (10 ^ 6 * k) + 1 / (10 ^ 6 * k) := by ring
      rw [e]
      linarith)
    le_rfl
    (fun s _ _ i => by
      simp only [sub_self, Real.cos_zero]
      exact Real.cos_le_one _)
    (fun s hs0 hs i => hlevG k₀ s hs0 hs i)
    (fun s _ _ i => by
      simp only [sub_self, Real.cos_zero]
      exact Real.cos_le_one _)
    (fun s hs0 hs i => hlevG k₀ s hs0 hs i)
    (fun s _ _ i => by
      show Real.cos _ ≤ Real.cos (_ - (_ + 2 * Real.pi * ((famMovSite L Q k 0 i).val : ℝ) / L))
      rw [hval0 i]
      simp only [Nat.cast_zero, mul_zero, zero_div, add_zero, sub_self, Real.cos_zero]
      exact Real.cos_le_one _)

/-- ★★★ **Two clocks of the family that pass at a distance leave no record.** Two moving
clocks of the family with windows at `lo₁`, `lo₂` about the momenta `k₁`, `k₂`, the second
started at `Q k · cv`. Suppose that on one axis `i₀` their velocities agree within
`151/(10⁷ k)` and the second is displaced by `3 ≤ |cv i₀| ≤ 30000`. Then for a meeting pointer
of any strength `g > 0`, at every flow time up to a horizon `T₁ ≤ 7000 Q k` with
`2 g (2/(10⁶ k)) T₁ ≤ 1/4`, the count is `0`. -/
theorem torus_family_no_meeting_record {Q k : ℕ} (hk : 1 ≤ k) (hQ : 10 ^ 40 * k ^ 8 ≤ Q)
    (hL : L = 65536 * Q * k)
    (e₁ : ((Fin 3 → ZMod L) × (Fin 2 × Fin 2)) × Fin 2 ≃ Fin (a + 1))
    (e₂ : ((Fin 3 → ZMod L) × (Fin 2 × Fin 2)) × Fin 2 ≃ Fin (b + 1))
    (lo₁ lo₂ : Fin 3 → ℤ) (k₁ k₂ : Fin 3 → ℝ)
    (hk₁ : ∀ l, k₁ l = 2 * Real.pi * ((lo₁ l : ℤ) : ℝ) / L)
    (hk₂ : ∀ l, k₂ l = 2 * Real.pi * ((lo₂ l : ℤ) : ℝ) / L)
    (cv : Fin 3 → ℤ) (i₀ : Fin 3)
    (hvel : |groupVelD 2 (famMovMu k) k₁ i₀ - groupVelD 2 (famMovMu k) k₂ i₀|
      ≤ 151 / (10 ^ 7 * k))
    (hc3 : 3 ≤ |(cv i₀ : ℝ)|) (hci : |(cv i₀ : ℝ)| ≤ 30000)
    {g T₁ : ℝ} (hg : 0 < g) (hT0 : 0 ≤ T₁) (hT1 : T₁ ≤ 7000 * Q * k)
    (hstr : 2 * g * (2 / (10 ^ 6 * (k : ℝ))) * T₁ ≤ 1 / 4) :
    ∀ t, 0 ≤ t → t ≤ T₁ →
      IsTickCount {x : EchoSigma (a * (b + 1) + b) | x.2 ∈ readyArc 2}
        {x : EchoSigma (a * (b + 1) + b) | x.2 ∈ displayArc}
        (fun s => coincFlow e₁ e₂
            (deviceHamD (L := L) (fun i : Fin 3 => pauli 0 ⊗ₖ pauli i)
              (pauli 2 ⊗ₖ (1 : Matrix (Fin 2) (Fin 2) ℂ)) 2 (famMovMu k)
              (famMovMu k + 16 / (Q : ℝ)))
            (deviceHamD (L := L) (fun i : Fin 3 => pauli 0 ⊗ₖ pauli i)
              (pauli 2 ⊗ₖ (1 : Matrix (Fin 2) (Fin 2) ℂ)) 2 (famMovMu k)
              (famMovMu k + 16 / (Q : ℝ))) 0
            (coincProj (deviceSiteD (ι := Fin 3) (S := Fin 2 × Fin 2) (L := L))
              (shiftedDeviceSiteD (S := Fin 2 × Fin 2) (famMovSite L Q k cv))
              (torusNear L (fun _ => Real.pi / (20000 * k))))
            trainF_periodic (scaledTrainF_periodic g) contDiff_trainF
            (contDiff_scaledTrainF g) s
            ((idxArenaEquiv (prodIdx e₁ e₂)
              (prodRay (Projectivization.mk ℂ _ (famLoDevice_ne_zero hk hQ hL lo₁))
                (Projectivization.mk ℂ _ (famLoDevice_ne_zero hk hQ hL lo₂))),
                arrivalFibre),
              ((((1 / 12 : ℝ) : CircleFibre)), (0 : AddCircle (1 : ℝ))))) t 0 := by
  have hk1 : (1 : ℝ) ≤ k := by exact_mod_cast hk
  have hlo := torus_family_no_meeting_obs hk hQ hL lo₁ lo₂ k₁ k₂ hk₁ hk₂ cv i₀ hvel hc3 hci
    hT0 hT1
  have hDev := deviceHamD_isHermitian (L := L) cliffordThree 2 (famMovMu k)
    (famMovMu k + 16 / (Q : ℝ))
  exact coinc_count_zero_of_obs e₁ e₂ _ _ _ hDev hDev Matrix.isHermitian_zero
    trainF_periodic (scaledTrainF_periodic g) contDiff_trainF (contDiff_scaledTrainF g) _ _
    trainF_lift_zero (scaledTrainF_lift_zero _)
    (by rw [scaledTrainF_deriv_lift_zero]; linarith)
    (rep_coe_of_mem_Ioc ⟨by norm_num, by norm_num⟩)
    (ε := 2 / (10 ^ 6 * k)) (by positivity) hlo
    (by
      rw [scaledTrainF_deriv_lift_zero, abs_neg, abs_of_pos hg]
      exact hstr)

/-- ★★★ **The control with values: the returning clock displaced sideways.** The out clock at
the origin and the returning clock `12288 Q k` sites ahead on the first axis and `3 Q k` sites
aside on the second. The two never come within the gate's width, and the meeting pointer of
`torus_out_back_meeting_record` has the count `0` at every flow time up to `7000 Q k`. -/
theorem torus_out_back_no_meeting_record {Q k : ℕ} (hk : 1 ≤ k) (hQ : 10 ^ 40 * k ^ 8 ≤ Q)
    (hL : L = 65536 * Q * k)
    (e₁ : ((Fin 3 → ZMod L) × (Fin 2 × Fin 2)) × Fin 2 ≃ Fin (a + 1))
    (e₂ : ((Fin 3 → ZMod L) × (Fin 2 × Fin 2)) × Fin 2 ≃ Fin (b + 1)) :
    ∀ t, 0 ≤ t → t ≤ 7000 * (Q : ℝ) * k →
      IsTickCount {x : EchoSigma (a * (b + 1) + b) | x.2 ∈ readyArc 2}
        {x : EchoSigma (a * (b + 1) + b) | x.2 ∈ displayArc}
        (fun s => coincFlow e₁ e₂
            (deviceHamD (L := L) (fun i : Fin 3 => pauli 0 ⊗ₖ pauli i)
              (pauli 2 ⊗ₖ (1 : Matrix (Fin 2) (Fin 2) ℂ)) 2 (famMovMu k)
              (famMovMu k + 16 / (Q : ℝ)))
            (deviceHamD (L := L) (fun i : Fin 3 => pauli 0 ⊗ₖ pauli i)
              (pauli 2 ⊗ₖ (1 : Matrix (Fin 2) (Fin 2) ℂ)) 2 (famMovMu k)
              (famMovMu k + 16 / (Q : ℝ))) 0
            (coincProj (deviceSiteD (ι := Fin 3) (S := Fin 2 × Fin 2) (L := L))
              (shiftedDeviceSiteD (S := Fin 2 × Fin 2) (famMovSite L Q k ![12288, 3, 0]))
              (torusNear L (fun _ => Real.pi / (20000 * k))))
            trainF_periodic (scaledTrainF_periodic (meetStrength 2560 64000 Q)) contDiff_trainF
            (contDiff_scaledTrainF (meetStrength 2560 64000 Q)) s
            ((idxArenaEquiv (prodIdx e₁ e₂)
              (prodRay (Projectivization.mk ℂ _ (famLoDevice_ne_zero hk hQ hL (fastLo Q 0)))
                (Projectivization.mk ℂ _ (famLoDevice_ne_zero hk hQ hL (backLo Q)))),
                arrivalFibre),
              ((((1 / 12 : ℝ) : CircleFibre)), (0 : AddCircle (1 : ℝ))))) t 0 := by
  have hQ1 : 1 ≤ Q := by
    have : 1 ≤ 10 ^ 40 * k ^ 8 := Nat.one_le_iff_ne_zero.2 (by positivity)
    omega
  have hk1 : (1 : ℝ) ≤ k := by exact_mod_cast hk
  have hQr : (10 : ℝ) ^ 40 * (k : ℝ) ^ 8 ≤ Q := by exact_mod_cast hQ
  have hQ0 : (0 : ℝ) < Q := lt_of_lt_of_le (by positivity) hQr
  have hv := fwd_back_rel_le hk 1
  simp only [show (1 : Fin 3) ≠ 0 by decide, ↓reduceIte, sub_zero] at hv
  refine torus_family_no_meeting_record hk hQ hL e₁ e₂ (fastLo Q 0) (backLo Q) (famMom k 0)
    (backMom k) (fun l => famMom_eq_angle hk hQ1 hL 0 l) (fun l => backMom_eq_angle hk hQ1 hL l)
    (![12288, 3, 0] : Fin 3 → ℤ) 1 hv (by norm_num) (by norm_num)
    (g := meetStrength 2560 64000 Q) (by unfold meetStrength; positivity) (by positivity)
    le_rfl ?_
  unfold meetStrength
  have e : 2 * (((64000 : ℕ) : ℝ) / (8 * ((2560 : ℕ) : ℝ) * Q)) * (2 / (10 ^ 6 * (k : ℝ)))
        * (7000 * Q * k) = 7 / 80 := by
    push_cast
    field_simp
    ring
  rw [e]
  norm_num

end Record

end CSD.RecordLayer
