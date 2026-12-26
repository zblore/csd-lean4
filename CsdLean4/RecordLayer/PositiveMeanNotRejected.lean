/-
Copyright (c) 2026 Zayn Blore. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zayn Blore
-/
module

public import CsdLean4.RecordLayer.ZeroMeanClock
public import CsdLean4.RecordLayer.UnifiedTorusFamilyEther

/-!
# A positive mean is not enough for the five-clock check to reject; what is

**Category:** 7-SigmaLayer (the record layer). BACKLOG #447, RS10, tasks 5, 6 and 8, owed item
(g) of block (24); obligation UO-18's rate-law comparison. No new assumption.

The route rejects the square law (UD-365), `x² + x/100` by its reading (UD-440) and `x² + x`
(UD-442). The wanted statement was that it rejects every law of positive mean. **It is false
as stated.** A law of positive mean drifts at `z m` turns per unit of flow time; when the
drift over the whole run is a small part of a turn, the pointer's swing still counts the
levels' phase and the clock reads the proper time. Here is such a law, and the condition under
which the check does reject.

* `tinyMeanLaw` (`x + x²/10⁷`), `contDiff_tinyMeanLaw`, `tinyMeanLaw_zero`,
  `tinyMeanLaw_not_odd`, `tinyMeanLaw_lipschitz`; ★ `lawMean_tinyMeanLaw_pos` — **its mean is
  positive at every amplitude that is not zero**;
* ★★★ `torus_tinyMean_clock_instance` — **the moving clock of UD-329 read through it: the count
  times the rest tick is within `17 Q` of `4096 Q = (4/5) · 5120 Q`, the proper time**, with
  the bound of the squares law's run;
* ★★★ `not_fitsFive_of_flowTime_readings` — **the condition for rejection**: if two clocks of
  the moving group on the axis give readings within `E` of the flow times `3840 Q` and
  `5120 Q`, no point of the group's chart fits the route's readings within `e` whenever
  `e + 4 E < 512 Q`.

## Exact scope

* **The counterexample is to the universal statement, in this run.** The law's drift over
  `5120 Q` of flow time is `0.0033` of a turn, inside the swing's error. Over a run about three
  hundred times as long the drift would be a turn and the count would no longer be the phase:
  the law is not shown to read the proper time at every duration.
* **What decides is the drift over the run against a turn, `z m t_a`, not the sign of `m`.**
  A law is rejected when its count follows the flow time within `E` with `e + 4 E < 512 Q`
  (UD-365: `E = 6 m Q + 4 Q`; UD-442: `E = 10 m Q + 11 Q`), and passes when `z m t_a` is small
  against the start's margin. Laws between the two are not decided here.
* **`not_fitsFive_of_flowTime_readings` is kinematic**: the readings' bounds are hypotheses;
  it uses the spread of two clocks only, as UD-358.
* One run, one clock, one messenger; flow times (UA-7). UO-18 is not met.

References: `specs/future-work.md` (records to spacetime); `specs/BACKLOG.md` #447, #444;
`specs/unified-record-spacetime-plan.md` (UA-5, UA-12, UO-18, UD-329, UD-358, UD-363, UD-365,
UD-429, UD-440, UD-442, UD-445, UD-451); `RecordLayer/ZeroMeanClock.lean`
(`torus_oddPlus_clock_reading`); `RecordLayer/ResponseLawDrift.lean` (`lawMean`,
`lawMean_add_odd`, `le_lawMean_of_sq_le`, `abs_integral_law_le`);
`RecordLayer/UnifiedTorusFamilyEther.lean` (`not_fitsFive_of_spread`,
`norm_movPlaces_four_sub_zero`); `RecordLayer/UnifiedTorusMovingChart.lean` (`movReading`);
`RecordLayer/MixedLawRejected.lean` (`torus_oddMixed_route_rejected`).
-/

@[expose] public section

noncomputable section

open CSD.CV CSD.LF4 Projectivization Matrix.UnitaryGroup MeasureTheory NormedSpace Set
open scoped Manifold ContDiff Matrix Matrix.Norms.L2Operator LinearAlgebra.Projectivization
open scoped Topology Kronecker RealInnerProductSpace

namespace CSD.RecordLayer

/-! ### A law with a small positive mean -/

/-- **A law that is not odd, with a small positive mean**: `x + x²/10⁷`. -/
def tinyMeanLaw (x : ℝ) : ℝ := x + x ^ 2 / 10 ^ 7

theorem contDiff_tinyMeanLaw : ContDiff ℝ ∞ tinyMeanLaw :=
  contDiff_id.add ((contDiff_id.pow 2).div_const _)

theorem tinyMeanLaw_zero : tinyMeanLaw 0 = 0 := by
  simp [tinyMeanLaw]

/-- The law is not odd: `Φ (−1) + Φ 1 = 2/10⁷`. -/
theorem tinyMeanLaw_not_odd : tinyMeanLaw (-1) ≠ -tinyMeanLaw 1 := by
  norm_num [tinyMeanLaw]

/-- The law is Lipschitz with constant `101/100` on `[−2, 2]`. -/
theorem tinyMeanLaw_lipschitz (x y : ℝ) (hx : |x| ≤ 2) (hy : |y| ≤ 2) :
    |tinyMeanLaw x - tinyMeanLaw y| ≤ 101 / 100 * |x - y| := by
  have e : tinyMeanLaw x - tinyMeanLaw y = (1 + (x + y) / 10 ^ 7) * (x - y) := by
    unfold tinyMeanLaw
    ring
  have ax := abs_le.1 hx
  have ay := abs_le.1 hy
  have h1 : |1 + (x + y) / 10 ^ 7| ≤ 101 / 100 := by
    rw [abs_le]
    constructor <;> linarith [ax.1, ax.2, ay.1, ay.2]
  rw [e, abs_mul]
  exact mul_le_mul_of_nonneg_right h1 (abs_nonneg _)

/-- ★ **The law's mean is positive at every amplitude that is not zero**: at least
`a²/(2 · 10⁷)`. -/
theorem lawMean_tinyMeanLaw_pos {a : ℝ} (ha : a ≠ 0) : 0 < lawMean tinyMeanLaw a := by
  have hc : Continuous fun x : ℝ => x ^ 2 / 10 ^ 7 := (continuous_id.pow 2).div_const _
  have h1 := lawMean_add_odd (Φ := fun x : ℝ => x) (Ψ := fun x : ℝ => x ^ 2 / 10 ^ 7)
    continuous_id (fun x => rfl) hc a
  have h2 := le_lawMean_of_sq_le (Φ := fun x : ℝ => x ^ 2 / 10 ^ 7) hc (g := 1 / 10 ^ 7)
    (fun x => by
      show 1 / 10 ^ 7 * x ^ 2 ≤ x ^ 2 / 10 ^ 7
      rw [one_div_mul_eq_div]) a
  have h3 : lawMean tinyMeanLaw a = lawMean (fun x : ℝ => x ^ 2 / 10 ^ 7) a := h1
  rw [h3]
  have : 0 < a ^ 2 := by positivity
  have : (0 : ℝ) < 1 / 10 ^ 7 * (a ^ 2 / 2) := by positivity
  linarith

/-! ### The run: the clock reads the proper time -/

section Instance

variable {L : ℕ} [NeZero L] {a b : ℕ}

set_option maxHeartbeats 8000000 in
/-- ★★★ **A moving clock read through a law of positive mean counts `4/5` of the flow time.**
The lattice, the messenger, the clock, the gate and the times of `torus_moving_clock_instance`.
The last pointer has the profile `(16/(10 Q)) · trainF`, starts at `(1/12, 0)` and is coupled
through `tinyMeanLaw x = x + x²/10⁷`. At any reading time within `5120 Q/20000` of the arrival
at `5120 Q` the pointer has a tick count `N` whose product with the rest tick `2π/(16/Q)` is
within `17 Q` of `4096 Q = (4/5) · 5120 Q`: the bound of the squares law's run (UD-363). -/
theorem torus_tinyMean_clock_instance {Q : ℕ} (hL : L = 65536 * Q) (hQ : 10 ^ 40 ≤ Q)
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
          contDiff_tinyMeanLaw
          trainF_periodic (scaledTrainF_periodic (16 / (10 * (Q : ℝ)))) contDiff_trainF
          (contDiff_scaledTrainF (16 / (10 * (Q : ℝ)))) s
          ((idxArenaEquiv (prodIdx e₁ e₂)
            (prodRay (Projectivization.mk ℂ _ (fastPacket_ne_zero hQ hL 0))
              (Projectivization.mk ℂ _ (movDevice_ne_zero hQ hL))), arrivalFibre),
            ((((1 / 12 : ℝ) : CircleFibre)), (0 : AddCircle (1 : ℝ))))) t N
      ∧ |(N : ℝ) * (2 * Real.pi / (16 / (Q : ℝ))) - 4096 * Q| ≤ 17 * Q := by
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
      2 * (99 / 100) * (1 - c)
        ≤ lawProfile (fun x : ℝ => x) (2 * flatAlignD
      (fun i : Fin 3 => pauli 0 ⊗ₖ pauli i)
      (pauli 2 ⊗ₖ (1 : Matrix (Fin 2) (Fin 2) ℂ)) L 2 movMu (movMu + 16 / (Q : ℝ)) chartSpinor
      (fastLo Q 0) (fun _ : Fin 3 => 10 ^ 20)) (c)
      ∧ lawProfile (fun x : ℝ => x) (2 * flatAlignD
      (fun i : Fin 3 => pauli 0 ⊗ₖ pauli i)
      (pauli 2 ⊗ₖ (1 : Matrix (Fin 2) (Fin 2) ℂ)) L 2 movMu (movMu + 16 / (Q : ℝ)) chartSpinor
      (fastLo Q 0) (fun _ : Fin 3 => 10 ^ 20)) (c)
        ≤ 2 * (1 - c) := fun c h1 h2 => by
    rw [lawProfile_id _ h1 h2]
    have hc0 : 0 ≤ 1 - c := by linarith
    have q1 := mul_le_mul_of_nonneg_right hA99 hc0
    have q2 := mul_le_mul_of_nonneg_right hAhi hc0
    constructor <;> linarith
  obtain ⟨hPc1, hPc2⟩ := hprof (1 / 3) (by norm_num) (by norm_num)
  obtain ⟨hPd1, -⟩ := hprof (-1 / 2) (by norm_num) (by norm_num)
  obtain ⟨-, hPe2⟩ := hprof (-1) (by norm_num) (by norm_num)
  have m3 := mul_le_mul hkq1 hPc1 (by norm_num) hkq0
  have m4 := mul_le_mul hkq2 hPc2 (le_trans (by norm_num) hPc1) (by norm_num)
  have m5 := mul_le_mul hkq1 hPd1 (by norm_num) hkq0
  have m6 := mul_le_mul hkq2 hPe2 (le_trans (by norm_num) (hprof (-1) (by norm_num)
    (by norm_num)).1) (by norm_num)
  -- the part with a mean: its accumulation up to `t_a`
  have hA2 : 2 * flatAlignD
      (fun i : Fin 3 => pauli 0 ⊗ₖ pauli i)
      (pauli 2 ⊗ₖ (1 : Matrix (Fin 2) (Fin 2) ℂ)) L 2 movMu (movMu + 16 / (Q : ℝ)) chartSpinor
      (fastLo Q 0) (fun _ : Fin 3 => 10 ^ 20) ≤ 2 := by linarith
  have hacc : ∀ t : ℝ, 0 ≤ t → t ≤ (5120 * (Q : ℝ) - 5120 * Q / 1500) →
      |∫ u in (0 : ℝ)..t, (fun x : ℝ => x ^ 2 / 10 ^ 7)
        (-(2 * flatAlignD
      (fun i : Fin 3 => pauli 0 ⊗ₖ pauli i)
      (pauli 2 ⊗ₖ (1 : Matrix (Fin 2) (Fin 2) ℂ)) L 2 movMu (movMu + 16 / (Q : ℝ)) chartSpinor
      (fastLo Q 0) (fun _ : Fin 3 => 10 ^ 20)
          * Real.sin ((latticeED 2 (movMu + 16 / (Q : ℝ)) (fastMom 0)
        - latticeED 2 movMu (fastMom 0)) * u)))|
      ≤ 4 / 10 ^ 7 * (5120 * (Q : ℝ) - 5120 * Q / 1500) := fun t ht0 htta => by
    have h := abs_integral_law_le (Φ := fun x : ℝ => x ^ 2 / 10 ^ 7)
      (ρ := fun u : ℝ => -(2 * flatAlignD
      (fun i : Fin 3 => pauli 0 ⊗ₖ pauli i)
      (pauli 2 ⊗ₖ (1 : Matrix (Fin 2) (Fin 2) ℂ)) L 2 movMu (movMu + 16 / (Q : ℝ)) chartSpinor
      (fastLo Q 0) (fun _ : Fin 3 => 10 ^ 20)
          * Real.sin ((latticeED 2 (movMu + 16 / (Q : ℝ)) (fastMom 0)
        - latticeED 2 movMu (fastMom 0)) * u)))
      (B := 4 / 10 ^ 7) ht0 (fun u _ _ => by
        have hs := Real.abs_sin_le_one ((latticeED 2 (movMu + 16 / (Q : ℝ)) (fastMom 0)
        - latticeED 2 movMu (fastMom 0)) * u)
        have h1 : (-(2 * flatAlignD
      (fun i : Fin 3 => pauli 0 ⊗ₖ pauli i)
      (pauli 2 ⊗ₖ (1 : Matrix (Fin 2) (Fin 2) ℂ)) L 2 movMu (movMu + 16 / (Q : ℝ)) chartSpinor
      (fastLo Q 0) (fun _ : Fin 3 => 10 ^ 20)
          * Real.sin ((latticeED 2 (movMu + 16 / (Q : ℝ)) (fastMom 0)
        - latticeED 2 movMu (fastMom 0)) * u))) ^ 2 ≤ 4 := by
          rw [neg_sq, mul_pow]
          have s2 : Real.sin ((latticeED 2 (movMu + 16 / (Q : ℝ)) (fastMom 0)
        - latticeED 2 movMu (fastMom 0)) * u) ^ 2 ≤ 1 := by
            rw [← sq_abs]
            exact pow_le_one₀ (abs_nonneg _) hs
          have a2 : (2 * flatAlignD
      (fun i : Fin 3 => pauli 0 ⊗ₖ pauli i)
      (pauli 2 ⊗ₖ (1 : Matrix (Fin 2) (Fin 2) ℂ)) L 2 movMu (movMu + 16 / (Q : ℝ)) chartSpinor
      (fastLo Q 0) (fun _ : Fin 3 => 10 ^ 20)) ^ 2 ≤ 4 := by
            nlinarith [hA0', hAhi]
          nlinarith [sq_nonneg (Real.sin ((latticeED 2 (movMu + 16 / (Q : ℝ)) (fastMom 0)
        - latticeED 2 movMu (fastMom 0)) * u)),
            sq_nonneg (2 * flatAlignD
      (fun i : Fin 3 => pauli 0 ⊗ₖ pauli i)
      (pauli 2 ⊗ₖ (1 : Matrix (Fin 2) (Fin 2) ℂ)) L 2 movMu (movMu + 16 / (Q : ℝ)) chartSpinor
      (fastLo Q 0) (fun _ : Fin 3 => 10 ^ 20))]
        show |(-(2 * flatAlignD
      (fun i : Fin 3 => pauli 0 ⊗ₖ pauli i)
      (pauli 2 ⊗ₖ (1 : Matrix (Fin 2) (Fin 2) ℂ)) L 2 movMu (movMu + 16 / (Q : ℝ)) chartSpinor
      (fastLo Q 0) (fun _ : Fin 3 => 10 ^ 20)
          * Real.sin ((latticeED 2 (movMu + 16 / (Q : ℝ)) (fastMom 0)
        - latticeED 2 movMu (fastMom 0)) * u))) ^ 2 / 10 ^ 7| ≤ 4 / 10 ^ 7
        rw [abs_of_nonneg (by positivity)]
        exact div_le_div_of_nonneg_right h1 (by positivity))
    rw [sub_zero] at h
    exact h.trans (mul_le_mul_of_nonneg_left htta (by norm_num))
  have hMb0 : (0 : ℝ) ≤ 4 / 10 ^ 7 * (5120 * (Q : ℝ) - 5120 * Q / 1500) := mul_nonneg (by
      norm_num) hta0
  -- the reading's error
  have hδe : 16 / (10 * (Q : ℝ)) * (101 / 100 * (2 * (2 / 10 ^ 6) + 1 / 10 ^ 9)
        * (5120 * Q - 5120 * Q / 1500) + 4 / 10 ^ 7 * (5120 * (Q : ℝ) - 5120 * Q / 1500))
      = 16 / (Q : ℝ) * Q * (1 / 10 * (101 / 100 * (2 * (2 / 10 ^ 6) + 1 / 10 ^ 9)
        * (5120 * 1499 / 1500) + 4 / 10 ^ 7 * (5120 * 1499 / 1500))) := by
    rw [hgΔ]
    ring
  have hδ : 16 / (10 * (Q : ℝ)) * (101 / 100 * (2 * (2 / 10 ^ 6) + 1 / 10 ^ 9)
        * (5120 * Q - 5120 * Q / 1500) + 4 / 10 ^ 7 * (5120 * (Q : ℝ) - 5120 * Q / 1500)) ≤ 4 /
            100 := by
    rw [hδe, hΔQ]
    norm_num
  have hδ0 : 0 ≤ 16 / (10 * (Q : ℝ)) * (101 / 100 * (2 * (2 / 10 ^ 6) + 1 / 10 ^ 9)
        * (5120 * Q - 5120 * Q / 1500) + 4 / 10 ^ 7 * (5120 * (Q : ℝ) - 5120 * Q / 1500)) :=
    mul_nonneg hg0.le (add_nonneg (mul_nonneg (by norm_num) hta0) hMb0)
  obtain ⟨N, hN, hb⟩ := torus_oddPlus_clock_reading e₁ e₂ cliffordThree chartSpinor_fixed
    star_chartSpinor_dotProduct (J := 2) (μ := fastMu) fastMu_pos (Jd := 2) (μ₀ := movMu)
    (μ₁ := movMu + 16 / (Q : ℝ)) hμ (by linarith) (G₁ := 0) Matrix.isHermitian_zero
    contDiff_tinyMeanLaw tinyMeanLaw_zero (K := 101 / 100) (by norm_num)
    tinyMeanLaw_lipschitz (Φo := fun x : ℝ => x) (Ψ := fun x : ℝ => x ^ 2 / 10 ^ 7)
    continuous_id ((continuous_id.pow 2).div_const _) (fun x => rfl) (fun x => rfl)
    (fun x hx => hx)
    trainF_periodic (scaledTrainF_periodic (16 / (10 * (Q : ℝ)))) contDiff_trainF
    (contDiff_scaledTrainF (16 / (10 * (Q : ℝ))))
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
    (θ := arrivalFibre)
    (ψ := ((((1 / 12 : ℝ) : CircleFibre)), (0 : AddCircle (1 : ℝ))))
    trainF_lift_zero (scaledTrainF_lift_zero _)
    (by rw [scaledTrainF_deriv_lift_zero]; linarith)
    (w := fun _ => Real.pi / 20000) (δ' := fun _ => Real.pi / 60000)
    (δd := fun _ => Real.pi / 120000)
    (c := fun s i => 2 * Real.pi / L * groupVelD 2 movMu (fastMom 0) i * s)
    (fun _ => by positivity) (fun _ => hγd) (fun _ => by linarith) (fun _ => hγ)
    (fun _ => by linarith) (fun _ => by linarith)
    (c₁ := 1 / 3) (d₁ := -1 / 2) (η := 1 / 10 ^ 9) (ε := 2 / 10 ^ 6)
    (ta := 5120 * Q - 5120 * Q / 1500)
    (tb := 5120 * Q - 5120 * Q / 20000) (tc := 5120 * Q + 5120 * Q / 20000)
    (by norm_num) (by norm_num) (by norm_num) hMb0 hacc (by norm_num)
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
      have e : 2 * (101 / 100) * (16 / (10 * (Q : ℝ))) * (2 / 10 ^ 6)
            * (5120 * Q + 5120 * Q / 20000 - (5120 * Q - 5120 * Q / 20000))
          = 16 / (Q : ℝ) * Q * (2 * (101 / 100) / 10 * (2 / 10 ^ 6) * (2 * 5120 / 20000)) := by
        rw [hgΔ]
        ring
      rw [e, hΔQ]
      norm_num)
    (by
      rw [scaledTrainF_deriv_lift_zero, abs_neg, abs_of_pos hg0,
        rep_coe_of_mem_Ioc ⟨by norm_num, by norm_num⟩]
      linarith [hδ, hδ0])
    (by
      rw [scaledTrainF_deriv_lift_zero, abs_neg, abs_of_pos hg0,
        rep_coe_of_mem_Ioc ⟨by norm_num, by norm_num⟩]
      linarith [hδ, hδ0])
    (by
      rw [scaledTrainF_deriv_lift_zero, abs_neg, abs_of_pos hg0,
        rep_coe_of_mem_Ioc ⟨by norm_num, by norm_num⟩]
      linarith [m3, hδ, hδ0])
    (by
      rw [scaledTrainF_deriv_lift_zero, abs_neg, abs_of_pos hg0,
        rep_coe_of_mem_Ioc ⟨by norm_num, by norm_num⟩]
      linarith [m4, hδ, hδ0])
    (by
      rw [scaledTrainF_deriv_lift_zero, abs_neg, abs_of_pos hg0,
        rep_coe_of_mem_Ioc ⟨by norm_num, by norm_num⟩]
      linarith [m5, hδ, hδ0])
    (by
      rw [scaledTrainF_deriv_lift_zero, abs_neg, abs_of_pos hg0,
        rep_coe_of_mem_Ioc ⟨by norm_num, by norm_num⟩]
      linarith [m6, hδ, hδ0])
    t ht1 ht2
  refine ⟨N, hN, ?_⟩
  rw [scaledTrainF_deriv_lift_zero, abs_neg, abs_of_pos hg0] at hb
  have hΔta : 16 / (Q : ℝ) * (5120 * Q - 5120 * Q / 1500)
      = 16 / (Q : ℝ) * Q * (5120 * 1499 / 1500) := by ring
  rw [hΔQ] at hΔta
  have hRt0 := mul_le_mul_of_nonneg_right hRlo hta0
  have hRt1 := mul_le_mul_of_nonneg_right hRhi hta0
  rw [mul_assoc, hΔta] at hRt0 hRt1
  have hbnd : 2 * Real.pi * (6 * (101 / 100) * (16 / (10 * (Q : ℝ)))
        * (5120 * Q - 5120 * Q / 20000 - (5120 * Q - 5120 * Q / 1500)) + 7 / 2) ≤ 216 := by
    have e : 6 * (101 / 100) * (16 / (10 * (Q : ℝ)))
          * (5120 * Q - 5120 * Q / 20000 - (5120 * Q - 5120 * Q / 1500))
        = 16 / (Q : ℝ) * Q * (6 * (101 / 100) / 10 * 5120 * (1 / 1500 - 1 / 20000)) := by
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
  have h260 : |(N : ℝ) * (2 * Real.pi) - 65536| ≤ 260 := by
    rw [abs_le]
    constructor <;> nlinarith [hb2.1, hb2.2, hRt0, hRt1]
  nlinarith [mul_le_mul_of_nonneg_right h260 (by positivity : (0 : ℝ) ≤ Q / 16)]

end Instance

/-! ### The condition for rejection -/

/-- ★★★ **The route rejects counts that follow the flow time.** For readings of the moving
group whose values at its two clocks on the axis are the route's `movReading` of `X_A` and
`X_B`, with `X_A` within `E` of the flow time `3840 Q` and `X_B` within `E` of `5120 Q`: no
point of the group's chart fits them within `e`, whenever `e + 4 E < 512 Q`. -/
theorem not_fitsFive_of_flowTime_readings {Q e E XA XB : ℝ} (hQ : 0 ≤ Q)
    (hA : |XA - 3840 * Q| ≤ E) (hB : |XB - 5120 * Q| ≤ E) (h : e + 4 * E < 512 * Q)
    {σ : Fin 5 → ℝ} (h0 : σ 0 = movReading Q XA 6) (h4 : σ 4 = movReading Q XB 8) (T : ℝ)
    (y : EuclideanSpace ℝ (Fin 3)) : ¬ FitsFive (movPlaces Q) σ e T y := by
  have aA := abs_le.1 hA
  have aB := abs_le.1 hB
  refine not_fitsFive_of_spread (i := 0) (j := 4) ?_
  rw [norm_movPlaces_four_sub_zero hQ, h0, h4]
  unfold movReading
  linarith [aA.1, aA.2, aB.1, aB.2]

end CSD.RecordLayer

end
