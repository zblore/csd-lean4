/-
Copyright (c) 2026 Zayn Blore. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zayn Blore
-/
module

public import CsdLean4.RecordLayer.UnifiedReleasedShifted

/-!
# The released return: an open set of fibres of the event pointer

**Category:** 7-SigmaLayer (the record layer). BACKLOG #437 (obligation UO-26, the mechanism
of UA-22; link L2 of the skeleton, `specs/unified-record-spacetime-plan.md` §9.4, conditions
R2 and R3; route (γ7) of the task plans).

The instances UD-282 to UD-285 are on one fibre: the event pointer's conserved angle `φ` and
the detector's conserved angle `χ₂` are both `0`. Here `φ` ranges over an open set. On a
fibre `φ ≠ 0` the event pointer's profile does not vanish, so the event carrier is coupled
to its pointer; its occupancy of the far half is within `2 s |f(φ)|` of the free one at the
flow time `s` (the Duhamel bound of UD-57), and the pointer's rate `−2 f'(φ)` is within one
part in a hundred of its value at `φ = 0`.

* `abs_arenaObs_farHalf_coupled_sub_free_le` — the coupled carrier's occupancy of the far
  half against the free one;
* ★★ `arenaObs_farHalf_coupled_finePacket_at_le`,
  `le_arenaObs_farHalf_coupled_finePacket_at` — the coupled occupancy before and after;
* `releasedEventFibres`, `isOpen_releasedEventFibres`, `zero_mem_releasedEventFibres`,
  ★ `volume_releasedEventFibres_pos` — the fibres of the event pointer, an open set of
  positive measure;
* `releasedFibre_gate`, `releasedFibre_err` — the numbers;
* ★★★ `released_fibre_instance` — for every `φ` in that set, every start `θ` of UD-285 and
  every ready detector angle, the detector counts `0` at
  `1250 (m² + n²)(π/2 − 1/k) − θ` and `1` at `1250 (m² + n²)(π/2 + 6/k) − θ`;
* ★★★ `released_fibre_idle_instance` — its control.

## Honest scope

⚠️ **The detector's fibre is still one value.** The detector's conserved angle is `χ₂ = 0`,
where its profile vanishes. The flow with the detector is solved only there
(`hamiltonianFlow_stepEnergy_arena_of_lift_eq_zero`): on a fibre `h(χ₂) ≠ 0` the return
carrier runs under `c · b · H_R + h(χ₂) Q`, whose two terms do not commute and whose first
coefficient changes in time, and no bound for that carrier is proved. So the set of pairs
`(φ, χ₂)` reached here is an open set times a point, of measure zero in the pair. R3's aim,
a set of positive measure of fibres, is not met.

⚠️ **The window is not that of UD-284.** Its shut stretch is `m²/(150 k (m² + n²))` in place
of `m²/(375 k (m² + n²))`, to hold the larger early displacement on fibres `φ ≠ 0`.

⚠️ **The rest as in UD-285**: the speeds and `c = 1` supplied (UO-32), a family in `m`, `n`,
`k`, a product ray, the event's pointer not read, the event one carrier reaching a region,
flow times (R7).

References: `specs/BACKLOG.md` #437; `specs/unified-record-spacetime-plan.md` (UA-8, UA-20,
UA-22, UO-26, UD-57, UD-108, UD-284, UD-285, UD-286; §9.4, R2, R3);
`specs/unified-records-spacetime-task-plans.md` (§9, route (γ7));
`RecordLayer/UnifiedReleasedShifted.lean` (`arenaObs_farHalf_finePacket_at_le`,
`le_arenaObs_farHalf_finePacket_at`, `released_shifted_instance`);
`RecordLayer/UnifiedReleasedLate.lean` (`released_detector_late_records_of_occupancy`,
`releasedLate_detector`, `releasedLate_times`); `RecordLayer/UnifiedDiracClock.lean`
(`abs_arenaObs_idxCarrierU_sub_le`); `RecordLayer/UnifiedReleasedDetector.lean`
(`hamiltonianFlow_stepEnergy_arena_of_lift_eq_zero`); `RecordLayer/UnifiedFineTransit.lean`
(`fineFibres`, `volume_fineFibres_trainF_pos`); `specs/future-work.md`.
-/

@[expose] public section

noncomputable section

open CSD.CV CSD.LF4 CSD.SigmaLayer Projectivization Matrix.UnitaryGroup MeasureTheory
open NormedSpace Set
open scoped Manifold ContDiff Matrix Matrix.Norms.L2Operator LinearAlgebra.Projectivization
open scoped Topology Kronecker

namespace CSD.RecordLayer

/-! ### The coupled carrier's occupancy of the far half -/

section Coupled

variable {K n k : ℕ} {f : ℝ → ℝ}

/-- The carrier coupled to its pointer through the far half's projector, on the fibre `φ`: its
occupancy of the far half at the flow time `s ≥ 0` is within `2 s |f(φ)|` of the free
carrier's. -/
theorem abs_arenaObs_farHalf_coupled_sub_free_le (J : ℝ) (hf : Function.Periodic f 1)
    (φ : AddCircle (1 : ℝ)) (p : GenArena (ZMod (K + 1) × Fin 2)) {s : ℝ} (hs : 0 ≤ s) :
    |arenaObs (regionProj (farHalf (K + 1)))
          (arenaKick (idxCarrierU (diracHam_isHermitian (L := K + 1) J 3)
            (regionProj_isHermitian (farHalf (K + 1))) hf φ s) p)
        - arenaObs (regionProj (farHalf (K + 1)))
          (arenaKick (idxFreeU (diracHam_isHermitian (L := K + 1) J 3) s) p)|
      ≤ 2 * s * |hf.lift φ| := by
  have h0 := abs_arenaObs_idxCarrierU_sub_le (diracHam_isHermitian (L := K + 1) J 3)
    (regionProj_isHermitian (farHalf (K + 1))) hf φ (regionProj (farHalf (K + 1))) p s
  have hC := norm_regionProj_le (farHalf (K + 1))
  have hC0 := norm_nonneg (regionProj (farHalf (K + 1)))
  rw [abs_of_nonneg hs] at h0
  have hw := abs_nonneg (hf.lift φ)
  have h1 : 2 * ‖regionProj (farHalf (K + 1))‖
      * (s * (|hf.lift φ| * ‖regionProj (farHalf (K + 1))‖))
      ≤ 2 * 1 * (s * (|hf.lift φ| * 1)) := by gcongr
  linarith

/-- ★★ **The coupled carrier started on the advanced packet, before**: if
`θ + s ≤ 1250 n² (π/2 − 1/k)` and `2 s |f(φ)| ≤ w`, its occupancy of the far half at the flow
time `s` is at most `1/(100k) + w`. -/
theorem arenaObs_farHalf_coupled_finePacket_at_le (hn : 0 < n)
    (hK : 640000 * n ^ 3 ≤ K + 1) (hk : 1 ≤ k) (hnk : 100 * k ^ 3 ≤ n)
    (hf : Function.Periodic f 1) (φ : AddCircle (1 : ℝ)) {θ s w : ℝ} (hθ : 0 ≤ θ)
    (h0 : 0 ≤ s) (h1 : θ + s ≤ 1250 * (n : ℝ) ^ 2 * (Real.pi / 2 - 1 / (k : ℝ)))
    (herr : 2 * s * |hf.lift φ| ≤ w) :
    arenaObs (regionProj (farHalf (K + 1)))
        (arenaKick (idxCarrierU (diracHam_isHermitian (L := K + 1) (fineHop n (K + 1)) 3)
          (regionProj_isHermitian (farHalf (K + 1))) hf φ s)
          (chainRay (finePacket (L := K + 1) n θ) (finePacket_ne_zero_at hn hK θ)))
      ≤ 1 / (100 * (k : ℝ)) + w := by
  have hfree := arenaObs_farHalf_finePacket_at_le hn hK hk hnk hθ h0 h1
  have hd := abs_arenaObs_farHalf_coupled_sub_free_le (fineHop n (K + 1)) hf φ
    (chainRay (finePacket (L := K + 1) n θ) (finePacket_ne_zero_at hn hK θ)) h0
  have h2 := (abs_le.1 hd).2
  linarith

/-- ★★ **The coupled carrier started on the advanced packet, after**: if
`1250 n² (π/2 + 1/k) ≤ θ + s ≤ 1250 n² (3π/2 − 1/k)`, `s ≥ 0` and `2 s |f(φ)| ≤ w`, its
occupancy of the far half at the flow time `s` is at least `1 − 1/(100k) − w`. -/
theorem le_arenaObs_farHalf_coupled_finePacket_at (hn : 0 < n)
    (hK : 640000 * n ^ 3 ≤ K + 1) (hk : 1 ≤ k) (hnk : 100 * k ^ 3 ≤ n)
    (hf : Function.Periodic f 1) (φ : AddCircle (1 : ℝ)) {θ s w : ℝ} (hs : 0 ≤ s)
    (h0 : 1250 * (n : ℝ) ^ 2 * (Real.pi / 2 + 1 / (k : ℝ)) ≤ θ + s)
    (h1 : θ + s ≤ 1250 * (n : ℝ) ^ 2 * (3 * Real.pi / 2 - 1 / (k : ℝ)))
    (herr : 2 * s * |hf.lift φ| ≤ w) :
    1 - 1 / (100 * (k : ℝ)) - w
      ≤ arenaObs (regionProj (farHalf (K + 1)))
        (arenaKick (idxCarrierU (diracHam_isHermitian (L := K + 1) (fineHop n (K + 1)) 3)
          (regionProj_isHermitian (farHalf (K + 1))) hf φ s)
          (chainRay (finePacket (L := K + 1) n θ) (finePacket_ne_zero_at hn hK θ))) := by
  have hfree := le_arenaObs_farHalf_finePacket_at hn hK hk hnk h0 h1
  have hd := abs_arenaObs_farHalf_coupled_sub_free_le (fineHop n (K + 1)) hf φ
    (chainRay (finePacket (L := K + 1) n θ) (finePacket_ne_zero_at hn hK θ)) hs
  have h2 := (abs_le.1 hd).1
  linarith

end Coupled

/-! ### The fibres of the event pointer -/

/-- **The fibres of the event pointer for the indices `m`, `n` and the margin `1/k`**: the
conserved angles `φ` at which the profile `(1/(15000 (m² + n²))) · trainF` is small,
`|f(φ)| · 1150000 k (m² + n²) < 1`, and the rate `−2 f'(φ)` is within one part in a hundred
of `1/(7500 (m² + n²))`. -/
def releasedEventFibres (m n k : ℕ) : Set (AddCircle (1 : ℝ)) :=
  {φ | |(scaledTrainF_periodic (1 / (15000 * ((m : ℝ) ^ 2 + (n : ℝ) ^ 2)))).lift φ|
        * (1150000 * (k : ℝ) * ((m : ℝ) ^ 2 + (n : ℝ) ^ 2)) < 1
      ∧ 99 / 100 * (1 / (7500 * ((m : ℝ) ^ 2 + (n : ℝ) ^ 2)))
        < -2 * (scaledTrainF_periodic
          (1 / (15000 * ((m : ℝ) ^ 2 + (n : ℝ) ^ 2)))).deriv_periodic.lift φ
      ∧ -2 * (scaledTrainF_periodic
          (1 / (15000 * ((m : ℝ) ^ 2 + (n : ℝ) ^ 2)))).deriv_periodic.lift φ
        < 101 / 100 * (1 / (7500 * ((m : ℝ) ^ 2 + (n : ℝ) ^ 2)))}

/-- The fibres of the event pointer are an open set. -/
theorem isOpen_releasedEventFibres (m n k : ℕ) : IsOpen (releasedEventFibres m n k) := by
  have hc0 : Continuous (scaledTrainF_periodic
      (1 / (15000 * ((m : ℝ) ^ 2 + (n : ℝ) ^ 2)))).lift :=
    continuous_periodicLift _ (contDiff_scaledTrainF _).continuous
  have hc1 : Continuous (scaledTrainF_periodic
      (1 / (15000 * ((m : ℝ) ^ 2 + (n : ℝ) ^ 2)))).deriv_periodic.lift :=
    continuous_periodicLift _ ((contDiff_scaledTrainF _).continuous_deriv (by simp))
  exact (isOpen_lt (hc0.abs.mul continuous_const) continuous_const).and
    ((isOpen_lt continuous_const (continuous_const.mul hc1)).and
      (isOpen_lt (continuous_const.mul hc1) continuous_const))

/-- The fibre `0` is one of them. -/
theorem zero_mem_releasedEventFibres {m n : ℕ} (hn : 0 < n) (k : ℕ) :
    (0 : AddCircle (1 : ℝ)) ∈ releasedEventFibres m n k := by
  have hnr : (0 : ℝ) < n := by exact_mod_cast hn
  have hS : (0 : ℝ) < (m : ℝ) ^ 2 + (n : ℝ) ^ 2 := by positivity
  have hκ₀ : (0 : ℝ) < 1 / (7500 * ((m : ℝ) ^ 2 + (n : ℝ) ^ 2)) := by positivity
  have hκe : -2 * (scaledTrainF_periodic
      (1 / (15000 * ((m : ℝ) ^ 2 + (n : ℝ) ^ 2)))).deriv_periodic.lift
      (0 : AddCircle (1 : ℝ)) = 1 / (7500 * ((m : ℝ) ^ 2 + (n : ℝ) ^ 2)) := by
    rw [scaledTrainF_deriv_lift_zero]
    field_simp
    ring
  refine ⟨?_, ?_, ?_⟩
  · rw [scaledTrainF_lift_zero]
    simp
  · rw [hκe]
    linarith
  · rw [hκe]
    linarith

/-- ★ **The fibres of the event pointer have positive measure.** -/
theorem volume_releasedEventFibres_pos {m n : ℕ} (hn : 0 < n) (k : ℕ) :
    0 < volume (releasedEventFibres m n k) :=
  (isOpen_releasedEventFibres m n k).measure_pos volume
    ⟨0, zero_mem_releasedEventFibres hn k⟩

/-! ### The numbers on a fibre -/

/-- The window and the event pointer's rate `r` on a fibre, for `a = m²`, `b = n²` and the
margin `1/κ`: if `r` is within one part in a hundred of `1/(7500 (a + b))`, the window
`gateWindow (1/6) δ lo (4/5)` with `δ = a/(150 κ (a + b))` and `lo = a/(7 κ (a + b))` is well
formed, the pointer moves at most `δ` before the event's start at the occupancy `1/(50κ)`,
at least `lo` during the dwell at the occupancy `1 − 1/(50κ)`, and at most `4/5` up to the
second reading. -/
theorem releasedFibre_gate {a b κ r : ℝ} (ha : 0 < a) (hb : 0 < b) (hκ : 2 ≤ κ)
    (hr1 : 99 / 100 * (1 / (7500 * (a + b))) ≤ r)
    (hr2 : r ≤ 101 / 100 * (1 / (7500 * (a + b)))) :
    0 ≤ a / (150 * κ * (a + b))
      ∧ a / (150 * κ * (a + b)) < a / (7 * κ * (a + b))
      ∧ a / (7 * κ * (a + b)) ≤ 4 / 5
      ∧ a / (7 * κ * (a + b)) + 4 / 5 ≤ 1
      ∧ r * (1 / (50 * κ) * (1250 * a * (Real.pi / 2 - 1 / κ))) ≤ a / (150 * κ * (a + b))
      ∧ a / (7 * κ * (a + b))
        ≤ r * ((1 - 1 / (50 * κ))
          * (1250 * a * (Real.pi / 2 + 2 / κ) - 1250 * a * (Real.pi / 2 + 1 / κ)))
      ∧ r * (1250 * (a + b) * (Real.pi / 2 + 6 / κ)) ≤ 4 / 5 := by
  have hk0 : 0 < κ := by linarith
  have hS : 0 < a + b := by linarith
  have hπ1 := Real.pi_gt_d2
  have hπ2 := Real.pi_lt_d2
  have hx0 : 0 < 1 / κ := by positivity
  have hx1 : 1 / κ ≤ 1 / 2 := one_div_le_one_div_of_le (by norm_num) hκ
  have h6x : 6 / κ = 6 * (1 / κ) := by ring
  have h50 : 1 / (50 * κ) ≤ 1 / 100 :=
    one_div_le_one_div_of_le (by norm_num) (by linarith)
  have h50' : 0 < 1 / (50 * κ) := by positivity
  have hy0 : 0 < a / (κ * (a + b)) := by positivity
  have hy1 : a / (κ * (a + b)) ≤ 1 / 2 := by
    rw [div_le_iff₀ (by positivity)]
    linarith [mul_le_mul_of_nonneg_right hκ hS.le]
  have ew1 : a / (150 * κ * (a + b)) = a / (κ * (a + b)) / 150 := by
    field_simp
  have ew2 : a / (7 * κ * (a + b)) = a / (κ * (a + b)) / 7 := by
    field_simp
  have hX1 : 0 ≤ 1 / (50 * κ) * (1250 * a * (Real.pi / 2 - 1 / κ)) :=
    mul_nonneg h50'.le (mul_nonneg (by positivity) (by linarith))
  have e2 : (1 - 1 / (50 * κ))
      * (1250 * a * (Real.pi / 2 + 2 / κ) - 1250 * a * (Real.pi / 2 + 1 / κ))
      = (1 - 1 / (50 * κ)) * (1250 * a * (1 / κ)) := by ring
  have hX2 : 0 ≤ (1 - 1 / (50 * κ))
      * (1250 * a * (Real.pi / 2 + 2 / κ) - 1250 * a * (Real.pi / 2 + 1 / κ)) := by
    rw [e2]
    exact mul_nonneg (by linarith) (by positivity)
  have hT : 0 ≤ 1250 * (a + b) * (Real.pi / 2 + 6 / κ) := by positivity
  have G1 : 1 / (7500 * (a + b)) * (1 / (50 * κ) * (1250 * a * (Real.pi / 2 - 1 / κ)))
      = a / (κ * (a + b)) * ((Real.pi / 2 - 1 / κ) / 300) := by
    field_simp
    ring
  have G2 : 1 / (7500 * (a + b)) * ((1 - 1 / (50 * κ))
      * (1250 * a * (Real.pi / 2 + 2 / κ) - 1250 * a * (Real.pi / 2 + 1 / κ)))
      = a / (κ * (a + b)) * ((1 - 1 / (50 * κ)) / 6) := by
    field_simp
    ring
  have G3 : 1 / (7500 * (a + b)) * (1250 * (a + b) * (Real.pi / 2 + 6 / κ))
      = (Real.pi / 2 + 6 / κ) / 6 := by
    field_simp
    ring
  refine ⟨by positivity, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [ew1, ew2]
    linarith
  · rw [ew2]
    linarith
  · rw [ew2]
    linarith
  · calc r * (1 / (50 * κ) * (1250 * a * (Real.pi / 2 - 1 / κ)))
        ≤ 101 / 100 * (1 / (7500 * (a + b)))
          * (1 / (50 * κ) * (1250 * a * (Real.pi / 2 - 1 / κ))) :=
          mul_le_mul_of_nonneg_right hr2 hX1
      _ = a / (κ * (a + b)) * (101 / 100 * ((Real.pi / 2 - 1 / κ) / 300)) := by
          rw [mul_assoc, G1]
          ring
      _ ≤ a / (κ * (a + b)) * (1 / 150) :=
          mul_le_mul_of_nonneg_left (by linarith) hy0.le
      _ = a / (150 * κ * (a + b)) := by
          rw [ew1]
          ring
  · calc a / (7 * κ * (a + b)) = a / (κ * (a + b)) * (1 / 7) := by
          rw [ew2]
          ring
      _ ≤ a / (κ * (a + b)) * (99 / 100 * ((1 - 1 / (50 * κ)) / 6)) :=
          mul_le_mul_of_nonneg_left (by linarith) hy0.le
      _ = 99 / 100 * (1 / (7500 * (a + b))) * ((1 - 1 / (50 * κ))
          * (1250 * a * (Real.pi / 2 + 2 / κ) - 1250 * a * (Real.pi / 2 + 1 / κ))) := by
          rw [mul_assoc, G2]
          ring
      _ ≤ r * ((1 - 1 / (50 * κ))
          * (1250 * a * (Real.pi / 2 + 2 / κ) - 1250 * a * (Real.pi / 2 + 1 / κ))) :=
          mul_le_mul_of_nonneg_right hr1 hX2
  · calc r * (1250 * (a + b) * (Real.pi / 2 + 6 / κ))
        ≤ 101 / 100 * (1 / (7500 * (a + b)))
          * (1250 * (a + b) * (Real.pi / 2 + 6 / κ)) :=
          mul_le_mul_of_nonneg_right hr2 hT
      _ = 101 / 100 * ((Real.pi / 2 + 6 / κ) / 6) := by rw [mul_assoc, G3]
      _ ≤ 4 / 5 := by linarith

/-- The back-reaction on a fibre: a profile value `w ≥ 0` with `w · 1150000 κ S < 1` moves the
occupancy by at most `1/(100κ)` up to the second reading, `2 s w ≤ 1/(100κ)` for
`s ≤ 1250 S (π/2 + 6/κ)`. -/
theorem releasedFibre_err {S κ s w : ℝ} (hS : 0 < S) (hκ : 2 ≤ κ) (hw0 : 0 ≤ w)
    (hw : w * (1150000 * κ * S) < 1)
    (hs : s ≤ 1250 * S * (Real.pi / 2 + 6 / κ)) : 2 * s * w ≤ 1 / (100 * κ) := by
  have hk0 : 0 < κ := by linarith
  have hπ2 := Real.pi_lt_d2
  have hx1 : 6 / κ ≤ 3 := by
    rw [div_le_iff₀ hk0]
    linarith
  have h1 : s ≤ 5750 * S := by
    refine hs.trans ?_
    have : 1250 * S * (Real.pi / 2 + 6 / κ) ≤ 1250 * S * (23 / 5) :=
      mul_le_mul_of_nonneg_left (by linarith) (by positivity)
    linarith
  rw [le_div_iff₀ (by positivity)]
  calc 2 * s * w * (100 * κ) ≤ 2 * (5750 * S) * w * (100 * κ) :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_left h1 (by norm_num)) hw0) (by positivity)
    _ = w * (1150000 * κ * S) := by ring
    _ ≤ 1 := hw.le

/-! ### The instance on the fibres -/

section Fibres

variable {N : ℕ}

set_option synthInstance.maxSize 1024 in
/-- ★★★ **The released return on an open set of fibres of the event pointer.** The carriers,
the regions, the profiles and `c = 1` are those of `released_shifted_instance`; the window
is `gateWindow (1/6) (m²/(150 k (m² + n²))) (m²/(7 k (m² + n²))) (4/5)`. For `k ≥ 2`,
`m, n ≥ 100 k³`, `7 (m² + n²) ≤ 3 k n²`, `0 ≤ θ ≤ 1250 m² (π/2 − 1/k)`, every fibre
`φ ∈ releasedEventFibres m n k` of the event pointer and every ready detector pointer on the
fibre `0`, the start of the run is in the compatible region of "the detector has counted `0`
at the flow time `1250 (m² + n²)(π/2 − 1/k) − θ`" and "the detector has counted `1` at
`1250 (m² + n²)(π/2 + 6/k) − θ`". -/
theorem released_fibre_instance {J K m n k : ℕ} (hk : 2 ≤ k) (hm : 0 < m) (hn : 0 < n)
    (hmk : 100 * k ^ 3 ≤ m) (hnk : 100 * k ^ 3 ≤ n)
    (hmn : 7 * (m ^ 2 + n ^ 2) ≤ 3 * k * n ^ 2) (hJ : 640000 * m ^ 3 ≤ J + 1)
    (hK : 640000 * n ^ 3 ≤ K + 1) {θ : ℝ} (hθ0 : 0 ≤ θ)
    (hθ1 : θ ≤ 1250 * (m : ℝ) ^ 2 * (Real.pi / 2 - 1 / (k : ℝ)))
    {φ : AddCircle (1 : ℝ)} (hφ : φ ∈ releasedEventFibres m n k) {χ : KTorus}
    (hχ : χ ∈ readyArc 2) (hχ2 : χ.2 = 0)
    (e : (ZMod (J + 1) × Fin 2) × (ZMod (K + 1) × Fin 2) ≃ Fin (N + 1))
    (p₀ : CPN (N + 1)) :
    (((idxArenaEquiv e (prodRay
          (chainRay (finePacket (L := J + 1) m θ) (finePacket_ne_zero_at hm hJ θ))
          (chainRay (finePacket (L := K + 1) n 0) (finePacket_ne_zero hn hK))),
        ((((1 / 6 : ℝ) : ℝ) : AddCircle (1 : ℝ)), φ)), χ) :
        KSigma (N + 1) × KTorus)
      ∈ compatibleSet (releasedDetectorReadout e
          (diracHam (L := J + 1) (fineHop m (J + 1)) 3)
          (regionProj (farHalf (J + 1)))
          (diracHam (L := K + 1) (fineHop n (K + 1)) 3)
          (scaledTrainF_periodic (1 / (15000 * ((m : ℝ) ^ 2 + (n : ℝ) ^ 2))))
          (gateWindow_periodic (1 / 6)
            ((m : ℝ) ^ 2 / (150 * (k : ℝ) * ((m : ℝ) ^ 2 + (n : ℝ) ^ 2)))
            ((m : ℝ) ^ 2 / (7 * (k : ℝ) * ((m : ℝ) ^ 2 + (n : ℝ) ^ 2))) (4 / 5))
          (scaledTrainF_periodic ((k : ℝ) / (27500 * ((m : ℝ) ^ 2 + (n : ℝ) ^ 2))))
          (contDiff_scaledTrainF (1 / (15000 * ((m : ℝ) ^ 2 + (n : ℝ) ^ 2))))
          (contDiff_gateWindow (1 / 6)
            ((m : ℝ) ^ 2 / (150 * (k : ℝ) * ((m : ℝ) ^ 2 + (n : ℝ) ^ 2)))
            ((m : ℝ) ^ 2 / (7 * (k : ℝ) * ((m : ℝ) ^ 2 + (n : ℝ) ^ 2))) (4 / 5))
          (contDiff_scaledTrainF ((k : ℝ) / (27500 * ((m : ℝ) ^ 2 + (n : ℝ) ^ 2)))) 1
          (regionProj (farHalf (K + 1)))
          (chainRay (finePacket (L := K + 1) n 0) (finePacket_ne_zero hn hK)) p₀).semantics
        [TickReadout.startFact true
            (1250 * ((m : ℝ) ^ 2 + (n : ℝ) ^ 2) * (Real.pi / 2 - 1 / (k : ℝ)) - θ) 0,
          TickReadout.startFact true
            (1250 * ((m : ℝ) ^ 2 + (n : ℝ) ^ 2) * (Real.pi / 2 + 6 / (k : ℝ)) - θ) 1] := by
  have hkr : (2 : ℝ) ≤ k := by exact_mod_cast hk
  have hk0 : (0 : ℝ) < k := by linarith
  have hmr : (0 : ℝ) < m := by exact_mod_cast hm
  have hnr : (0 : ℝ) < n := by exact_mod_cast hn
  have ha : (0 : ℝ) < (m : ℝ) ^ 2 := by positivity
  have hb : (0 : ℝ) < (n : ℝ) ^ 2 := by positivity
  have hS : (0 : ℝ) < (m : ℝ) ^ 2 + (n : ℝ) ^ 2 := by positivity
  have hmnr : 7 * ((m : ℝ) ^ 2 + (n : ℝ) ^ 2) ≤ 3 * (k : ℝ) * (n : ℝ) ^ 2 := by
    exact_mod_cast hmn
  have hε0 : (0 : ℝ) ≤ 1 / (50 * (k : ℝ)) := by positivity
  have hε0' : (0 : ℝ) ≤ 1 / (100 * (k : ℝ)) := by positivity
  have e50 : 1 / (100 * (k : ℝ)) + 1 / (100 * (k : ℝ)) = 1 / (50 * (k : ℝ)) := by
    field_simp
    ring
  have hκ₀ : (0 : ℝ) < 1 / (7500 * ((m : ℝ) ^ 2 + (n : ℝ) ^ 2)) := by positivity
  have hρ0 : (0 : ℝ) ≤ (k : ℝ) / (13750 * ((m : ℝ) ^ 2 + (n : ℝ) ^ 2)) := by positivity
  obtain ⟨hφ1, hφ2, hφ3⟩ := hφ
  have hκ0 : 0 ≤ -2 * (scaledTrainF_periodic
      (1 / (15000 * ((m : ℝ) ^ 2 + (n : ℝ) ^ 2)))).deriv_periodic.lift φ :=
    (mul_nonneg (by norm_num) hκ₀.le).trans hφ2.le
  obtain ⟨w0, w1, w2, w3, g1, g2, g3⟩ := releasedFibre_gate ha hb hkr hφ2.le hφ3.le
  obtain ⟨d1, d2, d3, -⟩ := releasedLate_detector hS hkr
  obtain ⟨o1, o2, o3, o4, o5, o6, o7, o8, o9, c1, c2, c3, -, -⟩ :=
    releasedLate_times ha hb hkr hmnr
  have h12 : 1250 * (m : ℝ) ^ 2 * (Real.pi / 2 - 1 / (k : ℝ))
      ≤ 1250 * (m : ℝ) ^ 2 * (Real.pi / 2 + 1 / (k : ℝ)) :=
    mul_le_mul_of_nonneg_left (by linarith [one_div_pos.2 hk0]) (by positivity)
  have herr : ∀ s : ℝ, 0 ≤ s →
      s ≤ 1250 * ((m : ℝ) ^ 2 + (n : ℝ) ^ 2) * (Real.pi / 2 + 6 / (k : ℝ)) →
      2 * s * |(scaledTrainF_periodic
        (1 / (15000 * ((m : ℝ) ^ 2 + (n : ℝ) ^ 2)))).lift φ| ≤ 1 / (100 * (k : ℝ)) :=
    fun s _ hs => releasedFibre_err hS hkr (abs_nonneg _) hφ1 hs
  have hH := diracHam_isHermitian (L := J + 1) (fineHop m (J + 1)) 3
  have hHR := diracHam_isHermitian (L := K + 1) (fineHop n (K + 1)) 3
  have hPh : (regionProj (farHalf (J + 1))).IsHermitian := regionProj_isHermitian _
  have hρe : -2 * (scaledTrainF_periodic
      ((k : ℝ) / (27500 * ((m : ℝ) ^ 2 + (n : ℝ) ^ 2)))).deriv_periodic.lift
      χ.2 = (k : ℝ) / (13750 * ((m : ℝ) ^ 2 + (n : ℝ) ^ 2)) := by
    rw [hχ2, scaledTrainF_deriv_lift_zero]
    field_simp
    ring
  refine released_detector_late_records_of_occupancy e hH hPh hHR _ _ _ _ _ _ p₀
    (c := 1) (by norm_num) (arenaObs_regionProj_nonneg _) (arenaObs_regionProj_le_one _) _ _
    (a₀ := 1 / 6) (δ := (m : ℝ) ^ 2 / (150 * (k : ℝ) * ((m : ℝ) ^ 2 + (n : ℝ) ^ 2)))
    (lo := (m : ℝ) ^ 2 / (7 * (k : ℝ) * ((m : ℝ) ^ 2 + (n : ℝ) ^ 2))) (hi := 4 / 5)
    (gateWindow_nonneg _ _ _ _) (gateWindow_le_one _ _ _ _)
    (fun x h1 h2 => gateWindow_eq_zero w0 w1 w2 w3 h1 h2)
    (fun x h1 h2 => gateWindow_eq_one w0 w1 w2 w3 h1 h2)
    hκ0 hχ (by rw [hχ2]; exact scaledTrainF_lift_zero _)
    (by rw [hρe]; exact hρ0)
    (s₁ := 1250 * (m : ℝ) ^ 2 * (Real.pi / 2 - 1 / (k : ℝ)) - θ)
    (s₂ := 1250 * (m : ℝ) ^ 2 * (Real.pi / 2 + 1 / (k : ℝ)) - θ)
    (s₃ := 1250 * (m : ℝ) ^ 2 * (Real.pi / 2 + 2 / (k : ℝ)) - θ)
    (t₁ := 1250 * ((m : ℝ) ^ 2 + (n : ℝ) ^ 2) * (Real.pi / 2 - 1 / (k : ℝ)) - θ)
    (u₂ := 1250 * ((m : ℝ) ^ 2 + (n : ℝ) ^ 2) * (Real.pi / 2 + 2 / (k : ℝ)) - θ)
    (t := 1250 * ((m : ℝ) ^ 2 + (n : ℝ) ^ 2) * (Real.pi / 2 + 6 / (k : ℝ)) - θ)
    (τ₁ := 1250 * (n : ℝ) ^ 2 * (Real.pi / 2 - 1 / (k : ℝ)))
    (τ₂ := 1250 * (n : ℝ) ^ 2 * (Real.pi / 2 + 1 / (k : ℝ)))
    (τ₃ := 1250 * (n : ℝ) ^ 2 * (3 * Real.pi / 2 - 1 / (k : ℝ)))
    (ε := 1 / (50 * (k : ℝ))) (q := 1 - 1 / (50 * (k : ℝ)))
    (ε' := 1 / (100 * (k : ℝ))) (q' := 1 - 1 / (100 * (k : ℝ)))
    (sub_nonneg.2 hθ1) (sub_nonneg.2 (hθ1.trans h12)) (sub_le_sub_right o3 θ)
    (sub_le_sub_right o4 θ) (sub_le_sub_right o5 θ) (sub_le_sub_right o6 θ)
    (sub_le_sub_right o7 θ) (sub_le_sub_right o8 θ)
    (fun s _ _ => arenaObs_regionProj_nonneg _ _)
    (fun s _ _ => arenaObs_regionProj_le_one _ _)
    (fun s hs hs1 => by
      rw [← e50]
      exact arenaObs_farHalf_coupled_finePacket_at_le hm hJ (by omega) hmk _ φ hθ0 hs
        (by linarith) (herr s hs (by linarith)))
    (fun s hs hs1 => by
      have hs0 : 0 ≤ s := (sub_nonneg.2 (hθ1.trans h12)).trans hs
      have h := le_arenaObs_farHalf_coupled_finePacket_at hm hJ (by omega) hmk
        (scaledTrainF_periodic (1 / (15000 * ((m : ℝ) ^ 2 + (n : ℝ) ^ 2)))) φ (θ := θ) hs0
        (by linarith) (by linarith) (herr s hs0 (by linarith))
      rw [← e50]
      exact le_trans (by linarith) h)
    (by
      exact (mul_le_mul_of_nonneg_left
        (mul_le_mul_of_nonneg_left (sub_le_self _ hθ0) hε0) hκ0).trans g1)
    (by rw [sub_sub_sub_cancel_right]; exact g2)
    ((mul_le_mul_of_nonneg_left (sub_le_self _ hθ0) hκ0).trans g3)
    (fun τ hτ hτ1 => arenaObs_farHalf_finePacket_le hn hK (by omega) hnk hτ hτ1)
    (fun τ hτ hτ1 => le_arenaObs_farHalf_finePacket hn hK (by omega) hnk hτ hτ1)
    (by rw [sub_sub_sub_cancel_right]; exact c1)
    (by rw [sub_sub_sub_cancel_right]; exact c2)
    (by rw [sub_sub_sub_cancel_right]; exact c3)
    (by
      rw [hρe]
      exact (mul_le_mul_of_nonneg_left
        (mul_le_mul_of_nonneg_left (sub_le_self _ hθ0) hε0') hρ0).trans d1)
    (by rw [hρe, sub_sub_sub_cancel_right]; exact d2)
    (by
      rw [hρe, sub_sub_sub_cancel_right]
      exact (mul_le_mul_of_nonneg_left (add_le_add_left
        (mul_le_mul_of_nonneg_left (sub_le_self _ hθ0) hε0') _) hρ0).trans d3)

set_option synthInstance.maxSize 1024 in
/-- ★★★ **The control of `released_fibre_instance`.** The same start, fibres, carriers,
window, constant and profiles, with the event pointer coupled to nothing (`P = 0`). Then the
start of the run is in the compatible region of "the detector has counted `0` at the flow
time `1250 (m² + n²)(π/2 + 6/k) − θ`". -/
theorem released_fibre_idle_instance {J K m n k : ℕ} (hk : 2 ≤ k) (hm : 0 < m)
    (hn : 0 < n) (hnk : 100 * k ^ 3 ≤ n) (hJ : 640000 * m ^ 3 ≤ J + 1)
    (hK : 640000 * n ^ 3 ≤ K + 1) {θ : ℝ} (hθ0 : 0 ≤ θ)
    (hθ1 : θ ≤ 1250 * (m : ℝ) ^ 2 * (Real.pi / 2 - 1 / (k : ℝ)))
    {φ : AddCircle (1 : ℝ)} (hφ : φ ∈ releasedEventFibres m n k) {χ : KTorus}
    (hχ : χ ∈ readyArc 2) (hχ2 : χ.2 = 0)
    (e : (ZMod (J + 1) × Fin 2) × (ZMod (K + 1) × Fin 2) ≃ Fin (N + 1))
    (p₀ : CPN (N + 1)) :
    (((idxArenaEquiv e (prodRay
          (chainRay (finePacket (L := J + 1) m θ) (finePacket_ne_zero_at hm hJ θ))
          (chainRay (finePacket (L := K + 1) n 0) (finePacket_ne_zero hn hK))),
        ((((1 / 6 : ℝ) : ℝ) : AddCircle (1 : ℝ)), φ)), χ) :
        KSigma (N + 1) × KTorus)
      ∈ compatibleSet (releasedDetectorReadout e
          (diracHam (L := J + 1) (fineHop m (J + 1)) 3)
          (0 : Matrix (ZMod (J + 1) × Fin 2) (ZMod (J + 1) × Fin 2) ℂ)
          (diracHam (L := K + 1) (fineHop n (K + 1)) 3)
          (scaledTrainF_periodic (1 / (15000 * ((m : ℝ) ^ 2 + (n : ℝ) ^ 2))))
          (gateWindow_periodic (1 / 6)
            ((m : ℝ) ^ 2 / (150 * (k : ℝ) * ((m : ℝ) ^ 2 + (n : ℝ) ^ 2)))
            ((m : ℝ) ^ 2 / (7 * (k : ℝ) * ((m : ℝ) ^ 2 + (n : ℝ) ^ 2))) (4 / 5))
          (scaledTrainF_periodic ((k : ℝ) / (27500 * ((m : ℝ) ^ 2 + (n : ℝ) ^ 2))))
          (contDiff_scaledTrainF (1 / (15000 * ((m : ℝ) ^ 2 + (n : ℝ) ^ 2))))
          (contDiff_gateWindow (1 / 6)
            ((m : ℝ) ^ 2 / (150 * (k : ℝ) * ((m : ℝ) ^ 2 + (n : ℝ) ^ 2)))
            ((m : ℝ) ^ 2 / (7 * (k : ℝ) * ((m : ℝ) ^ 2 + (n : ℝ) ^ 2))) (4 / 5))
          (contDiff_scaledTrainF ((k : ℝ) / (27500 * ((m : ℝ) ^ 2 + (n : ℝ) ^ 2)))) 1
          (regionProj (farHalf (K + 1)))
          (chainRay (finePacket (L := K + 1) n 0) (finePacket_ne_zero hn hK)) p₀).semantics
        [TickReadout.startFact true
          (1250 * ((m : ℝ) ^ 2 + (n : ℝ) ^ 2) * (Real.pi / 2 + 6 / (k : ℝ)) - θ) 0] := by
  have hkr : (2 : ℝ) ≤ k := by exact_mod_cast hk
  have hk0 : (0 : ℝ) < k := by linarith
  have hmr : (0 : ℝ) < m := by exact_mod_cast hm
  have hnr : (0 : ℝ) < n := by exact_mod_cast hn
  have ha : (0 : ℝ) < (m : ℝ) ^ 2 := by positivity
  have hb : (0 : ℝ) < (n : ℝ) ^ 2 := by positivity
  have hS : (0 : ℝ) < (m : ℝ) ^ 2 + (n : ℝ) ^ 2 := by positivity
  have hπ1 := Real.pi_gt_d2
  have hx0 : (0 : ℝ) < 1 / (k : ℝ) := by positivity
  have hx1 : (1 : ℝ) / (k : ℝ) ≤ 1 / 2 := one_div_le_one_div_of_le (by norm_num) hkr
  have hε0 : (0 : ℝ) ≤ 1 / (100 * (k : ℝ)) := by positivity
  have hκ₀ : (0 : ℝ) < 1 / (7500 * ((m : ℝ) ^ 2 + (n : ℝ) ^ 2)) := by positivity
  have hρ0 : (0 : ℝ) ≤ (k : ℝ) / (13750 * ((m : ℝ) ^ 2 + (n : ℝ) ^ 2)) := by positivity
  have hτ0 : 0 ≤ 1250 * (n : ℝ) ^ 2 * (Real.pi / 2 - 1 / (k : ℝ)) :=
    mul_nonneg (by positivity) (by linarith)
  have hst : 1250 * (m : ℝ) ^ 2 * (Real.pi / 2 - 1 / (k : ℝ))
      ≤ 1250 * ((m : ℝ) ^ 2 + (n : ℝ) ^ 2) * (Real.pi / 2 + 6 / (k : ℝ)) :=
    mul_le_mul (by linarith) (by linarith [div_pos (by norm_num : (0 : ℝ) < 6) hk0])
      (by linarith) (by positivity)
  obtain ⟨-, hφ2, hφ3⟩ := hφ
  have hκ0 : 0 ≤ -2 * (scaledTrainF_periodic
      (1 / (15000 * ((m : ℝ) ^ 2 + (n : ℝ) ^ 2)))).deriv_periodic.lift φ :=
    (mul_nonneg (by norm_num) hκ₀.le).trans hφ2.le
  obtain ⟨w0, w1, w2, w3, -, -, -⟩ := releasedFibre_gate ha hb hkr hφ2.le hφ3.le
  obtain ⟨-, -, -, d4⟩ := releasedLate_detector hS hkr
  have hH := diracHam_isHermitian (L := J + 1) (fineHop m (J + 1)) 3
  have hHR := diracHam_isHermitian (L := K + 1) (fineHop n (K + 1)) 3
  have hρe : -2 * (scaledTrainF_periodic
      ((k : ℝ) / (27500 * ((m : ℝ) ^ 2 + (n : ℝ) ^ 2)))).deriv_periodic.lift
      χ.2 = (k : ℝ) / (13750 * ((m : ℝ) ^ 2 + (n : ℝ) ^ 2)) := by
    rw [hχ2, scaledTrainF_deriv_lift_zero]
    field_simp
    ring
  refine released_detector_idle_record_of_occupancy e hH Matrix.isHermitian_zero hHR _ _ _ _ _
    _ p₀ (c := 1) (by norm_num) (arenaObs_regionProj_nonneg _)
    (arenaObs_regionProj_le_one _) _ _ (a₀ := 1 / 6) (gateWindow_nonneg _ _ _ _)
    (gateWindow_le_one _ _ _ _) (gateWindow_eq_zero w0 w1 w2 w3 le_rfl (by linarith))
    hκ0 hχ (by rw [hχ2]; exact scaledTrainF_lift_zero _)
    (by rw [hρe]; exact hρ0)
    (t := 1250 * ((m : ℝ) ^ 2 + (n : ℝ) ^ 2) * (Real.pi / 2 + 6 / (k : ℝ)) - θ)
    (ε' := 1 / (100 * (k : ℝ))) (sub_nonneg.2 (hθ1.trans hst))
    (fun s _ _ => arenaObs_zero' _)
    (arenaObs_farHalf_finePacket_le hn hK (by omega) hnk le_rfl hτ0)
    (by
      rw [hρe]
      exact (mul_le_mul_of_nonneg_left
        (mul_le_mul_of_nonneg_left (sub_le_self _ hθ0) hε0) hρ0).trans d4)

end Fibres

end CSD.RecordLayer

end
