/-
Copyright (c) 2026 Zayn Blore. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zayn Blore
-/
module

public import CsdLean4.RecordLayer.UnifiedReleasedLate

/-!
# The released return: the event moved inside one arena

**Category:** 7-SigmaLayer (the record layer). BACKLOG #437 (obligation UO-26, the mechanism
of UA-22; link L2 of the skeleton, `specs/unified-record-spacetime-plan.md` §9.4, condition
R5; route (γ6c) of the task plans).

In `released_late_instance` (UD-284) the event's time is the index of the event carrier's
ring, so two event times are two arenas. Here the arena is fixed (the rings, the hops, the
regions, the two pointers' profiles, the window and `c`) and only the start of the run
changes: the event carrier starts on the fine packet advanced by `θ`, that is, the same
packet further along its ring. Its occupancy of the far half is then at most `1/(100k)`
until `1250 m² (π/2 − 1/k) − θ` and at least `1 − 1/(100k)` from `1250 m² (π/2 + 1/k) − θ`:
the event has the time `625π m² − θ`.

* `chainProp_finePacket_add`, `finePacket_ne_zero_at`, `arenaObs_farHalf_free_finePacket_at`
  — the free carrier started on the advanced packet;
* ★★ `arenaObs_farHalf_finePacket_at_le`, `le_arenaObs_farHalf_finePacket_at` — its
  occupancy of the far half at the margin `1/k`;
* ★★★ `released_shifted_instance` — for `0 ≤ θ ≤ 1250 m² (π/2 − 1/k)` the detector counts
  `0` at the flow time `1250 (m² + n²)(π/2 − 1/k) − θ` and `1` at
  `1250 (m² + n²)(π/2 + 6/k) − θ`, with the readout of `released_late_instance`;
* ★★★ `released_shifted_idle_instance` — its control;
* ★★ `releasedShifted_readings` — the two reading times are the prediction
  `625π (m² + n²) − θ` minus `1250 (m² + n²)/k` and plus `7500 (m² + n²)/k`;
* ★★ `releasedShifted_separated` — if `θ' ≥ θ + 8750 (m² + n²)/k`, the run started at `θ'`
  counts `1` no later than the time at which the run started at `θ` still counts `0`.

## Honest scope

⚠️ **The event is moved by the start of its carrier.** The start `θ` is the fine packet
after the free flow time `θ`; no theorem here starts the carrier at a different site by a
translation of the ring, and `θ` is at most `1250 m² (π/2 − 1/k)`, so the event is moved
earlier than `625π m²` and not later.

⚠️ **The prediction uses supplied numbers.** Both velocities are `4/5` (UA-8), `c = 1`
(UA-22). By the test of UO-32 this is the arena's parameters restated.

⚠️ **One arena for all `θ`, but still a family in `m`, `n`, `k`.** The error
`7500 (m² + n²)/k` does not depend on `θ`; it holds the gate's and the detector's reading
times.

⚠️ **One fibre** (both second angles `0`, a null set), a product ray, the event's pointer a
gate that is not read, the event one carrier reaching a region and not the meeting of
UD-261. All times are flow times (UA-7): no clock at the receiver reads them (R7).

References: `specs/BACKLOG.md` #437; `specs/unified-record-spacetime-plan.md` (UA-8, UA-20,
UA-22, UO-26, UO-32, UD-108, UD-284, UD-285; §9.4, R5);
`specs/unified-records-spacetime-task-plans.md` (§9, route (γ6c));
`RecordLayer/UnifiedReleasedLate.lean` (`released_detector_late_records_of_occupancy`,
`releasedLate_gate`, `releasedLate_detector`, `releasedLate_times`,
`released_late_instance`); `RecordLayer/UnifiedReleasedLocated.lean` (`fineTail_le`,
`two_fifths_sq_le_one_sub_cos`); `RecordLayer/UnifiedFineTransit.lean` (`finePacket`,
`regionWeight_fine_far`, `regionWeight_fine_near`); `RecordLayer/DiracDoppler.lean`
(`chainProp_ringPacket`); `specs/future-work.md`.
-/

@[expose] public section

noncomputable section

open CSD.CV CSD.LF4 CSD.SigmaLayer Projectivization Matrix.UnitaryGroup MeasureTheory
open NormedSpace Set
open scoped Manifold ContDiff Matrix Matrix.Norms.L2Operator LinearAlgebra.Projectivization
open scoped Topology Kronecker

namespace CSD.RecordLayer

/-! ### The free carrier started on the advanced packet -/

section Fine

variable {K n k : ℕ}

/-- The chain carries the fine packet from any time: the packet at `θ` after the flow time
`s` is the packet at `θ + s`. -/
theorem chainProp_finePacket_add (n : ℕ) (θ s : ℝ) :
    chainProp (L := K + 1) (fineHop n (K + 1)) 3 s *ᵥ finePacket (L := K + 1) n θ
      = finePacket n (θ + s) := by
  unfold finePacket fineHop
  exact chainProp_ringPacket _ _ _ _ _ θ s

/-- The fine packet is not zero at any time. -/
theorem finePacket_ne_zero_at (hn : 0 < n) (hK : 640000 * n ^ 3 ≤ K + 1) (θ : ℝ) :
    finePacket (L := K + 1) n θ ≠ 0 := fun h0 => by
  have h1 := fine_chainInner hn hK θ
  rw [h0] at h1
  simp [chainInner] at h1

/-- Along the uncoupled carrier started on the fine packet at `θ`, the expectation of the far
half's projector at the flow time `s` is the weight of the packet at `θ + s`. -/
theorem arenaObs_farHalf_free_finePacket_at (hn : 0 < n) (hK : 640000 * n ^ 3 ≤ K + 1)
    (θ s : ℝ) :
    arenaObs (regionProj (farHalf (K + 1)))
        (arenaKick (idxFreeU (diracHam_isHermitian (L := K + 1) (fineHop n (K + 1)) 3) s)
          (chainRay (finePacket (L := K + 1) n θ) (finePacket_ne_zero_at hn hK θ)))
      = regionWeight (finePacket (L := K + 1) n (θ + s)) (farHalf (K + 1)) := by
  rw [arenaObs_regionProj_free_chainRay, chainProp_finePacket_add, fine_chainInner hn hK θ,
    Complex.one_re, div_one]

/-- ★★ **The advanced packet before it is within the angle `1/k` of the far half**: for
`n ≥ 100 k³`, `θ ≥ 0` and its own times `τ ≥ 0` with `θ + τ ≤ 1250 n² (π/2 − 1/k)`, the free
occupancy of the far half is at most `1/(100k)`. -/
theorem arenaObs_farHalf_finePacket_at_le (hn : 0 < n) (hK : 640000 * n ^ 3 ≤ K + 1)
    (hk : 1 ≤ k) (hnk : 100 * k ^ 3 ≤ n) {θ τ : ℝ} (hθ : 0 ≤ θ) (h0 : 0 ≤ τ)
    (h1 : θ + τ ≤ 1250 * (n : ℝ) ^ 2 * (Real.pi / 2 - 1 / (k : ℝ))) :
    arenaObs (regionProj (farHalf (K + 1)))
        (arenaKick (idxFreeU (diracHam_isHermitian (L := K + 1) (fineHop n (K + 1)) 3) τ)
          (chainRay (finePacket (L := K + 1) n θ) (finePacket_ne_zero_at hn hK θ)))
      ≤ 1 / (100 * (k : ℝ)) := by
  have hkr : (1 : ℝ) ≤ k := by exact_mod_cast hk
  have hnr : (100 : ℝ) * (k : ℝ) ^ 3 ≤ n := by exact_mod_cast hnk
  have hx0 : (0 : ℝ) ≤ 1 / (k : ℝ) := by positivity
  have hx1 : (1 : ℝ) / (k : ℝ) ≤ 1 := by
    rw [div_le_one (by linarith)]
    exact hkr
  have hw0 := arenaObs_regionProj_nonneg (farHalf (K + 1))
    (arenaKick (idxFreeU (diracHam_isHermitian (L := K + 1) (fineHop n (K + 1)) 3) τ)
      (chainRay (finePacket (L := K + 1) n θ) (finePacket_ne_zero_at hn hK θ)))
  rw [arenaObs_farHalf_free_finePacket_at hn hK θ τ] at hw0 ⊢
  exact fineTail_le hkr hnr hw0 (two_fifths_sq_le_one_sub_cos hx0 hx1)
    (regionWeight_fine_far (L := K + 1) hn hK hx0 (add_nonneg hθ h0) h1)

/-- ★★ **The advanced packet once it is the angle `1/k` inside the far half**: for
`n ≥ 100 k³` and its own times `τ` with
`1250 n² (π/2 + 1/k) ≤ θ + τ ≤ 1250 n² (3π/2 − 1/k)`, the free occupancy of the far half is
at least `1 − 1/(100k)`. -/
theorem le_arenaObs_farHalf_finePacket_at (hn : 0 < n) (hK : 640000 * n ^ 3 ≤ K + 1)
    (hk : 1 ≤ k) (hnk : 100 * k ^ 3 ≤ n) {θ τ : ℝ}
    (h0 : 1250 * (n : ℝ) ^ 2 * (Real.pi / 2 + 1 / (k : ℝ)) ≤ θ + τ)
    (h1 : θ + τ ≤ 1250 * (n : ℝ) ^ 2 * (3 * Real.pi / 2 - 1 / (k : ℝ))) :
    1 - 1 / (100 * (k : ℝ))
      ≤ arenaObs (regionProj (farHalf (K + 1)))
        (arenaKick (idxFreeU (diracHam_isHermitian (L := K + 1) (fineHop n (K + 1)) 3) τ)
          (chainRay (finePacket (L := K + 1) n θ) (finePacket_ne_zero_at hn hK θ))) := by
  have hkr : (1 : ℝ) ≤ k := by exact_mod_cast hk
  have hnr : (100 : ℝ) * (k : ℝ) ^ 3 ≤ n := by exact_mod_cast hnk
  have hx0 : (0 : ℝ) ≤ 1 / (k : ℝ) := by positivity
  have hx1 : (1 : ℝ) / (k : ℝ) ≤ 1 := by
    rw [div_le_one (by linarith)]
    exact hkr
  have hw1 := arenaObs_regionProj_le_one (farHalf (K + 1))
    (arenaKick (idxFreeU (diracHam_isHermitian (L := K + 1) (fineHop n (K + 1)) 3) τ)
      (chainRay (finePacket (L := K + 1) n θ) (finePacket_ne_zero_at hn hK θ)))
  rw [arenaObs_farHalf_free_finePacket_at hn hK θ τ] at hw1 ⊢
  have key := fineTail_le hkr hnr (sub_nonneg.2 hw1) (two_fifths_sq_le_one_sub_cos hx0 hx1)
    (regionWeight_fine_near (L := K + 1) hn hK hx0 h0 h1)
  linarith

end Fine

/-! ### The event moved -/

section Shifted

variable {N : ℕ}

set_option synthInstance.maxSize 1024 in
/-- ★★★ **The released return with the event moved inside one arena.** The readout is that
of `released_late_instance`: the two rings, the regions, the profiles, the window and
`c = 1` do not depend on `θ`. The event carrier starts on the fine packet of index `m`
advanced by `θ`. For `k ≥ 2`, `m, n ≥ 100 k³`, `7 (m² + n²) ≤ 3 k n²` and
`0 ≤ θ ≤ 1250 m² (π/2 − 1/k)` the start of the run is in the compatible region of "the
detector has counted `0` at the flow time `1250 (m² + n²)(π/2 − 1/k) − θ`" and "the detector
has counted `1` at `1250 (m² + n²)(π/2 + 6/k) − θ`". -/
theorem released_shifted_instance {J K m n k : ℕ} (hk : 2 ≤ k) (hm : 0 < m) (hn : 0 < n)
    (hmk : 100 * k ^ 3 ≤ m) (hnk : 100 * k ^ 3 ≤ n)
    (hmn : 7 * (m ^ 2 + n ^ 2) ≤ 3 * k * n ^ 2) (hJ : 640000 * m ^ 3 ≤ J + 1)
    (hK : 640000 * n ^ 3 ≤ K + 1) {θ : ℝ} (hθ0 : 0 ≤ θ)
    (hθ1 : θ ≤ 1250 * (m : ℝ) ^ 2 * (Real.pi / 2 - 1 / (k : ℝ)))
    (e : (ZMod (J + 1) × Fin 2) × (ZMod (K + 1) × Fin 2) ≃ Fin (N + 1))
    (p₀ : CPN (N + 1)) :
    (((idxArenaEquiv e (prodRay
          (chainRay (finePacket (L := J + 1) m θ) (finePacket_ne_zero_at hm hJ θ))
          (chainRay (finePacket (L := K + 1) n 0) (finePacket_ne_zero hn hK))),
        ((((1 / 6 : ℝ) : ℝ) : AddCircle (1 : ℝ)), (0 : AddCircle (1 : ℝ)))), arrivalFibre) :
        KSigma (N + 1) × KTorus)
      ∈ compatibleSet (releasedDetectorReadout e
          (diracHam (L := J + 1) (fineHop m (J + 1)) 3)
          (regionProj (farHalf (J + 1)))
          (diracHam (L := K + 1) (fineHop n (K + 1)) 3)
          (scaledTrainF_periodic (1 / (15000 * ((m : ℝ) ^ 2 + (n : ℝ) ^ 2))))
          (gateWindow_periodic (1 / 6)
            ((m : ℝ) ^ 2 / (375 * (k : ℝ) * ((m : ℝ) ^ 2 + (n : ℝ) ^ 2)))
            ((m : ℝ) ^ 2 / (7 * (k : ℝ) * ((m : ℝ) ^ 2 + (n : ℝ) ^ 2))) (4 / 5))
          (scaledTrainF_periodic ((k : ℝ) / (27500 * ((m : ℝ) ^ 2 + (n : ℝ) ^ 2))))
          (contDiff_scaledTrainF (1 / (15000 * ((m : ℝ) ^ 2 + (n : ℝ) ^ 2))))
          (contDiff_gateWindow (1 / 6)
            ((m : ℝ) ^ 2 / (375 * (k : ℝ) * ((m : ℝ) ^ 2 + (n : ℝ) ^ 2)))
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
  have hε0 : (0 : ℝ) ≤ 1 / (100 * (k : ℝ)) := by positivity
  have hκ0 : (0 : ℝ) ≤ 1 / (7500 * ((m : ℝ) ^ 2 + (n : ℝ) ^ 2)) := by positivity
  have hρ0 : (0 : ℝ) ≤ (k : ℝ) / (13750 * ((m : ℝ) ^ 2 + (n : ℝ) ^ 2)) := by positivity
  obtain ⟨w0, w1, w2, w3, g1, g2, g3⟩ := releasedLate_gate ha hb hkr
  obtain ⟨d1, d2, d3, -⟩ := releasedLate_detector hS hkr
  obtain ⟨o1, o2, o3, o4, o5, o6, o7, o8, o9, c1, c2, c3, -, -⟩ :=
    releasedLate_times ha hb hkr hmnr
  have h12 : 1250 * (m : ℝ) ^ 2 * (Real.pi / 2 - 1 / (k : ℝ))
      ≤ 1250 * (m : ℝ) ^ 2 * (Real.pi / 2 + 1 / (k : ℝ)) :=
    mul_le_mul_of_nonneg_left (by linarith [one_div_pos.2 hk0]) (by positivity)
  have hH := diracHam_isHermitian (L := J + 1) (fineHop m (J + 1)) 3
  have hHR := diracHam_isHermitian (L := K + 1) (fineHop n (K + 1)) 3
  have hPh : (regionProj (farHalf (J + 1))).IsHermitian := regionProj_isHermitian _
  have hκe : -2 * (scaledTrainF_periodic
      (1 / (15000 * ((m : ℝ) ^ 2 + (n : ℝ) ^ 2)))).deriv_periodic.lift
      (0 : AddCircle (1 : ℝ)) = 1 / (7500 * ((m : ℝ) ^ 2 + (n : ℝ) ^ 2)) := by
    rw [scaledTrainF_deriv_lift_zero]
    field_simp
    ring
  have hρe : -2 * (scaledTrainF_periodic
      ((k : ℝ) / (27500 * ((m : ℝ) ^ 2 + (n : ℝ) ^ 2)))).deriv_periodic.lift
      arrivalFibre.2 = (k : ℝ) / (13750 * ((m : ℝ) ^ 2 + (n : ℝ) ^ 2)) := by
    show -2 * (scaledTrainF_periodic
      ((k : ℝ) / (27500 * ((m : ℝ) ^ 2 + (n : ℝ) ^ 2)))).deriv_periodic.lift
      (0 : AddCircle (1 : ℝ)) = _
    rw [scaledTrainF_deriv_lift_zero]
    field_simp
    ring
  have hfree : ∀ s : ℝ, idxCarrierU hH hPh
      (scaledTrainF_periodic (1 / (15000 * ((m : ℝ) ^ 2 + (n : ℝ) ^ 2))))
      (0 : AddCircle (1 : ℝ)) s = idxFreeU hH s :=
    idxCarrierU_of_lift_eq_zero hH hPh _ (scaledTrainF_lift_zero _)
  refine released_detector_late_records_of_occupancy e hH hPh hHR _ _ _ _ _ _ p₀
    (c := 1) (by norm_num) (arenaObs_regionProj_nonneg _) (arenaObs_regionProj_le_one _) _ _
    (a₀ := 1 / 6) (δ := (m : ℝ) ^ 2 / (375 * (k : ℝ) * ((m : ℝ) ^ 2 + (n : ℝ) ^ 2)))
    (lo := (m : ℝ) ^ 2 / (7 * (k : ℝ) * ((m : ℝ) ^ 2 + (n : ℝ) ^ 2))) (hi := 4 / 5)
    (gateWindow_nonneg _ _ _ _) (gateWindow_le_one _ _ _ _)
    (fun x h1 h2 => gateWindow_eq_zero w0 w1 w2 w3 h1 h2)
    (fun x h1 h2 => gateWindow_eq_one w0 w1 w2 w3 h1 h2)
    (by rw [hκe]; exact hκ0) arrivalFibre_mem_readyArc (scaledTrainF_lift_zero _)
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
    (ε := 1 / (100 * (k : ℝ))) (q := 1 - 1 / (100 * (k : ℝ)))
    (ε' := 1 / (100 * (k : ℝ))) (q' := 1 - 1 / (100 * (k : ℝ)))
    (sub_nonneg.2 hθ1) (sub_nonneg.2 (hθ1.trans h12)) (sub_le_sub_right o3 θ)
    (sub_le_sub_right o4 θ) (sub_le_sub_right o5 θ) (sub_le_sub_right o6 θ)
    (sub_le_sub_right o7 θ) (sub_le_sub_right o8 θ)
    (fun s _ _ => arenaObs_regionProj_nonneg _ _)
    (fun s _ _ => arenaObs_regionProj_le_one _ _)
    (fun s hs hs1 => by
      rw [hfree]
      exact arenaObs_farHalf_finePacket_at_le hm hJ (by omega) hmk hθ0 hs (by linarith))
    (fun s hs hs1 => by
      rw [hfree]
      exact le_arenaObs_farHalf_finePacket_at hm hJ (by omega) hmk (by linarith)
        (by linarith))
    (by
      rw [hκe]
      exact (mul_le_mul_of_nonneg_left
        (mul_le_mul_of_nonneg_left (sub_le_self _ hθ0) hε0) hκ0).trans g1)
    (by rw [hκe, sub_sub_sub_cancel_right]; exact g2)
    (by rw [hκe]; exact (mul_le_mul_of_nonneg_left (sub_le_self _ hθ0) hκ0).trans g3)
    (fun τ hτ hτ1 => arenaObs_farHalf_finePacket_le hn hK (by omega) hnk hτ hτ1)
    (fun τ hτ hτ1 => le_arenaObs_farHalf_finePacket hn hK (by omega) hnk hτ hτ1)
    (by rw [sub_sub_sub_cancel_right]; exact c1)
    (by rw [sub_sub_sub_cancel_right]; exact c2)
    (by rw [sub_sub_sub_cancel_right]; exact c3)
    (by
      rw [hρe]
      exact (mul_le_mul_of_nonneg_left
        (mul_le_mul_of_nonneg_left (sub_le_self _ hθ0) hε0) hρ0).trans d1)
    (by rw [hρe, sub_sub_sub_cancel_right]; exact d2)
    (by
      rw [hρe, sub_sub_sub_cancel_right]
      exact (mul_le_mul_of_nonneg_left (add_le_add_left
        (mul_le_mul_of_nonneg_left (sub_le_self _ hθ0) hε0) _) hρ0).trans d3)

set_option synthInstance.maxSize 1024 in
/-- ★★★ **The control of `released_shifted_instance`.** The same start and the same carriers,
window, constant and profiles, with the event pointer coupled to nothing (`P = 0`). Then the
start of the run is in the compatible region of "the detector has counted `0` at the flow
time `1250 (m² + n²)(π/2 + 6/k) − θ`". -/
theorem released_shifted_idle_instance {J K m n k : ℕ} (hk : 2 ≤ k) (hm : 0 < m)
    (hn : 0 < n) (hnk : 100 * k ^ 3 ≤ n) (hJ : 640000 * m ^ 3 ≤ J + 1)
    (hK : 640000 * n ^ 3 ≤ K + 1) {θ : ℝ} (hθ0 : 0 ≤ θ)
    (hθ1 : θ ≤ 1250 * (m : ℝ) ^ 2 * (Real.pi / 2 - 1 / (k : ℝ)))
    (e : (ZMod (J + 1) × Fin 2) × (ZMod (K + 1) × Fin 2) ≃ Fin (N + 1))
    (p₀ : CPN (N + 1)) :
    (((idxArenaEquiv e (prodRay
          (chainRay (finePacket (L := J + 1) m θ) (finePacket_ne_zero_at hm hJ θ))
          (chainRay (finePacket (L := K + 1) n 0) (finePacket_ne_zero hn hK))),
        ((((1 / 6 : ℝ) : ℝ) : AddCircle (1 : ℝ)), (0 : AddCircle (1 : ℝ)))), arrivalFibre) :
        KSigma (N + 1) × KTorus)
      ∈ compatibleSet (releasedDetectorReadout e
          (diracHam (L := J + 1) (fineHop m (J + 1)) 3)
          (0 : Matrix (ZMod (J + 1) × Fin 2) (ZMod (J + 1) × Fin 2) ℂ)
          (diracHam (L := K + 1) (fineHop n (K + 1)) 3)
          (scaledTrainF_periodic (1 / (15000 * ((m : ℝ) ^ 2 + (n : ℝ) ^ 2))))
          (gateWindow_periodic (1 / 6)
            ((m : ℝ) ^ 2 / (375 * (k : ℝ) * ((m : ℝ) ^ 2 + (n : ℝ) ^ 2)))
            ((m : ℝ) ^ 2 / (7 * (k : ℝ) * ((m : ℝ) ^ 2 + (n : ℝ) ^ 2))) (4 / 5))
          (scaledTrainF_periodic ((k : ℝ) / (27500 * ((m : ℝ) ^ 2 + (n : ℝ) ^ 2))))
          (contDiff_scaledTrainF (1 / (15000 * ((m : ℝ) ^ 2 + (n : ℝ) ^ 2))))
          (contDiff_gateWindow (1 / 6)
            ((m : ℝ) ^ 2 / (375 * (k : ℝ) * ((m : ℝ) ^ 2 + (n : ℝ) ^ 2)))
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
  have hρ0 : (0 : ℝ) ≤ (k : ℝ) / (13750 * ((m : ℝ) ^ 2 + (n : ℝ) ^ 2)) := by positivity
  have hτ0 : 0 ≤ 1250 * (n : ℝ) ^ 2 * (Real.pi / 2 - 1 / (k : ℝ)) :=
    mul_nonneg (by positivity) (by linarith)
  have hst : 1250 * (m : ℝ) ^ 2 * (Real.pi / 2 - 1 / (k : ℝ))
      ≤ 1250 * ((m : ℝ) ^ 2 + (n : ℝ) ^ 2) * (Real.pi / 2 + 6 / (k : ℝ)) :=
    mul_le_mul (by linarith) (by linarith [div_pos (by norm_num : (0 : ℝ) < 6) hk0])
      (by linarith) (by positivity)
  obtain ⟨w0, w1, w2, w3, -, -, -⟩ := releasedLate_gate ha hb hkr
  obtain ⟨-, -, -, d4⟩ := releasedLate_detector hS hkr
  have hH := diracHam_isHermitian (L := J + 1) (fineHop m (J + 1)) 3
  have hHR := diracHam_isHermitian (L := K + 1) (fineHop n (K + 1)) 3
  have hκe : -2 * (scaledTrainF_periodic
      (1 / (15000 * ((m : ℝ) ^ 2 + (n : ℝ) ^ 2)))).deriv_periodic.lift
      (0 : AddCircle (1 : ℝ)) = 1 / (7500 * ((m : ℝ) ^ 2 + (n : ℝ) ^ 2)) := by
    rw [scaledTrainF_deriv_lift_zero]
    field_simp
    ring
  have hρe : -2 * (scaledTrainF_periodic
      ((k : ℝ) / (27500 * ((m : ℝ) ^ 2 + (n : ℝ) ^ 2)))).deriv_periodic.lift
      arrivalFibre.2 = (k : ℝ) / (13750 * ((m : ℝ) ^ 2 + (n : ℝ) ^ 2)) := by
    show -2 * (scaledTrainF_periodic
      ((k : ℝ) / (27500 * ((m : ℝ) ^ 2 + (n : ℝ) ^ 2)))).deriv_periodic.lift
      (0 : AddCircle (1 : ℝ)) = _
    rw [scaledTrainF_deriv_lift_zero]
    field_simp
    ring
  refine released_detector_idle_record_of_occupancy e hH Matrix.isHermitian_zero hHR _ _ _ _ _
    _ p₀ (c := 1) (by norm_num) (arenaObs_regionProj_nonneg _)
    (arenaObs_regionProj_le_one _) _ _ (a₀ := 1 / 6) (gateWindow_nonneg _ _ _ _)
    (gateWindow_le_one _ _ _ _) (gateWindow_eq_zero w0 w1 w2 w3 le_rfl (by linarith))
    (by rw [hκe]; positivity) arrivalFibre_mem_readyArc (scaledTrainF_lift_zero _)
    (by rw [hρe]; exact hρ0)
    (t := 1250 * ((m : ℝ) ^ 2 + (n : ℝ) ^ 2) * (Real.pi / 2 + 6 / (k : ℝ)) - θ)
    (ε' := 1 / (100 * (k : ℝ))) (sub_nonneg.2 (hθ1.trans hst))
    (fun s _ _ => arenaObs_zero' _)
    (arenaObs_farHalf_finePacket_le hn hK (by omega) hnk le_rfl hτ0)
    (by
      rw [hρe]
      exact (mul_le_mul_of_nonneg_left
        (mul_le_mul_of_nonneg_left (sub_le_self _ hθ0) hε0) hρ0).trans d4)

end Shifted

/-! ### The readings as functions of the start -/

/-- ★★ **The two reading times are the prediction `625π (m² + n²) − θ`, the event's time
`625π m² − θ` plus the transit time `625π n²`, minus `1250 (m² + n²)/k` and plus
`7500 (m² + n²)/k`.** -/
theorem releasedShifted_readings (m n k : ℕ) (θ : ℝ) :
    1250 * ((m : ℝ) ^ 2 + (n : ℝ) ^ 2) * (Real.pi / 2 - 1 / (k : ℝ)) - θ
        = (625 * Real.pi * (m : ℝ) ^ 2 - θ) + 625 * Real.pi * (n : ℝ) ^ 2
          - 1250 * ((m : ℝ) ^ 2 + (n : ℝ) ^ 2) / (k : ℝ)
      ∧ 1250 * ((m : ℝ) ^ 2 + (n : ℝ) ^ 2) * (Real.pi / 2 + 6 / (k : ℝ)) - θ
        = (625 * Real.pi * (m : ℝ) ^ 2 - θ) + 625 * Real.pi * (n : ℝ) ^ 2
          + 7500 * ((m : ℝ) ^ 2 + (n : ℝ) ^ 2) / (k : ℝ) := by
  constructor <;> ring

/-- ★★ **Two starts in one arena, two pairs of readings.** If
`θ' ≥ θ + 8750 (m² + n²)/k`, the time at which the run started at `θ'` counts `1` is not
later than the time at which the run started at `θ` still counts `0`. -/
theorem releasedShifted_separated (m n k : ℕ) {θ θ' : ℝ}
    (h : θ + 8750 * ((m : ℝ) ^ 2 + (n : ℝ) ^ 2) / (k : ℝ) ≤ θ') :
    1250 * ((m : ℝ) ^ 2 + (n : ℝ) ^ 2) * (Real.pi / 2 + 6 / (k : ℝ)) - θ'
      ≤ 1250 * ((m : ℝ) ^ 2 + (n : ℝ) ^ 2) * (Real.pi / 2 - 1 / (k : ℝ)) - θ := by
  have e : 1250 * ((m : ℝ) ^ 2 + (n : ℝ) ^ 2) * (Real.pi / 2 + 6 / (k : ℝ))
      - 1250 * ((m : ℝ) ^ 2 + (n : ℝ) ^ 2) * (Real.pi / 2 - 1 / (k : ℝ))
      = 8750 * ((m : ℝ) ^ 2 + (n : ℝ) ^ 2) / (k : ℝ) := by ring
  linarith

end CSD.RecordLayer

end
