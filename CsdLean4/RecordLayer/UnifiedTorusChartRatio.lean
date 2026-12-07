/-
Copyright (c) 2026 Zayn Blore. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zayn Blore
-/
module

public import CsdLean4.RecordLayer.UnifiedTorusChartFast

/-!
# The chart from ratios of counts: no speed supplied

**Category:** 7-SigmaLayer (the record layer). BACKLOG #444 — the author's programme "From `Σ`
to physical spacetime", statement S1 of `specs/unified-m7-feasibility.md`, obligations UO-17
and UO-29; tenth brick: the observers of UD-321 without the speed `2J` handed to them. No new
assumption.

In UD-321 every observer multiplies its count by the tick length and by the supplied speed
`4`. Here one observer, the observer `0`, knows the distance `24576 Q` of its clock from the
source. That distance over its count is the signal speed, in sites per tick. Every other
observer converts its own count with that speed: its distance is `24576 Q · N j / N 0`. No
speed, no tick length and no flow time enters the chart: one length and four counts.

* ★★★ `torus_fast_chart_from_counts` — **for the four observers of UD-321: the distance
  `24576 Q` over each count times the tick length is `4` within `1/250`; and every point
  whose distance to each observer's site is `24576 Q · N j / N 0` is within `703 Q` of the
  origin.** The clocks are `24576 Q` away. Since UD-324 the theorem also has the chart with a
  tolerance: **the origin's distances are within `39 Q` of those from the counts, and every
  point whose distances are within `39 Q` of them is within `2813 Q` of the origin.** So the
  set of points the chart speaks of is not empty.

## Exact scope

* **One length is supplied**: the distance of the observer `0` from the source, read off the
  lattice's labelling of its sites. A one-way speed from records alone is not obtained, and
  is not expected: it needs a length or a second clock. The places of the four clocks and the
  geometry constant are supplied as before.
* **The same event calibrates and is located.** The observer `0` knows its distance to the
  source; the other three do not use theirs. A calibration on one emission used to locate
  another is not run.
* **The first statement uses each observer's own distance and the tick length**; it says the
  speed each would read is the lattice's `2J` within `1/250`. The chart does not use it.
* **Equal clocks.** The four clocks have one rate, so the ratio of two counts is a ratio of
  times. That the rates are equal is supplied.
* **The exact form supposes a point with the read distances**, and four distances in three
  dimensions need not have one; the form with a tolerance does not suppose it, and its bound
  is four times as wide. **Four flows, not put in one arena here; fixed
  clocks; one fibre and one start for each pointer; one accuracy; nearly massless, not
  massless**, as in UD-321. All times are flow times (UA-7). UO-17 and UO-29 are not met.

## References

`specs/future-work.md` (records to spacetime); `specs/unified-record-spacetime-plan.md` (UA-18,
UO-17, UO-29, UD-319, UD-321); `specs/unified-m7-feasibility.md` (S1);
`RecordLayer/UnifiedTorusChartFast.lean` (UD-321: `torus_fast_counts`, `fastT`, `fastSite`,
`fastPacket_ne_zero`); `RecordLayer/UnifiedTorusChartIsotropic.lean` (`isoPlace`,
`norm_isoPlace`, `iso_geometry_const`); `RecordLayer/UnifiedTorusChartSpeeds.lean` (UD-319:
`abs_speed_of_reading_sub_le`); `RecordLayer/RadarTrilateration.lean`
(`trilateration_stable`).
-/

@[expose] public section

noncomputable section

open CSD.CV CSD.LF4 Projectivization Matrix.UnitaryGroup MeasureTheory NormedSpace Set
open scoped Manifold ContDiff Matrix Matrix.Norms.L2Operator LinearAlgebra.Projectivization
open scoped Topology Kronecker RealInnerProductSpace

namespace CSD.RecordLayer

variable {L : ℕ} [NeZero L] {a : ℕ}

/-- ★★★ **The chart of UD-321 from ratios of counts.** The lattice, the four clocks, the four
messengers, the gates, the profile and the starts of `torus_fast_chart_instance`. At reading
times within `fastT Q/46000` of the arrival time there are tick counts `N j`, each of its
own flow, such that: the distance `24576 Q` of each clock from the origin, over
`N j · 2π/(50/Q)`, is the lattice's speed `4` within `1/250`; and every point `y` of space
whose distance to each observer's site is `24576 Q · N j / N 0` is within `703 Q` of the
origin. Four distances in three dimensions need not be the distances of any point, so the chart
is also stated with a tolerance: the origin's own distances are within `39 Q` of those from the
counts, and every point whose distances are within `39 Q` of them is within `2813 Q` of the
origin. -/
theorem torus_fast_chart_from_counts {Q : ℕ} (hL : L = 65536 * Q) (hQ : 10 ^ 40 ≤ Q)
    (e₁ : (Fin 3 → ZMod L) × (Fin 2 × Fin 2) ≃ Fin (a + 1)) (t : Fin 4 → ℝ)
    (ht1 : ∀ j, fastT Q - fastT Q / 46000 ≤ t j)
    (ht2 : ∀ j, t j ≤ fastT Q + fastT Q / 46000) :
    ∃ N : Fin 4 → ℕ,
      (∀ j, IsTickCount {x : EchoSigma (a * (1 + 1) + 1) | x.2 ∈ readyArc 2}
          {x : EchoSigma (a * (1 + 1) + 1) | x.2 ∈ displayArc}
          (fun s => coincFlow e₁ (Equiv.refl (Fin 2))
            (latticeDiracHam (L := L) (fun i : Fin 3 => pauli 0 ⊗ₖ pauli i)
              (pauli 2 ⊗ₖ (1 : Matrix (Fin 2) (Fin 2) ℂ)) 2 fastMu)
            (tickClockH (50 / (Q : ℝ))) 0
            (gateOp (Prod.fst : (Fin 3 → ZMod L) × (Fin 2 × Fin 2) → Fin 3 → ZMod L)
              (fun _ : Fin 2 => fastSite L Q j)
              (fun k k' => ¬ torusNear L (fun _ => Real.pi / 20000) k k') tickClockY)
            trainF_periodic (scaledTrainF_periodic (50 / (8 * (Q : ℝ)))) contDiff_trainF
            (contDiff_scaledTrainF (50 / (8 * (Q : ℝ)))) s
            ((idxArenaEquiv (prodIdx e₁ (Equiv.refl (Fin 2)))
              (prodRay (Projectivization.mk ℂ _ (fastPacket_ne_zero hQ hL j))
                (Projectivization.mk ℂ tickClockVec tickClockVec_ne_zero)), arrivalFibre),
              ((((1 / 12 : ℝ) : CircleFibre)), (0 : AddCircle (1 : ℝ)))))
          (t j) (N j))
      ∧ (∀ j, |24576 * (Q : ℝ) / ((N j : ℝ) * (2 * Real.pi / (50 / (Q : ℝ)))) - 4| ≤ 1 / 250)
      ∧ (∀ j, |‖(0 : EuclideanSpace ℝ (Fin 3)) - isoPlace (8192 * Q) j‖
          - 24576 * (Q : ℝ) * ((N j : ℝ) / (N 0 : ℝ))| ≤ 39 * Q)
      ∧ (∀ y : EuclideanSpace ℝ (Fin 3),
          (∀ j, |‖y - isoPlace (8192 * Q) j‖
            - 24576 * (Q : ℝ) * ((N j : ℝ) / (N 0 : ℝ))| ≤ 39 * Q) →
          ‖y‖ ≤ 2813 * Q)
      ∧ ∀ y : EuclideanSpace ℝ (Fin 3),
          (∀ j, ‖y - isoPlace (8192 * Q) j‖ = 24576 * (Q : ℝ) * ((N j : ℝ) / (N 0 : ℝ))) →
          ‖y‖ ≤ 703 * Q := by
  have hQr : (10 ^ 40 : ℝ) ≤ Q := by exact_mod_cast hQ
  have hQ0 : (0 : ℝ) < Q := by linarith [show (0 : ℝ) < 10 ^ 40 by positivity]
  have hπ1 := Real.pi_gt_d4
  have hπ2 := Real.pi_lt_d4
  have hπ0 := Real.pi_pos
  have hTe : fastT (Q : ℝ) = 6144 * Q := rfl
  obtain ⟨N, hNb⟩ := torus_fast_counts hL hQ e₁ t ht1 ht2
  have hτ : 2 * Real.pi / (50 / (Q : ℝ)) = 2 * (Real.pi * Q) / 50 := by
    field_simp
  have h7 : 7 * Real.pi / (50 / (Q : ℝ)) = 7 * (Real.pi * Q) / 50 := by
    field_simp
  have hπQ : 0 < Real.pi * (Q : ℝ) := mul_pos hπ0 hQ0
  have hτ0 : 0 < 2 * (Real.pi * (Q : ℝ)) / 50 := by positivity
  have hπQu : Real.pi * (Q : ℝ) ≤ 3.1416 * Q := mul_le_mul_of_nonneg_right hπ2.le hQ0.le
  -- each count times the tick length, in flow time
  have hw : ∀ j, |(N j : ℝ) * (2 * (Real.pi * Q) / 50) - 6143 * Q| ≤ 24 / 5 * Q := fun j => by
    have h := (hNb j).2
    rw [hτ, h7, hTe] at h
    rw [abs_le] at h ⊢
    constructor <;> linarith
  have hlow : ∀ j, 6138 * (Q : ℝ) ≤ (N j : ℝ) * (2 * (Real.pi * Q) / 50) := fun j => by
    linarith [(abs_le.1 (hw j)).1]
  have hN0 : ∀ j, 0 < (N j : ℝ) := fun j => by
    by_contra h
    rw [not_lt] at h
    have := mul_nonpos_of_nonpos_of_nonneg h hτ0.le
    linarith [hlow j]
  have hD0 : (0 : ℝ) < 8192 * Q := by positivity
  have hK0 : (0 : ℝ) ≤ 3 / (2 * (8192 * (Q : ℝ))) := by positivity
  have hkey : ∀ j, |(N j : ℝ) - (N 0 : ℝ)| * 6138 ≤ 48 / 5 * (N 0 : ℝ) := fun j => by
    have h3 := abs_sub_le ((N j : ℝ) * (2 * (Real.pi * Q) / 50)) (6143 * (Q : ℝ))
      ((N 0 : ℝ) * (2 * (Real.pi * Q) / 50))
    rw [abs_sub_comm (6143 * (Q : ℝ))] at h3
    have e : (N j : ℝ) * (2 * (Real.pi * Q) / 50) - (N 0 : ℝ) * (2 * (Real.pi * Q) / 50)
        = ((N j : ℝ) - (N 0 : ℝ)) * (2 * (Real.pi * Q) / 50) := by ring
    rw [e, abs_mul, abs_of_pos hτ0] at h3
    refine le_of_mul_le_mul_right ?_ hτ0
    have h4 := mul_le_mul_of_nonneg_left (hlow 0) (show (0 : ℝ) ≤ 48 / 5 by norm_num)
    have h5 := hw j
    have h6 := hw 0
    have e2 : |(N j : ℝ) - (N 0 : ℝ)| * 6138 * (2 * (Real.pi * Q) / 50)
        = 6138 * (|(N j : ℝ) - (N 0 : ℝ)| * (2 * (Real.pi * Q) / 50)) := by ring
    have e3 : 48 / 5 * (N 0 : ℝ) * (2 * (Real.pi * Q) / 50)
        = 48 / 5 * ((N 0 : ℝ) * (2 * (Real.pi * Q) / 50)) := by ring
    rw [e2, e3]
    linarith
  -- each distance from the ratio of counts is the true distance within `39 Q`
  have hrat : ∀ j, |24576 * (Q : ℝ) * ((N j : ℝ) / (N 0 : ℝ)) - 3 * (8192 * (Q : ℝ))|
      ≤ 39 * Q := fun j => by
    have hn := (hN0 0).ne'
    have e : 24576 * (Q : ℝ) * ((N j : ℝ) / (N 0 : ℝ)) - 3 * (8192 * (Q : ℝ))
        = 24576 * Q * (((N j : ℝ) - (N 0 : ℝ)) / (N 0 : ℝ)) := by
      field_simp
      ring
    rw [e, abs_mul, abs_of_pos (by positivity : (0 : ℝ) < 24576 * Q), abs_div,
      abs_of_pos (hN0 0)]
    have h1 : |(N j : ℝ) - (N 0 : ℝ)| / (N 0 : ℝ) ≤ 48 / 5 / 6138 := by
      rw [div_le_div_iff₀ (hN0 0) (by norm_num)]
      exact hkey j
    have h2 := mul_le_mul_of_nonneg_left h1 (show (0 : ℝ) ≤ 24576 * Q by positivity)
    linarith
  have horig : ∀ j, |‖(0 : EuclideanSpace ℝ (Fin 3)) - isoPlace (8192 * Q) j‖
      - 24576 * (Q : ℝ) * ((N j : ℝ) / (N 0 : ℝ))| ≤ 39 * Q := fun j => by
    rw [zero_sub, norm_neg, norm_isoPlace hD0.le, abs_sub_comm]
    exact hrat j
  refine ⟨N, fun j => (hNb j).1, fun j => ?_, horig, fun y hy => ?_, fun y hy => ?_⟩
  · -- the speed each observer would read
    rw [hτ]
    have hc0 : 0 < (N j : ℝ) * (2 * (Real.pi * Q) / 50) := mul_pos (hN0 j) hτ0
    have e : 24576 * (Q : ℝ) / ((N j : ℝ) * (2 * (Real.pi * Q) / 50)) - 4
        = (24576 * Q - 4 * ((N j : ℝ) * (2 * (Real.pi * Q) / 50)))
          / ((N j : ℝ) * (2 * (Real.pi * Q) / 50)) := by
      rw [eq_div_iff hc0.ne', sub_mul, div_mul_cancel₀ _ hc0.ne']
    rw [e, abs_div, abs_of_pos hc0, div_le_iff₀ hc0]
    have h := abs_le.1 (hw j)
    have h2 := hlow j
    rw [abs_le]
    constructor <;> linarith [h.1, h.2]
  · -- the chart for points that fit within the tolerance
    have hread : ∀ j, |‖y - isoPlace (8192 * Q) j‖ - ‖(0 : EuclideanSpace ℝ (Fin 3))
        - isoPlace (8192 * Q) j‖| ≤ 78 * Q := fun j => by
      have h3 := abs_sub_le ‖y - isoPlace (8192 * Q) j‖
        (24576 * (Q : ℝ) * ((N j : ℝ) / (N 0 : ℝ)))
        ‖(0 : EuclideanSpace ℝ (Fin 3)) - isoPlace (8192 * Q) j‖
      have h4 := horig j
      rw [abs_sub_comm] at h4
      linarith [hy j]
    have H := trilateration_stable (o := isoPlace (8192 * Q) 0)
      (p := fun j => isoPlace (8192 * Q) j) hK0 (iso_geometry_const hD0)
      (x := (0 : EuclideanSpace ℝ (Fin 3))) (y := y) (δ₀ := 78 * Q) (δ := fun _ => 78 * Q)
      (hread 0) hread
    simp only [zero_sub, norm_neg, norm_isoPlace hD0.le, sub_zero, Finset.sum_const,
      Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at H
    calc ‖y‖ ≤ _ := H
      _ = 2879955 / 1024 * Q := by
          push_cast
          field_simp
          ring
      _ ≤ 2813 * Q := by linarith
  · -- the chart for points with the distances exactly
    have hread : ∀ j, |‖y - isoPlace (8192 * Q) j‖ - ‖(0 : EuclideanSpace ℝ (Fin 3))
        - isoPlace (8192 * Q) j‖| ≤ 39 * Q := fun j => by
      rw [hy j, zero_sub, norm_neg, norm_isoPlace hD0.le]
      exact hrat j
    have H := trilateration_stable (o := isoPlace (8192 * Q) 0)
      (p := fun j => isoPlace (8192 * Q) j) hK0 (iso_geometry_const hD0)
      (x := (0 : EuclideanSpace ℝ (Fin 3))) (y := y) (δ₀ := 0) (δ := fun _ => 39 * Q)
      (by
        rw [hy 0, zero_sub, norm_neg, norm_isoPlace hD0.le, div_self (hN0 0).ne']
        norm_num
        ring) hread
    simp only [zero_sub, norm_neg, norm_isoPlace hD0.le, sub_zero, Finset.sum_const,
      Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at H
    calc ‖y‖ ≤ _ := H
      _ = 5755347 / 8192 * Q := by
          push_cast
          field_simp
          ring
      _ ≤ 703 * Q := by linarith

end CSD.RecordLayer

end
