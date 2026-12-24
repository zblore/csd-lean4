/-
Copyright (c) 2026 Zayn Blore. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zayn Blore
-/
module

public import CsdLean4.RecordLayer.PerturbedClockRate

/-!
# A set of starts that does not shrink cannot keep a clock's error fixed in ticks

**Category:** 7-SigmaLayer (the record layer). BACKLOG #447 (node N1 and the finding F7 of
`specs/operational-spacetime-architecture.md`: the region of starts). No new assumption.

The sets of starts of `torus_family_triangle_robust`, `torus_family_six_triangles_one_flow`
and `torus_record_and_two_groups_open_starts` shrink as the index `k` of the family grows.
This module records, in one flow, why a set of fixed size cannot do with the same error: off
the fibre where the profiles vanish the pointers act back on the clock, the clock's rate is
raised, and its reading with the rest tick runs fast by a fixed fraction of the run.

* ★★★ `tickClock_six_pointers_error_grows` — **the tick clock of rate `R` with six pointers on
  its quadrature, in one flow, all six pointers started at `(1/12, x)` with `|x| < 1/100`: at
  every flow time `T ≥ 0` the first pointer has a count `N` whose reading `N · 2π/R` exceeds
  `T` by at least `((6/10) trainF x)² T − 2π/R` and by at most
  `2 ((6/10) trainF x)² T + 2π/R`.**

So at a fixed offset `x ≠ 0` (with `trainF x ≠ 0`) the error of the reading grows in proportion
to the run. An error of at most `B` ticks at the flow time `T` forces
`((6/10) trainF x)² T ≤ (B + 1) · 2π/R`: the offset must fall as `1/√T`, and by the upper
bound it need not fall faster.

## Exact scope

* **The clock alone, at rest, with the gate open throughout**, as in
  `RecordLayer/PerturbedClockRate.lean`: no carrier moves and there is no projector in the
  pointers' observable. It is not the triangle, and not the one arena of the limiting speed.
  For those the orbit with the pointers' terms is not solved; their sets of starts are shown
  to suffice, at `k⁻²` for the pointers, and are not shown to be necessary at that rate.
* **A lower bound for one family of starts**, the six pointers at the same offset `x`. It is
  an instance, enough to show that the error is not bounded in the run for a set of starts
  that contains it.
* **`trainF x = −sin(2π x)/(2π)`**, the pointers' profile; it is not zero for `0 < |x| < 1/2`,
  which is not used here.

References: `specs/BACKLOG.md` #447; `specs/operational-spacetime-architecture.md` (N1, F7);
`specs/unified-record-spacetime-plan.md` (UD-370, UD-391);
`RecordLayer/PerturbedClockRate.lean` (`perturbed_clock_count`, `perturbed_reading_bounds`,
`tickSix`, `fibreH6_tickClock`, `tickClock_six_pointers_uniform`);
`RecordLayer/TriangleFibreDrift.lean` (`hexaRun_fibre`); `RecordLayer/UnifiedTriFibre.lean`
(`scaledTrainF_near`, `scaledTrainF_lift_coe`); `specs/future-work.md`.
-/

@[expose] public section

noncomputable section

open CSD.CV CSD.LF4 Projectivization Matrix.UnitaryGroup MeasureTheory NormedSpace Set
open scoped Manifold ContDiff Matrix Matrix.Norms.L2Operator LinearAlgebra.Projectivization
open scoped Topology Kronecker RealInnerProductSpace

namespace CSD.RecordLayer

set_option maxHeartbeats 1600000 in
set_option synthInstance.maxSize 4096 in
/-- ★★★ **At a fixed pointer offset the clock's error grows with the run.** The tick clock of
rate `R > 0` with six pointers coupled to its quadrature, in one flow, all six started at
`(1/12, x)` with `|x| < 1/100`. At every flow time `T ≥ 0` the first pointer has a count `N`
with

`((6/10) trainF x)² T − 2π/R ≤ N · 2π/R − T ≤ 2 ((6/10) trainF x)² T + 2π/R`. -/
theorem tickClock_six_pointers_error_grows {R : ℝ} (hR : 0 < R) {x : ℝ} (hx : |x| < 1 / 100)
    {T : ℝ} (hT : 0 ≤ T) :
    ∃ N : ℕ, IsTickCount {y : HexaSigma 1 | y.1.1.1.1.1.2 ∈ readyArc 2}
          {y : HexaSigma 1 | y.1.1.1.1.1.2 ∈ displayArc}
          (tickSix R ((((1 / 12 : ℝ) : CircleFibre)), ((x : ℝ) : AddCircle (1 : ℝ)))
            ((((1 / 12 : ℝ) : CircleFibre)), ((x : ℝ) : AddCircle (1 : ℝ)))
            ((((1 / 12 : ℝ) : CircleFibre)), ((x : ℝ) : AddCircle (1 : ℝ)))
            ((((1 / 12 : ℝ) : CircleFibre)), ((x : ℝ) : AddCircle (1 : ℝ)))
            ((((1 / 12 : ℝ) : CircleFibre)), ((x : ℝ) : AddCircle (1 : ℝ)))
            ((((1 / 12 : ℝ) : CircleFibre)), ((x : ℝ) : AddCircle (1 : ℝ)))) T N
      ∧ (6 / 10 * trainF x) ^ 2 * T - 2 * Real.pi / R ≤ (N : ℝ) * (2 * Real.pi / R) - T
      ∧ (N : ℝ) * (2 * Real.pi / R) - T
          ≤ 2 * Real.pi / R + 2 * (6 / 10 * trainF x) ^ 2 * T := by
  obtain ⟨θ, hθ⟩ : ∃ θ : KTorus,
      θ = ((((1 / 12 : ℝ) : CircleFibre)), ((x : ℝ) : AddCircle (1 : ℝ))) := ⟨_, rfl⟩
  rw [← hθ]
  have hθ1 : θ.1 = ((1 / 12 + 0 : ℝ) : AddCircle (1 : ℝ)) := by
    rw [hθ, add_zero]
  have hθ2 : θ.2 = ((x : ℝ) : AddCircle (1 : ℝ)) := by rw [hθ]
  have hg0 : (0 : ℝ) < R / 10 := by positivity
  have hgabs : |R / 10| ≤ R / 10 := (abs_of_pos hg0).le
  have aθ := scaledTrainF_near (g := R / 10) hθ2 hgabs hx.le
  have hH := tickClockH_isHermitian R
  have hY := tickClockY_isHermitian
  have hF := fibreH6_isHermitian hH hY hY hY hY hY hY
    ((scaledTrainF_periodic (R / 10)).lift θ.2) ((scaledTrainF_periodic (R / 10)).lift θ.2)
    ((scaledTrainF_periodic (R / 10)).lift θ.2) ((scaledTrainF_periodic (R / 10)).lift θ.2)
    ((scaledTrainF_periodic (R / 10)).lift θ.2) ((scaledTrainF_periodic (R / 10)).lift θ.2)
  have hrun := fun t => hexaRun_fibre (Equiv.refl (Fin 2)) hH hY hY hY hY hY hY
    (scaledTrainF_periodic (R / 10)) (scaledTrainF_periodic (R / 10))
    (scaledTrainF_periodic (R / 10))
    (scaledTrainF_periodic (R / 10)) (scaledTrainF_periodic (R / 10))
    (scaledTrainF_periodic (R / 10))
    (contDiff_scaledTrainF (R / 10)) (contDiff_scaledTrainF (R / 10))
    (contDiff_scaledTrainF (R / 10))
    (contDiff_scaledTrainF (R / 10)) (contDiff_scaledTrainF (R / 10))
    (contDiff_scaledTrainF (R / 10))
    (Projectivization.mk ℂ tickClockVec tickClockVec_ne_zero) θ θ θ θ θ θ hF t
  have hπ : ∀ t, (tickSix R θ θ θ θ θ θ t).1.1.1.1.1.2
      = pshift (freeShift (tickClock_add_isHermitian R
            ((scaledTrainF_periodic (R / 10)).lift θ.2
              + (scaledTrainF_periodic (R / 10)).lift θ.2
              + (scaledTrainF_periodic (R / 10)).lift θ.2
              + (scaledTrainF_periodic (R / 10)).lift θ.2
              + (scaledTrainF_periodic (R / 10)).lift θ.2
              + (scaledTrainF_periodic (R / 10)).lift θ.2)) tickClockY
          ((scaledTrainF_periodic (R / 10)).deriv_periodic.lift θ.2)
          (Projectivization.mk ℂ tickClockVec tickClockVec_ne_zero) t) θ := fun t => by
    have h := congrArg (fun y : HexaSigma 1 => y.1.1.1.1.1.2) (hrun t)
    rw [freeShift_congr (fibreH6_tickClock R _ _ _ _ _ _) hF
      (tickClock_add_isHermitian R _)] at h
    exact h
  obtain ⟨a, ha⟩ : ∃ a : ℝ, a = (scaledTrainF_periodic (R / 10)).lift θ.2 := ⟨_, rfl⟩
  rw [← ha] at hπ
  have ea : a = R / 10 * trainF x := by
    rw [ha, hθ2, scaledTrainF_lift_coe]
  have ha1 : |a| ≤ R / 1000 := by
    rw [ha]
    have := aθ.1
    linarith
  have a1 := abs_le.1 ha1
  obtain ⟨N, hN, hb⟩ := perturbed_clock_count hR (c := a + a + a + a + a + a)
    (π := fun y : HexaSigma 1 => y.1.1.1.1.1.2) (γ := tickSix R θ θ θ θ θ θ) (θ := θ)
    hπ hθ1 (by norm_num) (by rw [abs_le]; constructor <;> linarith [a1.1, a1.2])
    (by
      have := aθ.2.2
      linarith) hT
  obtain ⟨r1, -, r3⟩ := perturbed_reading_bounds hR hT hb
  have e : (a + a + a + a + a + a) / R = 6 / 10 * trainF x := by
    rw [ea]
    field_simp
    ring
  rw [e] at r1 r3
  exact ⟨N, hN, r3 (by rw [abs_le]; constructor <;> linarith [a1.1, a1.2]), r1⟩

end CSD.RecordLayer

end
