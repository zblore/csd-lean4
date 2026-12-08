/-
Copyright (c) 2026 Zayn Blore. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zayn Blore
-/
module

public import CsdLean4.RecordLayer.UnifiedTorusReceptions
public import CsdLean4.RecordLayer.ReceptionChartFive

/-!
# A moving group's chart of an event from five tick counts

**Category:** 7-SigmaLayer (the record layer). BACKLOG #444, twenty-third brick: the chart of
`RecordLayer/ReceptionChart.lean` (UD-323) fed with tick counts of flows, obligations UO-17,
UO-29 and UO-30; links L3 and L4 of `specs/unified-record-spacetime-plan.md` §9.1 for a
moving group in `3 + 1`. No new assumption.

Five clocks of one group move along the first axis of the three-dimensional lattice at `3/5`
of the lattice's speed. Messengers leave the origin at the common start, one toward each.
Four are met at the flow time `3840 Q` (UD-333) and the fifth at `5120 Q` (UD-329). Each
clock's pointer has a tick count `N`. The observer turns it into a reading in the group's
frame: `4` times the count times the rest tick, a length at the lattice's speed `4`, less
the offset `(3/5) · q₀` of a clock started with the others in the lattice's frame, `q₀` its
place along the motion in the group's frame (`boostD_started_worldline`, UD-323).

The event, the origin at the start, has the boost `(0, 0)`. The theorem says that the five
readings locate it there within stated bounds.

* `movReading` — the corrected reading from a count times the rest tick;
* ★★★ `torus_moving_group_chart` — **there are five tick counts, each of its own flow, such
  that the origin at the time `0` fits the five corrected readings within `52 Q` (`68 Q` for
  the fifth), and every time `T` and place `y` of the group's frame that fit them within
  those tolerances have `‖y‖ ≤ 537 Q` and `|T| ≤ 264 Q`** (since UD-338; `1536 Q` and
  `1741 Q` before). The clocks rest in the group's
  frame between `7680 Q` and `19200 Q` from the origin.

## Exact scope

* **The boosted event is the origin**, because the event is the common start at the origin,
  which both frames share. The chart does locate it from the counts, and the counts are
  those of slowed clocks; but a boost of an event away from the common origin is not
  exhibited, so the transformation is tested at one event only.
* **Supplied to the observers**: the group's velocity `3/5`, the places of the five clocks in
  the group's frame, that they were started together in the lattice's frame, the rest tick
  and the lattice's speed `4`. The offsets are computed from the first two. Since UD-335 the
  places and the ideal readings that the chart's tolerances are about are those of the boost
  of the resting frame's starts and arrival times (`five_receptions_frame`).
* **Five runs.** Each clock has its own flow; the five are not put in one arena here.
* **The bound is about `3%` to `7%` of the clocks' distances** (since UD-338), from reading
  errors of `52 Q` (`68 Q` for the fifth). No estimator is computed: the statement is about every point that fits.
* **Each clock's own velocity is along the first axis; flow times (UA-7).** UO-17, UO-29 and
  UO-30 are not met.

References: `specs/future-work.md` (records to spacetime); `specs/BACKLOG.md` #444;
`specs/unified-record-spacetime-plan.md` (UO-17, UO-29, UO-30, UD-323, UD-324, UD-329, UD-333,
§9.1, §9.5); `RecordLayer/UnifiedTorusReceptions.lean` (`torus_reception_clock_instance`,
`recSite`); `RecordLayer/UnifiedTorusMovingClockInstance.lean` (`torus_moving_clock_instance`,
`movSite`); `RecordLayer/ReceptionChartFive.lean` (`five_receptions_chart`, `fivePlace`);
`RecordLayer/ReceptionChart.lean` (`reception_chart_boostD`, `boostD_started_worldline`).
-/

@[expose] public section

noncomputable section

open CSD.CV CSD.LF4 Projectivization Matrix.UnitaryGroup MeasureTheory NormedSpace Set
open scoped Manifold ContDiff Matrix Matrix.Norms.L2Operator LinearAlgebra.Projectivization
open scoped Topology Kronecker RealInnerProductSpace

namespace CSD.RecordLayer

/-- **The corrected reading of a clock of the moving group**, as a length: `4` times the
count times the rest tick `X`, less the offset `(3/4) c₀ · 1024 Q` of a clock that started at
`1024 Q · c₀` along the motion (`(3/5)` of its place `(5/4) c₀ · 1024 Q` in the group's
frame). -/
def movReading (Q X c₀ : ℝ) : ℝ := 4 * X - 3 / 4 * c₀ * (1024 * Q)

section Chart

variable {L : ℕ} [NeZero L] {a b : ℕ}

set_option maxHeartbeats 1600000 in
/-- ★★★ **A moving group's chart of an event from five tick counts.** The lattice of UD-321.
Five clocks of UD-329's kind, moving along the first axis at `12/5`: four started at the
sites `1024 Q · recC j`, each met by UD-321's messenger `j` at the flow time `3840 Q`, and
one started at `(8192 Q, 0, 0)`, met by the messenger `0` at `5120 Q`. For reading times in
the windows there are tick counts `N j` and `NE`, each of its own flow, such that, with the
corrected readings `σ = movReading Q (N · 2π/(16/Q)) c₀`: the origin at the time `0` fits the
five readings within `52 Q` (`68 Q` for the fifth), and every `T` and `y` that fit them
within those tolerances have `‖y‖ ≤ 537 Q` and `|T| ≤ 264 Q`. -/
theorem torus_moving_group_chart {Q : ℕ} (hL : L = 65536 * Q) (hQ : 10 ^ 40 ≤ Q)
    (e₁ : (Fin 3 → ZMod L) × (Fin 2 × Fin 2) ≃ Fin (a + 1))
    (e₂ : ((Fin 3 → ZMod L) × (Fin 2 × Fin 2)) × Fin 2 ≃ Fin (b + 1)) (t : Fin 4 → ℝ)
    (ht1 : ∀ j, 3840 * (Q : ℝ) - 3840 * Q / 32000 ≤ t j)
    (ht2 : ∀ j, t j ≤ 3840 * (Q : ℝ) + 3840 * Q / 32000) {tE : ℝ}
    (htE1 : 5120 * (Q : ℝ) - 5120 * Q / 20000 ≤ tE)
    (htE2 : tE ≤ 5120 * (Q : ℝ) + 5120 * Q / 20000) :
    ∃ (N : Fin 4 → ℕ) (NE : ℕ),
      (∀ j, IsTickCount {x : EchoSigma (a * (b + 1) + b) | x.2 ∈ readyArc 2}
        {x : EchoSigma (a * (b + 1) + b) | x.2 ∈ displayArc}
        (fun s => coincFlow e₁ e₂
          (latticeDiracHam (L := L) (fun i : Fin 3 => pauli 0 ⊗ₖ pauli i)
            (pauli 2 ⊗ₖ (1 : Matrix (Fin 2) (Fin 2) ℂ)) 2 fastMu)
          (deviceHamD (L := L) (fun i : Fin 3 => pauli 0 ⊗ₖ pauli i)
            (pauli 2 ⊗ₖ (1 : Matrix (Fin 2) (Fin 2) ℂ)) 2 movMu (movMu + 16 / (Q : ℝ))) 0
          (gateOp (Prod.fst : (Fin 3 → ZMod L) × (Fin 2 × Fin 2) → Fin 3 → ZMod L)
            (shiftedDeviceSiteD (S := Fin 2 × Fin 2) (recSite L Q j))
            (fun k k' => ¬ torusNear L (fun _ => Real.pi / 20000) k k')
            (levelSwap ((Fin 3 → ZMod L) × (Fin 2 × Fin 2))))
          trainF_periodic (scaledTrainF_periodic (16 / (10 * (Q : ℝ)))) contDiff_trainF
          (contDiff_scaledTrainF (16 / (10 * (Q : ℝ)))) s
          ((idxArenaEquiv (prodIdx e₁ e₂)
            (prodRay (Projectivization.mk ℂ _ (fastPacket_ne_zero hQ hL j))
              (Projectivization.mk ℂ _ (movDevice_ne_zero hQ hL))), arrivalFibre),
            ((((1 / 12 : ℝ) : CircleFibre)), (0 : AddCircle (1 : ℝ))))) (t j) (N j))
      ∧ IsTickCount {x : EchoSigma (a * (b + 1) + b) | x.2 ∈ readyArc 2}
        {x : EchoSigma (a * (b + 1) + b) | x.2 ∈ displayArc}
        (fun s => coincFlow e₁ e₂
          (latticeDiracHam (L := L) (fun i : Fin 3 => pauli 0 ⊗ₖ pauli i)
            (pauli 2 ⊗ₖ (1 : Matrix (Fin 2) (Fin 2) ℂ)) 2 fastMu)
          (deviceHamD (L := L) (fun i : Fin 3 => pauli 0 ⊗ₖ pauli i)
            (pauli 2 ⊗ₖ (1 : Matrix (Fin 2) (Fin 2) ℂ)) 2 movMu (movMu + 16 / (Q : ℝ))) 0
          (gateOp (Prod.fst : (Fin 3 → ZMod L) × (Fin 2 × Fin 2) → Fin 3 → ZMod L)
            (shiftedDeviceSiteD (S := Fin 2 × Fin 2) (movSite L Q))
            (fun k k' => ¬ torusNear L (fun _ => Real.pi / 20000) k k')
            (levelSwap ((Fin 3 → ZMod L) × (Fin 2 × Fin 2))))
          trainF_periodic (scaledTrainF_periodic (16 / (10 * (Q : ℝ)))) contDiff_trainF
          (contDiff_scaledTrainF (16 / (10 * (Q : ℝ)))) s
          ((idxArenaEquiv (prodIdx e₁ e₂)
            (prodRay (Projectivization.mk ℂ _ (fastPacket_ne_zero hQ hL 0))
              (Projectivization.mk ℂ _ (movDevice_ne_zero hQ hL))), arrivalFibre),
            ((((1 / 12 : ℝ) : CircleFibre)), (0 : AddCircle (1 : ℝ))))) tE NE
      ∧ (|‖(0 : EuclideanSpace ℝ (Fin 3)) - fivePlace Q (15 / 2) 0 0‖
            - (movReading Q ((N 0 : ℝ) * (2 * Real.pi / (16 / (Q : ℝ)))) 6 - 0)| ≤ 52 * Q
        ∧ |‖(0 : EuclideanSpace ℝ (Fin 3)) - fivePlace Q (-45 / 4) 15 0‖
            - (movReading Q ((N 1 : ℝ) * (2 * Real.pi / (16 / (Q : ℝ)))) (-9) - 0)| ≤ 52 * Q
        ∧ |‖(0 : EuclideanSpace ℝ (Fin 3)) - fivePlace Q (-45 / 4) 0 15‖
            - (movReading Q ((N 2 : ℝ) * (2 * Real.pi / (16 / (Q : ℝ)))) (-9) - 0)| ≤ 52 * Q
        ∧ |‖(0 : EuclideanSpace ℝ (Fin 3)) - fivePlace Q (5 / 4) 10 5‖
            - (movReading Q ((N 3 : ℝ) * (2 * Real.pi / (16 / (Q : ℝ)))) 1 - 0)| ≤ 52 * Q
        ∧ |‖(0 : EuclideanSpace ℝ (Fin 3)) - fivePlace Q 10 0 0‖
            - (movReading Q ((NE : ℝ) * (2 * Real.pi / (16 / (Q : ℝ)))) 8 - 0)| ≤ 68 * Q)
      ∧ ∀ (T : ℝ) (y : EuclideanSpace ℝ (Fin 3)),
        |‖y - fivePlace Q (15 / 2) 0 0‖
          - (movReading Q ((N 0 : ℝ) * (2 * Real.pi / (16 / (Q : ℝ)))) 6 - T)| ≤ 52 * Q →
        |‖y - fivePlace Q (-45 / 4) 15 0‖
          - (movReading Q ((N 1 : ℝ) * (2 * Real.pi / (16 / (Q : ℝ)))) (-9) - T)| ≤ 52 * Q →
        |‖y - fivePlace Q (-45 / 4) 0 15‖
          - (movReading Q ((N 2 : ℝ) * (2 * Real.pi / (16 / (Q : ℝ)))) (-9) - T)| ≤ 52 * Q →
        |‖y - fivePlace Q (5 / 4) 10 5‖
          - (movReading Q ((N 3 : ℝ) * (2 * Real.pi / (16 / (Q : ℝ)))) 1 - T)| ≤ 52 * Q →
        |‖y - fivePlace Q 10 0 0‖
          - (movReading Q ((NE : ℝ) * (2 * Real.pi / (16 / (Q : ℝ)))) 8 - T)| ≤ 68 * Q →
        ‖y‖ ≤ 537 * Q ∧ |T| ≤ 264 * Q := by
  have hQr : (10 ^ 40 : ℝ) ≤ Q := by exact_mod_cast hQ
  have hQ0 : (0 : ℝ) < Q := by linarith [show (0 : ℝ) < 10 ^ 40 by positivity]
  choose N hN hX using fun j =>
    torus_reception_clock_instance (a := a) (b := b) hL hQ j e₁ e₂ (ht1 j) (ht2 j)
  obtain ⟨NE, hNE, hXE⟩ := torus_moving_clock_instance (a := a) (b := b) hL hQ e₁ e₂
    htE1 htE2
  have h0 := abs_le.1 (hX 0)
  have h1 := abs_le.1 (hX 1)
  have h2 := abs_le.1 (hX 2)
  have h3 := abs_le.1 (hX 3)
  have hE := abs_le.1 hXE
  have hσA : |movReading Q ((N 0 : ℝ) * (2 * Real.pi / (16 / (Q : ℝ)))) 6
      - 1024 * Q * (15 / 2)| ≤ 52 * Q := by
    rw [movReading, abs_le]
    constructor <;> linarith [h0.1, h0.2]
  have hσB : |movReading Q ((N 1 : ℝ) * (2 * Real.pi / (16 / (Q : ℝ)))) (-9)
      - 1024 * Q * (75 / 4)| ≤ 52 * Q := by
    rw [movReading, abs_le]
    constructor <;> linarith [h1.1, h1.2]
  have hσC : |movReading Q ((N 2 : ℝ) * (2 * Real.pi / (16 / (Q : ℝ)))) (-9)
      - 1024 * Q * (75 / 4)| ≤ 52 * Q := by
    rw [movReading, abs_le]
    constructor <;> linarith [h2.1, h2.2]
  have hσD : |movReading Q ((N 3 : ℝ) * (2 * Real.pi / (16 / (Q : ℝ)))) 1
      - 1024 * Q * (45 / 4)| ≤ 52 * Q := by
    rw [movReading, abs_le]
    constructor <;> linarith [h3.1, h3.2]
  have hσE : |movReading Q ((NE : ℝ) * (2 * Real.pi / (16 / (Q : ℝ)))) 8
      - 1024 * Q * 10| ≤ 68 * Q := by
    rw [movReading, abs_le]
    constructor <;> linarith [hE.1, hE.2]
  obtain ⟨hfit, hchart⟩ := five_receptions_chart hQ0 hσA hσB hσC hσD hσE
  exact ⟨N, NE, hN, hNE, hfit, hchart⟩

end Chart

end CSD.RecordLayer

end
