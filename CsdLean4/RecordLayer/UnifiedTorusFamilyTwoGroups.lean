/-
Copyright (c) 2026 Zayn Blore. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zayn Blore
-/
module

public import CsdLean4.RecordLayer.UnifiedTorusFamilySecondEvent

/-!
# The two groups compared along the family

**Category:** 7-SigmaLayer (the record layer). BACKLOG #444, thirty-fifth brick: the last part
of the dynamical half of obligation UO-31. No new assumption.

The four charts along the family (UD-343, UD-344, UD-345) fed to the kinematic half
(`two_groups_charts_linear`, UD-342) in the unit `Q k`, with the readings' error `e = 52 Q`.
That theorem needs `e ≤ 24 Q k`, which holds for `k ≥ 3`. Every comparison then has an error
that is fixed while the distances, the events' separation and the interval grow with `k`.

* `famMovReadings`, `famRestReadings` — the five corrected readings of a group;
* ★★★ `torus_two_groups_family` — **for `k ≥ 3` there are twenty tick counts, each of its own
  flow, such that, with `e = 52 Q`: each group's charts of each event are within `18 e`/`6 e`
  (moving) and `22 e`/`9 e` (resting) of the event; at each event the boost of every resting
  chart point is within `34 e` in time and `53 e` in place of every moving chart point; at the
  second event the Galilean image is at least `768 Q k − 15 e` later; the velocity read from the
  resting charts is within `e/(62 Q k)` of `3/5`; and the two groups' squared intervals differ
  by at most `504000 Q k e`.**

## Exact scope

* **What shrinks.** Against the events' separation (`3840 Q k` in time) the comparison errors
  fall as `1/k`; the velocity's error is `26/(31 k)`, and the intervals' difference against the
  interval itself (`≈ 9.4 · 10⁶ Q² k²`) is about `2.8/k`. The constants are large; no limit is
  taken and what the limit keeps of the lattice is not stated in Lean.
* **`k ≥ 3`**, from the moving readings' error `52 Q` against the theorem's `24 Q k`; and
  `Q ≥ 10⁴⁰ k⁸`.
* **Twenty flows, not one arena**; the events are where prepared packets cross; the velocity
  `3/5`, the places and the offsets are supplied (the places are the fabric's, the author's
  decision under UO-28); the boost comparisons use the supplied `3/5`; flow times (UA-7).

References: `specs/future-work.md` (records to spacetime); `specs/BACKLOG.md` #444;
`specs/unified-record-spacetime-plan.md` (UO-31, UD-342 to UD-345);
`RecordLayer/ReceptionChartLinear.lean` (`two_groups_charts_linear`);
`RecordLayer/UnifiedTorusRestFamily.lean` (`torus_rest_family_chart`);
`RecordLayer/UnifiedTorusMovingFamily.lean` (`torus_moving_family_chart`);
`RecordLayer/UnifiedTorusFamilySecondEvent.lean` (`torus_moving_family_second_event`,
`torus_rest_family_second_event`).
-/

@[expose] public section

noncomputable section

open CSD.CV CSD.LF4 Projectivization Matrix.UnitaryGroup MeasureTheory NormedSpace Set
open scoped Manifold ContDiff Matrix Matrix.Norms.L2Operator LinearAlgebra.Projectivization
open scoped Topology Kronecker RealInnerProductSpace

namespace CSD.RecordLayer

/-- The moving group's five corrected readings along the family. -/
def famMovReadings (Q k : ℕ) (N : Fin 4 → ℕ) (NE : ℕ) : Fin 5 → ℝ :=
  ![movReading ((Q : ℝ) * k) ((N 0 : ℝ) * (2 * Real.pi / (16 / (Q : ℝ)))) 6,
    movReading ((Q : ℝ) * k) ((N 1 : ℝ) * (2 * Real.pi / (16 / (Q : ℝ)))) (-9),
    movReading ((Q : ℝ) * k) ((N 2 : ℝ) * (2 * Real.pi / (16 / (Q : ℝ)))) (-9),
    movReading ((Q : ℝ) * k) ((N 3 : ℝ) * (2 * Real.pi / (16 / (Q : ℝ)))) 1,
    movReading ((Q : ℝ) * k) ((NE : ℝ) * (2 * Real.pi / (16 / (Q : ℝ)))) 8]

/-- The resting group's five readings. -/
def famRestReadings (Q : ℕ) (M : Fin 4 → ℕ) (MF : ℕ) : Fin 5 → ℝ :=
  ![restReading Q (M 0), restReading Q (M 1), restReading Q (M 2), restReading Q (M 3),
    restReading Q MF]

section Compare

variable {L : ℕ} [NeZero L] {a b : ℕ}

set_option maxHeartbeats 3200000 in
/-- ★★★ **The two groups compared along the family.** For `k ≥ 3`, `Q ≥ 10⁴⁰ k⁸`,
`L = 65536 Q k`, and reading times in the windows of `torus_moving_family_chart`,
`torus_moving_family_second_event`, `torus_rest_family_chart` and
`torus_rest_family_second_event`, there are twenty tick counts, each of its own flow, whose
readings give, with `e = 52 Q` and in the unit `Q k`, every conclusion of
`two_groups_charts_linear`: the four charts, the boost comparison at each event, the Galilean
gap at the second, the velocity read and the agreement of the squared intervals. -/
theorem torus_two_groups_family {Q k : ℕ} (hk : 3 ≤ k) (hQ : 10 ^ 40 * k ^ 8 ≤ Q)
    (hL : L = 65536 * Q * k)
    (e₁ : (Fin 3 → ZMod L) × (Fin 2 × Fin 2) ≃ Fin (a + 1))
    (e₂ : ((Fin 3 → ZMod L) × (Fin 2 × Fin 2)) × Fin 2 ≃ Fin (b + 1))
    (t₁ t₂ s₁ s₂ : Fin 4 → ℝ) {tE₁ tE₂ sF₁ sF₂ : ℝ}
    (ht₁ : ∀ j, (3840 : ℕ) * (Q : ℝ) * k - (3840 : ℕ) * (Q : ℝ) * k / (32000 * k) ≤ t₁ j
      ∧ t₁ j ≤ (3840 : ℕ) * (Q : ℝ) * k + (3840 : ℕ) * (Q : ℝ) * k / (32000 * k))
    (htE₁ : (5120 : ℕ) * (Q : ℝ) * k - (5120 : ℕ) * (Q : ℝ) * k / (32000 * k) ≤ tE₁
      ∧ tE₁ ≤ (5120 : ℕ) * (Q : ℝ) * k + (5120 : ℕ) * (Q : ℝ) * k / (32000 * k))
    (ht₂ : ∀ j, (4800 : ℕ) * (Q : ℝ) * k - (4800 : ℕ) * (Q : ℝ) * k / (48000 * k) ≤ t₂ j
      ∧ t₂ j ≤ (4800 : ℕ) * (Q : ℝ) * k + (4800 : ℕ) * (Q : ℝ) * k / (48000 * k))
    (htE₂ : (6080 : ℕ) * (Q : ℝ) * k - (6080 : ℕ) * (Q : ℝ) * k / (24000 * k) ≤ tE₂
      ∧ tE₂ ≤ (6080 : ℕ) * (Q : ℝ) * k + (6080 : ℕ) * (Q : ℝ) * k / (24000 * k))
    (hs₁ : ∀ j, (6144 : ℕ) * (Q : ℝ) * k - (6144 : ℕ) * (Q : ℝ) * k / (46000 * k) ≤ s₁ j
      ∧ s₁ j ≤ (6144 : ℕ) * (Q : ℝ) * k + (6144 : ℕ) * (Q : ℝ) * k / (46000 * k))
    (hsF₁ : (5120 : ℕ) * (Q : ℝ) * k - (5120 : ℕ) * (Q : ℝ) * k / (46000 * k) ≤ sF₁
      ∧ sF₁ ≤ (5120 : ℕ) * (Q : ℝ) * k + (5120 : ℕ) * (Q : ℝ) * k / (46000 * k))
    (hs₂ : ∀ j, (6144 : ℕ) * (Q : ℝ) * k - (6144 : ℕ) * (Q : ℝ) * k / (46000 * k) ≤ s₂ j
      ∧ s₂ j ≤ (6144 : ℕ) * (Q : ℝ) * k + (6144 : ℕ) * (Q : ℝ) * k / (46000 * k))
    (hsF₂ : (5120 : ℕ) * (Q : ℝ) * k - (5120 : ℕ) * (Q : ℝ) * k / (46000 * k) ≤ sF₂
      ∧ sF₂ ≤ (5120 : ℕ) * (Q : ℝ) * k + (5120 : ℕ) * (Q : ℝ) * k / (46000 * k)) :
    ∃ (N₁ N₂ M₁ M₂ : Fin 4 → ℕ) (NE₁ NE₂ MF₁ MF₂ : ℕ),
      -- the moving group, first event
      (∀ j, IsTickCount {x : EchoSigma (a * (b + 1) + b) | x.2 ∈ readyArc 2}
        {x : EchoSigma (a * (b + 1) + b) | x.2 ∈ displayArc}
        (fun s => coincFlow e₁ e₂
          (latticeDiracHam (L := L) (fun i : Fin 3 => pauli 0 ⊗ₖ pauli i)
            (pauli 2 ⊗ₖ (1 : Matrix (Fin 2) (Fin 2) ℂ)) 2 (famMu k))
          (deviceHamD (L := L) (fun i : Fin 3 => pauli 0 ⊗ₖ pauli i)
            (pauli 2 ⊗ₖ (1 : Matrix (Fin 2) (Fin 2) ℂ)) 2 (famMovMu k)
            (famMovMu k + 16 / (Q : ℝ))) 0
          (gateOp (Prod.fst : (Fin 3 → ZMod L) × (Fin 2 × Fin 2) → Fin 3 → ZMod L)
            (shiftedDeviceSiteD (S := Fin 2 × Fin 2) (famMovSite L Q k (fun l => 1024 * recC j l)))
            (fun k' k'' => ¬ torusNear L (fun _ => Real.pi / (20000 * k)) k' k'')
            (levelSwap ((Fin 3 → ZMod L) × (Fin 2 × Fin 2))))
          trainF_periodic (scaledTrainF_periodic (16 / (10 * (Q : ℝ)))) contDiff_trainF
          (contDiff_scaledTrainF (16 / (10 * (Q : ℝ)))) s
          ((idxArenaEquiv (prodIdx e₁ e₂)
            (prodRay (Projectivization.mk ℂ _ (famPacket_ne_zero (by omega) hQ hL j))
              (Projectivization.mk ℂ _ (famMovDevice_ne_zero (by omega) hQ hL))), arrivalFibre),
            ((((1 / 12 : ℝ) : CircleFibre)), (0 : AddCircle (1 : ℝ))))) (t₁ j) (N₁ j))
      ∧ IsTickCount {x : EchoSigma (a * (b + 1) + b) | x.2 ∈ readyArc 2}
        {x : EchoSigma (a * (b + 1) + b) | x.2 ∈ displayArc}
        (fun s => coincFlow e₁ e₂
          (latticeDiracHam (L := L) (fun i : Fin 3 => pauli 0 ⊗ₖ pauli i)
            (pauli 2 ⊗ₖ (1 : Matrix (Fin 2) (Fin 2) ℂ)) 2 (famMu k))
          (deviceHamD (L := L) (fun i : Fin 3 => pauli 0 ⊗ₖ pauli i)
            (pauli 2 ⊗ₖ (1 : Matrix (Fin 2) (Fin 2) ℂ)) 2 (famMovMu k)
            (famMovMu k + 16 / (Q : ℝ))) 0
          (gateOp (Prod.fst : (Fin 3 → ZMod L) × (Fin 2 × Fin 2) → Fin 3 → ZMod L)
            (shiftedDeviceSiteD (S := Fin 2 × Fin 2)
              (famMovSite L Q k (![8192, 0, 0] : Fin 3 → ℤ)))
            (fun k' k'' => ¬ torusNear L (fun _ => Real.pi / (20000 * k)) k' k'')
            (levelSwap ((Fin 3 → ZMod L) × (Fin 2 × Fin 2))))
          trainF_periodic (scaledTrainF_periodic (16 / (10 * (Q : ℝ)))) contDiff_trainF
          (contDiff_scaledTrainF (16 / (10 * (Q : ℝ)))) s
          ((idxArenaEquiv (prodIdx e₁ e₂)
            (prodRay (Projectivization.mk ℂ _ (famPacket_ne_zero (by omega) hQ hL 0))
              (Projectivization.mk ℂ _ (famMovDevice_ne_zero (by omega) hQ hL))), arrivalFibre),
            ((((1 / 12 : ℝ) : CircleFibre)), (0 : AddCircle (1 : ℝ))))) tE₁ NE₁
      -- the moving group, second event
      ∧ (∀ j, IsTickCount {x : EchoSigma (a * (b + 1) + b) | x.2 ∈ readyArc 2}
        {x : EchoSigma (a * (b + 1) + b) | x.2 ∈ displayArc}
        (fun s => coincFlow e₁ e₂
          (latticeDiracHam (L := L) (fun i : Fin 3 => pauli 0 ⊗ₖ pauli i)
            (pauli 2 ⊗ₖ (1 : Matrix (Fin 2) (Fin 2) ℂ)) 2 (famMu k))
          (deviceHamD (L := L) (fun i : Fin 3 => pauli 0 ⊗ₖ pauli i)
            (pauli 2 ⊗ₖ (1 : Matrix (Fin 2) (Fin 2) ℂ)) 2 (famMovMu k)
            (famMovMu k + 16 / (Q : ℝ))) 0
          (gateOp (fun p : (Fin 3 → ZMod L) × (Fin 2 × Fin 2) => p.1 + famLaterStart L Q k j)
            (shiftedDeviceSiteD (S := Fin 2 × Fin 2) (famMovSite L Q k (fun l => 1024 * recC j l)))
            (fun k' k'' => ¬ torusNear L (fun _ => Real.pi / (20000 * k)) k' k'')
            (levelSwap ((Fin 3 → ZMod L) × (Fin 2 × Fin 2))))
          trainF_periodic (scaledTrainF_periodic (16 / (10 * (Q : ℝ)))) contDiff_trainF
          (contDiff_scaledTrainF (16 / (10 * (Q : ℝ)))) s
          ((idxArenaEquiv (prodIdx e₁ e₂)
            (prodRay (Projectivization.mk ℂ _ (famPacket_ne_zero (by omega) hQ hL j))
              (Projectivization.mk ℂ _ (famMovDevice_ne_zero (by omega) hQ hL))), arrivalFibre),
            ((((1 / 12 : ℝ) : CircleFibre)), (0 : AddCircle (1 : ℝ))))) (t₂ j) (N₂ j))
      ∧ IsTickCount {x : EchoSigma (a * (b + 1) + b) | x.2 ∈ readyArc 2}
        {x : EchoSigma (a * (b + 1) + b) | x.2 ∈ displayArc}
        (fun s => coincFlow e₁ e₂
          (latticeDiracHam (L := L) (fun i : Fin 3 => pauli 0 ⊗ₖ pauli i)
            (pauli 2 ⊗ₖ (1 : Matrix (Fin 2) (Fin 2) ℂ)) 2 (famMu k))
          (deviceHamD (L := L) (fun i : Fin 3 => pauli 0 ⊗ₖ pauli i)
            (pauli 2 ⊗ₖ (1 : Matrix (Fin 2) (Fin 2) ℂ)) 2 (famMovMu k)
            (famMovMu k + 16 / (Q : ℝ))) 0
          (gateOp (fun p : (Fin 3 → ZMod L) × (Fin 2 × Fin 2) => p.1 + famMovLaterStart L Q k)
            (shiftedDeviceSiteD (S := Fin 2 × Fin 2)
              (famMovSite L Q k (![8192, 0, 0] : Fin 3 → ℤ)))
            (fun k' k'' => ¬ torusNear L (fun _ => Real.pi / (20000 * k)) k' k'')
            (levelSwap ((Fin 3 → ZMod L) × (Fin 2 × Fin 2))))
          trainF_periodic (scaledTrainF_periodic (16 / (10 * (Q : ℝ)))) contDiff_trainF
          (contDiff_scaledTrainF (16 / (10 * (Q : ℝ)))) s
          ((idxArenaEquiv (prodIdx e₁ e₂)
            (prodRay (Projectivization.mk ℂ _ (famPacket_ne_zero (by omega) hQ hL 0))
              (Projectivization.mk ℂ _ (famMovDevice_ne_zero (by omega) hQ hL))), arrivalFibre),
            ((((1 / 12 : ℝ) : CircleFibre)), (0 : AddCircle (1 : ℝ))))) tE₂ NE₂
      -- the resting group, first event
      ∧ (∀ j, IsTickCount {x : EchoSigma (a * (1 + 1) + 1) | x.2 ∈ readyArc 2}
          {x : EchoSigma (a * (1 + 1) + 1) | x.2 ∈ displayArc}
          (fun s => coincFlow e₁ (Equiv.refl (Fin 2))
            (latticeDiracHam (L := L) (fun i : Fin 3 => pauli 0 ⊗ₖ pauli i)
              (pauli 2 ⊗ₖ (1 : Matrix (Fin 2) (Fin 2) ℂ)) 2 (famMu k))
            (tickClockH (50 / (Q : ℝ))) 0
            (gateOp (Prod.fst : (Fin 3 → ZMod L) × (Fin 2 × Fin 2) → Fin 3 → ZMod L)
              (fun _ : Fin 2 => famSite L Q k (fun l => 8192 * isoDir j l))
              (fun k' k'' => ¬ torusNear L (fun _ => Real.pi / (20000 * k)) k' k'') tickClockY)
            trainF_periodic (scaledTrainF_periodic (50 / (8 * (Q : ℝ)))) contDiff_trainF
            (contDiff_scaledTrainF (50 / (8 * (Q : ℝ)))) s
            ((idxArenaEquiv (prodIdx e₁ (Equiv.refl (Fin 2)))
              (prodRay (Projectivization.mk ℂ _ (famPacket_ne_zero (by omega) hQ hL j))
                (Projectivization.mk ℂ tickClockVec tickClockVec_ne_zero)), arrivalFibre),
              ((((1 / 12 : ℝ) : CircleFibre)), (0 : AddCircle (1 : ℝ)))))
          (s₁ j) (M₁ j))
      ∧ IsTickCount {x : EchoSigma (a * (1 + 1) + 1) | x.2 ∈ readyArc 2}
          {x : EchoSigma (a * (1 + 1) + 1) | x.2 ∈ displayArc}
          (fun s => coincFlow e₁ (Equiv.refl (Fin 2))
            (latticeDiracHam (L := L) (fun i : Fin 3 => pauli 0 ⊗ₖ pauli i)
              (pauli 2 ⊗ₖ (1 : Matrix (Fin 2) (Fin 2) ℂ)) 2 (famMu k))
            (tickClockH (50 / (Q : ℝ))) 0
            (gateOp (Prod.fst : (Fin 3 → ZMod L) × (Fin 2 × Fin 2) → Fin 3 → ZMod L)
              (fun _ : Fin 2 => famSite L Q k (![20480, 0, 0] : Fin 3 → ℕ))
              (fun k' k'' => ¬ torusNear L (fun _ => Real.pi / (20000 * k)) k' k'') tickClockY)
            trainF_periodic (scaledTrainF_periodic (50 / (8 * (Q : ℝ)))) contDiff_trainF
            (contDiff_scaledTrainF (50 / (8 * (Q : ℝ)))) s
            ((idxArenaEquiv (prodIdx e₁ (Equiv.refl (Fin 2)))
              (prodRay (Projectivization.mk ℂ _ (famPacket_ne_zero (by omega) hQ hL 0))
                (Projectivization.mk ℂ tickClockVec tickClockVec_ne_zero)), arrivalFibre),
              ((((1 / 12 : ℝ) : CircleFibre)), (0 : AddCircle (1 : ℝ)))))
          sF₁ MF₁
      -- the resting group, second event
      ∧ (∀ j, IsTickCount {x : EchoSigma (a * (1 + 1) + 1) | x.2 ∈ readyArc 2}
          {x : EchoSigma (a * (1 + 1) + 1) | x.2 ∈ displayArc}
          (fun s => coincFlow e₁ (Equiv.refl (Fin 2))
            (latticeDiracHam (L := L) (fun i : Fin 3 => pauli 0 ⊗ₖ pauli i)
              (pauli 2 ⊗ₖ (1 : Matrix (Fin 2) (Fin 2) ℂ)) 2 (famMu k))
            (tickClockH (50 / (Q : ℝ))) 0
            (gateOp (fun p : (Fin 3 → ZMod L) × (Fin 2 × Fin 2) => p.1 + famLaterStart L Q k j)
              (fun _ : Fin 2 => famRestLaterSite L Q k j)
              (fun k' k'' => ¬ torusNear L (fun _ => Real.pi / (20000 * k)) k' k'') tickClockY)
            trainF_periodic (scaledTrainF_periodic (50 / (8 * (Q : ℝ)))) contDiff_trainF
            (contDiff_scaledTrainF (50 / (8 * (Q : ℝ)))) s
            ((idxArenaEquiv (prodIdx e₁ (Equiv.refl (Fin 2)))
              (prodRay (Projectivization.mk ℂ _ (famPacket_ne_zero (by omega) hQ hL j))
                (Projectivization.mk ℂ tickClockVec tickClockVec_ne_zero)), arrivalFibre),
              ((((1 / 12 : ℝ) : CircleFibre)), (0 : AddCircle (1 : ℝ)))))
          (s₂ j) (M₂ j))
      ∧ IsTickCount {x : EchoSigma (a * (1 + 1) + 1) | x.2 ∈ readyArc 2}
          {x : EchoSigma (a * (1 + 1) + 1) | x.2 ∈ displayArc}
          (fun s => coincFlow e₁ (Equiv.refl (Fin 2))
            (latticeDiracHam (L := L) (fun i : Fin 3 => pauli 0 ⊗ₖ pauli i)
              (pauli 2 ⊗ₖ (1 : Matrix (Fin 2) (Fin 2) ℂ)) 2 (famMu k))
            (tickClockH (50 / (Q : ℝ))) 0
            (gateOp (fun p : (Fin 3 → ZMod L) × (Fin 2 × Fin 2) => p.1 + famLaterStart L Q k 0)
              (fun _ : Fin 2 => famMeetLaterSite L Q k)
              (fun k' k'' => ¬ torusNear L (fun _ => Real.pi / (20000 * k)) k' k'') tickClockY)
            trainF_periodic (scaledTrainF_periodic (50 / (8 * (Q : ℝ)))) contDiff_trainF
            (contDiff_scaledTrainF (50 / (8 * (Q : ℝ)))) s
            ((idxArenaEquiv (prodIdx e₁ (Equiv.refl (Fin 2)))
              (prodRay (Projectivization.mk ℂ _ (famPacket_ne_zero (by omega) hQ hL 0))
                (Projectivization.mk ℂ tickClockVec tickClockVec_ne_zero)), arrivalFibre),
              ((((1 / 12 : ℝ) : CircleFibre)), (0 : AddCircle (1 : ℝ)))))
          sF₂ MF₂
      -- the comparison, in the unit `Q k`, with `e = 52 Q`
      ∧ ((∀ T y, FitsFive (movPlaces ((Q : ℝ) * k)) (famMovReadings Q k N₁ NE₁) (52 * Q) T y →
            ‖y‖ ≤ 18 * (52 * Q) ∧ |T| ≤ 6 * (52 * Q))
        ∧ (∀ T y, FitsFive (movPlaces ((Q : ℝ) * k)) (famMovReadings Q k N₂ NE₂) (52 * Q) T y →
            ‖y‖ ≤ 18 * (52 * Q) ∧ |T - 3072 * ((Q : ℝ) * k)| ≤ 6 * (52 * Q))
        ∧ (∀ T y, FitsFive (restPlacesFirst ((Q : ℝ) * k)) (famRestReadings Q M₁ MF₁) (52 * Q)
              T y → ‖y‖ ≤ 22 * (52 * Q) ∧ |T| ≤ 9 * (52 * Q))
        ∧ (∀ T z, FitsFive (restPlacesSecond ((Q : ℝ) * k)) (famRestReadings Q M₂ MF₂) (52 * Q)
              T z → ‖z‖ ≤ 22 * (52 * Q) ∧ |T - 3840 * ((Q : ℝ) * k)| ≤ 9 * (52 * Q))
        ∧ (∀ T y T' y', FitsFive (restPlacesFirst ((Q : ℝ) * k)) (famRestReadings Q M₁ MF₁)
              (52 * Q) T y →
            FitsFive (movPlaces ((Q : ℝ) * k)) (famMovReadings Q k N₁ NE₁) (52 * Q) T' y' →
            |(boostD fiveDir (3 / 5) (T, y)).1 - T'| ≤ 34 * (52 * Q)
              ∧ ‖(boostD fiveDir (3 / 5) (T, y)).2 - y'‖ ≤ 53 * (52 * Q))
        ∧ (∀ T z T' y', FitsFive (restPlacesSecond ((Q : ℝ) * k)) (famRestReadings Q M₂ MF₂)
              (52 * Q) T z →
            FitsFive (movPlaces ((Q : ℝ) * k)) (famMovReadings Q k N₂ NE₂) (52 * Q) T' y' →
            |(boostD fiveDir (3 / 5) (T, fivePlace ((Q : ℝ) * k) (9 / 4) 0 0 + z)).1 - T'|
                ≤ 34 * (52 * Q)
              ∧ ‖(boostD fiveDir (3 / 5) (T, fivePlace ((Q : ℝ) * k) (9 / 4) 0 0 + z)).2 - y'‖
                ≤ 53 * (52 * Q)
              ∧ T' + (768 * ((Q : ℝ) * k) - 15 * (52 * Q))
                ≤ (galileoD fiveDir (3 / 5) (T, fivePlace ((Q : ℝ) * k) (9 / 4) 0 0 + z)).1)
        ∧ (∀ T₁ y₁ T₂ z₂, FitsFive (restPlacesFirst ((Q : ℝ) * k)) (famRestReadings Q M₁ MF₁)
              (52 * Q) T₁ y₁ →
            FitsFive (restPlacesSecond ((Q : ℝ) * k)) (famRestReadings Q M₂ MF₂) (52 * Q) T₂ z₂ →
            ‖(T₂ - T₁)⁻¹ • (fivePlace ((Q : ℝ) * k) (9 / 4) 0 0 + z₂ - y₁)
                - (3 / 5 : ℝ) • fiveDir‖ ≤ 52 * Q / (62 * ((Q : ℝ) * k)))
        ∧ ∀ T₁ y₁ T₂ z₂ T₁' y₁' T₂' y₂',
            FitsFive (restPlacesFirst ((Q : ℝ) * k)) (famRestReadings Q M₁ MF₁) (52 * Q) T₁ y₁ →
            FitsFive (restPlacesSecond ((Q : ℝ) * k)) (famRestReadings Q M₂ MF₂) (52 * Q)
              T₂ z₂ →
            FitsFive (movPlaces ((Q : ℝ) * k)) (famMovReadings Q k N₁ NE₁) (52 * Q) T₁' y₁' →
            FitsFive (movPlaces ((Q : ℝ) * k)) (famMovReadings Q k N₂ NE₂) (52 * Q) T₂' y₂' →
            |((T₂ - T₁) ^ 2 - ‖fivePlace ((Q : ℝ) * k) (9 / 4) 0 0 + z₂ - y₁‖ ^ 2)
              - ((T₂' - T₁') ^ 2 - ‖y₂' - y₁'‖ ^ 2)| ≤ 504000 * ((Q : ℝ) * k) * (52 * Q)) := by
  have hk1 : 1 ≤ k := by omega
  have hk3 : (3 : ℝ) ≤ k := by exact_mod_cast hk
  have hQr : (10 : ℝ) ^ 40 * (k : ℝ) ^ 8 ≤ Q := by exact_mod_cast hQ
  have hQ0 : (0 : ℝ) < Q := lt_of_lt_of_le (by positivity) hQr
  have hQk : (0 : ℝ) < Q * k := by positivity
  obtain ⟨N₁, NE₁, hN₁, hNE₁, hm₁, -⟩ := torus_moving_family_chart (a := a) (b := b) hk1 hQ hL
    e₁ e₂ t₁ (fun j => (ht₁ j).1) (fun j => (ht₁ j).2) htE₁.1 htE₁.2
  obtain ⟨N₂, NE₂, hN₂, hNE₂, hm₂, -⟩ := torus_moving_family_second_event (a := a) (b := b) hk1
    hQ hL e₁ e₂ t₂ (fun j => (ht₂ j).1) (fun j => (ht₂ j).2) htE₂.1 htE₂.2
  obtain ⟨M₁, MF₁, hM₁, hMF₁, hr₁, -⟩ := torus_rest_family_chart (a := a) hk1 hQ hL e₁ s₁
    (fun j => (hs₁ j).1) (fun j => (hs₁ j).2) hsF₁.1 hsF₁.2
  obtain ⟨M₂, MF₂, hM₂, hMF₂, hr₂, -⟩ := torus_rest_family_second_event (a := a) hk1 hQ hL e₁
    s₂ (fun j => (hs₂ j).1) (fun j => (hs₂ j).2) hsF₂.1 hsF₂.2
  have he : 52 * (Q : ℝ) ≤ 24 * ((Q : ℝ) * k) := by nlinarith
  have w₁ : FiveReadingsNear (famRestReadings Q M₁ MF₁) (restDistsFirst ((Q : ℝ) * k)) 0
      (52 * Q) := fun i => (hr₁ i).trans (by linarith)
  have w₂ : FiveReadingsNear (famRestReadings Q M₂ MF₂) (restDistsSecond ((Q : ℝ) * k))
      (3840 * ((Q : ℝ) * k)) (52 * Q) := fun i => (hr₂ i).trans (by linarith)
  have hm₁' : FiveReadingsNear (famMovReadings Q k N₁ NE₁) (movDists ((Q : ℝ) * k)) 0 (52 * Q) :=
    hm₁
  have hm₂' : FiveReadingsNear (famMovReadings Q k N₂ NE₂) (movDists ((Q : ℝ) * k))
      (3072 * ((Q : ℝ) * k)) (52 * Q) := hm₂
  exact ⟨N₁, N₂, M₁, M₂, NE₁, NE₂, MF₁, MF₂, hN₁, hNE₁, hN₂, hNE₂, hM₁, hMF₁, hM₂, hMF₂,
    two_groups_charts_linear hQk he hm₁' hm₂' w₁ w₂⟩

end Compare

end CSD.RecordLayer

end
