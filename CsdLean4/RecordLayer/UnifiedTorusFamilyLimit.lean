/-
Copyright (c) 2026 Zayn Blore. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zayn Blore
-/
module

public import CsdLean4.RecordLayer.UnifiedTorusFamilyTwoGroups

/-!
# The limit along the family

**Category:** 7-SigmaLayer (the record layer). BACKLOG #444, thirty-sixth brick: the limit
statement of obligation UO-31 for the two events and the two groups. No new assumption.

Take any sequence of members of the family of UD-343 to UD-346 whose index `k n` tends to
infinity (with `k n ≥ 3`, `Q n ≥ 10⁴⁰ k n⁸`, and reading times in the windows). For each member
the twenty runs' tick counts exist (UD-346). Rescale every chart by the family's unit
`Q n · k n`. Then, for any points that fit the readings, as `n → ∞`:
each group's chart of each event tends to the event; the boost of every resting-chart point
tends to every moving-chart point, at both events; the velocity read from the resting charts
tends to `3/5` along the first axis; and the squared interval between the two events, read by
each group from its own charts with no velocity, tends to `3072²` for both groups.

* `FamilyWindows`, `FamilyTickCounts`, `FamilyReadingsNear` — the eight reading windows, the
  twenty tick counts and the four groups of readings of one member of the family;
* `torus_family_counts_readings` — **each member's counts exist and give readings within
  `52 Q` of the configuration's distances**;
* `tendsto_of_norm_sub_le_div_nat`, `norm_div_unit_sub_le`, `norm_smul_unit_le` — the squeeze;
* `TwoGroupsLimits` — the fifteen limits;
* ★★★ `two_groups_family_tendsto` — **kinematic: readings within `52 Q` along a sequence
  with `k n → ∞` give the fifteen limits**;
* ★★★ `torus_two_groups_family_tendsto` — **dynamical: along any sequence of members of the
  family with `k n → ∞` there are tick counts of every run whose readings give the fifteen
  limits**.

## Exact scope

* **The limit follows from the bounds.** Every error of UD-346 is a constant times `Q`, and
  the unit is `Q k`, so every rescaled error is a constant over `k`. The limit adds no
  estimate to UD-346; it states which data converge and to what. The constants are large
  (the intervals' agreement is `504000 · 52 / k` of the unit squared).
* **The limits are the configuration's.** `3840` and `3072` are the second event's times in
  the two frames, `3/5` the supplied boost velocity, `3072²` the interval. The resting
  group's limit of the interval is reached with no velocity; the boost comparisons use the
  supplied `3/5`.
* **Points that fit are supposed.** The theorems hold for every sequence of fitting points;
  that one exists for each member is not shown (as in UD-338 and UD-339).
* **What tends to infinity is `k`.** `Q n ≥ 10⁴⁰ k n⁸` grows faster. Each run's lattice is
  fixed; the spacing in the unit `Q k` tends to zero (the plan's statement under UO-31 of what
  the limit keeps of the lattice). `k ≥ 3` throughout.
* **Twenty flows for each member, not one arena**; the events are where prepared packets
  cross; the places and offsets are the fabric's (the author's decision under UO-28);
  flow times (UA-7).

References: `specs/future-work.md` (records to spacetime); `specs/BACKLOG.md` #444;
`specs/unified-record-spacetime-plan.md` (UO-31, UD-342 to UD-346);
`RecordLayer/UnifiedTorusFamilyTwoGroups.lean` (`torus_two_groups_family`);
`RecordLayer/ReceptionChartLinear.lean` (`two_groups_charts_linear`).
-/

@[expose] public section

noncomputable section

open CSD.CV CSD.LF4 Projectivization Matrix.UnitaryGroup MeasureTheory NormedSpace Set Filter
open scoped Manifold ContDiff Matrix Matrix.Norms.L2Operator LinearAlgebra.Projectivization
open scoped Topology Kronecker RealInnerProductSpace

namespace CSD.RecordLayer

/-! ### One member of the family -/

/-- **The eight reading windows** of one member of the family (those of
`torus_two_groups_family`). -/
def FamilyWindows (Q k : ℕ) (t₁ t₂ s₁ s₂ : Fin 4 → ℝ) (tE₁ tE₂ sF₁ sF₂ : ℝ) : Prop :=
  (∀ j, (3840 : ℕ) * (Q : ℝ) * k - (3840 : ℕ) * (Q : ℝ) * k / (32000 * k) ≤ t₁ j
      ∧ t₁ j ≤ (3840 : ℕ) * (Q : ℝ) * k + (3840 : ℕ) * (Q : ℝ) * k / (32000 * k))
  ∧ ((5120 : ℕ) * (Q : ℝ) * k - (5120 : ℕ) * (Q : ℝ) * k / (32000 * k) ≤ tE₁
      ∧ tE₁ ≤ (5120 : ℕ) * (Q : ℝ) * k + (5120 : ℕ) * (Q : ℝ) * k / (32000 * k))
  ∧ (∀ j, (4800 : ℕ) * (Q : ℝ) * k - (4800 : ℕ) * (Q : ℝ) * k / (48000 * k) ≤ t₂ j
      ∧ t₂ j ≤ (4800 : ℕ) * (Q : ℝ) * k + (4800 : ℕ) * (Q : ℝ) * k / (48000 * k))
  ∧ ((6080 : ℕ) * (Q : ℝ) * k - (6080 : ℕ) * (Q : ℝ) * k / (24000 * k) ≤ tE₂
      ∧ tE₂ ≤ (6080 : ℕ) * (Q : ℝ) * k + (6080 : ℕ) * (Q : ℝ) * k / (24000 * k))
  ∧ (∀ j, (6144 : ℕ) * (Q : ℝ) * k - (6144 : ℕ) * (Q : ℝ) * k / (46000 * k) ≤ s₁ j
      ∧ s₁ j ≤ (6144 : ℕ) * (Q : ℝ) * k + (6144 : ℕ) * (Q : ℝ) * k / (46000 * k))
  ∧ ((5120 : ℕ) * (Q : ℝ) * k - (5120 : ℕ) * (Q : ℝ) * k / (46000 * k) ≤ sF₁
      ∧ sF₁ ≤ (5120 : ℕ) * (Q : ℝ) * k + (5120 : ℕ) * (Q : ℝ) * k / (46000 * k))
  ∧ (∀ j, (6144 : ℕ) * (Q : ℝ) * k - (6144 : ℕ) * (Q : ℝ) * k / (46000 * k) ≤ s₂ j
      ∧ s₂ j ≤ (6144 : ℕ) * (Q : ℝ) * k + (6144 : ℕ) * (Q : ℝ) * k / (46000 * k))
  ∧ ((5120 : ℕ) * (Q : ℝ) * k - (5120 : ℕ) * (Q : ℝ) * k / (46000 * k) ≤ sF₂
      ∧ sF₂ ≤ (5120 : ℕ) * (Q : ℝ) * k + (5120 : ℕ) * (Q : ℝ) * k / (46000 * k))

section Member

variable {L : ℕ} [NeZero L] {a b : ℕ}

/-- **The twenty tick counts** of one member of the family: the moving group's ten (two
events) and the resting group's ten, each of its own flow (as in `torus_two_groups_family`). -/
def FamilyTickCounts {Q k : ℕ} (hk : 1 ≤ k) (hQ : 10 ^ 40 * k ^ 8 ≤ Q)
    (hL : L = 65536 * Q * k)
    (e₁ : (Fin 3 → ZMod L) × (Fin 2 × Fin 2) ≃ Fin (a + 1))
    (e₂ : ((Fin 3 → ZMod L) × (Fin 2 × Fin 2)) × Fin 2 ≃ Fin (b + 1))
    (t₁ t₂ s₁ s₂ : Fin 4 → ℝ) (tE₁ tE₂ sF₁ sF₂ : ℝ)
    (N₁ N₂ M₁ M₂ : Fin 4 → ℕ) (NE₁ NE₂ MF₁ MF₂ : ℕ) : Prop :=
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
            (prodRay (Projectivization.mk ℂ _ (famPacket_ne_zero hk hQ hL j))
              (Projectivization.mk ℂ _ (famMovDevice_ne_zero hk hQ hL))), arrivalFibre),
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
            (prodRay (Projectivization.mk ℂ _ (famPacket_ne_zero hk hQ hL 0))
              (Projectivization.mk ℂ _ (famMovDevice_ne_zero hk hQ hL))), arrivalFibre),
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
            (prodRay (Projectivization.mk ℂ _ (famPacket_ne_zero hk hQ hL j))
              (Projectivization.mk ℂ _ (famMovDevice_ne_zero hk hQ hL))), arrivalFibre),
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
            (prodRay (Projectivization.mk ℂ _ (famPacket_ne_zero hk hQ hL 0))
              (Projectivization.mk ℂ _ (famMovDevice_ne_zero hk hQ hL))), arrivalFibre),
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
              (prodRay (Projectivization.mk ℂ _ (famPacket_ne_zero hk hQ hL j))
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
              (prodRay (Projectivization.mk ℂ _ (famPacket_ne_zero hk hQ hL 0))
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
              (prodRay (Projectivization.mk ℂ _ (famPacket_ne_zero hk hQ hL j))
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
              (prodRay (Projectivization.mk ℂ _ (famPacket_ne_zero hk hQ hL 0))
                (Projectivization.mk ℂ tickClockVec tickClockVec_ne_zero)), arrivalFibre),
              ((((1 / 12 : ℝ) : CircleFibre)), (0 : AddCircle (1 : ℝ)))))
          sF₂ MF₂

end Member

/-- **The four groups of readings within `52 Q`** of the configuration's distances, in the
unit `Q k`. -/
def FamilyReadingsNear (Q k : ℕ) (N₁ N₂ M₁ M₂ : Fin 4 → ℕ) (NE₁ NE₂ MF₁ MF₂ : ℕ) : Prop :=
  FiveReadingsNear (famMovReadings Q k N₁ NE₁) (movDists ((Q : ℝ) * k)) 0 (52 * Q)
  ∧ FiveReadingsNear (famMovReadings Q k N₂ NE₂) (movDists ((Q : ℝ) * k))
      (3072 * ((Q : ℝ) * k)) (52 * Q)
  ∧ FiveReadingsNear (famRestReadings Q M₁ MF₁) (restDistsFirst ((Q : ℝ) * k)) 0 (52 * Q)
  ∧ FiveReadingsNear (famRestReadings Q M₂ MF₂) (restDistsSecond ((Q : ℝ) * k))
      (3840 * ((Q : ℝ) * k)) (52 * Q)

/-- **Each member's tick counts exist and give readings within `52 Q`.** The four capstones
of UD-343 to UD-345, with the resting readings' `24 Q` weakened to `52 Q`. -/
theorem torus_family_counts_readings {L : ℕ} [NeZero L] {a b Q k : ℕ} (hk : 1 ≤ k)
    (hQ : 10 ^ 40 * k ^ 8 ≤ Q) (hL : L = 65536 * Q * k)
    (e₁ : (Fin 3 → ZMod L) × (Fin 2 × Fin 2) ≃ Fin (a + 1))
    (e₂ : ((Fin 3 → ZMod L) × (Fin 2 × Fin 2)) × Fin 2 ≃ Fin (b + 1))
    {t₁ t₂ s₁ s₂ : Fin 4 → ℝ} {tE₁ tE₂ sF₁ sF₂ : ℝ}
    (hw : FamilyWindows Q k t₁ t₂ s₁ s₂ tE₁ tE₂ sF₁ sF₂) :
    ∃ (N₁ N₂ M₁ M₂ : Fin 4 → ℕ) (NE₁ NE₂ MF₁ MF₂ : ℕ),
      FamilyTickCounts hk hQ hL e₁ e₂ t₁ t₂ s₁ s₂ tE₁ tE₂ sF₁ sF₂ N₁ N₂ M₁ M₂ NE₁ NE₂ MF₁ MF₂
      ∧ FamilyReadingsNear Q k N₁ N₂ M₁ M₂ NE₁ NE₂ MF₁ MF₂ := by
  obtain ⟨ht₁, htE₁, ht₂, htE₂, hs₁, hsF₁, hs₂, hsF₂⟩ := hw
  have hQr : (10 : ℝ) ^ 40 * (k : ℝ) ^ 8 ≤ Q := by exact_mod_cast hQ
  have hQ0 : (0 : ℝ) < Q := lt_of_lt_of_le (by positivity) hQr
  obtain ⟨N₁, NE₁, hN₁, hNE₁, hm₁, -⟩ := torus_moving_family_chart (a := a) (b := b) hk hQ hL
    e₁ e₂ t₁ (fun j => (ht₁ j).1) (fun j => (ht₁ j).2) htE₁.1 htE₁.2
  obtain ⟨N₂, NE₂, hN₂, hNE₂, hm₂, -⟩ := torus_moving_family_second_event (a := a) (b := b) hk
    hQ hL e₁ e₂ t₂ (fun j => (ht₂ j).1) (fun j => (ht₂ j).2) htE₂.1 htE₂.2
  obtain ⟨M₁, MF₁, hM₁, hMF₁, hr₁, -⟩ := torus_rest_family_chart (a := a) hk hQ hL e₁ s₁
    (fun j => (hs₁ j).1) (fun j => (hs₁ j).2) hsF₁.1 hsF₁.2
  obtain ⟨M₂, MF₂, hM₂, hMF₂, hr₂, -⟩ := torus_rest_family_second_event (a := a) hk hQ hL e₁
    s₂ (fun j => (hs₂ j).1) (fun j => (hs₂ j).2) hsF₂.1 hsF₂.2
  refine ⟨N₁, N₂, M₁, M₂, NE₁, NE₂, MF₁, MF₂, ?_, ?_⟩
  · unfold FamilyTickCounts
    exact ⟨hN₁, hNE₁, hN₂, hNE₂, hM₁, hMF₁, hM₂, hMF₂⟩
  · unfold FamilyReadingsNear
    exact ⟨hm₁, hm₂, fun i => (hr₁ i).trans (by linarith),
      fun i => (hr₂ i).trans (by linarith)⟩

/-! ### The squeeze -/

/-- A sequence within `C / k n` of `c`, with `k n → ∞`, tends to `c`. -/
theorem tendsto_of_norm_sub_le_div_nat {E : Type*} [SeminormedAddCommGroup E] {k : ℕ → ℕ}
    (hk : Tendsto k atTop atTop) {x : ℕ → E} {c : E} {C : ℝ}
    (h : ∀ n, ‖x n - c‖ ≤ C / k n) : Tendsto x atTop (𝓝 c) := by
  have hz : Tendsto (fun n => C / (k n : ℝ)) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop (tendsto_natCast_atTop_atTop.comp hk)
  exact tendsto_iff_norm_sub_tendsto_zero.2 (squeeze_zero (fun n => norm_nonneg _) h hz)

/-- A time within `D Q` of `c` in the unit `Q k` is, rescaled, within `D / k` of `c`. -/
theorem norm_div_unit_sub_le {Q k T c D : ℝ} (hQ : 0 < Q) (hk : 0 < k)
    (h : |T - c * (Q * k)| ≤ D * Q) : ‖T / (Q * k) - c‖ ≤ D / k := by
  have hu := mul_pos hQ hk
  rw [Real.norm_eq_abs, show T / (Q * k) - c = (T - c * (Q * k)) / (Q * k) by
      rw [sub_div, mul_div_cancel_right₀ _ hu.ne'],
    abs_div, abs_of_pos hu, div_le_div_iff₀ hu hk]
  calc |T - c * (Q * k)| * k ≤ D * Q * k := mul_le_mul_of_nonneg_right h hk.le
    _ = D * (Q * k) := by ring

/-- A place within `D Q` of the origin is, rescaled, within `D / k` of it. -/
theorem norm_smul_unit_le {Q k D : ℝ} {y : EuclideanSpace ℝ (Fin 3)} (hQ : 0 < Q) (hk : 0 < k)
    (h : ‖y‖ ≤ D * Q) : ‖(Q * k)⁻¹ • y - 0‖ ≤ D / k := by
  have hu := mul_pos hQ hk
  rw [sub_zero, norm_smul, norm_inv, Real.norm_eq_abs, abs_of_pos hu, inv_mul_le_iff₀ hu]
  calc ‖y‖ ≤ D * Q := h
    _ = Q * k * (D / k) := by field_simp

/-! ### The limits -/

/-- **The fifteen limits** along a sequence of members, in the unit `Q n · k n`, for fitting
points `(T₁, y₁)`, `(T₂, z₂)` of the resting group's charts of the two events (`z₂` relative to
the second event's place) and `(T₁', y₁')`, `(T₂', y₂')` of the moving group's: the four charts
tend to the events; the boost comparisons at both events tend to zero; the velocity read
tends to `3/5` along the first axis; both groups' squared intervals tend to `3072²`. -/
def TwoGroupsLimits (Q k : ℕ → ℕ) (T₁ T₂ T₁' T₂' : ℕ → ℝ)
    (y₁ z₂ y₁' y₂' : ℕ → EuclideanSpace ℝ (Fin 3)) : Prop :=
  Tendsto (fun n => T₁ n / ((Q n : ℝ) * k n)) atTop (𝓝 0)
  ∧ Tendsto (fun n => ((Q n : ℝ) * k n)⁻¹ • y₁ n) atTop (𝓝 0)
  ∧ Tendsto (fun n => T₂ n / ((Q n : ℝ) * k n)) atTop (𝓝 3840)
  ∧ Tendsto (fun n => ((Q n : ℝ) * k n)⁻¹ • z₂ n) atTop (𝓝 0)
  ∧ Tendsto (fun n => T₁' n / ((Q n : ℝ) * k n)) atTop (𝓝 0)
  ∧ Tendsto (fun n => ((Q n : ℝ) * k n)⁻¹ • y₁' n) atTop (𝓝 0)
  ∧ Tendsto (fun n => T₂' n / ((Q n : ℝ) * k n)) atTop (𝓝 3072)
  ∧ Tendsto (fun n => ((Q n : ℝ) * k n)⁻¹ • y₂' n) atTop (𝓝 0)
  ∧ Tendsto (fun n => ((boostD fiveDir (3 / 5) (T₁ n, y₁ n)).1 - T₁' n) / ((Q n : ℝ) * k n)) atTop
      (𝓝 0)
  ∧ Tendsto (fun n => ((Q n : ℝ) * k n)⁻¹ • ((boostD fiveDir (3 / 5) (T₁ n, y₁ n)).2 - y₁' n)) atTop
      (𝓝 0)
  ∧ Tendsto (fun n => ((boostD fiveDir (3 / 5) (T₂ n, fivePlace ((Q n : ℝ) * k n) (9 / 4) 0 0 + z₂
      n)).1
      - T₂' n) / ((Q n : ℝ) * k n)) atTop (𝓝 0)
  ∧ Tendsto (fun n => ((Q n : ℝ) * k n)⁻¹ • ((boostD fiveDir (3 / 5)
      (T₂ n, fivePlace ((Q n : ℝ) * k n) (9 / 4) 0 0 + z₂ n)).2 - y₂' n)) atTop (𝓝 0)
  ∧ Tendsto (fun n => (T₂ n - T₁ n)⁻¹ • (fivePlace ((Q n : ℝ) * k n) (9 / 4) 0 0 + z₂ n - y₁ n))
      atTop
      (𝓝 ((3 / 5 : ℝ) • fiveDir))
  ∧ Tendsto (fun n => ((T₂' n - T₁' n) ^ 2 - ‖y₂' n - y₁' n‖ ^ 2) / ((Q n : ℝ) * k n) ^ 2) atTop
      (𝓝 (3072 ^ 2))
  ∧ Tendsto (fun n => ((T₂ n - T₁ n) ^ 2 - ‖fivePlace ((Q n : ℝ) * k n) (9 / 4) 0 0 + z₂ n - y₁ n‖ ^
      2)
      / ((Q n : ℝ) * k n) ^ 2) atTop (𝓝 (3072 ^ 2))

/-- ★★★ **The limit along the family, kinematic.** Along a sequence with `k n ≥ 3`,
`k n → ∞`, and readings of both events by both groups within `52 Q n` of the configuration's
distances in the unit `Q n · k n`, any fitting points give the fifteen limits. -/
theorem two_groups_family_tendsto {Q k : ℕ → ℕ} (hk3 : ∀ n, 3 ≤ k n)
    (hk : Tendsto k atTop atTop) (hQ : ∀ n, 0 < Q n) {σm₁ σm₂ σr₁ σr₂ : ℕ → Fin 5 → ℝ}
    (hm₁ : ∀ n, FiveReadingsNear (σm₁ n) (movDists ((Q n : ℝ) * k n)) 0 (52 * Q n))
    (hm₂ : ∀ n, FiveReadingsNear (σm₂ n) (movDists ((Q n : ℝ) * k n)) (3072 * ((Q n : ℝ) * k n)) (52
        * Q n))
    (hr₁ : ∀ n, FiveReadingsNear (σr₁ n) (restDistsFirst ((Q n : ℝ) * k n)) 0 (52 * Q n))
    (hr₂ : ∀ n, FiveReadingsNear (σr₂ n) (restDistsSecond ((Q n : ℝ) * k n)) (3840 * ((Q n : ℝ) * k
        n)) (52 * Q n))
    {T₁ T₂ T₁' T₂' : ℕ → ℝ} {y₁ z₂ y₁' y₂' : ℕ → EuclideanSpace ℝ (Fin 3)}
    (f₁ : ∀ n, FitsFive (restPlacesFirst ((Q n : ℝ) * k n)) (σr₁ n) (52 * Q n) (T₁ n) (y₁ n))
    (f₂ : ∀ n, FitsFive (restPlacesSecond ((Q n : ℝ) * k n)) (σr₂ n) (52 * Q n) (T₂ n) (z₂ n))
    (f₁' : ∀ n, FitsFive (movPlaces ((Q n : ℝ) * k n)) (σm₁ n) (52 * Q n) (T₁' n) (y₁' n))
    (f₂' : ∀ n, FitsFive (movPlaces ((Q n : ℝ) * k n)) (σm₂ n) (52 * Q n) (T₂' n) (y₂' n)) :
    TwoGroupsLimits Q k T₁ T₂ T₁' T₂' y₁ z₂ y₁' y₂' := by
  have hQ0 : ∀ n, (0 : ℝ) < Q n := fun n => by exact_mod_cast hQ n
  have hk0 : ∀ n, (0 : ℝ) < k n := fun n => by
    have := hk3 n
    exact_mod_cast (show 0 < k n by omega)
  have hu : ∀ n, (0 : ℝ) < ((Q n : ℝ) * k n) := fun n => mul_pos (hQ0 n) (hk0 n)
  have he : ∀ n, 52 * (Q n : ℝ) ≤ 24 * ((Q n : ℝ) * k n) := fun n => by
    have : (3 : ℝ) ≤ k n := by exact_mod_cast hk3 n
    nlinarith [hQ0 n]
  have H := fun n => two_groups_charts_linear (hu n) (he n) (hm₁ n) (hm₂ n) (hr₁ n) (hr₂ n)
  have cr1 := fun n => (H n).2.2.1 _ _ (f₁ n)
  have cr2 := fun n => (H n).2.2.2.1 _ _ (f₂ n)
  have cm1 := fun n => (H n).1 _ _ (f₁' n)
  have cm2 := fun n => (H n).2.1 _ _ (f₂' n)
  have b1 := fun n => (H n).2.2.2.2.1 _ _ _ _ (f₁ n) (f₁' n)
  have b2 := fun n => (H n).2.2.2.2.2.1 _ _ _ _ (f₂ n) (f₂' n)
  have v := fun n => (H n).2.2.2.2.2.2.1 _ _ _ _ (f₁ n) (f₂ n)
  have I := fun n => (H n).2.2.2.2.2.2.2 _ _ _ _ _ _ _ _ (f₁ n) (f₂ n) (f₁' n) (f₂' n)
  have lT : ∀ {x : ℕ → ℝ} {c D : ℝ}, (∀ n, |x n - c * ((Q n : ℝ) * k n)| ≤ D * Q n) →
      Tendsto (fun n => x n / ((Q n : ℝ) * k n)) atTop (𝓝 c) := fun h =>
    tendsto_of_norm_sub_le_div_nat hk fun n => norm_div_unit_sub_le (hQ0 n) (hk0 n) (h n)
  have lY : ∀ {y : ℕ → EuclideanSpace ℝ (Fin 3)} {D : ℝ}, (∀ n, ‖y n‖ ≤ D * Q n) →
      Tendsto (fun n => ((Q n : ℝ) * k n)⁻¹ • y n) atTop (𝓝 0) := fun h =>
    tendsto_of_norm_sub_le_div_nat hk fun n => norm_smul_unit_le (hQ0 n) (hk0 n) (h n)
  have t1 : Tendsto (fun n => T₁ n / ((Q n : ℝ) * k n)) atTop (𝓝 0) :=
    lT (D := 9 * 52) fun n => by rw [zero_mul, sub_zero]; linarith [(cr1 n).2]
  have t2 : Tendsto (fun n => ((Q n : ℝ) * k n)⁻¹ • y₁ n) atTop (𝓝 0) :=
    lY (D := 22 * 52) fun n => by linarith [(cr1 n).1]
  have t3 : Tendsto (fun n => T₂ n / ((Q n : ℝ) * k n)) atTop (𝓝 3840) :=
    lT (D := 9 * 52) fun n => by linarith [(cr2 n).2]
  have t4 : Tendsto (fun n => ((Q n : ℝ) * k n)⁻¹ • z₂ n) atTop (𝓝 0) :=
    lY (D := 22 * 52) fun n => by linarith [(cr2 n).1]
  have t5 : Tendsto (fun n => T₁' n / ((Q n : ℝ) * k n)) atTop (𝓝 0) :=
    lT (D := 6 * 52) fun n => by rw [zero_mul, sub_zero]; linarith [(cm1 n).2]
  have t6 : Tendsto (fun n => ((Q n : ℝ) * k n)⁻¹ • y₁' n) atTop (𝓝 0) :=
    lY (D := 18 * 52) fun n => by linarith [(cm1 n).1]
  have t7 : Tendsto (fun n => T₂' n / ((Q n : ℝ) * k n)) atTop (𝓝 3072) :=
    lT (D := 6 * 52) fun n => by linarith [(cm2 n).2]
  have t8 : Tendsto (fun n => ((Q n : ℝ) * k n)⁻¹ • y₂' n) atTop (𝓝 0) :=
    lY (D := 18 * 52) fun n => by linarith [(cm2 n).1]
  have t9 : Tendsto (fun n => ((boostD fiveDir (3 / 5) (T₁ n, y₁ n)).1 - T₁' n) / ((Q n : ℝ) * k n))
      atTop
      (𝓝 0) :=
    lT (D := 34 * 52) fun n => by rw [zero_mul, sub_zero]; linarith [(b1 n).1]
  have t10 : Tendsto (fun n => ((Q n : ℝ) * k n)⁻¹ • ((boostD fiveDir (3 / 5) (T₁ n, y₁ n)).2 - y₁'
      n))
      atTop (𝓝 0) :=
    lY (D := 53 * 52) fun n => by linarith [(b1 n).2]
  have t11 : Tendsto (fun n => ((boostD fiveDir (3 / 5) (T₂ n, fivePlace ((Q n : ℝ) * k n) (9 / 4) 0
      0 + z₂ n)).1
      - T₂' n) / ((Q n : ℝ) * k n)) atTop (𝓝 0) :=
    lT (D := 34 * 52) fun n => by rw [zero_mul, sub_zero]; linarith [(b2 n).1]
  have t12 : Tendsto (fun n => ((Q n : ℝ) * k n)⁻¹ • ((boostD fiveDir (3 / 5)
      (T₂ n, fivePlace ((Q n : ℝ) * k n) (9 / 4) 0 0 + z₂ n)).2 - y₂' n)) atTop (𝓝 0) :=
    lY (D := 53 * 52) fun n => by linarith [(b2 n).2.1]
  have t13 : Tendsto (fun n => (T₂ n - T₁ n)⁻¹ • (fivePlace ((Q n : ℝ) * k n) (9 / 4) 0 0 + z₂ n -
      y₁ n)) atTop
      (𝓝 ((3 / 5 : ℝ) • fiveDir)) :=
    tendsto_of_norm_sub_le_div_nat hk (C := 52 / 62) fun n => (v n).trans (le_of_eq (by
      have := (hQ0 n).ne'
      have := (hk0 n).ne'
      field_simp))
  have t14 : Tendsto (fun n => ((T₂' n - T₁' n) ^ 2 - ‖y₂' n - y₁' n‖ ^ 2) / ((Q n : ℝ) * k n) ^ 2)
      atTop
      (𝓝 (3072 ^ 2)) := by
    have h := ((t7.sub t5).pow 2).sub (((t8.sub t6).norm).pow 2)
    have hc : ((3072 : ℝ) - 0) ^ 2 - ‖(0 : EuclideanSpace ℝ (Fin 3)) - 0‖ ^ 2 = 3072 ^ 2 := by
      simp
    rw [hc] at h
    refine Tendsto.congr (fun n => ?_) h
    have hu0 := (hu n).ne'
    rw [← smul_sub, norm_smul, norm_inv, Real.norm_eq_abs, abs_of_pos (hu n)]
    field_simp
  have hd : Tendsto (fun n => ((T₂ n - T₁ n) ^ 2 - ‖fivePlace ((Q n : ℝ) * k n) (9 / 4) 0 0 + z₂ n -
      y₁ n‖ ^ 2) / ((Q n : ℝ) * k n) ^ 2
      - ((T₂' n - T₁' n) ^ 2 - ‖y₂' n - y₁' n‖ ^ 2) / ((Q n : ℝ) * k n) ^ 2) atTop (𝓝 0) := by
    refine tendsto_of_norm_sub_le_div_nat hk (C := 504000 * 52) fun n => ?_
    have hu2 := pow_pos (hu n) 2
    rw [sub_zero, ← sub_div, Real.norm_eq_abs, abs_div, abs_of_pos hu2,
      div_le_div_iff₀ hu2 (hk0 n)]
    calc _ ≤ 504000 * ((Q n : ℝ) * k n) * (52 * Q n) * k n := mul_le_mul_of_nonneg_right (I n) (hk0
        n).le
      _ = 504000 * 52 * ((Q n : ℝ) * k n) ^ 2 := by ring
  have t15 := t14.add hd
  rw [add_zero] at t15
  refine ⟨t1, t2, t3, t4, t5, t6, t7, t8, t9, t10, t11, t12, t13, t14,
    Tendsto.congr (fun n => ?_) t15⟩
  ring

/-- ★★★ **The limit along the family, from the dynamics.** Along any sequence of members of
the family (`k n ≥ 3`, `k n → ∞`, `Q n ≥ 10⁴⁰ k n⁸`, `L n = 65536 Q n k n`, reading times in
the windows) there are tick counts of every run of every member such that, for any points
fitting the readings of those counts, the fifteen limits hold. -/
theorem torus_two_groups_family_tendsto {L a b Q k : ℕ → ℕ} [∀ n, NeZero (L n)]
    (hk3 : ∀ n, 3 ≤ k n) (hk : Tendsto k atTop atTop) (hQ : ∀ n, 10 ^ 40 * k n ^ 8 ≤ Q n)
    (hL : ∀ n, L n = 65536 * Q n * k n)
    (e₁ : ∀ n, (Fin 3 → ZMod (L n)) × (Fin 2 × Fin 2) ≃ Fin (a n + 1))
    (e₂ : ∀ n, ((Fin 3 → ZMod (L n)) × (Fin 2 × Fin 2)) × Fin 2 ≃ Fin (b n + 1))
    {t₁ t₂ s₁ s₂ : ℕ → Fin 4 → ℝ} {tE₁ tE₂ sF₁ sF₂ : ℕ → ℝ}
    (hw : ∀ n, FamilyWindows (Q n) (k n) (t₁ n) (t₂ n) (s₁ n) (s₂ n) (tE₁ n) (tE₂ n) (sF₁ n)
      (sF₂ n)) :
    ∃ (N₁ N₂ M₁ M₂ : ℕ → Fin 4 → ℕ) (NE₁ NE₂ MF₁ MF₂ : ℕ → ℕ),
      (∀ n, FamilyTickCounts (le_trans (by norm_num) (hk3 n)) (hQ n) (hL n) (e₁ n) (e₂ n)
        (t₁ n) (t₂ n) (s₁ n) (s₂ n) (tE₁ n) (tE₂ n) (sF₁ n) (sF₂ n)
        (N₁ n) (N₂ n) (M₁ n) (M₂ n) (NE₁ n) (NE₂ n) (MF₁ n) (MF₂ n))
      ∧ ∀ {T₁ T₂ T₁' T₂' : ℕ → ℝ} {y₁ z₂ y₁' y₂' : ℕ → EuclideanSpace ℝ (Fin 3)},
        (∀ n, FitsFive (restPlacesFirst ((Q n : ℝ) * k n)) (famRestReadings (Q n) (M₁ n) (MF₁ n))
            (52 * Q n)
          (T₁ n) (y₁ n)) →
        (∀ n, FitsFive (restPlacesSecond ((Q n : ℝ) * k n)) (famRestReadings (Q n) (M₂ n) (MF₂ n))
          (52 * Q n) (T₂ n) (z₂ n)) →
        (∀ n, FitsFive (movPlaces ((Q n : ℝ) * k n)) (famMovReadings (Q n) (k n) (N₁ n) (NE₁ n)) (52
            * Q n)
          (T₁' n) (y₁' n)) →
        (∀ n, FitsFive (movPlaces ((Q n : ℝ) * k n)) (famMovReadings (Q n) (k n) (N₂ n) (NE₂ n)) (52
            * Q n)
          (T₂' n) (y₂' n)) →
        TwoGroupsLimits Q k T₁ T₂ T₁' T₂' y₁ z₂ y₁' y₂' := by
  choose N₁ N₂ M₁ M₂ NE₁ NE₂ MF₁ MF₂ hc hr using fun n =>
    torus_family_counts_readings (a := a n) (b := b n) (le_trans (by norm_num) (hk3 n)) (hQ n)
      (hL n) (e₁ n) (e₂ n) (hw n)
  refine ⟨N₁, N₂, M₁, M₂, NE₁, NE₂, MF₁, MF₂, hc, ?_⟩
  intro T₁ T₂ T₁' T₂' y₁ z₂ y₁' y₂' f₁ f₂ f₁' f₂'
  have hQ0 : ∀ n, 0 < Q n := fun n =>
    lt_of_lt_of_le (Nat.mul_pos (by norm_num) (pow_pos (by have := hk3 n; omega) 8)) (hQ n)
  exact two_groups_family_tendsto hk3 hk hQ0
    (fun n => by obtain ⟨r, -, -, -⟩ := hr n; exact r)
    (fun n => by obtain ⟨-, r, -, -⟩ := hr n; exact r)
    (fun n => by obtain ⟨-, -, r, -⟩ := hr n; exact r)
    (fun n => by obtain ⟨-, -, -, r⟩ := hr n; exact r) f₁ f₂ f₁' f₂'

end CSD.RecordLayer

end
