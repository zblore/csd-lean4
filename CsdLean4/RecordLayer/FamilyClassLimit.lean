/-
Copyright (c) 2026 Zayn Blore. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zayn Blore
-/
module

public import CsdLean4.RecordLayer.FamilyTwoGroupsClass
public import CsdLean4.RecordLayer.UnifiedTorusFamilyLimit

/-!
# The limit along the family, for every law of the class

**Category:** 7-SigmaLayer (the record layer). BACKLOG #447, RS10, tasks 4, 9 and 13, owed item
(f) of block (24); the limit statement of obligation UO-31 over a class of odd laws. No new
assumption.

`torus_two_groups_family_law_tendsto` (UD-446) is the limit for the squares law. Here it holds
for every law of the class `IsSoftOddLaw` (UD-454): all of them give the same fifteen limits,
which are the linear coupling's.

* `FamilyClassTickCounts`, `torus_family_class_counts_readings`;
* ★★★ `torus_two_groups_family_class_tendsto` — **for every law of the class, along any
  sequence of members of the family with `k n → ∞` there are tick counts of every run whose
  readings give the fifteen limits of `TwoGroupsLimits`.**

## Exact scope

* **One limiting geometry for a class of couplings**: each chart tends to its event, the boost
  of the resting charts tends to the moving charts, the velocity read tends to `3/5`, both
  squared intervals tend to `3072²`, whatever law of the class reads the moving clocks. The
  class is UD-454's, not all odd laws.
* **One law along the sequence**; the scope of UD-347 otherwise: points that fit are supposed,
  twenty flows for each member, `k ≥ 3`, flow times (UA-7).

References: `specs/future-work.md` (records to spacetime); `specs/BACKLOG.md` #447, #444;
`specs/unified-record-spacetime-plan.md` (UO-31, UD-347, UD-446, UD-454);
`RecordLayer/FamilyTwoGroupsClass.lean` (`torus_moving_family_class_chart`,
`torus_moving_family_class_second_event`); `RecordLayer/UnifiedTorusFamilyLimit.lean`
(`two_groups_family_tendsto`, `TwoGroupsLimits`, `FamilyWindows`, `FamilyReadingsNear`);
`RecordLayer/FamilyLawLimit.lean` (`torus_two_groups_family_law_tendsto`).
-/

@[expose] public section

noncomputable section

open CSD.CV CSD.LF4 Projectivization Matrix.UnitaryGroup MeasureTheory NormedSpace Set Filter
open scoped Manifold ContDiff Matrix Matrix.Norms.L2Operator LinearAlgebra.Projectivization
open scoped Topology Kronecker RealInnerProductSpace

namespace CSD.RecordLayer

section Member

variable {L : ℕ} [NeZero L] {a b : ℕ} {Φ : ℝ → ℝ}

/-- **The twenty tick counts** of one member of the family with the moving group's clocks read
through a law of the class: the moving group's ten (two events), each of its own `coincLawFlow`
with a law `Φ` of the class from the start `127/1000`, and the resting group's ten tick clocks,
    unchanged
(as in `torus_two_groups_family_class`). -/
def FamilyClassTickCounts {Q k : ℕ} (hS : IsSoftOddLaw Φ) (hk : 1 ≤ k) (hQ : 10 ^ 40 * k ^ 8 ≤ Q)
    (hL : L = 65536 * Q * k)
    (e₁ : (Fin 3 → ZMod L) × (Fin 2 × Fin 2) ≃ Fin (a + 1))
    (e₂ : ((Fin 3 → ZMod L) × (Fin 2 × Fin 2)) × Fin 2 ≃ Fin (b + 1))
    (t₁ t₂ s₁ s₂ : Fin 4 → ℝ) (tE₁ tE₂ sF₁ sF₂ : ℝ)
    (N₁ N₂ M₁ M₂ : Fin 4 → ℕ) (NE₁ NE₂ MF₁ MF₂ : ℕ) : Prop :=
      (∀ j, IsTickCount {x : EchoSigma (a * (b + 1) + b) | x.2 ∈ readyArc 2}
        {x : EchoSigma (a * (b + 1) + b) | x.2 ∈ displayArc}
        (fun s => coincLawFlow e₁ e₂
          (latticeDiracHam (L := L) (fun i : Fin 3 => pauli 0 ⊗ₖ pauli i)
            (pauli 2 ⊗ₖ (1 : Matrix (Fin 2) (Fin 2) ℂ)) 2 (famMu k))
          (deviceHamD (L := L) (fun i : Fin 3 => pauli 0 ⊗ₖ pauli i)
            (pauli 2 ⊗ₖ (1 : Matrix (Fin 2) (Fin 2) ℂ)) 2 (famMovMu k)
            (famMovMu k + 16 / (Q : ℝ))) 0
          (gateOp (Prod.fst : (Fin 3 → ZMod L) × (Fin 2 × Fin 2) → Fin 3 → ZMod L)
            (shiftedDeviceSiteD (S := Fin 2 × Fin 2) (famMovSite L Q k (fun l => 1024 * recC j l)))
            (fun k' k'' => ¬ torusNear L (fun _ => Real.pi / (20000 * k)) k' k'')
            (levelSwap ((Fin 3 → ZMod L) × (Fin 2 × Fin 2))))
          hS.contDiff
          trainF_periodic (scaledTrainF_periodic (16 / (10 * (Q : ℝ)))) contDiff_trainF
          (contDiff_scaledTrainF (16 / (10 * (Q : ℝ)))) s
          ((idxArenaEquiv (prodIdx e₁ e₂)
            (prodRay (Projectivization.mk ℂ _ (famPacket_ne_zero hk hQ hL j))
              (Projectivization.mk ℂ _ (famMovDevice_ne_zero hk hQ hL))), arrivalFibre),
            ((((127 / 1000 : ℝ) : CircleFibre)), (0 : AddCircle (1 : ℝ))))) (t₁ j) (N₁ j))
      ∧ IsTickCount {x : EchoSigma (a * (b + 1) + b) | x.2 ∈ readyArc 2}
        {x : EchoSigma (a * (b + 1) + b) | x.2 ∈ displayArc}
        (fun s => coincLawFlow e₁ e₂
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
          hS.contDiff
          trainF_periodic (scaledTrainF_periodic (16 / (10 * (Q : ℝ)))) contDiff_trainF
          (contDiff_scaledTrainF (16 / (10 * (Q : ℝ)))) s
          ((idxArenaEquiv (prodIdx e₁ e₂)
            (prodRay (Projectivization.mk ℂ _ (famPacket_ne_zero hk hQ hL 0))
              (Projectivization.mk ℂ _ (famMovDevice_ne_zero hk hQ hL))), arrivalFibre),
            ((((127 / 1000 : ℝ) : CircleFibre)), (0 : AddCircle (1 : ℝ))))) tE₁ NE₁
      -- the moving group, second event
      ∧ (∀ j, IsTickCount {x : EchoSigma (a * (b + 1) + b) | x.2 ∈ readyArc 2}
        {x : EchoSigma (a * (b + 1) + b) | x.2 ∈ displayArc}
        (fun s => coincLawFlow e₁ e₂
          (latticeDiracHam (L := L) (fun i : Fin 3 => pauli 0 ⊗ₖ pauli i)
            (pauli 2 ⊗ₖ (1 : Matrix (Fin 2) (Fin 2) ℂ)) 2 (famMu k))
          (deviceHamD (L := L) (fun i : Fin 3 => pauli 0 ⊗ₖ pauli i)
            (pauli 2 ⊗ₖ (1 : Matrix (Fin 2) (Fin 2) ℂ)) 2 (famMovMu k)
            (famMovMu k + 16 / (Q : ℝ))) 0
          (gateOp (fun p : (Fin 3 → ZMod L) × (Fin 2 × Fin 2) => p.1 + famLaterStart L Q k j)
            (shiftedDeviceSiteD (S := Fin 2 × Fin 2) (famMovSite L Q k (fun l => 1024 * recC j l)))
            (fun k' k'' => ¬ torusNear L (fun _ => Real.pi / (20000 * k)) k' k'')
            (levelSwap ((Fin 3 → ZMod L) × (Fin 2 × Fin 2))))
          hS.contDiff
          trainF_periodic (scaledTrainF_periodic (16 / (10 * (Q : ℝ)))) contDiff_trainF
          (contDiff_scaledTrainF (16 / (10 * (Q : ℝ)))) s
          ((idxArenaEquiv (prodIdx e₁ e₂)
            (prodRay (Projectivization.mk ℂ _ (famPacket_ne_zero hk hQ hL j))
              (Projectivization.mk ℂ _ (famMovDevice_ne_zero hk hQ hL))), arrivalFibre),
            ((((127 / 1000 : ℝ) : CircleFibre)), (0 : AddCircle (1 : ℝ))))) (t₂ j) (N₂ j))
      ∧ IsTickCount {x : EchoSigma (a * (b + 1) + b) | x.2 ∈ readyArc 2}
        {x : EchoSigma (a * (b + 1) + b) | x.2 ∈ displayArc}
        (fun s => coincLawFlow e₁ e₂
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
          hS.contDiff
          trainF_periodic (scaledTrainF_periodic (16 / (10 * (Q : ℝ)))) contDiff_trainF
          (contDiff_scaledTrainF (16 / (10 * (Q : ℝ)))) s
          ((idxArenaEquiv (prodIdx e₁ e₂)
            (prodRay (Projectivization.mk ℂ _ (famPacket_ne_zero hk hQ hL 0))
              (Projectivization.mk ℂ _ (famMovDevice_ne_zero hk hQ hL))), arrivalFibre),
            ((((127 / 1000 : ℝ) : CircleFibre)), (0 : AddCircle (1 : ℝ))))) tE₂ NE₂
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

section Limit

variable {Φ : ℝ → ℝ}

/-- **Each member's tick counts exist and give readings within `52 Q`**, the moving group's
clocks read through a law of the class. -/
theorem torus_family_class_counts_readings {L : ℕ} [NeZero L] {a b Q k : ℕ} (hS : IsSoftOddLaw
    Φ) (hk : 1 ≤ k)
    (hQ : 10 ^ 40 * k ^ 8 ≤ Q) (hL : L = 65536 * Q * k)
    (e₁ : (Fin 3 → ZMod L) × (Fin 2 × Fin 2) ≃ Fin (a + 1))
    (e₂ : ((Fin 3 → ZMod L) × (Fin 2 × Fin 2)) × Fin 2 ≃ Fin (b + 1))
    {t₁ t₂ s₁ s₂ : Fin 4 → ℝ} {tE₁ tE₂ sF₁ sF₂ : ℝ}
    (hw : FamilyWindows Q k t₁ t₂ s₁ s₂ tE₁ tE₂ sF₁ sF₂) :
    ∃ (N₁ N₂ M₁ M₂ : Fin 4 → ℕ) (NE₁ NE₂ MF₁ MF₂ : ℕ),
      FamilyClassTickCounts hS hk hQ hL e₁ e₂ t₁ t₂ s₁ s₂ tE₁ tE₂ sF₁ sF₂ N₁ N₂ M₁ M₂ NE₁ NE₂
          MF₁ MF₂
      ∧ FamilyReadingsNear Q k N₁ N₂ M₁ M₂ NE₁ NE₂ MF₁ MF₂ := by
  obtain ⟨ht₁, htE₁, ht₂, htE₂, hs₁, hsF₁, hs₂, hsF₂⟩ := hw
  have hQr : (10 : ℝ) ^ 40 * (k : ℝ) ^ 8 ≤ Q := by exact_mod_cast hQ
  have hQ0 : (0 : ℝ) < Q := lt_of_lt_of_le (by positivity) hQr
  obtain ⟨N₁, NE₁, hN₁, hNE₁, hm₁, -⟩ := torus_moving_family_class_chart hS (a := a) (b := b) hk
      hQ hL
    e₁ e₂ t₁ (fun j => (ht₁ j).1) (fun j => (ht₁ j).2) htE₁.1 htE₁.2
  obtain ⟨N₂, NE₂, hN₂, hNE₂, hm₂, -⟩ := torus_moving_family_class_second_event hS (a := a) (b
      := b) hk
    hQ hL e₁ e₂ t₂ (fun j => (ht₂ j).1) (fun j => (ht₂ j).2) htE₂.1 htE₂.2
  obtain ⟨M₁, MF₁, hM₁, hMF₁, hr₁, -⟩ := torus_rest_family_chart (a := a) hk hQ hL e₁ s₁
    (fun j => (hs₁ j).1) (fun j => (hs₁ j).2) hsF₁.1 hsF₁.2
  obtain ⟨M₂, MF₂, hM₂, hMF₂, hr₂, -⟩ := torus_rest_family_second_event (a := a) hk hQ hL e₁
    s₂ (fun j => (hs₂ j).1) (fun j => (hs₂ j).2) hsF₂.1 hsF₂.2
  refine ⟨N₁, N₂, M₁, M₂, NE₁, NE₂, MF₁, MF₂, ?_, ?_⟩
  · unfold FamilyClassTickCounts
    exact ⟨hN₁, hNE₁, hN₂, hNE₂, hM₁, hMF₁, hM₂, hMF₂⟩
  · unfold FamilyReadingsNear
    exact ⟨hm₁, hm₂, fun i => (hr₁ i).trans (by linarith),
      fun i => (hr₂ i).trans (by linarith)⟩

/-- ★★★ **The limit along the family, the moving group's clocks read through the squares
law.** Along any sequence of members of the family (`k n ≥ 3`, `k n → ∞`, `Q n ≥ 10⁴⁰ k n⁸`,
`L n = 65536 Q n k n`, reading times in the windows) there are tick counts of every run of
every member, the moving clocks coupled through a law `Φ` of the class, such that, for any
    points fitting
the readings of those counts, the fifteen limits of `TwoGroupsLimits` hold. -/
theorem torus_two_groups_family_class_tendsto {L a b Q k : ℕ → ℕ} [∀ n, NeZero (L n)]
    (hS : IsSoftOddLaw Φ) (hk3 : ∀ n, 3 ≤ k n) (hk : Tendsto k atTop atTop) (hQ : ∀ n, 10 ^ 40 *
        k n ^ 8 ≤ Q n)
    (hL : ∀ n, L n = 65536 * Q n * k n)
    (e₁ : ∀ n, (Fin 3 → ZMod (L n)) × (Fin 2 × Fin 2) ≃ Fin (a n + 1))
    (e₂ : ∀ n, ((Fin 3 → ZMod (L n)) × (Fin 2 × Fin 2)) × Fin 2 ≃ Fin (b n + 1))
    {t₁ t₂ s₁ s₂ : ℕ → Fin 4 → ℝ} {tE₁ tE₂ sF₁ sF₂ : ℕ → ℝ}
    (hw : ∀ n, FamilyWindows (Q n) (k n) (t₁ n) (t₂ n) (s₁ n) (s₂ n) (tE₁ n) (tE₂ n) (sF₁ n)
      (sF₂ n)) :
    ∃ (N₁ N₂ M₁ M₂ : ℕ → Fin 4 → ℕ) (NE₁ NE₂ MF₁ MF₂ : ℕ → ℕ),
      (∀ n, FamilyClassTickCounts hS (le_trans (by norm_num) (hk3 n)) (hQ n) (hL n) (e₁ n) (e₂ n)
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
    torus_family_class_counts_readings hS (a := a n) (b := b n) (le_trans (by norm_num) (hk3 n))
        (hQ n)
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

end Limit

end CSD.RecordLayer

end
