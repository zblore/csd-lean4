/-
Copyright (c) 2026 Zayn Blore. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zayn Blore
-/
module

public import CsdLean4.RecordLayer.UnifiedTorusLawClockInstance

/-!
# One clock read through two couplings: the two counts agree

**Category:** 7-SigmaLayer (the record layer). BACKLOG #447, RS10, tasks 2 and 3, from flows.
No new assumption: `torus_moving_clock_instance` (UD-329) and `torus_moving_clock_law_instance`
(UD-363) side by side.

* ★★★ `torus_two_couplings_agree` — **the same moving clock, messenger, gate and reading time,
  the pointer coupled once linearly and once through the squares law `halfSqLaw`: the two
  counts times the rest tick differ by at most `34 Q`**, each within `17 Q` of `4096 Q`.

## Exact scope

* **Two flows.** The two pointers are in two runs on two arenas with the same carriers; they are
  not two pointers of one run.
* **One law other than the linear one, one clock, one displacement.** The pointers' starts
  differ (`1/12` and `1339/10000` of a turn), chosen for each law.
* **`34 Q` against `4096 Q`**: the sum of the two bounds; nothing sharper is shown.

References: `specs/future-work.md` (records to spacetime); `specs/BACKLOG.md` #447, #444;
`specs/unified-record-spacetime-plan.md` (UD-329, UD-363, UD-434);
`RecordLayer/UnifiedTorusMovingClockInstance.lean` (`torus_moving_clock_instance`);
`RecordLayer/UnifiedTorusLawClockInstance.lean` (`torus_moving_clock_law_instance`,
`halfSqLaw`); `RecordLayer/ObserverUniversality.lean` (`two_clocks_one_displacement`).
-/

@[expose] public section

noncomputable section

open CSD.CV CSD.LF4 Projectivization Matrix.UnitaryGroup MeasureTheory NormedSpace Set
open scoped Manifold ContDiff Matrix Matrix.Norms.L2Operator LinearAlgebra.Projectivization
open scoped Topology Kronecker

namespace CSD.RecordLayer

variable {L : ℕ} [NeZero L] {a b : ℕ}

/-- ★★★ **One moving clock read through the linear coupling and through the squares law: the two
readings agree within `34 Q`.** The lattice, the messenger, the clock, the gate and the reading
times of UD-329. In one run the last pointer is coupled linearly to the gated level swap, in the
other through `halfSqLaw`, from another start. At every reading time within `5120 Q/20000` of
the arrival at `5120 Q`, both pointers have tick counts, the two counts times the rest tick
differ by at most `34 Q`, and each is within `17 Q` of `4096 Q`. -/
theorem torus_two_couplings_agree {Q : ℕ} (hL : L = 65536 * Q) (hQ : 10 ^ 40 ≤ Q)
    (e₁ : (Fin 3 → ZMod L) × (Fin 2 × Fin 2) ≃ Fin (a + 1))
    (e₂ : ((Fin 3 → ZMod L) × (Fin 2 × Fin 2)) × Fin 2 ≃ Fin (b + 1)) {t : ℝ}
    (ht1 : 5120 * (Q : ℝ) - 5120 * Q / 20000 ≤ t)
    (ht2 : t ≤ 5120 * (Q : ℝ) + 5120 * Q / 20000) :
    ∃ N N' : ℕ,
      IsTickCount {x : EchoSigma (a * (b + 1) + b) | x.2 ∈ readyArc 2}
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
            ((((1 / 12 : ℝ) : CircleFibre)), (0 : AddCircle (1 : ℝ))))) t N
      ∧
      IsTickCount {x : EchoSigma (a * (b + 1) + b) | x.2 ∈ readyArc 2}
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
          contDiff_halfSqLaw
          trainF_periodic (scaledTrainF_periodic (16 / (10 * (Q : ℝ)))) contDiff_trainF
          (contDiff_scaledTrainF (16 / (10 * (Q : ℝ)))) s
          ((idxArenaEquiv (prodIdx e₁ e₂)
            (prodRay (Projectivization.mk ℂ _ (fastPacket_ne_zero hQ hL 0))
              (Projectivization.mk ℂ _ (movDevice_ne_zero hQ hL))), arrivalFibre),
            ((((1339 / 10000 : ℝ) : CircleFibre)), (0 : AddCircle (1 : ℝ))))) t N'
      ∧ |(N : ℝ) * (2 * Real.pi / (16 / (Q : ℝ))) - (N' : ℝ) * (2 * Real.pi / (16 / (Q : ℝ)))|
          ≤ 34 * Q
      ∧ |(N : ℝ) * (2 * Real.pi / (16 / (Q : ℝ))) - 4096 * Q| ≤ 17 * Q
      ∧ |(N' : ℝ) * (2 * Real.pi / (16 / (Q : ℝ))) - 4096 * Q| ≤ 17 * Q := by
  obtain ⟨N, hN, hb⟩ := torus_moving_clock_instance hL hQ e₁ e₂ ht1 ht2
  obtain ⟨N', hN', hb'⟩ := torus_moving_clock_law_instance hL hQ e₁ e₂ ht1 ht2
  refine ⟨N, N', hN, hN', ?_, hb, hb'⟩
  have a := abs_le.1 hb
  have c := abs_le.1 hb'
  rw [abs_le]
  constructor <;> linarith [a.1, a.2, c.1, c.2]

end CSD.RecordLayer

end
