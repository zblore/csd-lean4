/-
Copyright (c) 2026 Zayn Blore. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zayn Blore
-/
module

public import CsdLean4.RecordLayer.UnifiedTorusMovingClockInstance
public import CsdLean4.RecordLayer.UnifiedTorusOneArena

/-!
# A moving clock and resting clocks in one run: the slowing as a relation of counts

**Category:** 7-SigmaLayer (the record layer). BACKLOG #444, eighteenth brick: statement S2 of
[`specs/unified-m7-feasibility.md`](../../specs/unified-m7-feasibility.md) §5, obligations UO-17
and UO-29. The moving clock of UD-329 and three resting clocks of UD-321 as four pointers of
one flow. No new assumption: the arena is the four-pointer arena of #381 and each coupling
has the form of UA-18.

UD-329 compares the moving clock's count with the flow time. Here the comparison is with a
resting clock's count in the same flow line. The resting clock `0` of UD-321 is `24576 Q`
sites from the origin and its messenger, at the speed `4`, reaches it at the flow time
`6144 Q`; its count times its tick is that time. The moving clock is reached at `5120 Q`,
which is `5/6` of `6144 Q`, and its count times its rest tick is `4/5` of `5120 Q`. So the
moving clock's reading is `(4/5) · (5/6)` of the resting clock's: the factor `5/6` is the
ratio of the two flow times, fixed by the places and the speeds, and `4/5` is the slowing.

* `MovIdx`, `movGate`, `fastGate`, `movPairRay`, `fastPairRay`, `twoClocksRun` — the one run:
  the moving clock's pair of carriers and three resting observers' pairs, eight carriers in
  one composite, four pointers;
* ★★★ `torus_moving_and_resting_counts` — **in that one flow line the moving clock's pointer
  and the three resting clocks' pointers have tick counts, and the moving clock's count times
  its rest tick is within `21 Q` of `(4/5) · (5/6)` of the resting clock `0`'s count times
  its tick**, which is about `4095 Q`.

## Exact scope

* **The same counts, by an identity of pointer angles**, as in UD-317: on the fibre where
  the four profiles vanish the composite moves by the product of the uncoupled propagators,
  and each pointer's angle is that of its separate flow. Nothing new is estimated.
* **The factor `5/6` is supplied.** It is the ratio of the flow times at which the two
  messengers arrive, `5120 Q` and `6144 Q`, and comes from the places and the speeds, which
  are the lattice's. It is not read from records. With it, the slowing `4/5` is a relation
  between two counts of one flow line and uses no flow time.
* **Eight carriers, each on its own copy of the lattice index**: the messengers of the
  moving clock and of the resting clock `0` are two carriers with the same start, not one.
  Nothing couples one pair to another.
* **Each count is read at its own flow time**; the fibre where the four profiles vanish;
  product starts; motion along the first axis; one speed. UO-17 and UO-29 are not met.

References: `specs/future-work.md` (records to spacetime); `specs/BACKLOG.md` #444;
`specs/unified-record-spacetime-plan.md` (UA-12, UA-18, UO-17, UO-29, UD-317, UD-321, UD-329);
`RecordLayer/UnifiedTorusMovingClockInstance.lean` (`torus_moving_clock_instance`);
`RecordLayer/UnifiedTorusChartFast.lean` (`torus_fast_counts`);
`RecordLayer/UnifiedTorusOneArena.lean` (`fourCarrierFlow`, `fourCarrier_run`, `coincFlow_snd`,
`isTickCount_pointer_congr`, `ChartIdx`).
-/

@[expose] public section

noncomputable section

open CSD.CV CSD.LF4 Projectivization Matrix.UnitaryGroup MeasureTheory NormedSpace Set
open scoped Manifold ContDiff Matrix Matrix.Norms.L2Operator LinearAlgebra.Projectivization
open scoped Topology Kronecker RealInnerProductSpace

namespace CSD.RecordLayer

section Run

variable {L : ℕ} [NeZero L]

/-- The index of the moving clock's two carriers: a messenger and the two-level device. -/
abbrev MovIdx (L : ℕ) : Type :=
  ((Fin 3 → ZMod L) × (Fin 2 × Fin 2)) × (((Fin 3 → ZMod L) × (Fin 2 × Fin 2)) × Fin 2)

/-- The gate of the moving clock: "the messenger is not within `π/20000` of the device's
site on every axis", times the level swap. -/
def movGate (L : ℕ) [NeZero L] (Q : ℕ) : Matrix (MovIdx L) (MovIdx L) ℂ :=
  gateOp (Prod.fst : (Fin 3 → ZMod L) × (Fin 2 × Fin 2) → Fin 3 → ZMod L)
    (shiftedDeviceSiteD (S := Fin 2 × Fin 2) (movSite L Q))
    (fun k k' => ¬ torusNear L (fun _ => Real.pi / 20000) k k')
    (levelSwap ((Fin 3 → ZMod L) × (Fin 2 × Fin 2)))

/-- The gate of the resting observer `j` of UD-321. -/
def fastGate (L : ℕ) [NeZero L] (Q : ℕ) (j : Fin 4) : Matrix (ChartIdx L) (ChartIdx L) ℂ :=
  gateOp (Prod.fst : (Fin 3 → ZMod L) × (Fin 2 × Fin 2) → Fin 3 → ZMod L)
    (fun _ : Fin 2 => fastSite L Q j)
    (fun k k' => ¬ torusNear L (fun _ => Real.pi / 20000) k k') tickClockY

/-- The start of the moving clock's two carriers. -/
def movPairRay {Q : ℕ} (hQ : 10 ^ 40 ≤ Q) (hL : L = 65536 * Q) : GenArena (MovIdx L) :=
  prodRay (Projectivization.mk ℂ _ (fastPacket_ne_zero hQ hL 0))
    (Projectivization.mk ℂ _ (movDevice_ne_zero hQ hL))

/-- The start of the resting observer `j`'s two carriers. -/
def fastPairRay {Q : ℕ} (hQ : 10 ^ 40 ≤ Q) (hL : L = 65536 * Q) (j : Fin 4) :
    GenArena (ChartIdx L) :=
  prodRay (Projectivization.mk ℂ _ (fastPacket_ne_zero hQ hL j))
    (Projectivization.mk ℂ tickClockVec tickClockVec_ne_zero)

/-- **The one run**: the moving clock's pair and the pairs of the resting observers `0`, `1`,
`2` of UD-321, eight carriers in one composite, with their four gated pointers on the
four-pointer arena, every pointer started at `(1/12, 0)`. -/
def twoClocksRun {Q : ℕ} (hQ : 10 ^ 40 ≤ Q) (hL : L = 65536 * Q) {n : ℕ}
    (e : (MovIdx L × ChartIdx L) × (ChartIdx L × ChartIdx L) ≃ Fin (n + 1)) (s : ℝ) :
    QuadSigma n :=
  fourCarrierFlow e
    (compositeH (latticeDiracHam (L := L) (fun i : Fin 3 => pauli 0 ⊗ₖ pauli i)
        (pauli 2 ⊗ₖ (1 : Matrix (Fin 2) (Fin 2) ℂ)) 2 fastMu)
      (deviceHamD (L := L) (fun i : Fin 3 => pauli 0 ⊗ₖ pauli i)
        (pauli 2 ⊗ₖ (1 : Matrix (Fin 2) (Fin 2) ℂ)) 2 movMu (movMu + 16 / (Q : ℝ))))
    (compositeH (latticeDiracHam (L := L) (fun i : Fin 3 => pauli 0 ⊗ₖ pauli i)
      (pauli 2 ⊗ₖ (1 : Matrix (Fin 2) (Fin 2) ℂ)) 2 fastMu) (tickClockH (50 / (Q : ℝ))))
    (compositeH (latticeDiracHam (L := L) (fun i : Fin 3 => pauli 0 ⊗ₖ pauli i)
      (pauli 2 ⊗ₖ (1 : Matrix (Fin 2) (Fin 2) ℂ)) 2 fastMu) (tickClockH (50 / (Q : ℝ))))
    (compositeH (latticeDiracHam (L := L) (fun i : Fin 3 => pauli 0 ⊗ₖ pauli i)
      (pauli 2 ⊗ₖ (1 : Matrix (Fin 2) (Fin 2) ℂ)) 2 fastMu) (tickClockH (50 / (Q : ℝ))))
    (movGate L Q) (fastGate L Q 0) (fastGate L Q 1) (fastGate L Q 2)
    (scaledTrainF_periodic (16 / (10 * (Q : ℝ))))
    (scaledTrainF_periodic (50 / (8 * (Q : ℝ))))
    (scaledTrainF_periodic (50 / (8 * (Q : ℝ))))
    (scaledTrainF_periodic (50 / (8 * (Q : ℝ))))
    (contDiff_scaledTrainF (16 / (10 * (Q : ℝ))))
    (contDiff_scaledTrainF (50 / (8 * (Q : ℝ))))
    (contDiff_scaledTrainF (50 / (8 * (Q : ℝ))))
    (contDiff_scaledTrainF (50 / (8 * (Q : ℝ)))) s
    ((((idxArenaEquiv e (prodRay (prodRay (movPairRay hQ hL) (fastPairRay hQ hL 0))
            (prodRay (fastPairRay hQ hL 1) (fastPairRay hQ hL 2))),
          ((((1 / 12 : ℝ) : CircleFibre)), (0 : AddCircle (1 : ℝ)))),
        ((((1 / 12 : ℝ) : CircleFibre)), (0 : AddCircle (1 : ℝ)))),
      ((((1 / 12 : ℝ) : CircleFibre)), (0 : AddCircle (1 : ℝ)))),
     ((((1 / 12 : ℝ) : CircleFibre)), (0 : AddCircle (1 : ℝ))))

set_option maxHeartbeats 1600000 in
/-- ★★★ **A moving clock and three resting clocks in one run.** The lattice of UD-321, the
moving clock of UD-329 with its messenger, and the resting observers `0`, `1`, `2` of UD-321
with theirs, in one flow (`twoClocksRun`). If the moving clock's pointer is read at a flow
time `tm` within `5120 Q/20000` of `5120 Q` and the resting clocks' at times `tr j` within
`6144 Q/46000` of `6144 Q`, the four pointers of that one flow line have tick counts `Nm` and
`Nr j`, and `Nm` times the rest tick `2π/(16/Q)` is within `21 Q` of
`(4/5) · (5/6) · Nr 0 · 2π/(50/Q)`. -/
theorem torus_moving_and_resting_counts {Q : ℕ} (hL : L = 65536 * Q) (hQ : 10 ^ 40 ≤ Q)
    {n : ℕ} (e : (MovIdx L × ChartIdx L) × (ChartIdx L × ChartIdx L) ≃ Fin (n + 1))
    {tm : ℝ} (htm1 : 5120 * (Q : ℝ) - 5120 * Q / 20000 ≤ tm)
    (htm2 : tm ≤ 5120 * (Q : ℝ) + 5120 * Q / 20000) (tr : Fin 3 → ℝ)
    (htr1 : ∀ j, fastT Q - fastT Q / 46000 ≤ tr j)
    (htr2 : ∀ j, tr j ≤ fastT Q + fastT Q / 46000) :
    ∃ (Nm : ℕ) (Nr : Fin 3 → ℕ),
      IsTickCount {x : QuadSigma n | x.1.1.1.2 ∈ readyArc 2}
          {x : QuadSigma n | x.1.1.1.2 ∈ displayArc} (twoClocksRun hQ hL e) tm Nm
        ∧ IsTickCount {x : QuadSigma n | x.1.1.2 ∈ readyArc 2}
          {x : QuadSigma n | x.1.1.2 ∈ displayArc} (twoClocksRun hQ hL e) (tr 0) (Nr 0)
        ∧ IsTickCount {x : QuadSigma n | x.1.2 ∈ readyArc 2}
          {x : QuadSigma n | x.1.2 ∈ displayArc} (twoClocksRun hQ hL e) (tr 1) (Nr 1)
        ∧ IsTickCount {x : QuadSigma n | x.2 ∈ readyArc 2}
          {x : QuadSigma n | x.2 ∈ displayArc} (twoClocksRun hQ hL e) (tr 2) (Nr 2)
        ∧ |(Nm : ℝ) * (2 * Real.pi / (16 / (Q : ℝ)))
            - 4 / 5 * (5 / 6 * ((Nr 0 : ℝ) * (2 * Real.pi / (50 / (Q : ℝ)))))| ≤ 21 * Q := by
  have hQr : (10 ^ 40 : ℝ) ≤ Q := by exact_mod_cast hQ
  have hQ0 : (0 : ℝ) < Q := by linarith [show (0 : ℝ) < 10 ^ 40 by positivity]
  have hπ := Real.pi_lt_d2
  have hπ1 := Real.pi_gt_d2
  have hπ0 := Real.pi_pos
  obtain ⟨a, ha⟩ := Nat.exists_eq_succ_of_ne_zero
    (Fintype.card_ne_zero (α := (Fin 3 → ZMod L) × (Fin 2 × Fin 2)))
  obtain ⟨b, hb⟩ := Nat.exists_eq_succ_of_ne_zero
    (Fintype.card_ne_zero (α := ((Fin 3 → ZMod L) × (Fin 2 × Fin 2)) × Fin 2))
  -- the two separate results
  obtain ⟨Nm, hNm, hXm⟩ := torus_moving_clock_instance (a := a) (b := b) hL hQ
    (Fintype.equivFinOfCardEq ha) (Fintype.equivFinOfCardEq hb) htm1 htm2
  obtain ⟨Nf, hNf⟩ := torus_fast_counts (a := a) hL hQ (Fintype.equivFinOfCardEq ha)
    (fun j : Fin 4 => tr ((![0, 1, 2, 0] : Fin 4 → Fin 3) j))
    (fun j => htr1 _) (fun j => htr2 _)
  have hD := latticeDiracHam_isHermitian (L := L) cliffordThree 2 fastMu
  have hC := tickClockH_isHermitian (50 / (Q : ℝ))
  have hDev := deviceHamD_isHermitian (L := L) cliffordThree 2 movMu (movMu + 16 / (Q : ℝ))
  have hPm := compositeH_isHermitian hD hDev
  have hP := compositeH_isHermitian hD hC
  have hGm : (movGate L Q).IsHermitian :=
    gateOp_isHermitian _ _ _ (levelSwap_isHermitian _) (fun i j hij => by
      have h1 : i.1 ≠ j.1 := fun h => hij (by simp only [shiftedDeviceSiteD, h])
      simp [levelSwap, h1])
  have hG : ∀ j, (fastGate L Q j).IsHermitian := fun j =>
    gateOp_isHermitian _ _ _ tickClockY_isHermitian (fun i j hij => absurd rfl hij)
  have hψm := scaledTrainF_lift_zero (16 / (10 * (Q : ℝ)))
  have hψ := scaledTrainF_lift_zero (50 / (8 * (Q : ℝ)))
  -- each pointer in its own flow
  have keym : ∀ s,
      (coincFlow (Fintype.equivFinOfCardEq ha) (Fintype.equivFinOfCardEq hb)
          (latticeDiracHam (L := L) (fun i : Fin 3 => pauli 0 ⊗ₖ pauli i)
            (pauli 2 ⊗ₖ (1 : Matrix (Fin 2) (Fin 2) ℂ)) 2 fastMu)
          (deviceHamD (L := L) (fun i : Fin 3 => pauli 0 ⊗ₖ pauli i)
            (pauli 2 ⊗ₖ (1 : Matrix (Fin 2) (Fin 2) ℂ)) 2 movMu (movMu + 16 / (Q : ℝ))) 0
          (movGate L Q) trainF_periodic (scaledTrainF_periodic (16 / (10 * (Q : ℝ))))
          contDiff_trainF (contDiff_scaledTrainF (16 / (10 * (Q : ℝ)))) s
          ((idxArenaEquiv (prodIdx (Fintype.equivFinOfCardEq ha) (Fintype.equivFinOfCardEq hb))
            (movPairRay hQ hL), arrivalFibre),
            ((((1 / 12 : ℝ) : CircleFibre)), (0 : AddCircle (1 : ℝ))))).2
        = pshift (freeShift hPm (movGate L Q)
            ((scaledTrainF_periodic (16 / (10 * (Q : ℝ)))).deriv_periodic.lift 0)
            (movPairRay hQ hL) s)
            ((((1 / 12 : ℝ) : CircleFibre)), (0 : AddCircle (1 : ℝ))) := fun s =>
    coincFlow_snd _ _ hD hDev Matrix.isHermitian_zero hGm trainF_periodic
      (scaledTrainF_periodic (16 / (10 * (Q : ℝ)))) contDiff_trainF
      (contDiff_scaledTrainF (16 / (10 * (Q : ℝ)))) s _ _ trainF_lift_zero hψm
  have key : ∀ j s,
      (coincFlow (Fintype.equivFinOfCardEq ha) (Equiv.refl (Fin 2))
          (latticeDiracHam (L := L) (fun i : Fin 3 => pauli 0 ⊗ₖ pauli i)
            (pauli 2 ⊗ₖ (1 : Matrix (Fin 2) (Fin 2) ℂ)) 2 fastMu)
          (tickClockH (50 / (Q : ℝ))) 0 (fastGate L Q j)
          trainF_periodic (scaledTrainF_periodic (50 / (8 * (Q : ℝ)))) contDiff_trainF
          (contDiff_scaledTrainF (50 / (8 * (Q : ℝ)))) s
          ((idxArenaEquiv (prodIdx (Fintype.equivFinOfCardEq ha) (Equiv.refl (Fin 2)))
            (fastPairRay hQ hL j), arrivalFibre),
            ((((1 / 12 : ℝ) : CircleFibre)), (0 : AddCircle (1 : ℝ))))).2
        = pshift (freeShift hP (fastGate L Q j)
            ((scaledTrainF_periodic (50 / (8 * (Q : ℝ)))).deriv_periodic.lift 0)
            (fastPairRay hQ hL j) s)
            ((((1 / 12 : ℝ) : CircleFibre)), (0 : AddCircle (1 : ℝ))) := fun j s =>
    coincFlow_snd _ _ hD hC Matrix.isHermitian_zero (hG j) trainF_periodic
      (scaledTrainF_periodic (50 / (8 * (Q : ℝ)))) contDiff_trainF
      (contDiff_scaledTrainF (50 / (8 * (Q : ℝ)))) s _ _ trainF_lift_zero hψ
  -- the four pointers of the one run
  have hrun := fun s => fourCarrier_run e hPm hP hP hP hGm (hG 0) (G₃ := fastGate L Q 1)
    (G₄ := fastGate L Q 2)
    (scaledTrainF_periodic (16 / (10 * (Q : ℝ)))) (scaledTrainF_periodic (50 / (8 * (Q : ℝ))))
    (scaledTrainF_periodic (50 / (8 * (Q : ℝ)))) (scaledTrainF_periodic (50 / (8 * (Q : ℝ))))
    (contDiff_scaledTrainF (16 / (10 * (Q : ℝ)))) (contDiff_scaledTrainF (50 / (8 * (Q : ℝ))))
    (contDiff_scaledTrainF (50 / (8 * (Q : ℝ)))) (contDiff_scaledTrainF (50 / (8 * (Q : ℝ))))
    (movPairRay hQ hL) (fastPairRay hQ hL 0) (fastPairRay hQ hL 1) (fastPairRay hQ hL 2)
    (θ := ((((1 / 12 : ℝ) : CircleFibre)), (0 : AddCircle (1 : ℝ))))
    (ψ := ((((1 / 12 : ℝ) : CircleFibre)), (0 : AddCircle (1 : ℝ))))
    (χ := ((((1 / 12 : ℝ) : CircleFibre)), (0 : AddCircle (1 : ℝ))))
    (ξ := ((((1 / 12 : ℝ) : CircleFibre)), (0 : AddCircle (1 : ℝ)))) hψm hψ hψ hψ s
  refine ⟨Nm, ![Nf 0, Nf 1, Nf 2], ?_, ?_, ?_, ?_, ?_⟩
  · exact (isTickCount_pointer_congr (π := fun x : EchoSigma (a * (b + 1) + b) => x.2)
      (π' := fun x : QuadSigma n => x.1.1.1.2) (γ' := twoClocksRun hQ hL e)
      (fun s _ _ => (keym s).trans
        (congrArg (fun x : QuadSigma n => x.1.1.1.2) (hrun s)).symm) Nm).1 hNm
  · exact (isTickCount_pointer_congr (π := fun x : EchoSigma (a * (1 + 1) + 1) => x.2)
      (π' := fun x : QuadSigma n => x.1.1.2) (γ' := twoClocksRun hQ hL e)
      (fun s _ _ => (key 0 s).trans
        (congrArg (fun x : QuadSigma n => x.1.1.2) (hrun s)).symm) (Nf 0)).1 (hNf 0).1
  · exact (isTickCount_pointer_congr (π := fun x : EchoSigma (a * (1 + 1) + 1) => x.2)
      (π' := fun x : QuadSigma n => x.1.2) (γ' := twoClocksRun hQ hL e)
      (fun s _ _ => (key 1 s).trans
        (congrArg (fun x : QuadSigma n => x.1.2) (hrun s)).symm) (Nf 1)).1 (hNf 1).1
  · exact (isTickCount_pointer_congr (π := fun x : EchoSigma (a * (1 + 1) + 1) => x.2)
      (π' := fun x : QuadSigma n => x.2) (γ' := twoClocksRun hQ hL e)
      (fun s _ _ => (key 2 s).trans
        (congrArg (fun x : QuadSigma n => x.2) (hrun s)).symm) (Nf 2)).1 (hNf 2).1
  · have h := (hNf 0).2
    have hTe : fastT (Q : ℝ) = 6144 * Q := rfl
    have h7 : 7 * Real.pi / (50 / (Q : ℝ)) = 7 * (Real.pi * Q) / 50 := by
      field_simp
    rw [hTe, h7] at h
    have hπQ : Real.pi * (Q : ℝ) ≤ 3.15 * Q := mul_le_mul_of_nonneg_right hπ.le hQ0.le
    have hπQ0 : 0 ≤ Real.pi * (Q : ℝ) := by positivity
    have hbnd : 3 * Real.pi / 2 * (6144 * (Q : ℝ) - 6144 * Q / 46000
          - (6144 * Q - 6144 * Q / 5900)) + 7 * (Real.pi * Q) / 50 ≤ 19 / 4 * Q := by
      have e : 3 * Real.pi / 2 * (6144 * (Q : ℝ) - 6144 * Q / 46000
            - (6144 * Q - 6144 * Q / 5900)) + 7 * (Real.pi * Q) / 50
          = Real.pi * Q * (3 / 2 * 6144 * (1 / 5900 - 1 / 46000) + 7 / 50) := by ring
      rw [e]
      nlinarith
    have h2 := abs_le.1 (h.trans hbnd)
    have h3 := abs_le.1 hXm
    show |(Nm : ℝ) * (2 * Real.pi / (16 / (Q : ℝ)))
        - 4 / 5 * (5 / 6 * ((Nf 0 : ℝ) * (2 * Real.pi / (50 / (Q : ℝ)))))| ≤ 21 * Q
    rw [abs_le]
    constructor <;> linarith [h2.1, h2.2, h3.1, h3.2]

end Run

end CSD.RecordLayer

end
