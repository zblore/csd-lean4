/-
Copyright (c) 2026 Zayn Blore. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zayn Blore
-/
module

public import CsdLean4.RecordLayer.ClockReadingTriangleGates
public import CsdLean4.RecordLayer.ClockReadingTriangleMeeting
public import CsdLean4.RecordLayer.UnifiedTripleCarrier

/-!
# The triangle of events with three clocks, each read by its pointers

**Category:** 7-SigmaLayer (the record layer; the geometry half of records→spacetime).
BACKLOG #446 (towards #298; the cone route, one carrier read by two pointers). No new assumption:
the arena is the six-pointer arena of `LF4/HexaCoupledFlow.lean` and each coupling has the form
of UA-18.

In `torus_family_triangle_gates_one_run` each of the six gated pointers has its own pair of
clocks, so twelve carriers, and nothing in the flow says that the clock read at one event is the
clock read at another. Here there are three carriers: the out clock, the returning clock and the
resting clock, one of each. Each of the six gates compares two of them and is read on the
composite of the three (`pairObs`, `RecordLayer/UnifiedTripleCarrier.lean`). Every clock is the
read clock of two gates, at its two events, and the partner in two others.

The three clocks start with their boxes at one site; each gate carries the offset of its pair.
The six offsets are those of one arrangement: with the resting clock at `0`, the out clock is
`2400 Q k` sites behind it on the first axis and the returning clock `14688 Q k` sites ahead.

* `ThreeIdx`, `threeClocksRun` — the one run;
* ★★★ `torus_family_triangle_three_clocks` — **the six pointers of that one flow line have tick
  counts; the out clock's two counts, the returning clock's two and the resting clock's two give
  readings within `10 Q`, `11 Q`, `14 Q` of the proper times of the three sides, and the resting
  clock's reading exceeds the sum of the other two by at least `1024 Q k − 35 Q`.**

## Exact scope

* **Three carriers, six pointers, one flow line.** The two counts of each clock are counts of
  pointers gated on that one carrier. The counts are those of the six separate flows, by the
  identity of pointer angles of UD-317 and `freeShift_pair12` … `freeShift_pair32`; nothing new
  is estimated.
* **Only the fibre where the six profiles vanish, and a product start.** There the gates turn
  the pointers and do not act back on the clocks, so the three clocks stay a product ray, each on
  its uncoupled orbit. Off that fibre nothing is proved.
* **The offsets are in the gates, not in the starts**; they are supplied, where the lattice's
  speeds put the meetings at the flow times `1000 Q k`, `3560 Q k`, `6120 Q k`. The events'
  times and places are not read from records.
* **Each count is read at its own flow time** within its window; flow times (UA-7); one speed
  along one axis and its reverse.

References: `specs/BACKLOG.md` #446, #444, #298; `specs/unified-record-spacetime-plan.md`
(UD-317, UD-329, UD-344); `RecordLayer/ClockReadingTriangleGates.lean`
(`torus_family_triangle_gates`); `RecordLayer/UnifiedTorusMeetingFamily.lean` (`IsMeetCount`);
`RecordLayer/ClockReadingTriangleMeeting.lean` (`MeetIdx`, `clocksGate`);
`RecordLayer/UnifiedTripleCarrier.lean` (`pairObs`, `freeShift_pair12`);
`RecordLayer/UnifiedHexaRun.lean` (`hexaRun_eq`); `RecordLayer/UnifiedTorusOneArena.lean`
(`coincFlow_snd`, `isTickCount_pointer_congr`); `specs/future-work.md`.
-/

@[expose] public section

noncomputable section

open CSD.CV CSD.LF4 Projectivization Matrix.UnitaryGroup MeasureTheory NormedSpace Set
open scoped Manifold ContDiff Matrix Matrix.Norms.L2Operator LinearAlgebra.Projectivization
open scoped Topology Kronecker RealInnerProductSpace

namespace CSD.RecordLayer

section Run

variable {L : ℕ} [NeZero L]

/-- The index of three clocks. -/
abbrev ThreeIdx (L : ℕ) : Type := MeetIdx L × ChartIdx L

set_option synthInstance.maxSize 4096 in
/-- **The one run**: the out clock, the returning clock and the resting clock, three carriers in
one composite, with six gated pointers: at `p` the out clock read near the resting clock and the
resting clock read near the out clock; at `q` the out clock read near the returning clock and
the returning clock read near the out clock; at `s` the returning clock read near the resting
clock and the resting clock read near the returning clock. Every pointer starts at `(1/12, 0)`. -/
def threeClocksRun {Q k : ℕ} (hk : 1 ≤ k) (hQ : 10 ^ 40 * k ^ 8 ≤ Q) (hL : L = 65536 * Q * k)
    {n : ℕ} (e : ThreeIdx L ≃ Fin (n + 1)) (s : ℝ) : HexaSigma n :=
  sixCoupledFlow
    (Matrix.reindex e e (compositeH (compositeH
      (deviceHamD (L := L) (fun i : Fin 3 => pauli 0 ⊗ₖ pauli i)
        (pauli 2 ⊗ₖ (1 : Matrix (Fin 2) (Fin 2) ℂ)) 2 (famMovMu k) (famMovMu k + 16 / (Q : ℝ)))
      (deviceHamD (L := L) (fun i : Fin 3 => pauli 0 ⊗ₖ pauli i)
        (pauli 2 ⊗ₖ (1 : Matrix (Fin 2) (Fin 2) ℂ)) 2 (famMovMu k) (famMovMu k + 16 / (Q : ℝ))))
      (deviceHamD (L := L) (fun i : Fin 3 => pauli 0 ⊗ₖ pauli i)
        (pauli 2 ⊗ₖ (1 : Matrix (Fin 2) (Fin 2) ℂ)) 2 (famMovMu k) (famMovMu k + 16 / (Q : ℝ)))))
    (Matrix.reindex e e
      (pairObs (pairEquiv31 (ChartIdx L) (ChartIdx L) (ChartIdx L))
        (clocksGate L Q k ![-2400, 0, 0])))
    (Matrix.reindex e e
      (pairObs (pairEquiv13 (ChartIdx L) (ChartIdx L) (ChartIdx L))
        (clocksGate L Q k ![2400, 0, 0])))
    (Matrix.reindex e e
      (pairObs (pairEquiv21 (ChartIdx L) (ChartIdx L) (ChartIdx L))
        (clocksGate L Q k ![-17088, 0, 0])))
    (Matrix.reindex e e
      (pairObs (pairEquiv12 (ChartIdx L) (ChartIdx L) (ChartIdx L))
        (clocksGate L Q k ![17088, 0, 0])))
    (Matrix.reindex e e
      (pairObs (pairEquiv32 (ChartIdx L) (ChartIdx L) (ChartIdx L))
        (clocksGate L Q k ![14688, 0, 0])))
    (Matrix.reindex e e
      (pairObs (pairEquiv23 (ChartIdx L) (ChartIdx L) (ChartIdx L))
        (clocksGate L Q k ![-14688, 0, 0])))
    (scaledTrainF_periodic (16 / (10 * (Q : ℝ))))
    (scaledTrainF_periodic (16 / (10 * (Q : ℝ))))
    (scaledTrainF_periodic (16 / (10 * (Q : ℝ))))
    (scaledTrainF_periodic (16 / (10 * (Q : ℝ))))
    (scaledTrainF_periodic (16 / (10 * (Q : ℝ))))
    (scaledTrainF_periodic (16 / (10 * (Q : ℝ))))
    (contDiff_scaledTrainF (16 / (10 * (Q : ℝ))))
    (contDiff_scaledTrainF (16 / (10 * (Q : ℝ))))
    (contDiff_scaledTrainF (16 / (10 * (Q : ℝ))))
    (contDiff_scaledTrainF (16 / (10 * (Q : ℝ))))
    (contDiff_scaledTrainF (16 / (10 * (Q : ℝ))))
    (contDiff_scaledTrainF (16 / (10 * (Q : ℝ)))) s
    ((((((idxArenaEquiv e
        (prodRay (prodRay (Projectivization.mk ℂ _ (famLoDevice_ne_zero hk hQ hL (fastLo Q 0)))
            (Projectivization.mk ℂ _ (famLoDevice_ne_zero hk hQ hL (backLo Q))))
          (Projectivization.mk ℂ _ (famLoDevice_ne_zero hk hQ hL 0))),
              ((((1 / 12 : ℝ) : CircleFibre)), (0 : AddCircle (1 : ℝ)))),
            ((((1 / 12 : ℝ) : CircleFibre)), (0 : AddCircle (1 : ℝ)))),
          ((((1 / 12 : ℝ) : CircleFibre)), (0 : AddCircle (1 : ℝ)))),
        ((((1 / 12 : ℝ) : CircleFibre)), (0 : AddCircle (1 : ℝ)))),
      ((((1 / 12 : ℝ) : CircleFibre)), (0 : AddCircle (1 : ℝ)))),
     ((((1 / 12 : ℝ) : CircleFibre)), (0 : AddCircle (1 : ℝ))))

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

set_option maxHeartbeats 3200000 in
set_option synthInstance.maxSize 4096 in
/-- ★★★ **The triangle with three clocks.** The family `k ≥ 1`, `L = 65536 Q k`,
`Q ≥ 10⁴⁰ k⁸`, `T = 2560 Q k`, `n` a unit vector, events with `q − p = (T, T • (3/5) n)` and
`s − q = (T, −T • (3/5) n)`. In the one flow `threeClocksRun` of three clocks (out, returning,
resting) the six gated pointers, read about `1000 Q k` (the out clock and the resting clock at
`p`), `3560 Q k` (the out clock and the returning clock at `q`) and `6120 Q k` (the returning
clock and the resting clock at `s`), have tick counts; with the rest tick `2π/(16/Q)`, the out
clock's reading `N_A(q) − N_A(p)`, the returning clock's `N_B(s) − N_B(q)` and the resting
clock's `N_C(s) − N_C(p)` are within `10 Q`, `11 Q` and `14 Q` of the proper times of `q − p`,
`s − q` and `s − p`, and the third exceeds the sum of the first two by at least
`1024 Q k − 35 Q`. -/
theorem torus_family_triangle_three_clocks {Q k : ℕ} (hk : 1 ≤ k) (hQ : 10 ^ 40 * k ^ 8 ≤ Q)
    (hL : L = 65536 * Q * k) {m : ℕ} (e : ThreeIdx L ≃ Fin (m + 1))
    {tAp tCp tAq tBq tBs tCs : ℝ}
    (hAp : |tAp - 1000 * (Q : ℝ) * k| ≤ 1000 * Q * k / (4600 * k))
    (hCp : |tCp - 1000 * (Q : ℝ) * k| ≤ 1000 * Q * k / (4600 * k))
    (hAq : |tAq - 3560 * (Q : ℝ) * k| ≤ 3560 * Q * k / (35000 * k))
    (hBq : |tBq - 3560 * (Q : ℝ) * k| ≤ 3560 * Q * k / (35000 * k))
    (hBs : |tBs - 6120 * (Q : ℝ) * k| ≤ 6120 * Q * k / (32500 * k))
    (hCs : |tCs - 6120 * (Q : ℝ) * k| ≤ 6120 * Q * k / (32500 * k)) {n : E} (hn : ‖n‖ = 1)
    {p q s : ℝ × E}
    (hpq : q - p = (2560 * (Q : ℝ) * k, (2560 * (Q : ℝ) * k) • ((3 / 5 : ℝ) • n)))
    (hqs : s - q = (2560 * (Q : ℝ) * k, (2560 * (Q : ℝ) * k) • (-((3 / 5 : ℝ) • n)))) :
    ∃ NAp NCp NAq NBq NBs NCs : ℕ,
      IsTickCount {x : HexaSigma m | x.1.1.1.1.1.2 ∈ readyArc 2}
          {x : HexaSigma m | x.1.1.1.1.1.2 ∈ displayArc} (threeClocksRun hk hQ hL e) tAp NAp
      ∧ IsTickCount {x : HexaSigma m | x.1.1.1.1.2 ∈ readyArc 2}
          {x : HexaSigma m | x.1.1.1.1.2 ∈ displayArc} (threeClocksRun hk hQ hL e) tCp NCp
      ∧ IsTickCount {x : HexaSigma m | x.1.1.1.2 ∈ readyArc 2}
          {x : HexaSigma m | x.1.1.1.2 ∈ displayArc} (threeClocksRun hk hQ hL e) tAq NAq
      ∧ IsTickCount {x : HexaSigma m | x.1.1.2 ∈ readyArc 2}
          {x : HexaSigma m | x.1.1.2 ∈ displayArc} (threeClocksRun hk hQ hL e) tBq NBq
      ∧ IsTickCount {x : HexaSigma m | x.1.2 ∈ readyArc 2}
          {x : HexaSigma m | x.1.2 ∈ displayArc} (threeClocksRun hk hQ hL e) tBs NBs
      ∧ IsTickCount {x : HexaSigma m | x.2 ∈ readyArc 2}
          {x : HexaSigma m | x.2 ∈ displayArc} (threeClocksRun hk hQ hL e) tCs NCs
      ∧ (|((NAq : ℝ) * (2 * Real.pi / (16 / (Q : ℝ))) - (NAp : ℝ) * (2 * Real.pi / (16 / (Q : ℝ))))
            - properTime (q - p)| ≤ (10 : ℝ) * Q)
      ∧ (|((NBs : ℝ) * (2 * Real.pi / (16 / (Q : ℝ))) - (NBq : ℝ) * (2 * Real.pi / (16 / (Q : ℝ))))
            - properTime (s - q)| ≤ (11 : ℝ) * Q)
      ∧ (|((NCs : ℝ) * (2 * Real.pi / (16 / (Q : ℝ))) - (NCp : ℝ) * (2 * Real.pi / (16 / (Q : ℝ))))
            - properTime (s - p)| ≤ (14 : ℝ) * Q)
      ∧ (1024 * (Q : ℝ) * k - 35 * Q
          ≤ ((NCs : ℝ) * (2 * Real.pi / (16 / (Q : ℝ)))
              - (NCp : ℝ) * (2 * Real.pi / (16 / (Q : ℝ))))
            - ((NAq : ℝ) * (2 * Real.pi / (16 / (Q : ℝ)))
              - (NAp : ℝ) * (2 * Real.pi / (16 / (Q : ℝ))))
            - ((NBs : ℝ) * (2 * Real.pi / (16 / (Q : ℝ)))
              - (NBq : ℝ) * (2 * Real.pi / (16 / (Q : ℝ))))) := by
  obtain ⟨b, hb⟩ := Nat.exists_eq_succ_of_ne_zero
    (Fintype.card_ne_zero (α := ((Fin 3 → ZMod L) × (Fin 2 × Fin 2)) × Fin 2))
  -- the six separate counts and the triangle's bounds
  obtain ⟨NAp, NCp, NAq, NBq, NBs, NCs, hNAp, hNCp, hNAq, hNBq, hNBs, hNCs, b1, b2, b3, b4⟩ :=
    torus_family_triangle_gates (a := b) (b := b) hk hQ hL (Fintype.equivFinOfCardEq hb)
      (Fintype.equivFinOfCardEq hb) hAp hCp hAq hBq hBs hCs hn hpq hqs
  unfold IsMeetCount at hNAp hNCp hNAq hNBq hNBs hNCs
  have hDev := deviceHamD_isHermitian (L := L) cliffordThree 2 (famMovMu k)
    (famMovMu k + 16 / (Q : ℝ))
  have hPmm := compositeH_isHermitian hDev hDev
  have h3 := compositeH_three_isHermitian hDev hDev hDev
  have hGmm : ∀ cv, (clocksGate L Q k cv).IsHermitian := fun cv =>
    gateOp_isHermitian _ _ _ (levelSwap_isHermitian _) (fun i j hij => by
      have h1 : i.1 ≠ j.1 := fun h => hij (by simp only [shiftedDeviceSiteD, h])
      simp [levelSwap, h1])
  have hψm := scaledTrainF_lift_zero (16 / (10 * (Q : ℝ)))
  -- each pointer in its own flow
  have keymm : ∀ (cv lo₁ lo₂ : Fin 3 → ℤ) (s : ℝ),
      (coincFlow (Fintype.equivFinOfCardEq hb) (Fintype.equivFinOfCardEq hb)
          (deviceHamD (L := L) (fun i : Fin 3 => pauli 0 ⊗ₖ pauli i)
            (pauli 2 ⊗ₖ (1 : Matrix (Fin 2) (Fin 2) ℂ)) 2 (famMovMu k)
            (famMovMu k + 16 / (Q : ℝ)))
          (deviceHamD (L := L) (fun i : Fin 3 => pauli 0 ⊗ₖ pauli i)
            (pauli 2 ⊗ₖ (1 : Matrix (Fin 2) (Fin 2) ℂ)) 2 (famMovMu k)
            (famMovMu k + 16 / (Q : ℝ))) 0
          (clocksGate L Q k cv) trainF_periodic (scaledTrainF_periodic (16 / (10 * (Q : ℝ))))
          contDiff_trainF (contDiff_scaledTrainF (16 / (10 * (Q : ℝ)))) s
          ((idxArenaEquiv (prodIdx (Fintype.equivFinOfCardEq hb) (Fintype.equivFinOfCardEq hb))
            (prodRay (Projectivization.mk ℂ _ (famLoDevice_ne_zero hk hQ hL lo₁))
              (Projectivization.mk ℂ _ (famLoDevice_ne_zero hk hQ hL lo₂))), arrivalFibre),
            ((((1 / 12 : ℝ) : CircleFibre)), (0 : AddCircle (1 : ℝ))))).2
        = pshift (freeShift hPmm (clocksGate L Q k cv)
            ((scaledTrainF_periodic (16 / (10 * (Q : ℝ)))).deriv_periodic.lift 0)
            (prodRay (Projectivization.mk ℂ _ (famLoDevice_ne_zero hk hQ hL lo₁))
              (Projectivization.mk ℂ _ (famLoDevice_ne_zero hk hQ hL lo₂))) s)
            ((((1 / 12 : ℝ) : CircleFibre)), (0 : AddCircle (1 : ℝ))) := fun cv lo₁ lo₂ s =>
    coincFlow_snd _ _ hDev hDev Matrix.isHermitian_zero (hGmm cv) trainF_periodic
      (scaledTrainF_periodic (16 / (10 * (Q : ℝ)))) contDiff_trainF
      (contDiff_scaledTrainF (16 / (10 * (Q : ℝ)))) s _ _ trainF_lift_zero hψm
  -- the six pointers of the one run
  have hrun := fun s => hexaRun_eq e h3
    (pairObs_isHermitian (μ := ChartIdx L) (pairEquiv31 (ChartIdx L) (ChartIdx L) (ChartIdx L))
      (hGmm ![-2400, 0, 0]))
    (pairObs_isHermitian (μ := ChartIdx L) (pairEquiv13 (ChartIdx L) (ChartIdx L) (ChartIdx L))
      (hGmm ![2400, 0, 0]))
    (G₃ := pairObs (pairEquiv21 (ChartIdx L) (ChartIdx L) (ChartIdx L))
        (clocksGate L Q k ![-17088, 0, 0]))
    (G₄ := pairObs (pairEquiv12 (ChartIdx L) (ChartIdx L) (ChartIdx L))
        (clocksGate L Q k ![17088, 0, 0]))
    (G₅ := pairObs (pairEquiv32 (ChartIdx L) (ChartIdx L) (ChartIdx L))
        (clocksGate L Q k ![14688, 0, 0]))
    (G₆ := pairObs (pairEquiv23 (ChartIdx L) (ChartIdx L) (ChartIdx L))
        (clocksGate L Q k ![-14688, 0, 0]))
    (scaledTrainF_periodic (16 / (10 * (Q : ℝ)))) (scaledTrainF_periodic (16 / (10 * (Q : ℝ))))
    (scaledTrainF_periodic (16 / (10 * (Q : ℝ)))) (scaledTrainF_periodic (16 / (10 * (Q : ℝ))))
    (scaledTrainF_periodic (16 / (10 * (Q : ℝ)))) (scaledTrainF_periodic (16 / (10 * (Q : ℝ))))
    (contDiff_scaledTrainF (16 / (10 * (Q : ℝ)))) (contDiff_scaledTrainF (16 / (10 * (Q : ℝ))))
    (contDiff_scaledTrainF (16 / (10 * (Q : ℝ)))) (contDiff_scaledTrainF (16 / (10 * (Q : ℝ))))
    (contDiff_scaledTrainF (16 / (10 * (Q : ℝ)))) (contDiff_scaledTrainF (16 / (10 * (Q : ℝ))))
    (prodRay (prodRay (Projectivization.mk ℂ _ (famLoDevice_ne_zero hk hQ hL (fastLo Q 0)))
        (Projectivization.mk ℂ _ (famLoDevice_ne_zero hk hQ hL (backLo Q))))
      (Projectivization.mk ℂ _ (famLoDevice_ne_zero hk hQ hL 0)))
    (θ := ((((1 / 12 : ℝ) : CircleFibre)), (0 : AddCircle (1 : ℝ))))
    (ψ := ((((1 / 12 : ℝ) : CircleFibre)), (0 : AddCircle (1 : ℝ))))
    (χ := ((((1 / 12 : ℝ) : CircleFibre)), (0 : AddCircle (1 : ℝ))))
    (ξ := ((((1 / 12 : ℝ) : CircleFibre)), (0 : AddCircle (1 : ℝ))))
    (ζ := ((((1 / 12 : ℝ) : CircleFibre)), (0 : AddCircle (1 : ℝ))))
    (η := ((((1 / 12 : ℝ) : CircleFibre)), (0 : AddCircle (1 : ℝ))))
    hψm hψm hψm hψm hψm hψm s
  refine ⟨NAp, NCp, NAq, NBq, NBs, NCs, ?_, ?_, ?_, ?_, ?_, ?_, b1, b2, b3, b4⟩
  · exact (isTickCount_pointer_congr (π := fun x : EchoSigma (b * (b + 1) + b) => x.2)
      (π' := fun x : HexaSigma m => x.1.1.1.1.1.2) (γ' := threeClocksRun hk hQ hL e)
      (fun s _ _ => (keymm ![-2400, 0, 0] 0 (fastLo Q 0) s).trans
        ((congrArg (fun y => pshift y ((((1 / 12 : ℝ) : CircleFibre)), (0 : AddCircle (1 : ℝ))))
          (freeShift_pair31 hDev hDev hDev
            ((scaledTrainF_periodic (16 / (10 * (Q : ℝ)))).deriv_periodic.lift 0)
            (Projectivization.mk ℂ _ (famLoDevice_ne_zero hk hQ hL (fastLo Q 0)))
            (Projectivization.mk ℂ _ (famLoDevice_ne_zero hk hQ hL (backLo Q)))
            (Projectivization.mk ℂ _ (famLoDevice_ne_zero hk hQ hL 0)) s
            (clocksGate L Q k ![-2400, 0, 0])).symm).trans
        (congrArg (fun x : HexaSigma m => x.1.1.1.1.1.2) (hrun s)).symm)) NAp).1 hNAp
  · exact (isTickCount_pointer_congr (π := fun x : EchoSigma (b * (b + 1) + b) => x.2)
      (π' := fun x : HexaSigma m => x.1.1.1.1.2) (γ' := threeClocksRun hk hQ hL e)
      (fun s _ _ => (keymm ![2400, 0, 0] (fastLo Q 0) 0 s).trans
        ((congrArg (fun y => pshift y ((((1 / 12 : ℝ) : CircleFibre)), (0 : AddCircle (1 : ℝ))))
          (freeShift_pair13 hDev hDev hDev
            ((scaledTrainF_periodic (16 / (10 * (Q : ℝ)))).deriv_periodic.lift 0)
            (Projectivization.mk ℂ _ (famLoDevice_ne_zero hk hQ hL (fastLo Q 0)))
            (Projectivization.mk ℂ _ (famLoDevice_ne_zero hk hQ hL (backLo Q)))
            (Projectivization.mk ℂ _ (famLoDevice_ne_zero hk hQ hL 0)) s
            (clocksGate L Q k ![2400, 0, 0])).symm).trans
        (congrArg (fun x : HexaSigma m => x.1.1.1.1.2) (hrun s)).symm)) NCp).1 hNCp
  · exact (isTickCount_pointer_congr (π := fun x : EchoSigma (b * (b + 1) + b) => x.2)
      (π' := fun x : HexaSigma m => x.1.1.1.2) (γ' := threeClocksRun hk hQ hL e)
      (fun s _ _ => (keymm ![-17088, 0, 0] (backLo Q) (fastLo Q 0) s).trans
        ((congrArg (fun y => pshift y ((((1 / 12 : ℝ) : CircleFibre)), (0 : AddCircle (1 : ℝ))))
          (freeShift_pair21 hDev hDev hDev
            ((scaledTrainF_periodic (16 / (10 * (Q : ℝ)))).deriv_periodic.lift 0)
            (Projectivization.mk ℂ _ (famLoDevice_ne_zero hk hQ hL (fastLo Q 0)))
            (Projectivization.mk ℂ _ (famLoDevice_ne_zero hk hQ hL (backLo Q)))
            (Projectivization.mk ℂ _ (famLoDevice_ne_zero hk hQ hL 0)) s
            (clocksGate L Q k ![-17088, 0, 0])).symm).trans
        (congrArg (fun x : HexaSigma m => x.1.1.1.2) (hrun s)).symm)) NAq).1 hNAq
  · exact (isTickCount_pointer_congr (π := fun x : EchoSigma (b * (b + 1) + b) => x.2)
      (π' := fun x : HexaSigma m => x.1.1.2) (γ' := threeClocksRun hk hQ hL e)
      (fun s _ _ => (keymm ![17088, 0, 0] (fastLo Q 0) (backLo Q) s).trans
        ((congrArg (fun y => pshift y ((((1 / 12 : ℝ) : CircleFibre)), (0 : AddCircle (1 : ℝ))))
          (freeShift_pair12 hDev hDev hDev
            ((scaledTrainF_periodic (16 / (10 * (Q : ℝ)))).deriv_periodic.lift 0)
            (Projectivization.mk ℂ _ (famLoDevice_ne_zero hk hQ hL (fastLo Q 0)))
            (Projectivization.mk ℂ _ (famLoDevice_ne_zero hk hQ hL (backLo Q)))
            (Projectivization.mk ℂ _ (famLoDevice_ne_zero hk hQ hL 0)) s
            (clocksGate L Q k ![17088, 0, 0])).symm).trans
        (congrArg (fun x : HexaSigma m => x.1.1.2) (hrun s)).symm)) NBq).1 hNBq
  · exact (isTickCount_pointer_congr (π := fun x : EchoSigma (b * (b + 1) + b) => x.2)
      (π' := fun x : HexaSigma m => x.1.2) (γ' := threeClocksRun hk hQ hL e)
      (fun s _ _ => (keymm ![14688, 0, 0] 0 (backLo Q) s).trans
        ((congrArg (fun y => pshift y ((((1 / 12 : ℝ) : CircleFibre)), (0 : AddCircle (1 : ℝ))))
          (freeShift_pair32 hDev hDev hDev
            ((scaledTrainF_periodic (16 / (10 * (Q : ℝ)))).deriv_periodic.lift 0)
            (Projectivization.mk ℂ _ (famLoDevice_ne_zero hk hQ hL (fastLo Q 0)))
            (Projectivization.mk ℂ _ (famLoDevice_ne_zero hk hQ hL (backLo Q)))
            (Projectivization.mk ℂ _ (famLoDevice_ne_zero hk hQ hL 0)) s
            (clocksGate L Q k ![14688, 0, 0])).symm).trans
        (congrArg (fun x : HexaSigma m => x.1.2) (hrun s)).symm)) NBs).1 hNBs
  · exact (isTickCount_pointer_congr (π := fun x : EchoSigma (b * (b + 1) + b) => x.2)
      (π' := fun x : HexaSigma m => x.2) (γ' := threeClocksRun hk hQ hL e)
      (fun s _ _ => (keymm ![-14688, 0, 0] (backLo Q) 0 s).trans
        ((congrArg (fun y => pshift y ((((1 / 12 : ℝ) : CircleFibre)), (0 : AddCircle (1 : ℝ))))
          (freeShift_pair23 hDev hDev hDev
            ((scaledTrainF_periodic (16 / (10 * (Q : ℝ)))).deriv_periodic.lift 0)
            (Projectivization.mk ℂ _ (famLoDevice_ne_zero hk hQ hL (fastLo Q 0)))
            (Projectivization.mk ℂ _ (famLoDevice_ne_zero hk hQ hL (backLo Q)))
            (Projectivization.mk ℂ _ (famLoDevice_ne_zero hk hQ hL 0)) s
            (clocksGate L Q k ![-14688, 0, 0])).symm).trans
        (congrArg (fun x : HexaSigma m => x.2) (hrun s)).symm)) NCs).1 hNCs

end Run

end CSD.RecordLayer
