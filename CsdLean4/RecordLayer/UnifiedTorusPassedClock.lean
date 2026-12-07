/-
Copyright (c) 2026 Zayn Blore. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zayn Blore
-/
module

public import CsdLean4.RecordLayer.UnifiedTorusTwoClocks

/-!
# A moving clock against the resting clock it passes

**Category:** 7-SigmaLayer (the record layer). BACKLOG #444, nineteenth brick: statement S2 of
[`specs/unified-m7-feasibility.md`](../../specs/unified-m7-feasibility.md) §5, obligations UO-17
and UO-29. No new assumption.

In UD-330 the moving clock is compared with a resting clock that its messenger's twin reaches
later, and the ratio `5/6` of the two arrival times is supplied. Here the resting clock is at
the site where the messenger meets the moving clock, `20480 Q` sites along the first axis. A
twin of the messenger reaches that resting clock at the same flow time, so the two clocks are
read at one place and one time, and no ratio of times is needed: the moving clock's reading
is `4/5` of the resting clock's.

* `meetSite`; ★★ `torus_meet_count` — **the resting clock at the meeting place**: its count
  times its tick is within `5 Q` of `5119 Q`;
* `meetGate`, `meetPairRay`, `passedClockRun` — the one run: the moving clock's pair, the pair
  of the resting clock at the meeting place, and the pairs of UD-321's observers `0` and `1`;
* ★★★ `torus_moving_clock_passes_resting` — **in that one flow line the moving clock's count
  times its rest tick is within `22 Q` of `4/5` of the count times the tick of the resting
  clock it passes**, which is about `4095 Q`.

## Exact scope

* **The place of the resting clock is supplied.** It is put where the lattice's speeds say
  the messenger meets the moving clock. That the two gates close at one event is not read
  from records: the two messengers are two carriers with one start.
* **The same counts, by an identity of pointer angles**, as in UD-317 and UD-330. The count
  of the resting clock at the meeting place is new, by the method of UD-321.
* **Each count is of its own `t_a`**, a little before the arrival; the bound `22 Q` holds
  both offsets. One speed, motion along the first axis; eight carriers, each on its own copy
  of the lattice index; the fibre where the four profiles vanish. UO-17 and UO-29 are not
  met.

References: `specs/future-work.md` (records to spacetime); `specs/BACKLOG.md` #444;
`specs/unified-record-spacetime-plan.md` (UA-12, UA-18, UO-17, UO-29, UD-317, UD-321, UD-329,
UD-330); `RecordLayer/UnifiedTorusChart.lean` (`torus_resting_counts`);
`RecordLayer/UnifiedTorusChartFast.lean` (`torus_fast_counts`, `flatTailD_fast_le`);
`RecordLayer/UnifiedTorusMovingClockInstance.lean` (`torus_moving_clock_instance`);
`RecordLayer/UnifiedTorusTwoClocks.lean` (`movGate`, `fastGate`, `movPairRay`, `fastPairRay`);
`RecordLayer/UnifiedTorusOneArena.lean` (`fourCarrierFlow`, `fourCarrier_run`).
-/

@[expose] public section

noncomputable section

open CSD.CV CSD.LF4 Projectivization Matrix.UnitaryGroup MeasureTheory NormedSpace Set
open scoped Manifold ContDiff Matrix Matrix.Norms.L2Operator LinearAlgebra.Projectivization
open scoped Topology Kronecker RealInnerProductSpace

namespace CSD.RecordLayer

section Meet

variable {L : ℕ} [NeZero L] {a : ℕ}

/-- The site where the messenger meets the moving clock: `20480 Q` along the first axis. -/
def meetSite (L Q : ℕ) : Fin 3 → ZMod L :=
  fun l => ((20480 * Q * (if l = 0 then 1 else 0) : ℕ) : ZMod L)

/-- ★★ **The resting clock at the meeting place.** The lattice, messenger, clock rate, gate,
profile and start of UD-321, with the clock at `meetSite`. At reading times within
`6144 Q/46000` of `5120 Q` its pointer has a tick count `N` with
`|N · 2π/(50/Q) − 5119 Q| ≤ 5 Q`. -/
theorem torus_meet_count {Q : ℕ} (hL : L = 65536 * Q) (hQ : 10 ^ 40 ≤ Q)
    (e₁ : (Fin 3 → ZMod L) × (Fin 2 × Fin 2) ≃ Fin (a + 1)) {t : ℝ}
    (ht1 : 5120 * (Q : ℝ) - 6144 * Q / 46000 ≤ t)
    (ht2 : t ≤ 5120 * (Q : ℝ) + 6144 * Q / 46000) :
    ∃ N : ℕ, IsTickCount {x : EchoSigma (a * (1 + 1) + 1) | x.2 ∈ readyArc 2}
        {x : EchoSigma (a * (1 + 1) + 1) | x.2 ∈ displayArc}
        (fun s => coincFlow e₁ (Equiv.refl (Fin 2))
          (latticeDiracHam (L := L) (fun i : Fin 3 => pauli 0 ⊗ₖ pauli i)
            (pauli 2 ⊗ₖ (1 : Matrix (Fin 2) (Fin 2) ℂ)) 2 fastMu)
          (tickClockH (50 / (Q : ℝ))) 0
          (gateOp (Prod.fst : (Fin 3 → ZMod L) × (Fin 2 × Fin 2) → Fin 3 → ZMod L)
            (fun _ : Fin 2 => meetSite L Q)
            (fun k k' => ¬ torusNear L (fun _ => Real.pi / 20000) k k') tickClockY)
          trainF_periodic (scaledTrainF_periodic (50 / (8 * (Q : ℝ)))) contDiff_trainF
          (contDiff_scaledTrainF (50 / (8 * (Q : ℝ)))) s
          ((idxArenaEquiv (prodIdx e₁ (Equiv.refl (Fin 2)))
            (prodRay (Projectivization.mk ℂ _ (fastPacket_ne_zero hQ hL 0))
              (Projectivization.mk ℂ tickClockVec tickClockVec_ne_zero)), arrivalFibre),
            ((((1 / 12 : ℝ) : CircleFibre)), (0 : AddCircle (1 : ℝ))))) t N
      ∧ |(N : ℝ) * (2 * Real.pi / (50 / (Q : ℝ))) - 5119 * Q| ≤ 5 * Q := by
  have hQr : (10 ^ 40 : ℝ) ≤ Q := by exact_mod_cast hQ
  have hQ0 : (0 : ℝ) < Q := by linarith [show (0 : ℝ) < 10 ^ 40 by positivity]
  have hLr : (L : ℝ) = 65536 * Q := by rw [hL, Nat.cast_mul]; norm_num
  have hπ := Real.pi_lt_d2
  have hπ1 := Real.pi_gt_d2
  have hπ0 := Real.pi_pos
  have hγ : Real.cos (Real.pi / 60000) < 1 := by
    have h1 := sq_div_four_le_one_sub_cos (δ := Real.pi / 60000)
      (by rw [abs_of_pos (by positivity)]; linarith)
    have h2 : 0 < (Real.pi / 60000) ^ 2 / 4 := by positivity
    linarith
  have hx0 : 0 < 2 * Real.pi / (L : ℝ) := by rw [hLr]; positivity
  have hxQ : 2 * Real.pi / (L : ℝ) * Q = Real.pi / 32768 := by
    rw [hLr]
    field_simp
    ring
  have hvm := abs_le.1 abs_groupVelD_mess_sub_le
  have hv0 : 0 < groupVelD 2 fastMu (fastMom 0) 0 := by linarith [hvm.1]
  have hvπ0 : (399 / 100 : ℝ) * Real.pi ≤ groupVelD 2 fastMu (fastMom 0) 0 * Real.pi :=
    mul_le_mul_of_nonneg_right (by linarith [hvm.1]) hπ0.le
  have hvπ1 : groupVelD 2 fastMu (fastMom 0) 0 * Real.pi ≤ (401 / 100 : ℝ) * Real.pi :=
    mul_le_mul_of_nonneg_right (by linarith [hvm.2]) hπ0.le
  -- the angular rate of the messenger's box on each axis, times `c Q`
  have hrate0 : ∀ c : ℝ, |2 * Real.pi / L * groupVelD 2 fastMu (fastMom 0) 0| * (c * Q)
      = groupVelD 2 fastMu (fastMom 0) 0 * Real.pi * (c / 32768) := fun c => by
    rw [abs_of_pos (mul_pos hx0 hv0)]
    calc 2 * Real.pi / L * groupVelD 2 fastMu (fastMom 0) 0 * (c * Q)
        = groupVelD 2 fastMu (fastMom 0) 0 * c * (2 * Real.pi / L * Q) := by ring
      _ = _ := by rw [hxQ]; ring
  have hrate : ∀ (i : Fin 3) (c : ℝ), i ≠ 0 →
      |2 * Real.pi / L * groupVelD 2 fastMu (fastMom 0) i| * (c * Q) = 0 := fun i c hi => by
    rw [groupVelD_fastMom_zero_of_ne _ _ hi]
    simp
  have hsite0 : (meetSite L Q 0).val = 20480 * Q := by
    have : meetSite L Q 0 = ((20480 * Q : ℕ) : ZMod L) := by simp [meetSite]
    rw [this]
    exact ZMod.val_natCast_of_lt (by omega)
  have harg0 : 2 * Real.pi * ((meetSite L Q 0).val : ℝ) / L = 5 * Real.pi / 8 := by
    rw [hsite0, hLr]
    push_cast
    field_simp
    ring
  have e1 : 5120 * (Q : ℝ) - (5120 * Q - 6144 * Q / 5900) = 6144 / 5900 * Q := by ring
  have e2 : 5120 * (Q : ℝ) - (5120 * Q - 6144 * Q / 46000) = 6144 / 46000 * Q := by ring
  have e3 : 5120 * (Q : ℝ) + 6144 * Q / 46000 - 5120 * Q = 6144 / 46000 * Q := by ring
  obtain ⟨N, hN⟩ := torus_resting_counts (O := Unit) e₁ cliffordThree chartSpinor_fixed
    star_chartSpinor_dotProduct (J := 2) (μ := fastMu) fastMu_pos
    (G₁ := fun _ => 0) (fun _ => Matrix.isHermitian_zero) trainF_periodic
    (scaledTrainF_periodic (50 / (8 * (Q : ℝ)))) contDiff_trainF
    (contDiff_scaledTrainF (50 / (8 * (Q : ℝ))))
    (fun _ => fastLo Q 0)
    (Nw := fun _ _ => 10 ^ 16) (fun _ _ => by positivity)
    (fun _ _ => by
      have : 10 ^ 16 < 10 ^ 40 := by norm_num
      omega)
    (fun _ => fastMom 0)
    (wk := fun _ _ => ((10 ^ 16 : ℕ) : ℝ) * (2 * Real.pi / L)) (fun _ _ => by positivity)
    (fun _ => abs_angleZD_window_le (fastLo Q 0) (fastMom 0) (fun l => by
      simp only [fastMom, fastLo]
      rw [hLr]
      push_cast
      field_simp
      ring) (10 ^ 16))
    (fun _ => fastPacket_ne_zero hQ hL 0)
    (θ := fun _ => arrivalFibre)
    (ψ := fun _ => ((((1 / 12 : ℝ) : CircleFibre)), (0 : AddCircle (1 : ℝ))))
    (fun _ => trainF_lift_zero) (fun _ => scaledTrainF_lift_zero _)
    (R := fun _ => 50 / (Q : ℝ)) (fun _ => by positivity)
    (fun _ => by rw [scaledTrainF_deriv_lift_zero]; ring)
    (fun _ => rep_coe_of_mem_Ioc ⟨by norm_num, by norm_num⟩)
    (fun _ => meetSite L Q)
    (w := fun _ _ => Real.pi / 20000) (δ := fun _ _ => Real.pi / 60000)
    (fun _ _ => by positivity) (fun _ _ => hγ) (fun _ _ => by linarith)
    (fun _ _ => by linarith)
    (ε := fun _ => 1 / 10 ^ 6)
    (ta := fun _ => 5120 * Q - 6144 * Q / 5900)
    (tb := fun _ => 5120 * Q - 6144 * Q / 46000)
    (tc := fun _ => 5120 * Q + 6144 * Q / 46000)
    (T := fun _ => 5120 * Q)
    (fun _ i => by
      by_cases hi : i = 0
      · subst hi
        have e : 2 * Real.pi * ((meetSite L Q 0).val : ℝ) / L
              - 2 * Real.pi / L * groupVelD 2 fastMu (fastMom 0) 0 * (5120 * Q)
            = (4 - groupVelD 2 fastMu (fastMom 0) 0) * (5 * Real.pi / 32) := by
          rw [harg0]
          calc 5 * Real.pi / 8 - 2 * Real.pi / L * groupVelD 2 fastMu (fastMom 0) 0 * (5120 * Q)
              = 5 * Real.pi / 8
                - groupVelD 2 fastMu (fastMom 0) 0 * 5120 * (2 * Real.pi / L * Q) := by ring
            _ = _ := by rw [hxQ]; ring
        rw [e, ← Real.cos_abs ((4 - groupVelD 2 fastMu (fastMom 0) 0) * (5 * Real.pi / 32))]
        refine Real.cos_lt_cos_of_nonneg_of_le_pi (abs_nonneg _) (by linarith) ?_
        rw [abs_mul, abs_of_pos (by positivity : (0 : ℝ) < 5 * Real.pi / 32)]
        have h4 : |4 - groupVelD 2 fastMu (fastMom 0) 0| ≤ 148 / 10 ^ 7 := by
          rw [abs_le]
          constructor <;> linarith [hvm.1, hvm.2]
        have h5 := mul_le_mul_of_nonneg_right h4
          (by positivity : (0 : ℝ) ≤ 5 * Real.pi / 32)
        linarith
      · have hval : (meetSite L Q i).val = 0 := by simp [meetSite, hi]
        rw [groupVelD_fastMom_zero_of_ne _ _ hi, hval]
        simpa using hγ)
    (fun _ => by positivity)
    (fun _ => flatTailD_fast_le hL hQ (by linarith))
    (fun _ => by linarith) (fun _ => by linarith)
    (fun _ => by linarith) (fun _ => by linarith)
    (i₀ := fun _ => 0)
    (fun _ => by
      rw [e1, hrate0]
      linarith)
    (fun _ => by
      rw [show (5120 : ℝ) * Q = 5120 * Q from rfl, hrate0]
      linarith)
    (fun _ i => by
      by_cases hi : i = 0
      · subst hi
        rw [e2, hrate0]
        linarith
      · rw [e2, hrate i _ hi]
        linarith)
    (fun _ i => by
      by_cases hi : i = 0
      · subst hi
        rw [e3, hrate0]
        linarith
      · rw [e3, hrate i _ hi]
        linarith)
    (fun _ => by
      have e : 50 / (Q : ℝ) / 4 * (1 / 10 ^ 6)
          * (5120 * Q + 6144 * Q / 46000 - (5120 * Q - 6144 * Q / 46000))
            = 50 / 4 * (1 / 10 ^ 6) * (2 * 6144 / 46000) := by
        field_simp
        ring
      rw [e]
      norm_num)
    (fun _ => by
      have e : 50 / (Q : ℝ) / 4 * (1 / 10 ^ 6) * (5120 * Q - 6144 * Q / 5900)
            = 50 / 4 * (1 / 10 ^ 6) * (5120 - 6144 / 5900) := by
        field_simp
      rw [e]
      norm_num)
    (fun _ => t) (fun _ => ht1) (fun _ => ht2)
  refine ⟨N (), (hN ()).1, ?_⟩
  have h := (hN ()).2
  have h7 : 7 * Real.pi / (50 / (Q : ℝ)) = 7 * (Real.pi * Q) / 50 := by
    field_simp
  rw [h7] at h
  have hπQ : Real.pi * (Q : ℝ) ≤ 3.15 * Q := mul_le_mul_of_nonneg_right hπ.le hQ0.le
  have hπQ0 : 0 ≤ Real.pi * (Q : ℝ) := by positivity
  have hbnd : 3 * Real.pi / 2 * (5120 * (Q : ℝ) - 6144 * Q / 46000
        - (5120 * Q - 6144 * Q / 5900)) + 7 * (Real.pi * Q) / 50 ≤ 19 / 4 * Q := by
    have e : 3 * Real.pi / 2 * (5120 * (Q : ℝ) - 6144 * Q / 46000
          - (5120 * Q - 6144 * Q / 5900)) + 7 * (Real.pi * Q) / 50
        = Real.pi * Q * (3 / 2 * 6144 * (1 / 5900 - 1 / 46000) + 7 / 50) := by ring
    rw [e]
    nlinarith
  have h2 := abs_le.1 (h.trans hbnd)
  rw [abs_le]
  constructor <;> linarith [h2.1, h2.2]

end Meet

section Run

variable {L : ℕ} [NeZero L]

/-- The gate of the resting clock at the meeting place. -/
def meetGate (L : ℕ) [NeZero L] (Q : ℕ) : Matrix (ChartIdx L) (ChartIdx L) ℂ :=
  gateOp (Prod.fst : (Fin 3 → ZMod L) × (Fin 2 × Fin 2) → Fin 3 → ZMod L)
    (fun _ : Fin 2 => meetSite L Q)
    (fun k k' => ¬ torusNear L (fun _ => Real.pi / 20000) k k') tickClockY

/-- **The one run**: the moving clock's pair, the pair of the resting clock at the meeting
place, and the pairs of the resting observers `0` and `1` of UD-321: eight carriers in one
composite, four pointers, every pointer started at `(1/12, 0)`. -/
def passedClockRun {Q : ℕ} (hQ : 10 ^ 40 ≤ Q) (hL : L = 65536 * Q) {n : ℕ}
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
    (movGate L Q) (meetGate L Q) (fastGate L Q 0) (fastGate L Q 1)
    (scaledTrainF_periodic (16 / (10 * (Q : ℝ))))
    (scaledTrainF_periodic (50 / (8 * (Q : ℝ))))
    (scaledTrainF_periodic (50 / (8 * (Q : ℝ))))
    (scaledTrainF_periodic (50 / (8 * (Q : ℝ))))
    (contDiff_scaledTrainF (16 / (10 * (Q : ℝ))))
    (contDiff_scaledTrainF (50 / (8 * (Q : ℝ))))
    (contDiff_scaledTrainF (50 / (8 * (Q : ℝ))))
    (contDiff_scaledTrainF (50 / (8 * (Q : ℝ)))) s
    ((((idxArenaEquiv e (prodRay (prodRay (movPairRay hQ hL) (fastPairRay hQ hL 0))
            (prodRay (fastPairRay hQ hL 0) (fastPairRay hQ hL 1))),
          ((((1 / 12 : ℝ) : CircleFibre)), (0 : AddCircle (1 : ℝ)))),
        ((((1 / 12 : ℝ) : CircleFibre)), (0 : AddCircle (1 : ℝ)))),
      ((((1 / 12 : ℝ) : CircleFibre)), (0 : AddCircle (1 : ℝ)))),
     ((((1 / 12 : ℝ) : CircleFibre)), (0 : AddCircle (1 : ℝ))))

set_option maxHeartbeats 1600000 in
/-- ★★★ **A moving clock against the resting clock it passes.** In one flow
(`passedClockRun`): the moving clock of UD-329 with its messenger, a resting clock at the
site where that messenger meets it with a messenger of its own, and the resting observers
`0`, `1` of UD-321. If the moving clock's pointer is read at a flow time `tm` within
`5120 Q/20000` of `5120 Q`, the passed clock's at `tp` within `6144 Q/46000` of `5120 Q`, and
the far clocks' at `tr j` within `6144 Q/46000` of `6144 Q`, the four pointers of that one flow
line have tick counts, and the moving clock's count times its rest tick `2π/(16/Q)` is
within `22 Q` of `4/5` of the passed clock's count times its tick `2π/(50/Q)`. -/
theorem torus_moving_clock_passes_resting {Q : ℕ} (hL : L = 65536 * Q) (hQ : 10 ^ 40 ≤ Q)
    {n : ℕ} (e : (MovIdx L × ChartIdx L) × (ChartIdx L × ChartIdx L) ≃ Fin (n + 1))
    {tm tp : ℝ} (htm1 : 5120 * (Q : ℝ) - 5120 * Q / 20000 ≤ tm)
    (htm2 : tm ≤ 5120 * (Q : ℝ) + 5120 * Q / 20000)
    (htp1 : 5120 * (Q : ℝ) - 6144 * Q / 46000 ≤ tp)
    (htp2 : tp ≤ 5120 * (Q : ℝ) + 6144 * Q / 46000) (tr : Fin 2 → ℝ)
    (htr1 : ∀ j, fastT Q - fastT Q / 46000 ≤ tr j)
    (htr2 : ∀ j, tr j ≤ fastT Q + fastT Q / 46000) :
    ∃ (Nm Np : ℕ) (Nr : Fin 2 → ℕ),
      IsTickCount {x : QuadSigma n | x.1.1.1.2 ∈ readyArc 2}
          {x : QuadSigma n | x.1.1.1.2 ∈ displayArc} (passedClockRun hQ hL e) tm Nm
        ∧ IsTickCount {x : QuadSigma n | x.1.1.2 ∈ readyArc 2}
          {x : QuadSigma n | x.1.1.2 ∈ displayArc} (passedClockRun hQ hL e) tp Np
        ∧ IsTickCount {x : QuadSigma n | x.1.2 ∈ readyArc 2}
          {x : QuadSigma n | x.1.2 ∈ displayArc} (passedClockRun hQ hL e) (tr 0) (Nr 0)
        ∧ IsTickCount {x : QuadSigma n | x.2 ∈ readyArc 2}
          {x : QuadSigma n | x.2 ∈ displayArc} (passedClockRun hQ hL e) (tr 1) (Nr 1)
        ∧ |(Nm : ℝ) * (2 * Real.pi / (16 / (Q : ℝ)))
            - 4 / 5 * ((Np : ℝ) * (2 * Real.pi / (50 / (Q : ℝ))))| ≤ 22 * Q := by
  have hQr : (10 ^ 40 : ℝ) ≤ Q := by exact_mod_cast hQ
  have hQ0 : (0 : ℝ) < Q := by linarith [show (0 : ℝ) < 10 ^ 40 by positivity]
  obtain ⟨a, ha⟩ := Nat.exists_eq_succ_of_ne_zero
    (Fintype.card_ne_zero (α := (Fin 3 → ZMod L) × (Fin 2 × Fin 2)))
  obtain ⟨b, hb⟩ := Nat.exists_eq_succ_of_ne_zero
    (Fintype.card_ne_zero (α := ((Fin 3 → ZMod L) × (Fin 2 × Fin 2)) × Fin 2))
  -- the separate results
  obtain ⟨Nm, hNm, hXm⟩ := torus_moving_clock_instance (a := a) (b := b) hL hQ
    (Fintype.equivFinOfCardEq ha) (Fintype.equivFinOfCardEq hb) htm1 htm2
  obtain ⟨Np, hNp, hXp⟩ := torus_meet_count (a := a) hL hQ (Fintype.equivFinOfCardEq ha)
    htp1 htp2
  obtain ⟨Nf, hNf⟩ := torus_fast_counts (a := a) hL hQ (Fintype.equivFinOfCardEq ha)
    (fun j : Fin 4 => tr ((![0, 1, 0, 0] : Fin 4 → Fin 2) j))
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
  have hGp : (meetGate L Q).IsHermitian :=
    gateOp_isHermitian _ _ _ tickClockY_isHermitian (fun i j hij => absurd rfl hij)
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
  have keyG : ∀ (G : Matrix (ChartIdx L) (ChartIdx L) ℂ) (_ : G.IsHermitian) (j : Fin 4) s,
      (coincFlow (Fintype.equivFinOfCardEq ha) (Equiv.refl (Fin 2))
          (latticeDiracHam (L := L) (fun i : Fin 3 => pauli 0 ⊗ₖ pauli i)
            (pauli 2 ⊗ₖ (1 : Matrix (Fin 2) (Fin 2) ℂ)) 2 fastMu)
          (tickClockH (50 / (Q : ℝ))) 0 G
          trainF_periodic (scaledTrainF_periodic (50 / (8 * (Q : ℝ)))) contDiff_trainF
          (contDiff_scaledTrainF (50 / (8 * (Q : ℝ)))) s
          ((idxArenaEquiv (prodIdx (Fintype.equivFinOfCardEq ha) (Equiv.refl (Fin 2)))
            (fastPairRay hQ hL j), arrivalFibre),
            ((((1 / 12 : ℝ) : CircleFibre)), (0 : AddCircle (1 : ℝ))))).2
        = pshift (freeShift hP G
            ((scaledTrainF_periodic (50 / (8 * (Q : ℝ)))).deriv_periodic.lift 0)
            (fastPairRay hQ hL j) s)
            ((((1 / 12 : ℝ) : CircleFibre)), (0 : AddCircle (1 : ℝ))) := fun G hGh j s =>
    coincFlow_snd _ _ hD hC Matrix.isHermitian_zero hGh trainF_periodic
      (scaledTrainF_periodic (50 / (8 * (Q : ℝ)))) contDiff_trainF
      (contDiff_scaledTrainF (50 / (8 * (Q : ℝ)))) s _ _ trainF_lift_zero hψ
  -- the four pointers of the one run
  have hrun := fun s => fourCarrier_run e hPm hP hP hP hGm hGp (G₃ := fastGate L Q 0)
    (G₄ := fastGate L Q 1)
    (scaledTrainF_periodic (16 / (10 * (Q : ℝ)))) (scaledTrainF_periodic (50 / (8 * (Q : ℝ))))
    (scaledTrainF_periodic (50 / (8 * (Q : ℝ)))) (scaledTrainF_periodic (50 / (8 * (Q : ℝ))))
    (contDiff_scaledTrainF (16 / (10 * (Q : ℝ)))) (contDiff_scaledTrainF (50 / (8 * (Q : ℝ))))
    (contDiff_scaledTrainF (50 / (8 * (Q : ℝ)))) (contDiff_scaledTrainF (50 / (8 * (Q : ℝ))))
    (movPairRay hQ hL) (fastPairRay hQ hL 0) (fastPairRay hQ hL 0) (fastPairRay hQ hL 1)
    (θ := ((((1 / 12 : ℝ) : CircleFibre)), (0 : AddCircle (1 : ℝ))))
    (ψ := ((((1 / 12 : ℝ) : CircleFibre)), (0 : AddCircle (1 : ℝ))))
    (χ := ((((1 / 12 : ℝ) : CircleFibre)), (0 : AddCircle (1 : ℝ))))
    (ξ := ((((1 / 12 : ℝ) : CircleFibre)), (0 : AddCircle (1 : ℝ)))) hψm hψ hψ hψ s
  refine ⟨Nm, Np, ![Nf 0, Nf 1], ?_, ?_, ?_, ?_, ?_⟩
  · exact (isTickCount_pointer_congr (π := fun x : EchoSigma (a * (b + 1) + b) => x.2)
      (π' := fun x : QuadSigma n => x.1.1.1.2) (γ' := passedClockRun hQ hL e)
      (fun s _ _ => (keym s).trans
        (congrArg (fun x : QuadSigma n => x.1.1.1.2) (hrun s)).symm) Nm).1 hNm
  · exact (isTickCount_pointer_congr (π := fun x : EchoSigma (a * (1 + 1) + 1) => x.2)
      (π' := fun x : QuadSigma n => x.1.1.2) (γ' := passedClockRun hQ hL e)
      (fun s _ _ => (keyG (meetGate L Q) hGp 0 s).trans
        (congrArg (fun x : QuadSigma n => x.1.1.2) (hrun s)).symm) Np).1 hNp
  · exact (isTickCount_pointer_congr (π := fun x : EchoSigma (a * (1 + 1) + 1) => x.2)
      (π' := fun x : QuadSigma n => x.1.2) (γ' := passedClockRun hQ hL e)
      (fun s _ _ => (keyG (fastGate L Q 0) (hG 0) 0 s).trans
        (congrArg (fun x : QuadSigma n => x.1.2) (hrun s)).symm) (Nf 0)).1 (hNf 0).1
  · exact (isTickCount_pointer_congr (π := fun x : EchoSigma (a * (1 + 1) + 1) => x.2)
      (π' := fun x : QuadSigma n => x.2) (γ' := passedClockRun hQ hL e)
      (fun s _ _ => (keyG (fastGate L Q 1) (hG 1) 1 s).trans
        (congrArg (fun x : QuadSigma n => x.2) (hrun s)).symm) (Nf 1)).1 (hNf 1).1
  · have h3 := abs_le.1 hXm
    have h2 := abs_le.1 hXp
    rw [abs_le]
    constructor <;> linarith [h2.1, h2.2, h3.1, h3.2]

end Run

end CSD.RecordLayer

end
