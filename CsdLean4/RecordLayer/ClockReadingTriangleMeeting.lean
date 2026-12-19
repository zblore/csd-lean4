/-
Copyright (c) 2026 Zayn Blore. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zayn Blore
-/
module

public import CsdLean4.RecordLayer.ClockReadingTriangleOneRun
public import CsdLean4.RecordLayer.UnifiedTorusMeetingFamily

/-!
# The triangle of events with the two moving clocks meeting each other

**Category:** 7-SigmaLayer (the record layer; the geometry half of records→spacetime).
BACKLOG #446 (towards #298; the cone route, the meeting at `q` as a fact of the flow). No new
assumption: the arena is the four-pointer arena of #381 and each coupling has the form of UA-18.

In `torus_family_triangle_one_run` each moving clock is read at the arrival of a messenger, and
nothing in the flow compares the out clock with the returning clock. Here the two readings at
the event `q` are taken by gates between the two clocks themselves
(`RecordLayer/UnifiedTorusMeetingFamily.lean`): the out clock's pointer counts until the returning
clock is near it, and the returning clock's pointer counts until the out clock is near it. The
returning clock's later reading and the resting clock's are read at messengers' arrivals as
before.

* `MeetIdx`, `clocksGate`, `clocksPairRay`, `meetingRun` — the one run: the pair
  (returning, out) with the out clock read, the pair (out, returning) with the returning
  clock read, the pair (messenger, returning) and the pair (messenger, resting);
* ★★★ `torus_family_triangle_meeting` — **the four pointers of that one flow line have tick
  counts; the three readings are within `5 Q`, `10 Q`, `5 Q` of the proper times of the three
  sides, and the resting clock's reading exceeds the sum of the other two by at least
  `1024 Q k − 20 Q`.**

## Exact scope

* **The gate at `q` compares the two clocks' sites.** The out clock's count and the returning
  clock's first count stop when the two clocks' boxes are near each other. The start of the second
  clock of each pair is supplied, where the lattice's speeds put the meeting at `2560 Q k`.
* **Eight carriers; the two meeting pairs are two copies of the pair of clocks**, one for each
  pointer, and the returning clock's later reading is a third copy. Nothing couples one pair to
  another. The counts are those of the separate flows, by the identity of pointer angles of
  UD-317.
* **The events `p` and `s` are still marked by supplied starts and a messenger**; each count is
  read at its own flow time; flow times (UA-7); one speed along one axis and its reverse.

References: `specs/BACKLOG.md` #446, #444, #298; `specs/unified-record-spacetime-plan.md`
(UD-317, UD-330, UD-344); `RecordLayer/UnifiedTorusMeetingFamily.lean` (`torus_out_meets_back`,
`torus_back_meets_out`, `IsMeetCount`); `RecordLayer/ClockReadingTriangleOneRun.lean`
(`triangle_bounds_of_readings`, `triGate`, `stayGate`, `backPairRay`, `stayPairRay`);
`RecordLayer/UnifiedTorusOneArena.lean` (`fourCarrierFlow`, `fourCarrier_run`, `coincFlow_snd`,
`isTickCount_pointer_congr`); `specs/future-work.md`.
-/

@[expose] public section

noncomputable section

open CSD.CV CSD.LF4 Projectivization Matrix.UnitaryGroup MeasureTheory NormedSpace Set
open scoped Manifold ContDiff Matrix Matrix.Norms.L2Operator LinearAlgebra.Projectivization
open scoped Topology Kronecker RealInnerProductSpace

namespace CSD.RecordLayer

section Run

variable {L : ℕ} [NeZero L]

/-- The index of two moving clocks: two two-level devices. -/
abbrev MeetIdx (L : ℕ) : Type :=
  (((Fin 3 → ZMod L) × (Fin 2 × Fin 2)) × Fin 2) × (((Fin 3 → ZMod L) × (Fin 2 × Fin 2)) × Fin 2)

/-- The gate between two moving clocks, the second started at `Q k · cv`: "the two clocks are not
within `π/(20000 k)` on every axis", times the second clock's level swap. -/
def clocksGate (L : ℕ) [NeZero L] (Q k : ℕ) (cv : Fin 3 → ℤ) :
    Matrix (MeetIdx L) (MeetIdx L) ℂ :=
  gateOp (deviceSiteD (ι := Fin 3) (S := Fin 2 × Fin 2) (L := L))
    (shiftedDeviceSiteD (S := Fin 2 × Fin 2) (famMovSite L Q k cv))
    (fun k' k'' => ¬ torusNear L (fun _ => Real.pi / (20000 * k)) k' k'')
    (levelSwap ((Fin 3 → ZMod L) × (Fin 2 × Fin 2)))

/-- The start of two moving clocks with windows of momenta at `lo₁` and `lo₂`. -/
def clocksPairRay {Q k : ℕ} (hk : 1 ≤ k) (hQ : 10 ^ 40 * k ^ 8 ≤ Q) (hL : L = 65536 * Q * k)
    (lo₁ lo₂ : Fin 3 → ℤ) : GenArena (MeetIdx L) :=
  prodRay (Projectivization.mk ℂ _ (famLoDevice_ne_zero hk hQ hL lo₁))
    (Projectivization.mk ℂ _ (famLoDevice_ne_zero hk hQ hL lo₂))

/-- **The one run**: the pair (returning clock, out clock) with the out clock read, the pair
(out clock, returning clock) with the returning clock read, the pair (messenger, returning clock)
and the pair (messenger, resting clock); eight carriers in one composite with four gated pointers,
every pointer started at `(1/12, 0)`. -/
def meetingRun {Q k : ℕ} (hk : 1 ≤ k) (hQ : 10 ^ 40 * k ^ 8 ≤ Q) (hL : L = 65536 * Q * k)
    {n : ℕ} (e : (MeetIdx L × MeetIdx L) × (MovIdx L × ChartIdx L) ≃ Fin (n + 1)) (s : ℝ) :
    QuadSigma n :=
  fourCarrierFlow e
    (compositeH
      (deviceHamD (L := L) (fun i : Fin 3 => pauli 0 ⊗ₖ pauli i)
        (pauli 2 ⊗ₖ (1 : Matrix (Fin 2) (Fin 2) ℂ)) 2 (famMovMu k) (famMovMu k + 16 / (Q : ℝ)))
      (deviceHamD (L := L) (fun i : Fin 3 => pauli 0 ⊗ₖ pauli i)
        (pauli 2 ⊗ₖ (1 : Matrix (Fin 2) (Fin 2) ℂ)) 2 (famMovMu k) (famMovMu k + 16 / (Q : ℝ))))
    (compositeH
      (deviceHamD (L := L) (fun i : Fin 3 => pauli 0 ⊗ₖ pauli i)
        (pauli 2 ⊗ₖ (1 : Matrix (Fin 2) (Fin 2) ℂ)) 2 (famMovMu k) (famMovMu k + 16 / (Q : ℝ)))
      (deviceHamD (L := L) (fun i : Fin 3 => pauli 0 ⊗ₖ pauli i)
        (pauli 2 ⊗ₖ (1 : Matrix (Fin 2) (Fin 2) ℂ)) 2 (famMovMu k) (famMovMu k + 16 / (Q : ℝ))))
    (compositeH (latticeDiracHam (L := L) (fun i : Fin 3 => pauli 0 ⊗ₖ pauli i)
        (pauli 2 ⊗ₖ (1 : Matrix (Fin 2) (Fin 2) ℂ)) 2 (famMu k))
      (deviceHamD (L := L) (fun i : Fin 3 => pauli 0 ⊗ₖ pauli i)
        (pauli 2 ⊗ₖ (1 : Matrix (Fin 2) (Fin 2) ℂ)) 2 (famMovMu k) (famMovMu k + 16 / (Q : ℝ))))
    (compositeH (latticeDiracHam (L := L) (fun i : Fin 3 => pauli 0 ⊗ₖ pauli i)
      (pauli 2 ⊗ₖ (1 : Matrix (Fin 2) (Fin 2) ℂ)) 2 (famMu k)) (tickClockH (50 / (Q : ℝ))))
    (clocksGate L Q k ![-12288, 0, 0]) (clocksGate L Q k ![12288, 0, 0])
    (triGate L Q k ![12288, 20480, 0]) (stayGate L Q k)
    (scaledTrainF_periodic (16 / (10 * (Q : ℝ))))
    (scaledTrainF_periodic (16 / (10 * (Q : ℝ))))
    (scaledTrainF_periodic (16 / (10 * (Q : ℝ))))
    (scaledTrainF_periodic (50 / (8 * (Q : ℝ))))
    (contDiff_scaledTrainF (16 / (10 * (Q : ℝ))))
    (contDiff_scaledTrainF (16 / (10 * (Q : ℝ))))
    (contDiff_scaledTrainF (16 / (10 * (Q : ℝ))))
    (contDiff_scaledTrainF (50 / (8 * (Q : ℝ)))) s
    ((((idxArenaEquiv e (prodRay
            (prodRay (clocksPairRay hk hQ hL (backLo Q) (fastLo Q 0))
              (clocksPairRay hk hQ hL (fastLo Q 0) (backLo Q)))
            (prodRay (backPairRay hk hQ hL) (stayPairRay hk hQ hL))),
          ((((1 / 12 : ℝ) : CircleFibre)), (0 : AddCircle (1 : ℝ)))),
        ((((1 / 12 : ℝ) : CircleFibre)), (0 : AddCircle (1 : ℝ)))),
      ((((1 / 12 : ℝ) : CircleFibre)), (0 : AddCircle (1 : ℝ)))),
     ((((1 / 12 : ℝ) : CircleFibre)), (0 : AddCircle (1 : ℝ))))

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

set_option maxHeartbeats 1600000 in
/-- ★★★ **The triangle with the two moving clocks meeting each other.** The family `k ≥ 1`,
`L = 65536 Q k`, `Q ≥ 10⁴⁰ k⁸`, `T = 2560 Q k`, `n` a unit vector, events with
`q − p = (T, T • (3/5) n)` and `s − q = (T, −T • (3/5) n)`. In the one flow `meetingRun` the first
pointer (the out clock, gated by the returning clock) read about `T`, the second (the returning
clock, gated by the out clock) about `T`, the third (the returning clock, at a messenger) about
`2T` and the fourth (the resting clock) about `2T` have tick counts `N_A`, `N_B`, `N_B'`, `N_C`;
the readings `N_A · 2π/(16/Q)`, `(N_B' − N_B) · 2π/(16/Q)` and `N_C · 2π/(50/Q)` are within
`5 Q`, `10 Q` and `5 Q` of the proper times of `q − p`, `s − q` and `s − p`, and the third exceeds
the sum of the first two by at least `1024 Q k − 20 Q`. -/
theorem torus_family_triangle_meeting {Q k : ℕ} (hk : 1 ≤ k) (hQ : 10 ^ 40 * k ^ 8 ≤ Q)
    (hL : L = 65536 * Q * k) {m : ℕ}
    (e : (MeetIdx L × MeetIdx L) × (MovIdx L × ChartIdx L) ≃ Fin (m + 1)) {tA tB tB' tC : ℝ}
    (hA1 : 2560 * (Q : ℝ) * k - 2560 * Q * k / (64000 * k) ≤ tA)
    (hA2 : tA ≤ 2560 * (Q : ℝ) * k + 2560 * Q * k / (64000 * k))
    (hB1 : 2560 * (Q : ℝ) * k - 2560 * Q * k / (64000 * k) ≤ tB)
    (hB2 : tB ≤ 2560 * (Q : ℝ) * k + 2560 * Q * k / (64000 * k))
    (hB1' : 5120 * (Q : ℝ) * k - 5120 * Q * k / (64000 * k) ≤ tB')
    (hB2' : tB' ≤ 5120 * (Q : ℝ) * k + 5120 * Q * k / (64000 * k))
    (hC1 : 5120 * (Q : ℝ) * k - 5120 * Q * k / (46000 * k) ≤ tC)
    (hC2 : tC ≤ 5120 * (Q : ℝ) * k + 5120 * Q * k / (46000 * k)) {n : E} (hn : ‖n‖ = 1)
    {p q s : ℝ × E}
    (hpq : q - p = (2560 * (Q : ℝ) * k, (2560 * (Q : ℝ) * k) • ((3 / 5 : ℝ) • n)))
    (hqs : s - q = (2560 * (Q : ℝ) * k, (2560 * (Q : ℝ) * k) • (-((3 / 5 : ℝ) • n)))) :
    ∃ NA NB NB' NC : ℕ,
      IsTickCount {x : QuadSigma m | x.1.1.1.2 ∈ readyArc 2}
          {x : QuadSigma m | x.1.1.1.2 ∈ displayArc} (meetingRun hk hQ hL e) tA NA
      ∧ IsTickCount {x : QuadSigma m | x.1.1.2 ∈ readyArc 2}
          {x : QuadSigma m | x.1.1.2 ∈ displayArc} (meetingRun hk hQ hL e) tB NB
      ∧ IsTickCount {x : QuadSigma m | x.1.2 ∈ readyArc 2}
          {x : QuadSigma m | x.1.2 ∈ displayArc} (meetingRun hk hQ hL e) tB' NB'
      ∧ IsTickCount {x : QuadSigma m | x.2 ∈ readyArc 2}
          {x : QuadSigma m | x.2 ∈ displayArc} (meetingRun hk hQ hL e) tC NC
      ∧ (|(NA : ℝ) * (2 * Real.pi / (16 / (Q : ℝ))) - properTime (q - p)| ≤ (5 : ℝ) * Q)
      ∧ (|((NB' : ℝ) * (2 * Real.pi / (16 / (Q : ℝ))) - (NB : ℝ) * (2 * Real.pi / (16 / (Q : ℝ))))
            - properTime (s - q)| ≤ (10 : ℝ) * Q)
      ∧ (|(NC : ℝ) * (2 * Real.pi / (50 / (Q : ℝ))) - properTime (s - p)| ≤ (5 : ℝ) * Q)
      ∧ (1024 * (Q : ℝ) * k - 20 * Q
          ≤ (NC : ℝ) * (2 * Real.pi / (50 / (Q : ℝ)))
            - (NA : ℝ) * (2 * Real.pi / (16 / (Q : ℝ)))
            - ((NB' : ℝ) * (2 * Real.pi / (16 / (Q : ℝ)))
              - (NB : ℝ) * (2 * Real.pi / (16 / (Q : ℝ))))) := by
  have hk1 : (1 : ℝ) ≤ k := by exact_mod_cast hk
  have hk0 : (0 : ℝ) < k := by linarith
  have hQr : (10 : ℝ) ^ 40 * (k : ℝ) ^ 8 ≤ Q := by exact_mod_cast hQ
  have hQ0 : (0 : ℝ) < Q := lt_of_lt_of_le (by positivity) hQr
  obtain ⟨a, ha⟩ := Nat.exists_eq_succ_of_ne_zero
    (Fintype.card_ne_zero (α := (Fin 3 → ZMod L) × (Fin 2 × Fin 2)))
  obtain ⟨b, hb⟩ := Nat.exists_eq_succ_of_ne_zero
    (Fintype.card_ne_zero (α := ((Fin 3 → ZMod L) × (Fin 2 × Fin 2)) × Fin 2))
  -- the four separate results
  obtain ⟨NA, hNA, hbA⟩ := torus_back_meets_out (a := b) (b := b) hk hQ hL
    (Fintype.equivFinOfCardEq hb) (Fintype.equivFinOfCardEq hb) hA1 hA2
  obtain ⟨NB, hNB, hbB⟩ := torus_out_meets_back (a := b) (b := b) hk hQ hL
    (Fintype.equivFinOfCardEq hb) (Fintype.equivFinOfCardEq hb) hB1 hB2
  obtain ⟨NB', hNB', hbB'⟩ := torus_back_reading_far (a := a) (b := b) hk hQ hL
    (Fintype.equivFinOfCardEq ha) (Fintype.equivFinOfCardEq hb) hB1' hB2'
  obtain ⟨NC, hNC, hbC⟩ := torus_stay_reading (a := a) hk hQ hL
    (Fintype.equivFinOfCardEq ha) hC1 hC2
  unfold IsMeetCount at hNA hNB
  unfold IsBackCount at hNB'
  unfold IsStayCount at hNC
  have hD := latticeDiracHam_isHermitian (L := L) cliffordThree 2 (famMu k)
  have hC := tickClockH_isHermitian (50 / (Q : ℝ))
  have hDev := deviceHamD_isHermitian (L := L) cliffordThree 2 (famMovMu k)
    (famMovMu k + 16 / (Q : ℝ))
  have hPmm := compositeH_isHermitian hDev hDev
  have hPm := compositeH_isHermitian hD hDev
  have hP := compositeH_isHermitian hD hC
  have hGmm : ∀ cv, (clocksGate L Q k cv).IsHermitian := fun cv =>
    gateOp_isHermitian _ _ _ (levelSwap_isHermitian _) (fun i j hij => by
      have h1 : i.1 ≠ j.1 := fun h => hij (by simp only [shiftedDeviceSiteD, h])
      simp [levelSwap, h1])
  have hGm : ∀ cv, (triGate L Q k cv).IsHermitian := fun cv =>
    gateOp_isHermitian _ _ _ (levelSwap_isHermitian _) (fun i j hij => by
      have h1 : i.1 ≠ j.1 := fun h => hij (by simp only [shiftedDeviceSiteD, h])
      simp [levelSwap, h1])
  have hG : (stayGate L Q k).IsHermitian :=
    gateOp_isHermitian _ _ _ tickClockY_isHermitian (fun i j hij => absurd rfl hij)
  have hψm := scaledTrainF_lift_zero (16 / (10 * (Q : ℝ)))
  have hψ := scaledTrainF_lift_zero (50 / (8 * (Q : ℝ)))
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
  have keym : ∀ s,
      (coincFlow (Fintype.equivFinOfCardEq ha) (Fintype.equivFinOfCardEq hb)
          (latticeDiracHam (L := L) (fun i : Fin 3 => pauli 0 ⊗ₖ pauli i)
            (pauli 2 ⊗ₖ (1 : Matrix (Fin 2) (Fin 2) ℂ)) 2 (famMu k))
          (deviceHamD (L := L) (fun i : Fin 3 => pauli 0 ⊗ₖ pauli i)
            (pauli 2 ⊗ₖ (1 : Matrix (Fin 2) (Fin 2) ℂ)) 2 (famMovMu k)
            (famMovMu k + 16 / (Q : ℝ))) 0
          (triGate L Q k ![12288, 20480, 0]) trainF_periodic
          (scaledTrainF_periodic (16 / (10 * (Q : ℝ))))
          contDiff_trainF (contDiff_scaledTrainF (16 / (10 * (Q : ℝ)))) s
          ((idxArenaEquiv (prodIdx (Fintype.equivFinOfCardEq ha) (Fintype.equivFinOfCardEq hb))
            (backPairRay hk hQ hL), arrivalFibre),
            ((((1 / 12 : ℝ) : CircleFibre)), (0 : AddCircle (1 : ℝ))))).2
        = pshift (freeShift hPm (triGate L Q k ![12288, 20480, 0])
            ((scaledTrainF_periodic (16 / (10 * (Q : ℝ)))).deriv_periodic.lift 0)
            (backPairRay hk hQ hL) s)
            ((((1 / 12 : ℝ) : CircleFibre)), (0 : AddCircle (1 : ℝ))) := fun s =>
    coincFlow_snd _ _ hD hDev Matrix.isHermitian_zero (hGm _) trainF_periodic
      (scaledTrainF_periodic (16 / (10 * (Q : ℝ)))) contDiff_trainF
      (contDiff_scaledTrainF (16 / (10 * (Q : ℝ)))) s _ _ trainF_lift_zero hψm
  have key : ∀ s,
      (coincFlow (Fintype.equivFinOfCardEq ha) (Equiv.refl (Fin 2))
          (latticeDiracHam (L := L) (fun i : Fin 3 => pauli 0 ⊗ₖ pauli i)
            (pauli 2 ⊗ₖ (1 : Matrix (Fin 2) (Fin 2) ℂ)) 2 (famMu k))
          (tickClockH (50 / (Q : ℝ))) 0 (stayGate L Q k)
          trainF_periodic (scaledTrainF_periodic (50 / (8 * (Q : ℝ)))) contDiff_trainF
          (contDiff_scaledTrainF (50 / (8 * (Q : ℝ)))) s
          ((idxArenaEquiv (prodIdx (Fintype.equivFinOfCardEq ha) (Equiv.refl (Fin 2)))
            (stayPairRay hk hQ hL), arrivalFibre),
            ((((1 / 12 : ℝ) : CircleFibre)), (0 : AddCircle (1 : ℝ))))).2
        = pshift (freeShift hP (stayGate L Q k)
            ((scaledTrainF_periodic (50 / (8 * (Q : ℝ)))).deriv_periodic.lift 0)
            (stayPairRay hk hQ hL) s)
            ((((1 / 12 : ℝ) : CircleFibre)), (0 : AddCircle (1 : ℝ))) := fun s =>
    coincFlow_snd _ _ hD hC Matrix.isHermitian_zero hG trainF_periodic
      (scaledTrainF_periodic (50 / (8 * (Q : ℝ)))) contDiff_trainF
      (contDiff_scaledTrainF (50 / (8 * (Q : ℝ)))) s _ _ trainF_lift_zero hψ
  -- the four pointers of the one run
  have hrun := fun s => fourCarrier_run e hPmm hPmm hPm hP (hGmm ![-12288, 0, 0])
    (hGmm ![12288, 0, 0]) (G₃ := triGate L Q k ![12288, 20480, 0]) (G₄ := stayGate L Q k)
    (scaledTrainF_periodic (16 / (10 * (Q : ℝ)))) (scaledTrainF_periodic (16 / (10 * (Q : ℝ))))
    (scaledTrainF_periodic (16 / (10 * (Q : ℝ)))) (scaledTrainF_periodic (50 / (8 * (Q : ℝ))))
    (contDiff_scaledTrainF (16 / (10 * (Q : ℝ)))) (contDiff_scaledTrainF (16 / (10 * (Q : ℝ))))
    (contDiff_scaledTrainF (16 / (10 * (Q : ℝ)))) (contDiff_scaledTrainF (50 / (8 * (Q : ℝ))))
    (clocksPairRay hk hQ hL (backLo Q) (fastLo Q 0)) (clocksPairRay hk hQ hL (fastLo Q 0) (backLo Q))
    (backPairRay hk hQ hL) (stayPairRay hk hQ hL)
    (θ := ((((1 / 12 : ℝ) : CircleFibre)), (0 : AddCircle (1 : ℝ))))
    (ψ := ((((1 / 12 : ℝ) : CircleFibre)), (0 : AddCircle (1 : ℝ))))
    (χ := ((((1 / 12 : ℝ) : CircleFibre)), (0 : AddCircle (1 : ℝ))))
    (ξ := ((((1 / 12 : ℝ) : CircleFibre)), (0 : AddCircle (1 : ℝ)))) hψm hψm hψm hψ s
  obtain ⟨b1, b2, b3, b4⟩ := triangle_bounds_of_readings hQ0 hk0 hn hpq hqs hbA hbB hbB' hbC
  refine ⟨NA, NB, NB', NC, ?_, ?_, ?_, ?_, b1, b2, b3, b4⟩
  · exact (isTickCount_pointer_congr (π := fun x : EchoSigma (b * (b + 1) + b) => x.2)
      (π' := fun x : QuadSigma m => x.1.1.1.2) (γ' := meetingRun hk hQ hL e)
      (fun s _ _ => (keymm ![-12288, 0, 0] (backLo Q) (fastLo Q 0) s).trans
        (congrArg (fun x : QuadSigma m => x.1.1.1.2) (hrun s)).symm) NA).1 hNA
  · exact (isTickCount_pointer_congr (π := fun x : EchoSigma (b * (b + 1) + b) => x.2)
      (π' := fun x : QuadSigma m => x.1.1.2) (γ' := meetingRun hk hQ hL e)
      (fun s _ _ => (keymm ![12288, 0, 0] (fastLo Q 0) (backLo Q) s).trans
        (congrArg (fun x : QuadSigma m => x.1.1.2) (hrun s)).symm) NB).1 hNB
  · exact (isTickCount_pointer_congr (π := fun x : EchoSigma (a * (b + 1) + b) => x.2)
      (π' := fun x : QuadSigma m => x.1.2) (γ' := meetingRun hk hQ hL e)
      (fun s _ _ => (keym s).trans
        (congrArg (fun x : QuadSigma m => x.1.2) (hrun s)).symm) NB').1 hNB'
  · exact (isTickCount_pointer_congr (π := fun x : EchoSigma (a * (1 + 1) + 1) => x.2)
      (π' := fun x : QuadSigma m => x.2) (γ' := meetingRun hk hQ hL e)
      (fun s _ _ => (key s).trans
        (congrArg (fun x : QuadSigma m => x.2) (hrun s)).symm) NC).1 hNC

end Run

end CSD.RecordLayer
