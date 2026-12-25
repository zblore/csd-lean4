/-
Copyright (c) 2026 Zayn Blore. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zayn Blore
-/
module

public import CsdLean4.RecordLayer.UnifiedRadarRun

/-!
# The wall family's five pointer histories, and the arithmetic of their counts

**TERM-SCOPE(Hamiltonian)** — this module uses the *restricted* sense of "Hamiltonian";
`specs/TERMS.md` records what is backed and what is not.

**Category:** 7-SigmaLayer (the record layer). BACKLOG #447, RS8: a brick for the far wall's
clock in the released arena. Assumption UA-18. Plan row UD-409 of
`specs/unified-record-spacetime-plan.md`; the route is `specs/future-work.md` §9.6.

`radar_family_lorentz` (#425) proves the Lorentz statement for the five pointers of the wall
run `wallRun`. Its proof builds five histories of two-carrier gate displacements and then reads
counts on that one arena. The displacements do not mention the arena. Here the five histories
of the family are a statement of their own, with what any five counts within the histories'
errors satisfy, so that another arena whose pointers follow the same displacements can use
them.

* ★★★ `radar_family_histories` — **for every `k ≥ 100` and every ring with `M + 1 = 2H` sites:
  the emission, return, two meeting and relay displacements of the wall family are gated and
  away histories at the family's gate times; and any five counts within the histories' errors
  satisfy both components of the Lorentz statement within `150 K/k`, and are each within
  `25 K/k` to `28 K/k` of the event's time on the clock that reads it.**

## Exact scope

* **The times in the comparison are the lattice's**: `πK` for the relay, `πK/v` for the meeting,
  `v` the band velocity. They are in the statement as numbers.
* **No run.** The statement is about real functions of the flow time and natural numbers; that
  a run's pointers follow the displacements is the user's to prove
  (`IsGatedHistory.exists_count`, `IsAwayHistory.exists_count`).
* The strengths exist and are not given by a formula. `1 + 1` dimensions.

References: `specs/BACKLOG.md` #447 (RS8), #425; `specs/unified-record-spacetime-plan.md`
(UA-18, §9.6); `RecordLayer/UnifiedRadarRun.lean` (`radar_family_lorentz`, `radar_error_le`,
`radar_error_pieces`, `gatedErr_div_le`); `RecordLayer/UnifiedWallObserver.lean`
(`wall_observer_radar_histories`); `RecordLayer/UnifiedWallMeeting.lean`
(`wall_meeting_history_moving`, `wall_meeting_history_rest`);
`RecordLayer/UnifiedWallRelay.lean` (`wall_relay_history`);
`RecordLayer/UnifiedRadarSkeleton.lean` (`IsGatedHistory`, `IsAwayHistory`,
`abs_div_sub_le_of_rate`); `RecordLayer/DiracTwoCharts.lean` (`radar_lorentz_error`);
`specs/future-work.md`.
-/

@[expose] public section

noncomputable section

open CSD.CV CSD.LF4 Projectivization Matrix.UnitaryGroup MeasureTheory NormedSpace Set
open scoped Manifold ContDiff Matrix Matrix.Norms.L2Operator LinearAlgebra.Projectivization
open scoped Topology Kronecker

namespace CSD.RecordLayer

set_option maxHeartbeats 3200000 in
/-- ★★★ **The wall family's five histories.** For every `k ≥ 100` and every ring with
`M + 1 = 2H` sites, `M ≥ 210000 N³`: with the light messenger's wall state, the clock at rest at
the far wall and the moving clock of `radar_family_lorentz`, there are strengths such that the
five two-carrier gate displacements (the messenger's two gates with the moving clock, the
moving clock's gate with the clock at rest, the messenger's gate with the clock at rest, and
the clock at rest's gate with the moving clock) are the histories of
`radar_lorentz_of_histories` at the family's gate times. Any five counts within the errors of
those histories plus a slack `σ ≤ 1` satisfy both components of the Lorentz statement for
`v = vRel 1 1 (1/2)` within `(150 + 5σ) K/k`, and: the emission count is at most
`(25 + σ) K/k`; the moving clock's meeting count is within `(28 + σ) K/k` of
`√(1 − v²) · πK/v`; the relay count within `(25 + σ) K/k` of `πK`; the rest clock's meeting
count within `(27 + σ) K/k` of `πK/v`. The margins are exported: the reading windows end by
`8K`, the histories' errors are at most `1/100`, each displacement moves by at most `1/100`
while its gate is closed, and the return pointer's offset is between `−1/50` and `7/120`. -/
theorem radar_family_histories {k : ℕ} (hk : 100 ≤ k) {M H : ℕ}
    (hM : 210000 * wallN k ^ 2 * wallN k ≤ M) (hH : M + 1 = 2 * H) :
    ∃ (hψ : oddWall (L := M + 1) 1 (wallMu k) (ringLen (1200 * wallN k * wallN k))
          (Finset.Ico (600 * (wallN k : ℤ) * wallN k) (600 * (wallN k : ℤ) * wallN k + wallN k))
          (flatAmpN (wallN k)) (radarRateB k * radarTau k M / radarRateA k) ≠ 0)
      (gA gB : ℝ)
      (hΨA : devicePacket (L := M + 1) (ringHop (1200 * wallN k * wallN k) M) 1
        (1 + wallGap k) (wallWindow (wallN k) ∪ negWin (wallWindow (wallN k)))
        (oddExt (wallWindow (wallN k)) (flatAmpN (wallN k)))
        (-(Real.pi / (2 * ringRate (1200 * wallN k * wallN k) M 0 (wallGap k)))) ≠ 0)
      (hΨB : devicePacket (L := M + 1) (ringHop (1200 * wallN k * wallN k) M) 1
        (1 + wallGap k) (flatWindow (wallN k) (wallN k) ∪ negWin (flatWindow (wallN k) (wallN k)))
        (oddExt (flatWindow (wallN k) (wallN k)) (flatAmpN (wallN k)))
        (-(Real.pi / (2 * ringRate (1200 * wallN k * wallN k) M (1 / 2) (wallGap k)))) ≠ 0),
      0 < gA ∧ 0 < gB
      ∧ IsGatedHistory
          (coincShift (diracHam_isHermitian (L := M + 1) (ringHop (1200 * wallN k * wallN k) M)
              (wallMu k))
            (deviceHam_isHermitian (L := M + 1) (ringHop (1200 * wallN k * wallN k) M) 1 (1 +
                wallGap k))
            (gateOp (Prod.fst : ZMod (M + 1) × Fin 2 → ZMod (M + 1))
              (fun x : (ZMod (M + 1) × Fin 2) × Fin 2 => x.1.1) (wallNear (M + 1) (3 * wallDelta k))
              (levelSwap (ZMod (M + 1) × Fin 2))) (-gB) (chainRay _ hψ) (deviceRay _ hΨB))
          (ringRate (1200 * wallN k * wallN k) M (1 / 2) (wallGap k))
          (1 / (24 * (k : ℝ)) + 2 * gB * (1 / (500 * (k : ℝ))) * famTE k) (2 * gB)
          (famTE k) (famTb k) (famT3 k)
      ∧ IsAwayHistory
          (coincShift (diracHam_isHermitian (L := M + 1) (ringHop (1200 * wallN k * wallN k) M)
              (wallMu k))
            (deviceHam_isHermitian (L := M + 1) (ringHop (1200 * wallN k * wallN k) M) 1 (1 +
                wallGap k))
            (gateOp (Prod.fst : ZMod (M + 1) × Fin 2 → ZMod (M + 1))
              (fun x : (ZMod (M + 1) × Fin 2) × Fin 2 => x.1.1) (fun k' k'' => ¬ wallNear (M + 1)
                  (3 * wallDelta k) k' k'')
              (levelSwap (ZMod (M + 1) × Fin 2))) (-gB) (chainRay _ hψ) (deviceRay _ hΨB))
          (ringRate (1200 * wallN k * wallN k) M (1 / 2) (wallGap k))
          (coincShift (diracHam_isHermitian (L := M + 1) (ringHop (1200 * wallN k * wallN k) M)
              (wallMu k))
            (deviceHam_isHermitian (L := M + 1) (ringHop (1200 * wallN k * wallN k) M) 1 (1 +
                wallGap k))
            (gateOp (Prod.fst : ZMod (M + 1) × Fin 2 → ZMod (M + 1))
              (fun x : (ZMod (M + 1) × Fin 2) × Fin 2 => x.1.1) (wallNear (M + 1) (3 * wallDelta k))
              (levelSwap (ZMod (M + 1) × Fin 2))) (-gB) (chainRay _ hψ) (deviceRay _ hΨB) (famTb k))
          (2 * gB) (2 * gB * (1 / (500 * (k : ℝ))) * famTE k)
          (1 / (24 * (k : ℝ)) + 2 * gB * (1 / (500 * (k : ℝ))) * (famT3 k - famTb k))
          (famTE k) (famTb k) (famT3 k) (famT4 k) (famT5 k)
      ∧ IsGatedHistory
          (coincShift (deviceHam_isHermitian (L := M + 1) (ringHop (1200 * wallN k * wallN k) M)
              1 (1 + wallGap k))
            (deviceHam_isHermitian (L := M + 1) (ringHop (1200 * wallN k * wallN k) M) 1 (1 +
                wallGap k))
            (gateOp (fun x : (ZMod (M + 1) × Fin 2) × Fin 2 => x.1.1)
              (fun x : (ZMod (M + 1) × Fin 2) × Fin 2 => x.1.1) (fun k' k'' => ¬ wallNear (M + 1)
                  (3 * wallDelta k) k' k'')
              (levelSwap (ZMod (M + 1) × Fin 2))) (-gB)
            (deviceRay (deviceShift (H : ZMod (M + 1)) _) (deviceShift_ne_zero (H : ZMod (M + 1))
                hΨA)) (deviceRay _ hΨB))
          (ringRate (1200 * wallN k * wallN k) M (1 / 2) (wallGap k))
          (1 / (24 * (k : ℝ)) + 2 * gB * (1 / (500 * (k : ℝ))) * famTM k M) (2 * gB)
          (famTM k M) (famTbM k M) (famTcM k M)
      ∧ IsGatedHistory
          (coincShift (diracHam_isHermitian (L := M + 1) (ringHop (1200 * wallN k * wallN k) M)
              (wallMu k))
            (deviceHam_isHermitian (L := M + 1) (ringHop (1200 * wallN k * wallN k) M) 1 (1 +
                wallGap k))
            (gateOp (Prod.fst : ZMod (M + 1) × Fin 2 → ZMod (M + 1))
              (fun x : (ZMod (M + 1) × Fin 2) × Fin 2 => x.1.1) (fun k' k'' => ¬ wallNear (M + 1)
                  (3 * wallDelta k) k' k'')
              (levelSwap (ZMod (M + 1) × Fin 2))) (-gA) (chainRay _ hψ)
            (deviceRay (deviceShift (H : ZMod (M + 1)) _) (deviceShift_ne_zero (H : ZMod (M + 1))
                hΨA)))
          (ringRate (1200 * wallN k * wallN k) M 0 (wallGap k))
          (1 / (24 * (k : ℝ)) + 2 * gA * (1 / (500 * (k : ℝ))) * famTR k M) (2 * gA)
          (famTR k M) (famTbR k M) (famTcR k M)
      ∧ IsGatedHistory
          (coincShift (deviceHam_isHermitian (L := M + 1) (ringHop (1200 * wallN k * wallN k) M)
              1 (1 + wallGap k))
            (deviceHam_isHermitian (L := M + 1) (ringHop (1200 * wallN k * wallN k) M) 1 (1 +
                wallGap k))
            (gateOp (fun x : (ZMod (M + 1) × Fin 2) × Fin 2 => x.1.1)
              (fun x : (ZMod (M + 1) × Fin 2) × Fin 2 => x.1.1) (fun k' k'' => ¬ wallNear (M + 1)
                  (3 * wallDelta k) k'' k')
              (levelSwap (ZMod (M + 1) × Fin 2))) (-gA)
            (deviceRay _ hΨB) (deviceRay (deviceShift (H : ZMod (M + 1)) _) (deviceShift_ne_zero
                (H : ZMod (M + 1)) hΨA)))
          (ringRate (1200 * wallN k * wallN k) M 0 (wallGap k))
          (1 / (24 * (k : ℝ)) + 2 * gA * (1 / (500 * (k : ℝ))) * famTM k M) (2 * gA)
          (famTM k M) (famTbM k M) (famTcM k M)
      ∧ famT5 k ≤ 8 * wallK k ∧ famTcM k M ≤ 8 * wallK k ∧ famTcR k M ≤ 8 * wallK k
      ∧ 1 / (24 * (k : ℝ)) + 2 * gB * (1 / (500 * (k : ℝ))) * famTE k ≤ 1 / 100
      ∧ 1 / (24 * (k : ℝ)) + 2 * gB * (1 / (500 * (k : ℝ))) * (famT3 k - famTb k) ≤ 1 / 100
      ∧ -(1 / 50) ≤ coincShift (diracHam_isHermitian (L := M + 1) (ringHop (1200 * wallN k *
          wallN k) M) (wallMu k))
            (deviceHam_isHermitian (L := M + 1) (ringHop (1200 * wallN k * wallN k) M) 1 (1 +
                wallGap k))
            (gateOp (Prod.fst : ZMod (M + 1) × Fin 2 → ZMod (M + 1))
              (fun x : (ZMod (M + 1) × Fin 2) × Fin 2 => x.1.1) (wallNear (M + 1) (3 * wallDelta k))
              (levelSwap (ZMod (M + 1) × Fin 2))) (-gB) (chainRay _ hψ) (deviceRay _ hΨB) (famTb k)
      ∧ coincShift (diracHam_isHermitian (L := M + 1) (ringHop (1200 * wallN k * wallN k) M)
          (wallMu k))
            (deviceHam_isHermitian (L := M + 1) (ringHop (1200 * wallN k * wallN k) M) 1 (1 +
                wallGap k))
            (gateOp (Prod.fst : ZMod (M + 1) × Fin 2 → ZMod (M + 1))
              (fun x : (ZMod (M + 1) × Fin 2) × Fin 2 => x.1.1) (wallNear (M + 1) (3 * wallDelta k))
              (levelSwap (ZMod (M + 1) × Fin 2))) (-gB) (chainRay _ hψ) (deviceRay _ hΨB) (famTb
                  k) ≤ 7 / 120
      ∧ 1 / (24 * (k : ℝ)) + 2 * gB * (1 / (500 * (k : ℝ))) * famTM k M ≤ 1 / 100
      ∧ 1 / (24 * (k : ℝ)) + 2 * gA * (1 / (500 * (k : ℝ))) * famTR k M ≤ 1 / 100
      ∧ 1 / (24 * (k : ℝ)) + 2 * gA * (1 / (500 * (k : ℝ))) * famTM k M ≤ 1 / 100
      ∧ (∀ s t, famTb k ≤ s → s ≤ t → t ≤ famT3 k →
          |coincShift (diracHam_isHermitian (L := M + 1) (ringHop (1200 * wallN k * wallN k) M)
              (wallMu k))
            (deviceHam_isHermitian (L := M + 1) (ringHop (1200 * wallN k * wallN k) M) 1 (1 +
                wallGap k))
            (gateOp (Prod.fst : ZMod (M + 1) × Fin 2 → ZMod (M + 1))
              (fun x : (ZMod (M + 1) × Fin 2) × Fin 2 => x.1.1) (wallNear (M + 1) (3 * wallDelta k))
              (levelSwap (ZMod (M + 1) × Fin 2))) (-gB) (chainRay _ hψ) (deviceRay _ hΨB) t
            - coincShift (diracHam_isHermitian (L := M + 1) (ringHop (1200 * wallN k * wallN k)
                M) (wallMu k))
            (deviceHam_isHermitian (L := M + 1) (ringHop (1200 * wallN k * wallN k) M) 1 (1 +
                wallGap k))
            (gateOp (Prod.fst : ZMod (M + 1) × Fin 2 → ZMod (M + 1))
              (fun x : (ZMod (M + 1) × Fin 2) × Fin 2 => x.1.1) (wallNear (M + 1) (3 * wallDelta k))
              (levelSwap (ZMod (M + 1) × Fin 2))) (-gB) (chainRay _ hψ) (deviceRay _ hΨB) s| ≤ 1
                  / 100)
      ∧ (∀ s t, famT4 k ≤ s → s ≤ t → t ≤ famT5 k →
          |coincShift (diracHam_isHermitian (L := M + 1) (ringHop (1200 * wallN k * wallN k) M)
              (wallMu k))
            (deviceHam_isHermitian (L := M + 1) (ringHop (1200 * wallN k * wallN k) M) 1 (1 +
                wallGap k))
            (gateOp (Prod.fst : ZMod (M + 1) × Fin 2 → ZMod (M + 1))
              (fun x : (ZMod (M + 1) × Fin 2) × Fin 2 => x.1.1) (fun k' k'' => ¬ wallNear (M + 1)
                  (3 * wallDelta k) k' k'')
              (levelSwap (ZMod (M + 1) × Fin 2))) (-gB) (chainRay _ hψ) (deviceRay _ hΨB) t
            - coincShift (diracHam_isHermitian (L := M + 1) (ringHop (1200 * wallN k * wallN k)
                M) (wallMu k))
            (deviceHam_isHermitian (L := M + 1) (ringHop (1200 * wallN k * wallN k) M) 1 (1 +
                wallGap k))
            (gateOp (Prod.fst : ZMod (M + 1) × Fin 2 → ZMod (M + 1))
              (fun x : (ZMod (M + 1) × Fin 2) × Fin 2 => x.1.1) (fun k' k'' => ¬ wallNear (M + 1)
                  (3 * wallDelta k) k' k'')
              (levelSwap (ZMod (M + 1) × Fin 2))) (-gB) (chainRay _ hψ) (deviceRay _ hΨB) s| ≤ 1
                  / 100)
      ∧ (∀ s t, famTbM k M ≤ s → s ≤ t → t ≤ famTcM k M →
          |coincShift (deviceHam_isHermitian (L := M + 1) (ringHop (1200 * wallN k * wallN k) M)
              1 (1 + wallGap k))
            (deviceHam_isHermitian (L := M + 1) (ringHop (1200 * wallN k * wallN k) M) 1 (1 +
                wallGap k))
            (gateOp (fun x : (ZMod (M + 1) × Fin 2) × Fin 2 => x.1.1)
              (fun x : (ZMod (M + 1) × Fin 2) × Fin 2 => x.1.1) (fun k' k'' => ¬ wallNear (M + 1)
                  (3 * wallDelta k) k' k'')
              (levelSwap (ZMod (M + 1) × Fin 2))) (-gB)
            (deviceRay (deviceShift (H : ZMod (M + 1)) _) (deviceShift_ne_zero (H : ZMod (M + 1))
                hΨA)) (deviceRay _ hΨB) t
            - coincShift (deviceHam_isHermitian (L := M + 1) (ringHop (1200 * wallN k * wallN k)
                M) 1 (1 + wallGap k))
            (deviceHam_isHermitian (L := M + 1) (ringHop (1200 * wallN k * wallN k) M) 1 (1 +
                wallGap k))
            (gateOp (fun x : (ZMod (M + 1) × Fin 2) × Fin 2 => x.1.1)
              (fun x : (ZMod (M + 1) × Fin 2) × Fin 2 => x.1.1) (fun k' k'' => ¬ wallNear (M + 1)
                  (3 * wallDelta k) k' k'')
              (levelSwap (ZMod (M + 1) × Fin 2))) (-gB)
            (deviceRay (deviceShift (H : ZMod (M + 1)) _) (deviceShift_ne_zero (H : ZMod (M + 1))
                hΨA)) (deviceRay _ hΨB) s| ≤ 1 / 100)
      ∧ (∀ s t, famTbR k M ≤ s → s ≤ t → t ≤ famTcR k M →
          |coincShift (diracHam_isHermitian (L := M + 1) (ringHop (1200 * wallN k * wallN k) M)
              (wallMu k))
            (deviceHam_isHermitian (L := M + 1) (ringHop (1200 * wallN k * wallN k) M) 1 (1 +
                wallGap k))
            (gateOp (Prod.fst : ZMod (M + 1) × Fin 2 → ZMod (M + 1))
              (fun x : (ZMod (M + 1) × Fin 2) × Fin 2 => x.1.1) (fun k' k'' => ¬ wallNear (M + 1)
                  (3 * wallDelta k) k' k'')
              (levelSwap (ZMod (M + 1) × Fin 2))) (-gA) (chainRay _ hψ)
            (deviceRay (deviceShift (H : ZMod (M + 1)) _) (deviceShift_ne_zero (H : ZMod (M + 1))
                hΨA)) t
            - coincShift (diracHam_isHermitian (L := M + 1) (ringHop (1200 * wallN k * wallN k)
                M) (wallMu k))
            (deviceHam_isHermitian (L := M + 1) (ringHop (1200 * wallN k * wallN k) M) 1 (1 +
                wallGap k))
            (gateOp (Prod.fst : ZMod (M + 1) × Fin 2 → ZMod (M + 1))
              (fun x : (ZMod (M + 1) × Fin 2) × Fin 2 => x.1.1) (fun k' k'' => ¬ wallNear (M + 1)
                  (3 * wallDelta k) k' k'')
              (levelSwap (ZMod (M + 1) × Fin 2))) (-gA) (chainRay _ hψ)
            (deviceRay (deviceShift (H : ZMod (M + 1)) _) (deviceShift_ne_zero (H : ZMod (M + 1))
                hΨA)) s| ≤ 1 / 100)
      ∧ (∀ s t, famTbM k M ≤ s → s ≤ t → t ≤ famTcM k M →
          |coincShift (deviceHam_isHermitian (L := M + 1) (ringHop (1200 * wallN k * wallN k) M)
              1 (1 + wallGap k))
            (deviceHam_isHermitian (L := M + 1) (ringHop (1200 * wallN k * wallN k) M) 1 (1 +
                wallGap k))
            (gateOp (fun x : (ZMod (M + 1) × Fin 2) × Fin 2 => x.1.1)
              (fun x : (ZMod (M + 1) × Fin 2) × Fin 2 => x.1.1) (fun k' k'' => ¬ wallNear (M + 1)
                  (3 * wallDelta k) k'' k')
              (levelSwap (ZMod (M + 1) × Fin 2))) (-gA)
            (deviceRay _ hΨB) (deviceRay (deviceShift (H : ZMod (M + 1)) _) (deviceShift_ne_zero
                (H : ZMod (M + 1)) hΨA)) t
            - coincShift (deviceHam_isHermitian (L := M + 1) (ringHop (1200 * wallN k * wallN k)
                M) 1 (1 + wallGap k))
            (deviceHam_isHermitian (L := M + 1) (ringHop (1200 * wallN k * wallN k) M) 1 (1 +
                wallGap k))
            (gateOp (fun x : (ZMod (M + 1) × Fin 2) × Fin 2 => x.1.1)
              (fun x : (ZMod (M + 1) × Fin 2) × Fin 2 => x.1.1) (fun k' k'' => ¬ wallNear (M + 1)
                  (3 * wallDelta k) k'' k')
              (levelSwap (ZMod (M + 1) × Fin 2))) (-gA)
            (deviceRay _ hΨB) (deviceRay (deviceShift (H : ZMod (M + 1)) _) (deviceShift_ne_zero
                (H : ZMod (M + 1)) hΨA)) s| ≤ 1 / 100)
      ∧ ∀ σ : ℝ, 0 ≤ σ → σ ≤ 1 → ∀ Ne Nr Nμ Nρ Nm : ℕ,
          |(Ne : ℝ) * (2 * Real.pi) - ringRate (1200 * wallN k * wallN k) M (1 / 2) (wallGap k) *
              famTE k|
              ≤ gatedErr (2 * gB) (famTE k) (famTb k) + σ →
          |(Nr : ℝ) * (2 * Real.pi) - ringRate (1200 * wallN k * wallN k) M (1 / 2) (wallGap k) *
              (famT3 k - famTb k)|
              ≤ awayErr (2 * gB) (famTE k) (famTb k) (famT3 k) (famT4 k) + σ →
          |(Nμ : ℝ) * (2 * Real.pi) - ringRate (1200 * wallN k * wallN k) M (1 / 2) (wallGap k) *
              famTM k M|
              ≤ gatedErr (2 * gB) (famTM k M) (famTbM k M) + σ →
          |(Nρ : ℝ) * (2 * Real.pi) - ringRate (1200 * wallN k * wallN k) M 0 (wallGap k) * famTR
              k M|
              ≤ gatedErr (2 * gA) (famTR k M) (famTbR k M) + σ →
          |(Nm : ℝ) * (2 * Real.pi) - ringRate (1200 * wallN k * wallN k) M 0 (wallGap k) * famTM
              k M|
              ≤ gatedErr (2 * gA) (famTM k M) (famTbM k M) + σ →
          |(lorentzBoost 1 (-vRel 1 1 (1 / 2))
                  ((Nρ : ℝ) * (2 * Real.pi) / wallGap k - (Nm : ℝ) * (2 * Real.pi) / wallGap k,
                      0)).1
                - (((Ne : ℝ) * (2 * Real.pi) / wallGap k
                      + ((Ne : ℝ) * (2 * Real.pi) + (Nr : ℝ) * (2 * Real.pi)) / wallGap k) / 2
                    - (Nμ : ℝ) * (2 * Real.pi) / wallGap k)| ≤ (150 + 5 * σ) * (wallK k / k)
            ∧ |(lorentzBoost 1 (-vRel 1 1 (1 / 2))
                  ((Nρ : ℝ) * (2 * Real.pi) / wallGap k - (Nm : ℝ) * (2 * Real.pi) / wallGap k,
                      0)).2
                - (-((((Ne : ℝ) * (2 * Real.pi) + (Nr : ℝ) * (2 * Real.pi)) / wallGap k
                      - (Ne : ℝ) * (2 * Real.pi) / wallGap k) / 2))| ≤ (150 + 5 * σ) * (wallK k / k)
            ∧ |(Ne : ℝ) * (2 * Real.pi) / wallGap k| ≤ (25 + σ) * (wallK k / k)
            ∧ |(Nμ : ℝ) * (2 * Real.pi) / wallGap k
                - Real.sqrt (1 - vRel 1 1 (1 / 2) ^ 2) * (Real.pi * wallK k / vRel 1 1 (1 / 2))|
              ≤ (28 + σ) * (wallK k / k)
            ∧ |(Nρ : ℝ) * (2 * Real.pi) / wallGap k - Real.pi * wallK k| ≤ (25 + σ) * (wallK k / k)
            ∧ |(Nm : ℝ) * (2 * Real.pi) / wallGap k - Real.pi * wallK k / vRel 1 1 (1 / 2)|
              ≤ (27 + σ) * (wallK k / k) := by
  have hk1 : 1 ≤ k := by omega
  have hX : (100 : ℝ) ≤ k := by exact_mod_cast hk
  have hX0 : (0 : ℝ) < k := by linarith only [hX]
  have hπ := Real.pi_gt_three
  obtain ⟨hK0, hKX, hΔK, ha1, ha2, hb1, hb2, hb3, hb4, hR1, hR2⟩ := radar_family_rates hk M
  obtain ⟨c_b₂, c_21, c_2a, c_fast, c_τ, c_δ, c_δπ, c_start, c_η, c_lev⟩ :=
    radar_family_gate_conditions hk M
  obtain ⟨s5, sR, sM, sτ, st₀, sHB, sHA, sclB, sclA, sband⟩ := radar_family_all_conditions hk M
  unfold famT5 at s5
  unfold famTcR at sR
  unfold famTcM at sM
  unfold famTE famTb famT3 at sband
  obtain ⟨⟨o1, o2, o3, o4, o5⟩, ⟨p1, p2, p3⟩, ⟨q1, q2, q3⟩, i1, i2, i3, i4, i5, i6, i7, i8,
    i9, i10, i11, i12, i13⟩ := radar_gate_times c_b₂ c_21 c_2a c_fast c_τ c_δ c_δπ c_start
      c_η c_lev
  have hb₁0 : 0 < radarRateB k := c_b₂.trans_le c_21
  have ha0 : 0 < radarRateA k := by linarith only [c_2a, hb₁0]
  have ht₀ : radarRateA k * (radarRateB k * radarTau k M / radarRateA k)
      = radarRateB k * radarTau k M := mul_div_cancel₀ _ ha0.ne'
  have I := radar_gate_intervals (t₀ := radarRateB k * radarTau k M / radarRateA k)
    (w := 3 * wallDelta k) c_b₂ c_21 (by linarith only [c_2a, hb₁0]) c_τ ht₀ c_δ.le
    (by linarith only [c_δ]) (by linarith only [c_δπ, c_δ]) (o1.trans o2)
    ((o1.trans o2).trans (o3.trans o4)) q1 q2 i1 i2 i3 i4 i5 i6 i7 i8 i9 i10 i11 i12 i13
  obtain ⟨I1, I2, I3, I4, I5, I6, I7⟩ := I
  -- the carriers
  have hNpos : 0 < wallN k := by
    rw [wallN]
    positivity
  have hkN : k ≤ wallN k := by
    rw [wallN]
    calc k ≤ k ^ 4 := Nat.le_self_pow (by norm_num) k
      _ ≤ 10 ^ 16 * k ^ 4 := Nat.le_mul_of_pos_left _ (by positivity)
  obtain ⟨-, -, -, -, ⟨hμ0, hμ1⟩, ⟨hΔ0, hΔ12⟩⟩ := wall_values hk1 (t := 0) (t' := 0)
    (by rw [abs_zero]; linarith only [hK0]) (by rw [abs_zero]; linarith only [hK0])
  have hMz : (210000 : ℤ) * (wallN k : ℤ) ^ 2 * wallN k ≤ M := by exact_mod_cast hM
  have hn1 : (1 : ℤ) ≤ wallN k := by exact_mod_cast hNpos
  have hnN : (0 : ℤ) ≤ (wallN k : ℤ) * wallN k := by positivity
  have hsq : (wallN k : ℤ) * wallN k ≤ (wallN k : ℤ) ^ 2 * wallN k := by
    nlinarith only [hn1, hnN]
  have hNle : (wallN k : ℤ) ≤ (wallN k : ℤ) * wallN k := by nlinarith only [hn1]
  have hlo : (0 : ℤ) < 600 * (wallN k : ℤ) * wallN k := by nlinarith only [hn1]
  have hhi : 2 * (600 * (wallN k : ℤ) * wallN k + wallN k) ≤ M := by
    linarith only [hMz, hsq, hNle, hnN]
  have hp₀ : |(1 / 2 : ℝ)| ≤ 1 / 2 := by rw [abs_of_pos (by norm_num)]
  have hWD : ∀ m ∈ Finset.Ico (600 * (wallN k : ℤ) * wallN k)
      (600 * (wallN k : ℤ) * wallN k + wallN k),
      |2 * Real.pi * m / ringLen (1200 * wallN k * wallN k) - 1 / 2|
        ≤ 1 / (600 * (wallN k : ℕ)) := by
    intro m hm
    have hK' : (0 : ℝ) < ((1200 * wallN k * wallN k : ℕ) : ℝ) := by
      exact_mod_cast (by positivity : 0 < 1200 * wallN k * wallN k)
    have e : 2 * Real.pi * (m : ℝ) / ringLen (1200 * wallN k * wallN k)
        = (m : ℝ) / ((1200 * wallN k * wallN k : ℕ) : ℝ) := by
      rw [ringLen]
      field_simp
    rw [e]
    exact flatWindow_width hNpos hNpos m hm
  have hψ : oddWall (L := M + 1) 1 (wallMu k) (ringLen (1200 * wallN k * wallN k))
      (Finset.Ico (600 * (wallN k : ℤ) * wallN k) (600 * (wallN k : ℤ) * wallN k + wallN k))
      (flatAmpN (wallN k)) (radarRateB k * radarTau k M / radarRateA k) ≠ 0 := by
    have hnorm := chainInner_icoWall (M := M) hNpos hNpos hμ0 hlo hhi hp₀ hWD
      (radarRateB k * radarTau k M / radarRateA k)
    intro h0
    rw [h0] at hnorm
    simp [chainInner] at hnorm
  -- the far wall
  have hφ : (0 : ℝ) + 2 * Real.pi * (ZMod.val (H : ZMod (M + 1))) / ((M + 1 : ℕ) : ℝ)
      = Real.pi := by
    have hHpos : 0 < H := by omega
    have hlt : H < M + 1 := by omega
    have hH' : (0 : ℝ) < H := by exact_mod_cast hHpos
    rw [ZMod.val_natCast_of_lt hlt, hH]
    push_cast
    field_simp
    ring
  -- sizes
  have hRB0 : 0 < ringRate (1200 * wallN k * wallN k) M (1 / 2) (wallGap k) := by
    linarith only [hR1, hΔ0]
  have hRA : ringRate (1200 * wallN k * wallN k) M 0 (wallGap k) = wallGap k :=
    ringRate_zero _ _ hΔ0.le
  have hδ1 : wallDelta k ≤ 1 := by linarith only [c_δπ, c_δ, Real.pi_lt_four]
  have hcos : Real.cos (wallDelta k) < 1 := by
    have h := Real.cos_lt_cos_of_nonneg_of_le_pi le_rfl
      (by linarith only [c_δπ, c_δ] : wallDelta k ≤ Real.pi) c_δ
    rw [Real.cos_zero] at h
    exact h
  have h24 : 1 / (24 * (k : ℝ)) ≤ 1 / 2400 := by
    rw [div_le_div_iff₀ (by positivity) (by norm_num)]
    linarith only [hX]
  have hLB : ∀ (μ t : ℝ), 0 < μ → 0 ≤ lightBudget (wallN k) (wallN k) μ t := by
    intro μ t hμ
    unfold lightBudget
    positivity
  have hτA0 : 0 ≤ Real.pi / (2 * ringRate (1200 * wallN k * wallN k) M 0 (wallGap k)) := by
    rw [hRA]
    exact div_nonneg Real.pi_pos.le (by linarith only [hΔ0])
  have hτAK : Real.pi / (2 * ringRate (1200 * wallN k * wallN k) M 0 (wallGap k))
      ≤ wallK k := by
    rw [hRA, div_le_iff₀ (by linarith only [hΔ0])]
    nlinarith only [hΔK, hX, Real.pi_lt_four]
  have ht₀0 : 0 ≤ radarRateB k * radarTau k M / radarRateA k :=
    div_nonneg (mul_nonneg hb₁0.le c_τ) ha0.le
  have hbud : ∀ s, 0 ≤ s → s ≤ 8 * wallK k →
      4 * lightBudget (wallN k) (wallN k) (wallMu k)
          (radarRateB k * radarTau k M / radarRateA k + s)
        ≤ 1 / (500 * (k : ℝ)) * (1 - Real.cos (wallDelta k)) / 2
      ∧ 4 * lightBudget (wallN k) (wallN k) 1
          (-(Real.pi / (2 * ringRate (1200 * wallN k * wallN k) M 0 (wallGap k))) + s)
        ≤ 1 / (500 * (k : ℝ)) * (1 - Real.cos (wallDelta k)) / 2
      ∧ 4 * lightBudget (wallN k) (wallN k) 1
          (-(Real.pi / (2 * ringRate (1200 * wallN k * wallN k) M (1 / 2) (wallGap k))) + s)
        ≤ 1 / (500 * (k : ℝ)) * (1 - Real.cos (wallDelta k)) / 2 := by
    intro s hs0 hs
    have e : 1 / (500 * (k : ℝ)) * (1 - Real.cos (wallDelta k)) / 2
        = 1 / (1000 * (k : ℝ)) * (1 - Real.cos (wallDelta k)) := by
      field_simp
      ring
    rw [e]
    have b1 : |radarRateB k * radarTau k M / radarRateA k + s| ≤ 10 * wallK k := by
      rw [abs_of_nonneg (by linarith only [ht₀0, hs0])]
      linarith only [st₀, hs, hK0]
    have b2 : |-(Real.pi / (2 * ringRate (1200 * wallN k * wallN k) M 0 (wallGap k))) + s|
        ≤ 10 * wallK k := by
      rw [abs_le]
      constructor <;> linarith only [hτA0, hτAK, hs0, hs, hK0]
    have b3 : |-(Real.pi / (2 * ringRate (1200 * wallN k * wallN k) M (1 / 2) (wallGap k)))
        + s| ≤ 10 * wallK k := by
      have h1 : 0 ≤ radarTau k M := c_τ
      have h2 : radarTau k M ≤ wallK k := sτ
      unfold radarTau at h1 h2
      rw [abs_le]
      constructor <;> linarith only [h1, h2, hs0, hs, hK0]
    have b0 : |(0 : ℝ)| ≤ 10 * wallK k := by rw [abs_zero]; linarith only [hK0]
    have v1 := (wall_values hk1 b1 b0).1
    have v2 := (wall_values hk1 b0 b2).1
    have v3 := (wall_values hk1 b0 b3).1
    have n1 := hLB 1 0 one_pos
    have n2 := hLB (wallMu k) 0 hμ0
    exact ⟨by linarith only [v1, n1], by linarith only [v2, n2], by linarith only [v3, n2]⟩
  -- the theorem of #423
  have t30 : 0 ≤ 6 * wallDelta k / (radarRateA k - radarRateB k) := o1.trans o2
  have t40 : 0 ≤ (2 * Real.pi - wallDelta k) / (radarRateA k + radarRateB' k) :=
    t30.trans (o3.trans o4)
  have tM0 : 0 ≤ radarTau k M + (Real.pi - 6 * wallDelta k) / radarRateB k := c_τ.trans q1
  have o1 : 0 ≤ famTE k := o1
  have o2 : famTE k ≤ famTb k := o2
  have o3 : famTb k ≤ famT3 k := o3
  have o4 : famT3 k ≤ famT4 k := o4
  have o5 : famT4 k ≤ famT5 k := o5
  have p1 : 0 ≤ famTR k M := p1
  have p2 : famTR k M ≤ famTbR k M := p2
  have p3 : famTbR k M ≤ famTcR k M := p3
  have q2 : famTM k M ≤ famTbM k M := q2
  have q3 : famTbM k M ≤ famTcM k M := q3
  have s5 : famT5 k ≤ 8 * wallK k := s5
  have sR : famTcR k M ≤ 8 * wallK k := sR
  have sM : famTcM k M ≤ 8 * wallK k := sM
  have t30 : 0 ≤ famTb k := t30
  have t40 : 0 ≤ famT4 k := t40
  have tM0 : 0 ≤ famTM k M := tM0
  obtain ⟨gB, hΨB, hgB0, hgB5, hswB⟩ :=
    wall_moving_clock_swing_fine (j := k) (M := M) (by omega) hkN hNpos hM hΔ0 hΔ12
  obtain ⟨gA, hΨA, hgA0, hgA5, hswA⟩ :=
    far_wall_clock_swing_fine (j := k) (M := M) (by omega) hkN hNpos hM hΔ0 hΔ12
      (H : ZMod (M + 1))
  have hw1 : 2 * wallDelta k ≤ 3 * wallDelta k := by linarith only [c_δ]
  have hw2 : 3 * wallDelta k + 2 * wallDelta k ≤ Real.pi := by linarith only [c_δπ, c_δ]
  have hε0 : (0 : ℝ) ≤ 1 / (500 * (k : ℝ)) := by positivity
  obtain ⟨He, Hr⟩ := wall_observer_radar_histories (j := k) hNpos hNpos hM hμ0 hμ1 hΔ0 hlo hhi
    hp₀ hWD (radarRateB k * radarTau k M / radarRateA k) hψ (w := 3 * wallDelta k)
    (δ := wallDelta k) (ε := 1 / (500 * (k : ℝ))) (ta := famTE k) (tb := famTb k)
    (t3 := famT3 k) (t4 := famT4 k) (t5 := famT5 k) c_δ.le hcos hw1 hw2 hε0 o1 o2 o3 o4 o5
    ((o4.trans o5).trans (s5.trans sHB))
    (fun s h0 h1 => by
      obtain ⟨a, -, c⟩ := hbud s h0 (h1.trans s5)
      linarith only [a, c])
    I1 I2 I3
    ((sclB _ (by linarith only [o4, o5, s5, t30])).trans (by norm_num))
    ((sclB _ (by linarith only [s5, t40])).trans (by norm_num)) sband hgB0 hgB5 hΨB hswB
  have Hμ := wall_meeting_history_moving (j := k) hNpos hNpos hM hΔ0 (H : ZMod (M + 1))
    (-(Real.pi / (2 * ringRate (1200 * wallN k * wallN k) M 0 (wallGap k)))) hΨA (w := 3 *
        wallDelta k) (δ := wallDelta k)
    (ε := 1 / (500 * (k : ℝ))) (ta := famTM k M) (tb := famTbM k M) (tc := famTcM k M)
    c_δ.le hcos hw1 hw2 hε0 tM0 q2 q3 ((q2.trans q3).trans (sM.trans sHB))
    (fun s h0 h1 => by
      obtain ⟨-, b, c⟩ := hbud s h0 (h1.trans sM)
      linarith only [b, c])
    (fun s h0 h1 => by rw [hφ]; exact I6 s h0 h1)
    (fun s h0 h1 => by rw [hφ]; exact I7 s h0 h1)
    (by
      have := sclB _ ((q2.trans q3).trans sM)
      linarith only [this, h24])
    ((sclB _ (by linarith only [sM, tM0, q2])).trans (by norm_num)) hgB0 hgB5 hΨB hswB
  have Hρ := wall_relay_history (j := k) hNpos hNpos hM hμ0 hμ1 hΔ0 hlo hhi hp₀ hWD
    (radarRateB k * radarTau k M / radarRateA k) (H : ZMod (M + 1)) hψ (w := 3 * wallDelta k)
    (δ := wallDelta k) (ε := 1 / (500 * (k : ℝ))) (ta := famTR k M) (tb := famTbR k M)
    (tc := famTcR k M) c_δ.le hcos hw1 hw2 hε0 p1 p2 p3 ((p2.trans p3).trans (sR.trans sHA))
    (fun s h0 h1 => by
      obtain ⟨a, b, -⟩ := hbud s h0 (h1.trans sR)
      linarith only [a, b])
    (fun s h0 h1 => by rw [hφ]; exact I4 s h0 h1)
    (fun s h0 h1 => by rw [hφ]; exact I5 s h0 h1)
    (by
      have := sclA _ ((p2.trans p3).trans sR)
      linarith only [this, h24])
    ((sclA _ (by linarith only [sR, p1, p2])).trans (by norm_num)) hgA0 hgA5 hΨA hswA
  have Hm := wall_meeting_history_rest (j := k) hNpos hNpos hM hΔ0 (H : ZMod (M + 1))
    (-(Real.pi / (2 * ringRate (1200 * wallN k * wallN k) M (1 / 2) (wallGap k)))) hΨB (w := 3 *
        wallDelta k) (δ := wallDelta k)
    (ε := 1 / (500 * (k : ℝ))) (ta := famTM k M) (tb := famTbM k M) (tc := famTcM k M)
    c_δ.le hcos hw1 hw2 hε0 tM0 q2 q3 ((q2.trans q3).trans (sM.trans sHA))
    (fun s h0 h1 => by
      obtain ⟨-, b, c⟩ := hbud s h0 (h1.trans sM)
      linarith only [b, c])
    (fun s h0 h1 => by rw [hφ]; exact I6 s h0 h1)
    (fun s h0 h1 => by rw [hφ]; exact I7 s h0 h1)
    (by
      have := sclA _ ((q2.trans q3).trans sM)
      linarith only [this, h24])
    ((sclA _ (by linarith only [sM, tM0, q2])).trans (by norm_num)) hgA0 hgA5 hΨA hswA
  -- the error
  have hv := vRel_half_one
  have hs : 89 / 100 ≤ Real.sqrt (1 - vRel 1 1 (1 / 2) ^ 2) :=
    Real.le_sqrt_of_sq_le (by nlinarith only [hv.1, hv.2])
  obtain ⟨g1, g2, g3, g4, g5, g6, g7, g8⟩ := radar_error_pieces hK0 hX hKX hΔK ha1 ha2 hb1 hb2
    hb3 hb4 c_τ (by
      have h1 : radarTau k M * wallGap k
          = Real.pi * (wallGap k / (2 * ringRate (1200 * wallN k * wallN k) M (1 / 2)
            (wallGap k))) := by
        rw [radarTau]
        ring
      rw [h1]
      have h2 : wallGap k / (2 * ringRate (1200 * wallN k * wallN k) M (1 / 2) (wallGap k))
          ≤ 1 := by
        rw [div_le_one (by linarith only [hRB0])]
        linarith only [hR1]
      nlinarith only [h2, Real.pi_pos]) (radarRateB_mul_wallK hk1) (δ := wallDelta k) rfl
  -- the rate tolerance
  have hκ0 : 0 ≤ wallGap k
      + (ringLen (1200 * wallN k * wallN k) / (M + 1 : ℕ)) ^ 2 * (1 / 2) ^ 3 / 6 := by
    have := hΔ0
    positivity
  have hκ : (wallGap k
      + (ringLen (1200 * wallN k * wallN k) / (M + 1 : ℕ)) ^ 2 * (1 / 2) ^ 3 / 6)
        * (8 * wallK k) ≤ 8 * (k : ℝ) + 1 := by
    have hN1 : (1 : ℝ) ≤ wallN k := by exact_mod_cast hNpos
    have hKc : ((1200 * wallN k * wallN k : ℕ) : ℝ) = wallK k := by
      rw [wallK]
      push_cast
      ring
    have hKe : wallK k = 1200 * (wallN k : ℝ) * wallN k := rfl
    have hL : 210000 * (wallN k : ℝ) ^ 2 * wallN k ≤ ((M + 1 : ℕ) : ℝ) := by
      have : 210000 * wallN k ^ 2 * wallN k ≤ M + 1 := by omega
      exact_mod_cast this
    have hL0 : (0 : ℝ) < ((M + 1 : ℕ) : ℝ) := by positivity
    set x : ℝ := ringLen (1200 * wallN k * wallN k) / ((M + 1 : ℕ) : ℝ) with hx
    have hx0 : 0 ≤ x := by
      rw [hx, ringLen]
      positivity
    have hxL : x * ((M + 1 : ℕ) : ℝ) = 2 * Real.pi * wallK k := by
      rw [hx, ringLen, hKc]
      field_simp
    have hxN : x * wallN k ≤ 1 / 25 := by
      have h1 : x * (210000 * (wallN k : ℝ) ^ 2 * wallN k) ≤ 2 * Real.pi * wallK k := by
        rw [← hxL]
        exact mul_le_mul_of_nonneg_left hL hx0
      have h2 : 2 * Real.pi * wallK k ≤ 8400 * ((wallN k : ℝ) * wallN k) := by
        rw [hKe]
        nlinarith only [Real.pi_lt_d2, mul_pos (lt_of_lt_of_le one_pos hN1)
          (lt_of_lt_of_le one_pos hN1)]
      have h3 : x * wallN k * (210000 * ((wallN k : ℝ) * wallN k))
          ≤ 1 / 25 * (210000 * ((wallN k : ℝ) * wallN k)) := by
        nlinarith only [h1, h2]
      exact le_of_mul_le_mul_right h3 (by nlinarith only [hN1])
    have hxN0 : 0 ≤ x * wallN k := mul_nonneg hx0 (by linarith only [hN1])
    have hsq2 : (x * wallN k) ^ 2 ≤ (1 / 25) ^ 2 := pow_le_pow_left₀ hxN0 hxN 2
    have e : (wallGap k + x ^ 2 * (1 / 2) ^ 3 / 6) * (8 * wallK k)
        = 8 * (wallGap k * wallK k) + 200 * (x * wallN k) ^ 2 := by
      rw [hKe]
      ring
    rw [e, hΔK]
    nlinarith only [hsq2]
  have g1 : famTb k ≤ 12 * (wallK k / (10 ^ 5 * (k : ℝ))) := g1
  have g2 : famT4 k - famT3 k ≤ 12 * (wallK k / (10 ^ 5 * (k : ℝ))) := g2
  have g3 : famTbM k M - famTM k M ≤ 18 * (wallK k / (10 ^ 5 * (k : ℝ))) := g3
  have g4 : famTbR k M - famTR k M ≤ 6 * (wallK k / (10 ^ 5 * (k : ℝ))) := g4
  have g5 : famTE k ≤ wallK k / (10 ^ 5 * (k : ℝ)) / 2 := g5
  have g6 : |famT3 k - radarTRet (Real.pi * wallK k) (vRel 1 1 (1 / 2))| ≤ 1 / 5 * (wallK k / k)
      := g6
  have g7 : |famTM k M - radarTM (Real.pi * wallK k) (vRel 1 1 (1 / 2))| ≤ 16 / 5 * (wallK k / k)
      := g7
  have g8 : |famTR k M - radarTR (Real.pi * wallK k)| ≤ 3 / 2 * (wallK k / k) := g8
  have tM8 : famTM k M ≤ 8 * wallK k := by linarith only [q2, q3, sM]
  have tE8 : famTE k ≤ 8 * wallK k := by linarith only [o2, o3, o4, o5, s5]
  have t38 : famT3 k ≤ 8 * wallK k := by linarith only [o4, o5, s5]
  have hYs : ∀ s' (q : GenArena ((ZMod (M + 1) × Fin 2) × Fin 2)),
      |arenaObs (siteSel (fun x : (ZMod (M + 1) × Fin 2) × Fin 2 => x.1.1) s' * levelSwap (ZMod
          (M + 1) × Fin 2)) q|
        ≤ arenaObs (siteSel (fun x : (ZMod (M + 1) × Fin 2) × Fin 2 => x.1.1) s') q :=
    fun s' q => abs_arenaObs_siteSel_mul_levelSwap_le (fun x : ZMod (M + 1) × Fin 2 => x.1) s' q
  have scB : ∀ x : ℝ, 0 ≤ x → x ≤ 8 * wallK k →
      2 * gB * (1 / (500 * (k : ℝ))) * x ≤ 16 / 2500 := fun x hx0 hx => by
    have h1 := sclB x hx
    have h2 : 2 * gB * (1 / (500 * (k : ℝ))) * x ≤ 2 * (ringRate (1200 * wallN k * wallN k) M (1
        / 2) (wallGap k) / 5) * (1 / (500 * (k : ℝ))) * x := by
      have : 0 ≤ (1 / (500 * (k : ℝ))) * x := mul_nonneg hε0 hx0
      nlinarith only [this, hgB5]
    linarith only [h1, h2]
  have scA : ∀ x : ℝ, 0 ≤ x → x ≤ 8 * wallK k →
      2 * gA * (1 / (500 * (k : ℝ))) * x ≤ 16 / 2500 := fun x hx0 hx => by
    have h1 := sclA x hx
    have h2 : 2 * gA * (1 / (500 * (k : ℝ))) * x ≤ 2 * (ringRate (1200 * wallN k * wallN k) M 0
        (wallGap k) / 5) * (1 / (500 * (k : ℝ))) * x := by
      have : 0 ≤ (1 / (500 * (k : ℝ))) * x := mul_nonneg hε0 hx0
      nlinarith only [this, hgA5]
    linarith only [h1, h2]
  have me := scB _ o1 tE8
  have mr := scB _ (sub_nonneg.2 o3) (by linarith only [t38, t30])
  have mμ := scB _ tM0 tM8
  have mρ := scA _ p1 (by linarith only [p2, p3, sR])
  have mm := scA _ tM0 tM8
  obtain ⟨-, wAway, wBack⟩ := wall_observer_gate_weights (ε := 1 / (500 * (k : ℝ))) hNpos hNpos
    hM hμ0 hμ1 hΔ0 hlo hhi hp₀ hWD (radarRateB k * radarTau k M / radarRateA k)
    (-(Real.pi / (2 * ringRate (1200 * wallN k * wallN k) M (1 / 2) (wallGap k)))) hψ hΨB c_δ.le
        hcos hw1 hw2 o1 o2 o3 o4 o5
    (fun s h0 h1 => by
      obtain ⟨a, -, c⟩ := hbud s h0 (h1.trans s5)
      linarith only [a, c])
    I1 I2 I3
  obtain ⟨-, wR⟩ := wall_relay_gate_weights (ε := 1 / (500 * (k : ℝ))) hNpos hNpos hM hμ0 hμ1
    hΔ0 hlo hhi hp₀ hWD (radarRateB k * radarTau k M / radarRateA k)
    (-(Real.pi / (2 * ringRate (1200 * wallN k * wallN k) M 0 (wallGap k)))) (H : ZMod (M + 1))
        hψ hΨA c_δ.le hcos hw1 hw2 p1 p2 p3
    (fun s h0 h1 => by
      obtain ⟨a, b, -⟩ := hbud s h0 (h1.trans sR)
      linarith only [a, b])
    (fun s h0 h1 => by rw [hφ]; exact I4 s h0 h1)
    (fun s h0 h1 => by rw [hφ]; exact I5 s h0 h1)
  obtain ⟨-, wM⟩ := wall_meeting_gate_weights (ε := 1 / (500 * (k : ℝ))) hNpos hNpos hM hΔ0
    (H : ZMod (M + 1)) (-(Real.pi / (2 * ringRate (1200 * wallN k * wallN k) M 0 (wallGap k))))
    (-(Real.pi / (2 * ringRate (1200 * wallN k * wallN k) M (1 / 2) (wallGap k)))) hΨA hΨB c_δ.le
        hcos hw1 hw2 tM0 q2 q3
    (fun s h0 h1 => by
      obtain ⟨-, b, c⟩ := hbud s h0 (h1.trans sM)
      linarith only [b, c])
    (fun s h0 h1 => by rw [hφ]; exact I6 s h0 h1)
    (fun s h0 h1 => by rw [hφ]; exact I7 s h0 h1)
  have cle : ∀ s t, famTb k ≤ s → s ≤ t → t ≤ famT3 k →
      |coincShift (diracHam_isHermitian (L := M + 1) (ringHop (1200 * wallN k * wallN k) M)
          (wallMu k))
            (deviceHam_isHermitian (L := M + 1) (ringHop (1200 * wallN k * wallN k) M) 1 (1 +
                wallGap k))
            (gateOp (Prod.fst : ZMod (M + 1) × Fin 2 → ZMod (M + 1))
              (fun x : (ZMod (M + 1) × Fin 2) × Fin 2 => x.1.1) (wallNear (M + 1) (3 * wallDelta k))
              (levelSwap (ZMod (M + 1) × Fin 2))) (-gB) (chainRay _ hψ) (deviceRay _ hΨB) t
        - coincShift (diracHam_isHermitian (L := M + 1) (ringHop (1200 * wallN k * wallN k) M)
            (wallMu k))
            (deviceHam_isHermitian (L := M + 1) (ringHop (1200 * wallN k * wallN k) M) 1 (1 +
                wallGap k))
            (gateOp (Prod.fst : ZMod (M + 1) × Fin 2 → ZMod (M + 1))
              (fun x : (ZMod (M + 1) × Fin 2) × Fin 2 => x.1.1) (wallNear (M + 1) (3 * wallDelta k))
              (levelSwap (ZMod (M + 1) × Fin 2))) (-gB) (chainRay _ hψ) (deviceRay _ hΨB) s| ≤ 1
                  / 100 := by
    intro s t hs hst ht
    have h := coincShift_closed_le (Prod.fst : ZMod (M + 1) × Fin 2 → ZMod (M + 1))
      (fun x : (ZMod (M + 1) × Fin 2) × Fin 2 => x.1.1) (wallNear (M + 1) (3 * wallDelta k))
      (diracHam_isHermitian (L := M + 1) (ringHop (1200 * wallN k * wallN k) M) (wallMu k))
      (deviceHam_isHermitian (L := M + 1) (ringHop (1200 * wallN k * wallN k) M) 1 (1 + wallGap
          k)) hYs (-gB) (chainRay _ hψ) (deviceRay _ hΨB) hε0 wAway s t hs hst ht
    rw [abs_neg, abs_of_pos hgB0] at h
    linarith only [h, mr]
  have clr : ∀ s t, famT4 k ≤ s → s ≤ t → t ≤ famT5 k →
      |coincShift (diracHam_isHermitian (L := M + 1) (ringHop (1200 * wallN k * wallN k) M)
          (wallMu k))
            (deviceHam_isHermitian (L := M + 1) (ringHop (1200 * wallN k * wallN k) M) 1 (1 +
                wallGap k))
            (gateOp (Prod.fst : ZMod (M + 1) × Fin 2 → ZMod (M + 1))
              (fun x : (ZMod (M + 1) × Fin 2) × Fin 2 => x.1.1) (fun k' k'' => ¬ wallNear (M + 1)
                  (3 * wallDelta k) k' k'')
              (levelSwap (ZMod (M + 1) × Fin 2))) (-gB) (chainRay _ hψ) (deviceRay _ hΨB) t
        - coincShift (diracHam_isHermitian (L := M + 1) (ringHop (1200 * wallN k * wallN k) M)
            (wallMu k))
            (deviceHam_isHermitian (L := M + 1) (ringHop (1200 * wallN k * wallN k) M) 1 (1 +
                wallGap k))
            (gateOp (Prod.fst : ZMod (M + 1) × Fin 2 → ZMod (M + 1))
              (fun x : (ZMod (M + 1) × Fin 2) × Fin 2 => x.1.1) (fun k' k'' => ¬ wallNear (M + 1)
                  (3 * wallDelta k) k' k'')
              (levelSwap (ZMod (M + 1) × Fin 2))) (-gB) (chainRay _ hψ) (deviceRay _ hΨB) s| ≤ 1
                  / 100 := by
    intro s t hs hst ht
    have h := coincShift_closed_le (Prod.fst : ZMod (M + 1) × Fin 2 → ZMod (M + 1))
      (fun x : (ZMod (M + 1) × Fin 2) × Fin 2 => x.1.1) (fun k' k'' => ¬ wallNear (M + 1) (3 *
          wallDelta k) k' k'')
      (diracHam_isHermitian (L := M + 1) (ringHop (1200 * wallN k * wallN k) M) (wallMu k))
      (deviceHam_isHermitian (L := M + 1) (ringHop (1200 * wallN k * wallN k) M) 1 (1 + wallGap
          k)) hYs (-gB) (chainRay _ hψ) (deviceRay _ hΨB) hε0 wBack s t hs hst ht
    rw [abs_neg, abs_of_pos hgB0] at h
    linarith only [h, scB _ (sub_nonneg.2 o5) (by linarith only [s5, t40])]
  have clμ : ∀ s t, famTbM k M ≤ s → s ≤ t → t ≤ famTcM k M →
      |coincShift (deviceHam_isHermitian (L := M + 1) (ringHop (1200 * wallN k * wallN k) M) 1 (1
          + wallGap k))
            (deviceHam_isHermitian (L := M + 1) (ringHop (1200 * wallN k * wallN k) M) 1 (1 +
                wallGap k))
            (gateOp (fun x : (ZMod (M + 1) × Fin 2) × Fin 2 => x.1.1)
              (fun x : (ZMod (M + 1) × Fin 2) × Fin 2 => x.1.1) (fun k' k'' => ¬ wallNear (M + 1)
                  (3 * wallDelta k) k' k'')
              (levelSwap (ZMod (M + 1) × Fin 2))) (-gB)
            (deviceRay (deviceShift (H : ZMod (M + 1)) _) (deviceShift_ne_zero (H : ZMod (M + 1))
                hΨA)) (deviceRay _ hΨB) t
        - coincShift (deviceHam_isHermitian (L := M + 1) (ringHop (1200 * wallN k * wallN k) M) 1
            (1 + wallGap k))
            (deviceHam_isHermitian (L := M + 1) (ringHop (1200 * wallN k * wallN k) M) 1 (1 +
                wallGap k))
            (gateOp (fun x : (ZMod (M + 1) × Fin 2) × Fin 2 => x.1.1)
              (fun x : (ZMod (M + 1) × Fin 2) × Fin 2 => x.1.1) (fun k' k'' => ¬ wallNear (M + 1)
                  (3 * wallDelta k) k' k'')
              (levelSwap (ZMod (M + 1) × Fin 2))) (-gB)
            (deviceRay (deviceShift (H : ZMod (M + 1)) _) (deviceShift_ne_zero (H : ZMod (M + 1))
                hΨA)) (deviceRay _ hΨB) s| ≤ 1 / 100 := by
    intro s t hs hst ht
    have h := coincShift_closed_le (fun x : (ZMod (M + 1) × Fin 2) × Fin 2 => x.1.1)
      (fun x : (ZMod (M + 1) × Fin 2) × Fin 2 => x.1.1) (fun k' k'' => ¬ wallNear (M + 1) (3 *
          wallDelta k) k' k'')
      (deviceHam_isHermitian (L := M + 1) (ringHop (1200 * wallN k * wallN k) M) 1 (1 + wallGap k))
      (deviceHam_isHermitian (L := M + 1) (ringHop (1200 * wallN k * wallN k) M) 1 (1 + wallGap
          k)) hYs (-gB)
      (deviceRay (deviceShift (H : ZMod (M + 1)) _) (deviceShift_ne_zero (H : ZMod (M + 1)) hΨA))
          (deviceRay _ hΨB) hε0 wM s t hs hst ht
    rw [abs_neg, abs_of_pos hgB0] at h
    linarith only [h, scB _ (sub_nonneg.2 q3) (by linarith only [sM, tM0, q2])]
  have clρ : ∀ s t, famTbR k M ≤ s → s ≤ t → t ≤ famTcR k M →
      |coincShift (diracHam_isHermitian (L := M + 1) (ringHop (1200 * wallN k * wallN k) M)
          (wallMu k))
            (deviceHam_isHermitian (L := M + 1) (ringHop (1200 * wallN k * wallN k) M) 1 (1 +
                wallGap k))
            (gateOp (Prod.fst : ZMod (M + 1) × Fin 2 → ZMod (M + 1))
              (fun x : (ZMod (M + 1) × Fin 2) × Fin 2 => x.1.1) (fun k' k'' => ¬ wallNear (M + 1)
                  (3 * wallDelta k) k' k'')
              (levelSwap (ZMod (M + 1) × Fin 2))) (-gA) (chainRay _ hψ)
            (deviceRay (deviceShift (H : ZMod (M + 1)) _) (deviceShift_ne_zero (H : ZMod (M + 1))
                hΨA)) t
        - coincShift (diracHam_isHermitian (L := M + 1) (ringHop (1200 * wallN k * wallN k) M)
            (wallMu k))
            (deviceHam_isHermitian (L := M + 1) (ringHop (1200 * wallN k * wallN k) M) 1 (1 +
                wallGap k))
            (gateOp (Prod.fst : ZMod (M + 1) × Fin 2 → ZMod (M + 1))
              (fun x : (ZMod (M + 1) × Fin 2) × Fin 2 => x.1.1) (fun k' k'' => ¬ wallNear (M + 1)
                  (3 * wallDelta k) k' k'')
              (levelSwap (ZMod (M + 1) × Fin 2))) (-gA) (chainRay _ hψ)
            (deviceRay (deviceShift (H : ZMod (M + 1)) _) (deviceShift_ne_zero (H : ZMod (M + 1))
                hΨA)) s| ≤ 1 / 100 := by
    intro s t hs hst ht
    have h := coincShift_closed_le (Prod.fst : ZMod (M + 1) × Fin 2 → ZMod (M + 1))
      (fun x : (ZMod (M + 1) × Fin 2) × Fin 2 => x.1.1) (fun k' k'' => ¬ wallNear (M + 1) (3 *
          wallDelta k) k' k'')
      (diracHam_isHermitian (L := M + 1) (ringHop (1200 * wallN k * wallN k) M) (wallMu k))
      (deviceHam_isHermitian (L := M + 1) (ringHop (1200 * wallN k * wallN k) M) 1 (1 + wallGap
          k)) hYs (-gA) (chainRay _ hψ)
      (deviceRay (deviceShift (H : ZMod (M + 1)) _) (deviceShift_ne_zero (H : ZMod (M + 1)) hΨA))
          hε0 wR s t hs hst ht
    rw [abs_neg, abs_of_pos hgA0] at h
    linarith only [h, scA _ (sub_nonneg.2 p3) (by linarith only [sR, p1, p2])]
  have clm : ∀ s t, famTbM k M ≤ s → s ≤ t → t ≤ famTcM k M →
      |coincShift (deviceHam_isHermitian (L := M + 1) (ringHop (1200 * wallN k * wallN k) M) 1 (1
          + wallGap k))
            (deviceHam_isHermitian (L := M + 1) (ringHop (1200 * wallN k * wallN k) M) 1 (1 +
                wallGap k))
            (gateOp (fun x : (ZMod (M + 1) × Fin 2) × Fin 2 => x.1.1)
              (fun x : (ZMod (M + 1) × Fin 2) × Fin 2 => x.1.1) (fun k' k'' => ¬ wallNear (M + 1)
                  (3 * wallDelta k) k'' k')
              (levelSwap (ZMod (M + 1) × Fin 2))) (-gA)
            (deviceRay _ hΨB) (deviceRay (deviceShift (H : ZMod (M + 1)) _) (deviceShift_ne_zero
                (H : ZMod (M + 1)) hΨA)) t
        - coincShift (deviceHam_isHermitian (L := M + 1) (ringHop (1200 * wallN k * wallN k) M) 1
            (1 + wallGap k))
            (deviceHam_isHermitian (L := M + 1) (ringHop (1200 * wallN k * wallN k) M) 1 (1 +
                wallGap k))
            (gateOp (fun x : (ZMod (M + 1) × Fin 2) × Fin 2 => x.1.1)
              (fun x : (ZMod (M + 1) × Fin 2) × Fin 2 => x.1.1) (fun k' k'' => ¬ wallNear (M + 1)
                  (3 * wallDelta k) k'' k')
              (levelSwap (ZMod (M + 1) × Fin 2))) (-gA)
            (deviceRay _ hΨB) (deviceRay (deviceShift (H : ZMod (M + 1)) _) (deviceShift_ne_zero
                (H : ZMod (M + 1)) hΨA)) s| ≤ 1 / 100 := by
    intro s t hs hst ht
    have h := coincShift_closed_le (fun x : (ZMod (M + 1) × Fin 2) × Fin 2 => x.1.1)
      (fun x : (ZMod (M + 1) × Fin 2) × Fin 2 => x.1.1) (fun k' k'' => ¬ wallNear (M + 1) (3 *
          wallDelta k) k'' k')
      (deviceHam_isHermitian (L := M + 1) (ringHop (1200 * wallN k * wallN k) M) 1 (1 + wallGap k))
      (deviceHam_isHermitian (L := M + 1) (ringHop (1200 * wallN k * wallN k) M) 1 (1 + wallGap
          k)) hYs (-gA)
      (deviceRay _ hΨB) (deviceRay (deviceShift (H : ZMod (M + 1)) _) (deviceShift_ne_zero (H :
          ZMod (M + 1)) hΨA)) hε0
      (fun u hbu hu => by
        have h1 := wM u hbu hu
        rw [← arenaObs_coincProj_prodRay_swap (fun x : (ZMod (M + 1) × Fin 2) × Fin 2 => x.1.1)
          (fun x : (ZMod (M + 1) × Fin 2) × Fin 2 => x.1.1) (fun k' k'' => ¬ wallNear (M + 1) (3
              * wallDelta k) k' k'')] at h1
        exact h1) s t hs hst ht
    rw [abs_neg, abs_of_pos hgA0] at h
    linarith only [h, scA _ (sub_nonneg.2 q3) (by linarith only [sM, tM0, q2])]
  -- the return pointer's offset
  have hsw := He.swing (famTE k) o1 le_rfl
  have hmd := He.mid (famTE k) (famTb k) le_rfl o2 le_rfl
  have hband := radar_band_le (ε := 1 / (500 * (k : ℝ))) (t3 := famT3 k) hX hΔK hRB0.le hR2 o1 o2
    g1 g5 (sclB _ tE8) (sclB _ (by linarith only [t38, t30]))
  have hcos1 : 0 ≤ 1 / 4 * (1 - Real.cos (ringRate (1200 * wallN k * wallN k) M (1 / 2) (wallGap
      k) * famTE k)) := by
    linarith only [Real.cos_le_one (ringRate (1200 * wallN k * wallN k) M (1 / 2) (wallGap k) *
        famTE k)]
  have hgap1 : 2 * gB * (famTb k - famTE k) ≤ 2 * (ringRate (1200 * wallN k * wallN k) M (1 / 2)
      (wallGap k) / 5) * (famTb k - famTE k) := by
    nlinarith only [hgB5, sub_nonneg.2 o2]
  have hgap2 : 2 * (ringRate (1200 * wallN k * wallN k) M (1 / 2) (wallGap k) / 5) * (famTb k -
      famTE k) ≤ 1 / 100 := by
    have hΔq : wallGap k * (wallK k / (10 ^ 5 * (k : ℝ))) = 1 / 10 ^ 5 := by
      rw [← mul_div_assoc, hΔK]
      field_simp
    have h1 : ringRate (1200 * wallN k * wallN k) M (1 / 2) (wallGap k) * (famTb k - famTE k)
        ≤ wallGap k * (12 * (wallK k / (10 ^ 5 * (k : ℝ)))) :=
      mul_le_mul hR2 (by linarith only [g1, o1]) (sub_nonneg.2 o2) hΔ0.le
    have e : wallGap k * (12 * (wallK k / (10 ^ 5 * (k : ℝ))))
        = 12 * (wallGap k * (wallK k / (10 ^ 5 * (k : ℝ)))) := by ring
    rw [e, hΔq] at h1
    linarith only [h1]
  have hr0 : (0 : ℝ) ≤ 1 / (24 * (k : ℝ)) + 2 * (ringRate (1200 * wallN k * wallN k) M (1 / 2)
      (wallGap k) / 5) * (1 / (500 * (k : ℝ))) * (famT3 k - famTb k) := by
    have := sub_nonneg.2 o3
    have := hRB0
    positivity
  have hs1b : 0 ≤ 2 * (ringRate (1200 * wallN k * wallN k) M (1 / 2) (wallGap k) / 5) * (1 / (500
      * (k : ℝ))) * famTE k := by
    have := hRB0
    positivity
  have cr1 : -(1 / 50) ≤ coincShift (diracHam_isHermitian (L := M + 1) (ringHop (1200 * wallN k *
      wallN k) M) (wallMu k))
            (deviceHam_isHermitian (L := M + 1) (ringHop (1200 * wallN k * wallN k) M) 1 (1 +
                wallGap k))
            (gateOp (Prod.fst : ZMod (M + 1) × Fin 2 → ZMod (M + 1))
              (fun x : (ZMod (M + 1) × Fin 2) × Fin 2 => x.1.1) (wallNear (M + 1) (3 * wallDelta k))
              (levelSwap (ZMod (M + 1) × Fin 2))) (-gB) (chainRay _ hψ) (deviceRay _ hΨB) (famTb
                  k) := by
    have a := abs_le.1 hsw
    have b := abs_le.1 hmd
    linarith only [a.1, b.1, hcos1, me, h24, hgap1, hgap2]
  have cr2 : coincShift (diracHam_isHermitian (L := M + 1) (ringHop (1200 * wallN k * wallN k) M)
      (wallMu k))
            (deviceHam_isHermitian (L := M + 1) (ringHop (1200 * wallN k * wallN k) M) 1 (1 +
                wallGap k))
            (gateOp (Prod.fst : ZMod (M + 1) × Fin 2 → ZMod (M + 1))
              (fun x : (ZMod (M + 1) × Fin 2) × Fin 2 => x.1.1) (wallNear (M + 1) (3 * wallDelta k))
              (levelSwap (ZMod (M + 1) × Fin 2))) (-gB) (chainRay _ hψ) (deviceRay _ hΨB) (famTb
                  k) ≤ 7 / 120 := by
    have a := abs_le.1 hsw
    have b := abs_le.1 hmd
    have h2 : 2 * gB * (1 / (500 * (k : ℝ))) * famTE k ≤ 2 * (ringRate (1200 * wallN k * wallN k)
        M (1 / 2) (wallGap k) / 5) * (1 / (500 * (k : ℝ))) * famTE k := by
      have : 0 ≤ (1 / (500 * (k : ℝ))) * famTE k := mul_nonneg hε0 o1
      nlinarith only [this, hgB5]
    linarith only [a.2, b.2, hband, hgap1, hr0, h2]
  refine ⟨hψ, gA, gB, hΨA, hΨB, hgA0, hgB0, He, Hr, Hμ, Hρ, Hm, s5, sM, sR,
    by linarith only [me, h24], by linarith only [mr, h24], cr1, cr2,
    by linarith only [mμ, h24], by linarith only [mρ, h24], by linarith only [mm, h24],
    cle, clr, clμ, clρ, clm, fun σ hσ0 hσ1 Ne Nr Nμ Nρ Nm be br bμ bρ bm => ?_⟩
  have hRA0 : 0 < ringRate (1200 * wallN k * wallN k) M 0 (wallGap k) := by
    rw [hRA]
    exact hΔ0
  have hs0 : 0 ≤ Real.sqrt (1 - vRel 1 1 (1 / 2) ^ 2) := Real.sqrt_nonneg _
  have hs0' : 0 < Real.sqrt (1 - vRel 1 1 (1 / 2) ^ 2) := by linarith only [hs]
  have hs1 : Real.sqrt (1 - vRel 1 1 (1 / 2) ^ 2) ≤ 1 := by
    rw [Real.sqrt_le_iff]
    exact ⟨zero_le_one, by nlinarith only [sq_nonneg (vRel 1 1 (1 / 2))]⟩
  have hκr := wall_observer_clock_rate_relation (K := 1200 * wallN k * wallN k)
    (by positivity) M hΔ0 (p := 1 / 2) (by norm_num)
  have hRBt : 0 ≤ ringRate (1200 * wallN k * wallN k) M (1 / 2) (wallGap k) * (famTb k - famTE k)
      := mul_nonneg hRB0.le (sub_nonneg.2 o2)
  have bret : |((Ne : ℝ) * (2 * Real.pi) + (Nr : ℝ) * (2 * Real.pi)) - ringRate (1200 * wallN k *
      wallN k) M (1 / 2) (wallGap k) * famT3 k|
      ≤ gatedErr (2 * gB) (famTE k) (famTb k)
        + awayErr (2 * gB) (famTE k) (famTb k) (famT3 k) (famT4 k)
        + ringRate (1200 * wallN k * wallN k) M (1 / 2) (wallGap k) * (famTb k - famTE k) + 2 * σ
            := by
    have b1 := abs_le.1 be
    have b2 := abs_le.1 br
    rw [abs_le]
    constructor <;> linarith only [b1.1, b1.2, b2.1, b2.2, hRBt]
  have hκA : |ringRate (1200 * wallN k * wallN k) M 0 (wallGap k) - 1 * ringRate (1200 * wallN k
      * wallN k) M 0 (wallGap k)| ≤ 0 * ringRate (1200 * wallN k * wallN k) M 0 (wallGap k) := by
          simp
  have t3n : 0 ≤ famT3 k := o1.trans (o2.trans o3)
  have he := abs_div_sub_le_of_rate hRA0 hs0 hs1 hκr o1 (le_refl |famTE k - 0|) be
  have hr := abs_div_sub_le_of_rate hRA0 hs0 hs1 hκr t3n
    (le_refl |famT3 k - radarTRet (Real.pi * wallK k) (vRel 1 1 (1 / 2))|) bret
  have hμ := abs_div_sub_le_of_rate hRA0 hs0 hs1 hκr tM0
    (le_refl |famTM k M - radarTM (Real.pi * wallK k) (vRel 1 1 (1 / 2))|) bμ
  have hρ := abs_div_sub_le_of_rate hRA0 zero_le_one le_rfl hκA p1
    (le_refl |famTR k M - radarTR (Real.pi * wallK k)|) bρ
  have hm := abs_div_sub_le_of_rate hRA0 zero_le_one le_rfl hκA tM0
    (le_refl |famTM k M - radarTM (Real.pi * wallK k) (vRel 1 1 (1 / 2))|) bm
  rw [one_mul, zero_mul, add_zero] at hρ hm
  have hq0 : 0 < wallK k / (k : ℝ) := div_pos hK0 hX0
  have hσq : σ / wallGap k = σ * (wallK k / k) := by
    have hK0' := hK0.ne'
    have hΔ0' := hΔ0.ne'
    rw [← hΔK]
    field_simp
  have hσk : 0 ≤ σ * (wallK k / k) := mul_nonneg hσ0 hq0.le
  have hΔq1 : wallGap k * (wallK k / k) = 1 := by
    rw [← mul_div_assoc, hΔK, div_self hX0.ne']
  have e5 : wallK k / (10 ^ 5 * (k : ℝ)) = wallK k / k / 10 ^ 5 := by
    field_simp
  have hκk : 8 * (k : ℝ) + 1 ≤ wallK k / k := by
    rw [le_div_iff₀ hX0]
    nlinarith only [hKX, hX]
  have hκt : ∀ t : ℝ, 0 ≤ t → t ≤ 8 * wallK k → (wallGap k + (ringLen (1200 * wallN k * wallN k)
      / (M + 1 : ℕ)) ^ 2 * (1 / 2) ^ 3 / 6) * t ≤ wallK k / k := fun t ht0 ht8 =>
    ((mul_le_mul_of_nonneg_left ht8 hκ0).trans hκ).trans hκk
  have hgB5' : gB ≤ wallGap k / 5 := by linarith only [hgB5, hR2]
  have hgA5' : gA ≤ wallGap k / 5 := by linarith only [hgA5, hRA]
  have gE := gatedErr_div_le hK0 hX hΔK hgB0.le hgB5' o2 (by
    rw [e5] at g1 ⊢
    linarith only [g1, o1, hq0])
  have gM := gatedErr_div_le hK0 hX hΔK hgB0.le hgB5' q2 g3
  have gMA := gatedErr_div_le hK0 hX hΔK hgA0.le hgA5' q2 g3
  have gR := gatedErr_div_le hK0 hX hΔK hgA0.le hgA5' p2 (by
    rw [e5] at g4 ⊢
    linarith only [g4, hq0])
  have gAw : awayErr (2 * gB) (famTE k) (famTb k) (famT3 k) (famT4 k) / wallGap k
      ≤ 45 * (wallK k / k) := by
    rw [div_le_iff₀ hΔ0]
    have e : 45 * (wallK k / k) * wallGap k = 45 * (wallGap k * (wallK k / k)) := by ring
    rw [e, hΔq1]
    unfold awayErr
    have hG0 : 0 ≤ (famTb k - famTE k) + (famT4 k - famT3 k) := by linarith only [o2, o4]
    have hG : (famTb k - famTE k) + (famT4 k - famT3 k) ≤ 24 * (wallK k / k / 10 ^ 5) := by
      rw [e5] at g1 g2
      linarith only [g1, g2, o1]
    have h1 : gB * ((famTb k - famTE k) + (famT4 k - famT3 k))
        ≤ wallGap k / 5 * (24 * (wallK k / k / 10 ^ 5)) :=
      mul_le_mul hgB5' hG hG0 (by linarith only [hΔ0])
    have e2 : wallGap k / 5 * (24 * (wallK k / k / 10 ^ 5))
        = 24 / (5 * 10 ^ 5) * (wallGap k * (wallK k / k)) := by ring
    rw [e2, hΔq1] at h1
    have h0 : 0 ≤ gB * ((famTb k - famTE k) + (famT4 k - famT3 k)) := mul_nonneg hgB0.le hG0
    nlinarith only [h1, h0, Real.pi_lt_d2, Real.pi_pos]
  have gRB : ringRate (1200 * wallN k * wallN k) M (1 / 2) (wallGap k) * (famTb k - famTE k) /
      wallGap k ≤ wallK k / k := by
    rw [div_le_iff₀ hΔ0]
    have h1 : ringRate (1200 * wallN k * wallN k) M (1 / 2) (wallGap k) * (famTb k - famTE k) ≤
        wallGap k * (12 * (wallK k / k / 10 ^ 5)) := by
      rw [e5] at g1
      exact mul_le_mul hR2 (by linarith only [g1, o1]) (sub_nonneg.2 o2) hΔ0.le
    have e : wallGap k * (12 * (wallK k / k / 10 ^ 5))
        = 12 / 10 ^ 5 * (wallGap k * (wallK k / k)) := by ring
    rw [e, hΔq1] at h1
    have e2 : wallK k / k * wallGap k = wallGap k * (wallK k / k) := by ring
    rw [e2, hΔq1]
    linarith only [h1]
  rw [hRA] at he hr hμ hρ hm
  rw [add_div, hσq] at he hμ hρ hm
  have hr' : |((Ne : ℝ) * (2 * Real.pi) + (Nr : ℝ) * (2 * Real.pi)) / wallGap k
        - Real.sqrt (1 - vRel 1 1 (1 / 2) ^ 2) * radarTRet (Real.pi * wallK k) (vRel 1 1 (1 / 2))|
      ≤ (71 + 2 * σ) * (wallK k / k) := by
    refine hr.trans ?_
    have e : (gatedErr (2 * gB) (famTE k) (famTb k)
          + awayErr (2 * gB) (famTE k) (famTb k) (famT3 k) (famT4 k)
          + ringRate (1200 * wallN k * wallN k) M (1 / 2) (wallGap k) * (famTb k - famTE k) + 2 *
              σ) / wallGap k
        = gatedErr (2 * gB) (famTE k) (famTb k) / wallGap k
          + awayErr (2 * gB) (famTE k) (famTb k) (famT3 k) (famT4 k) / wallGap k
          + ringRate (1200 * wallN k * wallN k) M (1 / 2) (wallGap k) * (famTb k - famTE k) /
              wallGap k + 2 * (σ / wallGap k) := by ring
    rw [e, hσq]
    linarith only [gE, gAw, gRB, hκt _ t3n t38, g6, hq0]
  have he' : |(Ne : ℝ) * (2 * Real.pi) / wallGap k - Real.sqrt (1 - vRel 1 1 (1 / 2) ^ 2) * 0|
      ≤ (25 + σ) * (wallK k / k) := by
    refine he.trans ?_
    have h2 : |famTE k - 0| ≤ wallK k / k := by
      rw [sub_zero, abs_of_nonneg o1]
      rw [e5] at g5
      linarith only [g5, hq0]
    linarith only [gE, hκt _ o1 tE8, h2, hq0]
  have hμ' : |(Nμ : ℝ) * (2 * Real.pi) / wallGap k
        - Real.sqrt (1 - vRel 1 1 (1 / 2) ^ 2) * radarTM (Real.pi * wallK k) (vRel 1 1 (1 / 2))|
      ≤ (28 + σ) * (wallK k / k) :=
    hμ.trans (by linarith only [gM, hκt _ tM0 tM8, g7, hq0])
  have hρ' : |(Nρ : ℝ) * (2 * Real.pi) / wallGap k - radarTR (Real.pi * wallK k)|
      ≤ (25 + σ) * (wallK k / k) := hρ.trans (by linarith only [gR, g8, hq0])
  have hm' : |(Nm : ℝ) * (2 * Real.pi) / wallGap k - radarTM (Real.pi * wallK k) (vRel 1 1 (1 / 2))|
      ≤ (27 + σ) * (wallK k / k) := hm.trans (by linarith only [gMA, g7, hq0])
  obtain ⟨z1, z2⟩ := radar_lorentz_error hv.1.le (by linarith only [hv.2])
    (radar_times_relay (Real.pi * wallK k) hv.1) (radar_times_return (Real.pi * wallK k) hv.1)
    he' hr' hμ' hρ' hm'
  have hA : ((25 + σ) * (wallK k / k) + (27 + σ) * (wallK k / k))
      / Real.sqrt (1 - vRel 1 1 (1 / 2) ^ 2) ≤ (59 + 9 / 4 * σ) * (wallK k / k) := by
    rw [div_le_iff₀ hs0']
    nlinarith only [mul_nonneg hq0.le (sub_nonneg.2 hs), mul_nonneg hσk (sub_nonneg.2 hs),
      hq0, hσk]
  have hA0 : 0 ≤ (25 + σ) * (wallK k / k) + (27 + σ) * (wallK k / k) := by
    nlinarith only [hσk, hq0]
  have hB : vRel 1 1 (1 / 2) * ((25 + σ) * (wallK k / k) + (27 + σ) * (wallK k / k))
      / Real.sqrt (1 - vRel 1 1 (1 / 2) ^ 2)
      ≤ ((25 + σ) * (wallK k / k) + (27 + σ) * (wallK k / k)) / Real.sqrt (1 - vRel 1 1 (1 / 2) ^
          2) :=
    div_le_div_of_nonneg_right (by nlinarith only [hA0, hv.2]) hs0
  obtain ⟨Aq, hAq⟩ : ∃ x : ℝ, x = ((25 + σ) * (wallK k / k) + (27 + σ) * (wallK k / k))
      / Real.sqrt (1 - vRel 1 1 (1 / 2) ^ 2) := ⟨_, rfl⟩
  obtain ⟨Bq, hBq⟩ : ∃ x : ℝ, x = vRel 1 1 (1 / 2) * ((25 + σ) * (wallK k / k) + (27 + σ) *
      (wallK k / k))
      / Real.sqrt (1 - vRel 1 1 (1 / 2) ^ 2) := ⟨_, rfl⟩
  rw [← hAq] at hA hB z1
  rw [← hBq] at hB z2
  refine ⟨z1.trans (by linarith only [hA, hq0, hσk]), z2.trans (by linarith only [hA, hB, hq0,
      hσk]),
    ?_, hμ', hρ', hm'⟩
  rw [mul_zero, sub_zero] at he'
  exact he'

end CSD.RecordLayer

end
