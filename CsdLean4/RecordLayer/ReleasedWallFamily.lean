/-
Copyright (c) 2026 Zayn Blore. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zayn Blore
-/
module

public import CsdLean4.RecordLayer.ReleasedWallRun
public import CsdLean4.RecordLayer.UnifiedWallSecondRelay

/-!
# The mid encounter releases a return packet, and the moving clock reads its arrival

**TERM-SCOPE(Hamiltonian)** — this module uses the *restricted* sense of "Hamiltonian";
`specs/TERMS.md` records what is backed and what is not.

**Category:** 7-SigmaLayer (the record layer). BACKLOG #447, RS8, stage 2 of the link owed after
UD-403: the statement for the family. Assumptions UA-18 and UA-22. Plan row UD-407 of
`specs/unified-record-spacetime-plan.md` (control and the undilated factor: UD-408); the route is
`specs/future-work.md` §9.6, criteria 1, 2 (with the control of the release), 3, 6 and 7.

Stage 1 (`RecordLayer/TwoSiteRelay.lean`) has a clock at rest at the quarter turn that reads
the messenger's arrival. Here that encounter does something: it releases a second light packet,
which rests at the quarter turn until then and afterwards runs back towards the moving clock.
A pointer of the moving clock, gated by "the released packet is not near me", stops when the
packet arrives. So the moving clock holds a reading of an event at another place, brought to it
by a carrier that the event launched.

* `WMi`, `WDi`, `famDirac`, `famDevice` — the family's carriers;
* `relTa`, `relTb`, `relTc`, `relTz`, `relTA`, `relTB`, `relTC`, `relWindow` — the times and the
  release window;
* `relT0`, `relFamClock`, `zone_beyond_conditions` — the control's messenger, the released clock
  of the run, and the angle condition of a messenger beyond a zone;
* `relEventP`, `relHa`, `relGm`, `relWallRunAt` — the arena's run;
* ★★★ `released_wall_histories` (UD-409) — the two pointers' displacements are gated histories at
  the family's gate times, with the control's, and any two counts within their errors satisfy
  the comparisons below. The displacements do not mention an arena, so
  `RecordLayer/ReleasedRadarFamily.lean` reads them on a larger one;
* ★★★ `released_wall_family` — **for every `k ≥ 100` and every ring with `4Q` sites: the mid
  clock's count `N_b` and the moving clock's count `N_c` are counts of one run, and
  `|N_c · 2π/Δ − (2 √(1 − v²)/(1 + v)) · N_b · 2π/Δ| ≤ 75 K/k`.** Against the mid clock's
  reading `N_b · 2π/Δ`, about `(π/2) K`, the error is at most `48/k`. **For `k ≥ 1000` the same
  comparison without the factor `√(1 − v²)` fails**: `|N_c · 2π/Δ − (2/(1 + v)) · N_b · 2π/Δ|`
  is more than `75 K/k`. **The control, on the same arena with the same strengths, clocks and
  return packet**: with the messenger prepared `2000 δ` beyond the mid clock and moving away,
  up to the flow time `3K` the released clock is `0`, and at every such time `t` the moving
  clock's pointer has a count within `7/2` ticks of `R_B t/2π`.

## Exact scope

* **The velocity `v` is the lattice's band velocity and is in the statement as a number.** The
  theorem compares two counts through the factor that the boost by `v` gives. It does not read
  `v` from the records; the wall run does that for its own event (UD-305).
* **A clock with no dilation fails from `k = 1000`**, not from `k = 100`: the two right sides
  differ by `(2 (1 − √(1 − v²))/(1 + v)) · N_b · 2π/Δ ≥ 0.177 K`, and `2 · 75 K/k` is below that
  only for large `k`. The statement excludes the undilated factor with the same `v`; it does
  not exclude every other pair of a velocity and a rate.
* **The control changes the messenger's preparation only.** It says that the released clock is
  `0` up to `3K` and that the moving clock's pointer goes on counting: at each `t ≤ 3K` its
  count is the clock's own, within `7/2` ticks. The reading windows of the main statement are
  shorter than a tick, so the two runs are not compared at one flow time; the main run's count
  in its window is the count at the arrival, the control's count at `3K` is the count at `3K`.
  The control says nothing about the mid clock's pointer, and nothing after `3K`, when the
  messenger returns from the far wall.
* **The moving clock's emission is the start of the run.** Its count runs from the start; no
  pointer reads an emission. The moving clock turns at the near wall shortly after the start,
  as in the wall family.
* **The event is the messenger's entry into a zone** of half-width `1000 δ` about the mid clock,
  `δ = 1/(10⁵ k)`: a hundredth of `1/k` of the half chain, not a contact. The moving clock's gate
  is `3000 δ` wide, to hold the uncertainty of the release.
* **The return packet is prepared at the mid site**, at rest. The mid clock and the moving clock
  are set by their preparation.
* **One start**: the three pointers at `(1/12, 0)`, on the fibres where the two further profiles
  vanish; product rays. No open set.
* **The far wall's clock is not in this arena.** The mid event is read by both observers here,
  the far event in the wall family; the two events read by both observers in one run are owed.
* The strengths of the two clocks' pointers exist and are not given by a formula; the event
  pointer's strength is `1/(16 K)`. `1 + 1` dimensions.

References: `specs/BACKLOG.md` #447 (RS8); `specs/unified-record-spacetime-plan.md` (UA-18, UA-22,
UO-27, UO-30, §9.6, UD-201 to UD-205, UD-305, UD-404, UD-405, UD-406);
`RecordLayer/ReleasedWallRun.lean` (`relWall_first_shift`, `relWall_second_shift`,
`relClock_bounds`, `relClock_eq_zero_of_obs_le`, `wall_released_gate_weight_at`,
`released_apart`, `released_near`);
`RecordLayer/ReleasedCascade.lean` (`relCascade_flow`); `RecordLayer/PathGateHistory.lean`
(`isGatedHistory_pathShift`, `isGatedHistory_pathShift_open`);
    `RecordLayer/UnifiedWallRelay.lean` (`wall_relay_history`);
`RecordLayer/UnifiedWallSecondRelay.lean` (`wall_relay_gate_weight_at`);
`RecordLayer/UnifiedWallOrbits.lean` (`wall_moving_clock_swing_fine`);
`RecordLayer/UnifiedEventTimes.lean` (`wall_observer_clock_rate_relation`);
`RecordLayer/UnifiedRadarFamily.lean` (`radar_family_rates`, `radar_family_all_conditions`);
`specs/future-work.md`.
-/

@[expose] public section

noncomputable section

open CSD.CV CSD.SigmaLayer CSD.LF4 Projectivization Matrix.UnitaryGroup MeasureTheory
open NormedSpace Set
open scoped Manifold ContDiff Matrix Matrix.Norms.L2Operator LinearAlgebra.Projectivization
open scoped Topology Kronecker

namespace CSD.RecordLayer

/-! ### The carriers, the times and the window of the family -/

/-- The index of a light packet on the ring. -/
abbrev WMi (M : ℕ) : Type := ZMod (M + 1) × Fin 2

/-- The index of a clock on the ring. -/
abbrev WDi (M : ℕ) : Type := (ZMod (M + 1) × Fin 2) × Fin 2

/-- The family's light packet's Hamiltonian. -/
abbrev famDirac (k M : ℕ) : Matrix (WMi M) (WMi M) ℂ :=
  diracHam (L := M + 1) (ringHop (1200 * wallN k * wallN k) M) (wallMu k)

/-- The family's clock's Hamiltonian. -/
abbrev famDevice (k M : ℕ) : Matrix (WDi M) (WDi M) ℂ :=
  deviceHam (L := M + 1) (ringHop (1200 * wallN k * wallN k) M) 1 (1 + wallGap k)

theorem famDirac_isHermitian (k M : ℕ) : (famDirac k M).IsHermitian :=
  diracHam_isHermitian (L := M + 1) (ringHop (1200 * wallN k * wallN k) M) (wallMu k)

theorem famDevice_isHermitian (k M : ℕ) : (famDevice k M).IsHermitian :=
  deviceHam_isHermitian (L := M + 1) (ringHop (1200 * wallN k * wallN k) M) 1 (1 + wallGap k)

/-- **The mid clock's gate begins to close**: the messenger is `1003 δ` short of the zone's
centre. -/
def relTa (k M : ℕ) : ℝ :=
  (Real.pi / 2 - 1000 * wallDelta k - 3 * wallDelta k - radarRateB k * radarTau k M) / radarRateA k

/-- **The mid clock's reading window opens.** -/
def relTb (k M : ℕ) : ℝ :=
  (Real.pi / 2 - 1000 * wallDelta k + 2 * wallDelta k - radarRateB k * radarTau k M) / radarRateA k

/-- **The mid clock's reading window closes.** -/
def relTc (k M : ℕ) : ℝ :=
  (Real.pi / 2 + 1000 * wallDelta k - 2 * wallDelta k - radarRateB k * radarTau k M) / radarRateA k

/-- **The release is complete**: the messenger is at the zone's centre. -/
def relTz (k M : ℕ) : ℝ := (Real.pi / 2 - radarRateB k * radarTau k M) / radarRateA k

/-- **The moving clock's gate begins to close.** -/
def relTA (k : ℕ) : ℝ := (Real.pi - 5000 * wallDelta k) / (radarRateA k + radarRateB k)

/-- **The moving clock's reading window opens.** -/
def relTB (k : ℕ) : ℝ := (Real.pi - 2000 * wallDelta k) / (radarRateA k + radarRateB k)

/-- **The moving clock's reading window closes.** -/
def relTC (k : ℕ) : ℝ := (Real.pi + 1000 * wallDelta k) / (radarRateA k + radarRateB k)

/-- **The release window** of the event pointer's moving angle: shut up to `50 δ` past its
start `1/12`, open from `100 δ` to a half turn past it. -/
def relWindow (k : ℕ) : ℝ → ℝ :=
  arcWindow (1 / 12 + 3 / 8) (3 / 8 - 50 * wallDelta k) (3 / 8 - 100 * wallDelta k)

/-- **The control's messenger**: prepared `2000 δ` beyond the mid clock, moving away from it. -/
def relT0 (k : ℕ) : ℝ := (Real.pi / 2 + 2000 * wallDelta k) / radarRateA k

/-- **The released clock of the family's run**: by `relCascade_flow` the return packet at the
flow time `t` is at its free state of this time. It is the time for which the event pointer's
window has been open. -/
def relFamClock (k M : ℕ) (m : GenArena (WMi M)) (qa qb : GenArena (WDi M)) (t : ℝ) : ℝ :=
  relClock (compositeH_isHermitian (famDirac_isHermitian k M)
      (compositeH_isHermitian (famDevice_isHermitian k M) (famDevice_isHermitian k M)))
    (coincProj_isHermitian (Prod.fst : WMi M → ZMod (M + 1))
      (fun k' : WDi M × WDi M => (fun x : WDi M => x.1.1) k'.1)
      (wallNear (M + 1) (1000 * wallDelta k)))
    (scaledTrainF_periodic (1 / (16 * wallK k)))
    (arcWindow (1 / 12 + 3 / 8) (3 / 8 - 50 * wallDelta k) (3 / 8 - 100 * wallDelta k)) 1
    (prodRay m (prodRay qa qb)) (1 / 12) (0 : AddCircle (1 : ℝ)) t

/-- **A messenger beyond a zone.** At an angle `θ` between `d + w + 3δ` and
`2π − d − w − 3δ` the messenger is more than `w + 2δ` from the site at `d` both ways round. -/
theorem zone_beyond_conditions {θ d δ w : ℝ} (hδ : 0 < δ) (hw : 2 * δ ≤ w) (hd : 0 ≤ d)
    (h1 : d + w + 3 * δ ≤ θ) (h2 : θ ≤ 2 * Real.pi - d - w - 3 * δ) :
    Real.cos (θ - d) < Real.cos (w + 2 * δ) ∧ Real.cos (θ + d) < Real.cos (w + 2 * δ) :=
  ⟨cos_lt_cos_of_between (by linarith only [hδ, hw]) (by linarith only [h1, hδ])
      (by linarith only [h2, hδ, hd]),
    cos_lt_cos_of_between (by linarith only [hδ, hw]) (by linarith only [h1, hδ, hd])
      (by linarith only [h2, hδ])⟩

/-- The event's relation: the messenger is within `1000 δ` of the mid clock. -/
abbrev relEventP (k M : ℕ) : Matrix (WMi M × (WDi M × WDi M)) (WMi M × (WDi M × WDi M)) ℂ :=
  coincProj (Prod.fst : WMi M → ZMod (M + 1))
    (fun k' : WDi M × WDi M => (fun x : WDi M => x.1.1) k'.1) (wallNear (M + 1) (1000 * wallDelta
        k))

/-- The earlier carriers' Hamiltonian: the messenger and the two clocks, uncoupled. -/
abbrev relHa (k M : ℕ) : Matrix (WMi M × (WDi M × WDi M)) (WMi M × (WDi M × WDi M)) ℂ :=
  compositeH (famDirac k M) (compositeH (famDevice k M) (famDevice k M))

/-- The two further pointers' observables, with the strengths `gB`, `gC`. -/
abbrev relGm (k M : ℕ) (gB gC : ℝ) :
    ℕ → Matrix ((WMi M × (WDi M × WDi M)) × WMi M) ((WMi M × (WDi M × WDi M)) × WMi M) ℂ :=
  relWallDrive (Prod.fst : WMi M → ZMod (M + 1)) (fun x : WDi M => x.1.1)
    (fun x : WDi M => x.1.1) (Prod.fst : WMi M → ZMod (M + 1))
    (fun s s' => ¬ wallNear (M + 1) (1000 * wallDelta k) s s')
    (fun s s' => ¬ wallNear (M + 1) (3000 * wallDelta k) s' s)
    (levelSwap (WMi M)) (levelSwap (WMi M)) gB gC

/-- **The run of the released wall arena**, from the start `(1/12, 0)` of the three pointers:
the messenger `m`, the mid clock `qa`, the moving clock `qb` and the return packet `r`. The
event pointer reads "the messenger is within `1000 δ` of the mid clock" with the strength
`1/(16 K)`, and its window releases the return packet. Pointer `1` is the mid clock's, gated
by the complement of that relation. Pointer `2` is the moving clock's, gated by "the return
packet is not within `3000 δ` of the moving clock". -/
def relWallRunAt (k M : ℕ) (gB gC : ℝ) {D : ℕ}
    (e : (WMi M × (WDi M × WDi M)) × WMi M ≃ Fin (D + 1))
    (m r : GenArena (WMi M)) (qa qb : GenArena (WDi M)) (s : ℝ) : Tower D 2 :=
  cascadeFlow
    (contMDiff_relBase e (relHa k M) (relEventP k M) (famDirac k M)
      (scaledTrainF_periodic (1 / (16 * wallK k)))
      (arcWindow_periodic (1 / 12 + 3 / 8) (3 / 8 - 50 * wallDelta k) (3 / 8 - 100 * wallDelta k))
      (contDiff_scaledTrainF (1 / (16 * wallK k)))
      (contDiff_arcWindow (1 / 12 + 3 / 8) (3 / 8 - 50 * wallDelta k) (3 / 8 - 100 * wallDelta
          k)) 1 r)
    (contMDiff_relDrive e (relGm k M gB gC))
    (scaledTrainF_periodic 1) (contDiff_scaledTrainF 1) 2 s
    (gatedStart D 2 (idxArenaEquiv e (prodRay (prodRay m (prodRay qa qb)) r))
      (fun _ => ((((1 / 12 : ℝ) : CircleFibre)), (0 : AddCircle (1 : ℝ)))))

set_option maxHeartbeats 6400000 in
/-- ★★★ **The histories of the released wall family's pointers, and the arithmetic of their
counts.** For every `k ≥ 100` and every ring with `M + 1 = 4Q` sites, `M ≥ 210000 N³`: there are
packets and strengths such that

* the mid clock's gated displacement (a two-carrier `coincShift`) is a gated history that
  closes at `relTa`, with the reading window `[relTb, relTc]`;
* the moving clock's gated displacement along the return packet read at the released clock
  `relFamClock` (a `pathShift`) is a gated history that closes at `relTA`, with the reading
  window `[relTB, relTC]`;
* for the control's messenger, at every `T ≤ 3K` the released clock is `0` and the moving
  clock's displacement is a gated history that has not closed by `T`;
* the two reading windows end by `8K`, the two histories' errors are at most `1/100`, and each
  displacement moves by at most `1/100` while its gate is closed (the margins that
  `RecordLayer/ReleasedWallOpen.lean` uses);
* any two counts within the gated errors of `R₀ · relTa` and `R_B · relTA` plus a slack
  `σ ≤ 1` satisfy the comparison of `released_wall_family` within `(75 + 3σ) K/k`, fail the
  undilated one from `k = 1000`, and are within `(25 + σ) K/k` and `(30 + σ) K/k` of the rest
  time `(π/2) K` of the mid event and of the moving clock's proper time
  `√(1 − v²) · πK/(1 + v)` of the arrival.

The displacements are functions of the flow time that do not mention an arena: any run whose
pointers follow them has these counts (`IsGatedHistory.exists_count`). -/
theorem released_wall_histories {k : ℕ} (hk : 100 ≤ k) {M Q : ℕ}
    (hM : 210000 * wallN k ^ 2 * wallN k ≤ M) (hQ : M + 1 = 4 * Q) :
    ∃ (hψ : oddWall (L := M + 1) 1 (wallMu k) (ringLen (1200 * wallN k * wallN k))
          (Finset.Ico (600 * (wallN k : ℤ) * wallN k) (600 * (wallN k : ℤ) * wallN k + wallN k))
          (flatAmpN (wallN k)) (radarRateB k * radarTau k M / radarRateA k) ≠ 0)
      (hψ0 : oddWall (L := M + 1) 1 (wallMu k) (ringLen (1200 * wallN k * wallN k))
          (Finset.Ico (600 * (wallN k : ℤ) * wallN k) (600 * (wallN k : ℤ) * wallN k + wallN k))
          (flatAmpN (wallN k)) (relT0 k) ≠ 0)
      (hψR : oddWall (L := M + 1) 1 (wallMu k) (ringLen (1200 * wallN k * wallN k))
          (Finset.Ico (600 * (wallN k : ℤ) * wallN k) (600 * (wallN k : ℤ) * wallN k + wallN k))
          (flatAmpN (wallN k)) (-(Real.pi / 2) / radarRateA k) ≠ 0)
      (gB gC : ℝ)
      (hΨB : devicePacket (L := M + 1) (ringHop (1200 * wallN k * wallN k) M) 1
        (1 + wallGap k) (wallWindow (wallN k) ∪ negWin (wallWindow (wallN k)))
        (oddExt (wallWindow (wallN k)) (flatAmpN (wallN k)))
        (-(Real.pi / (2 * ringRate (1200 * wallN k * wallN k) M 0 (wallGap k)))) ≠ 0)
      (hΨC : devicePacket (L := M + 1) (ringHop (1200 * wallN k * wallN k) M) 1
        (1 + wallGap k) (flatWindow (wallN k) (wallN k) ∪ negWin (flatWindow (wallN k) (wallN k)))
        (oddExt (flatWindow (wallN k) (wallN k)) (flatAmpN (wallN k)))
        (-(Real.pi / (2 * ringRate (1200 * wallN k * wallN k) M (1 / 2) (wallGap k)))) ≠ 0),
      0 < gB ∧ 0 < gC
      ∧ IsGatedHistory
          (coincShift (famDirac_isHermitian k M) (famDevice_isHermitian k M)
            (gateOp (Prod.fst : WMi M → ZMod (M + 1)) (fun x : WDi M => x.1.1)
              (fun k' k'' => ¬ wallNear (M + 1) (1000 * wallDelta k) k' k'') (levelSwap (WMi M)))
                  (-gB)
            (chainRay _ hψ) (deviceRay (deviceShift (((Q : ℕ) : ZMod (M + 1))) _)
                (deviceShift_ne_zero _ hΨB)))
          (ringRate (1200 * wallN k * wallN k) M 0 (wallGap k))
          (1 / (24 * (k : ℝ)) + 2 * gB * (1 / (500 * (k : ℝ))) * relTa k M) (2 * gB)
          (relTa k M) (relTb k M) (relTc k M)
      ∧ IsGatedHistory
          (pathShift (gateOp (Prod.fst : WMi M → ZMod (M + 1)) (fun x : WDi M => x.1.1)
              (fun k' k'' => ¬ wallNear (M + 1) (3000 * wallDelta k) k' k'') (levelSwap (WMi M)))
                  (-gC)
            fun s => prodRay (arenaKick (idxFreeU (famDirac_isHermitian k M)
                (relFamClock k M (chainRay _ hψ) (deviceRay (deviceShift (((Q : ℕ) : ZMod (M +
                    1))) _) (deviceShift_ne_zero _ hΨB)) (deviceRay _ hΨC) s)) (chainRay _ hψR))
              (arenaKick (idxFreeU (famDevice_isHermitian k M) s) (deviceRay _ hΨC)))
          (ringRate (1200 * wallN k * wallN k) M (1 / 2) (wallGap k))
          (1 / (24 * (k : ℝ)) + 2 * gC * (1 / (500 * (k : ℝ))) * relTA k) (2 * gC)
          (relTA k) (relTB k) (relTC k)
      ∧ (∀ T, 0 ≤ T → T ≤ 3 * wallK k →
          relFamClock k M (chainRay _ hψ0) (deviceRay (deviceShift (((Q : ℕ) : ZMod (M + 1))) _)
              (deviceShift_ne_zero _ hΨB)) (deviceRay _ hΨC) T = 0
          ∧ IsGatedHistory
            (pathShift (gateOp (Prod.fst : WMi M → ZMod (M + 1)) (fun x : WDi M => x.1.1)
              (fun k' k'' => ¬ wallNear (M + 1) (3000 * wallDelta k) k' k'') (levelSwap (WMi M)))
                  (-gC)
            fun s => prodRay (arenaKick (idxFreeU (famDirac_isHermitian k M)
                (relFamClock k M (chainRay _ hψ0) (deviceRay (deviceShift (((Q : ℕ) : ZMod (M +
                    1))) _) (deviceShift_ne_zero _ hΨB)) (deviceRay _ hΨC) s)) (chainRay _ hψR))
              (arenaKick (idxFreeU (famDevice_isHermitian k M) s) (deviceRay _ hΨC)))
            (ringRate (1200 * wallN k * wallN k) M (1 / 2) (wallGap k))
            (1 / (24 * (k : ℝ)) + 2 * gC * (1 / (500 * (k : ℝ))) * T) (2 * gC) T T T)
      ∧ relTc k M ≤ 8 * wallK k ∧ relTC k ≤ 8 * wallK k
      ∧ 1 / (24 * (k : ℝ)) + 2 * gB * (1 / (500 * (k : ℝ))) * relTa k M ≤ 1 / 100
      ∧ 1 / (24 * (k : ℝ)) + 2 * gC * (1 / (500 * (k : ℝ))) * relTA k ≤ 1 / 100
      ∧ (∀ s t, relTb k M ≤ s → s ≤ t → t ≤ relTc k M →
          |coincShift (famDirac_isHermitian k M) (famDevice_isHermitian k M)
            (gateOp (Prod.fst : WMi M → ZMod (M + 1)) (fun x : WDi M => x.1.1)
              (fun k' k'' => ¬ wallNear (M + 1) (1000 * wallDelta k) k' k'') (levelSwap (WMi M)))
                  (-gB)
            (chainRay _ hψ) (deviceRay (deviceShift (((Q : ℕ) : ZMod (M + 1))) _)
                (deviceShift_ne_zero _ hΨB)) t
            - coincShift (famDirac_isHermitian k M) (famDevice_isHermitian k M)
            (gateOp (Prod.fst : WMi M → ZMod (M + 1)) (fun x : WDi M => x.1.1)
              (fun k' k'' => ¬ wallNear (M + 1) (1000 * wallDelta k) k' k'') (levelSwap (WMi M)))
                  (-gB)
            (chainRay _ hψ) (deviceRay (deviceShift (((Q : ℕ) : ZMod (M + 1))) _)
                (deviceShift_ne_zero _ hΨB)) s| ≤ 1 / 100)
      ∧ (∀ s t, relTB k ≤ s → s ≤ t → t ≤ relTC k →
          |pathShift (gateOp (Prod.fst : WMi M → ZMod (M + 1)) (fun x : WDi M => x.1.1)
              (fun k' k'' => ¬ wallNear (M + 1) (3000 * wallDelta k) k' k'') (levelSwap (WMi M)))
                  (-gC)
            (fun s => prodRay (arenaKick (idxFreeU (famDirac_isHermitian k M)
                (relFamClock k M (chainRay _ hψ) (deviceRay (deviceShift (((Q : ℕ) : ZMod (M +
                    1))) _) (deviceShift_ne_zero _ hΨB)) (deviceRay _ hΨC) s)) (chainRay _ hψR))
              (arenaKick (idxFreeU (famDevice_isHermitian k M) s) (deviceRay _ hΨC))) t
            - pathShift (gateOp (Prod.fst : WMi M → ZMod (M + 1)) (fun x : WDi M => x.1.1)
              (fun k' k'' => ¬ wallNear (M + 1) (3000 * wallDelta k) k' k'') (levelSwap (WMi M)))
                  (-gC)
            (fun s => prodRay (arenaKick (idxFreeU (famDirac_isHermitian k M)
                (relFamClock k M (chainRay _ hψ) (deviceRay (deviceShift (((Q : ℕ) : ZMod (M +
                    1))) _) (deviceShift_ne_zero _ hΨB)) (deviceRay _ hΨC) s)) (chainRay _ hψR))
              (arenaKick (idxFreeU (famDevice_isHermitian k M) s) (deviceRay _ hΨC))) s| ≤ 1 / 100)
      ∧ ∀ σ : ℝ, 0 ≤ σ → σ ≤ 1 → ∀ Nb Nc : ℕ,
          |(Nb : ℝ) * (2 * Real.pi) - ringRate (1200 * wallN k * wallN k) M 0 (wallGap k) * relTa
              k M|
              ≤ 2 * Real.pi * (3 * (2 * gB) * (relTb k M - relTa k M) + 7 / 2) + σ →
          |(Nc : ℝ) * (2 * Real.pi) - ringRate (1200 * wallN k * wallN k) M (1 / 2) (wallGap k) *
              relTA k|
              ≤ 2 * Real.pi * (3 * (2 * gC) * (relTB k - relTA k) + 7 / 2) + σ →
          |(Nc : ℝ) * (2 * Real.pi) / wallGap k
                - 2 * Real.sqrt (1 - vRel 1 1 (1 / 2) ^ 2) / (1 + vRel 1 1 (1 / 2))
                  * ((Nb : ℝ) * (2 * Real.pi) / wallGap k)|
              ≤ (75 + 3 * σ) * (wallK k / k)
            ∧ (1000 ≤ k → (75 + 3 * σ) * (wallK k / k)
              < |(Nc : ℝ) * (2 * Real.pi) / wallGap k
                - 2 / (1 + vRel 1 1 (1 / 2)) * ((Nb : ℝ) * (2 * Real.pi) / wallGap k)|)
            ∧ |(Nb : ℝ) * (2 * Real.pi) / wallGap k - Real.pi / 2 * wallK k|
              ≤ (25 + σ) * (wallK k / k)
            ∧ |(Nc : ℝ) * (2 * Real.pi) / wallGap k
                - Real.sqrt (1 - vRel 1 1 (1 / 2) ^ 2) * (Real.pi * wallK k / (1 + vRel 1 1 (1 /
                    2)))|
              ≤ (30 + σ) * (wallK k / k) := by
  have hk1 : 1 ≤ k := by omega
  have hX : (100 : ℝ) ≤ k := by exact_mod_cast hk
  have hX0 : (0 : ℝ) < k := by linarith only [hX]
  have hπ3 := Real.pi_gt_three
  have hπ4 := Real.pi_lt_d2
  obtain ⟨hK0, hKX, hΔK, ha1, ha2, hb1, hb2, hb3, hb4, hR1, hR2⟩ := radar_family_rates hk M
  obtain ⟨c_b₂, c_21, c_2a, c_fast, c_τ, c_δ, c_δπ, c_start, c_η, c_lev⟩ :=
    radar_family_gate_conditions hk M
  obtain ⟨s5, sR, sM, sτ, st₀, sHB, sHA, sclB, sclA, sband⟩ := radar_family_all_conditions hk M
  have hb₁0 : 0 < radarRateB k := c_b₂.trans_le c_21
  have ha0 : 0 < radarRateA k := by linarith only [c_2a, hb₁0]
  have hφ0 : 0 ≤ radarRateB k * radarTau k M := mul_nonneg hb₁0.le c_τ
  have ht₀ : radarRateA k * (radarRateB k * radarTau k M / radarRateA k) = radarRateB k *
      radarTau k M := mul_div_cancel₀ _ ha0.ne'
  have ht₀0 : 0 ≤ radarRateB k * radarTau k M / radarRateA k := div_nonneg hφ0 ha0.le
  have htR : radarRateA k * (-(Real.pi / 2) / radarRateA k) = -(Real.pi / 2) := mul_div_cancel₀ _
      ha0.ne'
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
  have hwall : ∀ t : ℝ, oddWall (L := M + 1) 1 (wallMu k) (ringLen (1200 * wallN k * wallN k))
          (Finset.Ico (600 * (wallN k : ℤ) * wallN k) (600 * (wallN k : ℤ) * wallN k + wallN k))
          (flatAmpN (wallN k)) (t) ≠ 0 := by
    intro t
    have hnorm := chainInner_icoWall (M := M) hNpos hNpos hμ0 hlo hhi hp₀ hWD t
    intro h0
    rw [h0] at hnorm
    simp [chainInner] at hnorm
  have hψ := hwall (radarRateB k * radarTau k M / radarRateA k)
  have hψR := hwall (-(Real.pi / 2) / radarRateA k)
  have hQpos : 0 < Q := by omega
  have hQ' : (0 : ℝ) < Q := by exact_mod_cast hQpos
  have hφB : (0 : ℝ) + 2 * Real.pi * (ZMod.val (((Q : ℕ) : ZMod (M + 1))))
      / ((M + 1 : ℕ) : ℝ) = Real.pi / 2 := by
    rw [ZMod.val_natCast_of_lt (by omega), hQ]
    push_cast
    field_simp
    ring
  have hRA : ringRate (1200 * wallN k * wallN k) M 0 (wallGap k) = wallGap k := ringRate_zero _ _
      hΔ0.le
  have hRB0 : 0 < ringRate (1200 * wallN k * wallN k) M (1 / 2) (wallGap k) := by linarith only
      [hR1, hΔ0]
  have hcos : Real.cos (wallDelta k) < 1 := by
    have h := Real.cos_lt_cos_of_nonneg_of_le_pi le_rfl
      (by linarith only [c_δπ, c_δ] : wallDelta k ≤ Real.pi) c_δ
    rw [Real.cos_zero] at h
    exact h
  have h24 : 1 / (24 * (k : ℝ)) ≤ 1 / 2400 := by
    rw [div_le_div_iff₀ (by positivity) (by norm_num)]
    linarith only [hX]
  have hδs : wallDelta k ≤ 1 / 10 ^ 7 := by
    unfold wallDelta
    rw [div_le_div_iff₀ (by positivity) (by norm_num)]
    linarith only [hX]
  have hτA0 : 0 ≤ Real.pi / (2 * ringRate (1200 * wallN k * wallN k) M 0 (wallGap k)) := by
    rw [hRA]
    exact div_nonneg Real.pi_pos.le (by linarith only [hΔ0])
  have hτAK : Real.pi / (2 * ringRate (1200 * wallN k * wallN k) M 0 (wallGap k)) ≤ wallK k := by
    rw [hRA, div_le_iff₀ (by linarith only [hΔ0])]
    nlinarith only [hΔK, hX, Real.pi_lt_four]
  have hε0 : (0 : ℝ) ≤ 1 / (500 * (k : ℝ)) := by positivity
  have hε1 : (1 : ℝ) / (500 * (k : ℝ)) ≤ 1 / 50000 := by
    rw [div_le_div_iff₀ (by positivity) (by norm_num)]
    linarith only [hX]
  have hbud : ∀ t t' : ℝ, |t| ≤ 10 * wallK k → |t'| ≤ 10 * wallK k →
      4 * lightBudget (wallN k) (wallN k) (wallMu k) t
        + 4 * lightBudget (wallN k) (wallN k) 1 t'
        ≤ 1 / (500 * (k : ℝ)) * (1 - Real.cos (wallDelta k)) := by
    intro t t' b1 b2
    have v := (wall_values hk1 b1 b2).1
    have hc0 : 0 ≤ 1 - Real.cos (wallDelta k) := by linarith only [hcos]
    have hle : 1 / (1000 * (k : ℝ)) ≤ 1 / (500 * (k : ℝ)) := by
      rw [div_le_div_iff₀ (by positivity) (by positivity)]
      linarith only [hX0]
    exact v.trans (mul_le_mul_of_nonneg_right hle hc0)
  -- the messenger's rate
  have hinv2 : (1 : ℝ) / (k : ℝ) ^ 2 ≤ 1 / 10000 := by
    rw [div_le_div_iff₀ (by positivity) (by norm_num)]
    nlinarith only [hX]
  have hinv0 : (0 : ℝ) ≤ 1 / (k : ℝ) ^ 2 := by positivity
  have haK : 1 - 2 * (1 / (k : ℝ) ^ 2) ≤ radarRateA k * wallK k := by
    have := (div_le_iff₀ hK0).1 ha1
    have e : (2 : ℝ) / (k : ℝ) ^ 2 = 2 * (1 / (k : ℝ) ^ 2) := by ring
    rw [e] at this
    exact this
  have haK1 : radarRateA k * wallK k ≤ 1 := (le_div_iff₀ hK0).1 ha2
  have hinvA1 : wallK k ≤ 1 / radarRateA k := by
    rw [le_div_iff₀ ha0]
    linarith only [haK1, mul_comm (wallK k) (radarRateA k)]
  have hinvA2 : 1 / radarRateA k ≤ wallK k * (1 + 3 * (1 / (k : ℝ) ^ 2)) := by
    rw [div_le_iff₀ ha0]
    have e : wallK k * (1 + 3 * (1 / (k : ℝ) ^ 2)) * radarRateA k
        = radarRateA k * wallK k * (1 + 3 * (1 / (k : ℝ) ^ 2)) := by ring
    rw [e]
    nlinarith only [haK, hinv2, hinv0]
  have hbK : radarRateB k * wallK k = vRel 1 1 (1 / 2) := radarRateB_mul_wallK hk1
  have hv := vRel_half_one
  have hv2 := two_fifths_le_vRel_half_one
  -- the start angle is small
  have hτk : radarTau k M ≤ Real.pi * (wallK k / k) := by
    unfold radarTau
    rw [div_le_iff₀ (by linarith only [hRB0])]
    have e : Real.pi * (wallK k / k) * (2 * ringRate (1200 * wallN k * wallN k) M (1 / 2)
        (wallGap k))
        = Real.pi * (2 * (ringRate (1200 * wallN k * wallN k) M (1 / 2) (wallGap k) * wallK k) /
            k) := by ring
    rw [e]
    have h1 : wallGap k * wallK k / 2 ≤ ringRate (1200 * wallN k * wallN k) M (1 / 2) (wallGap k)
        * wallK k := by nlinarith only [hR1, hK0]
    rw [hΔK] at h1
    have h2 : (1 : ℝ) ≤ 2 * (ringRate (1200 * wallN k * wallN k) M (1 / 2) (wallGap k) * wallK k)
        / k := by
      rw [le_div_iff₀ hX0]
      linarith only [h1]
    nlinarith only [h2, Real.pi_pos]
  have hφs : radarRateB k * radarTau k M ≤ 3 / 2 * (1 / (k : ℝ)) := by
    have h1 : radarRateB k * radarTau k M ≤ radarRateB k * (Real.pi * (wallK k / k)) :=
      mul_le_mul_of_nonneg_left hτk hb₁0.le
    have e : radarRateB k * (Real.pi * (wallK k / k)) = Real.pi * (radarRateB k * wallK k) * (1 /
        k) := by ring
    rw [e, hbK] at h1
    have h2 : Real.pi * vRel 1 1 (1 / 2) ≤ 3 / 2 := by nlinarith only [hv.1, hv.2, hπ4]
    have hk0 : (0 : ℝ) ≤ 1 / (k : ℝ) := by positivity
    nlinarith only [h1, h2, hk0]
  have hφ10 : radarRateB k * radarTau k M ≤ 1 / 10 := by
    have : (1 : ℝ) / (k : ℝ) ≤ 1 / 100 := by
      rw [div_le_div_iff₀ hX0 (by norm_num)]
      linarith only [hX]
    linarith only [hφs, this]
  -- the mid clock's times
  have hzone := zone_relay_conditions (d := Real.pi / 2) (w := 1000 * wallDelta k) ha0 c_δ
    (by linarith only [c_δ]) hφ0 (by linarith only [Real.pi_pos])
    (by linarith only [hδs, hπ3, c_δ])
  obtain ⟨apB, nrB⟩ := hzone
  have hang : ∀ s : ℝ, wallAngle (wallN k) (wallN k) (wallMu k) (1 / 2) (radarRateB k * radarTau
      k M / radarRateA k + s)
      = radarRateB k * radarTau k M + radarRateA k * s := fun s => by
    show radarRateA k * (radarRateB k * radarTau k M / radarRateA k + s) = _
    rw [mul_add, ht₀]
  have ta0 : 0 ≤ relTa k M := by
    unfold relTa
    exact div_nonneg (by linarith only [hφ10, hδs, hπ3, c_δ]) ha0.le
  have tab : relTa k M ≤ relTb k M := by
    unfold relTa relTb
    exact div_le_div_of_nonneg_right (by linarith only [c_δ]) ha0.le
  have tbz : relTb k M ≤ relTz k M := by
    unfold relTb relTz
    exact div_le_div_of_nonneg_right (by linarith only [c_δ]) ha0.le
  have tzc : relTz k M ≤ relTc k M := by
    unfold relTz relTc
    exact div_le_div_of_nonneg_right (by linarith only [c_δ]) ha0.le
  have tcK : relTc k M ≤ 2 * wallK k := by
    unfold relTc
    rw [div_le_iff₀ ha0]
    have : Real.pi / 2 + 1000 * wallDelta k - 2 * wallDelta k - radarRateB k * radarTau k M ≤ 16
        / 10 := by
      linarith only [hφ0, hδs, hπ4, c_δ]
    nlinarith only [this, haK, hinv2, hinv0, hK0]
  have tcA : relTc k M ≤ 8 * wallK k := by linarith only [tcK, hK0]
  have hata : radarRateA k * relTa k M
      = Real.pi / 2 - 1003 * wallDelta k - radarRateB k * radarTau k M := by
    unfold relTa
    rw [mul_div_cancel₀ _ ha0.ne']
    ring
  have hatz : radarRateA k * relTz k M = Real.pi / 2 - radarRateB k * radarTau k M := by
    unfold relTz
    rw [mul_div_cancel₀ _ ha0.ne']
  obtain ⟨gB, hΨB, hgB0, hgB5, hswB⟩ := far_wall_clock_swing_fine (j := k) (M := M) (by omega)
    hkN hNpos hM hΔ0 hΔ12 (((Q : ℕ) : ZMod (M + 1)))
  obtain ⟨gC, hΨC, hgC0, hgC5, hswC⟩ := wall_moving_clock_swing_fine (j := k) (M := M)
    (by omega) hkN hNpos hM hΔ0 hΔ12
  have hbudB : ∀ s, 0 ≤ s → s ≤ 8 * wallK k →
      4 * lightBudget (wallN k) (wallN k) (wallMu k) (radarRateB k * radarTau k M / radarRateA k
          + s)
        + 4 * lightBudget (wallN k) (wallN k) 1 (-(Real.pi / (2 * ringRate (1200 * wallN k *
            wallN k) M 0 (wallGap k))) + s)
        ≤ 1 / (500 * (k : ℝ)) * (1 - Real.cos (wallDelta k)) := by
    intro s hs0 hs
    refine hbud _ _ ?_ ?_
    · rw [abs_of_nonneg (by linarith only [ht₀0, hs0])]
      linarith only [st₀, hs, hK0]
    · rw [abs_le]
      constructor <;> linarith only [hτA0, hτAK, hs0, hs, hK0]
  have HB := wall_relay_history (j := k) hNpos hNpos hM hμ0 hμ1 hΔ0 hlo hhi hp₀ hWD
    (radarRateB k * radarTau k M / radarRateA k) (((Q : ℕ) : ZMod (M + 1))) hψ
    (w := 1000 * wallDelta k) (δ := wallDelta k) (ε := 1 / (500 * (k : ℝ)))
    (ta := relTa k M) (tb := relTb k M) (tc := relTc k M) c_δ.le hcos
    (by linarith only [c_δ]) (by linarith only [hδs, hπ3, c_δ]) hε0 ta0 tab (tbz.trans tzc)
    ((tab.trans (tbz.trans tzc)).trans (tcA.trans sHA))
    (fun s h0 h1 => hbudB s h0 (h1.trans tcA))
    (fun s h0 h1 => by
      rw [hφB, hang]
      exact apB s h0 h1)
    (fun s h0 h1 => by
      rw [hφB, hang]
      exact nrB s h0 h1)
    (by
      have := sclA _ ((tab.trans (tbz.trans tzc)).trans tcA)
      linarith only [this, h24])
    ((sclA _ (by linarith only [tcA, ta0, tab])).trans (by norm_num)) hgB0 hgB5 hΨB hswB
  -- the event's occupancy
  have hobs : ∀ s, 0 ≤ s → s ≤ 8 * wallK k →
      ((∀ _ : s ≤ relTa k M,
        arenaObs (coincProj (Prod.fst : WMi M → ZMod (M + 1)) (fun x : WDi M => x.1.1)
            (wallNear (M + 1) (1000 * wallDelta k)))
          (prodRay (arenaKick (idxFreeU (famDirac_isHermitian k M) s) (chainRay _ hψ))
            (arenaKick (idxFreeU (famDevice_isHermitian k M) s)
              (deviceRay (deviceShift (((Q : ℕ) : ZMod (M + 1))) _)
                (deviceShift_ne_zero _ hΨB)))) ≤ 1 / (500 * (k : ℝ)))
      ∧ (∀ _ : relTb k M ≤ s, ∀ _ : s ≤ relTc k M,
        1 - 1 / (500 * (k : ℝ)) ≤ arenaObs (coincProj (Prod.fst : WMi M → ZMod (M + 1))
            (fun x : WDi M => x.1.1) (wallNear (M + 1) (1000 * wallDelta k)))
          (prodRay (arenaKick (idxFreeU (famDirac_isHermitian k M) s) (chainRay _ hψ))
            (arenaKick (idxFreeU (famDevice_isHermitian k M) s)
              (deviceRay (deviceShift (((Q : ℕ) : ZMod (M + 1))) _)
                (deviceShift_ne_zero _ hΨB)))))) := by
    intro s hs0 hs8
    obtain ⟨w1, w2⟩ := wall_relay_gate_weight_at hNpos hNpos hM hμ0 hμ1 hΔ0 hlo hhi hp₀ hWD
      (radarRateB k * radarTau k M / radarRateA k) (-(Real.pi / (2 * ringRate (1200 * wallN k *
          wallN k) M 0 (wallGap k)))) (((Q : ℕ) : ZMod (M + 1))) hψ hΨB
      (w := 1000 * wallDelta k) (δ := wallDelta k) (ε := 1 / (500 * (k : ℝ))) (s := s) c_δ.le hcos
      (by linarith only [c_δ]) (by linarith only [hδs, hπ3, c_δ]) (hbudB s hs0 hs8)
    refine ⟨fun hsa => w1 ?_, fun hsb hsc => ?_⟩
    · rw [hφB, hang]
      exact apB s hs0 hsa
    · have h2 := w2 (by
        rw [hφB, hang]
        exact nrB s hsb hsc)
      have h3 := arenaObs_coincProj_add_not (Prod.fst : WMi M → ZMod (M + 1))
        (fun x : WDi M => x.1.1) (wallNear (M + 1) (1000 * wallDelta k))
        (prodRay (arenaKick (idxFreeU (famDirac_isHermitian k M) s) (chainRay _ hψ))
          (arenaKick (idxFreeU (famDevice_isHermitian k M) s)
            (deviceRay (deviceShift (((Q : ℕ) : ZMod (M + 1))) _)
              (deviceShift_ne_zero _ hΨB))))
      linarith only [h2, h3]
  -- the released clock
  have hgE0 : (0 : ℝ) < (1 / (16 * wallK k)) := by positivity
  have hφE : (scaledTrainF_periodic (1 / (16 * wallK k))).lift (0 : AddCircle (1 : ℝ)) = 0 :=
    scaledTrainF_lift_zero _
  have hdE : (scaledTrainF_periodic (1 / (16 * wallK k))).deriv_periodic.lift (0 : AddCircle (1 :
      ℝ))
      = -(1 / (16 * wallK k)) := scaledTrainF_deriv_lift_zero _
  have hev : ∀ s : ℝ,
      arenaObs (relEventP k M)
          (arenaKick (idxCarrierU (compositeH_isHermitian (famDirac_isHermitian k M)
        (compositeH_isHermitian (famDevice_isHermitian k M) (famDevice_isHermitian k M)))
            (coincProj_isHermitian (Prod.fst : WMi M → ZMod (M + 1))
        (fun k' : WDi M × WDi M => (fun x : WDi M => x.1.1) k'.1)
        (wallNear (M + 1) (1000 * wallDelta k))) (scaledTrainF_periodic (1 / (16 * wallK k))) (0
            : AddCircle (1 : ℝ)) s)
            (prodRay (chainRay _ hψ)
        (prodRay (deviceRay (deviceShift (((Q : ℕ) : ZMod (M + 1))) _)
          (deviceShift_ne_zero _ hΨB)) (deviceRay _ hΨC))))
        = arenaObs (coincProj (Prod.fst : WMi M → ZMod (M + 1)) (fun x : WDi M => x.1.1)
            (wallNear (M + 1) (1000 * wallDelta k)))
          (prodRay (arenaKick (idxFreeU (famDirac_isHermitian k M) s) (chainRay _ hψ))
            (arenaKick (idxFreeU (famDevice_isHermitian k M) s)
              (deviceRay (deviceShift (((Q : ℕ) : ZMod (M + 1))) _)
                (deviceShift_ne_zero _ hΨB)))) := fun s =>
    relWall_event_obs (Prod.fst : WMi M → ZMod (M + 1)) (fun x : WDi M => x.1.1)
      (wallNear (M + 1) (1000 * wallDelta k)) (famDirac_isHermitian k M)
      (famDevice_isHermitian k M) (famDevice_isHermitian k M)
      (scaledTrainF_periodic (1 / (16 * wallK k))) hφE _ _ _ s
  have hεq : 1 / (500 * (k : ℝ)) = 200 * wallDelta k := by
    unfold wallDelta
    field_simp
    norm_num
  have KB := relClock_bounds (compositeH_isHermitian (famDirac_isHermitian k M)
        (compositeH_isHermitian (famDevice_isHermitian k M) (famDevice_isHermitian k M)))
    (coincProj_isHermitian (Prod.fst : WMi M → ZMod (M + 1))
        (fun k' : WDi M × WDi M => (fun x : WDi M => x.1.1) k'.1)
        (wallNear (M + 1) (1000 * wallDelta k))) (scaledTrainF_periodic (1 / (16 * wallK k))) (φ
            := (0 : AddCircle (1 : ℝ)))
    (b := (arcWindow (1 / 12 + 3 / 8) (3 / 8 - 50 * wallDelta k) (3 / 8 - 100 * wallDelta k)))
    (by rw [hdE]; linarith only [hgE0])
    (contDiff_arcWindow _ _ _).continuous (arcWindow_nonneg _ _ _) (arcWindow_le_one _ _ _)
    (a₀ := 1 / 12) (η₀ := 50 * wallDelta k) (lo := 100 * wallDelta k) (hi := 1 / 2)
    (fun x hx0 hx1 => arcWindow_eq_zero (by linarith only [hδs, c_δ])
      (by linarith only [c_δ]) (by linarith only [c_δ])
      (by rw [abs_of_nonpos (by linarith only [hx1, hδs, c_δ])]; linarith only [hx1])
      (by rw [abs_of_nonpos (by linarith only [hx1, hδs, c_δ])]; linarith only [hx0, c_δ]))
    (fun x hx0 hx1 => arcWindow_eq_one (by linarith only [hδs, c_δ])
      (by linarith only [c_δ]) (by linarith only [c_δ])
      (abs_le.2 ⟨by linarith only [hx0], by linarith only [hx1, hδs, c_δ]⟩))
    (p := (prodRay (chainRay _ hψ)
        (prodRay (deviceRay (deviceShift (((Q : ℕ) : ZMod (M + 1))) _)
          (deviceShift_ne_zero _ hΨB)) (deviceRay _ hΨC))))
    (ta := relTa k M) (tb := relTb k M) (t₀ := relTz k M) (T := 4 * wallK k)
    (ε := 1 / (500 * (k : ℝ))) (q := 1 - 1 / (500 * (k : ℝ))) ta0 tab tbz
    (by linarith only [tzc, tcK, hK0])
    (fun s hs0 hs => by
      rw [hev s]
      exact arenaObs_coincProj_prodRay_nonneg _ _ _ _ _)
    (fun s hs0 hs => by
      rw [hev s]
      exact arenaObs_coincProj_prodRay_le_one _ _ _ _ _)
    (fun s hs0 hs => by
      rw [hev s]
      exact (hobs s hs0 (by linarith only [hs, tab, tbz, tzc, tcA])).1 hs)
    (fun s hs1 hs2 => by
      rw [hev s]
      exact (hobs s (by linarith only [hs1, ta0, tab])
        (by linarith only [hs2, tzc, tcA])).2 hs1 (hs2.trans tzc))
    (by
      rw [hdE, hεq]
      have h1 : relTa k M ≤ 2 * wallK k := by linarith only [tab, tbz, tzc, tcK]
      have e : -2 * -(1 / (16 * wallK k)) * (200 * wallDelta k * relTa k M)
          = 25 * wallDelta k * (relTa k M / wallK k) := by
        field_simp
        ring
      rw [e]
      have h2 : relTa k M / wallK k ≤ 2 := by
        rw [div_le_iff₀ hK0]
        exact h1
      nlinarith only [h2, c_δ])
    (by
      rw [hdE]
      have e : relTz k M - relTb k M = 998 * wallDelta k * (1 / radarRateA k) := by
        unfold relTz relTb
        field_simp
        ring
      rw [e]
      have h1 : (1 : ℝ) ≤ 1 / wallK k * (1 / radarRateA k) := by
        have := mul_le_mul_of_nonneg_left hinvA1 (by positivity : (0 : ℝ) ≤ 1 / wallK k)
        rwa [one_div_mul_cancel hK0.ne'] at this
      have e2 : -2 * -(1 / (16 * wallK k)) * ((1 - 1 / (500 * (k : ℝ))) * (998 * wallDelta k * (1
          / radarRateA k)))
          = 998 / 8 * (wallDelta k * (1 - 1 / (500 * (k : ℝ)))) * (1 / wallK k * (1 / radarRateA
              k)) := by
        field_simp
        ring
      rw [e2]
      have hp : 0 ≤ wallDelta k * (1 - 1 / (500 * (k : ℝ))) := mul_nonneg c_δ.le (by linarith
          only [hε1])
      have h3 := mul_le_mul_of_nonneg_left h1 hp
      have h4 : wallDelta k * (99 / 100) ≤ wallDelta k * (1 - 1 / (500 * (k : ℝ))) :=
        mul_le_mul_of_nonneg_left (by linarith only [hε1]) c_δ.le
      linarith only [h3, h4, c_δ])
    (by
      rw [hdE]
      have e : -2 * -(1 / (16 * wallK k)) * (4 * wallK k) = 1 / 2 := by
        field_simp
        norm_num
      rw [e])
  obtain ⟨κ0, κlo, κup⟩ := KB
  -- the released clock, named
  obtain ⟨κ, hκ⟩ : ∃ κ : ℝ → ℝ, ∀ s, κ s = relClock (compositeH_isHermitian (famDirac_isHermitian
      k M)
        (compositeH_isHermitian (famDevice_isHermitian k M) (famDevice_isHermitian k M)))
      (coincProj_isHermitian (Prod.fst : WMi M → ZMod (M + 1))
        (fun k' : WDi M × WDi M => (fun x : WDi M => x.1.1) k'.1)
        (wallNear (M + 1) (1000 * wallDelta k)))
      (scaledTrainF_periodic (1 / (16 * wallK k))) (arcWindow (1 / 12 + 3 / 8) (3 / 8 - 50 *
          wallDelta k) (3 / 8 - 100 * wallDelta k)) 1
      (prodRay (chainRay _ hψ)
        (prodRay (deviceRay (deviceShift (((Q : ℕ) : ZMod (M + 1))) _)
          (deviceShift_ne_zero _ hΨB)) (deviceRay _ hΨC))) (1 / 12) (0 : AddCircle (1 : ℝ)) s :=
              ⟨_, fun _ => rfl⟩
  simp only [← hκ] at κ0 κlo κup
  have κnn : ∀ s, 0 ≤ s → 0 ≤ κ s := fun s hs => by
    rcases le_total s (relTa k M) with h | h
    · rw [κ0 s hs h]
    · exact (κup s h).1
  have κle : ∀ s, 0 ≤ s → s ≤ 4 * wallK k → κ s ≤ 4 * wallK k := fun s hs h4 => by
    rcases le_total s (relTa k M) with h | h
    · rw [κ0 s hs h]
      linarith only [hK0]
    · linarith only [(κup s h).2, h4, ta0]
  -- rates in units of K
  have hΔs : wallGap k ≤ 1 / 10 := by
    have h1 : wallGap k * (10 ^ 7 * (k : ℝ) ^ 2) ≤ wallGap k * wallK k :=
      mul_le_mul_of_nonneg_left hKX hΔ0.le
    rw [hΔK] at h1
    nlinarith only [h1, hX, hΔ0]
  have hb2K : vRel 1 1 (1 / 2) - wallGap k ≤ radarRateB' k * wallK k := by
    have h1 := mul_le_mul_of_nonneg_right hb3 hK0.le
    have e : (radarRateB k - wallGap k / wallK k) * wallK k = radarRateB k * wallK k - wallGap k
        := by
      field_simp
    rw [e, hbK] at h1
    exact h1
  have hab2 : radarRateA k ≤ radarRateB k + 2 * radarRateB' k := by
    refine le_of_mul_le_mul_right ?_ hK0
    have e : (radarRateB k + 2 * radarRateB' k) * wallK k = radarRateB k * wallK k + 2 *
        (radarRateB' k * wallK k) := by ring
    rw [e, hbK]
    linarith only [haK1, hb2K, hv2, hΔs]
  have habK : 139 / 100 ≤ (radarRateA k + radarRateB k) * wallK k := by
    have e : (radarRateA k + radarRateB k) * wallK k = radarRateA k * wallK k + radarRateB k *
        wallK k := by ring
    rw [e, hbK]
    linarith only [haK, hv2, hinv2]
  have hab0 : 0 < radarRateA k + radarRateB k := by linarith only [ha0, hb₁0]
  -- the moving clock's times
  have hAA : (radarRateA k + radarRateB k) * relTA k = Real.pi - 5000 * wallDelta k := by
    unfold relTA
    rw [mul_div_cancel₀ _ hab0.ne']
  have hAB : (radarRateA k + radarRateB k) * relTB k = Real.pi - 2000 * wallDelta k := by
    unfold relTB
    rw [mul_div_cancel₀ _ hab0.ne']
  have hAC : (radarRateA k + radarRateB k) * relTC k = Real.pi + 1000 * wallDelta k := by
    unfold relTC
    rw [mul_div_cancel₀ _ hab0.ne']
  have tA0 : 0 ≤ relTA k := by
    unfold relTA
    exact div_nonneg (by linarith only [hδs, hπ3, c_δ]) hab0.le
  have tAB : relTA k ≤ relTB k := by
    unfold relTA relTB
    exact div_le_div_of_nonneg_right (by linarith only [c_δ]) hab0.le
  have tBC : relTB k ≤ relTC k := by
    unfold relTB relTC
    exact div_le_div_of_nonneg_right (by linarith only [c_δ]) hab0.le
  have tC4 : relTC k ≤ 4 * wallK k := by
    refine le_of_mul_le_mul_left ?_ hab0
    rw [hAC]
    have e : (radarRateA k + radarRateB k) * (4 * wallK k) = 4 * ((radarRateA k + radarRateB k) *
        wallK k) := by ring
    rw [e]
    linarith only [habK, hδs, hπ4, c_δ]
  have tzB : relTz k M ≤ relTB k := by
    refine le_of_mul_le_mul_left ?_ hab0
    rw [hAB, add_mul, hatz]
    have h1 : radarRateB k * relTz k M ≤ radarRateA k * relTz k M / 2 := by
      have hz0 : 0 ≤ relTz k M := ta0.trans (tab.trans tbz)
      nlinarith only [c_2a, hz0]
    rw [hatz] at h1
    linarith only [h1, hφ0, hδs, hπ3, c_δ]
  -- the three angles
  have hx : ∀ σ : ℝ, wallAngle (wallN k) (wallN k) (wallMu k) (1 / 2) (-(Real.pi / 2) /
      radarRateA k + σ)
      = -(Real.pi / 2) + radarRateA k * σ := fun σ => by
    show radarRateA k * (-(Real.pi / 2) / radarRateA k + σ) = _
    rw [mul_add, htR]
  have hy0 : ∀ s : ℝ, wallAngle (wallN k) (wallN k) 1 (1 / 2) (-(Real.pi / (2 * ringRate (1200 *
      wallN k * wallN k) M (1 / 2) (wallGap k))) + s)
      = radarRateB k * s - radarRateB k * radarTau k M := fun s => by
    show radarRateB k * (-(Real.pi / (2 * ringRate (1200 * wallN k * wallN k) M (1 / 2) (wallGap
        k))) + s) = _
    unfold radarTau
    ring
  have hy1 : ∀ s : ℝ, wallAngle (wallN k) (wallN k) (1 + wallGap k) (1 / 2)
      (-(Real.pi / (2 * ringRate (1200 * wallN k * wallN k) M (1 / 2) (wallGap k))) + s) =
          radarRateB' k * s - radarRateB' k * radarTau k M := fun s => by
    show radarRateB' k * (-(Real.pi / (2 * ringRate (1200 * wallN k * wallN k) M (1 / 2) (wallGap
        k))) + s) = _
    unfold radarTau
    ring
  have hτK : Real.pi / (2 * ringRate (1200 * wallN k * wallN k) M (1 / 2) (wallGap k)) ≤ wallK k
      := sτ
  have hτ0 : 0 ≤ Real.pi / (2 * ringRate (1200 * wallN k * wallN k) M (1 / 2) (wallGap k)) := c_τ
  have ht0R : |-(Real.pi / 2) / radarRateA k| ≤ 2 * wallK k := by
    rw [neg_div, abs_neg, abs_of_nonneg (div_nonneg (by linarith only [hπ3]) ha0.le),
      div_le_iff₀ ha0]
    nlinarith only [haK, hinv2, hinv0, hK0, hπ4]
  have hW := fun (s : ℝ) (hs0 : 0 ≤ s) (hs4 : s ≤ 4 * wallK k) =>
    wall_released_gate_weight_at hNpos hNpos hM hμ0 hμ1 hΔ0 hlo hhi hp₀ hWD
      (-(Real.pi / 2) / radarRateA k) (-(Real.pi / (2 * ringRate (1200 * wallN k * wallN k) M (1
          / 2) (wallGap k)))) hψR hΨC (w := 3000 * wallDelta k) (δ := wallDelta k)
      (ε := 1 / (500 * (k : ℝ))) c_δ.le hcos (by linarith only [c_δ]) (by linarith only [hδs,
          hπ3, c_δ])
      (κ s) s (hbud _ _ (by
        have h1 := abs_le.1 ht0R
        rw [abs_le]
        constructor <;> linarith only [h1.1, h1.2, κnn s hs0, κle s hs0 hs4, hK0]) (by
        rw [abs_le]
        constructor <;> linarith only [hτK, hτ0, hs0, hs4, hK0]))
  have hb21 : radarRateB' k ≤ radarRateB k := c_21
  have hb20 : 0 ≤ radarRateB' k := c_b₂.le
  have hF21 : radarRateB' k * radarTau k M ≤ radarRateB k * radarTau k M :=
      mul_le_mul_of_nonneg_right hb21 c_τ
  have hFd : radarRateB k * radarTau k M - radarRateB' k * radarTau k M ≤ wallDelta k / 2 := by
    have := c_η
    linarith only [this, sub_mul (radarRateB k) (radarRateB' k) (radarTau k M)]
  have hopenC : ∀ s, 0 ≤ s → s ≤ relTA k →
      arenaObs (coincProj (Prod.fst : WMi M → ZMod (M + 1)) (fun x : WDi M => x.1.1)
          (wallNear (M + 1) (3000 * wallDelta k)))
        (prodRay (arenaKick (idxFreeU (famDirac_isHermitian k M) (κ s)) (chainRay _ hψR))
          (arenaKick (idxFreeU (famDevice_isHermitian k M) s) (deviceRay _ hΨC)))
        ≤ 1 / (500 * (k : ℝ)) := by
    intro s hs0 hsA
    have hs4 : s ≤ 4 * wallK k := by linarith only [hsA, tAB, tBC, tC4]
    refine (hW s hs0 hs4).1 ?_
    rw [hx, hy0, hy1]
    have hsum : (radarRateA k + radarRateB k) * s ≤ Real.pi - 5000 * wallDelta k := by
      rw [← hAA]
      exact mul_le_mul_of_nonneg_left hsA hab0.le
    have hb1s : 0 ≤ radarRateB k * s := mul_nonneg hb₁0.le hs0
    have hb2s : 0 ≤ radarRateB' k * s := mul_nonneg hb20 hs0
    have hb21s : radarRateB' k * s ≤ radarRateB k * s := mul_le_mul_of_nonneg_right hb21 hs0
    have has : 0 ≤ radarRateA k * s := mul_nonneg ha0.le hs0
    rcases le_total s (relTa k M) with h | h
    · have hk0 : radarRateA k * κ s = 0 := by rw [κ0 s hs0 h, mul_zero]
      have h1 : radarRateB k * s ≤ radarRateA k * relTa k M / 2 := by
        have := mul_le_mul_of_nonneg_left h hb₁0.le
        nlinarith only [this, c_2a, ta0]
      rw [hata] at h1
      exact released_apart c_δ (by rw [hk0]) hb2s hb21s (mul_nonneg hb20 c_τ) hF21 hFd
        (by rw [hk0]; linarith only [h1, hφ0, hδs, hπ3, c_δ])
        (by rw [hk0]; linarith only [hb2s, hF21, hφ10, hδs, hπ3, c_δ])
    · obtain ⟨k1, k2⟩ := κup s h
      have hak : radarRateA k * κ s ≤ radarRateA k * s - radarRateA k * relTa k M := by
        have := mul_le_mul_of_nonneg_left k2 ha0.le
        linarith only [this, mul_sub (radarRateA k) s (relTa k M)]
      rw [hata] at hak
      have hdiff : (radarRateA k - radarRateB' k) * s ≤ (radarRateA k + radarRateB k) * s / 2 := by
        nlinarith only [hab2, hs0]
      exact released_apart c_δ (mul_nonneg ha0.le k1) hb2s hb21s (mul_nonneg hb20 c_τ) hF21 hFd
        (by linarith only [hak, hsum, add_mul (radarRateA k) (radarRateB k) s])
        (by linarith only [hak, hdiff, hsum, hF21, hφ10, hδs, hπ3, c_δ,
          sub_mul (radarRateA k) (radarRateB' k) s])
  have hclosedC : ∀ s, relTB k ≤ s → s ≤ relTC k →
      arenaObs (coincProj (Prod.fst : WMi M → ZMod (M + 1)) (fun x : WDi M => x.1.1)
          fun k' k'' => ¬ wallNear (M + 1) (3000 * wallDelta k) k' k'')
        (prodRay (arenaKick (idxFreeU (famDirac_isHermitian k M) (κ s)) (chainRay _ hψR))
          (arenaKick (idxFreeU (famDevice_isHermitian k M) s) (deviceRay _ hΨC)))
        ≤ 1 / (500 * (k : ℝ)) := by
    intro s hsB hsC
    have hs0 : 0 ≤ s := (tA0.trans tAB).trans hsB
    have hs4 : s ≤ 4 * wallK k := hsC.trans tC4
    have hsz : relTz k M ≤ s := tzB.trans hsB
    refine (hW s hs0 hs4).2 ?_
    rw [hx, hy0, hy1]
    have h1 : Real.pi - 2000 * wallDelta k ≤ radarRateA k * s + radarRateB k * s := by
      rw [← hAB, ← add_mul]
      exact mul_le_mul_of_nonneg_left hsB hab0.le
    have h2 : radarRateA k * s + radarRateB k * s ≤ Real.pi + 1000 * wallDelta k := by
      rw [← hAC, ← add_mul]
      exact mul_le_mul_of_nonneg_left hsC hab0.le
    have k1 := κlo s hsz hs4
    have k2 := (κup s (by linarith only [hsz, tab, tbz])).2
    have hk1 : radarRateA k * s - (Real.pi / 2 - radarRateB k * radarTau k M) ≤ radarRateA k * κ
        s := by
      have := mul_le_mul_of_nonneg_left k1 ha0.le
      rw [mul_sub, hatz] at this
      exact this
    have hk2 : radarRateA k * κ s ≤ radarRateA k * s - (Real.pi / 2 - 1003 * wallDelta k -
        radarRateB k * radarTau k M) := by
      have := mul_le_mul_of_nonneg_left k2 ha0.le
      rw [mul_sub, hata] at this
      exact this
    have hb21s : radarRateB' k * s ≤ radarRateB k * s := mul_le_mul_of_nonneg_right hb21 hs0
    have hBd : radarRateB k * s - radarRateB' k * s ≤ wallDelta k / 2 := by
      have hl := mul_le_mul_of_nonneg_right c_lev hs0
      have hb2s4 : radarRateB' k * s ≤ 9 / 5 := by
        have h3 : radarRateB k * s ≤ radarRateB k * (4 * wallK k) := mul_le_mul_of_nonneg_left
            hs4 hb₁0.le
        have e : radarRateB k * (4 * wallK k) = 4 * (radarRateB k * wallK k) := by ring
        rw [e, hbK] at h3
        linarith only [h3, hb21s, hv.2]
      have e1 : 2 * Real.pi * (radarRateB k - radarRateB' k) * s = 2 * Real.pi * (radarRateB k *
          s - radarRateB' k * s) := by
        ring
      have e2 : wallDelta k * radarRateB' k * s = wallDelta k * (radarRateB' k * s) := by ring
      rw [e1, e2] at hl
      have h4 : wallDelta k * (radarRateB' k * s) ≤ wallDelta k * (9 / 5) :=
        mul_le_mul_of_nonneg_left hb2s4 c_δ.le
      have h5 : 0 ≤ radarRateB k * s - radarRateB' k * s := by linarith only [hb21s]
      nlinarith only [hl, h4, h5, hπ3, c_δ]
    exact released_near c_δ (by linarith only [hδs]) hFd hF21 hBd hb21s h1 h2 hk1 hk2
  -- the moving clock's history
  have tA8 : relTA k ≤ 8 * wallK k := by linarith only [tAB, tBC, tC4, hK0]
  have hzC : (scaledTrainF_periodic gC).deriv_periodic.lift (0 : AddCircle (1 : ℝ)) = -gC :=
    scaledTrainF_deriv_lift_zero gC
  have hclockC : ∀ t, 0 ≤ t → t ≤ relTA k →
      |-2 * -gC * (∫ s in (0 : ℝ)..t, arenaObs (levelSwap (WMi M))
            (arenaKick (idxFreeU (famDevice_isHermitian k M) s) (deviceRay _ hΨC)))
          - 1 / 4 * (1 - Real.cos (ringRate (1200 * wallN k * wallN k) M (1 / 2) (wallGap k) *
              t))| ≤ 1 / (24 * (k : ℝ)) := by
    intro t ht0 htA
    have h1 := hswC t ht0 (htA.trans (tA8.trans sHB))
    rw [clockPointerShift_trainF_eq, hzC] at h1
    exact h1
  have hYC : ∀ s' (q : GenArena (WDi M)),
      |arenaObs (siteSel (fun x : WDi M => x.1.1) s' * levelSwap (WMi M)) q|
        ≤ arenaObs (siteSel (fun x : WDi M => x.1.1) s') q :=
    fun s' q => abs_arenaObs_siteSel_mul_levelSwap_le (fun x : WMi M => x.1) s' q
  have hgC5' : gC ≤ wallGap k / 5 := by linarith only [hgC5, hR2]
  have HC := isGatedHistory_pathShift (Prod.fst : WMi M → ZMod (M + 1)) (fun x : WDi M => x.1.1)
    (fun k' k'' => ¬ wallNear (M + 1) (3000 * wallDelta k) k' k'') (famDevice_isHermitian k M) hYC
    (-gC) (fun s => arenaKick (idxFreeU (famDirac_isHermitian k M) (κ s)) (chainRay _ hψR))
    (deviceRay _ hΨC)
    (by
      simp only [hκ]
      exact continuous_gate_released _ _ _ (contDiff_arcWindow _ _ _).continuous 1 _ _ _ _ _ _
        _ _ _ _ _)
    (by
      simp only [hκ]
      exact continuous_gate_released _ _ _ (contDiff_arcWindow _ _ _).continuous 1 _ _ _ _ _ _
        _ _ _ _ _)
    (R := ringRate (1200 * wallN k * wallN k) M (1 / 2) (wallGap k)) (δ₀ := 1 / (24 * (k : ℝ)))
        (ε := 1 / (500 * (k : ℝ))) (ta := relTA k) (tb := relTB k)
    (tc := relTC k) hRB0 (by positivity) hε0 tA0 tAB tBC hclockC
    (fun s h0 h1 => by
      rw [coincProj_not_not]
      exact hopenC s h0 h1)
    hclosedC
    (by
      rw [abs_neg, abs_of_pos hgC0]
      have h1 := sclB (relTC k - relTB k) (by linarith only [tC4, tA0, tAB, hK0])
      have h2 : 2 * gC * (1 / (500 * (k : ℝ))) * (relTC k - relTB k)
          ≤ 2 * (ringRate (1200 * wallN k * wallN k) M (1 / 2) (wallGap k) / 5) * (1 / (500 * (k
              : ℝ))) * (relTC k - relTB k) := by
        have : 0 ≤ 1 / (500 * (k : ℝ)) * (relTC k - relTB k) := mul_nonneg hε0 (sub_nonneg.2 tBC)
        nlinarith only [this, hgC5]
      linarith only [h1, h2])
    (by
      rw [abs_neg, abs_of_pos hgC0]
      have h1 := sclB (relTA k) tA8
      have h2 : 2 * gC * (1 / (500 * (k : ℝ))) * relTA k ≤ 2 * (ringRate (1200 * wallN k * wallN
          k) M (1 / 2) (wallGap k) / 5) * (1 / (500 * (k : ℝ))) * relTA k := by
        have : 0 ≤ 1 / (500 * (k : ℝ)) * relTA k := mul_nonneg hε0 tA0
        nlinarith only [this, hgC5]
      linarith only [h1, h2, h24])
  rw [abs_neg, abs_of_pos hgC0] at HC
  simp only [hκ] at HC
  have mB : 1 / (24 * (k : ℝ)) + 2 * gB * (1 / (500 * (k : ℝ))) * relTa k M ≤ 1 / 100 := by
    have h1 := sclA (relTa k M) (by linarith only [tab, tbz, tzc, tcA])
    have h2 : 2 * gB * (1 / (500 * (k : ℝ))) * relTa k M
        ≤ 2 * (ringRate (1200 * wallN k * wallN k) M 0 (wallGap k) / 5) * (1 / (500 * (k : ℝ))) *
            relTa k M := by
      have : 0 ≤ (1 / (500 * (k : ℝ))) * relTa k M := mul_nonneg hε0 ta0
      nlinarith only [this, hgB5]
    linarith only [h1, h2, h24]
  have mC : 1 / (24 * (k : ℝ)) + 2 * gC * (1 / (500 * (k : ℝ))) * relTA k ≤ 1 / 100 := by
    have h1 := sclB (relTA k) tA8
    have h2 : 2 * gC * (1 / (500 * (k : ℝ))) * relTA k
        ≤ 2 * (ringRate (1200 * wallN k * wallN k) M (1 / 2) (wallGap k) / 5) * (1 / (500 * (k :
            ℝ))) * relTA k := by
      have : 0 ≤ (1 / (500 * (k : ℝ))) * relTA k := mul_nonneg hε0 tA0
      nlinarith only [this, hgC5]
    linarith only [h1, h2, h24]
  have clB : ∀ s t, relTb k M ≤ s → s ≤ t → t ≤ relTc k M →
      |coincShift (famDirac_isHermitian k M) (famDevice_isHermitian k M)
          (gateOp (Prod.fst : WMi M → ZMod (M + 1)) (fun x : WDi M => x.1.1)
        (fun k' k'' => ¬ wallNear (M + 1) (1000 * wallDelta k) k' k'') (levelSwap (WMi M))) (-gB)
            (chainRay _ hψ)
          (deviceRay (deviceShift (((Q : ℕ) : ZMod (M + 1))) _) (deviceShift_ne_zero _ hΨB)) t
        - coincShift (famDirac_isHermitian k M) (famDevice_isHermitian k M)
          (gateOp (Prod.fst : WMi M → ZMod (M + 1)) (fun x : WDi M => x.1.1)
        (fun k' k'' => ¬ wallNear (M + 1) (1000 * wallDelta k) k' k'') (levelSwap (WMi M))) (-gB)
            (chainRay _ hψ)
          (deviceRay (deviceShift (((Q : ℕ) : ZMod (M + 1))) _) (deviceShift_ne_zero _ hΨB)) s| ≤
              1 / 100 := by
    intro s t hs hst ht
    have h := coincShift_closed_le (Prod.fst : WMi M → ZMod (M + 1)) (fun x : WDi M => x.1.1)
      (fun k' k'' => ¬ wallNear (M + 1) (1000 * wallDelta k) k' k'') (famDirac_isHermitian k M)
      (famDevice_isHermitian k M) hYC (-gB) (chainRay _ hψ)
      (deviceRay (deviceShift (((Q : ℕ) : ZMod (M + 1))) _) (deviceShift_ne_zero _ hΨB))
      (ε := (1 / (500 * (k : ℝ)))) (tb := relTb k M) (tc := relTc k M) hε0
      (fun u hu1 hu2 => by
        have h2 := (hobs u (by linarith only [hu1, ta0, tab]) (hu2.trans tcA)).2 hu1 hu2
        have h3 := arenaObs_coincProj_add_not (Prod.fst : WMi M → ZMod (M + 1))
          (fun x : WDi M => x.1.1) (wallNear (M + 1) (1000 * wallDelta k))
          (prodRay (arenaKick (idxFreeU (famDirac_isHermitian k M) u) (chainRay _ hψ))
            (arenaKick (idxFreeU (famDevice_isHermitian k M) u)
              (deviceRay (deviceShift (((Q : ℕ) : ZMod (M + 1))) _) (deviceShift_ne_zero _ hΨB))))
        linarith only [h2, h3]) s t hs hst ht
    rw [abs_neg, abs_of_pos hgB0] at h
    have h1 := sclA (relTc k M - relTb k M) (by linarith only [tcA, ta0, tab])
    have h2 : 2 * gB * (1 / (500 * (k : ℝ))) * (relTc k M - relTb k M)
        ≤ 2 * (ringRate (1200 * wallN k * wallN k) M 0 (wallGap k) / 5) * (1 / (500 * (k : ℝ))) *
            (relTc k M - relTb k M) := by
      have : 0 ≤ (1 / (500 * (k : ℝ))) * (relTc k M - relTb k M) :=
        mul_nonneg hε0 (sub_nonneg.2 (tbz.trans tzc))
      nlinarith only [this, hgB5]
    linarith only [h, h1, h2]
  have clC : ∀ s t, relTB k ≤ s → s ≤ t → t ≤ relTC k →
      |pathShift (gateOp (Prod.fst : WMi M → ZMod (M + 1)) (fun x : WDi M => x.1.1)
        (fun k' k'' => ¬ wallNear (M + 1) (3000 * wallDelta k) k' k'') (levelSwap (WMi M))) (-gC)
          (fun s => prodRay (arenaKick (idxFreeU (famDirac_isHermitian k M) (κ s)) (chainRay _ hψR))
            (arenaKick (idxFreeU (famDevice_isHermitian k M) s) (deviceRay _ hΨC))) t
        - pathShift (gateOp (Prod.fst : WMi M → ZMod (M + 1)) (fun x : WDi M => x.1.1)
        (fun k' k'' => ¬ wallNear (M + 1) (3000 * wallDelta k) k' k'') (levelSwap (WMi M))) (-gC)
          (fun s => prodRay (arenaKick (idxFreeU (famDirac_isHermitian k M) (κ s)) (chainRay _ hψR))
            (arenaKick (idxFreeU (famDevice_isHermitian k M) s) (deviceRay _ hΨC))) s| ≤ 1 / 100
                := by
    intro s t hs hst ht
    have h := abs_pathShift_sub_le (gateOp (Prod.fst : WMi M → ZMod (M + 1)) (fun x : WDi M =>
        x.1.1)
        (fun k' k'' => ¬ wallNear (M + 1) (3000 * wallDelta k) k' k'') (levelSwap (WMi M))) (-gC)
      (γ := fun s => prodRay (arenaKick (idxFreeU (famDirac_isHermitian k M) (κ s)) (chainRay _
          hψR))
        (arenaKick (idxFreeU (famDevice_isHermitian k M) s) (deviceRay _ hΨC)))
      (by
        simp only [hκ]
        exact continuous_gate_released _ _ _ (contDiff_arcWindow _ _ _).continuous 1 _ _ _ _ _ _
          _ _ _ _ _)
      (ε := (1 / (500 * (k : ℝ)))) hst
      (fun u hsu hut => (abs_arenaObs_gateOp_prodRay_le (Prod.fst : WMi M → ZMod (M + 1)) (fun x
          : WDi M => x.1.1)
        (fun k' k'' => ¬ wallNear (M + 1) (3000 * wallDelta k) k' k'') hYC _ _).trans
        (hclosedC u (hs.trans hsu) (hut.trans ht)))
    rw [abs_neg, abs_of_pos hgC0] at h
    have h1 := sclB (t - s) (by linarith only [ht, hs, tC4, tA0, tAB, hK0])
    have h2 : 2 * gC * (1 / (500 * (k : ℝ))) * (t - s)
        ≤ 2 * (ringRate (1200 * wallN k * wallN k) M (1 / 2) (wallGap k) / 5) * (1 / (500 * (k :
            ℝ))) * (t - s) := by
      have : 0 ≤ (1 / (500 * (k : ℝ))) * (t - s) := mul_nonneg hε0 (sub_nonneg.2 hst)
      nlinarith only [this, hgC5]
    linarith only [h, h1, h2]
  simp only [hκ] at clC
  -- the control: the messenger prepared beyond the mid clock's zone
  have hψ0 := hwall (relT0 k)
  have hat0 : radarRateA k * relT0 k = Real.pi / 2 + 2000 * wallDelta k := by
    unfold relT0
    rw [mul_div_cancel₀ _ ha0.ne']
  have hang0 : ∀ s : ℝ, wallAngle (wallN k) (wallN k) (wallMu k) (1 / 2) (relT0 k + s)
      = Real.pi / 2 + 2000 * wallDelta k + radarRateA k * s := fun s => by
    show radarRateA k * (relT0 k + s) = _
    rw [mul_add, hat0]
  have ht00 : 0 ≤ relT0 k := by
    unfold relT0
    exact div_nonneg (by linarith only [hπ3, c_δ]) ha0.le
  have ht0K : relT0 k ≤ 2 * wallK k := by
    unfold relT0
    rw [div_le_iff₀ ha0]
    have e : 2 * wallK k * radarRateA k = 2 * (radarRateA k * wallK k) := by ring
    rw [e]
    linarith only [haK, hinv2, hπ4, hδs, c_δ]
  have hbud' : ∀ t t' : ℝ, |t| ≤ 10 * wallK k → |t'| ≤ 10 * wallK k →
      4 * lightBudget (wallN k) (wallN k) (wallMu k) t
        + 4 * lightBudget (wallN k) (wallN k) 1 t'
        ≤ 1 / (1000 * (k : ℝ)) * (1 - Real.cos (wallDelta k)) :=
    fun t t' b1 b2 => (wall_values hk1 b1 b2).1
  have hobs0 : ∀ s, 0 ≤ s → s ≤ 3 * wallK k →
      arenaObs (coincProj (Prod.fst : WMi M → ZMod (M + 1)) (fun x : WDi M => x.1.1)
          (wallNear (M + 1) (1000 * wallDelta k)))
        (prodRay (arenaKick (idxFreeU (famDirac_isHermitian k M) s) (chainRay _ hψ0))
          (arenaKick (idxFreeU (famDevice_isHermitian k M) s)
            (deviceRay (deviceShift (((Q : ℕ) : ZMod (M + 1))) _)
              (deviceShift_ne_zero _ hΨB)))) ≤ 1 / (1000 * (k : ℝ)) := by
    intro s hs0 hs3
    refine (wall_relay_gate_weight_at hNpos hNpos hM hμ0 hμ1 hΔ0 hlo hhi hp₀ hWD
      (relT0 k) (-(Real.pi / (2 * ringRate (1200 * wallN k * wallN k) M 0 (wallGap k))))
      (((Q : ℕ) : ZMod (M + 1))) hψ0 hΨB
      (w := 1000 * wallDelta k) (δ := wallDelta k) (ε := 1 / (1000 * (k : ℝ))) (s := s) c_δ.le
      hcos (by linarith only [c_δ]) (by linarith only [hδs, hπ3, c_δ])
      (hbud' _ _ (by
        rw [abs_of_nonneg (by linarith only [ht00, hs0])]
        linarith only [ht0K, hs3, hK0]) (by
        rw [abs_le]
        constructor <;> linarith only [hτA0, hτAK, hs0, hs3, hK0]))).1 ?_
    rw [hφB, hang0]
    have has : radarRateA k * s ≤ 3 := by
      have h3 : radarRateA k * s ≤ radarRateA k * (3 * wallK k) :=
        mul_le_mul_of_nonneg_left hs3 ha0.le
      linarith only [h3, haK1]
    exact zone_beyond_conditions c_δ (by linarith only [c_δ]) (by linarith only [hπ3])
      (by linarith only [mul_nonneg ha0.le hs0, c_δ])
      (by linarith only [has, hδs, Real.pi_gt_d2, c_δ])
  have hev0 : ∀ s : ℝ,
      arenaObs (relEventP k M)
          (arenaKick (idxCarrierU (compositeH_isHermitian (famDirac_isHermitian k M)
        (compositeH_isHermitian (famDevice_isHermitian k M) (famDevice_isHermitian k M)))
            (coincProj_isHermitian (Prod.fst : WMi M → ZMod (M + 1))
        (fun k' : WDi M × WDi M => (fun x : WDi M => x.1.1) k'.1)
        (wallNear (M + 1) (1000 * wallDelta k))) (scaledTrainF_periodic (1 / (16 * wallK k))) (0
            : AddCircle (1 : ℝ)) s)
            (prodRay (chainRay _ hψ0)
        (prodRay (deviceRay (deviceShift (((Q : ℕ) : ZMod (M + 1))) _)
          (deviceShift_ne_zero _ hΨB)) (deviceRay _ hΨC))))
        = arenaObs (coincProj (Prod.fst : WMi M → ZMod (M + 1)) (fun x : WDi M => x.1.1)
            (wallNear (M + 1) (1000 * wallDelta k)))
          (prodRay (arenaKick (idxFreeU (famDirac_isHermitian k M) s) (chainRay _ hψ0))
            (arenaKick (idxFreeU (famDevice_isHermitian k M) s)
              (deviceRay (deviceShift (((Q : ℕ) : ZMod (M + 1))) _)
                (deviceShift_ne_zero _ hΨB)))) := fun s =>
    relWall_event_obs (Prod.fst : WMi M → ZMod (M + 1)) (fun x : WDi M => x.1.1)
      (wallNear (M + 1) (1000 * wallDelta k)) (famDirac_isHermitian k M)
      (famDevice_isHermitian k M) (famDevice_isHermitian k M)
      (scaledTrainF_periodic (1 / (16 * wallK k))) hφE _ _ _ s
  obtain ⟨κc, hκcd⟩ : ∃ κc : ℝ → ℝ, ∀ s, κc s = relClock (compositeH_isHermitian
      (famDirac_isHermitian k M)
        (compositeH_isHermitian (famDevice_isHermitian k M) (famDevice_isHermitian k M)))
      (coincProj_isHermitian (Prod.fst : WMi M → ZMod (M + 1))
        (fun k' : WDi M × WDi M => (fun x : WDi M => x.1.1) k'.1)
        (wallNear (M + 1) (1000 * wallDelta k)))
      (scaledTrainF_periodic (1 / (16 * wallK k))) (arcWindow (1 / 12 + 3 / 8)
        (3 / 8 - 50 * wallDelta k) (3 / 8 - 100 * wallDelta k)) 1
      (prodRay (chainRay _ hψ0)
        (prodRay (deviceRay (deviceShift (((Q : ℕ) : ZMod (M + 1))) _)
          (deviceShift_ne_zero _ hΨB)) (deviceRay _ hΨC))) (1 / 12) (0 : AddCircle (1 : ℝ)) s :=
    ⟨_, fun _ => rfl⟩
  have hκc : ∀ t, 0 ≤ t → t ≤ 3 * wallK k → κc t = 0 := by
    intro t ht0 ht3
    rw [hκcd]
    refine relClock_eq_zero_of_obs_le (compositeH_isHermitian (famDirac_isHermitian k M)
        (compositeH_isHermitian (famDevice_isHermitian k M) (famDevice_isHermitian k M)))
      (coincProj_isHermitian (Prod.fst : WMi M → ZMod (M + 1))
        (fun k' : WDi M × WDi M => (fun x : WDi M => x.1.1) k'.1)
        (wallNear (M + 1) (1000 * wallDelta k))) (scaledTrainF_periodic (1 / (16 * wallK k)))
      (φ := (0 : AddCircle (1 : ℝ)))
      (b := (arcWindow (1 / 12 + 3 / 8) (3 / 8 - 50 * wallDelta k) (3 / 8 - 100 * wallDelta k)))
      (by rw [hdE]; linarith only [hgE0]) (a₀ := 1 / 12) (η₀ := 50 * wallDelta k)
      (fun x hx0 hx1 => arcWindow_eq_zero (by linarith only [hδs, c_δ])
        (by linarith only [c_δ]) (by linarith only [c_δ])
        (by rw [abs_of_nonpos (by linarith only [hx1, hδs, c_δ])]; linarith only [hx1])
        (by rw [abs_of_nonpos (by linarith only [hx1, hδs, c_δ])]; linarith only [hx0, c_δ]))
      ht0 (ε := 1 / (1000 * (k : ℝ)))
      (fun s hs0 hs => by
        rw [hev0 s]
        exact arenaObs_coincProj_prodRay_nonneg _ _ _ _ _)
      (fun s hs0 hs => by
        rw [hev0 s]
        exact hobs0 s hs0 (hs.trans ht3)) ?_
    rw [hdE]
    have hεq' : 1 / (1000 * (k : ℝ)) = 100 * wallDelta k := by
      unfold wallDelta
      field_simp
      norm_num
    rw [hεq']
    have e : -2 * -(1 / (16 * wallK k)) * (100 * wallDelta k * t)
        = 25 / 2 * wallDelta k * (t / wallK k) := by
      field_simp
      ring
    rw [e]
    have h2 : t / wallK k ≤ 3 := by
      rw [div_le_iff₀ hK0]
      exact ht3
    nlinarith only [h2, c_δ]
  have hopenC0 : ∀ s, 0 ≤ s → s ≤ 3 * wallK k →
      arenaObs (coincProj (Prod.fst : WMi M → ZMod (M + 1)) (fun x : WDi M => x.1.1)
          (wallNear (M + 1) (3000 * wallDelta k)))
        (prodRay (arenaKick (idxFreeU (famDirac_isHermitian k M) (κc s)) (chainRay _ hψR))
          (arenaKick (idxFreeU (famDevice_isHermitian k M) s) (deviceRay _ hΨC)))
        ≤ 1 / (500 * (k : ℝ)) := by
    intro s hs0 hs3
    rw [hκc s hs0 hs3]
    refine (wall_released_gate_weight_at hNpos hNpos hM hμ0 hμ1 hΔ0 hlo hhi hp₀ hWD
      (-(Real.pi / 2) / radarRateA k) (-(Real.pi / (2 * ringRate (1200 * wallN k * wallN k) M (1
          / 2) (wallGap k)))) hψR hΨC
      (w := 3000 * wallDelta k) (δ := wallDelta k) (ε := 1 / (500 * (k : ℝ))) c_δ.le hcos
      (by linarith only [c_δ]) (by linarith only [hδs, hπ3, c_δ]) 0 s
      (hbud _ _ (by
        rw [add_zero]
        linarith only [ht0R, hK0]) (by
        rw [abs_le]
        constructor <;> linarith only [hτK, hτ0, hs0, hs3, hK0]))).1 ?_
    rw [hx, hy0, hy1]
    have hbs : radarRateB k * s ≤ 27 / 20 := by
      have h3 : radarRateB k * s ≤ radarRateB k * (3 * wallK k) :=
        mul_le_mul_of_nonneg_left hs3 hb₁0.le
      have e : radarRateB k * (3 * wallK k) = 3 * (radarRateB k * wallK k) := by ring
      rw [e, hbK] at h3
      linarith only [h3, hv.2]
    exact released_apart c_δ (by rw [mul_zero]) (mul_nonneg hb20 hs0)
      (mul_le_mul_of_nonneg_right hb21 hs0) (mul_nonneg hb20 c_τ) hF21 hFd
      (by rw [mul_zero]; linarith only [hbs, hφ0, hδs, hπ3, c_δ])
      (by rw [mul_zero]; linarith only [mul_nonneg hb20 hs0, hF21, hφ10, hδs, hπ3, c_δ])
  have hclockC8 : ∀ t, 0 ≤ t → t ≤ 8 * wallK k →
      |-2 * -gC * (∫ s in (0 : ℝ)..t, arenaObs (levelSwap (WMi M))
            (arenaKick (idxFreeU (famDevice_isHermitian k M) s) (deviceRay _ hΨC)))
          - 1 / 4 * (1 - Real.cos (ringRate (1200 * wallN k * wallN k) M (1 / 2) (wallGap k) *
              t))| ≤ 1 / (24 * (k : ℝ)) := by
    intro t ht0 ht8
    have h1 := hswC t ht0 (ht8.trans sHB)
    rw [clockPointerShift_trainF_eq, hzC] at h1
    exact h1
  have HC0 : ∀ T, 0 ≤ T → T ≤ 3 * wallK k → IsGatedHistory
      (pathShift (gateOp (Prod.fst : WMi M → ZMod (M + 1)) (fun x : WDi M => x.1.1)
          (fun k' k'' => ¬ wallNear (M + 1) (3000 * wallDelta k) k' k'') (levelSwap (WMi M)))
        (-gC) fun s => prodRay
          (arenaKick (idxFreeU (famDirac_isHermitian k M) (κc s)) (chainRay _ hψR))
          (arenaKick (idxFreeU (famDevice_isHermitian k M) s) (deviceRay _ hΨC)))
      (ringRate (1200 * wallN k * wallN k) M (1 / 2) (wallGap k))
      (1 / (24 * (k : ℝ)) + 2 * gC * (1 / (500 * (k : ℝ))) * T) (2 * gC) T T T := by
    intro T hT0 hT3
    have h := isGatedHistory_pathShift_open (Prod.fst : WMi M → ZMod (M + 1))
      (fun x : WDi M => x.1.1) (fun k' k'' => ¬ wallNear (M + 1) (3000 * wallDelta k) k' k'')
      (famDevice_isHermitian k M) hYC (-gC)
      (fun s => arenaKick (idxFreeU (famDirac_isHermitian k M) (κc s)) (chainRay _ hψR))
      (deviceRay _ hΨC)
      (by
        simp only [hκcd]
        exact continuous_gate_released _ _ _ (contDiff_arcWindow _ _ _).continuous 1 _ _ _ _ _ _
          _ _ _ _ _)
      (by
        simp only [hκcd]
        exact continuous_gate_released _ _ _ (contDiff_arcWindow _ _ _).continuous 1 _ _ _ _ _ _
          _ _ _ _ _)
      (R := ringRate (1200 * wallN k * wallN k) M (1 / 2) (wallGap k)) (δ₀ := 1 / (24 * (k : ℝ)))
          (ε := 1 / (500 * (k : ℝ))) (T := T) hRB0
      (by positivity) hε0 hT0
      (fun t ht0 htT => hclockC8 t ht0 (by linarith only [htT, hT3, hK0]))
      (fun s h0 h1 => by
        rw [coincProj_not_not]
        exact hopenC0 s h0 (h1.trans hT3))
      (by
        rw [abs_neg, abs_of_pos hgC0]
        have h1 := sclB T (by linarith only [hT3, hK0])
        have h2 : 2 * gC * (1 / (500 * (k : ℝ))) * T
            ≤ 2 * (ringRate (1200 * wallN k * wallN k) M (1 / 2) (wallGap k) / 5) * (1 / (500 *
                (k : ℝ))) * T := by
          have : 0 ≤ 1 / (500 * (k : ℝ)) * T := mul_nonneg hε0 hT0
          nlinarith only [this, hgC5]
        linarith only [h1, h2, h24])
    rw [abs_neg, abs_of_pos hgC0] at h
    exact h
  refine ⟨hψ, hψ0, hψR, gB, gC, hΨB, hΨC, hgB0, hgC0, HB, HC,
    fun T hT0 hT3 => ⟨(hκcd T).symm.trans (hκc T hT0 hT3), ?_⟩, tcA,
    (by linarith only [tC4, hK0]), mB, mC, clB, clC,
    fun σ hσ0 hσ1 Nb Nc eb ec => ?_⟩
  · have H := HC0 T hT0 hT3
    simp only [hκcd] at H
    exact H
  rw [hRA] at eb hgB5
  -- the two counts against their gate times
  have hgapB : relTb k M - relTa k M ≤ 18 * (wallK k / (10 ^ 5 * (k : ℝ))) := by
    have e : relTb k M - relTa k M = 5 * wallDelta k * (1 / radarRateA k) := by
      unfold relTb relTa
      field_simp
      ring
    have e2 : 18 * (wallK k / (10 ^ 5 * (k : ℝ))) = 18 * wallDelta k * wallK k := by
      unfold wallDelta
      field_simp
    rw [e, e2]
    nlinarith only [hinvA2, hinv2, hinv0, c_δ, hK0, mul_pos c_δ hK0]
  have gB' := gatedErr_div_le hK0 hX hΔK hgB0.le hgB5 tab hgapB
  have hgapC : relTB k - relTA k ≤ wallK k / (10 * (k : ℝ)) := by
    refine le_of_mul_le_mul_left ?_ hab0
    rw [mul_sub, hAB, hAA]
    have e : (radarRateA k + radarRateB k) * (wallK k / (10 * (k : ℝ)))
        = (radarRateA k + radarRateB k) * wallK k * (1 / (10 * (k : ℝ))) := by ring
    have e2 : Real.pi - 2000 * wallDelta k - (Real.pi - 5000 * wallDelta k)
        = 3 / 10 * (1 / (10 * (k : ℝ))) := by
      unfold wallDelta
      field_simp
      ring
    rw [e, e2]
    have hp : (0 : ℝ) ≤ 1 / (10 * (k : ℝ)) := by positivity
    nlinarith only [habK, hp]
  have gC' := gatedErr_div_le_wide hK0 hX hΔK hgC0.le hgC5' tAB hgapC
  have hσq : σ / wallGap k = σ * (wallK k / k) := by
    have hK0' := hK0.ne'
    have hΔ0' := hΔ0.ne'
    rw [← hΔK]
    field_simp
  have hσk : 0 ≤ σ * (wallK k / k) := mul_nonneg hσ0 (by positivity)
  have eb' : |(Nb : ℝ) * (2 * Real.pi) / wallGap k - relTa k M| ≤ (23 + σ) * (wallK k / k) := by
    have e : (Nb : ℝ) * (2 * Real.pi) / wallGap k - relTa k M
        = ((Nb : ℝ) * (2 * Real.pi) - wallGap k * relTa k M) / wallGap k := by
      field_simp
    rw [e, abs_div, abs_of_pos hΔ0]
    have h1 := div_le_div_of_nonneg_right eb hΔ0.le
    rw [add_div, hσq] at h1
    have h2 : 2 * Real.pi * (3 * (2 * gB) * (relTb k M - relTa k M) + 7 / 2) / wallGap k
        ≤ 23 * (wallK k / k) := gB'
    linarith only [h1, h2]
  have ec' : |(Nc : ℝ) * (2 * Real.pi) / wallGap k - ringRate (1200 * wallN k * wallN k) M (1 /
      2) (wallGap k) / wallGap k * relTA k|
      ≤ (23 + σ) * (wallK k / k) := by
    have e : (Nc : ℝ) * (2 * Real.pi) / wallGap k - ringRate (1200 * wallN k * wallN k) M (1 / 2)
        (wallGap k) / wallGap k * relTA k
        = ((Nc : ℝ) * (2 * Real.pi) - ringRate (1200 * wallN k * wallN k) M (1 / 2) (wallGap k) *
            relTA k) / wallGap k := by
      field_simp
    rw [e, abs_div, abs_of_pos hΔ0]
    have h1 := div_le_div_of_nonneg_right ec hΔ0.le
    rw [add_div, hσq] at h1
    have h2 : 2 * Real.pi * (3 * (2 * gC) * (relTB k - relTA k) + 7 / 2) / wallGap k
        ≤ 23 * (wallK k / k) := gC'
    linarith only [h1, h2]
  -- the moving clock's rate
  have hrate := wall_observer_clock_rate_relation (K := 1200 * wallN k * wallN k)
    (by positivity) M hΔ0 (p := 1 / 2) (by norm_num)
  rw [hRA] at hrate
  have hκB0 : 0 ≤ (wallGap k + (ringLen (1200 * wallN k * wallN k) / (M + 1 : ℕ)) ^ 2 * (1 / 2) ^
      3 / 6) := by
    have := hΔ0
    positivity
  have hκB : (wallGap k + (ringLen (1200 * wallN k * wallN k) / (M + 1 : ℕ)) ^ 2 * (1 / 2) ^ 3 /
      6) * (8 * wallK k) ≤ 8 * (k : ℝ) + 1 := by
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
  obtain ⟨sq, hsq⟩ : ∃ sq, sq = Real.sqrt (1 - vRel 1 1 (1 / 2) ^ 2) := ⟨_, rfl⟩
  have hsq0 : 0 ≤ sq := by rw [hsq]; exact Real.sqrt_nonneg _
  have hsq1 : sq ≤ 1 := by
    rw [hsq, Real.sqrt_le_iff]
    exact ⟨zero_le_one, by nlinarith only [sq_nonneg (vRel 1 1 (1 / 2))]⟩
  rw [← hsq] at hrate ⊢
  have hr1 : |ringRate (1200 * wallN k * wallN k) M (1 / 2) (wallGap k) / wallGap k - sq| ≤
      (wallGap k + (ringLen (1200 * wallN k * wallN k) / (M + 1 : ℕ)) ^ 2 * (1 / 2) ^ 3 / 6) := by
    have e : ringRate (1200 * wallN k * wallN k) M (1 / 2) (wallGap k) / wallGap k - sq =
        (ringRate (1200 * wallN k * wallN k) M (1 / 2) (wallGap k) - sq * wallGap k) / wallGap k
            := by
      field_simp
    rw [e, abs_div, abs_of_pos hΔ0, div_le_iff₀ hΔ0]
    exact hrate
  have hT2 : |(ringRate (1200 * wallN k * wallN k) M (1 / 2) (wallGap k) / wallGap k - sq) *
      relTA k| ≤ wallK k / k := by
    rw [abs_mul, abs_of_nonneg tA0]
    have h1 : |ringRate (1200 * wallN k * wallN k) M (1 / 2) (wallGap k) / wallGap k - sq| *
        relTA k ≤ (wallGap k + (ringLen (1200 * wallN k * wallN k) / (M + 1 : ℕ)) ^ 2 * (1 / 2) ^
            3 / 6) * (8 * wallK k) :=
      mul_le_mul hr1 tA8 tA0 hκB0
    have h2 : 8 * (k : ℝ) + 1 ≤ wallK k / k := by
      rw [le_div_iff₀ hX0]
      nlinarith only [hKX, hX]
    linarith only [h1, hκB, h2]
  -- the two gate times
  have hT3 : |relTA k - 2 * relTa k M / (1 + vRel 1 1 (1 / 2))| ≤ 31 / 10 * (wallK k / k) := by
    have eA : relTA k = wallK k * ((Real.pi - 5000 * wallDelta k) / (radarRateA k * wallK k +
        vRel 1 1 (1 / 2))) := by
      unfold relTA
      rw [← hbK, ← add_mul]
      field_simp
    have ea : 2 * relTa k M / (1 + vRel 1 1 (1 / 2))
        = wallK k * ((Real.pi - 2006 * wallDelta k - 2 * (radarRateB k * radarTau k M))
          / (radarRateA k * wallK k * (1 + vRel 1 1 (1 / 2)))) := by
      unfold relTa
      have h1v : (1 : ℝ) + vRel 1 1 (1 / 2) ≠ 0 := by linarith only [hv.1]
      field_simp
      ring
    have hr := arrival_ratio_le (A := radarRateA k * wallK k) (v := vRel 1 1 (1 / 2))
      (P₁ := Real.pi - 5000 * wallDelta k) (P₂ := Real.pi - 2006 * wallDelta k - 2 * (radarRateB
          k * radarTau k M))
      (g := 2 * (radarRateB k * radarTau k M) + 3000 * wallDelta k) (q := 1 / (k : ℝ) ^ 2) hinv0
          hinv2 haK haK1
      hv2 hv.2 (by linarith only [hδs, hπ3, c_δ]) (by linarith only [hπ4, c_δ])
      (by
        rw [abs_le]
        constructor <;> linarith only [hφ0, c_δ])
    rw [eA, ea, ← mul_sub, abs_mul, abs_of_pos hK0]
    have hd' : 3000 * wallDelta k ≤ 3 / 100 * (1 / (k : ℝ)) := by
      unfold wallDelta
      have e : 3000 * (1 / (10 ^ 5 * (k : ℝ))) = 3 / 100 * (1 / (k : ℝ)) := by
        field_simp
        norm_num
      rw [e]
    have hq' : 3 * (1 / (k : ℝ) ^ 2) ≤ 3 / 100 * (1 / (k : ℝ)) := by
      have e : 3 * (1 / (k : ℝ) ^ 2) = 3 * (1 / (k : ℝ)) * (1 / (k : ℝ)) := by
        field_simp
      rw [e]
      have h1 : (1 : ℝ) / (k : ℝ) ≤ 1 / 100 := by
        rw [div_le_div_iff₀ hX0 (by norm_num)]
        linarith only [hX]
      have h0 : (0 : ℝ) ≤ 1 / (k : ℝ) := by positivity
      nlinarith only [h1, h0]
    have hfin : 2 * (radarRateB k * radarTau k M) + 3000 * wallDelta k + 3 * (1 / (k : ℝ) ^ 2)
        ≤ 31 / 10 * (1 / (k : ℝ)) := by
      have h0 : (0 : ℝ) ≤ 1 / (k : ℝ) := by positivity
      linarith only [hφs, hd', hq', h0]
    have e3 : 31 / 10 * (wallK k / k) = wallK k * (31 / 10 * (1 / (k : ℝ))) := by ring
    rw [e3]
    exact mul_le_mul_of_nonneg_left (hr.trans hfin) hK0.le
  -- together
  have h1v : (0 : ℝ) < 1 + vRel 1 1 (1 / 2) := by linarith only [hv.1]
  have hDop0 : 0 ≤ 2 * sq / (1 + vRel 1 1 (1 / 2)) := by positivity
  have hDop : 2 * sq / (1 + vRel 1 1 (1 / 2)) ≤ 10 / 7 := by
    rw [div_le_iff₀ h1v]
    linarith only [hsq1, hv2]
  have hkk : 0 ≤ wallK k / (k : ℝ) := by positivity
  have hsplit : (Nc : ℝ) * (2 * Real.pi) / wallGap k
        - 2 * sq / (1 + vRel 1 1 (1 / 2)) * ((Nb : ℝ) * (2 * Real.pi) / wallGap k)
      = ((Nc : ℝ) * (2 * Real.pi) / wallGap k - ringRate (1200 * wallN k * wallN k) M (1 / 2)
          (wallGap k) / wallGap k * relTA k)
        + (ringRate (1200 * wallN k * wallN k) M (1 / 2) (wallGap k) / wallGap k - sq) * relTA k
        + sq * (relTA k - 2 * relTa k M / (1 + vRel 1 1 (1 / 2)))
        - 2 * sq / (1 + vRel 1 1 (1 / 2)) * ((Nb : ℝ) * (2 * Real.pi) / wallGap k - relTa k M) := by
    field_simp
    ring
  have hmainE : |(Nc : ℝ) * (2 * Real.pi) / wallGap k
        - 2 * sq / (1 + vRel 1 1 (1 / 2)) * ((Nb : ℝ) * (2 * Real.pi) / wallGap k)|
      ≤ (75 + 3 * σ) * (wallK k / k) := by
    rw [hsplit]
    have a1 := abs_le.1 ec'
    have a2 := abs_le.1 hT2
    have a3 : |sq * (relTA k - 2 * relTa k M / (1 + vRel 1 1 (1 / 2)))| ≤ 31 / 10 * (wallK k / k)
        := by
      rw [abs_mul, abs_of_nonneg hsq0]
      have := abs_nonneg (relTA k - 2 * relTa k M / (1 + vRel 1 1 (1 / 2)))
      nlinarith only [hT3, hsq1, hsq0, this]
    have a4 : |2 * sq / (1 + vRel 1 1 (1 / 2)) * ((Nb : ℝ) * (2 * Real.pi) / wallGap k - relTa k M)|
        ≤ 10 / 7 * ((23 + σ) * (wallK k / k)) := by
      rw [abs_mul, abs_of_nonneg hDop0]
      exact mul_le_mul hDop eb' (abs_nonneg _) (by norm_num)
    have a3' := abs_le.1 a3
    have a4' := abs_le.1 a4
    rw [abs_le]
    constructor <;>
      linarith only [a1.1, a1.2, a2.1, a2.2, a3'.1, a3'.2, a4'.1, a4'.2, hkk, hσk]
  have hkq : (1 : ℝ) / (k : ℝ) ≤ 1 / 100 := by
    rw [div_le_div_iff₀ hX0 (by norm_num)]
    linarith only [hX]
  have hkq0 : (0 : ℝ) ≤ 1 / (k : ℝ) := by positivity
  have hnum0 : 0 ≤ Real.pi / 2 - 1003 * wallDelta k - radarRateB k * radarTau k M := by
    linarith only [hφ10, hδs, hπ3, c_δ]
  have erel : relTa k M
      = (Real.pi / 2 - 1003 * wallDelta k - radarRateB k * radarTau k M) * (1 / radarRateA k) := by
    unfold relTa
    ring
  have hqK : 1 / (k : ℝ) ^ 2 * wallK k ≤ 1 / 100 * (wallK k / k) := by
    have e : 1 / (k : ℝ) ^ 2 * wallK k = 1 / (k : ℝ) * (wallK k / k) := by
      field_simp
    rw [e]
    exact mul_le_mul_of_nonneg_right hkq hkk
  have hrelB : |relTa k M - Real.pi / 2 * wallK k| ≤ 8 / 5 * (wallK k / k) := by
    have l1 := mul_le_mul_of_nonneg_left hinvA1 hnum0
    have l2 := mul_le_mul_of_nonneg_left hinvA2 hnum0
    rw [← erel] at l1 l2
    have hd : 1003 * wallDelta k = 1003 / 100000 * (1 / (k : ℝ)) := by
      unfold wallDelta
      field_simp
      norm_num
    have l3 : (1003 * wallDelta k + radarRateB k * radarTau k M) * wallK k
        ≤ 152 / 100 * (1 / (k : ℝ)) * wallK k :=
      mul_le_mul_of_nonneg_right (by rw [hd]; linarith only [hφs, hkq0]) hK0.le
    have e1 : 152 / 100 * (1 / (k : ℝ)) * wallK k = 152 / 100 * (wallK k / k) := by ring
    rw [e1] at l3
    have l4 : (Real.pi / 2 - 1003 * wallDelta k - radarRateB k * radarTau k M)
        * (wallK k * (1 + 3 * (1 / (k : ℝ) ^ 2)))
        ≤ Real.pi / 2 * (wallK k * (1 + 3 * (1 / (k : ℝ) ^ 2))) :=
      mul_le_mul_of_nonneg_right (by linarith only [hφ0, c_δ]) (by positivity)
    have e2 : Real.pi / 2 * (wallK k * (1 + 3 * (1 / (k : ℝ) ^ 2)))
        = Real.pi / 2 * wallK k + 3 * Real.pi / 2 * (1 / (k : ℝ) ^ 2 * wallK k) := by ring
    rw [e2] at l4
    have l5 : 3 * Real.pi / 2 * (1 / (k : ℝ) ^ 2 * wallK k)
        ≤ 3 * Real.pi / 2 * (1 / 100 * (wallK k / k)) :=
      mul_le_mul_of_nonneg_left hqK (by positivity)
    have l6 : 3 * Real.pi / 2 * (1 / 100 * (wallK k / k)) ≤ 1 / 10 * (wallK k / k) := by
      nlinarith only [hπ4, hkk]
    rw [abs_le]
    constructor
    · linarith only [l1, l3, hkk]
    · linarith only [l2, l4, l5, l6, hkk]
  have hdb : |(Nb : ℝ) * (2 * Real.pi) / wallGap k - Real.pi / 2 * wallK k|
      ≤ (25 + σ) * (wallK k / k) := by
    have a6 := abs_le.1 eb'
    have a7 := abs_le.1 hrelB
    rw [abs_le]
    constructor <;> linarith only [a6.1, a6.2, a7.1, a7.2, hkk, hσk]
  have hdc : |(Nc : ℝ) * (2 * Real.pi) / wallGap k - sq * (Real.pi * wallK k / (1 + vRel 1 1 (1 /
      2)))|
      ≤ (30 + σ) * (wallK k / k) := by
    have es : (Nc : ℝ) * (2 * Real.pi) / wallGap k - sq * (Real.pi * wallK k / (1 + vRel 1 1 (1 /
        2)))
        = ((Nc : ℝ) * (2 * Real.pi) / wallGap k - ringRate (1200 * wallN k * wallN k) M (1 / 2)
            (wallGap k) / wallGap k * relTA k)
          + (ringRate (1200 * wallN k * wallN k) M (1 / 2) (wallGap k) / wallGap k - sq) * relTA k
          + sq * (relTA k - 2 * relTa k M / (1 + vRel 1 1 (1 / 2)))
          + 2 * sq / (1 + vRel 1 1 (1 / 2)) * (relTa k M - Real.pi / 2 * wallK k) := by
      field_simp
      ring
    rw [es]
    have a8 : |2 * sq / (1 + vRel 1 1 (1 / 2)) * (relTa k M - Real.pi / 2 * wallK k)|
        ≤ 10 / 7 * (8 / 5 * (wallK k / k)) := by
      rw [abs_mul, abs_of_nonneg hDop0]
      exact mul_le_mul hDop hrelB (abs_nonneg _) (by norm_num)
    have a8' := abs_le.1 a8
    have a1 := abs_le.1 ec'
    have a2 := abs_le.1 hT2
    have a3 : |sq * (relTA k - 2 * relTa k M / (1 + vRel 1 1 (1 / 2)))|
        ≤ 31 / 10 * (wallK k / k) := by
      rw [abs_mul, abs_of_nonneg hsq0]
      have := abs_nonneg (relTA k - 2 * relTa k M / (1 + vRel 1 1 (1 / 2)))
      nlinarith only [hT3, hsq1, hsq0, this]
    have a3' := abs_le.1 a3
    rw [abs_le]
    constructor <;>
      linarith only [a1.1, a1.2, a2.1, a2.2, a3'.1, a3'.2, a8'.1, a8'.2, hkk, hσk]
  refine ⟨hmainE, fun hk3 => ?_, hdb, hdc⟩
  -- a clock with no dilation
  have hX3 : (1000 : ℝ) ≤ k := by exact_mod_cast hk3
  have hkk3 : wallK k / (k : ℝ) ≤ wallK k / 1000 := by
    rw [div_le_div_iff₀ hX0 (by norm_num)]
    nlinarith only [hX3, hK0]
  have hsq2 : sq ≤ 9166 / 10000 := by
    rw [hsq, Real.sqrt_le_iff]
    exact ⟨by norm_num, by nlinarith only [hv2]⟩
  have hWl : 115 / 1000 ≤ 2 * (1 - sq) / (1 + vRel 1 1 (1 / 2)) := by
    rw [le_div_iff₀ h1v]
    linarith only [hsq2, hv.2]
  have hta3 : 1568 / 1000 * wallK k ≤ relTa k M := by
    unfold relTa
    rw [le_div_iff₀ ha0]
    have h1 : radarRateB k * radarTau k M ≤ 3 / 2000 := by
      have : (1 : ℝ) / (k : ℝ) ≤ 1 / 1000 := by
        rw [div_le_div_iff₀ hX0 (by norm_num)]
        linarith only [hX3]
      linarith only [hφs, this]
    have h2 : 1568 / 1000 * wallK k * radarRateA k = 1568 / 1000 * (radarRateA k * wallK k) := by
      ring
    rw [h2]
    linarith only [haK1, h1, hδs, Real.pi_gt_d2, c_δ]
  have hσk3 : σ * (wallK k / k) ≤ wallK k / 1000 :=
    (mul_le_of_le_one_left hkk hσ1).trans hkk3
  have hB3 : 1544 / 1000 * wallK k ≤ (Nb : ℝ) * (2 * Real.pi) / wallGap k := by
    have := abs_le.1 eb'
    linarith only [this.1, hta3, hkk3, hσk3]
  have hWB : 177 / 1000 * wallK k
      ≤ 2 * (1 - sq) / (1 + vRel 1 1 (1 / 2)) * ((Nb : ℝ) * (2 * Real.pi) / wallGap k) :=
    calc 177 / 1000 * wallK k ≤ 115 / 1000 * (1544 / 1000 * wallK k) := by
          nlinarith only [hK0]
      _ ≤ _ := mul_le_mul hWl hB3 (by linarith only [hK0]) (le_trans (by norm_num) hWl)
  have e3 : (Nc : ℝ) * (2 * Real.pi) / wallGap k
        - 2 / (1 + vRel 1 1 (1 / 2)) * ((Nb : ℝ) * (2 * Real.pi) / wallGap k)
      = ((Nc : ℝ) * (2 * Real.pi) / wallGap k
          - 2 * sq / (1 + vRel 1 1 (1 / 2)) * ((Nb : ℝ) * (2 * Real.pi) / wallGap k))
        - 2 * (1 - sq) / (1 + vRel 1 1 (1 / 2)) * ((Nb : ℝ) * (2 * Real.pi) / wallGap k) := by
    field_simp
    ring
  rw [e3]
  have a5 := abs_le.1 hmainE
  refine lt_of_lt_of_le ?_ (neg_le_abs _)
  linarith only [a5.2, hWB, hkk3, hK0, hσk3, hσk]

set_option maxHeartbeats 1600000 in
/-- ★★★ **The mid encounter releases a return packet, and the moving clock reads its arrival.**
For every `k ≥ 100` and every ring with `M + 1 = 4Q` sites, `M ≥ 210000 N³`, `N = 10¹⁶ k⁴`: on
one arena under one energy, the wall family's light messenger, a clock at rest at the quarter
turn, the family's moving clock, and a second light packet at rest at the quarter turn until
the event pointer's window releases it. There are strengths such that, from the start `(1/12,
0)` of the three pointers, at every choice of flow times in the two reading windows:

* the mid clock's pointer has a tick count `N_b`, stopped when the messenger enters the mid
  clock's zone;
* the moving clock's pointer has a tick count `N_c`, stopped when the released packet reaches
  the moving clock;
* `|N_c · 2π/Δ − (2 √(1 − v²)/(1 + v)) · N_b · 2π/Δ| ≤ 75 K/k`, `v` the band velocity of the
  moving clock.

The factor `2 √(1 − v²)/(1 + v)` is `2 √((1 − v)/(1 + v))`: the round trip `2/(1 + v)` of a
signal sent after a receding clock, times that clock's own rate `√(1 − v²)`. For `k ≥ 1000` the
comparison with the factor `2/(1 + v)`, a clock with no dilation, fails by more than `75 K/k`.

**The control**, with the same strengths, clocks and return packet: from the messenger
prepared at the packet time `relT0`, `2000 δ` beyond the mid clock, at every flow time
`t ≤ 3K` the released clock is `0`, so the return packet is where it was prepared, and the
moving clock's pointer has a count `N` with `|2π N − R_B t| ≤ 7π`: it has not stopped. -/
theorem released_wall_family {k : ℕ} (hk : 100 ≤ k) {M Q : ℕ}
    (hM : 210000 * wallN k ^ 2 * wallN k ≤ M) (hQ : M + 1 = 4 * Q) :
    ∃ (hψ : oddWall (L := M + 1) 1 (wallMu k) (ringLen (1200 * wallN k * wallN k))
          (Finset.Ico (600 * (wallN k : ℤ) * wallN k) (600 * (wallN k : ℤ) * wallN k + wallN k))
          (flatAmpN (wallN k)) (radarRateB k * radarTau k M / radarRateA k) ≠ 0)
      (hψ0 : oddWall (L := M + 1) 1 (wallMu k) (ringLen (1200 * wallN k * wallN k))
          (Finset.Ico (600 * (wallN k : ℤ) * wallN k) (600 * (wallN k : ℤ) * wallN k + wallN k))
          (flatAmpN (wallN k)) (relT0 k) ≠ 0)
      (hψR : oddWall (L := M + 1) 1 (wallMu k) (ringLen (1200 * wallN k * wallN k))
          (Finset.Ico (600 * (wallN k : ℤ) * wallN k) (600 * (wallN k : ℤ) * wallN k + wallN k))
          (flatAmpN (wallN k)) (-(Real.pi / 2) / radarRateA k) ≠ 0)
      (gB gC : ℝ)
      (hΨB : devicePacket (L := M + 1) (ringHop (1200 * wallN k * wallN k) M) 1
        (1 + wallGap k) (wallWindow (wallN k) ∪ negWin (wallWindow (wallN k)))
        (oddExt (wallWindow (wallN k)) (flatAmpN (wallN k)))
        (-(Real.pi / (2 * ringRate (1200 * wallN k * wallN k) M 0 (wallGap k)))) ≠ 0)
      (hΨC : devicePacket (L := M + 1) (ringHop (1200 * wallN k * wallN k) M) 1
        (1 + wallGap k) (flatWindow (wallN k) (wallN k) ∪ negWin (flatWindow (wallN k) (wallN k)))
        (oddExt (flatWindow (wallN k) (wallN k)) (flatAmpN (wallN k)))
        (-(Real.pi / (2 * ringRate (1200 * wallN k * wallN k) M (1 / 2) (wallGap k)))) ≠ 0),
      0 < gB ∧ 0 < gC
      ∧ (∀ (D : ℕ) (e : (WMi M × (WDi M × WDi M)) × WMi M ≃ Fin (D + 1)),
        ∀ sb, relTb k M ≤ sb → sb ≤ relTc k M → ∀ sc, relTB k ≤ sc → sc ≤ relTC k →
        ∃ Nb Nc : ℕ,
          IsTickCount {x : Tower D 2 | towerPointers D 2 x 1 ∈ readyArc 2}
              {x : Tower D 2 | towerPointers D 2 x 1 ∈ displayArc}
              (relWallRunAt k M gB gC e (chainRay _ hψ) (chainRay _ hψR)
                (deviceRay (deviceShift (((Q : ℕ) : ZMod (M + 1))) _)
                  (deviceShift_ne_zero _ hΨB)) (deviceRay _ hΨC)) sb Nb
          ∧ IsTickCount {x : Tower D 2 | towerPointers D 2 x 2 ∈ readyArc 2}
              {x : Tower D 2 | towerPointers D 2 x 2 ∈ displayArc}
              (relWallRunAt k M gB gC e (chainRay _ hψ) (chainRay _ hψR)
                (deviceRay (deviceShift (((Q : ℕ) : ZMod (M + 1))) _)
                  (deviceShift_ne_zero _ hΨB)) (deviceRay _ hΨC)) sc Nc
          ∧ |(Nc : ℝ) * (2 * Real.pi) / wallGap k
                - 2 * Real.sqrt (1 - vRel 1 1 (1 / 2) ^ 2) / (1 + vRel 1 1 (1 / 2))
                  * ((Nb : ℝ) * (2 * Real.pi) / wallGap k)|
              ≤ 75 * (wallK k / k)
          ∧ (1000 ≤ k → 75 * (wallK k / k)
              < |(Nc : ℝ) * (2 * Real.pi) / wallGap k
                - 2 / (1 + vRel 1 1 (1 / 2)) * ((Nb : ℝ) * (2 * Real.pi) / wallGap k)|))
      ∧ ∀ t, 0 ≤ t → t ≤ 3 * wallK k →
        relFamClock k M (chainRay _ hψ0)
            (deviceRay (deviceShift (((Q : ℕ) : ZMod (M + 1))) _) (deviceShift_ne_zero _ hΨB))
            (deviceRay _ hΨC) t = 0
          ∧ ∀ (D : ℕ) (e : (WMi M × (WDi M × WDi M)) × WMi M ≃ Fin (D + 1)),
            ∃ N : ℕ,
              IsTickCount {x : Tower D 2 | towerPointers D 2 x 2 ∈ readyArc 2}
                  {x : Tower D 2 | towerPointers D 2 x 2 ∈ displayArc}
                  (relWallRunAt k M gB gC e (chainRay _ hψ0) (chainRay _ hψR)
                    (deviceRay (deviceShift (((Q : ℕ) : ZMod (M + 1))) _)
                      (deviceShift_ne_zero _ hΨB)) (deviceRay _ hΨC)) t N
              ∧ |(N : ℝ) * (2 * Real.pi)
                  - ringRate (1200 * wallN k * wallN k) M (1 / 2) (wallGap k) * t|
                ≤ 7 * Real.pi := by
  obtain ⟨hψ, hψ0, hψR, gB, gC, hΨB, hΨC, hgB0, hgC0, HB, HC, Hctl, -, -, -, -, -, -,
    Har⟩ :=
    released_wall_histories hk hM hQ
  refine ⟨hψ, hψ0, hψR, gB, gC, hΨB, hΨC, hgB0, hgC0, fun D e sb hb1' hb2' sc hc1' hc2' => ?_,
    fun t ht0 ht3 => ⟨(Hctl t ht0 ht3).1, fun D e => ?_⟩⟩
  · have hslope : (scaledTrainF_periodic 1).deriv_periodic.lift (0 : AddCircle (1 : ℝ)) = -1 :=
      scaledTrainF_deriv_lift_zero 1
    have hflow := relCascade_flow e (compositeH_isHermitian (famDirac_isHermitian k M)
          (compositeH_isHermitian (famDevice_isHermitian k M) (famDevice_isHermitian k M)))
      (coincProj_isHermitian (Prod.fst : WMi M → ZMod (M + 1))
          (fun k' : WDi M × WDi M => (fun x : WDi M => x.1.1) k'.1)
          (wallNear (M + 1) (1000 * wallDelta k))) (famDirac_isHermitian k M)
              (scaledTrainF_periodic (1 / (16 * wallK k)))
      (arcWindow_periodic (1 / 12 + 3 / 8) (3 / 8 - 50 * wallDelta k) (3 / 8 - 100 * wallDelta k))
      (scaledTrainF_periodic 1) (contDiff_scaledTrainF (1 / (16 * wallK k))) (contDiff_arcWindow _
          _ _)
      (contDiff_scaledTrainF 1) (relGm k M gB gC) 1
      (prodRay (chainRay _ hψ)
          (prodRay (deviceRay (deviceShift (((Q : ℕ) : ZMod (M + 1))) _)
            (deviceShift_ne_zero _ hΨB)) (deviceRay _ hΨC))) (chainRay _ hψR) (1 / 12) (0 :
                AddCircle (1 : ℝ))
      (ψ := fun _ => ((((1 / 12 : ℝ) : CircleFibre)), (0 : AddCircle (1 : ℝ)))) rfl (fun _ =>
          scaledTrainF_lift_zero 1) 2
    have hrep : rep (((1 / 12 : ℝ) : CircleFibre)) = 1 / 12 :=
      rep_coe_of_mem_Ioc ⟨by norm_num, by norm_num⟩
    have hγB : ∀ t : ℝ, towerPointers D 2 ((relWallRunAt k M gB gC e (chainRay _ hψ) (chainRay _
        hψR)
        (deviceRay (deviceShift (((Q : ℕ) : ZMod (M + 1))) _) (deviceShift_ne_zero _ hΨB))
        (deviceRay _ hΨC)) t) 1
        = pshift (coincShift (famDirac_isHermitian k M) (famDevice_isHermitian k M)
            (gateOp (Prod.fst : WMi M → ZMod (M + 1)) (fun x : WDi M => x.1.1) (fun k' k'' => ¬
                wallNear (M + 1) (1000 * wallDelta k) k' k'')
              (levelSwap (WMi M))) (-gB) (chainRay _ hψ)
            (deviceRay (deviceShift (((Q : ℕ) : ZMod (M + 1))) _)
              (deviceShift_ne_zero _ hΨB)) t) ((((1 / 12 : ℝ) : CircleFibre)), (0 : AddCircle (1 :
                  ℝ))) := fun t => by
      refine (congrArg (fun z => towerPointers D 2 z 1) (hflow t)).trans ?_
      rw [towerPointers_gatedStart]
      show pshift ((scaledTrainF_periodic 1).deriv_periodic.lift (0 : AddCircle (1 : ℝ))
        * ∫ u in (0 : ℝ)..t, -2 * arenaObs (relGm k M gB gC 0) _) _ = _
      rw [relWall_first_shift (Prod.fst : WMi M → ZMod (M + 1)) (fun x : WDi M => x.1.1) (fun x :
          WDi M => x.1.1) (Prod.fst : WMi M → ZMod (M + 1))
        (wallNear (M + 1) (1000 * wallDelta k)) _ _ (famDirac_isHermitian k M)
        (famDevice_isHermitian k M) (famDevice_isHermitian k M) (famDirac_isHermitian k M)
        (scaledTrainF_periodic (1 / (16 * wallK k))) (scaledTrainF_lift_zero _), hslope,
            neg_one_mul]
    have hγC : ∀ t : ℝ, towerPointers D 2 ((relWallRunAt k M gB gC e (chainRay _ hψ) (chainRay _
        hψR)
        (deviceRay (deviceShift (((Q : ℕ) : ZMod (M + 1))) _) (deviceShift_ne_zero _ hΨB))
        (deviceRay _ hΨC)) t) 2
        = pshift (pathShift (gateOp (Prod.fst : WMi M → ZMod (M + 1)) (fun x : WDi M => x.1.1)
            (fun k' k'' => ¬ wallNear (M + 1) (3000 * wallDelta k) k' k'') (levelSwap (WMi M)))
                (-gC)
            (fun s => prodRay (arenaKick (idxFreeU (famDirac_isHermitian k M)
                (relClock (compositeH_isHermitian (famDirac_isHermitian k M)
          (compositeH_isHermitian (famDevice_isHermitian k M) (famDevice_isHermitian k M)))
                  (coincProj_isHermitian (Prod.fst : WMi M → ZMod (M + 1))
          (fun k' : WDi M × WDi M => (fun x : WDi M => x.1.1) k'.1)
          (wallNear (M + 1) (1000 * wallDelta k)))
                  (scaledTrainF_periodic (1 / (16 * wallK k))) (arcWindow (1 / 12 + 3 / 8) (3 / 8 -
                      50 * wallDelta k) (3 / 8 - 100 * wallDelta k)) 1
                  (prodRay (chainRay _ hψ)
          (prodRay (deviceRay (deviceShift (((Q : ℕ) : ZMod (M + 1))) _)
            (deviceShift_ne_zero _ hΨB)) (deviceRay _ hΨC))) (1 / 12) (0 : AddCircle (1 : ℝ)) s))
                (chainRay _ hψR))
              (arenaKick (idxFreeU (famDevice_isHermitian k M) s) (deviceRay _ hΨC))) t)
            ((((1 / 12 : ℝ) : CircleFibre)), (0 : AddCircle (1 : ℝ))) := fun t => by
      refine (congrArg (fun z => towerPointers D 2 z 2) (hflow t)).trans ?_
      rw [towerPointers_gatedStart]
      show pshift ((scaledTrainF_periodic 1).deriv_periodic.lift (0 : AddCircle (1 : ℝ))
        * ∫ u in (0 : ℝ)..t, -2 * arenaObs (relGm k M gB gC 1) _) _ = _
      rw [relWall_second_shift (Prod.fst : WMi M → ZMod (M + 1)) (fun x : WDi M => x.1.1) (fun x :
          WDi M => x.1.1) (Prod.fst : WMi M → ZMod (M + 1))
        (wallNear (M + 1) (1000 * wallDelta k)) _ _ (famDirac_isHermitian k M)
        (famDevice_isHermitian k M) (famDevice_isHermitian k M) (famDirac_isHermitian k M)
        (scaledTrainF_periodic (1 / (16 * wallK k))) (scaledTrainF_lift_zero _), hslope,
            neg_one_mul]
    obtain ⟨Nb, cb, eb⟩ := HB.exists_count (X := Tower D 2)
      (π := fun x => towerPointers D 2 x 1) (γ := (relWallRunAt k M gB gC e (chainRay _ hψ)
          (chainRay _ hψR)
        (deviceRay (deviceShift (((Q : ℕ) : ZMod (M + 1))) _) (deviceShift_ne_zero _ hΨB))
        (deviceRay _ hΨC))) hrep (fun t _ _ => hγB t) sb hb1' hb2'
    obtain ⟨Nc, cc, ec⟩ := HC.exists_count (X := Tower D 2)
      (π := fun x => towerPointers D 2 x 2) (γ := (relWallRunAt k M gB gC e (chainRay _ hψ)
          (chainRay _ hψR)
        (deviceRay (deviceShift (((Q : ℕ) : ZMod (M + 1))) _) (deviceShift_ne_zero _ hΨB))
        (deviceRay _ hΨC))) hrep (fun t _ _ => hγC t) sc hc1' hc2'
    obtain ⟨m1, m2, -, -⟩ := Har 0 le_rfl zero_le_one Nb Nc (by rw [add_zero]; exact eb)
      (by rw [add_zero]; exact ec)
    rw [mul_zero, add_zero] at m1 m2
    exact ⟨Nb, Nc, cb, cc, m1, m2⟩
  · have hslope : (scaledTrainF_periodic 1).deriv_periodic.lift (0 : AddCircle (1 : ℝ)) = -1 :=
      scaledTrainF_deriv_lift_zero 1
    have hflow0 := relCascade_flow e (compositeH_isHermitian (famDirac_isHermitian k M)
          (compositeH_isHermitian (famDevice_isHermitian k M) (famDevice_isHermitian k M)))
      (coincProj_isHermitian (Prod.fst : WMi M → ZMod (M + 1))
          (fun k' : WDi M × WDi M => (fun x : WDi M => x.1.1) k'.1)
          (wallNear (M + 1) (1000 * wallDelta k))) (famDirac_isHermitian k M)
              (scaledTrainF_periodic (1 / (16 * wallK k)))
      (arcWindow_periodic (1 / 12 + 3 / 8) (3 / 8 - 50 * wallDelta k) (3 / 8 - 100 * wallDelta k))
      (scaledTrainF_periodic 1) (contDiff_scaledTrainF (1 / (16 * wallK k))) (contDiff_arcWindow _
          _ _)
      (contDiff_scaledTrainF 1) (relGm k M gB gC) 1
      (prodRay (chainRay _ hψ0)
          (prodRay (deviceRay (deviceShift (((Q : ℕ) : ZMod (M + 1))) _)
            (deviceShift_ne_zero _ hΨB)) (deviceRay _ hΨC))) (chainRay _ hψR) (1 / 12) (0 :
                AddCircle (1 : ℝ))
      (ψ := fun _ => ((((1 / 12 : ℝ) : CircleFibre)), (0 : AddCircle (1 : ℝ)))) rfl (fun _ =>
          scaledTrainF_lift_zero 1) 2
    have hrep : rep (((1 / 12 : ℝ) : CircleFibre)) = 1 / 12 :=
      rep_coe_of_mem_Ioc ⟨by norm_num, by norm_num⟩
    have hγC0 : ∀ t : ℝ, towerPointers D 2 ((relWallRunAt k M gB gC e (chainRay _ hψ0) (chainRay
        _ hψR)
        (deviceRay (deviceShift (((Q : ℕ) : ZMod (M + 1))) _) (deviceShift_ne_zero _ hΨB))
        (deviceRay _ hΨC)) t) 2
        = pshift (pathShift (gateOp (Prod.fst : WMi M → ZMod (M + 1)) (fun x : WDi M => x.1.1)
            (fun k' k'' => ¬ wallNear (M + 1) (3000 * wallDelta k) k' k'') (levelSwap (WMi M)))
                (-gC)
            (fun s => prodRay (arenaKick (idxFreeU (famDirac_isHermitian k M)
                (relClock (compositeH_isHermitian (famDirac_isHermitian k M)
          (compositeH_isHermitian (famDevice_isHermitian k M) (famDevice_isHermitian k M)))
                  (coincProj_isHermitian (Prod.fst : WMi M → ZMod (M + 1))
          (fun k' : WDi M × WDi M => (fun x : WDi M => x.1.1) k'.1)
          (wallNear (M + 1) (1000 * wallDelta k)))
                  (scaledTrainF_periodic (1 / (16 * wallK k))) (arcWindow (1 / 12 + 3 / 8) (3 / 8 -
                      50 * wallDelta k) (3 / 8 - 100 * wallDelta k)) 1
                  (prodRay (chainRay _ hψ0)
          (prodRay (deviceRay (deviceShift (((Q : ℕ) : ZMod (M + 1))) _)
            (deviceShift_ne_zero _ hΨB)) (deviceRay _ hΨC))) (1 / 12) (0 : AddCircle (1 : ℝ)) s))
                (chainRay _ hψR))
              (arenaKick (idxFreeU (famDevice_isHermitian k M) s) (deviceRay _ hΨC))) t)
            ((((1 / 12 : ℝ) : CircleFibre)), (0 : AddCircle (1 : ℝ))) := fun t => by
      refine (congrArg (fun z => towerPointers D 2 z 2) (hflow0 t)).trans ?_
      rw [towerPointers_gatedStart]
      show pshift ((scaledTrainF_periodic 1).deriv_periodic.lift (0 : AddCircle (1 : ℝ))
        * ∫ u in (0 : ℝ)..t, -2 * arenaObs (relGm k M gB gC 1) _) _ = _
      rw [relWall_second_shift (Prod.fst : WMi M → ZMod (M + 1)) (fun x : WDi M => x.1.1) (fun x :
          WDi M => x.1.1) (Prod.fst : WMi M → ZMod (M + 1))
        (wallNear (M + 1) (1000 * wallDelta k)) _ _ (famDirac_isHermitian k M)
        (famDevice_isHermitian k M) (famDevice_isHermitian k M) (famDirac_isHermitian k M)
        (scaledTrainF_periodic (1 / (16 * wallK k))) (scaledTrainF_lift_zero _), hslope,
            neg_one_mul]
    obtain ⟨N, cN, eN⟩ := (Hctl t ht0 ht3).2.exists_count (X := Tower D 2)
      (π := fun x => towerPointers D 2 x 2) (γ := (relWallRunAt k M gB gC e (chainRay _ hψ0)
          (chainRay _ hψR)
        (deviceRay (deviceShift (((Q : ℕ) : ZMod (M + 1))) _) (deviceShift_ne_zero _ hΨB))
            (deviceRay _ hΨC))) hrep
      (fun t _ _ => hγC0 t) t le_rfl le_rfl
    refine ⟨N, cN, ?_⟩
    rw [sub_self, mul_zero, zero_add] at eN
    have e7 : 2 * Real.pi * (7 / 2) = 7 * Real.pi := by ring
    rw [e7] at eN
    exact eN

end CSD.RecordLayer

end
