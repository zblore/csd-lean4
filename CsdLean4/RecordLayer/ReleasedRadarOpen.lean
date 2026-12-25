/-
Copyright (c) 2026 Zayn Blore. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zayn Blore
-/
module

public import CsdLean4.RecordLayer.ReleasedRadarFamily
public import CsdLean4.RecordLayer.ReleasedWallOpen

/-!
# The released radar run from an open set of starts

**TERM-SCOPE(Hamiltonian)** — this module uses the *restricted* sense of "Hamiltonian";
`specs/TERMS.md` records what is backed and what is not.

**Category:** 7-SigmaLayer (the record layer). BACKLOG #447, RS8: an open set of starts for the
released radar run. Assumptions UA-18, UA-22 and UA-25. Plan row UD-415 of
`specs/unified-record-spacetime-plan.md`; the route is `specs/future-work.md` §9.6, criteria 5
and 7.

`released_radar_family` (UD-410, UD-414) is for one start, on the fibres where the nine further
pointers' profiles vanish: a set of volume zero. Here its nine counts and its comparisons hold
from every start of an open set of the arena, of non-zero symplectic volume, around the
prepared start: other rays of the five carriers, other angles of all ten pointers and other
fibres. The nine histories and their margins are those of `released_wall_histories`,
`radar_family_histories` and `mid_meeting_histories`; the counts come from
`cascade_gated_open` and `cascade_away_open`; the comparisons from `radar_events_arith` with
the slack `1/5`.

* `rateTube_mono`;
* `relRadarFlow`, `relRadarRunAt_eq_flow`, `radPtrOpen`, `relRadarOpen`, `isOpen_radPtrOpen`,
  `isOpen_relRadarOpen`, `start_mem_relRadarOpen`;
* ★★★ `released_radar_open` — **for every `k ≥ 100` and every ring with `4Q` sites: an open set
  of the arena, of non-zero symplectic volume and containing the prepared start, from every
  start of which the nine pointers have tick counts in the nine reading windows; the boost by
  `v` takes the rest observer's coordinates of the far event, the mid event and the passing
  within `151 K/k`, `152 K/k` and `177 K/k` of the moving observer's; and for `k ≥ 2000` the
  velocity read from the far event is within `86/k` of `v` and the boost by it does the same
  for the three events within `1400 K/k`.**

## Exact scope

* **The open set is not quantified**: no radius is given. It is the set of starts whose nine
  further pointers start within `1/100` of `1/12` and whose nine rates stay within `1/(1000 K)`
  of the prepared run's up to the flow time `8K`; it is open by the continuity of the flow and
  the compactness of a flow-time interval.
* **The run from a start of the open set is not described.** Where the carriers and the event
  pointer are is not said; whether the return packet was released is not said. Only the nine
  counts are given.
* **The reading windows are the prepared run's.** The control of UD-408 is not carried to this
  arena or to an open set.
* **The errors are one or two `K/k` more** than at the prepared start: the drift of the rates
  adds at most a fifth of a tick to each count.
* Everything `RecordLayer/ReleasedRadarFamily.lean` states under "Exact scope" about `v`, the
  rest clocks' setting (UA-25), the number of events and the read velocity holds here too.

References: `specs/BACKLOG.md` #447 (RS8); `specs/unified-record-spacetime-plan.md` (UA-18, UA-22,
UA-25, §9.6, UD-410, UD-411, UD-414); `RecordLayer/CascadePointers.lean` (`cascade_gated_open`,
`cascade_away_open`, `cascRate`, `rateTube`); `RecordLayer/ReleasedRadarFamily.lean`
(`radar_events_arith`, `relRadarRunAt`); `RecordLayer/ReleasedWallFamily.lean`
(`released_wall_histories`); `RecordLayer/RadarFamilyHistories.lean`
(`radar_family_histories`); `RecordLayer/MidMeetingHistories.lean` (`mid_meeting_histories`);
`RecordLayer/ReleasedWallOpen.lean` (`relCascade_cascRate`, `isOpen_nearStartAngle`);
`RecordLayer/ReleasedRadarRun.lean` (`relRadar_shift_mid` to `relRadar_shift_passA`,
`relClock_congr`); `LF4/TowerVolume.lean` (`isOpenPosMeasure_towerVolume`);
`specs/future-work.md`.
-/

@[expose] public section

noncomputable section

open CSD.CV CSD.SigmaLayer CSD.LF4 Projectivization Matrix.UnitaryGroup MeasureTheory
open NormedSpace Set
open scoped Manifold ContDiff Matrix Matrix.Norms.L2Operator LinearAlgebra.Projectivization
open scoped Topology Kronecker

namespace CSD.RecordLayer

/-- A rate tube up to a later flow time is inside the tube up to an earlier one. -/
theorem rateTube_mono {X : Type*} {r : X → ℝ → ℝ} {r₀ : ℝ → ℝ} {lam T T' : ℝ} (hT : T' ≤ T)
    {z : X} (hz : z ∈ rateTube r r₀ lam T) : z ∈ rateTube r r₀ lam T' :=
  fun u hu => hz u ⟨hu.1, hu.2.trans hT⟩

-- The index type of the five carriers is a product nested six deep; the default size limit of
-- instance synthesis is too small for its `DecidableEq`.
set_option synthInstance.maxSize 2048

/-- **The flow of the released radar arena** (`relRadarRunAt`), from any start. -/
def relRadarFlow (k M : ℕ) (gA gC gW gF gV gP : ℝ) {D : ℕ} (e : ((WMi M × (WDi M × WDi M)) × WDi
    M) × WMi M ≃ Fin (D + 1))
    (r : GenArena (WMi M)) (s : ℝ) : Tower D 9 → Tower D 9 :=
  cascadeFlow
    (contMDiff_relBase e (radHa k M) (radEventP k M) (famDirac k M)
        (scaledTrainF_periodic (1 / (16 * wallK k)))
        (arcWindow_periodic (1 / 12 + 3 / 8) (3 / 8 - 50 * wallDelta k) (3 / 8 - 100 * wallDelta k))
        (contDiff_scaledTrainF (1 / (16 * wallK k)))
        (contDiff_arcWindow (1 / 12 + 3 / 8) (3 / 8 - 50 * wallDelta k) (3 / 8 - 100 * wallDelta
            k)) 1 r)
    (fun j => contMDiff_carrierEnergy (Matrix.reindex e e (radGm k M gA gC gW gF gV gP j)) j)
    (scaledTrainF_periodic 1) (contDiff_scaledTrainF 1) 9 s

theorem relRadarRunAt_eq_flow (k M : ℕ) (gA gC gW gF gV gP : ℝ) {D : ℕ}
    (e : ((WMi M × (WDi M × WDi M)) × WDi M) × WMi M ≃ Fin (D + 1)) (m r : GenArena (WMi M))
    (qf qb qa : GenArena (WDi M)) (s : ℝ) :
    relRadarRunAt k M gA gC gW gF gV gP e m r qf qb qa s = relRadarFlow k M gA gC gW gF gV gP e r s
      (gatedStart D 9 (idxArenaEquiv e (prodRay (prodRay (prodRay m (prodRay qf qb)) qa) r))
      (fun _ => ((((1 / 12 : ℝ) : CircleFibre)), (0 : AddCircle (1 : ℝ))))) :=
  rfl

/-- **One pointer's part of the open set**: pointer `j` starts within `1/100` of `1/12`, and its
rate stays within `1/(1000 K)` of the prepared run's up to the flow time `8K`. -/
def radPtrOpen (k M : ℕ) (gA gC gW gF gV gP : ℝ) {D : ℕ} (e : ((WMi M × (WDi M × WDi M)) × WDi M)
    × WMi M ≃ Fin (D + 1))
    (m r : GenArena (WMi M)) (qf qb qa : GenArena (WDi M)) (j : Fin 10) : Set (Tower D 9) :=
  {z | (towerPointers D 9 z j).1 - (((1 / 12 : ℝ)) : AddCircle (1 : ℝ)) ∈ nearZero (1 / 100)}
    ∩ rateTube (cascRate (A := fun i => Matrix.reindex e e (radGm k M gA gC gW gF gV gP i))
        (contMDiff_relBase e (radHa k M) (radEventP k M) (famDirac k M)
        (scaledTrainF_periodic (1 / (16 * wallK k)))
        (arcWindow_periodic (1 / 12 + 3 / 8) (3 / 8 - 50 * wallDelta k) (3 / 8 - 100 * wallDelta k))
        (contDiff_scaledTrainF (1 / (16 * wallK k)))
        (contDiff_arcWindow (1 / 12 + 3 / 8) (3 / 8 - 50 * wallDelta k) (3 / 8 - 100 * wallDelta
            k)) 1 r)
        (scaledTrainF_periodic 1) (contDiff_scaledTrainF 1) 9 j)
      ((cascRate (A := fun i => Matrix.reindex e e (radGm k M gA gC gW gF gV gP i))
        (contMDiff_relBase e (radHa k M) (radEventP k M) (famDirac k M)
        (scaledTrainF_periodic (1 / (16 * wallK k)))
        (arcWindow_periodic (1 / 12 + 3 / 8) (3 / 8 - 50 * wallDelta k) (3 / 8 - 100 * wallDelta k))
        (contDiff_scaledTrainF (1 / (16 * wallK k)))
        (contDiff_arcWindow (1 / 12 + 3 / 8) (3 / 8 - 50 * wallDelta k) (3 / 8 - 100 * wallDelta
            k)) 1 r)
        (scaledTrainF_periodic 1) (contDiff_scaledTrainF 1) 9 j)
        (gatedStart D 9 (idxArenaEquiv e (prodRay (prodRay (prodRay m (prodRay qf qb)) qa) r))
      (fun _ => ((((1 / 12 : ℝ) : CircleFibre)), (0 : AddCircle (1 : ℝ)))))) (1 / (1000 * wallK
          k)) (8 * wallK k)

/-- **The open set of starts**: `radPtrOpen` for each of the nine further pointers. -/
def relRadarOpen (k M : ℕ) (gA gC gW gF gV gP : ℝ) {D : ℕ} (e : ((WMi M × (WDi M × WDi M)) × WDi
    M) × WMi M ≃ Fin (D + 1))
    (m r : GenArena (WMi M)) (qf qb qa : GenArena (WDi M)) : Set (Tower D 9) :=
  ((((((((radPtrOpen k M gA gC gW gF gV gP e m r qf qb qa 1 ∩ radPtrOpen k M gA gC gW gF gV gP e
      m r qf qb qa 2)
    ∩ radPtrOpen k M gA gC gW gF gV gP e m r qf qb qa 3) ∩ radPtrOpen k M gA gC gW gF gV gP e m r
        qf qb qa 4)
    ∩ radPtrOpen k M gA gC gW gF gV gP e m r qf qb qa 5) ∩ radPtrOpen k M gA gC gW gF gV gP e m r
        qf qb qa 6)
    ∩ radPtrOpen k M gA gC gW gF gV gP e m r qf qb qa 7) ∩ radPtrOpen k M gA gC gW gF gV gP e m r
        qf qb qa 8)
    ∩ radPtrOpen k M gA gC gW gF gV gP e m r qf qb qa 9)

theorem isOpen_radPtrOpen (k M : ℕ) (gA gC gW gF gV gP : ℝ) {D : ℕ}
    (e : ((WMi M × (WDi M × WDi M)) × WDi M) × WMi M ≃ Fin (D + 1)) (m r : GenArena (WMi M))
    (qf qb qa : GenArena (WDi M)) (j : Fin 10) :
    IsOpen (radPtrOpen k M gA gC gW gF gV gP e m r qf qb qa j) :=
  (isOpen_nearStartAngle j _).inter
    (isOpen_rateTube (continuous_cascRate _ _ _ 9 j) (continuous_cascRate_time _ _ _ 9 j _) _ _)

theorem isOpen_relRadarOpen (k M : ℕ) (gA gC gW gF gV gP : ℝ) {D : ℕ}
    (e : ((WMi M × (WDi M × WDi M)) × WDi M) × WMi M ≃ Fin (D + 1)) (m r : GenArena (WMi M))
    (qf qb qa : GenArena (WDi M)) : IsOpen (relRadarOpen k M gA gC gW gF gV gP e m r qf qb qa) :=
  ((((((((isOpen_radPtrOpen k M gA gC gW gF gV gP e m r qf qb qa 1).inter
    (isOpen_radPtrOpen k M gA gC gW gF gV gP e m r qf qb qa 2)).inter
    (isOpen_radPtrOpen k M gA gC gW gF gV gP e m r qf qb qa 3)).inter
    (isOpen_radPtrOpen k M gA gC gW gF gV gP e m r qf qb qa 4)).inter
    (isOpen_radPtrOpen k M gA gC gW gF gV gP e m r qf qb qa 5)).inter
    (isOpen_radPtrOpen k M gA gC gW gF gV gP e m r qf qb qa 6)).inter
    (isOpen_radPtrOpen k M gA gC gW gF gV gP e m r qf qb qa 7)).inter
    (isOpen_radPtrOpen k M gA gC gW gF gV gP e m r qf qb qa 8)).inter
    (isOpen_radPtrOpen k M gA gC gW gF gV gP e m r qf qb qa 9)

theorem start_mem_relRadarOpen (k M : ℕ) (gA gC gW gF gV gP : ℝ) {D : ℕ}
    (e : ((WMi M × (WDi M × WDi M)) × WDi M) × WMi M ≃ Fin (D + 1)) (m r : GenArena (WMi M))
    (qf qb qa : GenArena (WDi M)) (hK : 0 < wallK k) :
    (gatedStart D 9 (idxArenaEquiv e (prodRay (prodRay (prodRay m (prodRay qf qb)) qa) r))
      (fun _ => ((((1 / 12 : ℝ) : CircleFibre)), (0 : AddCircle (1 : ℝ))))) ∈ relRadarOpen k M gA
          gC gW gF gV gP e m r qf qb qa := by
  have h0 : ∀ j : Fin 10, (gatedStart D 9 (idxArenaEquiv e (prodRay (prodRay (prodRay m (prodRay
      qf qb)) qa) r))
      (fun _ => ((((1 / 12 : ℝ) : CircleFibre)), (0 : AddCircle (1 : ℝ))))) ∈ radPtrOpen k M gA
          gC gW gF gV gP e m r qf qb qa j := fun j => by
    refine ⟨?_, mem_rateTube_self _ (by positivity) _⟩
    show (towerPointers D 9 _ j).1 - _ ∈ nearZero (1 / 100)
    rw [towerPointers_gatedStart, sub_self]
    exact ⟨0, ⟨by norm_num, by norm_num⟩, rfl⟩
  exact ⟨⟨⟨⟨⟨⟨⟨⟨h0 1, h0 2⟩, h0 3⟩, h0 4⟩, h0 5⟩, h0 6⟩, h0 7⟩, h0 8⟩, h0 9⟩

set_option maxHeartbeats 6400000 in
/-- ★★★ **The released radar run from an open set of starts.** For every `k ≥ 100` and every
ring with `M + 1 = 4Q` sites, `M ≥ 210000 N³`: with the packets and strengths of
`released_radar_family`, the set `relRadarOpen` of starts of the arena is open, contains the
prepared start and has non-zero symplectic volume, and from every start `z` of it, at every
choice of flow times in the nine reading windows, the nine further pointers of the run from
`z` have tick counts such that the boost by `v` takes the rest observer's coordinates of the far
event, the mid event and the passing within `151 K/k`, `152 K/k` and `177 K/k` of the moving
observer's, the two rest clocks' readings of the messenger differ by `(π/2) K` within
`51 K/k`, and for `k ≥ 2000` the velocity read from the far event's records is within `86/k`
of `v` and the boost by it does the same for the three events within `1400 K/k`. -/
theorem released_radar_open {k : ℕ} (hk : 100 ≤ k) {M Q : ℕ}
    (hM : 210000 * wallN k ^ 2 * wallN k ≤ M) (hQ : M + 1 = 4 * Q) :
    ∃ (hψ : oddWall (L := M + 1) 1 (wallMu k) (ringLen (1200 * wallN k * wallN k))
          (Finset.Ico (600 * (wallN k : ℤ) * wallN k) (600 * (wallN k : ℤ) * wallN k + wallN k))
          (flatAmpN (wallN k)) (radarRateB k * radarTau k M / radarRateA k) ≠ 0)
      (hψR : oddWall (L := M + 1) 1 (wallMu k) (ringLen (1200 * wallN k * wallN k))
          (Finset.Ico (600 * (wallN k : ℤ) * wallN k) (600 * (wallN k : ℤ) * wallN k + wallN k))
          (flatAmpN (wallN k)) (-(Real.pi / 2) / radarRateA k) ≠ 0)
      (gA gC gW gF gV gP : ℝ)
      (hΨR : devicePacket (L := M + 1) (ringHop (1200 * wallN k * wallN k) M) 1
        (1 + wallGap k) (wallWindow (wallN k) ∪ negWin (wallWindow (wallN k)))
        (oddExt (wallWindow (wallN k)) (flatAmpN (wallN k)))
        (-(Real.pi / (2 * ringRate (1200 * wallN k * wallN k) M 0 (wallGap k)))) ≠ 0)
      (hΨV : devicePacket (L := M + 1) (ringHop (1200 * wallN k * wallN k) M) 1
        (1 + wallGap k) (flatWindow (wallN k) (wallN k) ∪ negWin (flatWindow (wallN k) (wallN k)))
        (oddExt (flatWindow (wallN k) (wallN k)) (flatAmpN (wallN k)))
        (-(Real.pi / (2 * ringRate (1200 * wallN k * wallN k) M (1 / 2) (wallGap k)))) ≠ 0),
      0 < gA ∧ 0 < gC ∧ 0 < gW ∧ 0 < gF ∧ 0 < gV ∧ 0 < gP
      ∧ ∀ (D : ℕ) (e : ((WMi M × (WDi M × WDi M)) × WDi M) × WMi M ≃ Fin (D + 1)),
        IsOpen (relRadarOpen k M gA gC gW gF gV gP e (chainRay _ hψ) (chainRay _ hψR)
          (deviceRay (deviceShift (((2 * Q : ℕ) : ZMod (M + 1))) _) (deviceShift_ne_zero _ hΨR))
          (deviceRay _ hΨV)
          (deviceRay (deviceShift (((Q : ℕ) : ZMod (M + 1))) _) (deviceShift_ne_zero _ hΨR)))
        ∧ gatedStart D 9 (idxArenaEquiv e (prodRay (prodRay (prodRay (chainRay _ hψ) (prodRay
            (deviceRay (deviceShift (((2 * Q : ℕ) : ZMod (M + 1))) _) (deviceShift_ne_zero _ hΨR))
            (deviceRay _ hΨV)))
          (deviceRay (deviceShift (((Q : ℕ) : ZMod (M + 1))) _) (deviceShift_ne_zero _ hΨR)))
              (chainRay _ hψR)))
            (fun _ => ((((1 / 12 : ℝ) : CircleFibre)), (0 : AddCircle (1 : ℝ)))) ∈ (relRadarOpen
                k M gA gC gW gF gV gP e (chainRay _ hψ) (chainRay _ hψR)
          (deviceRay (deviceShift (((2 * Q : ℕ) : ZMod (M + 1))) _) (deviceShift_ne_zero _ hΨR))
          (deviceRay _ hΨV)
          (deviceRay (deviceShift (((Q : ℕ) : ZMod (M + 1))) _) (deviceShift_ne_zero _ hΨR)))
        ∧ 0 < towerVolume D 9 (relRadarOpen k M gA gC gW gF gV gP e (chainRay _ hψ) (chainRay _ hψR)
          (deviceRay (deviceShift (((2 * Q : ℕ) : ZMod (M + 1))) _) (deviceShift_ne_zero _ hΨR))
          (deviceRay _ hΨV)
          (deviceRay (deviceShift (((Q : ℕ) : ZMod (M + 1))) _) (deviceShift_ne_zero _ hΨR)))
        ∧ ∀ z ∈ (relRadarOpen k M gA gC gW gF gV gP e (chainRay _ hψ) (chainRay _ hψR)
          (deviceRay (deviceShift (((2 * Q : ℕ) : ZMod (M + 1))) _) (deviceShift_ne_zero _ hΨR))
          (deviceRay _ hΨV)
          (deviceRay (deviceShift (((Q : ℕ) : ZMod (M + 1))) _) (deviceShift_ne_zero _ hΨR))),
          ∀ sb, relTb k M ≤ sb → sb ≤ relTc k M → ∀ sc, relTB k ≤ sc → sc ≤ relTC k →
          ∀ se, famTb k ≤ se → se ≤ famT3 k → ∀ sr, famT4 k ≤ sr → sr ≤ famT5 k →
          ∀ sμ, famTbM k M ≤ sμ → sμ ≤ famTcM k M → ∀ sρ, famTbR k M ≤ sρ → sρ ≤ famTcR k M →
          ∀ sm, famTbM k M ≤ sm → sm ≤ famTcM k M →
          ∀ sq, midTbM k M ≤ sq → sq ≤ midTcM k M → ∀ sp, midTbM k M ≤ sp → sp ≤ midTcM k M →
          ∃ Nb Nc Ne Nr Nμ Nρ Nm Nq Np : ℕ,
            IsTickCount {x : Tower D 9 | towerPointers D 9 x 1 ∈ readyArc 2}
                {x : Tower D 9 | towerPointers D 9 x 1 ∈ displayArc}
                (fun s => relRadarFlow k M gA gC gW gF gV gP e (chainRay _ hψR) s z) sb Nb
            ∧ IsTickCount {x : Tower D 9 | towerPointers D 9 x 2 ∈ readyArc 2}
                {x : Tower D 9 | towerPointers D 9 x 2 ∈ displayArc}
                (fun s => relRadarFlow k M gA gC gW gF gV gP e (chainRay _ hψR) s z) sc Nc
            ∧ IsTickCount {x : Tower D 9 | towerPointers D 9 x 3 ∈ readyArc 2}
                {x : Tower D 9 | towerPointers D 9 x 3 ∈ displayArc}
                (fun s => relRadarFlow k M gA gC gW gF gV gP e (chainRay _ hψR) s z) se Ne
            ∧ IsTickCount {x : Tower D 9 | towerPointers D 9 x 4 ∈ readyArc 2}
                {x : Tower D 9 | towerPointers D 9 x 4 ∈ displayArc}
                (fun s => relRadarFlow k M gA gC gW gF gV gP e (chainRay _ hψR) s z) sr Nr
            ∧ IsTickCount {x : Tower D 9 | towerPointers D 9 x 5 ∈ readyArc 2}
                {x : Tower D 9 | towerPointers D 9 x 5 ∈ displayArc}
                (fun s => relRadarFlow k M gA gC gW gF gV gP e (chainRay _ hψR) s z) sμ Nμ
            ∧ IsTickCount {x : Tower D 9 | towerPointers D 9 x 6 ∈ readyArc 2}
                {x : Tower D 9 | towerPointers D 9 x 6 ∈ displayArc}
                (fun s => relRadarFlow k M gA gC gW gF gV gP e (chainRay _ hψR) s z) sρ Nρ
            ∧ IsTickCount {x : Tower D 9 | towerPointers D 9 x 7 ∈ readyArc 2}
                {x : Tower D 9 | towerPointers D 9 x 7 ∈ displayArc}
                (fun s => relRadarFlow k M gA gC gW gF gV gP e (chainRay _ hψR) s z) sm Nm
            ∧ IsTickCount {x : Tower D 9 | towerPointers D 9 x 8 ∈ readyArc 2}
                {x : Tower D 9 | towerPointers D 9 x 8 ∈ displayArc}
                (fun s => relRadarFlow k M gA gC gW gF gV gP e (chainRay _ hψR) s z) sq Nq
            ∧ IsTickCount {x : Tower D 9 | towerPointers D 9 x 9 ∈ readyArc 2}
                {x : Tower D 9 | towerPointers D 9 x 9 ∈ displayArc}
                (fun s => relRadarFlow k M gA gC gW gF gV gP e (chainRay _ hψR) s z) sp Np
            ∧ |(lorentzBoost 1 (-vRel 1 1 (1 / 2)) (restEvent (wallGap k) Nρ Nm)).1
                - (movingEvent (wallGap k) Ne Nr Nμ).1| ≤ 151 * (wallK k / k)
            ∧ |(lorentzBoost 1 (-vRel 1 1 (1 / 2)) (restEvent (wallGap k) Nρ Nm)).2
                - (movingEvent (wallGap k) Ne Nr Nμ).2| ≤ 151 * (wallK k / k)
            ∧ |(lorentzBoost 1 (-vRel 1 1 (1 / 2)) (restEventAt (wallGap k) Nb Nρ Nm)).1
                - (movingEventDirect (wallGap k) Ne Nc Nμ).1| ≤ 152 * (wallK k / k)
            ∧ |(lorentzBoost 1 (-vRel 1 1 (1 / 2)) (restEventAt (wallGap k) Nb Nρ Nm)).2
                - (movingEventDirect (wallGap k) Ne Nc Nμ).2| ≤ 152 * (wallK k / k)
            ∧ |(lorentzBoost 1 (-vRel 1 1 (1 / 2)) (restPassAt (wallGap k) Np Nb Nρ Nm)).1
                - (movingPass (wallGap k) Nq Nμ).1| ≤ 177 * (wallK k / k)
            ∧ |(lorentzBoost 1 (-vRel 1 1 (1 / 2)) (restPassAt (wallGap k) Np Nb Nρ Nm)).2
                - (movingPass (wallGap k) Nq Nμ).2| ≤ 177 * (wallK k / k)
            ∧ |(restEventAt (wallGap k) Nb Nρ Nm).2 - Real.pi / 2 * wallK k|
                ≤ 51 * (wallK k / k)
            ∧ (2000 ≤ k →
              |radarVelocity (movingEvent (wallGap k) Ne Nr Nμ) - vRel 1 1 (1 / 2)| ≤ 86 / (k : ℝ)
              ∧ |(lorentzBoost 1 (-radarVelocity (movingEvent (wallGap k) Ne Nr Nμ)) (restEvent
                  (wallGap k) Nρ Nm)).1
                  - (movingEvent (wallGap k) Ne Nr Nμ).1| ≤ 1400 * (wallK k / k)
              ∧ |(lorentzBoost 1 (-radarVelocity (movingEvent (wallGap k) Ne Nr Nμ)) (restEvent
                  (wallGap k) Nρ Nm)).2
                  - (movingEvent (wallGap k) Ne Nr Nμ).2| ≤ 1400 * (wallK k / k)
              ∧ |(lorentzBoost 1 (-radarVelocity (movingEvent (wallGap k) Ne Nr Nμ)) (restEventAt
                  (wallGap k) Nb Nρ Nm)).1
                  - (movingEventDirect (wallGap k) Ne Nc Nμ).1| ≤ 1400 * (wallK k / k)
              ∧ |(lorentzBoost 1 (-radarVelocity (movingEvent (wallGap k) Ne Nr Nμ)) (restEventAt
                  (wallGap k) Nb Nρ Nm)).2
                  - (movingEventDirect (wallGap k) Ne Nc Nμ).2| ≤ 1400 * (wallK k / k)
              ∧ |(lorentzBoost 1 (-radarVelocity (movingEvent (wallGap k) Ne Nr Nμ)) (restPassAt
                  (wallGap k) Np Nb Nρ Nm)).1
                  - (movingPass (wallGap k) Nq Nμ).1| ≤ 1400 * (wallK k / k)
              ∧ |(lorentzBoost 1 (-radarVelocity (movingEvent (wallGap k) Ne Nr Nμ)) (restPassAt
                  (wallGap k) Np Nb Nρ Nm)).2
                  - (movingPass (wallGap k) Nq Nμ).2| ≤ 1400 * (wallK k / k)) := by
  have hX : (100 : ℝ) ≤ k := by exact_mod_cast hk
  have hX0 : (0 : ℝ) < k := by linarith only [hX]
  obtain ⟨hK0, -, -, -, -, -, -, -, -, -, -⟩ := radar_family_rates hk M
  obtain ⟨hψ, hψ0, hψR, gA, gC, hΨR, hΨV, hgA0, hgC0, HB, HC, -, tc8, tC8, mB, mC, clB, clC,
    Har⟩ := released_wall_histories hk hM hQ
  obtain ⟨hψ', gF, gW, hΨA', hΨB', hgF0, hgW0, He, Hr, Hμ, Hρ, Hm, s5, sM, sR, me, mr, cr1, cr2,
    mμ, mρ, mm, cle, clr, clμ, clρ, clm, Har'⟩ :=
    radar_family_histories hk hM (H := 2 * Q) (by omega)
  obtain ⟨gP, gV, hΨA'', hΨB'', hgP0, hgV0, Hq, Hp, tP8, mq, mp, clq, clp, Har''⟩ :=
    mid_meeting_histories hk hM hQ
  refine ⟨hψ, hψR, gA, gC, gW, gF, gV, gP, hΨR, hΨV, hgA0, hgC0, hgW0, hgF0, hgV0, hgP0,
    fun D e => ⟨isOpen_relRadarOpen k M gA gC gW gF gV gP e _ _ _ _ _,
      start_mem_relRadarOpen k M gA gC gW gF gV gP e _ _ _ _ _ hK0,
      (isOpen_relRadarOpen k M gA gC gW gF gV gP e _ _ _ _ _).measure_pos _
        ⟨_, start_mem_relRadarOpen k M gA gC gW gF gV gP e _ _ _ _ _ hK0⟩,
      fun z hz sb hb1 hb2 sc hc1 hc2 se he1 he2 sr hr1 hr2 sμ hμ1 hμ2 sρ hρ1 hρ2 sm hm1 hm2
        sq hq1 hq2 sp hp1 hp2 => ?_⟩⟩
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨hz1, hz2⟩, hz3⟩, hz4⟩, hz5⟩, hz6⟩, hz7⟩, hz8⟩, hz9⟩ := hz
  have hslope : (scaledTrainF_periodic 1).deriv_periodic.lift (0 : AddCircle (1 : ℝ)) = -1 :=
    scaledTrainF_deriv_lift_zero 1
  have hlam0 : (0 : ℝ) ≤ 1 / (1000 * wallK k) := by positivity
  have hlamT : ∀ T : ℝ, T ≤ 8 * wallK k → 1 / (1000 * wallK k) * T ≤ 8 / 1000 := fun T hT => by
    have e : 1 / (1000 * wallK k) * T = T / wallK k / 1000 := by
      field_simp
    rw [e]
    have : T / wallK k ≤ 8 := by
      rw [div_le_iff₀ hK0]
      exact hT
    linarith only [this]
  have hκeq : ∀ s : ℝ, relClock (compositeH_isHermitian (compositeH_isHermitian
      (famDirac_isHermitian k M)
          (compositeH_isHermitian (famDevice_isHermitian k M) (famDevice_isHermitian k M)))
              (famDevice_isHermitian k M))
        (coincProj_isHermitian (fun k' : WMi M × (WDi M × WDi M) => (Prod.fst : WMi M → ZMod (M +
            1)) k'.1)
          (fun x : WDi M => x.1.1) (wallNear (M + 1) (1000 * wallDelta k)))
        (scaledTrainF_periodic (1 / (16 * wallK k))) (arcWindow (1 / 12 + 3 / 8) (3 / 8 - 50 *
            wallDelta k) (3 / 8 - 100 * wallDelta k)) 1
        (prodRay (prodRay (chainRay _ hψ) (prodRay (deviceRay (deviceShift (((2 * Q : ℕ) : ZMod
            (M + 1))) _) (deviceShift_ne_zero _ hΨR))
            (deviceRay _ hΨV)))
          (deviceRay (deviceShift (((Q : ℕ) : ZMod (M + 1))) _) (deviceShift_ne_zero _ hΨR))) (1
              / 12) (0 : AddCircle (1 : ℝ)) s
      = relFamClock k M (chainRay _ hψ) (deviceRay (deviceShift (((Q : ℕ) : ZMod (M + 1))) _)
          (deviceShift_ne_zero _ hΨR)) (deviceRay _ hΨV) s := fun s =>
    relClock_congr _ _ _ _ (scaledTrainF_periodic (1 / (16 * wallK k))) _ 1 (1 / 12) (0 :
        AddCircle (1 : ℝ))
      (fun u => (relRadar_event_obs (Prod.fst : WMi M → ZMod (M + 1)) (fun x : WDi M => x.1.1)
          (wallNear (M + 1) (1000 * wallDelta k)) (famDirac_isHermitian k M)
              (famDevice_isHermitian k M) (famDevice_isHermitian k M) (famDevice_isHermitian k M)
          (scaledTrainF_periodic (1 / (16 * wallK k))) (scaledTrainF_lift_zero _) _ _ _ _ u).trans
        (relWall_event_obs (Prod.fst : WMi M → ZMod (M + 1)) (fun x : WDi M => x.1.1)
          (wallNear (M + 1) (1000 * wallDelta k)) (famDirac_isHermitian k M)
              (famDevice_isHermitian k M) (famDevice_isHermitian k M)
          (scaledTrainF_periodic (1 / (16 * wallK k))) (scaledTrainF_lift_zero _) _ _ _ u).symm) s
  have hD1 : ∀ t : ℝ, coincShift (famDirac_isHermitian k M) (famDevice_isHermitian k M)
        (gateOp (Prod.fst : WMi M → ZMod (M + 1)) (fun x : WDi M => x.1.1)
          (fun k' k'' => ¬ wallNear (M + 1) (1000 * wallDelta k) k' k'') (levelSwap (WMi M)))
              (-gA) (chainRay _ hψ)
        (deviceRay (deviceShift (((Q : ℕ) : ZMod (M + 1))) _) (deviceShift_ne_zero _ hΨR)) t
      = ∫ u in (0 : ℝ)..t, (cascRate (A := fun i => Matrix.reindex e e (radGm k M gA gC gW gF gV
          gP i))
        (contMDiff_relBase e (radHa k M) (radEventP k M) (famDirac k M)
        (scaledTrainF_periodic (1 / (16 * wallK k)))
        (arcWindow_periodic (1 / 12 + 3 / 8) (3 / 8 - 50 * wallDelta k) (3 / 8 - 100 * wallDelta k))
        (contDiff_scaledTrainF (1 / (16 * wallK k)))
        (contDiff_arcWindow (1 / 12 + 3 / 8) (3 / 8 - 50 * wallDelta k) (3 / 8 - 100 * wallDelta
            k)) 1 (chainRay _ hψR))
        (scaledTrainF_periodic 1) (contDiff_scaledTrainF 1) 9 1)
        (gatedStart D 9 (idxArenaEquiv e (prodRay (prodRay (prodRay (chainRay _ hψ) (prodRay
            (deviceRay (deviceShift (((2 * Q : ℕ) : ZMod (M + 1))) _) (deviceShift_ne_zero _ hΨR))
            (deviceRay _ hΨV)))
          (deviceRay (deviceShift (((Q : ℕ) : ZMod (M + 1))) _) (deviceShift_ne_zero _ hΨR)))
              (chainRay _ hψR)))
        (fun _ => ((((1 / 12 : ℝ) : CircleFibre)), (0 : AddCircle (1 : ℝ))))) u := fun t => by
    rw [intervalIntegral.integral_congr (g := fun u =>
      (scaledTrainF_periodic 1).deriv_periodic.lift (0 : AddCircle (1 : ℝ))
        * (-2 * arenaObs (radGm k M gA gC gW gF gV gP 0)
          (relRay (compositeH_isHermitian (compositeH_isHermitian (famDirac_isHermitian k M)
          (compositeH_isHermitian (famDevice_isHermitian k M) (famDevice_isHermitian k M)))
              (famDevice_isHermitian k M))
            (coincProj_isHermitian (fun k' : WMi M × (WDi M × WDi M) => (Prod.fst : WMi M → ZMod
                (M + 1)) k'.1)
          (fun x : WDi M => x.1.1) (wallNear (M + 1) (1000 * wallDelta k))) (famDirac_isHermitian
              k M)
            (scaledTrainF_periodic (1 / (16 * wallK k))) (arcWindow (1 / 12 + 3 / 8) (3 / 8 - 50
                * wallDelta k) (3 / 8 - 100 * wallDelta k)) 1
            (prodRay (prodRay (chainRay _ hψ) (prodRay (deviceRay (deviceShift (((2 * Q : ℕ) :
                ZMod (M + 1))) _) (deviceShift_ne_zero _ hΨR))
            (deviceRay _ hΨV)))
          (deviceRay (deviceShift (((Q : ℕ) : ZMod (M + 1))) _) (deviceShift_ne_zero _ hΨR)))
              (chainRay _ hψR) (1 / 12) (0 : AddCircle (1 : ℝ)) u)))
      (fun u _ => relCascade_cascRate e (compositeH_isHermitian (compositeH_isHermitian
          (famDirac_isHermitian k M)
          (compositeH_isHermitian (famDevice_isHermitian k M) (famDevice_isHermitian k M)))
              (famDevice_isHermitian k M))
        (coincProj_isHermitian (fun k' : WMi M × (WDi M × WDi M) => (Prod.fst : WMi M → ZMod (M +
            1)) k'.1)
          (fun x : WDi M => x.1.1) (wallNear (M + 1) (1000 * wallDelta k))) (famDirac_isHermitian
              k M)
        (scaledTrainF_periodic (1 / (16 * wallK k)))
        (arcWindow_periodic (1 / 12 + 3 / 8) (3 / 8 - 50 * wallDelta k) (3 / 8 - 100 * wallDelta k))
        (scaledTrainF_periodic 1) (contDiff_scaledTrainF (1 / (16 * wallK k)))
        (contDiff_arcWindow _ _ _) (contDiff_scaledTrainF 1) (radGm k M gA gC gW gF gV gP) 1
        (prodRay (prodRay (chainRay _ hψ) (prodRay (deviceRay (deviceShift (((2 * Q : ℕ) : ZMod
            (M + 1))) _) (deviceShift_ne_zero _ hΨR))
            (deviceRay _ hΨV)))
          (deviceRay (deviceShift (((Q : ℕ) : ZMod (M + 1))) _) (deviceShift_ne_zero _ hΨR)))
              (chainRay _ hψR) (1 / 12) (0 : AddCircle (1 : ℝ))
        (ψ := fun _ => ((((1 / 12 : ℝ) : CircleFibre)), (0 : AddCircle (1 : ℝ)))) rfl
        (fun _ => scaledTrainF_lift_zero 1) 9 1 u),
      intervalIntegral.integral_const_mul,
      relRadar_shift_mid (Prod.fst : WMi M → ZMod (M + 1)) (fun x : WDi M => x.1.1) (fun x : WDi
          M => x.1.1) (fun x : WDi M => x.1.1)
          (Prod.fst : WMi M → ZMod (M + 1)) (wallNear (M + 1) (1000 * wallDelta k)) _ _ _ _ _ _ _
              _ _
          (famDirac_isHermitian k M) (famDevice_isHermitian k M) (famDevice_isHermitian k M)
              (famDevice_isHermitian k M) (famDirac_isHermitian k M)
          (scaledTrainF_periodic (1 / (16 * wallK k))) (scaledTrainF_lift_zero _),
      hslope, neg_one_mul]
  have hD2 : ∀ t : ℝ, pathShift (gateOp (Prod.fst : WMi M → ZMod (M + 1)) (fun x : WDi M => x.1.1)
          (fun k' k'' => ¬ wallNear (M + 1) (3000 * wallDelta k) k' k'') (levelSwap (WMi M))) (-gC)
        (fun s => prodRay (arenaKick (idxFreeU (famDirac_isHermitian k M)
            (relFamClock k M (chainRay _ hψ) (deviceRay (deviceShift (((Q : ℕ) : ZMod (M + 1)))
                _) (deviceShift_ne_zero _ hΨR)) (deviceRay _ hΨV) s)) (chainRay _ hψR))
          (arenaKick (idxFreeU (famDevice_isHermitian k M) s) (deviceRay _ hΨV))) t
      = ∫ u in (0 : ℝ)..t, (cascRate (A := fun i => Matrix.reindex e e (radGm k M gA gC gW gF gV
          gP i))
        (contMDiff_relBase e (radHa k M) (radEventP k M) (famDirac k M)
        (scaledTrainF_periodic (1 / (16 * wallK k)))
        (arcWindow_periodic (1 / 12 + 3 / 8) (3 / 8 - 50 * wallDelta k) (3 / 8 - 100 * wallDelta k))
        (contDiff_scaledTrainF (1 / (16 * wallK k)))
        (contDiff_arcWindow (1 / 12 + 3 / 8) (3 / 8 - 50 * wallDelta k) (3 / 8 - 100 * wallDelta
            k)) 1 (chainRay _ hψR))
        (scaledTrainF_periodic 1) (contDiff_scaledTrainF 1) 9 2)
        (gatedStart D 9 (idxArenaEquiv e (prodRay (prodRay (prodRay (chainRay _ hψ) (prodRay
            (deviceRay (deviceShift (((2 * Q : ℕ) : ZMod (M + 1))) _) (deviceShift_ne_zero _ hΨR))
            (deviceRay _ hΨV)))
          (deviceRay (deviceShift (((Q : ℕ) : ZMod (M + 1))) _) (deviceShift_ne_zero _ hΨR)))
              (chainRay _ hψR)))
        (fun _ => ((((1 / 12 : ℝ) : CircleFibre)), (0 : AddCircle (1 : ℝ))))) u := fun t => by
    rw [intervalIntegral.integral_congr (g := fun u =>
      (scaledTrainF_periodic 1).deriv_periodic.lift (0 : AddCircle (1 : ℝ))
        * (-2 * arenaObs (radGm k M gA gC gW gF gV gP 1)
          (relRay (compositeH_isHermitian (compositeH_isHermitian (famDirac_isHermitian k M)
          (compositeH_isHermitian (famDevice_isHermitian k M) (famDevice_isHermitian k M)))
              (famDevice_isHermitian k M))
            (coincProj_isHermitian (fun k' : WMi M × (WDi M × WDi M) => (Prod.fst : WMi M → ZMod
                (M + 1)) k'.1)
          (fun x : WDi M => x.1.1) (wallNear (M + 1) (1000 * wallDelta k))) (famDirac_isHermitian
              k M)
            (scaledTrainF_periodic (1 / (16 * wallK k))) (arcWindow (1 / 12 + 3 / 8) (3 / 8 - 50
                * wallDelta k) (3 / 8 - 100 * wallDelta k)) 1
            (prodRay (prodRay (chainRay _ hψ) (prodRay (deviceRay (deviceShift (((2 * Q : ℕ) :
                ZMod (M + 1))) _) (deviceShift_ne_zero _ hΨR))
            (deviceRay _ hΨV)))
          (deviceRay (deviceShift (((Q : ℕ) : ZMod (M + 1))) _) (deviceShift_ne_zero _ hΨR)))
              (chainRay _ hψR) (1 / 12) (0 : AddCircle (1 : ℝ)) u)))
      (fun u _ => relCascade_cascRate e (compositeH_isHermitian (compositeH_isHermitian
          (famDirac_isHermitian k M)
          (compositeH_isHermitian (famDevice_isHermitian k M) (famDevice_isHermitian k M)))
              (famDevice_isHermitian k M))
        (coincProj_isHermitian (fun k' : WMi M × (WDi M × WDi M) => (Prod.fst : WMi M → ZMod (M +
            1)) k'.1)
          (fun x : WDi M => x.1.1) (wallNear (M + 1) (1000 * wallDelta k))) (famDirac_isHermitian
              k M)
        (scaledTrainF_periodic (1 / (16 * wallK k)))
        (arcWindow_periodic (1 / 12 + 3 / 8) (3 / 8 - 50 * wallDelta k) (3 / 8 - 100 * wallDelta k))
        (scaledTrainF_periodic 1) (contDiff_scaledTrainF (1 / (16 * wallK k)))
        (contDiff_arcWindow _ _ _) (contDiff_scaledTrainF 1) (radGm k M gA gC gW gF gV gP) 1
        (prodRay (prodRay (chainRay _ hψ) (prodRay (deviceRay (deviceShift (((2 * Q : ℕ) : ZMod
            (M + 1))) _) (deviceShift_ne_zero _ hΨR))
            (deviceRay _ hΨV)))
          (deviceRay (deviceShift (((Q : ℕ) : ZMod (M + 1))) _) (deviceShift_ne_zero _ hΨR)))
              (chainRay _ hψR) (1 / 12) (0 : AddCircle (1 : ℝ))
        (ψ := fun _ => ((((1 / 12 : ℝ) : CircleFibre)), (0 : AddCircle (1 : ℝ)))) rfl
        (fun _ => scaledTrainF_lift_zero 1) 9 2 u),
      intervalIntegral.integral_const_mul,
      relRadar_shift_ret (Prod.fst : WMi M → ZMod (M + 1)) (fun x : WDi M => x.1.1) (fun x : WDi
          M => x.1.1) (fun x : WDi M => x.1.1)
          (Prod.fst : WMi M → ZMod (M + 1)) (wallNear (M + 1) (1000 * wallDelta k)) _ _ _ _ _ _ _
              _ _
          (famDirac_isHermitian k M) (famDevice_isHermitian k M) (famDevice_isHermitian k M)
              (famDevice_isHermitian k M) (famDirac_isHermitian k M)
          (scaledTrainF_periodic (1 / (16 * wallK k))) (scaledTrainF_lift_zero _),
      hslope, neg_one_mul]
    simp only [hκeq]
  have hD3 : ∀ t : ℝ, coincShift (famDirac_isHermitian k M) (famDevice_isHermitian k M)
        (gateOp (Prod.fst : WMi M → ZMod (M + 1)) (fun x : WDi M => x.1.1)
          (wallNear (M + 1) (3 * wallDelta k)) (levelSwap (WMi M))) (-gW) (chainRay _ hψ)
              (deviceRay _ hΨV) t
      = ∫ u in (0 : ℝ)..t, (cascRate (A := fun i => Matrix.reindex e e (radGm k M gA gC gW gF gV
          gP i))
        (contMDiff_relBase e (radHa k M) (radEventP k M) (famDirac k M)
        (scaledTrainF_periodic (1 / (16 * wallK k)))
        (arcWindow_periodic (1 / 12 + 3 / 8) (3 / 8 - 50 * wallDelta k) (3 / 8 - 100 * wallDelta k))
        (contDiff_scaledTrainF (1 / (16 * wallK k)))
        (contDiff_arcWindow (1 / 12 + 3 / 8) (3 / 8 - 50 * wallDelta k) (3 / 8 - 100 * wallDelta
            k)) 1 (chainRay _ hψR))
        (scaledTrainF_periodic 1) (contDiff_scaledTrainF 1) 9 3)
        (gatedStart D 9 (idxArenaEquiv e (prodRay (prodRay (prodRay (chainRay _ hψ) (prodRay
            (deviceRay (deviceShift (((2 * Q : ℕ) : ZMod (M + 1))) _) (deviceShift_ne_zero _ hΨR))
            (deviceRay _ hΨV)))
          (deviceRay (deviceShift (((Q : ℕ) : ZMod (M + 1))) _) (deviceShift_ne_zero _ hΨR)))
              (chainRay _ hψR)))
        (fun _ => ((((1 / 12 : ℝ) : CircleFibre)), (0 : AddCircle (1 : ℝ))))) u := fun t => by
    rw [intervalIntegral.integral_congr (g := fun u =>
      (scaledTrainF_periodic 1).deriv_periodic.lift (0 : AddCircle (1 : ℝ))
        * (-2 * arenaObs (radGm k M gA gC gW gF gV gP 2)
          (relRay (compositeH_isHermitian (compositeH_isHermitian (famDirac_isHermitian k M)
          (compositeH_isHermitian (famDevice_isHermitian k M) (famDevice_isHermitian k M)))
              (famDevice_isHermitian k M))
            (coincProj_isHermitian (fun k' : WMi M × (WDi M × WDi M) => (Prod.fst : WMi M → ZMod
                (M + 1)) k'.1)
          (fun x : WDi M => x.1.1) (wallNear (M + 1) (1000 * wallDelta k))) (famDirac_isHermitian
              k M)
            (scaledTrainF_periodic (1 / (16 * wallK k))) (arcWindow (1 / 12 + 3 / 8) (3 / 8 - 50
                * wallDelta k) (3 / 8 - 100 * wallDelta k)) 1
            (prodRay (prodRay (chainRay _ hψ) (prodRay (deviceRay (deviceShift (((2 * Q : ℕ) :
                ZMod (M + 1))) _) (deviceShift_ne_zero _ hΨR))
            (deviceRay _ hΨV)))
          (deviceRay (deviceShift (((Q : ℕ) : ZMod (M + 1))) _) (deviceShift_ne_zero _ hΨR)))
              (chainRay _ hψR) (1 / 12) (0 : AddCircle (1 : ℝ)) u)))
      (fun u _ => relCascade_cascRate e (compositeH_isHermitian (compositeH_isHermitian
          (famDirac_isHermitian k M)
          (compositeH_isHermitian (famDevice_isHermitian k M) (famDevice_isHermitian k M)))
              (famDevice_isHermitian k M))
        (coincProj_isHermitian (fun k' : WMi M × (WDi M × WDi M) => (Prod.fst : WMi M → ZMod (M +
            1)) k'.1)
          (fun x : WDi M => x.1.1) (wallNear (M + 1) (1000 * wallDelta k))) (famDirac_isHermitian
              k M)
        (scaledTrainF_periodic (1 / (16 * wallK k)))
        (arcWindow_periodic (1 / 12 + 3 / 8) (3 / 8 - 50 * wallDelta k) (3 / 8 - 100 * wallDelta k))
        (scaledTrainF_periodic 1) (contDiff_scaledTrainF (1 / (16 * wallK k)))
        (contDiff_arcWindow _ _ _) (contDiff_scaledTrainF 1) (radGm k M gA gC gW gF gV gP) 1
        (prodRay (prodRay (chainRay _ hψ) (prodRay (deviceRay (deviceShift (((2 * Q : ℕ) : ZMod
            (M + 1))) _) (deviceShift_ne_zero _ hΨR))
            (deviceRay _ hΨV)))
          (deviceRay (deviceShift (((Q : ℕ) : ZMod (M + 1))) _) (deviceShift_ne_zero _ hΨR)))
              (chainRay _ hψR) (1 / 12) (0 : AddCircle (1 : ℝ))
        (ψ := fun _ => ((((1 / 12 : ℝ) : CircleFibre)), (0 : AddCircle (1 : ℝ)))) rfl
        (fun _ => scaledTrainF_lift_zero 1) 9 3 u),
      intervalIntegral.integral_const_mul,
      relRadar_shift_emit (Prod.fst : WMi M → ZMod (M + 1)) (fun x : WDi M => x.1.1) (fun x : WDi
          M => x.1.1) (fun x : WDi M => x.1.1)
          (Prod.fst : WMi M → ZMod (M + 1)) (wallNear (M + 1) (1000 * wallDelta k)) _ _ _ _ _ _ _
              _ _
          (famDirac_isHermitian k M) (famDevice_isHermitian k M) (famDevice_isHermitian k M)
              (famDevice_isHermitian k M) (famDirac_isHermitian k M)
          (scaledTrainF_periodic (1 / (16 * wallK k))) (scaledTrainF_lift_zero _),
      hslope, neg_one_mul]
  have hD4 : ∀ t : ℝ, coincShift (famDirac_isHermitian k M) (famDevice_isHermitian k M)
        (gateOp (Prod.fst : WMi M → ZMod (M + 1)) (fun x : WDi M => x.1.1)
          (fun k' k'' => ¬ wallNear (M + 1) (3 * wallDelta k) k' k'') (levelSwap (WMi M))) (-gW)
              (chainRay _ hψ) (deviceRay _ hΨV) t
      = ∫ u in (0 : ℝ)..t, (cascRate (A := fun i => Matrix.reindex e e (radGm k M gA gC gW gF gV
          gP i))
        (contMDiff_relBase e (radHa k M) (radEventP k M) (famDirac k M)
        (scaledTrainF_periodic (1 / (16 * wallK k)))
        (arcWindow_periodic (1 / 12 + 3 / 8) (3 / 8 - 50 * wallDelta k) (3 / 8 - 100 * wallDelta k))
        (contDiff_scaledTrainF (1 / (16 * wallK k)))
        (contDiff_arcWindow (1 / 12 + 3 / 8) (3 / 8 - 50 * wallDelta k) (3 / 8 - 100 * wallDelta
            k)) 1 (chainRay _ hψR))
        (scaledTrainF_periodic 1) (contDiff_scaledTrainF 1) 9 4)
        (gatedStart D 9 (idxArenaEquiv e (prodRay (prodRay (prodRay (chainRay _ hψ) (prodRay
            (deviceRay (deviceShift (((2 * Q : ℕ) : ZMod (M + 1))) _) (deviceShift_ne_zero _ hΨR))
            (deviceRay _ hΨV)))
          (deviceRay (deviceShift (((Q : ℕ) : ZMod (M + 1))) _) (deviceShift_ne_zero _ hΨR)))
              (chainRay _ hψR)))
        (fun _ => ((((1 / 12 : ℝ) : CircleFibre)), (0 : AddCircle (1 : ℝ))))) u := fun t => by
    rw [intervalIntegral.integral_congr (g := fun u =>
      (scaledTrainF_periodic 1).deriv_periodic.lift (0 : AddCircle (1 : ℝ))
        * (-2 * arenaObs (radGm k M gA gC gW gF gV gP 3)
          (relRay (compositeH_isHermitian (compositeH_isHermitian (famDirac_isHermitian k M)
          (compositeH_isHermitian (famDevice_isHermitian k M) (famDevice_isHermitian k M)))
              (famDevice_isHermitian k M))
            (coincProj_isHermitian (fun k' : WMi M × (WDi M × WDi M) => (Prod.fst : WMi M → ZMod
                (M + 1)) k'.1)
          (fun x : WDi M => x.1.1) (wallNear (M + 1) (1000 * wallDelta k))) (famDirac_isHermitian
              k M)
            (scaledTrainF_periodic (1 / (16 * wallK k))) (arcWindow (1 / 12 + 3 / 8) (3 / 8 - 50
                * wallDelta k) (3 / 8 - 100 * wallDelta k)) 1
            (prodRay (prodRay (chainRay _ hψ) (prodRay (deviceRay (deviceShift (((2 * Q : ℕ) :
                ZMod (M + 1))) _) (deviceShift_ne_zero _ hΨR))
            (deviceRay _ hΨV)))
          (deviceRay (deviceShift (((Q : ℕ) : ZMod (M + 1))) _) (deviceShift_ne_zero _ hΨR)))
              (chainRay _ hψR) (1 / 12) (0 : AddCircle (1 : ℝ)) u)))
      (fun u _ => relCascade_cascRate e (compositeH_isHermitian (compositeH_isHermitian
          (famDirac_isHermitian k M)
          (compositeH_isHermitian (famDevice_isHermitian k M) (famDevice_isHermitian k M)))
              (famDevice_isHermitian k M))
        (coincProj_isHermitian (fun k' : WMi M × (WDi M × WDi M) => (Prod.fst : WMi M → ZMod (M +
            1)) k'.1)
          (fun x : WDi M => x.1.1) (wallNear (M + 1) (1000 * wallDelta k))) (famDirac_isHermitian
              k M)
        (scaledTrainF_periodic (1 / (16 * wallK k)))
        (arcWindow_periodic (1 / 12 + 3 / 8) (3 / 8 - 50 * wallDelta k) (3 / 8 - 100 * wallDelta k))
        (scaledTrainF_periodic 1) (contDiff_scaledTrainF (1 / (16 * wallK k)))
        (contDiff_arcWindow _ _ _) (contDiff_scaledTrainF 1) (radGm k M gA gC gW gF gV gP) 1
        (prodRay (prodRay (chainRay _ hψ) (prodRay (deviceRay (deviceShift (((2 * Q : ℕ) : ZMod
            (M + 1))) _) (deviceShift_ne_zero _ hΨR))
            (deviceRay _ hΨV)))
          (deviceRay (deviceShift (((Q : ℕ) : ZMod (M + 1))) _) (deviceShift_ne_zero _ hΨR)))
              (chainRay _ hψR) (1 / 12) (0 : AddCircle (1 : ℝ))
        (ψ := fun _ => ((((1 / 12 : ℝ) : CircleFibre)), (0 : AddCircle (1 : ℝ)))) rfl
        (fun _ => scaledTrainF_lift_zero 1) 9 4 u),
      intervalIntegral.integral_const_mul,
      relRadar_shift_back (Prod.fst : WMi M → ZMod (M + 1)) (fun x : WDi M => x.1.1) (fun x : WDi
          M => x.1.1) (fun x : WDi M => x.1.1)
          (Prod.fst : WMi M → ZMod (M + 1)) (wallNear (M + 1) (1000 * wallDelta k)) _ _ _ _ _ _ _
              _ _
          (famDirac_isHermitian k M) (famDevice_isHermitian k M) (famDevice_isHermitian k M)
              (famDevice_isHermitian k M) (famDirac_isHermitian k M)
          (scaledTrainF_periodic (1 / (16 * wallK k))) (scaledTrainF_lift_zero _),
      hslope, neg_one_mul]
  have hD5 : ∀ t : ℝ, coincShift (famDevice_isHermitian k M) (famDevice_isHermitian k M)
        (gateOp (fun x : WDi M => x.1.1) (fun x : WDi M => x.1.1)
          (fun k' k'' => ¬ wallNear (M + 1) (3 * wallDelta k) k' k'') (levelSwap (WMi M))) (-gW)
        (deviceRay (deviceShift (((2 * Q : ℕ) : ZMod (M + 1))) _) (deviceShift_ne_zero _ hΨR))
            (deviceRay _ hΨV) t
      = ∫ u in (0 : ℝ)..t, (cascRate (A := fun i => Matrix.reindex e e (radGm k M gA gC gW gF gV
          gP i))
        (contMDiff_relBase e (radHa k M) (radEventP k M) (famDirac k M)
        (scaledTrainF_periodic (1 / (16 * wallK k)))
        (arcWindow_periodic (1 / 12 + 3 / 8) (3 / 8 - 50 * wallDelta k) (3 / 8 - 100 * wallDelta k))
        (contDiff_scaledTrainF (1 / (16 * wallK k)))
        (contDiff_arcWindow (1 / 12 + 3 / 8) (3 / 8 - 50 * wallDelta k) (3 / 8 - 100 * wallDelta
            k)) 1 (chainRay _ hψR))
        (scaledTrainF_periodic 1) (contDiff_scaledTrainF 1) 9 5)
        (gatedStart D 9 (idxArenaEquiv e (prodRay (prodRay (prodRay (chainRay _ hψ) (prodRay
            (deviceRay (deviceShift (((2 * Q : ℕ) : ZMod (M + 1))) _) (deviceShift_ne_zero _ hΨR))
            (deviceRay _ hΨV)))
          (deviceRay (deviceShift (((Q : ℕ) : ZMod (M + 1))) _) (deviceShift_ne_zero _ hΨR)))
              (chainRay _ hψR)))
        (fun _ => ((((1 / 12 : ℝ) : CircleFibre)), (0 : AddCircle (1 : ℝ))))) u := fun t => by
    rw [intervalIntegral.integral_congr (g := fun u =>
      (scaledTrainF_periodic 1).deriv_periodic.lift (0 : AddCircle (1 : ℝ))
        * (-2 * arenaObs (radGm k M gA gC gW gF gV gP 4)
          (relRay (compositeH_isHermitian (compositeH_isHermitian (famDirac_isHermitian k M)
          (compositeH_isHermitian (famDevice_isHermitian k M) (famDevice_isHermitian k M)))
              (famDevice_isHermitian k M))
            (coincProj_isHermitian (fun k' : WMi M × (WDi M × WDi M) => (Prod.fst : WMi M → ZMod
                (M + 1)) k'.1)
          (fun x : WDi M => x.1.1) (wallNear (M + 1) (1000 * wallDelta k))) (famDirac_isHermitian
              k M)
            (scaledTrainF_periodic (1 / (16 * wallK k))) (arcWindow (1 / 12 + 3 / 8) (3 / 8 - 50
                * wallDelta k) (3 / 8 - 100 * wallDelta k)) 1
            (prodRay (prodRay (chainRay _ hψ) (prodRay (deviceRay (deviceShift (((2 * Q : ℕ) :
                ZMod (M + 1))) _) (deviceShift_ne_zero _ hΨR))
            (deviceRay _ hΨV)))
          (deviceRay (deviceShift (((Q : ℕ) : ZMod (M + 1))) _) (deviceShift_ne_zero _ hΨR)))
              (chainRay _ hψR) (1 / 12) (0 : AddCircle (1 : ℝ)) u)))
      (fun u _ => relCascade_cascRate e (compositeH_isHermitian (compositeH_isHermitian
          (famDirac_isHermitian k M)
          (compositeH_isHermitian (famDevice_isHermitian k M) (famDevice_isHermitian k M)))
              (famDevice_isHermitian k M))
        (coincProj_isHermitian (fun k' : WMi M × (WDi M × WDi M) => (Prod.fst : WMi M → ZMod (M +
            1)) k'.1)
          (fun x : WDi M => x.1.1) (wallNear (M + 1) (1000 * wallDelta k))) (famDirac_isHermitian
              k M)
        (scaledTrainF_periodic (1 / (16 * wallK k)))
        (arcWindow_periodic (1 / 12 + 3 / 8) (3 / 8 - 50 * wallDelta k) (3 / 8 - 100 * wallDelta k))
        (scaledTrainF_periodic 1) (contDiff_scaledTrainF (1 / (16 * wallK k)))
        (contDiff_arcWindow _ _ _) (contDiff_scaledTrainF 1) (radGm k M gA gC gW gF gV gP) 1
        (prodRay (prodRay (chainRay _ hψ) (prodRay (deviceRay (deviceShift (((2 * Q : ℕ) : ZMod
            (M + 1))) _) (deviceShift_ne_zero _ hΨR))
            (deviceRay _ hΨV)))
          (deviceRay (deviceShift (((Q : ℕ) : ZMod (M + 1))) _) (deviceShift_ne_zero _ hΨR)))
              (chainRay _ hψR) (1 / 12) (0 : AddCircle (1 : ℝ))
        (ψ := fun _ => ((((1 / 12 : ℝ) : CircleFibre)), (0 : AddCircle (1 : ℝ)))) rfl
        (fun _ => scaledTrainF_lift_zero 1) 9 5 u),
      intervalIntegral.integral_const_mul,
      relRadar_shift_meetB (Prod.fst : WMi M → ZMod (M + 1)) (fun x : WDi M => x.1.1) (fun x :
          WDi M => x.1.1) (fun x : WDi M => x.1.1)
          (Prod.fst : WMi M → ZMod (M + 1)) (wallNear (M + 1) (1000 * wallDelta k)) _ _ _ _ _ _ _
              _ _
          (famDirac_isHermitian k M) (famDevice_isHermitian k M) (famDevice_isHermitian k M)
              (famDevice_isHermitian k M) (famDirac_isHermitian k M)
          (scaledTrainF_periodic (1 / (16 * wallK k))) (scaledTrainF_lift_zero _),
      hslope, neg_one_mul]
  have hD6 : ∀ t : ℝ, coincShift (famDirac_isHermitian k M) (famDevice_isHermitian k M)
        (gateOp (Prod.fst : WMi M → ZMod (M + 1)) (fun x : WDi M => x.1.1)
          (fun k' k'' => ¬ wallNear (M + 1) (3 * wallDelta k) k' k'') (levelSwap (WMi M))) (-gF)
              (chainRay _ hψ)
        (deviceRay (deviceShift (((2 * Q : ℕ) : ZMod (M + 1))) _) (deviceShift_ne_zero _ hΨR)) t
      = ∫ u in (0 : ℝ)..t, (cascRate (A := fun i => Matrix.reindex e e (radGm k M gA gC gW gF gV
          gP i))
        (contMDiff_relBase e (radHa k M) (radEventP k M) (famDirac k M)
        (scaledTrainF_periodic (1 / (16 * wallK k)))
        (arcWindow_periodic (1 / 12 + 3 / 8) (3 / 8 - 50 * wallDelta k) (3 / 8 - 100 * wallDelta k))
        (contDiff_scaledTrainF (1 / (16 * wallK k)))
        (contDiff_arcWindow (1 / 12 + 3 / 8) (3 / 8 - 50 * wallDelta k) (3 / 8 - 100 * wallDelta
            k)) 1 (chainRay _ hψR))
        (scaledTrainF_periodic 1) (contDiff_scaledTrainF 1) 9 6)
        (gatedStart D 9 (idxArenaEquiv e (prodRay (prodRay (prodRay (chainRay _ hψ) (prodRay
            (deviceRay (deviceShift (((2 * Q : ℕ) : ZMod (M + 1))) _) (deviceShift_ne_zero _ hΨR))
            (deviceRay _ hΨV)))
          (deviceRay (deviceShift (((Q : ℕ) : ZMod (M + 1))) _) (deviceShift_ne_zero _ hΨR)))
              (chainRay _ hψR)))
        (fun _ => ((((1 / 12 : ℝ) : CircleFibre)), (0 : AddCircle (1 : ℝ))))) u := fun t => by
    rw [intervalIntegral.integral_congr (g := fun u =>
      (scaledTrainF_periodic 1).deriv_periodic.lift (0 : AddCircle (1 : ℝ))
        * (-2 * arenaObs (radGm k M gA gC gW gF gV gP 5)
          (relRay (compositeH_isHermitian (compositeH_isHermitian (famDirac_isHermitian k M)
          (compositeH_isHermitian (famDevice_isHermitian k M) (famDevice_isHermitian k M)))
              (famDevice_isHermitian k M))
            (coincProj_isHermitian (fun k' : WMi M × (WDi M × WDi M) => (Prod.fst : WMi M → ZMod
                (M + 1)) k'.1)
          (fun x : WDi M => x.1.1) (wallNear (M + 1) (1000 * wallDelta k))) (famDirac_isHermitian
              k M)
            (scaledTrainF_periodic (1 / (16 * wallK k))) (arcWindow (1 / 12 + 3 / 8) (3 / 8 - 50
                * wallDelta k) (3 / 8 - 100 * wallDelta k)) 1
            (prodRay (prodRay (chainRay _ hψ) (prodRay (deviceRay (deviceShift (((2 * Q : ℕ) :
                ZMod (M + 1))) _) (deviceShift_ne_zero _ hΨR))
            (deviceRay _ hΨV)))
          (deviceRay (deviceShift (((Q : ℕ) : ZMod (M + 1))) _) (deviceShift_ne_zero _ hΨR)))
              (chainRay _ hψR) (1 / 12) (0 : AddCircle (1 : ℝ)) u)))
      (fun u _ => relCascade_cascRate e (compositeH_isHermitian (compositeH_isHermitian
          (famDirac_isHermitian k M)
          (compositeH_isHermitian (famDevice_isHermitian k M) (famDevice_isHermitian k M)))
              (famDevice_isHermitian k M))
        (coincProj_isHermitian (fun k' : WMi M × (WDi M × WDi M) => (Prod.fst : WMi M → ZMod (M +
            1)) k'.1)
          (fun x : WDi M => x.1.1) (wallNear (M + 1) (1000 * wallDelta k))) (famDirac_isHermitian
              k M)
        (scaledTrainF_periodic (1 / (16 * wallK k)))
        (arcWindow_periodic (1 / 12 + 3 / 8) (3 / 8 - 50 * wallDelta k) (3 / 8 - 100 * wallDelta k))
        (scaledTrainF_periodic 1) (contDiff_scaledTrainF (1 / (16 * wallK k)))
        (contDiff_arcWindow _ _ _) (contDiff_scaledTrainF 1) (radGm k M gA gC gW gF gV gP) 1
        (prodRay (prodRay (chainRay _ hψ) (prodRay (deviceRay (deviceShift (((2 * Q : ℕ) : ZMod
            (M + 1))) _) (deviceShift_ne_zero _ hΨR))
            (deviceRay _ hΨV)))
          (deviceRay (deviceShift (((Q : ℕ) : ZMod (M + 1))) _) (deviceShift_ne_zero _ hΨR)))
              (chainRay _ hψR) (1 / 12) (0 : AddCircle (1 : ℝ))
        (ψ := fun _ => ((((1 / 12 : ℝ) : CircleFibre)), (0 : AddCircle (1 : ℝ)))) rfl
        (fun _ => scaledTrainF_lift_zero 1) 9 6 u),
      intervalIntegral.integral_const_mul,
      relRadar_shift_relay (Prod.fst : WMi M → ZMod (M + 1)) (fun x : WDi M => x.1.1) (fun x :
          WDi M => x.1.1) (fun x : WDi M => x.1.1)
          (Prod.fst : WMi M → ZMod (M + 1)) (wallNear (M + 1) (1000 * wallDelta k)) _ _ _ _ _ _ _
              _ _
          (famDirac_isHermitian k M) (famDevice_isHermitian k M) (famDevice_isHermitian k M)
              (famDevice_isHermitian k M) (famDirac_isHermitian k M)
          (scaledTrainF_periodic (1 / (16 * wallK k))) (scaledTrainF_lift_zero _),
      hslope, neg_one_mul]
  have hD7 : ∀ t : ℝ, coincShift (famDevice_isHermitian k M) (famDevice_isHermitian k M)
        (gateOp (fun x : WDi M => x.1.1) (fun x : WDi M => x.1.1)
          (fun k' k'' => ¬ wallNear (M + 1) (3 * wallDelta k) k'' k') (levelSwap (WMi M))) (-gF)
        (deviceRay _ hΨV) (deviceRay (deviceShift (((2 * Q : ℕ) : ZMod (M + 1))) _)
            (deviceShift_ne_zero _ hΨR)) t
      = ∫ u in (0 : ℝ)..t, (cascRate (A := fun i => Matrix.reindex e e (radGm k M gA gC gW gF gV
          gP i))
        (contMDiff_relBase e (radHa k M) (radEventP k M) (famDirac k M)
        (scaledTrainF_periodic (1 / (16 * wallK k)))
        (arcWindow_periodic (1 / 12 + 3 / 8) (3 / 8 - 50 * wallDelta k) (3 / 8 - 100 * wallDelta k))
        (contDiff_scaledTrainF (1 / (16 * wallK k)))
        (contDiff_arcWindow (1 / 12 + 3 / 8) (3 / 8 - 50 * wallDelta k) (3 / 8 - 100 * wallDelta
            k)) 1 (chainRay _ hψR))
        (scaledTrainF_periodic 1) (contDiff_scaledTrainF 1) 9 7)
        (gatedStart D 9 (idxArenaEquiv e (prodRay (prodRay (prodRay (chainRay _ hψ) (prodRay
            (deviceRay (deviceShift (((2 * Q : ℕ) : ZMod (M + 1))) _) (deviceShift_ne_zero _ hΨR))
            (deviceRay _ hΨV)))
          (deviceRay (deviceShift (((Q : ℕ) : ZMod (M + 1))) _) (deviceShift_ne_zero _ hΨR)))
              (chainRay _ hψR)))
        (fun _ => ((((1 / 12 : ℝ) : CircleFibre)), (0 : AddCircle (1 : ℝ))))) u := fun t => by
    rw [intervalIntegral.integral_congr (g := fun u =>
      (scaledTrainF_periodic 1).deriv_periodic.lift (0 : AddCircle (1 : ℝ))
        * (-2 * arenaObs (radGm k M gA gC gW gF gV gP 6)
          (relRay (compositeH_isHermitian (compositeH_isHermitian (famDirac_isHermitian k M)
          (compositeH_isHermitian (famDevice_isHermitian k M) (famDevice_isHermitian k M)))
              (famDevice_isHermitian k M))
            (coincProj_isHermitian (fun k' : WMi M × (WDi M × WDi M) => (Prod.fst : WMi M → ZMod
                (M + 1)) k'.1)
          (fun x : WDi M => x.1.1) (wallNear (M + 1) (1000 * wallDelta k))) (famDirac_isHermitian
              k M)
            (scaledTrainF_periodic (1 / (16 * wallK k))) (arcWindow (1 / 12 + 3 / 8) (3 / 8 - 50
                * wallDelta k) (3 / 8 - 100 * wallDelta k)) 1
            (prodRay (prodRay (chainRay _ hψ) (prodRay (deviceRay (deviceShift (((2 * Q : ℕ) :
                ZMod (M + 1))) _) (deviceShift_ne_zero _ hΨR))
            (deviceRay _ hΨV)))
          (deviceRay (deviceShift (((Q : ℕ) : ZMod (M + 1))) _) (deviceShift_ne_zero _ hΨR)))
              (chainRay _ hψR) (1 / 12) (0 : AddCircle (1 : ℝ)) u)))
      (fun u _ => relCascade_cascRate e (compositeH_isHermitian (compositeH_isHermitian
          (famDirac_isHermitian k M)
          (compositeH_isHermitian (famDevice_isHermitian k M) (famDevice_isHermitian k M)))
              (famDevice_isHermitian k M))
        (coincProj_isHermitian (fun k' : WMi M × (WDi M × WDi M) => (Prod.fst : WMi M → ZMod (M +
            1)) k'.1)
          (fun x : WDi M => x.1.1) (wallNear (M + 1) (1000 * wallDelta k))) (famDirac_isHermitian
              k M)
        (scaledTrainF_periodic (1 / (16 * wallK k)))
        (arcWindow_periodic (1 / 12 + 3 / 8) (3 / 8 - 50 * wallDelta k) (3 / 8 - 100 * wallDelta k))
        (scaledTrainF_periodic 1) (contDiff_scaledTrainF (1 / (16 * wallK k)))
        (contDiff_arcWindow _ _ _) (contDiff_scaledTrainF 1) (radGm k M gA gC gW gF gV gP) 1
        (prodRay (prodRay (chainRay _ hψ) (prodRay (deviceRay (deviceShift (((2 * Q : ℕ) : ZMod
            (M + 1))) _) (deviceShift_ne_zero _ hΨR))
            (deviceRay _ hΨV)))
          (deviceRay (deviceShift (((Q : ℕ) : ZMod (M + 1))) _) (deviceShift_ne_zero _ hΨR)))
              (chainRay _ hψR) (1 / 12) (0 : AddCircle (1 : ℝ))
        (ψ := fun _ => ((((1 / 12 : ℝ) : CircleFibre)), (0 : AddCircle (1 : ℝ)))) rfl
        (fun _ => scaledTrainF_lift_zero 1) 9 7 u),
      intervalIntegral.integral_const_mul,
      relRadar_shift_meetF (Prod.fst : WMi M → ZMod (M + 1)) (fun x : WDi M => x.1.1) (fun x :
          WDi M => x.1.1) (fun x : WDi M => x.1.1)
          (Prod.fst : WMi M → ZMod (M + 1)) (wallNear (M + 1) (1000 * wallDelta k)) _ _ _ _ _ _ _
              _ _
          (famDirac_isHermitian k M) (famDevice_isHermitian k M) (famDevice_isHermitian k M)
              (famDevice_isHermitian k M) (famDirac_isHermitian k M)
          (scaledTrainF_periodic (1 / (16 * wallK k))) (scaledTrainF_lift_zero _),
      hslope, neg_one_mul]
  have hD8 : ∀ t : ℝ, coincShift (famDevice_isHermitian k M) (famDevice_isHermitian k M)
        (gateOp (fun x : WDi M => x.1.1) (fun x : WDi M => x.1.1)
          (fun k' k'' => ¬ wallNear (M + 1) (3 * wallDelta k) k' k'') (levelSwap (WMi M))) (-gV)
        (deviceRay (deviceShift (((Q : ℕ) : ZMod (M + 1))) _) (deviceShift_ne_zero _ hΨR))
            (deviceRay _ hΨV) t
      = ∫ u in (0 : ℝ)..t, (cascRate (A := fun i => Matrix.reindex e e (radGm k M gA gC gW gF gV
          gP i))
        (contMDiff_relBase e (radHa k M) (radEventP k M) (famDirac k M)
        (scaledTrainF_periodic (1 / (16 * wallK k)))
        (arcWindow_periodic (1 / 12 + 3 / 8) (3 / 8 - 50 * wallDelta k) (3 / 8 - 100 * wallDelta k))
        (contDiff_scaledTrainF (1 / (16 * wallK k)))
        (contDiff_arcWindow (1 / 12 + 3 / 8) (3 / 8 - 50 * wallDelta k) (3 / 8 - 100 * wallDelta
            k)) 1 (chainRay _ hψR))
        (scaledTrainF_periodic 1) (contDiff_scaledTrainF 1) 9 8)
        (gatedStart D 9 (idxArenaEquiv e (prodRay (prodRay (prodRay (chainRay _ hψ) (prodRay
            (deviceRay (deviceShift (((2 * Q : ℕ) : ZMod (M + 1))) _) (deviceShift_ne_zero _ hΨR))
            (deviceRay _ hΨV)))
          (deviceRay (deviceShift (((Q : ℕ) : ZMod (M + 1))) _) (deviceShift_ne_zero _ hΨR)))
              (chainRay _ hψR)))
        (fun _ => ((((1 / 12 : ℝ) : CircleFibre)), (0 : AddCircle (1 : ℝ))))) u := fun t => by
    rw [intervalIntegral.integral_congr (g := fun u =>
      (scaledTrainF_periodic 1).deriv_periodic.lift (0 : AddCircle (1 : ℝ))
        * (-2 * arenaObs (radGm k M gA gC gW gF gV gP 7)
          (relRay (compositeH_isHermitian (compositeH_isHermitian (famDirac_isHermitian k M)
          (compositeH_isHermitian (famDevice_isHermitian k M) (famDevice_isHermitian k M)))
              (famDevice_isHermitian k M))
            (coincProj_isHermitian (fun k' : WMi M × (WDi M × WDi M) => (Prod.fst : WMi M → ZMod
                (M + 1)) k'.1)
          (fun x : WDi M => x.1.1) (wallNear (M + 1) (1000 * wallDelta k))) (famDirac_isHermitian
              k M)
            (scaledTrainF_periodic (1 / (16 * wallK k))) (arcWindow (1 / 12 + 3 / 8) (3 / 8 - 50
                * wallDelta k) (3 / 8 - 100 * wallDelta k)) 1
            (prodRay (prodRay (chainRay _ hψ) (prodRay (deviceRay (deviceShift (((2 * Q : ℕ) :
                ZMod (M + 1))) _) (deviceShift_ne_zero _ hΨR))
            (deviceRay _ hΨV)))
          (deviceRay (deviceShift (((Q : ℕ) : ZMod (M + 1))) _) (deviceShift_ne_zero _ hΨR)))
              (chainRay _ hψR) (1 / 12) (0 : AddCircle (1 : ℝ)) u)))
      (fun u _ => relCascade_cascRate e (compositeH_isHermitian (compositeH_isHermitian
          (famDirac_isHermitian k M)
          (compositeH_isHermitian (famDevice_isHermitian k M) (famDevice_isHermitian k M)))
              (famDevice_isHermitian k M))
        (coincProj_isHermitian (fun k' : WMi M × (WDi M × WDi M) => (Prod.fst : WMi M → ZMod (M +
            1)) k'.1)
          (fun x : WDi M => x.1.1) (wallNear (M + 1) (1000 * wallDelta k))) (famDirac_isHermitian
              k M)
        (scaledTrainF_periodic (1 / (16 * wallK k)))
        (arcWindow_periodic (1 / 12 + 3 / 8) (3 / 8 - 50 * wallDelta k) (3 / 8 - 100 * wallDelta k))
        (scaledTrainF_periodic 1) (contDiff_scaledTrainF (1 / (16 * wallK k)))
        (contDiff_arcWindow _ _ _) (contDiff_scaledTrainF 1) (radGm k M gA gC gW gF gV gP) 1
        (prodRay (prodRay (chainRay _ hψ) (prodRay (deviceRay (deviceShift (((2 * Q : ℕ) : ZMod
            (M + 1))) _) (deviceShift_ne_zero _ hΨR))
            (deviceRay _ hΨV)))
          (deviceRay (deviceShift (((Q : ℕ) : ZMod (M + 1))) _) (deviceShift_ne_zero _ hΨR)))
              (chainRay _ hψR) (1 / 12) (0 : AddCircle (1 : ℝ))
        (ψ := fun _ => ((((1 / 12 : ℝ) : CircleFibre)), (0 : AddCircle (1 : ℝ)))) rfl
        (fun _ => scaledTrainF_lift_zero 1) 9 8 u),
      intervalIntegral.integral_const_mul,
      relRadar_shift_passB (Prod.fst : WMi M → ZMod (M + 1)) (fun x : WDi M => x.1.1) (fun x :
          WDi M => x.1.1) (fun x : WDi M => x.1.1)
          (Prod.fst : WMi M → ZMod (M + 1)) (wallNear (M + 1) (1000 * wallDelta k)) _ _ _ _ _ _ _
              _ _
          (famDirac_isHermitian k M) (famDevice_isHermitian k M) (famDevice_isHermitian k M)
              (famDevice_isHermitian k M) (famDirac_isHermitian k M)
          (scaledTrainF_periodic (1 / (16 * wallK k))) (scaledTrainF_lift_zero _),
      hslope, neg_one_mul]
  have hD9 : ∀ t : ℝ, coincShift (famDevice_isHermitian k M) (famDevice_isHermitian k M)
        (gateOp (fun x : WDi M => x.1.1) (fun x : WDi M => x.1.1)
          (fun k' k'' => ¬ wallNear (M + 1) (3 * wallDelta k) k'' k') (levelSwap (WMi M))) (-gP)
        (deviceRay _ hΨV) (deviceRay (deviceShift (((Q : ℕ) : ZMod (M + 1))) _)
            (deviceShift_ne_zero _ hΨR)) t
      = ∫ u in (0 : ℝ)..t, (cascRate (A := fun i => Matrix.reindex e e (radGm k M gA gC gW gF gV
          gP i))
        (contMDiff_relBase e (radHa k M) (radEventP k M) (famDirac k M)
        (scaledTrainF_periodic (1 / (16 * wallK k)))
        (arcWindow_periodic (1 / 12 + 3 / 8) (3 / 8 - 50 * wallDelta k) (3 / 8 - 100 * wallDelta k))
        (contDiff_scaledTrainF (1 / (16 * wallK k)))
        (contDiff_arcWindow (1 / 12 + 3 / 8) (3 / 8 - 50 * wallDelta k) (3 / 8 - 100 * wallDelta
            k)) 1 (chainRay _ hψR))
        (scaledTrainF_periodic 1) (contDiff_scaledTrainF 1) 9 9)
        (gatedStart D 9 (idxArenaEquiv e (prodRay (prodRay (prodRay (chainRay _ hψ) (prodRay
            (deviceRay (deviceShift (((2 * Q : ℕ) : ZMod (M + 1))) _) (deviceShift_ne_zero _ hΨR))
            (deviceRay _ hΨV)))
          (deviceRay (deviceShift (((Q : ℕ) : ZMod (M + 1))) _) (deviceShift_ne_zero _ hΨR)))
              (chainRay _ hψR)))
        (fun _ => ((((1 / 12 : ℝ) : CircleFibre)), (0 : AddCircle (1 : ℝ))))) u := fun t => by
    rw [intervalIntegral.integral_congr (g := fun u =>
      (scaledTrainF_periodic 1).deriv_periodic.lift (0 : AddCircle (1 : ℝ))
        * (-2 * arenaObs (radGm k M gA gC gW gF gV gP 8)
          (relRay (compositeH_isHermitian (compositeH_isHermitian (famDirac_isHermitian k M)
          (compositeH_isHermitian (famDevice_isHermitian k M) (famDevice_isHermitian k M)))
              (famDevice_isHermitian k M))
            (coincProj_isHermitian (fun k' : WMi M × (WDi M × WDi M) => (Prod.fst : WMi M → ZMod
                (M + 1)) k'.1)
          (fun x : WDi M => x.1.1) (wallNear (M + 1) (1000 * wallDelta k))) (famDirac_isHermitian
              k M)
            (scaledTrainF_periodic (1 / (16 * wallK k))) (arcWindow (1 / 12 + 3 / 8) (3 / 8 - 50
                * wallDelta k) (3 / 8 - 100 * wallDelta k)) 1
            (prodRay (prodRay (chainRay _ hψ) (prodRay (deviceRay (deviceShift (((2 * Q : ℕ) :
                ZMod (M + 1))) _) (deviceShift_ne_zero _ hΨR))
            (deviceRay _ hΨV)))
          (deviceRay (deviceShift (((Q : ℕ) : ZMod (M + 1))) _) (deviceShift_ne_zero _ hΨR)))
              (chainRay _ hψR) (1 / 12) (0 : AddCircle (1 : ℝ)) u)))
      (fun u _ => relCascade_cascRate e (compositeH_isHermitian (compositeH_isHermitian
          (famDirac_isHermitian k M)
          (compositeH_isHermitian (famDevice_isHermitian k M) (famDevice_isHermitian k M)))
              (famDevice_isHermitian k M))
        (coincProj_isHermitian (fun k' : WMi M × (WDi M × WDi M) => (Prod.fst : WMi M → ZMod (M +
            1)) k'.1)
          (fun x : WDi M => x.1.1) (wallNear (M + 1) (1000 * wallDelta k))) (famDirac_isHermitian
              k M)
        (scaledTrainF_periodic (1 / (16 * wallK k)))
        (arcWindow_periodic (1 / 12 + 3 / 8) (3 / 8 - 50 * wallDelta k) (3 / 8 - 100 * wallDelta k))
        (scaledTrainF_periodic 1) (contDiff_scaledTrainF (1 / (16 * wallK k)))
        (contDiff_arcWindow _ _ _) (contDiff_scaledTrainF 1) (radGm k M gA gC gW gF gV gP) 1
        (prodRay (prodRay (chainRay _ hψ) (prodRay (deviceRay (deviceShift (((2 * Q : ℕ) : ZMod
            (M + 1))) _) (deviceShift_ne_zero _ hΨR))
            (deviceRay _ hΨV)))
          (deviceRay (deviceShift (((Q : ℕ) : ZMod (M + 1))) _) (deviceShift_ne_zero _ hΨR)))
              (chainRay _ hψR) (1 / 12) (0 : AddCircle (1 : ℝ))
        (ψ := fun _ => ((((1 / 12 : ℝ) : CircleFibre)), (0 : AddCircle (1 : ℝ)))) rfl
        (fun _ => scaledTrainF_lift_zero 1) 9 9 u),
      intervalIntegral.integral_const_mul,
      relRadar_shift_passA (Prod.fst : WMi M → ZMod (M + 1)) (fun x : WDi M => x.1.1) (fun x :
          WDi M => x.1.1) (fun x : WDi M => x.1.1)
          (Prod.fst : WMi M → ZMod (M + 1)) (wallNear (M + 1) (1000 * wallDelta k)) _ _ _ _ _ _ _
              _ _
          (famDirac_isHermitian k M) (famDevice_isHermitian k M) (famDevice_isHermitian k M)
              (famDevice_isHermitian k M) (famDirac_isHermitian k M)
          (scaledTrainF_periodic (1 / (16 * wallK k))) (scaledTrainF_lift_zero _),
      hslope, neg_one_mul]
  have t38 : famT3 k ≤ 8 * wallK k := (Hr.t3_le.trans Hr.t4_le).trans s5
  obtain ⟨Nb, cb, eb⟩ := cascade_gated_open
    (contMDiff_relBase e (radHa k M) (radEventP k M) (famDirac k M)
        (scaledTrainF_periodic (1 / (16 * wallK k)))
        (arcWindow_periodic (1 / 12 + 3 / 8) (3 / 8 - 50 * wallDelta k) (3 / 8 - 100 * wallDelta k))
        (contDiff_scaledTrainF (1 / (16 * wallK k)))
        (contDiff_arcWindow (1 / 12 + 3 / 8) (3 / 8 - 50 * wallDelta k) (3 / 8 - 100 * wallDelta
            k)) 1 (chainRay _ hψR))
    (scaledTrainF_periodic 1) (contDiff_scaledTrainF 1) 9 1 (by decide) _ hD1 HB clB hlam0
    (η₀ := 1 / 100) (by linarith only [mB, hlamT _ tc8])
    (by linarith only [hlamT _ tc8, hlam0, mul_nonneg hlam0 (HB.ta_nonneg.trans HB.ta_le),
      mul_sub (1 / (1000 * wallK k)) (relTc k M) (relTb k M), HB.tb_le])
    hz1.1 (rateTube_mono tc8 hz1.2) sb hb1 hb2
  obtain ⟨Nc, cc, ec⟩ := cascade_gated_open
    (contMDiff_relBase e (radHa k M) (radEventP k M) (famDirac k M)
        (scaledTrainF_periodic (1 / (16 * wallK k)))
        (arcWindow_periodic (1 / 12 + 3 / 8) (3 / 8 - 50 * wallDelta k) (3 / 8 - 100 * wallDelta k))
        (contDiff_scaledTrainF (1 / (16 * wallK k)))
        (contDiff_arcWindow (1 / 12 + 3 / 8) (3 / 8 - 50 * wallDelta k) (3 / 8 - 100 * wallDelta
            k)) 1 (chainRay _ hψR))
    (scaledTrainF_periodic 1) (contDiff_scaledTrainF 1) 9 2 (by decide) _ hD2 HC clC hlam0
    (η₀ := 1 / 100) (by linarith only [mC, hlamT _ tC8])
    (by linarith only [hlamT _ tC8, hlam0, mul_nonneg hlam0 (HC.ta_nonneg.trans HC.ta_le),
      mul_sub (1 / (1000 * wallK k)) (relTC k) (relTB k), HC.tb_le])
    hz2.1 (rateTube_mono tC8 hz2.2) sc hc1 hc2
  obtain ⟨Ne, ce, be⟩ := cascade_gated_open
    (contMDiff_relBase e (radHa k M) (radEventP k M) (famDirac k M)
        (scaledTrainF_periodic (1 / (16 * wallK k)))
        (arcWindow_periodic (1 / 12 + 3 / 8) (3 / 8 - 50 * wallDelta k) (3 / 8 - 100 * wallDelta k))
        (contDiff_scaledTrainF (1 / (16 * wallK k)))
        (contDiff_arcWindow (1 / 12 + 3 / 8) (3 / 8 - 50 * wallDelta k) (3 / 8 - 100 * wallDelta
            k)) 1 (chainRay _ hψR))
    (scaledTrainF_periodic 1) (contDiff_scaledTrainF 1) 9 3 (by decide) _ hD3 He cle hlam0
    (η₀ := 1 / 100) (by linarith only [me, hlamT _ t38])
    (by linarith only [hlamT _ t38, hlam0, mul_nonneg hlam0 (He.ta_nonneg.trans He.ta_le),
      mul_sub (1 / (1000 * wallK k)) (famT3 k) (famTb k), He.tb_le])
    hz3.1 (rateTube_mono t38 hz3.2) se he1 he2
  obtain ⟨Nr, cr, br⟩ := cascade_away_open
    (contMDiff_relBase e (radHa k M) (radEventP k M) (famDirac k M)
        (scaledTrainF_periodic (1 / (16 * wallK k)))
        (arcWindow_periodic (1 / 12 + 3 / 8) (3 / 8 - 50 * wallDelta k) (3 / 8 - 100 * wallDelta k))
        (contDiff_scaledTrainF (1 / (16 * wallK k)))
        (contDiff_arcWindow (1 / 12 + 3 / 8) (3 / 8 - 50 * wallDelta k) (3 / 8 - 100 * wallDelta
            k)) 1 (chainRay _ hψR))
    (scaledTrainF_periodic 1) (contDiff_scaledTrainF 1) 9 4 (by decide) _ hD4 Hr clr hlam0
    (ρ₀ := 1 / 100)
    (by
      have h0 : (0 : ℝ) ≤ 1 / (24 * (k : ℝ)) := by positivity
      linarith only [me, h0, hlamT _ s5])
    (by linarith only [mr, hlamT _ s5])
    (Or.inl ⟨by linarith only [mr, cr2, hlamT _ s5], by linarith only [mr, cr1, hlamT _ s5]⟩)
    (by linarith only [hlamT _ s5, hlam0,
      mul_nonneg hlam0 ((Hr.ta_nonneg.trans (Hr.ta_le.trans Hr.tb_le)).trans Hr.t3_le),
      mul_sub (1 / (1000 * wallK k)) (famT5 k) (famT4 k)])
    hz4.1 (rateTube_mono s5 hz4.2) sr hr1 hr2
  obtain ⟨Nμ, cμ, bμ⟩ := cascade_gated_open
    (contMDiff_relBase e (radHa k M) (radEventP k M) (famDirac k M)
        (scaledTrainF_periodic (1 / (16 * wallK k)))
        (arcWindow_periodic (1 / 12 + 3 / 8) (3 / 8 - 50 * wallDelta k) (3 / 8 - 100 * wallDelta k))
        (contDiff_scaledTrainF (1 / (16 * wallK k)))
        (contDiff_arcWindow (1 / 12 + 3 / 8) (3 / 8 - 50 * wallDelta k) (3 / 8 - 100 * wallDelta
            k)) 1 (chainRay _ hψR))
    (scaledTrainF_periodic 1) (contDiff_scaledTrainF 1) 9 5 (by decide) _ hD5 Hμ clμ hlam0
    (η₀ := 1 / 100) (by linarith only [mμ, hlamT _ sM])
    (by linarith only [hlamT _ sM, hlam0, mul_nonneg hlam0 (Hμ.ta_nonneg.trans Hμ.ta_le),
      mul_sub (1 / (1000 * wallK k)) (famTcM k M) (famTbM k M), Hμ.tb_le])
    hz5.1 (rateTube_mono sM hz5.2) sμ hμ1 hμ2
  obtain ⟨Nρ, cρ, bρ⟩ := cascade_gated_open
    (contMDiff_relBase e (radHa k M) (radEventP k M) (famDirac k M)
        (scaledTrainF_periodic (1 / (16 * wallK k)))
        (arcWindow_periodic (1 / 12 + 3 / 8) (3 / 8 - 50 * wallDelta k) (3 / 8 - 100 * wallDelta k))
        (contDiff_scaledTrainF (1 / (16 * wallK k)))
        (contDiff_arcWindow (1 / 12 + 3 / 8) (3 / 8 - 50 * wallDelta k) (3 / 8 - 100 * wallDelta
            k)) 1 (chainRay _ hψR))
    (scaledTrainF_periodic 1) (contDiff_scaledTrainF 1) 9 6 (by decide) _ hD6 Hρ clρ hlam0
    (η₀ := 1 / 100) (by linarith only [mρ, hlamT _ sR])
    (by linarith only [hlamT _ sR, hlam0, mul_nonneg hlam0 (Hρ.ta_nonneg.trans Hρ.ta_le),
      mul_sub (1 / (1000 * wallK k)) (famTcR k M) (famTbR k M), Hρ.tb_le])
    hz6.1 (rateTube_mono sR hz6.2) sρ hρ1 hρ2
  obtain ⟨Nm, cm, bm⟩ := cascade_gated_open
    (contMDiff_relBase e (radHa k M) (radEventP k M) (famDirac k M)
        (scaledTrainF_periodic (1 / (16 * wallK k)))
        (arcWindow_periodic (1 / 12 + 3 / 8) (3 / 8 - 50 * wallDelta k) (3 / 8 - 100 * wallDelta k))
        (contDiff_scaledTrainF (1 / (16 * wallK k)))
        (contDiff_arcWindow (1 / 12 + 3 / 8) (3 / 8 - 50 * wallDelta k) (3 / 8 - 100 * wallDelta
            k)) 1 (chainRay _ hψR))
    (scaledTrainF_periodic 1) (contDiff_scaledTrainF 1) 9 7 (by decide) _ hD7 Hm clm hlam0
    (η₀ := 1 / 100) (by linarith only [mm, hlamT _ sM])
    (by linarith only [hlamT _ sM, hlam0, mul_nonneg hlam0 (Hm.ta_nonneg.trans Hm.ta_le),
      mul_sub (1 / (1000 * wallK k)) (famTcM k M) (famTbM k M), Hm.tb_le])
    hz7.1 (rateTube_mono sM hz7.2) sm hm1 hm2
  obtain ⟨Nq, cq, bq⟩ := cascade_gated_open
    (contMDiff_relBase e (radHa k M) (radEventP k M) (famDirac k M)
        (scaledTrainF_periodic (1 / (16 * wallK k)))
        (arcWindow_periodic (1 / 12 + 3 / 8) (3 / 8 - 50 * wallDelta k) (3 / 8 - 100 * wallDelta k))
        (contDiff_scaledTrainF (1 / (16 * wallK k)))
        (contDiff_arcWindow (1 / 12 + 3 / 8) (3 / 8 - 50 * wallDelta k) (3 / 8 - 100 * wallDelta
            k)) 1 (chainRay _ hψR))
    (scaledTrainF_periodic 1) (contDiff_scaledTrainF 1) 9 8 (by decide) _ hD8 Hq clq hlam0
    (η₀ := 1 / 100) (by linarith only [mq, hlamT _ tP8])
    (by linarith only [hlamT _ tP8, hlam0, mul_nonneg hlam0 (Hq.ta_nonneg.trans Hq.ta_le),
      mul_sub (1 / (1000 * wallK k)) (midTcM k M) (midTbM k M), Hq.tb_le])
    hz8.1 (rateTube_mono tP8 hz8.2) sq hq1 hq2
  obtain ⟨Np, cp, bp⟩ := cascade_gated_open
    (contMDiff_relBase e (radHa k M) (radEventP k M) (famDirac k M)
        (scaledTrainF_periodic (1 / (16 * wallK k)))
        (arcWindow_periodic (1 / 12 + 3 / 8) (3 / 8 - 50 * wallDelta k) (3 / 8 - 100 * wallDelta k))
        (contDiff_scaledTrainF (1 / (16 * wallK k)))
        (contDiff_arcWindow (1 / 12 + 3 / 8) (3 / 8 - 50 * wallDelta k) (3 / 8 - 100 * wallDelta
            k)) 1 (chainRay _ hψR))
    (scaledTrainF_periodic 1) (contDiff_scaledTrainF 1) 9 9 (by decide) _ hD9 Hp clp hlam0
    (η₀ := 1 / 100) (by linarith only [mp, hlamT _ tP8])
    (by linarith only [hlamT _ tP8, hlam0, mul_nonneg hlam0 (Hp.ta_nonneg.trans Hp.ta_le),
      mul_sub (1 / (1000 * wallK k)) (midTcM k M) (midTbM k M), Hp.tb_le])
    hz9.1 (rateTube_mono tP8 hz9.2) sp hp1 hp2
  have hσ : ∀ x : ℝ, 0 ≤ x → x ≤ 8 * wallK k →
      6 * Real.pi * (1 / (1000 * wallK k)) * x ≤ 1 / 5 := fun x h0 h1 => by
    have h4 := hlamT x h1
    have h5 : 0 ≤ 1 / (1000 * wallK k) * x := mul_nonneg hlam0 h0
    nlinarith only [h4, h5, Real.pi_lt_d2, Real.pi_pos]
  have gs : ∀ {D : ℝ → ℝ} {R δ v ta tb tc : ℝ}, IsGatedHistory D R δ v ta tb tc →
      tc ≤ 8 * wallK k → 6 * Real.pi * (1 / (1000 * wallK k)) * (tb - ta) ≤ 1 / 5 :=
    fun H h8 => hσ _ (sub_nonneg.2 H.ta_le) (by linarith only [H.ta_nonneg, H.tb_le, h8])
  rw [gatedErr_add] at eb ec be bμ bρ bm bq bp
  rw [awayErr_add] at br
  unfold gatedErr at eb ec
  have sr' := hσ ((famTb k - famTE k) + (famT4 k - famT3 k))
    (by linarith only [Hr.ta_le, Hr.t3_le])
    (by linarith only [Hr.ta_nonneg, Hr.tb_le, Hr.t4_le, s5])
  obtain ⟨-, -, db, dc⟩ := Har (1 / 5) (by norm_num) (by norm_num) Nb Nc
    (eb.trans (by linarith only [gs HB tc8])) (ec.trans (by linarith only [gs HC tC8]))
  obtain ⟨y1, y2, de, dμ, dρ, dm⟩ := Har' (1 / 5) (by norm_num) (by norm_num) Ne Nr Nμ Nρ Nm
    (be.trans (by linarith only [gs He t38])) (br.trans (by linarith only [sr']))
    (bμ.trans (by linarith only [gs Hμ sM])) (bρ.trans (by linarith only [gs Hρ sR]))
    (bm.trans (by linarith only [gs Hm sM]))
  obtain ⟨dq, dp⟩ := Har'' (1 / 5) (by norm_num) (by norm_num) Nq Np
    (bq.trans (by linarith only [gs Hq tP8])) (bp.trans (by linarith only [gs Hp tP8]))
  obtain ⟨r1, r2, r3, r4, r5, r6, r7, r8⟩ := radar_events_arith hk (σ := 1 / 5) (by norm_num)
    (by norm_num) Nb Nc Ne Nr Nμ Nρ Nm Nq Np db dc y1 y2 de dμ dρ dm dq dp
  have hq0 : 0 ≤ wallK k / (k : ℝ) := by positivity
  refine ⟨Nb, Nc, Ne, Nr, Nμ, Nρ, Nm, Nq, Np, cb, cc, ce, cr, cμ, cρ, cm, cq, cp,
    r1.trans (by nlinarith only [hq0]), r2.trans (by nlinarith only [hq0]),
    r3.trans (by nlinarith only [hq0]), r4.trans (by nlinarith only [hq0]),
    r5.trans (by nlinarith only [hq0]), r6.trans (by nlinarith only [hq0]),
    r7.trans (by nlinarith only [hq0]), fun hk2 => ?_⟩
  obtain ⟨v1, v2⟩ := r8 hk2
  exact ⟨v1.trans (div_le_div_of_nonneg_right (by norm_num) hX0.le), v2⟩

end CSD.RecordLayer

end
