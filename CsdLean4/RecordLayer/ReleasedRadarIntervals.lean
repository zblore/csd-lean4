/-
Copyright (c) 2026 Zayn Blore. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zayn Blore
-/
module

public import CsdLean4.RecordLayer.ReleasedRadarOpen
public import CsdLean4.RecordLayer.RecordFormDirections

/-!
# The two observers' intervals of the three events of the released radar run

**Category:** 7-SigmaLayer (the record layer; the geometry half of records→spacetime).
BACKLOG #446 remainder (vi)(d), #447 (RS9). No new assumption.

`released_radar_open` (`RecordLayer/ReleasedRadarOpen.lean`) gives, from an open set of starts of
one flow, nine tick counts, and states that the boost by the supplied velocity carries the rest
observer's coordinates of three events (the far event, the mid event and the passing) to within
`151 K/k`, `152 K/k` and `177 K/k` of the moving observer's. Here
`abs_interval_sub_le_of_near_boost` (`RecordLayer/RecordFormDirections.lean`) is applied to each
of the three.

* ★★★ `released_radar_intervals` — **on the same open set of starts, with the same nine counts,
  the two observers' intervals `t² − x²` of each of the three events differ by at most
  `2η (|t′| + |x′| + η)`**, `(t′, x′)` the moving observer's coordinates of the event and
  `η = 151 K/k`, `152 K/k`, `177 K/k`.

## Exact scope

* **A corollary of `released_radar_open`**: the open set, the flow, the reading windows and the
  counts are that theorem's. The velocity is the supplied `vRel 1 1 (1/2)`; the clause of that
  theorem for the velocity read from the records (`k ≥ 2000`) is not used here.
* **The bound is in the moving observer's own coordinates**, numbers computed from that
  observer's counts. It is not a relative bound: the size of `|t′| + |x′|` against `K` is not
  stated here.
* **`1+1`**, one pair of observers, one relative velocity.

References: `specs/BACKLOG.md` #446, #447; `specs/unified-record-spacetime-plan.md` (UD-415,
UD-421, UD-425); `RecordLayer/ReleasedRadarOpen.lean` (`released_radar_open`);
`RecordLayer/RecordFormDirections.lean` (`abs_interval_sub_le_of_near_boost`);
`RecordLayer/UnifiedRadarGeometry.lean` (`radarInterval`, `restEvent`, `movingEvent`,
`lorentzBoost_interval`); `RecordLayer/UnifiedEmissionValues.lean` (`vRel_half_one`);
`specs/future-work.md`.
-/

@[expose] public section

noncomputable section

open CSD.CV CSD.SigmaLayer CSD.LF4 Projectivization Matrix.UnitaryGroup MeasureTheory
open NormedSpace Set
open scoped Manifold ContDiff Matrix Matrix.Norms.L2Operator LinearAlgebra.Projectivization
open scoped Topology Kronecker

namespace CSD.RecordLayer

set_option maxHeartbeats 1600000 in
/-- ★★★ **The two observers' intervals of the three events.** For `k ≥ 100`, on the open set of
starts of `released_radar_open` and at every choice of flow times in the nine reading windows,
the nine pointers have tick counts such that the moving observer's interval of the far event,
of the mid event and of the passing differs from the rest observer's by at most
`2η (|t′| + |x′| + η)`, with `(t′, x′)` the moving observer's coordinates of that event and
`η = 151 K/k`, `152 K/k`, `177 K/k`. -/
theorem released_radar_intervals {k : ℕ} (hk : 100 ≤ k) {M Q : ℕ}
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
            ∧ |radarInterval (movingEvent (wallGap k) Ne Nr Nμ)
                - radarInterval (restEvent (wallGap k) Nρ Nm)|
                ≤ 2 * (151 * (wallK k / k)) * (|(movingEvent (wallGap k) Ne Nr Nμ).1|
                  + |(movingEvent (wallGap k) Ne Nr Nμ).2| + 151 * (wallK k / k))
            ∧ |radarInterval (movingEventDirect (wallGap k) Ne Nc Nμ)
                - radarInterval (restEventAt (wallGap k) Nb Nρ Nm)|
                ≤ 2 * (152 * (wallK k / k)) * (|(movingEventDirect (wallGap k) Ne Nc Nμ).1|
                  + |(movingEventDirect (wallGap k) Ne Nc Nμ).2| + 152 * (wallK k / k))
            ∧ |radarInterval (movingPass (wallGap k) Nq Nμ)
                - radarInterval (restPassAt (wallGap k) Np Nb Nρ Nm)|
                ≤ 2 * (177 * (wallK k / k)) * (|(movingPass (wallGap k) Nq Nμ).1|
                  + |(movingPass (wallGap k) Nq Nμ).2| + 177 * (wallK k / k)) := by
  obtain ⟨hψ, hψR, gA, gC, gW, gF, gV, gP, hΨR, hΨV, h1, h2, h3, h4, h5, h6, H⟩ :=
    released_radar_open hk hM hQ
  refine ⟨hψ, hψR, gA, gC, gW, gF, gV, gP, hΨR, hΨV, h1, h2, h3, h4, h5, h6, fun D e => ?_⟩
  obtain ⟨o1, o2, o3, Hall⟩ := H D e
  refine ⟨o1, o2, o3, fun z hz sb hb1 hb2 sc hc1 hc2 se he1 he2 sr hr1 hr2 sμ hμ1 hμ2 sρ hρ1 hρ2
    sm hm1 hm2 sq hq1 hq2 sp hp1 hp2 => ?_⟩
  obtain ⟨Nb, Nc, Ne, Nr, Nμ, Nρ, Nm, Nq, Np, c1, c2, c3, c4, c5, c6, c7, c8, c9, d1, d2, d3,
    d4, d5, d6, -, -⟩ := Hall z hz sb hb1 hb2 sc hc1 hc2 se he1 he2 sr hr1 hr2 sμ hμ1 hμ2 sρ hρ1
      hρ2 sm hm1 hm2 sq hq1 hq2 sp hp1 hp2
  have hv : |(-vRel 1 1 (1 / 2))| < 1 := by
    rw [abs_neg, abs_lt]
    constructor <;> linarith only [vRel_half_one.1, vRel_half_one.2]
  refine ⟨Nb, Nc, Ne, Nr, Nμ, Nρ, Nm, Nq, Np, c1, c2, c3, c4, c5, c6, c7, c8, c9, ?_, ?_, ?_⟩
  · exact abs_interval_sub_le_of_near_boost hv (by rw [abs_sub_comm]; exact d1)
      (by rw [abs_sub_comm]; exact d2)
  · exact abs_interval_sub_le_of_near_boost hv (by rw [abs_sub_comm]; exact d3)
      (by rw [abs_sub_comm]; exact d4)
  · exact abs_interval_sub_le_of_near_boost hv (by rw [abs_sub_comm]; exact d5)
      (by rw [abs_sub_comm]; exact d6)

end CSD.RecordLayer
