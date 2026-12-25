/-
Copyright (c) 2026 Zayn Blore. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zayn Blore
-/
module

public import CsdLean4.RecordLayer.CascadePointers
public import CsdLean4.RecordLayer.ReleasedWallFamily

/-!
# The released wall run from an open set of starts

**TERM-SCOPE(Hamiltonian)** — this module uses the *restricted* sense of "Hamiltonian";
`specs/TERMS.md` records what is backed and what is not.

**Category:** 7-SigmaLayer (the record layer). BACKLOG #447, RS8: an open set of starts for the
released run. Assumptions UA-18 and UA-22. Plan row UD-411 of
`specs/unified-record-spacetime-plan.md`; the route is `specs/future-work.md` §9.6, criterion 7.

`released_wall_family` (UD-407) is for one start, on the fibres where the two further pointers'
profiles vanish: a set of volume zero. Here its two counts and their comparison hold from every
start of an open set of the arena, of non-zero symplectic volume, around the prepared start:
other rays of the four carriers, other angles of all three pointers and other fibres.

* ★★ `relCascade_cascRate` — on the fibres where the profiles vanish, a further pointer's rate
  along the released cascade's run is its slope times the expectation of its observable along
  the carriers' closed form;
* `relWallFlow`, `relWallRunAt_eq_flow`, `relWallOpen`, `isOpen_relWallOpen`,
  `start_mem_relWallOpen`;
* ★★★ `released_wall_open` — **for every `k ≥ 100` and every ring with `4Q` sites: an open set
  of the arena, of non-zero symplectic volume and containing the prepared start, from every
  start of which the mid clock's and the moving clock's pointers have tick counts in the two
  reading windows, with `|N_c · 2π/Δ − (2 √(1 − v²)/(1 + v)) · N_b · 2π/Δ| ≤ 76 K/k`.**

## Exact scope

* **The open set is not quantified**: no radius is given. It is the set of starts whose two
  pointers start within `1/100` of `1/12` and whose two rates stay within `1/(1000 K)` of the
  prepared run's up to the end of the reading windows; it is open by the continuity of the
  flow and the compactness of a flow-time interval.
* **The run from a start of the open set is not described.** Where the carriers and the event
  pointer are is not said; whether the return packet was released is not said. Only the two
  pointers' counts are given, through `cascade_gated_open`.
* **The reading windows are the prepared run's.** The control of UD-408 is not carried to an
  open set.
* **The error is `76 K/k`**, one more than at the prepared start: the drift of the two rates
  adds at most a fifth of a tick to each count.
* Everything `RecordLayer/ReleasedWallFamily.lean` states under "Exact scope" about `v`, the
  zone and the preparation of the clocks holds here too.

References: `specs/BACKLOG.md` #447 (RS8); `specs/unified-record-spacetime-plan.md` (UA-18, UA-22,
§9.6, UD-402, UD-407, UD-409); `RecordLayer/CascadePointers.lean` (`cascade_gated_open`,
`cascRate`, `rateTube`); `RecordLayer/ReleasedWallFamily.lean` (`released_wall_histories`,
`relWallRunAt`); `RecordLayer/ReleasedCascade.lean` (`relCascade_flow`);
`RecordLayer/ReleasedWallRun.lean` (`relWall_first_shift`, `relWall_second_shift`);
`LF4/TowerVolume.lean` (`isOpenPosMeasure_towerVolume`); `specs/future-work.md`.
-/

@[expose] public section

noncomputable section

open CSD.CV CSD.SigmaLayer CSD.LF4 Projectivization Matrix.UnitaryGroup MeasureTheory
open NormedSpace Set
open scoped Manifold ContDiff Matrix Matrix.Norms.L2Operator LinearAlgebra.Projectivization
open scoped Topology Kronecker

namespace CSD.RecordLayer

/-! ### A further pointer's rate along the released cascade's run -/

section Rate

variable {ι κ : Type*} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]
  {Ha P : Matrix ι ι ℂ} {HR : Matrix κ κ ℂ} {f b g : ℝ → ℝ} {N : ℕ}
  (e : ι × κ ≃ Fin (N + 1))

/-- ★★ **A further pointer's rate along the released cascade's run**, on the fibres where the
further pointers' profiles vanish: the slope at its conserved angle times `−2` the expectation
of its observable along the carriers' closed form. -/
theorem relCascade_cascRate (hHa : Ha.IsHermitian) (hP : P.IsHermitian) (hHR : HR.IsHermitian)
    (hf : Function.Periodic f 1) (hb : Function.Periodic b 1) (hg : Function.Periodic g 1)
    (hc : ContDiff ℝ ∞ f) (hcb : ContDiff ℝ ∞ b) (hcg : ContDiff ℝ ∞ g)
    (Gm : ℕ → Matrix (ι × κ) (ι × κ) ℂ) (c : ℝ) (pa : GenArena ι) (r : GenArena κ) (a₀ : ℝ)
    (φ : AddCircle (1 : ℝ)) {ψ : ℕ → KTorus}
    (hψ0 : ψ 0 = (((a₀ : ℝ) : AddCircle (1 : ℝ)), φ))
    (hψ : ∀ j, hg.lift (ψ (j + 1)).2 = 0) (n : ℕ) (j : Fin (n + 1)) (u : ℝ) :
    cascRate (A := fun i => Matrix.reindex e e (Gm i))
        (contMDiff_relBase e Ha P HR hf hb hc hcb c r) hg hcg n j
        (gatedStart N n (idxArenaEquiv e (prodRay pa r)) ψ) u
      = hg.deriv_periodic.lift (ψ j).2
        * (-2 * arenaObs (Gm ((j : ℕ) - 1)) (relRay hHa hP hHR hf b c pa r a₀ φ u)) := by
  have hfl : cascadeFlow (contMDiff_relBase e Ha P HR hf hb hc hcb c r)
        (fun i => contMDiff_carrierEnergy (Matrix.reindex e e (Gm i)) i) hg hcg n u
        (gatedStart N n (idxArenaEquiv e (prodRay pa r)) ψ)
      = gatedStart N n (idxArenaEquiv e (relRay hHa hP hHR hf b c pa r a₀ φ u))
          (relPointer hHa hP hHR hf hg Gm b c pa r a₀ φ ψ u) :=
    relCascade_flow e hHa hP hHR hf hb hg hc hcb hcg Gm c pa r a₀ φ hψ0 hψ n u
  unfold cascRate
  rw [towerPointers_gatedStart, hfl]
  congr 1
  show schrodingerHamiltonian (Matrix.reindex e e (Gm ((j : ℕ) - 1))) (towerCarrier N n _) = _
  rw [towerCarrier_gatedStart, schrodingerHamiltonian_reindex]

end Rate

/-! ### The released wall run from any start -/

/-- **The flow of the released wall arena** (`relWallRunAt`), from any start. The ray `r` enters
the energy through the return packet's reference level. -/
def relWallFlow (k M : ℕ) (gB gC : ℝ) {D : ℕ} (e : (WMi M × (WDi M × WDi M)) × WMi M ≃ Fin (D + 1))
    (r : GenArena (WMi M)) (s : ℝ) : Tower D 2 → Tower D 2 :=
  cascadeFlow
    (contMDiff_relBase e (relHa k M) (relEventP k M) (famDirac k M)
      (scaledTrainF_periodic (1 / (16 * wallK k)))
      (arcWindow_periodic (1 / 12 + 3 / 8) (3 / 8 - 50 * wallDelta k) (3 / 8 - 100 * wallDelta k))
      (contDiff_scaledTrainF (1 / (16 * wallK k)))
      (contDiff_arcWindow (1 / 12 + 3 / 8) (3 / 8 - 50 * wallDelta k) (3 / 8 - 100 * wallDelta
          k)) 1 r)
    (fun j => contMDiff_carrierEnergy (Matrix.reindex e e (relGm k M gB gC j)) j)
    (scaledTrainF_periodic 1) (contDiff_scaledTrainF 1) 2 s

theorem relWallRunAt_eq_flow (k M : ℕ) (gB gC : ℝ) {D : ℕ} (e : (WMi M × (WDi M × WDi M)) × WMi M
    ≃ Fin (D + 1))
    (m r : GenArena (WMi M)) (qa qb : GenArena (WDi M)) (s : ℝ) :
    relWallRunAt k M gB gC e m r qa qb s = relWallFlow k M gB gC e r s
      (gatedStart D 2 (idxArenaEquiv e (prodRay (prodRay m (prodRay qa qb)) r))
      (fun _ => ((((1 / 12 : ℝ) : CircleFibre)), (0 : AddCircle (1 : ℝ))))) :=
  rfl

/-- **The open set of starts**: both further pointers start within `1/100` of `1/12`, and both
rates stay within `1/(1000 K)` of the prepared run's up to the end of the reading windows. -/
def relWallOpen (k M : ℕ) (gB gC : ℝ) {D : ℕ} (e : (WMi M × (WDi M × WDi M)) × WMi M ≃ Fin (D + 1))
    (m r : GenArena (WMi M)) (qa qb : GenArena (WDi M)) : Set (Tower D 2) :=
  (({z | (towerPointers D 2 z 1).1 - (((1 / 12 : ℝ)) : AddCircle (1 : ℝ)) ∈ nearZero (1 / 100)}
    ∩ rateTube (cascRate (A := fun i => Matrix.reindex e e (relGm k M gB gC i))
        (contMDiff_relBase e (relHa k M) (relEventP k M) (famDirac k M)
      (scaledTrainF_periodic (1 / (16 * wallK k)))
      (arcWindow_periodic (1 / 12 + 3 / 8) (3 / 8 - 50 * wallDelta k) (3 / 8 - 100 * wallDelta k))
      (contDiff_scaledTrainF (1 / (16 * wallK k)))
      (contDiff_arcWindow (1 / 12 + 3 / 8) (3 / 8 - 50 * wallDelta k) (3 / 8 - 100 * wallDelta
          k)) 1 r)
        (scaledTrainF_periodic 1) (contDiff_scaledTrainF 1) 2 1)
      ((cascRate (A := fun i => Matrix.reindex e e (relGm k M gB gC i))
        (contMDiff_relBase e (relHa k M) (relEventP k M) (famDirac k M)
      (scaledTrainF_periodic (1 / (16 * wallK k)))
      (arcWindow_periodic (1 / 12 + 3 / 8) (3 / 8 - 50 * wallDelta k) (3 / 8 - 100 * wallDelta k))
      (contDiff_scaledTrainF (1 / (16 * wallK k)))
      (contDiff_arcWindow (1 / 12 + 3 / 8) (3 / 8 - 50 * wallDelta k) (3 / 8 - 100 * wallDelta
          k)) 1 r)
        (scaledTrainF_periodic 1) (contDiff_scaledTrainF 1) 2 1)
        (gatedStart D 2 (idxArenaEquiv e (prodRay (prodRay m (prodRay qa qb)) r))
      (fun _ => ((((1 / 12 : ℝ) : CircleFibre)), (0 : AddCircle (1 : ℝ)))))) (1 / (1000 * wallK
          k)) (relTc k M))
    ∩ {z | (towerPointers D 2 z 2).1 - (((1 / 12 : ℝ)) : AddCircle (1 : ℝ))
        ∈ nearZero (1 / 100)})
    ∩ rateTube (cascRate (A := fun i => Matrix.reindex e e (relGm k M gB gC i))
        (contMDiff_relBase e (relHa k M) (relEventP k M) (famDirac k M)
      (scaledTrainF_periodic (1 / (16 * wallK k)))
      (arcWindow_periodic (1 / 12 + 3 / 8) (3 / 8 - 50 * wallDelta k) (3 / 8 - 100 * wallDelta k))
      (contDiff_scaledTrainF (1 / (16 * wallK k)))
      (contDiff_arcWindow (1 / 12 + 3 / 8) (3 / 8 - 50 * wallDelta k) (3 / 8 - 100 * wallDelta
          k)) 1 r)
        (scaledTrainF_periodic 1) (contDiff_scaledTrainF 1) 2 2)
      ((cascRate (A := fun i => Matrix.reindex e e (relGm k M gB gC i))
        (contMDiff_relBase e (relHa k M) (relEventP k M) (famDirac k M)
      (scaledTrainF_periodic (1 / (16 * wallK k)))
      (arcWindow_periodic (1 / 12 + 3 / 8) (3 / 8 - 50 * wallDelta k) (3 / 8 - 100 * wallDelta k))
      (contDiff_scaledTrainF (1 / (16 * wallK k)))
      (contDiff_arcWindow (1 / 12 + 3 / 8) (3 / 8 - 50 * wallDelta k) (3 / 8 - 100 * wallDelta
          k)) 1 r)
        (scaledTrainF_periodic 1) (contDiff_scaledTrainF 1) 2 2)
        (gatedStart D 2 (idxArenaEquiv e (prodRay (prodRay m (prodRay qa qb)) r))
      (fun _ => ((((1 / 12 : ℝ) : CircleFibre)), (0 : AddCircle (1 : ℝ)))))) (1 / (1000 * wallK
          k)) (relTC k)

theorem isOpen_nearStartAngle {N n : ℕ} (j : Fin (n + 1)) (η : ℝ) :
    IsOpen {z : Tower N n | (towerPointers N n z j).1 - (((1 / 12 : ℝ)) : AddCircle (1 : ℝ))
      ∈ nearZero η} :=
  (isOpen_nearZero η).preimage
    ((continuous_fst.comp (continuous_towerPointers N n j)).sub continuous_const)

theorem isOpen_relWallOpen (k M : ℕ) (gB gC : ℝ) {D : ℕ} (e : (WMi M × (WDi M × WDi M)) × WMi M ≃
    Fin (D + 1))
    (m r : GenArena (WMi M)) (qa qb : GenArena (WDi M)) :
    IsOpen (relWallOpen k M gB gC e m r qa qb) :=
  (((isOpen_nearStartAngle 1 _).inter
    (isOpen_rateTube (continuous_cascRate _ _ _ 2 1) (continuous_cascRate_time _ _ _ 2 1 _)
      _ _)).inter (isOpen_nearStartAngle 2 _)).inter
    (isOpen_rateTube (continuous_cascRate _ _ _ 2 2) (continuous_cascRate_time _ _ _ 2 2 _) _ _)

theorem start_mem_relWallOpen (k M : ℕ) (gB gC : ℝ) {D : ℕ} (e : (WMi M × (WDi M × WDi M)) × WMi
    M ≃ Fin (D + 1))
    (m r : GenArena (WMi M)) (qa qb : GenArena (WDi M)) (hK : 0 < wallK k) :
    (gatedStart D 2 (idxArenaEquiv e (prodRay (prodRay m (prodRay qa qb)) r))
      (fun _ => ((((1 / 12 : ℝ) : CircleFibre)), (0 : AddCircle (1 : ℝ))))) ∈ relWallOpen k M gB
          gC e m r qa qb := by
  have h0 : ∀ j : Fin 3, (towerPointers D 2 (gatedStart D 2 (idxArenaEquiv e (prodRay (prodRay m
      (prodRay qa qb)) r))
      (fun _ => ((((1 / 12 : ℝ) : CircleFibre)), (0 : AddCircle (1 : ℝ))))) j).1
      - (((1 / 12 : ℝ)) : AddCircle (1 : ℝ)) ∈ nearZero (1 / 100) := fun j => by
    rw [towerPointers_gatedStart, sub_self]
    exact ⟨0, ⟨by norm_num, by norm_num⟩, rfl⟩
  exact ⟨⟨⟨h0 1, mem_rateTube_self _ (by positivity) _⟩, h0 2⟩,
    mem_rateTube_self _ (by positivity) _⟩

set_option maxHeartbeats 1600000 in
/-- ★★★ **The released wall run from an open set of starts.** For every `k ≥ 100` and every ring
with `M + 1 = 4Q` sites, `M ≥ 210000 N³`: with the packets and strengths of
`released_wall_family`, the set `relWallOpen` of starts of the arena is open, contains the
prepared start and has non-zero symplectic volume, and from every start `z` of it, at every
choice of flow times in the two reading windows, the mid clock's pointer and the moving clock's
pointer of the run from `z` have tick counts `N_b`, `N_c` with

`|N_c · 2π/Δ − (2 √(1 − v²)/(1 + v)) · N_b · 2π/Δ| ≤ 76 K/k`. -/
theorem released_wall_open {k : ℕ} (hk : 100 ≤ k) {M Q : ℕ}
    (hM : 210000 * wallN k ^ 2 * wallN k ≤ M) (hQ : M + 1 = 4 * Q) :
    ∃ (hψ : oddWall (L := M + 1) 1 (wallMu k) (ringLen (1200 * wallN k * wallN k))
          (Finset.Ico (600 * (wallN k : ℤ) * wallN k) (600 * (wallN k : ℤ) * wallN k + wallN k))
          (flatAmpN (wallN k)) (radarRateB k * radarTau k M / radarRateA k) ≠ 0)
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
      ∧ ∀ (D : ℕ) (e : (WMi M × (WDi M × WDi M)) × WMi M ≃ Fin (D + 1)),
        IsOpen (relWallOpen k M gB gC e (chainRay _ hψ) (chainRay _ hψR)
          (deviceRay (deviceShift (((Q : ℕ) : ZMod (M + 1))) _) (deviceShift_ne_zero _ hΨB))
              (deviceRay _ hΨC))
        ∧ gatedStart D 2 (idxArenaEquiv e (prodRay (prodRay (chainRay _ hψ)
              (prodRay (deviceRay (deviceShift (((Q : ℕ) : ZMod (M + 1))) _) (deviceShift_ne_zero
                  _ hΨB)) (deviceRay _ hΨC)))
              (chainRay _ hψR))) (fun _ => ((((1 / 12 : ℝ) : CircleFibre)), (0 : AddCircle (1 :
                  ℝ))))
            ∈ relWallOpen k M gB gC e (chainRay _ hψ) (chainRay _ hψR)
              (deviceRay (deviceShift (((Q : ℕ) : ZMod (M + 1))) _) (deviceShift_ne_zero _ hΨB))
                  (deviceRay _ hΨC)
        ∧ 0 < towerVolume D 2 (relWallOpen k M gB gC e (chainRay _ hψ) (chainRay _ hψR)
          (deviceRay (deviceShift (((Q : ℕ) : ZMod (M + 1))) _) (deviceShift_ne_zero _ hΨB))
              (deviceRay _ hΨC))
        ∧ ∀ z ∈ relWallOpen k M gB gC e (chainRay _ hψ) (chainRay _ hψR)
            (deviceRay (deviceShift (((Q : ℕ) : ZMod (M + 1))) _) (deviceShift_ne_zero _ hΨB))
                (deviceRay _ hΨC),
          ∀ sb, relTb k M ≤ sb → sb ≤ relTc k M → ∀ sc, relTB k ≤ sc → sc ≤ relTC k →
          ∃ Nb Nc : ℕ,
            IsTickCount {x : Tower D 2 | towerPointers D 2 x 1 ∈ readyArc 2}
                {x : Tower D 2 | towerPointers D 2 x 1 ∈ displayArc}
                (fun s => relWallFlow k M gB gC e (chainRay _ hψR) s z) sb Nb
            ∧ IsTickCount {x : Tower D 2 | towerPointers D 2 x 2 ∈ readyArc 2}
                {x : Tower D 2 | towerPointers D 2 x 2 ∈ displayArc}
                (fun s => relWallFlow k M gB gC e (chainRay _ hψR) s z) sc Nc
            ∧ |(Nc : ℝ) * (2 * Real.pi) / wallGap k
                  - 2 * Real.sqrt (1 - vRel 1 1 (1 / 2) ^ 2) / (1 + vRel 1 1 (1 / 2))
                    * ((Nb : ℝ) * (2 * Real.pi) / wallGap k)|
                ≤ 76 * (wallK k / k) := by
  have hX : (100 : ℝ) ≤ k := by exact_mod_cast hk
  have hX0 : (0 : ℝ) < k := by linarith only [hX]
  obtain ⟨hK0, -, -, -, -, -, -, -, -, -, -⟩ := radar_family_rates hk M
  obtain ⟨hψ, hψ0, hψR, gB, gC, hΨB, hΨC, hgB0, hgC0, HB, HC, -, tc8, tC8, mB, mC, clB, clC,
    Har⟩ := released_wall_histories hk hM hQ
  refine ⟨hψ, hψR, gB, gC, hΨB, hΨC, hgB0, hgC0, fun D e =>
    ⟨isOpen_relWallOpen k M gB gC e _ _ _ _, start_mem_relWallOpen k M gB gC e _ _ _ _ hK0,
      (isOpen_relWallOpen k M gB gC e _ _ _ _).measure_pos _
        ⟨_, start_mem_relWallOpen k M gB gC e _ _ _ _ hK0⟩,
      fun z hz sb hb1 hb2 sc hc1 hc2 => ?_⟩⟩
  obtain ⟨⟨⟨hz1, hz2⟩, hz3⟩, hz4⟩ := hz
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
  have hb0 : 0 ≤ relTb k M := HB.ta_nonneg.trans HB.ta_le
  have hB0 : 0 ≤ relTB k := HC.ta_nonneg.trans HC.ta_le
  have hD1 : ∀ t : ℝ, coincShift (famDirac_isHermitian k M) (famDevice_isHermitian k M)
        (gateOp (Prod.fst : WMi M → ZMod (M + 1)) (fun x : WDi M => x.1.1)
          (fun k' k'' => ¬ wallNear (M + 1) (1000 * wallDelta k) k' k'') (levelSwap (WMi M)))
        (-gB) (chainRay _ hψ) (deviceRay (deviceShift (((Q : ℕ) : ZMod (M + 1))) _)
            (deviceShift_ne_zero _ hΨB)) t
      = ∫ u in (0 : ℝ)..t, (cascRate (A := fun i => Matrix.reindex e e (relGm k M gB gC i))
        (contMDiff_relBase e (relHa k M) (relEventP k M) (famDirac k M)
      (scaledTrainF_periodic (1 / (16 * wallK k)))
      (arcWindow_periodic (1 / 12 + 3 / 8) (3 / 8 - 50 * wallDelta k) (3 / 8 - 100 * wallDelta k))
      (contDiff_scaledTrainF (1 / (16 * wallK k)))
      (contDiff_arcWindow (1 / 12 + 3 / 8) (3 / 8 - 50 * wallDelta k) (3 / 8 - 100 * wallDelta
          k)) 1 (chainRay _ hψR))
        (scaledTrainF_periodic 1) (contDiff_scaledTrainF 1) 2 1)
        (gatedStart D 2 (idxArenaEquiv e (prodRay (prodRay (chainRay _ hψ)
        (prodRay (deviceRay (deviceShift (((Q : ℕ) : ZMod (M + 1))) _) (deviceShift_ne_zero _
            hΨB)) (deviceRay _ hΨC))) (chainRay _ hψR)))
          (fun _ => ((((1 / 12 : ℝ) : CircleFibre)), (0 : AddCircle (1 : ℝ))))) u := fun t => by
    rw [intervalIntegral.integral_congr (g := fun u =>
      (scaledTrainF_periodic 1).deriv_periodic.lift (0 : AddCircle (1 : ℝ))
        * (-2 * arenaObs (relGm k M gB gC 0)
          (relRay (compositeH_isHermitian (famDirac_isHermitian k M)
        (compositeH_isHermitian (famDevice_isHermitian k M) (famDevice_isHermitian k M)))
            (coincProj_isHermitian (Prod.fst : WMi M → ZMod (M + 1))
        (fun k' : WDi M × WDi M => (fun x : WDi M => x.1.1) k'.1)
        (wallNear (M + 1) (1000 * wallDelta k))) (famDirac_isHermitian k M)
            (scaledTrainF_periodic (1 / (16 * wallK k))) (arcWindow (1 / 12 + 3 / 8) (3 / 8 - 50
                * wallDelta k) (3 / 8 - 100 * wallDelta k)) 1
            (prodRay (chainRay _ hψ)
        (prodRay (deviceRay (deviceShift (((Q : ℕ) : ZMod (M + 1))) _) (deviceShift_ne_zero _
            hΨB)) (deviceRay _ hΨC))) (chainRay _ hψR) (1 / 12) (0 : AddCircle (1 : ℝ)) u)))
      (fun u _ => relCascade_cascRate e (compositeH_isHermitian (famDirac_isHermitian k M)
        (compositeH_isHermitian (famDevice_isHermitian k M) (famDevice_isHermitian k M)))
      (coincProj_isHermitian (Prod.fst : WMi M → ZMod (M + 1))
        (fun k' : WDi M × WDi M => (fun x : WDi M => x.1.1) k'.1)
        (wallNear (M + 1) (1000 * wallDelta k))) (famDirac_isHermitian k M)
      (scaledTrainF_periodic (1 / (16 * wallK k)))
      (arcWindow_periodic (1 / 12 + 3 / 8) (3 / 8 - 50 * wallDelta k) (3 / 8 - 100 * wallDelta k))
      (scaledTrainF_periodic 1) (contDiff_scaledTrainF (1 / (16 * wallK k)))
      (contDiff_arcWindow _ _ _) (contDiff_scaledTrainF 1) (relGm k M gB gC) 1
      (prodRay (chainRay _ hψ)
        (prodRay (deviceRay (deviceShift (((Q : ℕ) : ZMod (M + 1))) _) (deviceShift_ne_zero _
            hΨB)) (deviceRay _ hΨC))) (chainRay _ hψR) (1 / 12) (0 : AddCircle (1 : ℝ))
      (ψ := fun _ => ((((1 / 12 : ℝ) : CircleFibre)), (0 : AddCircle (1 : ℝ)))) rfl
      (fun _ => scaledTrainF_lift_zero 1) 2 1 u),
      intervalIntegral.integral_const_mul,
      relWall_first_shift (Prod.fst : WMi M → ZMod (M + 1)) (fun x : WDi M => x.1.1) (fun x : WDi
          M => x.1.1)
        (Prod.fst : WMi M → ZMod (M + 1)) (wallNear (M + 1) (1000 * wallDelta k)) _ _
        (famDirac_isHermitian k M) (famDevice_isHermitian k M) (famDevice_isHermitian k M)
            (famDirac_isHermitian k M)
        (scaledTrainF_periodic (1 / (16 * wallK k))) (scaledTrainF_lift_zero _),
      hslope, neg_one_mul]
  have hD2 : ∀ t : ℝ, pathShift (gateOp (Prod.fst : WMi M → ZMod (M + 1)) (fun x : WDi M => x.1.1)
          (fun k' k'' => ¬ wallNear (M + 1) (3000 * wallDelta k) k' k'') (levelSwap (WMi M)))
        (-gC)
        (fun s => prodRay (arenaKick (idxFreeU (famDirac_isHermitian k M)
            (relFamClock k M (chainRay _ hψ) (deviceRay (deviceShift (((Q : ℕ) : ZMod (M + 1)))
                _) (deviceShift_ne_zero _ hΨB)) (deviceRay _ hΨC) s)) (chainRay _ hψR))
          (arenaKick (idxFreeU (famDevice_isHermitian k M) s) (deviceRay _ hΨC))) t
      = ∫ u in (0 : ℝ)..t, (cascRate (A := fun i => Matrix.reindex e e (relGm k M gB gC i))
        (contMDiff_relBase e (relHa k M) (relEventP k M) (famDirac k M)
      (scaledTrainF_periodic (1 / (16 * wallK k)))
      (arcWindow_periodic (1 / 12 + 3 / 8) (3 / 8 - 50 * wallDelta k) (3 / 8 - 100 * wallDelta k))
      (contDiff_scaledTrainF (1 / (16 * wallK k)))
      (contDiff_arcWindow (1 / 12 + 3 / 8) (3 / 8 - 50 * wallDelta k) (3 / 8 - 100 * wallDelta
          k)) 1 (chainRay _ hψR))
        (scaledTrainF_periodic 1) (contDiff_scaledTrainF 1) 2 2)
        (gatedStart D 2 (idxArenaEquiv e (prodRay (prodRay (chainRay _ hψ)
        (prodRay (deviceRay (deviceShift (((Q : ℕ) : ZMod (M + 1))) _) (deviceShift_ne_zero _
            hΨB)) (deviceRay _ hΨC))) (chainRay _ hψR)))
          (fun _ => ((((1 / 12 : ℝ) : CircleFibre)), (0 : AddCircle (1 : ℝ))))) u := fun t => by
    rw [intervalIntegral.integral_congr (g := fun u =>
      (scaledTrainF_periodic 1).deriv_periodic.lift (0 : AddCircle (1 : ℝ))
        * (-2 * arenaObs (relGm k M gB gC 1)
          (relRay (compositeH_isHermitian (famDirac_isHermitian k M)
        (compositeH_isHermitian (famDevice_isHermitian k M) (famDevice_isHermitian k M)))
            (coincProj_isHermitian (Prod.fst : WMi M → ZMod (M + 1))
        (fun k' : WDi M × WDi M => (fun x : WDi M => x.1.1) k'.1)
        (wallNear (M + 1) (1000 * wallDelta k))) (famDirac_isHermitian k M)
            (scaledTrainF_periodic (1 / (16 * wallK k))) (arcWindow (1 / 12 + 3 / 8) (3 / 8 - 50
                * wallDelta k) (3 / 8 - 100 * wallDelta k)) 1
            (prodRay (chainRay _ hψ)
        (prodRay (deviceRay (deviceShift (((Q : ℕ) : ZMod (M + 1))) _) (deviceShift_ne_zero _
            hΨB)) (deviceRay _ hΨC))) (chainRay _ hψR) (1 / 12) (0 : AddCircle (1 : ℝ)) u)))
      (fun u _ => relCascade_cascRate e (compositeH_isHermitian (famDirac_isHermitian k M)
        (compositeH_isHermitian (famDevice_isHermitian k M) (famDevice_isHermitian k M)))
      (coincProj_isHermitian (Prod.fst : WMi M → ZMod (M + 1))
        (fun k' : WDi M × WDi M => (fun x : WDi M => x.1.1) k'.1)
        (wallNear (M + 1) (1000 * wallDelta k))) (famDirac_isHermitian k M)
      (scaledTrainF_periodic (1 / (16 * wallK k)))
      (arcWindow_periodic (1 / 12 + 3 / 8) (3 / 8 - 50 * wallDelta k) (3 / 8 - 100 * wallDelta k))
      (scaledTrainF_periodic 1) (contDiff_scaledTrainF (1 / (16 * wallK k)))
      (contDiff_arcWindow _ _ _) (contDiff_scaledTrainF 1) (relGm k M gB gC) 1
      (prodRay (chainRay _ hψ)
        (prodRay (deviceRay (deviceShift (((Q : ℕ) : ZMod (M + 1))) _) (deviceShift_ne_zero _
            hΨB)) (deviceRay _ hΨC))) (chainRay _ hψR) (1 / 12) (0 : AddCircle (1 : ℝ))
      (ψ := fun _ => ((((1 / 12 : ℝ) : CircleFibre)), (0 : AddCircle (1 : ℝ)))) rfl
      (fun _ => scaledTrainF_lift_zero 1) 2 2 u),
      intervalIntegral.integral_const_mul,
      relWall_second_shift (Prod.fst : WMi M → ZMod (M + 1)) (fun x : WDi M => x.1.1) (fun x :
          WDi M => x.1.1)
        (Prod.fst : WMi M → ZMod (M + 1)) (wallNear (M + 1) (1000 * wallDelta k)) _ _
        (famDirac_isHermitian k M) (famDevice_isHermitian k M) (famDevice_isHermitian k M)
            (famDirac_isHermitian k M)
        (scaledTrainF_periodic (1 / (16 * wallK k))) (scaledTrainF_lift_zero _),
      hslope, neg_one_mul]
    rfl
  obtain ⟨Nb, cb, eb⟩ := cascade_gated_open
    (contMDiff_relBase e (relHa k M) (relEventP k M) (famDirac k M)
        (scaledTrainF_periodic (1 / (16 * wallK k)))
        (arcWindow_periodic (1 / 12 + 3 / 8) (3 / 8 - 50 * wallDelta k) (3 / 8 - 100 * wallDelta k))
        (contDiff_scaledTrainF (1 / (16 * wallK k)))
        (contDiff_arcWindow (1 / 12 + 3 / 8) (3 / 8 - 50 * wallDelta k) (3 / 8 - 100 * wallDelta
            k)) 1 (chainRay _ hψR))
    (scaledTrainF_periodic 1) (contDiff_scaledTrainF 1) 2 1 (by decide) _ hD1 HB clB hlam0
    (η₀ := 1 / 100) (by linarith only [mB, hlamT _ tc8])
    (by linarith only [hlamT _ tc8, hlam0, mul_nonneg hlam0 hb0,
      mul_sub (1 / (1000 * wallK k)) (relTc k M) (relTb k M)]) hz1 hz2 sb hb1 hb2
  obtain ⟨Nc, cc, ec⟩ := cascade_gated_open
    (contMDiff_relBase e (relHa k M) (relEventP k M) (famDirac k M)
        (scaledTrainF_periodic (1 / (16 * wallK k)))
        (arcWindow_periodic (1 / 12 + 3 / 8) (3 / 8 - 50 * wallDelta k) (3 / 8 - 100 * wallDelta k))
        (contDiff_scaledTrainF (1 / (16 * wallK k)))
        (contDiff_arcWindow (1 / 12 + 3 / 8) (3 / 8 - 50 * wallDelta k) (3 / 8 - 100 * wallDelta
            k)) 1 (chainRay _ hψR))
    (scaledTrainF_periodic 1) (contDiff_scaledTrainF 1) 2 2 (by decide) _ hD2 HC clC hlam0
    (η₀ := 1 / 100) (by linarith only [mC, hlamT _ tC8])
    (by linarith only [hlamT _ tC8, hlam0, mul_nonneg hlam0 hB0,
      mul_sub (1 / (1000 * wallK k)) (relTC k) (relTB k)]) hz3 hz4 sc hc1 hc2
  refine ⟨Nb, Nc, cb, cc, ?_⟩
  have hσ : ∀ ta tb tc : ℝ, 0 ≤ ta → ta ≤ tb → tb ≤ tc → tc ≤ 8 * wallK k →
      6 * Real.pi * (1 / (1000 * wallK k)) * (tb - ta) ≤ 1 / 5 := fun ta tb tc h0 h1 h2 h3 => by
    have h4 := hlamT (tb - ta) (by linarith only [h0, h1, h2, h3])
    have h5 : 0 ≤ 1 / (1000 * wallK k) * (tb - ta) := mul_nonneg hlam0 (sub_nonneg.2 h1)
    nlinarith only [h4, h5, Real.pi_lt_d2, Real.pi_pos]
  rw [gatedErr_add] at eb ec
  unfold gatedErr at eb ec
  obtain ⟨m1, -, -, -⟩ := Har (1 / 5) (by norm_num) (by norm_num) Nb Nc
    (eb.trans (by linarith only [hσ _ _ _ HB.ta_nonneg HB.ta_le HB.tb_le tc8]))
    (ec.trans (by linarith only [hσ _ _ _ HC.ta_nonneg HC.ta_le HC.tb_le tC8]))
  have hq0 : 0 ≤ wallK k / (k : ℝ) := by positivity
  exact m1.trans (by nlinarith only [hq0])

end CSD.RecordLayer

end
