/-
Copyright (c) 2026 Zayn Blore. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zayn Blore
-/
module

public import CsdLean4.RecordLayer.SharedClockArena
public import CsdLean4.RecordLayer.TowerStoppedReading
public import CsdLean4.RecordLayer.FamilyRestStoppedReading

/-!
# The arena with the shared clock, joined to a reading stopped by a record

**Category:** 7-SigmaLayer (the record layer). The author's programme "Completion of emergent
spacetime and resolution of locality" (2026-12-27), SP3, task 7; BACKLOG #448 block (6),
item (f); `specs/operational-spacetime-architecture.md` §10. No new assumption.

The arena of `torus_shared_clock_one_arena` (`RecordLayer/SharedClockArena.lean`) has
forty-seven gated pointers and no term between pointers. The reading of a clock stopped by
the record of the messenger's arrival (`torus_family_rest_stopped_reading`,
`RecordLayer/FamilyRestStoppedReading.lean`) is on its own arena: the messenger, one resting
clock, a detector pointer and a reading pointer, with a term between the two pointers. Here
they are one arena with one energy (`RecordLayer/TowerStoppedReading.lean`): a forty-eighth
gated pointer, the detector's, on "the messenger is near the site `20480 Q k` on the first
axis", and a forty-ninth, which reads the `Y` of the resting clock at that site through the
window of the detector pointer's angle. That clock is the first resting clock of the
limiting-speed half; its gated pointer is pointer `37`.

* `IsSat.arenaObs_pairObs_run`, `arenaObs_grand_right` — expectations of an observable of the
  messenger and one clock, along the uncoupled orbit of the whole carrier;
* `stDetObs`, `stReadObs`, `stGate`, `stStrength`, `stAngles`, `stRun`;
* ★★ `stRun_pointer_shared` — the forty-seven pointers have, at every time, the angles they
  have in the arena with the shared clock;
* ★★★ `torus_shared_clock_stopped_reading` — **in one run of one energy, from the prepared
  start: every tick count that is a recorded fact of the arena with the shared clock is a
  tick count of this run; the detector pointer has counted `0` before the messenger's arrival
  at the clock and `1` after it; and the reading pointer's count, fixed by that record, gives
  the clock's reading within `30 Q` of `4 · 5120 Q k`.**

## Exact scope

* **The fibre where every profile vanishes**, a null set: every statement is about the run
  from one prepared start. From starts of non-zero volume the forty-seven pointers are in
  `RecordLayer/SharedClockOpenStarts.lean` and the stopped reading alone, on its own arena,
  in `torus_family_rest_stopped_reading`; the two together are not.
* **No new estimate.** The three facts of the stopped reading are those of
  `torus_family_rest_stopped_reading` at its prepared start, carried over by equality of the
  two pointers' angles at every time.
* **One record-stopped reading**, of one resting clock, in the run with the family's
  messenger along the first axis. The stopped count is stated on the stretch
  `[T + T/(46000 k), T + (11/10) T/(46000 k)]`, `T = 5120 Q k`, as there.
* **The run is the Hamiltonian flow of `stopTowerEnergy`** for the tower's symplectic form;
  it is not packaged as a record dynamics with a measure here.
* The meeting of two clocks with its control (`torus_meeting_record_stops_timer`) is not
  joined.

References: `specs/future-work.md` (records to spacetime); `specs/BACKLOG.md` #448, #447;
`specs/operational-spacetime-architecture.md` (§10);
`specs/unified-record-spacetime-plan.md` (UA-20, UA-22, UD-521, UD-531, UD-534, UD-535);
`RecordLayer/TowerStoppedReading.lean` (`stopTowerRun`, `stopTowerRun_pointer`,
`stopTower_facts_of_stopFacts`); `RecordLayer/SharedClockArena.lean` (`sh_pointer`, `shGate`);
`RecordLayer/FamilyRestStoppedReading.lean` (`torus_family_rest_stopped_reading`,
`RestStopFacts`); `RecordLayer/StarCarrier.lean` (`IsSat`, `isSat_head`).
-/

@[expose] public section

noncomputable section

open CSD.SigmaLayer
open CSD.CV CSD.LF4 CSD.LF2 Projectivization Matrix.UnitaryGroup MeasureTheory NormedSpace Set
open scoped Manifold ContDiff Matrix Matrix.Norms.L2Operator LinearAlgebra.Projectivization
open scoped Topology Kronecker RealInnerProductSpace

namespace CSD.RecordLayer

/-! ### Expectations along the uncoupled orbit -/

section Obs

variable {M X μ R : Type*} [Fintype M] [DecidableEq M] [Fintype X] [DecidableEq X]
  [Fintype μ] [DecidableEq μ] [Fintype R] [DecidableEq R]
  {HM : Matrix M M ℂ} {C : Matrix X X ℂ} {HR : Matrix R R ℂ}

/-- **An observable of the first system and a satellite, along the uncoupled orbit of the
whole**: its expectation is that along the orbit of those two systems alone. -/
theorem IsSat.arenaObs_pairObs_run {hC : C.IsHermitian} {hR : HR.IsHermitian}
    {σ : (M × X) × μ ≃ M × R} {q : GenArena X} {ρ : GenArena R} (h : IsSat hC hR σ q ρ)
    (hM : HM.IsHermitian) (Y : Matrix (M × X) (M × X) ℂ) (m : GenArena M) (u : ℝ) :
    arenaObs (pairObs σ Y)
        (arenaKick (idxFreeU (compositeH_isHermitian hM hR) u) (prodRay m ρ))
      = arenaObs Y (arenaKick (idxFreeU (compositeH_isHermitian hM hC) u) (prodRay m q)) := by
  obtain ⟨s, hs⟩ := h
  rw [arenaKick_idxFreeU_composite hM hR, arenaKick_idxFreeU_composite hM hC]
  exact arenaObs_pairObs_of_eq σ Y (hs u _)

end Obs

/-! ### The arena -/

section Arena

variable (L : ℕ) [NeZero L] (Q k : ℕ)

/-- **The detector's observable**: "the messenger is within `π/(20000 k)` on every axis of the
site `20480 Q k` on the first axis", read on the whole carrier. -/
def stDetObs : Matrix (GrandIdx L) (GrandIdx L) ℂ :=
  (1 : Matrix (ThirteenIdx L) (ThirteenIdx L) ℂ) ⊗ₖ
    pairObs (starHead (MsgIdx L) (Fin 2) (TickT4 L))
      (coincProj (Prod.fst : MsgIdx L → Fin 3 → ZMod L)
        (fun _ : Fin 2 => famSite L Q k ![20480, 0, 0])
        (torusNear L (fun _ => Real.pi / (20000 * k))))

/-- **The reading's observable**: the `Y` of the first resting clock of the limiting-speed
half, read on the whole carrier. -/
def stReadObs : Matrix (GrandIdx L) (GrandIdx L) ℂ :=
  (1 : Matrix (ThirteenIdx L) (ThirteenIdx L) ℂ) ⊗ₖ
    pairObs (starHead (MsgIdx L) (Fin 2) (TickT4 L))
      ((1 : Matrix (MsgIdx L) (MsgIdx L) ℂ) ⊗ₖ tickClockY)

/-- **The forty-eight gated observables**: the forty-seven of the arena with the shared
clock, then the detector's. -/
def stGate (j : ℕ) : Matrix (GrandIdx L) (GrandIdx L) ℂ :=
  if j = 47 then stDetObs L Q k else shGate L Q k j

/-- **The forty-eight strengths**; the detector pointer's is `2116/(5120 Q)`. -/
def stStrength (j : ℕ) : ℝ :=
  if j = 47 then 2116 / (((5120 : ℕ) : ℝ) * Q) else shStrength Q j

/-- **The gated pointers' starts**: the detector pointer at `(4/25, 0)`, the others at
`(1/12, 0)`. -/
def stAngles (j : ℕ) : KTorus :=
  if j = 47 then ((((4 / 25 : ℝ) : ℝ) : AddCircle (1 : ℝ)), (0 : AddCircle (1 : ℝ)))
  else ((((1 / 12 : ℝ) : ℝ) : AddCircle (1 : ℝ)), (0 : AddCircle (1 : ℝ)))

theorem stAngles_snd (j : ℕ) : (stAngles j).2 = 0 := by
  unfold stAngles
  split_ifs <;> rfl

variable {L}

set_option synthInstance.maxSize 4096 in
theorem stGate_isHermitian (j : ℕ) : (stGate L Q k j).IsHermitian := by
  unfold stGate
  split_ifs
  · exact kronecker_isHermitian Matrix.isHermitian_one
      (pairObs_isHermitian _ (coincProj_isHermitian _ _ _))
  · exact shGate_isHermitian Q k j

end Arena

section Run

variable {L : ℕ} [NeZero L] {Q k : ℕ} (hk : 1 ≤ k) (hQ : 10 ^ 40 * k ^ 8 ≤ Q)
  (hL : L = 65536 * Q * k) {N : ℕ} (e : GrandIdx L ≃ Fin (N + 1)) (q : GenArena (Fin 1))

/-- **The run**: the Hamiltonian flow of the energy of forty-eight gated pointers and a
reading pointer gated by the forty-eighth, from the prepared ray with the messenger `m`, the
detector pointer at `(4/25, 0)` and every other pointer at `(1/12, 0)`. -/
def stRun (m : GenArena (MsgIdx L)) (t : ℝ) : Tower N (46 + 1) × KTorus :=
  stopTowerRun e (grandH L Q k) (stGate L Q k) (stStrength Q) (stReadObs L)
    (50 / (8 * (Q : ℝ))) 46 (shRay hk hQ hL q m) stAngles
    ((((1 / 12 : ℝ) : ℝ) : AddCircle (1 : ℝ)), (0 : AddCircle (1 : ℝ))) t

set_option synthInstance.maxSize 4096 in
/-- An observable of the limiting-speed half, along the uncoupled orbit of the whole
carrier. -/
theorem arenaObs_grand_right (Y : Matrix (OneIdx L) (OneIdx L) ℂ) (m : GenArena (MsgIdx L))
    (u : ℝ) :
    arenaObs ((1 : Matrix (ThirteenIdx L) (ThirteenIdx L) ℂ) ⊗ₖ Y)
        (arenaKick (idxFreeU (grandH_isHermitian L Q k) u) (shRay hk hQ hL q m))
      = arenaObs Y (arenaKick (idxFreeU (oneH_isHermitian L Q k) u) (oneRay hk hQ hL q m)) := by
  show arenaObs _ (arenaKick (idxFreeU (compositeH_isHermitian
      (copiesH_isHermitian (famClockH_isHermitian L Q k) (11 + 2)) (oneH_isHermitian L Q k)) u)
      (prodRay _ _)) = _
  rw [arenaKick_idxFreeU_composite (copiesH_isHermitian (famClockH_isHermitian L Q k) (11 + 2))
    (oneH_isHermitian L Q k), arenaObs_one_kronecker]

set_option synthInstance.maxSize 4096 in
/-- An observable of the messenger and the first resting clock, along the uncoupled orbit of
the whole carrier: its expectation is that for the messenger and that clock alone. -/
theorem arenaObs_grand_rest1 (Y : Matrix (MsgIdx L × Fin 2) (MsgIdx L × Fin 2) ℂ)
    (m : GenArena (MsgIdx L)) (u : ℝ) :
    arenaObs ((1 : Matrix (ThirteenIdx L) (ThirteenIdx L) ℂ) ⊗ₖ
          pairObs (starHead (MsgIdx L) (Fin 2) (TickT4 L)) Y)
        (arenaKick (idxFreeU (grandH_isHermitian L Q k) u) (shRay hk hQ hL q m))
      = arenaObs Y (arenaKick (idxFreeU (compositeH_isHermitian (famMsgH_isHermitian L k)
          (tickClockH_isHermitian (50 / (Q : ℝ)))) u) (prodRay m tickRay)) := by
  rw [arenaObs_grand_right hk hQ hL q]
  exact (isSat_head (M := MsgIdx L) (tickClockH_isHermitian (50 / (Q : ℝ)))
    (tickH4_isHermitian L Q k) tickRay (tickR4 hk hQ hL q)).arenaObs_pairObs_run
    (famMsgH_isHermitian L k) Y m u

set_option synthInstance.maxSize 4096 in
/-- ★★ **The forty-seven pointers of the arena with the shared clock, in the run with the
stopped reading**: at every time each is at the angle it has in that arena's run. -/
theorem stRun_pointer_shared (m : GenArena (MsgIdx L)) (s : ℝ) (j : Fin (46 + 1)) :
    towerPointers N (46 + 1) (stRun hk hQ hL e q m s).1 j.castSucc
      = towerPointers N 46 ((shDynamics L Q k e).flow s (shStart hk hQ hL e q m)) j := by
  have hj : (j : ℕ) ≠ 47 := by omega
  rw [stRun, stopTowerRun_pointer e (stStrength Q) (50 / (8 * (Q : ℝ))) 46
    (grandH_isHermitian L Q k) (stGate_isHermitian Q k) (shRay hk hQ hL q m) stAngles
    stAngles_snd (scaledTrainF_lift_zero _) s j.castSucc, sh_pointer]
  simp only [Fin.val_castSucc, stGate, stStrength, stAngles, hj, ↓reduceIte]

end Run

/-! ### The stopped reading in the arena with the shared clock -/

section Main

variable {L : ℕ} [NeZero L]

set_option maxHeartbeats 1600000 in
set_option synthInstance.maxSize 4096 in
/-- ★★★ **The arena with the shared clock and a reading stopped by a record, one energy.**
Twenty-two clocks and the messenger in one carrier; forty-seven gated pointers as in
`torus_shared_clock_one_arena`; a detector pointer on "the messenger is near the site
`20480 Q k`"; a reading pointer on the `Y` of the resting clock at that site, through a window
of the detector pointer's angle. From the prepared start with the family's messenger along
the first axis, in the one run of the one energy `stopTowerEnergy`, with `T = 5120 Q k`:

1. every tick count that is a recorded fact of the arena with the shared clock is a tick
   count of the same pointer in this run, and conversely;
2. at every `t` of `[T + T/(46000 k), T + (11/10) T/(46000 k)]`: the detector pointer has
   counted `0` at `T − T/(5900 k)` and `1` at `T + (11/10) T/(46000 k)`, and the reading
   pointer has counted some `n` at `t` whose reading is within `30 Q` of `4 T`. -/
theorem torus_shared_clock_stopped_reading {Q k : ℕ} (hk : 1 ≤ k) (hQ : 10 ^ 40 * k ^ 8 ≤ Q)
    (hL : L = 65536 * Q * k) {N : ℕ} (e : GrandIdx L ≃ Fin (N + 1)) (q : GenArena (Fin 1)) :
    (∀ (m : GenArena (MsgIdx L)) (j : Fin (46 + 1)) (T : ℝ) (n : ℕ),
        shStart hk hQ hL e q m
            ∈ (shReadout L Q k e).semantics.event (TickReadout.startFact j T n)
          ↔ IsTickCount
            {x : Tower N (46 + 1) × KTorus |
              towerPointers N (46 + 1) x.1 j.castSucc ∈ readyArc 2}
            {x : Tower N (46 + 1) × KTorus |
              towerPointers N (46 + 1) x.1 j.castSucc ∈ displayArc}
            (stRun hk hQ hL e q m) T n)
      ∧ ∀ t : ℝ,
        ((5120 : ℕ) : ℝ) * Q * k + ((5120 : ℕ) : ℝ) * Q * k / (46000 * k) ≤ t →
        t ≤ ((5120 : ℕ) : ℝ) * Q * k + 11 / 10 * (((5120 : ℕ) : ℝ) * Q * k / (46000 * k)) →
        ∃ n : ℕ,
          StopTowerFacts
              (stRun hk hQ hL e q
                (Projectivization.mk ℂ (famVec L Q k 0) (famVec_ne_zero hk hQ hL 0)))
              (((5120 : ℕ) : ℝ) * Q * k - ((5120 : ℕ) : ℝ) * Q * k / (5900 * k))
              (((5120 : ℕ) : ℝ) * Q * k + 11 / 10 * (((5120 : ℕ) : ℝ) * Q * k / (46000 * k)))
              t n
            ∧ |restReading Q n - 4 * (((5120 : ℕ) : ℝ) * Q * k)| ≤ 30 * Q := by
  refine ⟨fun m j T n => ?_, fun t ht1 ht2 => ?_⟩
  · rw [TickReadout.mem_event_startFact]
    exact isTickCount_congr_proj
      (π₁ := fun x : Tower N 46 => towerPointers N 46 x j)
      (π₂ := fun x : Tower N (46 + 1) × KTorus => towerPointers N (46 + 1) x.1 j.castSucc)
      (fun s => (stRun_pointer_shared hk hQ hL e q m s j).symm) T n
  · obtain ⟨N₀, ⟨e₀⟩⟩ := exists_equiv_fin_succ (ClkIdx L)
    obtain ⟨U, -, hU, hfacts⟩ := torus_family_rest_stopped_reading (τ := 5120) hk hQ hL 0
      (![20480, 0, 0] : Fin 3 → ℕ) (fun l => by fin_cases l <;> decide) (by norm_num) 0
      (by decide) e₀
    obtain ⟨n, hf, rd⟩ := hfacts _ hU t ht1 ht2
    refine ⟨n, ?_, rd⟩
    have hgate : stGate L Q k (46 + 1) = stDetObs L Q k := by simp [stGate]
    exact stopTower_facts_of_stopFacts e (stStrength Q) (50 / (8 * (Q : ℝ))) 46 e₀
      (grandH_isHermitian L Q k) (stGate_isHermitian Q k) (shRay hk hQ hL q _) stAngles
      stAngles_snd
      (compositeH_isHermitian (famMsgH_isHermitian L k) (tickClockH_isHermitian (50 / (Q : ℝ))))
      (prodRay (Projectivization.mk ℂ (famVec L Q k 0) (famVec_ne_zero hk hQ hL 0)) tickRay)
      (2116 / (((5120 : ℕ) : ℝ) * Q)) (by simp [stAngles]) (by simp [stStrength])
      (fun u => by
        rw [hgate]
        exact arenaObs_grand_rest1 hk hQ hL q _ _ u)
      (fun u => arenaObs_grand_rest1 hk hQ hL q _ _ u) hf

end Main

end CSD.RecordLayer

end
