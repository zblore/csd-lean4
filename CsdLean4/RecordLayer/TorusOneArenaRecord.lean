/-
Copyright (c) 2026 Zayn Blore. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zayn Blore
-/
module

public import CsdLean4.RecordLayer.StarCarrier
public import CsdLean4.RecordLayer.TorusConeRecord
public import CsdLean4.RecordLayer.TwoGroupsLimitingSpeed

/-!
# The record of the messenger and both groups' clocks, in one flow

**Category:** 7-SigmaLayer (the record layer; the geometry half of records→spacetime).
BACKLOG #447 (S6 and S8 of `specs/operational-spacetime-architecture.md`: one arena for the
limiting speed), towards #298 and #446. No new assumption.

`torus_confined_messenger_record` (`RecordLayer/TorusConeRecord.lean`) is on the arena of a
messenger with a detector pointer and a timer. `torus_two_groups_read_same_pair` and
`torus_two_groups_read_transverse_pair` (`RecordLayer/TwoGroupsLimitingSpeed.lean`) take each
tick count from its own flow of a messenger and one clock. In `operationalSpacetime_from_sigma`
they are joined by `∧`. Here they are facts of one arena: the family's messenger, five resting
clocks and four moving clocks in one carrier with no term between them, ten pointers, one
energy (`oneDynamics`, the tower's all-coupled energy of `LF4/TowerAllCoupled.lean`), and the
record interface of `RecordLayer/TowerRecordDynamics.lean`.

* `MsgIdx`, `OneTail`, `OneIdx`, `oneH`, `oneGate`, `oneStrength`, `oneDynamics`,
  `oneReadout`, `oneStart`, `oneRay` — the arena, its ten observables and its prepared starts;
* ★ `one_pointer` — from a prepared start every pointer moves by `freeShift` of its observable
  along the carrier's uncoupled orbit;
* `one_shift_det`, `one_shift_rest1` … `one_shift_rest5`, `one_shift_mov1` … `one_shift_mov4` —
  each pointer's displacement is that for the messenger alone, or for the messenger and that
  pointer's clock alone (`IsSat.freeShift_pairObs`);
* `famDet_shift_confined`, `famDet_shift_aimed`, `famDet_shift_missed` — the detector
  pointer's displacement for a confined vector (the cone), for the family's messenger aimed at
  the detector and for the messenger sent along the second axis (the packet's estimates);
* ★★ `one_count_rest`, `one_count_mov` — **the tick count of the flow of the messenger and one
  clock alone is a recorded fact of the one arena**;
* ★★★ `torus_record_and_two_groups_one_flow` — **in one arena: no confined preparation is
  recorded at the detector before the cone's time; from the family's messenger a record
  arrives there in `[t₀, t₁]` and from the messenger sent along the second axis it does not;
  and in those same two runs both groups' clocks have tick counts that are recorded facts,
  giving the rate `2J` within `4/(11 k)` along the motion and `4/(23 k)` across it.**

## Exact scope

* **Prepared starts on the fibre where every pointer's profile vanishes.** Each statement is
  about the run from one prepared start: the product ray, every pointer at `(1/12, 0)`. On
  that fibre the pointers do not act back on the carrier, which is why a count of the one flow
  equals the count of the flow of two systems alone. The starts are a null set. From starts
  of non-zero volume the same statements are `torus_record_and_two_groups_open_starts` of
  `RecordLayer/TorusOneArenaOpenStarts.lean`.
* **No new estimate.** The counts are those of `torus_family_count` and
  `torus_family_moving_count`, carried over by equality of the pointers' angles at every time
  (`isTickCount_congr_proj`); the detector's bounds are those of `famCone_arenaObs_le`,
  `torus_family_aimed_obs_far` and `torus_family_missed_obs`.
* **The record's lower end for the family's messenger is the packet's estimate.** The family's
  messenger is not confined to the source box. Part 1 is the cone's statement, for every
  confined vector, in this arena; part 2 is for the family's messenger, whose weight at the
  detector is at most `1/(10⁶ k)` up to `6144 Q k − (1536/2225) Q`.
* **The clocks read two points of the messenger's path before the detector**, at the flow
  times near `5120 Q k` and `5760 Q k`; the detector is reached near `6144 Q k`. One resting
  clock is at the detector. No moving clock meets the messenger there: that start would be
  `9830.4 Q k` sites along the axis.
* **No timer.** The tower's energy has no term between pointers; the timer driven by the
  detector pointer is on the arena of `torus_confined_messenger_record`.
* **The other arenas of `operationalSpacetime_from_sigma` are not joined here**: the triangle
  of three clocks, the meeting of two clocks, the six triangles.
* **No term between the systems.** The nine clocks and the messenger interact only through
  the pointers. The reading windows are located in the flow time (UA-7), and the clocks' places
  and offsets are the fabric's.

References: `specs/BACKLOG.md` #447, #446, #298; `specs/operational-spacetime-architecture.md`
(N3, N4, N10; S6, S8); `specs/unified-record-spacetime-plan.md` (UA-4, UA-7, UA-8, UA-12,
UA-18, UD-382 to UD-386, UO-32); `RecordLayer/StarCarrier.lean` (`IsSat.freeShift_pairObs`,
`towerGatedRun_pointer_of_lift_eq_zero`, `isTickCount_congr_proj`,
`pointer_count_zero_of_le`, `pointer_count_one_of_mem`); `RecordLayer/TorusConeRecord.lean`
(`famCone_arenaObs_le`, `torus_family_aimed_obs_far`, `famConeWindow_rate`,
`torus_confined_messenger_record`); `RecordLayer/TorusRemoteRecordSpeed.lean`
(`torus_family_missed_obs`); `RecordLayer/UnifiedTorusRestFamily.lean` (`torus_family_count`,
`family_reading_le`); `RecordLayer/UnifiedTorusMovingFamily.lean`
(`torus_family_moving_count`, `family_mov_reading_le`);
`RecordLayer/TwoGroupsLimitingSpeed.lean` (`abs_div_sub_one_le`, `speed_error_le`,
`abs_div_sub_rate_le`); `RecordLayer/TowerRecordDynamics.lean` (`towerDynamics`,
`towerReadout`); `RecordLayer/DistinguishableArrival.lean` (`recordArrives_of_facts`);
`specs/future-work.md`.
-/

@[expose] public section

noncomputable section

open CSD.SigmaLayer
open CSD.CV CSD.LF4 CSD.LF2 Projectivization Matrix.UnitaryGroup MeasureTheory NormedSpace Set
open scoped Manifold ContDiff Matrix Matrix.Norms.L2Operator LinearAlgebra.Projectivization
open scoped Topology Kronecker RealInnerProductSpace

namespace CSD.RecordLayer

/-- Every non-empty finite type is relabelled by some `Fin (a + 1)`. -/
theorem exists_equiv_fin_succ (α : Type*) [Fintype α] [Nonempty α] :
    ∃ a : ℕ, Nonempty (α ≃ Fin (a + 1)) := by
  obtain ⟨a, ha⟩ := Nat.exists_eq_add_one_of_ne_zero (Fintype.card_ne_zero (α := α))
  exact ⟨a, ⟨Fintype.equivFinOfCardEq ha⟩⟩

/-! ### The carrier: a messenger, five resting clocks, four moving clocks -/

/-- The messenger's index. -/
abbrev MsgIdx (L : ℕ) : Type := (Fin 3 → ZMod L) × (Fin 2 × Fin 2)

/-- One moving clock and the one-level detector. -/
abbrev DevT1 (L : ℕ) : Type := ChartIdx L × Fin 1

/-- Two moving clocks and the detector. -/
abbrev DevT2 (L : ℕ) : Type := ChartIdx L × DevT1 L

/-- Three moving clocks and the detector. -/
abbrev DevT3 (L : ℕ) : Type := ChartIdx L × DevT2 L

/-- Four moving clocks and the detector. -/
abbrev DevT4 (L : ℕ) : Type := ChartIdx L × DevT3 L

/-- One resting clock in front of the moving clocks. -/
abbrev TickT1 (L : ℕ) : Type := Fin 2 × DevT4 L

/-- Two resting clocks in front of the moving clocks. -/
abbrev TickT2 (L : ℕ) : Type := Fin 2 × TickT1 L

/-- Three resting clocks in front of the moving clocks. -/
abbrev TickT3 (L : ℕ) : Type := Fin 2 × TickT2 L

/-- Four resting clocks in front of the moving clocks. -/
abbrev TickT4 (L : ℕ) : Type := Fin 2 × TickT3 L

/-- **The clocks' index**: five resting clocks, four moving clocks, the one-level detector. -/
abbrev OneTail (L : ℕ) : Type := Fin 2 × TickT4 L

/-- **The index of the one arena's carrier**: the messenger and the clocks. -/
abbrev OneIdx (L : ℕ) : Type := MsgIdx L × OneTail L

/-! Instances for the nested indices, one level at a time (the search is otherwise too deep). -/

instance (L : ℕ) : DecidableEq (DevT1 L) := inferInstance

instance (L : ℕ) [NeZero L] : Fintype (DevT1 L) := inferInstance

instance (L : ℕ) : DecidableEq (DevT2 L) := inferInstance

instance (L : ℕ) [NeZero L] : Fintype (DevT2 L) := inferInstance

instance (L : ℕ) : DecidableEq (DevT3 L) := inferInstance

instance (L : ℕ) [NeZero L] : Fintype (DevT3 L) := inferInstance

instance (L : ℕ) : DecidableEq (DevT4 L) := inferInstance

instance (L : ℕ) [NeZero L] : Fintype (DevT4 L) := inferInstance

instance (L : ℕ) : DecidableEq (TickT1 L) := inferInstance

instance (L : ℕ) [NeZero L] : Fintype (TickT1 L) := inferInstance

instance (L : ℕ) : DecidableEq (TickT2 L) := inferInstance

instance (L : ℕ) [NeZero L] : Fintype (TickT2 L) := inferInstance

instance (L : ℕ) : DecidableEq (TickT3 L) := inferInstance

instance (L : ℕ) [NeZero L] : Fintype (TickT3 L) := inferInstance

instance (L : ℕ) : DecidableEq (TickT4 L) := inferInstance

instance (L : ℕ) [NeZero L] : Fintype (TickT4 L) := inferInstance

instance (L : ℕ) : DecidableEq (OneTail L) := inferInstance

instance (L : ℕ) [NeZero L] : Fintype (OneTail L) := inferInstance

instance (L : ℕ) : DecidableEq (OneIdx L) := inferInstance

instance (L : ℕ) [NeZero L] : Fintype (OneIdx L) := inferInstance

section Carrier

variable (L : ℕ) [NeZero L] (Q k : ℕ)

/-- The messenger's matrix: the family's lattice Dirac carrier. -/
abbrev famMsgH : Matrix (MsgIdx L) (MsgIdx L) ℂ :=
  latticeDiracHam (L := L) (fun i : Fin 3 => pauli 0 ⊗ₖ pauli i)
    (pauli 2 ⊗ₖ (1 : Matrix (Fin 2) (Fin 2) ℂ)) 2 (famMu k)

omit [NeZero L] in
theorem famMsgH_isHermitian : (famMsgH L k).IsHermitian :=
  latticeDiracHam_isHermitian (L := L) cliffordThree 2 (famMu k)

/-- The matrix of one moving clock and the detector. -/
abbrev devH1 : Matrix (DevT1 L) (DevT1 L) ℂ :=
  compositeH (famClockH L Q k) (0 : Matrix (Fin 1) (Fin 1) ℂ)

/-- The matrix of two moving clocks and the detector. -/
abbrev devH2 : Matrix (DevT2 L) (DevT2 L) ℂ := compositeH (famClockH L Q k) (devH1 L Q k)

/-- The matrix of three moving clocks and the detector. -/
abbrev devH3 : Matrix (DevT3 L) (DevT3 L) ℂ := compositeH (famClockH L Q k) (devH2 L Q k)

/-- The matrix of four moving clocks and the detector. -/
abbrev devH4 : Matrix (DevT4 L) (DevT4 L) ℂ := compositeH (famClockH L Q k) (devH3 L Q k)

/-- One resting clock in front. -/
abbrev tickH1 : Matrix (TickT1 L) (TickT1 L) ℂ :=
  compositeH (tickClockH (50 / (Q : ℝ))) (devH4 L Q k)

/-- Two resting clocks in front. -/
abbrev tickH2 : Matrix (TickT2 L) (TickT2 L) ℂ :=
  compositeH (tickClockH (50 / (Q : ℝ))) (tickH1 L Q k)

/-- Three resting clocks in front. -/
abbrev tickH3 : Matrix (TickT3 L) (TickT3 L) ℂ :=
  compositeH (tickClockH (50 / (Q : ℝ))) (tickH2 L Q k)

/-- Four resting clocks in front. -/
abbrev tickH4 : Matrix (TickT4 L) (TickT4 L) ℂ :=
  compositeH (tickClockH (50 / (Q : ℝ))) (tickH3 L Q k)

/-- **The clocks' matrix**: the sum of the nine clocks' matrices, no term between them. -/
abbrev oneTailH : Matrix (OneTail L) (OneTail L) ℂ :=
  compositeH (tickClockH (50 / (Q : ℝ))) (tickH4 L Q k)

/-- **The carrier's matrix**: the messenger's plus the clocks', no term between them. -/
abbrev oneH : Matrix (OneIdx L) (OneIdx L) ℂ := compositeH (famMsgH L k) (oneTailH L Q k)

omit [NeZero L] in
theorem devH1_isHermitian : (devH1 L Q k).IsHermitian :=
  compositeH_isHermitian (famClockH_isHermitian L Q k) Matrix.isHermitian_zero

omit [NeZero L] in
theorem devH2_isHermitian : (devH2 L Q k).IsHermitian :=
  compositeH_isHermitian (famClockH_isHermitian L Q k) (devH1_isHermitian L Q k)

omit [NeZero L] in
theorem devH3_isHermitian : (devH3 L Q k).IsHermitian :=
  compositeH_isHermitian (famClockH_isHermitian L Q k) (devH2_isHermitian L Q k)

omit [NeZero L] in
theorem devH4_isHermitian : (devH4 L Q k).IsHermitian :=
  compositeH_isHermitian (famClockH_isHermitian L Q k) (devH3_isHermitian L Q k)

omit [NeZero L] in
theorem tickH1_isHermitian : (tickH1 L Q k).IsHermitian :=
  compositeH_isHermitian (tickClockH_isHermitian _) (devH4_isHermitian L Q k)

omit [NeZero L] in
theorem tickH2_isHermitian : (tickH2 L Q k).IsHermitian :=
  compositeH_isHermitian (tickClockH_isHermitian _) (tickH1_isHermitian L Q k)

omit [NeZero L] in
theorem tickH3_isHermitian : (tickH3 L Q k).IsHermitian :=
  compositeH_isHermitian (tickClockH_isHermitian _) (tickH2_isHermitian L Q k)

omit [NeZero L] in
theorem tickH4_isHermitian : (tickH4 L Q k).IsHermitian :=
  compositeH_isHermitian (tickClockH_isHermitian _) (tickH3_isHermitian L Q k)

omit [NeZero L] in
theorem oneTailH_isHermitian : (oneTailH L Q k).IsHermitian :=
  compositeH_isHermitian (tickClockH_isHermitian _) (tickH4_isHermitian L Q k)

omit [NeZero L] in
theorem oneH_isHermitian : (oneH L Q k).IsHermitian :=
  compositeH_isHermitian (famMsgH_isHermitian L k) (oneTailH_isHermitian L Q k)

/-- **A resting clock's gate**: "the messenger is not within `π/(20000 k)` on every axis of the
site `Q k · sv`" times the clock's `Y` (that of `torus_family_count`). -/
abbrev famRestGate (sv : Fin 3 → ℕ) : Matrix (MsgIdx L × Fin 2) (MsgIdx L × Fin 2) ℂ :=
  gateOp (Prod.fst : (Fin 3 → ZMod L) × (Fin 2 × Fin 2) → Fin 3 → ZMod L)
    (fun _ : Fin 2 => famSite L Q k sv)
    (fun k' k'' => ¬ torusNear L (fun _ => Real.pi / (20000 * k)) k' k'') tickClockY

/-- **A moving clock's gate**: "the messenger is not within `π/(20000 k)` on every axis of the
clock started at `Q k · cv`" times the clock's level swap (that of
`torus_family_moving_count`). -/
abbrev famMovGate (cv : Fin 3 → ℤ) : Matrix (MsgIdx L × ChartIdx L) (MsgIdx L × ChartIdx L) ℂ :=
  gateOp (Prod.fst : (Fin 3 → ZMod L) × (Fin 2 × Fin 2) → Fin 3 → ZMod L)
    (shiftedDeviceSiteD (S := Fin 2 × Fin 2) (famMovSite L Q k cv))
    (fun k' k'' => ¬ torusNear L (fun _ => Real.pi / (20000 * k)) k' k'')
    (levelSwap ((Fin 3 → ZMod L) × (Fin 2 × Fin 2)))

variable {L}

theorem famRestGate_isHermitian (sv : Fin 3 → ℕ) : (famRestGate L Q k sv).IsHermitian :=
  gateOp_isHermitian _ _ _ tickClockY_isHermitian (fun _ _ hij => absurd rfl hij)

theorem famMovGate_isHermitian (cv : Fin 3 → ℤ) : (famMovGate L Q k cv).IsHermitian :=
  gateOp_isHermitian _ _ _ (levelSwap_isHermitian _) (fun i j hij => by
    have h1 : i.1 ≠ j.1 := fun h => hij (by simp only [shiftedDeviceSiteD, h])
    simp [levelSwap, h1])

variable (L)

/-- **The ten observables of the one arena.** Pointer `0`: the detector's projector of the
messenger. Pointers `1` to `5`: the gates of the resting clocks at `Q k` times
`(20480, 0, 0)`, `(23040, 0, 0)`, `(24576, 0, 0)`, `(0, 20480, 0)`, `(0, 23040, 0)`. Pointers
`6` to `9`: the gates of the moving clocks started at `Q k` times `(8192, 0, 0)`,
`(9216, 0, 0)`, `(−12288, 20480, 0)`, `(−13824, 23040, 0)`. -/
def oneGate : ℕ → Matrix (OneIdx L) (OneIdx L) ℂ
  | 0 => famDetProj L Q k ⊗ₖ (1 : Matrix (OneTail L) (OneTail L) ℂ)
  | 1 => pairObs
      (starHead (MsgIdx L) (Fin 2) (TickT4 L))
      (famRestGate L Q k ![20480, 0, 0])
  | 2 => pairObs
      (starSkip (Fin 2)
        (starHead (MsgIdx L) (Fin 2) (TickT3 L)))
      (famRestGate L Q k ![23040, 0, 0])
  | 3 => pairObs
      (starSkip (Fin 2)
        (starSkip (Fin 2)
        (starHead (MsgIdx L) (Fin 2) (TickT2 L))))
      (famRestGate L Q k ![24576, 0, 0])
  | 4 => pairObs
      (starSkip (Fin 2)
        (starSkip (Fin 2)
        (starSkip (Fin 2)
        (starHead (MsgIdx L) (Fin 2) (TickT1 L)))))
      (famRestGate L Q k ![0, 20480, 0])
  | 5 => pairObs
      (starSkip (Fin 2)
        (starSkip (Fin 2)
        (starSkip (Fin 2)
        (starSkip (Fin 2)
        (starHead (MsgIdx L) (Fin 2) (DevT4 L))))))
      (famRestGate L Q k ![0, 23040, 0])
  | 6 => pairObs
      (starSkip (Fin 2)
        (starSkip (Fin 2)
        (starSkip (Fin 2)
        (starSkip (Fin 2)
        (starSkip (Fin 2)
        (starHead (MsgIdx L) (ChartIdx L) (DevT3 L)))))))
      (famMovGate L Q k ![8192, 0, 0])
  | 7 => pairObs
      (starSkip (Fin 2)
        (starSkip (Fin 2)
        (starSkip (Fin 2)
        (starSkip (Fin 2)
        (starSkip (Fin 2)
        (starSkip (ChartIdx L)
        (starHead (MsgIdx L) (ChartIdx L) (DevT2 L))))))))
      (famMovGate L Q k ![9216, 0, 0])
  | 8 => pairObs
      (starSkip (Fin 2)
        (starSkip (Fin 2)
        (starSkip (Fin 2)
        (starSkip (Fin 2)
        (starSkip (Fin 2)
        (starSkip (ChartIdx L)
        (starSkip (ChartIdx L)
        (starHead (MsgIdx L) (ChartIdx L) (DevT1 L)))))))))
      (famMovGate L Q k ![-12288, 20480, 0])
  | 9 => pairObs
      (starSkip (Fin 2)
        (starSkip (Fin 2)
        (starSkip (Fin 2)
        (starSkip (Fin 2)
        (starSkip (Fin 2)
        (starSkip (ChartIdx L)
        (starSkip (ChartIdx L)
        (starSkip (ChartIdx L)
        (starHead (MsgIdx L) (ChartIdx L) (Fin 1))))))))))
      (famMovGate L Q k ![-13824, 23040, 0])
  | _ => 0

/-- **The ten pointers' strengths**: the detector pointer's `575/(1152 Q)`, the resting
clocks' `50/(8 Q)`, the moving clocks' `16/(10 Q)`. -/
def oneStrength : ℕ → ℝ
  | 0 => 575 / (1152 * (Q : ℝ))
  | 1 | 2 | 3 | 4 | 5 => 50 / (8 * (Q : ℝ))
  | 6 | 7 | 8 | 9 => 16 / (10 * (Q : ℝ))
  | _ => 0

variable {L}

theorem oneGate_isHermitian : ∀ j, (oneGate L Q k j).IsHermitian
  | 0 => kronecker_isHermitian (famDetProj_isHermitian Q k) Matrix.isHermitian_one
  | 1 => pairObs_isHermitian _ (famRestGate_isHermitian Q k _)
  | 2 => pairObs_isHermitian _ (famRestGate_isHermitian Q k _)
  | 3 => pairObs_isHermitian _ (famRestGate_isHermitian Q k _)
  | 4 => pairObs_isHermitian _ (famRestGate_isHermitian Q k _)
  | 5 => pairObs_isHermitian _ (famRestGate_isHermitian Q k _)
  | 6 => pairObs_isHermitian _ (famMovGate_isHermitian Q k _)
  | 7 => pairObs_isHermitian _ (famMovGate_isHermitian Q k _)
  | 8 => pairObs_isHermitian _ (famMovGate_isHermitian Q k _)
  | 9 => pairObs_isHermitian _ (famMovGate_isHermitian Q k _)
  | _ + 10 => Matrix.isHermitian_zero

variable (L)

/-- **The dynamics of the one arena**: the carrier of the messenger and the nine clocks with
ten pointers, the flow of one energy. -/
abbrev oneDynamics {N : ℕ} (e : OneIdx L ≃ Fin (N + 1)) : ConstraintDynamics (Tower N 9) :=
  towerDynamics (Matrix.reindex e e (oneH L Q k))
    (fun j => Matrix.reindex e e (oneGate L Q k j))
    (f := fun j => scaledTrainF (oneStrength Q j))
    (fun j => scaledTrainF_periodic (oneStrength Q j))
    (fun j => contDiff_scaledTrainF (oneStrength Q j)) 9

/-- **The tick readout of the ten pointers.** -/
abbrev oneReadout {N : ℕ} (e : OneIdx L ≃ Fin (N + 1)) :
    TickReadout (oneDynamics L Q k e) (Fin 10) :=
  towerReadout (Matrix.reindex e e (oneH L Q k))
    (fun j => Matrix.reindex e e (oneGate L Q k j))
    (f := fun j => scaledTrainF (oneStrength Q j))
    (fun j => scaledTrainF_periodic (oneStrength Q j))
    (fun j => contDiff_scaledTrainF (oneStrength Q j)) 9

variable {L}

/-- **A prepared start**: the carrier's ray `P`, every pointer at `1/12` on the fibre `0`. -/
def oneStart {N : ℕ} (e : OneIdx L ≃ Fin (N + 1)) (P : GenArena (OneIdx L)) : Tower N 9 :=
  gatedStart N 9 (idxArenaEquiv e P)
    (fun _ => ((((1 / 12 : ℝ) : AddCircle (1 : ℝ))), (0 : AddCircle (1 : ℝ))))

variable {Q k}

/-- ★ **The pointers of the one arena from a prepared start.** Pointer `j` is at
`pshift (freeShift G_j (−c_j))` of `(1/12, 0)` along the carrier's uncoupled orbit. -/
theorem one_pointer {N : ℕ} (e : OneIdx L ≃ Fin (N + 1)) (P : GenArena (OneIdx L)) (t : ℝ)
    (j : Fin 10) :
    towerPointers N 9 ((oneDynamics L Q k e).flow t (oneStart e P)) j
      = pshift (freeShift (oneH_isHermitian L Q k) (oneGate L Q k j) (-(oneStrength Q j)) P t)
          ((((1 / 12 : ℝ) : AddCircle (1 : ℝ))), (0 : AddCircle (1 : ℝ))) := by
  have h : towerPointers N 9 ((oneDynamics L Q k e).flow t (oneStart e P)) j
      = pshift (freeShift (oneH_isHermitian L Q k) (oneGate L Q k j)
          ((scaledTrainF_periodic (oneStrength Q j)).deriv_periodic.lift
            (0 : AddCircle (1 : ℝ))) P t)
          ((((1 / 12 : ℝ) : AddCircle (1 : ℝ))), (0 : AddCircle (1 : ℝ))) :=
    towerGatedRun_pointer_of_lift_eq_zero e (oneH_isHermitian L Q k) (oneGate_isHermitian Q k)
      (fun j => scaledTrainF_periodic (oneStrength Q j))
      (fun j => contDiff_scaledTrainF (oneStrength Q j)) 9 P
      (fun _ => ((((1 / 12 : ℝ) : AddCircle (1 : ℝ))), (0 : AddCircle (1 : ℝ))))
      (fun j => scaledTrainF_lift_zero (oneStrength Q j)) t j
  rw [h, scaledTrainF_deriv_lift_zero]

end Carrier

/-! ### The prepared rays, and each pointer's displacement -/

section Rays

variable {L : ℕ} [NeZero L] {Q k : ℕ} (hk : 1 ≤ k) (hQ : 10 ^ 40 * k ^ 8 ≤ Q)
  (hL : L = 65536 * Q * k) (q : GenArena (Fin 1))

/-- A resting clock's ray. -/
abbrev tickRay : GenArena (Fin 2) := Projectivization.mk ℂ tickClockVec tickClockVec_ne_zero

/-- A moving clock's ray: the family's moving clock. -/
abbrev famDevRay : GenArena (ChartIdx L) :=
  Projectivization.mk ℂ _ (famMovDevice_ne_zero hk hQ hL)

/-- One moving clock and the detector. -/
abbrev devR1 : GenArena (DevT1 L) := prodRay (famDevRay hk hQ hL) q

/-- Two moving clocks and the detector. -/
abbrev devR2 : GenArena (DevT2 L) := prodRay (famDevRay hk hQ hL) (devR1 hk hQ hL q)

/-- Three moving clocks and the detector. -/
abbrev devR3 : GenArena (DevT3 L) := prodRay (famDevRay hk hQ hL) (devR2 hk hQ hL q)

/-- Four moving clocks and the detector. -/
abbrev devR4 : GenArena (DevT4 L) := prodRay (famDevRay hk hQ hL) (devR3 hk hQ hL q)

/-- One resting clock in front. -/
abbrev tickR1 : GenArena (TickT1 L) := prodRay tickRay (devR4 hk hQ hL q)

/-- Two resting clocks in front. -/
abbrev tickR2 : GenArena (TickT2 L) := prodRay tickRay (tickR1 hk hQ hL q)

/-- Three resting clocks in front. -/
abbrev tickR3 : GenArena (TickT3 L) := prodRay tickRay (tickR2 hk hQ hL q)

/-- Four resting clocks in front. -/
abbrev tickR4 : GenArena (TickT4 L) := prodRay tickRay (tickR3 hk hQ hL q)

/-- **The clocks' prepared ray**: every resting clock in `tickClockVec`, every moving clock the
family's moving clock. -/
abbrev oneTailRay : GenArena (OneTail L) := prodRay tickRay (tickR4 hk hQ hL q)

/-- **The carrier's prepared ray** with the messenger's ray `m`. -/
abbrev oneRay (m : GenArena (MsgIdx L)) : GenArena (OneIdx L) :=
  prodRay m (oneTailRay hk hQ hL q)

/-- The detector pointer's displacement in the one flow is that for the messenger alone. -/
theorem one_shift_det (m : GenArena (MsgIdx L)) (z t : ℝ) :
    freeShift (oneH_isHermitian L Q k) (oneGate L Q k 0) z (oneRay hk hQ hL q m) t
      = freeShift (famMsgH_isHermitian L k) (famDetProj L Q k) z m t :=
  freeShift_kronecker_one (famMsgH_isHermitian L k) (oneTailH_isHermitian L Q k)
    (famDetProj L Q k) z m (oneTailRay hk hQ hL q) t

/-- Resting clock `1`: its pointer's displacement in the one flow is that for the
messenger and that clock alone. -/
theorem one_shift_rest1 (m : GenArena (MsgIdx L)) (z t : ℝ) :
    freeShift (oneH_isHermitian L Q k) (oneGate L Q k 1) z (oneRay hk hQ hL q m) t
      = freeShift (compositeH_isHermitian (famMsgH_isHermitian L k)
            (tickClockH_isHermitian (50 / (Q : ℝ))))
          (famRestGate L Q k ![20480, 0, 0]) z (prodRay m tickRay) t :=
  IsSat.freeShift_pairObs
    ((isSat_head (M := MsgIdx L) (tickClockH_isHermitian (50 / (Q : ℝ)))
        (tickH4_isHermitian L Q k) tickRay (tickR4 hk hQ hL q)))
    (famMsgH_isHermitian L k) (famRestGate L Q k ![20480, 0, 0]) z m t

/-- Resting clock `2`: its pointer's displacement in the one flow is that for the
messenger and that clock alone. -/
theorem one_shift_rest2 (m : GenArena (MsgIdx L)) (z t : ℝ) :
    freeShift (oneH_isHermitian L Q k) (oneGate L Q k 2) z (oneRay hk hQ hL q m) t
      = freeShift (compositeH_isHermitian (famMsgH_isHermitian L k)
            (tickClockH_isHermitian (50 / (Q : ℝ))))
          (famRestGate L Q k ![23040, 0, 0]) z (prodRay m tickRay) t :=
  IsSat.freeShift_pairObs
    ((isSat_head (M := MsgIdx L) (tickClockH_isHermitian (50 / (Q : ℝ)))
        (tickH3_isHermitian L Q k) tickRay (tickR3 hk hQ hL q))
      |>.skip (tickClockH_isHermitian (50 / (Q : ℝ))) tickRay)
    (famMsgH_isHermitian L k) (famRestGate L Q k ![23040, 0, 0]) z m t

/-- Resting clock `3`: its pointer's displacement in the one flow is that for the
messenger and that clock alone. -/
theorem one_shift_rest3 (m : GenArena (MsgIdx L)) (z t : ℝ) :
    freeShift (oneH_isHermitian L Q k) (oneGate L Q k 3) z (oneRay hk hQ hL q m) t
      = freeShift (compositeH_isHermitian (famMsgH_isHermitian L k)
            (tickClockH_isHermitian (50 / (Q : ℝ))))
          (famRestGate L Q k ![24576, 0, 0]) z (prodRay m tickRay) t :=
  IsSat.freeShift_pairObs
    ((isSat_head (M := MsgIdx L) (tickClockH_isHermitian (50 / (Q : ℝ)))
        (tickH2_isHermitian L Q k) tickRay (tickR2 hk hQ hL q))
      |>.skip (tickClockH_isHermitian (50 / (Q : ℝ))) tickRay
      |>.skip (tickClockH_isHermitian (50 / (Q : ℝ))) tickRay)
    (famMsgH_isHermitian L k) (famRestGate L Q k ![24576, 0, 0]) z m t

/-- Resting clock `4`: its pointer's displacement in the one flow is that for the
messenger and that clock alone. -/
theorem one_shift_rest4 (m : GenArena (MsgIdx L)) (z t : ℝ) :
    freeShift (oneH_isHermitian L Q k) (oneGate L Q k 4) z (oneRay hk hQ hL q m) t
      = freeShift (compositeH_isHermitian (famMsgH_isHermitian L k)
            (tickClockH_isHermitian (50 / (Q : ℝ))))
          (famRestGate L Q k ![0, 20480, 0]) z (prodRay m tickRay) t :=
  IsSat.freeShift_pairObs
    ((isSat_head (M := MsgIdx L) (tickClockH_isHermitian (50 / (Q : ℝ)))
        (tickH1_isHermitian L Q k) tickRay (tickR1 hk hQ hL q))
      |>.skip (tickClockH_isHermitian (50 / (Q : ℝ))) tickRay
      |>.skip (tickClockH_isHermitian (50 / (Q : ℝ))) tickRay
      |>.skip (tickClockH_isHermitian (50 / (Q : ℝ))) tickRay)
    (famMsgH_isHermitian L k) (famRestGate L Q k ![0, 20480, 0]) z m t

/-- Resting clock `5`: its pointer's displacement in the one flow is that for the
messenger and that clock alone. -/
theorem one_shift_rest5 (m : GenArena (MsgIdx L)) (z t : ℝ) :
    freeShift (oneH_isHermitian L Q k) (oneGate L Q k 5) z (oneRay hk hQ hL q m) t
      = freeShift (compositeH_isHermitian (famMsgH_isHermitian L k)
            (tickClockH_isHermitian (50 / (Q : ℝ))))
          (famRestGate L Q k ![0, 23040, 0]) z (prodRay m tickRay) t :=
  IsSat.freeShift_pairObs
    ((isSat_head (M := MsgIdx L) (tickClockH_isHermitian (50 / (Q : ℝ)))
        (devH4_isHermitian L Q k) tickRay (devR4 hk hQ hL q))
      |>.skip (tickClockH_isHermitian (50 / (Q : ℝ))) tickRay
      |>.skip (tickClockH_isHermitian (50 / (Q : ℝ))) tickRay
      |>.skip (tickClockH_isHermitian (50 / (Q : ℝ))) tickRay
      |>.skip (tickClockH_isHermitian (50 / (Q : ℝ))) tickRay)
    (famMsgH_isHermitian L k) (famRestGate L Q k ![0, 23040, 0]) z m t

/-- Moving clock `1`: its pointer's displacement in the one flow is that for the
messenger and that clock alone. -/
theorem one_shift_mov1 (m : GenArena (MsgIdx L)) (z t : ℝ) :
    freeShift (oneH_isHermitian L Q k) (oneGate L Q k 6) z (oneRay hk hQ hL q m) t
      = freeShift (compositeH_isHermitian (famMsgH_isHermitian L k)
            (famClockH_isHermitian L Q k))
          (famMovGate L Q k ![8192, 0, 0]) z (prodRay m (famDevRay hk hQ hL)) t :=
  IsSat.freeShift_pairObs
    ((isSat_head (M := MsgIdx L) (famClockH_isHermitian L Q k)
        (devH3_isHermitian L Q k)
        (famDevRay hk hQ hL) (devR3 hk hQ hL q))
      |>.skip (tickClockH_isHermitian (50 / (Q : ℝ))) tickRay
      |>.skip (tickClockH_isHermitian (50 / (Q : ℝ))) tickRay
      |>.skip (tickClockH_isHermitian (50 / (Q : ℝ))) tickRay
      |>.skip (tickClockH_isHermitian (50 / (Q : ℝ))) tickRay
      |>.skip (tickClockH_isHermitian (50 / (Q : ℝ))) tickRay)
    (famMsgH_isHermitian L k) (famMovGate L Q k ![8192, 0, 0]) z m t

/-- Moving clock `2`: its pointer's displacement in the one flow is that for the
messenger and that clock alone. -/
theorem one_shift_mov2 (m : GenArena (MsgIdx L)) (z t : ℝ) :
    freeShift (oneH_isHermitian L Q k) (oneGate L Q k 7) z (oneRay hk hQ hL q m) t
      = freeShift (compositeH_isHermitian (famMsgH_isHermitian L k)
            (famClockH_isHermitian L Q k))
          (famMovGate L Q k ![9216, 0, 0]) z (prodRay m (famDevRay hk hQ hL)) t :=
  IsSat.freeShift_pairObs
    ((isSat_head (M := MsgIdx L) (famClockH_isHermitian L Q k)
        (devH2_isHermitian L Q k)
        (famDevRay hk hQ hL) (devR2 hk hQ hL q))
      |>.skip (famClockH_isHermitian L Q k) (famDevRay hk hQ hL)
      |>.skip (tickClockH_isHermitian (50 / (Q : ℝ))) tickRay
      |>.skip (tickClockH_isHermitian (50 / (Q : ℝ))) tickRay
      |>.skip (tickClockH_isHermitian (50 / (Q : ℝ))) tickRay
      |>.skip (tickClockH_isHermitian (50 / (Q : ℝ))) tickRay
      |>.skip (tickClockH_isHermitian (50 / (Q : ℝ))) tickRay)
    (famMsgH_isHermitian L k) (famMovGate L Q k ![9216, 0, 0]) z m t

/-- Moving clock `3`: its pointer's displacement in the one flow is that for the
messenger and that clock alone. -/
theorem one_shift_mov3 (m : GenArena (MsgIdx L)) (z t : ℝ) :
    freeShift (oneH_isHermitian L Q k) (oneGate L Q k 8) z (oneRay hk hQ hL q m) t
      = freeShift (compositeH_isHermitian (famMsgH_isHermitian L k)
            (famClockH_isHermitian L Q k))
          (famMovGate L Q k ![-12288, 20480, 0]) z (prodRay m (famDevRay hk hQ hL)) t :=
  IsSat.freeShift_pairObs
    ((isSat_head (M := MsgIdx L) (famClockH_isHermitian L Q k)
        (devH1_isHermitian L Q k)
        (famDevRay hk hQ hL) (devR1 hk hQ hL q))
      |>.skip (famClockH_isHermitian L Q k) (famDevRay hk hQ hL)
      |>.skip (famClockH_isHermitian L Q k) (famDevRay hk hQ hL)
      |>.skip (tickClockH_isHermitian (50 / (Q : ℝ))) tickRay
      |>.skip (tickClockH_isHermitian (50 / (Q : ℝ))) tickRay
      |>.skip (tickClockH_isHermitian (50 / (Q : ℝ))) tickRay
      |>.skip (tickClockH_isHermitian (50 / (Q : ℝ))) tickRay
      |>.skip (tickClockH_isHermitian (50 / (Q : ℝ))) tickRay)
    (famMsgH_isHermitian L k) (famMovGate L Q k ![-12288, 20480, 0]) z m t

/-- Moving clock `4`: its pointer's displacement in the one flow is that for the
messenger and that clock alone. -/
theorem one_shift_mov4 (m : GenArena (MsgIdx L)) (z t : ℝ) :
    freeShift (oneH_isHermitian L Q k) (oneGate L Q k 9) z (oneRay hk hQ hL q m) t
      = freeShift (compositeH_isHermitian (famMsgH_isHermitian L k)
            (famClockH_isHermitian L Q k))
          (famMovGate L Q k ![-13824, 23040, 0]) z (prodRay m (famDevRay hk hQ hL)) t :=
  IsSat.freeShift_pairObs
    ((isSat_head (M := MsgIdx L) (famClockH_isHermitian L Q k)
        (Matrix.isHermitian_zero : (0 : Matrix (Fin 1) (Fin 1) ℂ).IsHermitian)
        (famDevRay hk hQ hL) q)
      |>.skip (famClockH_isHermitian L Q k) (famDevRay hk hQ hL)
      |>.skip (famClockH_isHermitian L Q k) (famDevRay hk hQ hL)
      |>.skip (famClockH_isHermitian L Q k) (famDevRay hk hQ hL)
      |>.skip (tickClockH_isHermitian (50 / (Q : ℝ))) tickRay
      |>.skip (tickClockH_isHermitian (50 / (Q : ℝ))) tickRay
      |>.skip (tickClockH_isHermitian (50 / (Q : ℝ))) tickRay
      |>.skip (tickClockH_isHermitian (50 / (Q : ℝ))) tickRay
      |>.skip (tickClockH_isHermitian (50 / (Q : ℝ))) tickRay)
    (famMsgH_isHermitian L k) (famMovGate L Q k ![-13824, 23040, 0]) z m t

end Rays

/-! ### The detector pointer's displacement -/

section Det

variable {L : ℕ} [NeZero L]

/-- The detector pointer's displacement is `2 g` times the accumulated expectation of the
detector's projector along the messenger's orbit, `g = 575/(1152 Q)`. -/
theorem famDet_freeShift (Q k : ℕ) (p : GenArena (MsgIdx L)) (u : ℝ) :
    freeShift (famMsgH_isHermitian L k) (famDetProj L Q k) (-(575 / (1152 * (Q : ℝ)))) p u
      = 2 * (575 / (1152 * (Q : ℝ))) * ∫ s in (0 : ℝ)..u, arenaObs (famDetProj L Q k)
          (arenaKick (idxFreeU (famMsgH_isHermitian L k) s) p) := by
  rw [freeShift]
  ring

/-- **A confined preparation hardly moves the detector pointer before the cone's time.** For
every vector inside the source box and `u ≤ (6144 Q k − Q)(1 − 1/(1000 k))` the displacement
is at most `1/100`, by `famCone_arenaObs_le`. -/
theorem famDet_shift_confined {Q k : ℕ} (hk : 1 ≤ k) (hQ : 10 ^ 40 * k ^ 8 ≤ Q)
    (hL : L = 65536 * Q * k) {v : EuclideanSpace ℂ (MsgIdx L)} (hv : v ≠ 0)
    (hPv : Matrix.toEuclideanLin (famSrcProj L k) v = v) {u : ℝ} (h0 : 0 ≤ u)
    (h1 : u ≤ (6144 * (Q : ℝ) * k - Q) * (1 - 1 / (1000 * k))) :
    freeShift (famMsgH_isHermitian L k) (famDetProj L Q k) (-(575 / (1152 * (Q : ℝ))))
      (Projectivization.mk ℂ v hv) u ≤ 1 / 100 := by
  have hk1 : (1 : ℝ) ≤ k := by exact_mod_cast hk
  have hk0 : (0 : ℝ) < k := by linarith
  have hQr : (10 : ℝ) ^ 40 * (k : ℝ) ^ 8 ≤ Q := by exact_mod_cast hQ
  have hk28 : (k : ℝ) ^ 2 ≤ (k : ℝ) ^ 8 := pow_le_pow_right₀ hk1 (by norm_num)
  have hk2 : (1 : ℝ) ≤ (k : ℝ) ^ 2 := one_le_pow₀ hk1
  have hQ0 : (0 : ℝ) < Q := lt_of_lt_of_le (by positivity) hQr
  have hQle : (Q : ℝ) ≤ Q * k := by nlinarith
  have hl0 : (0 : ℝ) < 1 / (1000 * (k : ℝ)) := by positivity
  have hTAle : ((6144 * (Q : ℝ) * k - Q) * (1 - 1 / (1000 * k))) ≤ 6144 * (Q : ℝ) * k - Q := by
    have h6 : (0 : ℝ) ≤ 6144 * (Q : ℝ) * k - Q := by nlinarith
    nlinarith [mul_nonneg h6 hl0.le]
  have ec : 2 * (575 / (1152 * (Q : ℝ))) * (1000 * (k : ℝ) / Q * (6144 * (Q : ℝ) * k))
      = 18400000 / 3 * (k : ℝ) ^ 2 / Q := by
    field_simp
    ring
  have ec1 : 18400000 / 3 * (k : ℝ) ^ 2 / Q ≤ 1 / 100 := by
    rw [div_le_iff₀ hQ0]
    nlinarith
  rw [famDet_freeShift]
  have h := integral_le_of_small
    (continuous_arenaObs_idxFreeU (famMsgH_isHermitian L k) (famDetProj L Q k)
      (Projectivization.mk ℂ v hv)) h0 fun s hs0 hs1 =>
    famCone_arenaObs_le hk hQ hL hs0 (hs1.trans h1) hv hPv
  have hm0 : (0 : ℝ) ≤ 1000 * (k : ℝ) / Q := by positivity
  have h2 : 1000 * (k : ℝ) / Q * u ≤ 1000 * (k : ℝ) / Q * (6144 * (Q : ℝ) * k) :=
    mul_le_mul_of_nonneg_left (by linarith) hm0
  have h3 := mul_le_mul_of_nonneg_left (h.trans h2)
    (by positivity : (0 : ℝ) ≤ 2 * (575 / (1152 * (Q : ℝ))))
  rw [ec] at h3
  linarith

set_option maxHeartbeats 1600000 in
/-- **The family's messenger at the detector pointer.** With `T = 6144 Q k`: the displacement
is at most `1/100` up to `T − (1536/2225) Q`, at least `13/50` from `T + (384/2875) Q`, and at
most `9/10` up to `T + (384/2875) Q + (192/14375) Q`. The packet's estimate
(`torus_family_aimed_obs_far`), not the cone. -/
theorem famDet_shift_aimed {Q k : ℕ} (hk : 1 ≤ k) (hQ : 10 ^ 40 * k ^ 8 ≤ Q)
    (hL : L = 65536 * Q * k) :
    (∀ u, 0 ≤ u → u ≤ 6144 * (Q : ℝ) * k - 1536 / 2225 * Q →
        freeShift (famMsgH_isHermitian L k) (famDetProj L Q k) (-(575 / (1152 * (Q : ℝ))))
          (Projectivization.mk ℂ (famVec L Q k 0) (famVec_ne_zero hk hQ hL 0)) u ≤ 1 / 100)
      ∧ (∀ u, 6144 * (Q : ℝ) * k + 384 / 2875 * Q ≤ u →
        13 / 50 ≤ freeShift (famMsgH_isHermitian L k) (famDetProj L Q k)
          (-(575 / (1152 * (Q : ℝ))))
          (Projectivization.mk ℂ (famVec L Q k 0) (famVec_ne_zero hk hQ hL 0)) u)
      ∧ ∀ u, 6144 * (Q : ℝ) * k - 1536 / 2225 * Q ≤ u →
        u ≤ 6144 * (Q : ℝ) * k + 384 / 2875 * Q + 192 / 14375 * Q →
        freeShift (famMsgH_isHermitian L k) (famDetProj L Q k) (-(575 / (1152 * (Q : ℝ))))
          (Projectivization.mk ℂ (famVec L Q k 0) (famVec_ne_zero hk hQ hL 0)) u ≤ 9 / 10 := by
  have hk1 : (1 : ℝ) ≤ k := by exact_mod_cast hk
  have hk0 : (0 : ℝ) < k := by linarith
  have hQr : (10 : ℝ) ^ 40 * (k : ℝ) ^ 8 ≤ Q := by exact_mod_cast hQ
  have hQ0 : (0 : ℝ) < Q := lt_of_lt_of_le (by positivity) hQr
  have hQle : (Q : ℝ) ≤ Q * k := by nlinarith
  have hAm := famMsgH_isHermitian L k
  have hD := famDetProj_isHermitian (L := L) Q k
  have hDD := famDetProj_mul_self (L := L) Q k
  have hTP0 : 0 ≤ (6144 * (Q : ℝ) * k - 1536 / 2225 * Q) := by nlinarith
  have hTPB : (6144 * (Q : ℝ) * k - 1536 / 2225 * Q) ≤ (6144 * (Q : ℝ) * k - 384 / 2875 * Q) := by
    nlinarith
  have hTBC : (6144 * (Q : ℝ) * k - 384 / 2875 * Q) ≤ (6144 * (Q : ℝ) * k + 384 / 2875 * Q) := by
    nlinarith
  have cF : Continuous fun s : ℝ => arenaObs (famDetProj L Q k) (arenaKick (idxFreeU hAm s)
      (Projectivization.mk ℂ (famVec L Q k 0) (famVec_ne_zero hk hQ hL 0))) :=
    continuous_arenaObs_idxFreeU hAm (famDetProj L Q k) _
  have F0 : ∀ x : GenArena (MsgIdx L), 0 ≤ arenaObs (famDetProj L Q k) x := fun x =>
    arenaObs_proj_nonneg hD hDD x
  have F1 : ∀ x : GenArena (MsgIdx L), arenaObs (famDetProj L Q k) x ≤ 1 := fun x =>
    (le_abs_self _).trans ((abs_arenaObs_le_norm _ x).trans (norm_famDetProj_le Q k))
  obtain ⟨hlo, hhi⟩ := torus_family_aimed_obs_far (τ := 6144) hk hQ hL 0
    (![24576, 0, 0] : Fin 3 → ℕ) (fun l => by fin_cases l <;> decide) le_rfl 0 (by decide)
    (Matrix.isHermitian_zero : (0 : Matrix (Fin 2) (Fin 2) ℂ).IsHermitian)
    (Projectivization.mk ℂ tickClockVec tickClockVec_ne_zero)
  simp only [Nat.cast_ofNat, arenaObs_famGate_prodRay] at hlo hhi
  have eD : 6144 * (Q : ℝ) * k / (8900 * k) = 1536 / 2225 * Q := by
    field_simp
    ring
  have eW : 6144 * (Q : ℝ) * k / (46000 * k) = 384 / 2875 * Q := by
    field_simp
    ring
  rw [eD] at hlo
  rw [eW] at hhi
  have hε1 : 1 / (10 ^ 6 * (k : ℝ)) ≤ 1 / 10 ^ 6 :=
    div_le_div_of_nonneg_left (by norm_num) (by norm_num) (by nlinarith)
  have hlo1 : ∀ s, 0 ≤ s → s ≤ 6144 * (Q : ℝ) * k - 1536 / 2225 * Q →
      arenaObs (famDetProj L Q k) (arenaKick (idxFreeU hAm s)
        (Projectivization.mk ℂ (famVec L Q k 0) (famVec_ne_zero hk hQ hL 0)))
        ≤ 1 / (10 ^ 6 * (k : ℝ)) := fun s h0 h1 => hlo s h0 h1
  have hlo5 : ∀ s, 0 ≤ s → s ≤ 6144 * (Q : ℝ) * k - 1536 / 2225 * Q →
      arenaObs (famDetProj L Q k) (arenaKick (idxFreeU hAm s)
        (Projectivization.mk ℂ (famVec L Q k 0) (famVec_ne_zero hk hQ hL 0)))
        ≤ 5 / (10 ^ 6 * (k : ℝ)) := fun s h0 h1 =>
    (hlo1 s h0 h1).trans (div_le_div_of_nonneg_right (by norm_num) (by positivity))
  have hhi1 : ∀ s, 6144 * (Q : ℝ) * k - 384 / 2875 * Q ≤ s →
      s ≤ 6144 * (Q : ℝ) * k + 384 / 2875 * Q →
      99 / 100 ≤ arenaObs (famDetProj L Q k) (arenaKick (idxFreeU hAm s)
        (Projectivization.mk ℂ (famVec L Q k 0) (famVec_ne_zero hk hQ hL 0))) :=
    fun s h0 h1 => le_trans (by linarith) (hhi s h0 h1)
  refine ⟨fun u h0 h1 => ?_, fun u h1 => ?_, fun u h0 h1 => ?_⟩
  · rw [famDet_freeShift]
    have h := integral_le_of_small cF h0 fun s hs0 hs1 => hlo1 s hs0 (hs1.trans h1)
    have e2 : 2 * (575 / (1152 * (Q : ℝ))) * (1 / (10 ^ 6 * (k : ℝ)) * (7000 * (Q : ℝ) * k))
        = 2 * 575 * 7000 / (1152 * 10 ^ 6) := by
      field_simp
    have h2 : 1 / (10 ^ 6 * (k : ℝ)) * u ≤ 1 / (10 ^ 6 * (k : ℝ)) * (7000 * (Q : ℝ) * k) :=
      mul_le_mul_of_nonneg_left (by nlinarith) (by positivity)
    have h3 := mul_le_mul_of_nonneg_left (h.trans h2)
      (by positivity : (0 : ℝ) ≤ 2 * (575 / (1152 * (Q : ℝ))))
    rw [e2] at h3
    have e3 : (2 * 575 * 7000 / (1152 * 10 ^ 6) : ℝ) ≤ 1 / 100 := by norm_num
    linarith
  · rw [famDet_freeShift]
    have h := le_integral_of_large cF (fun s => F0 _) (hTP0.trans hTPB) hTBC h1 hhi1
    have e : 2 * (575 / (1152 * (Q : ℝ))) * (99 / 100 * ((6144 * (Q : ℝ) * k + 384 / 2875 * Q)
        - (6144 * (Q : ℝ) * k - 384 / 2875 * Q))) = 4 / 15 * (99 / 100) := by
      field_simp
      ring
    have h4 := mul_le_mul_of_nonneg_left h
      (by positivity : (0 : ℝ) ≤ 2 * (575 / (1152 * (Q : ℝ))))
    rw [e] at h4
    linarith
  · rw [famDet_freeShift]
    have h := integral_le_of_small_then_one cF (fun s => F1 _) hTP0 h0 hlo5
    have e2 : 2 * (575 / (1152 * (Q : ℝ))) * (5 / (10 ^ 6 * (k : ℝ)) * (6144 * (Q : ℝ) * k))
        = 2 * 575 * 5 * 6144 / (1152 * 10 ^ 6) := by
      field_simp
    have h2 : 5 / (10 ^ 6 * (k : ℝ)) * (6144 * (Q : ℝ) * k - 1536 / 2225 * Q)
        ≤ 5 / (10 ^ 6 * (k : ℝ)) * (6144 * (Q : ℝ) * k) :=
      mul_le_mul_of_nonneg_left (by nlinarith) (by positivity)
    have e : 2 * (575 / (1152 * (Q : ℝ))) * ((6144 * (Q : ℝ) * k + 384 / 2875 * Q
        + 192 / 14375 * Q) - (6144 * (Q : ℝ) * k - 1536 / 2225 * Q))
        = 1150 / 1152 * (1071168 / 1279375) := by
      field_simp
      ring
    have h5 : 2 * (575 / (1152 * (Q : ℝ))) * (u - (6144 * (Q : ℝ) * k - 1536 / 2225 * Q))
        ≤ 2 * (575 / (1152 * (Q : ℝ))) * ((6144 * (Q : ℝ) * k + 384 / 2875 * Q
          + 192 / 14375 * Q) - (6144 * (Q : ℝ) * k - 1536 / 2225 * Q)) :=
      mul_le_mul_of_nonneg_left (by linarith) (by positivity)
    have h6 := mul_le_mul_of_nonneg_left h
      (by positivity : (0 : ℝ) ≤ 2 * (575 / (1152 * (Q : ℝ))))
    have h7 := mul_le_mul_of_nonneg_left h2
      (by positivity : (0 : ℝ) ≤ 2 * (575 / (1152 * (Q : ℝ))))
    rw [e] at h5
    rw [e2] at h7
    nlinarith

/-- **The messenger sent along the second axis hardly moves the detector pointer**: at most
`1/100` up to `7000 Q k` (`torus_family_missed_obs`). -/
theorem famDet_shift_missed {Q k : ℕ} (hk : 1 ≤ k) (hQ : 10 ^ 40 * k ^ 8 ≤ Q)
    (hL : L = 65536 * Q * k) {u : ℝ} (h0 : 0 ≤ u) (h1 : u ≤ 7000 * (Q : ℝ) * k) :
    freeShift (famMsgH_isHermitian L k) (famDetProj L Q k) (-(575 / (1152 * (Q : ℝ))))
      (Projectivization.mk ℂ (famVec L Q k 1) (famVec_ne_zero hk hQ hL 1)) u ≤ 1 / 100 := by
  have hk1 : (1 : ℝ) ≤ k := by exact_mod_cast hk
  have hk0 : (0 : ℝ) < k := by linarith
  have hQr : (10 : ℝ) ^ 40 * (k : ℝ) ^ 8 ≤ Q := by exact_mod_cast hQ
  have hQ0 : (0 : ℝ) < Q := lt_of_lt_of_le (by positivity) hQr
  have hAm := famMsgH_isHermitian L k
  have hmiss := torus_family_missed_obs (τ := 6144) hk hQ hL 0 1
    (![24576, 0, 0] : Fin 3 → ℕ) (fun l => by fin_cases l <;> decide) le_rfl 0 (by decide)
    (by decide) (Matrix.isHermitian_zero : (0 : Matrix (Fin 2) (Fin 2) ℂ).IsHermitian)
    (Projectivization.mk ℂ tickClockVec tickClockVec_ne_zero)
  simp only [arenaObs_famGate_prodRay] at hmiss
  rw [famDet_freeShift]
  have h : ∫ s in (0 : ℝ)..u, arenaObs (famDetProj L Q k)
        (arenaKick (idxFreeU hAm s)
          (Projectivization.mk ℂ (famVec L Q k 1) (famVec_ne_zero hk hQ hL 1)))
      ≤ 1 / (10 ^ 6 * (k : ℝ)) * u :=
    integral_le_of_small (continuous_arenaObs_idxFreeU hAm (famDetProj L Q k) _) h0
      fun s hs0 hs1 => hmiss s hs0 (hs1.trans h1)
  have e2 : 2 * (575 / (1152 * (Q : ℝ))) * (1 / (10 ^ 6 * (k : ℝ)) * (7000 * (Q : ℝ) * k))
      = 2 * 575 * 7000 / (1152 * 10 ^ 6) := by
    field_simp
  have h2 : 1 / (10 ^ 6 * (k : ℝ)) * u ≤ 1 / (10 ^ 6 * (k : ℝ)) * (7000 * (Q : ℝ) * k) :=
    mul_le_mul_of_nonneg_left h1 (by positivity)
  have h3 := mul_le_mul_of_nonneg_left (h.trans h2)
    (by positivity : (0 : ℝ) ≤ 2 * (575 / (1152 * (Q : ℝ))))
  rw [e2] at h3
  have e3 : (2 * 575 * 7000 / (1152 * 10 ^ 6) : ℝ) ≤ 1 / 100 := by norm_num
  linarith

end Det

/-! ### Counts in the one flow -/

section Counts

variable {L : ℕ} [NeZero L] {Q k : ℕ} (hk : 1 ≤ k) (hQ : 10 ^ 40 * k ^ 8 ≤ Q)
  (hL : L = 65536 * Q * k) {N : ℕ} (e : OneIdx L ≃ Fin (N + 1)) (q : GenArena (Fin 1))

/-- The detector pointer in the one flow, from a prepared start with the messenger's ray `m`. -/
theorem one_det_pointer (m : GenArena (MsgIdx L)) (t : ℝ) :
    towerPointers N 9 ((oneDynamics L Q k e).flow t (oneStart e (oneRay hk hQ hL q m)))
        (0 : Fin 10)
      = pshift (freeShift (famMsgH_isHermitian L k) (famDetProj L Q k)
          (-(575 / (1152 * (Q : ℝ)))) m t)
          ((((1 / 12 : ℝ) : AddCircle (1 : ℝ))), (0 : AddCircle (1 : ℝ))) := by
  rw [one_pointer]
  exact congrArg (fun x => pshift x _) (one_shift_det hk hQ hL q m _ t)

/-- **The detector pointer has counted `0`** at `T` when its displacement there is at most
`1/4`: a recorded fact of the one arena. -/
theorem one_det_count_zero (m : GenArena (MsgIdx L)) {T : ℝ} (hT : 0 ≤ T)
    (h : freeShift (famMsgH_isHermitian L k) (famDetProj L Q k) (-(575 / (1152 * (Q : ℝ)))) m T
      ≤ 1 / 4) :
    oneStart e (oneRay hk hQ hL q m)
      ∈ (oneReadout L Q k e).semantics.event (TickReadout.startFact (0 : Fin 10) T 0) := by
  rw [TickReadout.mem_event_startFact]
  exact pointer_count_zero_of_le
    (π := fun z : Tower N 9 => towerPointers N 9 z (0 : Fin 10)) hT
    (continuous_freeShift (famMsgH_isHermitian L k) _ _ m).continuousOn
    (fun a _ b _ hab => freeShift_mono_of_nonneg (famMsgH_isHermitian L k) _
      (fun x => arenaObs_proj_nonneg (famDetProj_isHermitian Q k) (famDetProj_mul_self Q k) x)
      (by
        have : (0 : ℝ) ≤ 575 / (1152 * (Q : ℝ)) := by positivity
        linarith) m hab)
    (freeShift_zero _ _ _ _) (fun t _ _ => one_det_pointer hk hQ hL e q m t) h

/-- **The detector pointer has counted `1`** at `T` when its displacement there is in
`(1/4, 5/4]`: a recorded fact of the one arena. -/
theorem one_det_count_one (m : GenArena (MsgIdx L)) {T : ℝ} (hT : 0 ≤ T)
    (h1 : 1 / 4 < freeShift (famMsgH_isHermitian L k) (famDetProj L Q k)
      (-(575 / (1152 * (Q : ℝ)))) m T)
    (h2 : freeShift (famMsgH_isHermitian L k) (famDetProj L Q k) (-(575 / (1152 * (Q : ℝ)))) m T
      ≤ 5 / 4) :
    oneStart e (oneRay hk hQ hL q m)
      ∈ (oneReadout L Q k e).semantics.event (TickReadout.startFact (0 : Fin 10) T 1) := by
  rw [TickReadout.mem_event_startFact]
  exact pointer_count_one_of_mem
    (π := fun z : Tower N 9 => towerPointers N 9 z (0 : Fin 10)) hT
    (continuous_freeShift (famMsgH_isHermitian L k) _ _ m).continuousOn
    (fun a _ b _ hab => freeShift_mono_of_nonneg (famMsgH_isHermitian L k) _
      (fun x => arenaObs_proj_nonneg (famDetProj_isHermitian Q k) (famDetProj_mul_self Q k) x)
      (by
        have : (0 : ℝ) ≤ 575 / (1152 * (Q : ℝ)) := by positivity
        linarith) m hab)
    (freeShift_zero _ _ _ _) (fun t _ _ => one_det_pointer hk hQ hL e q m t) h1 h2

/-- ★★ **A resting clock's count is carried into the one flow.** If pointer `j` of the one
arena is the gate of the resting clock at `Q k · sv`, the tick count of the flow of the
messenger and that clock alone (the flow of `torus_family_count`) is a recorded fact of the
one arena, from the prepared start with the same messenger. -/
theorem one_count_rest {a : ℕ} (e₁ : MsgIdx L ≃ Fin (a + 1)) (j : Fin 10) (sv : Fin 3 → ℕ)
    (hsh : ∀ (m : GenArena (MsgIdx L)) (z t : ℝ),
      freeShift (oneH_isHermitian L Q k) (oneGate L Q k j) z (oneRay hk hQ hL q m) t
        = freeShift (compositeH_isHermitian (famMsgH_isHermitian L k)
            (tickClockH_isHermitian (50 / (Q : ℝ))))
          (famRestGate L Q k sv) z (prodRay m tickRay) t)
    (hc : oneStrength Q j = 50 / (8 * (Q : ℝ))) (m : GenArena (MsgIdx L)) {T : ℝ} {n : ℕ}
    (h : IsTickCount {x : EchoSigma (a * (1 + 1) + 1) | x.2 ∈ readyArc 2}
      {x : EchoSigma (a * (1 + 1) + 1) | x.2 ∈ displayArc}
      (fun s => coincFlow e₁ (Equiv.refl (Fin 2)) (famMsgH L k) (tickClockH (50 / (Q : ℝ))) 0
        (famRestGate L Q k sv) trainF_periodic (scaledTrainF_periodic (50 / (8 * (Q : ℝ))))
        contDiff_trainF (contDiff_scaledTrainF (50 / (8 * (Q : ℝ)))) s
        ((idxArenaEquiv (prodIdx e₁ (Equiv.refl (Fin 2))) (prodRay m tickRay), arrivalFibre),
          ((((1 / 12 : ℝ) : CircleFibre)), (0 : AddCircle (1 : ℝ))))) T n) :
    oneStart e (oneRay hk hQ hL q m)
      ∈ (oneReadout L Q k e).semantics.event (TickReadout.startFact j T n) := by
  rw [TickReadout.mem_event_startFact]
  refine (isTickCount_congr_proj (π₁ := Prod.snd)
    (π₂ := fun z : Tower N 9 => towerPointers N 9 z j) (fun s => ?_) T n).1 h
  rw [coincFlow_snd_scaled e₁ (Equiv.refl (Fin 2)) (famMsgH_isHermitian L k)
    (tickClockH_isHermitian (50 / (Q : ℝ))) (famRestGate_isHermitian Q k sv)]
  show _ = towerPointers N 9 ((oneDynamics L Q k e).flow s (oneStart e (oneRay hk hQ hL q m))) j
  rw [one_pointer, hsh, hc]

/-- ★★ **A moving clock's count is carried into the one flow.** If pointer `j` of the one
arena is the gate of the moving clock started at `Q k · cv`, the tick count of the flow of the
messenger and that clock alone (the flow of `torus_family_moving_count`) is a recorded fact of
the one arena, from the prepared start with the same messenger. -/
theorem one_count_mov {a b : ℕ} (e₁ : MsgIdx L ≃ Fin (a + 1)) (e₂ : ChartIdx L ≃ Fin (b + 1))
    (j : Fin 10) (cv : Fin 3 → ℤ)
    (hsh : ∀ (m : GenArena (MsgIdx L)) (z t : ℝ),
      freeShift (oneH_isHermitian L Q k) (oneGate L Q k j) z (oneRay hk hQ hL q m) t
        = freeShift (compositeH_isHermitian (famMsgH_isHermitian L k)
            (famClockH_isHermitian L Q k))
          (famMovGate L Q k cv) z (prodRay m (famDevRay hk hQ hL)) t)
    (hc : oneStrength Q j = 16 / (10 * (Q : ℝ))) (m : GenArena (MsgIdx L)) {T : ℝ} {n : ℕ}
    (h : IsTickCount {x : EchoSigma (a * (b + 1) + b) | x.2 ∈ readyArc 2}
      {x : EchoSigma (a * (b + 1) + b) | x.2 ∈ displayArc}
      (fun s => coincFlow e₁ e₂ (famMsgH L k) (famClockH L Q k) 0
        (famMovGate L Q k cv) trainF_periodic (scaledTrainF_periodic (16 / (10 * (Q : ℝ))))
        contDiff_trainF (contDiff_scaledTrainF (16 / (10 * (Q : ℝ)))) s
        ((idxArenaEquiv (prodIdx e₁ e₂) (prodRay m (famDevRay hk hQ hL)), arrivalFibre),
          ((((1 / 12 : ℝ) : CircleFibre)), (0 : AddCircle (1 : ℝ))))) T n) :
    oneStart e (oneRay hk hQ hL q m)
      ∈ (oneReadout L Q k e).semantics.event (TickReadout.startFact j T n) := by
  rw [TickReadout.mem_event_startFact]
  refine (isTickCount_congr_proj (π₁ := Prod.snd)
    (π₂ := fun z : Tower N 9 => towerPointers N 9 z j) (fun s => ?_) T n).1 h
  rw [coincFlow_snd_scaled e₁ e₂ (famMsgH_isHermitian L k) (famClockH_isHermitian L Q k)
    (famMovGate_isHermitian Q k cv)]
  show _ = towerPointers N 9 ((oneDynamics L Q k e).flow s (oneStart e (oneRay hk hQ hL q m))) j
  rw [one_pointer, hsh, hc]

end Counts

/-! ### The record and both groups' clocks in one flow -/

section Main

variable {L : ℕ} [NeZero L]

set_option maxHeartbeats 3200000 in
set_option synthInstance.maxSize 4096 in
/-- ★★★ **The record of the messenger and both groups' readings of its speed, in one flow.**
One arena: the family's messenger, five resting clocks, four moving clocks, ten pointers, one
energy (`oneDynamics`). Pointer `0` is the detector's, on "the messenger is within
`π/(20000 k)` of the site `24576 Q k` on the first axis". Write
`t₀ = (6144 Q k − Q)(1 − 1/(1000 k))` and `t₁ = 6144 Q k + (384/2875) Q + (192/14375) Q`, and
`z₀`, `z₁` for the prepared starts with the family's messenger along the first axis and along
the second.

1. *The cone.* For every vector inside the source box, whatever it is, with the nine clocks
   present: "the detector pointer has counted `0` at `t₀`" is a recorded fact of its run.
2. *The record.* A record arrives at the detector pointer in the run from `z₀` and not in the
   run from `z₁`, in `[t₀, t₁]`.
3. *The window's ends.* `24576 Q k` over `t₀`, and over `t₁`, is within `1/(200 k)` of `2 · 2`.
4. *The same run `z₀`, read by both groups.* The resting clocks at `20480 Q k`, `23040 Q k`
   and at the detector, and the moving clocks that meet the messenger at the first two of
   those points, have tick counts at their reading times, all recorded facts of the run from
   `z₀`. The resting pair gives distance over elapsed clock time within `4/(23 k)` of `2 · 2`,
   the clock at the detector within `4/(235 k)`, the moving pair within `4/(11 k)`.
5. *The run `z₁`, read by both groups across the motion.* The resting clocks at
   `(0, 20480, 0) Q k` and `(0, 23040, 0) Q k` and the two moving clocks that meet that
   messenger there have tick counts that are recorded facts of the run from `z₁`; the resting
   pair gives the rate within `4/(23 k)` of `2 · 2`, the moving pair within `4/(29 k)`. -/
theorem torus_record_and_two_groups_one_flow {Q k : ℕ} (hk : 1 ≤ k) (hQ : 10 ^ 40 * k ^ 8 ≤ Q)
    (hL : L = 65536 * Q * k) {N : ℕ} (e : OneIdx L ≃ Fin (N + 1)) (q : GenArena (Fin 1)) :
    (∀ (v : EuclideanSpace ℂ (MsgIdx L)) (hv : v ≠ 0),
        Matrix.toEuclideanLin (famSrcProj L k) v = v →
        oneStart e (oneRay hk hQ hL q (Projectivization.mk ℂ v hv))
          ∈ (oneReadout L Q k e).semantics.event
            (TickReadout.startFact (0 : Fin 10)
              ((6144 * (Q : ℝ) * k - Q) * (1 - 1 / (1000 * k))) 0))
      ∧ (oneReadout L Q k e).RecordArrives (0 : Fin 10)
          (oneStart e (oneRay hk hQ hL q
            (Projectivization.mk ℂ (famVec L Q k 0) (famVec_ne_zero hk hQ hL 0))))
          (oneStart e (oneRay hk hQ hL q
            (Projectivization.mk ℂ (famVec L Q k 1) (famVec_ne_zero hk hQ hL 1))))
          ((6144 * (Q : ℝ) * k - Q) * (1 - 1 / (1000 * k)))
          (6144 * (Q : ℝ) * k + 384 / 2875 * Q + 192 / 14375 * Q)
      ∧ |24576 * (Q : ℝ) * k / ((6144 * (Q : ℝ) * k - Q) * (1 - 1 / (1000 * k))) - 2 * 2|
          ≤ 1 / (200 * (k : ℝ))
      ∧ |24576 * (Q : ℝ) * k / (6144 * (Q : ℝ) * k + 384 / 2875 * Q + 192 / 14375 * Q) - 2 * 2|
          ≤ 1 / (200 * (k : ℝ))
      ∧ (∀ {tA tB tD sA sB : ℝ},
          ((5120 : ℕ) : ℝ) * Q * k - ((5120 : ℕ) : ℝ) * Q * k / (46000 * k) ≤ tA →
          tA ≤ ((5120 : ℕ) : ℝ) * Q * k + ((5120 : ℕ) : ℝ) * Q * k / (46000 * k) →
          ((5760 : ℕ) : ℝ) * Q * k - ((5760 : ℕ) : ℝ) * Q * k / (46000 * k) ≤ tB →
          tB ≤ ((5760 : ℕ) : ℝ) * Q * k + ((5760 : ℕ) : ℝ) * Q * k / (46000 * k) →
          ((6144 : ℕ) : ℝ) * Q * k - ((6144 : ℕ) : ℝ) * Q * k / (46000 * k) ≤ tD →
          tD ≤ ((6144 : ℕ) : ℝ) * Q * k + ((6144 : ℕ) : ℝ) * Q * k / (46000 * k) →
          ((5120 : ℕ) : ℝ) * Q * k - ((5120 : ℕ) : ℝ) * Q * k / (((32000 : ℕ) : ℝ) * k) ≤ sA →
          sA ≤ ((5120 : ℕ) : ℝ) * Q * k + ((5120 : ℕ) : ℝ) * Q * k / (((32000 : ℕ) : ℝ) * k) →
          ((5760 : ℕ) : ℝ) * Q * k - ((5760 : ℕ) : ℝ) * Q * k / (((32000 : ℕ) : ℝ) * k) ≤ sB →
          sB ≤ ((5760 : ℕ) : ℝ) * Q * k + ((5760 : ℕ) : ℝ) * Q * k / (((32000 : ℕ) : ℝ) * k) →
          ∃ MA MB MD NA NB : ℕ,
            oneStart e (oneRay hk hQ hL q
                (Projectivization.mk ℂ (famVec L Q k 0) (famVec_ne_zero hk hQ hL 0)))
              ∈ (oneReadout L Q k e).semantics.event (TickReadout.startFact (1 : Fin 10) tA MA)
            ∧ oneStart e (oneRay hk hQ hL q
                (Projectivization.mk ℂ (famVec L Q k 0) (famVec_ne_zero hk hQ hL 0)))
              ∈ (oneReadout L Q k e).semantics.event (TickReadout.startFact (2 : Fin 10) tB MB)
            ∧ oneStart e (oneRay hk hQ hL q
                (Projectivization.mk ℂ (famVec L Q k 0) (famVec_ne_zero hk hQ hL 0)))
              ∈ (oneReadout L Q k e).semantics.event (TickReadout.startFact (3 : Fin 10) tD MD)
            ∧ oneStart e (oneRay hk hQ hL q
                (Projectivization.mk ℂ (famVec L Q k 0) (famVec_ne_zero hk hQ hL 0)))
              ∈ (oneReadout L Q k e).semantics.event (TickReadout.startFact (6 : Fin 10) sA NA)
            ∧ oneStart e (oneRay hk hQ hL q
                (Projectivization.mk ℂ (famVec L Q k 0) (famVec_ne_zero hk hQ hL 0)))
              ∈ (oneReadout L Q k e).semantics.event (TickReadout.startFact (7 : Fin 10) sB NB)
            ∧ |2560 * (Q : ℝ) * k
                  / ((MB : ℝ) * (2 * Real.pi / (50 / (Q : ℝ)))
                    - (MA : ℝ) * (2 * Real.pi / (50 / (Q : ℝ)))) - 2 * 2|
                ≤ 4 / (23 * (k : ℝ))
            ∧ |24576 * (Q : ℝ) * k / ((MD : ℝ) * (2 * Real.pi / (50 / (Q : ℝ)))) - 2 * 2|
                ≤ 4 / (235 * (k : ℝ))
            ∧ |1280 * (Q : ℝ) * k
                  / ((movReading ((Q : ℝ) * k) ((NB : ℝ) * (2 * Real.pi / (16 / (Q : ℝ)))) 9
                    - movReading ((Q : ℝ) * k) ((NA : ℝ) * (2 * Real.pi / (16 / (Q : ℝ)))) 8)
                      / 4) - 2 * 2|
                ≤ 4 / (11 * (k : ℝ)))
      ∧ (∀ {tA tB sA sB : ℝ},
          ((5120 : ℕ) : ℝ) * Q * k - ((5120 : ℕ) : ℝ) * Q * k / (46000 * k) ≤ tA →
          tA ≤ ((5120 : ℕ) : ℝ) * Q * k + ((5120 : ℕ) : ℝ) * Q * k / (46000 * k) →
          ((5760 : ℕ) : ℝ) * Q * k - ((5760 : ℕ) : ℝ) * Q * k / (46000 * k) ≤ tB →
          tB ≤ ((5760 : ℕ) : ℝ) * Q * k + ((5760 : ℕ) : ℝ) * Q * k / (46000 * k) →
          ((5120 : ℕ) : ℝ) * Q * k - ((5120 : ℕ) : ℝ) * Q * k / (((64000 : ℕ) : ℝ) * k) ≤ sA →
          sA ≤ ((5120 : ℕ) : ℝ) * Q * k + ((5120 : ℕ) : ℝ) * Q * k / (((64000 : ℕ) : ℝ) * k) →
          ((5760 : ℕ) : ℝ) * Q * k - ((5760 : ℕ) : ℝ) * Q * k / (((64000 : ℕ) : ℝ) * k) ≤ sB →
          sB ≤ ((5760 : ℕ) : ℝ) * Q * k + ((5760 : ℕ) : ℝ) * Q * k / (((64000 : ℕ) : ℝ) * k) →
          ∃ MA MB NA NB : ℕ,
            oneStart e (oneRay hk hQ hL q
                (Projectivization.mk ℂ (famVec L Q k 1) (famVec_ne_zero hk hQ hL 1)))
              ∈ (oneReadout L Q k e).semantics.event (TickReadout.startFact (4 : Fin 10) tA MA)
            ∧ oneStart e (oneRay hk hQ hL q
                (Projectivization.mk ℂ (famVec L Q k 1) (famVec_ne_zero hk hQ hL 1)))
              ∈ (oneReadout L Q k e).semantics.event (TickReadout.startFact (5 : Fin 10) tB MB)
            ∧ oneStart e (oneRay hk hQ hL q
                (Projectivization.mk ℂ (famVec L Q k 1) (famVec_ne_zero hk hQ hL 1)))
              ∈ (oneReadout L Q k e).semantics.event (TickReadout.startFact (8 : Fin 10) sA NA)
            ∧ oneStart e (oneRay hk hQ hL q
                (Projectivization.mk ℂ (famVec L Q k 1) (famVec_ne_zero hk hQ hL 1)))
              ∈ (oneReadout L Q k e).semantics.event (TickReadout.startFact (9 : Fin 10) sB NB)
            ∧ |2560 * (Q : ℝ) * k
                  / ((MB : ℝ) * (2 * Real.pi / (50 / (Q : ℝ)))
                    - (MA : ℝ) * (2 * Real.pi / (50 / (Q : ℝ)))) - 2 * 2|
                ≤ 4 / (23 * (k : ℝ))
            ∧ |3200 * (Q : ℝ) * k
                  / ((movReading ((Q : ℝ) * k) ((NB : ℝ) * (2 * Real.pi / (16 / (Q : ℝ))))
                      (-(27 / 2))
                    - movReading ((Q : ℝ) * k) ((NA : ℝ) * (2 * Real.pi / (16 / (Q : ℝ))))
                      (-12)) / 4) - 2 * 2|
                ≤ 4 / (29 * (k : ℝ))) := by
  have hk1 : (1 : ℝ) ≤ k := by exact_mod_cast hk
  have hk0 : (0 : ℝ) < k := by linarith
  have hQr : (10 : ℝ) ^ 40 * (k : ℝ) ^ 8 ≤ Q := by exact_mod_cast hQ
  have hQ0 : (0 : ℝ) < Q := lt_of_lt_of_le (by positivity) hQr
  have hQle : (Q : ℝ) ≤ Q * k := by nlinarith
  have hQ1 : 1 ≤ Q := by
    have : 1 ≤ 10 ^ 40 * k ^ 8 := Nat.one_le_iff_ne_zero.2 (by positivity)
    omega
  have he : (0 : ℝ) ≤ 52 * Q := by positivity
  have hrate := famConeWindow_rate hk hQ1
  have hl0 : (0 : ℝ) < 1 / (1000 * (k : ℝ)) := by positivity
  have hTA0 : 0 ≤ ((6144 * (Q : ℝ) * k - Q) * (1 - 1 / (1000 * k))) := by
    have hl1 : 1 / (1000 * (k : ℝ)) ≤ 1 / 1000 :=
      div_le_div_of_nonneg_left (by norm_num) (by norm_num) (by nlinarith)
    exact mul_nonneg (by nlinarith) (by linarith)
  have hTAle : ((6144 * (Q : ℝ) * k - Q) * (1 - 1 / (1000 * k))) ≤ 6144 * (Q : ℝ) * k - Q := by
    have h6 : (0 : ℝ) ≤ 6144 * (Q : ℝ) * k - Q := by nlinarith
    nlinarith [mul_nonneg h6 hl0.le]
  have hTAP : ((6144 * (Q : ℝ) * k - Q) * (1 - 1 / (1000 * k)))
      ≤ 6144 * (Q : ℝ) * k - 1536 / 2225 * Q := by linarith
  have hTCD : 6144 * (Q : ℝ) * k + 384 / 2875 * Q
      ≤ 6144 * (Q : ℝ) * k + 384 / 2875 * Q + 192 / 14375 * Q := by nlinarith
  have hTD7 : 6144 * (Q : ℝ) * k + 384 / 2875 * Q + 192 / 14375 * Q ≤ 7000 * (Q : ℝ) * k := by
    nlinarith
  have hTD0 : 0 ≤ 6144 * (Q : ℝ) * k + 384 / 2875 * Q + 192 / 14375 * Q := by nlinarith
  have hTPD : 6144 * (Q : ℝ) * k - 1536 / 2225 * Q
      ≤ 6144 * (Q : ℝ) * k + 384 / 2875 * Q + 192 / 14375 * Q := by nlinarith
  obtain ⟨hsmall, hbig, hcap⟩ := famDet_shift_aimed (L := L) hk hQ hL
  have f0 := one_det_count_zero hk hQ hL e q
    (Projectivization.mk ℂ (famVec L Q k 0) (famVec_ne_zero hk hQ hL 0)) hTA0
    (by linarith [hsmall _ hTA0 hTAP])
  have f1 := one_det_count_one hk hQ hL e q
    (Projectivization.mk ℂ (famVec L Q k 0) (famVec_ne_zero hk hQ hL 0)) hTD0
    (by linarith [hbig _ hTCD]) (by linarith [hcap _ hTPD le_rfl])
  have g0 := one_det_count_zero hk hQ hL e q
    (Projectivization.mk ℂ (famVec L Q k 1) (famVec_ne_zero hk hQ hL 1)) hTD0
    (by linarith [famDet_shift_missed (L := L) hk hQ hL hTD0 hTD7])
  obtain ⟨a, ⟨e₁⟩⟩ := exists_equiv_fin_succ (MsgIdx L)
  obtain ⟨b, ⟨e₂⟩⟩ := exists_equiv_fin_succ (ChartIdx L)
  refine ⟨fun v hv hPv => one_det_count_zero hk hQ hL e q _ hTA0
      (by linarith [famDet_shift_confined hk hQ hL hv hPv hTA0 le_rfl]),
    TickReadout.recordArrives_of_facts _ (0 : Fin 10) hTD0 f0 f1 g0, hrate.1, hrate.2, ?_, ?_⟩
  · intro tA tB tD sA sB htA1 htA2 htB1 htB2 htD1 htD2 hsA1 hsA2 hsB1 hsB2
    obtain ⟨MA, hMA, hMAb⟩ := torus_family_count (τ := 5120) hk hQ hL e₁ 0
      (![20480, 0, 0] : Fin 3 → ℕ) (fun l => by fin_cases l <;> decide) (by norm_num) 0
      (by decide) htA1 htA2
    obtain ⟨MB, hMB, hMBb⟩ := torus_family_count (τ := 5760) hk hQ hL e₁ 0
      (![23040, 0, 0] : Fin 3 → ℕ) (fun l => by fin_cases l <;> decide) (by norm_num) 0
      (by decide) htB1 htB2
    obtain ⟨MD, hMD, hMDb⟩ := torus_family_count (τ := 6144) hk hQ hL e₁ 0
      (![24576, 0, 0] : Fin 3 → ℕ) (fun l => by fin_cases l <;> decide) (by norm_num) 0
      (by decide) htD1 htD2
    have hrA : |restReading Q MA - 4 * (((5120 : ℕ) : ℝ) * Q * k)| ≤ 24 * Q :=
      family_reading_le hk hQ0 (by norm_num) hMAb
    have hrB : |restReading Q MB - 4 * (((5760 : ℕ) : ℝ) * Q * k)| ≤ 24 * Q :=
      family_reading_le hk hQ0 (by norm_num) hMBb
    have hrD : |restReading Q MD - 4 * (((6144 : ℕ) : ℝ) * Q * k)| ≤ 24 * Q :=
      family_reading_le hk hQ0 (by norm_num) hMDb
    have hEA : ∀ l, famRelV 0 l * ((5120 : ℕ) : ℝ)
        = (((![8192, 0, 0] : Fin 3 → ℤ) l : ℤ) : ℝ) := by
      intro l
      fin_cases l <;> norm_num [famRelV, isoDir]
    have hEB : ∀ l, famRelV 0 l * ((5760 : ℕ) : ℝ)
        = (((![9216, 0, 0] : Fin 3 → ℤ) l : ℤ) : ℝ) := by
      intro l
      fin_cases l <;> norm_num [famRelV, isoDir]
    obtain ⟨NA, hNA, hNAb⟩ := torus_family_moving_count (τ := 5120) (D := 2800) (W := 32000)
      hk hQ hL 0 e₁ e₂ (![8192, 0, 0] : Fin 3 → ℤ) (by norm_num) (by norm_num) hEA
      (fun l => by fin_cases l <;> norm_num)
      0 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) hsA1 hsA2
    obtain ⟨NB, hNB, hNBb⟩ := torus_family_moving_count (τ := 5760) (D := 2800) (W := 32000)
      hk hQ hL 0 e₁ e₂ (![9216, 0, 0] : Fin 3 → ℤ) (by norm_num) (by norm_num) hEB
      (fun l => by fin_cases l <;> norm_num)
      0 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) hsB1 hsB2
    have hBA : famMovB ((5120 : ℕ) : ℝ) ((2800 : ℕ) : ℝ) ((32000 : ℕ) : ℝ) ≤ 13 := by
      have hπ := Real.pi_lt_d2
      unfold famMovB
      norm_num
      linarith
    have hBB : famMovB ((5760 : ℕ) : ℝ) ((2800 : ℕ) : ℝ) ((32000 : ℕ) : ℝ) ≤ 13 := by
      have hπ := Real.pi_lt_d2
      unfold famMovB
      norm_num
      linarith
    have hmA := abs_le.1 (family_mov_reading_le (k := k) hQ0 8 hBA hNAb)
    have hmB := abs_le.1 (family_mov_reading_le (k := k) hQ0 9 hBB hNBb)
    have hA' := abs_le.1 hrA
    have hB' := abs_le.1 hrB
    have hD' := abs_le.1 hrD
    refine ⟨MA, MB, MD, NA, NB,
      one_count_rest hk hQ hL e q e₁ (1 : Fin 10) (![20480, 0, 0] : Fin 3 → ℕ)
        (one_shift_rest1 hk hQ hL q) rfl
        (Projectivization.mk ℂ (famVec L Q k 0) (famVec_ne_zero hk hQ hL 0)) hMA,
      one_count_rest hk hQ hL e q e₁ (2 : Fin 10) (![23040, 0, 0] : Fin 3 → ℕ)
        (one_shift_rest2 hk hQ hL q) rfl
        (Projectivization.mk ℂ (famVec L Q k 0) (famVec_ne_zero hk hQ hL 0)) hMB,
      one_count_rest hk hQ hL e q e₁ (3 : Fin 10) (![24576, 0, 0] : Fin 3 → ℕ)
        (one_shift_rest3 hk hQ hL q) rfl
        (Projectivization.mk ℂ (famVec L Q k 0) (famVec_ne_zero hk hQ hL 0)) hMD,
      one_count_mov hk hQ hL e q e₁ e₂ (6 : Fin 10) (![8192, 0, 0] : Fin 3 → ℤ)
        (one_shift_mov1 hk hQ hL q) rfl
        (Projectivization.mk ℂ (famVec L Q k 0) (famVec_ne_zero hk hQ hL 0)) hNA,
      one_count_mov hk hQ hL e q e₁ e₂ (7 : Fin 10) (![9216, 0, 0] : Fin 3 → ℤ)
        (one_shift_mov2 hk hQ hL q) rfl
        (Projectivization.mk ℂ (famVec L Q k 0) (famVec_ne_zero hk hQ hL 0)) hNB, ?_, ?_, ?_⟩
    · have h1 : |(restReading Q MB - restReading Q MA) - 2560 * (Q : ℝ) * k| ≤ 2 * (52 * Q) := by
        push_cast at hA' hB'
        rw [abs_le]
        constructor <;> linarith [hA'.1, hA'.2, hB'.1, hB'.2]
      have hlt : 2 * (52 * (Q : ℝ)) < 2560 * (Q : ℝ) * k := by nlinarith
      have h2 := (abs_div_sub_one_le h1 he hlt).trans
        (speed_error_le hQ0 hk1 (by norm_num : (0 : ℝ) < 23) (by norm_num))
      have e4 : restReading Q MB - restReading Q MA
          = 4 * ((MB : ℝ) * (2 * Real.pi / (50 / (Q : ℝ)))
            - (MA : ℝ) * (2 * Real.pi / (50 / (Q : ℝ)))) := by
        unfold restReading
        ring
      rw [e4] at h2
      exact (abs_div_sub_rate_le h2).trans (le_of_eq (by ring))
    · have h1 : |restReading Q MD - 24576 * (Q : ℝ) * k| ≤ 2 * (52 * Q) := by
        push_cast at hD'
        rw [abs_le]
        constructor <;> linarith [hD'.1, hD'.2]
      have hlt : 2 * (52 * (Q : ℝ)) < 24576 * (Q : ℝ) * k := by nlinarith
      have h2 := (abs_div_sub_one_le h1 he hlt).trans
        (speed_error_le hQ0 hk1 (by norm_num : (0 : ℝ) < 235) (by norm_num))
      have e4 : restReading Q MD = 4 * ((MD : ℝ) * (2 * Real.pi / (50 / (Q : ℝ)))) := by
        unfold restReading
        ring
      rw [e4] at h2
      exact (abs_div_sub_rate_le h2).trans (le_of_eq (by ring))
    · have h1 : |(movReading ((Q : ℝ) * k) ((NB : ℝ) * (2 * Real.pi / (16 / (Q : ℝ)))) 9
            - movReading ((Q : ℝ) * k) ((NA : ℝ) * (2 * Real.pi / (16 / (Q : ℝ)))) 8)
          - 1280 * (Q : ℝ) * k| ≤ 2 * (52 * Q) := by
        push_cast at hmA hmB
        rw [abs_le]
        constructor <;> linarith [hmA.1, hmA.2, hmB.1, hmB.2]
      have hlt : 2 * (52 * (Q : ℝ)) < 1280 * (Q : ℝ) * k := by nlinarith
      have h2 := (abs_div_sub_one_le h1 he hlt).trans
        (speed_error_le hQ0 hk1 (by norm_num : (0 : ℝ) < 11) (by norm_num))
      have e4 : movReading ((Q : ℝ) * k) ((NB : ℝ) * (2 * Real.pi / (16 / (Q : ℝ)))) 9
            - movReading ((Q : ℝ) * k) ((NA : ℝ) * (2 * Real.pi / (16 / (Q : ℝ)))) 8
          = 4 * ((movReading ((Q : ℝ) * k) ((NB : ℝ) * (2 * Real.pi / (16 / (Q : ℝ)))) 9
              - movReading ((Q : ℝ) * k) ((NA : ℝ) * (2 * Real.pi / (16 / (Q : ℝ)))) 8)
                / 4) := by
        ring
      rw [e4] at h2
      exact (abs_div_sub_rate_le h2).trans (le_of_eq (by ring))
  · intro tA tB sA sB htA1 htA2 htB1 htB2 hsA1 hsA2 hsB1 hsB2
    obtain ⟨MA, hMA, hMAb⟩ := torus_family_count (τ := 5120) hk hQ hL e₁ 1
      (![0, 20480, 0] : Fin 3 → ℕ) (fun l => by fin_cases l <;> decide) (by norm_num) 1
      (by decide) htA1 htA2
    obtain ⟨MB, hMB, hMBb⟩ := torus_family_count (τ := 5760) hk hQ hL e₁ 1
      (![0, 23040, 0] : Fin 3 → ℕ) (fun l => by fin_cases l <;> decide) (by norm_num) 1
      (by decide) htB1 htB2
    have hrA : |restReading Q MA - 4 * (((5120 : ℕ) : ℝ) * Q * k)| ≤ 24 * Q :=
      family_reading_le hk hQ0 (by norm_num) hMAb
    have hrB : |restReading Q MB - 4 * (((5760 : ℕ) : ℝ) * Q * k)| ≤ 24 * Q :=
      family_reading_le hk hQ0 (by norm_num) hMBb
    have hEA : ∀ l, famRelV 1 l * ((5120 : ℕ) : ℝ)
        = (((![-12288, 20480, 0] : Fin 3 → ℤ) l : ℤ) : ℝ) := by
      intro l
      fin_cases l <;> norm_num [famRelV, isoDir]
    have hEB : ∀ l, famRelV 1 l * ((5760 : ℕ) : ℝ)
        = (((![-13824, 23040, 0] : Fin 3 → ℤ) l : ℤ) : ℝ) := by
      intro l
      fin_cases l <;> norm_num [famRelV, isoDir]
    obtain ⟨NA, hNA, hNAb⟩ := torus_family_moving_count (τ := 5120) (D := 7000) (W := 64000)
      hk hQ hL 1 e₁ e₂ (![-12288, 20480, 0] : Fin 3 → ℤ) (by norm_num) (by norm_num) hEA
      (fun l => by fin_cases l <;> norm_num)
      1 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) hsA1 hsA2
    obtain ⟨NB, hNB, hNBb⟩ := torus_family_moving_count (τ := 5760) (D := 8000) (W := 64000)
      hk hQ hL 1 e₁ e₂ (![-13824, 23040, 0] : Fin 3 → ℤ) (by norm_num) (by norm_num) hEB
      (fun l => by fin_cases l <;> norm_num)
      1 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) hsB1 hsB2
    have hBA : famMovB ((5120 : ℕ) : ℝ) ((7000 : ℕ) : ℝ) ((64000 : ℕ) : ℝ) ≤ 13 := by
      have hπ := Real.pi_lt_d2
      unfold famMovB
      norm_num
      linarith
    have hBB : famMovB ((5760 : ℕ) : ℝ) ((8000 : ℕ) : ℝ) ((64000 : ℕ) : ℝ) ≤ 13 := by
      have hπ := Real.pi_lt_d2
      unfold famMovB
      norm_num
      linarith
    have hmA := abs_le.1 (family_mov_reading_le (k := k) hQ0 (-12) hBA hNAb)
    have hmB := abs_le.1 (family_mov_reading_le (k := k) hQ0 (-(27 / 2)) hBB hNBb)
    have hA' := abs_le.1 hrA
    have hB' := abs_le.1 hrB
    refine ⟨MA, MB, NA, NB,
      one_count_rest hk hQ hL e q e₁ (4 : Fin 10) (![0, 20480, 0] : Fin 3 → ℕ)
        (one_shift_rest4 hk hQ hL q) rfl
        (Projectivization.mk ℂ (famVec L Q k 1) (famVec_ne_zero hk hQ hL 1)) hMA,
      one_count_rest hk hQ hL e q e₁ (5 : Fin 10) (![0, 23040, 0] : Fin 3 → ℕ)
        (one_shift_rest5 hk hQ hL q) rfl
        (Projectivization.mk ℂ (famVec L Q k 1) (famVec_ne_zero hk hQ hL 1)) hMB,
      one_count_mov hk hQ hL e q e₁ e₂ (8 : Fin 10) (![-12288, 20480, 0] : Fin 3 → ℤ)
        (one_shift_mov3 hk hQ hL q) rfl
        (Projectivization.mk ℂ (famVec L Q k 1) (famVec_ne_zero hk hQ hL 1)) hNA,
      one_count_mov hk hQ hL e q e₁ e₂ (9 : Fin 10) (![-13824, 23040, 0] : Fin 3 → ℤ)
        (one_shift_mov4 hk hQ hL q) rfl
        (Projectivization.mk ℂ (famVec L Q k 1) (famVec_ne_zero hk hQ hL 1)) hNB, ?_, ?_⟩
    · have h1 : |(restReading Q MB - restReading Q MA) - 2560 * (Q : ℝ) * k| ≤ 2 * (52 * Q) := by
        push_cast at hA' hB'
        rw [abs_le]
        constructor <;> linarith [hA'.1, hA'.2, hB'.1, hB'.2]
      have hlt : 2 * (52 * (Q : ℝ)) < 2560 * (Q : ℝ) * k := by nlinarith
      have h2 := (abs_div_sub_one_le h1 he hlt).trans
        (speed_error_le hQ0 hk1 (by norm_num : (0 : ℝ) < 23) (by norm_num))
      have e4 : restReading Q MB - restReading Q MA
          = 4 * ((MB : ℝ) * (2 * Real.pi / (50 / (Q : ℝ)))
            - (MA : ℝ) * (2 * Real.pi / (50 / (Q : ℝ)))) := by
        unfold restReading
        ring
      rw [e4] at h2
      exact (abs_div_sub_rate_le h2).trans (le_of_eq (by ring))
    · have h1 : |(movReading ((Q : ℝ) * k) ((NB : ℝ) * (2 * Real.pi / (16 / (Q : ℝ))))
              (-(27 / 2))
            - movReading ((Q : ℝ) * k) ((NA : ℝ) * (2 * Real.pi / (16 / (Q : ℝ)))) (-12))
          - 3200 * (Q : ℝ) * k| ≤ 2 * (52 * Q) := by
        push_cast at hmA hmB
        rw [abs_le]
        constructor <;> linarith [hmA.1, hmA.2, hmB.1, hmB.2]
      have hlt : 2 * (52 * (Q : ℝ)) < 3200 * (Q : ℝ) * k := by nlinarith
      have h2 := (abs_div_sub_one_le h1 he hlt).trans
        (speed_error_le hQ0 hk1 (by norm_num : (0 : ℝ) < 29) (by norm_num))
      have e4 : movReading ((Q : ℝ) * k) ((NB : ℝ) * (2 * Real.pi / (16 / (Q : ℝ))))
              (-(27 / 2))
            - movReading ((Q : ℝ) * k) ((NA : ℝ) * (2 * Real.pi / (16 / (Q : ℝ)))) (-12)
          = 4 * ((movReading ((Q : ℝ) * k) ((NB : ℝ) * (2 * Real.pi / (16 / (Q : ℝ))))
                (-(27 / 2))
              - movReading ((Q : ℝ) * k) ((NA : ℝ) * (2 * Real.pi / (16 / (Q : ℝ)))) (-12))
                / 4) := by
        ring
      rw [e4] at h2
      exact (abs_div_sub_rate_le h2).trans (le_of_eq (by ring))

end Main

end CSD.RecordLayer

end
