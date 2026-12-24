/-
Copyright (c) 2026 Zayn Blore. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zayn Blore
-/
module

public import CsdLean4.RecordLayer.JoinedArenas
public import CsdLean4.RecordLayer.TorusOneArenaRecord

/-!
# The metric and the limiting speed in one flow

**Category:** 7-SigmaLayer (the record layer; the geometry half of records→spacetime).
BACKLOG #447 (S8 of `specs/operational-spacetime-architecture.md`: one arena for the
conjuncts), towards #298 and #446. No new assumption.

`torus_family_six_triangles_one_flow` (`RecordLayer/SixTrianglesOneFlow.lean`) reads a form on
`3 + 1` dimensions from thirteen clocks with thirty-six pointers.
`torus_record_and_two_groups_one_flow` (`RecordLayer/TorusOneArenaRecord.lean`) has the record
of a messenger and both groups' readings of its speed, with nine more clocks and ten pointers.
Here the two arenas are one: twenty-two clocks and the messenger in one carrier with no term
between them, forty-six pointers, one energy (`RecordLayer/JoinedArenas.lean`).

* `GrandIdx`, `grandH`, `grandGate`, `grandStrength`, `grandDynamics`, `grandReadout`,
  `grandStart` — the joined arena and its prepared starts;
* `grand_fact_left`, `grand_fact_right` — a tick count of either arena is a recorded fact of
  the joined one;
* ★★★ `torus_metric_and_speed_one_arena` — **in one arena, from the prepared start with the
  family's messenger along the first axis: the thirty-six pointers of the six triangles have
  tick counts that are recorded facts, their form is within `47/(100 k)` of the Minkowski form
  in every entry, of signature `(1, 3)` for `k ≥ 2`; a record arrives at the detector pointer
  in that run and not in the run with the messenger along the second axis; and both groups'
  clocks have tick counts, recorded facts of the same runs, giving the rate `2J` within
  `4/(11 k)` along the motion and `4/(23 k)` across it.**

## Exact scope

* **Prepared starts on the fibre where every pointer's profile vanishes**, a null set: there
  no pointer acts back, and a count in the joined flow equals the count in its own arena.
  From starts of non-zero volume the two halves are proved on their own arenas
  (`torus_family_six_triangles_one_flow`, `torus_record_and_two_groups_open_starts`); joined,
  the back-action of forty-six pointers on both carriers is not bounded here.
* **No new estimate**: the counts are carried over by equality of the pointers' angles at
  every time.
* **The clocks of the triangles and the clocks that receive the messenger are different
  clocks**: thirteen of the family's moving clocks on one side, five resting and four moving
  on the other. No clock is read by both halves.
* **Not joined:** the triangle of three clocks with six pointers and the meeting of two clocks
  with its control (their own arenas); the arenas with a timer or a clock read through a
  window of a pointer's angle, whose energy has a term between pointers that this arena's
  energy does not have.

References: `specs/BACKLOG.md` #447, #446, #298; `specs/operational-spacetime-architecture.md`
(N3, N4, N8, N9, N10; S8); `specs/unified-record-spacetime-plan.md` (UD-363, UD-386, UD-392);
`RecordLayer/JoinedArenas.lean` (`joinRun`, `isTickCount_joinRun_left`,
`isTickCount_joinRun_right`); `RecordLayer/SixTrianglesOneFlow.lean`
(`torus_family_six_triangles_one_flow`, `sixTrianglesRun`, `IsPtrCount`);
`RecordLayer/TorusOneArenaRecord.lean` (`torus_record_and_two_groups_one_flow`);
`RecordLayer/FormFromTriangles.lean` (`gram6`, `form4`); `specs/future-work.md`.
-/

@[expose] public section

noncomputable section

open CSD.SigmaLayer
open CSD.CV CSD.LF4 CSD.LF2 Projectivization Matrix.UnitaryGroup MeasureTheory NormedSpace Set
open scoped Manifold ContDiff Matrix Matrix.Norms.L2Operator LinearAlgebra.Projectivization
open scoped Topology Kronecker RealInnerProductSpace

namespace CSD.RecordLayer

/-! ### The joined arena -/

/-- The index of the joined carrier: the thirteen clocks of the six triangles, and the
messenger with its nine clocks. -/
abbrev GrandIdx (L : ℕ) : Type := ThirteenIdx L × OneIdx L

set_option synthInstance.maxSize 4096 in
instance (L : ℕ) : DecidableEq (GrandIdx L) := inferInstance

set_option synthInstance.maxSize 4096 in
instance (L : ℕ) [NeZero L] : Fintype (GrandIdx L) := inferInstance

section Grand

variable (L : ℕ) [NeZero L] (Q k : ℕ)

/-- **The joined carrier's matrix**: the thirteen clocks' plus the messenger's and its nine
clocks', no term between them. -/
abbrev grandH : Matrix (GrandIdx L) (GrandIdx L) ℂ :=
  compositeH (copiesH (famClockH L Q k) (11 + 2)) (oneH L Q k)

/-- **The forty-six observables**: the thirty-six gates of the six triangles, then the ten
observables of the limiting-speed arena. -/
abbrev grandGate : ℕ → Matrix (GrandIdx L) (GrandIdx L) ℂ :=
  joinGate (sixGates L k) (oneGate L Q k) 35

/-- **The forty-six strengths.** -/
abbrev grandStrength : ℕ → ℝ :=
  joinStrength (fun _ => 16 / (10 * (Q : ℝ))) (oneStrength Q) 35

/-- **The dynamics of the joined arena**: one energy. -/
abbrev grandDynamics {N : ℕ} (e : GrandIdx L ≃ Fin (N + 1)) :
    ConstraintDynamics (Tower N (35 + 1 + 9)) :=
  towerDynamics (Matrix.reindex e e (grandH L Q k))
    (fun j => Matrix.reindex e e (grandGate L Q k j))
    (f := fun j => scaledTrainF (grandStrength Q j))
    (fun j => scaledTrainF_periodic (grandStrength Q j))
    (fun j => contDiff_scaledTrainF (grandStrength Q j)) (35 + 1 + 9)

/-- **The tick readout of the forty-six pointers.** -/
abbrev grandReadout {N : ℕ} (e : GrandIdx L ≃ Fin (N + 1)) :
    TickReadout (grandDynamics L Q k e) (Fin (35 + 1 + 9 + 1)) :=
  towerReadout (Matrix.reindex e e (grandH L Q k))
    (fun j => Matrix.reindex e e (grandGate L Q k j))
    (f := fun j => scaledTrainF (grandStrength Q j))
    (fun j => scaledTrainF_periodic (grandStrength Q j))
    (fun j => contDiff_scaledTrainF (grandStrength Q j)) (35 + 1 + 9)

end Grand

section Facts

variable {L : ℕ} [NeZero L] {Q k : ℕ} (hk : 1 ≤ k) (hQ : 10 ^ 40 * k ^ 8 ≤ Q)
  (hL : L = 65536 * Q * k) {N : ℕ} (e : GrandIdx L ≃ Fin (N + 1)) (q : GenArena (Fin 1))

/-- **A prepared start of the joined arena**: the thirteen placed clocks, the messenger's ray
`m` with its nine clocks, every pointer at `(1/12, 0)`. -/
def grandStart (m : GenArena (MsgIdx L)) : Tower N (35 + 1 + 9) :=
  gatedStart N (35 + 1 + 9)
    (idxArenaEquiv e (prodRay (copiesRay (11 + 2) (sixClockRays hk hQ hL))
      (oneRay hk hQ hL q m)))
    (fun _ => ((((1 / 12 : ℝ) : AddCircle (1 : ℝ))), (0 : AddCircle (1 : ℝ))))

set_option synthInstance.maxSize 4096 in
/-- **A tick count of the six triangles' run is a recorded fact of the joined arena.** -/
theorem grand_fact_left {N₁ : ℕ} (e₁ : ThirteenIdx L ≃ Fin (N₁ + 1)) (j : Fin (35 + 1))
    (m : GenArena (MsgIdx L)) {T : ℝ} {n : ℕ}
    (h : IsPtrCount (sixTrianglesRun hk hQ hL e₁ 1
      (fun _ => ((((1 / 12 : ℝ) : AddCircle (1 : ℝ))), (0 : AddCircle (1 : ℝ))))) j T n) :
    grandStart hk hQ hL e q m ∈ (grandReadout L Q k e).semantics.event
      (TickReadout.startFact (⟨j, by omega⟩ : Fin (35 + 1 + 9 + 1)) T n) := by
  rw [TickReadout.mem_event_startFact]
  have e6 : sixTrianglesRun hk hQ hL e₁ 1
        (fun _ => ((((1 / 12 : ℝ) : AddCircle (1 : ℝ))), (0 : AddCircle (1 : ℝ))))
      = soloRun e₁ (copiesH (famClockH L Q k) (11 + 2)) (sixGates L k)
          (fun _ => 16 / (10 * (Q : ℝ))) 35 (copiesRay (11 + 2) (sixClockRays hk hQ hL)) := by
    unfold sixTrianglesRun soloRun
    rw [arenaKick_one]
  rw [IsPtrCount, e6] at h
  exact (isTickCount_joinRun_left e e₁ (fun _ => 16 / (10 * (Q : ℝ))) (oneStrength Q) 35 9
    (copiesH_isHermitian (famClockH_isHermitian L Q k) (11 + 2)) (oneH_isHermitian L Q k)
    (sixGates_isHermitian k) (oneGate_isHermitian Q k)
    (copiesRay (11 + 2) (sixClockRays hk hQ hL)) (oneRay hk hQ hL q m) j T n).1 h

set_option synthInstance.maxSize 4096 in
/-- **A recorded fact of the limiting-speed arena is a recorded fact of the joined arena.** -/
theorem grand_fact_right {N₂ : ℕ} (e₂ : OneIdx L ≃ Fin (N₂ + 1)) (j : Fin (9 + 1))
    (m : GenArena (MsgIdx L)) {T : ℝ} {n : ℕ}
    (h : oneStart e₂ (oneRay hk hQ hL q m)
      ∈ (oneReadout L Q k e₂).semantics.event (TickReadout.startFact j T n)) :
    grandStart hk hQ hL e q m ∈ (grandReadout L Q k e).semantics.event
      (TickReadout.startFact (⟨35 + 1 + j, by omega⟩ : Fin (35 + 1 + 9 + 1)) T n) := by
  rw [TickReadout.mem_event_startFact] at h ⊢
  exact (isTickCount_joinRun_right e e₂ (fun _ => 16 / (10 * (Q : ℝ))) (oneStrength Q) 35 9
    (copiesH_isHermitian (famClockH_isHermitian L Q k) (11 + 2)) (oneH_isHermitian L Q k)
    (sixGates_isHermitian k) (oneGate_isHermitian Q k)
    (copiesRay (11 + 2) (sixClockRays hk hQ hL)) (oneRay hk hQ hL q m) j T n).1 h

end Facts

/-! ### The metric and the limiting speed -/

section Main

variable {L : ℕ} [NeZero L]

set_option maxHeartbeats 3200000 in
set_option synthInstance.maxSize 4096 in
/-- ★★★ **The metric and the limiting speed in one flow.** One arena: the thirteen clocks of
the six triangles, the family's messenger, five resting and four moving clocks, forty-six
pointers, one energy. Write `z₀`, `z₁` for the prepared starts with the family's messenger
along the first axis and along the second, `t₀ = (6144 Q k − Q)(1 − 1/(1000 k))` and
`t₁ = 6144 Q k + (384/2875) Q + (192/14375) Q`.

1. *The metric.* In the run from `z₀` the thirty-six pointers of the six triangles have tick
   counts at their reading times, recorded facts of that run; the form of the eighteen
   readings is within `47/(100 k)` of the Minkowski form in every entry; the six readings of
   the resting clock agree within `42 Q`; for `k ≥ 2` the form has signature `(1, 3)`.
2. *The record.* A record arrives at the detector pointer in the run from `z₀` and not in the
   run from `z₁`, in `[t₀, t₁]`.
3. *The speed along the motion.* In the run from `z₀` the five clocks on the messenger's path
   have tick counts that are recorded facts, with distance over elapsed clock time within
   `4/(23 k)`, `4/(235 k)` and `4/(11 k)` of `2 · 2`.
4. *The speed across the motion.* In the run from `z₁` the four clocks on that messenger's
   path give it within `4/(23 k)` and `4/(29 k)`. -/
theorem torus_metric_and_speed_one_arena {Q k : ℕ} (hk : 1 ≤ k) (hQ : 10 ^ 40 * k ^ 8 ≤ Q)
    (hL : L = 65536 * Q * k) {N : ℕ} (e : GrandIdx L ≃ Fin (N + 1)) (q : GenArena (Fin 1)) :
    (∀ {tAp tCp tAq tBq tBs tCs : ℝ},
        |tAp - 1000 * (Q : ℝ) * k| ≤ 1000 * Q * k / (4600 * k) →
        |tCp - 1000 * (Q : ℝ) * k| ≤ 1000 * Q * k / (4600 * k) →
        |tAq - 3560 * (Q : ℝ) * k| ≤ 3560 * Q * k / (35000 * k) →
        |tBq - 3560 * (Q : ℝ) * k| ≤ 3560 * Q * k / (35000 * k) →
        |tBs - 6120 * (Q : ℝ) * k| ≤ 6120 * Q * k / (32500 * k) →
        |tCs - 6120 * (Q : ℝ) * k| ≤ 6120 * Q * k / (32500 * k) →
          ∃ N0 N1 N2 N3 N4 N5 : Fin 6 → ℕ,
            (∀ i : Fin 6,
              grandStart hk hQ hL e q
                      (Projectivization.mk ℂ (famVec L Q k 0) (famVec_ne_zero hk hQ hL 0))
                  ∈ (grandReadout L Q k e).semantics.event (TickReadout.startFact
                    (⟨6 * i + 0, by omega⟩ : Fin (35 + 1 + 9 + 1)) tAp (N0 i))
              ∧ grandStart hk hQ hL e q
                      (Projectivization.mk ℂ (famVec L Q k 0) (famVec_ne_zero hk hQ hL 0))
                  ∈ (grandReadout L Q k e).semantics.event (TickReadout.startFact
                    (⟨6 * i + 1, by omega⟩ : Fin (35 + 1 + 9 + 1)) tCp (N1 i))
              ∧ grandStart hk hQ hL e q
                      (Projectivization.mk ℂ (famVec L Q k 0) (famVec_ne_zero hk hQ hL 0))
                  ∈ (grandReadout L Q k e).semantics.event (TickReadout.startFact
                    (⟨6 * i + 2, by omega⟩ : Fin (35 + 1 + 9 + 1)) tAq (N2 i))
              ∧ grandStart hk hQ hL e q
                      (Projectivization.mk ℂ (famVec L Q k 0) (famVec_ne_zero hk hQ hL 0))
                  ∈ (grandReadout L Q k e).semantics.event (TickReadout.startFact
                    (⟨6 * i + 3, by omega⟩ : Fin (35 + 1 + 9 + 1)) tBq (N3 i))
              ∧ grandStart hk hQ hL e q
                      (Projectivization.mk ℂ (famVec L Q k 0) (famVec_ne_zero hk hQ hL 0))
                  ∈ (grandReadout L Q k e).semantics.event (TickReadout.startFact
                    (⟨6 * i + 4, by omega⟩ : Fin (35 + 1 + 9 + 1)) tBs (N4 i))
              ∧ grandStart hk hQ hL e q
                      (Projectivization.mk ℂ (famVec L Q k 0) (famVec_ne_zero hk hQ hL 0))
                  ∈ (grandReadout L Q k e).semantics.event (TickReadout.startFact
                    (⟨6 * i + 5, by omega⟩ : Fin (35 + 1 + 9 + 1)) tCs (N5 i)))
            ∧ (∀ x y : Fin 4,
                |gram6
                    (fun i => (N2 i : ℝ) * (2 * Real.pi / (16 / (Q : ℝ)))
                      - (N0 i : ℝ) * (2 * Real.pi / (16 / (Q : ℝ))))
                    (fun i => (N4 i : ℝ) * (2 * Real.pi / (16 / (Q : ℝ)))
                      - (N3 i : ℝ) * (2 * Real.pi / (16 / (Q : ℝ))))
                    (fun i => (N5 i : ℝ) * (2 * Real.pi / (16 / (Q : ℝ)))
                      - (N1 i : ℝ) * (2 * Real.pi / (16 / (Q : ℝ))))
                    (2560 * (Q : ℝ) * k) x y - mink4 x y| ≤ 47 / (100 * (k : ℝ)))
            ∧ (∀ i i' : Fin 6,
                |((N5 i : ℝ) * (2 * Real.pi / (16 / (Q : ℝ)))
                    - (N1 i : ℝ) * (2 * Real.pi / (16 / (Q : ℝ))))
                  - ((N5 i' : ℝ) * (2 * Real.pi / (16 / (Q : ℝ)))
                    - (N1 i' : ℝ) * (2 * Real.pi / (16 / (Q : ℝ))))| ≤ (42 : ℝ) * Q)
            ∧ (2 ≤ k →
                0 < form4 (gram6
                    (fun i => (N2 i : ℝ) * (2 * Real.pi / (16 / (Q : ℝ)))
                      - (N0 i : ℝ) * (2 * Real.pi / (16 / (Q : ℝ))))
                    (fun i => (N4 i : ℝ) * (2 * Real.pi / (16 / (Q : ℝ)))
                      - (N3 i : ℝ) * (2 * Real.pi / (16 / (Q : ℝ))))
                    (fun i => (N5 i : ℝ) * (2 * Real.pi / (16 / (Q : ℝ)))
                      - (N1 i : ℝ) * (2 * Real.pi / (16 / (Q : ℝ))))
                    (2560 * (Q : ℝ) * k)) (Pi.single 0 1) (Pi.single 0 1)
                ∧ ∀ w : Fin 4 → ℝ, w ≠ 0 →
                  form4 (gram6
                    (fun i => (N2 i : ℝ) * (2 * Real.pi / (16 / (Q : ℝ)))
                      - (N0 i : ℝ) * (2 * Real.pi / (16 / (Q : ℝ))))
                    (fun i => (N4 i : ℝ) * (2 * Real.pi / (16 / (Q : ℝ)))
                      - (N3 i : ℝ) * (2 * Real.pi / (16 / (Q : ℝ))))
                    (fun i => (N5 i : ℝ) * (2 * Real.pi / (16 / (Q : ℝ)))
                      - (N1 i : ℝ) * (2 * Real.pi / (16 / (Q : ℝ))))
                    (2560 * (Q : ℝ) * k)) w (Pi.single 0 1) = 0 →
                  form4 (gram6
                    (fun i => (N2 i : ℝ) * (2 * Real.pi / (16 / (Q : ℝ)))
                      - (N0 i : ℝ) * (2 * Real.pi / (16 / (Q : ℝ))))
                    (fun i => (N4 i : ℝ) * (2 * Real.pi / (16 / (Q : ℝ)))
                      - (N3 i : ℝ) * (2 * Real.pi / (16 / (Q : ℝ))))
                    (fun i => (N5 i : ℝ) * (2 * Real.pi / (16 / (Q : ℝ)))
                      - (N1 i : ℝ) * (2 * Real.pi / (16 / (Q : ℝ))))
                    (2560 * (Q : ℝ) * k)) w w < 0))
      ∧ (grandReadout L Q k e).RecordArrives (⟨35 + 1 + 0, by omega⟩ : Fin (35 + 1 + 9 + 1))
          (grandStart hk hQ hL e q
            (Projectivization.mk ℂ (famVec L Q k 0) (famVec_ne_zero hk hQ hL 0)))
          (grandStart hk hQ hL e q
            (Projectivization.mk ℂ (famVec L Q k 1) (famVec_ne_zero hk hQ hL 1)))
          ((6144 * (Q : ℝ) * k - Q) * (1 - 1 / (1000 * k)))
          (6144 * (Q : ℝ) * k + 384 / 2875 * Q + 192 / 14375 * Q)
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
            grandStart hk hQ hL e q
                (Projectivization.mk ℂ (famVec L Q k 0) (famVec_ne_zero hk hQ hL 0))
              ∈ (grandReadout L Q k e).semantics.event (TickReadout.startFact (⟨35 + 1 + 1, by
                  omega⟩ : Fin (35 + 1 + 9 + 1)) tA MA)
            ∧ grandStart hk hQ hL e q
                (Projectivization.mk ℂ (famVec L Q k 0) (famVec_ne_zero hk hQ hL 0))
              ∈ (grandReadout L Q k e).semantics.event (TickReadout.startFact (⟨35 + 1 + 2, by
                  omega⟩ : Fin (35 + 1 + 9 + 1)) tB MB)
            ∧ grandStart hk hQ hL e q
                (Projectivization.mk ℂ (famVec L Q k 0) (famVec_ne_zero hk hQ hL 0))
              ∈ (grandReadout L Q k e).semantics.event (TickReadout.startFact (⟨35 + 1 + 3, by
                  omega⟩ : Fin (35 + 1 + 9 + 1)) tD MD)
            ∧ grandStart hk hQ hL e q
                (Projectivization.mk ℂ (famVec L Q k 0) (famVec_ne_zero hk hQ hL 0))
              ∈ (grandReadout L Q k e).semantics.event (TickReadout.startFact (⟨35 + 1 + 6, by
                  omega⟩ : Fin (35 + 1 + 9 + 1)) sA NA)
            ∧ grandStart hk hQ hL e q
                (Projectivization.mk ℂ (famVec L Q k 0) (famVec_ne_zero hk hQ hL 0))
              ∈ (grandReadout L Q k e).semantics.event (TickReadout.startFact (⟨35 + 1 + 7, by
                  omega⟩ : Fin (35 + 1 + 9 + 1)) sB NB)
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
            grandStart hk hQ hL e q
                (Projectivization.mk ℂ (famVec L Q k 1) (famVec_ne_zero hk hQ hL 1))
              ∈ (grandReadout L Q k e).semantics.event (TickReadout.startFact (⟨35 + 1 + 4, by
                  omega⟩ : Fin (35 + 1 + 9 + 1)) tA MA)
            ∧ grandStart hk hQ hL e q
                (Projectivization.mk ℂ (famVec L Q k 1) (famVec_ne_zero hk hQ hL 1))
              ∈ (grandReadout L Q k e).semantics.event (TickReadout.startFact (⟨35 + 1 + 5, by
                  omega⟩ : Fin (35 + 1 + 9 + 1)) tB MB)
            ∧ grandStart hk hQ hL e q
                (Projectivization.mk ℂ (famVec L Q k 1) (famVec_ne_zero hk hQ hL 1))
              ∈ (grandReadout L Q k e).semantics.event (TickReadout.startFact (⟨35 + 1 + 8, by
                  omega⟩ : Fin (35 + 1 + 9 + 1)) sA NA)
            ∧ grandStart hk hQ hL e q
                (Projectivization.mk ℂ (famVec L Q k 1) (famVec_ne_zero hk hQ hL 1))
              ∈ (grandReadout L Q k e).semantics.event (TickReadout.startFact (⟨35 + 1 + 9, by
                  omega⟩ : Fin (35 + 1 + 9 + 1)) sB NB)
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
  have hQr : (10 : ℝ) ^ 40 * (k : ℝ) ^ 8 ≤ Q := by exact_mod_cast hQ
  have hk8 : (1 : ℝ) ≤ (k : ℝ) ^ 8 := one_le_pow₀ hk1
  have hQ0 : (0 : ℝ) < Q := by nlinarith
  have hTD0 : 0 ≤ 6144 * (Q : ℝ) * k + 384 / 2875 * Q + 192 / 14375 * Q := by positivity
  obtain ⟨N₁, ⟨e₁⟩⟩ := exists_equiv_fin_succ (ThirteenIdx L)
  obtain ⟨N₂, ⟨e₂⟩⟩ := exists_equiv_fin_succ (OneIdx L)
  obtain ⟨-, hrec, -, -, hax, htr⟩ := torus_record_and_two_groups_one_flow hk hQ hL e₂ q
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro tAp tCp tAq tBq tBs tCs hAp hCp hAq hBq hBs hCs
    obtain ⟨N0, N1, N2, N3, N4, N5, hc, hform, hrest, hsig⟩ :=
      torus_family_six_triangles_one_flow hk hQ hL e₁ hAp hCp hAq hBq hBs hCs
        (fun _ => ((((1 / 12 : ℝ) : AddCircle (1 : ℝ))), (0 : AddCircle (1 : ℝ))))
        (fun _ => nearStart_start (by positivity)) 1 (by
          rw [OneMemClass.coe_one, sub_self, norm_zero]
          positivity)
    exact ⟨N0, N1, N2, N3, N4, N5,
      fun i => ⟨grand_fact_left hk hQ hL e q e₁ ⟨6 * i + 0, by omega⟩ _ (hc i).1,
        grand_fact_left hk hQ hL e q e₁ ⟨6 * i + 1, by omega⟩ _ (hc i).2.1,
        grand_fact_left hk hQ hL e q e₁ ⟨6 * i + 2, by omega⟩ _ (hc i).2.2.1,
        grand_fact_left hk hQ hL e q e₁ ⟨6 * i + 3, by omega⟩ _ (hc i).2.2.2.1,
        grand_fact_left hk hQ hL e q e₁ ⟨6 * i + 4, by omega⟩ _ (hc i).2.2.2.2.1,
        grand_fact_left hk hQ hL e q e₁ ⟨6 * i + 5, by omega⟩ _ (hc i).2.2.2.2.2⟩,
      hform, hrest, hsig⟩
  · exact TickReadout.recordArrives_of_facts _ _ hTD0
      (grand_fact_right hk hQ hL e q e₂ (0 : Fin (9 + 1)) _ (hrec.2.2.2.2.1 _ le_rfl).1)
      (grand_fact_right hk hQ hL e q e₂ (0 : Fin (9 + 1)) _ hrec.1)
      (grand_fact_right hk hQ hL e q e₂ (0 : Fin (9 + 1)) _ hrec.2.1)
  · intro tA tB tD sA sB a1 a2 b1 b2 d1 d2 c1 c2 f1 f2
    obtain ⟨MA, MB, MD, NA, NB, g1, g2, g3, g4, g5, r1, r2, r3⟩ :=
      hax a1 a2 b1 b2 d1 d2 c1 c2 f1 f2
    exact ⟨MA, MB, MD, NA, NB,
      grand_fact_right hk hQ hL e q e₂ (1 : Fin (9 + 1)) _ g1,
      grand_fact_right hk hQ hL e q e₂ (2 : Fin (9 + 1)) _ g2,
      grand_fact_right hk hQ hL e q e₂ (3 : Fin (9 + 1)) _ g3,
      grand_fact_right hk hQ hL e q e₂ (6 : Fin (9 + 1)) _ g4,
      grand_fact_right hk hQ hL e q e₂ (7 : Fin (9 + 1)) _ g5, r1, r2, r3⟩
  · intro tA tB sA sB a1 a2 b1 b2 c1 c2 f1 f2
    obtain ⟨MA, MB, NA, NB, g1, g2, g3, g4, r1, r2⟩ := htr a1 a2 b1 b2 c1 c2 f1 f2
    exact ⟨MA, MB, NA, NB,
      grand_fact_right hk hQ hL e q e₂ (4 : Fin (9 + 1)) _ g1,
      grand_fact_right hk hQ hL e q e₂ (5 : Fin (9 + 1)) _ g2,
      grand_fact_right hk hQ hL e q e₂ (8 : Fin (9 + 1)) _ g3,
      grand_fact_right hk hQ hL e q e₂ (9 : Fin (9 + 1)) _ g4, r1, r2⟩

end Main

end CSD.RecordLayer

end
