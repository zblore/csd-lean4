/-
Copyright (c) 2026 Zayn Blore. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zayn Blore
-/
module

public import CsdLean4.RecordLayer.MetricAndSpeedOneArena

/-!
# One clock read by the metric's pointers and by the messenger's

**Category:** 7-SigmaLayer (the record layer). The author's programme "Completion of emergent
spacetime and resolution of locality" (2026-12-27), SP3, task 5; BACKLOG #448 block (6),
item (d); `specs/operational-spacetime-architecture.md` §10. No new assumption.

In `torus_metric_and_speed_one_arena` (`RecordLayer/MetricAndSpeedOneArena.lean`) the clocks
of the six triangles and the clocks that the messenger passes are different clocks of one
flow. Here one clock is in both. The thirteen clocks of the triangles are placed `10592 Q k`
sites along the first axis from where they are in `sixClockRays`; the triangle's clock going
out along the first axis then starts at `8192 Q k`, and the messenger from the origin passes
it near the flow time `5120 Q k`, at the site `20480 Q k`. A forty-seventh pointer is gated by
"the messenger is not near this clock" times this clock's level swap, with no offset between
the two sites. The same clock's level swap is read by the triangle's pointers `0` and `2`.

* `crossEquiv`, `prodRay_crossEquiv`, `crossCopyEquiv`, `crossCopy_ray`,
  ★★ `freeShift_cross_copy` — an observable of the messenger and one of the copies, read on
  the composite of all the copies and the messenger's arena: along the uncoupled orbit from
  the product ray its pointer's displacement is that for those two systems alone;
* `reindex_gateOp_fst_shifted`, ★ `freeShift_gateOp_fst_placed` — a clock placed at a site,
  with the gate that has no offset, against the clock at the origin with the offset in the
  gate;
* `shClockRayN`, `shClockRays`, `clockRayN_shifted`, ★ `freeShift_sixGates_shifted` — the
  thirteen clocks moved together: every triangle's pointer is displaced as before;
* `shGate`, `shStrength`, `shDynamics`, `shReadout`, `shRay`, `shStart`, `sh_pointer`;
* `sh_shift_left`, `sh_shift_right`, `sh_shift_cross` — each pointer's displacement;
* ★★ `shared_fact_left`, `shared_fact_right`, `shared_fact_cross`;
* ★★★ `torus_shared_clock_one_arena` — **in one arena of forty-seven pointers and one energy,
  from the prepared start: the statements of `torus_metric_and_speed_one_arena`, and the
  pointer of the messenger's gate with the triangle's outgoing clock has a tick count at the
  messenger's passage, a recorded fact of the same run, which with the next moving clock's
  gives the rate `2J` within `4/(11 k)`.**

## Exact scope

* **Prepared starts on the fibre where every pointer's profile vanishes**, a null set. There
  no pointer acts back on the carrier, and every count is carried over by equality of the
  pointers' angles at every time. From starts of non-zero volume the statement is
  `torus_shared_clock_open_starts` of `RecordLayer/SharedClockOpenStarts.lean`.
* **No new estimate.** The count of the forty-seventh pointer is the count of
  `torus_family_moving_count` for the moving clock started at `8192 Q k`: on the fibre its
  angle equals the angle of the pointer of that clock in the limiting-speed half at every
  time.
* **The shared clock is one carrier factor**: copy `1` of the thirteen, with one matrix
  `famClockH` in the energy. Three pointers are gated on its level swap: two of the first
  triangle (near the resting clock at `1000 Q k`, near the returning clock at `3560 Q k`) and
  the messenger's (near `5120 Q k`). The limiting-speed half keeps its own nine clocks too.
* **The thirteen clocks are moved together** by `10592 Q k` sites along the first axis. The
  triangles' gates compare two clocks' sites and are unchanged by that; the form is the same.
* **One shared clock.** The second reading that gives the rate is of a clock of the
  limiting-speed half, not of a triangle.
* **Supplied**: the displacement `10592 Q k`, which puts the outgoing clock on the
  messenger's path; the places and the reading windows, as in the two halves.

References: `specs/future-work.md` (records to spacetime); `specs/BACKLOG.md` #448, #447;
`specs/operational-spacetime-architecture.md` (§10);
`specs/unified-record-spacetime-plan.md` (UA-25, UD-392, UD-515, UD-531);
`RecordLayer/MetricAndSpeedOneArena.lean` (`torus_metric_and_speed_one_arena`,
`grandH`, `grandGate`); `RecordLayer/JoinedArenas.lean` (`soloRun`, `soloRun_pointer`,
`freeShift_one_kronecker`); `RecordLayer/CopiesCarrier.lean` (`copiesExt`, `copiesRay_ext`,
`freeShift_copies_pair`); `RecordLayer/UnifiedPlacedStart.lean` (`freeShift_gateOp_placed`,
`freeShift_reindex_self`); `RecordLayer/ClockReadingTrianglePlacedClocks.lean`
(`placedRay`, `freeShift_clocksNearGate_placed`); `RecordLayer/TorusOneArenaRecord.lean`
(`one_shift_mov1`, `torus_record_and_two_groups_one_flow`).
-/

@[expose] public section

noncomputable section

open CSD.SigmaLayer
open CSD.CV CSD.LF4 CSD.LF2 Projectivization Matrix.UnitaryGroup MeasureTheory NormedSpace Set
open scoped Manifold ContDiff Matrix Matrix.Norms.L2Operator LinearAlgebra.Projectivization
open scoped Topology Kronecker RealInnerProductSpace

namespace CSD.RecordLayer

/-! ### An observable of the messenger and one copy -/

section Cross

universe u

variable (M : Type*) (X : Type u) (C T : Type*)

/-- The relabelling that brings the first system of the second pair and the first system of
the first pair to the front. -/
def crossEquiv : (M × X) × (C × T) ≃ (X × C) × (M × T) where
  toFun s := ((s.1.2, s.2.1), (s.1.1, s.2.2))
  invFun t := ((t.2.1, t.1.1), (t.1.2, t.2.2))
  left_inv _ := rfl
  right_inv _ := rfl

variable {M X C T} [Fintype M] [Fintype X] [Fintype C] [Fintype T]

theorem prodRay_crossEquiv (m : GenArena M) (x : GenArena X) (c : GenArena C)
    (r : GenArena T) :
    idxArenaEquiv (crossEquiv M X C T) (prodRay (prodRay m x) (prodRay c r))
      = prodRay (prodRay x c) (prodRay m r) := by
  induction m using Projectivization.ind with | h u hu
  induction x using Projectivization.ind with | h v hv
  induction c using Projectivization.ind with | h w hw
  induction r using Projectivization.ind with | h y hy
  simp only [prodRay_mk, idxArenaEquiv_mk]
  refine (Projectivization.mk_eq_mk_iff' ℂ _ _ _ _).mpr ⟨1, ?_⟩
  rw [one_smul]
  refine PiLp.ext fun t => ?_
  change v t.1.1 * w t.1.2 * (u t.2.1 * y t.2.2) = u t.2.1 * v t.1.1 * (w t.1.2 * y t.2.2)
  ring

variable (M X T) in
/-- **The relabelling that brings the messenger and copy `a` of `n + 1` to the front.** -/
def crossCopyEquiv (n : ℕ) (a : Fin (n + 1)) :
    (M × X) × (CopiesIdx X n × T) ≃ CopiesIdx X (n + 1) × (M × T) :=
  (crossEquiv M X (CopiesIdx X n) T).trans
    (Equiv.prodCongr (copiesExt X n a) (Equiv.refl (M × T)))

/-- ★ The messenger, copy `a`, the other copies and the messenger's other systems,
relabelled, is the product of all the copies and the messenger's arena. -/
theorem crossCopy_ray (n : ℕ) (a : Fin (n + 1)) (p : Fin (n + 1) → GenArena X)
    (m : GenArena M) (r : GenArena T) :
    idxArenaEquiv (crossCopyEquiv M X T n a)
        (prodRay (prodRay m (p a)) (prodRay (copiesRay n (a.removeNth p)) r))
      = prodRay (copiesRay (n + 1) p) (prodRay m r) := by
  rw [crossCopyEquiv, idxArenaEquiv_trans, prodRay_crossEquiv, idxArenaEquiv_prodCongr_prodRay,
    idxArenaEquiv_refl, copiesRay_ext]

variable [DecidableEq M] [DecidableEq X] [DecidableEq T]

/-- ★★ **An observable of the messenger and one copy, read on the whole.** Along the
uncoupled orbit from the product ray its pointer's displacement is that for those two systems
alone. -/
theorem freeShift_cross_copy {HX : Matrix X X ℂ} {HM : Matrix M M ℂ} {HT : Matrix T T ℂ}
    (hX : HX.IsHermitian) (hM : HM.IsHermitian) (hT : HT.IsHermitian)
    (G : Matrix (M × X) (M × X) ℂ) (z : ℝ) (n : ℕ) (a : Fin (n + 1))
    (p : Fin (n + 1) → GenArena X) (m : GenArena M) (r : GenArena T) (t : ℝ) :
    freeShift (compositeH_isHermitian (copiesH_isHermitian hX (n + 1))
          (compositeH_isHermitian hM hT))
        (pairObs (crossCopyEquiv M X T n a) G) z
        (prodRay (copiesRay (n + 1) p) (prodRay m r)) t
      = freeShift (compositeH_isHermitian hM hX) G z (prodRay m (p a)) t := by
  simp only [freeShift,
    arenaKick_idxFreeU_composite (copiesH_isHermitian hX (n + 1)) (compositeH_isHermitian hM hT),
    arenaKick_idxFreeU_composite hM hT, arenaKick_idxFreeU_composite hM hX,
    arenaKick_idxFreeU_copies hX]
  exact congrArg (fun x => -2 * z * x) (intervalIntegral.integral_congr fun u _ =>
    arenaObs_pairObs_of_eq _ G
      (crossCopy_ray n a (fun i => arenaKick (idxFreeU hX u) (p i)) _ _))

end Cross

/-! ### A placed clock against the messenger -/

section Placed

variable {ι S S' : Type*} [Fintype ι] [DecidableEq ι] [Fintype S] [DecidableEq S]
  [Fintype S'] [DecidableEq S'] {L : ℕ} [NeZero L]

/-- **The messenger's gate with the offset `x₀ + b`, translated by `b` on the clock, is the
gate with the offset `x₀`.** -/
theorem reindex_gateOp_fst_shifted (w : ι → ℝ) (x₀ b : ι → ZMod L) :
    Matrix.reindex
        (Equiv.prodCongr (Equiv.refl ((ι → ZMod L) × S')) (siteShiftEquiv (S := S) b))
        (Equiv.prodCongr (Equiv.refl ((ι → ZMod L) × S')) (siteShiftEquiv (S := S) b))
        (gateOp (Prod.fst : (ι → ZMod L) × S' → ι → ZMod L)
          (shiftedDeviceSiteD (S := S) (x₀ + b))
          (fun k' k'' => ¬ torusNear L w k' k'') (levelSwap ((ι → ZMod L) × S)))
      = gateOp (Prod.fst : (ι → ZMod L) × S' → ι → ZMod L)
          (shiftedDeviceSiteD (S := S) x₀)
          (fun k' k'' => ¬ torusNear L w k' k'') (levelSwap ((ι → ZMod L) × S)) := by
  have hY := reindex_siteShiftEquiv_levelSwap (S := S) b
  ext ⟨u, v⟩ ⟨u', v'⟩
  have hY' := congrFun (congrFun hY v) v'
  simp only [Matrix.reindex_apply, Matrix.submatrix_apply] at hY'
  have hr : v.1.1 - b + (x₀ + b) = v.1.1 + x₀ := by abel
  simp only [Matrix.reindex_apply, Matrix.submatrix_apply, gateOp, coincProj,
    Matrix.diagonal_mul, Equiv.prodCongr_symm, Equiv.prodCongr_apply, Matrix.kroneckerMap_apply,
    Matrix.one_apply, Prod.map_apply, hY', Equiv.refl_symm, Equiv.refl_apply]
  simp only [siteShiftEquiv_symm_apply, shiftedDeviceSiteD, hr]
  congr!

variable {α : ι → Matrix S S ℂ} {β : Matrix S S ℂ}

/-- ★ **A clock placed on the lattice, against the messenger.** The pointer of the
messenger's gate with the offset `x₀`, from the clock translated by `b`, has the displacement
of the pointer of the gate with the offset `x₀ + b` from the clock untranslated. -/
theorem freeShift_gateOp_fst_placed {HM : Matrix ((ι → ZMod L) × S') ((ι → ZMod L) × S') ℂ}
    (hM : HM.IsHermitian) {J μ₀ μ₁ : ℝ}
    (hD : (deviceHamD (L := L) α β J μ₀ μ₁).IsHermitian) (w : ι → ℝ) (x₀ b : ι → ZMod L)
    (z : ℝ) (m : GenArena ((ι → ZMod L) × S')) (q : GenArena (((ι → ZMod L) × S) × Fin 2))
    (t : ℝ) :
    freeShift (compositeH_isHermitian hM hD)
        (gateOp (Prod.fst : (ι → ZMod L) × S' → ι → ZMod L) (shiftedDeviceSiteD (S := S) x₀)
          (fun k' k'' => ¬ torusNear L w k' k'') (levelSwap ((ι → ZMod L) × S))) z
        (prodRay m (idxArenaEquiv (siteShiftEquiv b) q)) t
      = freeShift (compositeH_isHermitian hM hD)
          (gateOp (Prod.fst : (ι → ZMod L) × S' → ι → ZMod L)
            (shiftedDeviceSiteD (S := S) (x₀ + b))
            (fun k' k'' => ¬ torusNear L w k' k'') (levelSwap ((ι → ZMod L) × S))) z
          (prodRay m q) t := by
  have h := idxArenaEquiv_prodCongr_prodRay (Equiv.refl ((ι → ZMod L) × S'))
    (siteShiftEquiv (S := S) b) m q
  rw [idxArenaEquiv_refl] at h
  rw [← h, ← reindex_gateOp_fst_shifted w x₀ b]
  exact freeShift_reindex_self _ _ (by
    rw [reindex_prodCongr_compositeH, reindex_siteShiftEquiv_deviceHamD]
    rfl) _ _ _ _

end Placed

/-! ### The thirteen clocks, moved together -/

section Shifted

variable {L : ℕ} [NeZero L] {Q k : ℕ} (hk : 1 ≤ k) (hQ : 10 ^ 40 * k ^ 8 ≤ Q)
  (hL : L = 65536 * Q * k)

/-- **The displacement of the thirteen clocks**: `10592 Q k` sites along the first axis. -/
def shVec : Fin 3 → ℤ := ![10592, 0, 0]

/-- **The thirteen clocks moved by `shVec`, by number**, as `clockRayN`. -/
def shClockRayN (m : ℕ) : GenArena (ChartIdx L) :=
  if m = 0 then placedRay L Q k (0 + shVec) (famRay hk hQ hL 0)
  else if m % 2 = 1 then
    placedRay L Q k ((fun l => -800 * sixDirN ((m - 1) / 2) l) + shVec)
      (famRay hk hQ hL (dirLo Q (sixDirN ((m - 1) / 2))))
  else
    placedRay L Q k ((fun l => 4896 * sixDirN ((m - 2) / 2) l) + shVec)
      (famRay hk hQ hL (dirLo Q (-sixDirN ((m - 2) / 2))))

/-- **The thirteen clocks, moved together.** -/
def shClockRays : Fin (11 + 2) → GenArena (ChartIdx L) := fun x => shClockRayN hk hQ hL x.val

/-- Each clock and the moved clock are one ray placed at two sites that differ by `shVec`. -/
theorem clockRayN_shifted (m : ℕ) :
    ∃ (c : Fin 3 → ℤ) (r : GenArena (ChartIdx L)),
      clockRayN hk hQ hL m = placedRay L Q k c r
        ∧ shClockRayN hk hQ hL m = placedRay L Q k (c + shVec) r := by
  unfold clockRayN shClockRayN
  split_ifs
  · exact ⟨_, _, rfl, rfl⟩
  · exact ⟨_, _, rfl, rfl⟩
  · exact ⟨_, _, rfl, rfl⟩

set_option synthInstance.maxSize 4096 in
/-- ★ **Every triangle's pointer is displaced as before the clocks were moved.** -/
theorem freeShift_sixGates_shifted (j : ℕ) (z t : ℝ) :
    freeShift (copiesH_isHermitian (famClockH_isHermitian L Q k) (11 + 2)) (sixGates L k j) z
        (copiesRay (11 + 2) (shClockRays hk hQ hL)) t
      = freeShift (copiesH_isHermitian (famClockH_isHermitian L Q k) (11 + 2)) (sixGates L k j)
          z (copiesRay (11 + 2) (sixClockRays hk hQ hL)) t := by
  have hDev := famClockH_isHermitian L Q k
  obtain ⟨c₁, r₁, h1, h1'⟩ := clockRayN_shifted hk hQ hL (kA (j / 6) (j % 6)).val
  obtain ⟨c₂, r₂, h2, h2'⟩ :=
    clockRayN_shifted hk hQ hL ((kA (j / 6) (j % 6)).succAbove (kB (j / 6) (j % 6))).val
  rw [sixGates, freeShift_copies_pair hDev (clocksNearGate L k) z 11 _ _ _ t,
    freeShift_copies_pair hDev (clocksNearGate L k) z 11 _ _ _ t]
  show freeShift _ _ z (prodRay (shClockRayN hk hQ hL _) (shClockRayN hk hQ hL _)) t
    = freeShift _ _ z (prodRay (clockRayN hk hQ hL _) (clockRayN hk hQ hL _)) t
  rw [h1, h1', h2, h2', freeShift_clocksNearGate_placed hDev,
    freeShift_clocksNearGate_placed hDev, add_sub_add_right_eq_sub]

/-- The moved outgoing clock along the first axis is the family's moving clock placed at
`8192 Q k` on that axis. -/
theorem shClockRays_one :
    shClockRays hk hQ hL 1 = placedRay L Q k ![8192, 0, 0] (famDevRay hk hQ hL) := by
  have hlo : dirLo Q (sixDirN ((1 - 1) / 2)) = fastLo Q 0 := by
    funext l
    fin_cases l <;> simp [dirLo, sixDirN, sixDir, fastLo, fastMult, isoDir]
  have hc : ((fun l => -800 * sixDirN ((1 - 1) / 2) l) + shVec : Fin 3 → ℤ) = ![8192, 0, 0] := by
    funext l
    fin_cases l <;> simp [sixDirN, sixDir, shVec]
  have h1 : ¬ ((1 : ℕ) = 0) := one_ne_zero
  have h2 : (1 : ℕ) % 2 = 1 := rfl
  show shClockRayN hk hQ hL 1 = _
  simp only [shClockRayN, h1, h2, ↓reduceIte]
  rw [hc, hlo]

end Shifted

/-! ### The arena -/

section Arena

variable (L : ℕ) [NeZero L] (Q k : ℕ)

omit [NeZero L] in
theorem grandH_isHermitian : (grandH L Q k).IsHermitian :=
  compositeH_isHermitian (copiesH_isHermitian (famClockH_isHermitian L Q k) (11 + 2))
    (oneH_isHermitian L Q k)

set_option synthInstance.maxSize 4096 in
/-- **The messenger's gate with the triangles' outgoing clock**: "the messenger is not within
`π/(20000 k)` on every axis of copy `1` of the thirteen" times that copy's level swap, with no
offset between the two sites. -/
def shCross : Matrix (GrandIdx L) (GrandIdx L) ℂ :=
  pairObs (crossCopyEquiv (MsgIdx L) (ChartIdx L) (OneTail L) 12 1) (famMovGate L Q k 0)

/-- **The forty-seven observables**: the forty-six of the joined arena, then the messenger's
gate with the triangles' outgoing clock. -/
def shGate (j : ℕ) : Matrix (GrandIdx L) (GrandIdx L) ℂ :=
  if j = 46 then shCross L Q k else grandGate L Q k j

/-- **The forty-seven strengths**; the last is a moving clock's, `16/(10 Q)`. -/
def shStrength (j : ℕ) : ℝ := if j = 46 then 16 / (10 * (Q : ℝ)) else grandStrength Q j

variable {L}

set_option synthInstance.maxSize 4096 in
theorem shGate_isHermitian (j : ℕ) : (shGate L Q k j).IsHermitian := by
  unfold shGate
  split_ifs
  · exact pairObs_isHermitian _ (famMovGate_isHermitian Q k 0)
  · exact joinGate_isHermitian (sixGates_isHermitian k) (oneGate_isHermitian Q k) 35 j

variable (L)

/-- **The dynamics of the arena with the shared clock**: one energy. -/
abbrev shDynamics {N : ℕ} (e : GrandIdx L ≃ Fin (N + 1)) : ConstraintDynamics (Tower N 46) :=
  towerDynamics (Matrix.reindex e e (grandH L Q k))
    (fun j => Matrix.reindex e e (shGate L Q k j))
    (f := fun j => scaledTrainF (shStrength Q j))
    (fun j => scaledTrainF_periodic (shStrength Q j))
    (fun j => contDiff_scaledTrainF (shStrength Q j)) 46

/-- **The tick readout of the forty-seven pointers.** -/
abbrev shReadout {N : ℕ} (e : GrandIdx L ≃ Fin (N + 1)) :
    TickReadout (shDynamics L Q k e) (Fin (46 + 1)) :=
  towerReadout (Matrix.reindex e e (grandH L Q k))
    (fun j => Matrix.reindex e e (shGate L Q k j))
    (f := fun j => scaledTrainF (shStrength Q j))
    (fun j => scaledTrainF_periodic (shStrength Q j))
    (fun j => contDiff_scaledTrainF (shStrength Q j)) 46

end Arena

section Facts

variable {L : ℕ} [NeZero L] {Q k : ℕ} (hk : 1 ≤ k) (hQ : 10 ^ 40 * k ^ 8 ≤ Q)
  (hL : L = 65536 * Q * k) {N : ℕ} (e : GrandIdx L ≃ Fin (N + 1)) (q : GenArena (Fin 1))

/-- **The carrier's prepared ray**: the thirteen moved clocks, the messenger's ray `m`, its
nine clocks. -/
abbrev shRay (m : GenArena (MsgIdx L)) : GenArena (GrandIdx L) :=
  prodRay (copiesRay (11 + 2) (shClockRays hk hQ hL)) (oneRay hk hQ hL q m)

/-- **A prepared start of the arena with the shared clock**: every pointer at `(1/12, 0)`. -/
def shStart (m : GenArena (MsgIdx L)) : Tower N 46 :=
  gatedStart N 46 (idxArenaEquiv e (shRay hk hQ hL q m))
    (fun _ => ((((1 / 12 : ℝ) : AddCircle (1 : ℝ))), (0 : AddCircle (1 : ℝ))))

set_option synthInstance.maxSize 4096 in
/-- ★ **The pointers from a prepared start.** Pointer `j` is at
`pshift (freeShift G_j (−c_j))` of `(1/12, 0)` along the carrier's uncoupled orbit. -/
theorem sh_pointer (m : GenArena (MsgIdx L)) (t : ℝ) (j : Fin (46 + 1)) :
    towerPointers N 46 ((shDynamics L Q k e).flow t (shStart hk hQ hL e q m)) j
      = pshift (freeShift (grandH_isHermitian L Q k) (shGate L Q k j) (-(shStrength Q j))
          (shRay hk hQ hL q m) t)
          ((((1 / 12 : ℝ) : AddCircle (1 : ℝ))), (0 : AddCircle (1 : ℝ))) :=
  soloRun_pointer e (grandH_isHermitian L Q k) (shGate_isHermitian Q k) (shStrength Q) 46
    (shRay hk hQ hL q m) t j

set_option synthInstance.maxSize 4096 in
/-- A triangle's pointer: its displacement is that in the run of the six triangles alone. -/
theorem sh_shift_left (j : ℕ) (hj : j ≤ 35) (m : GenArena (MsgIdx L)) (z t : ℝ) :
    freeShift (grandH_isHermitian L Q k) (shGate L Q k j) z (shRay hk hQ hL q m) t
      = freeShift (copiesH_isHermitian (famClockH_isHermitian L Q k) (11 + 2))
          (sixGates L k j) z (copiesRay (11 + 2) (sixClockRays hk hQ hL)) t := by
  have eG : shGate L Q k j = sixGates L k j ⊗ₖ (1 : Matrix (OneIdx L) (OneIdx L) ℂ) := by
    have h46 : j ≠ 46 := by omega
    simp [shGate, joinGate, hj, h46]
  rw [eG]
  exact (freeShift_kronecker_one
    (copiesH_isHermitian (famClockH_isHermitian L Q k) (11 + 2)) (oneH_isHermitian L Q k)
    (sixGates L k j) z _ (oneRay hk hQ hL q m) t).trans
    (freeShift_sixGates_shifted hk hQ hL j z t)

set_option synthInstance.maxSize 4096 in
/-- A pointer of the limiting-speed half: its displacement is that in that arena alone. -/
theorem sh_shift_right (i : ℕ) (hi : i ≤ 9) (m : GenArena (MsgIdx L)) (z t : ℝ) :
    freeShift (grandH_isHermitian L Q k) (shGate L Q k (36 + i)) z (shRay hk hQ hL q m) t
      = freeShift (oneH_isHermitian L Q k) (oneGate L Q k i) z (oneRay hk hQ hL q m) t := by
  have eG : shGate L Q k (36 + i)
      = (1 : Matrix (ThirteenIdx L) (ThirteenIdx L) ℂ) ⊗ₖ oneGate L Q k i := by
    have h46 : 36 + i ≠ 46 := by omega
    have h35 : ¬ (36 + i ≤ 35) := by omega
    have hs : 36 + i - (35 + 1) = i := by omega
    simp [shGate, joinGate, h46, h35, hs]
  rw [eG]
  exact freeShift_one_kronecker
    (copiesH_isHermitian (famClockH_isHermitian L Q k) (11 + 2)) (oneH_isHermitian L Q k)
    (oneGate L Q k i) z _ (oneRay hk hQ hL q m) t

set_option synthInstance.maxSize 4096 in
/-- ★★ **The messenger's pointer on the triangles' outgoing clock**: its displacement is that
for the messenger and the family's moving clock started at `8192 Q k`, alone. -/
theorem sh_shift_cross (m : GenArena (MsgIdx L)) (z t : ℝ) :
    freeShift (grandH_isHermitian L Q k) (shGate L Q k 46) z (shRay hk hQ hL q m) t
      = freeShift (compositeH_isHermitian (famMsgH_isHermitian L k)
            (famClockH_isHermitian L Q k))
          (famMovGate L Q k ![8192, 0, 0]) z (prodRay m (famDevRay hk hQ hL)) t := by
  have eG : shGate L Q k 46 = shCross L Q k := by simp [shGate]
  have hs : famMovSite L Q k 0 + famMovSite L Q k ![8192, 0, 0]
      = famMovSite L Q k ![8192, 0, 0] := by
    funext l
    simp [famMovSite]
  rw [eG]
  refine (freeShift_cross_copy (famClockH_isHermitian L Q k) (famMsgH_isHermitian L k)
    (oneTailH_isHermitian L Q k) (famMovGate L Q k 0) z 12 1 (shClockRays hk hQ hL) m
    (oneTailRay hk hQ hL q) t).trans ?_
  rw [shClockRays_one]
  refine (freeShift_gateOp_fst_placed (famMsgH_isHermitian L k)
    (famClockH_isHermitian L Q k) _ (famMovSite L Q k 0) (famMovSite L Q k ![8192, 0, 0]) z m
    (famDevRay hk hQ hL) t).trans ?_
  rw [hs]

theorem shStrength_left (j : ℕ) (hj : j ≤ 35) : shStrength Q j = 16 / (10 * (Q : ℝ)) := by
  have h46 : j ≠ 46 := by omega
  simp [shStrength, joinStrength, hj, h46]

theorem shStrength_right (i : ℕ) (hi : i ≤ 9) : shStrength Q (36 + i) = oneStrength Q i := by
  have h46 : 36 + i ≠ 46 := by omega
  have h35 : ¬ (36 + i ≤ 35) := by omega
  have hs : 36 + i - (35 + 1) = i := by omega
  simp [shStrength, joinStrength, h46, h35, hs]

theorem shStrength_cross : shStrength Q 46 = 16 / (10 * (Q : ℝ)) := by simp [shStrength]

set_option synthInstance.maxSize 4096 in
/-- ★★ **A tick count of the six triangles' run is a recorded fact of the arena with the
shared clock.** -/
theorem shared_fact_left {N₁ : ℕ} (e₁ : ThirteenIdx L ≃ Fin (N₁ + 1)) (j : Fin (35 + 1))
    (m : GenArena (MsgIdx L)) {T : ℝ} {n : ℕ}
    (h : IsPtrCount (sixTrianglesRun hk hQ hL e₁ 1
      (fun _ => ((((1 / 12 : ℝ) : AddCircle (1 : ℝ))), (0 : AddCircle (1 : ℝ))))) j T n) :
    shStart hk hQ hL e q m ∈ (shReadout L Q k e).semantics.event
      (TickReadout.startFact (⟨j, by omega⟩ : Fin (46 + 1)) T n) := by
  rw [TickReadout.mem_event_startFact]
  have e6 : sixTrianglesRun hk hQ hL e₁ 1
        (fun _ => ((((1 / 12 : ℝ) : AddCircle (1 : ℝ))), (0 : AddCircle (1 : ℝ))))
      = soloRun e₁ (copiesH (famClockH L Q k) (11 + 2)) (sixGates L k)
          (fun _ => 16 / (10 * (Q : ℝ))) 35 (copiesRay (11 + 2) (sixClockRays hk hQ hL)) := by
    unfold sixTrianglesRun soloRun
    rw [arenaKick_one]
  rw [IsPtrCount, e6] at h
  refine (isTickCount_congr_proj (π₁ := fun x : Tower N₁ 35 => towerPointers N₁ 35 x j)
    (π₂ := fun x : Tower N 46 => towerPointers N 46 x ⟨j, by omega⟩) (fun s => ?_) T n).1 h
  show towerPointers N₁ 35 (soloRun e₁ _ _ _ 35 _ s) j
    = towerPointers N 46 ((shDynamics L Q k e).flow s (shStart hk hQ hL e q m)) ⟨j, by omega⟩
  rw [sh_pointer, soloRun_pointer e₁
    (copiesH_isHermitian (famClockH_isHermitian L Q k) (11 + 2)) (sixGates_isHermitian k) _ 35
    _ s j]
  show _ = pshift (freeShift _ (shGate L Q k j) (-(shStrength Q j)) _ s) _
  rw [sh_shift_left hk hQ hL q j (by omega), shStrength_left j (by omega)]

set_option synthInstance.maxSize 4096 in
/-- ★★ **A recorded fact of the limiting-speed arena is a recorded fact of the arena with the
shared clock.** -/
theorem shared_fact_right {N₂ : ℕ} (e₂ : OneIdx L ≃ Fin (N₂ + 1)) (j : Fin (9 + 1))
    (m : GenArena (MsgIdx L)) {T : ℝ} {n : ℕ}
    (h : oneStart e₂ (oneRay hk hQ hL q m)
      ∈ (oneReadout L Q k e₂).semantics.event (TickReadout.startFact j T n)) :
    shStart hk hQ hL e q m ∈ (shReadout L Q k e).semantics.event
      (TickReadout.startFact (⟨36 + j, by omega⟩ : Fin (46 + 1)) T n) := by
  rw [TickReadout.mem_event_startFact] at h ⊢
  refine (isTickCount_congr_proj (π₁ := fun x : Tower N₂ 9 => towerPointers N₂ 9 x j)
    (π₂ := fun x : Tower N 46 => towerPointers N 46 x ⟨36 + j, by omega⟩) (fun s => ?_)
    T n).1 h
  show towerPointers N₂ 9 ((oneDynamics L Q k e₂).flow s (oneStart e₂ (oneRay hk hQ hL q m))) j
    = towerPointers N 46 ((shDynamics L Q k e).flow s (shStart hk hQ hL e q m))
      ⟨36 + j, by omega⟩
  rw [sh_pointer, one_pointer]
  show _ = pshift (freeShift _ (shGate L Q k (36 + j)) (-(shStrength Q (36 + j))) _ s) _
  rw [sh_shift_right hk hQ hL q j (by omega), shStrength_right j (by omega)]

set_option synthInstance.maxSize 4096 in
/-- ★★ **The messenger's pointer on the triangles' outgoing clock has the tick counts of the
pointer of the moving clock started at `8192 Q k`**, in the same run. -/
theorem shared_fact_cross (m : GenArena (MsgIdx L)) {T : ℝ} {n : ℕ}
    (h : shStart hk hQ hL e q m ∈ (shReadout L Q k e).semantics.event
      (TickReadout.startFact (⟨36 + 6, by omega⟩ : Fin (46 + 1)) T n)) :
    shStart hk hQ hL e q m ∈ (shReadout L Q k e).semantics.event
      (TickReadout.startFact (⟨46, by omega⟩ : Fin (46 + 1)) T n) := by
  rw [TickReadout.mem_event_startFact] at h ⊢
  refine (isTickCount_congr_proj
    (π₁ := fun x : Tower N 46 => towerPointers N 46 x ⟨36 + 6, by omega⟩)
    (π₂ := fun x : Tower N 46 => towerPointers N 46 x ⟨46, by omega⟩) (fun s => ?_) T n).1 h
  show towerPointers N 46 ((shDynamics L Q k e).flow s (shStart hk hQ hL e q m))
      ⟨36 + 6, by omega⟩
    = towerPointers N 46 ((shDynamics L Q k e).flow s (shStart hk hQ hL e q m))
      ⟨46, by omega⟩
  rw [sh_pointer, sh_pointer]
  show pshift (freeShift _ (shGate L Q k (36 + 6)) (-(shStrength Q (36 + 6))) _ s) _
    = pshift (freeShift _ (shGate L Q k 46) (-(shStrength Q 46)) _ s) _
  rw [sh_shift_right hk hQ hL q 6 (by omega), shStrength_right 6 (by omega),
    sh_shift_cross hk hQ hL q, shStrength_cross, one_shift_mov1 hk hQ hL q]
  rfl

end Facts

/-! ### The metric and the limiting speed, with one clock in both -/

section Main

variable {L : ℕ} [NeZero L]

set_option maxHeartbeats 3200000 in
set_option synthInstance.maxSize 4096 in
/-- ★★★ **One clock read by the metric's pointers and by the messenger's, one energy.** The
arena of `torus_metric_and_speed_one_arena` with the thirteen clocks of the triangles moved
`10592 Q k` sites along the first axis and a forty-seventh pointer, gated by "the messenger is
not near copy `1` of the thirteen" times that copy's level swap. From the prepared starts `z₀`,
`z₁` (the family's messenger along the first axis, along the second):

1. to 4. *The metric, the record, the speed along and across the motion*, as in
   `torus_metric_and_speed_one_arena`, for this arena. In 1, pointers `0` and `2` read copy
   `1`, the first triangle's outgoing clock.
5. *The shared clock.* In the run from `z₀`, the forty-seventh pointer has a tick count at
   every reading time near `5120 Q k`, a recorded fact of that run, and with the count of
   the moving clock met near `5760 Q k` it gives distance over elapsed clock time within
   `4/(11 k)` of `2 · 2`. -/
theorem torus_shared_clock_one_arena {Q k : ℕ} (hk : 1 ≤ k) (hQ : 10 ^ 40 * k ^ 8 ≤ Q)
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
              shStart hk hQ hL e q
                      (Projectivization.mk ℂ (famVec L Q k 0) (famVec_ne_zero hk hQ hL 0))
                  ∈ (shReadout L Q k e).semantics.event (TickReadout.startFact
                    (⟨6 * i + 0, by omega⟩ : Fin (46 + 1)) tAp (N0 i))
              ∧ shStart hk hQ hL e q
                      (Projectivization.mk ℂ (famVec L Q k 0) (famVec_ne_zero hk hQ hL 0))
                  ∈ (shReadout L Q k e).semantics.event (TickReadout.startFact
                    (⟨6 * i + 1, by omega⟩ : Fin (46 + 1)) tCp (N1 i))
              ∧ shStart hk hQ hL e q
                      (Projectivization.mk ℂ (famVec L Q k 0) (famVec_ne_zero hk hQ hL 0))
                  ∈ (shReadout L Q k e).semantics.event (TickReadout.startFact
                    (⟨6 * i + 2, by omega⟩ : Fin (46 + 1)) tAq (N2 i))
              ∧ shStart hk hQ hL e q
                      (Projectivization.mk ℂ (famVec L Q k 0) (famVec_ne_zero hk hQ hL 0))
                  ∈ (shReadout L Q k e).semantics.event (TickReadout.startFact
                    (⟨6 * i + 3, by omega⟩ : Fin (46 + 1)) tBq (N3 i))
              ∧ shStart hk hQ hL e q
                      (Projectivization.mk ℂ (famVec L Q k 0) (famVec_ne_zero hk hQ hL 0))
                  ∈ (shReadout L Q k e).semantics.event (TickReadout.startFact
                    (⟨6 * i + 4, by omega⟩ : Fin (46 + 1)) tBs (N4 i))
              ∧ shStart hk hQ hL e q
                      (Projectivization.mk ℂ (famVec L Q k 0) (famVec_ne_zero hk hQ hL 0))
                  ∈ (shReadout L Q k e).semantics.event (TickReadout.startFact
                    (⟨6 * i + 5, by omega⟩ : Fin (46 + 1)) tCs (N5 i)))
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
      ∧ (shReadout L Q k e).RecordArrives (⟨35 + 1 + 0, by omega⟩ : Fin (46 + 1))
          (shStart hk hQ hL e q
            (Projectivization.mk ℂ (famVec L Q k 0) (famVec_ne_zero hk hQ hL 0)))
          (shStart hk hQ hL e q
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
            shStart hk hQ hL e q
                (Projectivization.mk ℂ (famVec L Q k 0) (famVec_ne_zero hk hQ hL 0))
              ∈ (shReadout L Q k e).semantics.event (TickReadout.startFact (⟨35 + 1 + 1, by
                  omega⟩ : Fin (46 + 1)) tA MA)
            ∧ shStart hk hQ hL e q
                (Projectivization.mk ℂ (famVec L Q k 0) (famVec_ne_zero hk hQ hL 0))
              ∈ (shReadout L Q k e).semantics.event (TickReadout.startFact (⟨35 + 1 + 2, by
                  omega⟩ : Fin (46 + 1)) tB MB)
            ∧ shStart hk hQ hL e q
                (Projectivization.mk ℂ (famVec L Q k 0) (famVec_ne_zero hk hQ hL 0))
              ∈ (shReadout L Q k e).semantics.event (TickReadout.startFact (⟨35 + 1 + 3, by
                  omega⟩ : Fin (46 + 1)) tD MD)
            ∧ shStart hk hQ hL e q
                (Projectivization.mk ℂ (famVec L Q k 0) (famVec_ne_zero hk hQ hL 0))
              ∈ (shReadout L Q k e).semantics.event (TickReadout.startFact (⟨35 + 1 + 6, by
                  omega⟩ : Fin (46 + 1)) sA NA)
            ∧ shStart hk hQ hL e q
                (Projectivization.mk ℂ (famVec L Q k 0) (famVec_ne_zero hk hQ hL 0))
              ∈ (shReadout L Q k e).semantics.event (TickReadout.startFact (⟨35 + 1 + 7, by
                  omega⟩ : Fin (46 + 1)) sB NB)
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
            shStart hk hQ hL e q
                (Projectivization.mk ℂ (famVec L Q k 1) (famVec_ne_zero hk hQ hL 1))
              ∈ (shReadout L Q k e).semantics.event (TickReadout.startFact (⟨35 + 1 + 4, by
                  omega⟩ : Fin (46 + 1)) tA MA)
            ∧ shStart hk hQ hL e q
                (Projectivization.mk ℂ (famVec L Q k 1) (famVec_ne_zero hk hQ hL 1))
              ∈ (shReadout L Q k e).semantics.event (TickReadout.startFact (⟨35 + 1 + 5, by
                  omega⟩ : Fin (46 + 1)) tB MB)
            ∧ shStart hk hQ hL e q
                (Projectivization.mk ℂ (famVec L Q k 1) (famVec_ne_zero hk hQ hL 1))
              ∈ (shReadout L Q k e).semantics.event (TickReadout.startFact (⟨35 + 1 + 8, by
                  omega⟩ : Fin (46 + 1)) sA NA)
            ∧ shStart hk hQ hL e q
                (Projectivization.mk ℂ (famVec L Q k 1) (famVec_ne_zero hk hQ hL 1))
              ∈ (shReadout L Q k e).semantics.event (TickReadout.startFact (⟨35 + 1 + 9, by
                  omega⟩ : Fin (46 + 1)) sB NB)
            ∧ |2560 * (Q : ℝ) * k
                  / ((MB : ℝ) * (2 * Real.pi / (50 / (Q : ℝ)))
                    - (MA : ℝ) * (2 * Real.pi / (50 / (Q : ℝ)))) - 2 * 2|
                ≤ 4 / (23 * (k : ℝ))
            ∧ |3200 * (Q : ℝ) * k
                  / ((movReading ((Q : ℝ) * k) ((NB : ℝ) * (2 * Real.pi / (16 / (Q : ℝ))))
                      (-(27 / 2))
                    - movReading ((Q : ℝ) * k) ((NA : ℝ) * (2 * Real.pi / (16 / (Q : ℝ))))
                      (-12)) / 4) - 2 * 2|
                ≤ 4 / (29 * (k : ℝ)))
      ∧ (∀ {sA sB : ℝ},
          ((5120 : ℕ) : ℝ) * Q * k - ((5120 : ℕ) : ℝ) * Q * k / (((32000 : ℕ) : ℝ) * k) ≤ sA →
          sA ≤ ((5120 : ℕ) : ℝ) * Q * k + ((5120 : ℕ) : ℝ) * Q * k / (((32000 : ℕ) : ℝ) * k) →
          ((5760 : ℕ) : ℝ) * Q * k - ((5760 : ℕ) : ℝ) * Q * k / (((32000 : ℕ) : ℝ) * k) ≤ sB →
          sB ≤ ((5760 : ℕ) : ℝ) * Q * k + ((5760 : ℕ) : ℝ) * Q * k / (((32000 : ℕ) : ℝ) * k) →
          ∃ NS NB : ℕ,
            shStart hk hQ hL e q
                (Projectivization.mk ℂ (famVec L Q k 0) (famVec_ne_zero hk hQ hL 0))
              ∈ (shReadout L Q k e).semantics.event (TickReadout.startFact (⟨46, by
                  omega⟩ : Fin (46 + 1)) sA NS)
            ∧ shStart hk hQ hL e q
                (Projectivization.mk ℂ (famVec L Q k 0) (famVec_ne_zero hk hQ hL 0))
              ∈ (shReadout L Q k e).semantics.event (TickReadout.startFact (⟨35 + 1 + 7, by
                  omega⟩ : Fin (46 + 1)) sB NB)
            ∧ |1280 * (Q : ℝ) * k
                  / ((movReading ((Q : ℝ) * k) ((NB : ℝ) * (2 * Real.pi / (16 / (Q : ℝ)))) 9
                    - movReading ((Q : ℝ) * k) ((NS : ℝ) * (2 * Real.pi / (16 / (Q : ℝ)))) 8)
                      / 4) - 2 * 2|
                ≤ 4 / (11 * (k : ℝ))) := by
  have hk1 : (1 : ℝ) ≤ k := by exact_mod_cast hk
  have hQr : (10 : ℝ) ^ 40 * (k : ℝ) ^ 8 ≤ Q := by exact_mod_cast hQ
  have hk8 : (1 : ℝ) ≤ (k : ℝ) ^ 8 := one_le_pow₀ hk1
  have hQ0 : (0 : ℝ) < Q := by nlinarith
  have hTD0 : 0 ≤ 6144 * (Q : ℝ) * k + 384 / 2875 * Q + 192 / 14375 * Q := by positivity
  obtain ⟨N₁, ⟨e₁⟩⟩ := exists_equiv_fin_succ (ThirteenIdx L)
  obtain ⟨N₂, ⟨e₂⟩⟩ := exists_equiv_fin_succ (OneIdx L)
  obtain ⟨-, hrec, -, -, hax, htr⟩ := torus_record_and_two_groups_one_flow hk hQ hL e₂ q
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro tAp tCp tAq tBq tBs tCs hAp hCp hAq hBq hBs hCs
    obtain ⟨N0, N1, N2, N3, N4, N5, hc, hform, hrest, hsig⟩ :=
      torus_family_six_triangles_one_flow hk hQ hL e₁ hAp hCp hAq hBq hBs hCs
        (fun _ => ((((1 / 12 : ℝ) : AddCircle (1 : ℝ))), (0 : AddCircle (1 : ℝ))))
        (fun _ => nearStart_start (by positivity)) 1 (by
          rw [OneMemClass.coe_one, sub_self, norm_zero]
          positivity)
    exact ⟨N0, N1, N2, N3, N4, N5,
      fun i => ⟨shared_fact_left hk hQ hL e q e₁ ⟨6 * i + 0, by omega⟩ _ (hc i).1,
        shared_fact_left hk hQ hL e q e₁ ⟨6 * i + 1, by omega⟩ _ (hc i).2.1,
        shared_fact_left hk hQ hL e q e₁ ⟨6 * i + 2, by omega⟩ _ (hc i).2.2.1,
        shared_fact_left hk hQ hL e q e₁ ⟨6 * i + 3, by omega⟩ _ (hc i).2.2.2.1,
        shared_fact_left hk hQ hL e q e₁ ⟨6 * i + 4, by omega⟩ _ (hc i).2.2.2.2.1,
        shared_fact_left hk hQ hL e q e₁ ⟨6 * i + 5, by omega⟩ _ (hc i).2.2.2.2.2⟩,
      hform, hrest, hsig⟩
  · exact TickReadout.recordArrives_of_facts _ _ hTD0
      (shared_fact_right hk hQ hL e q e₂ (0 : Fin (9 + 1)) _ (hrec.2.2.2.2.1 _ le_rfl).1)
      (shared_fact_right hk hQ hL e q e₂ (0 : Fin (9 + 1)) _ hrec.1)
      (shared_fact_right hk hQ hL e q e₂ (0 : Fin (9 + 1)) _ hrec.2.1)
  · intro tA tB tD sA sB a1 a2 b1 b2 d1 d2 c1 c2 f1 f2
    obtain ⟨MA, MB, MD, NA, NB, g1, g2, g3, g4, g5, r1, r2, r3⟩ :=
      hax a1 a2 b1 b2 d1 d2 c1 c2 f1 f2
    exact ⟨MA, MB, MD, NA, NB,
      shared_fact_right hk hQ hL e q e₂ (1 : Fin (9 + 1)) _ g1,
      shared_fact_right hk hQ hL e q e₂ (2 : Fin (9 + 1)) _ g2,
      shared_fact_right hk hQ hL e q e₂ (3 : Fin (9 + 1)) _ g3,
      shared_fact_right hk hQ hL e q e₂ (6 : Fin (9 + 1)) _ g4,
      shared_fact_right hk hQ hL e q e₂ (7 : Fin (9 + 1)) _ g5, r1, r2, r3⟩
  · intro tA tB sA sB a1 a2 b1 b2 c1 c2 f1 f2
    obtain ⟨MA, MB, NA, NB, g1, g2, g3, g4, r1, r2⟩ := htr a1 a2 b1 b2 c1 c2 f1 f2
    exact ⟨MA, MB, NA, NB,
      shared_fact_right hk hQ hL e q e₂ (4 : Fin (9 + 1)) _ g1,
      shared_fact_right hk hQ hL e q e₂ (5 : Fin (9 + 1)) _ g2,
      shared_fact_right hk hQ hL e q e₂ (8 : Fin (9 + 1)) _ g3,
      shared_fact_right hk hQ hL e q e₂ (9 : Fin (9 + 1)) _ g4, r1, r2⟩
  · intro sA sB c1 c2 f1 f2
    obtain ⟨-, -, -, NA, NB, -, -, -, g4, g5, -, -, r3⟩ :=
      hax (tA := 5120 * (Q : ℝ) * k) (tB := 5760 * (Q : ℝ) * k) (tD := 6144 * (Q : ℝ) * k)
        (by push_cast; linarith [show (0 : ℝ) ≤ 5120 * Q * k / (46000 * k) by positivity])
        (by push_cast; linarith [show (0 : ℝ) ≤ 5120 * Q * k / (46000 * k) by positivity])
        (by push_cast; linarith [show (0 : ℝ) ≤ 5760 * Q * k / (46000 * k) by positivity])
        (by push_cast; linarith [show (0 : ℝ) ≤ 5760 * Q * k / (46000 * k) by positivity])
        (by push_cast; linarith [show (0 : ℝ) ≤ 6144 * Q * k / (46000 * k) by positivity])
        (by push_cast; linarith [show (0 : ℝ) ≤ 6144 * Q * k / (46000 * k) by positivity])
        c1 c2 f1 f2
    exact ⟨NA, NB,
      shared_fact_cross hk hQ hL e q _
        (shared_fact_right hk hQ hL e q e₂ (6 : Fin (9 + 1)) _ g4),
      shared_fact_right hk hQ hL e q e₂ (7 : Fin (9 + 1)) _ g5, r3⟩

end Main

end CSD.RecordLayer

end
