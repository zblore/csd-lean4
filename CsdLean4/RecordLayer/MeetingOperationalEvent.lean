/-
Copyright (c) 2026 Zayn Blore. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zayn Blore
-/
module

public import CsdLean4.RecordLayer.TowerRecordDynamics
public import CsdLean4.RecordLayer.TorusFamilyMeetingRecord
public import CsdLean4.RecordLayer.UnifiedReleasedMeetingGate
public import CsdLean4.RecordLayer.ProjectorAmplitude

/-!
# The meeting of two clocks as an operational event

**Category:** 7-SigmaLayer (the record layer). BACKLOG #447 (RS1 remainder; RS2; nodes N1 and N5
of `specs/operational-spacetime-architecture.md`). No new assumption: the coupling is
UA-18 (c′), a pointer on a coincidence projector alone.

Two clocks of the family of UD-344 in one carrier with one pointer, coupled to "the two clocks
are within `π/(20000 k)` on every axis" with **no offset in the gate**: where the clocks are is
in the start. The out clock starts at the origin and the returning clock at `Q k · c`. For
`c = (12288, 0, 0)` they meet at the flow time `2560 Q k`; for `c = (12288, 3, 0)` they pass at a
distance. Both starts are points of one arena with one energy, and neither is on the fibre where
the profile vanishes: the ray may be turned and the pointer displaced.

* `reindex_coincProj_shifted`, ★★ `arenaObs_coincProj_twoPlaced` — the projector with no offset,
  from two translated clocks, reads as the projector with the offset from the untranslated ones;
* ★ `abs_arenaObs_turned_fibre_sub_le`, `continuous_freeShift`, `freeShift_mono_of_nonneg`,
  ★★ `freeShift_turned_le`, ★★ `le_freeShift_turned` — a pointer on an observable with
  expectations in `[0, 1]`, off the fibre and from a turned ray: its displacement only grows,
  at a rate at most `2|z|(ε + κ)` while the unperturbed expectation is at most `ε`, and by at
  least `2|z|(1 − ε − κ)(t_c − t_b)` across an interval where it is at least `1 − ε`, with
  `κ = 2 (T ‖F − H‖ + ‖V − 1‖)` (a bound linear in the turn, for any such observable; the
  meeting pointer below uses the quadratic bound for a projector of
  `RecordLayer/ProjectorAmplitude.lean`);
* `clocksMeetGate`, `meetDynamics`, `meetReadout`, `meetStart`, `outBackRay`;
* `meet_apart_le_sq`, `meet_apart_add_sq`, ★★ `meet_pointer_orbit` — the pointer's
  displacement from any start within the stated radii, from the amplitude inside the gate;
* ★★★ `out_back_meeting_realised`, ★★★ `out_back_passing_realised` — **from the meeting start
  the count over a window is `0` if the window ends by `2500 Q k`, and at least `1` if it begins
  by `2500 Q k` and ends from `2561 Q k` on; from the passing start it is `0` over every window
  inside `[0, 7000 Q k]`;**
* ★★★ `torus_out_back_meeting_operationalEvent` — **the meeting is an operational event of the
  record interface**: the fact "the pointer ticked within the last `2000 Q k`" is formed between
  the flow times `2000 Q k` and any `t₁` in `[2561 Q k, 4500 Q k]`, and is not realised at `t₁`
  from any passing start;
* ★★★ `out_back_passing_turned_count` — **the converse: a unitary within `2/(25 √k)` of the
  identity turns the passing start into one from which the count over `[0, W]` is at least `1`,
  for every `W` from `1000 Q k` to `7000 Q k`;**
* ★★ `towerVolume_meetStartSet_pos` — the meeting starts and the passing starts each have
  non-zero symplectic volume.

## Exact scope

* **The record is of a meeting, not of its time**, and it is read over a window: "at least one
  tick in the last `2000 Q k` of flow time". It stands for `t₁` from `2561 Q k` to `4500 Q k`;
  after that the window no longer holds the meeting. A record that stands without a window needs
  the pointer's position after the meeting, which the box bounds do not fix modulo a turn.
* **The count over the window is at least `1`**; the number is not fixed.
* **The region of starts shrinks with `k`, and for the ray the rate is found** (RS2 task 8).
  The theorems hold from the ray turned by a unitary within `1/(4000 √k)` of the identity and
  the pointer within `1/(10⁸ k √k)` of `(1/12, 0)`. `out_back_passing_turned_count` shows the
  ray's radius cannot be taken above `2/(25 √k)`: the passing start's statement "no tick over
  `[0, 7000 Q k]`" fails there. So the largest radius of rays is `c/√k` with
  `1/4000 ≤ c < 2/25`; the constant is not found. The cause: the pointer adds the weight inside
  the gate over a run of length proportional to `k`, with a strength fitted to a meeting whose
  length does not grow with `k`; a weight of order `1/k` held for the whole run moves it as far
  as a meeting does.
* **The converse is about the operator-norm ball of unitaries.** The turned ray is a
  superposition of the passing clocks with two clocks of the family that move together, the
  second with weight of order `1/k`. For the pointer's own radius only the sufficient
  `1/(10⁸ k √k)` is proved; no converse.
* **Not uniform robustness.** No radius independent of `k` serves this record with this
  pointer.
* **The control differs in the returning clock's place only**: `3 Q k` sites aside on the second
  axis. Its horizon is `7000 Q k`, the range of the packets' box bounds.
* **Two clocks, no term between them**; the only coupling is the pointer's, and it acts back on
  the carrier. The meeting pointer is not yet beside the reading pointers of a triangle.
* **Supplied:** the pointer's strength `meetStrength 2560 64000 Q`, fitted to the meeting's
  window, and the relabelling `e` of the carrier's index.

References: `specs/BACKLOG.md` #447; `specs/operational-spacetime-architecture.md` (N1, N5);
`specs/unified-record-spacetime-plan.md` (UA-18 (c′), UO-26, UD-344);
`RecordLayer/TowerRecordDynamics.lean` (`towerDynamics`, `towerReadout_realised_iff`,
`window_count_zero`, `window_one_le_count`); `RecordLayer/TorusFamilyMeetingRecord.lean`
(`torus_family_meeting_obs`, `torus_family_no_meeting_obs`, `torus_family_together_obs`);
`RecordLayer/ProjectorAmplitude.lean` (`freeShift_proj_turned_le`, `le_freeShift_proj_turned`,
`exists_turn_projAmp_ge`);
`RecordLayer/PhysicalRecordArchitecture.lean` (`OperationalEvent`);
`RecordLayer/UnifiedPlacedStart.lean` (`freeShift_gateOp_placed`, the same identity for the
reading gate); `RecordLayer/TowerRun.lean` (`towerGatedRun_pointer`, `norm_fibreHn_sub_le`);
`specs/future-work.md`.
-/

@[expose] public section

noncomputable section

open CSD.SigmaLayer
open CSD.CV CSD.LF4 Projectivization Matrix.UnitaryGroup MeasureTheory NormedSpace Set
open scoped Manifold ContDiff Matrix Matrix.Norms.L2Operator LinearAlgebra.Projectivization
open scoped Topology Kronecker RealInnerProductSpace

namespace CSD.RecordLayer

/-! ### The coincidence projector of two placed clocks -/

section Shift

variable {ι S : Type*} [Fintype ι] [DecidableEq ι] [Fintype S] [DecidableEq S] {L : ℕ}
  [NeZero L]

omit [DecidableEq ι] [Fintype S] in
/-- ★ **The coincidence projector with the offset `b − a`, translated by `a` on the first clock
and by `b` on the second, is the projector with no offset.** -/
theorem reindex_coincProj_shifted (w : ι → ℝ) (a b : ι → ZMod L) :
    Matrix.reindex (Equiv.prodCongr (siteShiftEquiv (S := S) a) (siteShiftEquiv (S := S) b))
        (Equiv.prodCongr (siteShiftEquiv (S := S) a) (siteShiftEquiv (S := S) b))
        (coincProj (deviceSiteD (ι := ι) (S := S) (L := L)) (shiftedDeviceSiteD (S := S) (b - a))
          (torusNear L w))
      = coincProj (deviceSiteD (ι := ι) (S := S) (L := L))
          (deviceSiteD (ι := ι) (S := S) (L := L)) (torusNear L w) := by
  ext ⟨u, v⟩ ⟨u', v'⟩
  have hr : torusNear L w (u.1.1 - a) (v.1.1 - b + (b - a)) ↔ torusNear L w u.1.1 v.1.1 := by
    rw [show v.1.1 - b + (b - a) = v.1.1 + -a by abel, sub_eq_add_neg, torusNear_add_add]
  simp only [Matrix.reindex_apply, Matrix.submatrix_apply, coincProj, Matrix.diagonal_apply,
    EmbeddingLike.apply_eq_iff_eq]
  simp only [Equiv.prodCongr_symm, Equiv.prodCongr_apply, Prod.map_apply,
    siteShiftEquiv_symm_apply, deviceSiteD, shiftedDeviceSiteD, hr]
  congr!

variable {α : ι → Matrix S S ℂ} {β : Matrix S S ℂ}

/-- ★★ **The projector of two placed clocks.** Along the uncoupled orbit, the projector with no
offset from the first clock translated by `a` and the second by `b` has the expectation of the
projector with the offset `b − a` from the two clocks untranslated. -/
theorem arenaObs_coincProj_twoPlaced {J μ₀ μ₁ : ℝ}
    (hD : (deviceHamD (L := L) α β J μ₀ μ₁).IsHermitian) (w : ι → ℝ) (a b : ι → ZMod L)
    (p q : GenArena (((ι → ZMod L) × S) × Fin 2)) (s : ℝ) :
    arenaObs (coincProj (deviceSiteD (ι := ι) (S := S) (L := L))
          (deviceSiteD (ι := ι) (S := S) (L := L)) (torusNear L w))
        (prodRay (arenaKick (idxFreeU hD s) (idxArenaEquiv (siteShiftEquiv a) p))
          (arenaKick (idxFreeU hD s) (idxArenaEquiv (siteShiftEquiv b) q)))
      = arenaObs (coincProj (deviceSiteD (ι := ι) (S := S) (L := L))
            (shiftedDeviceSiteD (S := S) (b - a)) (torusNear L w))
          (prodRay (arenaKick (idxFreeU hD s) p) (arenaKick (idxFreeU hD s) q)) := by
  rw [arenaKick_idxFreeU_idxArenaEquiv (siteShiftEquiv a) hD
      (reindex_siteShiftEquiv_deviceHamD α β J μ₀ μ₁ a),
    arenaKick_idxFreeU_idxArenaEquiv (siteShiftEquiv b) hD
      (reindex_siteShiftEquiv_deviceHamD α β J μ₀ μ₁ b),
    ← idxArenaEquiv_prodCongr_prodRay, ← reindex_coincProj_shifted w a b, arenaObs_reindex]

end Shift

/-! ### A pointer on an observable with expectations in `[0, 1]`, off the fibre -/

section Robust

variable {ν : Type*} [Fintype ν] [DecidableEq ν] [Nonempty ν] {H F : Matrix ν ν ℂ}

/-- ★ **An expectation along the orbit of another matrix from a turned ray.** Up to the flow
time `T`, for an observable of norm at most `1`, it is within `2 (T ‖F − H‖ + ‖V − 1‖)` of the
expectation along the orbit of `H` from the ray itself. -/
theorem abs_arenaObs_turned_fibre_sub_le (hH : H.IsHermitian) (hF : F.IsHermitian)
    (G : Matrix ν ν ℂ) (hGn : ‖G‖ ≤ 1) (V : Matrix.unitaryGroup ν ℂ) (P : GenArena ν)
    {Th u : ℝ} (hu0 : 0 ≤ u) (hu : u ≤ Th) :
    |arenaObs G (arenaKick (idxFreeU hF u) (arenaKick V P))
        - arenaObs G (arenaKick (idxFreeU hH u) P)|
      ≤ 2 * (Th * ‖F - H‖ + ‖V.val - 1‖) := by
  have h1 := abs_arenaObs_idxFreeU_sub_le hH hF G (arenaKick V P) u
  have h2 := abs_arenaObs_kick_kick_sub_le (idxFreeU hH u) V G P
  have h3 := abs_sub_le (arenaObs G (arenaKick (idxFreeU hF u) (arenaKick V P)))
    (arenaObs G (arenaKick (idxFreeU hH u) (arenaKick V P)))
    (arenaObs G (arenaKick (idxFreeU hH u) P))
  rw [abs_of_nonneg hu0] at h1
  have hE0 := norm_nonneg (F - H)
  have hV0 := norm_nonneg (V.val - 1)
  have hG0 := norm_nonneg G
  have a1 : 2 * ‖G‖ * (u * ‖F - H‖) ≤ 2 * 1 * (Th * ‖F - H‖) :=
    mul_le_mul (mul_le_mul_of_nonneg_left hGn (by norm_num))
      (mul_le_mul_of_nonneg_right hu hE0) (mul_nonneg hu0 hE0) (by norm_num)
  have a2 : 2 * ‖G‖ * ‖V.val - 1‖ ≤ 2 * 1 * ‖V.val - 1‖ :=
    mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hGn (by norm_num)) hV0
  linarith

omit [Nonempty ν] in
/-- A displacement is continuous in the flow time. -/
theorem continuous_freeShift (hF : F.IsHermitian) (G : Matrix ν ν ℂ) (z : ℝ) (p : GenArena ν) :
    Continuous fun t : ℝ => freeShift hF G z p t :=
  driftShift_continuous (continuous_arenaObs_idxFreeU hF G p) (-2 * z)

omit [Nonempty ν] in
/-- ★ **A pointer on an observable with no negative expectation only advances**, for a profile
of derivative `z ≤ 0`. -/
theorem freeShift_mono_of_nonneg (hF : F.IsHermitian) (G : Matrix ν ν ℂ)
    (hG0 : ∀ x : GenArena ν, 0 ≤ arenaObs G x) {z : ℝ} (hz : z ≤ 0) (p : GenArena ν) {s t : ℝ}
    (hst : s ≤ t) : freeShift hF G z p s ≤ freeShift hF G z p t :=
  driftShift_mono (continuous_arenaObs_idxFreeU hF G p) (fun _ => hG0 _) (by linarith) hst

/-- ★★ **While the unperturbed expectation is small the pointer hardly moves.** A pointer with
observable `G` of norm at most `1` and a profile of derivative `z ≤ 0`, along the orbit of `F`
from the ray turned by `V`. If along the orbit of `H` from the ray itself the expectation is at
most `ε` up to `t_a ≤ T`, and `2 (T ‖F − H‖ + ‖V − 1‖) ≤ κ`, the displacement at `t ≤ t_a` is at
most `2|z| (ε + κ) t`. -/
theorem freeShift_turned_le (hH : H.IsHermitian) (hF : F.IsHermitian) (G : Matrix ν ν ℂ)
    (hGn : ‖G‖ ≤ 1) (V : Matrix.unitaryGroup ν ℂ) (P : GenArena ν) {z : ℝ} (hz : z ≤ 0)
    {ε κ Th ta : ℝ} (hκ : 2 * (Th * ‖F - H‖ + ‖V.val - 1‖) ≤ κ) (hta : ta ≤ Th)
    (hlo : ∀ s, 0 ≤ s → s ≤ ta → arenaObs G (arenaKick (idxFreeU hH s) P) ≤ ε) {t : ℝ}
    (ht0 : 0 ≤ t) (ht : t ≤ ta) :
    freeShift hF G z (arenaKick V P) t ≤ -2 * z * ((ε + κ) * t) := by
  have hgc := continuous_arenaObs_idxFreeU hF G (arenaKick V P)
  have hc0 : (0 : ℝ) ≤ -2 * z := by linarith
  have h1 : ∫ u in (0 : ℝ)..t, arenaObs G (arenaKick (idxFreeU hF u) (arenaKick V P))
      ≤ ∫ _u in (0 : ℝ)..t, (ε + κ) :=
    intervalIntegral.integral_mono_on ht0 (hgc.intervalIntegrable 0 t)
      (continuous_const.intervalIntegrable 0 t) (fun u hu => by
        have a1 := abs_arenaObs_turned_fibre_sub_le hH hF G hGn V P hu.1
          ((hu.2.trans ht).trans hta)
        have a2 := hlo u hu.1 (hu.2.trans ht)
        have a3 := (abs_le.1 a1).2
        linarith)
  rw [intervalIntegral.integral_const, smul_eq_mul, sub_zero] at h1
  rw [freeShift, mul_comm (ε + κ) t]
  exact mul_le_mul_of_nonneg_left h1 hc0

/-- ★★ **Across an interval where the unperturbed expectation is nearly `1` the pointer
advances.** As in `freeShift_turned_le`, with no negative expectation of `G`: if along the orbit
of `H` the expectation is at least `1 − ε` on `[t_b, t_c]`, `t_c ≤ T`, the displacement at every
`t ≥ t_c` is at least `2|z| (1 − ε − κ)(t_c − t_b)`. -/
theorem le_freeShift_turned (hH : H.IsHermitian) (hF : F.IsHermitian) (G : Matrix ν ν ℂ)
    (hG0 : ∀ x : GenArena ν, 0 ≤ arenaObs G x) (hGn : ‖G‖ ≤ 1) (V : Matrix.unitaryGroup ν ℂ)
    (P : GenArena ν) {z : ℝ} (hz : z ≤ 0) {ε κ Th tb tc : ℝ}
    (hκ : 2 * (Th * ‖F - H‖ + ‖V.val - 1‖) ≤ κ) (htb : 0 ≤ tb) (hbc : tb ≤ tc) (htc : tc ≤ Th)
    (hhi : ∀ s, tb ≤ s → s ≤ tc → 1 - ε ≤ arenaObs G (arenaKick (idxFreeU hH s) P)) {t : ℝ}
    (ht : tc ≤ t) :
    -2 * z * ((1 - ε - κ) * (tc - tb)) ≤ freeShift hF G z (arenaKick V P) t := by
  have hgc := continuous_arenaObs_idxFreeU hF G (arenaKick V P)
  have hc0 : (0 : ℝ) ≤ -2 * z := by linarith
  have hmono := freeShift_mono_of_nonneg hF G hG0 hz (arenaKick V P) ht
  have hsplit := intervalIntegral.integral_add_adjacent_intervals (μ := volume)
    (hgc.intervalIntegrable 0 tb) (hgc.intervalIntegrable tb tc)
  have h0b : 0 ≤ ∫ u in (0 : ℝ)..tb, arenaObs G (arenaKick (idxFreeU hF u) (arenaKick V P)) :=
    intervalIntegral.integral_nonneg htb fun u _ => hG0 _
  have hbc' : ∫ _u in tb..tc, (1 - ε - κ)
      ≤ ∫ u in tb..tc, arenaObs G (arenaKick (idxFreeU hF u) (arenaKick V P)) :=
    intervalIntegral.integral_mono_on hbc (continuous_const.intervalIntegrable tb tc)
      (hgc.intervalIntegrable tb tc) (fun u hu => by
        have a1 := abs_arenaObs_turned_fibre_sub_le hH hF G hGn V P (htb.trans hu.1)
          (hu.2.trans htc)
        have a2 := hhi u hu.1 hu.2
        have a3 := (abs_le.1 a1).1
        linarith)
  rw [intervalIntegral.integral_const, smul_eq_mul] at hbc'
  have h4 : -2 * z * ((1 - ε - κ) * (tc - tb))
      ≤ -2 * z * ∫ u in (0 : ℝ)..tc, arenaObs G (arenaKick (idxFreeU hF u) (arenaKick V P)) :=
    mul_le_mul_of_nonneg_left (by rw [mul_comm]; linarith) hc0
  have h5 : freeShift hF G z (arenaKick V P) tc
      = -2 * z * ∫ u in (0 : ℝ)..tc, arenaObs G (arenaKick (idxFreeU hF u) (arenaKick V P)) :=
    rfl
  linarith

end Robust

/-! ### Two clocks of the family with one meeting pointer -/

section Meet

variable {L : ℕ} [NeZero L]

/-- **The meeting gate, with no offset**: "the two clocks' sites are within `π/(20000 k)` on
every axis". -/
def clocksMeetGate (L : ℕ) (k : ℕ) : Matrix (MeetIdx L) (MeetIdx L) ℂ :=
  coincProj (deviceSiteD (ι := Fin 3) (S := Fin 2 × Fin 2) (L := L))
    (deviceSiteD (ι := Fin 3) (S := Fin 2 × Fin 2) (L := L))
    (torusNear L (fun _ => Real.pi / (20000 * k)))

omit [NeZero L] in
theorem clocksMeetGate_isHermitian (k : ℕ) : (clocksMeetGate L k).IsHermitian :=
  coincProj_isHermitian _ _ _

set_option synthInstance.maxSize 4096 in
/-- The meeting gate has norm at most `1`. -/
theorem norm_clocksMeetGate_le_one (k : ℕ) : ‖clocksMeetGate L k‖ ≤ 1 := by
  have h := norm_gateOp_le_one
    (σ := deviceSiteD (ι := Fin 3) (S := Fin 2 × Fin 2) (L := L))
    (r := torusNear L (fun _ => Real.pi / (20000 * k)))
    (deviceSiteD (ι := Fin 3) (S := Fin 2 × Fin 2) (L := L))
    (Y := (1 : Matrix (ChartIdx L) (ChartIdx L) ℂ)) Matrix.isHermitian_one (one_mul 1)
  rwa [gateOp, Matrix.one_kronecker_one, mul_one] at h

set_option synthInstance.maxSize 4096 in
/-- ★★ **The meeting gate from a placed returning clock.** Along the uncoupled orbit of the two
clocks, the gate with no offset from the second clock placed at `Q k · c` reads as the projector
with the offset `Q k · c` from the two clocks at one site. -/
theorem arenaObs_clocksMeetGate_placed (Q k : ℕ) (c : Fin 3 → ℤ) (p q : GenArena (ChartIdx L))
    (s : ℝ) :
    arenaObs (clocksMeetGate L k)
        (arenaKick (idxFreeU (compositeH_isHermitian (famClockH_isHermitian L Q k)
          (famClockH_isHermitian L Q k)) s) (prodRay p (placedRay L Q k c q)))
      = arenaObs (coincProj (deviceSiteD (ι := Fin 3) (S := Fin 2 × Fin 2) (L := L))
            (shiftedDeviceSiteD (S := Fin 2 × Fin 2) (famMovSite L Q k c))
            (torusNear L (fun _ => Real.pi / (20000 * k))))
          (prodRay (arenaKick (idxFreeU (famClockH_isHermitian L Q k) s) p)
            (arenaKick (idxFreeU (famClockH_isHermitian L Q k) s) q)) := by
  have h := arenaObs_coincProj_twoPlaced (famClockH_isHermitian L Q k)
    (fun _ => Real.pi / (20000 * (k : ℝ))) 0 (famMovSite L Q k c) p q s
  rw [siteShiftEquiv_zero, idxArenaEquiv_refl, sub_zero] at h
  rw [arenaKick_idxFreeU_composite]
  exact h

/-- **The dynamics of two clocks with the meeting pointer**: the carrier of two clocks of the
family with no term between them, one pointer of strength `meetStrength 2560 64000 Q` on the
meeting gate. -/
abbrev meetDynamics (L : ℕ) (Q k : ℕ) {N : ℕ} (e : MeetIdx L ≃ Fin (N + 1)) :
    ConstraintDynamics (Tower N 0) :=
  towerDynamics (Matrix.reindex e e (compositeH (famClockH L Q k) (famClockH L Q k)))
    (fun _ => Matrix.reindex e e (clocksMeetGate L k))
    (f := fun _ => scaledTrainF (meetStrength 2560 64000 Q))
    (fun _ => scaledTrainF_periodic (meetStrength 2560 64000 Q))
    (fun _ => contDiff_scaledTrainF (meetStrength 2560 64000 Q)) 0

/-- **The meeting pointer's tick readout.** -/
abbrev meetReadout (L : ℕ) (Q k : ℕ) {N : ℕ} (e : MeetIdx L ≃ Fin (N + 1)) :
    TickReadout (meetDynamics L Q k e) (Fin 1) :=
  towerReadout (Matrix.reindex e e (compositeH (famClockH L Q k) (famClockH L Q k)))
    (fun _ => Matrix.reindex e e (clocksMeetGate L k))
    (f := fun _ => scaledTrainF (meetStrength 2560 64000 Q))
    (fun _ => scaledTrainF_periodic (meetStrength 2560 64000 Q))
    (fun _ => contDiff_scaledTrainF (meetStrength 2560 64000 Q)) 0

/-- **A start**: the two clocks' ray `P` turned by `V`, with the pointer at `θ 0`. -/
def meetStart {N : ℕ} (e : MeetIdx L ≃ Fin (N + 1)) (P : GenArena (MeetIdx L))
    (V : Matrix.unitaryGroup (MeetIdx L) ℂ) (θ : ℕ → KTorus) : Tower N 0 :=
  gatedStart N 0 (idxArenaEquiv e (arenaKick V P)) θ

/-- **The out clock at the origin and the returning clock placed at `Q k · c`.** -/
def outBackRay {Q k : ℕ} (hk : 1 ≤ k) (hQ : 10 ^ 40 * k ^ 8 ≤ Q) (hL : L = 65536 * Q * k)
    (c : Fin 3 → ℤ) : GenArena (MeetIdx L) :=
  prodRay (famRay hk hQ hL (fastLo Q 0)) (placedRay L Q k c (famRay hk hQ hL (backLo Q)))

/-- The apart weight `2/(10⁶ k)` is at most the square of the amplitude `3/(2000 √k)`. -/
theorem meet_apart_le_sq {k : ℝ} (hk : 1 ≤ k) :
    2 / (10 ^ 6 * k) ≤ (3 / (2000 * Real.sqrt k)) ^ 2 := by
  have hk0 : (0 : ℝ) < k := by linarith
  have hr0 : 0 < Real.sqrt k := Real.sqrt_pos.2 hk0
  have hrr : Real.sqrt k * Real.sqrt k = k := Real.mul_self_sqrt hk0.le
  have e : (3 / (2000 * Real.sqrt k)) ^ 2 = 9 / (4 * 10 ^ 6 * (Real.sqrt k * Real.sqrt k)) := by
    field_simp
    ring
  rw [e, hrr, div_le_div_iff₀ (by positivity) (by positivity)]
  nlinarith

/-- The apart amplitude and the radius together: `(3/(2000 √k) + 1/(2000 √k))² = 4/(10⁶ k)`. -/
theorem meet_apart_add_sq {k : ℝ} (hk : 1 ≤ k) :
    (3 / (2000 * Real.sqrt k) + 1 / (2000 * Real.sqrt k)) ^ 2 = 4 / (10 ^ 6 * k) := by
  have hk0 : (0 : ℝ) < k := by linarith
  have hr0 : 0 < Real.sqrt k := Real.sqrt_pos.2 hk0
  have hrr : Real.sqrt k * Real.sqrt k = k := Real.mul_self_sqrt hk0.le
  have e : (3 / (2000 * Real.sqrt k) + 1 / (2000 * Real.sqrt k)) ^ 2
      = 4 / (10 ^ 6 * (Real.sqrt k * Real.sqrt k)) := by
    field_simp
    ring
  rw [e, hrr]

set_option maxHeartbeats 1600000 in
set_option synthInstance.maxSize 4096 in
/-- ★★ **The meeting pointer from a start off the fibre.** Two clocks with the ray `P` turned by
a unitary within `1/(4000 √k)` of the identity and the pointer within `1/(10⁸ k √k)` of
`(1/12, 0)`. The pointer's angle is `1/12 + η` turned by a displacement `Dsp` that is continuous,
does not decrease and starts at `0`. If along the uncoupled orbit of `P` the gate's expectation
is at most `a²` up to `t_a ≤ 7000 Q k`, then `Dsp t ≤ (32/(5 Q)) (a + 1/(2000 √k))² t` up to
`t_a`; if it is at least `a²` on `[t_b, t_c]`, `t_c ≤ 7000 Q k`, with `a ≥ 1/(2000 √k)`, then
`Dsp t ≥ (31/(5 Q)) (a − 1/(2000 √k))² (t_c − t_b)` from `t_c` on. -/
theorem meet_pointer_orbit {Q k : ℕ} (hk : 1 ≤ k) (hQ : 10 ^ 40 * k ^ 8 ≤ Q) {N : ℕ}
    (e : MeetIdx L ≃ Fin (N + 1)) (P : GenArena (MeetIdx L))
    (V : Matrix.unitaryGroup (MeetIdx L) ℂ)
    (hV : ‖V.val - 1‖ ≤ 1 / (4000 * Real.sqrt k)) (θ : ℕ → KTorus)
    (hθ : NearStart (1 / (10 ^ 8 * (k : ℝ) * Real.sqrt k)) (θ 0)) :
    ∃ (Dsp : ℝ → ℝ) (η : ℝ), |η| < 1 / (10 ^ 8 * (k : ℝ) * Real.sqrt k) ∧ Continuous Dsp
      ∧ Monotone Dsp ∧ Dsp 0 = 0
      ∧ (∀ u, towerPointers N 0 ((meetDynamics L Q k e).flow u (meetStart e P V θ)) 0
          = pshift (Dsp u) ((((1 / 12 + η : ℝ) : AddCircle (1 : ℝ))), (θ 0).2))
      ∧ (∀ ta a : ℝ, ta ≤ 7000 * Q * k → 0 ≤ a →
          (∀ s, 0 ≤ s → s ≤ ta →
            arenaObs (clocksMeetGate L k)
              (arenaKick (idxFreeU (compositeH_isHermitian (famClockH_isHermitian L Q k)
                (famClockH_isHermitian L Q k)) s) P) ≤ a ^ 2) →
          ∀ t, 0 ≤ t → t ≤ ta →
            Dsp t ≤ 32 / (5 * (Q : ℝ)) * ((a + 1 / (2000 * Real.sqrt k)) ^ 2 * t))
      ∧ ∀ tb tc a : ℝ, 0 ≤ tb → tb ≤ tc → tc ≤ 7000 * Q * k →
          1 / (2000 * Real.sqrt k) ≤ a →
          (∀ s, tb ≤ s → s ≤ tc →
            a ^ 2 ≤ arenaObs (clocksMeetGate L k)
              (arenaKick (idxFreeU (compositeH_isHermitian (famClockH_isHermitian L Q k)
                (famClockH_isHermitian L Q k)) s) P)) →
          ∀ t, tc ≤ t →
            31 / (5 * (Q : ℝ)) * ((a - 1 / (2000 * Real.sqrt k)) ^ 2 * (tc - tb)) ≤ Dsp t := by
  have hk1 : (1 : ℝ) ≤ k := by exact_mod_cast hk
  have hk0 : (0 : ℝ) < k := by linarith
  have hQr : (10 : ℝ) ^ 40 * (k : ℝ) ^ 8 ≤ Q := by exact_mod_cast hQ
  have hQ0 : (0 : ℝ) < Q := lt_of_lt_of_le (by positivity) hQr
  obtain ⟨r, hr⟩ : ∃ r : ℝ, r = Real.sqrt k := ⟨_, rfl⟩
  rw [← hr] at hV hθ ⊢
  have hr1 : 1 ≤ r := by rw [hr]; exact Real.one_le_sqrt.2 hk1
  have hr0 : 0 < r := by linarith
  obtain ⟨g, hg⟩ : ∃ g : ℝ, g = meetStrength 2560 64000 Q := ⟨_, rfl⟩
  have hgQ : g = 25 / (8 * (Q : ℝ)) := by
    rw [hg, meetStrength]
    push_cast
    field_simp
    ring
  have hg0 : 0 < g := by rw [hgQ]; positivity
  obtain ⟨ρ, hρ⟩ : ∃ ρ : ℝ, ρ = 1 / (10 ^ 8 * (k : ℝ) * r) := ⟨_, rfl⟩
  have hρ0 : 0 < ρ := by rw [hρ]; positivity
  have hkr : (1 : ℝ) ≤ k * r := by nlinarith
  have hρ8 : ρ ≤ 1 / 10 ^ 8 := by
    rw [hρ, div_le_div_iff₀ (by positivity) (by norm_num)]
    nlinarith
  rw [← hρ] at hθ ⊢
  obtain ⟨η, x, hη, hx, hθ1, hθ2⟩ := hθ
  obtain ⟨c0, c1, c2⟩ := scaledTrainF_near (g := g) hθ2 (abs_of_pos hg0).le hx.le
  have hDev := famClockH_isHermitian L Q k
  have hH := compositeH_isHermitian hDev hDev
  have hGs : ∀ j : ℕ, ((fun _ : ℕ => clocksMeetGate L k) j).IsHermitian :=
    fun _ => clocksMeetGate_isHermitian k
  have hF := fibreHn_isHermitian hH hGs (fun i => (scaledTrainF_periodic g).lift (θ i).2) 0
  have hGn := norm_clocksMeetGate_le_one (L := L) k
  have hP := clocksMeetGate_isHermitian (L := L) k
  have hPP : clocksMeetGate L k * clocksMeetGate L k = clocksMeetGate L k :=
    coincProj_mul_self _ _ _
  have hE : ‖fibreHn (compositeH (famClockH L Q k) (famClockH L Q k))
      (fun _ : ℕ => clocksMeetGate L k) (fun i => (scaledTrainF_periodic g).lift (θ i).2) 0
        - compositeH (famClockH L Q k) (famClockH L Q k)‖ ≤ g * ρ := by
    refine (norm_fibreHn_sub_le _ _ _ _).trans ?_
    have a1 := mul_le_mul c0 hGn (norm_nonneg _) (by positivity)
    simpa using a1
  obtain ⟨z, hz⟩ : ∃ z : ℝ, z = (scaledTrainF_periodic g).deriv_periodic.lift (θ 0).2 :=
    ⟨_, rfl⟩
  rw [← hz] at c1 c2
  have hz7 : g * (7 * ρ) ≤ g * (7 / 10 ^ 8) :=
    mul_le_mul_of_nonneg_left (by linarith) hg0.le
  have hza := abs_le.1 c2
  have hzu : -z ≤ 16 / (5 * (Q : ℝ)) := by
    have a1 : -z ≤ g * (1 + 7 / 10 ^ 8) := by linarith [hza.1]
    have a2 : 25 / (8 * (Q : ℝ)) * (1 + 7 / 10 ^ 8) ≤ 16 / (5 * (Q : ℝ)) := by
      rw [div_mul_eq_mul_div, div_le_div_iff₀ (by positivity) (by positivity)]
      nlinarith
    rw [hgQ] at a1
    linarith
  have hzl : 31 / (10 * (Q : ℝ)) ≤ -z := by
    have a1 : g * (1 - 7 / 10 ^ 8) ≤ -z := by linarith [hza.2]
    have a2 : 31 / (10 * (Q : ℝ)) ≤ 25 / (8 * (Q : ℝ)) * (1 - 7 / 10 ^ 8) := by
      rw [div_mul_eq_mul_div, div_le_div_iff₀ (by positivity) (by positivity)]
      nlinarith
    rw [hgQ] at a1
    linarith
  have hz0 : z ≤ 0 := by
    have : (0 : ℝ) < 31 / (10 * (Q : ℝ)) := by positivity
    linarith
  have hd : 7000 * (Q : ℝ) * k
      * ‖fibreHn (compositeH (famClockH L Q k) (famClockH L Q k))
          (fun _ : ℕ => clocksMeetGate L k) (fun i => (scaledTrainF_periodic g).lift (θ i).2) 0
        - compositeH (famClockH L Q k) (famClockH L Q k)‖ + ‖V.val - 1‖
      ≤ 1 / (2000 * r) := by
    have a1 := mul_le_mul_of_nonneg_left hE (by positivity : (0 : ℝ) ≤ 7000 * (Q : ℝ) * k)
    have e1 : 7000 * (Q : ℝ) * k * (g * ρ) = 21875 / 10 ^ 8 / r := by
      rw [hgQ, hρ]
      field_simp
      ring
    have e2 : 1 / (4000 * r) = 1 / 4000 / r := by field_simp
    have e3 : 1 / (2000 * r) = 1 / 2000 / r := by field_simp
    have e5 : (21875 : ℝ) / 10 ^ 8 / r + 1 / 4000 / r ≤ 1 / 2000 / r := by
      rw [← add_div]
      exact div_le_div_of_nonneg_right (by norm_num) hr0.le
    rw [e2] at hV
    rw [e3]
    linarith
  refine ⟨fun t => freeShift hF (clocksMeetGate L k) z (arenaKick V P) t, η, hη,
    continuous_freeShift hF _ z _,
    fun s t hst => freeShift_mono_of_nonneg hF _ (fun x => arenaObs_coincProj_nonneg _ _ _ x)
      hz0 _ hst,
    freeShift_zero hF _ z _, fun u => ?_, fun ta a hta ha hlo t ht0 ht => ?_,
    fun tb tc a htb hbc htc hda hhi t ht => ?_⟩
  · have hp := towerGatedRun_pointer e hH hGs (fun _ => scaledTrainF_periodic g)
      (fun _ => contDiff_scaledTrainF g) 0 (arenaKick V P) θ hF u (0 : Fin 1)
    have hθ0 : θ 0 = ((((1 / 12 + η : ℝ) : AddCircle (1 : ℝ))), (θ 0).2) := Prod.ext hθ1 rfl
    rw [← hθ0, hz]
    subst hg
    exact hp
  · have h1 := freeShift_proj_turned_le hP hPP hGn hH hF V P hz0 ha hd hta hlo ht0 ht
    have hnn : (0 : ℝ) ≤ (a + 1 / (2000 * r)) ^ 2 * t := mul_nonneg (sq_nonneg _) ht0
    have h2 : -2 * z * ((a + 1 / (2000 * r)) ^ 2 * t)
        ≤ 32 / (5 * (Q : ℝ)) * ((a + 1 / (2000 * r)) ^ 2 * t) :=
      mul_le_mul_of_nonneg_right (by
        have e : 32 / (5 * (Q : ℝ)) = 2 * (16 / (5 * (Q : ℝ))) := by ring
        rw [e]
        linarith) hnn
    show freeShift hF (clocksMeetGate L k) z (arenaKick V P) t
      ≤ 32 / (5 * (Q : ℝ)) * ((a + 1 / (2000 * r)) ^ 2 * t)
    exact h1.trans h2
  · have h1 := le_freeShift_proj_turned hP hPP hGn hH hF V P hz0 hd hda htb hbc htc hhi ht
    have hnn : (0 : ℝ) ≤ (a - 1 / (2000 * r)) ^ 2 * (tc - tb) :=
      mul_nonneg (sq_nonneg _) (sub_nonneg.2 hbc)
    have h2 : 31 / (5 * (Q : ℝ)) * ((a - 1 / (2000 * r)) ^ 2 * (tc - tb))
        ≤ -2 * z * ((a - 1 / (2000 * r)) ^ 2 * (tc - tb)) :=
      mul_le_mul_of_nonneg_right (by
        have e : 31 / (5 * (Q : ℝ)) = 2 * (31 / (10 * (Q : ℝ))) := by ring
        rw [e]
        linarith) hnn
    show 31 / (5 * (Q : ℝ)) * ((a - 1 / (2000 * r)) ^ 2 * (tc - tb))
      ≤ freeShift hF (clocksMeetGate L k) z (arenaKick V P) t
    exact h2.trans h1

set_option maxHeartbeats 1600000 in
set_option synthInstance.maxSize 4096 in
/-- ★★★ **The meeting start: no tick before the meeting, at least one after.** The out clock at
the origin and the returning clock `12288 Q k` sites ahead, the ray turned by a unitary within
`1/(4000 √k)` of the identity, the pointer within `1/(10⁸ k √k)` of `(1/12, 0)`. Over a window
`[a, a + W]` of flow time the meeting pointer's count is `0` if the window ends by `2500 Q k`,
and at least `1` if it begins by `2500 Q k` and ends from `2561 Q k` on. -/
theorem out_back_meeting_realised {Q k : ℕ} (hk : 1 ≤ k) (hQ : 10 ^ 40 * k ^ 8 ≤ Q)
    (hL : L = 65536 * Q * k) {N : ℕ} (e : MeetIdx L ≃ Fin (N + 1))
    (V : Matrix.unitaryGroup (MeetIdx L) ℂ)
    (hV : ‖V.val - 1‖ ≤ 1 / (4000 * Real.sqrt k)) (θ : ℕ → KTorus)
    (hθ : NearStart (1 / (10 ^ 8 * (k : ℝ) * Real.sqrt k)) (θ 0)) :
    (∀ a W : ℝ, 0 ≤ a → 0 ≤ W → a + W ≤ 2500 * (Q : ℝ) * k →
        (meetReadout L Q k e).toApparatus.Realised
          (meetStart e (outBackRay hk hQ hL ![12288, 0, 0]) V θ) ⟨((0 : Fin 1), W), (0 : ℕ), a + W⟩)
      ∧ ∀ a W : ℝ, 0 ≤ a → a ≤ 2500 * (Q : ℝ) * k → 2561 * (Q : ℝ) * k ≤ a + W →
        ∃ m : ℕ, 1 ≤ m ∧ (meetReadout L Q k e).toApparatus.Realised
          (meetStart e (outBackRay hk hQ hL ![12288, 0, 0]) V θ) ⟨((0 : Fin 1), W), m, a + W⟩ := by
  have hk1 : (1 : ℝ) ≤ k := by exact_mod_cast hk
  have hk0 : (0 : ℝ) < k := by linarith
  have hQr : (10 : ℝ) ^ 40 * (k : ℝ) ^ 8 ≤ Q := by exact_mod_cast hQ
  have hQ0 : (0 : ℝ) < Q := lt_of_lt_of_le (by positivity) hQr
  have hQk : (0 : ℝ) < Q * k := by positivity
  have hQle : (Q : ℝ) ≤ Q * k := by nlinarith
  have hQ1 : 1 ≤ Q := by
    have : 1 ≤ 10 ^ 40 * k ^ 8 := Nat.one_le_iff_ne_zero.2 (by positivity)
    omega
  have hsq := meet_apart_le_sq hk1
  have hsum := meet_apart_add_sq hk1
  have hr1 : 1 ≤ Real.sqrt k := Real.one_le_sqrt.2 hk1
  have hr0 : 0 < Real.sqrt k := by linarith
  have hobs := torus_family_meeting_obs (τ := 2560) (D := 4000) (W := 64000)
    hk hQ hL (fastLo Q 0) (backLo Q) (famMom k 0) (backMom k)
    (fun l => famMom_eq_angle hk hQ1 hL 0 l) (fun l => backMom_eq_angle hk hQ1 hL l)
    (fun i => if i = 0 then 24 / 5 else 0)
    (fwd_back_rel_le hk) (![12288, 0, 0] : Fin 3 → ℤ) (by norm_num) (by norm_num)
    (fun l => by fin_cases l <;> norm_num)
    (fun l => by fin_cases l <;> norm_num)
    0 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  simp only [Nat.cast_ofNat] at hobs
  obtain ⟨hlo0, hhi0⟩ := hobs
  have eD : 2560 * (Q : ℝ) * k / (4000 * k) = 16 / 25 * Q := by
    field_simp
    ring
  have eW : 2560 * (Q : ℝ) * k / (64000 * k) = 1 / 25 * Q := by
    field_simp
    ring
  rw [eD] at hlo0
  rw [eW] at hhi0
  have hlo : ∀ s, 0 ≤ s → s ≤ 2560 * (Q : ℝ) * k - 16 / 25 * Q →
      arenaObs (clocksMeetGate L k)
        (arenaKick (idxFreeU (compositeH_isHermitian (famClockH_isHermitian L Q k)
          (famClockH_isHermitian L Q k)) s) (outBackRay hk hQ hL ![12288, 0, 0]))
        ≤ (3 / (2000 * Real.sqrt k)) ^ 2 := fun s hs0 hs => by
    rw [outBackRay, arenaObs_clocksMeetGate_placed]
    exact (hlo0 s hs0 hs).trans hsq
  obtain ⟨am, ham⟩ : ∃ am : ℝ, am = 1 - 2 / (10 ^ 6 * (k : ℝ)) := ⟨_, rfl⟩
  have hx2 : (2 : ℝ) / (10 ^ 6 * k) ≤ 2 / 10 ^ 6 :=
    div_le_div_of_nonneg_left (by norm_num) (by norm_num) (by nlinarith)
  have hx0 : (0 : ℝ) < 2 / (10 ^ 6 * k) := by positivity
  have ham1 : am ≤ 1 := by rw [ham]; linarith
  have ham0 : 1 - 2 / 10 ^ 6 ≤ am := by rw [ham]; linarith
  have hhi : ∀ s, 2560 * (Q : ℝ) * k - 1 / 25 * Q ≤ s → s ≤ 2560 * (Q : ℝ) * k + 1 / 25 * Q →
      am ^ 2 ≤ arenaObs (clocksMeetGate L k)
        (arenaKick (idxFreeU (compositeH_isHermitian (famClockH_isHermitian L Q k)
          (famClockH_isHermitian L Q k)) s) (outBackRay hk hQ hL ![12288, 0, 0])) :=
    fun s hs0 hs => by
      rw [outBackRay, arenaObs_clocksMeetGate_placed]
      have h1 := hhi0 s hs0 hs
      rw [← ham] at h1
      nlinarith
  obtain ⟨Dsp, η, hη, hDc, hDm, hD0, hptr, hup, hlow⟩ :=
    meet_pointer_orbit hk hQ e (outBackRay hk hQ hL ![12288, 0, 0]) V hV θ hθ
  have hρ8 : 1 / (10 ^ 8 * (k : ℝ) * Real.sqrt k) ≤ 1 / 10 ^ 8 := by
    rw [div_le_div_iff₀ (by positivity) (by norm_num)]
    nlinarith
  have hd1 : 1 / (2000 * Real.sqrt k) ≤ 1 / 2000 := by
    rw [div_le_div_iff₀ (by positivity) (by norm_num)]
    nlinarith
  have hη' := abs_lt.1 hη
  have hnn : ∀ a : ℝ, 0 ≤ a → 0 ≤ Dsp a := fun a ha => by
    have := hDm ha
    rwa [hD0] at this
  have hsmall : ∀ t : ℝ, 0 ≤ t → t ≤ 2500 * (Q : ℝ) * k → Dsp t ≤ 13 / 200 := fun t ht0 ht => by
    have h1 := hup (2560 * (Q : ℝ) * k - 16 / 25 * Q) (3 / (2000 * Real.sqrt k)) (by nlinarith)
      (by positivity) hlo t ht0 (by nlinarith)
    rw [hsum] at h1
    have e : 32 / (5 * (Q : ℝ)) * (4 / (10 ^ 6 * (k : ℝ)) * t)
        = 128 / (5 * 10 ^ 6) * (t / (Q * k)) := by
      field_simp
      ring
    have h2 : t / ((Q : ℝ) * k) ≤ 2500 := by
      rw [div_le_iff₀ hQk]
      linarith
    rw [e] at h1
    linarith
  have hbig : ∀ t : ℝ, 2561 * (Q : ℝ) * k ≤ t → 12 / 25 ≤ Dsp t := fun t ht => by
    have h1 := hlow (2560 * (Q : ℝ) * k - 1 / 25 * Q) (2560 * (Q : ℝ) * k + 1 / 25 * Q) am
      (by nlinarith) (by linarith) (by nlinarith) (by linarith) hhi t (by nlinarith)
    have e : 31 / (5 * (Q : ℝ)) * ((am - 1 / (2000 * Real.sqrt k)) ^ 2
          * (2560 * (Q : ℝ) * k + 1 / 25 * Q - (2560 * (Q : ℝ) * k - 1 / 25 * Q)))
        = 62 / 125 * (am - 1 / (2000 * Real.sqrt k)) ^ 2 := by
      field_simp
      ring
    have h3 : ((99 : ℝ) / 100) ^ 2 ≤ (am - 1 / (2000 * Real.sqrt k)) ^ 2 :=
      pow_le_pow_left₀ (by norm_num) (by linarith) 2
    rw [e] at h1
    linarith
  refine ⟨fun a W ha hW haW => ?_, fun a W ha ha2 haW => ?_⟩
  · rw [towerReadout_realised_iff]
    simp only [add_sub_cancel_right]
    exact window_count_zero hDc hDm hptr hW (by linarith [hnn a ha])
      (by linarith [hsmall (a + W) (by linarith) haW])
  · have hW : 0 ≤ W := by nlinarith
    obtain ⟨m, hm, hc⟩ := window_one_le_count (a := a) (W := W) hDc hDm hptr hW
      (by linarith [hnn a ha])
      (by linarith [hsmall a ha ha2]) (by linarith [hbig (a + W) haW])
    refine ⟨m, hm, ?_⟩
    rw [towerReadout_realised_iff]
    simp only [add_sub_cancel_right]
    exact hc

set_option maxHeartbeats 1600000 in
set_option synthInstance.maxSize 4096 in
/-- ★★★ **The passing start: no tick.** The returning clock `3 Q k` sites aside on the second
axis, the ray and the pointer within the same radii. Over every window inside `[0, 7000 Q k]`
the meeting pointer's count is `0`. -/
theorem out_back_passing_realised {Q k : ℕ} (hk : 1 ≤ k) (hQ : 10 ^ 40 * k ^ 8 ≤ Q)
    (hL : L = 65536 * Q * k) {N : ℕ} (e : MeetIdx L ≃ Fin (N + 1))
    (V : Matrix.unitaryGroup (MeetIdx L) ℂ)
    (hV : ‖V.val - 1‖ ≤ 1 / (4000 * Real.sqrt k)) (θ : ℕ → KTorus)
    (hθ : NearStart (1 / (10 ^ 8 * (k : ℝ) * Real.sqrt k)) (θ 0)) (a W : ℝ) (ha : 0 ≤ a)
    (hW : 0 ≤ W) (haW : a + W ≤ 7000 * (Q : ℝ) * k) :
    (meetReadout L Q k e).toApparatus.Realised
      (meetStart e (outBackRay hk hQ hL ![12288, 3, 0]) V θ)
      ⟨((0 : Fin 1), W), (0 : ℕ), a + W⟩ := by
  have hk1 : (1 : ℝ) ≤ k := by exact_mod_cast hk
  have hk0 : (0 : ℝ) < k := by linarith
  have hQr : (10 : ℝ) ^ 40 * (k : ℝ) ^ 8 ≤ Q := by exact_mod_cast hQ
  have hQ0 : (0 : ℝ) < Q := lt_of_lt_of_le (by positivity) hQr
  have hQk : (0 : ℝ) < Q * k := by positivity
  have hQ1 : 1 ≤ Q := by
    have : 1 ≤ 10 ^ 40 * k ^ 8 := Nat.one_le_iff_ne_zero.2 (by positivity)
    omega
  have hsq := meet_apart_le_sq hk1
  have hsum := meet_apart_add_sq hk1
  have hr1 : 1 ≤ Real.sqrt k := Real.one_le_sqrt.2 hk1
  have hr0 : 0 < Real.sqrt k := by linarith
  have hv := fwd_back_rel_le hk 1
  simp only [show (1 : Fin 3) ≠ 0 by decide, ↓reduceIte, sub_zero] at hv
  have hlo0 := torus_family_no_meeting_obs hk hQ hL (fastLo Q 0) (backLo Q) (famMom k 0)
    (backMom k) (fun l => famMom_eq_angle hk hQ1 hL 0 l) (fun l => backMom_eq_angle hk hQ1 hL l)
    (![12288, 3, 0] : Fin 3 → ℤ) 1 hv (by norm_num) (by norm_num)
    (T₁ := 7000 * (Q : ℝ) * k) (by positivity) le_rfl
  have hlo : ∀ s, 0 ≤ s → s ≤ 7000 * (Q : ℝ) * k →
      arenaObs (clocksMeetGate L k)
        (arenaKick (idxFreeU (compositeH_isHermitian (famClockH_isHermitian L Q k)
          (famClockH_isHermitian L Q k)) s) (outBackRay hk hQ hL ![12288, 3, 0]))
        ≤ (3 / (2000 * Real.sqrt k)) ^ 2 := fun s hs0 hs => by
    rw [outBackRay, arenaObs_clocksMeetGate_placed]
    exact (hlo0 s hs0 hs).trans hsq
  obtain ⟨Dsp, η, hη, hDc, hDm, hD0, hptr, hup, -⟩ :=
    meet_pointer_orbit hk hQ e (outBackRay hk hQ hL ![12288, 3, 0]) V hV θ hθ
  have hρ8 : 1 / (10 ^ 8 * (k : ℝ) * Real.sqrt k) ≤ 1 / 10 ^ 8 := by
    rw [div_le_div_iff₀ (by positivity) (by norm_num)]
    nlinarith
  have hη' := abs_lt.1 hη
  have hnn : 0 ≤ Dsp a := by
    have := hDm ha
    rwa [hD0] at this
  have h1 := hup (7000 * (Q : ℝ) * k) (3 / (2000 * Real.sqrt k)) le_rfl (by positivity) hlo
    (a + W) (by linarith) haW
  rw [hsum] at h1
  have e : 32 / (5 * (Q : ℝ)) * (4 / (10 ^ 6 * (k : ℝ)) * (a + W))
      = 128 / (5 * 10 ^ 6) * ((a + W) / (Q * k)) := by
    field_simp
    ring
  have h2 : (a + W) / ((Q : ℝ) * k) ≤ 7000 := by
    rw [div_le_iff₀ hQk]
    linarith
  rw [e] at h1
  rw [towerReadout_realised_iff]
  simp only [add_sub_cancel_right]
  exact window_count_zero hDc hDm hptr hW (by linarith) (by linarith)

set_option synthInstance.maxSize 4096 in
/-- ★★★ **The meeting of two clocks is an operational event of the record interface.** One
arena, one energy: two clocks of the family with no term between them and one pointer on the
gate "the two clocks are within `π/(20000 k)` on every axis", with no offset. From any meeting
start (the returning clock `12288 Q k` sites ahead; ray within `1/(4000 √k)`, pointer within
`1/(10⁸ k √k)`) and any reading time `t₁` in `[2561 Q k, 4500 Q k]` there is a count `m ≥ 1`
such that the fact "the pointer counted `m` over the last `2000 Q k`" is formed between the flow
times `2000 Q k` and `t₁`; and from any passing start (the returning clock `3 Q k` sites aside,
within the same radii) that fact is not realised at `t₁`. -/
theorem torus_out_back_meeting_operationalEvent {Q k : ℕ} (hk : 1 ≤ k)
    (hQ : 10 ^ 40 * k ^ 8 ≤ Q) (hL : L = 65536 * Q * k) {N : ℕ} (e : MeetIdx L ≃ Fin (N + 1))
    (V V' : Matrix.unitaryGroup (MeetIdx L) ℂ)
    (hV : ‖V.val - 1‖ ≤ 1 / (4000 * Real.sqrt k))
    (hV' : ‖V'.val - 1‖ ≤ 1 / (4000 * Real.sqrt k)) (θ θ' : ℕ → KTorus)
    (hθ : NearStart (1 / (10 ^ 8 * (k : ℝ) * Real.sqrt k)) (θ 0))
    (hθ' : NearStart (1 / (10 ^ 8 * (k : ℝ) * Real.sqrt k)) (θ' 0)) {t₁ : ℝ}
    (h1 : 2561 * (Q : ℝ) * k ≤ t₁) (h2 : t₁ ≤ 4500 * (Q : ℝ) * k) :
    ∃ m : ℕ, 1 ≤ m ∧ ∃ E : (meetReadout L Q k e).toApparatus.OperationalEvent
        (meetStart e (outBackRay hk hQ hL ![12288, 0, 0]) V θ),
      E.fact = ⟨((0 : Fin 1), 2000 * (Q : ℝ) * k), m, t₁⟩ ∧ E.before = 2000 * (Q : ℝ) * k
        ∧ E.control = meetStart e (outBackRay hk hQ hL ![12288, 3, 0]) V' θ' := by
  have hk1 : (1 : ℝ) ≤ k := by exact_mod_cast hk
  have hQr : (10 : ℝ) ^ 40 * (k : ℝ) ^ 8 ≤ Q := by exact_mod_cast hQ
  have hQ0 : (0 : ℝ) < Q := lt_of_lt_of_le (by positivity) hQr
  have hQk : (0 : ℝ) < Q * k := by positivity
  obtain ⟨hzero, hone⟩ := out_back_meeting_realised hk hQ hL e V hV θ hθ
  have h0 := hzero 0 (2000 * (Q : ℝ) * k) le_rfl (by positivity) (by nlinarith)
  rw [zero_add] at h0
  obtain ⟨m, hm, hr⟩ := hone (t₁ - 2000 * (Q : ℝ) * k) (2000 * (Q : ℝ) * k) (by nlinarith)
    (by nlinarith) (by linarith)
  rw [sub_add_cancel] at hr
  have hc := out_back_passing_realised hk hQ hL e V' hV' θ' hθ' (t₁ - 2000 * (Q : ℝ) * k)
    (2000 * (Q : ℝ) * k) (by nlinarith) (by positivity) (by nlinarith)
  rw [sub_add_cancel] at hc
  have hne : m ≠ 0 := by omega
  refine ⟨m, hm, ⟨((0 : Fin 1), 2000 * (Q : ℝ) * k), m, 2000 * (Q : ℝ) * k, t₁,
    ⟨by nlinarith, fun hx => hne (RecordApparatus.Realised.unique _ hx h0), hr⟩,
    meetStart e (outBackRay hk hQ hL ![12288, 3, 0]) V' θ',
    fun hx => hne (RecordApparatus.Realised.unique _ hx hc)⟩, rfl, rfl, rfl⟩

set_option maxHeartbeats 1600000 in
set_option synthInstance.maxSize 4096 in
/-- ★★★ **The region of rays cannot be uniform in `k`.** There is a unitary `V` within
`2/(25 √k)` of the identity such that, from the passing start turned by `V` and every pointer
within `1/(10⁸ k √k)` of `(1/12, 0)`, the meeting pointer's count over the window `[0, W]` is at
least `1`, for every `W` from `1000 Q k` to `7000 Q k`. `out_back_passing_realised` gives the
count `0` over the same windows from every turn within `1/(4000 √k)`: the largest radius for
which the passing start leaves no record lies between the two. The turned ray carries a weight
of order `1/k` on two clocks of the family that move together, and the pointer adds that weight
over a time of order `k`. -/
theorem out_back_passing_turned_count {Q k : ℕ} (hk : 1 ≤ k) (hQ : 10 ^ 40 * k ^ 8 ≤ Q)
    (hL : L = 65536 * Q * k) {N : ℕ} (e : MeetIdx L ≃ Fin (N + 1)) :
    ∃ V : Matrix.unitaryGroup (MeetIdx L) ℂ, ‖V.val - 1‖ ≤ 2 / (25 * Real.sqrt k)
      ∧ ∀ θ : ℕ → KTorus, NearStart (1 / (10 ^ 8 * (k : ℝ) * Real.sqrt k)) (θ 0) →
        ∀ W : ℝ, 1000 * (Q : ℝ) * k ≤ W → W ≤ 7000 * (Q : ℝ) * k →
          ∃ m : ℕ, 1 ≤ m ∧ (meetReadout L Q k e).toApparatus.Realised
            (meetStart e (outBackRay hk hQ hL ![12288, 3, 0]) V θ)
            ⟨((0 : Fin 1), W), m, W⟩ := by
  have hk1 : (1 : ℝ) ≤ k := by exact_mod_cast hk
  have hk0 : (0 : ℝ) < k := by linarith
  have hQr : (10 : ℝ) ^ 40 * (k : ℝ) ^ 8 ≤ Q := by exact_mod_cast hQ
  have hQ0 : (0 : ℝ) < Q := lt_of_lt_of_le (by positivity) hQr
  have hQk : (0 : ℝ) < Q * k := by positivity
  have hQ1 : 1 ≤ Q := by
    have : 1 ≤ 10 ^ 40 * k ^ 8 := Nat.one_le_iff_ne_zero.2 (by positivity)
    omega
  have hsq := meet_apart_le_sq hk1
  obtain ⟨r, hr⟩ : ∃ r : ℝ, r = Real.sqrt k := ⟨_, rfl⟩
  have hr1 : 1 ≤ r := by rw [hr]; exact Real.one_le_sqrt.2 hk1
  have hr0 : 0 < r := by linarith
  have hrr : r * r = k := by rw [hr]; exact Real.mul_self_sqrt hk0.le
  have hP := clocksMeetGate_isHermitian (L := L) k
  have hPP : clocksMeetGate L k * clocksMeetGate L k = clocksMeetGate L k :=
    coincProj_mul_self _ _ _
  have hH := compositeH_isHermitian (famClockH_isHermitian L Q k) (famClockH_isHermitian L Q k)
  -- the passing clocks are apart
  have hv := fwd_back_rel_le hk 1
  simp only [show (1 : Fin 3) ≠ 0 by decide, ↓reduceIte, sub_zero] at hv
  have hlo0 := torus_family_no_meeting_obs hk hQ hL (fastLo Q 0) (backLo Q) (famMom k 0)
    (backMom k) (fun l => famMom_eq_angle hk hQ1 hL 0 l) (fun l => backMom_eq_angle hk hQ1 hL l)
    (![12288, 3, 0] : Fin 3 → ℤ) 1 hv (by norm_num) (by norm_num)
    (T₁ := 7000 * (Q : ℝ) * k) (by positivity) le_rfl
  have hlo : ∀ s, 0 ≤ s → s ≤ 7000 * (Q : ℝ) * k →
      arenaObs (clocksMeetGate L k)
        (arenaKick (idxFreeU hH s) (outBackRay hk hQ hL ![12288, 3, 0]))
        ≤ (3 / (2000 * r)) ^ 2 := fun s hs0 hs => by
    rw [outBackRay, arenaObs_clocksMeetGate_placed, hr]
    exact (hlo0 s hs0 hs).trans hsq
  -- two clocks of the family that move together stay inside the gate
  have hto0 := torus_family_together_obs hk hQ hL (fastLo Q 0) (famMom k 0)
    (fun l => famMom_eq_angle hk hQ1 hL 0 l) (T₁ := 7000 * (Q : ℝ) * k) (by positivity) le_rfl
  have hto : ∀ s, 0 ≤ s → s ≤ 7000 * (Q : ℝ) * k →
      1 - 2 / (10 ^ 6 * (k : ℝ)) ≤ arenaObs (clocksMeetGate L k)
        (arenaKick (idxFreeU hH s) (prodRay (famRay hk hQ hL (fastLo Q 0))
          (placedRay L Q k 0 (famRay hk hQ hL (fastLo Q 0))))) := fun s hs0 hs => by
    rw [arenaObs_clocksMeetGate_placed]
    exact hto0 s hs0 hs
  have hx2 : (2 : ℝ) / (10 ^ 6 * k) ≤ 2 / 10 ^ 6 :=
    div_le_div_of_nonneg_left (by norm_num) (by norm_num) (by nlinarith)
  have hε0 : (0 : ℝ) ≤ 1 / (100 * r) := by positivity
  have hε : 1 / (100 * r) ≤ 1 / 2 := by
    rw [div_le_div_iff₀ (by positivity) (by norm_num)]
    nlinarith
  obtain ⟨V₀, hV₀n, hV₀⟩ := exists_turn_projAmp_ge hP hPP
    (outBackRay hk hQ hL ![12288, 3, 0])
    (prodRay (famRay hk hQ hL (fastLo Q 0)) (placedRay L Q k 0 (famRay hk hQ hL (fastLo Q 0))))
    hε0 hε
  refine ⟨V₀, ?_, fun θ hθ W hW1 hW2 => ?_⟩
  · have e8 : 8 * (1 / (100 * r)) = 2 / (25 * r) := by
      field_simp
      ring
    rw [← hr, ← e8]
    exact hV₀n
  · have hW0 : 0 ≤ W := by nlinarith
    obtain ⟨Dsp, η, hη, hDc, hDm, hD0, hptr, -, hlow⟩ :=
      meet_pointer_orbit hk hQ e (arenaKick V₀ (outBackRay hk hQ hL ![12288, 3, 0])) 1
        (by
          rw [show ((1 : Matrix.unitaryGroup (MeetIdx L) ℂ)).val = 1 from rfl, sub_self,
            norm_zero]
          positivity) θ hθ
    rw [← hr] at hη hlow
    have hst : meetStart e (arenaKick V₀ (outBackRay hk hQ hL ![12288, 3, 0])) 1 θ
        = meetStart e (outBackRay hk hQ hL ![12288, 3, 0]) V₀ θ := by
      rw [meetStart, meetStart, arenaKick_one]
    rw [hst] at hptr
    have hρ8 : 1 / (10 ^ 8 * (k : ℝ) * r) ≤ 1 / 10 ^ 8 := by
      rw [div_le_div_iff₀ (by positivity) (by norm_num)]
      nlinarith
    have hη' := abs_lt.1 hη
    have hamp : ∀ s, 0 ≤ s → s ≤ W →
        (1 / (125 * r)) ^ 2 ≤ arenaObs (clocksMeetGate L k)
          (arenaKick (idxFreeU hH s) (arenaKick V₀ (outBackRay hk hQ hL ![12288, 3, 0]))) :=
      fun s hs0 hs => by
        have h1 := hV₀ (idxFreeU hH s)
        have h2 : (999 / 1000 : ℝ) ≤ projAmp (clocksMeetGate L k)
            (arenaKick (idxFreeU hH s) (prodRay (famRay hk hQ hL (fastLo Q 0))
              (placedRay L Q k 0 (famRay hk hQ hL (fastLo Q 0))))) :=
          le_projAmp_of_sq_le (le_trans (by linarith) (hto s hs0 (hs.trans hW2)))
        have h3 : projAmp (clocksMeetGate L k)
            (arenaKick (idxFreeU hH s) (outBackRay hk hQ hL ![12288, 3, 0]))
            ≤ 3 / (2000 * r) :=
          projAmp_le_of_le_sq (by positivity) (hlo s hs0 (hs.trans hW2))
        have h4 : 1 / (125 * r)
            ≤ (1 / (100 * r) * (999 / 1000) - 3 / (2000 * r)) / (1 + 1 / (100 * r)) := by
          rw [le_div_iff₀ (by positivity)]
          have e1 : 1 / (125 * r) * (1 + 1 / (100 * r))
              = (1 / 125 + 1 / (12500 * r)) / r := by
            field_simp
            ring
          have e2 : 1 / (100 * r) * (999 / 1000) - 3 / (2000 * r) = 849 / 100000 / r := by
            field_simp
            ring
          rw [e1, e2]
          refine div_le_div_of_nonneg_right ?_ hr0.le
          have : 1 / (12500 * r) ≤ 1 / 12500 := by
            rw [div_le_div_iff₀ (by positivity) (by norm_num)]
            nlinarith
          linarith
        have h5 : (1 / (100 * r) * (999 / 1000) - 3 / (2000 * r)) / (1 + 1 / (100 * r))
            ≤ (1 / (100 * r) * projAmp (clocksMeetGate L k)
                (arenaKick (idxFreeU hH s) (prodRay (famRay hk hQ hL (fastLo Q 0))
                  (placedRay L Q k 0 (famRay hk hQ hL (fastLo Q 0)))))
              - projAmp (clocksMeetGate L k)
                (arenaKick (idxFreeU hH s) (outBackRay hk hQ hL ![12288, 3, 0])))
              / (1 + 1 / (100 * r)) :=
          div_le_div_of_nonneg_right
            (by linarith [mul_le_mul_of_nonneg_left h2 hε0]) (by positivity)
        rw [← projAmp_sq hP hPP]
        exact pow_le_pow_left₀ (by positivity) (h4.trans (h5.trans h1)) 2
    have hlowW := hlow 0 W (1 / (125 * r)) le_rfl hW0 hW2
      (by
        rw [div_le_div_iff₀ (by positivity) (by positivity)]
        nlinarith)
      hamp W le_rfl
    have e : 31 / (5 * (Q : ℝ)) * ((1 / (125 * r) - 1 / (2000 * r)) ^ 2 * (W - 0))
        = 279 / 800000 * (W / (Q * (r * r))) := by
      field_simp
      ring
    have hWq : 1000 ≤ W / ((Q : ℝ) * k) := by
      rw [le_div_iff₀ hQk]
      linarith
    rw [e, hrr] at hlowW
    obtain ⟨m, hm, hc⟩ := window_one_le_count (a := 0) (W := W) hDc hDm hptr hW0
      (by rw [hD0]; linarith) (by rw [hD0]; linarith) (by rw [zero_add]; linarith)
    refine ⟨m, hm, ?_⟩
    rw [towerReadout_realised_iff]
    simp only [sub_self]
    simp only [zero_add] at hc ⊢
    exact hc

/-- **The starts near two placed clocks**: the ray of `outBackRay c` turned by a unitary within
`r` of the identity, the pointer within `ρ` of `(1/12, 0)`. -/
def meetStartSet {Q k : ℕ} (hk : 1 ≤ k) (hQ : 10 ^ 40 * k ^ 8 ≤ Q) (hL : L = 65536 * Q * k)
    {N : ℕ} (e : MeetIdx L ≃ Fin (N + 1)) (c : Fin 3 → ℤ) (r ρ : ℝ) : Set (Tower N 0) :=
  turnedStartSet e (outBackRay hk hQ hL c) 0 r ρ

set_option synthInstance.maxSize 4096 in
/-- ★★ **The meeting starts and the passing starts each have non-zero symplectic volume**, and
every one of them is a start of `torus_out_back_meeting_operationalEvent` when `r` and `ρ` are
within the radii. -/
theorem towerVolume_meetStartSet_pos {Q k : ℕ} (hk : 1 ≤ k) (hQ : 10 ^ 40 * k ^ 8 ≤ Q)
    (hL : L = 65536 * Q * k) {N : ℕ} (e : MeetIdx L ≃ Fin (N + 1)) (c : Fin 3 → ℤ) {r ρ : ℝ}
    (hr : 0 < r) (hρ : 0 < ρ) : 0 < towerVolume N 0 (meetStartSet hk hQ hL e c r ρ) :=
  towerVolume_turnedStartSet_pos e _ 0 hr hρ

set_option synthInstance.maxSize 4096 in
/-- A point of `meetStartSet` is a start `meetStart` with its unitary and its pointer. -/
theorem mem_meetStartSet_iff {Q k : ℕ} (hk : 1 ≤ k) (hQ : 10 ^ 40 * k ^ 8 ≤ Q)
    (hL : L = 65536 * Q * k) {N : ℕ} (e : MeetIdx L ≃ Fin (N + 1)) (c : Fin 3 → ℤ) (r ρ : ℝ)
    (z : Tower N 0) :
    z ∈ meetStartSet hk hQ hL e c r ρ ↔ ∃ V : Matrix.unitaryGroup (MeetIdx L) ℂ,
      ‖V.val - 1‖ < r ∧ ∃ θ : ℕ → KTorus, (∀ j, NearStart ρ (θ j))
        ∧ z = meetStart e (outBackRay hk hQ hL c) V θ := Iff.rfl

end Meet

end CSD.RecordLayer
