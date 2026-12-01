/-
Copyright (c) 2026 Zayn Blore. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zayn Blore
-/
module

public import CsdLean4.RecordLayer.UnifiedReleasedOneRun
public import CsdLean4.RecordLayer.ArcWindow
public import CsdLean4.LF4.ControlledStep
public import CsdLean4.LF4.EchoLiouville

/-!
# The released return: a count stopped by the detector's record

**Category:** 7-SigmaLayer (the record layer). BACKLOG #437 (obligation UO-26, the mechanism
of UA-22 (d); link L2 of the skeleton, `specs/unified-record-spacetime-plan.md` §9.4,
condition R7; routes (γ8e) and (γ8f) of the task plans; contracts UD-292, UD-293 and UD-294).

In UD-289 to UD-291 the clock's pointer is stopped by the return carrier: its observable is
the clock's quadrature times "the return carrier is not on the receiver's region". The
detector's record of the arrival is a second pointer beside it, and neither pointer reads
the other. Here the pointer that counts the clock's ticks is stopped by the detector's
**record**: its observable is the clock's quadrature times a window of the detector
pointer's moving angle, the term of UA-20. While the detector rests the pointer follows the
clock, one tick record a turn; once the detector has displayed the drive is zero. The
number of tick records then fixed is a count written by the arrival's record.

**The arena.** `(KSigma × T²) × T²` with the energy
`H(s) + G₁(s) h₁(χ₂) + w(χ₁) K(s) h₃(ψ₂)`: the first added pointer `χ` (the detector) is
coupled to `G₁`, the second `ψ` (the stamp) to `w(χ₁) K`, `w` a smooth window of the
detector's moving angle. With `ψ₂` held the rest moves by the Hamiltonian flow of
`H + G₁ h₁(χ₂) + h₃(ψ₂) w(χ₁) K` on the arena with the detector (`stampFlow_apply`), which
is not of the step form: `χ₂` is not conserved unless `h₃(ψ₂) = 0`.

* `windowObs`, `contMDiff_windowObs` — the observable `w(χ₁) K(s)`;
* `stampFlow`, ★★ `stampFlow_apply`, `continuous_stampFlow`;
* `stampShift`, `continuous_stampShift`, ★ `stampFlow_snd` — the stamp's displacement, at
  every start;
* `stampFlow_fst_of_lift_eq_zero`, ★ `stampFlow_fst_snd_of_lift_eq_zero`,
  ★★ `stampShift_of_lift_eq_zero` — **on a fibre `h₃(ψ₂) = 0` the arena and the detector
  run as without the stamp, and the stamp's displacement is
  `h₃'(ψ₂) ∫₀ᵗ w(χ₁(u)) K(s(u)) du` along that run**;
* `abs_stampShift_sub_le`, `abs_windowObs_le_two`;
* `stampDynamics`, `stampReadout` — the arena as a dynamics with a tick readout of three
  pointers, with the measure `echoVolume ⊗ vol`;
* `stampArrivalStarts`, `stampZeroStarts`, `stampReadingStarts` and their openness
  (`continuous_stampDetectorAngle`, `isOpen_stampDetectorTube`): the first two are stated in
  the detector's angle along the run of the whole arena, so no fibre is fixed;
* ★ `stampArrivalStarts_counts`, ★ `stampZeroStarts_count` — the detector's counts from such
  starts, read off where its angle is at four flow times
  (`not_mem_displayArc_of_mem_coe_Ioo`, `not_mem_readyArc_of_mem_coe_Ioo`, `stampFlow_zero`);
* `stampDetectorAngle_of_lift_eq_zero`, ★★ `exists_mem_stampArrivalStarts`,
  ★ `mem_stampZeroStarts_of_lift_eq_zero` — a start on a fibre `h₃(ψ₂) = 0` is such a start
  when its displacement without the stamp has the bounds of UD-287;
* ★★ `stamp_arrival_reading`, ★★ `stamp_idle_reading` — the three facts of one run and the
  control, from every start of an open set of the whole arena (UD-293).

**The instance.** The arena of UD-289 (the event carrier with its pointer, the placed clock
beside it, the released return carrier) with the detector of UD-285 and the stamp. The
stamp is coupled to the placed clock's quadrature `placedClockY` through the window
`arcWindow (1/6) (7/30) (1/6)` of the detector's angle: `1` on `[0, 1/3]`, `0` on
`[2/5, 14/15]`.

* `sectorEnergy_released_run`, ★★ `stampShift_released_sine` — on the released arena, on
  the fibres where both profiles vanish, from a product ray: if the stamp's observable
  reads `sin(R u)` along the run, its displacement is `gatedSineShift` with the gate
  `1 − w(a₁ + d(u))`, `d` the detector's displacement;
* `placedClockY`, `arenaObs_placedClockY`, ★★ `arenaObs_placedClockY_run`,
  ★ `abs_arenaObs_placedClockY_le_one`, `abs_arenaObs_one_kronecker_regionProj_le_one`;
* `releasedStamp_numbers`, `placedStampReadout`; the prepared start is
  `placedOneRunStart` of UD-291: detector and stamp at `1/12`, all fibres `0`;
* ★★★ `released_stamp_open_starts` — **the arrival's record stops the count**: an open set
  of starts around the prepared one, in every coordinate, such that from each of its
  starts, at every flow time `t` of
  `[1250 (m² + n²)(π/2 + 6/k) − θ, 1250 (m² + n²)(π/2 + 8/k) − θ]`, the three facts "the
  detector has counted `0` at `1250 (m² + n²)(π/2 − 1/k) − θ`", "it has counted `1` at
  `1250 (m² + n²)(π/2 + 6/k) − θ`" and "the stamp has counted `c` at `t`" are recorded
  facts of the one run, and `|2π c − R (625π (m² + n²) − θ)| ≤ 62π`;
* ★★★ `released_stamp_idle_open_starts` — **the control**: with the event pointer coupled
  to nothing the detector has counted `0` at the later time and the stamp follows the
  clock up to it, `|2π c − R t| ≤ 2π`;
* `isOpenPosMeasure_stampMeasure`, ★★★ `released_stamp_measure_pos`,
  ★★★ `released_stamp_idle_measure_pos` — both sets of starts have positive measure for the
  measure of the dynamics (UD-294).

## Honest scope

⚠️ **The run off the fibres where the stamp's profile vanishes is not described.** Off
them the detector's conserved angle moves at the rate `−h₃(ψ₂) w'(χ₁) K` and no flow is
solved (UD-233 has the same limit for the arena's own pointer). Since UD-293 the statements
hold from every start of an open set of the whole arena all the same: the flow is continuous
in its start, the detector's two counts are fixed by where its angle is at four flow times,
and at the prepared start those positions are strictly inside open arcs. That gives no size
for the open set and no bound in `|h₃(ψ₂)|`; it is the argument of UD-287 and UD-290, not a
perturbation estimate.

⚠️ **Positive measure is for the symplectic volume, not for `μ_FS ⊗ vol ⊗ vol ⊗ vol`.** The
measure of the dynamics is the symplectic volume of the arena with the detector, times Haar
on the stamp's torus (`LF4/EchoLiouville.lean`). Since UD-294 it charges every nonempty open
set (`isOpenPosMeasure_echoVolume`), so the sets of starts have positive measure
(`released_stamp_measure_pos`, `released_stamp_idle_measure_pos`). That this measure is a
multiple of `μ_FS ⊗ vol ⊗ vol ⊗ vol` is not proved for this arena, so the statement is not
about the measure of UD-291.

⚠️ **A stopped count, not a copy.** The stamp is driven by the clock itself and stopped by
the detector's record. It does not read another pointer's count: no pointer here reads the
clock's pointer of UD-291, which is not on this arena.

⚠️ **The count is fixed late.** The stamp runs until the detector's pointer has left its
ready arc, which takes the detector's reading time `8750 (m² + n²)/k`. The error is
thirty-one ticks, against sixteen in UD-289. The count is held only up to
`1250 (m² + n²)(π/2 + 8/k) − θ`: after that the detector's pointer is not located.

⚠️ **A smooth window of the angle, not the displaying arc** (UA-20): it is `1` on the ready
arc and beyond it up to `1/3`, and `0` on part of the displaying arc.

⚠️ **The count is not computed**, the open set is not exhibited, and the run off the
prepared start is not described, as UD-287 and UD-290.

⚠️ **Unchanged from UD-289:** the clock does not hop, the ring is even, flow times, the
speeds and `c = 1` supplied (UO-32), the event's pointer not read.

No new assumption: the term is UA-20's, here over an added pointer; the pointer tori are
UA-15 (a) (b); the clock beside the carrier is UA-17 (c); the reading is UA-18 (c) (e) with
the gate of UA-22 (d) replaced by the detector's record.

References: `specs/BACKLOG.md` #437; `specs/unified-record-spacetime-plan.md` (UA-12, UA-15,
UA-17, UA-18, UA-20, UA-22, UO-26, UD-233, UD-285, UD-287, UD-289, UD-290, UD-291, UD-292;
§9.4, R7); `specs/unified-records-spacetime-task-plans.md` (§9, route (γ8e));
`LF4/ControlledStep.lean` (`torusWindow`, the term over the arena's own pointer);
`LF4/EchoLiouville.lean` (`echoVolume_map_hamiltonianFlow`); `LF4/PointerStep.lean`
(`hamiltonianFlow_stepEnergy`, `map_hamiltonianFlow_stepEnergy`);
`RecordLayer/ArcWindow.lean` (`arcWindow`);
`RecordLayer/UnifiedGatedReading.lean` (`gated_pointer_count`);
`RecordLayer/UnifiedReleasedOpen.lean` (`stepShift`, `stepPointer_flow`,
`released_shifted_shift_bounds`); `RecordLayer/UnifiedReleasedReading.lean`
(`gatedSineShift`); `RecordLayer/UnifiedReleasedPlacedClock.lean` (`placedClockH`,
`placedClockRay`); `RecordLayer/UnifiedReleasedOneRun.lean` (`twoStepPointer`,
`stepFlow_fst_of_lift_eq_zero`); `specs/future-work.md`.
-/

@[expose] public section

noncomputable section

open CSD.CV CSD.LF4 CSD.SigmaLayer Projectivization Matrix.UnitaryGroup MeasureTheory
open NormedSpace Set
open scoped Manifold ContDiff Matrix Matrix.Norms.L2Operator LinearAlgebra.Projectivization
open scoped Topology Kronecker

namespace CSD.RecordLayer

/-! ### The arena with the detector and a stamp that reads it -/

section Stamp

variable {N : ℕ} {h₁ h₃ w : ℝ → ℝ} {H G₁ K : KSigma (N + 1) → ℝ}

/-- **The stamp's observable**: a window of the first added pointer's moving angle times an
observable of the arena. -/
def windowObs (K : KSigma (N + 1) → ℝ) (hw : Function.Periodic w 1) (y : EchoSigma N) : ℝ :=
  torusWindow hw y.2 * K y.1

theorem contMDiff_windowObs (hK : ContMDiff 𝓘(ℝ, ArenaModel N) 𝓘(ℝ, ℝ) ∞ K)
    (hw : Function.Periodic w 1) (hcw : ContDiff ℝ ∞ w) :
    ContMDiff 𝓘(ℝ, EchoModel N) 𝓘(ℝ, ℝ) ∞ (windowObs K hw) :=
  ((contMDiff_torusWindow hw hcw).comp
    (Prod.contMDiff_snd_self (E := ArenaModel N) (F := ℝ × ℝ) (M := KSigma (N + 1))
      (N := KTorus))).mul
    (hK.comp (Prod.contMDiff_fst_self (E := ArenaModel N) (F := ℝ × ℝ) (M := KSigma (N + 1))
      (N := KTorus)))

variable (hH : ContMDiff 𝓘(ℝ, ArenaModel N) 𝓘(ℝ, ℝ) ∞ H)
  (hG₁ : ContMDiff 𝓘(ℝ, ArenaModel N) 𝓘(ℝ, ℝ) ∞ G₁)
  (hK : ContMDiff 𝓘(ℝ, ArenaModel N) 𝓘(ℝ, ℝ) ∞ K)
  (hh₁ : Function.Periodic h₁ 1) (hch₁ : ContDiff ℝ ∞ h₁)
  (hh₃ : Function.Periodic h₃ 1) (hch₃ : ContDiff ℝ ∞ h₃)
  (hw : Function.Periodic w 1) (hcw : ContDiff ℝ ∞ w)

/-- **The flow with the detector and the stamp**: the Hamiltonian flow on
`(KSigma × T²) × T²` of `H(s) + G₁(s) h₁(χ₂) + w(χ₁) K(s) h₃(ψ₂)`. -/
def stampFlow (t : ℝ) : TriSigma N → TriSigma N :=
  (stepForm_isSymplectic (stepForm_isSymplectic (arenaForm_isSymplectic N))).hamiltonianFlow
    (contMDiff_stepEnergy (contMDiff_stepEnergy hH hG₁ hh₁ hch₁) (contMDiff_windowObs hK hw hcw)
      hh₃ hch₃) t

/-- ★★ **The flow is a skew product over the stamp's conserved angle.** With `ψ₂` held, the
arena and the detector move by the Hamiltonian flow of `H + G₁ h₁(χ₂) + h₃(ψ₂) w(χ₁) K`;
the stamp's moving angle advances by `h₃'(ψ₂)` times the accumulated `w(χ₁) K`. -/
theorem stampFlow_apply (t : ℝ) (x : EchoSigma N) (ψ : KTorus) :
    stampFlow hH hG₁ hK hh₁ hch₁ hh₃ hch₃ hw hcw t (x, ψ)
      = ((stepForm_isSymplectic (arenaForm_isSymplectic N)).hamiltonianFlow
            (contMDiff_add_const_smul (contMDiff_stepEnergy hH hG₁ hh₁ hch₁)
              (contMDiff_windowObs hK hw hcw) (hh₃.lift ψ.2)) t x,
          (ψ.1 + ((hh₃.deriv_periodic.lift ψ.2 * ∫ u in (0 : ℝ)..t,
              windowObs K hw ((stepForm_isSymplectic (arenaForm_isSymplectic N)).hamiltonianFlow
                (contMDiff_add_const_smul (contMDiff_stepEnergy hH hG₁ hh₁ hch₁)
                  (contMDiff_windowObs hK hw hcw) (hh₃.lift ψ.2)) u x) : ℝ) :
            AddCircle (1 : ℝ)), ψ.2)) :=
  hamiltonianFlow_stepEnergy (stepForm_isSymplectic (arenaForm_isSymplectic N))
    (contMDiff_stepEnergy hH hG₁ hh₁ hch₁) (contMDiff_windowObs hK hw hcw) hh₃ hch₃ t x ψ

/-- The flow is continuous in time and start. -/
theorem continuous_stampFlow :
    Continuous fun p : ℝ × TriSigma N =>
      stampFlow hH hG₁ hK hh₁ hch₁ hh₃ hch₃ hw hcw p.1 p.2 :=
  continuous_integralFlow ((stepForm_isSymplectic (stepForm_isSymplectic
    (arenaForm_isSymplectic N))).contMDiff_hamiltonianVectorField_tangent
      (contMDiff_stepEnergy (contMDiff_stepEnergy hH hG₁ hh₁ hch₁)
        (contMDiff_windowObs hK hw hcw) hh₃ hch₃))

/-- The stamp's observable along the run is continuous in start and time. -/
theorem continuous_stampIntegrand :
    Continuous (Function.uncurry fun (z : TriSigma N) (u : ℝ) =>
      windowObs K hw (stampFlow hH hG₁ hK hh₁ hch₁ hh₃ hch₃ hw hcw u z).1) :=
  (contMDiff_windowObs hK hw hcw).continuous.comp (continuous_fst.comp
    ((continuous_stampFlow hH hG₁ hK hh₁ hch₁ hh₃ hch₃ hw hcw).comp
      (continuous_snd.prodMk continuous_fst)))

/-- On a fibre where the stamp's profile vanishes, the arena with the detector moves by its
own flow. -/
theorem stampFlow_fst_of_lift_eq_zero (x : EchoSigma N) {ψ : KTorus}
    (h0 : hh₃.lift ψ.2 = 0) (u : ℝ) :
    (stampFlow hH hG₁ hK hh₁ hch₁ hh₃ hch₃ hw hcw u (x, ψ)).1
      = (stepForm_isSymplectic (arenaForm_isSymplectic N)).hamiltonianFlow
        (contMDiff_stepEnergy hH hG₁ hh₁ hch₁) u x := by
  rw [stampFlow_apply]
  exact congrFun (congrFun (hamiltonianFlow_congr
    (stepForm_isSymplectic (arenaForm_isSymplectic N))
    (by rw [h0, zero_smul, add_zero])
    (contMDiff_add_const_smul (contMDiff_stepEnergy hH hG₁ hh₁ hch₁)
      (contMDiff_windowObs hK hw hcw) (hh₃.lift ψ.2))
    (contMDiff_stepEnergy hH hG₁ hh₁ hch₁)) u) x

/-- **The stamp's displacement** from the start `z` at the flow time `t`. -/
def stampShift (z : TriSigma N) (t : ℝ) : ℝ :=
  hh₃.deriv_periodic.lift z.2.2 * ∫ u in (0 : ℝ)..t,
    windowObs K hw (stampFlow hH hG₁ hK hh₁ hch₁ hh₃ hch₃ hw hcw u z).1

/-- ★ **The stamp's displacement is continuous in the start and the flow time together.** -/
theorem continuous_stampShift :
    Continuous fun p : TriSigma N × ℝ =>
      stampShift hH hG₁ hK hh₁ hch₁ hh₃ hch₃ hw hcw p.1 p.2 :=
  ((continuous_periodicLift _ (hch₃.continuous_deriv (by simp))).comp
      (continuous_snd.comp (continuous_snd.comp continuous_fst))).mul
    (intervalIntegral.continuous_parametric_primitive_of_continuous (μ := volume)
      (continuous_stampIntegrand hH hG₁ hK hh₁ hch₁ hh₃ hch₃ hw hcw))

/-- ★ **The stamp at the flow time `t`** is its start moved by its displacement, from every
start. -/
theorem stampFlow_snd (z : TriSigma N) (t : ℝ) :
    (stampFlow hH hG₁ hK hh₁ hch₁ hh₃ hch₃ hw hcw t z).2
      = pshift (stampShift hH hG₁ hK hh₁ hch₁ hh₃ hch₃ hw hcw z t) z.2 := by
  obtain ⟨x, ψ⟩ := z
  have hb : ∀ u : ℝ, (stampFlow hH hG₁ hK hh₁ hch₁ hh₃ hch₃ hw hcw u (x, ψ)).1
      = (stepForm_isSymplectic (arenaForm_isSymplectic N)).hamiltonianFlow
        (contMDiff_add_const_smul (contMDiff_stepEnergy hH hG₁ hh₁ hch₁)
          (contMDiff_windowObs hK hw hcw) (hh₃.lift ψ.2)) u x := fun u => by
    rw [stampFlow_apply]
  show (stampFlow hH hG₁ hK hh₁ hch₁ hh₃ hch₃ hw hcw t (x, ψ)).2
    = (ψ.1 + ((stampShift hH hG₁ hK hh₁ hch₁ hh₃ hch₃ hw hcw (x, ψ) t : ℝ) :
        AddCircle (1 : ℝ)), ψ.2)
  unfold stampShift
  simp only [hb]
  rw [stampFlow_apply]

/-- ★ **On a fibre where the stamp's profile vanishes, the detector's pointer** is its start
moved by the displacement it has without the stamp. -/
theorem stampFlow_fst_snd_of_lift_eq_zero (x : EchoSigma N) {ψ : KTorus}
    (h0 : hh₃.lift ψ.2 = 0) (t : ℝ) :
    (stampFlow hH hG₁ hK hh₁ hch₁ hh₃ hch₃ hw hcw t (x, ψ)).1.2
      = pshift (stepShift hH hG₁ hh₁ hch₁ x t) x.2 := by
  rw [stampFlow_fst_of_lift_eq_zero hH hG₁ hK hh₁ hch₁ hh₃ hch₃ hw hcw x h0 t]
  exact stepPointer_flow hH hG₁ hh₁ hch₁ x t

/-- ★★ **The stamp's displacement on the fibres where both profiles vanish.** The arena runs
by its own flow, the detector's angle is `χ₁` plus its displacement without the stamp, and
the stamp advances by `h₃'(ψ₂) ∫₀ᵗ w(χ₁(u)) K(s(u)) du` along that run. -/
theorem stampShift_of_lift_eq_zero (s : KSigma (N + 1)) {χ ψ : KTorus}
    (h1 : hh₁.lift χ.2 = 0) (h3 : hh₃.lift ψ.2 = 0) (t : ℝ) :
    stampShift hH hG₁ hK hh₁ hch₁ hh₃ hch₃ hw hcw ((s, χ), ψ) t
      = hh₃.deriv_periodic.lift ψ.2 * ∫ u in (0 : ℝ)..t,
          hw.lift (χ.1 + ((stepShift hH hG₁ hh₁ hch₁ (s, χ) u : ℝ) : AddCircle (1 : ℝ)))
            * K ((arenaForm_isSymplectic N).hamiltonianFlow hH u s) := by
  unfold stampShift
  refine congrArg (fun r : ℝ => hh₃.deriv_periodic.lift ψ.2 * r)
    (intervalIntegral.integral_congr fun u _ => ?_)
  show windowObs K hw (stampFlow hH hG₁ hK hh₁ hch₁ hh₃ hch₃ hw hcw u ((s, χ), ψ)).1 = _
  rw [stampFlow_fst_of_lift_eq_zero hH hG₁ hK hh₁ hch₁ hh₃ hch₃ hw hcw (s, χ) h3 u]
  have hp : ((stepForm_isSymplectic (arenaForm_isSymplectic N)).hamiltonianFlow
      (contMDiff_stepEnergy hH hG₁ hh₁ hch₁) u (s, χ)).2
      = pshift (stepShift hH hG₁ hh₁ hch₁ (s, χ) u) χ :=
    stepPointer_flow hH hG₁ hh₁ hch₁ (s, χ) u
  show hw.lift ((stepForm_isSymplectic (arenaForm_isSymplectic N)).hamiltonianFlow
      (contMDiff_stepEnergy hH hG₁ hh₁ hch₁) u (s, χ)).2.1
    * K ((stepForm_isSymplectic (arenaForm_isSymplectic N)).hamiltonianFlow
      (contMDiff_stepEnergy hH hG₁ hh₁ hch₁) u (s, χ)).1 = _
  rw [hp, stepFlow_fst_of_lift_eq_zero hH hG₁ hh₁ hch₁ s h1 u]
  rfl

/-- **The stamp's travel at any start.** With `|w(χ₁) K| ≤ C` everywhere, between two flow
times its displacement changes by at most `|h₃'(ψ₂)| C (t − s)`. -/
theorem abs_stampShift_sub_le {C : ℝ} (hWb : ∀ y, |windowObs K hw y| ≤ C) (z : TriSigma N)
    {s t : ℝ} (hst : s ≤ t) :
    |stampShift hH hG₁ hK hh₁ hch₁ hh₃ hch₃ hw hcw z t
        - stampShift hH hG₁ hK hh₁ hch₁ hh₃ hch₃ hw hcw z s|
      ≤ |hh₃.deriv_periodic.lift z.2.2| * (C * (t - s)) := by
  have hc : Continuous fun u : ℝ =>
      windowObs K hw (stampFlow hH hG₁ hK hh₁ hch₁ hh₃ hch₃ hw hcw u z).1 :=
    (continuous_stampIntegrand hH hG₁ hK hh₁ hch₁ hh₃ hch₃ hw hcw).comp
      (continuous_const.prodMk continuous_id)
  have hsub := intervalIntegral.integral_interval_sub_left (μ := volume)
    (hc.intervalIntegrable 0 t) (hc.intervalIntegrable 0 s)
  have hb : ‖∫ u in s..t,
      windowObs K hw (stampFlow hH hG₁ hK hh₁ hch₁ hh₃ hch₃ hw hcw u z).1‖
      ≤ C * |t - s| :=
    intervalIntegral.norm_integral_le_of_norm_le_const fun u _ => by
      rw [Real.norm_eq_abs]
      exact hWb _
  rw [Real.norm_eq_abs, abs_of_nonneg (sub_nonneg.2 hst)] at hb
  unfold stampShift
  rw [← mul_sub, hsub, abs_mul]
  exact mul_le_mul_of_nonneg_left hb (abs_nonneg _)

/-- The stamp's observable is at most `2` in size when the window is at most `1` and the
arena's observable at most `2`. -/
theorem abs_windowObs_le_two (hw1 : ∀ x, |w x| ≤ 1) (hKb : ∀ s, |K s| ≤ 2)
    (y : EchoSigma N) : |windowObs K hw y| ≤ 2 := by
  obtain ⟨a, ha⟩ := QuotientAddGroup.mk_surjective y.2.1
  have hl : |torusWindow hw y.2| ≤ 1 := by
    show |hw.lift y.2.1| ≤ 1
    rw [← ha]
    exact hw1 a
  unfold windowObs
  rw [abs_mul]
  calc |torusWindow hw y.2| * |K y.1| ≤ 1 * 2 :=
        mul_le_mul hl (hKb _) (abs_nonneg _) zero_le_one
    _ = 2 := one_mul 2

/-! ### The arena as a dynamics with a tick readout of three pointers -/

set_option synthInstance.maxSize 1024 in
/-- **The arena with the detector and the stamp as a `ConstraintDynamics`**: the flow
`stampFlow`, with the measure `echoVolume ⊗ vol`, the symplectic volume of the arena with
the detector times Haar on the stamp's torus. -/
def stampDynamics : ConstraintDynamics (TriSigma N) where
  muL := ⟨(echoVolume N).prod (volume : Measure KTorus), inferInstance⟩
  flow := stampFlow hH hG₁ hK hh₁ hch₁ hh₃ hch₃ hw hcw
  measurable_flow t := ((stepForm_isSymplectic (stepForm_isSymplectic
    (arenaForm_isSymplectic N))).continuous_hamiltonianFlow
      (contMDiff_stepEnergy (contMDiff_stepEnergy hH hG₁ hh₁ hch₁)
        (contMDiff_windowObs hK hw hcw) hh₃ hch₃) t).measurable
  flow_zero x :=
    integralFlow_zero ((stepForm_isSymplectic (stepForm_isSymplectic
      (arenaForm_isSymplectic N))).contMDiff_hamiltonianVectorField_tangent
        (contMDiff_stepEnergy (contMDiff_stepEnergy hH hG₁ hh₁ hch₁)
          (contMDiff_windowObs hK hw hcw) hh₃ hch₃)) x
  flow_add s t x :=
    integralFlow_add ((stepForm_isSymplectic (stepForm_isSymplectic
      (arenaForm_isSymplectic N))).contMDiff_hamiltonianVectorField_tangent
        (contMDiff_stepEnergy (contMDiff_stepEnergy hH hG₁ hh₁ hch₁)
          (contMDiff_windowObs hK hw hcw) hh₃ hch₃)) s t x
  flow_preserves t :=
    ⟨((stepForm_isSymplectic (stepForm_isSymplectic
        (arenaForm_isSymplectic N))).continuous_hamiltonianFlow
        (contMDiff_stepEnergy (contMDiff_stepEnergy hH hG₁ hh₁ hch₁)
          (contMDiff_windowObs hK hw hcw) hh₃ hch₃) t).measurable,
      map_hamiltonianFlow_stepEnergy (stepForm_isSymplectic (arenaForm_isSymplectic N))
        (contMDiff_stepEnergy hH hG₁ hh₁ hch₁) (contMDiff_windowObs hK hw hcw) hh₃ hch₃
        (echoVolume N) t fun _ => echoVolume_map_hamiltonianFlow _ t⟩

set_option synthInstance.maxSize 1024 in
/-- **The tick readout of the three pointers**: `0` the arena's own, `1` the detector's,
`2` the stamp's. Each rests when its first angle is in `readyArc 2` and displays when it is
in `displayArc`. -/
def stampReadout :
    TickReadout (stampDynamics hH hG₁ hK hh₁ hch₁ hh₃ hch₃ hw hcw) (Fin 3) where
  rest i := twoStepPointer i ⁻¹' readyArc 2
  disp i := twoStepPointer i ⁻¹' displayArc
  continuous_flow := continuous_stampFlow hH hG₁ hK hh₁ hch₁ hh₃ hch₃ hw hcw
  rest_sigmaClosed i := isSigmaClosed_readyArc.preimage (continuous_twoStepPointer i)
  disp_sigmaClosed i := isSigmaClosed_displayArc.preimage (continuous_twoStepPointer i)
  disjoint _ := readyArc_disjoint_displayArc.preimage _

/-! ### The open sets of starts -/

/-- The detector's first angle along the run is continuous in the start and the flow time. -/
theorem continuous_stampDetectorAngle :
    Continuous fun p : TriSigma N × ℝ =>
      (stampFlow hH hG₁ hK hh₁ hch₁ hh₃ hch₃ hw hcw p.2 p.1).1.2.1 :=
  continuous_fst.comp (continuous_snd.comp (continuous_fst.comp
    ((continuous_stampFlow hH hG₁ hK hh₁ hch₁ hh₃ hch₃ hw hcw).comp
      (continuous_snd.prodMk continuous_fst))))

/-- The starts whose detector angle stays in an open set of the circle over a closed stretch
of flow time form an open set. -/
theorem isOpen_stampDetectorTube {V : Set (AddCircle (1 : ℝ))} (hV : IsOpen V) (a b : ℝ) :
    IsOpen {z : TriSigma N | ∀ t ∈ Icc a b,
      (stampFlow hH hG₁ hK hh₁ hch₁ hh₃ hch₃ hw hcw t z).1.2.1 ∈ V} := by
  rw [isOpen_iff_eventually]
  intro z hz
  exact isCompact_Icc.eventually_forall_of_forall_eventually
    (P := fun (y : TriSigma N) (t : ℝ) =>
      (stampFlow hH hG₁ hK hh₁ hch₁ hh₃ hch₃ hw hcw t y).1.2.1 ∈ V)
    fun t ht => (hV.preimage
      (continuous_stampDetectorAngle hH hG₁ hK hh₁ hch₁ hh₃ hch₃ hw hcw)).mem_nhds (hz t ht)

/-- **The arrival starts for the flow times `τ`, `b`, `t`**: the detector's angle starts in
the open arc `(0, 1/6)`, stays in `(0, 1/3)` up to `τ`, stays in `(1/6, 1)` from `τ` to `t`,
and is in `(1/3, 5/6)` at `b`. No fibre is fixed. -/
def stampArrivalStarts (τ b t : ℝ) : Set (TriSigma N) :=
  {z | z.1.2.1 ∈ ((↑) : ℝ → AddCircle (1 : ℝ)) '' Ioo (0 : ℝ) (1 / 6)
    ∧ (∀ u ∈ Icc (0 : ℝ) τ, (stampFlow hH hG₁ hK hh₁ hch₁ hh₃ hch₃ hw hcw u z).1.2.1
        ∈ ((↑) : ℝ → AddCircle (1 : ℝ)) '' Ioo (0 : ℝ) (1 / 3))
    ∧ (∀ u ∈ Icc τ t, (stampFlow hH hG₁ hK hh₁ hch₁ hh₃ hch₃ hw hcw u z).1.2.1
        ∈ ((↑) : ℝ → AddCircle (1 : ℝ)) '' Ioo (1 / 6 : ℝ) 1)
    ∧ (stampFlow hH hG₁ hK hh₁ hch₁ hh₃ hch₃ hw hcw b z).1.2.1
        ∈ ((↑) : ℝ → AddCircle (1 : ℝ)) '' Ioo (1 / 3 : ℝ) (5 / 6)}

/-- **The idle starts for the flow time `t`**: the detector's angle stays in the open arc
`(0, 1/3)` up to `t`. No fibre is fixed. -/
def stampZeroStarts (t : ℝ) : Set (TriSigma N) :=
  {z | ∀ u ∈ Icc (0 : ℝ) t, (stampFlow hH hG₁ hK hh₁ hch₁ hh₃ hch₃ hw hcw u z).1.2.1
    ∈ ((↑) : ℝ → AddCircle (1 : ℝ)) '' Ioo (0 : ℝ) (1 / 3)}

/-- **The reading starts around `z₀`**: the stamp's displacement within `η` of that of `z₀`
at every flow time of `[0, T]`, its rate below `v`, and its angle in the open arc
`(a − ζ, a + ζ)`. -/
def stampReadingStarts (z₀ : TriSigma N) (T η v a ζ : ℝ) : Set (TriSigma N) :=
  {z | (∀ t ∈ Icc (0 : ℝ) T,
      |stampShift hH hG₁ hK hh₁ hch₁ hh₃ hch₃ hw hcw z t
        - stampShift hH hG₁ hK hh₁ hch₁ hh₃ hch₃ hw hcw z₀ t| < η)
    ∧ 2 * |hh₃.deriv_periodic.lift z.2.2| < v
    ∧ z.2.1 ∈ ((↑) : ℝ → AddCircle (1 : ℝ)) '' Ioo (a - ζ) (a + ζ)}

theorem isOpen_stampArrivalStarts (τ b t : ℝ) :
    IsOpen (stampArrivalStarts hH hG₁ hK hh₁ hch₁ hh₃ hch₃ hw hcw τ b t) := by
  have hc := continuous_stampDetectorAngle hH hG₁ hK hh₁ hch₁ hh₃ hch₃ hw hcw
  have ho : ∀ lo hi : ℝ, IsOpen (((↑) : ℝ → AddCircle (1 : ℝ)) '' Ioo lo hi) := fun lo hi =>
    QuotientAddGroup.isOpenMap_coe _ isOpen_Ioo
  exact (((ho 0 (1 / 6)).preimage (continuous_fst.comp (continuous_snd.comp continuous_fst))).inter
    ((isOpen_stampDetectorTube hH hG₁ hK hh₁ hch₁ hh₃ hch₃ hw hcw (ho 0 (1 / 3)) 0 τ).inter
      ((isOpen_stampDetectorTube hH hG₁ hK hh₁ hch₁ hh₃ hch₃ hw hcw (ho (1 / 6) 1) τ t).inter
        ((ho (1 / 3) (5 / 6)).preimage (hc.comp (continuous_id.prodMk continuous_const))))))

theorem isOpen_stampZeroStarts (t : ℝ) :
    IsOpen (stampZeroStarts hH hG₁ hK hh₁ hch₁ hh₃ hch₃ hw hcw t) :=
  isOpen_stampDetectorTube hH hG₁ hK hh₁ hch₁ hh₃ hch₃ hw hcw
    (QuotientAddGroup.isOpenMap_coe _ isOpen_Ioo) 0 t

theorem isOpen_stampReadingStarts (z₀ : TriSigma N) (T η v a ζ : ℝ) :
    IsOpen (stampReadingStarts hH hG₁ hK hh₁ hch₁ hh₃ hch₃ hw hcw z₀ T η v a ζ) := by
  have hl : Continuous fun z : TriSigma N => 2 * |hh₃.deriv_periodic.lift z.2.2| :=
    continuous_const.mul ((continuous_periodicLift _ (hch₃.continuous_deriv (by simp))).comp
      (continuous_snd.comp continuous_snd)).abs
  have hc : Continuous fun p : TriSigma N × ℝ =>
      |stampShift hH hG₁ hK hh₁ hch₁ hh₃ hch₃ hw hcw p.1 p.2
        - stampShift hH hG₁ hK hh₁ hch₁ hh₃ hch₃ hw hcw z₀ p.2| :=
    ((continuous_stampShift hH hG₁ hK hh₁ hch₁ hh₃ hch₃ hw hcw).sub
      ((continuous_stampShift hH hG₁ hK hh₁ hch₁ hh₃ hch₃ hw hcw).comp
        (continuous_const.prodMk continuous_snd))).abs
  have htube : IsOpen {z : TriSigma N | ∀ t ∈ Icc (0 : ℝ) T,
      |stampShift hH hG₁ hK hh₁ hch₁ hh₃ hch₃ hw hcw z t
        - stampShift hH hG₁ hK hh₁ hch₁ hh₃ hch₃ hw hcw z₀ t| < η} := by
    rw [isOpen_iff_eventually]
    intro z hz
    exact isCompact_Icc.eventually_forall_of_forall_eventually
      (P := fun (y : TriSigma N) (t : ℝ) =>
        |stampShift hH hG₁ hK hh₁ hch₁ hh₃ hch₃ hw hcw y t
          - stampShift hH hG₁ hK hh₁ hch₁ hh₃ hch₃ hw hcw z₀ t| < η)
      fun t ht => (isOpen_lt hc continuous_const).mem_nhds (hz t ht)
  exact htube.and ((isOpen_lt hl continuous_const).and
    ((QuotientAddGroup.isOpenMap_coe _ isOpen_Ioo).preimage
      (continuous_fst.comp continuous_snd)))

theorem mem_stampReadingStarts_self (z₀ : TriSigma N) (T : ℝ) {η v a ζ : ℝ} (hη : 0 < η)
    (hv : 2 * |hh₃.deriv_periodic.lift z₀.2.2| < v)
    (ha : z₀.2.1 ∈ ((↑) : ℝ → AddCircle (1 : ℝ)) '' Ioo (a - ζ) (a + ζ)) :
    z₀ ∈ stampReadingStarts hH hG₁ hK hh₁ hch₁ hh₃ hch₃ hw hcw z₀ T η v a ζ :=
  ⟨fun t _ => by rw [sub_self, abs_zero]; exact hη, hv, ha⟩

/-! ### The three facts of one run -/

/-- The run starts at its start. -/
theorem stampFlow_zero (z : TriSigma N) :
    stampFlow hH hG₁ hK hh₁ hch₁ hh₃ hch₃ hw hcw 0 z = z :=
  integralFlow_zero ((stepForm_isSymplectic (stepForm_isSymplectic
    (arenaForm_isSymplectic N))).contMDiff_hamiltonianVectorField_tangent
      (contMDiff_stepEnergy (contMDiff_stepEnergy hH hG₁ hh₁ hch₁)
        (contMDiff_windowObs hK hw hcw) hh₃ hch₃)) z

/-- A pointer whose first angle is in the open arc `(0, 1/3)` does not display. -/
theorem not_mem_displayArc_of_mem_coe_Ioo {q : KTorus}
    (hq : q.1 ∈ ((↑) : ℝ → AddCircle (1 : ℝ)) '' Ioo (0 : ℝ) (1 / 3)) : q ∉ displayArc := by
  obtain ⟨-, r1⟩ := rep_of_mem_coe_Ioo le_rfl (by norm_num) hq
  intro hd
  change rep q.1 ∈ Ioc (2 * shearWidth 2) (1 - shearWidth 2) at hd
  rw [shearWidth_two] at hd
  linarith [hd.1]

/-- A pointer whose first angle is in the open arc `(1/6, 1)` does not rest. -/
theorem not_mem_readyArc_of_mem_coe_Ioo {q : KTorus}
    (hq : q.1 ∈ ((↑) : ℝ → AddCircle (1 : ℝ)) '' Ioo (1 / 6 : ℝ) 1) : q ∉ readyArc 2 := by
  obtain ⟨r0, -⟩ := rep_of_mem_coe_Ioo (by norm_num) le_rfl hq
  intro hd
  change rep q.1 ∈ Ioc (0 : ℝ) (shearWidth 2) at hd
  rw [shearWidth_two] at hd
  linarith [hd.2]

/-- ★ **From an arrival start the detector has counted `0` at every `t₁ ≤ τ` and `1` at
`t`**, on every fibre. Before `τ` it never displays; it rests at the start and displays at
`b`; from `τ` on it never rests again. -/
theorem stampArrivalStarts_counts {z : TriSigma N} {t₁ τ b t : ℝ} (ht₁ : t₁ ≤ τ)
    (hb0 : 0 < b) (hbt : b ≤ t)
    (hz : z ∈ stampArrivalStarts hH hG₁ hK hh₁ hch₁ hh₃ hch₃ hw hcw τ b t) :
    IsTickCount {y : TriSigma N | twoStepPointer 1 y ∈ readyArc 2}
        {y : TriSigma N | twoStepPointer 1 y ∈ displayArc}
        (fun s => stampFlow hH hG₁ hK hh₁ hch₁ hh₃ hch₃ hw hcw s z) t₁ 0
      ∧ IsTickCount {y : TriSigma N | twoStepPointer 1 y ∈ readyArc 2}
        {y : TriSigma N | twoStepPointer 1 y ∈ displayArc}
        (fun s => stampFlow hH hG₁ hK hh₁ hch₁ hh₃ hch₃ hw hcw s z) t 1 := by
  obtain ⟨hs, hlo, hhi, hbd⟩ := hz
  have hnd : ∀ u, 0 ≤ u → u ≤ τ →
      (stampFlow hH hG₁ hK hh₁ hch₁ hh₃ hch₃ hw hcw u z).1.2 ∉ displayArc := fun u h0 h1 =>
    not_mem_displayArc_of_mem_coe_Ioo (hlo u ⟨h0, h1⟩)
  have hnr : ∀ u, τ ≤ u → u ≤ t →
      (stampFlow hH hG₁ hK hh₁ hch₁ hh₃ hch₃ hw hcw u z).1.2 ∉ readyArc 2 := fun u h0 h1 =>
    not_mem_readyArc_of_mem_coe_Ioo (hhi u ⟨h0, h1⟩)
  have hr0 : (stampFlow hH hG₁ hK hh₁ hch₁ hh₃ hch₃ hw hcw 0 z).1.2 ∈ readyArc 2 := by
    rw [stampFlow_zero]
    obtain ⟨r0, r1⟩ := rep_of_mem_coe_Ioo le_rfl (by norm_num) hs
    change rep z.1.2.1 ∈ Ioc (0 : ℝ) (shearWidth 2)
    rw [shearWidth_two]
    exact ⟨r0, r1.le⟩
  have hdb : (stampFlow hH hG₁ hK hh₁ hch₁ hh₃ hch₃ hw hcw b z).1.2 ∈ displayArc := by
    obtain ⟨r0, r1⟩ := rep_of_mem_coe_Ioo (by norm_num) (by norm_num) hbd
    change rep _ ∈ Ioc (2 * shearWidth 2) (1 - shearWidth 2)
    rw [shearWidth_two]
    exact ⟨by linarith, by linarith⟩
  refine ⟨⟨hasTicks_zero _ _ _ _, ?_⟩, ⟨⟨fun _ => 0, fun _ => b, fun i _ =>
    ⟨le_rfl, hb0, hbt, hr0, hdb⟩, fun i hi => absurd hi (by omega)⟩, ?_⟩⟩
  · rintro ⟨a, c, h, -⟩
    obtain ⟨h0, hac, hc, -, hd⟩ := h 0 Nat.zero_lt_one
    exact hnd (c 0) (h0.trans hac.le) (hc.trans ht₁) hd
  · rintro ⟨a, c, h, hord⟩
    obtain ⟨h0, hac, -, -, hd⟩ := h 0 (by norm_num)
    obtain ⟨-, hac1, hc1, hr1, -⟩ := h 1 (by norm_num)
    have h01 := hord 0 (by norm_num)
    have hτ : τ < c 0 := by
      by_contra hcon
      exact hnd (c 0) (h0.trans hac.le) (not_lt.1 hcon) hd
    exact hnr (a (0 + 1)) (hτ.trans h01).le (hac1.le.trans hc1) hr1

/-- ★ **From an idle start the detector has counted `0` at `t`**, on every fibre. -/
theorem stampZeroStarts_count {z : TriSigma N} {t : ℝ}
    (hz : z ∈ stampZeroStarts hH hG₁ hK hh₁ hch₁ hh₃ hch₃ hw hcw t) :
    IsTickCount {y : TriSigma N | twoStepPointer 1 y ∈ readyArc 2}
      {y : TriSigma N | twoStepPointer 1 y ∈ displayArc}
      (fun s => stampFlow hH hG₁ hK hh₁ hch₁ hh₃ hch₃ hw hcw s z) t 0 := by
  refine ⟨hasTicks_zero _ _ _ _, ?_⟩
  rintro ⟨a, c, h, -⟩
  obtain ⟨h0, hac, hc, -, hd⟩ := h 0 Nat.zero_lt_one
  exact not_mem_displayArc_of_mem_coe_Ioo (hz (c 0) ⟨h0.trans hac.le, hc⟩) hd

/-- On a fibre where the stamp's profile vanishes, the detector's angle is its start plus
the displacement it has without the stamp. -/
theorem stampDetectorAngle_of_lift_eq_zero (x : EchoSigma N) {ψ : KTorus}
    (h0 : hh₃.lift ψ.2 = 0) (t : ℝ) :
    (stampFlow hH hG₁ hK hh₁ hch₁ hh₃ hch₃ hw hcw t (x, ψ)).1.2.1
      = x.2.1 + ((stepShift hH hG₁ hh₁ hch₁ x t : ℝ) : AddCircle (1 : ℝ)) :=
  congrArg Prod.fst
    (stampFlow_fst_snd_of_lift_eq_zero hH hG₁ hK hh₁ hch₁ hh₃ hch₃ hw hcw x h0 t)

/-- ★★ **A start on a fibre where the stamp's profile vanishes is an arrival start.** Its
detector angle starts at `r₀` in `(0, 1/6)`, its displacement without the stamp does not
decrease on `[0, t]`, is below `1/6` at `t₁`, above `1/3` at `t`, and `r₀` plus it stays
below one turn. Then there are flow times `τ ≥ t₁` and `b` in `(0, t]` for which the start is
an arrival start. -/
theorem exists_mem_stampArrivalStarts (x : EchoSigma N) {ψ : KTorus}
    (h0 : hh₃.lift ψ.2 = 0) {r₀ t₁ t : ℝ} (hr : r₀ ∈ Ioo (0 : ℝ) (1 / 6))
    (hx : x.2.1 = (r₀ : AddCircle (1 : ℝ))) (ht₁ : 0 ≤ t₁) (h12 : t₁ ≤ t)
    (hm : MonotoneOn (fun u : ℝ => stepShift hH hG₁ hh₁ hch₁ x u) (Icc 0 t))
    (h1 : stepShift hH hG₁ hh₁ hch₁ x t₁ < 1 / 6) (h2 : 1 / 3 < stepShift hH hG₁ hh₁ hch₁ x t)
    (h3 : r₀ + stepShift hH hG₁ hh₁ hch₁ x t < 1) :
    ∃ τ b : ℝ, t₁ ≤ τ ∧ 0 < b ∧ b ≤ t
      ∧ (x, ψ) ∈ stampArrivalStarts hH hG₁ hK hh₁ hch₁ hh₃ hch₃ hw hcw τ b t := by
  have hc := (continuous_stepShift_time hH hG₁ hh₁ hch₁ x).continuousOn (s := Icc t₁ t)
  have hd0 := stepShift_zero hH hG₁ hh₁ hch₁ x
  obtain ⟨τ, hτ, hτe⟩ := intermediate_value_Icc h12 hc
    (show (1 / 6 : ℝ) ∈ Icc _ _ from ⟨h1.le, by linarith⟩)
  obtain ⟨b, hb, hbe⟩ := intermediate_value_Icc h12 hc
    (show (1 / 3 : ℝ) ∈ Icc _ _ from ⟨by linarith, h2.le⟩)
  dsimp only at hτe hbe
  have hτ0 : 0 ≤ τ := ht₁.trans hτ.1
  have hb0 : 0 < b := by
    rcases (ht₁.trans hb.1).lt_or_eq with h | h
    · exact h
    · rw [← h, hd0] at hbe
      norm_num at hbe
  have ang : ∀ u, (stampFlow hH hG₁ hK hh₁ hch₁ hh₃ hch₃ hw hcw u (x, ψ)).1.2.1
      = ((r₀ + stepShift hH hG₁ hh₁ hch₁ x u : ℝ) : AddCircle (1 : ℝ)) := fun u => by
    rw [stampDetectorAngle_of_lift_eq_zero hH hG₁ hK hh₁ hch₁ hh₃ hch₃ hw hcw x h0 u, hx,
      AddCircle.coe_add]
  refine ⟨τ, b, hτ.1, hb0, hb.2, ⟨r₀, hr, hx.symm⟩, fun u hu => ?_, fun u hu => ?_, ?_⟩
  · have e1 := hm ⟨le_rfl, hu.1.trans (hu.2.trans hτ.2)⟩ ⟨hu.1, hu.2.trans hτ.2⟩ hu.1
    have e2 := hm ⟨hu.1, hu.2.trans hτ.2⟩ ⟨hτ0, hτ.2⟩ hu.2
    dsimp only at e1 e2
    rw [hd0] at e1
    rw [hτe] at e2
    exact ⟨_, ⟨by linarith [hr.1], by linarith [hr.2]⟩, (ang u).symm⟩
  · have e1 := hm ⟨hτ0, hτ.2⟩ ⟨hτ0.trans hu.1, hu.2⟩ hu.1
    have e2 := hm ⟨hτ0.trans hu.1, hu.2⟩ ⟨hτ0.trans (hu.1.trans hu.2), le_rfl⟩ hu.2
    dsimp only at e1 e2
    rw [hτe] at e1
    exact ⟨_, ⟨by linarith [hr.1], by linarith⟩, (ang u).symm⟩
  · exact ⟨_, ⟨by linarith [hr.1], by linarith [hr.2]⟩, (ang b).symm⟩

/-- ★ **A start on such a fibre is an idle start** when its detector angle starts at `r₀` in
`(0, 1/6)` and its displacement without the stamp does not decrease on `[0, t]` and is below
`1/6` at `t`. -/
theorem mem_stampZeroStarts_of_lift_eq_zero (x : EchoSigma N) {ψ : KTorus}
    (h0 : hh₃.lift ψ.2 = 0) {r₀ t : ℝ} (hr : r₀ ∈ Ioo (0 : ℝ) (1 / 6))
    (hx : x.2.1 = (r₀ : AddCircle (1 : ℝ)))
    (hm : MonotoneOn (fun u : ℝ => stepShift hH hG₁ hh₁ hch₁ x u) (Icc 0 t))
    (h1 : stepShift hH hG₁ hh₁ hch₁ x t < 1 / 6) :
    (x, ψ) ∈ stampZeroStarts hH hG₁ hK hh₁ hch₁ hh₃ hch₃ hw hcw t := fun u hu => by
  have e1 := hm ⟨le_rfl, hu.1.trans hu.2⟩ hu hu.1
  have e2 := hm hu ⟨hu.1.trans hu.2, le_rfl⟩ hu.2
  dsimp only at e1 e2
  rw [stepShift_zero hH hG₁ hh₁ hch₁ x] at e1
  refine ⟨r₀ + stepShift hH hG₁ hh₁ hch₁ x u, ⟨by linarith [hr.1], by linarith [hr.2]⟩, ?_⟩
  rw [stampDetectorAngle_of_lift_eq_zero hH hG₁ hK hh₁ hch₁ hh₃ hch₃ hw hcw x h0 u, hx,
    AddCircle.coe_add]

set_option synthInstance.maxSize 1024 in
/-- ★★ **The arrival's record stops the count.** An arena with the detector and the stamp,
`|w(χ₁) K| ≤ 2` everywhere. The run from `z₀` has a stamp displacement within
`δ` of the swing `A (1 − cos R t)` up to `t_a` and changing by at most `cl` between flow
times of `[t_b, t_c]`. From a start `z`, on any fibre, that is an arrival start for
`τ ≥ t₁`, `b`, `t₂` and a reading start around `z₀` up to `t_c`, with the arc `(a − ζ, a + ζ)`
satisfying the four conditions of a swing for `δ + η` and `cl + 2η ≤ 1/6`: at every flow
time `t` of `[t_b, t_c]` there is a number `n` such that "the detector has counted `0` at
`t₁`", "it has counted `1` at `t₂`" and "the stamp has counted `n` at `t`" are recorded
facts of the one run from `z`, and `|2π n − R t_a| ≤ 2π (3 v (t_b − t_a) + 7/2)`. -/
theorem stamp_arrival_reading
    (hWb : ∀ y, |windowObs K hw y| ≤ 2) {z₀ z : TriSigma N}
    {R A δ η cl v a ζ t₁ t₂ τ b ta tb tc : ℝ}
    (hR : 0 < R) (hA : 0 < A) (hδ : 0 ≤ δ) (hη : 0 ≤ η) (ht₁ : t₁ ≤ τ) (hb0 : 0 < b)
    (hbt : b ≤ t₂)
    (hta : 0 ≤ ta) (hab : ta ≤ tb) (hbc : tb ≤ tc)
    (hopen : ∀ t, 0 ≤ t → t ≤ ta →
      |stampShift hH hG₁ hK hh₁ hch₁ hh₃ hch₃ hw hcw z₀ t - A * (1 - Real.cos (R * t))| ≤ δ)
    (hclosed : ∀ s t, tb ≤ s → s ≤ t → t ≤ tc →
      |stampShift hH hG₁ hK hh₁ hch₁ hh₃ hch₃ hw hcw z₀ t
        - stampShift hH hG₁ hK hh₁ hch₁ hh₃ hch₃ hw hcw z₀ s| ≤ cl)
    (hz₁ : z ∈ stampArrivalStarts hH hG₁ hK hh₁ hch₁ hh₃ hch₃ hw hcw τ b t₂)
    (hz₂ : z ∈ stampReadingStarts hH hG₁ hK hh₁ hch₁ hh₃ hch₃ hw hcw z₀ tc η v a ζ)
    (ha₁ : δ + η ≤ a - ζ) (ha₂ : a + ζ + (δ + η) ≤ 1 / 6)
    (ha₃ : 1 / 3 + (δ + η) ≤ a - ζ + 2 * A) (ha₄ : a + ζ + 2 * A + (δ + η) ≤ 5 / 6)
    (hcl : cl + 2 * η ≤ 1 / 6) :
    ∀ t, tb ≤ t → t ≤ tc → ∃ n : ℕ,
      z ∈ compatibleSet (stampReadout hH hG₁ hK hh₁ hch₁ hh₃ hch₃ hw hcw).semantics
          [TickReadout.startFact (1 : Fin 3) t₁ 0, TickReadout.startFact (1 : Fin 3) t₂ 1,
            TickReadout.startFact (2 : Fin 3) t n]
        ∧ |(n : ℝ) * (2 * Real.pi) - R * ta| ≤ 2 * Real.pi * (3 * v * (tb - ta) + 7 / 2) := by
  obtain ⟨hz, hv, harc⟩ := hz₂
  obtain ⟨r0, r1⟩ := rep_of_mem_coe_Ioo (by linarith) (by linarith) harc
  obtain ⟨c0, c1⟩ := stampArrivalStarts_counts hH hG₁ hK hh₁ hch₁ hh₃ hch₃ hw hcw
    ht₁ hb0 hbt hz₁
  have hv0 : 0 ≤ v := ((mul_nonneg zero_le_two (abs_nonneg _)).trans_lt hv).le
  have htac : ta ≤ tc := hab.trans hbc
  obtain ⟨Na, Nb, -, hNa, -, hab', hNb, hall⟩ := gated_pointer_count (Y := EchoSigma N)
    (γ := fun s => stampFlow hH hG₁ hK hh₁ hch₁ hh₃ hch₃ hw hcw s z)
    (q := z.2) (D := fun t => stampShift hH hG₁ hK hh₁ hch₁ hh₃ hch₃ hw hcw z t) (R := R)
    (A := A) (δ := δ + η) (v := v) (ta := ta) (tb := tb) (tc := tc) hR hA
    (add_nonneg hδ hη) hta hab hbc
    (fun t _ _ => stampFlow_snd hH hG₁ hK hh₁ hch₁ hh₃ hch₃ hw hcw z t)
    (fun t ht0 ht1 => by
      have e1 := (hz t ⟨ht0, ht1.trans htac⟩).le
      have e2 := hopen t ht0 ht1
      have e3 := abs_sub_le (stampShift hH hG₁ hK hh₁ hch₁ hh₃ hch₃ hw hcw z t)
        (stampShift hH hG₁ hK hh₁ hch₁ hh₃ hch₃ hw hcw z₀ t) (A * (1 - Real.cos (R * t)))
      linarith)
    (by linarith) (by linarith) (by linarith) (by linarith)
    (fun s t _ hst _ => by
      refine (abs_stampShift_sub_le hH hG₁ hK hh₁ hch₁ hh₃ hch₃ hw hcw hWb z hst).trans ?_
      have e : |hh₃.deriv_periodic.lift z.2.2| * (2 * (t - s))
          = 2 * |hh₃.deriv_periodic.lift z.2.2| * (t - s) := by ring
      rw [e]
      exact mul_le_mul_of_nonneg_right hv.le (sub_nonneg.2 hst))
    (fun s t hs hst ht => by
      have hs0 : 0 ≤ s := (hta.trans hab).trans hs
      have e1 := abs_lt.1 (hz t ⟨hs0.trans hst, ht⟩)
      have e2 := abs_lt.1 (hz s ⟨hs0, hst.trans ht⟩)
      have e3 := abs_le.1 (hclosed s t hs hst ht)
      rw [abs_le]
      constructor <;> linarith [e1.1, e1.2, e2.1, e2.2, e3.1, e3.2])
  intro t hbt htc
  obtain ⟨Nt, hNt, hlo, hhi⟩ := hall t hbt htc
  refine ⟨Nt, ?_, ?_⟩
  · refine (stampReadout hH hG₁ hK hh₁ hch₁ hh₃ hch₃ hw hcw).mem_compatibleSet_startFacts
      [((1 : Fin 3), t₁, 0), ((1 : Fin 3), t₂, 1), ((2 : Fin 3), t, Nt)] _ fun r' hr' => ?_
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr'
    rcases hr' with rfl | rfl | rfl
    exacts [c0, c1, hNt]
  · have hπ := Real.pi_pos
    have k1 : (Na : ℝ) ≤ Nt := by exact_mod_cast hab'.trans hlo
    have k2 : (Nt : ℝ) ≤ Nb + 1 := by exact_mod_cast hhi
    have hA' := abs_le.1 hNa
    rw [abs_le]
    constructor
    · nlinarith [mul_le_mul_of_nonneg_right k1 (by positivity : (0 : ℝ) ≤ 2 * Real.pi),
        mul_nonneg hv0 (sub_nonneg.2 hab)]
    · nlinarith [mul_le_mul_of_nonneg_right (k2.trans (add_le_add_left hNb 1))
        (by positivity : (0 : ℝ) ≤ 2 * Real.pi)]

set_option synthInstance.maxSize 1024 in
/-- ★★ **The control.** The run from `z₀` has a stamp displacement
within `δ` of the swing `A (1 − cos R t)` up to `T`. From a start `z`, on any fibre, that
is an idle start for `t₂` and a reading start around `z₀` up to `T`, with
the arc `(a − ζ, a + ζ)` satisfying the four conditions of a swing for `δ + η`: at every
flow time `t` of `[0, T]` there is a number `n` such that "the detector has counted `0` at
`t₂`" and "the stamp has counted `n` at `t`" are recorded facts of the one run from `z`,
and `|2π n − R t| ≤ 2π`. -/
theorem stamp_idle_reading
    {z₀ z : TriSigma N} {R A δ η v a ζ t₂ T : ℝ} (hR : 0 < R) (hA : 0 < A) (hδ : 0 ≤ δ)
    (hη : 0 ≤ η)
    (hopen : ∀ t, 0 ≤ t → t ≤ T →
      |stampShift hH hG₁ hK hh₁ hch₁ hh₃ hch₃ hw hcw z₀ t - A * (1 - Real.cos (R * t))| ≤ δ)
    (hz₁ : z ∈ stampZeroStarts hH hG₁ hK hh₁ hch₁ hh₃ hch₃ hw hcw t₂)
    (hz₂ : z ∈ stampReadingStarts hH hG₁ hK hh₁ hch₁ hh₃ hch₃ hw hcw z₀ T η v a ζ)
    (ha₁ : δ + η ≤ a - ζ) (ha₂ : a + ζ + (δ + η) ≤ 1 / 6)
    (ha₃ : 1 / 3 + (δ + η) ≤ a - ζ + 2 * A) (ha₄ : a + ζ + 2 * A + (δ + η) ≤ 5 / 6) :
    ∀ t, 0 ≤ t → t ≤ T → ∃ n : ℕ,
      z ∈ compatibleSet (stampReadout hH hG₁ hK hh₁ hch₁ hh₃ hch₃ hw hcw).semantics
          [TickReadout.startFact (1 : Fin 3) t₂ 0, TickReadout.startFact (2 : Fin 3) t n]
        ∧ |(n : ℝ) * (2 * Real.pi) - R * t| ≤ 2 * Real.pi := by
  obtain ⟨hz, -, harc⟩ := hz₂
  obtain ⟨r0, r1⟩ := rep_of_mem_coe_Ioo (by linarith) (by linarith) harc
  have c0 := stampZeroStarts_count hH hG₁ hK hh₁ hch₁ hh₃ hch₃ hw hcw hz₁
  intro t ht0 htT
  have hsw := isSwing_snd_of_abs_shift_sub_le (Y := EchoSigma N)
    (γ := fun s => stampFlow hH hG₁ hK hh₁ hch₁ hh₃ hch₃ hw hcw s z)
    (q := z.2) (σ := fun t => stampShift hH hG₁ hK hh₁ hch₁ hh₃ hch₃ hw hcw z t) (R := R)
    (A := A) (δ := δ + η) (T := t) hR hA (add_nonneg hδ hη)
    (fun s _ _ => stampFlow_snd hH hG₁ hK hh₁ hch₁ hh₃ hch₃ hw hcw z s)
    (fun s hs0 hs1 => by
      have e1 := (hz s ⟨hs0, hs1.trans htT⟩).le
      have e2 := hopen s hs0 (hs1.trans htT)
      have e3 := abs_sub_le (stampShift hH hG₁ hK hh₁ hch₁ hh₃ hch₃ hw hcw z s)
        (stampShift hH hG₁ hK hh₁ hch₁ hh₃ hch₃ hw hcw z₀ s) (A * (1 - Real.cos (R * s)))
      linarith)
    (by linarith) (by linarith) (by linarith) (by linarith)
  obtain ⟨n, hn, hbd⟩ := hsw.exists_tickCount_abs_sub_le ht0
  refine ⟨n, ?_, hbd⟩
  refine (stampReadout hH hG₁ hK hh₁ hch₁ hh₃ hch₃ hw hcw).mem_compatibleSet_startFacts
    [((1 : Fin 3), t₂, 0), ((2 : Fin 3), t, n)] _ fun r' hr' => ?_
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hr'
  rcases hr' with rfl | rfl
  exacts [c0, hn]

end Stamp

/-! ### A sine read through a window of the detector's angle, on the released arena -/

section Obs

variable {ι κ : Type*} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]
  {Ha P : Matrix ι ι ℂ} {HR : Matrix κ κ ℂ} {f b h₁ h₃ w : ℝ → ℝ} {N : ℕ}
  (e : ι × κ ≃ Fin (N + 1))

/-- An observable of the composite along the released run from a product ray. -/
theorem sectorEnergy_released_run (hHa : Ha.IsHermitian) (hP : P.IsHermitian)
    (hHR : HR.IsHermitian) (hf : Function.Periodic f 1) (hb : Function.Periodic b 1)
    (hc : ContDiff ℝ ∞ f) (hcb : ContDiff ℝ ∞ b) (c : ℝ) (M : Matrix (ι × κ) (ι × κ) ℂ)
    (pa : GenArena ι) (r : GenArena κ) (a₀ : ℝ) (φ : AddCircle (1 : ℝ)) (u : ℝ) :
    sectorEnergy (schrodingerHamiltonian (Matrix.reindex e e M))
        ((arenaForm_isSymplectic N).hamiltonianFlow
          (contMDiff_add_const_smul
            (contMDiff_coupledEnergy (Matrix.reindex e e (Ha ⊗ₖ (1 : Matrix κ κ ℂ)))
              (Matrix.reindex e e (P ⊗ₖ (1 : Matrix κ κ ℂ))) hf hc)
            (contMDiff_controlObs (Matrix.reindex e e ((1 : Matrix ι ι ℂ)
              ⊗ₖ (HR - ((arenaObs HR r : ℝ) : ℂ) • (1 : Matrix κ κ ℂ)))) hb hcb) c) u
          (idxArenaEquiv e (prodRay pa r), ((a₀ : AddCircle (1 : ℝ)), φ)))
      = -2 * arenaObs M (prodRay (arenaKick (idxCarrierU hHa hP hf φ u) pa)
          (arenaKick (idxFreeU hHR (returnClock hHa hP hf b c pa a₀ φ u)) r)) := by
  show schrodingerHamiltonian (Matrix.reindex e e M)
      ((arenaForm_isSymplectic N).hamiltonianFlow
        (contMDiff_add_const_smul
          (contMDiff_coupledEnergy (Matrix.reindex e e (Ha ⊗ₖ (1 : Matrix κ κ ℂ)))
            (Matrix.reindex e e (P ⊗ₖ (1 : Matrix κ κ ℂ))) hf hc)
          (contMDiff_controlObs (Matrix.reindex e e ((1 : Matrix ι ι ℂ)
            ⊗ₖ (HR - ((arenaObs HR r : ℝ) : ℂ) • (1 : Matrix κ κ ℂ)))) hb hcb) c) u
        (idxArenaEquiv e (prodRay pa r), ((a₀ : AddCircle (1 : ℝ)), φ))).1 = _
  rw [hamiltonianFlow_released_return e hHa hP hHR hf hb hc hcb c pa r a₀ φ u]
  exact schrodingerHamiltonian_reindex e M _

/-- ★★ **The stamp's displacement at a prepared start.** On the released arena with the
detector coupled to `1 ⊗ Q` and the stamp to `w(χ₁) (−2⟨M⟩)`, on the fibres where both
profiles vanish, from a product ray, with the detector's angle at `a₁`: if `M` reads
`sin(R u)` along the released run, the stamp's displacement is `gatedSineShift` with
`ρ = −2 h₃'(ψ₂)` and the gate `1 − w(a₁ + d(u))`, `d` the detector's displacement. -/
theorem stampShift_released_sine (hHa : Ha.IsHermitian) (hP : P.IsHermitian)
    (hHR : HR.IsHermitian) (hf : Function.Periodic f 1) (hb : Function.Periodic b 1)
    (hh₁ : Function.Periodic h₁ 1) (hh₃ : Function.Periodic h₃ 1)
    (hw : Function.Periodic w 1) (hc : ContDiff ℝ ∞ f) (hcb : ContDiff ℝ ∞ b)
    (hch₁ : ContDiff ℝ ∞ h₁) (hch₃ : ContDiff ℝ ∞ h₃) (hcw : ContDiff ℝ ∞ w) (c : ℝ)
    (Q : Matrix κ κ ℂ) (M : Matrix (ι × κ) (ι × κ) ℂ) (pa : GenArena ι) (r : GenArena κ)
    (a₀ : ℝ) (φ : AddCircle (1 : ℝ)) {χ ψ : KTorus} (h1 : hh₁.lift χ.2 = 0)
    (h3 : hh₃.lift ψ.2 = 0) {R : ℝ}
    (hM : ∀ u, arenaObs M (prodRay (arenaKick (idxCarrierU hHa hP hf φ u) pa)
        (arenaKick (idxFreeU hHR (returnClock hHa hP hf b c pa a₀ φ u)) r))
      = Real.sin (R * u))
    (a₁ : ℝ) (hχ : χ.1 = (a₁ : AddCircle (1 : ℝ))) (t : ℝ) :
    stampShift
        (contMDiff_add_const_smul
          (contMDiff_coupledEnergy (Matrix.reindex e e (Ha ⊗ₖ (1 : Matrix κ κ ℂ)))
            (Matrix.reindex e e (P ⊗ₖ (1 : Matrix κ κ ℂ))) hf hc)
          (contMDiff_controlObs (Matrix.reindex e e ((1 : Matrix ι ι ℂ)
            ⊗ₖ (HR - ((arenaObs HR r : ℝ) : ℂ) • (1 : Matrix κ κ ℂ)))) hb hcb) c)
        (contMDiff_sectorEnergy (contMDiff_schrodingerHamiltonian (m := ∞)
          (Matrix.reindex e e ((1 : Matrix ι ι ℂ) ⊗ₖ Q))))
        (contMDiff_sectorEnergy (contMDiff_schrodingerHamiltonian (m := ∞)
          (Matrix.reindex e e M))) hh₁ hch₁ hh₃ hch₃ hw hcw
        (((idxArenaEquiv e (prodRay pa r), ((a₀ : AddCircle (1 : ℝ)), φ)), χ), ψ) t
      = gatedSineShift (-2 * hh₃.deriv_periodic.lift ψ.2) R
        (fun u => 1 - w (a₁ + stepShift
          (contMDiff_add_const_smul
            (contMDiff_coupledEnergy (Matrix.reindex e e (Ha ⊗ₖ (1 : Matrix κ κ ℂ)))
              (Matrix.reindex e e (P ⊗ₖ (1 : Matrix κ κ ℂ))) hf hc)
            (contMDiff_controlObs (Matrix.reindex e e ((1 : Matrix ι ι ℂ)
              ⊗ₖ (HR - ((arenaObs HR r : ℝ) : ℂ) • (1 : Matrix κ κ ℂ)))) hb hcb) c)
          (contMDiff_sectorEnergy (contMDiff_schrodingerHamiltonian (m := ∞)
            (Matrix.reindex e e ((1 : Matrix ι ι ℂ) ⊗ₖ Q)))) hh₁ hch₁
          ((idxArenaEquiv e (prodRay pa r), ((a₀ : AddCircle (1 : ℝ)), φ)), χ) u)) t := by
  rw [stampShift_of_lift_eq_zero _ _ _ hh₁ hch₁ hh₃ hch₃ hw hcw _ h1 h3 t]
  unfold gatedSineShift
  rw [show ∀ I : ℝ, -2 * hh₃.deriv_periodic.lift ψ.2 * I
      = hh₃.deriv_periodic.lift ψ.2 * (-2 * I) from fun I => by ring]
  refine congrArg (fun z : ℝ => hh₃.deriv_periodic.lift ψ.2 * z) ?_
  rw [← intervalIntegral.integral_const_mul]
  refine intervalIntegral.integral_congr fun u _ => ?_
  show _ = -2 * (Real.sin (R * u) * (1 - (1 - w _)))
  rw [sectorEnergy_released_run e hHa hP hHR hf hb hc hcb c M pa r a₀ φ u, hM u, hχ,
    ← AddCircle.coe_add, Function.Periodic.lift_coe]
  ring

end Obs

/-! ### The placed clock's quadrature -/

section ClockY

variable {ι S κ : Type*} [Fintype ι] [DecidableEq ι] [Fintype S] [DecidableEq S]
  [Fintype κ] [DecidableEq κ]

/-- **The placed clock's quadrature**, beside the event carrier and the return carrier:
`(1 ⊗ (1 ⊗ Y)) ⊗ 1`. -/
def placedClockY (ι S κ : Type*) [DecidableEq ι] [DecidableEq S] [DecidableEq κ] :
    Matrix ((ι × (S × Fin 2)) × κ) ((ι × (S × Fin 2)) × κ) ℂ :=
  ((1 : Matrix ι ι ℂ) ⊗ₖ ((1 : Matrix S S ℂ) ⊗ₖ tickClockY)) ⊗ₖ (1 : Matrix κ κ ℂ)

/-- On a product ray the quadrature reads the clock's levels only. -/
theorem arenaObs_placedClockY (pa : GenArena ι) (qs : GenArena S) (q₂ : GenArena (Fin 2))
    (r : GenArena κ) :
    arenaObs (placedClockY ι S κ) (prodRay (prodRay pa (prodRay qs q₂)) r)
      = arenaObs tickClockY q₂ := by
  rw [placedClockY, arenaObs_kronecker_one, arenaObs_one_kronecker, arenaObs_one_kronecker]

/-- ★ **The quadrature reads at most `1` at every ray**, entangled or not. -/
theorem abs_arenaObs_placedClockY_le_one [Nonempty ι] [Nonempty S] [Nonempty κ]
    (p : GenArena ((ι × (S × Fin 2)) × κ)) : |arenaObs (placedClockY ι S κ) p| ≤ 1 := by
  refine (abs_arenaObs_le_norm _ p).trans (l2_opNorm_le_one_of_conjTranspose_mul_self ?_)
  rw [placedClockY, Matrix.conjTranspose_kronecker, Matrix.conjTranspose_kronecker,
    Matrix.conjTranspose_kronecker, Matrix.conjTranspose_one, Matrix.conjTranspose_one,
    Matrix.conjTranspose_one, ← Matrix.mul_kronecker_mul, ← Matrix.mul_kronecker_mul,
    ← Matrix.mul_kronecker_mul, tickClockY_conjTranspose_mul_self, one_mul, one_mul,
    one_mul, Matrix.one_kronecker_one, Matrix.one_kronecker_one, Matrix.one_kronecker_one]

variable {Ha P : Matrix ι ι ℂ} {f : ℝ → ℝ}

/-- ★★ **The quadrature along the released run is the clock's sine**, wherever the return
carrier is. -/
theorem arenaObs_placedClockY_run (hHa : Ha.IsHermitian) (hP : P.IsHermitian)
    (hf : Function.Periodic f 1) (R : ℝ) (φ : AddCircle (1 : ℝ)) (u : ℝ) (pa : GenArena ι)
    (s₀ : S) (r : GenArena κ) :
    arenaObs (placedClockY ι S κ)
      (prodRay (arenaKick (idxCarrierU
          (kronecker_add_isHermitian hHa (placedClockH_isHermitian (S := S) R))
          (kronecker_isHermitian hP (Matrix.isHermitian_one :
            (1 : Matrix (S × Fin 2) (S × Fin 2) ℂ).IsHermitian)) hf φ u)
          (prodRay pa (placedClockRay s₀))) r)
      = Real.sin (R * u) := by
  rw [arenaKick_idxCarrierU_kronecker_add_prodRay hHa hP
    (placedClockH_isHermitian (S := S) R), arenaKick_placedClockRay, arenaObs_placedClockY,
    arenaObs_tickClockY]

/-- The detector's observable beside any carrier reads at most `1` at every ray. -/
theorem abs_arenaObs_one_kronecker_regionProj_le_one [Nonempty ι] {K : ℕ}
    (A : Finset (ZMod (K + 1))) (p : GenArena (ι × (ZMod (K + 1) × Fin 2))) :
    |arenaObs ((1 : Matrix ι ι ℂ) ⊗ₖ regionProj A) p| ≤ 1 := by
  have e : (1 : Matrix ι ι ℂ) ⊗ₖ regionProj A
      = Matrix.diagonal fun x : ι × (ZMod (K + 1) × Fin 2) =>
        (((if x.2.1 ∈ A then 1 else 0 : ℝ)) : ℂ) := by
    rw [regionProj, ← Matrix.diagonal_one, Matrix.diagonal_kronecker_diagonal]
    congr 1
    funext x
    split_ifs <;> simp
  rw [e]
  exact (abs_arenaObs_le_norm _ p).trans
    (Matrix.l2_opNorm_diagonal_le _ zero_le_one fun i => by split_ifs <;> simp)

end ClockY

/-! ### The instance: the arrival's record stops the count -/

section Instance

variable {N : ℕ}

/-- The numbers of the stamp: the detector's travel over the hold, the count's error from
the detector's reading time, and the order of the two late times. -/
theorem releasedStamp_numbers {a b κ : ℝ} (θ : ℝ) (ha : 0 < a) (hb : 0 < b) (hκ : 2 ≤ κ) :
    κ / (27500 * (a + b)) * (2 * (1250 * (a + b) * (Real.pi / 2 + 8 / κ) - θ
        - (1250 * (a + b) * (Real.pi / 2 + 6 / κ) - θ))) = 2 / 11
      ∧ 3 * (101 / 100 * (κ / (1000 * (a + b))))
        * (1250 * (a + b) * (Real.pi / 2 + 6 / κ) - θ
          - (1250 * (a + b) * (Real.pi / 2 - 1 / κ) - θ)) = 2121 / 80
      ∧ 1250 * (a + b) * (Real.pi / 2 + 6 / κ) ≤ 1250 * (a + b) * (Real.pi / 2 + 8 / κ) := by
  have hk0 : 0 < κ := by linarith
  have hS : 0 < a + b := by linarith
  refine ⟨?_, ?_, ?_⟩
  · field_simp
    ring
  · field_simp
    ring
  · have h1 : 6 / κ ≤ 8 / κ := div_le_div_of_nonneg_right (by norm_num) hk0.le
    exact mul_le_mul_of_nonneg_left (by linarith) (by positivity)

set_option synthInstance.maxSize 1024 in
/-- **The tick readout of the arena of UD-289 with the detector and the stamp**, the event
pointer coupled to `P ⊗ 1`: pointer `0` is the event's, pointer `1` the detector's, coupled
to the far half of the return carrier's ring with the rate `k/(13750 (m² + n²))` as in
UD-285, pointer `2` the stamp's, coupled to the placed clock's quadrature through the
window `arcWindow (1/6) (7/30) (1/6)` of the detector's angle. -/
def placedStampReadout {J K : ℕ} (m k : ℕ) {n : ℕ} (hn : 0 < n)
    (hK : 640000 * n ^ 3 ≤ K + 1) (P : Matrix (ZMod (J + 1) × Fin 2) (ZMod (J + 1) × Fin 2) ℂ)
    (e : ((ZMod (J + 1) × Fin 2) × (ZMod (K + 1) × Fin 2)) × (ZMod (K + 1) × Fin 2)
      ≃ Fin (N + 1)) :=
  stampReadout
    (contMDiff_add_const_smul
      (contMDiff_coupledEnergy (Matrix.reindex e e ((diracHam (L := J + 1) (fineHop m (J + 1)) 3
            ⊗ₖ (1 : Matrix (ZMod (K + 1) × Fin 2) (ZMod (K + 1) × Fin 2) ℂ)
          + (1 : Matrix (ZMod (J + 1) × Fin 2) (ZMod (J + 1) × Fin 2) ℂ)
            ⊗ₖ placedClockH (ZMod (K + 1)) ((k : ℝ) / (250 * ((m : ℝ) ^ 2 + (n : ℝ) ^ 2))))
          ⊗ₖ (1 : Matrix (ZMod (K + 1) × Fin 2) (ZMod (K + 1) × Fin 2) ℂ)))
        (Matrix.reindex e e ((P
            ⊗ₖ (1 : Matrix (ZMod (K + 1) × Fin 2) (ZMod (K + 1) × Fin 2) ℂ))
          ⊗ₖ (1 : Matrix (ZMod (K + 1) × Fin 2) (ZMod (K + 1) × Fin 2) ℂ)))
        (scaledTrainF_periodic (1 / (15000 * ((m : ℝ) ^ 2 + (n : ℝ) ^ 2))))
        (contDiff_scaledTrainF (1 / (15000 * ((m : ℝ) ^ 2 + (n : ℝ) ^ 2)))))
      (contMDiff_controlObs (Matrix.reindex e e
        ((1 : Matrix ((ZMod (J + 1) × Fin 2) × (ZMod (K + 1) × Fin 2))
          ((ZMod (J + 1) × Fin 2) × (ZMod (K + 1) × Fin 2)) ℂ)
        ⊗ₖ (diracHam (L := K + 1) (fineHop n (K + 1)) 3
          - ((arenaObs (diracHam (L := K + 1) (fineHop n (K + 1)) 3)
            (chainRay (finePacket (L := K + 1) n 0) (finePacket_ne_zero hn hK)) : ℝ) : ℂ)
            • (1 : Matrix (ZMod (K + 1) × Fin 2) (ZMod (K + 1) × Fin 2) ℂ))))
        (gateWindow_periodic (1 / 6) ((m : ℝ) ^ 2 / (375 * (k : ℝ) * ((m : ℝ) ^ 2 + (n : ℝ) ^ 2)))
          ((m : ℝ) ^ 2 / (7 * (k : ℝ) * ((m : ℝ) ^ 2 + (n : ℝ) ^ 2))) (4 / 5))
        (contDiff_gateWindow (1 / 6) ((m : ℝ) ^ 2 / (375 * (k : ℝ) * ((m : ℝ) ^ 2 + (n : ℝ) ^ 2)))
          ((m : ℝ) ^ 2 / (7 * (k : ℝ) * ((m : ℝ) ^ 2 + (n : ℝ) ^ 2))) (4 / 5))) (1 : ℝ))
    (contMDiff_sectorEnergy (contMDiff_schrodingerHamiltonian (m := ∞)
      (Matrix.reindex e e ((1 : Matrix ((ZMod (J + 1) × Fin 2) × (ZMod (K + 1) × Fin 2))
          ((ZMod (J + 1) × Fin 2) × (ZMod (K + 1) × Fin 2)) ℂ)
        ⊗ₖ regionProj (farHalf (K + 1))))))
    (contMDiff_sectorEnergy (contMDiff_schrodingerHamiltonian (m := ∞)
      (Matrix.reindex e e (placedClockY (ZMod (J + 1) × Fin 2) (ZMod (K + 1))
        (ZMod (K + 1) × Fin 2)))))
    (scaledTrainF_periodic ((k : ℝ) / (27500 * ((m : ℝ) ^ 2 + (n : ℝ) ^ 2))))
    (contDiff_scaledTrainF ((k : ℝ) / (27500 * ((m : ℝ) ^ 2 + (n : ℝ) ^ 2))))
    (scaledTrainF_periodic ((k : ℝ) / (2000 * ((m : ℝ) ^ 2 + (n : ℝ) ^ 2))))
    (contDiff_scaledTrainF ((k : ℝ) / (2000 * ((m : ℝ) ^ 2 + (n : ℝ) ^ 2))))
    (arcWindow_periodic (1 / 6) (7 / 30) (1 / 6)) (contDiff_arcWindow (1 / 6) (7 / 30) (1 / 6))

set_option synthInstance.maxSize 1024 in
/-- ★★★ **The arrival's record stops the count.** For the arena of UD-289 with the detector
of UD-285 and the stamp, and every start `θ` of UD-289: there is an open set of starts of
the whole arena, containing the prepared start, such that from each of its starts, on
whatever fibre, at every flow time `t` of
`[1250 (m² + n²)(π/2 + 6/k) − θ, 1250 (m² + n²)(π/2 + 8/k) − θ]`, there is a number `c` for
which the three facts "the detector has counted `0` at `1250 (m² + n²)(π/2 − 1/k) − θ`",
"the detector has counted `1` at `1250 (m² + n²)(π/2 + 6/k) − θ`" and "the stamp has
counted `c` at `t`" are recorded facts of the one run, and
`|2π c − R (625π (m² + n²) − θ)| ≤ 62π`, `R = k/(250 (m² + n²))`. -/
theorem released_stamp_open_starts {J K H m n k : ℕ} (hk : 2 ≤ k) (hm : 0 < m)
    (hn : 0 < n) (hmk : 100 * k ^ 3 ≤ m) (hnk : 100 * k ^ 3 ≤ n)
    (hmn : 7 * (m ^ 2 + n ^ 2) ≤ 3 * k * n ^ 2) (hJ : 640000 * m ^ 3 ≤ J + 1)
    (hK : 640000 * n ^ 3 ≤ K + 1) {θ : ℝ} (hθ0 : 0 ≤ θ)
    (hθ1 : θ ≤ 1250 * (m : ℝ) ^ 2 * (Real.pi / 2 - 1 / (k : ℝ)))
    (e : ((ZMod (J + 1) × Fin 2) × (ZMod (K + 1) × Fin 2)) × (ZMod (K + 1) × Fin 2)
      ≃ Fin (N + 1)) :
    ∃ U : Set (TriSigma N), IsOpen U
      ∧ (placedOneRunStart H hm hJ θ hn hK e) ∈ U
      ∧ ∀ z ∈ U,
        ∀ t, (1250 * ((m : ℝ) ^ 2 + (n : ℝ) ^ 2) * (Real.pi / 2 + 6 / (k : ℝ)) - θ) ≤ t →
        t ≤ (1250 * ((m : ℝ) ^ 2 + (n : ℝ) ^ 2) * (Real.pi / 2 + 8 / (k : ℝ)) - θ) →
        ∃ c : ℕ, z ∈ compatibleSet (placedStampReadout m k hn hK
            (regionProj (farHalf (J + 1))) e).semantics
              [TickReadout.startFact (1 : Fin 3)
                  (1250 * ((m : ℝ) ^ 2 + (n : ℝ) ^ 2) * (Real.pi / 2 - 1 / (k : ℝ)) - θ) 0,
                TickReadout.startFact (1 : Fin 3)
                  (1250 * ((m : ℝ) ^ 2 + (n : ℝ) ^ 2) * (Real.pi / 2 + 6 / (k : ℝ)) - θ) 1,
                TickReadout.startFact (2 : Fin 3) t c]
          ∧ |(c : ℝ) * (2 * Real.pi)
              - ((k : ℝ) / (250 * ((m : ℝ) ^ 2 + (n : ℝ) ^ 2)))
                * (625 * Real.pi * ((m : ℝ) ^ 2 + (n : ℝ) ^ 2) - θ)|
            ≤ 62 * Real.pi := by
  have hkr : (2 : ℝ) ≤ k := by exact_mod_cast hk
  have hk0 : (0 : ℝ) < k := by linarith
  have hmr : (0 : ℝ) < m := by exact_mod_cast hm
  have hnr : (0 : ℝ) < n := by exact_mod_cast hn
  have ha : (0 : ℝ) < (m : ℝ) ^ 2 := by positivity
  have hb : (0 : ℝ) < (n : ℝ) ^ 2 := by positivity
  have hS : (0 : ℝ) < ((m : ℝ) ^ 2 + (n : ℝ) ^ 2) := by positivity
  have hmnr : 7 * ((m : ℝ) ^ 2 + (n : ℝ) ^ 2) ≤ 3 * (k : ℝ) * (n : ℝ) ^ 2 := by
    exact_mod_cast hmn
  have hR : (0 : ℝ) < ((k : ℝ) / (250 * ((m : ℝ) ^ 2 + (n : ℝ) ^ 2))) := by positivity
  have hρ0 : (0 : ℝ) < ((k : ℝ) / (1000 * ((m : ℝ) ^ 2 + (n : ℝ) ^ 2))) := by positivity
  have hρe : -2 * (scaledTrainF_periodic
      ((k : ℝ) / (2000 * ((m : ℝ) ^ 2 + (n : ℝ) ^ 2)))).deriv_periodic.lift
      (0 : AddCircle (1 : ℝ)) = ((k : ℝ) / (1000 * ((m : ℝ) ^ 2 + (n : ℝ) ^ 2))) := by
    rw [scaledTrainF_deriv_lift_zero]
    field_simp
    ring
  obtain ⟨-, n2, -, -, -, n8⟩ := releasedReading_numbers ha hb hkr hmnr
  obtain ⟨-, -, -, -, -, o6, o7, -, -, -, -, -, -, -⟩ :=
    releasedLate_times ha hb hkr hmnr
  obtain ⟨m1, m2, m3⟩ := releasedStamp_numbers θ ha hb hkr
  have hπ0 := Real.pi_pos
  have hπ1 := Real.pi_gt_d2
  have hH' := diracHam_isHermitian (L := J + 1) (fineHop m (J + 1)) 3
  have hPh : (regionProj (farHalf (J + 1))).IsHermitian :=
    regionProj_isHermitian (farHalf (J + 1))
  have hHc := placedClockH_isHermitian (S := ZMod (K + 1))
    ((k : ℝ) / (250 * ((m : ℝ) ^ 2 + (n : ℝ) ^ 2)))
  have hHR := diracHam_isHermitian (L := K + 1) (fineHop n (K + 1)) 3
  have hta : 0 ≤ (1250 * ((m : ℝ) ^ 2 + (n : ℝ) ^ 2) * (Real.pi / 2 - 1 / (k : ℝ)) - θ) :=
    sub_nonneg.2 (hθ1.trans o6)
  have ht2 : 0 ≤ (1250 * ((m : ℝ) ^ 2 + (n : ℝ) ^ 2) * (Real.pi / 2 + 6 / (k : ℝ)) - θ) :=
    sub_nonneg.2 ((hθ1.trans o6).trans o7)
  have hab : (1250 * ((m : ℝ) ^ 2 + (n : ℝ) ^ 2) * (Real.pi / 2 - 1 / (k : ℝ)) - θ)
      ≤ (1250 * ((m : ℝ) ^ 2 + (n : ℝ) ^ 2) * (Real.pi / 2 + 6 / (k : ℝ)) - θ) :=
    sub_le_sub_right o7 θ
  have hHs := contMDiff_add_const_smul
      (contMDiff_coupledEnergy (Matrix.reindex e e ((diracHam (L := J + 1) (fineHop m (J + 1)) 3
            ⊗ₖ (1 : Matrix (ZMod (K + 1) × Fin 2) (ZMod (K + 1) × Fin 2) ℂ)
          + (1 : Matrix (ZMod (J + 1) × Fin 2) (ZMod (J + 1) × Fin 2) ℂ)
            ⊗ₖ placedClockH (ZMod (K + 1)) ((k : ℝ) / (250 * ((m : ℝ) ^ 2 + (n : ℝ) ^ 2))))
          ⊗ₖ (1 : Matrix (ZMod (K + 1) × Fin 2) (ZMod (K + 1) × Fin 2) ℂ)))
        (Matrix.reindex e e (((regionProj (farHalf (J + 1)))
            ⊗ₖ (1 : Matrix (ZMod (K + 1) × Fin 2) (ZMod (K + 1) × Fin 2) ℂ))
          ⊗ₖ (1 : Matrix (ZMod (K + 1) × Fin 2) (ZMod (K + 1) × Fin 2) ℂ)))
        (scaledTrainF_periodic (1 / (15000 * ((m : ℝ) ^ 2 + (n : ℝ) ^ 2))))
        (contDiff_scaledTrainF (1 / (15000 * ((m : ℝ) ^ 2 + (n : ℝ) ^ 2)))))
      (contMDiff_controlObs (Matrix.reindex e e
        ((1 : Matrix ((ZMod (J + 1) × Fin 2) × (ZMod (K + 1) × Fin 2))
          ((ZMod (J + 1) × Fin 2) × (ZMod (K + 1) × Fin 2)) ℂ)
        ⊗ₖ (diracHam (L := K + 1) (fineHop n (K + 1)) 3
          - ((arenaObs (diracHam (L := K + 1) (fineHop n (K + 1)) 3)
            (chainRay (finePacket (L := K + 1) n 0) (finePacket_ne_zero hn hK)) : ℝ) : ℂ)
            • (1 : Matrix (ZMod (K + 1) × Fin 2) (ZMod (K + 1) × Fin 2) ℂ))))
        (gateWindow_periodic (1 / 6) ((m : ℝ) ^ 2 / (375 * (k : ℝ) * ((m : ℝ) ^ 2 + (n : ℝ) ^ 2)))
          ((m : ℝ) ^ 2 / (7 * (k : ℝ) * ((m : ℝ) ^ 2 + (n : ℝ) ^ 2))) (4 / 5))
        (contDiff_gateWindow (1 / 6) ((m : ℝ) ^ 2 / (375 * (k : ℝ) * ((m : ℝ) ^ 2 + (n : ℝ) ^ 2)))
          ((m : ℝ) ^ 2 / (7 * (k : ℝ) * ((m : ℝ) ^ 2 + (n : ℝ) ^ 2))) (4 / 5))) (1 : ℝ)
  have hGd :=
    (contMDiff_sectorEnergy (contMDiff_schrodingerHamiltonian (m := ∞)
      (Matrix.reindex e e ((1 : Matrix ((ZMod (J + 1) × Fin 2) × (ZMod (K + 1) × Fin 2))
          ((ZMod (J + 1) × Fin 2) × (ZMod (K + 1) × Fin 2)) ℂ)
        ⊗ₖ regionProj (farHalf (K + 1))))))
  have hGd0 := releasedDetectorObs_nonpos e
    (ι := (ZMod (J + 1) × Fin 2) × (ZMod (K + 1) × Fin 2))
    (Q := regionProj (farHalf (K + 1)))
    fun p => arenaObs_one_kronecker_regionProj_nonneg _ p
  have hGdb := abs_releasedObs_le_two e
    (M := (1 : Matrix ((ZMod (J + 1) × Fin 2) × (ZMod (K + 1) × Fin 2))
          ((ZMod (J + 1) × Fin 2) × (ZMod (K + 1) × Fin 2)) ℂ)
      ⊗ₖ regionProj (farHalf (K + 1)))
    (fun p => abs_arenaObs_one_kronecker_regionProj_le_one _ p)
  have hKc :=
    (contMDiff_sectorEnergy (contMDiff_schrodingerHamiltonian (m := ∞)
      (Matrix.reindex e e (placedClockY (ZMod (J + 1) × Fin 2) (ZMod (K + 1))
        (ZMod (K + 1) × Fin 2)))))
  have hKb := abs_releasedObs_le_two e
    (M := placedClockY (ZMod (J + 1) × Fin 2) (ZMod (K + 1)) (ZMod (K + 1) × Fin 2))
    (fun p => abs_arenaObs_placedClockY_le_one p)
  have hhd := scaledTrainF_periodic ((k : ℝ) / (27500 * ((m : ℝ) ^ 2 + (n : ℝ) ^ 2)))
  have hcd := contDiff_scaledTrainF ((k : ℝ) / (27500 * ((m : ℝ) ^ 2 + (n : ℝ) ^ 2)))
  have hhc := scaledTrainF_periodic ((k : ℝ) / (2000 * ((m : ℝ) ^ 2 + (n : ℝ) ^ 2)))
  have hcc := contDiff_scaledTrainF ((k : ℝ) / (2000 * ((m : ℝ) ^ 2 + (n : ℝ) ^ 2)))
  have hw := arcWindow_periodic (1 / 6) (7 / 30) (1 / 6)
  have hcw := contDiff_arcWindow (1 / 6) (7 / 30) (1 / 6)
  have hWb := abs_windowObs_le_two hw
    (fun x => by
      rw [abs_of_nonneg (arcWindow_nonneg _ _ _ _)]
      exact arcWindow_le_one _ _ _ _) hKb
  have hσe : -2 * (scaledTrainF_periodic
      ((k : ℝ) / (27500 * ((m : ℝ) ^ 2 + (n : ℝ) ^ 2)))).deriv_periodic.lift
      (0 : AddCircle (1 : ℝ)) = (k : ℝ) / (13750 * ((m : ℝ) ^ 2 + (n : ℝ) ^ 2)) := by
    rw [scaledTrainF_deriv_lift_zero]
    field_simp
    ring
  have hneg : hhd.deriv_periodic.lift (0 : AddCircle (1 : ℝ)) < 0 := by
    have h := hσe
    have hσ0 : (0 : ℝ) < (k : ℝ) / (13750 * ((m : ℝ) ^ 2 + (n : ℝ) ^ 2)) := by positivity
    linarith
  have habs : |hhd.deriv_periodic.lift (0 : AddCircle (1 : ℝ))|
      = (k : ℝ) / (27500 * ((m : ℝ) ^ 2 + (n : ℝ) ^ 2)) := by
    rw [scaledTrainF_deriv_lift_zero, abs_neg, abs_of_pos (by positivity)]
  have hl' : hhc.deriv_periodic.lift (0 : AddCircle (1 : ℝ))
      = -(((k : ℝ) / (1000 * ((m : ℝ) ^ 2 + (n : ℝ) ^ 2))) / 2) := by
    have h := hρe
    linarith
  have E1 : ∀ t : ℝ, stepShift hHs hGd hhd hcd (placedClockStart H hm hJ θ hn hK e) t
      = returnDetectorShift hH' hPh hHR
          (scaledTrainF_periodic (1 / (15000 * ((m : ℝ) ^ 2 + (n : ℝ) ^ 2)))) hhd
          (gateWindow (1 / 6) ((m : ℝ) ^ 2 / (375 * (k : ℝ) * ((m : ℝ) ^ 2 + (n : ℝ) ^ 2)))
          ((m : ℝ) ^ 2 / (7 * (k : ℝ) * ((m : ℝ) ^ 2 + (n : ℝ) ^ 2))) (4 / 5)) 1
          (regionProj (farHalf (K + 1)))
          (chainRay (finePacket (L := J + 1) m θ) (finePacket_ne_zero_at hm hJ θ))
          (chainRay (finePacket (L := K + 1) n 0) (finePacket_ne_zero hn hK)) (1 / 6)
          (0 : AddCircle (1 : ℝ)) (0 : AddCircle (1 : ℝ)) t := fun t =>
    (stepShift_released e (kronecker_add_isHermitian hH' hHc)
      (kronecker_isHermitian hPh (Matrix.isHermitian_one :
        (1 : Matrix (ZMod (K + 1) × Fin 2) (ZMod (K + 1) × Fin 2) ℂ).IsHermitian))
      hHR
      (scaledTrainF_periodic (1 / (15000 * ((m : ℝ) ^ 2 + (n : ℝ) ^ 2))))
      (gateWindow_periodic (1 / 6) ((m : ℝ) ^ 2 / (375 * (k : ℝ) * ((m : ℝ) ^ 2 + (n : ℝ) ^ 2)))
          ((m : ℝ) ^ 2 / (7 * (k : ℝ) * ((m : ℝ) ^ 2 + (n : ℝ) ^ 2))) (4 / 5))
      hhd (contDiff_scaledTrainF _) (contDiff_gateWindow _ _ _ _) hcd 1
      (regionProj (farHalf (K + 1)))
      (prodRay (chainRay (finePacket (L := J + 1) m θ) (finePacket_ne_zero_at hm hJ θ))
        (placedClockRay ((H : ℕ) : ZMod (K + 1))))
      (chainRay (finePacket (L := K + 1) n 0) (finePacket_ne_zero hn hK)) (1 / 6)
      (0 : AddCircle (1 : ℝ))
      ((((1 / 12 : ℝ) : ℝ) : AddCircle (1 : ℝ)), (0 : AddCircle (1 : ℝ)))
      (scaledTrainF_lift_zero _) t).trans
    (returnDetectorShift_kronecker_add hH' hPh hHc hHR _ hhd _ 1 _ _ _ _ _ _ _ t)
  have d0 := stepShift_zero hHs hGd hhd hcd (placedClockStart H hm hJ θ hn hK e)
  have E3 : ∀ t : ℝ, stampShift hHs hGd hKc hhd hcd hhc hcc hw hcw
        (placedOneRunStart H hm hJ θ hn hK e) t
      = gatedSineShift ((k : ℝ) / (1000 * ((m : ℝ) ^ 2 + (n : ℝ) ^ 2)))
        ((k : ℝ) / (250 * ((m : ℝ) ^ 2 + (n : ℝ) ^ 2)))
        (fun u => 1 - arcWindow (1 / 6) (7 / 30) (1 / 6)
          (1 / 12 + stepShift hHs hGd hhd hcd (placedClockStart H hm hJ θ hn hK e) u)) t :=
    fun t => by
      have h := stampShift_released_sine e (kronecker_add_isHermitian hH' hHc)
        (kronecker_isHermitian hPh (Matrix.isHermitian_one :
          (1 : Matrix (ZMod (K + 1) × Fin 2) (ZMod (K + 1) × Fin 2) ℂ).IsHermitian))
        hHR
        (scaledTrainF_periodic (1 / (15000 * ((m : ℝ) ^ 2 + (n : ℝ) ^ 2))))
        (gateWindow_periodic (1 / 6) ((m : ℝ) ^ 2 / (375 * (k : ℝ) * ((m : ℝ) ^ 2 + (n : ℝ) ^ 2)))
          ((m : ℝ) ^ 2 / (7 * (k : ℝ) * ((m : ℝ) ^ 2 + (n : ℝ) ^ 2))) (4 / 5))
        hhd hhc hw (contDiff_scaledTrainF _) (contDiff_gateWindow _ _ _ _) hcd hcc hcw 1
        (regionProj (farHalf (K + 1)))
        (placedClockY (ZMod (J + 1) × Fin 2) (ZMod (K + 1)) (ZMod (K + 1) × Fin 2))
        (prodRay (chainRay (finePacket (L := J + 1) m θ) (finePacket_ne_zero_at hm hJ θ))
        (placedClockRay ((H : ℕ) : ZMod (K + 1))))
        (chainRay (finePacket (L := K + 1) n 0) (finePacket_ne_zero hn hK)) (1 / 6)
        (0 : AddCircle (1 : ℝ))
        (χ := ((((1 / 12 : ℝ) : ℝ) : AddCircle (1 : ℝ)), (0 : AddCircle (1 : ℝ))))
        (ψ := ((((1 / 12 : ℝ) : ℝ) : AddCircle (1 : ℝ)), (0 : AddCircle (1 : ℝ))))
        (scaledTrainF_lift_zero _) (scaledTrainF_lift_zero _)
        (R := ((k : ℝ) / (250 * ((m : ℝ) ^ 2 + (n : ℝ) ^ 2))))
        (fun u => arenaObs_placedClockY_run hH' hPh _ _ _ u _ _ _) (1 / 12) rfl t
      dsimp only at h
      rw [hρe] at h
      exact h
  have hWc : Continuous fun u : ℝ => 1 - arcWindow (1 / 6) (7 / 30) (1 / 6)
      (1 / 12 + stepShift hHs hGd hhd hcd (placedClockStart H hm hJ θ hn hK e) u) :=
    continuous_const.sub (hcw.continuous.comp
      (continuous_const.add
        (continuous_stepShift_time hHs hGd hhd hcd (placedClockStart H hm hJ θ hn hK e))))
  obtain ⟨b1, b2, b3⟩ := released_shifted_shift_bounds hk hm hn hmk hnk hmn hJ hK hθ0 hθ1
  have hbc : (1250 * ((m : ℝ) ^ 2 + (n : ℝ) ^ 2) * (Real.pi / 2 + 6 / (k : ℝ)) - θ)
      ≤ (1250 * ((m : ℝ) ^ 2 + (n : ℝ) ^ 2) * (Real.pi / 2 + 8 / (k : ℝ)) - θ) :=
    sub_le_sub_right m3 θ
  have hTAC : (1250 * ((m : ℝ) ^ 2 + (n : ℝ) ^ 2) * (Real.pi / 2 - 1 / (k : ℝ)) - θ)
      ≤ (1250 * ((m : ℝ) ^ 2 + (n : ℝ) ^ 2) * (Real.pi / 2 + 8 / (k : ℝ)) - θ) := hab.trans hbc
  have hmono := monotoneOn_stepShift hHs hGd hhd hcd hGd0
    (placedClockStart H hm hJ θ hn hK e) hneg.le
    (1250 * ((m : ℝ) ^ 2 + (n : ℝ) ^ 2) * (Real.pi / 2 + 8 / (k : ℝ)) - θ)
  have dm : ∀ a b : ℝ, 0 ≤ a → a ≤ b →
      b ≤ (1250 * ((m : ℝ) ^ 2 + (n : ℝ) ^ 2) * (Real.pi / 2 + 8 / (k : ℝ)) - θ) →
      stepShift hHs hGd hhd hcd (placedClockStart H hm hJ θ hn hK e) a
        ≤ stepShift hHs hGd hhd hcd (placedClockStart H hm hJ θ hn hK e) b := fun a b h1 h2 h3 =>
    hmono ⟨h1, h2.trans h3⟩ ⟨h1.trans h2, h3⟩ h2
  have dA : ∀ u, 0 ≤ u →
      u ≤ (1250 * ((m : ℝ) ^ 2 + (n : ℝ) ^ 2) * (Real.pi / 2 - 1 / (k : ℝ)) - θ) →
      0 ≤ stepShift hHs hGd hhd hcd (placedClockStart H hm hJ θ hn hK e) u
        ∧ stepShift hHs hGd hhd hcd (placedClockStart H hm hJ θ hn hK e) u ≤ 1 / 100 := by
    intro u h1 h2
    have e1 := dm 0 u le_rfl h1 (h2.trans hTAC)
    rw [d0] at e1
    exact ⟨e1, (dm u _ h1 h2 hTAC).trans ((E1 _).le.trans b1)⟩
  have dB : ∀ u, (1250 * ((m : ℝ) ^ 2 + (n : ℝ) ^ 2) * (Real.pi / 2 + 6 / (k : ℝ)) - θ) ≤ u →
      u ≤ (1250 * ((m : ℝ) ^ 2 + (n : ℝ) ^ 2) * (Real.pi / 2 + 8 / (k : ℝ)) - θ) →
      9 / 25 ≤ stepShift hHs hGd hhd hcd (placedClockStart H hm hJ θ hn hK e) u
        ∧ stepShift hHs hGd hhd hcd (placedClockStart H hm hJ θ hn hK e) u ≤ 17 / 20 := by
    intro u h1 h2
    have e1 : |stepShift hHs hGd hhd hcd (placedClockStart H hm hJ θ hn hK e) u
        - stepShift hHs hGd hhd hcd (placedClockStart H hm hJ θ hn hK e)
          (1250 * ((m : ℝ) ^ 2 + (n : ℝ) ^ 2) * (Real.pi / 2 + 6 / (k : ℝ)) - θ)|
        ≤ |hhd.deriv_periodic.lift (0 : AddCircle (1 : ℝ))|
          * (2 * (u - (1250 * ((m : ℝ) ^ 2 + (n : ℝ) ^ 2) * (Real.pi / 2 + 6 / (k : ℝ)) - θ))) :=
      abs_stepShift_sub_le hHs hGd hhd hcd hGdb (placedClockStart H hm hJ θ hn hK e) h1
    rw [habs] at e1
    have e2 : (k : ℝ) / (27500 * ((m : ℝ) ^ 2 + (n : ℝ) ^ 2))
        * (2 * (u - (1250 * ((m : ℝ) ^ 2 + (n : ℝ) ^ 2) * (Real.pi / 2 + 6 / (k : ℝ)) - θ)))
        ≤ 2 / 11 := by
      rw [← m1]
      exact mul_le_mul_of_nonneg_left (by linarith) (by positivity)
    have e3 := abs_le.1 e1
    have e4 := (E1
      (1250 * ((m : ℝ) ^ 2 + (n : ℝ) ^ 2) * (Real.pi / 2 + 6 / (k : ℝ)) - θ)).le.trans b3
    exact ⟨(b2.trans (E1 _).ge).trans (dm _ u ht2 h1 h2), by linarith [e3.2]⟩
  have gA : ∀ u, 0 ≤ u →
      u ≤ (1250 * ((m : ℝ) ^ 2 + (n : ℝ) ^ 2) * (Real.pi / 2 - 1 / (k : ℝ)) - θ) →
      arcWindow (1 / 6) (7 / 30) (1 / 6)
        (1 / 12 + stepShift hHs hGd hhd hcd (placedClockStart H hm hJ θ hn hK e) u) = 1 :=
    fun u h1 h2 => by
      obtain ⟨p, q⟩ := dA u h1 h2
      exact arcWindow_eq_one (by norm_num) (by norm_num) (by norm_num)
        (by rw [abs_le]; constructor <;> linarith)
  have gB : ∀ u, (1250 * ((m : ℝ) ^ 2 + (n : ℝ) ^ 2) * (Real.pi / 2 + 6 / (k : ℝ)) - θ) ≤ u →
      u ≤ (1250 * ((m : ℝ) ^ 2 + (n : ℝ) ^ 2) * (Real.pi / 2 + 8 / (k : ℝ)) - θ) →
      arcWindow (1 / 6) (7 / 30) (1 / 6)
        (1 / 12 + stepShift hHs hGd hhd hcd (placedClockStart H hm hJ θ hn hK e) u) = 0 :=
    fun u h1 h2 => by
      obtain ⟨p, q⟩ := dB u h1 h2
      have hnn : 0 ≤ 1 / 12
          + stepShift hHs hGd hhd hcd (placedClockStart H hm hJ θ hn hK e) u - 1 / 6 := by
        linarith
      exact arcWindow_eq_zero (by norm_num) (by norm_num) (by norm_num)
        (by rw [abs_of_nonneg hnn]; linarith) (by rw [abs_of_nonneg hnn]; linarith)
  have hopen2 : ∀ t, 0 ≤ t →
      t ≤ (1250 * ((m : ℝ) ^ 2 + (n : ℝ) ^ 2) * (Real.pi / 2 - 1 / (k : ℝ)) - θ) →
      |stampShift hHs hGd hKc hhd hcd hhc hcc hw hcw (placedOneRunStart H hm hJ θ hn hK e) t
        - ((k : ℝ) / (1000 * ((m : ℝ) ^ 2 + (n : ℝ) ^ 2)))
          / ((k : ℝ) / (250 * ((m : ℝ) ^ 2 + (n : ℝ) ^ 2)))
          * (1 - Real.cos (((k : ℝ) / (250 * ((m : ℝ) ^ 2 + (n : ℝ) ^ 2))) * t))|
        ≤ 0 := fun t h1 h2 => by
    rw [E3 t]
    refine (abs_gatedSineShift_sub_swing_le hWc hR.ne' hρ0.le h1 (ε := 0)
      fun u hu0 hu1 => ?_).trans (by rw [zero_mul, mul_zero])
    rw [gA u hu0 (hu1.trans h2), sub_self]
    exact ⟨le_rfl, le_rfl⟩
  have hclosed2 : ∀ s t,
      (1250 * ((m : ℝ) ^ 2 + (n : ℝ) ^ 2) * (Real.pi / 2 + 6 / (k : ℝ)) - θ) ≤ s →
      s ≤ t → t ≤ (1250 * ((m : ℝ) ^ 2 + (n : ℝ) ^ 2) * (Real.pi / 2 + 8 / (k : ℝ)) - θ) →
      |stampShift hHs hGd hKc hhd hcd hhc hcc hw hcw (placedOneRunStart H hm hJ θ hn hK e) t
        - stampShift hHs hGd hKc hhd hcd hhc hcc hw hcw (placedOneRunStart H hm hJ θ hn hK e) s|
        ≤ 0 := fun s t h1 h2 h3 => by
    rw [E3 t, E3 s]
    refine (abs_gatedSineShift_sub_le hWc hρ0.le h2 (C := 0)
      fun u hu1 hu2 => ?_).trans (by rw [zero_mul, mul_zero])
    rw [gB u (h1.trans hu1) (hu2.trans h3)]
    norm_num
  obtain ⟨τ, bd, hτ1, hbd0, hbd2, hz1⟩ := exists_mem_stampArrivalStarts hHs hGd hKc hhd hcd
    hhc hcc hw hcw (placedClockStart H hm hJ θ hn hK e)
    (ψ := ((((1 / 12 : ℝ) : ℝ) : AddCircle (1 : ℝ)), (0 : AddCircle (1 : ℝ))))
    (scaledTrainF_lift_zero _) (r₀ := 1 / 12) ⟨by norm_num, by norm_num⟩ rfl hta hab
    (hmono.mono (Icc_subset_Icc_right hbc))
    ((E1 _).trans_lt (lt_of_le_of_lt b1 (by norm_num)))
    (lt_of_lt_of_le (by norm_num) (b2.trans (E1 _).ge))
    (by linarith [(dB _ le_rfl hbc).2])
  have hz2 : (placedOneRunStart H hm hJ θ hn hK e)
      ∈ stampReadingStarts hHs hGd hKc hhd hcd hhc hcc hw hcw
        (placedOneRunStart H hm hJ θ hn hK e)
        (1250 * ((m : ℝ) ^ 2 + (n : ℝ) ^ 2) * (Real.pi / 2 + 8 / (k : ℝ)) - θ) (1 / 200)
        (101 / 100 * ((k : ℝ) / (1000 * ((m : ℝ) ^ 2 + (n : ℝ) ^ 2)))) (1 / 12) (1 / 200) :=
    mem_stampReadingStarts_self hHs hGd hKc hhd hcd hhc hcc hw hcw _ _ (by norm_num)
      (by
        show 2 * |hhc.deriv_periodic.lift (0 : AddCircle (1 : ℝ))| < _
        rw [hl', abs_neg, abs_of_pos (by positivity)]
        linarith)
      ⟨1 / 12, ⟨by norm_num, by norm_num⟩, rfl⟩
  refine ⟨_, (isOpen_stampArrivalStarts hHs hGd hKc hhd hcd hhc hcc hw hcw τ bd _).inter
    (isOpen_stampReadingStarts hHs hGd hKc hhd hcd hhc hcc hw hcw _ _ _ _ _ _), ⟨hz1, hz2⟩,
    fun z hz => ?_⟩
  have hcount := stamp_arrival_reading hHs hGd hKc hhd hcd hhc hcc hw hcw hWb hR
    (div_pos hρ0 hR) le_rfl (by norm_num : (0 : ℝ) ≤ 1 / 200)
    hτ1 hbd0 hbd2 hta hab hbc hopen2 hclosed2 hz.1 hz.2 (by norm_num) (by norm_num)
    (by rw [n2]; norm_num) (by rw [n2]; norm_num) (by norm_num)
  intro t h1 h2
  obtain ⟨c, hc, hbd⟩ := hcount t h1 h2
  refine ⟨c, hc, ?_⟩
  have eR : ((k : ℝ) / (250 * ((m : ℝ) ^ 2 + (n : ℝ) ^ 2)))
      * (1250 * ((m : ℝ) ^ 2 + (n : ℝ) ^ 2) * (Real.pi / 2 - 1 / (k : ℝ)) - θ)
      = ((k : ℝ) / (250 * ((m : ℝ) ^ 2 + (n : ℝ) ^ 2)))
        * (625 * Real.pi * ((m : ℝ) ^ 2 + (n : ℝ) ^ 2) - θ) - 5 := by
    rw [mul_sub, n8]
    ring
  rw [m2, eR] at hbd
  have hA := abs_le.1 hbd
  rw [abs_le]
  constructor <;> linarith [hA.1, hA.2]

set_option synthInstance.maxSize 1024 in
/-- ★★★ **The control, on an open set of starts.** With the event pointer coupled to nothing
(`P = 0`): there is an open set of starts of the whole arena, containing the prepared
start, such that from each of its starts, on whatever fibre, at
every flow time `t` of `[0, 1250 (m² + n²)(π/2 + 6/k) − θ]`, there is a number `c` for which
"the detector has counted `0` at `1250 (m² + n²)(π/2 + 6/k) − θ`" and "the stamp has counted
`c` at `t`" are recorded facts of the one run, and `|2π c − R t| ≤ 2π`: with no arrival
recorded the stamp follows the clock. -/
theorem released_stamp_idle_open_starts {J K H m n k : ℕ} (hk : 2 ≤ k) (hm : 0 < m)
    (hn : 0 < n) (hnk : 100 * k ^ 3 ≤ n)
    (hmn : 7 * (m ^ 2 + n ^ 2) ≤ 3 * k * n ^ 2) (hJ : 640000 * m ^ 3 ≤ J + 1)
    (hK : 640000 * n ^ 3 ≤ K + 1) {θ : ℝ} (hθ0 : 0 ≤ θ)
    (hθ1 : θ ≤ 1250 * (m : ℝ) ^ 2 * (Real.pi / 2 - 1 / (k : ℝ)))
    (e : ((ZMod (J + 1) × Fin 2) × (ZMod (K + 1) × Fin 2)) × (ZMod (K + 1) × Fin 2)
      ≃ Fin (N + 1)) :
    ∃ U : Set (TriSigma N), IsOpen U
      ∧ (placedOneRunStart H hm hJ θ hn hK e) ∈ U
      ∧ ∀ z ∈ U,
        ∀ t, 0 ≤ t →
        t ≤ (1250 * ((m : ℝ) ^ 2 + (n : ℝ) ^ 2) * (Real.pi / 2 + 6 / (k : ℝ)) - θ) →
        ∃ c : ℕ, z ∈ compatibleSet (placedStampReadout m k hn hK
            (0 : Matrix (ZMod (J + 1) × Fin 2) (ZMod (J + 1) × Fin 2) ℂ) e).semantics
              [TickReadout.startFact (1 : Fin 3)
                  (1250 * ((m : ℝ) ^ 2 + (n : ℝ) ^ 2) * (Real.pi / 2 + 6 / (k : ℝ)) - θ) 0,
                TickReadout.startFact (2 : Fin 3) t c]
          ∧ |(c : ℝ) * (2 * Real.pi)
              - ((k : ℝ) / (250 * ((m : ℝ) ^ 2 + (n : ℝ) ^ 2))) * t|
            ≤ 2 * Real.pi := by
  have hkr : (2 : ℝ) ≤ k := by exact_mod_cast hk
  have hk0 : (0 : ℝ) < k := by linarith
  have hmr : (0 : ℝ) < m := by exact_mod_cast hm
  have hnr : (0 : ℝ) < n := by exact_mod_cast hn
  have ha : (0 : ℝ) < (m : ℝ) ^ 2 := by positivity
  have hb : (0 : ℝ) < (n : ℝ) ^ 2 := by positivity
  have hS : (0 : ℝ) < ((m : ℝ) ^ 2 + (n : ℝ) ^ 2) := by positivity
  have hmnr : 7 * ((m : ℝ) ^ 2 + (n : ℝ) ^ 2) ≤ 3 * (k : ℝ) * (n : ℝ) ^ 2 := by
    exact_mod_cast hmn
  have hR : (0 : ℝ) < ((k : ℝ) / (250 * ((m : ℝ) ^ 2 + (n : ℝ) ^ 2))) := by positivity
  have hρ0 : (0 : ℝ) < ((k : ℝ) / (1000 * ((m : ℝ) ^ 2 + (n : ℝ) ^ 2))) := by positivity
  have hρe : -2 * (scaledTrainF_periodic
      ((k : ℝ) / (2000 * ((m : ℝ) ^ 2 + (n : ℝ) ^ 2)))).deriv_periodic.lift
      (0 : AddCircle (1 : ℝ)) = ((k : ℝ) / (1000 * ((m : ℝ) ^ 2 + (n : ℝ) ^ 2))) := by
    rw [scaledTrainF_deriv_lift_zero]
    field_simp
    ring
  obtain ⟨-, n2, -, -, -, n8⟩ := releasedReading_numbers ha hb hkr hmnr
  obtain ⟨-, -, -, -, -, o6, o7, -, -, -, -, -, -, -⟩ :=
    releasedLate_times ha hb hkr hmnr
  obtain ⟨m1, m2, m3⟩ := releasedStamp_numbers θ ha hb hkr
  have hπ0 := Real.pi_pos
  have hπ1 := Real.pi_gt_d2
  have hH' := diracHam_isHermitian (L := J + 1) (fineHop m (J + 1)) 3
  have hPh : (0 : Matrix (ZMod (J + 1) × Fin 2) (ZMod (J + 1) × Fin 2) ℂ).IsHermitian :=
    Matrix.isHermitian_zero
  have hHc := placedClockH_isHermitian (S := ZMod (K + 1))
    ((k : ℝ) / (250 * ((m : ℝ) ^ 2 + (n : ℝ) ^ 2)))
  have hHR := diracHam_isHermitian (L := K + 1) (fineHop n (K + 1)) 3
  have hta : 0 ≤ (1250 * ((m : ℝ) ^ 2 + (n : ℝ) ^ 2) * (Real.pi / 2 - 1 / (k : ℝ)) - θ) :=
    sub_nonneg.2 (hθ1.trans o6)
  have ht2 : 0 ≤ (1250 * ((m : ℝ) ^ 2 + (n : ℝ) ^ 2) * (Real.pi / 2 + 6 / (k : ℝ)) - θ) :=
    sub_nonneg.2 ((hθ1.trans o6).trans o7)
  have hab : (1250 * ((m : ℝ) ^ 2 + (n : ℝ) ^ 2) * (Real.pi / 2 - 1 / (k : ℝ)) - θ)
      ≤ (1250 * ((m : ℝ) ^ 2 + (n : ℝ) ^ 2) * (Real.pi / 2 + 6 / (k : ℝ)) - θ) :=
    sub_le_sub_right o7 θ
  have hHs := contMDiff_add_const_smul
      (contMDiff_coupledEnergy (Matrix.reindex e e ((diracHam (L := J + 1) (fineHop m (J + 1)) 3
            ⊗ₖ (1 : Matrix (ZMod (K + 1) × Fin 2) (ZMod (K + 1) × Fin 2) ℂ)
          + (1 : Matrix (ZMod (J + 1) × Fin 2) (ZMod (J + 1) × Fin 2) ℂ)
            ⊗ₖ placedClockH (ZMod (K + 1)) ((k : ℝ) / (250 * ((m : ℝ) ^ 2 + (n : ℝ) ^ 2))))
          ⊗ₖ (1 : Matrix (ZMod (K + 1) × Fin 2) (ZMod (K + 1) × Fin 2) ℂ)))
        (Matrix.reindex e e (((0 : Matrix (ZMod (J + 1) × Fin 2) (ZMod (J + 1) × Fin 2) ℂ)
            ⊗ₖ (1 : Matrix (ZMod (K + 1) × Fin 2) (ZMod (K + 1) × Fin 2) ℂ))
          ⊗ₖ (1 : Matrix (ZMod (K + 1) × Fin 2) (ZMod (K + 1) × Fin 2) ℂ)))
        (scaledTrainF_periodic (1 / (15000 * ((m : ℝ) ^ 2 + (n : ℝ) ^ 2))))
        (contDiff_scaledTrainF (1 / (15000 * ((m : ℝ) ^ 2 + (n : ℝ) ^ 2)))))
      (contMDiff_controlObs (Matrix.reindex e e
        ((1 : Matrix ((ZMod (J + 1) × Fin 2) × (ZMod (K + 1) × Fin 2))
          ((ZMod (J + 1) × Fin 2) × (ZMod (K + 1) × Fin 2)) ℂ)
        ⊗ₖ (diracHam (L := K + 1) (fineHop n (K + 1)) 3
          - ((arenaObs (diracHam (L := K + 1) (fineHop n (K + 1)) 3)
            (chainRay (finePacket (L := K + 1) n 0) (finePacket_ne_zero hn hK)) : ℝ) : ℂ)
            • (1 : Matrix (ZMod (K + 1) × Fin 2) (ZMod (K + 1) × Fin 2) ℂ))))
        (gateWindow_periodic (1 / 6) ((m : ℝ) ^ 2 / (375 * (k : ℝ) * ((m : ℝ) ^ 2 + (n : ℝ) ^ 2)))
          ((m : ℝ) ^ 2 / (7 * (k : ℝ) * ((m : ℝ) ^ 2 + (n : ℝ) ^ 2))) (4 / 5))
        (contDiff_gateWindow (1 / 6) ((m : ℝ) ^ 2 / (375 * (k : ℝ) * ((m : ℝ) ^ 2 + (n : ℝ) ^ 2)))
          ((m : ℝ) ^ 2 / (7 * (k : ℝ) * ((m : ℝ) ^ 2 + (n : ℝ) ^ 2))) (4 / 5))) (1 : ℝ)
  have hGd :=
    (contMDiff_sectorEnergy (contMDiff_schrodingerHamiltonian (m := ∞)
      (Matrix.reindex e e ((1 : Matrix ((ZMod (J + 1) × Fin 2) × (ZMod (K + 1) × Fin 2))
          ((ZMod (J + 1) × Fin 2) × (ZMod (K + 1) × Fin 2)) ℂ)
        ⊗ₖ regionProj (farHalf (K + 1))))))
  have hGd0 := releasedDetectorObs_nonpos e
    (ι := (ZMod (J + 1) × Fin 2) × (ZMod (K + 1) × Fin 2))
    (Q := regionProj (farHalf (K + 1)))
    fun p => arenaObs_one_kronecker_regionProj_nonneg _ p
  have hGdb := abs_releasedObs_le_two e
    (M := (1 : Matrix ((ZMod (J + 1) × Fin 2) × (ZMod (K + 1) × Fin 2))
          ((ZMod (J + 1) × Fin 2) × (ZMod (K + 1) × Fin 2)) ℂ)
      ⊗ₖ regionProj (farHalf (K + 1)))
    (fun p => abs_arenaObs_one_kronecker_regionProj_le_one _ p)
  have hKc :=
    (contMDiff_sectorEnergy (contMDiff_schrodingerHamiltonian (m := ∞)
      (Matrix.reindex e e (placedClockY (ZMod (J + 1) × Fin 2) (ZMod (K + 1))
        (ZMod (K + 1) × Fin 2)))))
  have hKb := abs_releasedObs_le_two e
    (M := placedClockY (ZMod (J + 1) × Fin 2) (ZMod (K + 1)) (ZMod (K + 1) × Fin 2))
    (fun p => abs_arenaObs_placedClockY_le_one p)
  have hhd := scaledTrainF_periodic ((k : ℝ) / (27500 * ((m : ℝ) ^ 2 + (n : ℝ) ^ 2)))
  have hcd := contDiff_scaledTrainF ((k : ℝ) / (27500 * ((m : ℝ) ^ 2 + (n : ℝ) ^ 2)))
  have hhc := scaledTrainF_periodic ((k : ℝ) / (2000 * ((m : ℝ) ^ 2 + (n : ℝ) ^ 2)))
  have hcc := contDiff_scaledTrainF ((k : ℝ) / (2000 * ((m : ℝ) ^ 2 + (n : ℝ) ^ 2)))
  have hw := arcWindow_periodic (1 / 6) (7 / 30) (1 / 6)
  have hcw := contDiff_arcWindow (1 / 6) (7 / 30) (1 / 6)
  have hWb := abs_windowObs_le_two hw
    (fun x => by
      rw [abs_of_nonneg (arcWindow_nonneg _ _ _ _)]
      exact arcWindow_le_one _ _ _ _) hKb
  have hσe : -2 * (scaledTrainF_periodic
      ((k : ℝ) / (27500 * ((m : ℝ) ^ 2 + (n : ℝ) ^ 2)))).deriv_periodic.lift
      (0 : AddCircle (1 : ℝ)) = (k : ℝ) / (13750 * ((m : ℝ) ^ 2 + (n : ℝ) ^ 2)) := by
    rw [scaledTrainF_deriv_lift_zero]
    field_simp
    ring
  have hneg : hhd.deriv_periodic.lift (0 : AddCircle (1 : ℝ)) < 0 := by
    have h := hσe
    have hσ0 : (0 : ℝ) < (k : ℝ) / (13750 * ((m : ℝ) ^ 2 + (n : ℝ) ^ 2)) := by positivity
    linarith
  have habs : |hhd.deriv_periodic.lift (0 : AddCircle (1 : ℝ))|
      = (k : ℝ) / (27500 * ((m : ℝ) ^ 2 + (n : ℝ) ^ 2)) := by
    rw [scaledTrainF_deriv_lift_zero, abs_neg, abs_of_pos (by positivity)]
  have hl' : hhc.deriv_periodic.lift (0 : AddCircle (1 : ℝ))
      = -(((k : ℝ) / (1000 * ((m : ℝ) ^ 2 + (n : ℝ) ^ 2))) / 2) := by
    have h := hρe
    linarith
  have E1 : ∀ t : ℝ, stepShift hHs hGd hhd hcd (placedClockStart H hm hJ θ hn hK e) t
      = returnDetectorShift hH' hPh hHR
          (scaledTrainF_periodic (1 / (15000 * ((m : ℝ) ^ 2 + (n : ℝ) ^ 2)))) hhd
          (gateWindow (1 / 6) ((m : ℝ) ^ 2 / (375 * (k : ℝ) * ((m : ℝ) ^ 2 + (n : ℝ) ^ 2)))
          ((m : ℝ) ^ 2 / (7 * (k : ℝ) * ((m : ℝ) ^ 2 + (n : ℝ) ^ 2))) (4 / 5)) 1
          (regionProj (farHalf (K + 1)))
          (chainRay (finePacket (L := J + 1) m θ) (finePacket_ne_zero_at hm hJ θ))
          (chainRay (finePacket (L := K + 1) n 0) (finePacket_ne_zero hn hK)) (1 / 6)
          (0 : AddCircle (1 : ℝ)) (0 : AddCircle (1 : ℝ)) t := fun t =>
    (stepShift_released e (kronecker_add_isHermitian hH' hHc)
      (kronecker_isHermitian hPh (Matrix.isHermitian_one :
        (1 : Matrix (ZMod (K + 1) × Fin 2) (ZMod (K + 1) × Fin 2) ℂ).IsHermitian))
      hHR
      (scaledTrainF_periodic (1 / (15000 * ((m : ℝ) ^ 2 + (n : ℝ) ^ 2))))
      (gateWindow_periodic (1 / 6) ((m : ℝ) ^ 2 / (375 * (k : ℝ) * ((m : ℝ) ^ 2 + (n : ℝ) ^ 2)))
          ((m : ℝ) ^ 2 / (7 * (k : ℝ) * ((m : ℝ) ^ 2 + (n : ℝ) ^ 2))) (4 / 5))
      hhd (contDiff_scaledTrainF _) (contDiff_gateWindow _ _ _ _) hcd 1
      (regionProj (farHalf (K + 1)))
      (prodRay (chainRay (finePacket (L := J + 1) m θ) (finePacket_ne_zero_at hm hJ θ))
        (placedClockRay ((H : ℕ) : ZMod (K + 1))))
      (chainRay (finePacket (L := K + 1) n 0) (finePacket_ne_zero hn hK)) (1 / 6)
      (0 : AddCircle (1 : ℝ))
      ((((1 / 12 : ℝ) : ℝ) : AddCircle (1 : ℝ)), (0 : AddCircle (1 : ℝ)))
      (scaledTrainF_lift_zero _) t).trans
    (returnDetectorShift_kronecker_add hH' hPh hHc hHR _ hhd _ 1 _ _ _ _ _ _ _ t)
  have d0 := stepShift_zero hHs hGd hhd hcd (placedClockStart H hm hJ θ hn hK e)
  have E3 : ∀ t : ℝ, stampShift hHs hGd hKc hhd hcd hhc hcc hw hcw
        (placedOneRunStart H hm hJ θ hn hK e) t
      = gatedSineShift ((k : ℝ) / (1000 * ((m : ℝ) ^ 2 + (n : ℝ) ^ 2)))
        ((k : ℝ) / (250 * ((m : ℝ) ^ 2 + (n : ℝ) ^ 2)))
        (fun u => 1 - arcWindow (1 / 6) (7 / 30) (1 / 6)
          (1 / 12 + stepShift hHs hGd hhd hcd (placedClockStart H hm hJ θ hn hK e) u)) t :=
    fun t => by
      have h := stampShift_released_sine e (kronecker_add_isHermitian hH' hHc)
        (kronecker_isHermitian hPh (Matrix.isHermitian_one :
          (1 : Matrix (ZMod (K + 1) × Fin 2) (ZMod (K + 1) × Fin 2) ℂ).IsHermitian))
        hHR
        (scaledTrainF_periodic (1 / (15000 * ((m : ℝ) ^ 2 + (n : ℝ) ^ 2))))
        (gateWindow_periodic (1 / 6) ((m : ℝ) ^ 2 / (375 * (k : ℝ) * ((m : ℝ) ^ 2 + (n : ℝ) ^ 2)))
          ((m : ℝ) ^ 2 / (7 * (k : ℝ) * ((m : ℝ) ^ 2 + (n : ℝ) ^ 2))) (4 / 5))
        hhd hhc hw (contDiff_scaledTrainF _) (contDiff_gateWindow _ _ _ _) hcd hcc hcw 1
        (regionProj (farHalf (K + 1)))
        (placedClockY (ZMod (J + 1) × Fin 2) (ZMod (K + 1)) (ZMod (K + 1) × Fin 2))
        (prodRay (chainRay (finePacket (L := J + 1) m θ) (finePacket_ne_zero_at hm hJ θ))
        (placedClockRay ((H : ℕ) : ZMod (K + 1))))
        (chainRay (finePacket (L := K + 1) n 0) (finePacket_ne_zero hn hK)) (1 / 6)
        (0 : AddCircle (1 : ℝ))
        (χ := ((((1 / 12 : ℝ) : ℝ) : AddCircle (1 : ℝ)), (0 : AddCircle (1 : ℝ))))
        (ψ := ((((1 / 12 : ℝ) : ℝ) : AddCircle (1 : ℝ)), (0 : AddCircle (1 : ℝ))))
        (scaledTrainF_lift_zero _) (scaledTrainF_lift_zero _)
        (R := ((k : ℝ) / (250 * ((m : ℝ) ^ 2 + (n : ℝ) ^ 2))))
        (fun u => arenaObs_placedClockY_run hH' hPh _ _ _ u _ _ _) (1 / 12) rfl t
      dsimp only at h
      rw [hρe] at h
      exact h
  have hWc : Continuous fun u : ℝ => 1 - arcWindow (1 / 6) (7 / 30) (1 / 6)
      (1 / 12 + stepShift hHs hGd hhd hcd (placedClockStart H hm hJ θ hn hK e) u) :=
    continuous_const.sub (hcw.continuous.comp
      (continuous_const.add
        (continuous_stepShift_time hHs hGd hhd hcd (placedClockStart H hm hJ θ hn hK e))))
  have d1 := released_shifted_idle_shift_le hk hm hn hnk hJ hK hθ0 hθ1
  have hmono := monotoneOn_stepShift hHs hGd hhd hcd hGd0
    (placedClockStart H hm hJ θ hn hK e) hneg.le
    (1250 * ((m : ℝ) ^ 2 + (n : ℝ) ^ 2) * (Real.pi / 2 + 6 / (k : ℝ)) - θ)
  have dm : ∀ a b : ℝ, 0 ≤ a → a ≤ b →
      b ≤ (1250 * ((m : ℝ) ^ 2 + (n : ℝ) ^ 2) * (Real.pi / 2 + 6 / (k : ℝ)) - θ) →
      stepShift hHs hGd hhd hcd (placedClockStart H hm hJ θ hn hK e) a
        ≤ stepShift hHs hGd hhd hcd (placedClockStart H hm hJ θ hn hK e) b := fun a b h1 h2 h3 =>
    hmono ⟨h1, h2.trans h3⟩ ⟨h1.trans h2, h3⟩ h2
  have dA : ∀ u, 0 ≤ u →
      u ≤ (1250 * ((m : ℝ) ^ 2 + (n : ℝ) ^ 2) * (Real.pi / 2 + 6 / (k : ℝ)) - θ) →
      0 ≤ stepShift hHs hGd hhd hcd (placedClockStart H hm hJ θ hn hK e) u
        ∧ stepShift hHs hGd hhd hcd (placedClockStart H hm hJ θ hn hK e) u ≤ 1 / 100 := by
    intro u h1 h2
    have e1 := dm 0 u le_rfl h1 h2
    rw [d0] at e1
    exact ⟨e1, (dm u _ h1 h2 le_rfl).trans ((E1 _).le.trans d1)⟩
  have gA : ∀ u, 0 ≤ u →
      u ≤ (1250 * ((m : ℝ) ^ 2 + (n : ℝ) ^ 2) * (Real.pi / 2 + 6 / (k : ℝ)) - θ) →
      arcWindow (1 / 6) (7 / 30) (1 / 6)
        (1 / 12 + stepShift hHs hGd hhd hcd (placedClockStart H hm hJ θ hn hK e) u) = 1 :=
    fun u h1 h2 => by
      obtain ⟨p, q⟩ := dA u h1 h2
      exact arcWindow_eq_one (by norm_num) (by norm_num) (by norm_num)
        (by rw [abs_le]; constructor <;> linarith)
  have hopen2 : ∀ t, 0 ≤ t →
      t ≤ (1250 * ((m : ℝ) ^ 2 + (n : ℝ) ^ 2) * (Real.pi / 2 + 6 / (k : ℝ)) - θ) →
      |stampShift hHs hGd hKc hhd hcd hhc hcc hw hcw (placedOneRunStart H hm hJ θ hn hK e) t
        - ((k : ℝ) / (1000 * ((m : ℝ) ^ 2 + (n : ℝ) ^ 2)))
          / ((k : ℝ) / (250 * ((m : ℝ) ^ 2 + (n : ℝ) ^ 2)))
          * (1 - Real.cos (((k : ℝ) / (250 * ((m : ℝ) ^ 2 + (n : ℝ) ^ 2))) * t))|
        ≤ 0 := fun t h1 h2 => by
    rw [E3 t]
    refine (abs_gatedSineShift_sub_swing_le hWc hR.ne' hρ0.le h1 (ε := 0)
      fun u hu0 hu1 => ?_).trans (by rw [zero_mul, mul_zero])
    rw [gA u hu0 (hu1.trans h2), sub_self]
    exact ⟨le_rfl, le_rfl⟩
  have hz1 : (placedOneRunStart H hm hJ θ hn hK e)
      ∈ stampZeroStarts hHs hGd hKc hhd hcd hhc hcc hw hcw
        (1250 * ((m : ℝ) ^ 2 + (n : ℝ) ^ 2) * (Real.pi / 2 + 6 / (k : ℝ)) - θ) :=
    mem_stampZeroStarts_of_lift_eq_zero hHs hGd hKc hhd hcd hhc hcc hw hcw
      (placedClockStart H hm hJ θ hn hK e)
      (ψ := ((((1 / 12 : ℝ) : ℝ) : AddCircle (1 : ℝ)), (0 : AddCircle (1 : ℝ))))
      (scaledTrainF_lift_zero _) (r₀ := 1 / 12) ⟨by norm_num, by norm_num⟩ rfl hmono
      ((E1 _).trans_lt (lt_of_le_of_lt d1 (by norm_num)))
  have hz2 : (placedOneRunStart H hm hJ θ hn hK e)
      ∈ stampReadingStarts hHs hGd hKc hhd hcd hhc hcc hw hcw
        (placedOneRunStart H hm hJ θ hn hK e)
        (1250 * ((m : ℝ) ^ 2 + (n : ℝ) ^ 2) * (Real.pi / 2 + 6 / (k : ℝ)) - θ) (1 / 200)
        (101 / 100 * ((k : ℝ) / (1000 * ((m : ℝ) ^ 2 + (n : ℝ) ^ 2)))) (1 / 12) (1 / 200) :=
    mem_stampReadingStarts_self hHs hGd hKc hhd hcd hhc hcc hw hcw _ _ (by norm_num)
      (by
        show 2 * |hhc.deriv_periodic.lift (0 : AddCircle (1 : ℝ))| < _
        rw [hl', abs_neg, abs_of_pos (by positivity)]
        linarith)
      ⟨1 / 12, ⟨by norm_num, by norm_num⟩, rfl⟩
  refine ⟨_, (isOpen_stampZeroStarts hHs hGd hKc hhd hcd hhc hcc hw hcw _).inter
    (isOpen_stampReadingStarts hHs hGd hKc hhd hcd hhc hcc hw hcw _ _ _ _ _ _), ⟨hz1, hz2⟩,
    fun z hz => ?_⟩
  exact stamp_idle_reading hHs hGd hKc hhd hcd hhc hcc hw hcw hR
    (div_pos hρ0 hR) le_rfl (by norm_num : (0 : ℝ) ≤ 1 / 200)
    hopen2 hz.1 hz.2 (by norm_num) (by norm_num)
    (by rw [n2]; norm_num) (by rw [n2]; norm_num)

/-- **The symplectic volume of the arena with the detector, times Haar on the stamp's
torus, is positive on nonempty open sets.** -/
theorem isOpenPosMeasure_stampMeasure (N : ℕ) :
    ((echoVolume N).prod (volume : Measure KTorus)).IsOpenPosMeasure := by
  have h2 : (volume : Measure KTorus).IsOpenPosMeasure := isOpenPosMeasure_volume_prod
  infer_instance

set_option synthInstance.maxSize 1024 in
/-- ★★★ **The arrival's record stops the count, from a set of starts of positive measure.**
The set of starts of the whole arena from which the detector has counted `0` and then `1` at
the two flow times of UD-285 and, at every flow time of
`[1250 (m² + n²)(π/2 + 6/k) − θ, 1250 (m² + n²)(π/2 + 8/k) − θ]`, the stamp has counted a `c`
with `|2π c − R (625π (m² + n²) − θ)| ≤ 62π`, all as facts of the one run, has positive
measure for the measure of the dynamics: the symplectic volume of the arena with the
detector, times Haar on the stamp's torus. -/
theorem released_stamp_measure_pos {J K H m n k : ℕ} (hk : 2 ≤ k) (hm : 0 < m)
    (hn : 0 < n) (hmk : 100 * k ^ 3 ≤ m) (hnk : 100 * k ^ 3 ≤ n)
    (hmn : 7 * (m ^ 2 + n ^ 2) ≤ 3 * k * n ^ 2) (hJ : 640000 * m ^ 3 ≤ J + 1)
    (hK : 640000 * n ^ 3 ≤ K + 1) {θ : ℝ} (hθ0 : 0 ≤ θ)
    (hθ1 : θ ≤ 1250 * (m : ℝ) ^ 2 * (Real.pi / 2 - 1 / (k : ℝ)))
    (e : ((ZMod (J + 1) × Fin 2) × (ZMod (K + 1) × Fin 2)) × (ZMod (K + 1) × Fin 2)
      ≃ Fin (N + 1)) :
    0 < ((echoVolume N).prod (volume : Measure KTorus))
      {z : TriSigma N |
        ∀ t, (1250 * ((m : ℝ) ^ 2 + (n : ℝ) ^ 2) * (Real.pi / 2 + 6 / (k : ℝ)) - θ) ≤ t →
        t ≤ (1250 * ((m : ℝ) ^ 2 + (n : ℝ) ^ 2) * (Real.pi / 2 + 8 / (k : ℝ)) - θ) →
        ∃ c : ℕ, z ∈ compatibleSet (placedStampReadout m k hn hK
            (regionProj (farHalf (J + 1))) e).semantics
              [TickReadout.startFact (1 : Fin 3)
                  (1250 * ((m : ℝ) ^ 2 + (n : ℝ) ^ 2) * (Real.pi / 2 - 1 / (k : ℝ)) - θ) 0,
                TickReadout.startFact (1 : Fin 3)
                  (1250 * ((m : ℝ) ^ 2 + (n : ℝ) ^ 2) * (Real.pi / 2 + 6 / (k : ℝ)) - θ) 1,
                TickReadout.startFact (2 : Fin 3) t c]
          ∧ |(c : ℝ) * (2 * Real.pi)
              - ((k : ℝ) / (250 * ((m : ℝ) ^ 2 + (n : ℝ) ^ 2)))
                * (625 * Real.pi * ((m : ℝ) ^ 2 + (n : ℝ) ^ 2) - θ)|
            ≤ 62 * Real.pi} := by
  obtain ⟨U, hU, hx, hsub⟩ :=
    released_stamp_open_starts (H := H) hk hm hn hmk hnk hmn hJ hK hθ0 hθ1 e
  have := isOpenPosMeasure_stampMeasure N
  exact (hU.measure_pos _ ⟨_, hx⟩).trans_le (measure_mono fun z hz' => hsub z hz')

set_option synthInstance.maxSize 1024 in
/-- ★★★ **The control, from a set of starts of positive measure.** With the event pointer
coupled to nothing: the set of starts from which the detector has counted `0` at
`1250 (m² + n²)(π/2 + 6/k) − θ` and, at every flow time `t` up to it, the stamp has counted
a `c` with `|2π c − R t| ≤ 2π`, as facts of the one run, has positive measure for the
measure of the dynamics. -/
theorem released_stamp_idle_measure_pos {J K H m n k : ℕ} (hk : 2 ≤ k) (hm : 0 < m)
    (hn : 0 < n) (hnk : 100 * k ^ 3 ≤ n)
    (hmn : 7 * (m ^ 2 + n ^ 2) ≤ 3 * k * n ^ 2) (hJ : 640000 * m ^ 3 ≤ J + 1)
    (hK : 640000 * n ^ 3 ≤ K + 1) {θ : ℝ} (hθ0 : 0 ≤ θ)
    (hθ1 : θ ≤ 1250 * (m : ℝ) ^ 2 * (Real.pi / 2 - 1 / (k : ℝ)))
    (e : ((ZMod (J + 1) × Fin 2) × (ZMod (K + 1) × Fin 2)) × (ZMod (K + 1) × Fin 2)
      ≃ Fin (N + 1)) :
    0 < ((echoVolume N).prod (volume : Measure KTorus))
      {z : TriSigma N |
        ∀ t, 0 ≤ t →
        t ≤ (1250 * ((m : ℝ) ^ 2 + (n : ℝ) ^ 2) * (Real.pi / 2 + 6 / (k : ℝ)) - θ) →
        ∃ c : ℕ, z ∈ compatibleSet (placedStampReadout m k hn hK
            (0 : Matrix (ZMod (J + 1) × Fin 2) (ZMod (J + 1) × Fin 2) ℂ) e).semantics
              [TickReadout.startFact (1 : Fin 3)
                  (1250 * ((m : ℝ) ^ 2 + (n : ℝ) ^ 2) * (Real.pi / 2 + 6 / (k : ℝ)) - θ) 0,
                TickReadout.startFact (2 : Fin 3) t c]
          ∧ |(c : ℝ) * (2 * Real.pi)
              - ((k : ℝ) / (250 * ((m : ℝ) ^ 2 + (n : ℝ) ^ 2))) * t|
            ≤ 2 * Real.pi} := by
  obtain ⟨U, hU, hx, hsub⟩ :=
    released_stamp_idle_open_starts (H := H) hk hm hn hnk hmn hJ hK hθ0 hθ1 e
  have := isOpenPosMeasure_stampMeasure N
  exact (hU.measure_pos _ ⟨_, hx⟩).trans_le (measure_mono fun z hz' => hsub z hz')

end Instance

end CSD.RecordLayer

end
