/-
Copyright (c) 2026 Zayn Blore. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zayn Blore
-/
module

public import CsdLean4.RecordLayer.UnifiedReleasedDilation
public import CsdLean4.LF4.QuadCoupledFlow

/-!
# The released return: two counts stopped by one record

**Category:** 7-SigmaLayer (the record layer). BACKLOG #437 (obligation UO-26; links L2 and
L4 of the skeleton, `specs/unified-record-spacetime-plan.md` §9.1 and §9.4, condition R7;
route (γ8m) of the task plans; contract UD-304).

In UD-303 the count of a clock that does not feel its motion and the count of UA-12's device
with momentum satisfy the boost at the device's velocity, but they are counts of two runs on
two arenas, related through the flow time. Here both are **recorded facts of one run**. The
arena has the event carrier, the return carrier and, beside them, two clocks; the detector's
pointer; and two stamps, each driven by one clock's quadrature through the same window of the
detector's moving angle. The detector's record of the arrival stops both.

**The arena.** `((KSigma × T²) × T²) × T²` with the energy
`H(s) + G₁(s) h₁(χ₂) + w(χ₁) K(s) h₃(ψ₂) + w(χ₁) K'(s) h₄(ξ₂)`. It is the step of
`LF4/PointerStep.lean` over the arena with one stamp (UD-292), so the flow is a skew product
over the second stamp's conserved angle `ξ₂` (`twoStampFlow_apply`). Under that angle the
rest moves by the energy with one stamp plus `h₄(ξ₂) w(χ₁) K'`, which is again a step energy
over the first stamp (`stampEnergy_add_smul_secondWindowObs`), so each stamp's pointer is its
start moved by its displacement at every start (`twoStampFlow_fst_snd`, `twoStampFlow_snd`),
and the flow preserves `echoVolume ⊗ vol ⊗ vol` (`stampMeasure_map_add_smul`).

* `triStep_isSymplectic`, `quadStep_isSymplectic`, `secondWindowObs`,
  `contMDiff_secondWindowObs`, ★ `stampEnergy_add_smul_secondWindowObs`,
  `contMDiff_stampEnergy`, `contMDiff_twoStampEnergy`;
* `twoStampFlow`, ★★ `twoStampFlow_apply`, ★★ `twoStampFlow_fst`, `continuous_twoStampFlow`,
  `twoStampFlow_zero`, `twoStampFlow_fst_of_lift_eq_zero`;
* `twoStampFirstShift`, `twoStampSecondShift`, their continuity
  (`continuous_twoStampFirstIntegrand`, `continuous_twoStampSecondIntegrand`,
  `continuous_twoStampFirstShift`, `continuous_twoStampSecondShift`),
  ★ `twoStampFlow_snd`, ★ `twoStampFlow_fst_snd`,
  ★★ `twoStampFirstShift_of_lift_eq_zero`, ★★ `twoStampSecondShift_of_lift_eq_zero` — **on
  the fibres where both stamps' profiles vanish, each stamp's displacement is the one it
  has as the only stamp**;
* `abs_twoStampFirstShift_sub_le`, `abs_twoStampSecondShift_sub_le`;
* `stampMeasure_map_add_smul`, `twoStampDynamics`, `twoStampPointer`,
  `continuous_twoStampPointer`, `twoStampReadout`, `isOpenPosMeasure_twoStampMeasure` — the
  arena as a dynamics with a tick readout of four pointers;
* `continuous_twoStampDetectorAngle`, `isOpen_twoStampDetectorTube`, `twoStampArrivalStarts`,
  `twoStampFirstReadingStarts`, `twoStampSecondReadingStarts` and their openness
  (`isOpen_twoStampArrivalStarts`, `isOpen_twoStampFirstReadingStarts`,
  `isOpen_twoStampSecondReadingStarts`, `mem_twoStampFirstReadingStarts_self`,
  `mem_twoStampSecondReadingStarts_self`, `mem_twoStampArrivalStarts_of_lift_eq_zero`);
* ★ `twoStampArrivalStarts_counts`, `abs_stoppedCount_sub_le`, ★★ `twoStamp_first_count`,
  ★★ `twoStamp_second_count`, ★★★ `twoStamp_arrival_facts`,
  ★★★ `twoStamp_open_starts_of_prepared` — **the arrival's record stops two counts**: four
  recorded facts of one run from every start of an open set of the whole arena;
* ★ `gatedSine_swing_of_detector` — the gated sine before and after the detector displays.

**The instance.** The arena of UD-295 with a clock of any index `C`, any Hermitian energy
`Hc`, any ray `qc`, and two observables `Y₁`, `Y₂` with `Yᴴ Y = 1` that read sines along the
clock's free run.

* `besideClockObs`, ★ `abs_arenaObs_besideClockObs_le_one`,
  ★ `arenaObs_besideClockObs_anyRun`;
* `clockBaseStart`, `clockTriStart`, `twoStampStart`, `twoClockReadout`;
* `released_twoStamps_open_starts_aux`, ★★★ `released_twoStamps_open_starts` — an open set
  of starts around the prepared one from which the detector has counted `0` then `1` and
  the two stamps have counted `c`, `c'` with `|2π c − R t_a| ≤ 61π`,
  `|2π c' − R' t_a| ≤ 61π`;
* ★ `arenaObs_kronecker_one_composite_run`, ★ `arenaObs_one_kronecker_composite_run`,
  `kronecker_one_conjTranspose_mul_self`, `one_kronecker_conjTranspose_mul_self` — two
  clocks side by side, coupled to nothing, are one clock with two observables;
* ★★★ `released_placedClock_deviceClock_oneRun_boost` — **the placed clock of two levels
  and UA-12's device with one step of momentum, in one run**: the detector's record stops
  both stamps, `c ≥ 5k/8 − 31`, and `2π c'` is within `122π + (Δ/(5a)) 2π c` of the time
  coordinate of the boost by `3/5` of `(2π c, (3/5) 2π c)`; the open set has positive
  measure.

## Honest scope

⚠️ **The arena is UD-295's, not UD-301's.** The detector's region is a fixed arc of the return
carrier's ring and the event is the event carrier's reaching the far half of its ring. The
placed clock sits on a site that nothing reads: there is no meeting at its place. UD-303's
first count was stopped at a meeting place; that arena with two stamps is not built.

⚠️ **The two clocks are coupled to nothing but their stamps.** They do not meet, exchange
nothing, and neither reads the other. The relation between the two counts holds because
both stamps are stopped by one record at one flow time; the flow time is in the proof and
not in the statement.

⚠️ **The velocity is supplied.** `3/5` is the device's momentum term over its energy, a
number of the arena. Only the two counts are read (UO-28). The device is in one momentum
mode, so it has no place; the second entry of the boosted pair is where a body with that
velocity would be.

⚠️ **One relation, not a chart**: the time component of one boost at one velocity. No radar,
no located event, no second event (UO-27, UO-30). No reciprocity: nothing is read in a frame
moving with the device.

⚠️ **The errors**: sixty-one ticks (`122π`) and the level splitting over the energy,
`Δ/(5a)`, times the count. No limit is taken.

⚠️ **The run off the fibres where the stamps' profiles vanish is not described.** The open
set comes from continuity of the flow in its start, as in UD-293: no size, no bound in the
profiles.

⚠️ **Positive measure is for `echoVolume ⊗ vol ⊗ vol`**, the symplectic volume of the arena
with the detector times Haar on the two stamps' tori. That it is a multiple of
`μ_FS ⊗ vol ⊗ vol ⊗ vol ⊗ vol` is not proved.

⚠️ **Everything else as UD-295 and UD-302**: the counts are held on a short window, fixed
late, the stamp reads the device's quadrature `1 ⊗ Y` (the note under UA-12), flow times, the
speeds and `c = 1` are supplied.

No new assumption beyond the notes recorded in the plan under UA-12: each stamp's
term is UA-20's over an added pointer (UA-15 (a) (b)); the clocks beside the carrier are
UA-17 (c). Two stamps reading one detector's record, and two clocks in one arena, are
recorded there for the author to confirm or strike.

References: `specs/BACKLOG.md` #437; `specs/unified-record-spacetime-plan.md` (UA-12, UA-15,
UA-17, UA-18, UA-20, UA-22, UO-26, UO-28, UD-292, UD-293, UD-295, UD-302, UD-303, UD-304;
§9.1, §9.4, R7); `specs/unified-records-spacetime-task-plans.md` (§9, route (γ8m));
`LF4/PointerStep.lean` (`hamiltonianFlow_stepEnergy`, `hamiltonianFlow_congr`,
`map_hamiltonianFlow_stepEnergy`); `LF4/QuadCoupledFlow.lean` (`QuadSigma`);
`LF4/EchoLiouville.lean` (`echoVolume_map_hamiltonianFlow`);
`RecordLayer/UnifiedReleasedStamp.lean` (`stampFlow`, `stampShift`, `stampArrivalStarts`,
`stamp_arrival_reading`, `exists_mem_stampArrivalStarts`);
`RecordLayer/UnifiedGatedReading.lean` (`gated_pointer_count`);
`RecordLayer/UnifiedReleasedMovingClock.lean` (`released_anyClock_open_starts`,
`stampShift_released_scaledSine`, `deviceModeRay`, `arenaObs_quadrature_deviceModeRay_run`);
`RecordLayer/UnifiedReleasedDilation.lean` (`abs_phase_sub_dilated_le`,
`lorentzBoost_three_fifths`, `deviceExample_range`, `released_meeting_deviceClock_boost`);
`RecordLayer/UnifiedCoincidenceFlow.lean` (`arenaKick_idxFreeU_composite`);
`RecordLayer/GalileanTransformation.lean` (`lorentzBoost`); `specs/future-work.md`.
-/

@[expose] public section

noncomputable section

open CSD.CV CSD.LF4 CSD.SigmaLayer Projectivization Matrix.UnitaryGroup MeasureTheory
open NormedSpace Set
open scoped Manifold ContDiff Matrix Matrix.Norms.L2Operator LinearAlgebra.Projectivization
open scoped Topology Kronecker

namespace CSD.RecordLayer

/-! ### The arena with the detector and two stamps that read it -/

section TwoStamp

variable {N : ℕ} {h₁ h₃ h₄ w : ℝ → ℝ} {H G₁ K K' : KSigma (N + 1) → ℝ}

/-- The arena with two added pointers is symplectic. -/
theorem triStep_isSymplectic (N : ℕ) : (stepForm (stepForm (arenaForm N))).IsSymplectic :=
  stepForm_isSymplectic (stepForm_isSymplectic (arenaForm_isSymplectic N))

/-- The arena with three added pointers is symplectic. -/
theorem quadStep_isSymplectic (N : ℕ) :
    (stepForm (stepForm (stepForm (arenaForm N)))).IsSymplectic :=
  stepForm_isSymplectic (triStep_isSymplectic N)

/-- **The second stamp's observable**, on the arena with the detector and the first stamp: the
same window of the detector's moving angle times another observable of the arena. -/
def secondWindowObs (K' : KSigma (N + 1) → ℝ) (hw : Function.Periodic w 1) (z : TriSigma N) :
    ℝ :=
  windowObs K' hw z.1

theorem contMDiff_secondWindowObs (hK' : ContMDiff 𝓘(ℝ, ArenaModel N) 𝓘(ℝ, ℝ) ∞ K')
    (hw : Function.Periodic w 1) (hcw : ContDiff ℝ ∞ w) :
    ContMDiff 𝓘(ℝ, TriModel N) 𝓘(ℝ, ℝ) ∞ (secondWindowObs K' hw) :=
  (contMDiff_windowObs hK' hw hcw).comp
    (Prod.contMDiff_fst_self (E := EchoModel N) (F := ℝ × ℝ) (M := EchoSigma N) (N := KTorus))

/-- **Adding `c` times the second stamp's observable to the energy with one stamp is adding
`c w(χ₁) K'` to the energy under the first stamp.** -/
theorem stampEnergy_add_smul_secondWindowObs (hh₁ : Function.Periodic h₁ 1)
    (hh₃ : Function.Periodic h₃ 1) (hw : Function.Periodic w 1) (c : ℝ) :
    stepEnergy (stepEnergy H G₁ hh₁) (windowObs K hw) hh₃ + c • secondWindowObs K' hw
      = stepEnergy (stepEnergy H G₁ hh₁ + c • windowObs K' hw) (windowObs K hw) hh₃ := by
  funext z
  simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, stepEnergy, secondWindowObs]
  ring

variable (hH : ContMDiff 𝓘(ℝ, ArenaModel N) 𝓘(ℝ, ℝ) ∞ H)
  (hG₁ : ContMDiff 𝓘(ℝ, ArenaModel N) 𝓘(ℝ, ℝ) ∞ G₁)
  (hK : ContMDiff 𝓘(ℝ, ArenaModel N) 𝓘(ℝ, ℝ) ∞ K)
  (hK' : ContMDiff 𝓘(ℝ, ArenaModel N) 𝓘(ℝ, ℝ) ∞ K')
  (hh₁ : Function.Periodic h₁ 1) (hch₁ : ContDiff ℝ ∞ h₁)
  (hh₃ : Function.Periodic h₃ 1) (hch₃ : ContDiff ℝ ∞ h₃)
  (hh₄ : Function.Periodic h₄ 1) (hch₄ : ContDiff ℝ ∞ h₄)
  (hw : Function.Periodic w 1) (hcw : ContDiff ℝ ∞ w)

include hH hG₁ hK hch₁ hch₃ hcw in
/-- The energy with the detector and one stamp is smooth. -/
theorem contMDiff_stampEnergy :
    ContMDiff 𝓘(ℝ, TriModel N) 𝓘(ℝ, ℝ) ∞
      (stepEnergy (stepEnergy H G₁ hh₁) (windowObs K hw) hh₃) :=
  contMDiff_stepEnergy (contMDiff_stepEnergy hH hG₁ hh₁ hch₁) (contMDiff_windowObs hK hw hcw)
    hh₃ hch₃

include hH hG₁ hK hK' hch₁ hch₃ hch₄ hcw in
/-- The energy with the detector and two stamps is smooth. -/
theorem contMDiff_twoStampEnergy :
    ContMDiff 𝓘(ℝ, QuadModel N) 𝓘(ℝ, ℝ) ∞
      (stepEnergy (stepEnergy (stepEnergy H G₁ hh₁) (windowObs K hw) hh₃)
        (secondWindowObs K' hw) hh₄) :=
  contMDiff_stepEnergy (contMDiff_stampEnergy hH hG₁ hK hh₁ hch₁ hh₃ hch₃ hw hcw)
    (contMDiff_secondWindowObs hK' hw hcw) hh₄ hch₄

/-- **The flow with the detector and two stamps**: the Hamiltonian flow on
`((KSigma × T²) × T²) × T²` of
`H(s) + G₁(s) h₁(χ₂) + w(χ₁) K(s) h₃(ψ₂) + w(χ₁) K'(s) h₄(ξ₂)`. -/
def twoStampFlow (t : ℝ) : QuadSigma N → QuadSigma N :=
  (quadStep_isSymplectic N).hamiltonianFlow
    (contMDiff_twoStampEnergy hH hG₁ hK hK' hh₁ hch₁ hh₃ hch₃ hh₄ hch₄ hw hcw) t

/-- ★★ **The flow is a skew product over the second stamp's conserved angle.** With `ξ₂`
held, the arena, the detector and the first stamp move by the Hamiltonian flow of the energy
with one stamp plus `h₄(ξ₂) w(χ₁) K'`; the second stamp's moving angle advances by `h₄'(ξ₂)`
times the accumulated `w(χ₁) K'`. -/
theorem twoStampFlow_apply (t : ℝ) (y : TriSigma N) (ξ : KTorus) :
    twoStampFlow hH hG₁ hK hK' hh₁ hch₁ hh₃ hch₃ hh₄ hch₄ hw hcw t (y, ξ)
      = ((triStep_isSymplectic N).hamiltonianFlow
            (contMDiff_add_const_smul (contMDiff_stampEnergy hH hG₁ hK hh₁ hch₁ hh₃ hch₃ hw hcw)
              (contMDiff_secondWindowObs hK' hw hcw) (hh₄.lift ξ.2)) t y,
          (ξ.1 + ((hh₄.deriv_periodic.lift ξ.2 * ∫ u in (0 : ℝ)..t,
              secondWindowObs K' hw ((triStep_isSymplectic N).hamiltonianFlow
                (contMDiff_add_const_smul (contMDiff_stampEnergy hH hG₁ hK hh₁ hch₁ hh₃ hch₃ hw hcw)
                  (contMDiff_secondWindowObs hK' hw hcw) (hh₄.lift ξ.2)) u y) : ℝ) :
            AddCircle (1 : ℝ)), ξ.2)) :=
  hamiltonianFlow_stepEnergy (triStep_isSymplectic N)
    (contMDiff_stampEnergy hH hG₁ hK hh₁ hch₁ hh₃ hch₃ hw hcw)
    (contMDiff_secondWindowObs hK' hw hcw) hh₄ hch₄ t y ξ

/-- ★★ **Under both stamps' conserved angles** the arena with the detector moves by the
Hamiltonian flow of `H + G₁ h₁(χ₂) + h₄(ξ₂) w(χ₁) K' + h₃(ψ₂) w(χ₁) K`, and the first stamp's
moving angle advances by `h₃'(ψ₂)` times the accumulated `w(χ₁) K`. -/
theorem twoStampFlow_fst (t : ℝ) (x : EchoSigma N) (ψ ξ : KTorus) :
    (twoStampFlow hH hG₁ hK hK' hh₁ hch₁ hh₃ hch₃ hh₄ hch₄ hw hcw t ((x, ψ), ξ)).1
      = ((stepForm_isSymplectic (arenaForm_isSymplectic N)).hamiltonianFlow
          (contMDiff_add_const_smul
            (contMDiff_add_const_smul (contMDiff_stepEnergy hH hG₁ hh₁ hch₁)
              (contMDiff_windowObs hK' hw hcw) (hh₄.lift ξ.2))
            (contMDiff_windowObs hK hw hcw) (hh₃.lift ψ.2)) t x,
        (ψ.1 + ((hh₃.deriv_periodic.lift ψ.2 * ∫ u in (0 : ℝ)..t,
            windowObs K hw ((stepForm_isSymplectic (arenaForm_isSymplectic N)).hamiltonianFlow
              (contMDiff_add_const_smul
                (contMDiff_add_const_smul (contMDiff_stepEnergy hH hG₁ hh₁ hch₁)
                  (contMDiff_windowObs hK' hw hcw) (hh₄.lift ξ.2))
                (contMDiff_windowObs hK hw hcw) (hh₃.lift ψ.2)) u x) : ℝ) :
          AddCircle (1 : ℝ)), ψ.2)) := by
  rw [twoStampFlow_apply]
  exact (congrFun (congrFun (hamiltonianFlow_congr (triStep_isSymplectic N)
    (stampEnergy_add_smul_secondWindowObs hh₁ hh₃ hw (hh₄.lift ξ.2))
    (contMDiff_add_const_smul (contMDiff_stampEnergy hH hG₁ hK hh₁ hch₁ hh₃ hch₃ hw hcw)
      (contMDiff_secondWindowObs hK' hw hcw) (hh₄.lift ξ.2))
    (contMDiff_stepEnergy (contMDiff_add_const_smul (contMDiff_stepEnergy hH hG₁ hh₁ hch₁)
      (contMDiff_windowObs hK' hw hcw) (hh₄.lift ξ.2)) (contMDiff_windowObs hK hw hcw) hh₃ hch₃)) t)
        (x, ψ)).trans
    (hamiltonianFlow_stepEnergy (stepForm_isSymplectic (arenaForm_isSymplectic N))
      (contMDiff_add_const_smul (contMDiff_stepEnergy hH hG₁ hh₁ hch₁)
        (contMDiff_windowObs hK' hw hcw) (hh₄.lift ξ.2))
      (contMDiff_windowObs hK hw hcw) hh₃ hch₃ t x ψ)

/-- The flow is continuous in time and start. -/
theorem continuous_twoStampFlow :
    Continuous fun p : ℝ × QuadSigma N =>
      twoStampFlow hH hG₁ hK hK' hh₁ hch₁ hh₃ hch₃ hh₄ hch₄ hw hcw p.1 p.2 :=
  continuous_integralFlow ((quadStep_isSymplectic N).contMDiff_hamiltonianVectorField_tangent
    (contMDiff_twoStampEnergy hH hG₁ hK hK' hh₁ hch₁ hh₃ hch₃ hh₄ hch₄ hw hcw))

/-- The run starts at its start. -/
theorem twoStampFlow_zero (z : QuadSigma N) :
    twoStampFlow hH hG₁ hK hK' hh₁ hch₁ hh₃ hch₃ hh₄ hch₄ hw hcw 0 z = z :=
  integralFlow_zero ((quadStep_isSymplectic N).contMDiff_hamiltonianVectorField_tangent
    (contMDiff_twoStampEnergy hH hG₁ hK hK' hh₁ hch₁ hh₃ hch₃ hh₄ hch₄ hw hcw)) z

/-- **On a fibre where the second stamp's profile vanishes** the arena, the detector and the
first stamp move by the flow with one stamp. -/
theorem twoStampFlow_fst_of_lift_eq_zero (y : TriSigma N) {ξ : KTorus}
    (h0 : hh₄.lift ξ.2 = 0) (u : ℝ) :
    (twoStampFlow hH hG₁ hK hK' hh₁ hch₁ hh₃ hch₃ hh₄ hch₄ hw hcw u (y, ξ)).1
      = stampFlow hH hG₁ hK hh₁ hch₁ hh₃ hch₃ hw hcw u y := by
  rw [twoStampFlow_apply]
  exact congrFun (congrFun (hamiltonianFlow_congr (triStep_isSymplectic N)
    (by rw [h0, zero_smul, add_zero])
    (contMDiff_add_const_smul (contMDiff_stampEnergy hH hG₁ hK hh₁ hch₁ hh₃ hch₃ hw hcw)
      (contMDiff_secondWindowObs hK' hw hcw) (hh₄.lift ξ.2))
    (contMDiff_stampEnergy hH hG₁ hK hh₁ hch₁ hh₃ hch₃ hw hcw)) u) y

/-- **The first stamp's displacement** from the start `z` at the flow time `t`. -/
def twoStampFirstShift (z : QuadSigma N) (t : ℝ) : ℝ :=
  hh₃.deriv_periodic.lift z.1.2.2 * ∫ u in (0 : ℝ)..t,
    windowObs K hw (twoStampFlow hH hG₁ hK hK' hh₁ hch₁ hh₃ hch₃ hh₄ hch₄ hw hcw u z).1.1

/-- **The second stamp's displacement** from the start `z` at the flow time `t`. -/
def twoStampSecondShift (z : QuadSigma N) (t : ℝ) : ℝ :=
  hh₄.deriv_periodic.lift z.2.2 * ∫ u in (0 : ℝ)..t,
    secondWindowObs K' hw (twoStampFlow hH hG₁ hK hK' hh₁ hch₁ hh₃ hch₃ hh₄ hch₄ hw hcw u z).1

/-- The first stamp's observable along the run is continuous in start and time. -/
theorem continuous_twoStampFirstIntegrand :
    Continuous (Function.uncurry fun (z : QuadSigma N) (u : ℝ) =>
      windowObs K hw (twoStampFlow hH hG₁ hK hK' hh₁ hch₁ hh₃ hch₃ hh₄ hch₄ hw hcw u z).1.1) :=
  (contMDiff_windowObs hK hw hcw).continuous.comp (continuous_fst.comp (continuous_fst.comp
    ((continuous_twoStampFlow hH hG₁ hK hK' hh₁ hch₁ hh₃ hch₃ hh₄ hch₄ hw hcw).comp
      (continuous_snd.prodMk continuous_fst))))

/-- The second stamp's observable along the run is continuous in start and time. -/
theorem continuous_twoStampSecondIntegrand :
    Continuous (Function.uncurry fun (z : QuadSigma N) (u : ℝ) =>
      secondWindowObs K' hw (twoStampFlow hH hG₁ hK hK' hh₁ hch₁ hh₃ hch₃ hh₄ hch₄ hw hcw u z).1) :=
  (contMDiff_secondWindowObs hK' hw hcw).continuous.comp (continuous_fst.comp
    ((continuous_twoStampFlow hH hG₁ hK hK' hh₁ hch₁ hh₃ hch₃ hh₄ hch₄ hw hcw).comp
      (continuous_snd.prodMk continuous_fst)))

/-- ★ **The first stamp's displacement is continuous in the start and the flow time.** -/
theorem continuous_twoStampFirstShift :
    Continuous fun p : QuadSigma N × ℝ =>
      twoStampFirstShift hH hG₁ hK hK' hh₁ hch₁ hh₃ hch₃ hh₄ hch₄ hw hcw p.1 p.2 :=
  ((continuous_periodicLift _ (hch₃.continuous_deriv (by simp))).comp
      (continuous_snd.comp (continuous_snd.comp (continuous_fst.comp continuous_fst)))).mul
    (intervalIntegral.continuous_parametric_primitive_of_continuous (μ := volume)
      (continuous_twoStampFirstIntegrand hH hG₁ hK hK' hh₁ hch₁ hh₃ hch₃ hh₄ hch₄ hw hcw))

/-- ★ **The second stamp's displacement is continuous in the start and the flow time.** -/
theorem continuous_twoStampSecondShift :
    Continuous fun p : QuadSigma N × ℝ =>
      twoStampSecondShift hH hG₁ hK hK' hh₁ hch₁ hh₃ hch₃ hh₄ hch₄ hw hcw p.1 p.2 :=
  ((continuous_periodicLift _ (hch₄.continuous_deriv (by simp))).comp
      (continuous_snd.comp (continuous_snd.comp continuous_fst))).mul
    (intervalIntegral.continuous_parametric_primitive_of_continuous (μ := volume)
      (continuous_twoStampSecondIntegrand hH hG₁ hK hK' hh₁ hch₁ hh₃ hch₃ hh₄ hch₄ hw hcw))

/-- ★ **The second stamp at the flow time `t`** is its start moved by its displacement, from
every start. -/
theorem twoStampFlow_snd (z : QuadSigma N) (t : ℝ) :
    (twoStampFlow hH hG₁ hK hK' hh₁ hch₁ hh₃ hch₃ hh₄ hch₄ hw hcw t z).2
      = pshift (twoStampSecondShift hH hG₁ hK hK' hh₁ hch₁ hh₃ hch₃ hh₄ hch₄ hw hcw z t) z.2 := by
  obtain ⟨y, ξ⟩ := z
  have hb : ∀ u : ℝ, (twoStampFlow hH hG₁ hK hK' hh₁ hch₁ hh₃ hch₃ hh₄ hch₄ hw hcw u (y, ξ)).1
      = (triStep_isSymplectic N).hamiltonianFlow
        (contMDiff_add_const_smul (contMDiff_stampEnergy hH hG₁ hK hh₁ hch₁ hh₃ hch₃ hw hcw)
          (contMDiff_secondWindowObs hK' hw hcw) (hh₄.lift ξ.2)) u y := fun u => by
    rw [twoStampFlow_apply]
  show (twoStampFlow hH hG₁ hK hK' hh₁ hch₁ hh₃ hch₃ hh₄ hch₄ hw hcw t (y, ξ)).2
    = (ξ.1 + ((twoStampSecondShift hH hG₁ hK hK' hh₁ hch₁ hh₃ hch₃ hh₄ hch₄ hw hcw (y, ξ) t : ℝ) :
        AddCircle (1 : ℝ)), ξ.2)
  unfold twoStampSecondShift
  simp only [hb]
  rw [twoStampFlow_apply]

/-- ★ **The first stamp at the flow time `t`** is its start moved by its displacement, from
every start: the second stamp does not change the form of its motion. -/
theorem twoStampFlow_fst_snd (z : QuadSigma N) (t : ℝ) :
    (twoStampFlow hH hG₁ hK hK' hh₁ hch₁ hh₃ hch₃ hh₄ hch₄ hw hcw t z).1.2
      = pshift (twoStampFirstShift hH hG₁ hK hK' hh₁ hch₁ hh₃ hch₃ hh₄ hch₄ hw hcw z t) z.1.2 := by
  obtain ⟨⟨x, ψ⟩, ξ⟩ := z
  have hb : ∀ u : ℝ,
      (twoStampFlow hH hG₁ hK hK' hh₁ hch₁ hh₃ hch₃ hh₄ hch₄ hw hcw u ((x, ψ), ξ)).1.1
      = (stepForm_isSymplectic (arenaForm_isSymplectic N)).hamiltonianFlow
        (contMDiff_add_const_smul
          (contMDiff_add_const_smul (contMDiff_stepEnergy hH hG₁ hh₁ hch₁)
            (contMDiff_windowObs hK' hw hcw) (hh₄.lift ξ.2))
          (contMDiff_windowObs hK hw hcw) (hh₃.lift ψ.2)) u x := fun u => by
    rw [twoStampFlow_fst]
  show (twoStampFlow hH hG₁ hK hK' hh₁ hch₁ hh₃ hch₃ hh₄ hch₄ hw hcw t ((x, ψ), ξ)).1.2
    = (ψ.1 + ((twoStampFirstShift hH hG₁ hK hK' hh₁ hch₁ hh₃ hch₃ hh₄ hch₄ hw hcw
        ((x, ψ), ξ) t : ℝ) : AddCircle (1 : ℝ)), ψ.2)
  unfold twoStampFirstShift
  simp only [hb]
  rw [twoStampFlow_fst]

/-- ★★ **On a fibre where the second stamp's profile vanishes, the first stamp's
displacement is the one it has alone.** -/
theorem twoStampFirstShift_of_lift_eq_zero (y : TriSigma N) {ξ : KTorus}
    (h0 : hh₄.lift ξ.2 = 0) (t : ℝ) :
    twoStampFirstShift hH hG₁ hK hK' hh₁ hch₁ hh₃ hch₃ hh₄ hch₄ hw hcw (y, ξ) t
      = stampShift hH hG₁ hK hh₁ hch₁ hh₃ hch₃ hw hcw y t := by
  unfold twoStampFirstShift stampShift
  refine congrArg (fun r : ℝ => hh₃.deriv_periodic.lift y.2.2 * r)
    (intervalIntegral.integral_congr fun u _ => ?_)
  show windowObs K hw
    (twoStampFlow hH hG₁ hK hK' hh₁ hch₁ hh₃ hch₃ hh₄ hch₄ hw hcw u (y, ξ)).1.1 = _
  rw [twoStampFlow_fst_of_lift_eq_zero hH hG₁ hK hK' hh₁ hch₁ hh₃ hch₃ hh₄ hch₄ hw hcw y h0 u]

/-- ★★ **On the fibres where both stamps' profiles vanish, the second stamp's displacement
is the one it has as the only stamp**: the first stamp does not move the arena or the
detector there. -/
theorem twoStampSecondShift_of_lift_eq_zero (x : EchoSigma N) {ψ ξ : KTorus}
    (h3 : hh₃.lift ψ.2 = 0) (h4 : hh₄.lift ξ.2 = 0) (t : ℝ) :
    twoStampSecondShift hH hG₁ hK hK' hh₁ hch₁ hh₃ hch₃ hh₄ hch₄ hw hcw ((x, ψ), ξ) t
      = stampShift hH hG₁ hK' hh₁ hch₁ hh₄ hch₄ hw hcw (x, ξ) t := by
  unfold twoStampSecondShift stampShift
  refine congrArg (fun r : ℝ => hh₄.deriv_periodic.lift ξ.2 * r)
    (intervalIntegral.integral_congr fun u _ => ?_)
  show windowObs K' hw
      (twoStampFlow hH hG₁ hK hK' hh₁ hch₁ hh₃ hch₃ hh₄ hch₄ hw hcw u ((x, ψ), ξ)).1.1
    = windowObs K' hw (stampFlow hH hG₁ hK' hh₁ hch₁ hh₄ hch₄ hw hcw u (x, ξ)).1
  rw [twoStampFlow_fst_of_lift_eq_zero hH hG₁ hK hK' hh₁ hch₁ hh₃ hch₃ hh₄ hch₄ hw hcw (x, ψ) h4 u,
    stampFlow_fst_of_lift_eq_zero hH hG₁ hK hh₁ hch₁ hh₃ hch₃ hw hcw x h3 u,
    stampFlow_fst_of_lift_eq_zero hH hG₁ hK' hh₁ hch₁ hh₄ hch₄ hw hcw x h4 u]

/-- **The first stamp's travel at any start.** -/
theorem abs_twoStampFirstShift_sub_le {C : ℝ} (hWb : ∀ y, |windowObs K hw y| ≤ C)
    (z : QuadSigma N) {s t : ℝ} (hst : s ≤ t) :
    |twoStampFirstShift hH hG₁ hK hK' hh₁ hch₁ hh₃ hch₃ hh₄ hch₄ hw hcw z t
        - twoStampFirstShift hH hG₁ hK hK' hh₁ hch₁ hh₃ hch₃ hh₄ hch₄ hw hcw z s|
      ≤ |hh₃.deriv_periodic.lift z.1.2.2| * (C * (t - s)) := by
  have hc : Continuous fun u : ℝ =>
      windowObs K hw (twoStampFlow hH hG₁ hK hK' hh₁ hch₁ hh₃ hch₃ hh₄ hch₄ hw hcw u z).1.1 :=
    (continuous_twoStampFirstIntegrand hH hG₁ hK hK' hh₁ hch₁ hh₃ hch₃ hh₄ hch₄ hw hcw).comp
      (continuous_const.prodMk continuous_id)
  have hsub := intervalIntegral.integral_interval_sub_left (μ := volume)
    (hc.intervalIntegrable 0 t) (hc.intervalIntegrable 0 s)
  have hb : ‖∫ u in s..t,
      windowObs K hw (twoStampFlow hH hG₁ hK hK' hh₁ hch₁ hh₃ hch₃ hh₄ hch₄ hw hcw u z).1.1‖
      ≤ C * |t - s| :=
    intervalIntegral.norm_integral_le_of_norm_le_const fun u _ => by
      rw [Real.norm_eq_abs]
      exact hWb _
  rw [Real.norm_eq_abs, abs_of_nonneg (sub_nonneg.2 hst)] at hb
  unfold twoStampFirstShift
  rw [← mul_sub, hsub, abs_mul]
  exact mul_le_mul_of_nonneg_left hb (abs_nonneg _)

/-- **The second stamp's travel at any start.** -/
theorem abs_twoStampSecondShift_sub_le {C : ℝ} (hWb : ∀ y, |windowObs K' hw y| ≤ C)
    (z : QuadSigma N) {s t : ℝ} (hst : s ≤ t) :
    |twoStampSecondShift hH hG₁ hK hK' hh₁ hch₁ hh₃ hch₃ hh₄ hch₄ hw hcw z t
        - twoStampSecondShift hH hG₁ hK hK' hh₁ hch₁ hh₃ hch₃ hh₄ hch₄ hw hcw z s|
      ≤ |hh₄.deriv_periodic.lift z.2.2| * (C * (t - s)) := by
  have hc : Continuous fun u : ℝ =>
      secondWindowObs K' hw (twoStampFlow hH hG₁ hK hK' hh₁ hch₁ hh₃ hch₃ hh₄ hch₄ hw hcw u z).1 :=
    (continuous_twoStampSecondIntegrand hH hG₁ hK hK' hh₁ hch₁ hh₃ hch₃ hh₄ hch₄ hw hcw).comp
      (continuous_const.prodMk continuous_id)
  have hsub := intervalIntegral.integral_interval_sub_left (μ := volume)
    (hc.intervalIntegrable 0 t) (hc.intervalIntegrable 0 s)
  have hb : ‖∫ u in s..t,
      secondWindowObs K' hw (twoStampFlow hH hG₁ hK hK' hh₁ hch₁ hh₃ hch₃ hh₄ hch₄ hw hcw u z).1‖
      ≤ C * |t - s| :=
    intervalIntegral.norm_integral_le_of_norm_le_const fun u _ => by
      rw [Real.norm_eq_abs]
      exact hWb _
  rw [Real.norm_eq_abs, abs_of_nonneg (sub_nonneg.2 hst)] at hb
  unfold twoStampSecondShift
  rw [← mul_sub, hsub, abs_mul]
  exact mul_le_mul_of_nonneg_left hb (abs_nonneg _)

/-! ### The arena as a dynamics with a tick readout of four pointers -/

set_option synthInstance.maxSize 1024 in
/-- The symplectic volume of the arena with the detector, times Haar on a stamp's torus, is
preserved by the flow with one stamp plus any multiple of the second stamp's observable. -/
theorem stampMeasure_map_add_smul (c t : ℝ) :
    Measure.map ((triStep_isSymplectic N).hamiltonianFlow
        (contMDiff_add_const_smul (contMDiff_stampEnergy hH hG₁ hK hh₁ hch₁ hh₃ hch₃ hw hcw)
          (contMDiff_secondWindowObs hK' hw hcw) c) t)
        ((echoVolume N).prod (volume : Measure KTorus))
      = (echoVolume N).prod (volume : Measure KTorus) := by
  rw [hamiltonianFlow_congr (triStep_isSymplectic N)
    (stampEnergy_add_smul_secondWindowObs hh₁ hh₃ hw c)
    (contMDiff_add_const_smul (contMDiff_stampEnergy hH hG₁ hK hh₁ hch₁ hh₃ hch₃ hw hcw)
      (contMDiff_secondWindowObs hK' hw hcw) c)
    (contMDiff_stepEnergy (contMDiff_add_const_smul (contMDiff_stepEnergy hH hG₁ hh₁ hch₁)
      (contMDiff_windowObs hK' hw hcw) c) (contMDiff_windowObs hK hw hcw) hh₃ hch₃)]
  exact map_hamiltonianFlow_stepEnergy (stepForm_isSymplectic (arenaForm_isSymplectic N))
    (contMDiff_add_const_smul (contMDiff_stepEnergy hH hG₁ hh₁ hch₁)
      (contMDiff_windowObs hK' hw hcw) c) (contMDiff_windowObs hK hw hcw) hh₃ hch₃
    (echoVolume N) t fun _ => echoVolume_map_hamiltonianFlow _ t

set_option synthInstance.maxSize 1024 in
/-- **The arena with the detector and two stamps as a `ConstraintDynamics`**: the flow
`twoStampFlow`, with the measure `echoVolume ⊗ vol ⊗ vol`. -/
def twoStampDynamics : ConstraintDynamics (QuadSigma N) where
  muL := ⟨((echoVolume N).prod (volume : Measure KTorus)).prod (volume : Measure KTorus),
    inferInstance⟩
  flow := twoStampFlow hH hG₁ hK hK' hh₁ hch₁ hh₃ hch₃ hh₄ hch₄ hw hcw
  measurable_flow t := ((quadStep_isSymplectic N).continuous_hamiltonianFlow
    (contMDiff_twoStampEnergy hH hG₁ hK hK' hh₁ hch₁ hh₃ hch₃ hh₄ hch₄ hw hcw) t).measurable
  flow_zero x :=
    integralFlow_zero ((quadStep_isSymplectic N).contMDiff_hamiltonianVectorField_tangent
      (contMDiff_twoStampEnergy hH hG₁ hK hK' hh₁ hch₁ hh₃ hch₃ hh₄ hch₄ hw hcw)) x
  flow_add s t x :=
    integralFlow_add ((quadStep_isSymplectic N).contMDiff_hamiltonianVectorField_tangent
      (contMDiff_twoStampEnergy hH hG₁ hK hK' hh₁ hch₁ hh₃ hch₃ hh₄ hch₄ hw hcw)) s t x
  flow_preserves t :=
    ⟨((quadStep_isSymplectic N).continuous_hamiltonianFlow
        (contMDiff_twoStampEnergy hH hG₁ hK hK' hh₁ hch₁ hh₃ hch₃ hh₄ hch₄ hw hcw) t).measurable,
      map_hamiltonianFlow_stepEnergy (triStep_isSymplectic N)
        (contMDiff_stampEnergy hH hG₁ hK hh₁ hch₁ hh₃ hch₃ hw hcw)
        (contMDiff_secondWindowObs hK' hw hcw) hh₄ hch₄
        ((echoVolume N).prod (volume : Measure KTorus)) t fun c =>
          stampMeasure_map_add_smul hH hG₁ hK hK' hh₁ hch₁ hh₃ hch₃ hw hcw c t⟩

/-- **The four pointers**: `0` the arena's own, `1` the detector's, `2` the first stamp's,
`3` the second stamp's. -/
def twoStampPointer : Fin 4 → QuadSigma N → KTorus
  | 0, z => z.1.1.1.2
  | 1, z => z.1.1.2
  | 2, z => z.1.2
  | 3, z => z.2

theorem continuous_twoStampPointer : ∀ i : Fin 4, Continuous (twoStampPointer (N := N) i)
  | 0 => continuous_snd.comp (continuous_fst.comp (continuous_fst.comp continuous_fst))
  | 1 => continuous_snd.comp (continuous_fst.comp continuous_fst)
  | 2 => continuous_snd.comp continuous_fst
  | 3 => continuous_snd

set_option synthInstance.maxSize 1024 in
/-- **The tick readout of the four pointers.** Each rests when its first angle is in
`readyArc 2` and displays when it is in `displayArc`. -/
def twoStampReadout :
    TickReadout (twoStampDynamics hH hG₁ hK hK' hh₁ hch₁ hh₃ hch₃ hh₄ hch₄ hw hcw) (Fin 4) where
  rest i := twoStampPointer i ⁻¹' readyArc 2
  disp i := twoStampPointer i ⁻¹' displayArc
  continuous_flow := continuous_twoStampFlow hH hG₁ hK hK' hh₁ hch₁ hh₃ hch₃ hh₄ hch₄ hw hcw
  rest_sigmaClosed i := isSigmaClosed_readyArc.preimage (continuous_twoStampPointer i)
  disp_sigmaClosed i := isSigmaClosed_displayArc.preimage (continuous_twoStampPointer i)
  disjoint _ := readyArc_disjoint_displayArc.preimage _

/-- **The symplectic volume of the arena with the detector, times Haar on the two stamps'
tori, is positive on nonempty open sets.** -/
theorem isOpenPosMeasure_twoStampMeasure (N : ℕ) :
    (((echoVolume N).prod (volume : Measure KTorus)).prod
      (volume : Measure KTorus)).IsOpenPosMeasure := by
  have h1 := isOpenPosMeasure_stampMeasure N
  have h2 : (volume : Measure KTorus).IsOpenPosMeasure := isOpenPosMeasure_volume_prod
  infer_instance

/-! ### The open sets of starts -/

/-- The detector's first angle along the run is continuous in the start and the flow time. -/
theorem continuous_twoStampDetectorAngle :
    Continuous fun p : QuadSigma N × ℝ =>
      (twoStampFlow hH hG₁ hK hK' hh₁ hch₁ hh₃ hch₃ hh₄ hch₄ hw hcw p.2 p.1).1.1.2.1 :=
  continuous_fst.comp (continuous_snd.comp (continuous_fst.comp (continuous_fst.comp
    ((continuous_twoStampFlow hH hG₁ hK hK' hh₁ hch₁ hh₃ hch₃ hh₄ hch₄ hw hcw).comp
      (continuous_snd.prodMk continuous_fst)))))

/-- The starts whose detector angle stays in an open set of the circle over a closed stretch
of flow time form an open set. -/
theorem isOpen_twoStampDetectorTube {V : Set (AddCircle (1 : ℝ))} (hV : IsOpen V) (a b : ℝ) :
    IsOpen {z : QuadSigma N | ∀ t ∈ Icc a b,
      (twoStampFlow hH hG₁ hK hK' hh₁ hch₁ hh₃ hch₃ hh₄ hch₄ hw hcw t z).1.1.2.1 ∈ V} := by
  rw [isOpen_iff_eventually]
  intro z hz
  exact isCompact_Icc.eventually_forall_of_forall_eventually
    (P := fun (y : QuadSigma N) (t : ℝ) =>
      (twoStampFlow hH hG₁ hK hK' hh₁ hch₁ hh₃ hch₃ hh₄ hch₄ hw hcw t y).1.1.2.1 ∈ V)
    fun t ht => (hV.preimage
      (continuous_twoStampDetectorAngle hH hG₁ hK hK' hh₁ hch₁ hh₃ hch₃ hh₄ hch₄ hw hcw)).mem_nhds
        (hz t ht)

/-- **The arrival starts for the flow times `τ`, `b`, `t`**: the detector's angle starts in
the open arc `(0, 1/6)`, stays in `(0, 1/3)` up to `τ`, stays in `(1/6, 1)` from `τ` to `t`,
and is in `(1/3, 5/6)` at `b`. No fibre is fixed. -/
def twoStampArrivalStarts (τ b t : ℝ) : Set (QuadSigma N) :=
  {z | z.1.1.2.1 ∈ ((↑) : ℝ → AddCircle (1 : ℝ)) '' Ioo (0 : ℝ) (1 / 6)
    ∧ (∀ u ∈ Icc (0 : ℝ) τ,
        (twoStampFlow hH hG₁ hK hK' hh₁ hch₁ hh₃ hch₃ hh₄ hch₄ hw hcw u z).1.1.2.1
          ∈ ((↑) : ℝ → AddCircle (1 : ℝ)) '' Ioo (0 : ℝ) (1 / 3))
    ∧ (∀ u ∈ Icc τ t,
        (twoStampFlow hH hG₁ hK hK' hh₁ hch₁ hh₃ hch₃ hh₄ hch₄ hw hcw u z).1.1.2.1
          ∈ ((↑) : ℝ → AddCircle (1 : ℝ)) '' Ioo (1 / 6 : ℝ) 1)
    ∧ (twoStampFlow hH hG₁ hK hK' hh₁ hch₁ hh₃ hch₃ hh₄ hch₄ hw hcw b z).1.1.2.1
        ∈ ((↑) : ℝ → AddCircle (1 : ℝ)) '' Ioo (1 / 3 : ℝ) (5 / 6)}

/-- **The first stamp's reading starts around `z₀`**: its displacement within `η` of that of
`z₀` at every flow time of `[0, T]`, its rate below `v`, and its angle in the open arc
`(a − ζ, a + ζ)`. -/
def twoStampFirstReadingStarts (z₀ : QuadSigma N) (T η v a ζ : ℝ) : Set (QuadSigma N) :=
  {z | (∀ t ∈ Icc (0 : ℝ) T,
      |twoStampFirstShift hH hG₁ hK hK' hh₁ hch₁ hh₃ hch₃ hh₄ hch₄ hw hcw z t
        - twoStampFirstShift hH hG₁ hK hK' hh₁ hch₁ hh₃ hch₃ hh₄ hch₄ hw hcw z₀ t| < η)
    ∧ 2 * |hh₃.deriv_periodic.lift z.1.2.2| < v
    ∧ z.1.2.1 ∈ ((↑) : ℝ → AddCircle (1 : ℝ)) '' Ioo (a - ζ) (a + ζ)}

/-- **The second stamp's reading starts around `z₀`.** -/
def twoStampSecondReadingStarts (z₀ : QuadSigma N) (T η v a ζ : ℝ) : Set (QuadSigma N) :=
  {z | (∀ t ∈ Icc (0 : ℝ) T,
      |twoStampSecondShift hH hG₁ hK hK' hh₁ hch₁ hh₃ hch₃ hh₄ hch₄ hw hcw z t
        - twoStampSecondShift hH hG₁ hK hK' hh₁ hch₁ hh₃ hch₃ hh₄ hch₄ hw hcw z₀ t| < η)
    ∧ 2 * |hh₄.deriv_periodic.lift z.2.2| < v
    ∧ z.2.1 ∈ ((↑) : ℝ → AddCircle (1 : ℝ)) '' Ioo (a - ζ) (a + ζ)}

theorem isOpen_twoStampArrivalStarts (τ b t : ℝ) :
    IsOpen (twoStampArrivalStarts hH hG₁ hK hK' hh₁ hch₁ hh₃ hch₃ hh₄ hch₄ hw hcw τ b t) := by
  have hc := continuous_twoStampDetectorAngle hH hG₁ hK hK' hh₁ hch₁ hh₃ hch₃ hh₄ hch₄ hw hcw
  have ho : ∀ lo hi : ℝ, IsOpen (((↑) : ℝ → AddCircle (1 : ℝ)) '' Ioo lo hi) := fun lo hi =>
    QuotientAddGroup.isOpenMap_coe _ isOpen_Ioo
  exact (((ho 0 (1 / 6)).preimage (continuous_fst.comp (continuous_snd.comp
      (continuous_fst.comp continuous_fst)))).inter
    ((isOpen_twoStampDetectorTube hH hG₁ hK hK' hh₁ hch₁ hh₃ hch₃ hh₄ hch₄ hw hcw
        (ho 0 (1 / 3)) 0 τ).inter
      ((isOpen_twoStampDetectorTube hH hG₁ hK hK' hh₁ hch₁ hh₃ hch₃ hh₄ hch₄ hw hcw
          (ho (1 / 6) 1) τ t).inter
        ((ho (1 / 3) (5 / 6)).preimage (hc.comp (continuous_id.prodMk continuous_const))))))

theorem isOpen_twoStampFirstReadingStarts (z₀ : QuadSigma N) (T η v a ζ : ℝ) :
    IsOpen (twoStampFirstReadingStarts hH hG₁ hK hK' hh₁ hch₁ hh₃ hch₃ hh₄ hch₄ hw hcw
      z₀ T η v a ζ) := by
  have hl : Continuous fun z : QuadSigma N => 2 * |hh₃.deriv_periodic.lift z.1.2.2| :=
    continuous_const.mul ((continuous_periodicLift _ (hch₃.continuous_deriv (by simp))).comp
      (continuous_snd.comp (continuous_snd.comp continuous_fst))).abs
  have hc : Continuous fun p : QuadSigma N × ℝ =>
      |twoStampFirstShift hH hG₁ hK hK' hh₁ hch₁ hh₃ hch₃ hh₄ hch₄ hw hcw p.1 p.2
        - twoStampFirstShift hH hG₁ hK hK' hh₁ hch₁ hh₃ hch₃ hh₄ hch₄ hw hcw z₀ p.2| :=
    ((continuous_twoStampFirstShift hH hG₁ hK hK' hh₁ hch₁ hh₃ hch₃ hh₄ hch₄ hw hcw).sub
      ((continuous_twoStampFirstShift hH hG₁ hK hK' hh₁ hch₁ hh₃ hch₃ hh₄ hch₄ hw hcw).comp
        (continuous_const.prodMk continuous_snd))).abs
  have htube : IsOpen {z : QuadSigma N | ∀ t ∈ Icc (0 : ℝ) T,
      |twoStampFirstShift hH hG₁ hK hK' hh₁ hch₁ hh₃ hch₃ hh₄ hch₄ hw hcw z t
        - twoStampFirstShift hH hG₁ hK hK' hh₁ hch₁ hh₃ hch₃ hh₄ hch₄ hw hcw z₀ t| < η} := by
    rw [isOpen_iff_eventually]
    intro z hz
    exact isCompact_Icc.eventually_forall_of_forall_eventually
      (P := fun (y : QuadSigma N) (t : ℝ) =>
        |twoStampFirstShift hH hG₁ hK hK' hh₁ hch₁ hh₃ hch₃ hh₄ hch₄ hw hcw y t
          - twoStampFirstShift hH hG₁ hK hK' hh₁ hch₁ hh₃ hch₃ hh₄ hch₄ hw hcw z₀ t| < η)
      fun t ht => (isOpen_lt hc continuous_const).mem_nhds (hz t ht)
  exact htube.and ((isOpen_lt hl continuous_const).and
    ((QuotientAddGroup.isOpenMap_coe _ isOpen_Ioo).preimage
      (continuous_fst.comp (continuous_snd.comp continuous_fst))))

theorem isOpen_twoStampSecondReadingStarts (z₀ : QuadSigma N) (T η v a ζ : ℝ) :
    IsOpen (twoStampSecondReadingStarts hH hG₁ hK hK' hh₁ hch₁ hh₃ hch₃ hh₄ hch₄ hw hcw
      z₀ T η v a ζ) := by
  have hl : Continuous fun z : QuadSigma N => 2 * |hh₄.deriv_periodic.lift z.2.2| :=
    continuous_const.mul ((continuous_periodicLift _ (hch₄.continuous_deriv (by simp))).comp
      (continuous_snd.comp continuous_snd)).abs
  have hc : Continuous fun p : QuadSigma N × ℝ =>
      |twoStampSecondShift hH hG₁ hK hK' hh₁ hch₁ hh₃ hch₃ hh₄ hch₄ hw hcw p.1 p.2
        - twoStampSecondShift hH hG₁ hK hK' hh₁ hch₁ hh₃ hch₃ hh₄ hch₄ hw hcw z₀ p.2| :=
    ((continuous_twoStampSecondShift hH hG₁ hK hK' hh₁ hch₁ hh₃ hch₃ hh₄ hch₄ hw hcw).sub
      ((continuous_twoStampSecondShift hH hG₁ hK hK' hh₁ hch₁ hh₃ hch₃ hh₄ hch₄ hw hcw).comp
        (continuous_const.prodMk continuous_snd))).abs
  have htube : IsOpen {z : QuadSigma N | ∀ t ∈ Icc (0 : ℝ) T,
      |twoStampSecondShift hH hG₁ hK hK' hh₁ hch₁ hh₃ hch₃ hh₄ hch₄ hw hcw z t
        - twoStampSecondShift hH hG₁ hK hK' hh₁ hch₁ hh₃ hch₃ hh₄ hch₄ hw hcw z₀ t| < η} := by
    rw [isOpen_iff_eventually]
    intro z hz
    exact isCompact_Icc.eventually_forall_of_forall_eventually
      (P := fun (y : QuadSigma N) (t : ℝ) =>
        |twoStampSecondShift hH hG₁ hK hK' hh₁ hch₁ hh₃ hch₃ hh₄ hch₄ hw hcw y t
          - twoStampSecondShift hH hG₁ hK hK' hh₁ hch₁ hh₃ hch₃ hh₄ hch₄ hw hcw z₀ t| < η)
      fun t ht => (isOpen_lt hc continuous_const).mem_nhds (hz t ht)
  exact htube.and ((isOpen_lt hl continuous_const).and
    ((QuotientAddGroup.isOpenMap_coe _ isOpen_Ioo).preimage
      (continuous_fst.comp continuous_snd)))

theorem mem_twoStampFirstReadingStarts_self (z₀ : QuadSigma N) (T : ℝ) {η v a ζ : ℝ}
    (hη : 0 < η) (hv : 2 * |hh₃.deriv_periodic.lift z₀.1.2.2| < v)
    (ha : z₀.1.2.1 ∈ ((↑) : ℝ → AddCircle (1 : ℝ)) '' Ioo (a - ζ) (a + ζ)) :
    z₀ ∈ twoStampFirstReadingStarts hH hG₁ hK hK' hh₁ hch₁ hh₃ hch₃ hh₄ hch₄ hw hcw z₀ T η v a ζ :=
  ⟨fun t _ => by rw [sub_self, abs_zero]; exact hη, hv, ha⟩

theorem mem_twoStampSecondReadingStarts_self (z₀ : QuadSigma N) (T : ℝ) {η v a ζ : ℝ}
    (hη : 0 < η) (hv : 2 * |hh₄.deriv_periodic.lift z₀.2.2| < v)
    (ha : z₀.2.1 ∈ ((↑) : ℝ → AddCircle (1 : ℝ)) '' Ioo (a - ζ) (a + ζ)) :
    z₀ ∈ twoStampSecondReadingStarts hH hG₁ hK hK' hh₁ hch₁ hh₃ hch₃ hh₄ hch₄ hw hcw z₀ T η v a ζ :=
  ⟨fun t _ => by rw [sub_self, abs_zero]; exact hη, hv, ha⟩

/-- ★ **A start on a fibre where the second stamp's profile vanishes is an arrival start
when it is one with the first stamp alone.** -/
theorem mem_twoStampArrivalStarts_of_lift_eq_zero {y : TriSigma N} {ξ : KTorus}
    (h0 : hh₄.lift ξ.2 = 0) {τ b t : ℝ}
    (hy : y ∈ stampArrivalStarts hH hG₁ hK hh₁ hch₁ hh₃ hch₃ hw hcw τ b t) :
    (y, ξ) ∈ twoStampArrivalStarts hH hG₁ hK hK' hh₁ hch₁ hh₃ hch₃ hh₄ hch₄ hw hcw τ b t := by
  obtain ⟨h1, h2, h3, h4⟩ := hy
  refine ⟨h1, fun u hu => ?_, fun u hu => ?_, ?_⟩
  · rw [twoStampFlow_fst_of_lift_eq_zero hH hG₁ hK hK' hh₁ hch₁ hh₃ hch₃ hh₄ hch₄ hw hcw y h0 u]
    exact h2 u hu
  · rw [twoStampFlow_fst_of_lift_eq_zero hH hG₁ hK hK' hh₁ hch₁ hh₃ hch₃ hh₄ hch₄ hw hcw y h0 u]
    exact h3 u hu
  · rw [twoStampFlow_fst_of_lift_eq_zero hH hG₁ hK hK' hh₁ hch₁ hh₃ hch₃ hh₄ hch₄ hw hcw y h0 b]
    exact h4

/-! ### The four facts of one run -/

/-- ★ **From an arrival start the detector has counted `0` at every `t₁ ≤ τ` and `1` at
`t`**, on every fibre of both stamps. -/
theorem twoStampArrivalStarts_counts {z : QuadSigma N} {t₁ τ b t : ℝ} (ht₁ : t₁ ≤ τ)
    (hb0 : 0 < b) (hbt : b ≤ t)
    (hz : z ∈ twoStampArrivalStarts hH hG₁ hK hK' hh₁ hch₁ hh₃ hch₃ hh₄ hch₄ hw hcw τ b t) :
    IsTickCount {y : QuadSigma N | twoStampPointer 1 y ∈ readyArc 2}
        {y : QuadSigma N | twoStampPointer 1 y ∈ displayArc}
        (fun s => twoStampFlow hH hG₁ hK hK' hh₁ hch₁ hh₃ hch₃ hh₄ hch₄ hw hcw s z) t₁ 0
      ∧ IsTickCount {y : QuadSigma N | twoStampPointer 1 y ∈ readyArc 2}
        {y : QuadSigma N | twoStampPointer 1 y ∈ displayArc}
        (fun s => twoStampFlow hH hG₁ hK hK' hh₁ hch₁ hh₃ hch₃ hh₄ hch₄ hw hcw s z) t 1 := by
  obtain ⟨hs, hlo, hhi, hbd⟩ := hz
  have hnd : ∀ u, 0 ≤ u → u ≤ τ →
      (twoStampFlow hH hG₁ hK hK' hh₁ hch₁ hh₃ hch₃ hh₄ hch₄ hw hcw u z).1.1.2 ∉ displayArc :=
    fun u h0 h1 => not_mem_displayArc_of_mem_coe_Ioo (hlo u ⟨h0, h1⟩)
  have hnr : ∀ u, τ ≤ u → u ≤ t →
      (twoStampFlow hH hG₁ hK hK' hh₁ hch₁ hh₃ hch₃ hh₄ hch₄ hw hcw u z).1.1.2 ∉ readyArc 2 :=
    fun u h0 h1 => not_mem_readyArc_of_mem_coe_Ioo (hhi u ⟨h0, h1⟩)
  have hr0 : (twoStampFlow hH hG₁ hK hK' hh₁ hch₁ hh₃ hch₃ hh₄ hch₄ hw hcw 0 z).1.1.2
      ∈ readyArc 2 := by
    rw [twoStampFlow_zero]
    obtain ⟨r0, r1⟩ := rep_of_mem_coe_Ioo le_rfl (by norm_num) hs
    change rep z.1.1.2.1 ∈ Ioc (0 : ℝ) (shearWidth 2)
    rw [shearWidth_two]
    exact ⟨r0, r1.le⟩
  have hdb : (twoStampFlow hH hG₁ hK hK' hh₁ hch₁ hh₃ hch₃ hh₄ hch₄ hw hcw b z).1.1.2
      ∈ displayArc := by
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

/-- The stopped count from the count at `t_a` and the travel up to `t_b`. -/
theorem abs_stoppedCount_sub_le {Na Nb Nt : ℕ} {R v ta tb : ℝ} (hv0 : 0 ≤ v) (hab : ta ≤ tb)
    (hNa : |(Na : ℝ) * (2 * Real.pi) - R * ta| ≤ 2 * Real.pi) (h1 : Na ≤ Nt)
    (h2 : Nt ≤ Nb + 1) (hNb : (Nb : ℝ) ≤ Na + 3 * v * (tb - ta) + 3 / 2) :
    |(Nt : ℝ) * (2 * Real.pi) - R * ta| ≤ 2 * Real.pi * (3 * v * (tb - ta) + 7 / 2) := by
  have hP : (0 : ℝ) ≤ 2 * Real.pi := by positivity
  have k1 : (Na : ℝ) * (2 * Real.pi) ≤ (Nt : ℝ) * (2 * Real.pi) :=
    mul_le_mul_of_nonneg_right (by exact_mod_cast h1) hP
  have k2 : (Nt : ℝ) * (2 * Real.pi)
      ≤ ((Na : ℝ) + 3 * v * (tb - ta) + 3 / 2 + 1) * (2 * Real.pi) :=
    mul_le_mul_of_nonneg_right
      ((show (Nt : ℝ) ≤ Nb + 1 by exact_mod_cast h2).trans (by linarith)) hP
  have k3 : 0 ≤ 2 * Real.pi * (3 * v * (tb - ta)) :=
    mul_nonneg hP (mul_nonneg (mul_nonneg (by norm_num) hv0) (sub_nonneg.2 hab))
  obtain ⟨a1, a2⟩ := abs_le.1 hNa
  rw [abs_le]
  constructor <;> nlinarith

/-- ★★ **The first stamp's stopped count**, from a reading start of the first stamp, on any
fibres: at every flow time `t` of `[t_b, t_c]` it has a count `n` with
`|2π n − R t_a| ≤ 2π (3 v (t_b − t_a) + 7/2)`. -/
theorem twoStamp_first_count
    (hWb : ∀ y, |windowObs K hw y| ≤ 2) {z₀ z : QuadSigma N}
    {R A δ η cl v a ζ ta tb tc : ℝ}
    (hR : 0 < R) (hA : 0 < A) (hδ : 0 ≤ δ) (hη : 0 ≤ η)
    (hta : 0 ≤ ta) (hab : ta ≤ tb) (hbc : tb ≤ tc)
    (hopen : ∀ t, 0 ≤ t → t ≤ ta →
      |twoStampFirstShift hH hG₁ hK hK' hh₁ hch₁ hh₃ hch₃ hh₄ hch₄ hw hcw z₀ t
        - A * (1 - Real.cos (R * t))| ≤ δ)
    (hclosed : ∀ s t, tb ≤ s → s ≤ t → t ≤ tc →
      |twoStampFirstShift hH hG₁ hK hK' hh₁ hch₁ hh₃ hch₃ hh₄ hch₄ hw hcw z₀ t
        - twoStampFirstShift hH hG₁ hK hK' hh₁ hch₁ hh₃ hch₃ hh₄ hch₄ hw hcw z₀ s| ≤ cl)
    (hz₂ : z ∈ twoStampFirstReadingStarts hH hG₁ hK hK' hh₁ hch₁ hh₃ hch₃ hh₄ hch₄ hw hcw
      z₀ tc η v a ζ)
    (ha₁ : δ + η ≤ a - ζ) (ha₂ : a + ζ + (δ + η) ≤ 1 / 6)
    (ha₃ : 1 / 3 + (δ + η) ≤ a - ζ + 2 * A) (ha₄ : a + ζ + 2 * A + (δ + η) ≤ 5 / 6)
    (hcl : cl + 2 * η ≤ 1 / 6) :
    ∀ t, tb ≤ t → t ≤ tc → ∃ n : ℕ,
      IsTickCount {y : QuadSigma N | twoStampPointer 2 y ∈ readyArc 2}
          {y : QuadSigma N | twoStampPointer 2 y ∈ displayArc}
          (fun s => twoStampFlow hH hG₁ hK hK' hh₁ hch₁ hh₃ hch₃ hh₄ hch₄ hw hcw s z) t n
        ∧ |(n : ℝ) * (2 * Real.pi) - R * ta|
          ≤ 2 * Real.pi * (3 * v * (tb - ta) + 7 / 2) := by
  obtain ⟨hz, hv, harc⟩ := hz₂
  obtain ⟨r0, r1⟩ := rep_of_mem_coe_Ioo (by linarith) (by linarith) harc
  have hv0 : 0 ≤ v := ((mul_nonneg zero_le_two (abs_nonneg _)).trans_lt hv).le
  have htac : ta ≤ tc := hab.trans hbc
  obtain ⟨Na, Nb, -, hNa, -, hab', hNb, hall⟩ := gated_pointer_count (Y := KTorus)
    (γ := fun s => ((twoStampFlow hH hG₁ hK hK' hh₁ hch₁ hh₃ hch₃ hh₄ hch₄ hw hcw s z).2,
      (twoStampFlow hH hG₁ hK hK' hh₁ hch₁ hh₃ hch₃ hh₄ hch₄ hw hcw s z).1.2))
    (q := z.1.2)
    (D := fun t => twoStampFirstShift hH hG₁ hK hK' hh₁ hch₁ hh₃ hch₃ hh₄ hch₄ hw hcw z t)
    (R := R) (A := A) (δ := δ + η) (v := v) (ta := ta) (tb := tb) (tc := tc) hR hA
    (add_nonneg hδ hη) hta hab hbc
    (fun t _ _ => twoStampFlow_fst_snd hH hG₁ hK hK' hh₁ hch₁ hh₃ hch₃ hh₄ hch₄ hw hcw z t)
    (fun t ht0 ht1 => by
      have e1 := (hz t ⟨ht0, ht1.trans htac⟩).le
      have e2 := hopen t ht0 ht1
      have e3 := abs_sub_le
        (twoStampFirstShift hH hG₁ hK hK' hh₁ hch₁ hh₃ hch₃ hh₄ hch₄ hw hcw z t)
        (twoStampFirstShift hH hG₁ hK hK' hh₁ hch₁ hh₃ hch₃ hh₄ hch₄ hw hcw z₀ t)
        (A * (1 - Real.cos (R * t)))
      linarith)
    (by linarith) (by linarith) (by linarith) (by linarith)
    (fun s t _ hst _ => by
      refine (abs_twoStampFirstShift_sub_le hH hG₁ hK hK' hh₁ hch₁ hh₃ hch₃ hh₄ hch₄ hw hcw
        hWb z hst).trans ?_
      have e : |hh₃.deriv_periodic.lift z.1.2.2| * (2 * (t - s))
          = 2 * |hh₃.deriv_periodic.lift z.1.2.2| * (t - s) := by ring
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
  exact ⟨Nt, hNt, abs_stoppedCount_sub_le hv0 hab hNa (hab'.trans hlo) hhi hNb⟩

/-- ★★ **The second stamp's stopped count**, from a reading start of the second stamp, on
any fibres. -/
theorem twoStamp_second_count
    (hWb : ∀ y, |windowObs K' hw y| ≤ 2) {z₀ z : QuadSigma N}
    {R A δ η cl v a ζ ta tb tc : ℝ}
    (hR : 0 < R) (hA : 0 < A) (hδ : 0 ≤ δ) (hη : 0 ≤ η)
    (hta : 0 ≤ ta) (hab : ta ≤ tb) (hbc : tb ≤ tc)
    (hopen : ∀ t, 0 ≤ t → t ≤ ta →
      |twoStampSecondShift hH hG₁ hK hK' hh₁ hch₁ hh₃ hch₃ hh₄ hch₄ hw hcw z₀ t
        - A * (1 - Real.cos (R * t))| ≤ δ)
    (hclosed : ∀ s t, tb ≤ s → s ≤ t → t ≤ tc →
      |twoStampSecondShift hH hG₁ hK hK' hh₁ hch₁ hh₃ hch₃ hh₄ hch₄ hw hcw z₀ t
        - twoStampSecondShift hH hG₁ hK hK' hh₁ hch₁ hh₃ hch₃ hh₄ hch₄ hw hcw z₀ s| ≤ cl)
    (hz₂ : z ∈ twoStampSecondReadingStarts hH hG₁ hK hK' hh₁ hch₁ hh₃ hch₃ hh₄ hch₄ hw hcw
      z₀ tc η v a ζ)
    (ha₁ : δ + η ≤ a - ζ) (ha₂ : a + ζ + (δ + η) ≤ 1 / 6)
    (ha₃ : 1 / 3 + (δ + η) ≤ a - ζ + 2 * A) (ha₄ : a + ζ + 2 * A + (δ + η) ≤ 5 / 6)
    (hcl : cl + 2 * η ≤ 1 / 6) :
    ∀ t, tb ≤ t → t ≤ tc → ∃ n : ℕ,
      IsTickCount {y : QuadSigma N | twoStampPointer 3 y ∈ readyArc 2}
          {y : QuadSigma N | twoStampPointer 3 y ∈ displayArc}
          (fun s => twoStampFlow hH hG₁ hK hK' hh₁ hch₁ hh₃ hch₃ hh₄ hch₄ hw hcw s z) t n
        ∧ |(n : ℝ) * (2 * Real.pi) - R * ta|
          ≤ 2 * Real.pi * (3 * v * (tb - ta) + 7 / 2) := by
  obtain ⟨hz, hv, harc⟩ := hz₂
  obtain ⟨r0, r1⟩ := rep_of_mem_coe_Ioo (by linarith) (by linarith) harc
  have hv0 : 0 ≤ v := ((mul_nonneg zero_le_two (abs_nonneg _)).trans_lt hv).le
  have htac : ta ≤ tc := hab.trans hbc
  obtain ⟨Na, Nb, -, hNa, -, hab', hNb, hall⟩ := gated_pointer_count (Y := TriSigma N)
    (γ := fun s => twoStampFlow hH hG₁ hK hK' hh₁ hch₁ hh₃ hch₃ hh₄ hch₄ hw hcw s z)
    (q := z.2)
    (D := fun t => twoStampSecondShift hH hG₁ hK hK' hh₁ hch₁ hh₃ hch₃ hh₄ hch₄ hw hcw z t)
    (R := R) (A := A) (δ := δ + η) (v := v) (ta := ta) (tb := tb) (tc := tc) hR hA
    (add_nonneg hδ hη) hta hab hbc
    (fun t _ _ => twoStampFlow_snd hH hG₁ hK hK' hh₁ hch₁ hh₃ hch₃ hh₄ hch₄ hw hcw z t)
    (fun t ht0 ht1 => by
      have e1 := (hz t ⟨ht0, ht1.trans htac⟩).le
      have e2 := hopen t ht0 ht1
      have e3 := abs_sub_le
        (twoStampSecondShift hH hG₁ hK hK' hh₁ hch₁ hh₃ hch₃ hh₄ hch₄ hw hcw z t)
        (twoStampSecondShift hH hG₁ hK hK' hh₁ hch₁ hh₃ hch₃ hh₄ hch₄ hw hcw z₀ t)
        (A * (1 - Real.cos (R * t)))
      linarith)
    (by linarith) (by linarith) (by linarith) (by linarith)
    (fun s t _ hst _ => by
      refine (abs_twoStampSecondShift_sub_le hH hG₁ hK hK' hh₁ hch₁ hh₃ hch₃ hh₄ hch₄ hw hcw
        hWb z hst).trans ?_
      have e : |hh₄.deriv_periodic.lift z.2.2| * (2 * (t - s))
          = 2 * |hh₄.deriv_periodic.lift z.2.2| * (t - s) := by ring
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
  exact ⟨Nt, hNt, abs_stoppedCount_sub_le hv0 hab hNa (hab'.trans hlo) hhi hNb⟩

set_option synthInstance.maxSize 1024 in
/-- ★★★ **The arrival's record stops two counts.** From a start `z`, on any fibres, that is
an arrival start for `τ ≥ t₁`, `b`, `t₂`, with a first stamp count `n` and a second stamp
count `n'` at the flow time `t`: "the detector has counted `0` at `t₁`", "it has counted `1`
at `t₂`", "the first stamp has counted `n` at `t`" and "the second stamp has counted `n'` at
`t`" are recorded facts of the one run from `z`. -/
theorem twoStamp_arrival_facts {z : QuadSigma N} {t₁ t₂ τ b t : ℝ} {n n' : ℕ}
    (ht₁ : t₁ ≤ τ) (hb0 : 0 < b) (hbt : b ≤ t₂)
    (hz₁ : z ∈ twoStampArrivalStarts hH hG₁ hK hK' hh₁ hch₁ hh₃ hch₃ hh₄ hch₄ hw hcw τ b t₂)
    (hn : IsTickCount {y : QuadSigma N | twoStampPointer 2 y ∈ readyArc 2}
      {y : QuadSigma N | twoStampPointer 2 y ∈ displayArc}
      (fun s => twoStampFlow hH hG₁ hK hK' hh₁ hch₁ hh₃ hch₃ hh₄ hch₄ hw hcw s z) t n)
    (hn' : IsTickCount {y : QuadSigma N | twoStampPointer 3 y ∈ readyArc 2}
      {y : QuadSigma N | twoStampPointer 3 y ∈ displayArc}
      (fun s => twoStampFlow hH hG₁ hK hK' hh₁ hch₁ hh₃ hch₃ hh₄ hch₄ hw hcw s z) t n') :
    z ∈ compatibleSet
      (twoStampReadout hH hG₁ hK hK' hh₁ hch₁ hh₃ hch₃ hh₄ hch₄ hw hcw).semantics
      [TickReadout.startFact (1 : Fin 4) t₁ 0, TickReadout.startFact (1 : Fin 4) t₂ 1,
        TickReadout.startFact (2 : Fin 4) t n, TickReadout.startFact (3 : Fin 4) t n'] := by
  obtain ⟨c0, c1⟩ := twoStampArrivalStarts_counts hH hG₁ hK hK' hh₁ hch₁ hh₃ hch₃ hh₄ hch₄ hw hcw
    ht₁ hb0 hbt hz₁
  refine (twoStampReadout
    hH hG₁ hK hK' hh₁ hch₁ hh₃ hch₃ hh₄ hch₄ hw hcw).mem_compatibleSet_startFacts
    [((1 : Fin 4), t₁, 0), ((1 : Fin 4), t₂, 1), ((2 : Fin 4), t, n),
      ((3 : Fin 4), t, n')] _ fun r' hr' => ?_
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hr'
  rcases hr' with rfl | rfl | rfl | rfl
  exacts [c0, c1, hn, hn']

set_option synthInstance.maxSize 1024 in
/-- ★★★ **The arrival's record stops two counts, from an open set of starts.** An arena with
the detector and two stamps, `|w(χ₁) K| ≤ 2` and `|w(χ₁) K'| ≤ 2` everywhere. A start
`((x, ψ), ξ)` on the fibres where both stamps' profiles vanish, such that with the first
stamp alone `(x, ψ)` is an arrival start for `τ ≥ t₁`, `b`, `t₂` whose stamp displacement is
within `δ` of the swing `A (1 − cos R t)` up to `t_a` and changes by at most `cl` between
flow times of `[t_b, t_c]`, and with the second stamp alone `(x, ξ)` has the same two
properties for `A'`, `R'`, `δ'`, `cl'`. Then there is an open set of starts of the whole
arena, containing `((x, ψ), ξ)`, such that from each of its starts, on whatever fibres, at
every flow time `t` of `[t_b, t_c]` there are numbers `n`, `n'` for which "the detector has
counted `0` at `t₁`", "it has counted `1` at `t₂`", "the first stamp has counted `n` at `t`"
and "the second stamp has counted `n'` at `t`" are recorded facts of the one run, with
`|2π n − R t_a| ≤ 2π (3 v (t_b − t_a) + 7/2)` and the same for `n'`, `R'`, `v'`. -/
theorem twoStamp_open_starts_of_prepared
    (hWb : ∀ y, |windowObs K hw y| ≤ 2) (hWb' : ∀ y, |windowObs K' hw y| ≤ 2)
    (x : EchoSigma N) {ψ ξ : KTorus} (h3 : hh₃.lift ψ.2 = 0) (h4 : hh₄.lift ξ.2 = 0)
    {R A δ η cl v a ζ R' A' δ' η' cl' v' a' ζ' t₁ t₂ τ b ta tb tc : ℝ}
    (hR : 0 < R) (hA : 0 < A) (hδ : 0 ≤ δ) (hη : 0 < η)
    (hR' : 0 < R') (hA' : 0 < A') (hδ' : 0 ≤ δ') (hη' : 0 < η')
    (ht₁ : t₁ ≤ τ) (hb0 : 0 < b) (hbt : b ≤ t₂)
    (hta : 0 ≤ ta) (hab : ta ≤ tb) (hbc : tb ≤ tc)
    (hopen : ∀ t, 0 ≤ t → t ≤ ta →
      |stampShift hH hG₁ hK hh₁ hch₁ hh₃ hch₃ hw hcw (x, ψ) t - A * (1 - Real.cos (R * t))| ≤ δ)
    (hclosed : ∀ s t, tb ≤ s → s ≤ t → t ≤ tc →
      |stampShift hH hG₁ hK hh₁ hch₁ hh₃ hch₃ hw hcw (x, ψ) t
        - stampShift hH hG₁ hK hh₁ hch₁ hh₃ hch₃ hw hcw (x, ψ) s| ≤ cl)
    (hopen' : ∀ t, 0 ≤ t → t ≤ ta →
      |stampShift hH hG₁ hK' hh₁ hch₁ hh₄ hch₄ hw hcw (x, ξ) t
        - A' * (1 - Real.cos (R' * t))| ≤ δ')
    (hclosed' : ∀ s t, tb ≤ s → s ≤ t → t ≤ tc →
      |stampShift hH hG₁ hK' hh₁ hch₁ hh₄ hch₄ hw hcw (x, ξ) t
        - stampShift hH hG₁ hK' hh₁ hch₁ hh₄ hch₄ hw hcw (x, ξ) s| ≤ cl')
    (hz₁ : (x, ψ) ∈ stampArrivalStarts hH hG₁ hK hh₁ hch₁ hh₃ hch₃ hw hcw τ b t₂)
    (hv : 2 * |hh₃.deriv_periodic.lift ψ.2| < v)
    (hψ : ψ.1 ∈ ((↑) : ℝ → AddCircle (1 : ℝ)) '' Ioo (a - ζ) (a + ζ))
    (hv' : 2 * |hh₄.deriv_periodic.lift ξ.2| < v')
    (hξ : ξ.1 ∈ ((↑) : ℝ → AddCircle (1 : ℝ)) '' Ioo (a' - ζ') (a' + ζ'))
    (ha₁ : δ + η ≤ a - ζ) (ha₂ : a + ζ + (δ + η) ≤ 1 / 6)
    (ha₃ : 1 / 3 + (δ + η) ≤ a - ζ + 2 * A) (ha₄ : a + ζ + 2 * A + (δ + η) ≤ 5 / 6)
    (hcl : cl + 2 * η ≤ 1 / 6)
    (ha₁' : δ' + η' ≤ a' - ζ') (ha₂' : a' + ζ' + (δ' + η') ≤ 1 / 6)
    (ha₃' : 1 / 3 + (δ' + η') ≤ a' - ζ' + 2 * A')
    (ha₄' : a' + ζ' + 2 * A' + (δ' + η') ≤ 5 / 6)
    (hcl' : cl' + 2 * η' ≤ 1 / 6) :
    ∃ U : Set (QuadSigma N), IsOpen U ∧ ((x, ψ), ξ) ∈ U
      ∧ ∀ z ∈ U, ∀ t, tb ≤ t → t ≤ tc → ∃ n n' : ℕ,
        z ∈ compatibleSet
            (twoStampReadout hH hG₁ hK hK' hh₁ hch₁ hh₃ hch₃ hh₄ hch₄ hw hcw).semantics
            [TickReadout.startFact (1 : Fin 4) t₁ 0, TickReadout.startFact (1 : Fin 4) t₂ 1,
              TickReadout.startFact (2 : Fin 4) t n, TickReadout.startFact (3 : Fin 4) t n']
          ∧ |(n : ℝ) * (2 * Real.pi) - R * ta| ≤ 2 * Real.pi * (3 * v * (tb - ta) + 7 / 2)
          ∧ |(n' : ℝ) * (2 * Real.pi) - R' * ta|
            ≤ 2 * Real.pi * (3 * v' * (tb - ta) + 7 / 2) := by
  have F3 : ∀ t : ℝ,
      twoStampFirstShift hH hG₁ hK hK' hh₁ hch₁ hh₃ hch₃ hh₄ hch₄ hw hcw ((x, ψ), ξ) t
      = stampShift hH hG₁ hK hh₁ hch₁ hh₃ hch₃ hw hcw (x, ψ) t := fun t =>
    twoStampFirstShift_of_lift_eq_zero hH hG₁ hK hK' hh₁ hch₁ hh₃ hch₃ hh₄ hch₄ hw hcw (x, ψ) h4 t
  have F3' : ∀ t : ℝ,
      twoStampSecondShift hH hG₁ hK hK' hh₁ hch₁ hh₃ hch₃ hh₄ hch₄ hw hcw ((x, ψ), ξ) t
      = stampShift hH hG₁ hK' hh₁ hch₁ hh₄ hch₄ hw hcw (x, ξ) t := fun t =>
    twoStampSecondShift_of_lift_eq_zero hH hG₁ hK hK' hh₁ hch₁ hh₃ hch₃ hh₄ hch₄ hw hcw x h3 h4 t
  refine ⟨_, ((isOpen_twoStampArrivalStarts hH hG₁ hK hK' hh₁ hch₁ hh₃ hch₃ hh₄ hch₄ hw hcw
      τ b t₂).inter
    (isOpen_twoStampFirstReadingStarts hH hG₁ hK hK' hh₁ hch₁ hh₃ hch₃ hh₄ hch₄ hw hcw
      ((x, ψ), ξ) tc η v a ζ)).inter
    (isOpen_twoStampSecondReadingStarts hH hG₁ hK hK' hh₁ hch₁ hh₃ hch₃ hh₄ hch₄ hw hcw
      ((x, ψ), ξ) tc η' v' a' ζ'),
    ⟨⟨mem_twoStampArrivalStarts_of_lift_eq_zero hH hG₁ hK hK' hh₁ hch₁ hh₃ hch₃ hh₄ hch₄ hw hcw
        h4 hz₁,
      mem_twoStampFirstReadingStarts_self hH hG₁ hK hK' hh₁ hch₁ hh₃ hch₃ hh₄ hch₄ hw hcw
        _ _ hη hv hψ⟩,
      mem_twoStampSecondReadingStarts_self hH hG₁ hK hK' hh₁ hch₁ hh₃ hch₃ hh₄ hch₄ hw hcw
        _ _ hη' hv' hξ⟩,
    fun z hz t hbt' htc => ?_⟩
  obtain ⟨n, hn, hbd⟩ := twoStamp_first_count hH hG₁ hK hK' hh₁ hch₁ hh₃ hch₃ hh₄ hch₄ hw hcw hWb
    hR hA hδ hη.le hta hab hbc
    (fun t h1 h2 => by
      rw [F3 t]
      exact hopen t h1 h2)
    (fun s t h1 h2 h3' => by
      rw [F3 t, F3 s]
      exact hclosed s t h1 h2 h3')
    hz.1.2 ha₁ ha₂ ha₃ ha₄ hcl t hbt' htc
  obtain ⟨n', hn', hbd'⟩ := twoStamp_second_count hH hG₁ hK hK' hh₁ hch₁ hh₃ hch₃ hh₄ hch₄ hw hcw
    hWb' hR' hA' hδ' hη'.le hta hab hbc
    (fun t h1 h2 => by
      rw [F3' t]
      exact hopen' t h1 h2)
    (fun s t h1 h2 h3' => by
      rw [F3' t, F3' s]
      exact hclosed' s t h1 h2 h3')
    hz.2 ha₁' ha₂' ha₃' ha₄' hcl' t hbt' htc
  exact ⟨n, n', twoStamp_arrival_facts hH hG₁ hK hK' hh₁ hch₁ hh₃ hch₃ hh₄ hch₄ hw hcw
    ht₁ hb0 hbt hz.1.1 hn hn', hbd, hbd'⟩

end TwoStamp

/-! ### A sine gated by the detector's displacement -/

section Gate

/-- ★ **The gated sine before and after the detector has displayed.** A displacement `D`
that is `gatedSineShift` with the gate `1 − w(1/12 + d(u))`, `w` the window
`arcWindow (1/6) (7/30) (1/6)` and `d` the detector's displacement: if `d` is in `[0, 1/100]`
up to `t_a` and in `[9/25, 17/20]` on `[t_b, t_c]`, then `D` is the swing
`(ρ/R)(1 − cos R t)` up to `t_a` and does not change on `[t_b, t_c]`. -/
theorem gatedSine_swing_of_detector {ρ R ta tb tc : ℝ} {d D : ℝ → ℝ} (hd : Continuous d)
    (hR : 0 < R) (hρ : 0 ≤ ρ)
    (hD : ∀ t, D t = gatedSineShift ρ R
      (fun u => 1 - arcWindow (1 / 6) (7 / 30) (1 / 6) (1 / 12 + d u)) t)
    (dA : ∀ u, 0 ≤ u → u ≤ ta → 0 ≤ d u ∧ d u ≤ 1 / 100)
    (dB : ∀ u, tb ≤ u → u ≤ tc → 9 / 25 ≤ d u ∧ d u ≤ 17 / 20) :
    (∀ t, 0 ≤ t → t ≤ ta → |D t - ρ / R * (1 - Real.cos (R * t))| ≤ 0)
      ∧ ∀ s t, tb ≤ s → s ≤ t → t ≤ tc → |D t - D s| ≤ 0 := by
  have hWc : Continuous fun u : ℝ =>
      1 - arcWindow (1 / 6) (7 / 30) (1 / 6) (1 / 12 + d u) :=
    continuous_const.sub ((contDiff_arcWindow (1 / 6) (7 / 30) (1 / 6)).continuous.comp
      (continuous_const.add hd))
  have gA : ∀ u, 0 ≤ u → u ≤ ta →
      arcWindow (1 / 6) (7 / 30) (1 / 6) (1 / 12 + d u) = 1 := fun u h1 h2 => by
    obtain ⟨p, q⟩ := dA u h1 h2
    exact arcWindow_eq_one (by norm_num) (by norm_num) (by norm_num)
      (by rw [abs_le]; constructor <;> linarith)
  have gB : ∀ u, tb ≤ u → u ≤ tc →
      arcWindow (1 / 6) (7 / 30) (1 / 6) (1 / 12 + d u) = 0 := fun u h1 h2 => by
    obtain ⟨p, q⟩ := dB u h1 h2
    have hnn : 0 ≤ 1 / 12 + d u - 1 / 6 := by linarith
    exact arcWindow_eq_zero (by norm_num) (by norm_num) (by norm_num)
      (by rw [abs_of_nonneg hnn]; linarith) (by rw [abs_of_nonneg hnn]; linarith)
  refine ⟨fun t h1 h2 => ?_, fun s t h1 h2 h3 => ?_⟩
  · rw [hD t]
    refine (abs_gatedSineShift_sub_swing_le hWc hR.ne' hρ h1 (ε := 0)
      fun u hu0 hu1 => ?_).trans (by rw [zero_mul, mul_zero])
    rw [gA u hu0 (hu1.trans h2), sub_self]
    exact ⟨le_rfl, le_rfl⟩
  · rw [hD t, hD s]
    refine (abs_gatedSineShift_sub_le hWc hρ h2 (C := 0)
      fun u hu1 hu2 => ?_).trans (by rw [zero_mul, mul_zero])
    rw [gB u (h1.trans hu1) (hu2.trans h3)]
    norm_num

end Gate

/-! ### Any observable of a clock beside the event carrier -/

section ClockObs

variable {ι C κ : Type*} [Fintype ι] [DecidableEq ι] [Fintype C] [DecidableEq C]
  [Fintype κ] [DecidableEq κ] {Hc : Matrix C C ℂ} {Ha P : Matrix ι ι ℂ} {f : ℝ → ℝ}

/-- **An observable of the clock**, beside the event carrier and the return carrier:
`(1 ⊗ Y) ⊗ 1`. -/
def besideClockObs (ι κ : Type*) [DecidableEq ι] [DecidableEq κ] (Y : Matrix C C ℂ) :
    Matrix ((ι × C) × κ) ((ι × C) × κ) ℂ :=
  ((1 : Matrix ι ι ℂ) ⊗ₖ Y) ⊗ₖ (1 : Matrix κ κ ℂ)

/-- ★ **An observable of the clock with `Yᴴ Y = 1` reads at most `1` at every ray**,
entangled or not. -/
theorem abs_arenaObs_besideClockObs_le_one [Nonempty ι] [Nonempty C] [Nonempty κ]
    {Y : Matrix C C ℂ} (hY : Yᴴ * Y = 1) (p : GenArena ((ι × C) × κ)) :
    |arenaObs (besideClockObs ι κ Y) p| ≤ 1 := by
  refine (abs_arenaObs_le_norm _ p).trans (l2_opNorm_le_one_of_conjTranspose_mul_self ?_)
  rw [besideClockObs, Matrix.conjTranspose_kronecker, Matrix.conjTranspose_kronecker,
    Matrix.conjTranspose_one, Matrix.conjTranspose_one, ← Matrix.mul_kronecker_mul,
    ← Matrix.mul_kronecker_mul, hY, one_mul, one_mul, Matrix.one_kronecker_one,
    Matrix.one_kronecker_one]

/-- ★ **An observable of the clock along the released run is its value along the clock's own
free run**, whatever the clock's energy is and wherever the return carrier is. -/
theorem arenaObs_besideClockObs_anyRun (hHa : Ha.IsHermitian) (hP : P.IsHermitian)
    (hf : Function.Periodic f 1) (hHc : Hc.IsHermitian) (Y : Matrix C C ℂ)
    (φ : AddCircle (1 : ℝ)) (u : ℝ) (pa : GenArena ι) (qc : GenArena C) (r : GenArena κ) :
    arenaObs (besideClockObs ι κ Y)
      (prodRay (arenaKick (idxCarrierU
          (kronecker_add_isHermitian hHa hHc)
          (kronecker_isHermitian hP (Matrix.isHermitian_one :
            (1 : Matrix C C ℂ).IsHermitian)) hf φ u)
          (prodRay pa qc)) r)
      = arenaObs Y (arenaKick (idxFreeU hHc u) qc) := by
  rw [arenaKick_idxCarrierU_kronecker_add_prodRay hHa hP hHc, besideClockObs,
    arenaObs_kronecker_one, arenaObs_one_kronecker]

end ClockObs

/-! ### The instance: the arrival stops two counts of one clock -/

section Instance

variable {N : ℕ} {C : Type*} [Fintype C] [DecidableEq C] [Nonempty C]

/-- **The prepared start of the arena with the detector**: the event packet at `θ`, the
clock on the ray `qc`, the return packet, the event pointer at `1/6` and the detector's
pointer at `1/12`, both fibres `0`. -/
def clockBaseStart {J K : ℕ} (qc : GenArena C) {m n : ℕ} (hm : 0 < m)
    (hJ : 640000 * m ^ 3 ≤ J + 1) (θ : ℝ) (hn : 0 < n) (hK : 640000 * n ^ 3 ≤ K + 1)
    (e : ((ZMod (J + 1) × Fin 2) × C) × (ZMod (K + 1) × Fin 2) ≃ Fin (N + 1)) :
    KSigma (N + 1) × KTorus :=
  ((idxArenaEquiv e (prodRay
      (prodRay (chainRay (finePacket (L := J + 1) m θ) (finePacket_ne_zero_at hm hJ θ)) qc)
      (chainRay (finePacket (L := K + 1) n 0) (finePacket_ne_zero hn hK))),
    ((((1 / 6 : ℝ) : ℝ) : AddCircle (1 : ℝ)), (0 : AddCircle (1 : ℝ)))),
    ((((1 / 12 : ℝ) : ℝ) : AddCircle (1 : ℝ)), (0 : AddCircle (1 : ℝ))))

/-- **The prepared start with one stamp**: its pointer at `1/12` on the fibre `0`. -/
def clockTriStart {J K : ℕ} (qc : GenArena C) {m n : ℕ} (hm : 0 < m)
    (hJ : 640000 * m ^ 3 ≤ J + 1) (θ : ℝ) (hn : 0 < n) (hK : 640000 * n ^ 3 ≤ K + 1)
    (e : ((ZMod (J + 1) × Fin 2) × C) × (ZMod (K + 1) × Fin 2) ≃ Fin (N + 1)) :
    TriSigma N :=
  (clockBaseStart qc hm hJ θ hn hK e,
    ((((1 / 12 : ℝ) : ℝ) : AddCircle (1 : ℝ)), (0 : AddCircle (1 : ℝ))))

/-- **The prepared start with two stamps**: both stamps' pointers at `1/12` on the fibre
`0`. -/
def twoStampStart {J K : ℕ} (qc : GenArena C) {m n : ℕ} (hm : 0 < m)
    (hJ : 640000 * m ^ 3 ≤ J + 1) (θ : ℝ) (hn : 0 < n) (hK : 640000 * n ^ 3 ≤ K + 1)
    (e : ((ZMod (J + 1) × Fin 2) × C) × (ZMod (K + 1) × Fin 2) ≃ Fin (N + 1)) :
    QuadSigma N :=
  (clockTriStart qc hm hJ θ hn hK e,
    ((((1 / 12 : ℝ) : ℝ) : AddCircle (1 : ℝ)), (0 : AddCircle (1 : ℝ))))

set_option synthInstance.maxSize 1024 in
/-- **The tick readout of the arena of UD-295 with a clock and two stamps**: the clock has
the index `C` and the energy `Hc`. Pointer `0` is the event's, pointer `1` the detector's,
coupled to the arc from `π/2` of width `14/k` of the return carrier's ring, pointer `2` the
first stamp's, coupled to the clock's observable `Y₁`, pointer `3` the second stamp's,
coupled to the clock's observable `Y₂`, both through the window `arcWindow (1/6) (7/30) (1/6)`
of the detector's angle and with the strength of UD-295's stamp. -/
def twoClockReadout {J K : ℕ} (Hc Y₁ Y₂ : Matrix C C ℂ) (m k : ℕ)
    {n : ℕ} (hn : 0 < n)
    (hK : 640000 * n ^ 3 ≤ K + 1) (P : Matrix (ZMod (J + 1) × Fin 2) (ZMod (J + 1) × Fin 2) ℂ)
    (e : ((ZMod (J + 1) × Fin 2) × C) × (ZMod (K + 1) × Fin 2) ≃ Fin (N + 1)) :=
  twoStampReadout
    (contMDiff_add_const_smul
      (contMDiff_coupledEnergy (Matrix.reindex e e ((diracHam (L := J + 1) (fineHop m (J + 1)) 3
            ⊗ₖ (1 : Matrix C C ℂ)
          + (1 : Matrix (ZMod (J + 1) × Fin 2) (ZMod (J + 1) × Fin 2) ℂ)
            ⊗ₖ Hc)
          ⊗ₖ (1 : Matrix (ZMod (K + 1) × Fin 2) (ZMod (K + 1) × Fin 2) ℂ)))
        (Matrix.reindex e e ((P
            ⊗ₖ (1 : Matrix C C ℂ))
          ⊗ₖ (1 : Matrix (ZMod (K + 1) × Fin 2) (ZMod (K + 1) × Fin 2) ℂ)))
        (scaledTrainF_periodic (1 / (15000 * ((m : ℝ) ^ 2 + (n : ℝ) ^ 2))))
        (contDiff_scaledTrainF (1 / (15000 * ((m : ℝ) ^ 2 + (n : ℝ) ^ 2)))))
      (contMDiff_controlObs (Matrix.reindex e e
        ((1 : Matrix ((ZMod (J + 1) × Fin 2) × C)
          ((ZMod (J + 1) × Fin 2) × C) ℂ)
        ⊗ₖ (diracHam (L := K + 1) (fineHop n (K + 1)) 3
          - ((arenaObs (diracHam (L := K + 1) (fineHop n (K + 1)) 3)
            (chainRay (finePacket (L := K + 1) n 0) (finePacket_ne_zero hn hK)) : ℝ) : ℂ)
            • (1 : Matrix (ZMod (K + 1) × Fin 2) (ZMod (K + 1) × Fin 2) ℂ))))
        (gateWindow_periodic (1 / 6) ((m : ℝ) ^ 2 / (375 * (k : ℝ) * ((m : ℝ) ^ 2 + (n : ℝ) ^ 2)))
          ((m : ℝ) ^ 2 / (7 * (k : ℝ) * ((m : ℝ) ^ 2 + (n : ℝ) ^ 2))) (4 / 5))
        (contDiff_gateWindow (1 / 6) ((m : ℝ) ^ 2 / (375 * (k : ℝ) * ((m : ℝ) ^ 2 + (n : ℝ) ^ 2)))
          ((m : ℝ) ^ 2 / (7 * (k : ℝ) * ((m : ℝ) ^ 2 + (n : ℝ) ^ 2))) (4 / 5))) (1 : ℝ))
    (contMDiff_sectorEnergy (contMDiff_schrodingerHamiltonian (m := ∞)
      (Matrix.reindex e e ((1 : Matrix ((ZMod (J + 1) × Fin 2) × C)
          ((ZMod (J + 1) × Fin 2) × C) ℂ)
        ⊗ₖ regionProj (aheadArc (K + 1) (Real.pi / 2) (14 / (k : ℝ)))))))
    (contMDiff_sectorEnergy (contMDiff_schrodingerHamiltonian (m := ∞)
      (Matrix.reindex e e (besideClockObs (ZMod (J + 1) × Fin 2)
        (ZMod (K + 1) × Fin 2) Y₁))))
    (contMDiff_sectorEnergy (contMDiff_schrodingerHamiltonian (m := ∞)
      (Matrix.reindex e e (besideClockObs (ZMod (J + 1) × Fin 2)
        (ZMod (K + 1) × Fin 2) Y₂))))
    (scaledTrainF_periodic ((k : ℝ) / (27500 * ((m : ℝ) ^ 2 + (n : ℝ) ^ 2))))
    (contDiff_scaledTrainF ((k : ℝ) / (27500 * ((m : ℝ) ^ 2 + (n : ℝ) ^ 2))))
    (scaledTrainF_periodic ((k : ℝ) / (2000 * ((m : ℝ) ^ 2 + (n : ℝ) ^ 2))))
    (contDiff_scaledTrainF ((k : ℝ) / (2000 * ((m : ℝ) ^ 2 + (n : ℝ) ^ 2))))
    (scaledTrainF_periodic ((k : ℝ) / (2000 * ((m : ℝ) ^ 2 + (n : ℝ) ^ 2))))
    (contDiff_scaledTrainF ((k : ℝ) / (2000 * ((m : ℝ) ^ 2 + (n : ℝ) ^ 2))))
    (arcWindow_periodic (1 / 6) (7 / 30) (1 / 6)) (contDiff_arcWindow (1 / 6) (7 / 30) (1 / 6))

set_option synthInstance.maxSize 1024 in
/-- `released_twoStamps_open_starts` with the two errors as the general theorem gives
them, before the numbers of the arena are put in. -/
theorem released_twoStamps_open_starts_aux {J K m n k : ℕ}
    {Hc : Matrix C C ℂ} (hHc : Hc.IsHermitian) (qc : GenArena C)
    {Y₁ Y₂ : Matrix C C ℂ} (hU₁ : Y₁ᴴ * Y₁ = 1) (hU₂ : Y₂ᴴ * Y₂ = 1)
    {R q R' q' : ℝ} (hR : 0 < R) (hq : 0 < q) (hR' : 0 < R') (hq' : 0 < q')
    (hY : ∀ u, arenaObs Y₁ (arenaKick (idxFreeU hHc u) qc) = q * Real.sin (R * u))
    (hY' : ∀ u, arenaObs Y₂ (arenaKick (idxFreeU hHc u) qc) = q' * Real.sin (R' * u))
    (hA1 : 13 / 100 * R ≤ q * ((k : ℝ) / (1000 * ((m : ℝ) ^ 2 + (n : ℝ) ^ 2))))
    (hA2 : q * ((k : ℝ) / (1000 * ((m : ℝ) ^ 2 + (n : ℝ) ^ 2))) ≤ 37 / 100 * R)
    (hA1' : 13 / 100 * R' ≤ q' * ((k : ℝ) / (1000 * ((m : ℝ) ^ 2 + (n : ℝ) ^ 2))))
    (hA2' : q' * ((k : ℝ) / (1000 * ((m : ℝ) ^ 2 + (n : ℝ) ^ 2))) ≤ 37 / 100 * R')
    (hk5 : 5 ≤ k) (hm : 0 < m)
    (hn : 0 < n) (hmk : 100 * k ^ 3 ≤ m) (hnk : 100 * k ^ 3 ≤ n)
    (hmn : 7 * (m ^ 2 + n ^ 2) ≤ 3 * k * n ^ 2) (hmn' : m ≤ n) (hJ : 640000 * m ^ 3 ≤ J + 1)
    (hK : 640000 * n ^ 3 ≤ K + 1) {θ : ℝ} (hθ0 : 0 ≤ θ)
    (hθ1 : θ ≤ 1250 * (m : ℝ) ^ 2 * (Real.pi / 2 - 1 / (k : ℝ)))
    (e : ((ZMod (J + 1) × Fin 2) × C) × (ZMod (K + 1) × Fin 2) ≃ Fin (N + 1)) :
    ∃ U : Set (QuadSigma N), IsOpen U
      ∧ (twoStampStart qc hm hJ θ hn hK e) ∈ U
      ∧ ∀ z ∈ U,
        ∀ t, (1250 * ((m : ℝ) ^ 2 + (n : ℝ) ^ 2) * (Real.pi / 2 + 6 / (k : ℝ)) - θ) ≤ t →
        t ≤ (1250 * ((m : ℝ) ^ 2 + (n : ℝ) ^ 2) * (Real.pi / 2 + 8 / (k : ℝ)) - θ) →
        ∃ c c' : ℕ, z ∈ compatibleSet (twoClockReadout Hc Y₁ Y₂ m k hn hK
            (regionProj (farHalf (J + 1))) e).semantics
              [TickReadout.startFact (1 : Fin 4)
                  (1250 * ((m : ℝ) ^ 2 + (n : ℝ) ^ 2) * (Real.pi / 2 - 1 / (k : ℝ)) - θ) 0,
                TickReadout.startFact (1 : Fin 4)
                  (1250 * ((m : ℝ) ^ 2 + (n : ℝ) ^ 2) * (Real.pi / 2 + 6 / (k : ℝ)) - θ) 1,
                TickReadout.startFact (2 : Fin 4) t c,
                TickReadout.startFact (3 : Fin 4) t c']
          ∧ |(c : ℝ) * (2 * Real.pi)
              - R * (1250 * ((m : ℝ) ^ 2 + (n : ℝ) ^ 2) * (Real.pi / 2 - 1 / (k : ℝ)) - θ)|
            ≤ 2 * Real.pi * (3 * (101 / 100 * ((k : ℝ) / (1000 * ((m : ℝ) ^ 2 + (n : ℝ) ^ 2))))
              * ((1250 * ((m : ℝ) ^ 2 + (n : ℝ) ^ 2) * (Real.pi / 2 + 6 / (k : ℝ)) - θ)
                - (1250 * ((m : ℝ) ^ 2 + (n : ℝ) ^ 2) * (Real.pi / 2 - 1 / (k : ℝ)) - θ))
              + 7 / 2)
          ∧ |(c' : ℝ) * (2 * Real.pi)
              - R' * (1250 * ((m : ℝ) ^ 2 + (n : ℝ) ^ 2) * (Real.pi / 2 - 1 / (k : ℝ)) - θ)|
            ≤ 2 * Real.pi * (3 * (101 / 100 * ((k : ℝ) / (1000 * ((m : ℝ) ^ 2 + (n : ℝ) ^ 2))))
              * ((1250 * ((m : ℝ) ^ 2 + (n : ℝ) ^ 2) * (Real.pi / 2 + 6 / (k : ℝ)) - θ)
                - (1250 * ((m : ℝ) ^ 2 + (n : ℝ) ^ 2) * (Real.pi / 2 - 1 / (k : ℝ)) - θ))
              + 7 / 2) := by
  have hk : 2 ≤ k := by omega
  have hkr : (2 : ℝ) ≤ k := by exact_mod_cast hk
  have hk0 : (0 : ℝ) < k := by linarith
  have hmr : (0 : ℝ) < m := by exact_mod_cast hm
  have hnr : (0 : ℝ) < n := by exact_mod_cast hn
  have ha : (0 : ℝ) < (m : ℝ) ^ 2 := by positivity
  have hb : (0 : ℝ) < (n : ℝ) ^ 2 := by positivity
  have hS : (0 : ℝ) < ((m : ℝ) ^ 2 + (n : ℝ) ^ 2) := by positivity
  have hmnr : 7 * ((m : ℝ) ^ 2 + (n : ℝ) ^ 2) ≤ 3 * (k : ℝ) * (n : ℝ) ^ 2 := by
    exact_mod_cast hmn
  have hρ0 : (0 : ℝ) < ((k : ℝ) / (1000 * ((m : ℝ) ^ 2 + (n : ℝ) ^ 2))) := by positivity
  have hρe : -2 * (scaledTrainF_periodic
      ((k : ℝ) / (2000 * ((m : ℝ) ^ 2 + (n : ℝ) ^ 2)))).deriv_periodic.lift
      (0 : AddCircle (1 : ℝ)) = ((k : ℝ) / (1000 * ((m : ℝ) ^ 2 + (n : ℝ) ^ 2))) := by
    rw [scaledTrainF_deriv_lift_zero]
    field_simp
    ring
  obtain ⟨-, -, -, -, -, o6, o7, -, -, -, -, -, -, -⟩ :=
    releasedLate_times ha hb hkr hmnr
  obtain ⟨m1, m2, m3⟩ := releasedStamp_numbers θ ha hb hkr
  have hπ0 := Real.pi_pos
  have hπ1 := Real.pi_gt_d2
  have hH' := diracHam_isHermitian (L := J + 1) (fineHop m (J + 1)) 3
  have hPh : (regionProj (farHalf (J + 1))).IsHermitian :=
    regionProj_isHermitian (farHalf (J + 1))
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
            ⊗ₖ (1 : Matrix C C ℂ)
          + (1 : Matrix (ZMod (J + 1) × Fin 2) (ZMod (J + 1) × Fin 2) ℂ)
            ⊗ₖ Hc)
          ⊗ₖ (1 : Matrix (ZMod (K + 1) × Fin 2) (ZMod (K + 1) × Fin 2) ℂ)))
        (Matrix.reindex e e (((regionProj (farHalf (J + 1)))
            ⊗ₖ (1 : Matrix C C ℂ))
          ⊗ₖ (1 : Matrix (ZMod (K + 1) × Fin 2) (ZMod (K + 1) × Fin 2) ℂ)))
        (scaledTrainF_periodic (1 / (15000 * ((m : ℝ) ^ 2 + (n : ℝ) ^ 2))))
        (contDiff_scaledTrainF (1 / (15000 * ((m : ℝ) ^ 2 + (n : ℝ) ^ 2)))))
      (contMDiff_controlObs (Matrix.reindex e e
        ((1 : Matrix ((ZMod (J + 1) × Fin 2) × C)
          ((ZMod (J + 1) × Fin 2) × C) ℂ)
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
      (Matrix.reindex e e ((1 : Matrix ((ZMod (J + 1) × Fin 2) × C)
          ((ZMod (J + 1) × Fin 2) × C) ℂ)
        ⊗ₖ regionProj (aheadArc (K + 1) (Real.pi / 2) (14 / (k : ℝ)))))))
  have hGd0 := releasedDetectorObs_nonpos e
    (ι := (ZMod (J + 1) × Fin 2) × C)
    (Q := regionProj (aheadArc (K + 1) (Real.pi / 2) (14 / (k : ℝ))))
    fun p => arenaObs_one_kronecker_regionProj_nonneg _ p
  have hGdb := abs_releasedObs_le_two e
    (M := (1 : Matrix ((ZMod (J + 1) × Fin 2) × C)
          ((ZMod (J + 1) × Fin 2) × C) ℂ)
      ⊗ₖ regionProj (aheadArc (K + 1) (Real.pi / 2) (14 / (k : ℝ))))
    (fun p => abs_arenaObs_one_kronecker_regionProj_le_one _ p)
  have hKc :=
    (contMDiff_sectorEnergy (contMDiff_schrodingerHamiltonian (m := ∞)
      (Matrix.reindex e e (besideClockObs (ZMod (J + 1) × Fin 2)
        (ZMod (K + 1) × Fin 2) Y₁))))
  have hKb := abs_releasedObs_le_two e
    (M := besideClockObs (ZMod (J + 1) × Fin 2) (ZMod (K + 1) × Fin 2) Y₁)
    (fun p => abs_arenaObs_besideClockObs_le_one hU₁ p)
  have hKc' :=
    (contMDiff_sectorEnergy (contMDiff_schrodingerHamiltonian (m := ∞)
      (Matrix.reindex e e (besideClockObs (ZMod (J + 1) × Fin 2)
        (ZMod (K + 1) × Fin 2) Y₂))))
  have hKb' := abs_releasedObs_le_two e
    (M := besideClockObs (ZMod (J + 1) × Fin 2) (ZMod (K + 1) × Fin 2) Y₂)
    (fun p => abs_arenaObs_besideClockObs_le_one hU₂ p)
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
  have hWb' := abs_windowObs_le_two hw
    (fun x => by
      rw [abs_of_nonneg (arcWindow_nonneg _ _ _ _)]
      exact arcWindow_le_one _ _ _ _) hKb'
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
  have E1 : ∀ t : ℝ, stepShift hHs hGd hhd hcd (clockBaseStart qc hm hJ θ hn hK e) t
      = returnDetectorShift hH' hPh hHR
          (scaledTrainF_periodic (1 / (15000 * ((m : ℝ) ^ 2 + (n : ℝ) ^ 2)))) hhd
          (gateWindow (1 / 6) ((m : ℝ) ^ 2 / (375 * (k : ℝ) * ((m : ℝ) ^ 2 + (n : ℝ) ^ 2)))
          ((m : ℝ) ^ 2 / (7 * (k : ℝ) * ((m : ℝ) ^ 2 + (n : ℝ) ^ 2))) (4 / 5)) 1
          (regionProj (aheadArc (K + 1) (Real.pi / 2) (14 / (k : ℝ))))
          (chainRay (finePacket (L := J + 1) m θ) (finePacket_ne_zero_at hm hJ θ))
          (chainRay (finePacket (L := K + 1) n 0) (finePacket_ne_zero hn hK)) (1 / 6)
          (0 : AddCircle (1 : ℝ)) (0 : AddCircle (1 : ℝ)) t := fun t =>
    (stepShift_released e (kronecker_add_isHermitian hH' hHc)
      (kronecker_isHermitian hPh (Matrix.isHermitian_one :
        (1 : Matrix C C ℂ).IsHermitian))
      hHR
      (scaledTrainF_periodic (1 / (15000 * ((m : ℝ) ^ 2 + (n : ℝ) ^ 2))))
      (gateWindow_periodic (1 / 6) ((m : ℝ) ^ 2 / (375 * (k : ℝ) * ((m : ℝ) ^ 2 + (n : ℝ) ^ 2)))
          ((m : ℝ) ^ 2 / (7 * (k : ℝ) * ((m : ℝ) ^ 2 + (n : ℝ) ^ 2))) (4 / 5))
      hhd (contDiff_scaledTrainF _) (contDiff_gateWindow _ _ _ _) hcd 1
      (regionProj (aheadArc (K + 1) (Real.pi / 2) (14 / (k : ℝ))))
      (prodRay (chainRay (finePacket (L := J + 1) m θ) (finePacket_ne_zero_at hm hJ θ))
        (qc))
      (chainRay (finePacket (L := K + 1) n 0) (finePacket_ne_zero hn hK)) (1 / 6)
      (0 : AddCircle (1 : ℝ))
      ((((1 / 12 : ℝ) : ℝ) : AddCircle (1 : ℝ)), (0 : AddCircle (1 : ℝ)))
      (scaledTrainF_lift_zero _) t).trans
    (returnDetectorShift_kronecker_add hH' hPh hHc hHR _ hhd _ 1 _ _ _ _ _ _ _ t)
  have d0 := stepShift_zero hHs hGd hhd hcd (clockBaseStart qc hm hJ θ hn hK e)
  have E3 : ∀ t : ℝ, stampShift hHs hGd hKc hhd hcd hhc hcc hw hcw
        (clockTriStart qc hm hJ θ hn hK e) t
      = gatedSineShift (q * ((k : ℝ) / (1000 * ((m : ℝ) ^ 2 + (n : ℝ) ^ 2))))
        R
        (fun u => 1 - arcWindow (1 / 6) (7 / 30) (1 / 6)
          (1 / 12 + stepShift hHs hGd hhd hcd (clockBaseStart qc hm hJ θ hn hK e) u)) t :=
    fun t => by
      have h := stampShift_released_scaledSine e (kronecker_add_isHermitian hH' hHc)
        (kronecker_isHermitian hPh (Matrix.isHermitian_one :
          (1 : Matrix C C ℂ).IsHermitian))
        hHR
        (scaledTrainF_periodic (1 / (15000 * ((m : ℝ) ^ 2 + (n : ℝ) ^ 2))))
        (gateWindow_periodic (1 / 6) ((m : ℝ) ^ 2 / (375 * (k : ℝ) * ((m : ℝ) ^ 2 + (n : ℝ) ^ 2)))
          ((m : ℝ) ^ 2 / (7 * (k : ℝ) * ((m : ℝ) ^ 2 + (n : ℝ) ^ 2))) (4 / 5))
        hhd hhc hw (contDiff_scaledTrainF _) (contDiff_gateWindow _ _ _ _) hcd hcc hcw 1
        ((1 : Matrix _ _ ℂ) ⊗ₖ regionProj (aheadArc (K + 1) (Real.pi / 2) (14 / (k : ℝ))))
        (besideClockObs (ZMod (J + 1) × Fin 2) (ZMod (K + 1) × Fin 2) Y₁)
        (prodRay (chainRay (finePacket (L := J + 1) m θ) (finePacket_ne_zero_at hm hJ θ))
        (qc))
        (chainRay (finePacket (L := K + 1) n 0) (finePacket_ne_zero hn hK)) (1 / 6)
        (0 : AddCircle (1 : ℝ))
        (χ := ((((1 / 12 : ℝ) : ℝ) : AddCircle (1 : ℝ)), (0 : AddCircle (1 : ℝ))))
        (ψ := ((((1 / 12 : ℝ) : ℝ) : AddCircle (1 : ℝ)), (0 : AddCircle (1 : ℝ))))
        (scaledTrainF_lift_zero _) (scaledTrainF_lift_zero _)
        (R := R) (q := q)
        (fun u => (arenaObs_besideClockObs_anyRun hH' hPh _ hHc Y₁ _ u _ _ _).trans (hY u))
        (1 / 12) rfl t
      dsimp only at h
      rw [hρe] at h
      exact h
  have E3' : ∀ t : ℝ, stampShift hHs hGd hKc' hhd hcd hhc hcc hw hcw
        (clockTriStart qc hm hJ θ hn hK e) t
      = gatedSineShift (q' * ((k : ℝ) / (1000 * ((m : ℝ) ^ 2 + (n : ℝ) ^ 2))))
        R'
        (fun u => 1 - arcWindow (1 / 6) (7 / 30) (1 / 6)
          (1 / 12 + stepShift hHs hGd hhd hcd (clockBaseStart qc hm hJ θ hn hK e) u)) t :=
    fun t => by
      have h := stampShift_released_scaledSine e (kronecker_add_isHermitian hH' hHc)
        (kronecker_isHermitian hPh (Matrix.isHermitian_one :
          (1 : Matrix C C ℂ).IsHermitian))
        hHR
        (scaledTrainF_periodic (1 / (15000 * ((m : ℝ) ^ 2 + (n : ℝ) ^ 2))))
        (gateWindow_periodic (1 / 6) ((m : ℝ) ^ 2 / (375 * (k : ℝ) * ((m : ℝ) ^ 2 + (n : ℝ) ^ 2)))
          ((m : ℝ) ^ 2 / (7 * (k : ℝ) * ((m : ℝ) ^ 2 + (n : ℝ) ^ 2))) (4 / 5))
        hhd hhc hw (contDiff_scaledTrainF _) (contDiff_gateWindow _ _ _ _) hcd hcc hcw 1
        ((1 : Matrix _ _ ℂ) ⊗ₖ regionProj (aheadArc (K + 1) (Real.pi / 2) (14 / (k : ℝ))))
        (besideClockObs (ZMod (J + 1) × Fin 2) (ZMod (K + 1) × Fin 2) Y₂)
        (prodRay (chainRay (finePacket (L := J + 1) m θ) (finePacket_ne_zero_at hm hJ θ))
        (qc))
        (chainRay (finePacket (L := K + 1) n 0) (finePacket_ne_zero hn hK)) (1 / 6)
        (0 : AddCircle (1 : ℝ))
        (χ := ((((1 / 12 : ℝ) : ℝ) : AddCircle (1 : ℝ)), (0 : AddCircle (1 : ℝ))))
        (ψ := ((((1 / 12 : ℝ) : ℝ) : AddCircle (1 : ℝ)), (0 : AddCircle (1 : ℝ))))
        (scaledTrainF_lift_zero _) (scaledTrainF_lift_zero _)
        (R := R') (q := q')
        (fun u => (arenaObs_besideClockObs_anyRun hH' hPh _ hHc Y₂ _ u _ _ _).trans (hY' u))
        (1 / 12) rfl t
      dsimp only at h
      rw [hρe] at h
      exact h
  have hWc : Continuous fun u : ℝ => 1 - arcWindow (1 / 6) (7 / 30) (1 / 6)
      (1 / 12 + stepShift hHs hGd hhd hcd (clockBaseStart qc hm hJ θ hn hK e) u) :=
    continuous_const.sub (hcw.continuous.comp
      (continuous_const.add
        (continuous_stepShift_time hHs hGd hhd hcd (clockBaseStart qc hm hJ θ hn hK e))))
  obtain ⟨b1, b2, b3⟩ := released_arc_shift_bounds hk5 hm hn hmk hnk hmn hmn' hJ hK hθ0 hθ1
  have hbc : (1250 * ((m : ℝ) ^ 2 + (n : ℝ) ^ 2) * (Real.pi / 2 + 6 / (k : ℝ)) - θ)
      ≤ (1250 * ((m : ℝ) ^ 2 + (n : ℝ) ^ 2) * (Real.pi / 2 + 8 / (k : ℝ)) - θ) :=
    sub_le_sub_right m3 θ
  have hTAC : (1250 * ((m : ℝ) ^ 2 + (n : ℝ) ^ 2) * (Real.pi / 2 - 1 / (k : ℝ)) - θ)
      ≤ (1250 * ((m : ℝ) ^ 2 + (n : ℝ) ^ 2) * (Real.pi / 2 + 8 / (k : ℝ)) - θ) := hab.trans hbc
  have hmono := monotoneOn_stepShift hHs hGd hhd hcd hGd0
    (clockBaseStart qc hm hJ θ hn hK e) hneg.le
    (1250 * ((m : ℝ) ^ 2 + (n : ℝ) ^ 2) * (Real.pi / 2 + 8 / (k : ℝ)) - θ)
  have dm : ∀ a b : ℝ, 0 ≤ a → a ≤ b →
      b ≤ (1250 * ((m : ℝ) ^ 2 + (n : ℝ) ^ 2) * (Real.pi / 2 + 8 / (k : ℝ)) - θ) →
      stepShift hHs hGd hhd hcd (clockBaseStart qc hm hJ θ hn hK e) a
        ≤ stepShift hHs hGd hhd hcd (clockBaseStart qc hm hJ θ hn hK e) b := fun a b h1 h2 h3 =>
    hmono ⟨h1, h2.trans h3⟩ ⟨h1.trans h2, h3⟩ h2
  have dA : ∀ u, 0 ≤ u →
      u ≤ (1250 * ((m : ℝ) ^ 2 + (n : ℝ) ^ 2) * (Real.pi / 2 - 1 / (k : ℝ)) - θ) →
      0 ≤ stepShift hHs hGd hhd hcd (clockBaseStart qc hm hJ θ hn hK e) u
        ∧ stepShift hHs hGd hhd hcd (clockBaseStart qc hm hJ θ hn hK e) u ≤ 1 / 100 := by
    intro u h1 h2
    have e1 := dm 0 u le_rfl h1 (h2.trans hTAC)
    rw [d0] at e1
    exact ⟨e1, (dm u _ h1 h2 hTAC).trans ((E1 _).le.trans b1)⟩
  have dB : ∀ u, (1250 * ((m : ℝ) ^ 2 + (n : ℝ) ^ 2) * (Real.pi / 2 + 6 / (k : ℝ)) - θ) ≤ u →
      u ≤ (1250 * ((m : ℝ) ^ 2 + (n : ℝ) ^ 2) * (Real.pi / 2 + 8 / (k : ℝ)) - θ) →
      9 / 25 ≤ stepShift hHs hGd hhd hcd (clockBaseStart qc hm hJ θ hn hK e) u
        ∧ stepShift hHs hGd hhd hcd (clockBaseStart qc hm hJ θ hn hK e) u ≤ 17 / 20 := by
    intro u h1 h2
    have e1 : |stepShift hHs hGd hhd hcd (clockBaseStart qc hm hJ θ hn hK e) u
        - stepShift hHs hGd hhd hcd (clockBaseStart qc hm hJ θ hn hK e)
          (1250 * ((m : ℝ) ^ 2 + (n : ℝ) ^ 2) * (Real.pi / 2 + 6 / (k : ℝ)) - θ)|
        ≤ |hhd.deriv_periodic.lift (0 : AddCircle (1 : ℝ))|
          * (2 * (u - (1250 * ((m : ℝ) ^ 2 + (n : ℝ) ^ 2) * (Real.pi / 2 + 6 / (k : ℝ)) - θ))) :=
      abs_stepShift_sub_le hHs hGd hhd hcd hGdb (clockBaseStart qc hm hJ θ hn hK e) h1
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
  obtain ⟨τ, bd, hτ1, hbd0, hbd2, hz1⟩ := exists_mem_stampArrivalStarts hHs hGd hKc hhd hcd
    hhc hcc hw hcw (clockBaseStart qc hm hJ θ hn hK e)
    (ψ := ((((1 / 12 : ℝ) : ℝ) : AddCircle (1 : ℝ)), (0 : AddCircle (1 : ℝ))))
    (scaledTrainF_lift_zero _) (r₀ := 1 / 12) ⟨by norm_num, by norm_num⟩ rfl hta hab
    (hmono.mono (Icc_subset_Icc_right hbc))
    ((E1 _).trans_lt (lt_of_le_of_lt b1 (by norm_num)))
    (lt_of_lt_of_le (by norm_num) (b2.trans (E1 _).ge))
    (by linarith [(dB _ le_rfl hbc).2])
  obtain ⟨hopen2, hclosed2⟩ := gatedSine_swing_of_detector
    (D := fun t => stampShift hHs hGd hKc hhd hcd hhc hcc hw hcw
      (clockTriStart qc hm hJ θ hn hK e) t)
    (continuous_stepShift_time hHs hGd hhd hcd (clockBaseStart qc hm hJ θ hn hK e)) hR
    (mul_nonneg hq.le hρ0.le) E3 dA dB
  obtain ⟨hopen2', hclosed2'⟩ := gatedSine_swing_of_detector
    (D := fun t => stampShift hHs hGd hKc' hhd hcd hhc hcc hw hcw
      (clockTriStart qc hm hJ θ hn hK e) t)
    (continuous_stepShift_time hHs hGd hhd hcd (clockBaseStart qc hm hJ θ hn hK e)) hR'
    (mul_nonneg hq'.le hρ0.le) E3' dA dB
  have hvρ : 2 * |hhc.deriv_periodic.lift (0 : AddCircle (1 : ℝ))|
      < 101 / 100 * ((k : ℝ) / (1000 * ((m : ℝ) ^ 2 + (n : ℝ) ^ 2))) := by
    rw [hl', abs_neg, abs_of_pos (by positivity)]
    linarith
  exact twoStamp_open_starts_of_prepared hHs hGd hKc hKc' hhd hcd
    hhc hcc hhc hcc hw hcw hWb hWb' (clockBaseStart qc hm hJ θ hn hK e)
    (ψ := ((((1 / 12 : ℝ) : ℝ) : AddCircle (1 : ℝ)), (0 : AddCircle (1 : ℝ))))
    (ξ := ((((1 / 12 : ℝ) : ℝ) : AddCircle (1 : ℝ)), (0 : AddCircle (1 : ℝ))))
    (scaledTrainF_lift_zero _) (scaledTrainF_lift_zero _)
    (η := 1 / 200) (a := 1 / 12) (ζ := 1 / 200) (η' := 1 / 200) (a' := 1 / 12) (ζ' := 1 / 200)
    hR (div_pos (mul_pos hq hρ0) hR) le_rfl (by norm_num)
    hR' (div_pos (mul_pos hq' hρ0) hR') le_rfl (by norm_num)
    hτ1 hbd0 hbd2 hta hab hbc hopen2 hclosed2 hopen2' hclosed2' hz1
    hvρ ⟨1 / 12, ⟨by norm_num, by norm_num⟩, rfl⟩
    hvρ ⟨1 / 12, ⟨by norm_num, by norm_num⟩, rfl⟩
    (by norm_num) (by norm_num)
    (by linarith [(le_div_iff₀ hR).2 hA1]) (by linarith [(div_le_iff₀ hR).2 hA2]) (by norm_num)
    (by norm_num) (by norm_num)
    (by linarith [(le_div_iff₀ hR').2 hA1']) (by linarith [(div_le_iff₀ hR').2 hA2'])
    (by norm_num)

set_option synthInstance.maxSize 1024 in
/-- ★★★ **The arrival stops two counts of one clock, in one run.** The arena of UD-295 with
the clock's energy any Hermitian `Hc`, its ray any `qc`, and two observables `Y₁`, `Y₂` of
the clock with `Yᴴ Y = 1` that read `q sin(R u)` and `q' sin(R' u)` along the clock's free
run, with `13/100 ≤ q ρ/R ≤ 37/100` and the same for `q'`, `R'`, `ρ = k/(1000 (m² + n²))`
the rate of both stamps: there is an open set of starts of the whole arena, containing the
prepared start, such that from each of its starts, at every flow time `t` of
`[1250 (m² + n²)(π/2 + 6/k) − θ, 1250 (m² + n²)(π/2 + 8/k) − θ]`, there are numbers `c`,
`c'` for which "the detector has counted `0` at `t_a = 1250 (m² + n²)(π/2 − 1/k) − θ`", "the
detector has counted `1` at `1250 (m² + n²)(π/2 + 6/k) − θ`", "the first stamp has counted
`c` at `t`" and "the second stamp has counted `c'` at `t`" are recorded facts of the one
run, with `|2π c − R t_a| ≤ 61π` and `|2π c' − R' t_a| ≤ 61π`. -/
theorem released_twoStamps_open_starts {J K m n k : ℕ}
    {Hc : Matrix C C ℂ} (hHc : Hc.IsHermitian) (qc : GenArena C)
    {Y₁ Y₂ : Matrix C C ℂ} (hU₁ : Y₁ᴴ * Y₁ = 1) (hU₂ : Y₂ᴴ * Y₂ = 1)
    {R q R' q' : ℝ} (hR : 0 < R) (hq : 0 < q) (hR' : 0 < R') (hq' : 0 < q')
    (hY : ∀ u, arenaObs Y₁ (arenaKick (idxFreeU hHc u) qc) = q * Real.sin (R * u))
    (hY' : ∀ u, arenaObs Y₂ (arenaKick (idxFreeU hHc u) qc) = q' * Real.sin (R' * u))
    (hA1 : 13 / 100 * R ≤ q * ((k : ℝ) / (1000 * ((m : ℝ) ^ 2 + (n : ℝ) ^ 2))))
    (hA2 : q * ((k : ℝ) / (1000 * ((m : ℝ) ^ 2 + (n : ℝ) ^ 2))) ≤ 37 / 100 * R)
    (hA1' : 13 / 100 * R' ≤ q' * ((k : ℝ) / (1000 * ((m : ℝ) ^ 2 + (n : ℝ) ^ 2))))
    (hA2' : q' * ((k : ℝ) / (1000 * ((m : ℝ) ^ 2 + (n : ℝ) ^ 2))) ≤ 37 / 100 * R')
    (hk5 : 5 ≤ k) (hm : 0 < m)
    (hn : 0 < n) (hmk : 100 * k ^ 3 ≤ m) (hnk : 100 * k ^ 3 ≤ n)
    (hmn : 7 * (m ^ 2 + n ^ 2) ≤ 3 * k * n ^ 2) (hmn' : m ≤ n) (hJ : 640000 * m ^ 3 ≤ J + 1)
    (hK : 640000 * n ^ 3 ≤ K + 1) {θ : ℝ} (hθ0 : 0 ≤ θ)
    (hθ1 : θ ≤ 1250 * (m : ℝ) ^ 2 * (Real.pi / 2 - 1 / (k : ℝ)))
    (e : ((ZMod (J + 1) × Fin 2) × C) × (ZMod (K + 1) × Fin 2) ≃ Fin (N + 1)) :
    ∃ U : Set (QuadSigma N), IsOpen U
      ∧ (twoStampStart qc hm hJ θ hn hK e) ∈ U
      ∧ ∀ z ∈ U,
        ∀ t, (1250 * ((m : ℝ) ^ 2 + (n : ℝ) ^ 2) * (Real.pi / 2 + 6 / (k : ℝ)) - θ) ≤ t →
        t ≤ (1250 * ((m : ℝ) ^ 2 + (n : ℝ) ^ 2) * (Real.pi / 2 + 8 / (k : ℝ)) - θ) →
        ∃ c c' : ℕ, z ∈ compatibleSet (twoClockReadout Hc Y₁ Y₂ m k hn hK
            (regionProj (farHalf (J + 1))) e).semantics
              [TickReadout.startFact (1 : Fin 4)
                  (1250 * ((m : ℝ) ^ 2 + (n : ℝ) ^ 2) * (Real.pi / 2 - 1 / (k : ℝ)) - θ) 0,
                TickReadout.startFact (1 : Fin 4)
                  (1250 * ((m : ℝ) ^ 2 + (n : ℝ) ^ 2) * (Real.pi / 2 + 6 / (k : ℝ)) - θ) 1,
                TickReadout.startFact (2 : Fin 4) t c,
                TickReadout.startFact (3 : Fin 4) t c']
          ∧ |(c : ℝ) * (2 * Real.pi)
              - R * (1250 * ((m : ℝ) ^ 2 + (n : ℝ) ^ 2) * (Real.pi / 2 - 1 / (k : ℝ)) - θ)|
            ≤ 61 * Real.pi
          ∧ |(c' : ℝ) * (2 * Real.pi)
              - R' * (1250 * ((m : ℝ) ^ 2 + (n : ℝ) ^ 2) * (Real.pi / 2 - 1 / (k : ℝ)) - θ)|
            ≤ 61 * Real.pi := by
  have hkr : (2 : ℝ) ≤ k := by exact_mod_cast (by omega : 2 ≤ k)
  have hmr : (0 : ℝ) < m := by exact_mod_cast hm
  have hnr : (0 : ℝ) < n := by exact_mod_cast hn
  have ha : (0 : ℝ) < (m : ℝ) ^ 2 := by positivity
  have hb : (0 : ℝ) < (n : ℝ) ^ 2 := by positivity
  obtain ⟨-, m2, -⟩ := releasedStamp_numbers θ ha hb hkr
  have hπ0 := Real.pi_pos
  obtain ⟨U, hU, hx, hsub⟩ := released_twoStamps_open_starts_aux hHc qc hU₁ hU₂ hR hq hR' hq'
    hY hY' hA1 hA2 hA1' hA2' hk5 hm hn hmk hnk hmn hmn' hJ hK hθ0 hθ1 e
  refine ⟨U, hU, hx, fun z hz t h1 h2 => ?_⟩
  obtain ⟨c, c', hc, hbd, hbd'⟩ := hsub z hz t h1 h2
  refine ⟨c, c', hc, ?_, ?_⟩
  · rw [m2] at hbd
    have hA := abs_le.1 hbd
    rw [abs_le]
    constructor <;> linarith [hA.1, hA.2]
  · rw [m2] at hbd'
    have hA := abs_le.1 hbd'
    rw [abs_le]
    constructor <;> linarith [hA.1, hA.2]

end Instance


/-! ### Two clocks side by side as one clock with two observables -/

section TwoClocks

variable {CA CB : Type*} [Fintype CA] [DecidableEq CA] [Fintype CB] [DecidableEq CB]
  {HA : Matrix CA CA ℂ} {HB : Matrix CB CB ℂ}

/-- ★ **An observable of the first of two clocks side by side**, along their free run from a
product ray, is its value along the first clock's own free run. -/
theorem arenaObs_kronecker_one_composite_run (hHA : HA.IsHermitian) (hHB : HB.IsHermitian)
    (YA : Matrix CA CA ℂ) (u : ℝ) (qA : GenArena CA) (qB : GenArena CB) :
    arenaObs (YA ⊗ₖ (1 : Matrix CB CB ℂ))
        (arenaKick (idxFreeU (compositeH_isHermitian hHA hHB) u) (prodRay qA qB))
      = arenaObs YA (arenaKick (idxFreeU hHA u) qA) := by
  rw [arenaKick_idxFreeU_composite hHA hHB, arenaObs_kronecker_one]

/-- ★ **An observable of the second of two clocks side by side**, along their free run from
a product ray, is its value along the second clock's own free run. -/
theorem arenaObs_one_kronecker_composite_run (hHA : HA.IsHermitian) (hHB : HB.IsHermitian)
    (YB : Matrix CB CB ℂ) (u : ℝ) (qA : GenArena CA) (qB : GenArena CB) :
    arenaObs ((1 : Matrix CA CA ℂ) ⊗ₖ YB)
        (arenaKick (idxFreeU (compositeH_isHermitian hHA hHB) u) (prodRay qA qB))
      = arenaObs YB (arenaKick (idxFreeU hHB u) qB) := by
  rw [arenaKick_idxFreeU_composite hHA hHB, arenaObs_one_kronecker]

theorem kronecker_one_conjTranspose_mul_self {YA : Matrix CA CA ℂ} (h : YAᴴ * YA = 1) :
    (YA ⊗ₖ (1 : Matrix CB CB ℂ))ᴴ * (YA ⊗ₖ (1 : Matrix CB CB ℂ)) = 1 := by
  rw [Matrix.conjTranspose_kronecker, Matrix.conjTranspose_one, ← Matrix.mul_kronecker_mul, h,
    one_mul, Matrix.one_kronecker_one]

theorem one_kronecker_conjTranspose_mul_self {YB : Matrix CB CB ℂ} (h : YBᴴ * YB = 1) :
    ((1 : Matrix CA CA ℂ) ⊗ₖ YB)ᴴ * ((1 : Matrix CA CA ℂ) ⊗ₖ YB) = 1 := by
  rw [Matrix.conjTranspose_kronecker, Matrix.conjTranspose_one, ← Matrix.mul_kronecker_mul, h,
    one_mul, Matrix.one_kronecker_one]

end TwoClocks

/-! ### The placed clock and the device with momentum, in one run -/

section OneRun

variable {N : ℕ} {S : Type*} [Fintype S] [DecidableEq S] [Nonempty S]

set_option synthInstance.maxSize 1024 in
/-- ★★★ **One record stops two counts, and the two counts satisfy the boost.** One arena:
the event carrier, the return carrier, and beside them two clocks that are coupled to
nothing but their stamps: a clock of two levels with the rate `Δ = k/(250 (m² + n²))`
placed on a site `s₀`, and UA-12's device with the rest energies `4a`, `4a + Δ` on a ring of
twelve sites with the hop `3a`, with one step of momentum. Each has a stamp, a pointer
driven by its quadrature through the same window of the detector's angle. There is an open
set of starts of the whole arena, of positive measure, around the prepared start, such that
in the run from each of its starts, at every flow time `t` of the window: "the detector has
counted `0` at `t_a`", "the detector has counted `1` at `t_b`", "the placed clock's stamp has
counted `c` at `t`" and "the device's stamp has counted `c'` at `t`" are recorded facts of
the one run; `c ≥ 5k/8 − 31`; and `2π c'` is within `122π + (Δ/(5a)) 2π c` of the time
coordinate of the boost by `3/5` of `(2π c, (3/5) 2π c)`. -/
theorem released_placedClock_deviceClock_oneRun_boost {J K m n k : ℕ} {a : ℝ} (s₀ : S)
    (hk5 : 5 ≤ k) (hm : 0 < m)
    (hn : 0 < n) (hmk : 100 * k ^ 3 ≤ m) (hnk : 100 * k ^ 3 ≤ n)
    (hmn : 7 * (m ^ 2 + n ^ 2) ≤ 3 * k * n ^ 2) (hmn' : m ≤ n) (hJ : 640000 * m ^ 3 ≤ J + 1)
    (hK : 640000 * n ^ 3 ≤ K + 1) {θ : ℝ} (hθ0 : 0 ≤ θ)
    (hθ1 : θ ≤ 1250 * (m : ℝ) ^ 2 * (Real.pi / 2 - 1 / (k : ℝ)))
    (ha : (k : ℝ) / (250 * ((m : ℝ) ^ 2 + (n : ℝ) ^ 2)) ≤ a)
    (h0 : (0 : ℝ) < 4 * a)
    (h1 : (0 : ℝ) < 4 * a + (k : ℝ) / (250 * ((m : ℝ) ^ 2 + (n : ℝ) ^ 2)))
    (e : ((ZMod (J + 1) × Fin 2) × ((S × Fin 2) × ((ZMod (11 + 1) × Fin 2) × Fin 2)))
      × (ZMod (K + 1) × Fin 2) ≃ Fin (N + 1)) :
    ∃ U : Set (QuadSigma N), IsOpen U
      ∧ twoStampStart (prodRay (placedClockRay s₀)
          (deviceModeRay (M := 11) (J := 3 * a) h0 h1 1)) hm hJ θ hn hK e ∈ U
      ∧ 0 < (((echoVolume N).prod (volume : Measure KTorus)).prod
          (volume : Measure KTorus)) U
      ∧ ∀ z ∈ U,
        ∀ t, (1250 * ((m : ℝ) ^ 2 + (n : ℝ) ^ 2) * (Real.pi / 2 + 6 / (k : ℝ)) - θ) ≤ t →
        t ≤ (1250 * ((m : ℝ) ^ 2 + (n : ℝ) ^ 2) * (Real.pi / 2 + 8 / (k : ℝ)) - θ) →
        ∃ c c' : ℕ,
          z ∈ compatibleSet (twoClockReadout
              (compositeH (placedClockH S ((k : ℝ) / (250 * ((m : ℝ) ^ 2 + (n : ℝ) ^ 2))))
                (deviceHam (L := 11 + 1) (3 * a) (4 * a)
                  (4 * a + (k : ℝ) / (250 * ((m : ℝ) ^ 2 + (n : ℝ) ^ 2)))))
              (((1 : Matrix S S ℂ) ⊗ₖ tickClockY)
                ⊗ₖ (1 : Matrix ((ZMod (11 + 1) × Fin 2) × Fin 2)
                  ((ZMod (11 + 1) × Fin 2) × Fin 2) ℂ))
              ((1 : Matrix (S × Fin 2) (S × Fin 2) ℂ)
                ⊗ₖ ((1 : Matrix (ZMod (11 + 1) × Fin 2) (ZMod (11 + 1) × Fin 2) ℂ)
                  ⊗ₖ tickClockY))
              m k hn hK (regionProj (farHalf (J + 1))) e).semantics
              [TickReadout.startFact (1 : Fin 4)
                  (1250 * ((m : ℝ) ^ 2 + (n : ℝ) ^ 2) * (Real.pi / 2 - 1 / (k : ℝ)) - θ) 0,
                TickReadout.startFact (1 : Fin 4)
                  (1250 * ((m : ℝ) ^ 2 + (n : ℝ) ^ 2) * (Real.pi / 2 + 6 / (k : ℝ)) - θ) 1,
                TickReadout.startFact (2 : Fin 4) t c,
                TickReadout.startFact (3 : Fin 4) t c']
          ∧ 5 * (k : ℝ) / 8 - 31 ≤ (c : ℝ)
          ∧ |(c' : ℝ) * (2 * Real.pi)
              - (lorentzBoost 1 (3 / 5)
                  ((c : ℝ) * (2 * Real.pi), 3 / 5 * ((c : ℝ) * (2 * Real.pi)))).1|
            ≤ 122 * Real.pi
              + (k : ℝ) / (250 * ((m : ℝ) ^ 2 + (n : ℝ) ^ 2)) / (5 * a)
                * ((c : ℝ) * (2 * Real.pi)) := by
  have hkr : (5 : ℝ) ≤ k := by exact_mod_cast hk5
  have hk0 : (0 : ℝ) < k := by linarith
  have hmr : (0 : ℝ) < m := by exact_mod_cast hm
  have hnr : (0 : ℝ) < n := by exact_mod_cast hn
  have ha2 : (0 : ℝ) < (m : ℝ) ^ 2 := by positivity
  have hab : (m : ℝ) ^ 2 ≤ (n : ℝ) ^ 2 :=
    pow_le_pow_left₀ hmr.le (by exact_mod_cast hmn') 2
  have hS : (0 : ℝ) < (m : ℝ) ^ 2 + (n : ℝ) ^ 2 := by positivity
  have hΔ : (0 : ℝ) < (k : ℝ) / (250 * ((m : ℝ) ^ 2 + (n : ℝ) ^ 2)) := by positivity
  have hπ := Real.pi_gt_three
  obtain ⟨es1, hq, hA1, hA2, hRΔ, hlam⟩ := deviceExample_range hΔ ha
  have eρ : (k : ℝ) / (1000 * ((m : ℝ) ^ 2 + (n : ℝ) ^ 2))
      = (k : ℝ) / (250 * ((m : ℝ) ^ 2 + (n : ℝ) ^ 2)) / 4 := by
    field_simp
    ring
  have hR' := levelClockRate_pos h0
    (by linarith : 4 * a < 4 * a + (k : ℝ) / (250 * ((m : ℝ) ^ 2 + (n : ℝ) ^ 2))) (3 * a)
  have hHA := placedClockH_isHermitian (S := S)
    ((k : ℝ) / (250 * ((m : ℝ) ^ 2 + (n : ℝ) ^ 2)))
  have hHB := deviceHam_isHermitian (L := 11 + 1) (3 * a) (4 * a)
    (4 * a + (k : ℝ) / (250 * ((m : ℝ) ^ 2 + (n : ℝ) ^ 2)))
  obtain ⟨U, hU, hx, hsub⟩ := released_twoStamps_open_starts
    (compositeH_isHermitian hHA hHB)
    (prodRay (placedClockRay s₀) (deviceModeRay (M := 11) (J := 3 * a) h0 h1 1))
    (Y₁ := ((1 : Matrix S S ℂ) ⊗ₖ tickClockY)
      ⊗ₖ (1 : Matrix ((ZMod (11 + 1) × Fin 2) × Fin 2) ((ZMod (11 + 1) × Fin 2) × Fin 2) ℂ))
    (Y₂ := (1 : Matrix (S × Fin 2) (S × Fin 2) ℂ)
      ⊗ₖ ((1 : Matrix (ZMod (11 + 1) × Fin 2) (ZMod (11 + 1) × Fin 2) ℂ) ⊗ₖ tickClockY))
    (kronecker_one_conjTranspose_mul_self
      (one_kronecker_conjTranspose_mul_self tickClockY_conjTranspose_mul_self))
    (one_kronecker_conjTranspose_mul_self
      (one_kronecker_conjTranspose_mul_self tickClockY_conjTranspose_mul_self))
    (R := (k : ℝ) / (250 * ((m : ℝ) ^ 2 + (n : ℝ) ^ 2))) (q := 1)
    (R' := levelClockRate (4 * a) (4 * a + (k : ℝ) / (250 * ((m : ℝ) ^ 2 + (n : ℝ) ^ 2)))
      (3 * a))
    hΔ one_pos hR' hq
    (fun u => by
      rw [arenaObs_kronecker_one_composite_run hHA hHB,
        arenaKick_placedClockRay ((k : ℝ) / (250 * ((m : ℝ) ^ 2 + (n : ℝ) ^ 2))) u s₀,
        arenaObs_one_kronecker, arenaObs_tickClockY, one_mul])
    (fun u => by
      rw [arenaObs_one_kronecker_composite_run hHA hHB,
        arenaObs_quadrature_deviceModeRay_run h0 h1 1 u, es1])
    (by rw [one_mul, eρ]; linarith) (by rw [one_mul, eρ]; linarith)
    (by rw [eρ]; exact hA1) (by rw [eρ]; exact hA2) hk5 hm hn hmk hnk hmn hmn' hJ hK hθ0 hθ1 e
  have i1 := isOpenPosMeasure_twoStampMeasure N
  refine ⟨U, hU, hx, hU.measure_pos _ ⟨_, hx⟩, fun z hz t t1 t2 => ?_⟩
  obtain ⟨c, c', hc, hb, hb'⟩ := hsub z hz t t1 t2
  refine ⟨c, c', hc, ?_⟩
  have hge := rate_mul_readingTime_ge ha2 hab (by linarith : (1 : ℝ) ≤ k) hθ1
  obtain ⟨b1, b2⟩ := abs_le.1 hb
  have hC0 : (0 : ℝ) ≤ (c : ℝ) * (2 * Real.pi) := by positivity
  have key := abs_phase_sub_dilated_le hΔ hC0 hb hb' hR'.le hRΔ hlam
  constructor
  · have h2 : (5 * (k : ℝ) / 8 - 31) * (2 * Real.pi) ≤ (c : ℝ) * (2 * Real.pi) := by
      nlinarith
    exact le_of_mul_le_mul_right h2 (by positivity)
  · rw [lorentzBoost_three_fifths]
    refine key.trans (le_of_eq ?_)
    ring

end OneRun


end CSD.RecordLayer

end
