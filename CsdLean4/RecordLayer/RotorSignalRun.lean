/-
Copyright (c) 2026 Zayn Blore. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zayn Blore
-/
module

public import CsdLean4.RecordLayer.RotorCascade

/-!
# Three signals between two observers in relative motion, on one arena

**Category:** 7-SigmaLayer (the record layer). BACKLOG #447, RS8 ("Operational reconstruction of
coordinates"), the two links owed after UD-400: three events read by two observers in relative
motion on one arena, and a count brought by a carrier that the event launches and held by a
pointer. Criteria 1, 2, 5 and 7 of `specs/future-work.md` §9.6 together, in the case stated under
"Exact scope". No new assumption. Plan row UD-401 of `specs/unified-record-spacetime-plan.md`.

The arena is the cascade of `RecordLayer/RotorCascade.lean` with thirteen pointers and one energy
that does not depend on time. A place is the moving angle of a pointer. Pointer `0` is observer
`A`'s dial. Pointers `1` and `2` are fast clocks, one for each observer. Pointer `3` is the place
of observer `B`, who moves away from `A` at the rate `1/2`. Pointers `4`, `5`, `6` are three
signals: each leaves `A` at the rate `2` when the dial passes its mark. Pointers `7`, `8`, `9` are
`B`'s arrival records: each is driven while its signal is in a window just ahead of `B`. Pointers
`10`, `11`, `12` are clocks at `B` that run until their signal's arrival record moves.

* `sigW`, `arrW`, `latW`, ★ `arrWin_coe` — the windows; a window of the difference of two angles
  is a smooth function of the two angles;
* `rotG`, `contMDiff_rotG`, `rotA`, `rotStart`, `rotFlow`;
* ★★★ `rot_pointers` — **the thirteen pointers in closed form at every flow time**;
* ★ `sigJ_linear`, ★ `sigPos_eq`, `sigT`, ★ `arrAng_early`, ★★ `arrAng_late` — the timeline: a
  signal's place, the time it reaches `B`, and the arrival record's angle as one function of the
  time since the arrival;
* ★★ `sig_firstDisplay`, ★★ `arr_firstDisplay` — the exact first displays;
* ★ `latD_early`, ★★ `latD_hold` — the latched clock runs until the arrival and is then stopped;
* `rotDyn`, `rotRead`, ★★ `rot_emit_firstDisplay`, ★★ `rot_arr_firstDisplay`,
  ★★ `rot_clock_count`, ★★ `rot_held_count`, `rot_emit_times`, `rot_predict_three`;
* ★★★ `rotor_signal_run` — **each arrival record first displays at `4/3` of its signal's first
  display plus one constant; the two clocks' counts at those first displays are recorded facts,
  and `B`'s count at the third arrival, predicted from the first two signals, is within
  `6 (2 + 8ρ/3)` of the recorded one for every `R ≥ 40`.** The factor `4/3` is `2 / (2 − 1/2)`;
* ★★★ `rotor_signal_held` — **the same with `B`'s counts held by the latched clocks**: one number
  is the recorded count at every flow time of an interval after the arrival.

The counts are of the order of `R` and the error does not grow with `R`, so the relative error
tends to `0` along the family `R → ∞`.

## Exact scope

* **The motion is Galilean.** The signals move at the rate `2` on the circle whatever `B` does,
  and the factor `4/3` is the classical one for a receiver that recedes. There is no time
  dilation: the ratio `ρ` of the two clocks' rates is supplied. This run is not evidence for the
  Lorentz form; it shows that records made by one energy satisfy the hypothesis of the
  reconstruction for two observers who move apart.
* **The places are pointer angles**, not places of Σ's landscape as in the site modules, and the
  signals are pointers, not packets on `ℂℙᴺ`. The carrier factor is a single point (`N = 0`).
* **The rates `1/2`, `2`, `3`, the marks `1/10`, `2/10`, `3/10` and `B`'s start are supplied.**
* **One start.** The theorems are for the start `rotStart`, whose conserved angles are zeros of
  the profile. No open set of starts is treated.
* **Signals go one way.** `A` has no record of the arrivals, so `A` assigns them no coordinates;
  what is tested is the one affine relation between `A`'s emission counts and `B`'s arrival
  counts.
* **A count is held for a finite time**: from `1/6` after the arrival to `59/100` after the mark,
  while the signal is still running. The three intervals have no flow time in common.
* In `rotor_signal_run` the emission counts, and in `rotor_signal_held` also, are `A`'s clock
  read at the flow time of the signal's first display; `A`'s count is not held by a pointer.
-/

@[expose] public section

noncomputable section

open CSD.SigmaLayer CSD.LF4 Projectivization MeasureTheory Set
open scoped Manifold ContDiff Matrix LinearAlgebra.Projectivization Topology

namespace CSD.RecordLayer

/-! ### The windows -/

/-- The emission window as a function of the dial's angle less the mark: `0` up to the mark,
`1` from `1/100` after it to `59/100` after it. -/
def sigW : ℝ → ℝ := arcWindow (3 / 10) (3 / 10) (29 / 100)

/-- The emission window of signal `k`, with the mark `μ`. -/
def sigWk (μ : ℝ) : ℝ → ℝ := arcWindow (3 / 10 + μ) (3 / 10) (29 / 100)

theorem sigWk_eq (μ x : ℝ) : sigWk μ x = sigW (x - μ) := by
  unfold sigWk sigW arcWindow
  rw [show 2 * Real.pi * (x - (3 / 10 + μ)) = 2 * Real.pi * (x - μ - 3 / 10) by ring]

/-- The arrival window, of the signal's place less the receiver's: `1` for a lead between
`1/20` and `1/4`, `0` for a lead between `3/10` and `1`. -/
def arrW : ℝ → ℝ := arcWindow (3 / 20) (3 / 20) (1 / 10)

theorem periodic_cosShift (s : ℝ) :
    Function.Periodic (fun x : ℝ => Real.cos (2 * Real.pi * (x + s))) 1 :=
  fun x => by
    show Real.cos (2 * Real.pi * (x + 1 + s)) = Real.cos (2 * Real.pi * (x + s))
    rw [show 2 * Real.pi * (x + 1 + s) = 2 * Real.pi * (x + s) + 2 * Real.pi by ring,
      Real.cos_add_two_pi]

theorem periodic_sinShift (s : ℝ) :
    Function.Periodic (fun x : ℝ => Real.sin (2 * Real.pi * (x + s))) 1 :=
  fun x => by
    show Real.sin (2 * Real.pi * (x + 1 + s)) = Real.sin (2 * Real.pi * (x + s))
    rw [show 2 * Real.pi * (x + 1 + s) = 2 * Real.pi * (x + s) + 2 * Real.pi by ring,
      Real.sin_add_two_pi]

theorem contDiff_cosShift (s : ℝ) : ContDiff ℝ ∞ fun x : ℝ => Real.cos (2 * Real.pi * (x + s)) :=
  Real.contDiff_cos.comp (contDiff_const.mul (contDiff_id.add contDiff_const))

theorem contDiff_sinShift (s : ℝ) : ContDiff ℝ ∞ fun x : ℝ => Real.sin (2 * Real.pi * (x + s)) :=
  Real.contDiff_sin.comp (contDiff_const.mul (contDiff_id.add contDiff_const))

/-- The arrival window as a function of the cosine of the lead less its centre. -/
def arrPhi (y : ℝ) : ℝ :=
  Real.smoothTransition ((y - Real.cos (2 * Real.pi * (3 / 20)))
    / (Real.cos (2 * Real.pi * (1 / 10)) - Real.cos (2 * Real.pi * (3 / 20))))

theorem contDiff_arrPhi : ContDiff ℝ ∞ arrPhi :=
  Real.smoothTransition.contDiff.comp ((contDiff_id.sub contDiff_const).div_const _)

/-- **The arrival window of two angles**: a smooth function of the signal's angle and the
receiver's angle that is the window `arrW` of their difference. -/
def arrWin (θ φ : AddCircle (1 : ℝ)) : ℝ :=
  arrPhi ((periodic_cosShift 0).lift θ * (periodic_cosShift (3 / 20)).lift φ
    + (periodic_sinShift 0).lift θ * (periodic_sinShift (3 / 20)).lift φ)

/-- ★ **The window of two angles is the window of their difference.** -/
theorem arrWin_coe (s p : ℝ) :
    arrWin ((s : ℝ) : AddCircle (1 : ℝ)) ((p : ℝ) : AddCircle (1 : ℝ)) = arrW (s - p) := by
  unfold arrWin arrW arcWindow arrPhi
  rw [Function.Periodic.lift_coe, Function.Periodic.lift_coe, Function.Periodic.lift_coe,
    Function.Periodic.lift_coe]
  show Real.smoothTransition ((Real.cos (2 * Real.pi * (s + 0))
        * Real.cos (2 * Real.pi * (p + 3 / 20))
      + Real.sin (2 * Real.pi * (s + 0)) * Real.sin (2 * Real.pi * (p + 3 / 20))
      - Real.cos (2 * Real.pi * (3 / 20)))
    / (Real.cos (2 * Real.pi * (1 / 10)) - Real.cos (2 * Real.pi * (3 / 20)))) = _
  rw [← Real.cos_sub, show 2 * Real.pi * (s + 0) - 2 * Real.pi * (p + 3 / 20)
    = 2 * Real.pi * (s - p - 3 / 20) by ring]

theorem sigWk_periodic (μ : ℝ) : Function.Periodic (sigWk μ) 1 := arcWindow_periodic _ _ _

theorem contDiff_sigWk (μ : ℝ) : ContDiff ℝ ∞ (sigWk μ) := contDiff_arcWindow _ _ _

/-- The latch window, of an arrival record's angle: `1` within `1/100` of its start `1/12`,
`0` once it has moved by between `2/5` and `3/5`. -/
def latW : ℝ → ℝ := arcWindow (1 / 12) (2 / 5) (1 / 100)

theorem latW_periodic : Function.Periodic latW 1 := arcWindow_periodic _ _ _

theorem contDiff_latW : ContDiff ℝ ∞ latW := contDiff_arcWindow _ _ _

/-! ### The arena: thirteen rotors under one energy -/

/-- **The rates of the twelve added pointers**, each a function of the earlier ones.
Pointer `0` is `A`'s dial (rate `1`). Pointers `1` and `2` are the two fast clocks (rates `R`
and `ρ R`). Pointer `3` is the place of observer `B` (rate `1/2`). Pointers `4`, `5`, `6` are
the places of three signals: each moves at the rate `2` while the dial is past its mark.
Pointers `7`, `8`, `9` are `B`'s arrival records: each is driven at the rate `3` while its
signal leads `B` by an amount in the arrival window. Pointers `10`, `11`, `12` are `B`'s latched
clocks: each runs at the rate `ρ R` while its arrival record is at its start. -/
def rotG (R ρ : ℝ) : ∀ j, Tower 0 j → ℝ
  | 0 => fun _ => R
  | 1 => fun _ => ρ * R
  | 2 => fun _ => 1 / 2
  | 3 => fun z => 2 * (sigWk_periodic (1 / 10)).lift (towerPointers 0 3 z 0).1
  | 4 => fun z => 2 * (sigWk_periodic (2 / 10)).lift (towerPointers 0 4 z 0).1
  | 5 => fun z => 2 * (sigWk_periodic (3 / 10)).lift (towerPointers 0 5 z 0).1
  | 6 => fun z => 3 * arrWin (towerPointers 0 6 z 4).1 (towerPointers 0 6 z 3).1
  | 7 => fun z => 3 * arrWin (towerPointers 0 7 z 5).1 (towerPointers 0 7 z 3).1
  | 8 => fun z => 3 * arrWin (towerPointers 0 8 z 6).1 (towerPointers 0 8 z 3).1
  | 9 => fun z => ρ * R * latW_periodic.lift (towerPointers 0 9 z 7).1
  | 10 => fun z => ρ * R * latW_periodic.lift (towerPointers 0 10 z 8).1
  | 11 => fun z => ρ * R * latW_periodic.lift (towerPointers 0 11 z 9).1
  | _ + 12 => fun _ => 0

theorem contMDiff_arrWin_pointers (j : ℕ) (i i' : Fin (j + 1)) :
    ContMDiff 𝓘(ℝ, TModel 0 j) 𝓘(ℝ, ℝ) ∞
      (fun z : Tower 0 j => 3 * arrWin (towerPointers 0 j z i).1 (towerPointers 0 j z i').1) :=
  contMDiff_const.mul (contDiff_arrPhi.contMDiff.comp
    (((contMDiff_pointerLift (periodic_cosShift 0) (contDiff_cosShift 0) j i).mul
        (contMDiff_pointerLift (periodic_cosShift (3 / 20)) (contDiff_cosShift _) j i')).add
      ((contMDiff_pointerLift (periodic_sinShift 0) (contDiff_sinShift 0) j i).mul
        (contMDiff_pointerLift (periodic_sinShift (3 / 20)) (contDiff_sinShift _) j i'))))

theorem contMDiff_rotG (R ρ : ℝ) :
    ∀ j, ContMDiff 𝓘(ℝ, TModel 0 j) 𝓘(ℝ, ℝ) ∞ (rotG R ρ j)
  | 0 => contMDiff_const
  | 1 => contMDiff_const
  | 2 => contMDiff_const
  | 3 => contMDiff_const.mul (contMDiff_pointerLift (sigWk_periodic _) (contDiff_sigWk _) 3 0)
  | 4 => contMDiff_const.mul (contMDiff_pointerLift (sigWk_periodic _) (contDiff_sigWk _) 4 0)
  | 5 => contMDiff_const.mul (contMDiff_pointerLift (sigWk_periodic _) (contDiff_sigWk _) 5 0)
  | 6 => contMDiff_arrWin_pointers 6 4 3
  | 7 => contMDiff_arrWin_pointers 7 5 3
  | 8 => contMDiff_arrWin_pointers 8 6 3
  | 9 => contMDiff_const.mul (contMDiff_pointerLift latW_periodic contDiff_latW 9 7)
  | 10 => contMDiff_const.mul (contMDiff_pointerLift latW_periodic contDiff_latW 10 8)
  | 11 => contMDiff_const.mul (contMDiff_pointerLift latW_periodic contDiff_latW 11 9)
  | _ + 12 => contMDiff_const

/-- The place of the signal with mark `μ`, as an angle: `1/12` plus twice the time for which
the dial has been past the mark. -/
def sigPos (μ t : ℝ) : ℝ := 1 / 12 + 2 * ∫ u in (0 : ℝ)..t, sigWk μ u

/-- The place of observer `B`: it starts `1/5` ahead of `A` and moves at the rate `1/2`. -/
def recPos (t : ℝ) : ℝ := 1 / 12 + 1 / 5 + 1 / 2 * t

/-- The angle of `B`'s arrival record of the signal with mark `μ`. -/
def arrAng (μ t : ℝ) : ℝ := 1 / 12 + 3 * ∫ u in (0 : ℝ)..t, arrW (sigPos μ u - recPos u)

/-- The angle of the latched clock of the signal with mark `μ`, running at the rate `r`. -/
def latAng (r μ t : ℝ) : ℝ := 1 / 12 + r * ∫ u in (0 : ℝ)..t, latW (arrAng μ u)

/-- **The moving angles of the thirteen pointers along the run.** -/
def rotA (R ρ : ℝ) : ℕ → ℝ → ℝ
  | 0 => fun t => t
  | 1 => fun t => 1 / 12 + R * t
  | 2 => fun t => 1 / 12 + ρ * R * t
  | 3 => recPos
  | 4 => sigPos (1 / 10)
  | 5 => sigPos (2 / 10)
  | 6 => sigPos (3 / 10)
  | 7 => arrAng (1 / 10)
  | 8 => arrAng (2 / 10)
  | 9 => arrAng (3 / 10)
  | 10 => latAng (ρ * R) (1 / 10)
  | 11 => latAng (ρ * R) (2 / 10)
  | 12 => latAng (ρ * R) (3 / 10)
  | _ + 13 => fun _ => 0

/-- The pointers' starts: the moving angle at time `0`, the conserved angle `0`. -/
def rotPsi (R ρ : ℝ) (j : ℕ) : KTorus :=
  (((rotA R ρ j 0 : ℝ) : AddCircle (1 : ℝ)), ((0 : ℝ) : AddCircle (1 : ℝ)))

/-- **The start of the run.** -/
def rotStart (R ρ : ℝ) (x : CPN 1) : Tower 0 12 := gatedStart 0 12 x (rotPsi R ρ)

/-- **The flow of the thirteen rotors.** -/
def rotFlow (R ρ : ℝ) (n : ℕ) (t : ℝ) : Tower 0 n → Tower 0 n :=
  cascadeFlow (clockNet 0 0).contMDiff_energy0 (contMDiff_rotG R ρ) rampF_periodic contDiff_rampF
    n t

/-! ### The run in closed form -/

set_option maxHeartbeats 3200000 in
/-- ★★★ **The thirteen pointers along the run**: pointer `i` has the moving angle `rotA R ρ i t` and
the conserved angle `0`, at every flow time. -/
theorem rot_pointers (R ρ : ℝ) (x : CPN 1) (t : ℝ) (i : Fin 13) :
    towerPointers 0 12 (rotFlow R ρ 12 t (rotStart R ρ x)) i
      = (((rotA R ρ i t : ℝ) : AddCircle (1 : ℝ)), ((0 : ℝ) : AddCircle (1 : ℝ))) := by
  have hx : schrodingerHamiltonian (clockNet 0 0).C₀ x = 0 := by
    show -2 * expectation (0 : Matrix (Fin (0 + 1)) (Fin (0 + 1)) ℂ) x = 0
    rw [(expectation_eq_zero_iff Matrix.isHermitian_zero).2 rfl x, mul_zero]
  have h0 : ∀ (t : ℝ) (i : Fin (0 + 1)),
      towerPointers 0 0 (cascadeFlow (clockNet 0 0).contMDiff_energy0 (contMDiff_rotG R ρ)
        rampF_periodic contDiff_rampF 0 t (gatedStart 0 0 x (rotPsi R ρ))) i
      = (((rotA R ρ i t : ℝ) : AddCircle (1 : ℝ)), ((0 : ℝ) : AddCircle (1 : ℝ))) := fun t i => by
    obtain rfl : i = 0 := Fin.fin_one_eq_zero i
    have e := (clockNet 0 0).flow0 (x := x) (0 : ℝ) (φ := ((0 : ℝ) : AddCircle (1 : ℝ)))
      rampF_lift_zero hx t
    have hA : (clockNet 0 0).angle x 0 ((0 : ℝ) : AddCircle (1 : ℝ)) t = t := by
      show 0 + rampF_periodic.deriv_periodic.lift ((0 : ℝ) : AddCircle (1 : ℝ))
        * (t * schrodingerHamiltonian (scalarObs 0 (-(1 / 2))) x) = t
      rw [rampF_deriv_lift_zero, schrodingerHamiltonian_scalarObs]
      ring
    rw [hA] at e
    exact congrArg Prod.snd e
  have h1 := cascade_level (clockNet 0 0).contMDiff_energy0 (contMDiff_rotG R ρ) rampF_periodic
    contDiff_rampF (n := 0) (x := x) (ψ := rotPsi R ρ) (a := rotA R ρ)
    (φ := fun _ => ((0 : ℝ) : AddCircle (1 : ℝ))) h0 rfl rampF_lift_zero (fun t => by
      show (1 / 12 + R * t : ℝ) = (1 / 12 + R * 0 : ℝ) + rampF_periodic.deriv_periodic.lift
        ((0 : ℝ) : AddCircle (1 : ℝ)) * ∫ _u in (0 : ℝ)..t, (R : ℝ)
      rw [rampF_deriv_lift_zero, intervalIntegral.integral_const, smul_eq_mul]
      ring)
  have h2 := cascade_level (clockNet 0 0).contMDiff_energy0 (contMDiff_rotG R ρ) rampF_periodic
    contDiff_rampF (n := 1) (x := x) (ψ := rotPsi R ρ) (a := rotA R ρ)
    (φ := fun _ => ((0 : ℝ) : AddCircle (1 : ℝ))) h1 rfl rampF_lift_zero (fun t => by
      show (1 / 12 + ρ * R * t : ℝ) = (1 / 12 + ρ * R * 0 : ℝ) + rampF_periodic.deriv_periodic.lift
        ((0 : ℝ) : AddCircle (1 : ℝ)) * ∫ _u in (0 : ℝ)..t, (ρ * R : ℝ)
      rw [rampF_deriv_lift_zero, intervalIntegral.integral_const, smul_eq_mul]
      ring)
  have h3 := cascade_level (clockNet 0 0).contMDiff_energy0 (contMDiff_rotG R ρ) rampF_periodic
    contDiff_rampF (n := 2) (x := x) (ψ := rotPsi R ρ) (a := rotA R ρ)
    (φ := fun _ => ((0 : ℝ) : AddCircle (1 : ℝ))) h2 rfl rampF_lift_zero (fun t => by
      show recPos t = recPos 0 + rampF_periodic.deriv_periodic.lift
        ((0 : ℝ) : AddCircle (1 : ℝ)) * ∫ _u in (0 : ℝ)..t, (1 / 2 : ℝ)
      rw [rampF_deriv_lift_zero, intervalIntegral.integral_const, smul_eq_mul]
      unfold recPos
      ring)
  have e3 : ∀ u : ℝ, rotG R ρ 3 (cascadeFlow (clockNet 0 0).contMDiff_energy0
      (contMDiff_rotG R ρ) rampF_periodic contDiff_rampF 3 u (gatedStart 0 3 x (rotPsi R ρ)))
      = 2 * sigWk (1 / 10) u := fun u => by
    show 2 * (sigWk_periodic (1 / 10)).lift (towerPointers 0 3 _ ⟨0, by omega⟩).1 = _
    rw [h3 u ⟨0, by omega⟩]
    exact congrArg (fun r : ℝ => 2 * r) (Function.Periodic.lift_coe _ _)
  have h4 := cascade_level (clockNet 0 0).contMDiff_energy0 (contMDiff_rotG R ρ) rampF_periodic
    contDiff_rampF (n := 3) (x := x) (ψ := rotPsi R ρ) (a := rotA R ρ)
    (φ := fun _ => ((0 : ℝ) : AddCircle (1 : ℝ))) h3 rfl rampF_lift_zero (fun t => by
      show sigPos (1 / 10) t = sigPos (1 / 10) 0 + rampF_periodic.deriv_periodic.lift
        ((0 : ℝ) : AddCircle (1 : ℝ)) * ∫ u in (0 : ℝ)..t, rotG R ρ 3 _
      simp only [e3]
      rw [rampF_deriv_lift_zero, one_mul, intervalIntegral.integral_const_mul]
      unfold sigPos
      rw [intervalIntegral.integral_same]
      ring)
  have e4 : ∀ u : ℝ, rotG R ρ 4 (cascadeFlow (clockNet 0 0).contMDiff_energy0
      (contMDiff_rotG R ρ) rampF_periodic contDiff_rampF 4 u (gatedStart 0 4 x (rotPsi R ρ)))
      = 2 * sigWk (2 / 10) u := fun u => by
    show 2 * (sigWk_periodic (2 / 10)).lift (towerPointers 0 4 _ ⟨0, by omega⟩).1 = _
    rw [h4 u ⟨0, by omega⟩]
    exact congrArg (fun r : ℝ => 2 * r) (Function.Periodic.lift_coe _ _)
  have h5 := cascade_level (clockNet 0 0).contMDiff_energy0 (contMDiff_rotG R ρ) rampF_periodic
    contDiff_rampF (n := 4) (x := x) (ψ := rotPsi R ρ) (a := rotA R ρ)
    (φ := fun _ => ((0 : ℝ) : AddCircle (1 : ℝ))) h4 rfl rampF_lift_zero (fun t => by
      show sigPos (2 / 10) t = sigPos (2 / 10) 0 + rampF_periodic.deriv_periodic.lift
        ((0 : ℝ) : AddCircle (1 : ℝ)) * ∫ u in (0 : ℝ)..t, rotG R ρ 4 _
      simp only [e4]
      rw [rampF_deriv_lift_zero, one_mul, intervalIntegral.integral_const_mul]
      unfold sigPos
      rw [intervalIntegral.integral_same]
      ring)
  have e5 : ∀ u : ℝ, rotG R ρ 5 (cascadeFlow (clockNet 0 0).contMDiff_energy0
      (contMDiff_rotG R ρ) rampF_periodic contDiff_rampF 5 u (gatedStart 0 5 x (rotPsi R ρ)))
      = 2 * sigWk (3 / 10) u := fun u => by
    show 2 * (sigWk_periodic (3 / 10)).lift (towerPointers 0 5 _ ⟨0, by omega⟩).1 = _
    rw [h5 u ⟨0, by omega⟩]
    exact congrArg (fun r : ℝ => 2 * r) (Function.Periodic.lift_coe _ _)
  have h6 := cascade_level (clockNet 0 0).contMDiff_energy0 (contMDiff_rotG R ρ) rampF_periodic
    contDiff_rampF (n := 5) (x := x) (ψ := rotPsi R ρ) (a := rotA R ρ)
    (φ := fun _ => ((0 : ℝ) : AddCircle (1 : ℝ))) h5 rfl rampF_lift_zero (fun t => by
      show sigPos (3 / 10) t = sigPos (3 / 10) 0 + rampF_periodic.deriv_periodic.lift
        ((0 : ℝ) : AddCircle (1 : ℝ)) * ∫ u in (0 : ℝ)..t, rotG R ρ 5 _
      simp only [e5]
      rw [rampF_deriv_lift_zero, one_mul, intervalIntegral.integral_const_mul]
      unfold sigPos
      rw [intervalIntegral.integral_same]
      ring)
  have e6 : ∀ u : ℝ, rotG R ρ 6 (cascadeFlow (clockNet 0 0).contMDiff_energy0
      (contMDiff_rotG R ρ) rampF_periodic contDiff_rampF 6 u (gatedStart 0 6 x (rotPsi R ρ)))
      = 3 * arrW (sigPos (1 / 10) u - recPos u) := fun u => by
    show 3 * arrWin (towerPointers 0 6 _ ⟨4, by omega⟩).1
      (towerPointers 0 6 _ ⟨3, by omega⟩).1 = _
    rw [h6 u ⟨4, by omega⟩, h6 u ⟨3, by omega⟩]
    exact congrArg (fun r : ℝ => 3 * r) (arrWin_coe _ _)
  have h7 := cascade_level (clockNet 0 0).contMDiff_energy0 (contMDiff_rotG R ρ) rampF_periodic
    contDiff_rampF (n := 6) (x := x) (ψ := rotPsi R ρ) (a := rotA R ρ)
    (φ := fun _ => ((0 : ℝ) : AddCircle (1 : ℝ))) h6 rfl rampF_lift_zero (fun t => by
      show arrAng (1 / 10) t = arrAng (1 / 10) 0 + rampF_periodic.deriv_periodic.lift
        ((0 : ℝ) : AddCircle (1 : ℝ)) * ∫ u in (0 : ℝ)..t, rotG R ρ 6 _
      simp only [e6]
      rw [rampF_deriv_lift_zero, one_mul, intervalIntegral.integral_const_mul]
      unfold arrAng
      rw [intervalIntegral.integral_same]
      ring)
  have e7 : ∀ u : ℝ, rotG R ρ 7 (cascadeFlow (clockNet 0 0).contMDiff_energy0
      (contMDiff_rotG R ρ) rampF_periodic contDiff_rampF 7 u (gatedStart 0 7 x (rotPsi R ρ)))
      = 3 * arrW (sigPos (2 / 10) u - recPos u) := fun u => by
    show 3 * arrWin (towerPointers 0 7 _ ⟨5, by omega⟩).1
      (towerPointers 0 7 _ ⟨3, by omega⟩).1 = _
    rw [h7 u ⟨5, by omega⟩, h7 u ⟨3, by omega⟩]
    exact congrArg (fun r : ℝ => 3 * r) (arrWin_coe _ _)
  have h8 := cascade_level (clockNet 0 0).contMDiff_energy0 (contMDiff_rotG R ρ) rampF_periodic
    contDiff_rampF (n := 7) (x := x) (ψ := rotPsi R ρ) (a := rotA R ρ)
    (φ := fun _ => ((0 : ℝ) : AddCircle (1 : ℝ))) h7 rfl rampF_lift_zero (fun t => by
      show arrAng (2 / 10) t = arrAng (2 / 10) 0 + rampF_periodic.deriv_periodic.lift
        ((0 : ℝ) : AddCircle (1 : ℝ)) * ∫ u in (0 : ℝ)..t, rotG R ρ 7 _
      simp only [e7]
      rw [rampF_deriv_lift_zero, one_mul, intervalIntegral.integral_const_mul]
      unfold arrAng
      rw [intervalIntegral.integral_same]
      ring)
  have e8 : ∀ u : ℝ, rotG R ρ 8 (cascadeFlow (clockNet 0 0).contMDiff_energy0
      (contMDiff_rotG R ρ) rampF_periodic contDiff_rampF 8 u (gatedStart 0 8 x (rotPsi R ρ)))
      = 3 * arrW (sigPos (3 / 10) u - recPos u) := fun u => by
    show 3 * arrWin (towerPointers 0 8 _ ⟨6, by omega⟩).1
      (towerPointers 0 8 _ ⟨3, by omega⟩).1 = _
    rw [h8 u ⟨6, by omega⟩, h8 u ⟨3, by omega⟩]
    exact congrArg (fun r : ℝ => 3 * r) (arrWin_coe _ _)
  have h9 := cascade_level (clockNet 0 0).contMDiff_energy0 (contMDiff_rotG R ρ) rampF_periodic
    contDiff_rampF (n := 8) (x := x) (ψ := rotPsi R ρ) (a := rotA R ρ)
    (φ := fun _ => ((0 : ℝ) : AddCircle (1 : ℝ))) h8 rfl rampF_lift_zero (fun t => by
      show arrAng (3 / 10) t = arrAng (3 / 10) 0 + rampF_periodic.deriv_periodic.lift
        ((0 : ℝ) : AddCircle (1 : ℝ)) * ∫ u in (0 : ℝ)..t, rotG R ρ 8 _
      simp only [e8]
      rw [rampF_deriv_lift_zero, one_mul, intervalIntegral.integral_const_mul]
      unfold arrAng
      rw [intervalIntegral.integral_same]
      ring)
  have e9 : ∀ u : ℝ, rotG R ρ 9 (cascadeFlow (clockNet 0 0).contMDiff_energy0
      (contMDiff_rotG R ρ) rampF_periodic contDiff_rampF 9 u (gatedStart 0 9 x (rotPsi R ρ)))
      = ρ * R * latW (arrAng (1 / 10) u) := fun u => by
    show ρ * R * latW_periodic.lift (towerPointers 0 9 _ ⟨7, by omega⟩).1 = _
    rw [h9 u ⟨7, by omega⟩]
    exact congrArg (fun r : ℝ => ρ * R * r) (Function.Periodic.lift_coe _ _)
  have h10 := cascade_level (clockNet 0 0).contMDiff_energy0 (contMDiff_rotG R ρ) rampF_periodic
    contDiff_rampF (n := 9) (x := x) (ψ := rotPsi R ρ) (a := rotA R ρ)
    (φ := fun _ => ((0 : ℝ) : AddCircle (1 : ℝ))) h9 rfl rampF_lift_zero (fun t => by
      show latAng (ρ * R) (1 / 10) t = latAng (ρ * R) (1 / 10) 0
        + rampF_periodic.deriv_periodic.lift ((0 : ℝ) : AddCircle (1 : ℝ))
          * ∫ u in (0 : ℝ)..t, rotG R ρ 9 _
      simp only [e9]
      rw [rampF_deriv_lift_zero, one_mul, intervalIntegral.integral_const_mul]
      unfold latAng
      rw [intervalIntegral.integral_same]
      ring)
  have e10 : ∀ u : ℝ, rotG R ρ 10 (cascadeFlow (clockNet 0 0).contMDiff_energy0
      (contMDiff_rotG R ρ) rampF_periodic contDiff_rampF 10 u (gatedStart 0 10 x (rotPsi R ρ)))
      = ρ * R * latW (arrAng (2 / 10) u) := fun u => by
    show ρ * R * latW_periodic.lift (towerPointers 0 10 _ ⟨8, by omega⟩).1 = _
    rw [h10 u ⟨8, by omega⟩]
    exact congrArg (fun r : ℝ => ρ * R * r) (Function.Periodic.lift_coe _ _)
  have h11 := cascade_level (clockNet 0 0).contMDiff_energy0 (contMDiff_rotG R ρ) rampF_periodic
    contDiff_rampF (n := 10) (x := x) (ψ := rotPsi R ρ) (a := rotA R ρ)
    (φ := fun _ => ((0 : ℝ) : AddCircle (1 : ℝ))) h10 rfl rampF_lift_zero (fun t => by
      show latAng (ρ * R) (2 / 10) t = latAng (ρ * R) (2 / 10) 0
        + rampF_periodic.deriv_periodic.lift ((0 : ℝ) : AddCircle (1 : ℝ))
          * ∫ u in (0 : ℝ)..t, rotG R ρ 10 _
      simp only [e10]
      rw [rampF_deriv_lift_zero, one_mul, intervalIntegral.integral_const_mul]
      unfold latAng
      rw [intervalIntegral.integral_same]
      ring)
  have e11 : ∀ u : ℝ, rotG R ρ 11 (cascadeFlow (clockNet 0 0).contMDiff_energy0
      (contMDiff_rotG R ρ) rampF_periodic contDiff_rampF 11 u (gatedStart 0 11 x (rotPsi R ρ)))
      = ρ * R * latW (arrAng (3 / 10) u) := fun u => by
    show ρ * R * latW_periodic.lift (towerPointers 0 11 _ ⟨9, by omega⟩).1 = _
    rw [h11 u ⟨9, by omega⟩]
    exact congrArg (fun r : ℝ => ρ * R * r) (Function.Periodic.lift_coe _ _)
  have h12 := cascade_level (clockNet 0 0).contMDiff_energy0 (contMDiff_rotG R ρ) rampF_periodic
    contDiff_rampF (n := 11) (x := x) (ψ := rotPsi R ρ) (a := rotA R ρ)
    (φ := fun _ => ((0 : ℝ) : AddCircle (1 : ℝ))) h11 rfl rampF_lift_zero (fun t => by
      show latAng (ρ * R) (3 / 10) t = latAng (ρ * R) (3 / 10) 0
        + rampF_periodic.deriv_periodic.lift ((0 : ℝ) : AddCircle (1 : ℝ))
          * ∫ u in (0 : ℝ)..t, rotG R ρ 11 _
      simp only [e11]
      rw [rampF_deriv_lift_zero, one_mul, intervalIntegral.integral_const_mul]
      unfold latAng
      rw [intervalIntegral.integral_same]
      ring)
  exact h12 t i

/-! ### The timeline -/

theorem sigW_zero {y : ℝ} (h0 : -(2 / 5) ≤ y) (h1 : y ≤ 0) : sigW y = 0 :=
  arcWindow_eq_zero (by norm_num) (by norm_num) (by norm_num)
    (by rw [abs_of_nonpos (by linarith)]; linarith)
    (by rw [abs_of_nonpos (by linarith)]; linarith)

theorem sigW_one {y : ℝ} (h0 : 1 / 100 ≤ y) (h1 : y ≤ 59 / 100) : sigW y = 1 :=
  arcWindow_eq_one (by norm_num) (by norm_num) (by norm_num)
    (abs_le.2 ⟨by linarith, by linarith⟩)

theorem continuous_sigW : Continuous sigW := (contDiff_arcWindow _ _ _).continuous

theorem arrW_zero {q : ℝ} (h0 : -(7 / 10) ≤ q) (h1 : q ≤ 0) : arrW q = 0 :=
  arcWindow_eq_zero (by norm_num) (by norm_num) (by norm_num)
    (by rw [abs_of_nonpos (by linarith)]; linarith)
    (by rw [abs_of_nonpos (by linarith)]; linarith)

theorem arrW_one {q : ℝ} (h0 : 1 / 20 ≤ q) (h1 : q ≤ 1 / 4) : arrW q = 1 :=
  arcWindow_eq_one (by norm_num) (by norm_num) (by norm_num)
    (abs_le.2 ⟨by linarith, by linarith⟩)

theorem continuous_arrW : Continuous arrW := (contDiff_arcWindow _ _ _).continuous

/-- The time for which a dial has been past a mark, as a function of the time since the mark. -/
def sigJ (s : ℝ) : ℝ := ∫ y in (0 : ℝ)..s, sigW y

theorem sigJ_of_nonpos {s : ℝ} (h0 : -(2 / 5) ≤ s) (h1 : s ≤ 0) : sigJ s = 0 := by
  unfold sigJ
  rw [intervalIntegral.integral_symm, neg_eq_zero]
  have h : ∀ y ∈ Set.uIcc s 0, sigW y = (fun _ => (0 : ℝ)) y := fun y hy => by
    rw [Set.uIcc_of_le h1] at hy
    exact sigW_zero (h0.trans hy.1) hy.2
  rw [intervalIntegral.integral_congr h]
  simp

/-- The part of the window's opening that is lost: between `0` and `1/100`. -/
def sigLam : ℝ := 1 / 100 - sigJ (1 / 100)

theorem sigLam_bounds : 0 ≤ sigLam ∧ sigLam ≤ 1 / 100 := by
  have h := primitive_bounds continuous_sigW (a := 0) (t := 1 / 100) (by norm_num) (m := 0)
    (M := 1) (fun u _ _ => arcWindow_nonneg _ _ _ _) (fun u _ _ => arcWindow_le_one _ _ _ _)
  have e0 : (∫ y in (0 : ℝ)..0, sigW y) = 0 := intervalIntegral.integral_same
  unfold sigLam sigJ
  constructor <;> linarith [h.1, h.2]

/-- ★ After the opening the signal's clock runs at the rate `1`: `sigJ s = s − sigLam`. -/
theorem sigJ_linear {s : ℝ} (h0 : 1 / 100 ≤ s) (h1 : s ≤ 59 / 100) : sigJ s = s - sigLam := by
  have h := primitive_bounds continuous_sigW h0 (m := 1) (M := 1)
    (fun u hu0 hu => (sigW_one hu0 (hu.trans h1)).ge)
    (fun u hu0 hu => (sigW_one hu0 (hu.trans h1)).le)
  unfold sigLam sigJ
  linarith [h.1, h.2]

theorem sigJ_small {s : ℝ} (h0 : 0 ≤ s) (h1 : s ≤ 1 / 100) :
    0 ≤ sigJ s ∧ sigJ s ≤ 1 / 100 - sigLam := by
  have hm := monotone_primitive_zero continuous_sigW (fun _ => arcWindow_nonneg _ _ _ _)
  have e0 : sigJ 0 = 0 := intervalIntegral.integral_same
  have a1 : sigJ 0 ≤ sigJ s := hm h0
  have a2 : sigJ s ≤ sigJ (1 / 100) := hm h1
  unfold sigLam
  constructor <;> linarith

/-- ★ **A signal's place**: `1/12` plus twice its clock, a function of the time since its mark. -/
theorem sigPos_eq {μ : ℝ} (hμ0 : 0 ≤ μ) (hμ1 : μ ≤ 2 / 5) (t : ℝ) :
    sigPos μ t = 1 / 12 + 2 * sigJ (t - μ) := by
  unfold sigPos
  simp only [sigWk_eq]
  rw [intervalIntegral.integral_comp_sub_right (fun y => sigW y) μ]
  have h := intervalIntegral.integral_interval_sub_left
    (continuous_sigW.intervalIntegrable (μ := MeasureTheory.volume) 0 (t - μ))
    (continuous_sigW.intervalIntegrable (μ := MeasureTheory.volume) 0 (0 - μ))
  have e : sigJ (0 - μ) = 0 := sigJ_of_nonpos (by linarith) (by linarith)
  unfold sigJ at e ⊢
  rw [← h, e, sub_zero]

/-- The flow time at which the signal with mark `μ` reaches observer `B`. -/
def sigT (μ : ℝ) : ℝ := (4 * μ + 4 * sigLam + 2 / 5) / 3

/-- The lead of the signal over `B` is in the shut part of the arrival window up to `sigT`. -/
theorem lead_shut {μ u : ℝ} (hμ0 : 1 / 10 ≤ μ) (hμ1 : μ ≤ 3 / 10) (hu0 : 0 ≤ u)
    (hu : u ≤ sigT μ) : arrW (sigPos μ u - recPos u) = 0 := by
  obtain ⟨l0, l1⟩ := sigLam_bounds
  have hT : sigT μ ≤ μ + 59 / 100 := by unfold sigT; linarith
  rw [sigPos_eq (by linarith) (by linarith), recPos]
  rcases le_total (u - μ) 0 with h | h
  · rw [sigJ_of_nonpos (by linarith) h]
    exact arrW_zero (by linarith) (by linarith)
  · rcases le_total (u - μ) (1 / 100) with h' | h'
    · obtain ⟨j0, j1⟩ := sigJ_small h h'
      exact arrW_zero (by linarith) (by linarith)
    · rw [sigJ_linear h' (by linarith)]
      unfold sigT at hu
      exact arrW_zero (by linarith) (by linarith)

theorem continuous_sigPos (μ : ℝ) : Continuous (sigPos μ) :=
  continuous_const.add (continuous_const.mul
    (continuous_primitive_zero (contDiff_sigWk μ).continuous))

theorem continuous_lead (μ : ℝ) : Continuous fun u : ℝ => arrW (sigPos μ u - recPos u) :=
  continuous_arrW.comp ((continuous_sigPos μ).sub (by unfold recPos; fun_prop))

/-- ★ **Before the signal reaches `B` the arrival record does not move.** -/
theorem arrAng_early {μ t : ℝ} (hμ0 : 1 / 10 ≤ μ) (hμ1 : μ ≤ 3 / 10) (h0 : 0 ≤ t)
    (ht : t ≤ sigT μ) : arrAng μ t = 1 / 12 := by
  unfold arrAng
  rw [intervalIntegral_eq_zero_of_Ico h0 fun u hu0 hu =>
    lead_shut hμ0 hμ1 hu0 (hu.le.trans ht), mul_zero, add_zero]

/-- The arrival record's displacement as a function of the time since the arrival. -/
def arrSh (y : ℝ) : ℝ := 3 * ∫ z in (0 : ℝ)..y, arrW (3 / 2 * z)

theorem continuous_arrW_scaled : Continuous fun z : ℝ => arrW (3 / 2 * z) :=
  continuous_arrW.comp (continuous_const.mul continuous_id)

/-- ★★ **After the signal reaches `B` the arrival record moves by one function of the time since
the arrival**, the same for every signal. -/
theorem arrAng_late {μ t : ℝ} (hμ0 : 1 / 10 ≤ μ) (hμ1 : μ ≤ 3 / 10) (hT : sigT μ ≤ t)
    (ht : t ≤ μ + 59 / 100) : arrAng μ t = 1 / 12 + arrSh (t - sigT μ) := by
  obtain ⟨l0, l1⟩ := sigLam_bounds
  have hT0 : 0 ≤ sigT μ := by unfold sigT; linarith
  have hTμ : μ + 1 / 100 ≤ sigT μ := by unfold sigT; linarith
  have hE := arrAng_early hμ0 hμ1 hT0 le_rfl
  have hsplit := intervalIntegral.integral_interval_sub_left
    ((continuous_lead μ).intervalIntegrable (μ := MeasureTheory.volume) 0 t)
    ((continuous_lead μ).intervalIntegrable (μ := MeasureTheory.volume) 0 (sigT μ))
  have hz : (∫ u in (0 : ℝ)..sigT μ, arrW (sigPos μ u - recPos u)) = 0 := by
    unfold arrAng at hE
    linarith
  have hcongr : (∫ u in sigT μ..t, arrW (sigPos μ u - recPos u))
      = ∫ u in sigT μ..t, (fun z : ℝ => arrW (3 / 2 * z)) (u - sigT μ) := by
    refine intervalIntegral.integral_congr fun u hu => ?_
    rw [Set.uIcc_of_le hT] at hu
    show arrW (sigPos μ u - recPos u) = arrW (3 / 2 * (u - sigT μ))
    rw [sigPos_eq (by linarith) (by linarith), recPos,
      sigJ_linear (by linarith [hu.1]) (by linarith [hu.2])]
    congr 1
    unfold sigT
    ring
  have hsub := intervalIntegral.integral_comp_sub_right (fun z : ℝ => arrW (3 / 2 * z))
    (a := sigT μ) (b := t) (sigT μ)
  rw [sub_self] at hsub
  unfold arrAng arrSh
  have : (∫ u in (0 : ℝ)..t, arrW (sigPos μ u - recPos u))
      = ∫ z in (0 : ℝ)..t - sigT μ, arrW (3 / 2 * z) := by
    rw [← hsub, ← hcongr]
    linarith
  rw [this]

theorem arrSh_zero : arrSh 0 = 0 := by
  unfold arrSh
  rw [intervalIntegral.integral_same, mul_zero]

theorem monotone_arrSh : Monotone arrSh := fun a b hab => by
  have h := monotone_primitive_zero continuous_arrW_scaled
    (fun _ => arcWindow_nonneg _ _ _ _) hab
  unfold arrSh
  have h' : (∫ z in (0 : ℝ)..a, arrW (3 / 2 * z)) ≤ ∫ z in (0 : ℝ)..b, arrW (3 / 2 * z) := h
  linarith

theorem arrSh_le {y : ℝ} (hy : 0 ≤ y) : arrSh y ≤ 3 * y := by
  have h := (primitive_bounds continuous_arrW_scaled hy (m := 0) (M := 1)
    (fun u _ _ => arcWindow_nonneg _ _ _ _) (fun u _ _ => arcWindow_le_one _ _ _ _)).2
  have e0 : (∫ z in (0 : ℝ)..0, arrW (3 / 2 * z)) = 0 := intervalIntegral.integral_same
  unfold arrSh
  linarith

theorem arrSh_sixth : 2 / 5 ≤ arrSh (1 / 6) := by
  have h := (primitive_bounds continuous_arrW_scaled (a := 1 / 30) (t := 1 / 6) (by norm_num)
    (m := 1) (M := 1) (fun u h0 h1 => (arrW_one (by linarith) (by linarith)).ge)
    (fun u _ _ => arcWindow_le_one _ _ _ _)).1
  have h0 := monotone_primitive_zero continuous_arrW_scaled
    (fun _ => arcWindow_nonneg _ _ _ _) (show (0 : ℝ) ≤ 1 / 30 by norm_num)
  have e0 : (∫ z in (0 : ℝ)..0, arrW (3 / 2 * z)) = 0 := intervalIntegral.integral_same
  have h0' : (∫ z in (0 : ℝ)..0, arrW (3 / 2 * z)) ≤ ∫ z in (0 : ℝ)..1 / 30, arrW (3 / 2 * z) :=
    h0
  unfold arrSh
  linarith

/-! ### The first displays -/

theorem coe_eq_pshift (a : ℝ) :
    ((((a : ℝ) : AddCircle (1 : ℝ)), ((0 : ℝ) : AddCircle (1 : ℝ))) : KTorus)
      = pshift (a - 1 / 12) netTheta := by
  show _ = ((((1 / 12 : ℝ) : AddCircle (1 : ℝ)) + ((a - 1 / 12 : ℝ) : AddCircle (1 : ℝ)),
    ((0 : ℝ) : AddCircle (1 : ℝ))) : KTorus)
  rw [← AddCircle.coe_add]
  congr 3
  ring

/-- ★★ **The first display of a signal's record**: at the mark plus `sigLam + 1/8`, when the
signal has gone a quarter of the circle from `A`. -/
theorem sig_firstDisplay {μ : ℝ} (hμ0 : 1 / 10 ≤ μ) (hμ1 : μ ≤ 3 / 10) :
    sInf {t : ℝ | 0 ≤ t ∧ pshift (sigPos μ t - 1 / 12) netTheta ∈ displayArc}
      = μ + sigLam + 1 / 8 := by
  obtain ⟨l0, l1⟩ := sigLam_bounds
  have hd : ∀ t : ℝ, sigPos μ t - 1 / 12 = 2 * sigJ (t - μ) := fun t => by
    rw [sigPos_eq (by linarith) (by linarith)]
    ring
  have hlow : ∀ t ∈ {t : ℝ | 0 ≤ t ∧ pshift (sigPos μ t - 1 / 12) netTheta ∈ displayArc},
      μ + sigLam + 1 / 8 ≤ t := fun t ht => by
    by_contra hc
    have hlt := not_le.1 hc
    refine absurd ht.2 ?_
    rw [hd t]
    rcases le_total (t - μ) 0 with h | h
    · rw [sigJ_of_nonpos (by linarith [ht.1]) h]
      exact netTheta_shift_not_disp (by norm_num) (by norm_num)
    · rcases le_total (t - μ) (1 / 100) with h' | h'
      · obtain ⟨j0, j1⟩ := sigJ_small h h'
        exact netTheta_shift_not_disp (by linarith) (by linarith)
      · rw [sigJ_linear h' (by linarith)]
        exact netTheta_shift_not_disp (by linarith) (by linarith)
  have hmem : ∀ η : ℝ, 0 < η → η ≤ 1 / 8 →
      μ + sigLam + 1 / 8 + η ∈ {t : ℝ | 0 ≤ t ∧ pshift (sigPos μ t - 1 / 12) netTheta
        ∈ displayArc} := fun η h0 h1 => by
    refine ⟨by linarith, ?_⟩
    rw [hd, sigJ_linear (by linarith) (by linarith)]
    exact netTheta_shift_disp (by linarith) (by linarith)
  refine le_antisymm ?_ (le_csInf ⟨_, hmem (1 / 8) (by norm_num) le_rfl⟩ hlow)
  by_contra hc
  have hlt := not_le.1 hc
  have hη : 0 < min ((sInf {t : ℝ | 0 ≤ t ∧ pshift (sigPos μ t - 1 / 12) netTheta ∈ displayArc}
      - (μ + sigLam + 1 / 8)) / 2) (1 / 8) := lt_min (by linarith) (by norm_num)
  have h1 := csInf_le ⟨0, fun _ hu => hu.1⟩ (hmem _ hη (min_le_right _ _))
  have h2 := min_le_left ((sInf {t : ℝ | 0 ≤ t ∧ pshift (sigPos μ t - 1 / 12) netTheta
    ∈ displayArc} - (μ + sigLam + 1 / 8)) / 2) (1 / 8)
  linarith

/-- The time from a signal's arrival at `B` to the first display of its arrival record. -/
def arrSig : ℝ := sInf {y : ℝ | 0 ≤ y ∧ y ≤ 1 / 6 ∧ 1 / 4 < arrSh y}

theorem arrSig_mem : (1 / 6 : ℝ) ∈ {y : ℝ | 0 ≤ y ∧ y ≤ 1 / 6 ∧ 1 / 4 < arrSh y} :=
  ⟨by norm_num, le_rfl, by linarith [arrSh_sixth]⟩

theorem arrSig_bounds : 0 ≤ arrSig ∧ arrSig ≤ 1 / 6 :=
  ⟨Real.sInf_nonneg fun _ hy => hy.1, csInf_le ⟨0, fun _ hy => hy.1⟩ arrSig_mem⟩

/-- ★★ **The first display of an arrival record**: at the signal's arrival plus `arrSig`. -/
theorem arr_firstDisplay {μ : ℝ} (hμ0 : 1 / 10 ≤ μ) (hμ1 : μ ≤ 3 / 10) :
    sInf {t : ℝ | 0 ≤ t ∧ pshift (arrAng μ t - 1 / 12) netTheta ∈ displayArc}
      = sigT μ + arrSig := by
  obtain ⟨l0, l1⟩ := sigLam_bounds
  obtain ⟨s0, s1⟩ := arrSig_bounds
  have hT0 : 0 ≤ sigT μ := by unfold sigT; linarith
  have hTH : sigT μ + 1 / 6 ≤ μ + 59 / 100 := by unfold sigT; linarith
  have hsh0 : ∀ y : ℝ, 0 ≤ y → 0 ≤ arrSh y := fun y hy => by
    have := monotone_arrSh hy
    rwa [arrSh_zero] at this
  have hbdd : BddBelow {t : ℝ | 0 ≤ t ∧ pshift (arrAng μ t - 1 / 12) netTheta ∈ displayArc} :=
    ⟨0, fun _ hu => hu.1⟩
  have hin : ∀ y ∈ {y : ℝ | 0 ≤ y ∧ y ≤ 1 / 6 ∧ 1 / 4 < arrSh y},
      sigT μ + y ∈ {t : ℝ | 0 ≤ t ∧ pshift (arrAng μ t - 1 / 12) netTheta ∈ displayArc} :=
    fun y hy => by
      refine ⟨by linarith [hy.1], ?_⟩
      rw [arrAng_late hμ0 hμ1 (by linarith [hy.1]) (by linarith [hy.2.1]),
        show (1 / 12 + arrSh (sigT μ + y - sigT μ) - 1 / 12 : ℝ) = arrSh y by ring_nf]
      exact netTheta_shift_disp hy.2.2 (by linarith [arrSh_le hy.1, hy.2.1])
  refine le_antisymm ?_ (le_csInf ⟨_, hin _ arrSig_mem⟩ fun t ht => ?_)
  · have h : sInf {t : ℝ | 0 ≤ t ∧ pshift (arrAng μ t - 1 / 12) netTheta ∈ displayArc} - sigT μ
        ≤ arrSig := le_csInf ⟨_, arrSig_mem⟩ fun y hy => by
      have := csInf_le hbdd (hin y hy)
      linarith
    linarith
  · rcases le_total t (sigT μ) with h | h
    · refine absurd ht.2 ?_
      rw [arrAng_early hμ0 hμ1 ht.1 h, sub_self]
      exact netTheta_shift_not_disp le_rfl (by norm_num)
    · rcases le_total (t - sigT μ) (1 / 6) with h' | h'
      · have hy : 1 / 4 < arrSh (t - sigT μ) := by
          by_contra hc
          refine absurd ht.2 ?_
          rw [arrAng_late hμ0 hμ1 h (by linarith),
            show (1 / 12 + arrSh (t - sigT μ) - 1 / 12 : ℝ) = arrSh (t - sigT μ) by ring]
          exact netTheta_shift_not_disp (hsh0 _ (by linarith)) (not_lt.1 hc)
        have := csInf_le ⟨0, fun _ hy => hy.1⟩
          (show t - sigT μ ∈ {y : ℝ | 0 ≤ y ∧ y ≤ 1 / 6 ∧ 1 / 4 < arrSh y} from
            ⟨by linarith, h', hy⟩)
        have e : arrSig ≤ t - sigT μ := this
        linarith
      · linarith

/-! ### The held count -/

theorem latW_one {θ : ℝ} (h : |θ - 1 / 12| ≤ 1 / 100) : latW θ = 1 :=
  arcWindow_eq_one (by norm_num) (by norm_num) (by norm_num) h

theorem latW_zero {θ : ℝ} (h0 : 1 / 12 + 2 / 5 ≤ θ) (h1 : θ ≤ 1 / 12 + 3 / 5) : latW θ = 0 :=
  arcWindow_eq_zero (by norm_num) (by norm_num) (by norm_num)
    (by rw [abs_of_nonneg (by linarith)]; linarith)
    (by rw [abs_of_nonneg (by linarith)]; linarith)

theorem arrW_zero_far {q : ℝ} (h0 : 3 / 10 ≤ q) (h1 : q ≤ 1) : arrW q = 0 :=
  arcWindow_eq_zero (by norm_num) (by norm_num) (by norm_num)
    (by rw [abs_of_nonneg (by linarith)]; linarith)
    (by rw [abs_of_nonneg (by linarith)]; linarith)

theorem continuous_arrSh : Continuous arrSh :=
  continuous_const.mul (continuous_primitive_zero continuous_arrW_scaled)

theorem continuous_arrAng (μ : ℝ) : Continuous (arrAng μ) :=
  continuous_const.add (continuous_const.mul (continuous_primitive_zero (continuous_lead μ)))

/-- The arrival record's displacement never exceeds `3/5` in the first `2/3` after the
arrival: the window shuts once the signal leads `B` by `3/10`. -/
theorem arrSh_le_cap {y : ℝ} (h0 : 0 ≤ y) (h1 : y ≤ 2 / 3) : arrSh y ≤ 3 / 5 := by
  rcases le_total y (1 / 5) with h | h
  · linarith [arrSh_le h0]
  · have hb := (primitive_bounds continuous_arrW_scaled (a := 1 / 5) (t := y) h (m := 0)
      (M := 0) (fun u _ _ => arcWindow_nonneg _ _ _ _)
      (fun u hu0 hu => (arrW_zero_far (by linarith) (by linarith)).le)).2
    have hb' : (∫ z in (0 : ℝ)..y, arrW (3 / 2 * z)) - (∫ z in (0 : ℝ)..1 / 5, arrW (3 / 2 * z))
        ≤ 0 * (y - 1 / 5) := hb
    have hc := arrSh_le (show (0 : ℝ) ≤ 1 / 5 by norm_num)
    unfold arrSh at hc ⊢
    linarith

theorem continuous_latInt (μ : ℝ) : Continuous fun u : ℝ => latW (arrAng μ u) :=
  (contDiff_arcWindow _ _ _).continuous.comp (continuous_arrAng μ)

/-- The time for which the latch of the signal with mark `μ` has been open. -/
def latD (μ t : ℝ) : ℝ := ∫ u in (0 : ℝ)..t, latW (arrAng μ u)

/-- The time the latch stays open after the arrival, the same for every signal. -/
def latK0 : ℝ := ∫ z in (0 : ℝ)..1 / 6, latW (1 / 12 + arrSh z)

theorem latK0_nonneg : 0 ≤ latK0 :=
  intervalIntegral.integral_nonneg (by norm_num) fun _ _ => arcWindow_nonneg _ _ _ _

/-- ★ **Before the arrival the latched clock runs.** -/
theorem latD_early {μ t : ℝ} (hμ0 : 1 / 10 ≤ μ) (hμ1 : μ ≤ 3 / 10) (h0 : 0 ≤ t)
    (ht : t ≤ sigT μ) : latD μ t = t := by
  have h1 : ∀ u : ℝ, 0 ≤ u → u ≤ t → latW (arrAng μ u) = 1 := fun u hu0 hu => by
    rw [arrAng_early hμ0 hμ1 hu0 (hu.trans ht)]
    exact latW_one (by norm_num)
  have h := primitive_bounds (continuous_latInt μ) h0 (m := 1) (M := 1)
    (fun u hu0 hu => (h1 u hu0 hu).ge) (fun u hu0 hu => (h1 u hu0 hu).le)
  have e0 : (∫ u in (0 : ℝ)..0, latW (arrAng μ u)) = 0 := intervalIntegral.integral_same
  have ha : 1 * (t - 0) ≤ (∫ u in (0 : ℝ)..t, latW (arrAng μ u))
      - ∫ u in (0 : ℝ)..0, latW (arrAng μ u) := h.1
  have hb : (∫ u in (0 : ℝ)..t, latW (arrAng μ u))
      - (∫ u in (0 : ℝ)..0, latW (arrAng μ u)) ≤ 1 * (t - 0) := h.2
  unfold latD
  linarith

/-- ★★ **After the arrival the latched clock is stopped**: from `1/6` after the signal reaches
`B`, for as long as the signal is running, the latch has been open for the arrival time plus
one constant. -/
theorem latD_hold {μ t : ℝ} (hμ0 : 1 / 10 ≤ μ) (hμ1 : μ ≤ 3 / 10) (hT : sigT μ + 1 / 6 ≤ t)
    (ht : t ≤ μ + 59 / 100) : latD μ t = sigT μ + latK0 := by
  obtain ⟨l0, l1⟩ := sigLam_bounds
  have hT0 : 0 ≤ sigT μ := by unfold sigT; linarith
  have hTμ : μ + 1 / 100 ≤ sigT μ := by unfold sigT; linarith
  have hTH : sigT μ + 1 / 6 ≤ μ + 59 / 100 := by unfold sigT; linarith
  have hA := latD_early hμ0 hμ1 hT0 le_rfl
  have h0 : ∀ u : ℝ, sigT μ + 1 / 6 ≤ u → u ≤ t → latW (arrAng μ u) = 0 := fun u hu0 hu => by
    rw [arrAng_late hμ0 hμ1 (by linarith) (hu.trans ht)]
    have m1 := monotone_arrSh (show (1 : ℝ) / 6 ≤ u - sigT μ by linarith)
    have m2 := arrSh_le_cap (show (0 : ℝ) ≤ u - sigT μ by linarith) (by linarith)
    exact latW_zero (by linarith [arrSh_sixth]) (by linarith)
  have hC := primitive_bounds (continuous_latInt μ) hT (m := 0) (M := 0)
    (fun u hu0 hu => (h0 u hu0 hu).ge) (fun u hu0 hu => (h0 u hu0 hu).le)
  have hC1 : 0 * (t - (sigT μ + 1 / 6)) ≤ (∫ u in (0 : ℝ)..t, latW (arrAng μ u))
      - ∫ u in (0 : ℝ)..sigT μ + 1 / 6, latW (arrAng μ u) := hC.1
  have hC2 : (∫ u in (0 : ℝ)..t, latW (arrAng μ u))
      - (∫ u in (0 : ℝ)..sigT μ + 1 / 6, latW (arrAng μ u)) ≤ 0 * (t - (sigT μ + 1 / 6)) := hC.2
  have hsplit := intervalIntegral.integral_interval_sub_left
    ((continuous_latInt μ).intervalIntegrable (μ := MeasureTheory.volume) 0 (sigT μ + 1 / 6))
    ((continuous_latInt μ).intervalIntegrable (μ := MeasureTheory.volume) 0 (sigT μ))
  have hcongr : (∫ u in sigT μ..sigT μ + 1 / 6, latW (arrAng μ u))
      = ∫ u in sigT μ..sigT μ + 1 / 6, (fun z : ℝ => latW (1 / 12 + arrSh z)) (u - sigT μ) := by
    refine intervalIntegral.integral_congr fun u hu => ?_
    rw [Set.uIcc_of_le (by linarith)] at hu
    show latW (arrAng μ u) = latW (1 / 12 + arrSh (u - sigT μ))
    rw [arrAng_late hμ0 hμ1 hu.1 (by linarith [hu.2])]
  have hsub := intervalIntegral.integral_comp_sub_right (fun z : ℝ => latW (1 / 12 + arrSh z))
    (a := sigT μ) (b := sigT μ + 1 / 6) (sigT μ)
  rw [sub_self, add_sub_cancel_left] at hsub
  have hB : (∫ u in (0 : ℝ)..sigT μ + 1 / 6, latW (arrAng μ u))
      - (∫ u in (0 : ℝ)..sigT μ, latW (arrAng μ u)) = latK0 := by
    unfold latK0
    rw [← hsub, ← hcongr]
    exact hsplit
  unfold latD at hA ⊢
  linarith

/-! ### The records of the run -/

/-- **The dynamics of the thirteen rotors.** -/
def rotDyn (R ρ : ℝ) : ConstraintDynamics (Tower 0 12) :=
  cascadeDynamics (clockNet 0 0).contMDiff_energy0 (contMDiff_rotG R ρ) rampF_periodic
    contDiff_rampF 12

/-- **The tick readout of the thirteen rotors.** -/
def rotRead (R ρ : ℝ) : TickReadout (rotDyn R ρ) (Fin 13) :=
  cascadeReadout (clockNet 0 0).contMDiff_energy0 (contMDiff_rotG R ρ) rampF_periodic
    contDiff_rampF 12

theorem rot_disp_iff (R ρ : ℝ) (x : CPN 1) (i : Fin 13) (u : ℝ) :
    (rotDyn R ρ).flow u (rotStart R ρ x) ∈ (rotRead R ρ).disp i
      ↔ pshift (rotA R ρ i u - 1 / 12) netTheta ∈ displayArc := by
  show towerPointers 0 12 (rotFlow R ρ 12 u (rotStart R ρ x)) i ∈ displayArc ↔ _
  rw [rot_pointers, coe_eq_pshift]

/-- ★★ **An emission record's first display** in the run. -/
theorem rot_emit_firstDisplay (R ρ : ℝ) (x : CPN 1) (i : Fin 13) {μ : ℝ}
    (hi : rotA R ρ i = sigPos μ) (hμ0 : 1 / 10 ≤ μ) (hμ1 : μ ≤ 3 / 10) :
    (rotRead R ρ).firstDisplay i (rotStart R ρ x) = μ + sigLam + 1 / 8 := by
  rw [← sig_firstDisplay hμ0 hμ1]
  unfold TickReadout.firstDisplay
  refine congrArg sInf (Set.ext fun u => and_congr_right fun _ => ?_)
  rw [rot_disp_iff, hi]

/-- ★★ **An arrival record's first display** in the run. -/
theorem rot_arr_firstDisplay (R ρ : ℝ) (x : CPN 1) (i : Fin 13) {μ : ℝ}
    (hi : rotA R ρ i = arrAng μ) (hμ0 : 1 / 10 ≤ μ) (hμ1 : μ ≤ 3 / 10) :
    (rotRead R ρ).firstDisplay i (rotStart R ρ x) = sigT μ + arrSig := by
  rw [← arr_firstDisplay hμ0 hμ1]
  unfold TickReadout.firstDisplay
  refine congrArg sInf (Set.ext fun u => and_congr_right fun _ => ?_)
  rw [rot_disp_iff, hi]

/-- ★★ **A fast clock's recorded count** at a flow time `T ≥ 0`: within `1` of its rate
times `T`. -/
theorem rot_clock_count (R ρ : ℝ) (x : CPN 1) (i : Fin 13) {r : ℝ} (hr : 0 ≤ r)
    (hi : rotA R ρ i = fun t => 1 / 12 + r * t) {T : ℝ} (hT : 0 ≤ T) :
    ∃ n : ℕ, rotStart R ρ x ∈ (rotRead R ρ).semantics.event (TickReadout.startFact i T n)
      ∧ |(n : ℝ) - r * T| ≤ 1 := by
  have hrep : rep netTheta.1 = 1 / 12 := rep_coe_of_mem_Ioc ⟨by norm_num, by norm_num⟩
  have hmono : Monotone fun t : ℝ => r * t := fun _ _ h => mul_le_mul_of_nonneg_left h hr
  have hc := isTickCount_pointer (π := fun y : Tower 0 12 => towerPointers 0 12 y i)
    (γ := fun s => (rotDyn R ρ).flow s (rotStart R ρ x)) (q := netTheta)
    (D := fun t => r * t) hT (continuous_const.mul continuous_id).continuousOn
    (hmono.monotoneOn _) (mul_zero r) (fun t _ _ => by
      show towerPointers 0 12 (rotFlow R ρ 12 t (rotStart R ρ x)) i = _
      rw [rot_pointers, coe_eq_pshift, hi]
      congr 1
      ring)
  rw [hrep] at hc
  exact ⟨_, ((rotRead R ρ).mem_event_startFact i T _ _).2 hc,
    abs_card_tickIndices_sub_le (mul_nonneg hr hT)⟩

/-- ★★ **A latched clock holds its count.** For the latched pointer of the signal with mark
`μ`: one number is its recorded count at every flow time from `1/6` after the signal reaches
`B` for as long as the signal runs, and it is within `1` of the clock's rate times the arrival
time plus one constant. -/
theorem rot_held_count (R ρ : ℝ) (x : CPN 1) (i : Fin 13) {r μ : ℝ} (hr : 0 ≤ r)
    (hi : rotA R ρ i = latAng r μ) (hμ0 : 1 / 10 ≤ μ) (hμ1 : μ ≤ 3 / 10) :
    ∃ n : ℕ, (∀ T : ℝ, sigT μ + 1 / 6 ≤ T → T ≤ μ + 59 / 100 →
        rotStart R ρ x ∈ (rotRead R ρ).semantics.event (TickReadout.startFact i T n))
      ∧ |(n : ℝ) - r * (sigT μ + latK0)| ≤ 1 := by
  obtain ⟨l0, l1⟩ := sigLam_bounds
  have hT0 : 0 ≤ sigT μ := by unfold sigT; linarith
  have hrep : rep netTheta.1 = 1 / 12 := rep_coe_of_mem_Ioc ⟨by norm_num, by norm_num⟩
  have hmono : Monotone fun t : ℝ => r * latD μ t := fun _ _ h =>
    mul_le_mul_of_nonneg_left (monotone_primitive_zero (continuous_latInt μ)
      (fun _ => arcWindow_nonneg _ _ _ _) h) hr
  have hcont : Continuous fun t : ℝ => r * latD μ t :=
    continuous_const.mul (continuous_primitive_zero (continuous_latInt μ))
  refine ⟨(tickIndices (1 / 6) (1 / 3) (1 / 12) (r * (sigT μ + latK0))).card, fun T h1 h2 => ?_,
    abs_card_tickIndices_sub_le (mul_nonneg hr (by linarith [latK0_nonneg]))⟩
  have hc := isTickCount_pointer (π := fun y : Tower 0 12 => towerPointers 0 12 y i)
    (γ := fun s => (rotDyn R ρ).flow s (rotStart R ρ x)) (q := netTheta)
    (D := fun t => r * latD μ t) (T := T) (by linarith) hcont.continuousOn
    (hmono.monotoneOn _) (by
      show r * latD μ 0 = 0
      unfold latD
      rw [intervalIntegral.integral_same, mul_zero]) (fun t _ _ => by
      show towerPointers 0 12 (rotFlow R ρ 12 t (rotStart R ρ x)) i = _
      rw [rot_pointers, coe_eq_pshift, hi]
      congr 1
      unfold latAng latD
      ring)
  rw [hrep] at hc
  have hD : r * latD μ T = r * (sigT μ + latK0) := by rw [latD_hold hμ0 hμ1 h1 h2]
  rw [← hD]
  exact ((rotRead R ρ).mem_event_startFact i T _ _).2 hc

theorem rot_emit_times (R ρ : ℝ) (x : CPN 1) (k : Fin 3) :
    (rotRead R ρ).firstDisplay ⟨4 + k, by omega⟩ (rotStart R ρ x)
      = ((k : ℕ) + 1) / 10 + sigLam + 1 / 8 := by
  fin_cases k
  · exact (rot_emit_firstDisplay R ρ x 4 (μ := 1 / 10) rfl (by norm_num) (by norm_num)).trans
      (by norm_num)
  · exact (rot_emit_firstDisplay R ρ x 5 (μ := 2 / 10) rfl (by norm_num) (by norm_num)).trans
      (by norm_num)
  · exact (rot_emit_firstDisplay R ρ x 6 (μ := 3 / 10) rfl (by norm_num) (by norm_num)).trans
      (by norm_num)

/-- **The prediction for the third signal**, from counts within `1` of an affine law. -/
theorem rot_predict_three {R ρ c : ℝ} (hR : 40 ≤ R) (hρ : 0 ≤ ρ) {n m : Fin 3 → ℕ}
    (keyn : ∀ k : Fin 3, |(n k : ℝ) - R * (((k : ℕ) + 1) / 10 + sigLam + 1 / 8)| ≤ 1)
    (key : ∀ k : Fin 3, |(m k : ℝ) - (4 * ρ / 3 * (R * (((k : ℕ) + 1) / 10 + sigLam + 1 / 8))
      + c)| ≤ 1) :
    |predictCount (n 0) (n 1) (m 0) (m 1) (n 2) - m 2| ≤ 6 * (2 + 8 * ρ / 3) := by
  obtain ⟨l0, l1⟩ := sigLam_bounds
  have w0 : ((((0 : Fin 3) : ℕ) : ℝ) + 1) / 10 + sigLam + 1 / 8 = sigLam + 9 / 40 := by
    norm_num; ring
  have w1 : ((((1 : Fin 3) : ℕ) : ℝ) + 1) / 10 + sigLam + 1 / 8 = sigLam + 13 / 40 := by
    norm_num; ring
  have w2 : ((((2 : Fin 3) : ℕ) : ℝ) + 1) / 10 + sigLam + 1 / 8 = sigLam + 17 / 40 := by
    norm_num; ring
  have k0 := key 0
  have k1 := key 1
  have k2 := key 2
  have n0 := keyn 0
  have n1 := keyn 1
  have n2 := keyn 2
  rw [w0] at k0 n0
  rw [w1] at k1 n1
  rw [w2] at k2 n2
  have d1 : sigLam + 13 / 40 - (sigLam + 9 / 40) = 1 / 10 := by ring
  have d2 : sigLam + 17 / 40 - (sigLam + 9 / 40) = 2 / 10 := by ring
  have hb := abs_predictCount_sub_le_scaled (a := 4 * ρ / 3) (c := c)
    (δ := 1) (δ' := 1) (N := R) (w₁ := sigLam + 9 / 40) (w₂ := sigLam + 13 / 40)
    (w := sigLam + 17 / 40) (by positivity) zero_le_one zero_le_one (by linarith)
    (by rw [d1, abs_of_pos (by norm_num)]; linarith) (by linarith) n0 n1 n2 k0 k1 k2
  have h3 : (2 + 2 * |(2 / 10 : ℝ)| / |(1 / 10 : ℝ)|) = 6 := by
    rw [abs_of_pos (by norm_num : (0 : ℝ) < 2 / 10), abs_of_pos (by norm_num : (0 : ℝ) < 1 / 10)]
    norm_num
  rw [d1, d2, h3] at hb
  linarith

/-- ★★★ **Three signals between two observers in relative motion, on one arena under one
energy.** Ten of the arena's rotors are used: `A`'s dial, a fast clock for each observer (rates
`R` and `ρ R`), the place of `B` (moving away from `A` at the rate `1/2`), three signals (each
leaves `A` at the rate `2` when the dial passes its mark), and three arrival records at `B` (each
driven while its signal is in a window just ahead of `B`). From every carrier:

* each signal's record first displays at its mark plus one constant;
* each arrival record first displays at `4/3` of that time plus one constant — the factor is
  `2 / (2 − 1/2)`, the signal's rate over its rate relative to `B`;
* the two fast clocks' counts at those first displays are recorded facts of the run, and `B`'s
  count at the third arrival, predicted from the counts at the first two events, is within
  `6 (2 + 8ρ/3)` of the recorded one, whatever `R ≥ 40`.

Here the first displays are flow times at which the counts are read; `rotor_signal_held` has
the counts held by pointers. The rates, the marks and `B`'s start are supplied. -/
theorem rotor_signal_run {R ρ : ℝ} (hR : 40 ≤ R) (hρ : 0 ≤ ρ) (x : CPN 1) :
    (rotRead R ρ).firstDisplay 4 (rotStart R ρ x) = 1 / 10 + sigLam + 1 / 8
      ∧ (rotRead R ρ).firstDisplay 5 (rotStart R ρ x) = 2 / 10 + sigLam + 1 / 8
      ∧ (rotRead R ρ).firstDisplay 6 (rotStart R ρ x) = 3 / 10 + sigLam + 1 / 8
      ∧ (∀ k : Fin 3, (rotRead R ρ).firstDisplay ⟨7 + k, by omega⟩ (rotStart R ρ x)
          = 4 / 3 * (rotRead R ρ).firstDisplay ⟨4 + k, by omega⟩ (rotStart R ρ x)
            + (arrSig - 1 / 30))
      ∧ ∃ n m : Fin 3 → ℕ,
          (∀ k : Fin 3, rotStart R ρ x ∈ (rotRead R ρ).semantics.event
            (TickReadout.startFact 1
              ((rotRead R ρ).firstDisplay ⟨4 + k, by omega⟩ (rotStart R ρ x)) (n k)))
          ∧ (∀ k : Fin 3, rotStart R ρ x ∈ (rotRead R ρ).semantics.event
            (TickReadout.startFact 2
              ((rotRead R ρ).firstDisplay ⟨7 + k, by omega⟩ (rotStart R ρ x)) (m k)))
          ∧ |predictCount (n 0) (n 1) (m 0) (m 1) (n 2) - m 2| ≤ 6 * (2 + 8 * ρ / 3) := by
  obtain ⟨l0, l1⟩ := sigLam_bounds
  obtain ⟨s0, s1⟩ := arrSig_bounds
  have hR0 : 0 ≤ R := by linarith
  have e := rot_emit_times R ρ x
  have a : ∀ k : Fin 3, (rotRead R ρ).firstDisplay ⟨7 + k, by omega⟩ (rotStart R ρ x)
      = sigT (((k : ℕ) + 1) / 10) + arrSig := fun k => by
    fin_cases k
    · exact (rot_arr_firstDisplay R ρ x 7 (μ := 1 / 10) rfl (by norm_num) (by norm_num)).trans
        (by norm_num)
    · exact (rot_arr_firstDisplay R ρ x 8 (μ := 2 / 10) rfl (by norm_num) (by norm_num)).trans
        (by norm_num)
    · exact (rot_arr_firstDisplay R ρ x 9 (μ := 3 / 10) rfl (by norm_num) (by norm_num)).trans
        (by norm_num)
  have aff : ∀ k : Fin 3, (rotRead R ρ).firstDisplay ⟨7 + k, by omega⟩ (rotStart R ρ x)
      = 4 / 3 * (rotRead R ρ).firstDisplay ⟨4 + k, by omega⟩ (rotStart R ρ x)
        + (arrSig - 1 / 30) := fun k => by
    rw [a k, e k]
    unfold sigT
    ring
  have hk : ∀ k : Fin 3, (0 : ℝ) ≤ ((k : ℕ) + 1) / 10 := fun k => by positivity
  have e0 : ∀ k : Fin 3,
      0 ≤ (rotRead R ρ).firstDisplay ⟨4 + k, by omega⟩ (rotStart R ρ x) := fun k => by
    rw [e k]; linarith [hk k]
  have a0 : ∀ k : Fin 3,
      0 ≤ (rotRead R ρ).firstDisplay ⟨7 + k, by omega⟩ (rotStart R ρ x) := fun k => by
    rw [a k]; unfold sigT; linarith [hk k]
  choose n hn hn' using fun k : Fin 3 =>
    rot_clock_count R ρ x 1 (r := R) hR0 rfl (e0 k)
  choose m hm hm' using fun k : Fin 3 =>
    rot_clock_count R ρ x 2 (r := ρ * R) (mul_nonneg hρ hR0) rfl (a0 k)
  refine ⟨(e 0).trans (by norm_num), (e 1).trans (by norm_num), (e 2).trans (by norm_num), aff,
    n, m, hn, hm, rot_predict_three (c := ρ * R * (arrSig - 1 / 30)) hR hρ
      (fun k => by have h := hn' k; rwa [e k] at h) fun k => ?_⟩
  have h := hm' k
  rw [aff k, e k] at h
  rwa [show 4 * ρ / 3 * (R * (((k : ℕ) + 1) / 10 + sigLam + 1 / 8))
    + ρ * R * (arrSig - 1 / 30)
    = ρ * R * (4 / 3 * (((k : ℕ) + 1) / 10 + sigLam + 1 / 8) + (arrSig - 1 / 30)) by ring]

/-- ★★★ **The count brought by the signal and held by a pointer.** On the same arena, with a
third clock at `B` for each signal, running at the rate `ρ R` until the signal's arrival record
moves: from every carrier there are counts `n k` of `A`'s clock at the three emissions and
numbers `m k` such that `m k` is the recorded count of the `k`-th latched clock at every flow
time from `1/6` after the signal reaches `B` to `59/100` after its mark, and `m 2`, predicted
from the first two signals, is within `6 (2 + 8ρ/3)` of the recorded one, whatever `R ≥ 40`.

Each latched clock is stopped by the record that its signal makes, so the count it holds is
fixed by the signal's arrival and is read afterwards. The three intervals have no common flow
time; the counts are held while the signal runs, not for good. -/
theorem rotor_signal_held {R ρ : ℝ} (hR : 40 ≤ R) (hρ : 0 ≤ ρ) (x : CPN 1) :
    ∃ n m : Fin 3 → ℕ,
      (∀ k : Fin 3, rotStart R ρ x ∈ (rotRead R ρ).semantics.event
        (TickReadout.startFact 1
          ((rotRead R ρ).firstDisplay ⟨4 + k, by omega⟩ (rotStart R ρ x)) (n k)))
      ∧ (∀ (k : Fin 3) (T : ℝ), sigT (((k : ℕ) + 1) / 10) + 1 / 6 ≤ T
          → T ≤ ((k : ℕ) + 1) / 10 + 59 / 100
          → rotStart R ρ x ∈ (rotRead R ρ).semantics.event
            (TickReadout.startFact ⟨10 + k, by omega⟩ T (m k)))
      ∧ |predictCount (n 0) (n 1) (m 0) (m 1) (n 2) - m 2| ≤ 6 * (2 + 8 * ρ / 3) := by
  obtain ⟨l0, l1⟩ := sigLam_bounds
  have hR0 : 0 ≤ R := by linarith
  have e := rot_emit_times R ρ x
  have hk : ∀ k : Fin 3, (1 : ℝ) / 10 ≤ ((k : ℕ) + 1) / 10 ∧ (((k : ℕ) : ℝ) + 1) / 10 ≤ 3 / 10 :=
    fun k => by
      have h2 : ((k : ℕ) : ℝ) ≤ 2 := by exact_mod_cast Nat.lt_succ_iff.1 k.2
      have h0 : (0 : ℝ) ≤ ((k : ℕ) : ℝ) := Nat.cast_nonneg _
      constructor <;> linarith
  have e0 : ∀ k : Fin 3,
      0 ≤ (rotRead R ρ).firstDisplay ⟨4 + k, by omega⟩ (rotStart R ρ x) := fun k => by
    rw [e k]; linarith [(hk k).1]
  have hi : ∀ k : Fin 3, rotA R ρ ((⟨10 + k, by omega⟩ : Fin 13) : ℕ)
      = latAng (ρ * R) (((k : ℕ) + 1) / 10) := fun k => by
    fin_cases k
    · show latAng (ρ * R) (1 / 10) = latAng (ρ * R) (((0 : ℕ) + 1) / 10)
      norm_num
    · show latAng (ρ * R) (2 / 10) = latAng (ρ * R) (((1 : ℕ) + 1) / 10)
      norm_num
    · show latAng (ρ * R) (3 / 10) = latAng (ρ * R) (((2 : ℕ) + 1) / 10)
      norm_num
  choose n hn hn' using fun k : Fin 3 =>
    rot_clock_count R ρ x 1 (r := R) hR0 rfl (e0 k)
  choose m hm hm' using fun k : Fin 3 =>
    rot_held_count R ρ x ⟨10 + k, by omega⟩ (r := ρ * R) (mul_nonneg hρ hR0) (hi k)
      (hk k).1 (hk k).2
  refine ⟨n, m, hn, hm, rot_predict_three (c := ρ * R * (latK0 - 1 / 30)) hR hρ
    (fun k => by have h := hn' k; rwa [e k] at h) fun k => ?_⟩
  have h := hm' k
  rwa [show 4 * ρ / 3 * (R * (((k : ℕ) + 1) / 10 + sigLam + 1 / 8)) + ρ * R * (latK0 - 1 / 30)
    = ρ * R * (sigT (((k : ℕ) + 1) / 10) + latK0) by unfold sigT; ring]

end CSD.RecordLayer

end
