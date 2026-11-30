/-
Copyright (c) 2026 Zayn Blore. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zayn Blore
-/
module

public import CsdLean4.RecordLayer.UnifiedReleasedReadingOpen
public import CsdLean4.LF4.TriCoupledFlow

/-!
# The released return: the detector and the clock's pointer in one run

**Category:** 7-SigmaLayer (the record layer). BACKLOG #437 (obligation UO-26, the mechanism
of UA-22 (d); link L2 of the skeleton, `specs/unified-record-spacetime-plan.md` §9.4,
condition R7; route (γ8c) of the task plans).

UD-287 records the arrival with a detector's pointer, on an arena with no clock. UD-289 and
UD-290 read a placed clock's pointer, on an arena where that pointer stands in the
detector's place. They are two arenas, so the arrival's record and its reading were two
results side by side. Here both pointers are added to one arena, the step of
`LF4/PointerStep.lean` applied twice, and the three facts are facts of one run.

**The arena.** `(KSigma × T²) × T²` with the energy
`H(s) + G₁(s) h₁(χ₂) + G₂(s) h₂(ψ₂)`: the first added pointer `χ` is coupled to `G₁`, the
second `ψ` to `G₂`. With `ψ₂` held the rest moves by the flow of the arena with one added
pointer, for the energy `H + h₂(ψ₂) G₂` (`twoStepFlow_apply`). So at every start

* the second pointer's angle advances by `h₂'(ψ₂) ∫₀ᵗ G₂` along the run
  (`twoStepFlow_snd`) and the first by `h₁'(χ₂) ∫₀ᵗ G₁` (`twoStepFlow_fst_snd`);
* both displacements are continuous in the start and the flow time together.

On the fibres where both profiles vanish, each displacement is the one of the arena with
that pointer alone (`twoStepInnerShift_of_lift_eq_zero`,
`twoStepOuterShift_of_lift_eq_zero`), so the bounds of UD-287 and UD-290 at the prepared
start are reused. The open set is then obtained as in those two: strict inequalities at two
flow times for the detector, a tube over the whole run for the clock's pointer.

* `stepFlow_fst_of_lift_eq_zero`, `baseObs`, `contMDiff_baseObs`,
  `stepEnergy_add_smul_baseObs` — the second step over the first;
* `twoStepFlow`, ★★ `twoStepFlow_apply`, `continuous_twoStepFlow` — the flow with two added
  pointers as a skew product over the second conserved angle;
* `twoStepInnerShift`, `twoStepOuterShift`, ★ `twoStepFlow_fst_snd`, ★ `twoStepFlow_snd`,
  `continuous_twoStepInnerShift`, `continuous_twoStepOuterShift`,
  `abs_twoStepOuterShift_sub_le` — both pointers' displacements at any start;
* `twoStepDynamics`, `twoStepPointer`, `twoStepReadout`, `isOpenPosMeasure_twoStepMeasure` —
  the arena as a dynamics with a tick readout of three pointers: `0` the arena's own, `1`
  the first added, `2` the second;
* `twoStepArrivalStarts`, `twoStepZeroStarts`, `twoStepReadingStarts` and their openness;
* ★★ `twoStep_arrival_reading`, ★★ `twoStep_idle_reading` — from a start of the open sets,
  the first added pointer's two counts and the second's count are facts of one run;
* `returnDetectorShift_kronecker_add` — a clock beside the event carrier does not change
  the detector's displacement on the fibre `0`;
* `placedOneRunReadout`, `placedOneRunStart` — the instance: the arena of UD-289 with the
  detector of UD-285 as the first added pointer and the clock's pointer as the second;
* ★★★ `released_oneRun_open_starts`, ★★★ `released_oneRun_measure_pos` — **the arrival's
  record and its reading in one run**: from every start of an open set around the prepared
  one, the detector has counted `0` at `1250 (m² + n²)(π/2 − 1/k) − θ` and `1` at
  `1250 (m² + n²)(π/2 + 6/k) − θ`, and at every flow time of the reading window the clock's
  pointer has counted a `c` with `|2π c − R (625π (m² + n²) − θ)| ≤ 32π`;
* ★★★ `released_oneRun_idle_open_starts`, ★★★ `released_oneRun_idle_measure_pos` — the
  control: no event, the detector has counted `0` and the clock's pointer runs on.

## Honest scope

⚠️ **The count is not written by the arrival.** The detector and the clock's pointer are
two pointers driven by the same return carrier: the detector advances while the carrier is
in the far half, the clock's pointer stops while it is there. The run holds both records.
No device reads the clock's pointer when the detector's count changes, and no single fact
says "the arrival happened at count `c`".

⚠️ **The pointers do not act on each other or on the carriers at the prepared start.** That
start is on the fibres where both profiles vanish. On the open set around it the couplings
act, and there only the three counts are given.

⚠️ **The open set is not exhibited**, the run off the prepared start is not described, the
clock's count may differ from start to start, and nothing is said for all starts (R2): as
in UD-287 and UD-290.

⚠️ **The rest as UD-289**: the clock does not hop, the gate is a quarter of the ring wide,
the ring has an even number of sites, the count not computed, flow times, the speeds and
`c = 1` supplied.

References: `specs/BACKLOG.md` #437; `specs/unified-record-spacetime-plan.md` (UA-12,
UA-15 (a) (b), UA-17 (c), UA-18 (c) (e), UA-22 (d), UO-26, UD-95, UD-147, UD-285, UD-287,
UD-289, UD-290, UD-291; §9.4, R7); `specs/unified-records-spacetime-task-plans.md` (§9, route (γ8c));
`LF4/PointerStep.lean` (`hamiltonianFlow_stepEnergy`, `map_hamiltonianFlow_stepEnergy`,
`hamiltonianFlow_congr`); `LF4/TriCoupledFlow.lean` (`TriSigma`, the same step over a
two-torus arena); `RecordLayer/UnifiedReleasedOpen.lean` (`stepShift`, `stepShift_released`,
`released_shifted_shift_bounds`); `RecordLayer/UnifiedReleasedReadingOpen.lean`
(`released_obs_open_shift_bound`, `abs_arenaObs_placedGate_le_one`);
`RecordLayer/UnifiedGatedReading.lean` (`gated_pointer_count`);
`RecordLayer/TickCountLaw.lean` (`isTickCount_pointer`); `specs/future-work.md`.
-/

@[expose] public section

noncomputable section

open CSD.CV CSD.LF4 CSD.SigmaLayer Projectivization Matrix.UnitaryGroup MeasureTheory
open NormedSpace Set
open scoped Manifold ContDiff Matrix Matrix.Norms.L2Operator LinearAlgebra.Projectivization
open scoped Topology Kronecker

namespace CSD.RecordLayer

/-! ### The second step over the first -/

section Base

variable {N : ℕ} {h : ℝ → ℝ} {H G : KSigma (N + 1) → ℝ}

/-- On a fibre where the added pointer's profile vanishes, the arena moves by its own
flow. -/
theorem stepFlow_fst_of_lift_eq_zero (hH : ContMDiff 𝓘(ℝ, ArenaModel N) 𝓘(ℝ, ℝ) ∞ H)
    (hG : ContMDiff 𝓘(ℝ, ArenaModel N) 𝓘(ℝ, ℝ) ∞ G) (hh : Function.Periodic h 1)
    (hch : ContDiff ℝ ∞ h) (s : KSigma (N + 1)) {χ : KTorus} (h0 : hh.lift χ.2 = 0) (u : ℝ) :
    ((stepForm_isSymplectic (arenaForm_isSymplectic N)).hamiltonianFlow
        (contMDiff_stepEnergy hH hG hh hch) u (s, χ)).1
      = (arenaForm_isSymplectic N).hamiltonianFlow hH u s := by
  rw [hamiltonianFlow_stepEnergy_fst (arenaForm_isSymplectic N) hH hG hh hch u s χ]
  exact congrFun (congrFun (hamiltonianFlow_congr (arenaForm_isSymplectic N)
    (by rw [h0, zero_smul, add_zero]) _ hH) u) s

/-- **An observable of the arena, read on the arena with one added pointer.** -/
def baseObs (G : KSigma (N + 1) → ℝ) (q : EchoSigma N) : ℝ :=
  G q.1

theorem contMDiff_baseObs (hG : ContMDiff 𝓘(ℝ, ArenaModel N) 𝓘(ℝ, ℝ) ∞ G) :
    ContMDiff 𝓘(ℝ, EchoModel N) 𝓘(ℝ, ℝ) ∞ (baseObs G) :=
  hG.comp (Prod.contMDiff_fst_self (E := ArenaModel N) (F := ℝ × ℝ) (M := KSigma (N + 1))
    (N := KTorus))

/-- The angle of a point of the circle in the arc `(lo, hi) ⊆ (0, 1]`. -/
theorem rep_of_mem_coe_Ioo {x : AddCircle (1 : ℝ)} {lo hi : ℝ} (h0 : 0 ≤ lo) (h1 : hi ≤ 1)
    (hx : x ∈ ((↑) : ℝ → AddCircle (1 : ℝ)) '' Ioo lo hi) : lo < rep x ∧ rep x < hi := by
  obtain ⟨y, hy, hyx⟩ := hx
  rw [← hyx, rep_coe_of_mem_Ioc ⟨by linarith [hy.1], by linarith [hy.2]⟩]
  exact hy

end Base

/-! ### The arena with two added pointers -/

section Two

variable {N : ℕ} {h₁ h₂ : ℝ → ℝ} {H G₁ G₂ : KSigma (N + 1) → ℝ}
  (hH : ContMDiff 𝓘(ℝ, ArenaModel N) 𝓘(ℝ, ℝ) ∞ H)
  (hG₁ : ContMDiff 𝓘(ℝ, ArenaModel N) 𝓘(ℝ, ℝ) ∞ G₁)
  (hG₂ : ContMDiff 𝓘(ℝ, ArenaModel N) 𝓘(ℝ, ℝ) ∞ G₂)
  (hh₁ : Function.Periodic h₁ 1) (hch₁ : ContDiff ℝ ∞ h₁)
  (hh₂ : Function.Periodic h₂ 1) (hch₂ : ContDiff ℝ ∞ h₂)

/-- ★ **Adding `c G₂` to the energy with one added pointer is adding it to the arena's
energy.** -/
theorem stepEnergy_add_smul_baseObs (c : ℝ) :
    stepEnergy H G₁ hh₁ + c • baseObs G₂ = stepEnergy (H + c • G₂) G₁ hh₁ := by
  funext q
  simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, stepEnergy, baseObs]
  ring

/-- **The flow with two added pointers**: the Hamiltonian flow on `(KSigma × T²) × T²` of
`H(s) + G₁(s) h₁(χ₂) + G₂(s) h₂(ψ₂)`. -/
def twoStepFlow (t : ℝ) : TriSigma N → TriSigma N :=
  (stepForm_isSymplectic (stepForm_isSymplectic (arenaForm_isSymplectic N))).hamiltonianFlow
    (contMDiff_stepEnergy (contMDiff_stepEnergy hH hG₁ hh₁ hch₁) (contMDiff_baseObs hG₂)
      hh₂ hch₂) t

/-- ★★ **The flow with two added pointers is a skew product over the second conserved
angle.** With `ψ₂` held, the arena and the first added pointer move by the flow of the arena
with one added pointer for the energy `H + h₂(ψ₂) G₂`; the second pointer's moving angle
advances by `h₂'(ψ₂)` times the accumulated `G₂`. -/
theorem twoStepFlow_apply (t : ℝ) (x : EchoSigma N) (ψ : KTorus) :
    twoStepFlow hH hG₁ hG₂ hh₁ hch₁ hh₂ hch₂ t (x, ψ)
      = ((stepForm_isSymplectic (arenaForm_isSymplectic N)).hamiltonianFlow
            (contMDiff_stepEnergy (contMDiff_add_const_smul hH hG₂ (hh₂.lift ψ.2)) hG₁ hh₁
              hch₁) t x,
          (ψ.1 + ((hh₂.deriv_periodic.lift ψ.2 * ∫ u in (0 : ℝ)..t,
              G₂ ((stepForm_isSymplectic (arenaForm_isSymplectic N)).hamiltonianFlow
                (contMDiff_stepEnergy (contMDiff_add_const_smul hH hG₂ (hh₂.lift ψ.2)) hG₁ hh₁
                  hch₁) u x).1 : ℝ) : AddCircle (1 : ℝ)), ψ.2)) := by
  have h := hamiltonianFlow_stepEnergy (stepForm_isSymplectic (arenaForm_isSymplectic N))
    (contMDiff_stepEnergy hH hG₁ hh₁ hch₁) (contMDiff_baseObs hG₂) hh₂ hch₂ t x ψ
  have hflow : (stepForm_isSymplectic (arenaForm_isSymplectic N)).hamiltonianFlow
        (contMDiff_add_const_smul (contMDiff_stepEnergy hH hG₁ hh₁ hch₁)
          (contMDiff_baseObs hG₂) (hh₂.lift ψ.2))
      = (stepForm_isSymplectic (arenaForm_isSymplectic N)).hamiltonianFlow
        (contMDiff_stepEnergy (contMDiff_add_const_smul hH hG₂ (hh₂.lift ψ.2)) hG₁ hh₁
          hch₁) :=
    hamiltonianFlow_congr (stepForm_isSymplectic (arenaForm_isSymplectic N))
      (stepEnergy_add_smul_baseObs hh₁ (hh₂.lift ψ.2)) _ _
  simp only [hflow] at h
  exact h

/-- The flow with two added pointers is continuous in time and start. -/
theorem continuous_twoStepFlow :
    Continuous fun p : ℝ × TriSigma N => twoStepFlow hH hG₁ hG₂ hh₁ hch₁ hh₂ hch₂ p.1 p.2 :=
  continuous_integralFlow ((stepForm_isSymplectic (stepForm_isSymplectic
    (arenaForm_isSymplectic N))).contMDiff_hamiltonianVectorField_tangent
      (contMDiff_stepEnergy (contMDiff_stepEnergy hH hG₁ hh₁ hch₁) (contMDiff_baseObs hG₂)
        hh₂ hch₂))

/-- An observable of the arena along the run is continuous in start and time. -/
theorem continuous_twoStepIntegrand {G : KSigma (N + 1) → ℝ} (hG : Continuous G) :
    Continuous (Function.uncurry fun (z : TriSigma N) (u : ℝ) =>
      G (twoStepFlow hH hG₁ hG₂ hh₁ hch₁ hh₂ hch₂ u z).1.1) :=
  hG.comp (continuous_fst.comp (continuous_fst.comp
    ((continuous_twoStepFlow hH hG₁ hG₂ hh₁ hch₁ hh₂ hch₂).comp
      (continuous_snd.prodMk continuous_fst))))

/-- On a fibre where the second pointer's profile vanishes, the arena with the first added
pointer moves by its own flow. -/
theorem twoStepFlow_fst_of_lift_eq_zero (x : EchoSigma N) {ψ : KTorus}
    (h0 : hh₂.lift ψ.2 = 0) (u : ℝ) :
    (twoStepFlow hH hG₁ hG₂ hh₁ hch₁ hh₂ hch₂ u (x, ψ)).1
      = (stepForm_isSymplectic (arenaForm_isSymplectic N)).hamiltonianFlow
        (contMDiff_stepEnergy hH hG₁ hh₁ hch₁) u x := by
  rw [twoStepFlow_apply]
  exact congrFun (congrFun (hamiltonianFlow_congr
    (stepForm_isSymplectic (arenaForm_isSymplectic N))
    (by rw [h0, zero_smul, add_zero])
    (contMDiff_stepEnergy (contMDiff_add_const_smul hH hG₂ (hh₂.lift ψ.2)) hG₁ hh₁ hch₁)
    (contMDiff_stepEnergy hH hG₁ hh₁ hch₁)) u) x

/-! ### Both pointers' displacements at any start -/

/-- **The first added pointer's displacement** from the start `z` at the flow time `t`. -/
def twoStepInnerShift (z : TriSigma N) (t : ℝ) : ℝ :=
  hh₁.deriv_periodic.lift z.1.2.2 * ∫ u in (0 : ℝ)..t,
    G₁ (twoStepFlow hH hG₁ hG₂ hh₁ hch₁ hh₂ hch₂ u z).1.1

/-- **The second added pointer's displacement** from the start `z` at the flow time `t`. -/
def twoStepOuterShift (z : TriSigma N) (t : ℝ) : ℝ :=
  hh₂.deriv_periodic.lift z.2.2 * ∫ u in (0 : ℝ)..t,
    G₂ (twoStepFlow hH hG₁ hG₂ hh₁ hch₁ hh₂ hch₂ u z).1.1

theorem twoStepInnerShift_zero (z : TriSigma N) :
    twoStepInnerShift hH hG₁ hG₂ hh₁ hch₁ hh₂ hch₂ z 0 = 0 := by
  unfold twoStepInnerShift
  rw [intervalIntegral.integral_same, mul_zero]

/-- ★ **The first added pointer's displacement is continuous in the start and the flow time
together.** -/
theorem continuous_twoStepInnerShift :
    Continuous fun p : TriSigma N × ℝ =>
      twoStepInnerShift hH hG₁ hG₂ hh₁ hch₁ hh₂ hch₂ p.1 p.2 :=
  ((continuous_periodicLift _ (hch₁.continuous_deriv (by simp))).comp
      (continuous_snd.comp (continuous_snd.comp (continuous_fst.comp continuous_fst)))).mul
    (intervalIntegral.continuous_parametric_primitive_of_continuous (μ := volume)
      (continuous_twoStepIntegrand hH hG₁ hG₂ hh₁ hch₁ hh₂ hch₂ hG₁.continuous))

/-- ★ **The second added pointer's displacement is continuous in the start and the flow time
together.** -/
theorem continuous_twoStepOuterShift :
    Continuous fun p : TriSigma N × ℝ =>
      twoStepOuterShift hH hG₁ hG₂ hh₁ hch₁ hh₂ hch₂ p.1 p.2 :=
  ((continuous_periodicLift _ (hch₂.continuous_deriv (by simp))).comp
      (continuous_snd.comp (continuous_snd.comp continuous_fst))).mul
    (intervalIntegral.continuous_parametric_primitive_of_continuous (μ := volume)
      (continuous_twoStepIntegrand hH hG₁ hG₂ hh₁ hch₁ hh₂ hch₂ hG₂.continuous))

/-- ★ **The second added pointer at the flow time `t`** is its start moved by its
displacement, from every start. -/
theorem twoStepFlow_snd (z : TriSigma N) (t : ℝ) :
    (twoStepFlow hH hG₁ hG₂ hh₁ hch₁ hh₂ hch₂ t z).2
      = pshift (twoStepOuterShift hH hG₁ hG₂ hh₁ hch₁ hh₂ hch₂ z t) z.2 := by
  obtain ⟨x, ψ⟩ := z
  have hb : ∀ u : ℝ, (twoStepFlow hH hG₁ hG₂ hh₁ hch₁ hh₂ hch₂ u (x, ψ)).1
      = (stepForm_isSymplectic (arenaForm_isSymplectic N)).hamiltonianFlow
        (contMDiff_stepEnergy (contMDiff_add_const_smul hH hG₂ (hh₂.lift ψ.2)) hG₁ hh₁
          hch₁) u x := fun u => by
    rw [twoStepFlow_apply]
  show (twoStepFlow hH hG₁ hG₂ hh₁ hch₁ hh₂ hch₂ t (x, ψ)).2
    = (ψ.1 + ((twoStepOuterShift hH hG₁ hG₂ hh₁ hch₁ hh₂ hch₂ (x, ψ) t : ℝ) :
        AddCircle (1 : ℝ)), ψ.2)
  unfold twoStepOuterShift
  simp only [hb]
  rw [twoStepFlow_apply]

/-- ★ **The first added pointer at the flow time `t`** is its start moved by its
displacement, from every start. -/
theorem twoStepFlow_fst_snd (z : TriSigma N) (t : ℝ) :
    (twoStepFlow hH hG₁ hG₂ hh₁ hch₁ hh₂ hch₂ t z).1.2
      = pshift (twoStepInnerShift hH hG₁ hG₂ hh₁ hch₁ hh₂ hch₂ z t) z.1.2 := by
  obtain ⟨x, ψ⟩ := z
  have hb : ∀ u : ℝ, (twoStepFlow hH hG₁ hG₂ hh₁ hch₁ hh₂ hch₂ u (x, ψ)).1
      = (stepForm_isSymplectic (arenaForm_isSymplectic N)).hamiltonianFlow
        (contMDiff_stepEnergy (contMDiff_add_const_smul hH hG₂ (hh₂.lift ψ.2)) hG₁ hh₁
          hch₁) u x := fun u => by
    rw [twoStepFlow_apply]
  unfold twoStepInnerShift
  simp only [hb]
  exact stepPointer_flow (contMDiff_add_const_smul hH hG₂ (hh₂.lift ψ.2)) hG₁ hh₁ hch₁ x t

/-- On a fibre where the second pointer's profile vanishes, the first added pointer's
displacement is the one of the arena with that pointer alone. -/
theorem twoStepInnerShift_of_lift_eq_zero (x : EchoSigma N) {ψ : KTorus}
    (h0 : hh₂.lift ψ.2 = 0) (t : ℝ) :
    twoStepInnerShift hH hG₁ hG₂ hh₁ hch₁ hh₂ hch₂ (x, ψ) t
      = stepShift hH hG₁ hh₁ hch₁ x t := by
  unfold twoStepInnerShift stepShift
  simp only [twoStepFlow_fst_of_lift_eq_zero hH hG₁ hG₂ hh₁ hch₁ hh₂ hch₂ x h0]

/-- On the fibres where both profiles vanish, the second added pointer's displacement is
the one of the arena with that pointer alone. -/
theorem twoStepOuterShift_of_lift_eq_zero (s : KSigma (N + 1)) {χ ψ : KTorus}
    (h1 : hh₁.lift χ.2 = 0) (h2 : hh₂.lift ψ.2 = 0) (t : ℝ) :
    twoStepOuterShift hH hG₁ hG₂ hh₁ hch₁ hh₂ hch₂ ((s, χ), ψ) t
      = stepShift hH hG₂ hh₂ hch₂ (s, ψ) t := by
  unfold twoStepOuterShift stepShift
  simp only [twoStepFlow_fst_of_lift_eq_zero hH hG₁ hG₂ hh₁ hch₁ hh₂ hch₂ (s, χ) h2,
    stepFlow_fst_of_lift_eq_zero hH hG₁ hh₁ hch₁ s h1,
    stepFlow_fst_of_lift_eq_zero hH hG₂ hh₂ hch₂ s h2]

/-- With `G₁ ≤ 0` everywhere and `h₁'(χ₂) ≤ 0` the first added pointer never turns back. -/
theorem monotoneOn_twoStepInnerShift (hG0 : ∀ s, G₁ s ≤ 0) (z : TriSigma N)
    (hρ : hh₁.deriv_periodic.lift z.1.2.2 ≤ 0) (T : ℝ) :
    MonotoneOn (fun t : ℝ => twoStepInnerShift hH hG₁ hG₂ hh₁ hch₁ hh₂ hch₂ z t)
      (Icc 0 T) := by
  intro a _ b _ hab
  have hc : Continuous fun u : ℝ => G₁ (twoStepFlow hH hG₁ hG₂ hh₁ hch₁ hh₂ hch₂ u z).1.1 :=
    (continuous_twoStepIntegrand hH hG₁ hG₂ hh₁ hch₁ hh₂ hch₂ hG₁.continuous).comp
      (continuous_const.prodMk continuous_id)
  have hadd := intervalIntegral.integral_add_adjacent_intervals (μ := volume)
    (hc.intervalIntegrable 0 a) (hc.intervalIntegrable a b)
  have hnn : 0 ≤ ∫ u in a..b, -G₁ (twoStepFlow hH hG₁ hG₂ hh₁ hch₁ hh₂ hch₂ u z).1.1 :=
    intervalIntegral.integral_nonneg hab fun _ _ => neg_nonneg.2 (hG0 _)
  rw [intervalIntegral.integral_neg] at hnn
  show twoStepInnerShift hH hG₁ hG₂ hh₁ hch₁ hh₂ hch₂ z a
    ≤ twoStepInnerShift hH hG₁ hG₂ hh₁ hch₁ hh₂ hch₂ z b
  unfold twoStepInnerShift
  rw [← hadd, mul_add]
  linarith [mul_nonneg_of_nonpos_of_nonpos hρ (neg_nonneg.1 hnn)]

/-- **The second added pointer's travel at any start.** With `|G₂| ≤ C` everywhere, between
two flow times its displacement changes by at most `|h₂'(ψ₂)| C (t − s)`. -/
theorem abs_twoStepOuterShift_sub_le {C : ℝ} (hGb : ∀ s, |G₂ s| ≤ C) (z : TriSigma N)
    {s t : ℝ} (hst : s ≤ t) :
    |twoStepOuterShift hH hG₁ hG₂ hh₁ hch₁ hh₂ hch₂ z t
        - twoStepOuterShift hH hG₁ hG₂ hh₁ hch₁ hh₂ hch₂ z s|
      ≤ |hh₂.deriv_periodic.lift z.2.2| * (C * (t - s)) := by
  have hc : Continuous fun u : ℝ => G₂ (twoStepFlow hH hG₁ hG₂ hh₁ hch₁ hh₂ hch₂ u z).1.1 :=
    (continuous_twoStepIntegrand hH hG₁ hG₂ hh₁ hch₁ hh₂ hch₂ hG₂.continuous).comp
      (continuous_const.prodMk continuous_id)
  have hsub := intervalIntegral.integral_interval_sub_left (μ := volume)
    (hc.intervalIntegrable 0 t) (hc.intervalIntegrable 0 s)
  have hb : ‖∫ u in s..t, G₂ (twoStepFlow hH hG₁ hG₂ hh₁ hch₁ hh₂ hch₂ u z).1.1‖
      ≤ C * |t - s| :=
    intervalIntegral.norm_integral_le_of_norm_le_const fun u _ => by
      rw [Real.norm_eq_abs]
      exact hGb _
  rw [Real.norm_eq_abs, abs_of_nonneg (sub_nonneg.2 hst)] at hb
  unfold twoStepOuterShift
  rw [← mul_sub, hsub, abs_mul]
  exact mul_le_mul_of_nonneg_left hb (abs_nonneg _)

/-! ### The arena as a dynamics with a tick readout of three pointers -/

set_option synthInstance.maxSize 1024 in
/-- **The arena with two added pointers as a `ConstraintDynamics`**: the flow
`twoStepFlow`, with the measure `μ_FS ⊗ vol ⊗ vol ⊗ vol`. -/
def twoStepDynamics (p₀ : CPN (N + 1)) : ConstraintDynamics (TriSigma N) where
  muL := ⟨((kMuL p₀).prod (volume : Measure KTorus)).prod (volume : Measure KTorus),
    inferInstance⟩
  flow := twoStepFlow hH hG₁ hG₂ hh₁ hch₁ hh₂ hch₂
  measurable_flow t := ((stepForm_isSymplectic (stepForm_isSymplectic
    (arenaForm_isSymplectic N))).continuous_hamiltonianFlow
      (contMDiff_stepEnergy (contMDiff_stepEnergy hH hG₁ hh₁ hch₁) (contMDiff_baseObs hG₂)
        hh₂ hch₂) t).measurable
  flow_zero x :=
    integralFlow_zero ((stepForm_isSymplectic (stepForm_isSymplectic
      (arenaForm_isSymplectic N))).contMDiff_hamiltonianVectorField_tangent
        (contMDiff_stepEnergy (contMDiff_stepEnergy hH hG₁ hh₁ hch₁) (contMDiff_baseObs hG₂)
          hh₂ hch₂)) x
  flow_add s t x :=
    integralFlow_add ((stepForm_isSymplectic (stepForm_isSymplectic
      (arenaForm_isSymplectic N))).contMDiff_hamiltonianVectorField_tangent
        (contMDiff_stepEnergy (contMDiff_stepEnergy hH hG₁ hh₁ hch₁) (contMDiff_baseObs hG₂)
          hh₂ hch₂)) s t x
  flow_preserves t :=
    ⟨((stepForm_isSymplectic (stepForm_isSymplectic
        (arenaForm_isSymplectic N))).continuous_hamiltonianFlow
        (contMDiff_stepEnergy (contMDiff_stepEnergy hH hG₁ hh₁ hch₁) (contMDiff_baseObs hG₂)
          hh₂ hch₂) t).measurable,
      map_hamiltonianFlow_stepEnergy (stepForm_isSymplectic (arenaForm_isSymplectic N))
        (contMDiff_stepEnergy hH hG₁ hh₁ hch₁) (contMDiff_baseObs hG₂) hh₂ hch₂
        ((kMuL p₀).prod (volume : Measure KTorus)) t fun c => by
          rw [hamiltonianFlow_congr (stepForm_isSymplectic (arenaForm_isSymplectic N))
            (stepEnergy_add_smul_baseObs hh₁ c) _
            (contMDiff_stepEnergy (contMDiff_add_const_smul hH hG₂ c) hG₁ hh₁ hch₁)]
          exact map_hamiltonianFlow_stepEnergy (arenaForm_isSymplectic N)
            (contMDiff_add_const_smul hH hG₂ c) hG₁ hh₁ hch₁ (kMuL p₀) t
            fun _ => kMuL_map_hamiltonianFlow N p₀ _ t⟩

/-- **The three pointers**: `0` the arena's own, `1` the first added, `2` the second. -/
def twoStepPointer : Fin 3 → TriSigma N → KTorus
  | 0, z => z.1.1.2
  | 1, z => z.1.2
  | 2, z => z.2

theorem continuous_twoStepPointer : ∀ i : Fin 3, Continuous (twoStepPointer (N := N) i)
  | 0 => continuous_snd.comp (continuous_fst.comp continuous_fst)
  | 1 => continuous_snd.comp continuous_fst
  | 2 => continuous_snd

set_option synthInstance.maxSize 1024 in
/-- **The tick readout of the three pointers**: each rests when its first angle is in
`readyArc 2` and displays when it is in `displayArc`. -/
def twoStepReadout (p₀ : CPN (N + 1)) :
    TickReadout (twoStepDynamics hH hG₁ hG₂ hh₁ hch₁ hh₂ hch₂ p₀) (Fin 3) where
  rest i := twoStepPointer i ⁻¹' readyArc 2
  disp i := twoStepPointer i ⁻¹' displayArc
  continuous_flow := continuous_twoStepFlow hH hG₁ hG₂ hh₁ hch₁ hh₂ hch₂
  rest_sigmaClosed i := isSigmaClosed_readyArc.preimage (continuous_twoStepPointer i)
  disp_sigmaClosed i := isSigmaClosed_displayArc.preimage (continuous_twoStepPointer i)
  disjoint _ := readyArc_disjoint_displayArc.preimage _

/-- **`μ_FS ⊗ vol ⊗ vol ⊗ vol` is positive on nonempty open sets.** -/
theorem isOpenPosMeasure_twoStepMeasure (p₀ : CPN (N + 1)) :
    (((kMuL p₀).prod (volume : Measure KTorus)).prod
      (volume : Measure KTorus)).IsOpenPosMeasure := by
  have h1 := isOpenPosMeasure_stepMeasure p₀
  have h2 : (volume : Measure KTorus).IsOpenPosMeasure := isOpenPosMeasure_volume_prod
  infer_instance

/-! ### The open sets of starts -/

/-- **The arrival starts for the times `t₁`, `t`**: the first added pointer's angle in the
open arc `(0, 1/6)`, its rate `h₁'(χ₂) < 0`, and its displacement below `1/6` at `t₁` and
in `(1/3, 1)` at `t`. -/
def twoStepArrivalStarts (t₁ t : ℝ) : Set (TriSigma N) :=
  {z | z.1.2.1 ∈ ((↑) : ℝ → AddCircle (1 : ℝ)) '' Ioo (0 : ℝ) (1 / 6)
    ∧ hh₁.deriv_periodic.lift z.1.2.2 < 0
    ∧ twoStepInnerShift hH hG₁ hG₂ hh₁ hch₁ hh₂ hch₂ z t₁ < 1 / 6
    ∧ 1 / 3 < twoStepInnerShift hH hG₁ hG₂ hh₁ hch₁ hh₂ hch₂ z t
    ∧ twoStepInnerShift hH hG₁ hG₂ hh₁ hch₁ hh₂ hch₂ z t < 1}

/-- **The idle starts for the time `t`**: the first added pointer's angle in `(0, 1/6)`,
its rate `h₁'(χ₂) < 0`, and its displacement below `1/6` at `t`. -/
def twoStepZeroStarts (t : ℝ) : Set (TriSigma N) :=
  {z | z.1.2.1 ∈ ((↑) : ℝ → AddCircle (1 : ℝ)) '' Ioo (0 : ℝ) (1 / 6)
    ∧ hh₁.deriv_periodic.lift z.1.2.2 < 0
    ∧ twoStepInnerShift hH hG₁ hG₂ hh₁ hch₁ hh₂ hch₂ z t < 1 / 6}

/-- **The reading starts around `z₀`**: the second added pointer's displacement within `η`
of that of `z₀` at every flow time of `[0, T]`, its rate below `v`, and its angle in the
open arc `(a − ζ, a + ζ)`. -/
def twoStepReadingStarts (z₀ : TriSigma N) (T η v a ζ : ℝ) : Set (TriSigma N) :=
  {z | (∀ t ∈ Icc (0 : ℝ) T,
      |twoStepOuterShift hH hG₁ hG₂ hh₁ hch₁ hh₂ hch₂ z t
        - twoStepOuterShift hH hG₁ hG₂ hh₁ hch₁ hh₂ hch₂ z₀ t| < η)
    ∧ 2 * |hh₂.deriv_periodic.lift z.2.2| < v
    ∧ z.2.1 ∈ ((↑) : ℝ → AddCircle (1 : ℝ)) '' Ioo (a - ζ) (a + ζ)}

theorem isOpen_twoStepArrivalStarts (t₁ t : ℝ) :
    IsOpen (twoStepArrivalStarts hH hG₁ hG₂ hh₁ hch₁ hh₂ hch₂ t₁ t) := by
  have hl : Continuous fun z : TriSigma N => hh₁.deriv_periodic.lift z.1.2.2 :=
    (continuous_periodicLift _ (hch₁.continuous_deriv (by simp))).comp
      (continuous_snd.comp (continuous_snd.comp continuous_fst))
  have hs : ∀ u : ℝ, Continuous fun z : TriSigma N =>
      twoStepInnerShift hH hG₁ hG₂ hh₁ hch₁ hh₂ hch₂ z u := fun u =>
    (continuous_twoStepInnerShift hH hG₁ hG₂ hh₁ hch₁ hh₂ hch₂).comp
      (continuous_id.prodMk continuous_const)
  exact ((QuotientAddGroup.isOpenMap_coe _ isOpen_Ioo).preimage
      (continuous_fst.comp (continuous_snd.comp continuous_fst))).and
    ((isOpen_lt hl continuous_const).and ((isOpen_lt (hs t₁) continuous_const).and
      ((isOpen_lt continuous_const (hs t)).and (isOpen_lt (hs t) continuous_const))))

theorem isOpen_twoStepZeroStarts (t : ℝ) :
    IsOpen (twoStepZeroStarts hH hG₁ hG₂ hh₁ hch₁ hh₂ hch₂ t) := by
  have hl : Continuous fun z : TriSigma N => hh₁.deriv_periodic.lift z.1.2.2 :=
    (continuous_periodicLift _ (hch₁.continuous_deriv (by simp))).comp
      (continuous_snd.comp (continuous_snd.comp continuous_fst))
  have hs : Continuous fun z : TriSigma N =>
      twoStepInnerShift hH hG₁ hG₂ hh₁ hch₁ hh₂ hch₂ z t :=
    (continuous_twoStepInnerShift hH hG₁ hG₂ hh₁ hch₁ hh₂ hch₂).comp
      (continuous_id.prodMk continuous_const)
  exact ((QuotientAddGroup.isOpenMap_coe _ isOpen_Ioo).preimage
      (continuous_fst.comp (continuous_snd.comp continuous_fst))).and
    ((isOpen_lt hl continuous_const).and (isOpen_lt hs continuous_const))

theorem isOpen_twoStepReadingStarts (z₀ : TriSigma N) (T η v a ζ : ℝ) :
    IsOpen (twoStepReadingStarts hH hG₁ hG₂ hh₁ hch₁ hh₂ hch₂ z₀ T η v a ζ) := by
  have hl : Continuous fun z : TriSigma N => 2 * |hh₂.deriv_periodic.lift z.2.2| :=
    continuous_const.mul ((continuous_periodicLift _ (hch₂.continuous_deriv (by simp))).comp
      (continuous_snd.comp continuous_snd)).abs
  have hc : Continuous fun p : TriSigma N × ℝ =>
      |twoStepOuterShift hH hG₁ hG₂ hh₁ hch₁ hh₂ hch₂ p.1 p.2
        - twoStepOuterShift hH hG₁ hG₂ hh₁ hch₁ hh₂ hch₂ z₀ p.2| :=
    ((continuous_twoStepOuterShift hH hG₁ hG₂ hh₁ hch₁ hh₂ hch₂).sub
      ((continuous_twoStepOuterShift hH hG₁ hG₂ hh₁ hch₁ hh₂ hch₂).comp
        (continuous_const.prodMk continuous_snd))).abs
  have htube : IsOpen {z : TriSigma N | ∀ t ∈ Icc (0 : ℝ) T,
      |twoStepOuterShift hH hG₁ hG₂ hh₁ hch₁ hh₂ hch₂ z t
        - twoStepOuterShift hH hG₁ hG₂ hh₁ hch₁ hh₂ hch₂ z₀ t| < η} := by
    rw [isOpen_iff_eventually]
    intro z hz
    exact isCompact_Icc.eventually_forall_of_forall_eventually
      (P := fun (y : TriSigma N) (t : ℝ) =>
        |twoStepOuterShift hH hG₁ hG₂ hh₁ hch₁ hh₂ hch₂ y t
          - twoStepOuterShift hH hG₁ hG₂ hh₁ hch₁ hh₂ hch₂ z₀ t| < η)
      fun t ht => (isOpen_lt hc continuous_const).mem_nhds (hz t ht)
  exact htube.and ((isOpen_lt hl continuous_const).and
    ((QuotientAddGroup.isOpenMap_coe _ isOpen_Ioo).preimage
      (continuous_fst.comp continuous_snd)))

theorem mem_twoStepReadingStarts_self (z₀ : TriSigma N) (T : ℝ) {η v a ζ : ℝ} (hη : 0 < η)
    (hv : 2 * |hh₂.deriv_periodic.lift z₀.2.2| < v)
    (ha : z₀.2.1 ∈ ((↑) : ℝ → AddCircle (1 : ℝ)) '' Ioo (a - ζ) (a + ζ)) :
    z₀ ∈ twoStepReadingStarts hH hG₁ hG₂ hh₁ hch₁ hh₂ hch₂ z₀ T η v a ζ :=
  ⟨fun t _ => by rw [sub_self, abs_zero]; exact hη, hv, ha⟩

/-! ### The three facts of one run -/

/-- **The first added pointer's count, at any start.** If its displacement does not
decrease on `[0, T]`, its count at `T` is the number of turns of `tickIndices` for the
displacement at `T`. -/
theorem twoStep_inner_isTickCount (z : TriSigma N) {T : ℝ} (hT : 0 ≤ T)
    (hm : MonotoneOn (fun t : ℝ => twoStepInnerShift hH hG₁ hG₂ hh₁ hch₁ hh₂ hch₂ z t)
      (Icc 0 T)) :
    IsTickCount {y : TriSigma N | twoStepPointer 1 y ∈ readyArc 2}
      {y : TriSigma N | twoStepPointer 1 y ∈ displayArc}
      (fun s => twoStepFlow hH hG₁ hG₂ hh₁ hch₁ hh₂ hch₂ s z) T
      (tickIndices (1 / 6) (1 / 3) (rep z.1.2.1)
        (twoStepInnerShift hH hG₁ hG₂ hh₁ hch₁ hh₂ hch₂ z T)).card :=
  isTickCount_pointer (π := twoStepPointer (N := N) 1) (q := z.1.2)
    (D := fun t => twoStepInnerShift hH hG₁ hG₂ hh₁ hch₁ hh₂ hch₂ z t) hT
    ((continuous_twoStepInnerShift hH hG₁ hG₂ hh₁ hch₁ hh₂ hch₂).comp
      (continuous_const.prodMk continuous_id)).continuousOn hm
    (twoStepInnerShift_zero hH hG₁ hG₂ hh₁ hch₁ hh₂ hch₂ z)
    fun t _ _ => twoStepFlow_fst_snd hH hG₁ hG₂ hh₁ hch₁ hh₂ hch₂ z t

/-- ★ **From an arrival start the first added pointer has counted `0` at `t₁` and `1` at
`t`.** -/
theorem twoStepArrivalStarts_counts (hG0 : ∀ s, G₁ s ≤ 0) {z : TriSigma N} {t₁ t : ℝ}
    (ht₁ : 0 ≤ t₁) (ht : 0 ≤ t)
    (hz : z ∈ twoStepArrivalStarts hH hG₁ hG₂ hh₁ hch₁ hh₂ hch₂ t₁ t) :
    IsTickCount {y : TriSigma N | twoStepPointer 1 y ∈ readyArc 2}
        {y : TriSigma N | twoStepPointer 1 y ∈ displayArc}
        (fun s => twoStepFlow hH hG₁ hG₂ hh₁ hch₁ hh₂ hch₂ s z) t₁ 0
      ∧ IsTickCount {y : TriSigma N | twoStepPointer 1 y ∈ readyArc 2}
        {y : TriSigma N | twoStepPointer 1 y ∈ displayArc}
        (fun s => twoStepFlow hH hG₁ hG₂ hh₁ hch₁ hh₂ hch₂ s z) t 1 := by
  obtain ⟨harc, hρ, h1, h2, h3⟩ := hz
  obtain ⟨hr0, hr1⟩ := rep_of_mem_coe_Ioo le_rfl (by norm_num) harc
  have c0 := twoStep_inner_isTickCount hH hG₁ hG₂ hh₁ hch₁ hh₂ hch₂ z ht₁
    (monotoneOn_twoStepInnerShift hH hG₁ hG₂ hh₁ hch₁ hh₂ hch₂ hG0 z hρ.le t₁)
  rw [card_tickIndices_eq_zero_of_ready hr0 (by linarith)] at c0
  have c1 := twoStep_inner_isTickCount hH hG₁ hG₂ hh₁ hch₁ hh₂ hch₂ z ht
    (monotoneOn_twoStepInnerShift hH hG₁ hG₂ hh₁ hch₁ hh₂ hch₂ hG0 z hρ.le t)
  rw [card_tickIndices_eq_one_of_ready hr0 hr1.le (by linarith) (by linarith)] at c1
  exact ⟨c0, c1⟩

/-- ★ **From an idle start the first added pointer has counted `0` at `t`.** -/
theorem twoStepZeroStarts_count (hG0 : ∀ s, G₁ s ≤ 0) {z : TriSigma N} {t : ℝ} (ht : 0 ≤ t)
    (hz : z ∈ twoStepZeroStarts hH hG₁ hG₂ hh₁ hch₁ hh₂ hch₂ t) :
    IsTickCount {y : TriSigma N | twoStepPointer 1 y ∈ readyArc 2}
      {y : TriSigma N | twoStepPointer 1 y ∈ displayArc}
      (fun s => twoStepFlow hH hG₁ hG₂ hh₁ hch₁ hh₂ hch₂ s z) t 0 := by
  obtain ⟨harc, hρ, h1⟩ := hz
  obtain ⟨hr0, hr1⟩ := rep_of_mem_coe_Ioo le_rfl (by norm_num) harc
  have c0 := twoStep_inner_isTickCount hH hG₁ hG₂ hh₁ hch₁ hh₂ hch₂ z ht
    (monotoneOn_twoStepInnerShift hH hG₁ hG₂ hh₁ hch₁ hh₂ hch₂ hG0 z hρ.le t)
  rwa [card_tickIndices_eq_zero_of_ready hr0 (by linarith)] at c0

set_option synthInstance.maxSize 1024 in
/-- ★★ **The arrival's record and a gated pointer's reading in one run.** An arena with two
added pointers, `G₁ ≤ 0` and `|G₂| ≤ 2` everywhere. The run from `z₀` has a second
displacement within `δ` of the swing `A (1 − cos R t)` up to `t_a` and changing by at most
`cl` between flow times of `[t_b, t_c]`. From a start `z` that is an arrival start for
`t₁`, `t₂` and a reading start around `z₀` up to `t_c`, with the arc `(a − ζ, a + ζ)`
satisfying the four conditions of a swing for `δ + η` and `cl + 2η ≤ 1/6`: at every flow
time `t` of `[t_b, t_c]` there is a number `n` such that "the first pointer has counted `0`
at `t₁`", "it has counted `1` at `t₂`" and "the second pointer has counted `n` at `t`" are
recorded facts of the one run from `z`, and
`|2π n − R t_a| ≤ 2π (3 v (t_b − t_a) + 7/2)`. -/
theorem twoStep_arrival_reading (p₀ : CPN (N + 1)) (hG₁0 : ∀ s, G₁ s ≤ 0)
    (hG₂b : ∀ s, |G₂ s| ≤ 2) {z₀ z : TriSigma N} {R A δ η cl v a ζ t₁ t₂ ta tb tc : ℝ}
    (hR : 0 < R) (hA : 0 < A) (hδ : 0 ≤ δ) (hη : 0 ≤ η) (ht₁ : 0 ≤ t₁) (ht₂ : 0 ≤ t₂)
    (hta : 0 ≤ ta) (hab : ta ≤ tb) (hbc : tb ≤ tc)
    (hopen : ∀ t, 0 ≤ t → t ≤ ta →
      |twoStepOuterShift hH hG₁ hG₂ hh₁ hch₁ hh₂ hch₂ z₀ t - A * (1 - Real.cos (R * t))| ≤ δ)
    (hclosed : ∀ s t, tb ≤ s → s ≤ t → t ≤ tc →
      |twoStepOuterShift hH hG₁ hG₂ hh₁ hch₁ hh₂ hch₂ z₀ t
        - twoStepOuterShift hH hG₁ hG₂ hh₁ hch₁ hh₂ hch₂ z₀ s| ≤ cl)
    (hz₁ : z ∈ twoStepArrivalStarts hH hG₁ hG₂ hh₁ hch₁ hh₂ hch₂ t₁ t₂)
    (hz₂ : z ∈ twoStepReadingStarts hH hG₁ hG₂ hh₁ hch₁ hh₂ hch₂ z₀ tc η v a ζ)
    (ha₁ : δ + η ≤ a - ζ) (ha₂ : a + ζ + (δ + η) ≤ 1 / 6)
    (ha₃ : 1 / 3 + (δ + η) ≤ a - ζ + 2 * A) (ha₄ : a + ζ + 2 * A + (δ + η) ≤ 5 / 6)
    (hcl : cl + 2 * η ≤ 1 / 6) :
    ∀ t, tb ≤ t → t ≤ tc → ∃ n : ℕ,
      z ∈ compatibleSet (twoStepReadout hH hG₁ hG₂ hh₁ hch₁ hh₂ hch₂ p₀).semantics
          [TickReadout.startFact (1 : Fin 3) t₁ 0, TickReadout.startFact (1 : Fin 3) t₂ 1,
            TickReadout.startFact (2 : Fin 3) t n]
        ∧ |(n : ℝ) * (2 * Real.pi) - R * ta| ≤ 2 * Real.pi * (3 * v * (tb - ta) + 7 / 2) := by
  obtain ⟨hz, hv, harc⟩ := hz₂
  obtain ⟨r0, r1⟩ := rep_of_mem_coe_Ioo (by linarith) (by linarith) harc
  obtain ⟨c0, c1⟩ := twoStepArrivalStarts_counts hH hG₁ hG₂ hh₁ hch₁ hh₂ hch₂ hG₁0 ht₁ ht₂ hz₁
  have hv0 : 0 ≤ v := ((mul_nonneg zero_le_two (abs_nonneg _)).trans_lt hv).le
  have htac : ta ≤ tc := hab.trans hbc
  obtain ⟨Na, Nb, -, hNa, -, hab', hNb, hall⟩ := gated_pointer_count (Y := EchoSigma N)
    (γ := fun s => twoStepFlow hH hG₁ hG₂ hh₁ hch₁ hh₂ hch₂ s z)
    (q := z.2) (D := fun t => twoStepOuterShift hH hG₁ hG₂ hh₁ hch₁ hh₂ hch₂ z t) (R := R)
    (A := A) (δ := δ + η) (v := v) (ta := ta) (tb := tb) (tc := tc) hR hA
    (add_nonneg hδ hη) hta hab hbc
    (fun t _ _ => twoStepFlow_snd hH hG₁ hG₂ hh₁ hch₁ hh₂ hch₂ z t)
    (fun t ht0 ht1 => by
      have e1 := (hz t ⟨ht0, ht1.trans htac⟩).le
      have e2 := hopen t ht0 ht1
      have e3 := abs_sub_le (twoStepOuterShift hH hG₁ hG₂ hh₁ hch₁ hh₂ hch₂ z t)
        (twoStepOuterShift hH hG₁ hG₂ hh₁ hch₁ hh₂ hch₂ z₀ t) (A * (1 - Real.cos (R * t)))
      linarith)
    (by linarith) (by linarith) (by linarith) (by linarith)
    (fun s t _ hst _ => by
      refine (abs_twoStepOuterShift_sub_le hH hG₁ hG₂ hh₁ hch₁ hh₂ hch₂ hG₂b z hst).trans ?_
      have e : |hh₂.deriv_periodic.lift z.2.2| * (2 * (t - s))
          = 2 * |hh₂.deriv_periodic.lift z.2.2| * (t - s) := by ring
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
  · refine (twoStepReadout hH hG₁ hG₂ hh₁ hch₁ hh₂ hch₂ p₀).mem_compatibleSet_startFacts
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
/-- ★★ **The control in one run.** `G₁ ≤ 0` everywhere. The run from `z₀` has a second
displacement within `δ` of the swing `A (1 − cos R t)` up to `T`. From a start `z` that is
an idle start for `t₂` and a reading start around `z₀` up to `T`, with the arc
`(a − ζ, a + ζ)` satisfying the four conditions of a swing for `δ + η`: at every flow time
`t` of `[0, T]` there is a number `n` such that "the first pointer has counted `0` at `t₂`"
and "the second pointer has counted `n` at `t`" are recorded facts of the one run from `z`,
and `|2π n − R t| ≤ 2π`. -/
theorem twoStep_idle_reading (p₀ : CPN (N + 1)) (hG₁0 : ∀ s, G₁ s ≤ 0)
    {z₀ z : TriSigma N} {R A δ η v a ζ t₂ T : ℝ} (hR : 0 < R) (hA : 0 < A) (hδ : 0 ≤ δ)
    (hη : 0 ≤ η) (ht₂ : 0 ≤ t₂)
    (hopen : ∀ t, 0 ≤ t → t ≤ T →
      |twoStepOuterShift hH hG₁ hG₂ hh₁ hch₁ hh₂ hch₂ z₀ t - A * (1 - Real.cos (R * t))| ≤ δ)
    (hz₁ : z ∈ twoStepZeroStarts hH hG₁ hG₂ hh₁ hch₁ hh₂ hch₂ t₂)
    (hz₂ : z ∈ twoStepReadingStarts hH hG₁ hG₂ hh₁ hch₁ hh₂ hch₂ z₀ T η v a ζ)
    (ha₁ : δ + η ≤ a - ζ) (ha₂ : a + ζ + (δ + η) ≤ 1 / 6)
    (ha₃ : 1 / 3 + (δ + η) ≤ a - ζ + 2 * A) (ha₄ : a + ζ + 2 * A + (δ + η) ≤ 5 / 6) :
    ∀ t, 0 ≤ t → t ≤ T → ∃ n : ℕ,
      z ∈ compatibleSet (twoStepReadout hH hG₁ hG₂ hh₁ hch₁ hh₂ hch₂ p₀).semantics
          [TickReadout.startFact (1 : Fin 3) t₂ 0, TickReadout.startFact (2 : Fin 3) t n]
        ∧ |(n : ℝ) * (2 * Real.pi) - R * t| ≤ 2 * Real.pi := by
  obtain ⟨hz, -, harc⟩ := hz₂
  obtain ⟨r0, r1⟩ := rep_of_mem_coe_Ioo (by linarith) (by linarith) harc
  have c0 := twoStepZeroStarts_count hH hG₁ hG₂ hh₁ hch₁ hh₂ hch₂ hG₁0 ht₂ hz₁
  intro t ht0 htT
  have hsw := isSwing_snd_of_abs_shift_sub_le (Y := EchoSigma N)
    (γ := fun s => twoStepFlow hH hG₁ hG₂ hh₁ hch₁ hh₂ hch₂ s z)
    (q := z.2) (σ := fun t => twoStepOuterShift hH hG₁ hG₂ hh₁ hch₁ hh₂ hch₂ z t) (R := R)
    (A := A) (δ := δ + η) (T := t) hR hA (add_nonneg hδ hη)
    (fun s _ _ => twoStepFlow_snd hH hG₁ hG₂ hh₁ hch₁ hh₂ hch₂ z s)
    (fun s hs0 hs1 => by
      have e1 := (hz s ⟨hs0, hs1.trans htT⟩).le
      have e2 := hopen s hs0 (hs1.trans htT)
      have e3 := abs_sub_le (twoStepOuterShift hH hG₁ hG₂ hh₁ hch₁ hh₂ hch₂ z s)
        (twoStepOuterShift hH hG₁ hG₂ hh₁ hch₁ hh₂ hch₂ z₀ s) (A * (1 - Real.cos (R * s)))
      linarith)
    (by linarith) (by linarith) (by linarith) (by linarith)
  obtain ⟨n, hn, hbd⟩ := hsw.exists_tickCount_abs_sub_le ht0
  refine ⟨n, ?_, hbd⟩
  refine (twoStepReadout hH hG₁ hG₂ hh₁ hch₁ hh₂ hch₂ p₀).mem_compatibleSet_startFacts
    [((1 : Fin 3), t₂, 0), ((2 : Fin 3), t, n)] _ fun r' hr' => ?_
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hr'
  rcases hr' with rfl | rfl
  exacts [c0, hn]

end Two

/-! ### A clock beside the event carrier does not change the detector's displacement -/

section Composite

variable {ι κc κ : Type*} [Fintype ι] [DecidableEq ι] [Fintype κc] [DecidableEq κc]
  [Fintype κ] [DecidableEq κ] {Ha P : Matrix ι ι ℂ} {Hc : Matrix κc κc ℂ}
  {HR : Matrix κ κ ℂ} {f h : ℝ → ℝ}

/-- With a clock beside the event carrier, the detector's displacement on the fibre `0` is
the one without the clock. -/
theorem returnDetectorShift_kronecker_add (hHa : Ha.IsHermitian) (hP : P.IsHermitian)
    (hHc : Hc.IsHermitian) (hHR : HR.IsHermitian) (hf : Function.Periodic f 1)
    (hh : Function.Periodic h 1) (b : ℝ → ℝ) (c : ℝ) (Q : Matrix κ κ ℂ) (pa : GenArena ι)
    (qc : GenArena κc) (r : GenArena κ) (a₀ : ℝ) (φ χ₂ : AddCircle (1 : ℝ)) (t : ℝ) :
    returnDetectorShift (kronecker_add_isHermitian hHa hHc)
        (kronecker_isHermitian hP (Matrix.isHermitian_one : (1 : Matrix κc κc ℂ).IsHermitian))
        hHR hf hh b c Q (prodRay pa qc) r a₀ φ χ₂ t
      = returnDetectorShift hHa hP hHR hf hh b c Q pa r a₀ φ χ₂ t := by
  rw [returnDetectorShift_eq, returnDetectorShift_eq]
  simp only [returnClock_kronecker_add hHa hP hHc]

end Composite

/-! ### The instance: the arrival's record and its reading in one run -/

section Instance

variable {N : ℕ}

set_option synthInstance.maxSize 1024 in
/-- **The tick readout of the arena of UD-289 with two added pointers**, the event pointer
coupled to `P ⊗ 1`: pointer `0` is the event's, pointer `1` the detector's, coupled to the
far half of the return carrier's ring with the rate `k/(13750 (m² + n²))` as in UD-285,
pointer `2` the clock's, coupled to the coincidence gate `placedGate` as in UD-289. -/
def placedOneRunReadout {J K : ℕ} (m k : ℕ) {n : ℕ} (hn : 0 < n)
    (hK : 640000 * n ^ 3 ≤ K + 1) (P : Matrix (ZMod (J + 1) × Fin 2) (ZMod (J + 1) × Fin 2) ℂ)
    (e : ((ZMod (J + 1) × Fin 2) × (ZMod (K + 1) × Fin 2)) × (ZMod (K + 1) × Fin 2)
      ≃ Fin (N + 1))
    (p₀ : CPN (N + 1)) :=
  twoStepReadout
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
      (Matrix.reindex e e (placedGate (ZMod (J + 1) × Fin 2)
        (Prod.fst : ZMod (K + 1) × Fin 2 → ZMod (K + 1)) (farFromClock (K + 1))))))
    (scaledTrainF_periodic ((k : ℝ) / (27500 * ((m : ℝ) ^ 2 + (n : ℝ) ^ 2))))
    (contDiff_scaledTrainF ((k : ℝ) / (27500 * ((m : ℝ) ^ 2 + (n : ℝ) ^ 2))))
    (scaledTrainF_periodic ((k : ℝ) / (2000 * ((m : ℝ) ^ 2 + (n : ℝ) ^ 2))))
    (contDiff_scaledTrainF ((k : ℝ) / (2000 * ((m : ℝ) ^ 2 + (n : ℝ) ^ 2)))) p₀

/-- **The prepared start with both pointers**: the carriers, the clock and the event pointer
as in UD-289, the detector's pointer at `1/12` and the clock's pointer at `1/12`, all
fibres `0`. -/
def placedOneRunStart {J K : ℕ} (H : ℕ) {m n : ℕ} (hm : 0 < m)
    (hJ : 640000 * m ^ 3 ≤ J + 1) (θ : ℝ) (hn : 0 < n) (hK : 640000 * n ^ 3 ≤ K + 1)
    (e : ((ZMod (J + 1) × Fin 2) × (ZMod (K + 1) × Fin 2)) × (ZMod (K + 1) × Fin 2)
      ≃ Fin (N + 1))
    : TriSigma N :=
  (placedClockStart H hm hJ θ hn hK e,
    ((((1 / 12 : ℝ) : ℝ) : AddCircle (1 : ℝ)), (0 : AddCircle (1 : ℝ))))

set_option synthInstance.maxSize 1024 in
/-- ★★★ **The arrival's record and its reading in one run, on an open set of starts.** For
the arena of UD-289 with the detector of UD-285 and the clock's pointer both added, and
every start `θ` of UD-289: there is an open set of starts of the whole arena, containing the
prepared start, such that from each of its starts, at every flow time `t` of the reading
window, there is a number `c` for which the three facts "the detector has counted `0` at
`1250 (m² + n²)(π/2 − 1/k) − θ`", "the detector has counted `1` at
`1250 (m² + n²)(π/2 + 6/k) − θ`" and "the clock's pointer has counted `c` at `t`" are
recorded facts of the one run, and `|2π c − R (625π (m² + n²) − θ)| ≤ 32π`,
`R = k/(250 (m² + n²))`. -/
theorem released_oneRun_open_starts {J K H m n k : ℕ}
    (hH : K + 1 = 2 * H) (hk : 2 ≤ k) (hm : 0 < m)
    (hn : 0 < n) (hmk : 100 * k ^ 3 ≤ m) (hnk : 100 * k ^ 3 ≤ n)
    (hmn : 7 * (m ^ 2 + n ^ 2) ≤ 3 * k * n ^ 2) (hJ : 640000 * m ^ 3 ≤ J + 1)
    (hK : 640000 * n ^ 3 ≤ K + 1) {θ : ℝ} (hθ0 : 0 ≤ θ)
    (hθ1 : θ ≤ 1250 * (m : ℝ) ^ 2 * (Real.pi / 2 - 1 / (k : ℝ)))
    (e : ((ZMod (J + 1) × Fin 2) × (ZMod (K + 1) × Fin 2)) × (ZMod (K + 1) × Fin 2)
      ≃ Fin (N + 1))
    (p₀ : CPN (N + 1)) :
    ∃ U : Set (TriSigma N), IsOpen U
      ∧ placedOneRunStart H hm hJ θ hn hK e ∈ U
      ∧ ∀ z ∈ U,
        ∀ t, (1250 * ((m : ℝ) ^ 2 + (n : ℝ) ^ 2) * (Real.pi / 2 + 2 / (k : ℝ)) - θ) ≤ t →
        t ≤ (1250 * (m : ℝ) ^ 2 * (Real.pi / 2 - 1 / (k : ℝ))
          + 1250 * (n : ℝ) ^ 2 * (3 * Real.pi / 2 - 1 / (k : ℝ)) - θ) →
        ∃ c : ℕ, z ∈ compatibleSet (placedOneRunReadout m k hn hK
            (regionProj (farHalf (J + 1))) e p₀).semantics
              [TickReadout.startFact (1 : Fin 3)
                  (1250 * ((m : ℝ) ^ 2 + (n : ℝ) ^ 2) * (Real.pi / 2 - 1 / (k : ℝ)) - θ) 0,
                TickReadout.startFact (1 : Fin 3)
                  (1250 * ((m : ℝ) ^ 2 + (n : ℝ) ^ 2) * (Real.pi / 2 + 6 / (k : ℝ)) - θ) 1,
                TickReadout.startFact (2 : Fin 3) t c]
          ∧ |(c : ℝ) * (2 * Real.pi)
              - ((k : ℝ) / (250 * ((m : ℝ) ^ 2 + (n : ℝ) ^ 2)))
                * (625 * Real.pi * ((m : ℝ) ^ 2 + (n : ℝ) ^ 2) - θ)|
            ≤ 32 * Real.pi := by
  have hkr : (2 : ℝ) ≤ k := by exact_mod_cast hk
  have hk0 : (0 : ℝ) < k := by linarith
  have h2k : (0 : ℝ) < 2 / (k : ℝ) := by positivity
  have hmr : (0 : ℝ) < m := by exact_mod_cast hm
  have hnr : (0 : ℝ) < n := by exact_mod_cast hn
  have ha : (0 : ℝ) < (m : ℝ) ^ 2 := by positivity
  have hb : (0 : ℝ) < (n : ℝ) ^ 2 := by positivity
  have hS : (0 : ℝ) < ((m : ℝ) ^ 2 + (n : ℝ) ^ 2) := by positivity
  have hmnr : 7 * ((m : ℝ) ^ 2 + (n : ℝ) ^ 2) ≤ 3 * (k : ℝ) * (n : ℝ) ^ 2 := by
    exact_mod_cast hmn
  have hε0 : (0 : ℝ) ≤ 1 / (100 * (k : ℝ)) := by positivity
  have hR : (0 : ℝ) < ((k : ℝ) / (250 * ((m : ℝ) ^ 2 + (n : ℝ) ^ 2))) := by positivity
  have hρ0 : (0 : ℝ) < ((k : ℝ) / (1000 * ((m : ℝ) ^ 2 + (n : ℝ) ^ 2))) := by positivity
  have hρe : -2 * (scaledTrainF_periodic
      ((k : ℝ) / (2000 * ((m : ℝ) ^ 2 + (n : ℝ) ^ 2)))).deriv_periodic.lift
      (0 : AddCircle (1 : ℝ)) = ((k : ℝ) / (1000 * ((m : ℝ) ^ 2 + (n : ℝ) ^ 2))) := by
    rw [scaledTrainF_deriv_lift_zero]
    field_simp
    ring
  have h64 : 640000 ≤ K + 1 := fine_sites (L := K + 1) hn hK
  obtain ⟨n1, n2, n4, n6, n7, n8⟩ := releasedReading_numbers ha hb hkr hmnr
  have ncl := releasedReadingOpen_closed ha hb hkr hmnr
  obtain ⟨V1, -, -, V4⟩ := releasedReading_times ha hb hkr hmnr
  obtain ⟨o1, o2, o3, o4, o5, o6, o7, o8, o9, c1, c2, c3, -, -⟩ :=
    releasedLate_times ha hb hkr hmnr
  have hπ0 := Real.pi_pos
  have hπ1 := Real.pi_gt_d2
  have hH' := diracHam_isHermitian (L := J + 1) (fineHop m (J + 1)) 3
  have hPh : (regionProj (farHalf (J + 1))).IsHermitian :=
    regionProj_isHermitian (farHalf (J + 1))
  have hHc := placedClockH_isHermitian (S := ZMod (K + 1))
    ((k : ℝ) / (250 * ((m : ℝ) ^ 2 + (n : ℝ) ^ 2)))
  have hta : 0 ≤ (1250 * ((m : ℝ) ^ 2 + (n : ℝ) ^ 2) * (Real.pi / 2 - 1 / (k : ℝ)) - θ) :=
    sub_nonneg.2 (hθ1.trans o6)
  have hab : (1250 * ((m : ℝ) ^ 2 + (n : ℝ) ^ 2) * (Real.pi / 2 - 1 / (k : ℝ)) - θ)
      ≤ (1250 * ((m : ℝ) ^ 2 + (n : ℝ) ^ 2) * (Real.pi / 2 + 2 / (k : ℝ)) - θ) :=
    sub_le_sub_right (mul_le_mul_of_nonneg_left
      (by linarith [one_div_pos.2 hk0, h2k]) (by positivity)) θ
  have hbt : (1250 * ((m : ℝ) ^ 2 + (n : ℝ) ^ 2) * (Real.pi / 2 + 2 / (k : ℝ)) - θ)
      ≤ (1250 * (m : ℝ) ^ 2 * (Real.pi / 2 - 1 / (k : ℝ))
        + 1250 * (n : ℝ) ^ 2 * (3 * Real.pi / 2 - 1 / (k : ℝ)) - θ) := sub_le_sub_right V1 θ
  have hT : 0 ≤ (1250 * (m : ℝ) ^ 2 * (Real.pi / 2 - 1 / (k : ℝ))
        + 1250 * (n : ℝ) ^ 2 * (3 * Real.pi / 2 - 1 / (k : ℝ)) - θ) := sub_nonneg.2 (hθ1.trans V4)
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
  have hGs := contMDiff_sectorEnergy (contMDiff_schrodingerHamiltonian (m := ∞)
    (Matrix.reindex e e (placedGate (ZMod (J + 1) × Fin 2)
      (Prod.fst : ZMod (K + 1) × Fin 2 → ZMod (K + 1)) (farFromClock (K + 1)))))
  have hGb := abs_releasedObs_le_two e
    (M := (placedGate (ZMod (J + 1) × Fin 2)
      (Prod.fst : ZMod (K + 1) × Fin 2 → ZMod (K + 1)) (farFromClock (K + 1))))
    (fun p => abs_arenaObs_placedGate_le_one _ _ p)
  have hl : (scaledTrainF_periodic
      ((k : ℝ) / (2000 * ((m : ℝ) ^ 2 + (n : ℝ) ^ 2)))).deriv_periodic.lift
      (0 : AddCircle (1 : ℝ)) = -(((k : ℝ) / (1000 * ((m : ℝ) ^ 2 + (n : ℝ) ^ 2))) / 2) := by
    linarith
  obtain ⟨hwε, hwq⟩ := released_shifted_return_occupancy hk hm hn hmk hnk hmn hJ hK hθ0 hθ1
  have hopen := released_obs_open_shift_bound e
    (kronecker_add_isHermitian hH' hHc)
    (kronecker_isHermitian hPh (Matrix.isHermitian_one :
      (1 : Matrix (ZMod (K + 1) × Fin 2) (ZMod (K + 1) × Fin 2) ℂ).IsHermitian))
    (diracHam_isHermitian (L := K + 1) (fineHop n (K + 1)) 3)
    (scaledTrainF_periodic (1 / (15000 * ((m : ℝ) ^ 2 + (n : ℝ) ^ 2))))
    (gateWindow_periodic (1 / 6) ((m : ℝ) ^ 2 / (375 * (k : ℝ) * ((m : ℝ) ^ 2 + (n : ℝ) ^ 2)))
          ((m : ℝ) ^ 2 / (7 * (k : ℝ) * ((m : ℝ) ^ 2 + (n : ℝ) ^ 2))) (4 / 5))
    (scaledTrainF_periodic ((k : ℝ) / (2000 * ((m : ℝ) ^ 2 + (n : ℝ) ^ 2))))
    (contDiff_scaledTrainF _) (contDiff_gateWindow _ _ _ _) (contDiff_scaledTrainF _) 1
    (placedGate (ZMod (J + 1) × Fin 2)
      (Prod.fst : ZMod (K + 1) × Fin 2 → ZMod (K + 1)) (farFromClock (K + 1)))
    (regionProj (farHalf (K + 1)))
    (arenaObs_regionProj_nonneg _)
    (prodRay (chainRay (finePacket (L := J + 1) m θ) (finePacket_ne_zero_at hm hJ θ))
      (placedClockRay ((H : ℕ) : ZMod (K + 1))))
    (chainRay (finePacket (L := K + 1) n 0) (finePacket_ne_zero hn hK)) (1 / 6)
    (0 : AddCircle (1 : ℝ))
    (χ := ((((1 / 12 : ℝ) : ℝ) : AddCircle (1 : ℝ)), (0 : AddCircle (1 : ℝ))))
    (scaledTrainF_lift_zero _) hR
    (by dsimp only; rw [hρe]; exact hρ0)
    (fun u => arenaObs_placedGate_run h64 hH hH' hPh _ _ _ 1 _ _ _ _ _ u)
    (T := (1250 * ((m : ℝ) ^ 2 + (n : ℝ) ^ 2) * (Real.pi / 2 - 1 / (k : ℝ)) - θ))
    (ε' := 1 / (100 * (k : ℝ))) (δ := 1 / 50) hta
    (fun u h1 h2 => by rw [returnClock_kronecker_add hH' hPh hHc]; exact hwε u h1 h2)
    (by
      dsimp only
      rw [hρe]
      exact (mul_le_mul_of_nonneg_left
        (mul_le_mul_of_nonneg_left (sub_le_self _ hθ0) hε0) hρ0.le).trans n1)
  have hclosed := released_obs_closed_shift_bound e
    (kronecker_add_isHermitian hH' hHc)
    (kronecker_isHermitian hPh (Matrix.isHermitian_one :
      (1 : Matrix (ZMod (K + 1) × Fin 2) (ZMod (K + 1) × Fin 2) ℂ).IsHermitian))
    (diracHam_isHermitian (L := K + 1) (fineHop n (K + 1)) 3)
    (scaledTrainF_periodic (1 / (15000 * ((m : ℝ) ^ 2 + (n : ℝ) ^ 2))))
    (gateWindow_periodic (1 / 6) ((m : ℝ) ^ 2 / (375 * (k : ℝ) * ((m : ℝ) ^ 2 + (n : ℝ) ^ 2)))
          ((m : ℝ) ^ 2 / (7 * (k : ℝ) * ((m : ℝ) ^ 2 + (n : ℝ) ^ 2))) (4 / 5))
    (scaledTrainF_periodic ((k : ℝ) / (2000 * ((m : ℝ) ^ 2 + (n : ℝ) ^ 2))))
    (contDiff_scaledTrainF _) (contDiff_gateWindow _ _ _ _) (contDiff_scaledTrainF _) 1
    (placedGate (ZMod (J + 1) × Fin 2)
      (Prod.fst : ZMod (K + 1) × Fin 2 → ZMod (K + 1)) (farFromClock (K + 1)))
    (regionProj (farHalf (K + 1)))
    (arenaObs_regionProj_le_one _)
    (prodRay (chainRay (finePacket (L := J + 1) m θ) (finePacket_ne_zero_at hm hJ θ))
      (placedClockRay ((H : ℕ) : ZMod (K + 1))))
    (chainRay (finePacket (L := K + 1) n 0) (finePacket_ne_zero hn hK)) (1 / 6)
    (0 : AddCircle (1 : ℝ))
    (χ := ((((1 / 12 : ℝ) : ℝ) : AddCircle (1 : ℝ)), (0 : AddCircle (1 : ℝ))))
    (scaledTrainF_lift_zero _)
    (R := ((k : ℝ) / (250 * ((m : ℝ) ^ 2 + (n : ℝ) ^ 2))))
    (by dsimp only; rw [hρe]; exact hρ0)
    (fun u => arenaObs_placedGate_run h64 hH hH' hPh _ _ _ 1 _ _ _ _ _ u)
    (q' := 1 - 1 / (100 * (k : ℝ))) hbt
    (fun u h1 h2 => by rw [returnClock_kronecker_add hH' hPh hHc]; exact hwq u h1 h2)
  have hclosed' : ∀ s t,
      (1250 * ((m : ℝ) ^ 2 + (n : ℝ) ^ 2) * (Real.pi / 2 + 2 / (k : ℝ)) - θ) ≤ s →
      s ≤ t → t ≤ (1250 * (m : ℝ) ^ 2 * (Real.pi / 2 - 1 / (k : ℝ))
        + 1250 * (n : ℝ) ^ 2 * (3 * Real.pi / 2 - 1 / (k : ℝ)) - θ) →
      _ ≤ (1 / 20 : ℝ) := fun s t h1 h2 h3 =>
    (hclosed s t h1 h2 h3).trans (by
      dsimp only
      rw [hρe, sub_sub_sub_cancel_right]
      exact ncl)
  have hHR := diracHam_isHermitian (L := K + 1) (fineHop n (K + 1)) 3
  have hGd :=
    (contMDiff_sectorEnergy (contMDiff_schrodingerHamiltonian (m := ∞)
      (Matrix.reindex e e ((1 : Matrix ((ZMod (J + 1) × Fin 2) × (ZMod (K + 1) × Fin 2))
          ((ZMod (J + 1) × Fin 2) × (ZMod (K + 1) × Fin 2)) ℂ)
        ⊗ₖ regionProj (farHalf (K + 1))))))
  have hGd0 := releasedDetectorObs_nonpos e
    (ι := (ZMod (J + 1) × Fin 2) × (ZMod (K + 1) × Fin 2))
    (Q := regionProj (farHalf (K + 1)))
    fun p => arenaObs_one_kronecker_regionProj_nonneg _ p
  have hhd := scaledTrainF_periodic ((k : ℝ) / (27500 * ((m : ℝ) ^ 2 + (n : ℝ) ^ 2)))
  have hcd := contDiff_scaledTrainF ((k : ℝ) / (27500 * ((m : ℝ) ^ 2 + (n : ℝ) ^ 2)))
  have hhc := scaledTrainF_periodic ((k : ℝ) / (2000 * ((m : ℝ) ^ 2 + (n : ℝ) ^ 2)))
  have hcc := contDiff_scaledTrainF ((k : ℝ) / (2000 * ((m : ℝ) ^ 2 + (n : ℝ) ^ 2)))
  have hσe : -2 * (scaledTrainF_periodic
      ((k : ℝ) / (27500 * ((m : ℝ) ^ 2 + (n : ℝ) ^ 2)))).deriv_periodic.lift
      (0 : AddCircle (1 : ℝ)) = (k : ℝ) / (13750 * ((m : ℝ) ^ 2 + (n : ℝ) ^ 2)) := by
    rw [scaledTrainF_deriv_lift_zero]
    field_simp
    ring
  have hσ0 : (0 : ℝ) < (k : ℝ) / (13750 * ((m : ℝ) ^ 2 + (n : ℝ) ^ 2)) := by positivity
  have hneg : hhd.deriv_periodic.lift (0 : AddCircle (1 : ℝ)) < 0 := by
    have h := hσe
    linarith
  have hl' : hhc.deriv_periodic.lift (0 : AddCircle (1 : ℝ))
      = -(((k : ℝ) / (1000 * ((m : ℝ) ^ 2 + (n : ℝ) ^ 2))) / 2) := hl
  have ht2 : 0 ≤ (1250 * ((m : ℝ) ^ 2 + (n : ℝ) ^ 2) * (Real.pi / 2 + 6 / (k : ℝ)) - θ) :=
    sub_nonneg.2 ((hθ1.trans o6).trans o7)
  have E1 := fun t : ℝ => ((twoStepInnerShift_of_lift_eq_zero hHs hGd hGs hhd hcd hhc hcc
      (placedClockStart H hm hJ θ hn hK e)
      (ψ := ((((1 / 12 : ℝ) : ℝ) : AddCircle (1 : ℝ)), (0 : AddCircle (1 : ℝ))))
      (scaledTrainF_lift_zero _) t).trans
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
      (scaledTrainF_lift_zero _) t)).trans
    (returnDetectorShift_kronecker_add hH' hPh hHc hHR _ hhd _ 1 _ _ _ _ _ _ _ t)
  have E2 : ∀ t : ℝ, twoStepOuterShift hHs hGd hGs hhd hcd hhc hcc
        (placedClockStart H hm hJ θ hn hK e,
          ((((1 / 12 : ℝ) : ℝ) : AddCircle (1 : ℝ)), (0 : AddCircle (1 : ℝ)))) t
      = stepShift hHs hGs hhc hcc (placedClockStart H hm hJ θ hn hK e) t := fun t =>
    twoStepOuterShift_of_lift_eq_zero hHs hGd hGs hhd hcd hhc hcc
    (idxArenaEquiv e (prodRay
        (prodRay (chainRay (finePacket (L := J + 1) m θ) (finePacket_ne_zero_at hm hJ θ))
        (placedClockRay ((H : ℕ) : ZMod (K + 1))))
        (chainRay (finePacket (L := K + 1) n 0) (finePacket_ne_zero hn hK))),
      ((((1 / 6 : ℝ) : ℝ) : AddCircle (1 : ℝ)), (0 : AddCircle (1 : ℝ))))
    (χ := ((((1 / 12 : ℝ) : ℝ) : AddCircle (1 : ℝ)), (0 : AddCircle (1 : ℝ))))
    (ψ := ((((1 / 12 : ℝ) : ℝ) : AddCircle (1 : ℝ)), (0 : AddCircle (1 : ℝ))))
    (scaledTrainF_lift_zero _) (scaledTrainF_lift_zero _) t
  have hz2 : ((placedClockStart H hm hJ θ hn hK e,
      ((((1 / 12 : ℝ) : ℝ) : AddCircle (1 : ℝ)), (0 : AddCircle (1 : ℝ)))) : TriSigma N)
      ∈ twoStepReadingStarts hHs hGd hGs hhd hcd hhc hcc
        (placedClockStart H hm hJ θ hn hK e,
          ((((1 / 12 : ℝ) : ℝ) : AddCircle (1 : ℝ)), (0 : AddCircle (1 : ℝ))))
        (1250 * (m : ℝ) ^ 2 * (Real.pi / 2 - 1 / (k : ℝ))
          + 1250 * (n : ℝ) ^ 2 * (3 * Real.pi / 2 - 1 / (k : ℝ)) - θ) (1 / 200)
        (101 / 100 * ((k : ℝ) / (1000 * ((m : ℝ) ^ 2 + (n : ℝ) ^ 2)))) (1 / 12) (1 / 200) :=
    mem_twoStepReadingStarts_self hHs hGd hGs hhd hcd hhc hcc _ _ (by norm_num)
      (by
        show 2 * |hhc.deriv_periodic.lift (0 : AddCircle (1 : ℝ))| < _
        rw [hl', abs_neg, abs_of_pos (by positivity)]
        linarith)
      ⟨1 / 12, ⟨by norm_num, by norm_num⟩, rfl⟩
  obtain ⟨b1, b2, b3⟩ := released_shifted_shift_bounds hk hm hn hmk hnk hmn hJ hK hθ0 hθ1
  have hz1 : ((placedClockStart H hm hJ θ hn hK e,
      ((((1 / 12 : ℝ) : ℝ) : AddCircle (1 : ℝ)), (0 : AddCircle (1 : ℝ)))) : TriSigma N)
      ∈ twoStepArrivalStarts hHs hGd hGs hhd hcd hhc hcc
        (1250 * ((m : ℝ) ^ 2 + (n : ℝ) ^ 2) * (Real.pi / 2 - 1 / (k : ℝ)) - θ)
        (1250 * ((m : ℝ) ^ 2 + (n : ℝ) ^ 2) * (Real.pi / 2 + 6 / (k : ℝ)) - θ) :=
    ⟨⟨1 / 12, ⟨by norm_num, by norm_num⟩, rfl⟩, hneg,
      (E1 _).trans_lt (lt_of_le_of_lt b1 (by norm_num)),
      lt_of_lt_of_le (by norm_num) (b2.trans (E1 _).ge),
      (E1 _).trans_lt (lt_of_le_of_lt b3 (by norm_num))⟩
  have hopen2 : ∀ t, 0 ≤ t →
      t ≤ (1250 * ((m : ℝ) ^ 2 + (n : ℝ) ^ 2) * (Real.pi / 2 - 1 / (k : ℝ)) - θ) →
      |twoStepOuterShift hHs hGd hGs hhd hcd hhc hcc
          (placedClockStart H hm hJ θ hn hK e,
            ((((1 / 12 : ℝ) : ℝ) : AddCircle (1 : ℝ)), (0 : AddCircle (1 : ℝ)))) t
        - ((k : ℝ) / (1000 * ((m : ℝ) ^ 2 + (n : ℝ) ^ 2)))
          / ((k : ℝ) / (250 * ((m : ℝ) ^ 2 + (n : ℝ) ^ 2)))
          * (1 - Real.cos (((k : ℝ) / (250 * ((m : ℝ) ^ 2 + (n : ℝ) ^ 2))) * t))|
        ≤ 1 / 50 := fun t h1 h2 => by
    rw [E2 t]
    have h := hopen t h1 h2
    dsimp only at h
    rw [hρe] at h
    exact h
  have hclosed2 : ∀ s t,
      (1250 * ((m : ℝ) ^ 2 + (n : ℝ) ^ 2) * (Real.pi / 2 + 2 / (k : ℝ)) - θ) ≤ s →
      s ≤ t → t ≤ (1250 * (m : ℝ) ^ 2 * (Real.pi / 2 - 1 / (k : ℝ))
        + 1250 * (n : ℝ) ^ 2 * (3 * Real.pi / 2 - 1 / (k : ℝ)) - θ) →
      |twoStepOuterShift hHs hGd hGs hhd hcd hhc hcc
          (placedClockStart H hm hJ θ hn hK e,
            ((((1 / 12 : ℝ) : ℝ) : AddCircle (1 : ℝ)), (0 : AddCircle (1 : ℝ)))) t
        - twoStepOuterShift hHs hGd hGs hhd hcd hhc hcc
          (placedClockStart H hm hJ θ hn hK e,
            ((((1 / 12 : ℝ) : ℝ) : AddCircle (1 : ℝ)), (0 : AddCircle (1 : ℝ)))) s|
        ≤ 1 / 20 := fun s t h1 h2 h3 => by
    rw [E2 t, E2 s]
    exact hclosed' s t h1 h2 h3
  refine ⟨_, (isOpen_twoStepArrivalStarts hHs hGd hGs hhd hcd hhc hcc _ _).inter
    (isOpen_twoStepReadingStarts hHs hGd hGs hhd hcd hhc hcc _ _ _ _ _ _), ⟨hz1, hz2⟩,
    fun z hz => ?_⟩
  have hcount := twoStep_arrival_reading hHs hGd hGs hhd hcd hhc hcc p₀ hGd0 hGb hR
    (div_pos hρ0 hR) (by norm_num : (0 : ℝ) ≤ 1 / 50) (by norm_num : (0 : ℝ) ≤ 1 / 200)
    hta ht2 hta hab hbt hopen2 hclosed2 hz.1 hz.2 (by norm_num) (by norm_num)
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
  have e7 : 3 * (101 / 100 * ((k : ℝ) / (1000 * ((m : ℝ) ^ 2 + (n : ℝ) ^ 2))))
      * (1250 * ((m : ℝ) ^ 2 + (n : ℝ) ^ 2) * (Real.pi / 2 + 2 / (k : ℝ))
        - 1250 * ((m : ℝ) ^ 2 + (n : ℝ) ^ 2) * (Real.pi / 2 - 1 / (k : ℝ))) = 909 / 80 := by
    linarith [n7]
  rw [sub_sub_sub_cancel_right, e7, eR] at hbd
  have hA := abs_le.1 hbd
  rw [abs_le]
  constructor <;> linarith [hA.1, hA.2]

set_option synthInstance.maxSize 1024 in
/-- ★★★ **The arrival's record and its reading in one run, on a set of starts of positive
measure.** The set of starts of the whole arena from which the detector has counted `0` and
then `1` at the two flow times of UD-285 and, at every flow time of the reading window, the
clock's pointer has counted a `c` with `|2π c − R (625π (m² + n²) − θ)| ≤ 32π`, all as
facts of the one run, has positive measure for `μ_FS ⊗ vol ⊗ vol ⊗ vol`. -/
theorem released_oneRun_measure_pos {J K H m n k : ℕ}
    (hH : K + 1 = 2 * H) (hk : 2 ≤ k) (hm : 0 < m)
    (hn : 0 < n) (hmk : 100 * k ^ 3 ≤ m) (hnk : 100 * k ^ 3 ≤ n)
    (hmn : 7 * (m ^ 2 + n ^ 2) ≤ 3 * k * n ^ 2) (hJ : 640000 * m ^ 3 ≤ J + 1)
    (hK : 640000 * n ^ 3 ≤ K + 1) {θ : ℝ} (hθ0 : 0 ≤ θ)
    (hθ1 : θ ≤ 1250 * (m : ℝ) ^ 2 * (Real.pi / 2 - 1 / (k : ℝ)))
    (e : ((ZMod (J + 1) × Fin 2) × (ZMod (K + 1) × Fin 2)) × (ZMod (K + 1) × Fin 2)
      ≃ Fin (N + 1))
    (p₀ : CPN (N + 1)) :
    0 < (((kMuL p₀).prod (volume : Measure KTorus)).prod (volume : Measure KTorus))
      {z : TriSigma N |
        ∀ t, (1250 * ((m : ℝ) ^ 2 + (n : ℝ) ^ 2) * (Real.pi / 2 + 2 / (k : ℝ)) - θ) ≤ t →
        t ≤ (1250 * (m : ℝ) ^ 2 * (Real.pi / 2 - 1 / (k : ℝ))
          + 1250 * (n : ℝ) ^ 2 * (3 * Real.pi / 2 - 1 / (k : ℝ)) - θ) →
        ∃ c : ℕ, z ∈ compatibleSet (placedOneRunReadout m k hn hK
            (regionProj (farHalf (J + 1))) e p₀).semantics
              [TickReadout.startFact (1 : Fin 3)
                  (1250 * ((m : ℝ) ^ 2 + (n : ℝ) ^ 2) * (Real.pi / 2 - 1 / (k : ℝ)) - θ) 0,
                TickReadout.startFact (1 : Fin 3)
                  (1250 * ((m : ℝ) ^ 2 + (n : ℝ) ^ 2) * (Real.pi / 2 + 6 / (k : ℝ)) - θ) 1,
                TickReadout.startFact (2 : Fin 3) t c]
          ∧ |(c : ℝ) * (2 * Real.pi)
              - ((k : ℝ) / (250 * ((m : ℝ) ^ 2 + (n : ℝ) ^ 2)))
                * (625 * Real.pi * ((m : ℝ) ^ 2 + (n : ℝ) ^ 2) - θ)|
            ≤ 32 * Real.pi} := by
  obtain ⟨U, hU, hx, hsub⟩ :=
    released_oneRun_open_starts hH hk hm hn hmk hnk hmn hJ hK hθ0 hθ1 e p₀
  have := isOpenPosMeasure_twoStepMeasure p₀
  exact (hU.measure_pos _ ⟨_, hx⟩).trans_le (measure_mono fun z hz' => hsub z hz')

set_option synthInstance.maxSize 1024 in
/-- ★★★ **The control in one run, on an open set of starts.** With the event pointer coupled
to nothing (`P = 0`): there is an open set of starts of the whole arena, containing the
prepared start, such that from each of its starts, at every flow time `t` up to the end of
the reading window, there is a number `c` for which "the detector has counted `0` at
`1250 (m² + n²)(π/2 + 6/k) − θ`" and "the clock's pointer has counted `c` at `t`" are
recorded facts of the one run, and `|2π c − R t| ≤ 2π`. -/
theorem released_oneRun_idle_open_starts {J K H m n k : ℕ}
    (hH : K + 1 = 2 * H) (hk : 2 ≤ k) (hm : 0 < m)
    (hn : 0 < n) (hnk : 100 * k ^ 3 ≤ n)
    (hmn : 7 * (m ^ 2 + n ^ 2) ≤ 3 * k * n ^ 2) (hJ : 640000 * m ^ 3 ≤ J + 1)
    (hK : 640000 * n ^ 3 ≤ K + 1) {θ : ℝ} (hθ0 : 0 ≤ θ)
    (hθ1 : θ ≤ 1250 * (m : ℝ) ^ 2 * (Real.pi / 2 - 1 / (k : ℝ)))
    (e : ((ZMod (J + 1) × Fin 2) × (ZMod (K + 1) × Fin 2)) × (ZMod (K + 1) × Fin 2)
      ≃ Fin (N + 1))
    (p₀ : CPN (N + 1)) :
    ∃ U : Set (TriSigma N), IsOpen U
      ∧ placedOneRunStart H hm hJ θ hn hK e ∈ U
      ∧ ∀ z ∈ U,
        ∀ t, 0 ≤ t →
        t ≤ (1250 * (m : ℝ) ^ 2 * (Real.pi / 2 - 1 / (k : ℝ))
          + 1250 * (n : ℝ) ^ 2 * (3 * Real.pi / 2 - 1 / (k : ℝ)) - θ) →
        ∃ c : ℕ, z ∈ compatibleSet (placedOneRunReadout m k hn hK
            (0 : Matrix (ZMod (J + 1) × Fin 2) (ZMod (J + 1) × Fin 2) ℂ) e p₀).semantics
              [TickReadout.startFact (1 : Fin 3)
                  (1250 * ((m : ℝ) ^ 2 + (n : ℝ) ^ 2) * (Real.pi / 2 + 6 / (k : ℝ)) - θ) 0,
                TickReadout.startFact (2 : Fin 3) t c]
          ∧ |(c : ℝ) * (2 * Real.pi)
              - ((k : ℝ) / (250 * ((m : ℝ) ^ 2 + (n : ℝ) ^ 2))) * t|
            ≤ 2 * Real.pi := by
  have hkr : (2 : ℝ) ≤ k := by exact_mod_cast hk
  have hk0 : (0 : ℝ) < k := by linarith
  have h2k : (0 : ℝ) < 2 / (k : ℝ) := by positivity
  have hmr : (0 : ℝ) < m := by exact_mod_cast hm
  have hnr : (0 : ℝ) < n := by exact_mod_cast hn
  have ha : (0 : ℝ) < (m : ℝ) ^ 2 := by positivity
  have hb : (0 : ℝ) < (n : ℝ) ^ 2 := by positivity
  have hS : (0 : ℝ) < ((m : ℝ) ^ 2 + (n : ℝ) ^ 2) := by positivity
  have hmnr : 7 * ((m : ℝ) ^ 2 + (n : ℝ) ^ 2) ≤ 3 * (k : ℝ) * (n : ℝ) ^ 2 := by
    exact_mod_cast hmn
  have hε0 : (0 : ℝ) ≤ 1 / (100 * (k : ℝ)) := by positivity
  have hR : (0 : ℝ) < ((k : ℝ) / (250 * ((m : ℝ) ^ 2 + (n : ℝ) ^ 2))) := by positivity
  have hρ0 : (0 : ℝ) < ((k : ℝ) / (1000 * ((m : ℝ) ^ 2 + (n : ℝ) ^ 2))) := by positivity
  have hρe : -2 * (scaledTrainF_periodic
      ((k : ℝ) / (2000 * ((m : ℝ) ^ 2 + (n : ℝ) ^ 2)))).deriv_periodic.lift
      (0 : AddCircle (1 : ℝ)) = ((k : ℝ) / (1000 * ((m : ℝ) ^ 2 + (n : ℝ) ^ 2))) := by
    rw [scaledTrainF_deriv_lift_zero]
    field_simp
    ring
  have h64 : 640000 ≤ K + 1 := fine_sites (L := K + 1) hn hK
  obtain ⟨n1, n2, n4, n6, n7, n8⟩ := releasedReading_numbers ha hb hkr hmnr
  have ncl := releasedReadingOpen_closed ha hb hkr hmnr
  obtain ⟨V1, -, -, V4⟩ := releasedReading_times ha hb hkr hmnr
  obtain ⟨o1, o2, o3, o4, o5, o6, o7, o8, o9, c1, c2, c3, -, -⟩ :=
    releasedLate_times ha hb hkr hmnr
  have hπ0 := Real.pi_pos
  have hπ1 := Real.pi_gt_d2
  have hH' := diracHam_isHermitian (L := J + 1) (fineHop m (J + 1)) 3
  have hP0 : (0 : Matrix (ZMod (J + 1) × Fin 2) (ZMod (J + 1) × Fin 2) ℂ).IsHermitian :=
    Matrix.isHermitian_zero
  have hHc := placedClockH_isHermitian (S := ZMod (K + 1))
    ((k : ℝ) / (250 * ((m : ℝ) ^ 2 + (n : ℝ) ^ 2)))
  have hta : 0 ≤ (1250 * ((m : ℝ) ^ 2 + (n : ℝ) ^ 2) * (Real.pi / 2 - 1 / (k : ℝ)) - θ) :=
    sub_nonneg.2 (hθ1.trans o6)
  have hab : (1250 * ((m : ℝ) ^ 2 + (n : ℝ) ^ 2) * (Real.pi / 2 - 1 / (k : ℝ)) - θ)
      ≤ (1250 * ((m : ℝ) ^ 2 + (n : ℝ) ^ 2) * (Real.pi / 2 + 2 / (k : ℝ)) - θ) :=
    sub_le_sub_right (mul_le_mul_of_nonneg_left
      (by linarith [one_div_pos.2 hk0, h2k]) (by positivity)) θ
  have hbt : (1250 * ((m : ℝ) ^ 2 + (n : ℝ) ^ 2) * (Real.pi / 2 + 2 / (k : ℝ)) - θ)
      ≤ (1250 * (m : ℝ) ^ 2 * (Real.pi / 2 - 1 / (k : ℝ))
        + 1250 * (n : ℝ) ^ 2 * (3 * Real.pi / 2 - 1 / (k : ℝ)) - θ) := sub_le_sub_right V1 θ
  have hT : 0 ≤ (1250 * (m : ℝ) ^ 2 * (Real.pi / 2 - 1 / (k : ℝ))
        + 1250 * (n : ℝ) ^ 2 * (3 * Real.pi / 2 - 1 / (k : ℝ)) - θ) := sub_nonneg.2 (hθ1.trans V4)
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
  have hGs := contMDiff_sectorEnergy (contMDiff_schrodingerHamiltonian (m := ∞)
    (Matrix.reindex e e (placedGate (ZMod (J + 1) × Fin 2)
      (Prod.fst : ZMod (K + 1) × Fin 2 → ZMod (K + 1)) (farFromClock (K + 1)))))
  have hGb := abs_releasedObs_le_two e
    (M := (placedGate (ZMod (J + 1) × Fin 2)
      (Prod.fst : ZMod (K + 1) × Fin 2 → ZMod (K + 1)) (farFromClock (K + 1))))
    (fun p => abs_arenaObs_placedGate_le_one _ _ p)
  have hl : (scaledTrainF_periodic
      ((k : ℝ) / (2000 * ((m : ℝ) ^ 2 + (n : ℝ) ^ 2)))).deriv_periodic.lift
      (0 : AddCircle (1 : ℝ)) = -(((k : ℝ) / (1000 * ((m : ℝ) ^ 2 + (n : ℝ) ^ 2))) / 2) := by
    linarith
  have hκ0 : (0 : ℝ) ≤ 1 / (7500 * ((m : ℝ) ^ 2 + (n : ℝ) ^ 2)) := by positivity
  have hκe : -2 * (scaledTrainF_periodic
      (1 / (15000 * ((m : ℝ) ^ 2 + (n : ℝ) ^ 2)))).deriv_periodic.lift
      (0 : AddCircle (1 : ℝ)) = 1 / (7500 * ((m : ℝ) ^ 2 + (n : ℝ) ^ 2)) := by
    rw [scaledTrainF_deriv_lift_zero]
    field_simp
    ring
  have hx1 : (1 : ℝ) / (k : ℝ) ≤ 1 / 2 := one_div_le_one_div_of_le (by norm_num) hkr
  have hτ0 : 0 ≤ 1250 * (n : ℝ) ^ 2 * (Real.pi / 2 - 1 / (k : ℝ)) :=
    mul_nonneg (by positivity) (by linarith)
  obtain ⟨w0, w1, w2, w3, -, -, -⟩ := releasedLate_gate ha hb hkr
  have hwε := released_return_idle_occupancy hH' hP0
    (diracHam_isHermitian (L := K + 1) (fineHop n (K + 1)) 3)
    (scaledTrainF_periodic (1 / (15000 * ((m : ℝ) ^ 2 + (n : ℝ) ^ 2))))
    (contDiff_gateWindow (1 / 6) ((m : ℝ) ^ 2 / (375 * (k : ℝ) * ((m : ℝ) ^ 2 + (n : ℝ) ^ 2)))
      ((m : ℝ) ^ 2 / (7 * (k : ℝ) * ((m : ℝ) ^ 2 + (n : ℝ) ^ 2))) (4 / 5)).continuous
    (c := 1) (by norm_num) (Q := regionProj (farHalf (K + 1)))
    (chainRay (finePacket (L := J + 1) m θ) (finePacket_ne_zero_at hm hJ θ))
    (chainRay (finePacket (L := K + 1) n 0) (finePacket_ne_zero hn hK))
    (a₀ := 1 / 6) (gateWindow_nonneg _ _ _ _) (gateWindow_le_one _ _ _ _)
    (gateWindow_eq_zero w0 w1 w2 w3 le_rfl (by linarith))
    (φ := 0) (by rw [hκe]; exact hκ0)
    (t := (1250 * (m : ℝ) ^ 2 * (Real.pi / 2 - 1 / (k : ℝ))
        + 1250 * (n : ℝ) ^ 2 * (3 * Real.pi / 2 - 1 / (k : ℝ)) - θ))
    (ε' := 1 / (100 * (k : ℝ)))
    (fun s _ _ => arenaObs_zero' _)
    (arenaObs_farHalf_finePacket_le hn hK (by omega) hnk le_rfl hτ0)
  have hopen := released_obs_open_shift_bound e
    (kronecker_add_isHermitian hH' hHc)
    (kronecker_isHermitian hP0 (Matrix.isHermitian_one :
      (1 : Matrix (ZMod (K + 1) × Fin 2) (ZMod (K + 1) × Fin 2) ℂ).IsHermitian))
    (diracHam_isHermitian (L := K + 1) (fineHop n (K + 1)) 3)
    (scaledTrainF_periodic (1 / (15000 * ((m : ℝ) ^ 2 + (n : ℝ) ^ 2))))
    (gateWindow_periodic (1 / 6) ((m : ℝ) ^ 2 / (375 * (k : ℝ) * ((m : ℝ) ^ 2 + (n : ℝ) ^ 2)))
          ((m : ℝ) ^ 2 / (7 * (k : ℝ) * ((m : ℝ) ^ 2 + (n : ℝ) ^ 2))) (4 / 5))
    (scaledTrainF_periodic ((k : ℝ) / (2000 * ((m : ℝ) ^ 2 + (n : ℝ) ^ 2))))
    (contDiff_scaledTrainF _) (contDiff_gateWindow _ _ _ _) (contDiff_scaledTrainF _) 1
    (placedGate (ZMod (J + 1) × Fin 2)
      (Prod.fst : ZMod (K + 1) × Fin 2 → ZMod (K + 1)) (farFromClock (K + 1)))
    (regionProj (farHalf (K + 1)))
    (arenaObs_regionProj_nonneg _)
    (prodRay (chainRay (finePacket (L := J + 1) m θ) (finePacket_ne_zero_at hm hJ θ))
      (placedClockRay ((H : ℕ) : ZMod (K + 1))))
    (chainRay (finePacket (L := K + 1) n 0) (finePacket_ne_zero hn hK)) (1 / 6)
    (0 : AddCircle (1 : ℝ))
    (χ := ((((1 / 12 : ℝ) : ℝ) : AddCircle (1 : ℝ)), (0 : AddCircle (1 : ℝ))))
    (scaledTrainF_lift_zero _) hR
    (by dsimp only; rw [hρe]; exact hρ0)
    (fun u => arenaObs_placedGate_run h64 hH hH' hP0 _ _ _ 1 _ _ _ _ _ u)
    (T := (1250 * (m : ℝ) ^ 2 * (Real.pi / 2 - 1 / (k : ℝ))
        + 1250 * (n : ℝ) ^ 2 * (3 * Real.pi / 2 - 1 / (k : ℝ)) - θ))
    (ε' := 1 / (100 * (k : ℝ))) (δ := 3 / 50) hT
    (fun u h1 h2 => by rw [returnClock_kronecker_add hH' hP0 hHc]; exact hwε u h1 h2)
    (by
      dsimp only
      rw [hρe]
      exact (mul_le_mul_of_nonneg_left
        (mul_le_mul_of_nonneg_left (sub_le_self _ hθ0) hε0) hρ0.le).trans n6)
  have hHR := diracHam_isHermitian (L := K + 1) (fineHop n (K + 1)) 3
  have hGd :=
    (contMDiff_sectorEnergy (contMDiff_schrodingerHamiltonian (m := ∞)
      (Matrix.reindex e e ((1 : Matrix ((ZMod (J + 1) × Fin 2) × (ZMod (K + 1) × Fin 2))
          ((ZMod (J + 1) × Fin 2) × (ZMod (K + 1) × Fin 2)) ℂ)
        ⊗ₖ regionProj (farHalf (K + 1))))))
  have hGd0 := releasedDetectorObs_nonpos e
    (ι := (ZMod (J + 1) × Fin 2) × (ZMod (K + 1) × Fin 2))
    (Q := regionProj (farHalf (K + 1)))
    fun p => arenaObs_one_kronecker_regionProj_nonneg _ p
  have hhd := scaledTrainF_periodic ((k : ℝ) / (27500 * ((m : ℝ) ^ 2 + (n : ℝ) ^ 2)))
  have hcd := contDiff_scaledTrainF ((k : ℝ) / (27500 * ((m : ℝ) ^ 2 + (n : ℝ) ^ 2)))
  have hhc := scaledTrainF_periodic ((k : ℝ) / (2000 * ((m : ℝ) ^ 2 + (n : ℝ) ^ 2)))
  have hcc := contDiff_scaledTrainF ((k : ℝ) / (2000 * ((m : ℝ) ^ 2 + (n : ℝ) ^ 2)))
  have hσe : -2 * (scaledTrainF_periodic
      ((k : ℝ) / (27500 * ((m : ℝ) ^ 2 + (n : ℝ) ^ 2)))).deriv_periodic.lift
      (0 : AddCircle (1 : ℝ)) = (k : ℝ) / (13750 * ((m : ℝ) ^ 2 + (n : ℝ) ^ 2)) := by
    rw [scaledTrainF_deriv_lift_zero]
    field_simp
    ring
  have hσ0 : (0 : ℝ) < (k : ℝ) / (13750 * ((m : ℝ) ^ 2 + (n : ℝ) ^ 2)) := by positivity
  have hneg : hhd.deriv_periodic.lift (0 : AddCircle (1 : ℝ)) < 0 := by
    have h := hσe
    linarith
  have hl' : hhc.deriv_periodic.lift (0 : AddCircle (1 : ℝ))
      = -(((k : ℝ) / (1000 * ((m : ℝ) ^ 2 + (n : ℝ) ^ 2))) / 2) := hl
  have ht2 : 0 ≤ (1250 * ((m : ℝ) ^ 2 + (n : ℝ) ^ 2) * (Real.pi / 2 + 6 / (k : ℝ)) - θ) :=
    sub_nonneg.2 ((hθ1.trans o6).trans o7)
  have E1 := fun t : ℝ => ((twoStepInnerShift_of_lift_eq_zero hHs hGd hGs hhd hcd hhc hcc
      (placedClockStart H hm hJ θ hn hK e)
      (ψ := ((((1 / 12 : ℝ) : ℝ) : AddCircle (1 : ℝ)), (0 : AddCircle (1 : ℝ))))
      (scaledTrainF_lift_zero _) t).trans
    (stepShift_released e (kronecker_add_isHermitian hH' hHc)
      (kronecker_isHermitian hP0 (Matrix.isHermitian_one :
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
      (scaledTrainF_lift_zero _) t)).trans
    (returnDetectorShift_kronecker_add hH' hP0 hHc hHR _ hhd _ 1 _ _ _ _ _ _ _ t)
  have E2 : ∀ t : ℝ, twoStepOuterShift hHs hGd hGs hhd hcd hhc hcc
        (placedClockStart H hm hJ θ hn hK e,
          ((((1 / 12 : ℝ) : ℝ) : AddCircle (1 : ℝ)), (0 : AddCircle (1 : ℝ)))) t
      = stepShift hHs hGs hhc hcc (placedClockStart H hm hJ θ hn hK e) t := fun t =>
    twoStepOuterShift_of_lift_eq_zero hHs hGd hGs hhd hcd hhc hcc
    (idxArenaEquiv e (prodRay
        (prodRay (chainRay (finePacket (L := J + 1) m θ) (finePacket_ne_zero_at hm hJ θ))
        (placedClockRay ((H : ℕ) : ZMod (K + 1))))
        (chainRay (finePacket (L := K + 1) n 0) (finePacket_ne_zero hn hK))),
      ((((1 / 6 : ℝ) : ℝ) : AddCircle (1 : ℝ)), (0 : AddCircle (1 : ℝ))))
    (χ := ((((1 / 12 : ℝ) : ℝ) : AddCircle (1 : ℝ)), (0 : AddCircle (1 : ℝ))))
    (ψ := ((((1 / 12 : ℝ) : ℝ) : AddCircle (1 : ℝ)), (0 : AddCircle (1 : ℝ))))
    (scaledTrainF_lift_zero _) (scaledTrainF_lift_zero _) t
  have hz2 : ((placedClockStart H hm hJ θ hn hK e,
      ((((1 / 12 : ℝ) : ℝ) : AddCircle (1 : ℝ)), (0 : AddCircle (1 : ℝ)))) : TriSigma N)
      ∈ twoStepReadingStarts hHs hGd hGs hhd hcd hhc hcc
        (placedClockStart H hm hJ θ hn hK e,
          ((((1 / 12 : ℝ) : ℝ) : AddCircle (1 : ℝ)), (0 : AddCircle (1 : ℝ))))
        (1250 * (m : ℝ) ^ 2 * (Real.pi / 2 - 1 / (k : ℝ))
          + 1250 * (n : ℝ) ^ 2 * (3 * Real.pi / 2 - 1 / (k : ℝ)) - θ) (1 / 200)
        (101 / 100 * ((k : ℝ) / (1000 * ((m : ℝ) ^ 2 + (n : ℝ) ^ 2)))) (1 / 12) (1 / 200) :=
    mem_twoStepReadingStarts_self hHs hGd hGs hhd hcd hhc hcc _ _ (by norm_num)
      (by
        show 2 * |hhc.deriv_periodic.lift (0 : AddCircle (1 : ℝ))| < _
        rw [hl', abs_neg, abs_of_pos (by positivity)]
        linarith)
      ⟨1 / 12, ⟨by norm_num, by norm_num⟩, rfl⟩
  have d1 := released_shifted_idle_shift_le hk hm hn hnk hJ hK hθ0 hθ1
  have hz1 : ((placedClockStart H hm hJ θ hn hK e,
      ((((1 / 12 : ℝ) : ℝ) : AddCircle (1 : ℝ)), (0 : AddCircle (1 : ℝ)))) : TriSigma N)
      ∈ twoStepZeroStarts hHs hGd hGs hhd hcd hhc hcc
        (1250 * ((m : ℝ) ^ 2 + (n : ℝ) ^ 2) * (Real.pi / 2 + 6 / (k : ℝ)) - θ) :=
    ⟨⟨1 / 12, ⟨by norm_num, by norm_num⟩, rfl⟩, hneg,
      (E1 _).trans_lt (lt_of_le_of_lt d1 (by norm_num))⟩
  have hopen2 : ∀ t, 0 ≤ t →
      t ≤ (1250 * (m : ℝ) ^ 2 * (Real.pi / 2 - 1 / (k : ℝ))
        + 1250 * (n : ℝ) ^ 2 * (3 * Real.pi / 2 - 1 / (k : ℝ)) - θ) →
      |twoStepOuterShift hHs hGd hGs hhd hcd hhc hcc
          (placedClockStart H hm hJ θ hn hK e,
            ((((1 / 12 : ℝ) : ℝ) : AddCircle (1 : ℝ)), (0 : AddCircle (1 : ℝ)))) t
        - ((k : ℝ) / (1000 * ((m : ℝ) ^ 2 + (n : ℝ) ^ 2)))
          / ((k : ℝ) / (250 * ((m : ℝ) ^ 2 + (n : ℝ) ^ 2)))
          * (1 - Real.cos (((k : ℝ) / (250 * ((m : ℝ) ^ 2 + (n : ℝ) ^ 2))) * t))|
        ≤ 3 / 50 := fun t h1 h2 => by
    rw [E2 t]
    have h := hopen t h1 h2
    dsimp only at h
    rw [hρe] at h
    exact h
  refine ⟨_, (isOpen_twoStepZeroStarts hHs hGd hGs hhd hcd hhc hcc _).inter
    (isOpen_twoStepReadingStarts hHs hGd hGs hhd hcd hhc hcc _ _ _ _ _ _), ⟨hz1, hz2⟩,
    fun z hz => ?_⟩
  exact twoStep_idle_reading hHs hGd hGs hhd hcd hhc hcc p₀ hGd0 hR
    (div_pos hρ0 hR) (by norm_num : (0 : ℝ) ≤ 3 / 50) (by norm_num : (0 : ℝ) ≤ 1 / 200)
    ht2 hopen2 hz.1 hz.2 (by norm_num) (by norm_num)
    (by rw [n2]; norm_num) (by rw [n2]; norm_num)

set_option synthInstance.maxSize 1024 in
/-- ★★★ **The control in one run, on a set of starts of positive measure.** -/
theorem released_oneRun_idle_measure_pos {J K H m n k : ℕ}
    (hH : K + 1 = 2 * H) (hk : 2 ≤ k) (hm : 0 < m)
    (hn : 0 < n) (hnk : 100 * k ^ 3 ≤ n)
    (hmn : 7 * (m ^ 2 + n ^ 2) ≤ 3 * k * n ^ 2) (hJ : 640000 * m ^ 3 ≤ J + 1)
    (hK : 640000 * n ^ 3 ≤ K + 1) {θ : ℝ} (hθ0 : 0 ≤ θ)
    (hθ1 : θ ≤ 1250 * (m : ℝ) ^ 2 * (Real.pi / 2 - 1 / (k : ℝ)))
    (e : ((ZMod (J + 1) × Fin 2) × (ZMod (K + 1) × Fin 2)) × (ZMod (K + 1) × Fin 2)
      ≃ Fin (N + 1))
    (p₀ : CPN (N + 1)) :
    0 < (((kMuL p₀).prod (volume : Measure KTorus)).prod (volume : Measure KTorus))
      {z : TriSigma N |
        ∀ t, 0 ≤ t →
        t ≤ (1250 * (m : ℝ) ^ 2 * (Real.pi / 2 - 1 / (k : ℝ))
          + 1250 * (n : ℝ) ^ 2 * (3 * Real.pi / 2 - 1 / (k : ℝ)) - θ) →
        ∃ c : ℕ, z ∈ compatibleSet (placedOneRunReadout m k hn hK
            (0 : Matrix (ZMod (J + 1) × Fin 2) (ZMod (J + 1) × Fin 2) ℂ) e p₀).semantics
              [TickReadout.startFact (1 : Fin 3)
                  (1250 * ((m : ℝ) ^ 2 + (n : ℝ) ^ 2) * (Real.pi / 2 + 6 / (k : ℝ)) - θ) 0,
                TickReadout.startFact (2 : Fin 3) t c]
          ∧ |(c : ℝ) * (2 * Real.pi)
              - ((k : ℝ) / (250 * ((m : ℝ) ^ 2 + (n : ℝ) ^ 2))) * t|
            ≤ 2 * Real.pi} := by
  obtain ⟨U, hU, hx, hsub⟩ :=
    released_oneRun_idle_open_starts hH hk hm hn hnk hmn hJ hK hθ0 hθ1 e p₀
  have := isOpenPosMeasure_twoStepMeasure p₀
  exact (hU.measure_pos _ ⟨_, hx⟩).trans_le (measure_mono fun z hz' => hsub z hz')

end Instance

end CSD.RecordLayer

end
