/-
Copyright (c) 2026 Zayn Blore. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zayn Blore
-/
module

public import CsdLean4.RecordLayer.UnifiedReleasedFibres
public import CsdLean4.LF4.TypicalityForcing

/-!
# The released return: an open set of starts, of positive measure

**Category:** 7-SigmaLayer (the record layer). BACKLOG #437 (obligation UO-26, the mechanism
of UA-22; link L2 of the skeleton, `specs/unified-record-spacetime-plan.md` §9.4, condition
R3; route (γ7b) of the task plans, by continuity).

The instances UD-282 to UD-286 hold on the detector's fibre `χ₂ = 0`, where the flow with
the detector is solved in closed form. Off that fibre no closed form is known. But two
things hold at every start of the arena with one added pointer, with no closed form:

* the added pointer's moving angle advances by `h'(χ₂) ∫₀ᵗ G` along the run
  (`hamiltonianFlow_stepEnergy`), so its count is a function of that displacement;
* the flow is continuous in its start.

So if the displacement is strictly inside the bounds for "count `0` at `t₁`, count `1` at
`t`" at one start, it is inside them on an open set of starts, in every coordinate: the
carriers' ray, both pointers' angles and both fibres. An open set has positive measure for
`μ_FS ⊗ vol ⊗ vol`.

* `stepShift`, `stepPointer_flow`, `continuous_stepShift_point`, `monotoneOn_stepShift` —
  the added pointer's displacement at any start;
* ★★ `step_records_of_shift`, `step_record_zero_of_shift` — its counts from its
  displacement, at any start;
* `stepArrivalStarts`, `stepZeroStarts`, `isOpen_stepArrivalStarts`,
  `isOpen_stepZeroStarts`, ★★ `stepArrivalStarts_subset`, `stepZeroStarts_subset` — the
  open sets of starts and what is recorded on them;
* `isOpenPosMeasure_stepMeasure` — `μ_FS ⊗ vol ⊗ vol` is positive on open sets;
* `stepShift_released`, `released_detector_late_shift_bounds`,
  `released_detector_idle_shift_le` — the released return on the fibre `χ₂ = 0`, as bounds
  on the displacement;
* `arenaObs_one_kronecker_regionProj_nonneg`, `releasedLate_detector_margin`,
  `released_shifted_shift_bounds`, `released_shifted_idle_shift_le` — the instance's
  displacement at the prepared start, with margins;
* ★★★ `released_open_starts`, ★★★ `released_open_measure_pos` — **the instance of UD-285 on
  an open set of starts**: the set of starts from which the detector counts `0` at
  `1250 (m² + n²)(π/2 − 1/k) − θ` and `1` at `1250 (m² + n²)(π/2 + 6/k) − θ` contains an
  open set around the prepared start and has positive measure;
* ★★★ `released_open_idle_starts`, ★★★ `released_open_idle_measure_pos` — the control.

## Honest scope

⚠️ **The open set is not exhibited.** It is the set where five continuous functions satisfy
strict inequalities; its size is not bounded below. It contains the prepared start with the
detector's angle `1/12`, hence starts off the fibre `χ₂ = 0`, entangled rays and other
pointer angles, but no theorem says how far it reaches.

⚠️ **R2 is not touched.** "Count `0` at `t₁` from every ready start and on every fibre" is a
statement about all starts, and continuity gives nothing for it.

⚠️ **Off the fibre `χ₂ = 0` the run is not described.** Only the detector's two counts are
given there; where the carriers and the event's pointer are is not.

⚠️ **The rest as in UD-285**: the speeds and `c = 1` supplied (UO-32), a family in `m`, `n`,
`k`, the event's pointer not read, the event one carrier reaching a region, flow times (R7).

References: `specs/BACKLOG.md` #437; `specs/unified-record-spacetime-plan.md` (UA-8, UA-20,
UA-22, UO-26, UD-284, UD-285, UD-286, UD-287; §9.4, R3);
`specs/unified-records-spacetime-task-plans.md` (§9, route (γ7b)); `LF4/PointerStep.lean`
(`hamiltonianFlow_stepEnergy`);
`Mathlib/Geometry/Manifold/IntegralCurve/FlowContinuity.lean` (`continuous_integralFlow`);
`RecordLayer/TickCountLaw.lean` (`isTickCount_pointer`); `RecordLayer/UnifiedReleasedRecord.lean`
(`stepArenaReadout`, `releasedDetectorReadout`); `RecordLayer/UnifiedReleasedDetector.lean`
(`hamiltonianFlow_released_detector`); `RecordLayer/UnifiedReleasedShifted.lean`
(`released_shifted_instance`); `LF4/TypicalityForcing.lean` (`fsMeasure_pos_of_isOpen`);
`specs/future-work.md`.
-/

@[expose] public section

noncomputable section

open CSD.CV CSD.LF4 CSD.SigmaLayer Projectivization Matrix.UnitaryGroup MeasureTheory
open NormedSpace Set
open scoped Manifold ContDiff Matrix Matrix.Norms.L2Operator LinearAlgebra.Projectivization
open scoped Topology Kronecker

namespace CSD.RecordLayer

/-! ### The added pointer's displacement at any start -/

section Step

variable {N : ℕ} {h : ℝ → ℝ} {H G : KSigma (N + 1) → ℝ}
  (hH : ContMDiff 𝓘(ℝ, ArenaModel N) 𝓘(ℝ, ℝ) ∞ H)
  (hG : ContMDiff 𝓘(ℝ, ArenaModel N) 𝓘(ℝ, ℝ) ∞ G) (hh : Function.Periodic h 1)
  (hch : ContDiff ℝ ∞ h)

/-- **The added pointer's displacement** from the start `x` at the flow time `t`: `h'(χ₂)`
times the accumulated `G` along the run. -/
def stepShift (x : KSigma (N + 1) × KTorus) (t : ℝ) : ℝ :=
  hh.deriv_periodic.lift x.2.2 * ∫ u in (0 : ℝ)..t,
    G ((stepForm_isSymplectic (arenaForm_isSymplectic N)).hamiltonianFlow
      (contMDiff_stepEnergy hH hG hh hch) u x).1

/-- The flow of the arena with one added pointer is continuous in time and start. -/
theorem continuous_stepFlow :
    Continuous fun p : ℝ × (KSigma (N + 1) × KTorus) =>
      (stepForm_isSymplectic (arenaForm_isSymplectic N)).hamiltonianFlow
        (contMDiff_stepEnergy hH hG hh hch) p.1 p.2 :=
  continuous_integralFlow ((stepForm_isSymplectic
    (arenaForm_isSymplectic N)).contMDiff_hamiltonianVectorField_tangent
      (contMDiff_stepEnergy hH hG hh hch))

/-- The observable `G` along the run is continuous in start and time. -/
theorem continuous_stepIntegrand :
    Continuous (Function.uncurry fun (x : KSigma (N + 1) × KTorus) (u : ℝ) =>
      G ((stepForm_isSymplectic (arenaForm_isSymplectic N)).hamiltonianFlow
        (contMDiff_stepEnergy hH hG hh hch) u x).1) :=
  hG.continuous.comp (continuous_fst.comp
    ((continuous_stepFlow hH hG hh hch).comp (continuous_snd.prodMk continuous_fst)))

theorem stepShift_zero (x : KSigma (N + 1) × KTorus) : stepShift hH hG hh hch x 0 = 0 := by
  unfold stepShift
  rw [intervalIntegral.integral_same, mul_zero]

/-- The displacement is continuous in the flow time. -/
theorem continuous_stepShift_time (x : KSigma (N + 1) × KTorus) :
    Continuous fun t : ℝ => stepShift hH hG hh hch x t := by
  have hc : Continuous fun u : ℝ =>
      G ((stepForm_isSymplectic (arenaForm_isSymplectic N)).hamiltonianFlow
        (contMDiff_stepEnergy hH hG hh hch) u x).1 :=
    (continuous_stepIntegrand hH hG hh hch).comp (continuous_const.prodMk continuous_id)
  exact continuous_const.mul (intervalIntegral.continuous_primitive (μ := volume)
    (fun a b => hc.intervalIntegrable a b) 0)

/-- ★ **The displacement at a fixed flow time is continuous in the start.** -/
theorem continuous_stepShift_point (t : ℝ) :
    Continuous fun x : KSigma (N + 1) × KTorus => stepShift hH hG hh hch x t :=
  ((continuous_periodicLift _ (hch.continuous_deriv (by simp))).comp
      (continuous_snd.comp continuous_snd)).mul
    (intervalIntegral.continuous_parametric_intervalIntegral_of_continuous' (μ := volume)
      (continuous_stepIntegrand hH hG hh hch) 0 t)

/-- ★ **The added pointer at the flow time `t`** is its start moved by the displacement, from
every start. -/
theorem stepPointer_flow (x : KSigma (N + 1) × KTorus) (t : ℝ) :
    stepPointer true ((stepForm_isSymplectic (arenaForm_isSymplectic N)).hamiltonianFlow
        (contMDiff_stepEnergy hH hG hh hch) t x)
      = pshift (stepShift hH hG hh hch x t) x.2 := by
  obtain ⟨s, χ⟩ := x
  have hb : ∀ u : ℝ, ((stepForm_isSymplectic (arenaForm_isSymplectic N)).hamiltonianFlow
      (contMDiff_stepEnergy hH hG hh hch) u (s, χ)).1
      = (arenaForm_isSymplectic N).hamiltonianFlow
        (contMDiff_add_const_smul hH hG (hh.lift χ.2)) u s := fun u => by
    rw [hamiltonianFlow_stepEnergy (arenaForm_isSymplectic N) hH hG hh hch u s χ]
  show ((stepForm_isSymplectic (arenaForm_isSymplectic N)).hamiltonianFlow
      (contMDiff_stepEnergy hH hG hh hch) t (s, χ)).2
    = (χ.1 + ((stepShift hH hG hh hch (s, χ) t : ℝ) : AddCircle (1 : ℝ)), χ.2)
  unfold stepShift
  simp only [hb]
  rw [hamiltonianFlow_stepEnergy (arenaForm_isSymplectic N) hH hG hh hch t s χ]

/-- With `G ≤ 0` everywhere and `h'(χ₂) ≤ 0` the added pointer never turns back. -/
theorem monotoneOn_stepShift (hG0 : ∀ s, G s ≤ 0) (x : KSigma (N + 1) × KTorus)
    (hρ : hh.deriv_periodic.lift x.2.2 ≤ 0) (T : ℝ) :
    MonotoneOn (fun t : ℝ => stepShift hH hG hh hch x t) (Icc 0 T) := by
  intro a _ b _ hab
  have hc : Continuous fun u : ℝ =>
      G ((stepForm_isSymplectic (arenaForm_isSymplectic N)).hamiltonianFlow
        (contMDiff_stepEnergy hH hG hh hch) u x).1 :=
    (continuous_stepIntegrand hH hG hh hch).comp (continuous_const.prodMk continuous_id)
  have hadd := intervalIntegral.integral_add_adjacent_intervals (μ := volume)
    (hc.intervalIntegrable 0 a) (hc.intervalIntegrable a b)
  have hnn : 0 ≤ ∫ u in a..b,
      -G ((stepForm_isSymplectic (arenaForm_isSymplectic N)).hamiltonianFlow
        (contMDiff_stepEnergy hH hG hh hch) u x).1 :=
    intervalIntegral.integral_nonneg hab fun _ _ => neg_nonneg.2 (hG0 _)
  rw [intervalIntegral.integral_neg] at hnn
  show stepShift hH hG hh hch x a ≤ stepShift hH hG hh hch x b
  unfold stepShift
  rw [← hadd, mul_add]
  linarith [mul_nonneg_of_nonpos_of_nonpos hρ (neg_nonneg.1 hnn)]

/-- ★★ **The added pointer's count, at any start.** If its displacement does not decrease on
`[0, T]`, its count at `T` is the number of turns of `tickIndices` for the displacement at
`T`. -/
theorem step_isTickCount (x : KSigma (N + 1) × KTorus) {T : ℝ} (hT : 0 ≤ T)
    (hm : MonotoneOn (fun t : ℝ => stepShift hH hG hh hch x t) (Icc 0 T)) :
    IsTickCount {y : KSigma (N + 1) × KTorus | stepPointer true y ∈ readyArc 2}
      {y : KSigma (N + 1) × KTorus | stepPointer true y ∈ displayArc}
      (fun s => (stepForm_isSymplectic (arenaForm_isSymplectic N)).hamiltonianFlow
        (contMDiff_stepEnergy hH hG hh hch) s x) T
      (tickIndices (1 / 6) (1 / 3) (rep x.2.1) (stepShift hH hG hh hch x T)).card :=
  isTickCount_pointer (π := stepPointer (N := N) true) (q := x.2)
    (D := fun t => stepShift hH hG hh hch x t) hT
    (continuous_stepShift_time hH hG hh hch x).continuousOn hm
    (stepShift_zero hH hG hh hch x) fun t _ _ => stepPointer_flow hH hG hh hch x t

set_option synthInstance.maxSize 1024 in
/-- ★★ **Two counts of the added pointer from its displacement, at any start.** With `G ≤ 0`
everywhere, `h'(χ₂) ≤ 0` and the pointer's angle in `(0, 1/6]`: if the angle plus the
displacement is at most `1/3` at `t₁` and in `(1/3, 4/3]` at `t`, the start is in the
compatible region of "it has counted `0` at `t₁`" and "it has counted `1` at `t`". -/
theorem step_records_of_shift (p₀ : CPN (N + 1)) (hG0 : ∀ s, G s ≤ 0)
    (x : KSigma (N + 1) × KTorus) (hr0 : 0 < rep x.2.1) (hr1 : rep x.2.1 ≤ 1 / 6)
    (hρ : hh.deriv_periodic.lift x.2.2 ≤ 0) {t₁ t : ℝ} (ht₁ : 0 ≤ t₁) (ht : 0 ≤ t)
    (h1 : rep x.2.1 + stepShift hH hG hh hch x t₁ ≤ 1 / 3)
    (h2 : 1 / 3 < rep x.2.1 + stepShift hH hG hh hch x t)
    (h3 : rep x.2.1 + stepShift hH hG hh hch x t ≤ 4 / 3) :
    x ∈ compatibleSet (stepArenaReadout hH hG hh hch p₀).semantics
      [TickReadout.startFact true t₁ 0, TickReadout.startFact true t 1] := by
  have c0 := step_isTickCount hH hG hh hch x ht₁
    (monotoneOn_stepShift hH hG hh hch hG0 x hρ t₁)
  rw [card_tickIndices_eq_zero_of_ready hr0 h1] at c0
  have c1 := step_isTickCount hH hG hh hch x ht
    (monotoneOn_stepShift hH hG hh hch hG0 x hρ t)
  rw [card_tickIndices_eq_one_of_ready hr0 hr1 h2 h3] at c1
  refine (stepArenaReadout hH hG hh hch p₀).mem_compatibleSet_startFacts
    [(true, t₁, 0), (true, t, 1)] _ fun r' hr' => ?_
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hr'
  rcases hr' with rfl | rfl
  exacts [c0, c1]

set_option synthInstance.maxSize 1024 in
/-- ★★ **The count `0` of the added pointer from its displacement, at any start.** -/
theorem step_record_zero_of_shift (p₀ : CPN (N + 1)) (hG0 : ∀ s, G s ≤ 0)
    (x : KSigma (N + 1) × KTorus) (hr0 : 0 < rep x.2.1)
    (hρ : hh.deriv_periodic.lift x.2.2 ≤ 0) {t : ℝ} (ht : 0 ≤ t)
    (h1 : rep x.2.1 + stepShift hH hG hh hch x t ≤ 1 / 3) :
    x ∈ compatibleSet (stepArenaReadout hH hG hh hch p₀).semantics
      [TickReadout.startFact true t 0] := by
  have c0 := step_isTickCount hH hG hh hch x ht
    (monotoneOn_stepShift hH hG hh hch hG0 x hρ t)
  rw [card_tickIndices_eq_zero_of_ready hr0 h1] at c0
  refine (stepArenaReadout hH hG hh hch p₀).mem_compatibleSet_startFacts
    [(true, t, 0)] _ fun r' hr' => ?_
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hr'
  rcases hr' with rfl
  exact c0

/-! ### The open sets of starts -/

/-- The starts whose added pointer's angle is in the open arc `(0, 1/6)`. -/
def stepReadyStarts (N : ℕ) : Set (KSigma (N + 1) × KTorus) :=
  {x | x.2.1 ∈ ((↑) : ℝ → AddCircle (1 : ℝ)) '' Ioo (0 : ℝ) (1 / 6)}

theorem isOpen_stepReadyStarts (N : ℕ) : IsOpen (stepReadyStarts N) :=
  (QuotientAddGroup.isOpenMap_coe _ isOpen_Ioo).preimage
    (continuous_fst.comp continuous_snd)

theorem rep_of_mem_stepReadyStarts {x : KSigma (N + 1) × KTorus}
    (hx : x ∈ stepReadyStarts N) : 0 < rep x.2.1 ∧ rep x.2.1 < 1 / 6 := by
  obtain ⟨y, hy, hyx⟩ := hx
  rw [← hyx, rep_coe_of_mem_Ioc ⟨hy.1, by linarith [hy.2]⟩]
  exact hy

/-- **The arrival starts for the times `t₁`, `t`**: the added pointer's angle in the open arc
`(0, 1/6)`, its rate `h'(χ₂) < 0`, and its displacement below `1/6` at `t₁` and in
`(1/3, 1)` at `t`. -/
def stepArrivalStarts (t₁ t : ℝ) : Set (KSigma (N + 1) × KTorus) :=
  {x | x ∈ stepReadyStarts N ∧ hh.deriv_periodic.lift x.2.2 < 0
    ∧ stepShift hH hG hh hch x t₁ < 1 / 6 ∧ 1 / 3 < stepShift hH hG hh hch x t
    ∧ stepShift hH hG hh hch x t < 1}

/-- **The idle starts for the time `t`**: the added pointer's angle in `(0, 1/6)`, its rate
`h'(χ₂) < 0`, and its displacement below `1/6` at `t`. -/
def stepZeroStarts (t : ℝ) : Set (KSigma (N + 1) × KTorus) :=
  {x | x ∈ stepReadyStarts N ∧ hh.deriv_periodic.lift x.2.2 < 0
    ∧ stepShift hH hG hh hch x t < 1 / 6}

theorem isOpen_stepArrivalStarts (t₁ t : ℝ) :
    IsOpen (stepArrivalStarts hH hG hh hch t₁ t) := by
  have hl : Continuous fun x : KSigma (N + 1) × KTorus => hh.deriv_periodic.lift x.2.2 :=
    (continuous_periodicLift _ (hch.continuous_deriv (by simp))).comp
      (continuous_snd.comp continuous_snd)
  exact (isOpen_stepReadyStarts N).and ((isOpen_lt hl continuous_const).and
    ((isOpen_lt (continuous_stepShift_point hH hG hh hch t₁) continuous_const).and
      ((isOpen_lt continuous_const (continuous_stepShift_point hH hG hh hch t)).and
        (isOpen_lt (continuous_stepShift_point hH hG hh hch t) continuous_const))))

theorem isOpen_stepZeroStarts (t : ℝ) : IsOpen (stepZeroStarts hH hG hh hch t) := by
  have hl : Continuous fun x : KSigma (N + 1) × KTorus => hh.deriv_periodic.lift x.2.2 :=
    (continuous_periodicLift _ (hch.continuous_deriv (by simp))).comp
      (continuous_snd.comp continuous_snd)
  exact (isOpen_stepReadyStarts N).and ((isOpen_lt hl continuous_const).and
    (isOpen_lt (continuous_stepShift_point hH hG hh hch t) continuous_const))

set_option synthInstance.maxSize 1024 in
/-- ★★ **From every arrival start the two counts are recorded.** -/
theorem stepArrivalStarts_subset (p₀ : CPN (N + 1)) (hG0 : ∀ s, G s ≤ 0) {t₁ t : ℝ}
    (ht₁ : 0 ≤ t₁) (ht : 0 ≤ t) :
    stepArrivalStarts hH hG hh hch t₁ t
      ⊆ compatibleSet (stepArenaReadout hH hG hh hch p₀).semantics
        [TickReadout.startFact true t₁ 0, TickReadout.startFact true t 1] := by
  rintro x ⟨hx, hρ, h1, h2, h3⟩
  obtain ⟨hr0, hr1⟩ := rep_of_mem_stepReadyStarts hx
  exact step_records_of_shift hH hG hh hch p₀ hG0 x hr0 hr1.le hρ.le ht₁ ht (by linarith)
    (by linarith) (by linarith)

set_option synthInstance.maxSize 1024 in
/-- ★★ **From every idle start the count `0` is recorded.** -/
theorem stepZeroStarts_subset (p₀ : CPN (N + 1)) (hG0 : ∀ s, G s ≤ 0) {t : ℝ}
    (ht : 0 ≤ t) :
    stepZeroStarts hH hG hh hch t
      ⊆ compatibleSet (stepArenaReadout hH hG hh hch p₀).semantics
        [TickReadout.startFact true t 0] := by
  rintro x ⟨hx, hρ, h1⟩
  obtain ⟨hr0, hr1⟩ := rep_of_mem_stepReadyStarts hx
  exact step_record_zero_of_shift hH hG hh hch p₀ hG0 x hr0 hρ.le ht (by linarith)

/-- **`μ_FS ⊗ vol ⊗ vol` is positive on nonempty open sets.** -/
theorem isOpenPosMeasure_stepMeasure (p₀ : CPN (N + 1)) :
    ((kMuL p₀).prod (volume : Measure KTorus)).IsOpenPosMeasure := by
  have h1 : (fsMeasure p₀).IsOpenPosMeasure :=
    ⟨fun U hU hne => fsMeasure_pos_of_isOpen p₀ hU hne⟩
  have h2 : (volume : Measure KTorus).IsOpenPosMeasure := isOpenPosMeasure_volume_prod
  have h3 : ((fsMeasure p₀).prod (volume : Measure KTorus)).IsOpenPosMeasure :=
    inferInstance
  unfold kMuL
  infer_instance

end Step

/-! ### The released return as bounds on the displacement -/

section Released

variable {ι κ : Type*} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]
  {Ha P : Matrix ι ι ℂ} {HR : Matrix κ κ ℂ} {f b h : ℝ → ℝ} {N : ℕ}
  (e : ι × κ ≃ Fin (N + 1))

/-- On a fibre where the detector's profile vanishes, from a product ray, the added
pointer's displacement is `returnDetectorShift`. -/
theorem stepShift_released (hHa : Ha.IsHermitian) (hP : P.IsHermitian)
    (hHR : HR.IsHermitian) (hf : Function.Periodic f 1) (hb : Function.Periodic b 1)
    (hh : Function.Periodic h 1) (hc : ContDiff ℝ ∞ f) (hcb : ContDiff ℝ ∞ b)
    (hch : ContDiff ℝ ∞ h) (c : ℝ) (Q : Matrix κ κ ℂ) (pa : GenArena ι) (r : GenArena κ)
    (a₀ : ℝ) (φ : AddCircle (1 : ℝ)) (χ : KTorus) (h0 : hh.lift χ.2 = 0) (t : ℝ) :
    stepShift
        (contMDiff_add_const_smul
          (contMDiff_coupledEnergy (Matrix.reindex e e (Ha ⊗ₖ (1 : Matrix κ κ ℂ)))
            (Matrix.reindex e e (P ⊗ₖ (1 : Matrix κ κ ℂ))) hf hc)
          (contMDiff_controlObs (Matrix.reindex e e ((1 : Matrix ι ι ℂ)
            ⊗ₖ (HR - ((arenaObs HR r : ℝ) : ℂ) • (1 : Matrix κ κ ℂ)))) hb hcb) c)
        (contMDiff_sectorEnergy (contMDiff_schrodingerHamiltonian (m := ∞)
          (Matrix.reindex e e ((1 : Matrix ι ι ℂ) ⊗ₖ Q)))) hh hch
        ((idxArenaEquiv e (prodRay pa r), ((a₀ : AddCircle (1 : ℝ)), φ)), χ) t
      = returnDetectorShift hHa hP hHR hf hh b c Q pa r a₀ φ χ.2 t := by
  unfold stepShift returnDetectorShift
  refine congrArg (fun z : ℝ => hh.deriv_periodic.lift χ.2 * z)
    (intervalIntegral.integral_congr fun u _ => ?_)
  show sectorEnergy (schrodingerHamiltonian
      (Matrix.reindex e e ((1 : Matrix ι ι ℂ) ⊗ₖ Q))) _ = _
  rw [hamiltonianFlow_released_detector e hHa hP hHR hf hb hh hc hcb hch c Q pa r a₀ φ χ h0 u]
  show schrodingerHamiltonian (Matrix.reindex e e ((1 : Matrix ι ι ℂ) ⊗ₖ Q))
      (idxArenaEquiv e (prodRay (arenaKick (idxCarrierU hHa hP hf φ u) pa)
        (arenaKick (idxFreeU hHR
          (c * ∫ v in (0 : ℝ)..u, b (a₀ + idxPointerShift hHa hP hf φ pa v))) r)))
    = -2 * arenaObs Q (arenaKick (idxFreeU hHR
        (c * ∫ v in (0 : ℝ)..u, b (a₀ + idxPointerShift hHa hP hf φ pa v))) r)
  rw [schrodingerHamiltonian_reindex, arenaObs_one_kronecker]

omit [DecidableEq κ] in
/-- The detector's observable is nowhere positive when `1 ⊗ Q` has nonnegative
expectations. -/
theorem releasedDetectorObs_nonpos {Q : Matrix κ κ ℂ}
    (hQJ : ∀ p : GenArena (ι × κ), 0 ≤ arenaObs ((1 : Matrix ι ι ℂ) ⊗ₖ Q) p)
    (s : KSigma (N + 1)) :
    sectorEnergy (schrodingerHamiltonian
      (Matrix.reindex e e ((1 : Matrix ι ι ℂ) ⊗ₖ Q))) s ≤ 0 := by
  obtain ⟨q, hq⟩ := (idxArenaEquiv e).surjective s.1
  show schrodingerHamiltonian (Matrix.reindex e e ((1 : Matrix ι ι ℂ) ⊗ₖ Q)) s.1 ≤ 0
  rw [← hq, schrodingerHamiltonian_reindex]
  linarith [hQJ q]

/-- ★★ **The detector's displacement on the released return, with the first reading after the
event's start.** The hypotheses of `released_detector_late_records_of_occupancy` on the
carriers, the window and the clock give `shift(t₁) ≤ ρ ε' t₁`,
`ρ q' (t − u₂) ≤ shift(t)` and `shift(t) ≤ ρ (ε' t₁ + (t − t₁))`. -/
theorem released_detector_late_shift_bounds (hHa : Ha.IsHermitian) (hP : P.IsHermitian)
    (hHR : HR.IsHermitian) (hf : Function.Periodic f 1) (hh : Function.Periodic h 1)
    (hbc : Continuous b) {c : ℝ} (hc0 : 0 ≤ c) {Q : Matrix κ κ ℂ}
    (hQ0 : ∀ p : GenArena κ, 0 ≤ arenaObs Q p) (hQ1 : ∀ p : GenArena κ, arenaObs Q p ≤ 1)
    (pa : GenArena ι) (r : GenArena κ) {a₀ δ lo hi : ℝ} (hb0 : ∀ x, 0 ≤ b x)
    (hb1 : ∀ x, b x ≤ 1) (hbz : ∀ x, a₀ ≤ x → x ≤ a₀ + δ → b x = 0)
    (hbo : ∀ x, a₀ + lo ≤ x → x ≤ a₀ + hi → b x = 1) {φ : AddCircle (1 : ℝ)}
    (hκ : 0 ≤ -2 * hf.deriv_periodic.lift φ) {χ₂ : AddCircle (1 : ℝ)}
    (hρ : 0 ≤ -2 * hh.deriv_periodic.lift χ₂)
    {s₁ s₂ s₃ t₁ u₂ t τ₁ τ₂ τ₃ ε q ε' q' : ℝ} (hs₁ : 0 ≤ s₁) (hs₂ : 0 ≤ s₂)
    (hs₂₃ : s₂ ≤ s₃) (hs₃u : s₃ ≤ u₂) (hs₁u : s₁ ≤ u₂) (hs₁t : s₁ ≤ t₁) (ht₁t : t₁ ≤ t)
    (hu₂t : u₂ ≤ t)
    (hP0 : ∀ s, 0 ≤ s → s ≤ t →
      0 ≤ arenaObs P (arenaKick (idxCarrierU hHa hP hf φ s) pa))
    (hP1 : ∀ s, 0 ≤ s → s ≤ t →
      arenaObs P (arenaKick (idxCarrierU hHa hP hf φ s) pa) ≤ 1)
    (hPε : ∀ s, 0 ≤ s → s ≤ s₁ →
      arenaObs P (arenaKick (idxCarrierU hHa hP hf φ s) pa) ≤ ε)
    (hPq : ∀ s, s₂ ≤ s → s ≤ s₃ →
      q ≤ arenaObs P (arenaKick (idxCarrierU hHa hP hf φ s) pa))
    (hδ : -2 * hf.deriv_periodic.lift φ * (ε * s₁) ≤ δ)
    (hlo : lo ≤ -2 * hf.deriv_periodic.lift φ * (q * (s₃ - s₂)))
    (hhi : -2 * hf.deriv_periodic.lift φ * t ≤ hi)
    (hQε : ∀ τ, 0 ≤ τ → τ ≤ τ₁ → arenaObs Q (arenaKick (idxFreeU hHR τ) r) ≤ ε')
    (hQq : ∀ τ, τ₂ ≤ τ → τ ≤ τ₃ → q' ≤ arenaObs Q (arenaKick (idxFreeU hHR τ) r))
    (hτ₁ : c * (t₁ - s₁) ≤ τ₁) (hτ₂ : τ₂ ≤ c * (u₂ - s₃)) (hτ₃ : c * (t - s₁) ≤ τ₃) :
    returnDetectorShift hHa hP hHR hf hh b c Q pa r a₀ φ χ₂ t₁
        ≤ -2 * hh.deriv_periodic.lift χ₂ * (ε' * t₁)
      ∧ -2 * hh.deriv_periodic.lift χ₂ * (q' * (t - u₂))
        ≤ returnDetectorShift hHa hP hHR hf hh b c Q pa r a₀ φ χ₂ t
      ∧ returnDetectorShift hHa hP hHR hf hh b c Q pa r a₀ φ χ₂ t
        ≤ -2 * hh.deriv_periodic.lift χ₂ * (ε' * t₁ + (t - t₁)) := by
  have ht₁ : 0 ≤ t₁ := hs₁.trans hs₁t
  have ht : 0 ≤ t := ht₁.trans ht₁t
  have hu₂ : 0 ≤ u₂ := hs₁.trans hs₁u
  have hs₁t' : s₁ ≤ t := hs₁t.trans ht₁t
  have hε0 : 0 ≤ ε := (hP0 0 le_rfl ht).trans (hPε 0 le_rfl hs₁)
  have hτ₁0 : 0 ≤ τ₁ := (mul_nonneg hc0 (sub_nonneg.2 hs₁t)).trans hτ₁
  have hck1 : ∀ u, 0 ≤ u → u ≤ t₁ → 0 ≤ returnClock hHa hP hf b c pa a₀ φ u
      ∧ returnClock hHa hP hf b c pa a₀ φ u ≤ τ₁ := fun u hu0 hu1 => by
    refine ⟨returnClock_nonneg hHa hP hf hb0 hc0 pa a₀ φ hu0, ?_⟩
    rcases le_total u s₁ with hus | hsu
    · have hle := returnClock_le_of_obs_le hHa hP hf hκ hbc hb1 hc0 hbz (pa := pa) hu0
        (le_refl u) (fun s hs hsu => hP0 s hs (hsu.trans (hus.trans hs₁t')))
        (fun s hs hsu => hPε s hs (hsu.trans hus))
        ((mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hus hε0) hκ).trans hδ)
      rw [sub_self, mul_zero] at hle
      exact hle.trans hτ₁0
    · exact (returnClock_le_of_obs_le hHa hP hf hκ hbc hb1 hc0 hbz hs₁ hsu
        (fun s hs hss => hP0 s hs (hss.trans hs₁t')) hPε hδ).trans
        ((mul_le_mul_of_nonneg_left (by linarith) hc0).trans hτ₁)
  have e1 := returnDetectorShift_le_of_clock hHa hP hHR hf hh hbc c hQ1 pa r a₀ φ hρ ht₁
    le_rfl hck1 hQε
  rw [sub_self, add_zero] at e1
  have e2 := returnDetectorShift_le_of_clock hHa hP hHR hf hh hbc c hQ1 pa r a₀ φ hρ ht₁
    ht₁t hck1 hQε
  have hck2 : ∀ u, u₂ ≤ u → u ≤ t → τ₂ ≤ returnClock hHa hP hf b c pa a₀ φ u
      ∧ returnClock hHa hP hf b c pa a₀ φ u ≤ τ₃ := fun u hu2 hut => by
    constructor
    · refine hτ₂.trans ((mul_le_mul_of_nonneg_left (by linarith) hc0).trans
        (le_returnClock_of_dwell hHa hP hf hκ hbc hb0 hc0 hbo hs₂ hs₂₃ (hs₃u.trans hu2)
          (fun s hs hsu => hP0 s hs (hsu.trans hut))
          (fun s hs hsu => hP1 s hs (hsu.trans hut)) hPq hlo
          ((mul_le_mul_of_nonneg_left hut hκ).trans hhi)))
    · refine (returnClock_le_of_obs_le hHa hP hf hκ hbc hb1 hc0 hbz hs₁ (hs₁u.trans hu2)
        (fun s hs hss => hP0 s hs (hss.trans hs₁t')) hPε hδ).trans
        ((mul_le_mul_of_nonneg_left (by linarith) hc0).trans hτ₃)
  have e3 := le_returnDetectorShift_of_clock hHa hP hHR hf hh hbc c hQ0 pa r a₀ φ hρ hu₂
    hu₂t hck2 hQq
  exact ⟨e1, e3, e2⟩

/-- ★★ **The detector's displacement in the control.** The hypotheses of
`released_detector_idle_record_of_occupancy` on the carriers and the window give
`shift(t) ≤ ρ ε' t`. -/
theorem released_detector_idle_shift_le (hHa : Ha.IsHermitian) (hP : P.IsHermitian)
    (hHR : HR.IsHermitian) (hf : Function.Periodic f 1) (hh : Function.Periodic h 1)
    (hbc : Continuous b) {c : ℝ} (hc0 : 0 ≤ c) {Q : Matrix κ κ ℂ}
    (hQ1 : ∀ p : GenArena κ, arenaObs Q p ≤ 1) (pa : GenArena ι) (r : GenArena κ) {a₀ : ℝ}
    (hb0 : ∀ x, 0 ≤ b x) (hb1 : ∀ x, b x ≤ 1) (hba : b a₀ = 0) {φ : AddCircle (1 : ℝ)}
    (hκ : 0 ≤ -2 * hf.deriv_periodic.lift φ) {χ₂ : AddCircle (1 : ℝ)}
    (hρ : 0 ≤ -2 * hh.deriv_periodic.lift χ₂) {t ε' : ℝ} (ht : 0 ≤ t)
    (hz : ∀ s, 0 ≤ s → s ≤ t →
      arenaObs P (arenaKick (idxCarrierU hHa hP hf φ s) pa) = 0)
    (hQε : arenaObs Q (arenaKick (idxFreeU hHR 0) r) ≤ ε') :
    returnDetectorShift hHa hP hHR hf hh b c Q pa r a₀ φ χ₂ t
      ≤ -2 * hh.deriv_periodic.lift χ₂ * (ε' * t) := by
  have hbz : ∀ x, a₀ ≤ x → x ≤ a₀ + 0 → b x = 0 := fun x h1 h2 => by
    have hx : x = a₀ := by linarith
    rw [hx]
    exact hba
  have hck : ∀ u, 0 ≤ u → u ≤ t → 0 ≤ returnClock hHa hP hf b c pa a₀ φ u
      ∧ returnClock hHa hP hf b c pa a₀ φ u ≤ 0 := fun u hu0 hut => by
    refine ⟨returnClock_nonneg hHa hP hf hb0 hc0 pa a₀ φ hu0, ?_⟩
    have hle := returnClock_le_of_obs_le hHa hP hf hκ hbc hb1 hc0 hbz (ε := 0) hu0 le_rfl
      (fun s hs hsu => (hz s hs (hsu.trans hut)).ge)
      (fun s hs hsu => (hz s hs (hsu.trans hut)).le) (by simp)
    rwa [sub_self, mul_zero] at hle
  have e1 := returnDetectorShift_le_of_clock hHa hP hHR hf hh hbc c hQ1 pa r a₀ φ hρ ht
    le_rfl hck (ε := ε') fun τ h0' h1' => by
      have hτ : τ = 0 := le_antisymm h1' h0'
      rw [hτ]
      exact hQε
  rwa [sub_self, add_zero] at e1

end Released

/-! ### The instance on an open set of starts -/

section Instance

variable {N : ℕ}

/-- `1 ⊗ regionProj A` has nonnegative expectations at every ray of the joint arena. -/
theorem arenaObs_one_kronecker_regionProj_nonneg {ι : Type*} [Fintype ι] [DecidableEq ι]
    {K : ℕ} (A : Finset (ZMod (K + 1))) (p : GenArena (ι × (ZMod (K + 1) × Fin 2))) :
    0 ≤ arenaObs ((1 : Matrix ι ι ℂ) ⊗ₖ regionProj A) p := by
  have e : (1 : Matrix ι ι ℂ) ⊗ₖ regionProj A
      = Matrix.diagonal fun x : ι × (ZMod (K + 1) × Fin 2) =>
        (((if x.2.1 ∈ A then 1 else 0 : ℝ)) : ℂ) := by
    rw [regionProj, ← Matrix.diagonal_one, Matrix.diagonal_kronecker_diagonal]
    congr 1
    funext x
    split_ifs <;> simp
  rw [e, arenaObs_diagonal_ofReal]
  exact Finset.sum_nonneg fun x _ =>
    mul_nonneg (by split_ifs <;> norm_num) (momentMap_nonneg p x)

/-- The detector's rate `κ/(13750 S)` with margins: the displacement is at most `1/100` at
the first reading, at least `9/25` and at most `2/3` at the second, and at most `1/100` at
the second reading when the occupancy stays at most `1/(100κ)`. -/
theorem releasedLate_detector_margin {S κ : ℝ} (hS : 0 < S) (hκ : 2 ≤ κ) :
    κ / (13750 * S) * (1 / (100 * κ) * (1250 * S * (Real.pi / 2 - 1 / κ))) ≤ 1 / 100
      ∧ 9 / 25 ≤ κ / (13750 * S) * ((1 - 1 / (100 * κ))
          * (1250 * S * (Real.pi / 2 + 6 / κ) - 1250 * S * (Real.pi / 2 + 2 / κ)))
      ∧ κ / (13750 * S) * (1 / (100 * κ) * (1250 * S * (Real.pi / 2 - 1 / κ))
          + (1250 * S * (Real.pi / 2 + 6 / κ) - 1250 * S * (Real.pi / 2 - 1 / κ))) ≤ 2 / 3
      ∧ κ / (13750 * S) * (1 / (100 * κ) * (1250 * S * (Real.pi / 2 + 6 / κ))) ≤ 1 / 100 := by
  have hk0 : 0 < κ := by linarith
  have hπ1 := Real.pi_gt_d2
  have hπ2 := Real.pi_lt_d2
  have hx0 : 0 < 1 / κ := by positivity
  have hx1 : 1 / κ ≤ 1 / 2 := one_div_le_one_div_of_le (by norm_num) hκ
  have h6x : 6 / κ = 6 * (1 / κ) := by ring
  have hk100 : 1 / (100 * κ) ≤ 1 / 200 :=
    one_div_le_one_div_of_le (by norm_num) (by linarith)
  have d1 : κ / (13750 * S) * (1 / (100 * κ) * (1250 * S * (Real.pi / 2 - 1 / κ)))
      = (Real.pi / 2 - 1 / κ) / 1100 := by
    field_simp
    ring
  have d2 : κ / (13750 * S) * ((1 - 1 / (100 * κ))
      * (1250 * S * (Real.pi / 2 + 6 / κ) - 1250 * S * (Real.pi / 2 + 2 / κ)))
      = 4 / 11 * (1 - 1 / (100 * κ)) := by
    field_simp
    ring
  have d4 : κ / (13750 * S) * (1 / (100 * κ) * (1250 * S * (Real.pi / 2 + 6 / κ)))
      = (Real.pi / 2 + 6 / κ) / 1100 := by
    field_simp
    ring
  refine ⟨?_, ?_, (releasedLate_detector hS hκ).2.2.1, ?_⟩
  · rw [d1]
    linarith
  · rw [d2]
    linarith
  · rw [d4]
    linarith

/-- ★★ **The detector's displacement at the prepared start of UD-285**, on the fibres `0`:
at most `1/100` at the first reading time, between `9/25` and `2/3` at the second. -/
theorem released_shifted_shift_bounds {J K m n k : ℕ} (hk : 2 ≤ k) (hm : 0 < m) (hn : 0 < n)
    (hmk : 100 * k ^ 3 ≤ m) (hnk : 100 * k ^ 3 ≤ n)
    (hmn : 7 * (m ^ 2 + n ^ 2) ≤ 3 * k * n ^ 2) (hJ : 640000 * m ^ 3 ≤ J + 1)
    (hK : 640000 * n ^ 3 ≤ K + 1) {θ : ℝ} (hθ0 : 0 ≤ θ)
    (hθ1 : θ ≤ 1250 * (m : ℝ) ^ 2 * (Real.pi / 2 - 1 / (k : ℝ))) :
    returnDetectorShift (diracHam_isHermitian (L := J + 1) (fineHop m (J + 1)) 3)
        (regionProj_isHermitian (farHalf (J + 1)))
        (diracHam_isHermitian (L := K + 1) (fineHop n (K + 1)) 3)
        (scaledTrainF_periodic (1 / (15000 * ((m : ℝ) ^ 2 + (n : ℝ) ^ 2))))
        (scaledTrainF_periodic ((k : ℝ) / (27500 * ((m : ℝ) ^ 2 + (n : ℝ) ^ 2))))
        (gateWindow (1 / 6) ((m : ℝ) ^ 2 / (375 * (k : ℝ) * ((m : ℝ) ^ 2 + (n : ℝ) ^ 2)))
          ((m : ℝ) ^ 2 / (7 * (k : ℝ) * ((m : ℝ) ^ 2 + (n : ℝ) ^ 2))) (4 / 5)) 1
        (regionProj (farHalf (K + 1)))
        (chainRay (finePacket (L := J + 1) m θ) (finePacket_ne_zero_at hm hJ θ))
        (chainRay (finePacket (L := K + 1) n 0) (finePacket_ne_zero hn hK)) (1 / 6)
        (0 : AddCircle (1 : ℝ)) (0 : AddCircle (1 : ℝ))
        (1250 * ((m : ℝ) ^ 2 + (n : ℝ) ^ 2) * (Real.pi / 2 - 1 / (k : ℝ)) - θ) ≤ 1 / 100
      ∧ 9 / 25 ≤ returnDetectorShift (diracHam_isHermitian (L := J + 1) (fineHop m (J + 1)) 3)
        (regionProj_isHermitian (farHalf (J + 1)))
        (diracHam_isHermitian (L := K + 1) (fineHop n (K + 1)) 3)
        (scaledTrainF_periodic (1 / (15000 * ((m : ℝ) ^ 2 + (n : ℝ) ^ 2))))
        (scaledTrainF_periodic ((k : ℝ) / (27500 * ((m : ℝ) ^ 2 + (n : ℝ) ^ 2))))
        (gateWindow (1 / 6) ((m : ℝ) ^ 2 / (375 * (k : ℝ) * ((m : ℝ) ^ 2 + (n : ℝ) ^ 2)))
          ((m : ℝ) ^ 2 / (7 * (k : ℝ) * ((m : ℝ) ^ 2 + (n : ℝ) ^ 2))) (4 / 5)) 1
        (regionProj (farHalf (K + 1)))
        (chainRay (finePacket (L := J + 1) m θ) (finePacket_ne_zero_at hm hJ θ))
        (chainRay (finePacket (L := K + 1) n 0) (finePacket_ne_zero hn hK)) (1 / 6)
        (0 : AddCircle (1 : ℝ)) (0 : AddCircle (1 : ℝ))
        (1250 * ((m : ℝ) ^ 2 + (n : ℝ) ^ 2) * (Real.pi / 2 + 6 / (k : ℝ)) - θ)
      ∧ returnDetectorShift (diracHam_isHermitian (L := J + 1) (fineHop m (J + 1)) 3)
        (regionProj_isHermitian (farHalf (J + 1)))
        (diracHam_isHermitian (L := K + 1) (fineHop n (K + 1)) 3)
        (scaledTrainF_periodic (1 / (15000 * ((m : ℝ) ^ 2 + (n : ℝ) ^ 2))))
        (scaledTrainF_periodic ((k : ℝ) / (27500 * ((m : ℝ) ^ 2 + (n : ℝ) ^ 2))))
        (gateWindow (1 / 6) ((m : ℝ) ^ 2 / (375 * (k : ℝ) * ((m : ℝ) ^ 2 + (n : ℝ) ^ 2)))
          ((m : ℝ) ^ 2 / (7 * (k : ℝ) * ((m : ℝ) ^ 2 + (n : ℝ) ^ 2))) (4 / 5)) 1
        (regionProj (farHalf (K + 1)))
        (chainRay (finePacket (L := J + 1) m θ) (finePacket_ne_zero_at hm hJ θ))
        (chainRay (finePacket (L := K + 1) n 0) (finePacket_ne_zero hn hK)) (1 / 6)
        (0 : AddCircle (1 : ℝ)) (0 : AddCircle (1 : ℝ))
        (1250 * ((m : ℝ) ^ 2 + (n : ℝ) ^ 2) * (Real.pi / 2 + 6 / (k : ℝ)) - θ) ≤ 2 / 3 := by
  have hkr : (2 : ℝ) ≤ k := by exact_mod_cast hk
  have hk0 : (0 : ℝ) < k := by linarith
  have hmr : (0 : ℝ) < m := by exact_mod_cast hm
  have hnr : (0 : ℝ) < n := by exact_mod_cast hn
  have ha : (0 : ℝ) < (m : ℝ) ^ 2 := by positivity
  have hb : (0 : ℝ) < (n : ℝ) ^ 2 := by positivity
  have hS : (0 : ℝ) < (m : ℝ) ^ 2 + (n : ℝ) ^ 2 := by positivity
  have hε0 : (0 : ℝ) ≤ 1 / (100 * (k : ℝ)) := by positivity
  have hκ0 : (0 : ℝ) ≤ 1 / (7500 * ((m : ℝ) ^ 2 + (n : ℝ) ^ 2)) := by positivity
  have hρ0 : (0 : ℝ) ≤ (k : ℝ) / (13750 * ((m : ℝ) ^ 2 + (n : ℝ) ^ 2)) := by positivity
  have hH := diracHam_isHermitian (L := J + 1) (fineHop m (J + 1)) 3
  have hHR := diracHam_isHermitian (L := K + 1) (fineHop n (K + 1)) 3
  have hκe : -2 * (scaledTrainF_periodic
      (1 / (15000 * ((m : ℝ) ^ 2 + (n : ℝ) ^ 2)))).deriv_periodic.lift
      (0 : AddCircle (1 : ℝ)) = 1 / (7500 * ((m : ℝ) ^ 2 + (n : ℝ) ^ 2)) := by
    rw [scaledTrainF_deriv_lift_zero]
    field_simp
    ring
  have hρe : -2 * (scaledTrainF_periodic
      ((k : ℝ) / (27500 * ((m : ℝ) ^ 2 + (n : ℝ) ^ 2)))).deriv_periodic.lift
      (0 : AddCircle (1 : ℝ)) = (k : ℝ) / (13750 * ((m : ℝ) ^ 2 + (n : ℝ) ^ 2)) := by
    rw [scaledTrainF_deriv_lift_zero]
    field_simp
    ring
  have hmnr : 7 * ((m : ℝ) ^ 2 + (n : ℝ) ^ 2) ≤ 3 * (k : ℝ) * (n : ℝ) ^ 2 := by
    exact_mod_cast hmn
  obtain ⟨w0, w1, w2, w3, g1, g2, g3⟩ := releasedLate_gate ha hb hkr
  obtain ⟨d1, d2, d3, -⟩ := releasedLate_detector_margin hS hkr
  obtain ⟨o1, o2, o3, o4, o5, o6, o7, o8, o9, c1, c2, c3, -, -⟩ :=
    releasedLate_times ha hb hkr hmnr
  have h12 : 1250 * (m : ℝ) ^ 2 * (Real.pi / 2 - 1 / (k : ℝ))
      ≤ 1250 * (m : ℝ) ^ 2 * (Real.pi / 2 + 1 / (k : ℝ)) :=
    mul_le_mul_of_nonneg_left (by linarith [one_div_pos.2 hk0]) (by positivity)
  have hPh : (regionProj (farHalf (J + 1))).IsHermitian := regionProj_isHermitian _
  have hfree : ∀ s : ℝ, idxCarrierU hH hPh
      (scaledTrainF_periodic (1 / (15000 * ((m : ℝ) ^ 2 + (n : ℝ) ^ 2))))
      (0 : AddCircle (1 : ℝ)) s = idxFreeU hH s :=
    idxCarrierU_of_lift_eq_zero hH hPh _ (scaledTrainF_lift_zero _)
  obtain ⟨b1, b2, b3⟩ := released_detector_late_shift_bounds hH hPh hHR
    (scaledTrainF_periodic (1 / (15000 * ((m : ℝ) ^ 2 + (n : ℝ) ^ 2))))
    (scaledTrainF_periodic ((k : ℝ) / (27500 * ((m : ℝ) ^ 2 + (n : ℝ) ^ 2))))
    (contDiff_gateWindow (1 / 6) ((m : ℝ) ^ 2 / (375 * (k : ℝ) * ((m : ℝ) ^ 2 + (n : ℝ) ^ 2)))
      ((m : ℝ) ^ 2 / (7 * (k : ℝ) * ((m : ℝ) ^ 2 + (n : ℝ) ^ 2))) (4 / 5)).continuous
    (c := 1) (by norm_num) (Q := regionProj (farHalf (K + 1)))
    (arenaObs_regionProj_nonneg _) (arenaObs_regionProj_le_one _)
    (chainRay (finePacket (L := J + 1) m θ) (finePacket_ne_zero_at hm hJ θ))
    (chainRay (finePacket (L := K + 1) n 0) (finePacket_ne_zero hn hK))
    (a₀ := 1 / 6) (δ := ((m : ℝ) ^ 2 / (375 * (k : ℝ) * ((m : ℝ) ^ 2 + (n : ℝ) ^ 2))))
    (lo := ((m : ℝ) ^ 2 / (7 * (k : ℝ) * ((m : ℝ) ^ 2 + (n : ℝ) ^ 2)))) (hi := 4 / 5)
    (gateWindow_nonneg _ _ _ _) (gateWindow_le_one _ _ _ _)
    (fun x h1 h2 => gateWindow_eq_zero w0 w1 w2 w3 h1 h2)
    (fun x h1 h2 => gateWindow_eq_one w0 w1 w2 w3 h1 h2)
    (φ := 0) (by rw [hκe]; exact hκ0) (χ₂ := 0) (by rw [hρe]; exact hρ0)
    (s₁ := 1250 * (m : ℝ) ^ 2 * (Real.pi / 2 - 1 / (k : ℝ)) - θ)
    (s₂ := 1250 * (m : ℝ) ^ 2 * (Real.pi / 2 + 1 / (k : ℝ)) - θ)
    (s₃ := 1250 * (m : ℝ) ^ 2 * (Real.pi / 2 + 2 / (k : ℝ)) - θ)
    (t₁ := 1250 * ((m : ℝ) ^ 2 + (n : ℝ) ^ 2) * (Real.pi / 2 - 1 / (k : ℝ)) - θ)
    (u₂ := 1250 * ((m : ℝ) ^ 2 + (n : ℝ) ^ 2) * (Real.pi / 2 + 2 / (k : ℝ)) - θ)
    (t := 1250 * ((m : ℝ) ^ 2 + (n : ℝ) ^ 2) * (Real.pi / 2 + 6 / (k : ℝ)) - θ)
    (τ₁ := 1250 * (n : ℝ) ^ 2 * (Real.pi / 2 - 1 / (k : ℝ)))
    (τ₂ := 1250 * (n : ℝ) ^ 2 * (Real.pi / 2 + 1 / (k : ℝ)))
    (τ₃ := 1250 * (n : ℝ) ^ 2 * (3 * Real.pi / 2 - 1 / (k : ℝ)))
    (ε := 1 / (100 * (k : ℝ))) (q := 1 - 1 / (100 * (k : ℝ)))
    (ε' := 1 / (100 * (k : ℝ))) (q' := 1 - 1 / (100 * (k : ℝ)))
    (sub_nonneg.2 hθ1) (sub_nonneg.2 (hθ1.trans h12)) (sub_le_sub_right o3 θ)
    (sub_le_sub_right o4 θ) (sub_le_sub_right o5 θ) (sub_le_sub_right o6 θ)
    (sub_le_sub_right o7 θ) (sub_le_sub_right o8 θ)
    (fun s _ _ => arenaObs_regionProj_nonneg _ _)
    (fun s _ _ => arenaObs_regionProj_le_one _ _)
    (fun s hs hs1 => by
      rw [hfree]
      exact arenaObs_farHalf_finePacket_at_le hm hJ (by omega) hmk hθ0 hs (by linarith))
    (fun s hs hs1 => by
      rw [hfree]
      exact le_arenaObs_farHalf_finePacket_at hm hJ (by omega) hmk (by linarith)
        (by linarith))
    (by
      rw [hκe]
      exact (mul_le_mul_of_nonneg_left
        (mul_le_mul_of_nonneg_left (sub_le_self _ hθ0) hε0) hκ0).trans g1)
    (by rw [hκe, sub_sub_sub_cancel_right]; exact g2)
    (by rw [hκe]; exact (mul_le_mul_of_nonneg_left (sub_le_self _ hθ0) hκ0).trans g3)
    (fun τ hτ hτ1 => arenaObs_farHalf_finePacket_le hn hK (by omega) hnk hτ hτ1)
    (fun τ hτ hτ1 => le_arenaObs_farHalf_finePacket hn hK (by omega) hnk hτ hτ1)
    (by rw [sub_sub_sub_cancel_right]; exact c1)
    (by rw [sub_sub_sub_cancel_right]; exact c2)
    (by rw [sub_sub_sub_cancel_right]; exact c3)
  rw [hρe] at b1 b2 b3
  rw [sub_sub_sub_cancel_right] at b2 b3
  exact ⟨b1.trans ((mul_le_mul_of_nonneg_left
      (mul_le_mul_of_nonneg_left (sub_le_self _ hθ0) hε0) hρ0).trans d1),
    d2.trans b2,
    b3.trans ((mul_le_mul_of_nonneg_left (add_le_add_left
      (mul_le_mul_of_nonneg_left (sub_le_self _ hθ0) hε0) _) hρ0).trans d3)⟩

/-- ★★ **The detector's displacement at the prepared start of the control**, on the fibres
`0`: at most `1/100` at the second reading time. -/
theorem released_shifted_idle_shift_le {J K m n k : ℕ} (hk : 2 ≤ k) (hm : 0 < m) (hn : 0 < n)
    (hnk : 100 * k ^ 3 ≤ n) (hJ : 640000 * m ^ 3 ≤ J + 1)
    (hK : 640000 * n ^ 3 ≤ K + 1) {θ : ℝ} (hθ0 : 0 ≤ θ)
    (hθ1 : θ ≤ 1250 * (m : ℝ) ^ 2 * (Real.pi / 2 - 1 / (k : ℝ))) :
    returnDetectorShift (diracHam_isHermitian (L := J + 1) (fineHop m (J + 1)) 3)
        (Matrix.isHermitian_zero :
          (0 : Matrix (ZMod (J + 1) × Fin 2) (ZMod (J + 1) × Fin 2) ℂ).IsHermitian)
        (diracHam_isHermitian (L := K + 1) (fineHop n (K + 1)) 3)
        (scaledTrainF_periodic (1 / (15000 * ((m : ℝ) ^ 2 + (n : ℝ) ^ 2))))
        (scaledTrainF_periodic ((k : ℝ) / (27500 * ((m : ℝ) ^ 2 + (n : ℝ) ^ 2))))
        (gateWindow (1 / 6) ((m : ℝ) ^ 2 / (375 * (k : ℝ) * ((m : ℝ) ^ 2 + (n : ℝ) ^ 2)))
          ((m : ℝ) ^ 2 / (7 * (k : ℝ) * ((m : ℝ) ^ 2 + (n : ℝ) ^ 2))) (4 / 5)) 1
        (regionProj (farHalf (K + 1)))
        (chainRay (finePacket (L := J + 1) m θ) (finePacket_ne_zero_at hm hJ θ))
        (chainRay (finePacket (L := K + 1) n 0) (finePacket_ne_zero hn hK)) (1 / 6)
        (0 : AddCircle (1 : ℝ)) (0 : AddCircle (1 : ℝ))
        (1250 * ((m : ℝ) ^ 2 + (n : ℝ) ^ 2) * (Real.pi / 2 + 6 / (k : ℝ)) - θ) ≤ 1 / 100 := by
  have hkr : (2 : ℝ) ≤ k := by exact_mod_cast hk
  have hk0 : (0 : ℝ) < k := by linarith
  have hmr : (0 : ℝ) < m := by exact_mod_cast hm
  have hnr : (0 : ℝ) < n := by exact_mod_cast hn
  have ha : (0 : ℝ) < (m : ℝ) ^ 2 := by positivity
  have hb : (0 : ℝ) < (n : ℝ) ^ 2 := by positivity
  have hS : (0 : ℝ) < (m : ℝ) ^ 2 + (n : ℝ) ^ 2 := by positivity
  have hε0 : (0 : ℝ) ≤ 1 / (100 * (k : ℝ)) := by positivity
  have hκ0 : (0 : ℝ) ≤ 1 / (7500 * ((m : ℝ) ^ 2 + (n : ℝ) ^ 2)) := by positivity
  have hρ0 : (0 : ℝ) ≤ (k : ℝ) / (13750 * ((m : ℝ) ^ 2 + (n : ℝ) ^ 2)) := by positivity
  have hH := diracHam_isHermitian (L := J + 1) (fineHop m (J + 1)) 3
  have hHR := diracHam_isHermitian (L := K + 1) (fineHop n (K + 1)) 3
  have hκe : -2 * (scaledTrainF_periodic
      (1 / (15000 * ((m : ℝ) ^ 2 + (n : ℝ) ^ 2)))).deriv_periodic.lift
      (0 : AddCircle (1 : ℝ)) = 1 / (7500 * ((m : ℝ) ^ 2 + (n : ℝ) ^ 2)) := by
    rw [scaledTrainF_deriv_lift_zero]
    field_simp
    ring
  have hρe : -2 * (scaledTrainF_periodic
      ((k : ℝ) / (27500 * ((m : ℝ) ^ 2 + (n : ℝ) ^ 2)))).deriv_periodic.lift
      (0 : AddCircle (1 : ℝ)) = (k : ℝ) / (13750 * ((m : ℝ) ^ 2 + (n : ℝ) ^ 2)) := by
    rw [scaledTrainF_deriv_lift_zero]
    field_simp
    ring
  have hπ1 := Real.pi_gt_d2
  have hx1 : (1 : ℝ) / (k : ℝ) ≤ 1 / 2 := one_div_le_one_div_of_le (by norm_num) hkr
  have hτ0 : 0 ≤ 1250 * (n : ℝ) ^ 2 * (Real.pi / 2 - 1 / (k : ℝ)) :=
    mul_nonneg (by positivity) (by linarith)
  have hst : 1250 * (m : ℝ) ^ 2 * (Real.pi / 2 - 1 / (k : ℝ))
      ≤ 1250 * ((m : ℝ) ^ 2 + (n : ℝ) ^ 2) * (Real.pi / 2 + 6 / (k : ℝ)) :=
    mul_le_mul (by linarith)
      (by linarith [div_pos (by norm_num : (0 : ℝ) < 6) hk0, one_div_pos.2 hk0])
      (by linarith) (by positivity)
  obtain ⟨w0, w1, w2, w3, -, -, -⟩ := releasedLate_gate ha hb hkr
  obtain ⟨-, -, -, d4⟩ := releasedLate_detector_margin hS hkr
  have b1 := released_detector_idle_shift_le hH
    (Matrix.isHermitian_zero :
      (0 : Matrix (ZMod (J + 1) × Fin 2) (ZMod (J + 1) × Fin 2) ℂ).IsHermitian) hHR
    (scaledTrainF_periodic (1 / (15000 * ((m : ℝ) ^ 2 + (n : ℝ) ^ 2))))
    (scaledTrainF_periodic ((k : ℝ) / (27500 * ((m : ℝ) ^ 2 + (n : ℝ) ^ 2))))
    (contDiff_gateWindow (1 / 6) ((m : ℝ) ^ 2 / (375 * (k : ℝ) * ((m : ℝ) ^ 2 + (n : ℝ) ^ 2)))
      ((m : ℝ) ^ 2 / (7 * (k : ℝ) * ((m : ℝ) ^ 2 + (n : ℝ) ^ 2))) (4 / 5)).continuous
    (c := 1) (by norm_num) (Q := regionProj (farHalf (K + 1)))
    (arenaObs_regionProj_le_one _)
    (chainRay (finePacket (L := J + 1) m θ) (finePacket_ne_zero_at hm hJ θ))
    (chainRay (finePacket (L := K + 1) n 0) (finePacket_ne_zero hn hK))
    (a₀ := 1 / 6) (gateWindow_nonneg _ _ _ _) (gateWindow_le_one _ _ _ _)
    (gateWindow_eq_zero w0 w1 w2 w3 le_rfl (by linarith))
    (φ := 0) (by rw [hκe]; exact hκ0) (χ₂ := 0) (by rw [hρe]; exact hρ0)
    (t := 1250 * ((m : ℝ) ^ 2 + (n : ℝ) ^ 2) * (Real.pi / 2 + 6 / (k : ℝ)) - θ)
    (ε' := 1 / (100 * (k : ℝ))) (sub_nonneg.2 (hθ1.trans hst))
    (fun s _ _ => arenaObs_zero' _)
    (arenaObs_farHalf_finePacket_le hn hK (by omega) hnk le_rfl hτ0)
  rw [hρe] at b1
  exact b1.trans ((mul_le_mul_of_nonneg_left
    (mul_le_mul_of_nonneg_left (sub_le_self _ hθ0) hε0) hρ0).trans d4)

set_option synthInstance.maxSize 1024 in
/-- ★★★ **The released return on an open set of starts.** For the readout of UD-285 and every
start `θ` of UD-285: there is an open set of starts of the whole arena, containing the
prepared start with the detector's angle `1/12`, from each of which the detector counts `0`
at the flow time `1250 (m² + n²)(π/2 − 1/k) − θ` and `1` at
`1250 (m² + n²)(π/2 + 6/k) − θ`. -/
theorem released_open_starts {J K m n k : ℕ} (hk : 2 ≤ k) (hm : 0 < m) (hn : 0 < n)
    (hmk : 100 * k ^ 3 ≤ m) (hnk : 100 * k ^ 3 ≤ n)
    (hmn : 7 * (m ^ 2 + n ^ 2) ≤ 3 * k * n ^ 2) (hJ : 640000 * m ^ 3 ≤ J + 1)
    (hK : 640000 * n ^ 3 ≤ K + 1) {θ : ℝ} (hθ0 : 0 ≤ θ)
    (hθ1 : θ ≤ 1250 * (m : ℝ) ^ 2 * (Real.pi / 2 - 1 / (k : ℝ)))
    (e : (ZMod (J + 1) × Fin 2) × (ZMod (K + 1) × Fin 2) ≃ Fin (N + 1))
    (p₀ : CPN (N + 1)) :
    ∃ U : Set (KSigma (N + 1) × KTorus), IsOpen U
      ∧ (((idxArenaEquiv e (prodRay
          (chainRay (finePacket (L := J + 1) m θ) (finePacket_ne_zero_at hm hJ θ))
          (chainRay (finePacket (L := K + 1) n 0) (finePacket_ne_zero hn hK))),
        ((((1 / 6 : ℝ) : ℝ) : AddCircle (1 : ℝ)), (0 : AddCircle (1 : ℝ)))),
        ((((1 / 12 : ℝ) : ℝ) : AddCircle (1 : ℝ)), (0 : AddCircle (1 : ℝ)))) :
        KSigma (N + 1) × KTorus) ∈ U
      ∧ U ⊆ compatibleSet (releasedDetectorReadout e
          (diracHam (L := J + 1) (fineHop m (J + 1)) 3)
          (regionProj (farHalf (J + 1)))
          (diracHam (L := K + 1) (fineHop n (K + 1)) 3)
          (scaledTrainF_periodic (1 / (15000 * ((m : ℝ) ^ 2 + (n : ℝ) ^ 2))))
          (gateWindow_periodic (1 / 6)
            ((m : ℝ) ^ 2 / (375 * (k : ℝ) * ((m : ℝ) ^ 2 + (n : ℝ) ^ 2)))
            ((m : ℝ) ^ 2 / (7 * (k : ℝ) * ((m : ℝ) ^ 2 + (n : ℝ) ^ 2))) (4 / 5))
          (scaledTrainF_periodic ((k : ℝ) / (27500 * ((m : ℝ) ^ 2 + (n : ℝ) ^ 2))))
          (contDiff_scaledTrainF (1 / (15000 * ((m : ℝ) ^ 2 + (n : ℝ) ^ 2))))
          (contDiff_gateWindow (1 / 6)
            ((m : ℝ) ^ 2 / (375 * (k : ℝ) * ((m : ℝ) ^ 2 + (n : ℝ) ^ 2)))
            ((m : ℝ) ^ 2 / (7 * (k : ℝ) * ((m : ℝ) ^ 2 + (n : ℝ) ^ 2))) (4 / 5))
          (contDiff_scaledTrainF ((k : ℝ) / (27500 * ((m : ℝ) ^ 2 + (n : ℝ) ^ 2)))) 1
          (regionProj (farHalf (K + 1)))
          (chainRay (finePacket (L := K + 1) n 0) (finePacket_ne_zero hn hK)) p₀).semantics
        [TickReadout.startFact true
            (1250 * ((m : ℝ) ^ 2 + (n : ℝ) ^ 2) * (Real.pi / 2 - 1 / (k : ℝ)) - θ) 0,
          TickReadout.startFact true
            (1250 * ((m : ℝ) ^ 2 + (n : ℝ) ^ 2) * (Real.pi / 2 + 6 / (k : ℝ)) - θ) 1] := by
  have hkr : (2 : ℝ) ≤ k := by exact_mod_cast hk
  have hk0 : (0 : ℝ) < k := by linarith
  have hnr : (0 : ℝ) < n := by exact_mod_cast hn
  have hS : (0 : ℝ) < (m : ℝ) ^ 2 + (n : ℝ) ^ 2 := by positivity
  have hρ0 : (0 : ℝ) < (k : ℝ) / (13750 * ((m : ℝ) ^ 2 + (n : ℝ) ^ 2)) := by positivity
  have hρe : -2 * (scaledTrainF_periodic
      ((k : ℝ) / (27500 * ((m : ℝ) ^ 2 + (n : ℝ) ^ 2)))).deriv_periodic.lift
      (0 : AddCircle (1 : ℝ)) = (k : ℝ) / (13750 * ((m : ℝ) ^ 2 + (n : ℝ) ^ 2)) := by
    rw [scaledTrainF_deriv_lift_zero]
    field_simp
    ring
  have hneg : (scaledTrainF_periodic
      ((k : ℝ) / (27500 * ((m : ℝ) ^ 2 + (n : ℝ) ^ 2)))).deriv_periodic.lift
      (0 : AddCircle (1 : ℝ)) < 0 := by linarith
  obtain ⟨b1, b2, b3⟩ := released_shifted_shift_bounds hk hm hn hmk hnk hmn hJ hK hθ0 hθ1
  have hπ1 := Real.pi_gt_d2
  have hx1 : (1 : ℝ) / (k : ℝ) ≤ 1 / 2 := one_div_le_one_div_of_le (by norm_num) hkr
  have hmr : (0 : ℝ) < m := by exact_mod_cast hm
  have hs₁t : 1250 * (m : ℝ) ^ 2 * (Real.pi / 2 - 1 / (k : ℝ))
      ≤ 1250 * ((m : ℝ) ^ 2 + (n : ℝ) ^ 2) * (Real.pi / 2 - 1 / (k : ℝ)) :=
    mul_le_mul_of_nonneg_right (by nlinarith [sq_nonneg (n : ℝ)]) (by linarith)
  have ht₁t : 1250 * ((m : ℝ) ^ 2 + (n : ℝ) ^ 2) * (Real.pi / 2 - 1 / (k : ℝ))
      ≤ 1250 * ((m : ℝ) ^ 2 + (n : ℝ) ^ 2) * (Real.pi / 2 + 6 / (k : ℝ)) :=
    mul_le_mul_of_nonneg_left
      (by linarith [div_pos (by norm_num : (0 : ℝ) < 6) hk0, one_div_pos.2 hk0]) (by positivity)
  have ht₁0 : 0 ≤ (1250 * ((m : ℝ) ^ 2 + (n : ℝ) ^ 2) * (Real.pi / 2 - 1 / (k : ℝ)) - θ) :=
     sub_nonneg.2 (hθ1.trans hs₁t)
  have ht0 : 0 ≤ (1250 * ((m : ℝ) ^ 2 + (n : ℝ) ^ 2) * (Real.pi / 2 + 6 / (k : ℝ)) - θ) :=
     sub_nonneg.2 ((hθ1.trans hs₁t).trans ht₁t)
  have E := fun t : ℝ => stepShift_released e
    (diracHam_isHermitian (L := J + 1) (fineHop m (J + 1)) 3)
    (regionProj_isHermitian (farHalf (J + 1)))
    (diracHam_isHermitian (L := K + 1) (fineHop n (K + 1)) 3)
    (scaledTrainF_periodic (1 / (15000 * ((m : ℝ) ^ 2 + (n : ℝ) ^ 2))))
    (gateWindow_periodic (1 / 6) ((m : ℝ) ^ 2 / (375 * (k : ℝ) * ((m : ℝ) ^ 2 + (n : ℝ) ^ 2)))
      ((m : ℝ) ^ 2 / (7 * (k : ℝ) * ((m : ℝ) ^ 2 + (n : ℝ) ^ 2))) (4 / 5))
    (scaledTrainF_periodic ((k : ℝ) / (27500 * ((m : ℝ) ^ 2 + (n : ℝ) ^ 2))))
    (contDiff_scaledTrainF _) (contDiff_gateWindow _ _ _ _) (contDiff_scaledTrainF _) 1
    (regionProj (farHalf (K + 1)))
    (chainRay (finePacket (L := J + 1) m θ) (finePacket_ne_zero_at hm hJ θ))
    (chainRay (finePacket (L := K + 1) n 0) (finePacket_ne_zero hn hK)) (1 / 6)
    (0 : AddCircle (1 : ℝ))
    ((((1 / 12 : ℝ) : ℝ) : AddCircle (1 : ℝ)), (0 : AddCircle (1 : ℝ)))
    (scaledTrainF_lift_zero _) t
  refine ⟨stepArrivalStarts _ _ _ _
       (1250 * ((m : ℝ) ^ 2 + (n : ℝ) ^ 2) * (Real.pi / 2 - 1 / (k : ℝ)) - θ)
      (1250 * ((m : ℝ) ^ 2 + (n : ℝ) ^ 2) * (Real.pi / 2 + 6 / (k : ℝ)) - θ),
    isOpen_stepArrivalStarts _ _ _ _ _ _,
    ⟨⟨1 / 12, ⟨by norm_num, by norm_num⟩, rfl⟩, hneg,
      (E _).trans_lt (lt_of_le_of_lt b1 (by norm_num)),
      lt_of_lt_of_le (by norm_num) (b2.trans (E _).ge),
      (E _).trans_lt (lt_of_le_of_lt b3 (by norm_num))⟩,
    stepArrivalStarts_subset _ _ _ _ p₀
      (releasedDetectorObs_nonpos e fun p =>
        arenaObs_one_kronecker_regionProj_nonneg _ p) ht₁0 ht0⟩

set_option synthInstance.maxSize 1024 in
/-- ★★★ **The released return on a set of starts of positive measure.** For the readout of
UD-285 and every start `θ` of UD-285, the set of starts of the whole arena from which the
detector counts `0` at `1250 (m² + n²)(π/2 − 1/k) − θ` and `1` at
`1250 (m² + n²)(π/2 + 6/k) − θ` has positive measure for `μ_FS ⊗ vol ⊗ vol`. -/
theorem released_open_measure_pos {J K m n k : ℕ} (hk : 2 ≤ k) (hm : 0 < m) (hn : 0 < n)
    (hmk : 100 * k ^ 3 ≤ m) (hnk : 100 * k ^ 3 ≤ n)
    (hmn : 7 * (m ^ 2 + n ^ 2) ≤ 3 * k * n ^ 2) (hJ : 640000 * m ^ 3 ≤ J + 1)
    (hK : 640000 * n ^ 3 ≤ K + 1) {θ : ℝ} (hθ0 : 0 ≤ θ)
    (hθ1 : θ ≤ 1250 * (m : ℝ) ^ 2 * (Real.pi / 2 - 1 / (k : ℝ)))
    (e : (ZMod (J + 1) × Fin 2) × (ZMod (K + 1) × Fin 2) ≃ Fin (N + 1))
    (p₀ : CPN (N + 1)) :
    0 < ((kMuL p₀).prod (volume : Measure KTorus))
      (compatibleSet (releasedDetectorReadout e
          (diracHam (L := J + 1) (fineHop m (J + 1)) 3)
          (regionProj (farHalf (J + 1)))
          (diracHam (L := K + 1) (fineHop n (K + 1)) 3)
          (scaledTrainF_periodic (1 / (15000 * ((m : ℝ) ^ 2 + (n : ℝ) ^ 2))))
          (gateWindow_periodic (1 / 6)
            ((m : ℝ) ^ 2 / (375 * (k : ℝ) * ((m : ℝ) ^ 2 + (n : ℝ) ^ 2)))
            ((m : ℝ) ^ 2 / (7 * (k : ℝ) * ((m : ℝ) ^ 2 + (n : ℝ) ^ 2))) (4 / 5))
          (scaledTrainF_periodic ((k : ℝ) / (27500 * ((m : ℝ) ^ 2 + (n : ℝ) ^ 2))))
          (contDiff_scaledTrainF (1 / (15000 * ((m : ℝ) ^ 2 + (n : ℝ) ^ 2))))
          (contDiff_gateWindow (1 / 6)
            ((m : ℝ) ^ 2 / (375 * (k : ℝ) * ((m : ℝ) ^ 2 + (n : ℝ) ^ 2)))
            ((m : ℝ) ^ 2 / (7 * (k : ℝ) * ((m : ℝ) ^ 2 + (n : ℝ) ^ 2))) (4 / 5))
          (contDiff_scaledTrainF ((k : ℝ) / (27500 * ((m : ℝ) ^ 2 + (n : ℝ) ^ 2)))) 1
          (regionProj (farHalf (K + 1)))
          (chainRay (finePacket (L := K + 1) n 0) (finePacket_ne_zero hn hK)) p₀).semantics
        [TickReadout.startFact true
            (1250 * ((m : ℝ) ^ 2 + (n : ℝ) ^ 2) * (Real.pi / 2 - 1 / (k : ℝ)) - θ) 0,
          TickReadout.startFact true
            (1250 * ((m : ℝ) ^ 2 + (n : ℝ) ^ 2) * (Real.pi / 2 + 6 / (k : ℝ)) - θ) 1]) := by
  obtain ⟨U, hU, hx, hsub⟩ :=
    released_open_starts hk hm hn hmk hnk hmn hJ hK hθ0 hθ1 e p₀
  have := isOpenPosMeasure_stepMeasure p₀
  exact (hU.measure_pos _ ⟨_, hx⟩).trans_le (measure_mono hsub)

set_option synthInstance.maxSize 1024 in
/-- ★★★ **The control on an open set of starts.** With the event pointer coupled to nothing
(`P = 0`): there is an open set of starts of the whole arena, containing the prepared start
with the detector's angle `1/12`, from each of which the detector counts `0` at the flow
time `1250 (m² + n²)(π/2 + 6/k) − θ`. -/
theorem released_open_idle_starts {J K m n k : ℕ} (hk : 2 ≤ k) (hm : 0 < m) (hn : 0 < n)
    (hnk : 100 * k ^ 3 ≤ n) (hJ : 640000 * m ^ 3 ≤ J + 1)
    (hK : 640000 * n ^ 3 ≤ K + 1) {θ : ℝ} (hθ0 : 0 ≤ θ)
    (hθ1 : θ ≤ 1250 * (m : ℝ) ^ 2 * (Real.pi / 2 - 1 / (k : ℝ)))
    (e : (ZMod (J + 1) × Fin 2) × (ZMod (K + 1) × Fin 2) ≃ Fin (N + 1))
    (p₀ : CPN (N + 1)) :
    ∃ U : Set (KSigma (N + 1) × KTorus), IsOpen U
      ∧ (((idxArenaEquiv e (prodRay
          (chainRay (finePacket (L := J + 1) m θ) (finePacket_ne_zero_at hm hJ θ))
          (chainRay (finePacket (L := K + 1) n 0) (finePacket_ne_zero hn hK))),
        ((((1 / 6 : ℝ) : ℝ) : AddCircle (1 : ℝ)), (0 : AddCircle (1 : ℝ)))),
        ((((1 / 12 : ℝ) : ℝ) : AddCircle (1 : ℝ)), (0 : AddCircle (1 : ℝ)))) :
        KSigma (N + 1) × KTorus) ∈ U
      ∧ U ⊆ compatibleSet (releasedDetectorReadout e
          (diracHam (L := J + 1) (fineHop m (J + 1)) 3)
          (0 : Matrix (ZMod (J + 1) × Fin 2) (ZMod (J + 1) × Fin 2) ℂ)
          (diracHam (L := K + 1) (fineHop n (K + 1)) 3)
          (scaledTrainF_periodic (1 / (15000 * ((m : ℝ) ^ 2 + (n : ℝ) ^ 2))))
          (gateWindow_periodic (1 / 6)
            ((m : ℝ) ^ 2 / (375 * (k : ℝ) * ((m : ℝ) ^ 2 + (n : ℝ) ^ 2)))
            ((m : ℝ) ^ 2 / (7 * (k : ℝ) * ((m : ℝ) ^ 2 + (n : ℝ) ^ 2))) (4 / 5))
          (scaledTrainF_periodic ((k : ℝ) / (27500 * ((m : ℝ) ^ 2 + (n : ℝ) ^ 2))))
          (contDiff_scaledTrainF (1 / (15000 * ((m : ℝ) ^ 2 + (n : ℝ) ^ 2))))
          (contDiff_gateWindow (1 / 6)
            ((m : ℝ) ^ 2 / (375 * (k : ℝ) * ((m : ℝ) ^ 2 + (n : ℝ) ^ 2)))
            ((m : ℝ) ^ 2 / (7 * (k : ℝ) * ((m : ℝ) ^ 2 + (n : ℝ) ^ 2))) (4 / 5))
          (contDiff_scaledTrainF ((k : ℝ) / (27500 * ((m : ℝ) ^ 2 + (n : ℝ) ^ 2)))) 1
          (regionProj (farHalf (K + 1)))
          (chainRay (finePacket (L := K + 1) n 0) (finePacket_ne_zero hn hK)) p₀).semantics
        [TickReadout.startFact true
          (1250 * ((m : ℝ) ^ 2 + (n : ℝ) ^ 2) * (Real.pi / 2 + 6 / (k : ℝ)) - θ) 0] := by
  have hkr : (2 : ℝ) ≤ k := by exact_mod_cast hk
  have hk0 : (0 : ℝ) < k := by linarith
  have hnr : (0 : ℝ) < n := by exact_mod_cast hn
  have hmr : (0 : ℝ) < m := by exact_mod_cast hm
  have hS : (0 : ℝ) < (m : ℝ) ^ 2 + (n : ℝ) ^ 2 := by positivity
  have hρ0 : (0 : ℝ) < (k : ℝ) / (13750 * ((m : ℝ) ^ 2 + (n : ℝ) ^ 2)) := by positivity
  have hρe : -2 * (scaledTrainF_periodic
      ((k : ℝ) / (27500 * ((m : ℝ) ^ 2 + (n : ℝ) ^ 2)))).deriv_periodic.lift
      (0 : AddCircle (1 : ℝ)) = (k : ℝ) / (13750 * ((m : ℝ) ^ 2 + (n : ℝ) ^ 2)) := by
    rw [scaledTrainF_deriv_lift_zero]
    field_simp
    ring
  have hneg : (scaledTrainF_periodic
      ((k : ℝ) / (27500 * ((m : ℝ) ^ 2 + (n : ℝ) ^ 2)))).deriv_periodic.lift
      (0 : AddCircle (1 : ℝ)) < 0 := by linarith
  have b1 := released_shifted_idle_shift_le hk hm hn hnk hJ hK hθ0 hθ1
  have hπ1 := Real.pi_gt_d2
  have hx1 : (1 : ℝ) / (k : ℝ) ≤ 1 / 2 := one_div_le_one_div_of_le (by norm_num) hkr
  have hst : 1250 * (m : ℝ) ^ 2 * (Real.pi / 2 - 1 / (k : ℝ))
      ≤ 1250 * ((m : ℝ) ^ 2 + (n : ℝ) ^ 2) * (Real.pi / 2 + 6 / (k : ℝ)) :=
    mul_le_mul (by nlinarith [sq_nonneg (n : ℝ)])
      (by linarith [div_pos (by norm_num : (0 : ℝ) < 6) hk0, one_div_pos.2 hk0])
      (by linarith) (by positivity)
  have ht0 : 0 ≤ (1250 * ((m : ℝ) ^ 2 + (n : ℝ) ^ 2) * (Real.pi / 2 + 6 / (k : ℝ)) - θ) :=
     sub_nonneg.2 (hθ1.trans hst)
  have E := fun t : ℝ => stepShift_released e
    (diracHam_isHermitian (L := J + 1) (fineHop m (J + 1)) 3)
    (Matrix.isHermitian_zero :
      (0 : Matrix (ZMod (J + 1) × Fin 2) (ZMod (J + 1) × Fin 2) ℂ).IsHermitian)
    (diracHam_isHermitian (L := K + 1) (fineHop n (K + 1)) 3)
    (scaledTrainF_periodic (1 / (15000 * ((m : ℝ) ^ 2 + (n : ℝ) ^ 2))))
    (gateWindow_periodic (1 / 6) ((m : ℝ) ^ 2 / (375 * (k : ℝ) * ((m : ℝ) ^ 2 + (n : ℝ) ^ 2)))
      ((m : ℝ) ^ 2 / (7 * (k : ℝ) * ((m : ℝ) ^ 2 + (n : ℝ) ^ 2))) (4 / 5))
    (scaledTrainF_periodic ((k : ℝ) / (27500 * ((m : ℝ) ^ 2 + (n : ℝ) ^ 2))))
    (contDiff_scaledTrainF _) (contDiff_gateWindow _ _ _ _) (contDiff_scaledTrainF _) 1
    (regionProj (farHalf (K + 1)))
    (chainRay (finePacket (L := J + 1) m θ) (finePacket_ne_zero_at hm hJ θ))
    (chainRay (finePacket (L := K + 1) n 0) (finePacket_ne_zero hn hK)) (1 / 6)
    (0 : AddCircle (1 : ℝ))
    ((((1 / 12 : ℝ) : ℝ) : AddCircle (1 : ℝ)), (0 : AddCircle (1 : ℝ)))
    (scaledTrainF_lift_zero _) t
  refine ⟨stepZeroStarts _ _ _ _
       (1250 * ((m : ℝ) ^ 2 + (n : ℝ) ^ 2) * (Real.pi / 2 + 6 / (k : ℝ)) - θ),
    isOpen_stepZeroStarts _ _ _ _ _,
    ⟨⟨1 / 12, ⟨by norm_num, by norm_num⟩, rfl⟩, hneg,
      (E _).trans_lt (lt_of_le_of_lt b1 (by norm_num))⟩,
    stepZeroStarts_subset _ _ _ _ p₀
      (releasedDetectorObs_nonpos e fun p =>
        arenaObs_one_kronecker_regionProj_nonneg _ p) ht0⟩

set_option synthInstance.maxSize 1024 in
/-- ★★★ **The control on a set of starts of positive measure.** -/
theorem released_open_idle_measure_pos {J K m n k : ℕ} (hk : 2 ≤ k) (hm : 0 < m) (hn : 0 < n)
    (hnk : 100 * k ^ 3 ≤ n) (hJ : 640000 * m ^ 3 ≤ J + 1)
    (hK : 640000 * n ^ 3 ≤ K + 1) {θ : ℝ} (hθ0 : 0 ≤ θ)
    (hθ1 : θ ≤ 1250 * (m : ℝ) ^ 2 * (Real.pi / 2 - 1 / (k : ℝ)))
    (e : (ZMod (J + 1) × Fin 2) × (ZMod (K + 1) × Fin 2) ≃ Fin (N + 1))
    (p₀ : CPN (N + 1)) :
    0 < ((kMuL p₀).prod (volume : Measure KTorus))
      (compatibleSet (releasedDetectorReadout e
          (diracHam (L := J + 1) (fineHop m (J + 1)) 3)
          (0 : Matrix (ZMod (J + 1) × Fin 2) (ZMod (J + 1) × Fin 2) ℂ)
          (diracHam (L := K + 1) (fineHop n (K + 1)) 3)
          (scaledTrainF_periodic (1 / (15000 * ((m : ℝ) ^ 2 + (n : ℝ) ^ 2))))
          (gateWindow_periodic (1 / 6)
            ((m : ℝ) ^ 2 / (375 * (k : ℝ) * ((m : ℝ) ^ 2 + (n : ℝ) ^ 2)))
            ((m : ℝ) ^ 2 / (7 * (k : ℝ) * ((m : ℝ) ^ 2 + (n : ℝ) ^ 2))) (4 / 5))
          (scaledTrainF_periodic ((k : ℝ) / (27500 * ((m : ℝ) ^ 2 + (n : ℝ) ^ 2))))
          (contDiff_scaledTrainF (1 / (15000 * ((m : ℝ) ^ 2 + (n : ℝ) ^ 2))))
          (contDiff_gateWindow (1 / 6)
            ((m : ℝ) ^ 2 / (375 * (k : ℝ) * ((m : ℝ) ^ 2 + (n : ℝ) ^ 2)))
            ((m : ℝ) ^ 2 / (7 * (k : ℝ) * ((m : ℝ) ^ 2 + (n : ℝ) ^ 2))) (4 / 5))
          (contDiff_scaledTrainF ((k : ℝ) / (27500 * ((m : ℝ) ^ 2 + (n : ℝ) ^ 2)))) 1
          (regionProj (farHalf (K + 1)))
          (chainRay (finePacket (L := K + 1) n 0) (finePacket_ne_zero hn hK)) p₀).semantics
        [TickReadout.startFact true
          (1250 * ((m : ℝ) ^ 2 + (n : ℝ) ^ 2) * (Real.pi / 2 + 6 / (k : ℝ)) - θ) 0]) := by
  obtain ⟨U, hU, hx, hsub⟩ := released_open_idle_starts hk hm hn hnk hJ hK hθ0 hθ1 e p₀
  have := isOpenPosMeasure_stepMeasure p₀
  exact (hU.measure_pos _ ⟨_, hx⟩).trans_le (measure_mono hsub)

end Instance

end CSD.RecordLayer

end
