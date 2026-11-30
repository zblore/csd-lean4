/-
Copyright (c) 2026 Zayn Blore. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zayn Blore
-/
module

public import CsdLean4.RecordLayer.UnifiedReleasedPlacedClock
public import CsdLean4.Mathlib.Analysis.Matrix.L2OpNormDiagonal

/-!
# The released return: the clock's reading on an open set of starts

**Category:** 7-SigmaLayer (the record layer). BACKLOG #437 (obligation UO-26, the mechanism
of UA-22 (d); link L2 of the skeleton, `specs/unified-record-spacetime-plan.md` §9.4,
condition R7; route (γ8d) of the task plans, by continuity).

The readings UD-288 and UD-289 hold from one start: a product ray on the fibre `χ₂ = 0` of
the clock's pointer. UD-287 moved the detector's two counts to an open set of starts by
continuity of the flow at two flow times. A reading is a number of swings, and a swing is a
statement about the pointer's whole path, so here the continuity has to be uniform over the
run:

* the added pointer's displacement is continuous in the start and the flow time together,
  so on a compact stretch of flow time it stays within `η` of the prepared start's
  displacement on an open set of starts (`stepTubeStarts`);
* a displacement within `η` of one that is within `δ` of the swing is within `δ + η` of the
  swing, and the count theorems of UD-147 take any such path;
* between the open and the closed stretch the count is bounded by the pointer's travel, and
  the travel at any start is at most `|h'(χ₂)| · sup|G|` a unit of flow time. For the placed
  clock's gate `sup|G| ≤ 2` because the gate's operator norm is at most `1`.

* `continuous_stepShift`, `stepTubeStarts`, `isOpen_stepTubeStarts`,
  `abs_stepShift_sub_le` — the tube of starts and the travel bound;
* `stepReadingStarts`, `isOpen_stepReadingStarts` — the tube, a bound on the pointer's rate
  and an arc of its angle;
* ★★ `step_gated_count_of_tube`, ★★ `step_swing_count_of_tube` — the reading and the
  control from any start of the tube, for any arena with one added pointer;
* `released_obs_open_shift_bound`, `released_obs_closed_shift_bound` — the prepared start's
  displacement on the released arena, as bounds;
* `l2_opNorm_le_one_of_conjTranspose_mul_self`, `abs_arenaObs_le_norm`,
  ★ `abs_arenaObs_placedGate_le_one`, `abs_releasedObs_le_two` — the gate's reading is at
  most `1` at every ray;
* `placedClockReadout`, `placedClockStart` — names for the readout and the prepared start
  of UD-289;
* ★★★ `released_placedClock_reading_open_starts`,
  ★★★ `released_placedClock_reading_measure_pos` — **the reading of UD-289 on an open set of
  starts of positive measure**: from every start of an open set around the prepared one, at
  every flow time of the reading window, the count `c` is a recorded fact and
  `|2π c − R (625π (m² + n²) − θ)| ≤ 32π`;
* ★★★ `released_placedClock_reading_idle_open_starts`,
  ★★★ `released_placedClock_reading_idle_measure_pos` — the control.

## Honest scope

⚠️ **The open set is not exhibited.** It is a tube around one run, a bound on the pointer's
rate and an arc of its angle; its size is not bounded below. It contains starts off the
fibre `χ₂ = 0`, entangled rays, a clock not exactly on its site and other pointer angles,
but no theorem says how far it reaches.

⚠️ **Off the prepared start the run is not described.** Only the pointer's count is given
there. Where the carriers are, and whether the clock stays near its site, is not.

⚠️ **The count may differ from start to start.** Each start of the set has its own `c`; all
of them satisfy the same bound.

⚠️ **Nothing for all starts.** Continuity gives no statement about every ready start (R2).

⚠️ **The rest as UD-289**: the clock does not hop, the gate is a quarter of the ring wide,
the ring has an even number of sites, the count not computed, the clock's pointer in the
detector's place, the window in flow time, the speeds and `c = 1` supplied.

References: `specs/BACKLOG.md` #437; `specs/unified-record-spacetime-plan.md` (UA-12,
UA-17 (c), UA-18 (c) (e), UA-22 (d), UO-26, UD-147, UD-287, UD-288, UD-289, UD-290; §9.4,
R7); `specs/unified-records-spacetime-task-plans.md` (§9, route (γ8d));
`RecordLayer/UnifiedReleasedOpen.lean` (`stepShift`, `stepPointer_flow`,
`isOpenPosMeasure_stepMeasure`); `RecordLayer/UnifiedGatedReading.lean`
(`gated_pointer_count`); `RecordLayer/UnifiedTwoCounts.lean`
(`isSwing_snd_of_abs_shift_sub_le`); `RecordLayer/UnifiedReleasedReading.lean`
(`stepShift_released_gated`, `released_obs_gated_count`);
`RecordLayer/UnifiedReleasedPlacedClock.lean` (`placedGate`,
`released_placedClock_reading_instance`); `CV/ArenaBridge.lean` (`arenaObs_sub_le`);
`Mathlib/Topology/Compactness/Compact.lean`
(`IsCompact.eventually_forall_of_forall_eventually`); `specs/future-work.md`.
-/

@[expose] public section

noncomputable section

open CSD.CV CSD.LF4 CSD.SigmaLayer Projectivization Matrix.UnitaryGroup MeasureTheory
open NormedSpace Set
open scoped Manifold ContDiff Matrix Matrix.Norms.L2Operator LinearAlgebra.Projectivization
open scoped Topology Kronecker

namespace CSD.RecordLayer

/-! ### A tube of starts around one run -/

section Step

variable {N : ℕ} {h : ℝ → ℝ} {H G : KSigma (N + 1) → ℝ}
  (hH : ContMDiff 𝓘(ℝ, ArenaModel N) 𝓘(ℝ, ℝ) ∞ H)
  (hG : ContMDiff 𝓘(ℝ, ArenaModel N) 𝓘(ℝ, ℝ) ∞ G) (hh : Function.Periodic h 1)
  (hch : ContDiff ℝ ∞ h)

/-- ★ **The added pointer's displacement is continuous in the start and the flow time
together.** -/
theorem continuous_stepShift :
    Continuous fun p : (KSigma (N + 1) × KTorus) × ℝ => stepShift hH hG hh hch p.1 p.2 :=
  ((continuous_periodicLift _ (hch.continuous_deriv (by simp))).comp
      (continuous_snd.comp (continuous_snd.comp continuous_fst))).mul
    (intervalIntegral.continuous_parametric_primitive_of_continuous (μ := volume)
      (continuous_stepIntegrand hH hG hh hch))

/-- **The tube of starts around the run from `x₀`**: the starts whose added pointer's
displacement stays within `η` of that of `x₀` at every flow time of `[0, T]`. -/
def stepTubeStarts (x₀ : KSigma (N + 1) × KTorus) (T η : ℝ) :
    Set (KSigma (N + 1) × KTorus) :=
  {x | ∀ t ∈ Icc (0 : ℝ) T,
    |stepShift hH hG hh hch x t - stepShift hH hG hh hch x₀ t| < η}

/-- ★ **The tube is open.** -/
theorem isOpen_stepTubeStarts (x₀ : KSigma (N + 1) × KTorus) (T η : ℝ) :
    IsOpen (stepTubeStarts hH hG hh hch x₀ T η) := by
  rw [isOpen_iff_eventually]
  intro x hx
  have hc : Continuous fun z : (KSigma (N + 1) × KTorus) × ℝ =>
      |stepShift hH hG hh hch z.1 z.2 - stepShift hH hG hh hch x₀ z.2| :=
    ((continuous_stepShift hH hG hh hch).sub
      ((continuous_stepShift_time hH hG hh hch x₀).comp continuous_snd)).abs
  exact isCompact_Icc.eventually_forall_of_forall_eventually
    (P := fun (y : KSigma (N + 1) × KTorus) (t : ℝ) =>
      |stepShift hH hG hh hch y t - stepShift hH hG hh hch x₀ t| < η)
    fun t ht => (isOpen_lt hc continuous_const).mem_nhds (hx t ht)

theorem mem_stepTubeStarts_self (x₀ : KSigma (N + 1) × KTorus) (T : ℝ) {η : ℝ}
    (hη : 0 < η) : x₀ ∈ stepTubeStarts hH hG hh hch x₀ T η := fun t _ => by
  rw [sub_self, abs_zero]
  exact hη

/-- **The added pointer's travel at any start.** With `|G| ≤ C` everywhere, between two flow
times the displacement changes by at most `|h'(χ₂)| C (t − s)`. -/
theorem abs_stepShift_sub_le {C : ℝ} (hGb : ∀ s, |G s| ≤ C) (x : KSigma (N + 1) × KTorus)
    {s t : ℝ} (hst : s ≤ t) :
    |stepShift hH hG hh hch x t - stepShift hH hG hh hch x s|
      ≤ |hh.deriv_periodic.lift x.2.2| * (C * (t - s)) := by
  have hc : Continuous fun u : ℝ =>
      G ((stepForm_isSymplectic (arenaForm_isSymplectic N)).hamiltonianFlow
        (contMDiff_stepEnergy hH hG hh hch) u x).1 :=
    (continuous_stepIntegrand hH hG hh hch).comp (continuous_const.prodMk continuous_id)
  have hsub := intervalIntegral.integral_interval_sub_left (μ := volume)
    (hc.intervalIntegrable 0 t) (hc.intervalIntegrable 0 s)
  have hb : ‖∫ u in s..t,
      G ((stepForm_isSymplectic (arenaForm_isSymplectic N)).hamiltonianFlow
        (contMDiff_stepEnergy hH hG hh hch) u x).1‖ ≤ C * |t - s| :=
    intervalIntegral.norm_integral_le_of_norm_le_const fun u _ => by
      rw [Real.norm_eq_abs]
      exact hGb _
  rw [Real.norm_eq_abs, abs_of_nonneg (sub_nonneg.2 hst)] at hb
  unfold stepShift
  rw [← mul_sub, hsub, abs_mul]
  exact mul_le_mul_of_nonneg_left hb (abs_nonneg _)

/-- **The reading starts around `x₀`**: the tube of width `η` up to `T`, the added pointer's
rate below `v`, and its angle in the open arc `(a − ζ, a + ζ)`. -/
def stepReadingStarts (x₀ : KSigma (N + 1) × KTorus) (T η v a ζ : ℝ) :
    Set (KSigma (N + 1) × KTorus) :=
  {x | x ∈ stepTubeStarts hH hG hh hch x₀ T η ∧ 2 * |hh.deriv_periodic.lift x.2.2| < v
    ∧ x.2.1 ∈ ((↑) : ℝ → AddCircle (1 : ℝ)) '' Ioo (a - ζ) (a + ζ)}

theorem isOpen_stepReadingStarts (x₀ : KSigma (N + 1) × KTorus) (T η v a ζ : ℝ) :
    IsOpen (stepReadingStarts hH hG hh hch x₀ T η v a ζ) := by
  have hl : Continuous fun x : KSigma (N + 1) × KTorus =>
      2 * |hh.deriv_periodic.lift x.2.2| :=
    continuous_const.mul ((continuous_periodicLift _ (hch.continuous_deriv (by simp))).comp
      (continuous_snd.comp continuous_snd)).abs
  exact (isOpen_stepTubeStarts hH hG hh hch x₀ T η).and ((isOpen_lt hl continuous_const).and
    ((QuotientAddGroup.isOpenMap_coe _ isOpen_Ioo).preimage
      (continuous_fst.comp continuous_snd)))

omit hH hG hh hch in
/-- The angle of a start whose pointer is in the arc `(a − ζ, a + ζ) ⊆ (0, 1]`. -/
theorem rep_of_mem_arc {x : KSigma (N + 1) × KTorus} {a ζ : ℝ} (h0 : 0 ≤ a - ζ)
    (h1 : a + ζ ≤ 1)
    (hx : x.2.1 ∈ ((↑) : ℝ → AddCircle (1 : ℝ)) '' Ioo (a - ζ) (a + ζ)) :
    a - ζ < rep x.2.1 ∧ rep x.2.1 < a + ζ := by
  obtain ⟨y, hy, hyx⟩ := hx
  rw [← hyx, rep_coe_of_mem_Ioc ⟨by linarith [hy.1], by linarith [hy.2]⟩]
  exact hy

set_option synthInstance.maxSize 1024 in
/-- ★★ **The reading of a gated pointer from any start of a tube.** An arena with one added
pointer, `|G| ≤ 2` everywhere. The run from `x₀` has a displacement within `δ` of the swing
`A (1 − cos R t)` up to `t_a` and changing by at most `cl` between flow times of
`[t_b, t_c]`. For a start `x` whose displacement stays within `η` of that of `x₀` up to
`t_c`, with `2|h'(χ₂)| ≤ v`, the four conditions of a swing for `δ + η` from its pointer's
angle, and `cl + 2η ≤ 1/6`: at every flow time `t` of `[t_b, t_c]` there is a number `n`
such that "the pointer has counted `n` at `t`" is a recorded fact of the run from `x`, and
`|2π n − R t_a| ≤ 2π (3 v (t_b − t_a) + 7/2)`. -/
theorem step_gated_count_of_tube (p₀ : CPN (N + 1)) (hGb : ∀ s, |G s| ≤ 2)
    {x₀ x : KSigma (N + 1) × KTorus} {R A δ η cl v ta tb tc : ℝ} (hR : 0 < R) (hA : 0 < A)
    (hδ : 0 ≤ δ) (hη : 0 ≤ η) (hta : 0 ≤ ta) (hab : ta ≤ tb) (hbc : tb ≤ tc)
    (hopen : ∀ t, 0 ≤ t → t ≤ ta →
      |stepShift hH hG hh hch x₀ t - A * (1 - Real.cos (R * t))| ≤ δ)
    (hclosed : ∀ s t, tb ≤ s → s ≤ t → t ≤ tc →
      |stepShift hH hG hh hch x₀ t - stepShift hH hG hh hch x₀ s| ≤ cl)
    (hx : x ∈ stepTubeStarts hH hG hh hch x₀ tc η)
    (hv : 2 * |hh.deriv_periodic.lift x.2.2| ≤ v)
    (h₁ : δ + η < rep x.2.1) (h₂ : rep x.2.1 + (δ + η) ≤ 1 / 6)
    (h₃ : 1 / 3 < rep x.2.1 + 2 * A - (δ + η)) (h₄ : rep x.2.1 + 2 * A + (δ + η) ≤ 5 / 6)
    (hcl : cl + 2 * η ≤ 1 / 6) :
    ∀ t, tb ≤ t → t ≤ tc → ∃ n : ℕ,
      x ∈ compatibleSet (stepArenaReadout hH hG hh hch p₀).semantics
          [TickReadout.startFact true t n]
        ∧ |(n : ℝ) * (2 * Real.pi) - R * ta| ≤ 2 * Real.pi * (3 * v * (tb - ta) + 7 / 2) := by
  have hv0 : 0 ≤ v := (mul_nonneg zero_le_two (abs_nonneg _)).trans hv
  have htac : ta ≤ tc := hab.trans hbc
  obtain ⟨Na, Nb, -, hNa, -, hab', hNb, hall⟩ := gated_pointer_count (Y := KSigma (N + 1))
    (γ := fun s => (stepForm_isSymplectic (arenaForm_isSymplectic N)).hamiltonianFlow
      (contMDiff_stepEnergy hH hG hh hch) s x)
    (q := x.2) (D := fun t => stepShift hH hG hh hch x t) (R := R) (A := A) (δ := δ + η)
    (v := v) (ta := ta) (tb := tb) (tc := tc) hR hA (add_nonneg hδ hη) hta hab hbc
    (fun t _ _ => stepPointer_flow hH hG hh hch x t)
    (fun t ht0 ht1 => by
      have e1 := (hx t ⟨ht0, ht1.trans htac⟩).le
      have e2 := hopen t ht0 ht1
      have e3 := abs_sub_le (stepShift hH hG hh hch x t) (stepShift hH hG hh hch x₀ t)
        (A * (1 - Real.cos (R * t)))
      linarith)
    h₁ h₂ h₃ h₄
    (fun s t _ hst _ => by
      refine (abs_stepShift_sub_le hH hG hh hch hGb x hst).trans ?_
      have e : |hh.deriv_periodic.lift x.2.2| * (2 * (t - s))
          = 2 * |hh.deriv_periodic.lift x.2.2| * (t - s) := by ring
      rw [e]
      exact mul_le_mul_of_nonneg_right hv (sub_nonneg.2 hst))
    (fun s t hs hst ht => by
      have hs0 : 0 ≤ s := (hta.trans hab).trans hs
      have e1 := abs_lt.1 (hx t ⟨hs0.trans hst, ht⟩)
      have e2 := abs_lt.1 (hx s ⟨hs0, hst.trans ht⟩)
      have e3 := abs_le.1 (hclosed s t hs hst ht)
      rw [abs_le]
      constructor <;> linarith [e1.1, e1.2, e2.1, e2.2, e3.1, e3.2])
  intro t hbt' htc
  obtain ⟨Nt, hNt, hlo, hhi⟩ := hall t hbt' htc
  refine ⟨Nt, ?_, ?_⟩
  · refine (stepArenaReadout hH hG hh hch p₀).mem_compatibleSet_startFacts
      [(true, t, Nt)] _ fun r' hr' => ?_
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr'
    rcases hr' with rfl
    exact hNt
  · have hπ := Real.pi_pos
    have c1 : (Na : ℝ) ≤ Nt := by exact_mod_cast hab'.trans hlo
    have c2 : (Nt : ℝ) ≤ Nb + 1 := by exact_mod_cast hhi
    have hA' := abs_le.1 hNa
    rw [abs_le]
    constructor
    · nlinarith [mul_le_mul_of_nonneg_right c1 (by positivity : (0 : ℝ) ≤ 2 * Real.pi),
        mul_nonneg hv0 (sub_nonneg.2 hab)]
    · nlinarith [mul_le_mul_of_nonneg_right (c2.trans (add_le_add_left hNb 1))
        (by positivity : (0 : ℝ) ≤ 2 * Real.pi)]

set_option synthInstance.maxSize 1024 in
/-- ★★ **A swinging pointer's count from any start of a tube.** The run from `x₀` has a
displacement within `δ` of the swing `A (1 − cos R t)` up to `T`. For a start `x` whose
displacement stays within `η` of that of `x₀` up to `T`, with the four conditions of a swing
for `δ + η` from its pointer's angle: at every flow time `t` of `[0, T]` there is a number
`n` such that "the pointer has counted `n` at `t`" is a recorded fact of the run from `x`,
and `|2π n − R t| ≤ 2π`. -/
theorem step_swing_count_of_tube (p₀ : CPN (N + 1))
    {x₀ x : KSigma (N + 1) × KTorus} {R A δ η T : ℝ} (hR : 0 < R) (hA : 0 < A)
    (hδ : 0 ≤ δ) (hη : 0 ≤ η)
    (hopen : ∀ t, 0 ≤ t → t ≤ T →
      |stepShift hH hG hh hch x₀ t - A * (1 - Real.cos (R * t))| ≤ δ)
    (hx : x ∈ stepTubeStarts hH hG hh hch x₀ T η)
    (h₁ : δ + η < rep x.2.1) (h₂ : rep x.2.1 + (δ + η) ≤ 1 / 6)
    (h₃ : 1 / 3 < rep x.2.1 + 2 * A - (δ + η)) (h₄ : rep x.2.1 + 2 * A + (δ + η) ≤ 5 / 6) :
    ∀ t, 0 ≤ t → t ≤ T → ∃ n : ℕ,
      x ∈ compatibleSet (stepArenaReadout hH hG hh hch p₀).semantics
          [TickReadout.startFact true t n]
        ∧ |(n : ℝ) * (2 * Real.pi) - R * t| ≤ 2 * Real.pi := by
  intro t ht0 htT
  have hsw := isSwing_snd_of_abs_shift_sub_le (Y := KSigma (N + 1))
    (γ := fun s => (stepForm_isSymplectic (arenaForm_isSymplectic N)).hamiltonianFlow
      (contMDiff_stepEnergy hH hG hh hch) s x)
    (q := x.2) (σ := fun t => stepShift hH hG hh hch x t) (R := R) (A := A) (δ := δ + η)
    (T := t) hR hA (add_nonneg hδ hη)
    (fun s _ _ => stepPointer_flow hH hG hh hch x s)
    (fun s hs0 hs1 => by
      have e1 := (hx s ⟨hs0, hs1.trans htT⟩).le
      have e2 := hopen s hs0 (hs1.trans htT)
      have e3 := abs_sub_le (stepShift hH hG hh hch x s) (stepShift hH hG hh hch x₀ s)
        (A * (1 - Real.cos (R * s)))
      linarith)
    h₁ h₂ h₃ h₄
  obtain ⟨n, hn, hbd⟩ := hsw.exists_tickCount_abs_sub_le ht0
  refine ⟨n, ?_, hbd⟩
  refine (stepArenaReadout hH hG hh hch p₀).mem_compatibleSet_startFacts
    [(true, t, n)] _ fun r' hr' => ?_
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hr'
  rcases hr' with rfl
  exact hn

end Step

/-! ### The prepared start's displacement on the released arena -/

section Obs

variable {ι κ : Type*} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]
  {Ha P : Matrix ι ι ℂ} {HR : Matrix κ κ ℂ} {f b h : ℝ → ℝ} {N : ℕ}
  (e : ι × κ ≃ Fin (N + 1))

/-- **The gated pointer's displacement while the gate is open.** Under the hypotheses of
`released_obs_idle_count` on the gate and the occupancy up to `T`, the displacement at the
prepared start is within `δ` of the swing `(ρ/R)(1 − cos R t)` up to `T`. -/
theorem released_obs_open_shift_bound (hHa : Ha.IsHermitian) (hP : P.IsHermitian)
    (hHR : HR.IsHermitian) (hf : Function.Periodic f 1) (hb : Function.Periodic b 1)
    (hh : Function.Periodic h 1) (hc : ContDiff ℝ ∞ f) (hcb : ContDiff ℝ ∞ b)
    (hch : ContDiff ℝ ∞ h) (c : ℝ) (M : Matrix (ι × κ) (ι × κ) ℂ) (Q : Matrix κ κ ℂ)
    (hQ0 : ∀ p : GenArena κ, 0 ≤ arenaObs Q p)
    (pa : GenArena ι) (r : GenArena κ)
    (a₀ : ℝ) (φ : AddCircle (1 : ℝ)) {χ : KTorus} (h0 : hh.lift χ.2 = 0) {R : ℝ}
    (hR : 0 < R) (hρ : 0 < -2 * hh.deriv_periodic.lift χ.2)
    (hM : ∀ u, arenaObs M (prodRay (arenaKick (idxCarrierU hHa hP hf φ u) pa)
        (arenaKick (idxFreeU hHR (returnClock hHa hP hf b c pa a₀ φ u)) r))
      = Real.sin (R * u) * (1 - arenaObs Q
          (arenaKick (idxFreeU hHR (returnClock hHa hP hf b c pa a₀ φ u)) r)))
    {T ε' δ : ℝ} (hT : 0 ≤ T)
    (hwε : ∀ u, 0 ≤ u → u ≤ T → arenaObs Q
      (arenaKick (idxFreeU hHR (returnClock hHa hP hf b c pa a₀ φ u)) r) ≤ ε')
    (hδ : -2 * hh.deriv_periodic.lift χ.2 * (ε' * T) ≤ δ) :
    ∀ t, 0 ≤ t → t ≤ T →
      |stepShift
        (contMDiff_add_const_smul
          (contMDiff_coupledEnergy (Matrix.reindex e e (Ha ⊗ₖ (1 : Matrix κ κ ℂ)))
            (Matrix.reindex e e (P ⊗ₖ (1 : Matrix κ κ ℂ))) hf hc)
          (contMDiff_controlObs (Matrix.reindex e e ((1 : Matrix ι ι ℂ)
            ⊗ₖ (HR - ((arenaObs HR r : ℝ) : ℂ) • (1 : Matrix κ κ ℂ)))) hb hcb) c)
        (contMDiff_sectorEnergy (contMDiff_schrodingerHamiltonian (m := ∞)
          (Matrix.reindex e e M))) hh hch
        ((idxArenaEquiv e (prodRay pa r), ((a₀ : AddCircle (1 : ℝ)), φ)), χ) t
        - -2 * hh.deriv_periodic.lift χ.2 / R * (1 - Real.cos (R * t))| ≤ δ := by
  have hwc := continuous_arenaObs_returnClock hHa hP hHR hf hcb.continuous c Q pa r a₀ φ
  have hε0 : 0 ≤ ε' := (hQ0 _).trans (hwε 0 le_rfl hT)
  intro t ht0 ht1
  rw [stepShift_released_gated e hHa hP hHR hf hb hh hc hcb hch c M Q pa r a₀ φ χ h0 hM t]
  exact (abs_gatedSineShift_sub_swing_le hwc hR.ne' hρ.le ht0
    (fun u hu0 hu1 => ⟨hQ0 _, hwε u hu0 (hu1.trans ht1)⟩)).trans
    ((mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left ht1 hε0) hρ.le).trans hδ)

/-- **The gated pointer's displacement while the gate is shut.** With the occupancy at least
`q'` on `[t_b, t_c]`, the displacement at the prepared start changes by at most
`ρ (1 − q')(t_c − t_b)` between flow times of `[t_b, t_c]`. -/
theorem released_obs_closed_shift_bound (hHa : Ha.IsHermitian) (hP : P.IsHermitian)
    (hHR : HR.IsHermitian) (hf : Function.Periodic f 1) (hb : Function.Periodic b 1)
    (hh : Function.Periodic h 1) (hc : ContDiff ℝ ∞ f) (hcb : ContDiff ℝ ∞ b)
    (hch : ContDiff ℝ ∞ h) (c : ℝ) (M : Matrix (ι × κ) (ι × κ) ℂ) (Q : Matrix κ κ ℂ)
    (hQ1 : ∀ p : GenArena κ, arenaObs Q p ≤ 1)
    (pa : GenArena ι) (r : GenArena κ)
    (a₀ : ℝ) (φ : AddCircle (1 : ℝ)) {χ : KTorus} (h0 : hh.lift χ.2 = 0) {R : ℝ}
    (hρ : 0 < -2 * hh.deriv_periodic.lift χ.2)
    (hM : ∀ u, arenaObs M (prodRay (arenaKick (idxCarrierU hHa hP hf φ u) pa)
        (arenaKick (idxFreeU hHR (returnClock hHa hP hf b c pa a₀ φ u)) r))
      = Real.sin (R * u) * (1 - arenaObs Q
          (arenaKick (idxFreeU hHR (returnClock hHa hP hf b c pa a₀ φ u)) r)))
    {tb tc q' : ℝ} (hbt : tb ≤ tc)
    (hwq : ∀ u, tb ≤ u → u ≤ tc → q' ≤ arenaObs Q
      (arenaKick (idxFreeU hHR (returnClock hHa hP hf b c pa a₀ φ u)) r)) :
    ∀ s t, tb ≤ s → s ≤ t → t ≤ tc →
      |stepShift
        (contMDiff_add_const_smul
          (contMDiff_coupledEnergy (Matrix.reindex e e (Ha ⊗ₖ (1 : Matrix κ κ ℂ)))
            (Matrix.reindex e e (P ⊗ₖ (1 : Matrix κ κ ℂ))) hf hc)
          (contMDiff_controlObs (Matrix.reindex e e ((1 : Matrix ι ι ℂ)
            ⊗ₖ (HR - ((arenaObs HR r : ℝ) : ℂ) • (1 : Matrix κ κ ℂ)))) hb hcb) c)
        (contMDiff_sectorEnergy (contMDiff_schrodingerHamiltonian (m := ∞)
          (Matrix.reindex e e M))) hh hch
        ((idxArenaEquiv e (prodRay pa r), ((a₀ : AddCircle (1 : ℝ)), φ)), χ) t
        - stepShift
        (contMDiff_add_const_smul
          (contMDiff_coupledEnergy (Matrix.reindex e e (Ha ⊗ₖ (1 : Matrix κ κ ℂ)))
            (Matrix.reindex e e (P ⊗ₖ (1 : Matrix κ κ ℂ))) hf hc)
          (contMDiff_controlObs (Matrix.reindex e e ((1 : Matrix ι ι ℂ)
            ⊗ₖ (HR - ((arenaObs HR r : ℝ) : ℂ) • (1 : Matrix κ κ ℂ)))) hb hcb) c)
        (contMDiff_sectorEnergy (contMDiff_schrodingerHamiltonian (m := ∞)
          (Matrix.reindex e e M))) hh hch
        ((idxArenaEquiv e (prodRay pa r), ((a₀ : AddCircle (1 : ℝ)), φ)), χ) s|
        ≤ -2 * hh.deriv_periodic.lift χ.2 * ((1 - q') * (tc - tb)) := by
  have hwc := continuous_arenaObs_returnClock hHa hP hHR hf hcb.continuous c Q pa r a₀ φ
  have hq0 : 0 ≤ 1 - q' := sub_nonneg.2 ((hwq tb le_rfl hbt).trans (hQ1 _))
  intro s t hs hst ht
  rw [stepShift_released_gated e hHa hP hHR hf hb hh hc hcb hch c M Q pa r a₀ φ χ h0 hM t,
    stepShift_released_gated e hHa hP hHR hf hb hh hc hcb hch c M Q pa r a₀ φ χ h0 hM s]
  exact (abs_gatedSineShift_sub_le hwc hρ.le hst (C := 1 - q')
    (fun u hu1 hu2 => by
      rw [abs_le]
      constructor <;> linarith [hwq u (hs.trans hu1) (hu2.trans ht),
        hQ1 (arenaKick (idxFreeU hHR (returnClock hHa hP hf b c pa a₀ φ u)) r)])).trans
    (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (by linarith) hq0) hρ.le)

omit [DecidableEq ι] [DecidableEq κ] in
/-- The added pointer's observable is at most `2` in size when the gate's reading is at most
`1` at every ray. -/
theorem abs_releasedObs_le_two {M : Matrix (ι × κ) (ι × κ) ℂ}
    (hMb : ∀ p : GenArena (ι × κ), |arenaObs M p| ≤ 1) (s : KSigma (N + 1)) :
    |sectorEnergy (schrodingerHamiltonian (Matrix.reindex e e M)) s| ≤ 2 := by
  obtain ⟨q, hq⟩ := (idxArenaEquiv e).surjective s.1
  show |schrodingerHamiltonian (Matrix.reindex e e M) s.1| ≤ 2
  rw [← hq, schrodingerHamiltonian_reindex, abs_mul]
  have h2 : |(-2 : ℝ)| = 2 := by norm_num
  rw [h2]
  linarith [hMb q]

end Obs

/-! ### The gate's reading is at most `1` at every ray -/

section Norm

/-- A matrix with `Uᴴ U = 1` has operator norm at most `1`. -/
theorem l2_opNorm_le_one_of_conjTranspose_mul_self {n : Type*} [Fintype n] [DecidableEq n]
    {U : Matrix n n ℂ} (hU : Uᴴ * U = 1) : ‖U‖ ≤ 1 := by
  have h1 : ‖(1 : Matrix n n ℂ)‖ ≤ 1 := by
    rw [← Matrix.diagonal_one]
    exact Matrix.l2_opNorm_diagonal_le _ zero_le_one fun i => by simp
  have h : ‖U‖ * ‖U‖ = ‖(1 : Matrix n n ℂ)‖ := by
    rw [← CStarRing.norm_star_mul_self]
    exact congrArg norm hU
  nlinarith [norm_nonneg U]

/-- The reading of an operator is at most its operator norm, at every ray. -/
theorem abs_arenaObs_le_norm {n : Type*} [Fintype n] [DecidableEq n] [Nonempty n]
    (A : Matrix n n ℂ) (p : GenArena n) : |arenaObs A p| ≤ ‖A‖ := by
  have h := arenaObs_sub_le A 0 p
  rwa [arenaObs_zero', sub_zero, sub_zero] at h

theorem tickClockY_conjTranspose_mul_self : tickClockYᴴ * tickClockY = 1 := by
  rw [tickClockY_isHermitian.eq]
  ext i j
  fin_cases i <;> fin_cases j <;> simp [tickClockY, Matrix.mul_apply, Fin.sum_univ_two]

variable {ι S κ : Type*} [Fintype ι] [DecidableEq ι] [Fintype S] [DecidableEq S]
  [Fintype κ] [DecidableEq κ]

/-- ★ **The coincidence gate reads at most `1` at every ray**, entangled or not. -/
theorem abs_arenaObs_placedGate_le_one [Nonempty ι] [Nonempty S] [Nonempty κ] (β : κ → S)
    (rel : S → S → Prop) [DecidableRel rel] (p : GenArena ((ι × (S × Fin 2)) × κ)) :
    |arenaObs (placedGate ι β rel) p| ≤ 1 := by
  refine (abs_arenaObs_le_norm _ p).trans ?_
  have hD : ‖coincProj (fun x : ι × (S × Fin 2) => x.2.1) β rel‖ ≤ 1 :=
    Matrix.l2_opNorm_diagonal_le _ zero_le_one fun i => by
      split_ifs <;> simp
  have hU : ‖((1 : Matrix ι ι ℂ) ⊗ₖ ((1 : Matrix S S ℂ) ⊗ₖ tickClockY))
      ⊗ₖ (1 : Matrix κ κ ℂ)‖ ≤ 1 := by
    refine l2_opNorm_le_one_of_conjTranspose_mul_self ?_
    rw [Matrix.conjTranspose_kronecker, Matrix.conjTranspose_kronecker,
      Matrix.conjTranspose_kronecker, Matrix.conjTranspose_one, Matrix.conjTranspose_one,
      Matrix.conjTranspose_one, ← Matrix.mul_kronecker_mul, ← Matrix.mul_kronecker_mul,
      ← Matrix.mul_kronecker_mul, tickClockY_conjTranspose_mul_self, one_mul, one_mul,
      one_mul, Matrix.one_kronecker_one, Matrix.one_kronecker_one, Matrix.one_kronecker_one]
  rw [placedGate, gateOpL]
  refine (Matrix.l2_opNorm_mul _ _).trans ?_
  calc _ ≤ (1 : ℝ) * 1 := mul_le_mul hD hU (norm_nonneg _) zero_le_one
    _ = 1 := one_mul 1

end Norm

/-! ### The instance: the placed clock's reading on an open set of starts -/

section Instance

variable {N : ℕ}

/-- The shut gate's drift over the reading window, with a margin: at most `1/20`. -/
theorem releasedReadingOpen_closed {a b κ : ℝ} (ha : 0 < a) (hb : 0 < b) (hκ : 2 ≤ κ)
    (h : 7 * (a + b) ≤ 3 * κ * b) :
    κ / (1000 * (a + b)) * ((1 - (1 - 1 / (100 * κ)))
        * (1250 * a * (Real.pi / 2 - 1 / κ) + 1250 * b * (3 * Real.pi / 2 - 1 / κ)
          - 1250 * (a + b) * (Real.pi / 2 + 2 / κ))) ≤ 1 / 20 := by
  have hk0 : 0 < κ := by linarith
  have hS : 0 < a + b := by linarith
  have hπ2 := Real.pi_lt_d2
  have hy0 : 0 ≤ 1 / (100 * κ) := by positivity
  have hρ0 : 0 ≤ κ / (1000 * (a + b)) := by positivity
  obtain ⟨-, -, V3, -⟩ := releasedReading_times ha hb hκ h
  have e3 : κ / (1000 * (a + b)) * (1 / (100 * κ) * (1250 * (a + b) * Real.pi))
      = Real.pi / 80 := by
    field_simp
    ring
  rw [sub_sub_cancel]
  refine (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left V3 hy0) hρ0).trans ?_
  rw [e3]
  linarith

/-- **The tick readout of UD-289**, with the event pointer coupled to `P ⊗ 1`: the arena of
`released_placedClock_reading_instance` for `P` the far half of the event ring, and of its
control for `P = 0`. -/
def placedClockReadout {J K : ℕ} (m k : ℕ) {n : ℕ} (hn : 0 < n)
    (hK : 640000 * n ^ 3 ≤ K + 1) (P : Matrix (ZMod (J + 1) × Fin 2) (ZMod (J + 1) × Fin 2) ℂ)
    (e : ((ZMod (J + 1) × Fin 2) × (ZMod (K + 1) × Fin 2)) × (ZMod (K + 1) × Fin 2)
      ≃ Fin (N + 1))
    (p₀ : CPN (N + 1)) :=
  releasedObsReadout e
    (diracHam (L := J + 1) (fineHop m (J + 1)) 3
          ⊗ₖ (1 : Matrix (ZMod (K + 1) × Fin 2) (ZMod (K + 1) × Fin 2) ℂ)
        + (1 : Matrix (ZMod (J + 1) × Fin 2) (ZMod (J + 1) × Fin 2) ℂ)
          ⊗ₖ placedClockH (ZMod (K + 1)) ((k : ℝ) / (250 * ((m : ℝ) ^ 2 + (n : ℝ) ^ 2))))
    (P ⊗ₖ (1 : Matrix (ZMod (K + 1) × Fin 2) (ZMod (K + 1) × Fin 2) ℂ))
    (diracHam (L := K + 1) (fineHop n (K + 1)) 3)
    (scaledTrainF_periodic (1 / (15000 * ((m : ℝ) ^ 2 + (n : ℝ) ^ 2))))
    (gateWindow_periodic (1 / 6) ((m : ℝ) ^ 2 / (375 * (k : ℝ) * ((m : ℝ) ^ 2 + (n : ℝ) ^ 2)))
      ((m : ℝ) ^ 2 / (7 * (k : ℝ) * ((m : ℝ) ^ 2 + (n : ℝ) ^ 2))) (4 / 5))
    (scaledTrainF_periodic ((k : ℝ) / (2000 * ((m : ℝ) ^ 2 + (n : ℝ) ^ 2))))
    (contDiff_scaledTrainF (1 / (15000 * ((m : ℝ) ^ 2 + (n : ℝ) ^ 2))))
    (contDiff_gateWindow (1 / 6) ((m : ℝ) ^ 2 / (375 * (k : ℝ) * ((m : ℝ) ^ 2 + (n : ℝ) ^ 2)))
      ((m : ℝ) ^ 2 / (7 * (k : ℝ) * ((m : ℝ) ^ 2 + (n : ℝ) ^ 2))) (4 / 5))
    (contDiff_scaledTrainF ((k : ℝ) / (2000 * ((m : ℝ) ^ 2 + (n : ℝ) ^ 2)))) 1
    (placedGate (ZMod (J + 1) × Fin 2)
      (Prod.fst : ZMod (K + 1) × Fin 2 → ZMod (K + 1)) (farFromClock (K + 1)))
    (chainRay (finePacket (L := K + 1) n 0) (finePacket_ne_zero hn hK)) p₀

/-- **The prepared start of UD-289**: the event packet at `θ`, the clock on the site `H`,
the return packet, the event pointer at `1/6` and the clock's pointer at `1/12`, both
fibres `0`. -/
def placedClockStart {J K : ℕ} (H : ℕ) {m n : ℕ} (hm : 0 < m)
    (hJ : 640000 * m ^ 3 ≤ J + 1) (θ : ℝ) (hn : 0 < n) (hK : 640000 * n ^ 3 ≤ K + 1)
    (e : ((ZMod (J + 1) × Fin 2) × (ZMod (K + 1) × Fin 2)) × (ZMod (K + 1) × Fin 2)
      ≃ Fin (N + 1)) :
    KSigma (N + 1) × KTorus :=
  ((idxArenaEquiv e (prodRay
      (prodRay (chainRay (finePacket (L := J + 1) m θ) (finePacket_ne_zero_at hm hJ θ))
      (placedClockRay ((H : ℕ) : ZMod (K + 1))))
      (chainRay (finePacket (L := K + 1) n 0) (finePacket_ne_zero hn hK))),
    ((((1 / 6 : ℝ) : ℝ) : AddCircle (1 : ℝ)), (0 : AddCircle (1 : ℝ)))),
    ((((1 / 12 : ℝ) : ℝ) : AddCircle (1 : ℝ)), (0 : AddCircle (1 : ℝ))))

set_option synthInstance.maxSize 1024 in
/-- ★★★ **The placed clock's reading on an open set of starts.** For the readout and every
start `θ` of UD-289: there is an open set of starts of the whole arena, containing the
prepared start, such that from each of its starts, at every flow time `t` of the reading
window, there is a number `c` for which "the clock's pointer has counted `c` at `t`" is a
recorded fact of the run, and `|2π c − R (625π (m² + n²) − θ)| ≤ 32π`,
`R = k/(250 (m² + n²))`. -/
theorem released_placedClock_reading_open_starts {J K H m n k : ℕ}
    (hH : K + 1 = 2 * H) (hk : 2 ≤ k) (hm : 0 < m)
    (hn : 0 < n) (hmk : 100 * k ^ 3 ≤ m) (hnk : 100 * k ^ 3 ≤ n)
    (hmn : 7 * (m ^ 2 + n ^ 2) ≤ 3 * k * n ^ 2) (hJ : 640000 * m ^ 3 ≤ J + 1)
    (hK : 640000 * n ^ 3 ≤ K + 1) {θ : ℝ} (hθ0 : 0 ≤ θ)
    (hθ1 : θ ≤ 1250 * (m : ℝ) ^ 2 * (Real.pi / 2 - 1 / (k : ℝ)))
    (e : ((ZMod (J + 1) × Fin 2) × (ZMod (K + 1) × Fin 2)) × (ZMod (K + 1) × Fin 2)
      ≃ Fin (N + 1))
    (p₀ : CPN (N + 1)) :
    ∃ U : Set (KSigma (N + 1) × KTorus), IsOpen U
      ∧ placedClockStart H hm hJ θ hn hK e ∈ U
      ∧ ∀ x ∈ U, ∀ t, (1250 * ((m : ℝ) ^ 2 + (n : ℝ) ^ 2) * (Real.pi / 2 + 2 / (k : ℝ)) - θ) ≤ t →
      t ≤ (1250 * (m : ℝ) ^ 2 * (Real.pi / 2 - 1 / (k : ℝ))
        + 1250 * (n : ℝ) ^ 2 * (3 * Real.pi / 2 - 1 / (k : ℝ)) - θ) →
      ∃ c : ℕ, x ∈ compatibleSet (placedClockReadout m k hn hK
          (regionProj (farHalf (J + 1))) e p₀).semantics
            [TickReadout.startFact true t c]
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
  have hx₀ : placedClockStart H hm hJ θ hn hK e ∈ stepReadingStarts hHs hGs
      (scaledTrainF_periodic ((k : ℝ) / (2000 * ((m : ℝ) ^ 2 + (n : ℝ) ^ 2))))
      (contDiff_scaledTrainF ((k : ℝ) / (2000 * ((m : ℝ) ^ 2 + (n : ℝ) ^ 2))))
      (placedClockStart H hm hJ θ hn hK e)
      (1250 * (m : ℝ) ^ 2 * (Real.pi / 2 - 1 / (k : ℝ))
        + 1250 * (n : ℝ) ^ 2 * (3 * Real.pi / 2 - 1 / (k : ℝ)) - θ) (1 / 200)
      (101 / 100 * ((k : ℝ) / (1000 * ((m : ℝ) ^ 2 + (n : ℝ) ^ 2)))) (1 / 12) (1 / 200) := by
    refine ⟨mem_stepTubeStarts_self _ _ _ _ _ _ (by norm_num), ?_,
      ⟨1 / 12, ⟨by norm_num, by norm_num⟩, rfl⟩⟩
    show 2 * |(scaledTrainF_periodic
      ((k : ℝ) / (2000 * ((m : ℝ) ^ 2 + (n : ℝ) ^ 2)))).deriv_periodic.lift
      (0 : AddCircle (1 : ℝ))| < _
    rw [hl, abs_neg, abs_of_pos (by positivity)]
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
  refine ⟨_, isOpen_stepReadingStarts hHs hGs _ _ _ _ _ _ _ _, hx₀, fun x hx => ?_⟩
  obtain ⟨r0, r1⟩ := rep_of_mem_arc (by norm_num) (by norm_num) hx.2.2
  have hcount := step_gated_count_of_tube hHs hGs _ _ p₀ hGb hR
    (by dsimp only; rw [hρe]; positivity) (by norm_num : (0 : ℝ) ≤ 1 / 50)
    (by norm_num : (0 : ℝ) ≤ 1 / 200) hta hab hbt hopen hclosed' hx.1 hx.2.1.le
    (by linarith) (by linarith)
    (by dsimp only; rw [hρe, n2]; linarith)
    (by dsimp only; rw [hρe, n2]; linarith) (by norm_num)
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
/-- ★★★ **The placed clock's reading on a set of starts of positive measure.** For the
readout and every start `θ` of UD-289, the set of starts of the whole arena from which, at
every flow time of the reading window, the pointer's count `c` is a recorded fact with
`|2π c − R (625π (m² + n²) − θ)| ≤ 32π` has positive measure for `μ_FS ⊗ vol ⊗ vol`. -/
theorem released_placedClock_reading_measure_pos {J K H m n k : ℕ}
    (hH : K + 1 = 2 * H) (hk : 2 ≤ k) (hm : 0 < m)
    (hn : 0 < n) (hmk : 100 * k ^ 3 ≤ m) (hnk : 100 * k ^ 3 ≤ n)
    (hmn : 7 * (m ^ 2 + n ^ 2) ≤ 3 * k * n ^ 2) (hJ : 640000 * m ^ 3 ≤ J + 1)
    (hK : 640000 * n ^ 3 ≤ K + 1) {θ : ℝ} (hθ0 : 0 ≤ θ)
    (hθ1 : θ ≤ 1250 * (m : ℝ) ^ 2 * (Real.pi / 2 - 1 / (k : ℝ)))
    (e : ((ZMod (J + 1) × Fin 2) × (ZMod (K + 1) × Fin 2)) × (ZMod (K + 1) × Fin 2)
      ≃ Fin (N + 1))
    (p₀ : CPN (N + 1)) :
    0 < ((kMuL p₀).prod (volume : Measure KTorus))
      {x : KSigma (N + 1) × KTorus |
        ∀ t, (1250 * ((m : ℝ) ^ 2 + (n : ℝ) ^ 2) * (Real.pi / 2 + 2 / (k : ℝ)) - θ) ≤ t →
      t ≤ (1250 * (m : ℝ) ^ 2 * (Real.pi / 2 - 1 / (k : ℝ))
        + 1250 * (n : ℝ) ^ 2 * (3 * Real.pi / 2 - 1 / (k : ℝ)) - θ) →
      ∃ c : ℕ, x ∈ compatibleSet (placedClockReadout m k hn hK
          (regionProj (farHalf (J + 1))) e p₀).semantics
            [TickReadout.startFact true t c]
        ∧ |(c : ℝ) * (2 * Real.pi)
            - ((k : ℝ) / (250 * ((m : ℝ) ^ 2 + (n : ℝ) ^ 2)))
              * (625 * Real.pi * ((m : ℝ) ^ 2 + (n : ℝ) ^ 2) - θ)|
          ≤ 32 * Real.pi} := by
  obtain ⟨U, hU, hx, hsub⟩ :=
    released_placedClock_reading_open_starts hH hk hm hn hmk hnk hmn hJ hK hθ0 hθ1 e p₀
  have := isOpenPosMeasure_stepMeasure p₀
  exact (hU.measure_pos _ ⟨_, hx⟩).trans_le (measure_mono fun x hx' => hsub x hx')

set_option synthInstance.maxSize 1024 in
/-- ★★★ **The control on an open set of starts.** With the event pointer coupled to nothing
(`P = 0`): there is an open set of starts of the whole arena, containing the prepared
start, such that from each of its starts, at every flow time `t` up to the end of the
reading window, there is a number `c` for which "the clock's pointer has counted `c` at `t`"
is a recorded fact of the run, and `|2π c − R t| ≤ 2π`. -/
theorem released_placedClock_reading_idle_open_starts {J K H m n k : ℕ}
    (hH : K + 1 = 2 * H) (hk : 2 ≤ k) (hm : 0 < m)
    (hn : 0 < n) (hnk : 100 * k ^ 3 ≤ n)
    (hmn : 7 * (m ^ 2 + n ^ 2) ≤ 3 * k * n ^ 2) (hJ : 640000 * m ^ 3 ≤ J + 1)
    (hK : 640000 * n ^ 3 ≤ K + 1) {θ : ℝ} (hθ0 : 0 ≤ θ)
    (hθ1 : θ ≤ 1250 * (m : ℝ) ^ 2 * (Real.pi / 2 - 1 / (k : ℝ)))
    (e : ((ZMod (J + 1) × Fin 2) × (ZMod (K + 1) × Fin 2)) × (ZMod (K + 1) × Fin 2)
      ≃ Fin (N + 1))
    (p₀ : CPN (N + 1)) :
    ∃ U : Set (KSigma (N + 1) × KTorus), IsOpen U
      ∧ placedClockStart H hm hJ θ hn hK e ∈ U
      ∧ ∀ x ∈ U, ∀ t, 0 ≤ t →
      t ≤ (1250 * (m : ℝ) ^ 2 * (Real.pi / 2 - 1 / (k : ℝ))
        + 1250 * (n : ℝ) ^ 2 * (3 * Real.pi / 2 - 1 / (k : ℝ)) - θ) →
      ∃ c : ℕ, x ∈ compatibleSet (placedClockReadout m k hn hK
          (0 : Matrix (ZMod (J + 1) × Fin 2) (ZMod (J + 1) × Fin 2) ℂ) e p₀).semantics
            [TickReadout.startFact true t c]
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
  have hx₀ : placedClockStart H hm hJ θ hn hK e ∈ stepReadingStarts hHs hGs
      (scaledTrainF_periodic ((k : ℝ) / (2000 * ((m : ℝ) ^ 2 + (n : ℝ) ^ 2))))
      (contDiff_scaledTrainF ((k : ℝ) / (2000 * ((m : ℝ) ^ 2 + (n : ℝ) ^ 2))))
      (placedClockStart H hm hJ θ hn hK e)
      (1250 * (m : ℝ) ^ 2 * (Real.pi / 2 - 1 / (k : ℝ))
        + 1250 * (n : ℝ) ^ 2 * (3 * Real.pi / 2 - 1 / (k : ℝ)) - θ) (1 / 200)
      (101 / 100 * ((k : ℝ) / (1000 * ((m : ℝ) ^ 2 + (n : ℝ) ^ 2)))) (1 / 12) (1 / 200) := by
    refine ⟨mem_stepTubeStarts_self _ _ _ _ _ _ (by norm_num), ?_,
      ⟨1 / 12, ⟨by norm_num, by norm_num⟩, rfl⟩⟩
    show 2 * |(scaledTrainF_periodic
      ((k : ℝ) / (2000 * ((m : ℝ) ^ 2 + (n : ℝ) ^ 2)))).deriv_periodic.lift
      (0 : AddCircle (1 : ℝ))| < _
    rw [hl, abs_neg, abs_of_pos (by positivity)]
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
  refine ⟨_, isOpen_stepReadingStarts hHs hGs _ _ _ _ _ _ _ _, hx₀, fun x hx => ?_⟩
  obtain ⟨r0, r1⟩ := rep_of_mem_arc (by norm_num) (by norm_num) hx.2.2
  exact step_swing_count_of_tube hHs hGs _ _ p₀ hR
    (by dsimp only; rw [hρe]; positivity) (by norm_num : (0 : ℝ) ≤ 3 / 50)
    (by norm_num : (0 : ℝ) ≤ 1 / 200) hopen hx.1
    (by linarith) (by linarith)
    (by dsimp only; rw [hρe, n2]; linarith)
    (by dsimp only; rw [hρe, n2]; linarith)

set_option synthInstance.maxSize 1024 in
/-- ★★★ **The control on a set of starts of positive measure.** -/
theorem released_placedClock_reading_idle_measure_pos {J K H m n k : ℕ}
    (hH : K + 1 = 2 * H) (hk : 2 ≤ k) (hm : 0 < m)
    (hn : 0 < n) (hnk : 100 * k ^ 3 ≤ n)
    (hmn : 7 * (m ^ 2 + n ^ 2) ≤ 3 * k * n ^ 2) (hJ : 640000 * m ^ 3 ≤ J + 1)
    (hK : 640000 * n ^ 3 ≤ K + 1) {θ : ℝ} (hθ0 : 0 ≤ θ)
    (hθ1 : θ ≤ 1250 * (m : ℝ) ^ 2 * (Real.pi / 2 - 1 / (k : ℝ)))
    (e : ((ZMod (J + 1) × Fin 2) × (ZMod (K + 1) × Fin 2)) × (ZMod (K + 1) × Fin 2)
      ≃ Fin (N + 1))
    (p₀ : CPN (N + 1)) :
    0 < ((kMuL p₀).prod (volume : Measure KTorus))
      {x : KSigma (N + 1) × KTorus |
        ∀ t, 0 ≤ t →
      t ≤ (1250 * (m : ℝ) ^ 2 * (Real.pi / 2 - 1 / (k : ℝ))
        + 1250 * (n : ℝ) ^ 2 * (3 * Real.pi / 2 - 1 / (k : ℝ)) - θ) →
      ∃ c : ℕ, x ∈ compatibleSet (placedClockReadout m k hn hK
          (0 : Matrix (ZMod (J + 1) × Fin 2) (ZMod (J + 1) × Fin 2) ℂ) e p₀).semantics
            [TickReadout.startFact true t c]
        ∧ |(c : ℝ) * (2 * Real.pi)
            - ((k : ℝ) / (250 * ((m : ℝ) ^ 2 + (n : ℝ) ^ 2))) * t|
          ≤ 2 * Real.pi} := by
  obtain ⟨U, hU, hx, hsub⟩ :=
    released_placedClock_reading_idle_open_starts hH hk hm hn hnk hmn hJ hK hθ0 hθ1 e p₀
  have := isOpenPosMeasure_stepMeasure p₀
  exact (hU.measure_pos _ ⟨_, hx⟩).trans_le (measure_mono fun x hx' => hsub x hx')

end Instance

end CSD.RecordLayer

end
