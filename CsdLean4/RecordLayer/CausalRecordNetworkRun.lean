/-
Copyright (c) 2026 Zayn Blore. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zayn Blore
-/
module

public import CsdLean4.RecordLayer.CausalRecordNetwork
public import CsdLean4.RecordLayer.HamiltonianBinaryMeasurement
public import CsdLean4.RecordLayer.ArcWindow
public import CsdLean4.RecordLayer.StarCarrier
public import CsdLean4.Mathlib.Analysis.Matrix.DysonVertex
public import CsdLean4.Mathlib.LinearAlgebra.Projectivization.UnitaryTransitive

/-!
# The network in one run: a source record, a released carrier, two detectors, a joint record

**Category:** 7-SigmaLayer (the record layer). BACKLOG #447, RS7 ("Causally generated event
networks"): the instance for tasks 1 to 8 and 11, and the acceptance criterion. Assumptions
UA-20 and UA-22 (c); no new assumption.

`RecordLayer/CausalRecordNetwork.lean` proves, for any network of its form, what is held by
what. It does not say that any pointer displays. Here is one network with explicit numbers,
its full run, and three controls that differ from it only in the preparation of the carrier.

**The carrier** has seven levels: two for a channel towards detector `B`, two for a channel
towards detector `C`, two idle levels, one "absent" level. The release generator `netC` is
`±1` on the two levels of each channel and `0` elsewhere. A channel is loaded when its two
levels have equal amplitudes; then the release turns the channel's state towards the state
that its detector reads, with weight `sin²` of the released clock. The source observable
`netB` reads a present carrier (`1/4` on the six levels, `0` on the absent one).

**The pointers** all start at the moving angle `1/12` with the conserved angle `0`, where the
ramp profile vanishes with slope `1`. The release window `runB` is `1` within `9/160` of the
angle `7/12` and `0` beyond `1/16`; its strength is `20π/19`; the detectors' window `runW` is
`1` within `1/6` of `7/12` and `0` beyond `1/4`.

**The run from both channels loaded** (`fullStart`). `A` advances at `1/4`. The release window
is open for flow times in `(7/4, 9/4)`; after it the carrier's clock is within `π/38` of a
quarter turn (`runK_sin_sq`), so each detector's rate is between `33/100` and `1/3`. `B` and
`C` enter the window `runW` together, and `D` is driven while both are in it.

* `netC`, `netB`, `netGB`, `netGC`, `netVec`, ★★ `netGB_released`, ★★ `netGC_released`,
  `netGB_start`, `netGC_start`, `netC_start`, `netB_start` — the carrier and its readings;
* `runB`, `runW`, `runI`, `runK`, ★ `runK_sin_sq`, `runRate`, `runS`, `runS_le`, `runS_ge`,
  `runJ`, `runDD`, `runDD_late` — the timeline as real functions, with its bounds;
* `runNet`, `netTheta`, `netRun`, `netRun_mem_starts`, `run_flow`, `loaded_pointers` — the
  network and the flow from the prepared starts, in terms of those functions;
* `fullStart`, `onlyBStart`, `onlyCStart`, `absentStart`;
* ★★★ `fullStart_facts` — **the full run**: at the flow time `1` no pointer has counted; at
  `7/4` pointer `A` has counted `1` and `B`, `C`, `D` have counted `0`; at `18/5` each of the
  four has counted `1`;
* ★★★ `absentStart_facts` — **`A` removed** (the carrier prepared absent, the energy and the
  pointers unchanged): no pointer has counted, at any flow time;
* ★★★ `onlyBStart_facts`, ★★★ `onlyCStart_facts` — **one channel loaded**: `A` and that
  channel's detector have counted `1` at `18/5`; the other detector and `D` have counted `0`;
* ★★★ `fullStart_between` — **a flow time in `[5/2, 18/5]` at which `B` and `C` have counted
  `1` and `D` has counted `0`**;
* ★★★ `fullStart_firstDisplay_gaps` — **the gaps**: `A` first displays by `5/4`, `B` not before
  `5/2`, and `D` not before a quarter of a unit after `B`;
* ★★★ `causal_network_dependence` — **on all the starts of `runNet.starts`, by the flow time
  `18/5`: `B` depends on `A`, `C` depends on `A`, `D` depends on `B`, on `C` and on `A`; `B`
  and `C` are unrelated; no chain of feeds returns to its first pointer; each of the four
  links is a feed.**

## How this meets the acceptance criterion

`B` and `C` can be scheduled independently by the preparation of the carrier: each of the four
combinations occurs (`Unrelated`). `D` cannot: from every start of `runNet.starts`, that is
for every carrier with nothing at the detectors and every start of pointer `A`, `D` displays
only strictly after `B` and after `C`, and each of those only strictly after `A`
(`RecordNet.network_order`). The chain of task 4 is `A → B → D`; the branch of task 5 is
`A → B`, `A → C` and the joint `D`.

## Exact scope

* **On the fibres where the four profiles vanish**, a set of starts of volume zero. The counts
  from open sets of starts of non-zero volume are in `RecordLayer/CausalRecordNetworkOpen.lean`.
* **The carrier has levels, not places.** There is no distance and no transit time; "released"
  and "arrives" are as in `RecordLayer/CausalRecordNetwork.lean`. A carrier on a square of four
  places is in `RecordLayer/CausalRecordNetworkPlaces.lean`.
* **`D` is started by the two records; no second carrier is released here.** The record at `B`
  starts an apparatus interaction (with `C`'s), one of the two alternatives of task 4. The other,
  a record that releases a second carrier, is `RecordLayer/RecordReleaseChain.lean`.
* **The counts are stated at the flow times `1`, `7/4` and `18/5`**, and at one further time,
  not given as a number, at which `B` and `C` have counted and `D` has not (`fullStart_between`).
* **The dependences are relative to `runNet.starts`** and to the time `18/5`.
* **The numbers are supplied:** the windows, the strength `20π/19`, the observables' scales.

References: `specs/BACKLOG.md` #447 (RS7), #437; `specs/unified-record-spacetime-plan.md`
(UA-20, UA-22, UO-26, UO-27, UD-393); `RecordLayer/CausalRecordNetwork.lean`
(`RecordNet.flow_start`, `RecordNet.heldBy_A_B`, `RecordNet.network_order`);
`RecordLayer/RecordEventDependence.lean` (`TickReadout.DependsOn`, `TickReadout.Unrelated`);
`RecordLayer/RecordCausalOrder.lean` (`TickReadout.Feeds`);
`RecordLayer/StarCarrier.lean` (`pointer_count_zero_of_le`, `pointer_count_one_of_mem`);
`RecordLayer/ArcWindow.lean` (`arcWindow`); `RecordLayer/HamiltonianBinaryMeasurement.lean`
(`rampF`); `specs/future-work.md`.
-/

@[expose] public section

noncomputable section

open CSD.SigmaLayer CSD.LF4 Projectivization MeasureTheory Set Matrix.UnitaryGroup
open scoped Manifold ContDiff Matrix LinearAlgebra.Projectivization Topology

namespace CSD.RecordLayer

/-! ### The carrier of seven levels -/

/-- The levels' release frequencies: `±1` on the two channels, `0` on the idle and absent
levels. -/
def netD : Fin 7 → ℂ := ![1, -1, 1, -1, 0, 0, 0]

/-- **The release generator.** -/
def netC : Matrix (Fin 7) (Fin 7) ℂ := Matrix.diagonal netD

/-- **The source observable**: `−1/8` on the six levels of a present carrier. -/
def netB : Matrix (Fin 7) (Fin 7) ℂ :=
  Matrix.diagonal ![-(1 / 8), -(1 / 8), -(1 / 8), -(1 / 8), -(1 / 8), -(1 / 8), 0]

/-- **The observable of detector `B`**: `−1/3` times the projector on the arrived state of the
first channel. -/
def netGB : Matrix (Fin 7) (Fin 7) ℂ :=
  Matrix.of fun i j => if i.val < 2 ∧ j.val < 2 then (if i = j then -(1 / 6) else 1 / 6) else 0

/-- **The observable of detector `C`**: the same on the second channel. -/
def netGC : Matrix (Fin 7) (Fin 7) ℂ :=
  Matrix.of fun i j => if 2 ≤ i.val ∧ i.val < 4 ∧ 2 ≤ j.val ∧ j.val < 4 then
    (if i = j then -(1 / 6) else 1 / 6) else 0

theorem netC_isHermitian : netC.IsHermitian := by
  rw [netC, Matrix.isHermitian_diagonal_iff]
  intro i
  fin_cases i <;> simp [netD, isSelfAdjoint_iff]

theorem netB_isHermitian : netB.IsHermitian := by
  rw [netB, Matrix.isHermitian_diagonal_iff]
  intro i
  fin_cases i <;> simp [isSelfAdjoint_iff]

theorem netC_mul_netB : netC * netB = netB * netC := by
  rw [netC, netB, Matrix.diagonal_mul_diagonal, Matrix.diagonal_mul_diagonal]
  exact congrArg Matrix.diagonal (funext fun i => mul_comm _ _)

/-- The release's unitary is diagonal. -/
theorem netU_val (κ : ℝ) :
    (Matrix.schrodingerUnitary netC_isHermitian κ : Matrix (Fin 7) (Fin 7) ℂ)
      = Matrix.diagonal fun j => Complex.exp (κ * (-Complex.I * netD j)) := by
  rw [schrodingerUnitary_val, netC, ← Matrix.diagonal_smul, Matrix.exp_smul_diagonal]
  rfl

/-- **The carrier's vector**: amplitude `α` on the first channel, `β` on the second, `γ` on the
idle pair, `δ` on the absent level. -/
def netVec (α β γ δ : ℝ) : EuclideanSpace ℂ (Fin 7) := !₂[(α : ℂ), α, β, β, γ, γ, δ]

theorem norm_netVec_sq (α β γ δ : ℝ) :
    ‖netVec α β γ δ‖ ^ 2 = 2 * α ^ 2 + 2 * β ^ 2 + 2 * γ ^ 2 + δ ^ 2 := by
  rw [EuclideanSpace.norm_sq_eq]
  simp [netVec, Fin.sum_univ_seven]
  ring

/-- ★★ **The reading of detector `B` on the released carrier**: `(4/3) α² sin²κ / ‖v‖²`. -/
theorem netGB_released (α β γ δ : ℝ) (hv : netVec α β γ δ ≠ 0) (κ : ℝ) :
    schrodingerHamiltonian netGB
        (Matrix.schrodingerUnitary netC_isHermitian κ • mk ℂ (netVec α β γ δ) hv)
      = 4 / 3 * α ^ 2 * Real.sin κ ^ 2 / (2 * α ^ 2 + 2 * β ^ 2 + 2 * γ ^ 2 + δ ^ 2) := by
  have hU : ((Matrix.schrodingerUnitary netC_isHermitian κ).val)ᴴ
      * (Matrix.schrodingerUnitary netC_isHermitian κ).val = 1 := by
    have hmem := (Matrix.schrodingerUnitary netC_isHermitian κ).property
    rwa [Matrix.mem_unitaryGroup_iff', Matrix.star_eq_conjTranspose] at hmem
  rw [smul_mk_eq_mk, schrodingerHamiltonian, expectation_mk,
    Matrix.norm_toEuclideanLin_of_isom hU, norm_netVec_sq, PiLp.inner_apply, Fin.sum_univ_seven]
  simp only [netU_val]
  simp [netGB, netVec, netD, Matrix.mulVec, dotProduct, Fin.sum_univ_seven,
    Matrix.diagonal_apply, Complex.exp_re, Complex.exp_im]
  ring

/-- ★★ **The reading of detector `C` on the released carrier**: `(4/3) β² sin²κ / ‖v‖²`. -/
theorem netGC_released (α β γ δ : ℝ) (hv : netVec α β γ δ ≠ 0) (κ : ℝ) :
    schrodingerHamiltonian netGC
        (Matrix.schrodingerUnitary netC_isHermitian κ • mk ℂ (netVec α β γ δ) hv)
      = 4 / 3 * β ^ 2 * Real.sin κ ^ 2 / (2 * α ^ 2 + 2 * β ^ 2 + 2 * γ ^ 2 + δ ^ 2) := by
  have hU : ((Matrix.schrodingerUnitary netC_isHermitian κ).val)ᴴ
      * (Matrix.schrodingerUnitary netC_isHermitian κ).val = 1 := by
    have hmem := (Matrix.schrodingerUnitary netC_isHermitian κ).property
    rwa [Matrix.mem_unitaryGroup_iff', Matrix.star_eq_conjTranspose] at hmem
  rw [smul_mk_eq_mk, schrodingerHamiltonian, expectation_mk,
    Matrix.norm_toEuclideanLin_of_isom hU, norm_netVec_sq, PiLp.inner_apply, Fin.sum_univ_seven]
  simp only [netU_val]
  simp [netGC, netVec, netD, Matrix.mulVec, dotProduct, Fin.sum_univ_seven,
    Matrix.diagonal_apply, Complex.exp_re, Complex.exp_im]
  ring

/-- Nothing is at detector `B` before the release. -/
theorem netGB_start (α β γ δ : ℝ) (hv : netVec α β γ δ ≠ 0) :
    schrodingerHamiltonian netGB (mk ℂ (netVec α β γ δ) hv) = 0 := by
  have h := netGB_released α β γ δ hv 0
  rw [schrodingerUnitary_zero_smul] at h
  rw [h]
  simp

/-- Nothing is at detector `C` before the release. -/
theorem netGC_start (α β γ δ : ℝ) (hv : netVec α β γ δ ≠ 0) :
    schrodingerHamiltonian netGC (mk ℂ (netVec α β γ δ) hv) = 0 := by
  have h := netGC_released α β γ δ hv 0
  rw [schrodingerUnitary_zero_smul] at h
  rw [h]
  simp

/-- The release generator reads `0` on every such carrier. -/
theorem netC_start (α β γ δ : ℝ) (hv : netVec α β γ δ ≠ 0) :
    schrodingerHamiltonian netC (mk ℂ (netVec α β γ δ) hv) = 0 := by
  rw [schrodingerHamiltonian, expectation_mk, PiLp.inner_apply, Fin.sum_univ_seven]
  simp [netC, netD, netVec, Matrix.mulVec, dotProduct, Matrix.diagonal_apply]
  refine Or.inl ?_
  rw [← Complex.ofReal_pow, ← Complex.ofReal_pow, Complex.ofReal_re, Complex.ofReal_re, sq_abs,
    sq_abs]
  ring

/-- **The source reading**: a quarter of the weight of the present levels. -/
theorem netB_start (α β γ δ : ℝ) (hv : netVec α β γ δ ≠ 0) :
    schrodingerHamiltonian netB (mk ℂ (netVec α β γ δ) hv)
      = (2 * α ^ 2 + 2 * β ^ 2 + 2 * γ ^ 2) / 4 / (2 * α ^ 2 + 2 * β ^ 2 + 2 * γ ^ 2 + δ ^ 2) := by
  rw [schrodingerHamiltonian, expectation_mk, norm_netVec_sq, PiLp.inner_apply,
    Fin.sum_univ_seven]
  simp [netB, netVec, Matrix.mulVec, dotProduct, Matrix.diagonal_apply]
  ring

/-! ### The timeline, as real functions -/

/-- The primitive of a continuous function is continuous. -/
theorem continuous_primitive_zero {F : ℝ → ℝ} (hF : Continuous F) :
    Continuous fun t : ℝ => ∫ u in (0 : ℝ)..t, F u :=
  continuous_iff_continuousAt.2 fun t =>
    (intervalIntegral.integral_hasDerivAt_right (hF.intervalIntegrable 0 t)
      (hF.stronglyMeasurableAtFilter volume _) hF.continuousAt).continuousAt

/-- The primitive from `a` to `t ≥ a` of a function between `m` and `M`. -/
theorem primitive_bounds {F : ℝ → ℝ} (hF : Continuous F) {a t m M : ℝ} (hat : a ≤ t)
    (hm : ∀ u, a ≤ u → u ≤ t → m ≤ F u) (hM : ∀ u, a ≤ u → u ≤ t → F u ≤ M) :
    m * (t - a) ≤ (∫ u in (0 : ℝ)..t, F u) - ∫ u in (0 : ℝ)..a, F u
      ∧ (∫ u in (0 : ℝ)..t, F u) - (∫ u in (0 : ℝ)..a, F u) ≤ M * (t - a) := by
  have hsub : (∫ u in (0 : ℝ)..t, F u) - (∫ u in (0 : ℝ)..a, F u) = ∫ u in a..t, F u :=
    intervalIntegral.integral_interval_sub_left (hF.intervalIntegrable 0 t)
      (hF.intervalIntegrable 0 a)
  rw [hsub]
  constructor
  · have h := intervalIntegral.integral_mono_on hat (intervalIntegrable_const (μ := volume))
      (hF.intervalIntegrable a t) fun u hu => hm u hu.1 hu.2
    rwa [intervalIntegral.integral_const, smul_eq_mul, mul_comm] at h
  · have h := intervalIntegral.integral_mono_on hat (hF.intervalIntegrable a t)
      (intervalIntegrable_const (μ := volume)) fun u hu => hM u hu.1 hu.2
    rwa [intervalIntegral.integral_const, smul_eq_mul, mul_comm] at h

/-- The primitive of a non-negative continuous function is monotone. -/
theorem monotone_primitive_zero {F : ℝ → ℝ} (hF : Continuous F) (h0 : ∀ u, 0 ≤ F u) :
    Monotone fun t : ℝ => ∫ u in (0 : ℝ)..t, F u := fun s t hst => by
  have hsub : (∫ u in (0 : ℝ)..t, F u) - (∫ u in (0 : ℝ)..s, F u) = ∫ u in s..t, F u :=
    intervalIntegral.integral_interval_sub_left (hF.intervalIntegrable 0 t)
      (hF.intervalIntegrable 0 s)
  have h := intervalIntegral.integral_nonneg (μ := volume) hst fun u _ => h0 u
  show (∫ u in (0 : ℝ)..s, F u) ≤ ∫ u in (0 : ℝ)..t, F u
  linarith

/-- **The release window**, of `A`'s moving angle: `1` within `9/160` of `7/12`, `0` beyond
`1/16`. -/
def runB : ℝ → ℝ := arcWindow (7 / 12) (1 / 16) (9 / 160)

/-- **The window of the detectors' angles**: `1` within `1/6` of `7/12`, `0` beyond `1/4`. -/
def runW : ℝ → ℝ := arcWindow (7 / 12) (1 / 4) (1 / 6)

theorem runB_early {u : ℝ} (h0 : 0 ≤ u) (h1 : u ≤ 7 / 4) : runB (1 / 12 + u / 4) = 0 :=
  arcWindow_eq_zero (by norm_num) (by norm_num) (by norm_num)
    (by rw [abs_of_nonpos (by linarith)]; linarith)
    (by rw [abs_of_nonpos (by linarith)]; linarith)

theorem runB_late {u : ℝ} (h0 : 9 / 4 ≤ u) (h1 : u ≤ 23 / 4) : runB (1 / 12 + u / 4) = 0 :=
  arcWindow_eq_zero (by norm_num) (by norm_num) (by norm_num)
    (by rw [abs_of_nonneg (by linarith)]; linarith)
    (by rw [abs_of_nonneg (by linarith)]; linarith)

theorem runB_mid {u : ℝ} (h0 : 71 / 40 ≤ u) (h1 : u ≤ 89 / 40) : runB (1 / 12 + u / 4) = 1 :=
  arcWindow_eq_one (by norm_num) (by norm_num) (by norm_num)
    (abs_le.2 ⟨by linarith, by linarith⟩)

theorem continuous_runB_angle : Continuous fun u : ℝ => runB (1 / 12 + u / 4) :=
  (contDiff_arcWindow _ _ _).continuous.comp (by fun_prop)

/-- The time for which the release window has been open. -/
def runI (t : ℝ) : ℝ := ∫ u in (0 : ℝ)..t, runB (1 / 12 + u / 4)

theorem runI_early {t : ℝ} (h0 : 0 ≤ t) (h1 : t ≤ 7 / 4) : runI t = 0 :=
  intervalIntegral_eq_zero_of_Ico h0 fun _ hu0 hu => runB_early hu0 (hu.le.trans h1)

theorem runI_plateau {t : ℝ} (h0 : 9 / 4 ≤ t) (h1 : t ≤ 23 / 4) : runI t = runI (9 / 4) := by
  have h := primitive_bounds continuous_runB_angle h0 (m := 0) (M := 0)
    (fun u hu0 hu => (runB_late hu0 (hu.trans h1)).ge)
    (fun u hu0 hu => (runB_late hu0 (hu.trans h1)).le)
  unfold runI
  linarith [h.1, h.2]

theorem runI_plateau_bounds : 9 / 20 ≤ runI (9 / 4) ∧ runI (9 / 4) ≤ 1 / 2 := by
  have e0 : runI (7 / 4) = 0 := runI_early (by norm_num) le_rfl
  have a := primitive_bounds continuous_runB_angle (a := 7 / 4) (t := 71 / 40) (by norm_num)
    (m := 0) (M := 1) (fun u _ _ => arcWindow_nonneg _ _ _ _)
    (fun u _ _ => arcWindow_le_one _ _ _ _)
  have b := primitive_bounds continuous_runB_angle (a := 71 / 40) (t := 89 / 40) (by norm_num)
    (m := 1) (M := 1) (fun u h0 h1 => (runB_mid h0 h1).ge) (fun u h0 h1 => (runB_mid h0 h1).le)
  have c := primitive_bounds continuous_runB_angle (a := 89 / 40) (t := 9 / 4) (by norm_num)
    (m := 0) (M := 1) (fun u _ _ => arcWindow_nonneg _ _ _ _)
    (fun u _ _ => arcWindow_le_one _ _ _ _)
  unfold runI at e0 ⊢
  constructor <;> linarith [a.1, a.2, b.1, b.2, c.1, c.2]

/-- **The released carrier's clock** in the run: `(20π/19)` times the open time. -/
def runK (t : ℝ) : ℝ := 20 * Real.pi / 19 * runI t

theorem continuous_runK : Continuous runK :=
  continuous_const.mul (continuous_primitive_zero continuous_runB_angle)

theorem runK_early {t : ℝ} (h0 : 0 ≤ t) (h1 : t ≤ 7 / 4) : runK t = 0 := by
  rw [runK, runI_early h0 h1, mul_zero]

theorem runK_plateau {t : ℝ} (h0 : 9 / 4 ≤ t) (h1 : t ≤ 23 / 4) : runK t = runK (9 / 4) := by
  rw [runK, runK, runI_plateau h0 h1]

/-- ★ **After the release the carrier is at the detectors**, within one part in a hundred:
the clock stops within `π/38` of a quarter turn. -/
theorem runK_sin_sq : 99 / 100 ≤ Real.sin (runK (9 / 4)) ^ 2 := by
  obtain ⟨h1, h2⟩ := runI_plateau_bounds
  have hπ := Real.pi_gt_three
  have hπ' := Real.pi_lt_d2
  have hκ : runK (9 / 4) - Real.pi / 2 = 20 * Real.pi / 19 * (runI (9 / 4) - 19 / 40) := by
    rw [runK]
    ring
  have hcos := Real.one_sub_sq_div_two_le_cos (x := runK (9 / 4) - Real.pi / 2)
  rw [Real.cos_sub_pi_div_two] at hcos
  have hsq : (runK (9 / 4) - Real.pi / 2) ^ 2 ≤ (1 / 100 : ℝ) := by
    rw [hκ]
    have ha : |runI (9 / 4) - 19 / 40| ≤ 1 / 40 := abs_le.2 ⟨by linarith, by linarith⟩
    have hb : (runI (9 / 4) - 19 / 40) ^ 2 ≤ (1 / 40) ^ 2 := by
      rw [← sq_abs]
      exact pow_le_pow_left₀ (abs_nonneg _) ha 2
    have hc : (20 * Real.pi / 19) ^ 2 ≤ 12 := by nlinarith
    calc (20 * Real.pi / 19 * (runI (9 / 4) - 19 / 40)) ^ 2
        = (20 * Real.pi / 19) ^ 2 * (runI (9 / 4) - 19 / 40) ^ 2 := by ring
      _ ≤ 12 * (1 / 40) ^ 2 := mul_le_mul hc hb (sq_nonneg _) (by norm_num)
      _ ≤ 1 / 100 := by norm_num
  have hs : 199 / 200 ≤ Real.sin (runK (9 / 4)) := by linarith
  nlinarith [Real.sin_le_one (runK (9 / 4))]

/-- **A detector's rate**: `a² sin²(clock) / 3`, for the amplitude `a` of its channel. -/
def runRate (a u : ℝ) : ℝ := a ^ 2 * Real.sin (runK u) ^ 2 / 3

theorem continuous_runRate (a : ℝ) : Continuous (runRate a) :=
  (continuous_const.mul ((Real.continuous_sin.comp continuous_runK).pow 2)).div_const 3

theorem runRate_nonneg (a u : ℝ) : 0 ≤ runRate a u := by
  unfold runRate
  positivity

theorem runRate_le (a u : ℝ) : runRate a u ≤ a ^ 2 / 3 := by
  unfold runRate
  have h := Real.sin_sq_le_one (runK u)
  have ha := sq_nonneg a
  have : a ^ 2 * Real.sin (runK u) ^ 2 ≤ a ^ 2 * 1 := mul_le_mul_of_nonneg_left h ha
  linarith

theorem runRate_early (a : ℝ) {u : ℝ} (h0 : 0 ≤ u) (h1 : u ≤ 7 / 4) : runRate a u = 0 := by
  rw [runRate, runK_early h0 h1]
  simp

theorem runRate_plateau (a : ℝ) {u : ℝ} (h0 : 9 / 4 ≤ u) (h1 : u ≤ 23 / 4) :
    a ^ 2 * (33 / 100) ≤ runRate a u := by
  rw [runRate, runK_plateau h0 h1]
  have h := runK_sin_sq
  have ha := sq_nonneg a
  have : a ^ 2 * (99 / 100) ≤ a ^ 2 * Real.sin (runK (9 / 4)) ^ 2 :=
    mul_le_mul_of_nonneg_left h ha
  linarith

/-- **A detector's displacement** in the run. -/
def runS (a t : ℝ) : ℝ := ∫ u in (0 : ℝ)..t, runRate a u

theorem continuous_runS (a : ℝ) : Continuous (runS a) :=
  continuous_primitive_zero (continuous_runRate a)

theorem monotone_runS (a : ℝ) : Monotone (runS a) :=
  monotone_primitive_zero (continuous_runRate a) (runRate_nonneg a)

theorem runS_zero (a : ℝ) : runS a 0 = 0 := intervalIntegral.integral_same

theorem runS_nonneg (a : ℝ) {t : ℝ} (h0 : 0 ≤ t) : 0 ≤ runS a t := by
  have h := monotone_runS a h0
  rwa [runS_zero] at h

theorem runS_early (a : ℝ) {t : ℝ} (h0 : 0 ≤ t) (h1 : t ≤ 7 / 4) : runS a t = 0 :=
  intervalIntegral_eq_zero_of_Ico h0 fun _ hu0 hu => runRate_early a hu0 (hu.le.trans h1)

theorem runS_of_zero (t : ℝ) : runS 0 t = 0 := by
  unfold runS runRate
  simp

theorem runS_le (a : ℝ) {t : ℝ} (h0 : 7 / 4 ≤ t) : runS a t ≤ a ^ 2 / 3 * (t - 7 / 4) := by
  have h := (primitive_bounds (continuous_runRate a) h0 (m := 0) (M := a ^ 2 / 3)
    (fun u _ _ => runRate_nonneg a u) (fun u _ _ => runRate_le a u)).2
  have e : runS a (7 / 4) = 0 := runS_early a (by norm_num) le_rfl
  unfold runS at e ⊢
  linarith

theorem runS_ge (a : ℝ) {t : ℝ} (h0 : 9 / 4 ≤ t) (h1 : t ≤ 23 / 4) :
    a ^ 2 * (33 / 100) * (t - 9 / 4) ≤ runS a t := by
  have h := (primitive_bounds (continuous_runRate a) h0 (m := a ^ 2 * (33 / 100))
    (M := a ^ 2 / 3) (fun u hu0 hu => runRate_plateau a hu0 (hu.trans h1))
    (fun u _ _ => runRate_le a u)).1
  have e : 0 ≤ runS a (9 / 4) := runS_nonneg a (by norm_num)
  unfold runS at e ⊢
  linarith

theorem runW_zero {S : ℝ} (h0 : 0 ≤ S) (h1 : S ≤ 1 / 4) : runW (1 / 12 + S) = 0 :=
  arcWindow_eq_zero (by norm_num) (by norm_num) (by norm_num)
    (by rw [abs_of_nonpos (by linarith)]; linarith)
    (by rw [abs_of_nonpos (by linarith)]; linarith)

theorem runW_one {S : ℝ} (h0 : 1 / 3 ≤ S) (h1 : S ≤ 2 / 3) : runW (1 / 12 + S) = 1 :=
  arcWindow_eq_one (by norm_num) (by norm_num) (by norm_num)
    (abs_le.2 ⟨by linarith, by linarith⟩)

/-- **The joint window** in the run with both channels loaded. -/
def runJ (u : ℝ) : ℝ := runW (1 / 12 + runS 1 u) * runW (1 / 12 + runS 1 u)

theorem continuous_runJ : Continuous runJ :=
  ((contDiff_arcWindow _ _ _).continuous.comp (continuous_const.add (continuous_runS 1))).mul
    ((contDiff_arcWindow _ _ _).continuous.comp (continuous_const.add (continuous_runS 1)))

theorem runJ_nonneg (u : ℝ) : 0 ≤ runJ u :=
  mul_nonneg (arcWindow_nonneg _ _ _ _) (arcWindow_nonneg _ _ _ _)

theorem runJ_le_one (u : ℝ) : runJ u ≤ 1 := by
  have h1 : runW (1 / 12 + runS 1 u) ≤ 1 := arcWindow_le_one _ _ _ _
  have h0 : 0 ≤ runW (1 / 12 + runS 1 u) := arcWindow_nonneg _ _ _ _
  unfold runJ
  nlinarith

theorem runJ_early {u : ℝ} (h0 : 0 ≤ u) (h1 : u ≤ 5 / 2) : runJ u = 0 := by
  have hS : runS 1 u ≤ 1 / 4 := by
    rcases le_total u (7 / 4) with h | h
    · rw [runS_early 1 h0 h]
      norm_num
    · have := runS_le 1 h
      linarith
  rw [runJ, runW_zero (runS_nonneg 1 h0) hS, zero_mul]

theorem runJ_open {u : ℝ} (h0 : 327 / 100 ≤ u) (h1 : u ≤ 18 / 5) : runJ u = 1 := by
  have ha := runS_ge 1 (t := u) (by linarith) (by linarith)
  have hb := runS_le 1 (t := u) (by linarith)
  rw [runJ, runW_one (by linarith) (by linarith), one_mul]

/-- **The displacement of pointer `D`** in the run with both channels loaded. -/
def runDD (t : ℝ) : ℝ := ∫ u in (0 : ℝ)..t, runJ u

theorem continuous_runDD : Continuous runDD := continuous_primitive_zero continuous_runJ

theorem monotone_runDD : Monotone runDD := monotone_primitive_zero continuous_runJ runJ_nonneg

theorem runDD_zero : runDD 0 = 0 := intervalIntegral.integral_same

theorem runDD_early {t : ℝ} (h0 : 0 ≤ t) (h1 : t ≤ 5 / 2) : runDD t = 0 :=
  intervalIntegral_eq_zero_of_Ico h0 fun _ hu0 hu => runJ_early hu0 (hu.le.trans h1)

theorem runDD_late : 33 / 100 ≤ runDD (18 / 5) ∧ runDD (18 / 5) ≤ 11 / 10 := by
  have a := (primitive_bounds continuous_runJ (a := 327 / 100) (t := 18 / 5) (by norm_num)
    (m := 1) (M := 1) (fun u h0 h1 => (runJ_open h0 h1).ge) (fun u h0 h1 => (runJ_open h0 h1).le)).1
  have b := (primitive_bounds continuous_runJ (a := 5 / 2) (t := 18 / 5) (by norm_num)
    (m := 0) (M := 1) (fun u _ _ => runJ_nonneg u) (fun u _ _ => runJ_le_one u)).2
  have e0 : runDD (5 / 2) = 0 := runDD_early (by norm_num) le_rfl
  have e1 : 0 ≤ runDD (327 / 100) := by
    have h := monotone_runDD (show (0 : ℝ) ≤ 327 / 100 by norm_num)
    rwa [runDD_zero] at h
  unfold runDD at e0 e1 ⊢
  constructor <;> linarith

/-! ### The network of the run -/

/-- A window about `7/12` of radius at most `1/4` vanishes off the displaying arc. -/
theorem arcWindow_lift_eq_zero {D₀ D₁ : ℝ} (h0 : 0 ≤ D₁) (h1 : D₁ < D₀) (h2 : D₀ ≤ 1 / 4)
    {θ : KTorus} (hθ : θ ∉ displayArc) : (arcWindow_periodic (7 / 12) D₀ D₁).lift θ.1 = 0 := by
  have hr := rep_mem_Ioc θ.1
  have hnd : ¬ rep θ.1 ∈ Ioc (2 * shearWidth 2) (1 - shearWidth 2) := hθ
  rw [shearWidth_two] at hnd
  rw [← coe_rep θ.1, Function.Periodic.lift_coe]
  rcases le_or_gt (rep θ.1) (1 / 3) with h | h
  · exact arcWindow_eq_zero h0 h1 (by linarith)
      (by rw [abs_of_nonpos (by linarith)]; linarith)
      (by rw [abs_of_nonpos (by linarith)]; linarith [hr.1])
  · have h5 : 5 / 6 < rep θ.1 := by
      by_contra hc
      exact hnd ⟨by linarith, by linarith [not_lt.1 hc]⟩
    exact arcWindow_eq_zero h0 h1 (by linarith)
      (by rw [abs_of_nonneg (by linarith)]; linarith)
      (by rw [abs_of_nonneg (by linarith)]; linarith [hr.2])

/-- **The network of the run**: the carrier of seven levels, the ramp profile on every pointer,
the release window `runB` with strength `20π/19`, the detectors' window `runW`. -/
def runNet : RecordNet 6 where
  B₀ := netB
  C₀ := netC
  GB := netGB
  GC := netGC
  f := rampF
  g := rampF
  b := runB
  w := runW
  c := 20 * Real.pi / 19
  hf := rampF_periodic
  hcf := contDiff_rampF
  hg := rampF_periodic
  hcg := contDiff_rampF
  hb := arcWindow_periodic _ _ _
  hcb := contDiff_arcWindow _ _ _
  hw := arcWindow_periodic _ _ _
  hcw := contDiff_arcWindow _ _ _
  hB₀ := netB_isHermitian
  hC₀ := netC_isHermitian
  hCB := netC_mul_netB
  b_supp := fun _ hθ => arcWindow_lift_eq_zero (by norm_num) (by norm_num) (by norm_num) hθ
  w_supp := fun _ hθ => arcWindow_lift_eq_zero (by norm_num) (by norm_num) (by norm_num) hθ

/-- The pointers' start: moving angle `1/12`, conserved angle `0`. -/
def netTheta : KTorus := (((1 / 12 : ℝ) : AddCircle (1 : ℝ)), ((0 : ℝ) : AddCircle (1 : ℝ)))

theorem netTheta_mem_readyArc : netTheta ∈ readyArc 2 := by
  show rep ((1 / 12 : ℝ) : AddCircle (1 : ℝ)) ∈ Ioc (0 : ℝ) (shearWidth 2)
  rw [rep_coe_of_mem_Ioc ⟨by norm_num, by norm_num⟩, shearWidth_two]
  constructor <;> norm_num

theorem rampF_lift_zero : rampF_periodic.lift ((0 : ℝ) : AddCircle (1 : ℝ)) = 0 := by
  rw [Function.Periodic.lift_coe, rampF_eq_self (by norm_num)]

theorem rampF_deriv_lift_zero :
    rampF_periodic.deriv_periodic.lift ((0 : ℝ) : AddCircle (1 : ℝ)) = 1 := by
  rw [Function.Periodic.lift_coe, deriv_rampF (by norm_num)]

/-- **The prepared start**: the carrier with amplitudes `α`, `β`, `γ`, `δ`, and the four
pointers at `netTheta`. -/
def netRun (α β γ δ : ℝ) (hv : netVec α β γ δ ≠ 0) : Tower 6 3 :=
  netStart (mk ℂ (netVec α β γ δ) hv) netTheta netTheta netTheta netTheta

theorem netRun_mem_starts (α β γ δ : ℝ) (hv : netVec α β γ δ ≠ 0) :
    netRun α β γ δ hv ∈ runNet.starts :=
  ⟨mk ℂ (netVec α β γ δ) hv, 1 / 12, ((0 : ℝ) : AddCircle (1 : ℝ)), netTheta, netTheta, netTheta,
    rfl, rampF_lift_zero, rampF_lift_zero, rampF_lift_zero, rampF_lift_zero,
    netC_start α β γ δ hv, netGB_start α β γ δ hv, netGC_start α β γ δ hv,
    netTheta_mem_readyArc, netTheta_mem_readyArc, netTheta_mem_readyArc⟩

/-- The flow from the prepared start, in closed form. -/
theorem run_flow (α β γ δ : ℝ) (hv : netVec α β γ δ ≠ 0) (t : ℝ) :
    runNet.flow t (netRun α β γ δ hv)
      = netStart (runNet.ray (mk ℂ (netVec α β γ δ) hv) (1 / 12) ((0 : ℝ) : AddCircle (1 : ℝ)) t)
          (((runNet.angle (mk ℂ (netVec α β γ δ) hv) (1 / 12) ((0 : ℝ) : AddCircle (1 : ℝ)) t :
            ℝ) : AddCircle (1 : ℝ)), ((0 : ℝ) : AddCircle (1 : ℝ)))
          (pshift (runNet.shift netGB 1 (mk ℂ (netVec α β γ δ) hv) (1 / 12)
            ((0 : ℝ) : AddCircle (1 : ℝ)) t) netTheta)
          (pshift (runNet.shift netGC 1 (mk ℂ (netVec α β γ δ) hv) (1 / 12)
            ((0 : ℝ) : AddCircle (1 : ℝ)) t) netTheta)
          (pshift (runNet.shiftD (mk ℂ (netVec α β γ δ) hv) (1 / 12)
            ((0 : ℝ) : AddCircle (1 : ℝ)) netTheta netTheta netTheta t) netTheta) := by
  have h := runNet.flow_start (x := mk ℂ (netVec α β γ δ) hv) (1 / 12)
    (φ := ((0 : ℝ) : AddCircle (1 : ℝ))) (θB := netTheta) (θC := netTheta) (θD := netTheta)
    rampF_lift_zero rampF_lift_zero rampF_lift_zero rampF_lift_zero (netC_start α β γ δ hv) t
  have hζ : runNet.hg.deriv_periodic.lift netTheta.2 = 1 := rampF_deriv_lift_zero
  rw [hζ] at h
  exact h

/-- Pointer `A`'s angle: it advances at the source reading `σ`. -/
theorem run_angle {x : CPN 7} {σ : ℝ} (hσ : schrodingerHamiltonian netB x = σ) (u : ℝ) :
    runNet.angle x (1 / 12) ((0 : ℝ) : AddCircle (1 : ℝ)) u = 1 / 12 + u * σ := by
  show 1 / 12 + rampF_periodic.deriv_periodic.lift ((0 : ℝ) : AddCircle (1 : ℝ))
    * (u * schrodingerHamiltonian netB x) = _
  rw [rampF_deriv_lift_zero, hσ, one_mul]

/-- The window term at a pointer's angle. -/
theorem run_window (S : ℝ) :
    runNet.hw.lift (netTheta.1 + ((S : ℝ) : AddCircle (1 : ℝ))) = runW (1 / 12 + S) := by
  show (arcWindow_periodic (7 / 12) (1 / 4) (1 / 6)).lift
    (((1 / 12 : ℝ) : AddCircle (1 : ℝ)) + ((S : ℝ) : AddCircle (1 : ℝ))) = _
  rw [← AddCircle.coe_add, Function.Periodic.lift_coe]
  rfl

/-! ### A present carrier: the three loaded preparations -/

section Loaded

variable {α β γ : ℝ} (hn : 2 * α ^ 2 + 2 * β ^ 2 + 2 * γ ^ 2 = 4) (hv : netVec α β γ 0 ≠ 0)

include hn

theorem loaded_source : schrodingerHamiltonian netB (mk ℂ (netVec α β γ 0) hv) = 1 / 4 := by
  rw [netB_start, hn]
  norm_num

theorem loaded_clock (t : ℝ) :
    runNet.clock (mk ℂ (netVec α β γ 0) hv) (1 / 12) ((0 : ℝ) : AddCircle (1 : ℝ)) t = runK t := by
  show 20 * Real.pi / 19 * ∫ u in (0 : ℝ)..t,
    runB (runNet.angle (mk ℂ (netVec α β γ 0) hv) (1 / 12) ((0 : ℝ) : AddCircle (1 : ℝ)) u) = _
  rw [runK, runI]
  refine congrArg (fun r : ℝ => 20 * Real.pi / 19 * r)
    (intervalIntegral.integral_congr fun u _ => congrArg runB ?_)
  rw [run_angle (loaded_source hn hv) u]
  ring

theorem loaded_shiftB (t : ℝ) :
    runNet.shift netGB 1 (mk ℂ (netVec α β γ 0) hv) (1 / 12) ((0 : ℝ) : AddCircle (1 : ℝ)) t
      = runS α t := by
  rw [runNet.shift_eq, one_mul, runS]
  refine intervalIntegral.integral_congr fun u _ => ?_
  show schrodingerHamiltonian netGB (Matrix.schrodingerUnitary netC_isHermitian
    (runNet.clock (mk ℂ (netVec α β γ 0) hv) (1 / 12) ((0 : ℝ) : AddCircle (1 : ℝ)) u)
      • mk ℂ (netVec α β γ 0) hv) = runRate α u
  rw [loaded_clock hn hv u, netGB_released, runRate,
    show 2 * α ^ 2 + 2 * β ^ 2 + 2 * γ ^ 2 + (0 : ℝ) ^ 2 = 4 by rw [← hn]; ring]
  ring

theorem loaded_shiftC (t : ℝ) :
    runNet.shift netGC 1 (mk ℂ (netVec α β γ 0) hv) (1 / 12) ((0 : ℝ) : AddCircle (1 : ℝ)) t
      = runS β t := by
  rw [runNet.shift_eq, one_mul, runS]
  refine intervalIntegral.integral_congr fun u _ => ?_
  show schrodingerHamiltonian netGC (Matrix.schrodingerUnitary netC_isHermitian
    (runNet.clock (mk ℂ (netVec α β γ 0) hv) (1 / 12) ((0 : ℝ) : AddCircle (1 : ℝ)) u)
      • mk ℂ (netVec α β γ 0) hv) = runRate β u
  rw [loaded_clock hn hv u, netGC_released, runRate,
    show 2 * α ^ 2 + 2 * β ^ 2 + 2 * γ ^ 2 + (0 : ℝ) ^ 2 = 4 by rw [← hn]; ring]
  ring

theorem loaded_shiftD (t : ℝ) :
    runNet.shiftD (mk ℂ (netVec α β γ 0) hv) (1 / 12) ((0 : ℝ) : AddCircle (1 : ℝ))
        netTheta netTheta netTheta t
      = ∫ u in (0 : ℝ)..t, runW (1 / 12 + runS α u) * runW (1 / 12 + runS β u) := by
  have hζ : runNet.hg.deriv_periodic.lift netTheta.2 = 1 := rampF_deriv_lift_zero
  unfold RecordNet.shiftD
  rw [hζ, one_mul]
  refine intervalIntegral.integral_congr fun u _ => ?_
  show runNet.hw.lift (netTheta.1 + ((runNet.shift netGB 1 _ _ _ u : ℝ) : AddCircle (1 : ℝ)))
    * runNet.hw.lift (netTheta.1 + ((runNet.shift netGC 1 _ _ _ u : ℝ) : AddCircle (1 : ℝ))) = _
  rw [loaded_shiftB hn hv u, loaded_shiftC hn hv u, run_window, run_window]

/-- The four pointers of the run from a loaded preparation. -/
theorem loaded_pointers (t : ℝ) :
    towerPointers 6 3 (runNet.flow t (netRun α β γ 0 hv)) 0 = pshift (t / 4) netTheta
      ∧ towerPointers 6 3 (runNet.flow t (netRun α β γ 0 hv)) 1 = pshift (runS α t) netTheta
      ∧ towerPointers 6 3 (runNet.flow t (netRun α β γ 0 hv)) 2 = pshift (runS β t) netTheta
      ∧ towerPointers 6 3 (runNet.flow t (netRun α β γ 0 hv)) 3
        = pshift (∫ u in (0 : ℝ)..t, runW (1 / 12 + runS α u) * runW (1 / 12 + runS β u))
            netTheta := by
  rw [run_flow α β γ 0 hv t, RecordNet.towerPointers_netStart_zero,
    RecordNet.towerPointers_netStart_one, RecordNet.towerPointers_netStart_two,
    RecordNet.towerPointers_netStart_three, loaded_shiftB hn hv t, loaded_shiftC hn hv t,
    loaded_shiftD hn hv t, run_angle (loaded_source hn hv) t]
  refine ⟨?_, rfl, rfl, rfl⟩
  show _ = ((((1 / 12 : ℝ) : AddCircle (1 : ℝ)) + ((t / 4 : ℝ) : AddCircle (1 : ℝ)),
    ((0 : ℝ) : AddCircle (1 : ℝ))) : KTorus)
  rw [← AddCircle.coe_add]
  congr 3
  ring

end Loaded


/-! ### The recorded counts -/

theorem netVec_ne_zero {α β γ δ : ℝ} (h : 2 * α ^ 2 + 2 * β ^ 2 + 2 * γ ^ 2 + δ ^ 2 ≠ 0) :
    netVec α β γ δ ≠ 0 := fun e => h (by
  rw [← norm_netVec_sq, e, norm_zero]
  norm_num)

/-- A prepared start has every pointer at rest. -/
theorem netRun_mem_rest (α β γ δ : ℝ) (hv : netVec α β γ δ ≠ 0) (j : Fin 4) :
    netRun α β γ δ hv ∈ runNet.readout.rest j := by
  fin_cases j <;> exact netTheta_mem_readyArc

/-- **The counts from a displacement**: a pointer that starts at `netTheta` and only advances,
by `D`, has counted `0` at `T` if `D T ≤ 1/4` and `1` if `1/4 < D T ≤ 5/4`. -/
theorem run_facts {z : Tower 6 3} (j : Fin 4) {D : ℝ → ℝ} (hDc : Continuous D)
    (hDm : Monotone D) (hD0 : D 0 = 0)
    (hp : ∀ t, 0 ≤ t → towerPointers 6 3 (runNet.flow t z) j = pshift (D t) netTheta) {T : ℝ}
    (hT : 0 ≤ T) :
    (D T ≤ 1 / 4 → z ∈ runNet.readout.semantics.event (TickReadout.startFact j T 0))
      ∧ (1 / 4 < D T → D T ≤ 5 / 4 →
        z ∈ runNet.readout.semantics.event (TickReadout.startFact j T 1)) :=
  ⟨fun h => (runNet.readout.mem_event_startFact j T 0 z).2
      (pointer_count_zero_of_le (π := fun y : Tower 6 3 => towerPointers 6 3 y j) hT
        hDc.continuousOn (hDm.monotoneOn _) hD0 (fun t h0 _ => hp t h0) h),
    fun h1 h2 => (runNet.readout.mem_event_startFact j T 1 z).2
      (pointer_count_one_of_mem (π := fun y : Tower 6 3 => towerPointers 6 3 y j) hT
        hDc.continuousOn (hDm.monotoneOn _) hD0 (fun t h0 _ => hp t h0) h1 h2)⟩

theorem continuous_quarter : Continuous fun t : ℝ => t / 4 := by fun_prop

theorem monotone_quarter : Monotone fun t : ℝ => t / 4 := fun _ _ h => by
  show _ / 4 ≤ _ / 4
  linarith

theorem joint_zero_right (a t : ℝ) :
    ∫ u in (0 : ℝ)..t, runW (1 / 12 + runS a u) * runW (1 / 12 + runS 0 u) = 0 := by
  have h : ∀ u : ℝ, runW (1 / 12 + runS a u) * runW (1 / 12 + runS 0 u) = 0 := fun u => by
    rw [runS_of_zero, runW_zero le_rfl (by norm_num), mul_zero]
  simp only [h]
  simp

theorem joint_zero_left (a t : ℝ) :
    ∫ u in (0 : ℝ)..t, runW (1 / 12 + runS 0 u) * runW (1 / 12 + runS a u) = 0 := by
  have h : ∀ u : ℝ, runW (1 / 12 + runS 0 u) * runW (1 / 12 + runS a u) = 0 := fun u => by
    rw [runS_of_zero, runW_zero le_rfl (by norm_num), zero_mul]
  simp only [h]
  simp

/-- **The four prepared starts**: both channels loaded; the first only; the second only; the
carrier absent. -/
def fullStart : Tower 6 3 := netRun 1 1 0 0 (netVec_ne_zero (by norm_num))

@[inherit_doc fullStart]
def onlyBStart : Tower 6 3 := netRun 1 0 1 0 (netVec_ne_zero (by norm_num))

@[inherit_doc fullStart]
def onlyCStart : Tower 6 3 := netRun 0 1 1 0 (netVec_ne_zero (by norm_num))

@[inherit_doc fullStart]
def absentStart : Tower 6 3 := netRun 0 0 0 1 (netVec_ne_zero (by norm_num))

/-- ★★★ **The full run**: at the flow time `1` no pointer has counted; at `7/4` pointer `A` has
counted `1` and `B`, `C`, `D` have counted `0`; at `18/5` each of the four has counted `1`. -/
theorem fullStart_facts :
    (∀ j : Fin 4, fullStart ∈ runNet.readout.semantics.event (TickReadout.startFact j 1 0))
      ∧ fullStart ∈ runNet.readout.semantics.event (TickReadout.startFact 0 (7 / 4) 1)
      ∧ (∀ j : Fin 4, j ≠ 0 →
        fullStart ∈ runNet.readout.semantics.event (TickReadout.startFact j (7 / 4) 0))
      ∧ ∀ j : Fin 4,
        fullStart ∈ runNet.readout.semantics.event (TickReadout.startFact j (18 / 5) 1) := by
  have hn : 2 * (1 : ℝ) ^ 2 + 2 * (1 : ℝ) ^ 2 + 2 * (0 : ℝ) ^ 2 = 4 := by norm_num
  have hp := fun t : ℝ => loaded_pointers hn (netVec_ne_zero (by norm_num)) t
  have fA := fun T (hT : (0 : ℝ) ≤ T) => run_facts (z := fullStart) 0 continuous_quarter
    monotone_quarter (by norm_num) (fun t _ => (hp t).1) hT
  have fB := fun T (hT : (0 : ℝ) ≤ T) => run_facts (z := fullStart) 1 (continuous_runS 1)
    (monotone_runS 1) (runS_zero 1) (fun t _ => (hp t).2.1) hT
  have fC := fun T (hT : (0 : ℝ) ≤ T) => run_facts (z := fullStart) 2 (continuous_runS 1)
    (monotone_runS 1) (runS_zero 1) (fun t _ => (hp t).2.2.1) hT
  have fD := fun T (hT : (0 : ℝ) ≤ T) => run_facts (z := fullStart) 3 continuous_runDD
    monotone_runDD runDD_zero (fun t _ => (hp t).2.2.2) hT
  have s1 : runS 1 1 = 0 := runS_early 1 (by norm_num) (by norm_num)
  have s2 : runS 1 (7 / 4) = 0 := runS_early 1 (by norm_num) le_rfl
  have d1 : runDD 1 = 0 := runDD_early (by norm_num) (by norm_num)
  have d2 : runDD (7 / 4) = 0 := runDD_early (by norm_num) (by norm_num)
  have s3a := runS_ge 1 (t := 18 / 5) (by norm_num) (by norm_num)
  have s3b := runS_le 1 (t := 18 / 5) (by norm_num)
  obtain ⟨d3a, d3b⟩ := runDD_late
  refine ⟨fun j => ?_, (fA (7 / 4) (by norm_num)).2 (by norm_num) (by norm_num), fun j hj => ?_,
    fun j => ?_⟩
  · fin_cases j
    · exact (fA 1 (by norm_num)).1 (by norm_num)
    · exact (fB 1 (by norm_num)).1 (by rw [s1]; norm_num)
    · exact (fC 1 (by norm_num)).1 (by rw [s1]; norm_num)
    · exact (fD 1 (by norm_num)).1 (by rw [d1]; norm_num)
  · fin_cases j
    · exact absurd rfl hj
    · exact (fB (7 / 4) (by norm_num)).1 (by rw [s2]; norm_num)
    · exact (fC (7 / 4) (by norm_num)).1 (by rw [s2]; norm_num)
    · exact (fD (7 / 4) (by norm_num)).1 (by rw [d2]; norm_num)
  · fin_cases j
    · exact (fA (18 / 5) (by norm_num)).2 (by norm_num) (by norm_num)
    · exact (fB (18 / 5) (by norm_num)).2 (by linarith) (by linarith)
    · exact (fC (18 / 5) (by norm_num)).2 (by linarith) (by linarith)
    · exact (fD (18 / 5) (by norm_num)).2 (by linarith) (by linarith)

/-- ★★★ **The first channel only**: at `18/5` the pointers `A` and `B` have counted `1`, and
`C` and `D` have counted `0`. -/
theorem onlyBStart_facts :
    onlyBStart ∈ runNet.readout.semantics.event (TickReadout.startFact 0 (18 / 5) 1)
      ∧ onlyBStart ∈ runNet.readout.semantics.event (TickReadout.startFact 1 (18 / 5) 1)
      ∧ onlyBStart ∈ runNet.readout.semantics.event (TickReadout.startFact 2 (18 / 5) 0)
      ∧ onlyBStart ∈ runNet.readout.semantics.event (TickReadout.startFact 3 (18 / 5) 0) := by
  have hn : 2 * (1 : ℝ) ^ 2 + 2 * (0 : ℝ) ^ 2 + 2 * (1 : ℝ) ^ 2 = 4 := by norm_num
  have hp := fun t : ℝ => loaded_pointers hn (netVec_ne_zero (by norm_num)) t
  have s3a := runS_ge 1 (t := 18 / 5) (by norm_num) (by norm_num)
  have s3b := runS_le 1 (t := 18 / 5) (by norm_num)
  refine ⟨(run_facts (z := onlyBStart) 0 continuous_quarter monotone_quarter (by norm_num)
      (fun t _ => (hp t).1) (by norm_num)).2 (by norm_num) (by norm_num),
    (run_facts (z := onlyBStart) 1 (continuous_runS 1) (monotone_runS 1) (runS_zero 1)
      (fun t _ => (hp t).2.1) (by norm_num)).2 (by linarith) (by linarith),
    (run_facts (z := onlyBStart) 2 (continuous_runS 0) (monotone_runS 0) (runS_zero 0)
      (fun t _ => (hp t).2.2.1) (by norm_num)).1 (by rw [runS_of_zero]; norm_num),
    (run_facts (z := onlyBStart) 3 (D := fun _ => 0) continuous_const monotone_const rfl
      (fun t _ => ((hp t).2.2.2).trans (by rw [joint_zero_right])) (by norm_num)).1
      (by norm_num)⟩

/-- ★★★ **The second channel only**: at `18/5` the pointers `A` and `C` have counted `1`, and
`B` and `D` have counted `0`. -/
theorem onlyCStart_facts :
    onlyCStart ∈ runNet.readout.semantics.event (TickReadout.startFact 0 (18 / 5) 1)
      ∧ onlyCStart ∈ runNet.readout.semantics.event (TickReadout.startFact 1 (18 / 5) 0)
      ∧ onlyCStart ∈ runNet.readout.semantics.event (TickReadout.startFact 2 (18 / 5) 1)
      ∧ onlyCStart ∈ runNet.readout.semantics.event (TickReadout.startFact 3 (18 / 5) 0) := by
  have hn : 2 * (0 : ℝ) ^ 2 + 2 * (1 : ℝ) ^ 2 + 2 * (1 : ℝ) ^ 2 = 4 := by norm_num
  have hp := fun t : ℝ => loaded_pointers hn (netVec_ne_zero (by norm_num)) t
  have s3a := runS_ge 1 (t := 18 / 5) (by norm_num) (by norm_num)
  have s3b := runS_le 1 (t := 18 / 5) (by norm_num)
  refine ⟨(run_facts (z := onlyCStart) 0 continuous_quarter monotone_quarter (by norm_num)
      (fun t _ => (hp t).1) (by norm_num)).2 (by norm_num) (by norm_num),
    (run_facts (z := onlyCStart) 1 (continuous_runS 0) (monotone_runS 0) (runS_zero 0)
      (fun t _ => (hp t).2.1) (by norm_num)).1 (by rw [runS_of_zero]; norm_num),
    (run_facts (z := onlyCStart) 2 (continuous_runS 1) (monotone_runS 1) (runS_zero 1)
      (fun t _ => (hp t).2.2.1) (by norm_num)).2 (by linarith) (by linarith),
    (run_facts (z := onlyCStart) 3 (D := fun _ => 0) continuous_const monotone_const rfl
      (fun t _ => ((hp t).2.2.2).trans (by rw [joint_zero_left])) (by norm_num)).1
      (by norm_num)⟩

/-- With the carrier absent no pointer moves. -/
theorem absent_pointers (j : Fin 4) : ∀ t, 0 ≤ t →
    towerPointers 6 3 (runNet.flow t absentStart) j = pshift ((fun _ : ℝ => (0 : ℝ)) t)
      netTheta := by
  have hv : netVec 0 0 0 1 ≠ 0 := netVec_ne_zero (by norm_num)
  have hσ : schrodingerHamiltonian netB (mk ℂ (netVec 0 0 0 1) hv) = 0 := by
    rw [netB_start]
    norm_num
  have hb0 : ∀ u : ℝ, runNet.b (runNet.angle (mk ℂ (netVec 0 0 0 1) hv) (1 / 12)
      ((0 : ℝ) : AddCircle (1 : ℝ)) u) = 0 := fun u => by
    rw [run_angle hσ u]
    show runB (1 / 12 + u * 0) = 0
    rw [show (1 / 12 : ℝ) + u * 0 = 1 / 12 + 0 / 4 by ring]
    exact runB_early le_rfl (by norm_num)
  have hsB : ∀ t : ℝ, 0 ≤ t → ∀ ζ : ℝ, runNet.shift netGB ζ (mk ℂ (netVec 0 0 0 1) hv) (1 / 12)
      ((0 : ℝ) : AddCircle (1 : ℝ)) t = 0 := fun t ht ζ =>
    runNet.shift_eq_zero netGB ζ ht (netGB_start 0 0 0 1 hv) fun u _ _ => hb0 u
  have hsC : ∀ t : ℝ, 0 ≤ t → ∀ ζ : ℝ, runNet.shift netGC ζ (mk ℂ (netVec 0 0 0 1) hv) (1 / 12)
      ((0 : ℝ) : AddCircle (1 : ℝ)) t = 0 := fun t ht ζ =>
    runNet.shift_eq_zero netGC ζ ht (netGC_start 0 0 0 1 hv) fun u _ _ => hb0 u
  have hsD : ∀ t : ℝ, 0 ≤ t → runNet.shiftD (mk ℂ (netVec 0 0 0 1) hv) (1 / 12)
      ((0 : ℝ) : AddCircle (1 : ℝ)) netTheta netTheta netTheta t = 0 := fun t ht =>
    runNet.shiftD_eq_zero ht fun u h0 _ => Or.inl (by
      show runNet.hw.lift (netTheta.1 + ((runNet.shift netGB _ _ _ _ u : ℝ) :
        AddCircle (1 : ℝ))) = 0
      rw [hsB u h0, run_window, runW_zero le_rfl (by norm_num)])
  intro t ht
  show towerPointers 6 3 (runNet.flow t (netRun 0 0 0 1 hv)) j = pshift 0 netTheta
  rw [run_flow 0 0 0 1 hv t, hsB t ht, hsC t ht, hsD t ht, run_angle hσ t, pshift_zero]
  fin_cases j
  · show ((((1 / 12 + t * 0 : ℝ) : AddCircle (1 : ℝ)), ((0 : ℝ) : AddCircle (1 : ℝ))) :
      KTorus) = netTheta
    rw [mul_zero, add_zero]
    rfl
  · rfl
  · rfl
  · rfl

/-- ★★★ **The carrier absent** (`A` removed by the preparation of the carrier, under the same
energy): no pointer has counted, at any flow time. -/
theorem absentStart_facts (j : Fin 4) {T : ℝ} (hT : 0 ≤ T) :
    absentStart ∈ runNet.readout.semantics.event (TickReadout.startFact j T 0) :=
  (run_facts (z := absentStart) j (D := fun _ => 0) continuous_const monotone_const rfl
    (absent_pointers j) hT).1 (by norm_num)

/-! ### What depends on what -/

/-- ★★★ **The network's dependences**, on the starts `runNet.starts`, by the flow time `18/5`:
`B` and `C` depend on `A`; `D` depends on `B`, on `C` and on `A`; `B` and `C` are unrelated;
no chain of feeds returns to its first pointer; and each of the four links is a feed. -/
theorem causal_network_dependence :
    runNet.readout.DependsOn runNet.starts 0 1 (18 / 5)
      ∧ runNet.readout.DependsOn runNet.starts 0 2 (18 / 5)
      ∧ runNet.readout.DependsOn runNet.starts 1 3 (18 / 5)
      ∧ runNet.readout.DependsOn runNet.starts 2 3 (18 / 5)
      ∧ runNet.readout.DependsOn runNet.starts 0 3 (18 / 5)
      ∧ runNet.readout.Unrelated runNet.starts 1 2 (18 / 5)
      ∧ (∀ i : Fin 4, ¬ Relation.TransGen (runNet.readout.Feeds runNet.starts) i i)
      ∧ runNet.readout.Feeds runNet.starts 0 1 ∧ runNet.readout.Feeds runNet.starts 0 2
      ∧ runNet.readout.Feeds runNet.starts 1 3 ∧ runNet.readout.Feeds runNet.starts 2 3 := by
  have mF : fullStart ∈ runNet.starts := netRun_mem_starts _ _ _ _ _
  have mB : onlyBStart ∈ runNet.starts := netRun_mem_starts _ _ _ _ _
  have mC : onlyCStart ∈ runNet.starts := netRun_mem_starts _ _ _ _ _
  have m0 : absentStart ∈ runNet.starts := netRun_mem_starts _ _ _ _ _
  have dF : ∀ j : Fin 4, runNet.readout.Displayed j fullStart (18 / 5) := fun j =>
    runNet.readout.displayed_of_count_succ j (N := 0) (fullStart_facts.2.2.2 j)
  have n0 : ∀ j : Fin 4, ¬ runNet.readout.Displayed j absentStart (18 / 5) := fun j =>
    runNet.readout.not_displayed_of_count_zero j (netRun_mem_rest _ _ _ _ _ j)
      (absentStart_facts j (by norm_num))
  obtain ⟨-, bB, bC, -⟩ := onlyBStart_facts
  obtain ⟨-, cB, cC, -⟩ := onlyCStart_facts
  have dBB : runNet.readout.Displayed 1 onlyBStart (18 / 5) :=
    runNet.readout.displayed_of_count_succ 1 (N := 0) bB
  have nBC : ¬ runNet.readout.Displayed 2 onlyBStart (18 / 5) :=
    runNet.readout.not_displayed_of_count_zero 2 (netRun_mem_rest _ _ _ _ _ 2) bC
  have nCB : ¬ runNet.readout.Displayed 1 onlyCStart (18 / 5) :=
    runNet.readout.not_displayed_of_count_zero 1 (netRun_mem_rest _ _ _ _ _ 1) cB
  have dCC : runNet.readout.Displayed 2 onlyCStart (18 / 5) :=
    runNet.readout.displayed_of_count_succ 2 (N := 0) cC
  have hAB : runNet.readout.DependsOn runNet.starts 0 1 (18 / 5) :=
    ⟨runNet.heldBy_A_B, ⟨_, mF, dF 1⟩, _, m0, n0 0⟩
  have hAC : runNet.readout.DependsOn runNet.starts 0 2 (18 / 5) :=
    ⟨runNet.heldBy_A_C, ⟨_, mF, dF 2⟩, _, m0, n0 0⟩
  have hBD : runNet.readout.DependsOn runNet.starts 1 3 (18 / 5) :=
    ⟨runNet.heldBy_B_D, ⟨_, mF, dF 3⟩, _, m0, n0 1⟩
  have hCD : runNet.readout.DependsOn runNet.starts 2 3 (18 / 5) :=
    ⟨runNet.heldBy_C_D, ⟨_, mF, dF 3⟩, _, m0, n0 2⟩
  have feed : ∀ {i j : Fin 4}, runNet.readout.HeldBy runNet.starts i j →
      runNet.readout.Feeds runNet.starts i j := fun {i j} h => by
    obtain ⟨u, h0, -, hd⟩ := dF j
    exact ⟨h, _, mF, u, h0, hd⟩
  exact ⟨hAB, hAC, hBD, hCD, hAB.trans hBD,
    ⟨⟨_, mF, dF 1, dF 2⟩, ⟨_, mB, dBB, nBC⟩, ⟨_, mC, nCB, dCC⟩, _, m0, n0 1, n0 2⟩,
    runNet.network_acyclic, feed runNet.heldBy_A_B, feed runNet.heldBy_A_C,
    feed runNet.heldBy_B_D, feed runNet.heldBy_C_D⟩

/-! ### Between the records: a time with `B` and `C` and no `D`, and the gaps -/

/-- The counts of the full run from its four displacements. -/
theorem fullStart_counts {T : ℝ} (hT : 0 ≤ T) :
    ((T / 4 ≤ 1 / 4 → fullStart ∈ runNet.readout.semantics.event (TickReadout.startFact 0 T 0))
        ∧ (1 / 4 < T / 4 → T / 4 ≤ 5 / 4 →
          fullStart ∈ runNet.readout.semantics.event (TickReadout.startFact 0 T 1)))
      ∧ ((runS 1 T ≤ 1 / 4 →
          fullStart ∈ runNet.readout.semantics.event (TickReadout.startFact 1 T 0))
        ∧ (1 / 4 < runS 1 T → runS 1 T ≤ 5 / 4 →
          fullStart ∈ runNet.readout.semantics.event (TickReadout.startFact 1 T 1)))
      ∧ ((runS 1 T ≤ 1 / 4 →
          fullStart ∈ runNet.readout.semantics.event (TickReadout.startFact 2 T 0))
        ∧ (1 / 4 < runS 1 T → runS 1 T ≤ 5 / 4 →
          fullStart ∈ runNet.readout.semantics.event (TickReadout.startFact 2 T 1)))
      ∧ ((runDD T ≤ 1 / 4 →
          fullStart ∈ runNet.readout.semantics.event (TickReadout.startFact 3 T 0))
        ∧ (1 / 4 < runDD T → runDD T ≤ 5 / 4 →
          fullStart ∈ runNet.readout.semantics.event (TickReadout.startFact 3 T 1))) := by
  have hn : 2 * (1 : ℝ) ^ 2 + 2 * (1 : ℝ) ^ 2 + 2 * (0 : ℝ) ^ 2 = 4 := by norm_num
  have hp := fun t : ℝ => loaded_pointers hn (netVec_ne_zero (by norm_num)) t
  exact ⟨run_facts (z := fullStart) 0 continuous_quarter monotone_quarter (by norm_num)
      (fun t _ => (hp t).1) hT,
    run_facts (z := fullStart) 1 (continuous_runS 1) (monotone_runS 1) (runS_zero 1)
      (fun t _ => (hp t).2.1) hT,
    run_facts (z := fullStart) 2 (continuous_runS 1) (monotone_runS 1) (runS_zero 1)
      (fun t _ => (hp t).2.2.1) hT,
    run_facts (z := fullStart) 3 continuous_runDD monotone_runDD runDD_zero
      (fun t _ => (hp t).2.2.2) hT⟩

/-- `D` has not moved while `B` has not passed a quarter turn. -/
theorem runDD_eq_zero_of_runS {t : ℝ} (h0 : 0 ≤ t) (h : runS 1 t ≤ 1 / 4) : runDD t = 0 :=
  intervalIntegral_eq_zero_of_Ico h0 fun u hu0 hu => by
    rw [runJ, runW_zero (runS_nonneg 1 hu0) ((monotone_runS 1 hu.le).trans h), zero_mul]

/-- `D` advances at most at the rate `1`. -/
theorem runDD_sub_le {a t : ℝ} (hat : a ≤ t) : runDD t - runDD a ≤ t - a := by
  have h := (primitive_bounds continuous_runJ hat (m := 0) (M := 1)
    (fun u _ _ => runJ_nonneg u) (fun u _ _ => runJ_le_one u)).2
  unfold runDD
  linarith

/-- ★★★ **A flow time at which `B` and `C` have counted and `D` has not**, in the full run. -/
theorem fullStart_between :
    ∃ t : ℝ, 5 / 2 ≤ t ∧ t ≤ 18 / 5
      ∧ fullStart ∈ runNet.readout.semantics.event (TickReadout.startFact 1 t 1)
      ∧ fullStart ∈ runNet.readout.semantics.event (TickReadout.startFact 2 t 1)
      ∧ fullStart ∈ runNet.readout.semantics.event (TickReadout.startFact 3 t 0) := by
  have hS0 : runS 1 (5 / 2) ≤ 1 / 4 := by
    have := runS_le 1 (t := 5 / 2) (by norm_num)
    linarith
  have hS1 := runS_ge 1 (t := 18 / 5) (by norm_num) (by norm_num)
  obtain ⟨t₀, ht₀, h₀⟩ : ∃ t₀ ∈ Icc (5 / 2 : ℝ) (18 / 5), runS 1 t₀ = 1 / 4 :=
    intermediate_value_Icc (by norm_num) (continuous_runS 1).continuousOn ⟨hS0, by linarith⟩
  obtain ⟨t₁, ht₁, h₁⟩ : ∃ t₁ ∈ Icc t₀ (18 / 5 : ℝ), runS 1 t₁ = 3 / 10 :=
    intermediate_value_Icc ht₀.2 (continuous_runS 1).continuousOn
      ⟨by rw [h₀]; norm_num, by linarith⟩
  have hgap := (primitive_bounds (continuous_runRate 1) ht₁.1 (m := 33 / 100) (M := 1 / 3)
    (fun u hu0 hu => by
      have := runRate_plateau 1 (u := u) (by linarith [ht₀.1]) (by linarith [ht₁.2])
      linarith)
    (fun u _ _ => by
      have := runRate_le 1 u
      linarith)).1
  have hgap' : 33 / 100 * (t₁ - t₀) ≤ runS 1 t₁ - runS 1 t₀ := hgap
  rw [h₀, h₁] at hgap'
  have hD0 : runDD t₀ = 0 := runDD_eq_zero_of_runS (by linarith [ht₀.1]) h₀.le
  have hD1 := runDD_sub_le ht₁.1
  have ht₁0 : (0 : ℝ) ≤ t₁ := by linarith [ht₀.1, ht₁.1]
  obtain ⟨-, hB, hC, hD⟩ := fullStart_counts ht₁0
  exact ⟨t₁, by linarith [ht₀.1, ht₁.1], ht₁.2, hB.2 (by rw [h₁]; norm_num) (by rw [h₁]; norm_num),
    hC.2 (by rw [h₁]; norm_num) (by rw [h₁]; norm_num), hD.1 (by linarith)⟩

theorem netTheta_shift_not_disp {d : ℝ} (h0 : 0 ≤ d) (h1 : d ≤ 1 / 4) :
    pshift d netTheta ∉ displayArc := by
  show ¬ rep (((1 / 12 : ℝ) : AddCircle (1 : ℝ)) + ((d : ℝ) : AddCircle (1 : ℝ)))
    ∈ Ioc (2 * shearWidth 2) (1 - shearWidth 2)
  rw [← AddCircle.coe_add, rep_coe_of_mem_Ioc ⟨by linarith, by linarith⟩, shearWidth_two]
  intro h
  linarith [h.1]

theorem netTheta_shift_disp {d : ℝ} (h0 : 1 / 4 < d) (h1 : d ≤ 3 / 4) :
    pshift d netTheta ∈ displayArc := by
  show rep (((1 / 12 : ℝ) : AddCircle (1 : ℝ)) + ((d : ℝ) : AddCircle (1 : ℝ)))
    ∈ Ioc (2 * shearWidth 2) (1 - shearWidth 2)
  rw [← AddCircle.coe_add, rep_coe_of_mem_Ioc ⟨by linarith, by linarith⟩, shearWidth_two]
  constructor <;> linarith

/-- Where the pointers of the full run are, in terms of the displaying sets. -/
theorem fullStart_disp_iff (t : ℝ) :
    (runNet.dynamics.flow t fullStart ∈ runNet.readout.disp 0
        ↔ pshift (t / 4) netTheta ∈ displayArc)
      ∧ (runNet.dynamics.flow t fullStart ∈ runNet.readout.disp 1
        ↔ pshift (runS 1 t) netTheta ∈ displayArc)
      ∧ (runNet.dynamics.flow t fullStart ∈ runNet.readout.disp 3
        ↔ pshift (runDD t) netTheta ∈ displayArc) := by
  have hn : 2 * (1 : ℝ) ^ 2 + 2 * (1 : ℝ) ^ 2 + 2 * (0 : ℝ) ^ 2 = 4 := by norm_num
  obtain ⟨h0, h1, -, h3⟩ := loaded_pointers hn (netVec_ne_zero (by norm_num)) t
  refine ⟨?_, ?_, ?_⟩
  · show towerPointers 6 3 (runNet.flow t fullStart) 0 ∈ displayArc ↔ _
    rw [show towerPointers 6 3 (runNet.flow t fullStart) 0 = _ from h0]
  · show towerPointers 6 3 (runNet.flow t fullStart) 1 ∈ displayArc ↔ _
    rw [show towerPointers 6 3 (runNet.flow t fullStart) 1 = _ from h1]
  · show towerPointers 6 3 (runNet.flow t fullStart) 3 ∈ displayArc ↔ _
    rw [show towerPointers 6 3 (runNet.flow t fullStart) 3 = _ from h3]
    rfl

/-- ★★★ **The gaps between the first displays** in the full run: `A` first displays by the flow
time `5/4`; `B` not before `5/2`; `D` not before a quarter of a unit after `B`. -/
theorem fullStart_firstDisplay_gaps :
    runNet.readout.firstDisplay 0 fullStart ≤ 5 / 4
      ∧ 5 / 2 ≤ runNet.readout.firstDisplay 1 fullStart
      ∧ runNet.readout.firstDisplay 1 fullStart + 1 / 4
        ≤ runNet.readout.firstDisplay 3 fullStart := by
  have hS1a := runS_ge 1 (t := 18 / 5) (by norm_num) (by norm_num)
  have hS1b := runS_le 1 (t := 18 / 5) (by norm_num)
  have memB : (18 / 5 : ℝ) ∈ {u : ℝ | 0 ≤ u ∧ runNet.dynamics.flow u fullStart
      ∈ runNet.readout.disp 1} :=
    ⟨by norm_num, (fullStart_disp_iff _).2.1.2 (netTheta_shift_disp (by linarith) (by linarith))⟩
  have hBlow : ∀ u : ℝ, 0 ≤ u → runNet.dynamics.flow u fullStart ∈ runNet.readout.disp 1 →
      1 / 4 < runS 1 u := fun u hu0 hd => by
    by_contra hc
    exact netTheta_shift_not_disp (runS_nonneg 1 hu0) (not_lt.1 hc)
      ((fullStart_disp_iff u).2.1.1 hd)
  have hτB : 5 / 2 ≤ runNet.readout.firstDisplay 1 fullStart :=
    le_csInf ⟨_, memB⟩ fun u hu => by
      by_contra hc
      have h1 := hBlow u hu.1 hu.2
      rcases le_total u (7 / 4) with h | h
      · rw [runS_early 1 hu.1 h] at h1
        norm_num at h1
      · have := runS_le 1 h
        linarith [not_le.1 hc]
  have hτB' : runNet.readout.firstDisplay 1 fullStart ≤ 18 / 5 :=
    csInf_le ⟨0, fun _ hu => hu.1⟩ memB
  have hSbefore : ∀ v : ℝ, 0 ≤ v → v < runNet.readout.firstDisplay 1 fullStart →
      runS 1 v ≤ 1 / 4 := fun v hv0 hv => by
    by_contra hc
    have hle : runS 1 v ≤ 3 / 4 := by
      rcases le_total v (7 / 4) with h | h
      · rw [runS_early 1 hv0 h]
        norm_num
      · have := runS_le 1 h
        linarith
    have hmem : v ∈ {u : ℝ | 0 ≤ u ∧ runNet.dynamics.flow u fullStart
        ∈ runNet.readout.disp 1} :=
      ⟨hv0, (fullStart_disp_iff v).2.1.2 (netTheta_shift_disp (not_le.1 hc) hle)⟩
    exact absurd (csInf_le ⟨0, fun _ hu => hu.1⟩ hmem) (not_le.2 hv)
  have hτ0 : (0 : ℝ) ≤ runNet.readout.firstDisplay 1 fullStart := by linarith
  have hDτ : runDD (runNet.readout.firstDisplay 1 fullStart) = 0 :=
    intervalIntegral_eq_zero_of_Ico hτ0 fun u hu0 hu => by
      rw [runJ, runW_zero (runS_nonneg 1 hu0) (hSbefore u hu0 hu), zero_mul]
  obtain ⟨d3a, -⟩ := runDD_late
  obtain ⟨tm, htm, hm⟩ : ∃ tm ∈ Icc (0 : ℝ) (18 / 5), runDD tm = 3 / 10 :=
    intermediate_value_Icc (by norm_num) continuous_runDD.continuousOn
      ⟨by rw [runDD_zero]; norm_num, by linarith⟩
  have memD : tm ∈ {u : ℝ | 0 ≤ u ∧ runNet.dynamics.flow u fullStart
      ∈ runNet.readout.disp 3} :=
    ⟨htm.1, (fullStart_disp_iff tm).2.2.2 (netTheta_shift_disp (by rw [hm]; norm_num)
      (by rw [hm]; norm_num))⟩
  refine ⟨csInf_le ⟨0, fun _ hu => hu.1⟩ ⟨by norm_num, (fullStart_disp_iff _).1.2
    (netTheta_shift_disp (by norm_num) (by norm_num))⟩, hτB, le_csInf ⟨_, memD⟩ fun u hu => ?_⟩
  by_contra hc
  have hlt := not_le.1 hc
  have hDu : runDD u ≤ 1 / 4 := by
    rcases le_total u (runNet.readout.firstDisplay 1 fullStart) with h | h
    · have := monotone_runDD h
      have h' : runDD u ≤ runDD (runNet.readout.firstDisplay 1 fullStart) := this
      rw [hDτ] at h'
      linarith
    · have := runDD_sub_le h
      linarith
  have h0D : 0 ≤ runDD u := by
    have := monotone_runDD hu.1
    rwa [runDD_zero] at this
  exact netTheta_shift_not_disp h0D hDu ((fullStart_disp_iff u).2.2.1 hu.2)

end CSD.RecordLayer

end
