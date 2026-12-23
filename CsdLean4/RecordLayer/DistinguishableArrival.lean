/-
Copyright (c) 2026 Zayn Blore. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zayn Blore
-/
module

public import CsdLean4.RecordLayer.OperationalInfluence
public import CsdLean4.RecordLayer.UnifiedCausalArrival
public import CsdLean4.RecordLayer.UnifiedRecordHistoryBridge

/-!
# Distinguishable arrival: the earliest time at a fixed resolution, and at a record

**Category:** 7-SigmaLayer (the record layer). BACKLOG #445, RS5 ("Operational information
transfer"), tasks 3, 6, 7, 8 and 11. `RecordLayer/OperationalInfluence.lean` defines the
earliest time `detectTime δ r` at which the difference `δ` of two pointer displacements
reaches a resolution `r`. This module evaluates it where the corpus has both an upper and a
lower bound for a response, and gives the corresponding notion for records, which are counts.

**The displacement of a pointer** (the arena of two site pointers, #361 and #362). The two
preparations are a carrier's ray and the same ray after a kick that is the identity off a set
`Y` of sites. The receiver is the second pointer, at the site `k`. `kickResponse` is the
difference of its displacements in the two runs, a function of the flow time.

* ★★ `le_detectTime_kickResponse`: **not before.** With `d` steps of growth from the
  receiver's site missing the kick's sites, and `t₀ ≥ 0` so small that
  `4 |g₂| |h'(χ)| (2 ‖H‖ t₀)^d / d! · t₀ < r`, the earliest time at the resolution `r` is at
  least `t₀`. The bound is the propagation bound of #361.
* ★★★ `detectTime_arrival_mem_Icc`: **the arrival from the neighbouring site, in a window.**
  For the carrier and the sign kick of #362, any `t₁ ≥ 0` with `8 ‖H‖² t₁ ≤ |J|` and
  `r ≤ |g₂| |h'(χ)| |J| t₁²`: the earliest time is in `[r / (4 |g₂| |h'(χ)|), t₁]`.
* ★★ `tendsto_detectTime_arrival_zero`: for that carrier and kick the earliest time tends to
  `0` with the resolution. A time of arrival exists only at a fixed resolution.

**Records** (any tick readout). A record is a count of a pointer, a fact of one run. Two runs
are distinguished at `T` when their counts at `T` are not equal.

* `IsTickCount.zero_of_le`, `IsTickCount.not_zero_of_ge`;
* `CountsAgree`, `recordDiffTime`, ★★ `recordDiffTime_mem_Icc`: if one run counts `0` at `t₀`
  and `1` at `t₁` and the other counts `0` at `t₁`, the earliest time at which the counts
  are not equal is in `[t₀, t₁]`;
* `TickReadout.diffTime`, `TickReadout.RecordArrives`, ★★★ `TickReadout.recordArrives_of_facts`:
  the same for the recorded facts of a tick readout, with the two facts at `t₁` excluding
  each other, both counts `0` up to `t₀`, and the count of the run that received never `0`
  again after `t₁`.

## Exact scope

* **The displacement-level arrival is not a record.** The response of #362 is of the order
  `t²` and far below a tick at the times where its lower bound holds. `detectTime` for it is
  the time at which a reader of the pointer's angle with the resolution `r` could tell the two
  runs apart. No such reader is on that arena.
* **Distance one for the window.** The two-sided statement is for the kick at the site next to
  the receiver's. For a kick `d` sites away only the lower bound is proved.
* **The lower bound is a suppression bound.** It says the resolution is not reached before
  `t₀`; it is not an exact cone. As `r → 0` the earliest time tends to `0` at distance one.
* **The window needs `r` small**: `r ≤ |g₂| |h'(χ)| |J| t₁²` with `8 ‖H‖² t₁ ≤ |J|`, so
  `r ≤ |g₂| |h'(χ)| |J|³ / (64 ‖H‖⁴)`.
* **The kick is an intervention assumed** (UA-14), a change of the initial ray. Times are flow
  times (UA-7). The sites and their adjacency are supplied (UA-8): the lower bound uses them,
  the definition of `detectTime` does not.
* **A record's persistence here is that of a history.** "Never `0` again" holds because a tick
  is a past event of the orbit. That the pointer stays displayed is a separate statement and
  is not made here.
* **`recordDiffTime` compares counts at equal flow times** of the two runs.

References: `specs/BACKLOG.md` #445 (RS5), #361, #362; `specs/unified-record-spacetime-plan.md`
(UA-7, UA-8, UA-14, UO-15); `RecordLayer/OperationalInfluence.lean` (`detectTime`,
`le_detectTime`, `detectTime_le`, `tendsto_detectTime_zero`);
`RecordLayer/UnifiedCausalOrder.lean` (`abs_diracTwoKickResponseSnd_le`);
`RecordLayer/UnifiedCausalArrival.lean` (`le_abs_diracTwoKickResponseSnd`,
`diracTwoKickResponseSnd_ne_zero`, `arrivalRay`, `siteSignKick`);
`RecordLayer/UnifiedDiracClockTicks.lean` (`HasTicks`, `IsTickCount`);
`RecordLayer/UnifiedRecordHistoryBridge.lean` (`TickReadout`, `mem_event_startFact`);
`specs/future-work.md`.
-/

@[expose] public section

noncomputable section

open CSD.CV CSD.LF4 CSD.SigmaLayer Projectivization Matrix.UnitaryGroup MeasureTheory
open NormedSpace Set
open scoped Manifold ContDiff Matrix Matrix.Norms.L2Operator LinearAlgebra.Projectivization
open scoped Topology

namespace CSD.RecordLayer

/-! ### The earliest time for a pointer's displacement -/

section Kick

variable {M : ℕ} {f h : ℝ → ℝ} (J μ g₁ g₂ : ℝ) (j k : ZMod (M + 1))
  (hf : Function.Periodic f 1) (hh : Function.Periodic h 1)

/-- **The response of the second pointer to a kick**, as a function of the flow time: its
displacement in the run from the kicked ray less its displacement in the run from the ray. -/
def kickResponse (φ χ : AddCircle (1 : ℝ)) (W : Matrix.unitaryGroup (ZMod (M + 1) × Fin 2) ℂ)
    (p : GenArena (ZMod (M + 1) × Fin 2)) (t : ℝ) : ℝ :=
  diracTwoShiftSnd J μ g₁ g₂ j k hf hh φ χ (arenaKick W p) t
    - diracTwoShiftSnd J μ g₁ g₂ j k hf hh φ χ p t

/-- ★★ **Not before.** A kick that is the identity off `Y`, with `d` steps of growth from the
receiver's site missing `Y`. If `4 |g₂| |h'(χ)| (2 ‖H‖ t₀)^d / d! · t₀ < r` and the resolution
`r` is reached at some time, the earliest such time is at least `t₀`. -/
theorem le_detectTime_kickResponse {Y : Finset (ZMod (M + 1))}
    {W : Matrix.unitaryGroup (ZMod (M + 1) × Fin 2) ℂ} (hW : IdOffOn Prod.fst Y W.val) {d : ℕ}
    (hcone : Disjoint (growIter {k} d) Y) (φ χ : AddCircle (1 : ℝ))
    (p : GenArena (ZMod (M + 1) × Fin 2)) {r t₀ : ℝ}
    (hne : (detectSet (kickResponse J μ g₁ g₂ j k hf hh φ χ W p) r).Nonempty)
    (hsmall : 4 * |g₂| * |hh.deriv_periodic.lift χ|
      * ((2 * ‖diracTwoH J μ g₁ g₂ j k hf hh φ χ‖ * t₀) ^ d / d.factorial) * t₀ < r) :
    t₀ ≤ detectTime (kickResponse J μ g₁ g₂ j k hf hh φ χ W p) r := by
  refine le_detectTime hne fun s hs hlt => ?_
  have hle := abs_diracTwoKickResponseSnd_le J μ g₁ g₂ j k hf hh hW hcone φ χ p hs
  have hpow : (2 * ‖diracTwoH J μ g₁ g₂ j k hf hh φ χ‖ * s) ^ d
      ≤ (2 * ‖diracTwoH J μ g₁ g₂ j k hf hh φ χ‖ * t₀) ^ d :=
    pow_le_pow_left₀ (by positivity)
      (mul_le_mul_of_nonneg_left hlt.le (by positivity)) d
  have ht₀ : 0 ≤ t₀ := hs.trans hlt.le
  have hfac : (0 : ℝ) < d.factorial := by exact_mod_cast d.factorial_pos
  have hdiv : (2 * ‖diracTwoH J μ g₁ g₂ j k hf hh φ χ‖ * s) ^ d / d.factorial
      ≤ (2 * ‖diracTwoH J μ g₁ g₂ j k hf hh φ χ‖ * t₀) ^ d / d.factorial :=
    div_le_div_of_nonneg_right hpow hfac.le
  have hmono : 4 * |g₂| * |hh.deriv_periodic.lift χ|
        * ((2 * ‖diracTwoH J μ g₁ g₂ j k hf hh φ χ‖ * s) ^ d / d.factorial) * s
      ≤ 4 * |g₂| * |hh.deriv_periodic.lift χ|
        * ((2 * ‖diracTwoH J μ g₁ g₂ j k hf hh φ χ‖ * t₀) ^ d / d.factorial) * t₀ :=
    mul_le_mul (mul_le_mul_of_nonneg_left hdiv (by positivity)) hlt.le hs (by positivity)
  exact (hle.trans hmono).trans_lt hsmall

/-- The site next to the receiver's is not reached by zero steps of growth. -/
theorem disjoint_growIter_zero_pred (hk : k - 1 ≠ k + 1) :
    Disjoint (growIter ({k} : Finset (ZMod (M + 1))) 0) {k - 1} := by
  refine Finset.disjoint_singleton.2 fun e => hk ?_
  have h0 : (1 : ZMod (M + 1)) = 0 := by
    have := congrArg (fun z => k - z) e
    simpa using this.symm
  rw [sub_eq_add_neg, h0, neg_zero, add_zero]

/-- ★★★ **The arrival from the neighbouring site, in a window.** The carrier `arrivalRay k` and
the sign kick at the site `k − 1`. For `g₂ h'(χ) ≠ 0`, a time `t₁ ≥ 0` with `8 ‖H‖² t₁ ≤ |J|`
and a resolution `0 < r ≤ |g₂| |h'(χ)| |J| t₁²`, the earliest time at which the second
pointer's displacements differ by `r` is in `[r / (4 |g₂| |h'(χ)|), t₁]`. -/
theorem detectTime_arrival_mem_Icc (hk : k - 1 ≠ k + 1) (hg : g₂ ≠ 0)
    (φ χ : AddCircle (1 : ℝ)) (hχ : hh.deriv_periodic.lift χ ≠ 0) {r t₁ : ℝ} (ht₁ : 0 ≤ t₁)
    (hsmall : 8 * ‖diracTwoH J μ g₁ g₂ j k hf hh φ χ‖ ^ 2 * t₁ ≤ |J|)
    (hr : r ≤ |g₂| * |hh.deriv_periodic.lift χ| * |J| * t₁ ^ 2) :
    detectTime (kickResponse J μ g₁ g₂ j k hf hh φ χ (siteSignKick Prod.fst (k - 1))
        (arrivalRay k)) r
      ∈ Icc (r / (4 * |g₂| * |hh.deriv_periodic.lift χ|)) t₁ := by
  have ha : 0 < |g₂| * |hh.deriv_periodic.lift χ| := mul_pos (abs_pos.2 hg) (abs_pos.2 hχ)
  have hlow := le_abs_diracTwoKickResponseSnd J μ g₁ g₂ j k hf hh hk φ χ ht₁
  have hmem : r ≤ |kickResponse J μ g₁ g₂ j k hf hh φ χ (siteSignKick Prod.fst (k - 1))
      (arrivalRay k) t₁| := by
    refine le_trans ?_ hlow
    have h1 : |J| / 2 ≤ |J| - 4 * ‖diracTwoH J μ g₁ g₂ j k hf hh φ χ‖ ^ 2 * t₁ := by
      linarith
    have h2 : 0 ≤ 2 * |g₂| * |hh.deriv_periodic.lift χ| * t₁ ^ 2 := by positivity
    have h3 := mul_le_mul_of_nonneg_left h1 h2
    have e : 2 * |g₂| * |hh.deriv_periodic.lift χ| * t₁ ^ 2 * (|J| / 2)
        = |g₂| * |hh.deriv_periodic.lift χ| * |J| * t₁ ^ 2 := by ring
    linarith
  refine ⟨?_, detectTime_le ht₁ hmem⟩
  refine le_detectTime ⟨t₁, ht₁, hmem⟩ fun s hs hlt => ?_
  have hle := abs_diracTwoKickResponseSnd_le J μ g₁ g₂ j k hf hh
    (idOffOn_siteSignKick Prod.fst (k - 1)) (disjoint_growIter_zero_pred k hk) φ χ
    (arrivalRay k) hs
  rw [pow_zero, Nat.factorial_zero, Nat.cast_one, div_one, mul_one] at hle
  have h4 : 0 < 4 * |g₂| * |hh.deriv_periodic.lift χ| := by positivity
  rw [lt_div_iff₀ h4] at hlt
  refine hle.trans_lt ?_
  linarith

/-- ★★ **The time of arrival needs the resolution.** For the carrier and kick of
`detectTime_arrival_mem_Icc` with `J ≠ 0`, the earliest time at which the second pointer's
displacements differ by `r` tends to `0` as `r` does. -/
theorem tendsto_detectTime_arrival_zero (hk : k - 1 ≠ k + 1) (hg : g₂ ≠ 0) (hJ : J ≠ 0)
    (φ χ : AddCircle (1 : ℝ)) (hχ : hh.deriv_periodic.lift χ ≠ 0) :
    Filter.Tendsto (detectTime (kickResponse J μ g₁ g₂ j k hf hh φ χ
        (siteSignKick Prod.fst (k - 1)) (arrivalRay k))) (𝓝[>] 0) (𝓝 0) := by
  refine tendsto_detectTime_zero fun ε hε => ?_
  have hJ0 : 0 < |J| := abs_pos.2 hJ
  have hden : 0 < 8 * ‖diracTwoH J μ g₁ g₂ j k hf hh φ χ‖ ^ 2 + 1 := by positivity
  have ht0 : 0 < min (ε / 2) (|J| / (8 * ‖diracTwoH J μ g₁ g₂ j k hf hh φ χ‖ ^ 2 + 1)) :=
    lt_min (by linarith) (div_pos hJ0 hden)
  refine ⟨_, ht0, (min_le_left _ _).trans_lt (by linarith), ?_⟩
  refine diracTwoKickResponseSnd_ne_zero J μ g₁ g₂ j k hf hh hk hg φ χ hχ ht0 ?_
  have h1 : min (ε / 2) (|J| / (8 * ‖diracTwoH J μ g₁ g₂ j k hf hh φ χ‖ ^ 2 + 1))
      ≤ |J| / (8 * ‖diracTwoH J μ g₁ g₂ j k hf hh φ χ‖ ^ 2 + 1) := min_le_right _ _
  have h2 : 4 * ‖diracTwoH J μ g₁ g₂ j k hf hh φ χ‖ ^ 2
        * (|J| / (8 * ‖diracTwoH J μ g₁ g₂ j k hf hh φ χ‖ ^ 2 + 1)) < |J| := by
    rw [← mul_div_assoc, div_lt_iff₀ hden]
    nlinarith [sq_nonneg ‖diracTwoH J μ g₁ g₂ j k hf hh φ χ‖]
  exact (mul_le_mul_of_nonneg_left h1 (by positivity)).trans_lt h2

end Kick

/-! ### The earliest time at which two records differ -/

section Counts

variable {X : Type*} {rest disp : Set X} {γ γ' : ℝ → X}

/-- A history that has counted `0` at `T` had counted `0` at every earlier time. -/
theorem IsTickCount.zero_of_le {T T' : ℝ} (h : IsTickCount rest disp γ T 0) (hT : T' ≤ T) :
    IsTickCount rest disp γ T' 0 :=
  ⟨hasTicks_zero rest disp γ T', fun h1 => h.2 (h1.mono_time hT)⟩

/-- A history that has counted a positive number at `T` has not counted `0` at any later
time. -/
theorem IsTickCount.not_zero_of_ge {T T' : ℝ} {N : ℕ} (h : IsTickCount rest disp γ T (N + 1))
    (hT : T ≤ T') : ¬ IsTickCount rest disp γ T' 0 := fun h0 =>
  h0.2 ((h.1.mono_count (Nat.le_add_left 1 N)).mono_time hT)

/-- **Two histories have the same count at `T`.** -/
def CountsAgree (rest disp : Set X) (γ γ' : ℝ → X) (T : ℝ) : Prop :=
  ∃ N, IsTickCount rest disp γ T N ∧ IsTickCount rest disp γ' T N

/-- **The earliest time at which two histories' counts are not equal**: the infimum of the
times `T ≥ 0` at which they do not have the same count. -/
def recordDiffTime (rest disp : Set X) (γ γ' : ℝ → X) : ℝ :=
  sInf {T | 0 ≤ T ∧ ¬ CountsAgree rest disp γ γ' T}

/-- ★★ **The earliest time at which two records differ, in a window.** One history has counted
`0` at `t₀` and `1` at `t₁ ≥ 0`; the other has counted `0` at `t₁`. Then `t₀ ≤ t₁` and the
earliest time at which the counts are not equal is in `[t₀, t₁]`. -/
theorem recordDiffTime_mem_Icc {t₀ t₁ : ℝ} (h1 : 0 ≤ t₁)
    (hA0 : IsTickCount rest disp γ t₀ 0) (hA1 : IsTickCount rest disp γ t₁ 1)
    (hB : IsTickCount rest disp γ' t₁ 0) :
    t₀ ≤ t₁ ∧ recordDiffTime rest disp γ γ' ∈ Icc t₀ t₁ := by
  have h01 : t₀ ≤ t₁ := by
    by_contra hlt
    exact absurd ((hA0.zero_of_le (not_le.1 hlt).le).unique hA1) (by norm_num)
  have hmem : t₁ ∈ {T | 0 ≤ T ∧ ¬ CountsAgree rest disp γ γ' T} := by
    refine ⟨h1, ?_⟩
    rintro ⟨N, hN, hN'⟩
    have e1 := hN.unique hA1
    have e2 := hN'.unique hB
    omega
  refine ⟨h01, le_csInf ⟨t₁, hmem⟩ fun T hT => ?_, csInf_le ⟨0, fun _ hs => hs.1⟩ hmem⟩
  by_contra hlt
  exact hT.2 ⟨0, hA0.zero_of_le (not_le.1 hlt).le,
    hB.zero_of_le ((not_le.1 hlt).le.trans h01)⟩

end Counts

/-! ### The same for the recorded facts of a tick readout -/

namespace TickReadout

variable {X : Type*} [TopologicalSpace X] [MeasurableSpace X] [OpensMeasurableSpace X]
  {D : ConstraintDynamics X} {ι : Type*} (A : TickReadout D ι)

/-- **The earliest flow time at which the counts of pointer `i` in the runs from `z` and `z'`
are not equal.** -/
def diffTime (i : ι) (z z' : X) : ℝ :=
  recordDiffTime (A.rest i) (A.disp i) (fun s => D.flow s z) (fun s => D.flow s z')

/-- **A record arrives at pointer `i` in the run from `z` and not in the run from `z'`**, in
the window `[t₀, t₁]`:

* at `t₁` "counted `1`" is a recorded fact of the run from `z` and "counted `0`" of the run
  from `z'`, and neither fact holds of the other run;
* up to `t₀` both runs have counted `0`;
* from `t₁` on the run from `z` has not counted `0`;
* the earliest time at which the two counts are not equal is in `[t₀, t₁]`. -/
def RecordArrives (i : ι) (z z' : X) (t₀ t₁ : ℝ) : Prop :=
  z ∈ A.semantics.event (startFact i t₁ 1) ∧ z' ∈ A.semantics.event (startFact i t₁ 0)
    ∧ z' ∉ A.semantics.event (startFact i t₁ 1) ∧ z ∉ A.semantics.event (startFact i t₁ 0)
    ∧ (∀ T, T ≤ t₀ → z ∈ A.semantics.event (startFact i T 0)
        ∧ z' ∈ A.semantics.event (startFact i T 0))
    ∧ (∀ T, t₁ ≤ T → z ∉ A.semantics.event (startFact i T 0))
    ∧ A.diffTime i z z' ∈ Icc t₀ t₁

/-- ★★★ **Three recorded facts make an arrival.** If "counted `0` at `t₀`" and "counted `1` at
`t₁`" are recorded facts of the run from `z`, and "counted `0` at `t₁`" of the run from `z'`,
with `t₁ ≥ 0`, then a record arrives at the pointer in the run from `z` and not in the run
from `z'`, in the window `[t₀, t₁]`. -/
theorem recordArrives_of_facts (i : ι) {z z' : X} {t₀ t₁ : ℝ} (h1 : 0 ≤ t₁)
    (hA0 : z ∈ A.semantics.event (startFact i t₀ 0))
    (hA1 : z ∈ A.semantics.event (startFact i t₁ 1))
    (hB : z' ∈ A.semantics.event (startFact i t₁ 0)) : A.RecordArrives i z z' t₀ t₁ := by
  have a0 := (A.mem_event_startFact i t₀ 0 z).1 hA0
  have a1 := (A.mem_event_startFact i t₁ 1 z).1 hA1
  have b0 := (A.mem_event_startFact i t₁ 0 z').1 hB
  obtain ⟨h01, hwin⟩ := recordDiffTime_mem_Icc h1 a0 a1 b0
  refine ⟨hA1, hB, fun h => ?_, fun h => ?_, fun T hT => ⟨?_, ?_⟩, fun T hT h => ?_, hwin⟩
  · exact absurd (((A.mem_event_startFact i t₁ 1 z').1 h).unique b0) (by norm_num)
  · exact absurd (((A.mem_event_startFact i t₁ 0 z).1 h).unique a1) (by norm_num)
  · exact (A.mem_event_startFact i T 0 z).2 (a0.zero_of_le hT)
  · exact (A.mem_event_startFact i T 0 z').2 (b0.zero_of_le (hT.trans h01))
  · exact a1.not_zero_of_ge hT ((A.mem_event_startFact i T 0 z).1 h)

end TickReadout

end CSD.RecordLayer

end
