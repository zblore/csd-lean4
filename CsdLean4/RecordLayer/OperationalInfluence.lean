/-
Copyright (c) 2026 Zayn Blore. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zayn Blore
-/
module

public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Mathlib.Topology.Order.Compact
public import Mathlib.Topology.Order.IntermediateValue
public import Mathlib.Topology.MetricSpace.Pseudo.Defs

/-!
# Operational influence: what a remote intervention does, in six separate senses

**Category:** 7-SigmaLayer (the record layer). BACKLOG #445, RS5 ("Operational information
transfer"), tasks 1 to 8 and 11 at the level of two runs of one dynamics. The instances are in
`RecordLayer/DistinguishableArrival.lean` and `RecordLayer/RecordTransmission.lean`.

Two preparations of one arena are run under one flow. The receiver, the background, the
readout and the Hamiltonian are the same in both runs; only the start differs. This module
names six things that can then be said about the two runs at the receiver, and proves which
of them follow from which.

1. `Disturbed`: the two states differ.
2. `ExpectationChanged`: an observable read at the receiver differs by at least `η`.
3. `Displaced`: the receiver's pointer displacements differ by at least the resolution `r`.
4. `Crossed`: one displacement is at or below `a`, the other at or above `b` (a threshold
   band `a < b`).
5. `StableRecord`: the crossing holds over a whole stretch of time.
6. A response of a second apparatus: `Displaced` for a second pointer.

**Implications proved.**

* `StableRecord.crossed`, `Crossed.displaced`: 5 ⟹ 4 ⟹ 3 at the resolution `b − a`.
* ★★ `exists_expectationChanged_of_displaced`: 3 ⟹ 2 at an earlier time. If the pointer's
  displacement is `c ∫₀ᵗ G`, a difference of `r` at `t` needs a difference of the observable
  of at least `r / (|c| t)` at some time of `[0, t]`.
* `ExpectationChanged.disturbed`: 2 ⟹ 1.
* ★★ `disturbed_iff_of_injective`: for an injective flow, 1 holds at every time or at none.
  So the disturbance of the state has no time of arrival.
* ★★ `le_abs_gated_response`: 5 ⟹ 6 **under a stated coupling**. A second pointer is driven
  through a window of the first pointer's displacement, shut above `b` and open below `a`.
  Over a stretch where the record is stable the second pointer of the run that crossed does
  not move, and the other moves by at least `|c₂| κ (t₂ − t₁)`, `κ` a lower bound of the
  driven observable.

**Implications that fail** (examples on the line, not physical models).

* `exists_disturbed_not_expectationChanged`: 1 without 2;
* ★ `abs_displacement_sub_le`: 2 without 3 before the time `r / (|c| ε)`: a difference of the
  observable of at most `ε` displaces the pointer by at most `|c| ε t`;
* `exists_displaced_not_crossed`: 3 without 4;
* `exists_crossed_not_stable`: 4 without 5.

**A fixed resolution and the earliest time.** `detectTime δ r` is the infimum of the times
`t ≥ 0` at which the difference `δ` of the two displacements is at least `r` in size.

* `detectTime_le`, `le_detectTime`, `detectTime_nonneg`, `detectTime_mono`;
* ★★ `abs_detectTime_eq`: for a continuous difference that starts below `r` and reaches it,
  the infimum is attained, it is positive, the difference there is exactly `r` in size, and
  before it the difference is below `r`;
* ★★★ `detectTime_mem_Icc_of_margin`: **reception with a margin.** If the difference stays
  below `r − η` before `t₀` and reaches `r + η` at `t₁`, every run whose difference is within
  `η` of it has its earliest time in `[t₀, t₁]`;
* ★★ `tendsto_detectTime_zero`: **the time needs the resolution.** If the difference is
  non-zero at arbitrarily small positive times, the earliest time tends to `0` with `r`.

## Exact scope

* **Two runs of one dynamics, as functions of time.** Nothing here is a Hamiltonian flow;
  the instances supply that. The pointer's displacement is taken to be a multiple of a time
  integral of an observable, which is what the arenas of the corpus give.
* **The counterexamples are functions on the line.** They show that the definitions are
  independent, not that a physical arena realises each failure.
* **5 ⟹ 6 is conditional on the coupling.** Without the window and a driven observable of one
  sign a stable record moves nothing else (`c₂ = 0` is allowed by the definitions).
* **No space.** None of the six notions mentions a place. Where the receiver is, and how far
  from the source, enters only through the instances' bounds (task 11).
* **`detectTime` of an empty set of times is `0`** (the infimum of the empty set in `ℝ`).
  Every statement that uses its value assumes that the resolution is reached.

References: `specs/BACKLOG.md` #445 (RS5); `specs/unified-record-spacetime-plan.md` (UA-7,
UA-14); `RecordLayer/UnifiedCausalOrder.lean`, `RecordLayer/UnifiedCausalArrival.lean`,
`RecordLayer/UnifiedMessengerInfluence.lean` (the displacement as an integral of an
occupancy); `RecordLayer/UnifiedReleasedStamp.lean` (a pointer driven through a window of
another pointer's angle); `specs/future-work.md`.
-/

@[expose] public section

noncomputable section

open MeasureTheory Set
open scoped Topology

namespace CSD.RecordLayer

/-! ### The six notions -/

section Notions

variable {X : Type*}

/-- **Mathematical disturbance**: the two runs are in different states at `t`. -/
def Disturbed (γ γ' : ℝ → X) (t : ℝ) : Prop := γ t ≠ γ' t

/-- **A change in expectation**: the observable `G` differs by at least `η` between the two
runs at `t`. -/
def ExpectationChanged (G : X → ℝ) (γ γ' : ℝ → X) (η t : ℝ) : Prop :=
  η ≤ |G (γ t) - G (γ' t)|

/-- **A pointer displacement at the resolution `r`**: the two displacements differ by at least
`r` at `t`. -/
def Displaced (d d' : ℝ → ℝ) (r t : ℝ) : Prop := r ≤ |d t - d' t|

/-- **A threshold crossing**: at `t` the displacement `d'` is at or below `a` and `d` is at or
above `b`. -/
def Crossed (d d' : ℝ → ℝ) (a b t : ℝ) : Prop := d' t ≤ a ∧ b ≤ d t

/-- **A stable record**: the crossing holds at every time of `[t, t + τ]`. -/
def StableRecord (d d' : ℝ → ℝ) (a b t τ : ℝ) : Prop :=
  ∀ s ∈ Icc t (t + τ), Crossed d d' a b s

/-- A stable record is a crossing at its first time. -/
theorem StableRecord.crossed {d d' : ℝ → ℝ} {a b t τ : ℝ} (h : StableRecord d d' a b t τ)
    (hτ : 0 ≤ τ) : Crossed d d' a b t :=
  h t ⟨le_rfl, by linarith⟩

/-- A crossing of the band `[a, b]` is a displacement at the resolution `b − a`. -/
theorem Crossed.displaced {d d' : ℝ → ℝ} {a b t : ℝ} (h : Crossed d d' a b t) :
    Displaced d d' (b - a) t := by
  unfold Displaced
  have := le_abs_self (d t - d' t)
  linarith [h.1, h.2]

/-- A change in expectation of positive size is a disturbance. -/
theorem ExpectationChanged.disturbed {G : X → ℝ} {γ γ' : ℝ → X} {η t : ℝ} (hη : 0 < η)
    (h : ExpectationChanged G γ γ' η t) : Disturbed γ γ' t := by
  intro heq
  unfold ExpectationChanged at h
  rw [heq, sub_self, abs_zero] at h
  linarith

/-- ★★ **The disturbance of the state has no time of arrival.** Under a flow whose maps are
injective, the runs from two starts differ at a time exactly when the starts differ. -/
theorem disturbed_iff_of_injective {Φ : ℝ → X → X} (hΦ : ∀ t, Function.Injective (Φ t))
    (x x' : X) (t : ℝ) : Disturbed (fun s => Φ s x) (fun s => Φ s x') t ↔ x ≠ x' :=
  (hΦ t).ne_iff

/-- ★ **A small change in expectation displaces the pointer slowly.** If the displacement is
`c ∫₀ᵗ G` in both runs and the observable differs by at most `ε` on `[0, t]`, the
displacements differ by at most `|c| ε t`. -/
theorem abs_displacement_sub_le {G : X → ℝ} {γ γ' : ℝ → X} {d d' : ℝ → ℝ} {c ε t : ℝ}
    (hd : ∀ u, d u = c * ∫ s in (0 : ℝ)..u, G (γ s))
    (hd' : ∀ u, d' u = c * ∫ s in (0 : ℝ)..u, G (γ' s))
    (hG : Continuous fun s => G (γ s)) (hG' : Continuous fun s => G (γ' s)) (ht : 0 ≤ t)
    (hε : ∀ s ∈ Icc 0 t, |G (γ s) - G (γ' s)| ≤ ε) :
    |d t - d' t| ≤ |c| * ε * t := by
  rw [hd, hd', ← mul_sub, ← intervalIntegral.integral_sub (hG.intervalIntegrable _ _)
    (hG'.intervalIntegrable _ _), abs_mul, mul_assoc]
  refine mul_le_mul_of_nonneg_left ?_ (abs_nonneg c)
  have h := intervalIntegral.norm_integral_le_of_norm_le_const (a := (0 : ℝ)) (b := t)
    (C := ε) (f := fun s => G (γ s) - G (γ' s)) (fun s hs => by
      rw [uIoc_of_le ht] at hs
      rw [Real.norm_eq_abs]
      exact hε s ⟨hs.1.le, hs.2⟩)
  rwa [Real.norm_eq_abs, sub_zero, abs_of_nonneg ht] at h

/-- ★★ **A displacement needs an earlier change in expectation.** If the displacement is
`c ∫₀ᵗ G` in both runs, `c ≠ 0`, and the displacements differ by at least `r > 0` at `t > 0`,
then at some time of `[0, t]` the observable differs by at least `r / (|c| t)`. -/
theorem exists_expectationChanged_of_displaced {G : X → ℝ} {γ γ' : ℝ → X} {d d' : ℝ → ℝ}
    {c r t : ℝ} (hd : ∀ u, d u = c * ∫ s in (0 : ℝ)..u, G (γ s))
    (hd' : ∀ u, d' u = c * ∫ s in (0 : ℝ)..u, G (γ' s))
    (hG : Continuous fun s => G (γ s)) (hG' : Continuous fun s => G (γ' s)) (hc : c ≠ 0)
    (ht : 0 < t) (h : Displaced d d' r t) :
    ∃ s ∈ Icc 0 t, ExpectationChanged G γ γ' (r / (|c| * t)) s := by
  by_contra hcon
  have hcont : ContinuousOn (fun s => |G (γ s) - G (γ' s)|) (Icc 0 t) :=
    (hG.sub hG').abs.continuousOn
  obtain ⟨s₀, hs₀, hmax⟩ := isCompact_Icc.exists_isMaxOn (nonempty_Icc.2 ht.le) hcont
  have hlt : |G (γ s₀) - G (γ' s₀)| < r / (|c| * t) := by
    by_contra hge
    exact hcon ⟨s₀, hs₀, not_lt.1 hge⟩
  have hct : 0 < |c| * t := mul_pos (abs_pos.2 hc) ht
  have hb := abs_displacement_sub_le hd hd' hG hG' ht.le
    (ε := |G (γ s₀) - G (γ' s₀)|) (fun s hs => hmax hs)
  rw [lt_div_iff₀ hct] at hlt
  have e : |c| * |G (γ s₀) - G (γ' s₀)| * t = |G (γ s₀) - G (γ' s₀)| * (|c| * t) := by ring
  rw [e] at hb
  unfold Displaced at h
  linarith

/-- ★★ **A stable record moves a second apparatus that is coupled to it.** The second pointer's
displacement is `c₂ ∫₀ᵗ w(d) k`: it is driven by an observable `k` through a window `w` of the
first pointer's displacement, shut (`w = 0`) at and above `b` and open (`w = 1`) at and below
`a`. Over `[t₁, t₂]` the record is stable and `k ≥ κ ≥ 0` in the run that did not cross. Then
the second pointer of the run that crossed does not move over `[t₁, t₂]`, and the two second
pointers' moves over it differ by at least `|c₂| κ (t₂ − t₁)`. -/
theorem le_abs_gated_response {w d d' k k' e e' : ℝ → ℝ} {c₂ κ a b t₁ t₂ : ℝ}
    (he : ∀ u, e u = c₂ * ∫ s in (0 : ℝ)..u, w (d s) * k s)
    (he' : ∀ u, e' u = c₂ * ∫ s in (0 : ℝ)..u, w (d' s) * k' s)
    (hF : Continuous fun s => w (d s) * k s) (hF' : Continuous fun s => w (d' s) * k' s)
    (hw0 : ∀ u, b ≤ u → w u = 0) (hw1 : ∀ u, u ≤ a → w u = 1) (h12 : t₁ ≤ t₂)
    (hrec : StableRecord d d' a b t₁ (t₂ - t₁)) (hκ : ∀ s ∈ Icc t₁ t₂, κ ≤ k' s)
    (hκ0 : 0 ≤ κ) :
    e t₂ - e t₁ = 0
      ∧ |c₂| * κ * (t₂ - t₁) ≤ |(e' t₂ - e' t₁) - (e t₂ - e t₁)| := by
  have hmem : ∀ s ∈ Icc t₁ t₂, Crossed d d' a b s := fun s hs =>
    hrec s ⟨hs.1, by linarith [hs.2]⟩
  have hA : e t₂ - e t₁ = c₂ * ∫ s in t₁..t₂, w (d s) * k s := by
    rw [he, he, ← mul_sub, intervalIntegral.integral_interval_sub_left
      (hF.intervalIntegrable _ _) (hF.intervalIntegrable _ _)]
  have hB : e' t₂ - e' t₁ = c₂ * ∫ s in t₁..t₂, w (d' s) * k' s := by
    rw [he', he', ← mul_sub, intervalIntegral.integral_interval_sub_left
      (hF'.intervalIntegrable _ _) (hF'.intervalIntegrable _ _)]
  have hA0 : e t₂ - e t₁ = 0 := by
    rw [hA, intervalIntegral.integral_congr (g := fun _ => (0 : ℝ)) fun s hs => by
      rw [uIcc_of_le h12] at hs
      show w (d s) * k s = 0
      rw [hw0 _ (hmem s hs).2, zero_mul]]
    simp
  refine ⟨hA0, ?_⟩
  have hint : κ * (t₂ - t₁) ≤ ∫ s in t₁..t₂, w (d' s) * k' s := by
    have := intervalIntegral.integral_mono_on h12 (intervalIntegrable_const (μ := volume)
      (c := κ)) (hF'.intervalIntegrable _ _) fun s hs => by
        show κ ≤ w (d' s) * k' s
        rw [hw1 _ (hmem s hs).1, one_mul]
        exact hκ s hs
    rw [intervalIntegral.integral_const, smul_eq_mul] at this
    linarith
  have hint0 : 0 ≤ ∫ s in t₁..t₂, w (d' s) * k' s :=
    (mul_nonneg hκ0 (sub_nonneg.2 h12)).trans hint
  rw [hA0, sub_zero, hB, abs_mul, abs_of_nonneg hint0, mul_assoc]
  exact mul_le_mul_of_nonneg_left hint (abs_nonneg c₂)

end Notions

/-! ### Where the implications fail -/

section Counterexamples

/-- Two runs can differ in state at every time with an observable equal in both. -/
theorem exists_disturbed_not_expectationChanged :
    ∃ (G : ℝ × ℝ → ℝ) (γ γ' : ℝ → ℝ × ℝ),
      (∀ t, Disturbed γ γ' t) ∧ ∀ t, G (γ t) = G (γ' t) :=
  ⟨Prod.fst, fun _ => (0, 0), fun _ => (0, 1),
    fun _ h => zero_ne_one (α := ℝ) (congrArg Prod.snd h), fun _ => rfl⟩

/-- Two displacements can differ by the resolution at every time without either order of them
crossing a given threshold band. -/
theorem exists_displaced_not_crossed {a b r : ℝ} (hab : a < b) (hr : 0 ≤ r) :
    ∃ d d' : ℝ → ℝ, ∀ t, Displaced d d' r t ∧ ¬ Crossed d d' a b t ∧ ¬ Crossed d' d a b t := by
  refine ⟨fun _ => a, fun _ => a - r, fun t => ⟨?_, fun h => ?_, fun h => ?_⟩⟩
  · show r ≤ |a - (a - r)|
    rw [sub_sub_cancel, abs_of_nonneg hr]
  · have : b ≤ a := h.2
    linarith
  · have : b ≤ a - r := h.2
    linarith

/-- A crossing can hold at one time and over no stretch after it. -/
theorem exists_crossed_not_stable {a b : ℝ} :
    ∃ d d' : ℝ → ℝ, Crossed d d' a b 0 ∧ ∀ τ, 0 < τ → ¬ StableRecord d d' a b 0 τ := by
  refine ⟨fun s => b - |s|, fun _ => a, ⟨le_rfl, ?_⟩, fun τ hτ h => ?_⟩
  · show b ≤ b - |(0 : ℝ)|
    rw [abs_zero, sub_zero]
  · have h1 : b ≤ b - |τ| := (h τ ⟨hτ.le, by linarith⟩).2
    rw [abs_of_pos hτ] at h1
    linarith

end Counterexamples

/-! ### A fixed resolution and the earliest time -/

section DetectTime

variable {δ δ' : ℝ → ℝ} {r r' η t t₀ t₁ : ℝ}

/-- The times `t ≥ 0` at which the difference `δ` is at least the resolution `r` in size. -/
def detectSet (δ : ℝ → ℝ) (r : ℝ) : Set ℝ := {t | 0 ≤ t ∧ r ≤ |δ t|}

/-- **The earliest time at which the difference `δ` reaches the resolution `r`**: the infimum
of `detectSet δ r`. It is `0` when the resolution is never reached. -/
def detectTime (δ : ℝ → ℝ) (r : ℝ) : ℝ := sInf (detectSet δ r)

theorem bddBelow_detectSet (δ : ℝ → ℝ) (r : ℝ) : BddBelow (detectSet δ r) :=
  ⟨0, fun _ hs => hs.1⟩

theorem detectTime_nonneg (δ : ℝ → ℝ) (r : ℝ) : 0 ≤ detectTime δ r :=
  Real.sInf_nonneg fun _ hs => hs.1

/-- The earliest time is at most any time at which the resolution is reached. -/
theorem detectTime_le (ht : 0 ≤ t) (h : r ≤ |δ t|) : detectTime δ r ≤ t :=
  csInf_le (bddBelow_detectSet δ r) ⟨ht, h⟩

/-- The earliest time is at least `t₀` when the difference is below the resolution before
`t₀`. -/
theorem le_detectTime (hne : (detectSet δ r).Nonempty)
    (h : ∀ s, 0 ≤ s → s < t₀ → |δ s| < r) : t₀ ≤ detectTime δ r :=
  le_csInf hne fun s hs => not_lt.1 fun hlt => absurd hs.2 (not_le.2 (h s hs.1 hlt))

/-- A coarser resolution is reached no earlier. -/
theorem detectTime_mono (hne : (detectSet δ r').Nonempty) (hr : r ≤ r') :
    detectTime δ r ≤ detectTime δ r' :=
  csInf_le_csInf (bddBelow_detectSet δ r) hne fun _ hs => ⟨hs.1, hr.trans hs.2⟩

/-- For a continuous difference the resolution is reached at the earliest time. -/
theorem detectTime_mem (hδ : Continuous δ) (hne : (detectSet δ r).Nonempty) :
    r ≤ |δ (detectTime δ r)| := by
  have hcl : IsClosed (detectSet δ r) :=
    (isClosed_le continuous_const continuous_id).inter (isClosed_le continuous_const hδ.abs)
  exact (hcl.csInf_mem hne (bddBelow_detectSet δ r)).2

/-- ★★ **The earliest time of a continuous difference.** If the difference starts below the
resolution and reaches it, then at the earliest time it is exactly `r` in size, that time is
positive, and before it the difference is below `r`. -/
theorem abs_detectTime_eq (hδ : Continuous δ) (h0 : |δ 0| < r)
    (hne : (detectSet δ r).Nonempty) :
    |δ (detectTime δ r)| = r ∧ 0 < detectTime δ r
      ∧ ∀ s, 0 ≤ s → s < detectTime δ r → |δ s| < r := by
  have hmem := detectTime_mem hδ hne
  have hbefore : ∀ s, 0 ≤ s → s < detectTime δ r → |δ s| < r := fun s hs hlt =>
    not_le.1 fun hle => absurd (detectTime_le hs hle) (not_le.2 hlt)
  have hpos : 0 < detectTime δ r := by
    rcases (detectTime_nonneg δ r).eq_or_lt with h | h
    · rw [← h] at hmem
      exact absurd hmem (not_le.2 h0)
    · exact h
  refine ⟨le_antisymm ?_ hmem, hpos, hbefore⟩
  by_contra hgt
  obtain ⟨s, hs, hsr⟩ := intermediate_value_Ioo hpos.le hδ.abs.continuousOn
    ⟨h0, not_le.1 hgt⟩
  exact absurd hsr (hbefore s hs.1.le hs.2).ne

/-- A difference within `η` of one that reaches `r + η` at `t` reaches `r` by `t`. -/
theorem detectTime_le_of_margin (ht : 0 ≤ t) (h : r + η ≤ |δ t|) (hη : |δ' t - δ t| ≤ η) :
    detectTime δ' r ≤ t := by
  refine detectTime_le ht ?_
  have := abs_sub_abs_le_abs_sub (δ t) (δ' t)
  rw [abs_sub_comm] at hη
  linarith

/-- A difference within `η` of one that stays below `r − η` before `t₀` does not reach `r`
before `t₀`. -/
theorem le_detectTime_of_margin (hne : (detectSet δ' r).Nonempty)
    (h : ∀ s, 0 ≤ s → s < t₀ → |δ s| < r - η)
    (hη : ∀ s, 0 ≤ s → s < t₀ → |δ' s - δ s| ≤ η) : t₀ ≤ detectTime δ' r :=
  le_detectTime hne fun s hs hlt => by
    have h1 := abs_sub_abs_le_abs_sub (δ' s) (δ s)
    linarith [h s hs hlt, hη s hs hlt]

/-- ★★★ **Reception with a margin.** The difference `δ` stays below `r − η` before `t₀` and
reaches `r + η` at `t₁ ≥ 0`. Then every difference `δ'` within `η` of `δ` at the times of
`[0, t₁]` reaches the resolution `r`, and its earliest time is in `[t₀, t₁]`. -/
theorem detectTime_mem_Icc_of_margin (ht₁ : 0 ≤ t₁) (h01 : t₀ ≤ t₁)
    (hlo : ∀ s, 0 ≤ s → s < t₀ → |δ s| < r - η) (hhi : r + η ≤ |δ t₁|)
    (hη : ∀ s, 0 ≤ s → s ≤ t₁ → |δ' s - δ s| ≤ η) :
    detectTime δ' r ∈ Icc t₀ t₁ := by
  have hup := detectTime_le_of_margin ht₁ hhi (hη t₁ ht₁ le_rfl)
  have hmem : t₁ ∈ detectSet δ' r := by
    refine ⟨ht₁, ?_⟩
    have := abs_sub_abs_le_abs_sub (δ t₁) (δ' t₁)
    have h2 := hη t₁ ht₁ le_rfl
    rw [abs_sub_comm] at h2
    linarith
  exact ⟨le_detectTime_of_margin ⟨t₁, hmem⟩ hlo
    (fun s hs hlt => hη s hs (hlt.le.trans h01)), hup⟩

/-- ★★ **The time needs the resolution.** If the difference is non-zero at arbitrarily small
positive times, the earliest time tends to `0` as the resolution does. -/
theorem tendsto_detectTime_zero (h : ∀ ε, 0 < ε → ∃ t, 0 < t ∧ t < ε ∧ δ t ≠ 0) :
    Filter.Tendsto (detectTime δ) (𝓝[>] 0) (𝓝 0) := by
  rw [Metric.tendsto_nhds]
  intro ε hε
  obtain ⟨t, ht0, htε, hne⟩ := h ε hε
  filter_upwards [Ioc_mem_nhdsGT (abs_pos.2 hne)] with r hr
  rw [Real.dist_eq, sub_zero, abs_of_nonneg (detectTime_nonneg δ r)]
  exact (detectTime_le ht0.le hr.2).trans_lt htε

end DetectTime

end CSD.RecordLayer

end
