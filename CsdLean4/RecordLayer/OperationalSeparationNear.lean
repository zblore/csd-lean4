/-
Copyright (c) 2026 Zayn Blore. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zayn Blore
-/
module

public import CsdLean4.RecordLayer.RecordLorentzianForm
public import CsdLean4.RecordLayer.GeneralConeRigidity
public import CsdLean4.RecordLayer.ApproximatePolarisation

/-!
# The operational separation near proper time: errors, the boundary, a varying velocity

**Category:** 7-SigmaLayer (the record layer; the geometry half of records→spacetime).
BACKLOG #446 (remainder (vi)) and #447 (RS9); `specs/unified-record-spacetime-plan.md`, UD-420.

`RecordLayer/OperationalEventSeparation.lean` takes the clocks' properties as hypotheses. This
file says what kind of clock error keeps the operational separation near proper time, what that
gives for polarizability and for the boundary of the cone, and treats a clock whose velocity
varies.

## What is proved

**Errors proportional to the duration** (`τ` a hyperbolic norm, `ℓ` additive on the cone):

* `HistoryReading.le_of_relative`, `readingsBounded_of_relative`;
* ★★★ `abs_opSep_sub_le_of_relative` — **if every clock is within `ε ℓ` of `τ`, the operational
  separation is within `ε ℓ` of `τ`, for every number of legs**;
* ★★ `not_readingsBounded_offset` — **an error that does not shrink with the leg makes the
  separation infinite**: clocks reading `τ + δ` have unbounded readings between an event and
  itself. The hypothesis of the first statement cannot be weakened to an absolute error.

**Proper-time clocks within `ε t`** (`t` the elapsed time of the displacement):

* ★★★ `abs_opSep_sub_properTime_le`, `abs_dispSep_sq_sub_le`;
* ★★★ `abs_polDefect_opSep_le` — **the defect of the parallelogram-type identity of the
  operational separation at `v`, `w` is at most
  `ε (2 + ε) ((t_v + 2 t_w)² + t_v² + 2 (t_v + t_w)² + 2 t_w²)`**;
* ★★ `abs_opSep_boundary_le` — on the boundary of the future cone the operational separation is
  at most `ε t`.

**Clocks slower than a bound.**

* `slowCone c`, `slowCone_subset_futureCone`;
* ★★ `slowCone_boundary_not_null` — for `c < 1` proper time is not null on the boundary of the
  cone of speeds at most `c`, and the null vector `(1, n)` of the Minkowski form is outside that
  cone. The null boundary of `cone_eq_formCone` needs clocks at speeds up to the limiting one.

**A varying velocity.**

* `sqrt_mul_sqrt_le_one_sub_inner`, `varyingReading`, `varyingReading_mul_le`;
* ★★★ `varyingReading_le_properTime` — **for a measurable velocity `u` of size at most `1` over
  a finite measure of total time `T`: `∫ √(1 − ‖u‖²) ≤ √(T² − ‖∫ u‖²)`**, the proper time of the
  displacement `(T, ∫ u)`, which is in the future cone.

## What this says and does not say

* That every clock is within `ε t` of proper time, for all displacements, is a hypothesis. The
  torus family gives it on three legs (`10 Q` against `T = 2560 Q k`, so `ε` of order `1/k`).
* Polarizability and the null boundary are obtained within errors, not exactly. No version of
  `cone_eq_formCone` for an approximately null boundary is proved.
* `varyingReading` is the integral of the dilation factor. That a clock of this library carried
  at a varying velocity reads it is not shown; the library's clocks move uniformly.
* Line-closedness is a property of the cone of displacements one starts from; for the closed
  future cone it is `lineClosed_futureCone`.

References: `specs/BACKLOG.md` #446, #447, #298; arXiv:2508.17052;
`RecordLayer/OperationalEventSeparation.lean` (`opSep`), `RecordLayer/GeneralConeRigidity.lean`
(`cone_eq_formCone`, `NullBoundary`), `RecordLayer/ApproximateSeparation.lean` (`polDefect`),
`RecordLayer/ApproximatePolarisation.lean` (`polDefect_eq_zero_of_bounded`),
`RecordLayer/ClockReadingTrianglePlacedClocks.lean`; `specs/future-work.md`.
-/

@[expose] public section

open MeasureTheory
open scoped RealInnerProductSpace

noncomputable section

namespace CSD.RecordLayer

/-! ### Clocks whose error is proportional to the duration -/

section Relative

variable {V : Type*} [AddCommGroup V] [Module ℝ V] {F : Set V} {r : V → V → ℝ} {τ ℓ : V → ℝ}
  {ε : ℝ}

/-- **A history of clocks with error proportional to the duration.** `τ` a hyperbolic norm on
`F`, `ℓ` additive on `F` (the duration), each leg within `ε ℓ` of `τ`: a history reads at most
`τ + ε ℓ` of its whole displacement, whatever the number of legs. -/
theorem HistoryReading.le_of_relative (h : IsHyperbolicNorm F τ)
    (hℓ : ∀ v ∈ F, ∀ w ∈ F, ℓ (v + w) = ℓ v + ℓ w)
    (hr : ∀ a b, b - a ∈ F → |r a b - τ (b - a)| ≤ ε * ℓ (b - a)) {n : ℕ} {a b : V} {x : ℝ}
    (hx : HistoryReading F r n a b x) : x ≤ τ (b - a) + ε * ℓ (b - a) := by
  induction hx with
  | leg hl => linarith only [(abs_le.1 (hr _ _ hl)).2]
  | @cons n a b c x hl hh ih =>
    have h1 := (abs_le.1 (hr a b hl)).2
    have hcb := hh.sub_mem h.add_mem
    have h2 := h.add_le hl hcb
    have h3 := hℓ _ hl _ hcb
    have e : (b - a) + (c - b) = c - a := by abel
    rw [e] at h2 h3
    rw [h3, mul_add]
    linarith only [h1, h2, ih]

/-- Such readings are bounded between any two events. -/
theorem readingsBounded_of_relative (h : IsHyperbolicNorm F τ)
    (hℓ : ∀ v ∈ F, ∀ w ∈ F, ℓ (v + w) = ℓ v + ℓ w)
    (hr : ∀ a b, b - a ∈ F → |r a b - τ (b - a)| ≤ ε * ℓ (b - a)) : ReadingsBounded F r :=
  fun a b => ⟨τ (b - a) + ε * ℓ (b - a), fun _ ⟨_, hx⟩ => hx.le_of_relative h hℓ hr⟩

/-- ★★★ **The operational separation of clocks with error proportional to the duration is within
`ε ℓ` of the exact separation.** -/
theorem abs_opSep_sub_le_of_relative (h : IsHyperbolicNorm F τ)
    (hℓ : ∀ v ∈ F, ∀ w ∈ F, ℓ (v + w) = ℓ v + ℓ w)
    (hr : ∀ a b, b - a ∈ F → |r a b - τ (b - a)| ≤ ε * ℓ (b - a)) {a b : V} (hab : b - a ∈ F) :
    |opSep F r a b - τ (b - a)| ≤ ε * ℓ (b - a) := by
  have hbd := readingsBounded_of_relative h hℓ hr
  have h1 := leg_le_opSep hbd hab
  have h2 := (abs_le.1 (hr a b hab)).1
  have h3 : opSep F r a b ≤ τ (b - a) + ε * ℓ (b - a) :=
    csSup_le ⟨_, 1, HistoryReading.leg hab⟩ fun _ ⟨_, hx⟩ => hx.le_of_relative h hℓ hr
  rw [abs_le]
  constructor <;> linarith only [h1, h2, h3]

/-- ★★ **An error that does not shrink with the leg makes the separation infinite.** If every
clock reads `τ` of its displacement plus a fixed `δ > 0`, the readings between an event and
itself are unbounded: `n` legs of no displacement read `n δ`. So a bound on the operational
separation needs errors that vanish with the duration. -/
theorem not_readingsBounded_offset (h : IsHyperbolicNorm F τ) {δ : ℝ} (hδ : 0 < δ) :
    ¬ ReadingsBounded F (fun a b => τ (b - a) + δ) := fun hbd => by
  have hτ0 : τ 0 = 0 := by
    have := h.map_smul (c := 0) le_rfl h.zero_mem
    rwa [zero_smul, zero_mul] at this
  have key : ∀ n : ℕ, HistoryReading F (fun a b => τ (b - a) + δ) (n + 1) 0 0 ((n + 1) * δ) := by
    intro n
    induction n with
    | zero =>
      have := HistoryReading.leg (F := F) (r := fun a b => τ (b - a) + δ) (a := 0) (b := 0)
        (by rw [sub_zero]; exact h.zero_mem)
      simpa [hτ0] using this
    | succ n ih =>
      have := HistoryReading.cons (F := F) (r := fun a b => τ (b - a) + δ) (a := 0) (b := 0)
        (by rw [sub_zero]; exact h.zero_mem) ih
      have e : τ ((0 : V) - 0) + δ + ((n : ℝ) + 1) * δ = (((n + 1 : ℕ) : ℝ) + 1) * δ := by
        rw [sub_zero, hτ0]
        push_cast
        ring
      rwa [e] at this
  obtain ⟨M, hM⟩ := hbd 0 0
  obtain ⟨n, hn⟩ := exists_nat_gt (M / δ)
  have h1 : ((n : ℝ) + 1) * δ ≤ M := hM ⟨n + 1, key n⟩
  have h2 : M < n * δ := (div_lt_iff₀ hδ).1 hn
  nlinarith only [h1, h2, hδ]

end Relative

/-! ### Proper-time clocks with error proportional to the elapsed time -/

section ProperTime

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] {r : (ℝ × E) → (ℝ × E) → ℝ}
  {ε : ℝ}

/-- ★★★ **The operational separation of clocks within `ε t` of proper time is within `ε t` of
proper time**, for every displacement of the future cone and every number of legs. -/
theorem abs_opSep_sub_properTime_le
    (hr : ∀ a b : ℝ × E, b - a ∈ futureCone → |r a b - properTime (b - a)| ≤ ε * (b - a).1)
    {a b : ℝ × E} (hab : b - a ∈ futureCone) :
    |opSep futureCone r a b - properTime (b - a)| ≤ ε * (b - a).1 :=
  abs_opSep_sub_le_of_relative (ℓ := fun v : ℝ × E => v.1) isHyperbolicNorm_properTime
    (fun _ _ _ _ => rfl) hr hab

/-- The square of that separation is within `ε (2 + ε) t²` of the Minkowski interval. -/
theorem abs_dispSep_sq_sub_le (hε : 0 ≤ ε)
    (hr : ∀ a b : ℝ × E, b - a ∈ futureCone → |r a b - properTime (b - a)| ≤ ε * (b - a).1)
    {v : ℝ × E} (hv : v ∈ futureCone) :
    |dispSep (opSep futureCone r) v ^ 2 - properTime v ^ 2| ≤ ε * (2 + ε) * v.1 ^ 2 := by
  have h1 := abs_opSep_sub_properTime_le hr (a := 0) (b := v) (by rw [sub_zero]; exact hv)
  rw [sub_zero] at h1
  have h2 := abs_sq_sub_sq_le_of_near (properTime_nonneg v) h1
  have h3 := properTime_le_fst hv
  have hv0 : 0 ≤ v.1 := (norm_nonneg _).trans (mem_futureCone.1 hv)
  refine h2.trans ?_
  have : ε * v.1 * (2 * properTime v + ε * v.1) ≤ ε * v.1 * (2 * v.1 + ε * v.1) :=
    mul_le_mul_of_nonneg_left (by linarith only [h3]) (mul_nonneg hε hv0)
  nlinarith only [this]

/-- ★★★ **Positive polarizability of the operational separation, within an explicit error.**
For clocks within `ε t` of proper time, the defect of the parallelogram-type identity of the
operational separation at `v`, `w` is at most
`ε (2 + ε) ((t_v + 2 t_w)² + t_v² + 2 (t_v + t_w)² + 2 t_w²)`. -/
theorem abs_polDefect_opSep_le (hε : 0 ≤ ε)
    (hr : ∀ a b : ℝ × E, b - a ∈ futureCone → |r a b - properTime (b - a)| ≤ ε * (b - a).1)
    {v w : ℝ × E} (hv : v ∈ futureCone) (hw : w ∈ futureCone) :
    |polDefect (dispSep (opSep futureCone r)) v w|
      ≤ ε * (2 + ε) * ((v.1 + 2 * w.1) ^ 2 + v.1 ^ 2 + 2 * (v.1 + w.1) ^ 2 + 2 * w.1 ^ 2) := by
  have hvww := add_mem_futureCone hv (add_mem_futureCone hw hw)
  have hvw := add_mem_futureCone hv hw
  have e1 := abs_le.1 (abs_dispSep_sq_sub_le hε hr hvww)
  have e2 := abs_le.1 (abs_dispSep_sq_sub_le hε hr hv)
  have e3 := abs_le.1 (abs_dispSep_sq_sub_le hε hr hvw)
  have e4 := abs_le.1 (abs_dispSep_sq_sub_le hε hr hw)
  have hp := posPolarizable_properTime hv hw
  have f1 : (v + (w + w)).1 = v.1 + 2 * w.1 := by
    show v.1 + (w.1 + w.1) = _
    ring
  have f2 : (v + w).1 = v.1 + w.1 := rfl
  rw [f1] at e1
  rw [f2] at e3
  unfold polDefect
  rw [abs_le]
  constructor <;> nlinarith only [e1.1, e1.2, e2.1, e2.2, e3.1, e3.2, e4.1, e4.2, hp]

/-- ★★ **On the boundary of the cone the operational separation is at most `ε t`.** -/
theorem abs_opSep_boundary_le
    (hr : ∀ a b : ℝ × E, b - a ∈ futureCone → |r a b - properTime (b - a)| ≤ ε * (b - a).1)
    {v : ℝ × E} (hv : ‖v.2‖ = v.1) : |dispSep (opSep futureCone r) v| ≤ ε * v.1 := by
  have hm : v ∈ futureCone := mem_futureCone.2 hv.le
  have h1 := abs_opSep_sub_properTime_le hr (a := 0) (b := v) (by rw [sub_zero]; exact hm)
  rw [sub_zero] at h1
  have h0 : properTime v = 0 := by
    unfold properTime
    rw [minkowskiSqD_eq, hv, sub_self, Real.sqrt_zero]
  rwa [h0, sub_zero] at h1

end ProperTime

/-! ### Clocks slower than a bound: the boundary is not null -/

section Slow

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- The cone of displacements at speed at most `c`. -/
def slowCone (c : ℝ) : Set (ℝ × E) := {p | 0 ≤ p.1 ∧ ‖p.2‖ ≤ c * p.1}

omit [InnerProductSpace ℝ E] in
theorem slowCone_subset_futureCone {c : ℝ} (hc : c ≤ 1) :
    slowCone (E := E) c ⊆ futureCone := fun p hp =>
  mem_futureCone.2 (hp.2.trans (by nlinarith only [hc, hp.1]))

/-- ★★ **With clocks slower than `c < 1` the boundary of the cone is not null, and the cone is
not the form's.** On the cone of speeds at most `c`, proper time is positive at the boundary
point `(1, c n)`, and the null vector `(1, n)` of the Minkowski form is outside the cone. -/
theorem slowCone_boundary_not_null {c : ℝ} (hc0 : 0 ≤ c) (hc : c < 1) {n : E} (hn : ‖n‖ = 1) :
    ¬ NullBoundary (slowCone (E := E) c) properTime
      ∧ ((1 : ℝ), n) ∈ formCone (minkowskiForm (E := E)) (1, 0)
      ∧ ((1 : ℝ), n) ∉ slowCone (E := E) c := by
  have hnc : ‖c • n‖ = c := by rw [norm_smul, hn, Real.norm_of_nonneg hc0, mul_one]
  refine ⟨fun hN => ?_, ⟨?_, ?_⟩, fun hm => ?_⟩
  · have hmem : ((1 : ℝ), c • n) ∈ slowCone (E := E) c := by
      refine ⟨zero_le_one, ?_⟩
      show ‖c • n‖ ≤ c * 1
      rw [hnc, mul_one]
    have hcore : ((1 : ℝ), c • n) ∉ coneCore (slowCone (E := E) c) := fun hcr => by
      obtain ⟨e, he, hme⟩ := hcr ((0 : ℝ), n)
      have h1 : ‖c • n + e • n‖ ≤ c * (1 + e * 0) := hme.2
      rw [← add_smul, norm_smul, hn, Real.norm_of_nonneg (by linarith only [hc0, he])] at h1
      linarith only [h1, he]
    have h0 := hN _ hmem hcore
    have h1 : properTime ((1 : ℝ), c • n) ^ 2 = 1 - c ^ 2 := by
      rw [properTime_sq (slowCone_subset_futureCone hc.le hmem), minkowskiSqD_eq]
      show (1 : ℝ) ^ 2 - ‖c • n‖ ^ 2 = _
      rw [hnc]
      ring
    rw [h0] at h1
    nlinarith only [h1, hc0, hc]
  · rw [← minkowskiSqD_eq_form, minkowskiSqD_eq]
    show (0 : ℝ) ≤ (1 : ℝ) ^ 2 - ‖n‖ ^ 2
    rw [hn]
    norm_num
  · rw [minkowskiForm_apply]
    unfold minkowskiInner
    simp
  · have h1 : ‖n‖ ≤ c * 1 := hm.2
    rw [hn] at h1
    linarith only [h1, hc]

end Slow

/-! ### A clock whose velocity varies -/

section Varying

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- The pointwise inequality behind the longest clock: for velocities of size at most `1`,
`√(1 − ‖u‖²) √(1 − ‖w‖²) ≤ 1 − ⟪u, w⟫`. -/
theorem sqrt_mul_sqrt_le_one_sub_inner {u w : E} (hu : ‖u‖ ≤ 1) (hw : ‖w‖ ≤ 1) :
    √(1 - ‖u‖ ^ 2) * √(1 - ‖w‖ ^ 2) ≤ 1 - ⟪u, w⟫ := by
  have h1 : ⟪u, w⟫ ≤ ‖u‖ * ‖w‖ := real_inner_le_norm u w
  have hu0 := norm_nonneg u
  have hw0 := norm_nonneg w
  have h2 : ‖u‖ * ‖w‖ ≤ 1 := by nlinarith only [hu, hw, hu0, hw0]
  have h3 : (1 - ‖u‖ ^ 2) * (1 - ‖w‖ ^ 2) ≤ (1 - ‖u‖ * ‖w‖) ^ 2 := by
    nlinarith only [sq_nonneg (‖u‖ - ‖w‖)]
  rw [← Real.sqrt_mul (by nlinarith only [hu, hu0])]
  calc √((1 - ‖u‖ ^ 2) * (1 - ‖w‖ ^ 2)) ≤ √((1 - ‖u‖ * ‖w‖) ^ 2) := Real.sqrt_le_sqrt h3
    _ = 1 - ‖u‖ * ‖w‖ := Real.sqrt_sq (by linarith only [h2])
    _ ≤ 1 - ⟪u, w⟫ := by linarith only [h1]

variable [CompleteSpace E] {α : Type*} [MeasurableSpace α] {μ : Measure α} [IsFiniteMeasure μ]
  {u : α → E}

/-- The reading of a clock whose velocity is `u`: the integral of `√(1 − ‖u‖²)`. -/
def varyingReading (μ : Measure α) (u : α → E) : ℝ := ∫ a, √(1 - ‖u a‖ ^ 2) ∂μ

/-- Against any fixed velocity `w` of size at most `1`. -/
theorem varyingReading_mul_le (hu : AEStronglyMeasurable u μ) (hb : ∀ a, ‖u a‖ ≤ 1) {w : E}
    (hw : ‖w‖ ≤ 1) :
    varyingReading μ u * √(1 - ‖w‖ ^ 2) ≤ μ.real Set.univ - ⟪∫ a, u a ∂μ, w⟫ := by
  have hui : Integrable u μ :=
    Integrable.of_bound hu 1 (Filter.Eventually.of_forall hb)
  have hg : Continuous fun e : E => √(1 - ‖e‖ ^ 2) := by fun_prop
  have hsi : Integrable (fun a => √(1 - ‖u a‖ ^ 2)) μ :=
    Integrable.of_bound (hg.comp_aestronglyMeasurable hu) 1 (Filter.Eventually.of_forall fun a => by
      rw [Real.norm_of_nonneg (Real.sqrt_nonneg _)]
      refine Real.sqrt_le_one.2 ?_ |>.trans le_rfl
      nlinarith only [sq_nonneg ‖u a‖])
  have hin : Integrable (fun a => ⟪u a, w⟫) μ := Integrable.inner_const (𝕜 := ℝ) hui w
  have e1 : ∫ a, (1 - ⟪u a, w⟫) ∂μ = μ.real Set.univ - ⟪∫ a, u a ∂μ, w⟫ := by
    rw [integral_sub (integrable_const _) hin, integral_const, smul_eq_mul, mul_one]
    congr 1
    have : ∫ a, ⟪w, u a⟫ ∂μ = ⟪w, ∫ a, u a ∂μ⟫ := integral_inner (𝕜 := ℝ) hui w
    rw [real_inner_comm, ← this]
    exact integral_congr_ae (Filter.Eventually.of_forall fun a => real_inner_comm _ _)
  rw [← e1]
  unfold varyingReading
  rw [← integral_mul_const]
  exact integral_mono (hsi.mul_const _) ((integrable_const _).sub hin)
    fun a => sqrt_mul_sqrt_le_one_sub_inner (hb a) hw

/-- ★★★ **A clock whose velocity varies reads at most the straight clock.** For a measurable
velocity `u` of size at most `1` over a finite measure of total time `T`, with displacement
`∫ u`: `∫ √(1 − ‖u‖²) ≤ √(T² − ‖∫ u‖²)`, the proper time of `(T, ∫ u)`. -/
theorem varyingReading_le_properTime (hu : AEStronglyMeasurable u μ) (hb : ∀ a, ‖u a‖ ≤ 1) :
    ((μ.real Set.univ, ∫ a, u a ∂μ) : ℝ × E) ∈ futureCone
      ∧ varyingReading μ u ≤ properTime ((μ.real Set.univ, ∫ a, u a ∂μ) : ℝ × E) := by
  obtain ⟨T, hT⟩ : ∃ T : ℝ, T = μ.real Set.univ := ⟨_, rfl⟩
  obtain ⟨P, hP⟩ : ∃ P : E, P = ∫ a, u a ∂μ := ⟨_, rfl⟩
  obtain ⟨I, hI⟩ : ∃ I : ℝ, I = varyingReading μ u := ⟨_, rfl⟩
  have key : ∀ w : E, ‖w‖ ≤ 1 → I * √(1 - ‖w‖ ^ 2) ≤ T - ⟪P, w⟫ := fun w hw => by
    rw [hI, hT, hP]
    exact varyingReading_mul_le hu hb hw
  have hT0 : 0 ≤ T := by
    rw [hT]
    exact measureReal_nonneg
  have hPT : ‖P‖ ≤ T := by
    rw [hP, hT]
    have := norm_integral_le_of_norm_le_const (μ := μ) (f := u) (C := 1)
      (Filter.Eventually.of_forall hb)
    simpa using this
  have hI0 : 0 ≤ I := by
    rw [hI]
    exact integral_nonneg fun a => Real.sqrt_nonneg _
  have hIT : I ≤ T := by
    have := key 0 (by simp)
    simpa using this
  rw [← hT, ← hP, ← hI]
  refine ⟨mem_futureCone.2 hPT, ?_⟩
  have hpt : properTime ((T, P) : ℝ × E) = √(T ^ 2 - ‖P‖ ^ 2) := by
    unfold properTime
    rw [minkowskiSqD_eq]
  rw [hpt]
  rcases hT0.eq_or_lt with hT00 | hTpos
  · have : I = 0 := le_antisymm (by rw [← hT00] at hIT; exact hIT) hI0
    rw [this]
    exact Real.sqrt_nonneg _
  have hne : T ≠ 0 := hTpos.ne'
  rcases hPT.eq_or_lt with hEq | hLt
  · -- the displacement is null: the reading is zero
    have hI00 : I = 0 := by
      by_contra hIne
      have hIpos : 0 < I := lt_of_le_of_ne hI0 (Ne.symm hIne)
      obtain ⟨d, hd⟩ : ∃ d : ℝ, d = I ^ 2 / (2 * T ^ 2) := ⟨_, rfl⟩
      have hdpos : 0 < d := by
        rw [hd]
        positivity
      have hd1 : d ≤ 1 / 2 := by
        rw [hd, div_le_iff₀ (by positivity)]
        nlinarith only [hIT, hI0]
      have hdT : d * (2 * T ^ 2) = I ^ 2 := by
        rw [hd]
        field_simp
      have hw : ‖((1 - d) / T) • P‖ = 1 - d := by
        rw [norm_smul, Real.norm_of_nonneg (div_nonneg (by linarith only [hd1]) hT0), hEq]
        field_simp
      have h1 := key (((1 - d) / T) • P) (by rw [hw]; linarith only [hdpos])
      rw [hw, real_inner_smul_right, real_inner_self_eq_norm_sq, hEq] at h1
      have e : T - (1 - d) / T * T ^ 2 = T * d := by
        field_simp
        ring
      rw [e] at h1
      have hs : √(1 - (1 - d) ^ 2) ^ 2 = d * (2 - d) :=
        (Real.sq_sqrt (by nlinarith only [hdpos, hd1])).trans (by ring)
      have h2 : (I * √(1 - (1 - d) ^ 2)) ^ 2 ≤ (T * d) ^ 2 :=
        pow_le_pow_left₀ (mul_nonneg hI0 (Real.sqrt_nonneg _)) h1 2
      rw [mul_pow, hs] at h2
      have h3 : I ^ 2 * (2 - d) ≤ T ^ 2 * d := by
        have : d * (I ^ 2 * (2 - d)) ≤ d * (T ^ 2 * d) := by nlinarith only [h2]
        exact le_of_mul_le_mul_left this hdpos
      nlinarith only [h3, hdT, hd1, hIpos]
    rw [hI00]
    exact Real.sqrt_nonneg _
  · have hS : 0 < T ^ 2 - ‖P‖ ^ 2 := by nlinarith only [hLt, norm_nonneg P, hTpos]
    have hw : ‖(1 / T) • P‖ = ‖P‖ / T := by
      rw [norm_smul, Real.norm_of_nonneg (by positivity)]
      ring
    have h1 := key ((1 / T) • P) (by rw [hw, div_le_one hTpos]; exact hPT)
    rw [hw, real_inner_smul_right, real_inner_self_eq_norm_sq] at h1
    have e1 : 1 - (‖P‖ / T) ^ 2 = (T ^ 2 - ‖P‖ ^ 2) / T ^ 2 := by
      field_simp
    have e2 : T - 1 / T * ‖P‖ ^ 2 = (T ^ 2 - ‖P‖ ^ 2) / T := by
      field_simp
    rw [e1, e2, Real.sqrt_div hS.le, Real.sqrt_sq hT0] at h1
    have hSs : 0 < √(T ^ 2 - ‖P‖ ^ 2) := Real.sqrt_pos.2 hS
    have h2 : I * √(T ^ 2 - ‖P‖ ^ 2) ≤ T ^ 2 - ‖P‖ ^ 2 := by
      have := mul_le_mul_of_nonneg_right h1 hT0
      have e3 : I * (√(T ^ 2 - ‖P‖ ^ 2) / T) * T = I * √(T ^ 2 - ‖P‖ ^ 2) := by
        field_simp
      have e4 : (T ^ 2 - ‖P‖ ^ 2) / T * T = T ^ 2 - ‖P‖ ^ 2 := by
        field_simp
      rwa [e3, e4] at this
    have h3 : √(T ^ 2 - ‖P‖ ^ 2) * √(T ^ 2 - ‖P‖ ^ 2) = T ^ 2 - ‖P‖ ^ 2 :=
      Real.mul_self_sqrt hS.le
    exact le_of_mul_le_mul_right (h2.trans_eq h3.symm) hSs

end Varying

end CSD.RecordLayer

end
