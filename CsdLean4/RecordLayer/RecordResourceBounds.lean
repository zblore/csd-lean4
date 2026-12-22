/-
Copyright (c) 2026 Zayn Blore. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zayn Blore
-/
module

public import CsdLean4.RecordLayer.FreshResetSecondRun

/-!
# RecordLayer/RecordResourceBounds: what `n` records cost when the pointer is reset every time

**Category:** 7-SigmaLayer (dynamical measurement). The author's programme "From physical
records to emergent spacetime", RS3 (autonomous record formation and apparatus reuse), tasks
3, 5, 6, 7 and 10. BACKLOG #445. No new assumption.

`FreshPointerPrice.lean` and `FreshResetSecondRun.lean` treat one reset and the run after it.
Here there are `n` runs. After every run the same map is applied whatever the outcome was: the
run followed by its reset is one volume-preserving equivalence `Φ k` of the arena, fixed in
advance. Nothing inspects an outcome.

`runMap Φ n` is the state after `n` runs with their resets. `historyStarts Φ O S₀ b` is the set
of starts in `S₀` whose runs gave the outcomes `b` (the latest first); `O true` and `O false`
are the starts of one run that give `Yes` and `No`. The resets give a **pointer as good as new
after the history `b`** (`FreshAt`) when the volume on those starts is carried to the volume on
a set `A b` of carriers times the volume on the ready pointers `R`. By
`fresh_reset_carrier_set` every reset to a pointer that is evenly spread over `R` and says
nothing about the carrier has this form.

**The law of the next run.** The starts with history `o :: b` have the volume of the starts of
one run that give `o` with the carrier in `A b` (`measure_historyStarts_cons`). For the
detector: `μ_FS (A (Yes :: b)) = ∫_{A b} ⟨P⟩` and `μ_FS (A (No :: b)) = ∫_{A b} (1 − ⟨P⟩)`
(`fsMeasure_cell_yes`, `fsMeasure_cell_no`). Every run reads the weight of the carriers that
its history left.

**The carrier holds every record.** Two different histories of the same length have carrier
sets that meet in volume zero (`measure_cell_inter_eq_zero`). For the detector the volumes of
the `2ⁿ` sets add up to the volume of the starting carriers `K` (`sum_fsMeasure_cell`).

**The resource bound.** So if every history of length `n` is to have a carrier set of volume at
least `v`, then `2ⁿ v ≤ μ_FS K` (`two_pow_mul_le_of_le_cell`), and some history has a carrier
set of volume at most `μ_FS K / 2ⁿ` (`exists_cell_le`). A pointer that is as good as new after
every run is paid for by carrier volume: one halving of the least carrier set for every record.
With carrier sets that cannot be told apart below a volume `v`, at most `log₂ (μ_FS K / v)`
records can be made this way.

## Main results

* `runMap`, `measurePreserving_runMap`, `historyStarts`, `measurableSet_historyStarts`,
  `disjoint_historyStarts`, `FreshAt`.
* ★★ `measure_cell_mul` — `μ (A b) · ν R` is the volume of the starts with history `b`.
* ★★★ `measure_historyStarts_cons` — the law of the next run.
* ★★★ `measure_cell_inter_eq_zero` — different histories, carrier sets that meet in volume zero.
* `outcomeStarts`, ★★★ `fsMeasure_cell_yes`, `fsMeasure_cell_no`, ★★ `fsMeasure_cell_add`,
  `fsMeasure_cell_nil` — the detector.
* ★★★ `sum_fsMeasure_cell` — the `2ⁿ` carrier sets have total volume `μ_FS K`.
* ★★★ `two_pow_mul_le_of_le_cell`, ★★ `exists_cell_le` — the resource bound.
* ★★ `exists_freshAt_one` — one run: the hypothesis is met by the reset of `FreshReset.lean`.

## Exact scope

* **A necessary condition.** The theorems say what any sequence of resets to a pointer as good
  as new must do. For one run such a reset exists (`exists_freshAt_one`, from
  `exists_fresh_reset`). **For two or more runs no such sequence is built here.** If none
  exists the bound is empty for `n ≥ 2`; that is not settled.
* **The maps `Φ k` are volume-preserving equivalences, not flows.** Every flow of a smooth
  energy of the arena for a fixed time is one, so the bound holds for flows. Whether a flow
  gives a pointer as good as new even once is not settled
  (`RecordLayer/FreshResetReadsPointer.lean` excludes a class).
* **"As good as new" is the product form** with the same ready set `R` after every history of
  that length. Nothing is claimed for a reset that leaves the pointer evenly spread only on
  average over the carriers, or on different sets after different histories.
* **The carrier sets are compared for histories of one length.** The set `A b` is given with
  the hypothesis; by `fresh_reset_carrier_set` it is determined up to volume zero.
* **The bound is on the least carrier set**, over all `2ⁿ` histories, those of small weight
  included. It is not a bound on the carrier set of a typical history.
* The chain with a new pointer torus for every run (`RecordLayer/ClockedChain.lean`) is not
  of this kind: there the pointer is not reset and the record stays on its torus. The reused
  pointer with no reset (`RecordLayer/ReusedPointer.lean`) is not of this kind either.
* The detector's calibration (UA-24) is assumed in the detector statements, through the form of
  the `Yes` and `No` starts. The weight is not derived.

## References

`RecordLayer/FreshPointerPrice.lean` (`fresh_reset_carrier_set`, `fresh_reset_two_branches`,
`binaryYesStarts`, `binaryNoStarts`, `kMuL_binaryYesStarts`, `kMuL_binaryNoStarts`);
`RecordLayer/FreshResetSecondRun.lean` (`kMuL_branch_then_yes`, `binaryYesStarts_inter_prod`:
the case of two runs); `RecordLayer/FreshReset.lean` (`exists_fresh_reset`);
`RecordLayer/HamiltonianBinaryMeasurement.lean` (`volume_binaryReady`,
`expectation_nonneg_of_idempotent`, `expectation_le_one_of_idempotent`);
`RecordLayer/LapCounter.lean` (`tower_ae_eq_of_eventually_eq`: no stop for good);
`specs/unified-record-spacetime-plan.md` (UA-24); `specs/BACKLOG.md` #445;
`specs/future-work.md`.
-/

@[expose] public section

noncomputable section

open Projectivization MeasureTheory Set Filter CSD.LF4 Matrix.UnitaryGroup
open scoped Manifold ContDiff LinearAlgebra.Projectivization Matrix.Norms.L2Operator Topology
open scoped Matrix ENNReal

namespace CSD.RecordLayer

section Abstract

variable {X T : Type*} [MeasurableSpace X] [MeasurableSpace T] {μ : Measure X} {ν : Measure T}

/-- The state after the first `n` runs, each followed by its reset: `Φ (n − 1) ∘ ⋯ ∘ Φ 0`. -/
def runMap (Φ : ℕ → X × T ≃ᵐ X × T) : ℕ → X × T ≃ᵐ X × T
  | 0 => MeasurableEquiv.refl _
  | n + 1 => (runMap Φ n).trans (Φ n)

theorem runMap_zero (Φ : ℕ → X × T ≃ᵐ X × T) (z : X × T) : runMap Φ 0 z = z := rfl

theorem runMap_succ (Φ : ℕ → X × T ≃ᵐ X × T) (n : ℕ) (z : X × T) :
    runMap Φ (n + 1) z = Φ n (runMap Φ n z) := rfl

theorem measurePreserving_runMap {Φ : ℕ → X × T ≃ᵐ X × T}
    (hΦ : ∀ n, MeasurePreserving (Φ n) (μ.prod ν) (μ.prod ν)) (n : ℕ) :
    MeasurePreserving (runMap Φ n) (μ.prod ν) (μ.prod ν) := by
  induction n with
  | zero => exact MeasurePreserving.id _
  | succ n ih => exact (hΦ n).comp ih

/-- The starts in `S₀` whose runs gave the outcomes `b`, the latest first: the state before
run `k` is in `O o` for the outcome `o` of that run. -/
def historyStarts (Φ : ℕ → X × T ≃ᵐ X × T) (O : Bool → Set (X × T)) (S₀ : Set (X × T)) :
    List Bool → Set (X × T)
  | [] => S₀
  | o :: b => historyStarts Φ O S₀ b ∩ (runMap Φ b.length) ⁻¹' O o

theorem measurableSet_historyStarts (Φ : ℕ → X × T ≃ᵐ X × T) {O : Bool → Set (X × T)}
    (hO : ∀ o, MeasurableSet (O o)) {S₀ : Set (X × T)} (hS₀ : MeasurableSet S₀)
    (b : List Bool) : MeasurableSet (historyStarts Φ O S₀ b) := by
  induction b with
  | nil => exact hS₀
  | cons o b ih => exact ih.inter ((runMap Φ b.length).measurable (hO o))

/-- Two different histories of the same length have no start in common. -/
theorem disjoint_historyStarts (Φ : ℕ → X × T ≃ᵐ X × T) {O : Bool → Set (X × T)}
    (hO : Disjoint (O true) (O false)) (S₀ : Set (X × T)) :
    ∀ {b b' : List Bool}, b.length = b'.length → b ≠ b' →
      Disjoint (historyStarts Φ O S₀ b) (historyStarts Φ O S₀ b') := by
  intro b
  induction b with
  | nil =>
    intro b' hl hne
    cases b' with
    | nil => exact absurd rfl hne
    | cons o' b' => simp at hl
  | cons o b ih =>
    intro b' hl hne
    cases b' with
    | nil => simp at hl
    | cons o' b' =>
      have hl' : b.length = b'.length := by simpa using hl
      by_cases hb : b = b'
      · subst hb
        have ho : o ≠ o' := fun h => hne (by rw [h])
        have hd : Disjoint (O o) (O o') := by
          cases o <;> cases o' <;> first | exact absurd rfl ho | exact hO | exact hO.symm
        exact (hd.preimage _).mono inter_subset_right inter_subset_right
      · exact (ih hl' hb).mono inter_subset_left inter_subset_left

/-- **A pointer as good as new after the history `b`**: the volume on the starts with that
history is carried, by the runs and their resets, to the volume on the carriers of `A b` times
the volume on the ready pointers `R`. -/
def FreshAt (μ : Measure X) (ν : Measure T) (Φ : ℕ → X × T ≃ᵐ X × T) (O : Bool → Set (X × T))
    (S₀ : Set (X × T)) (R : Set T) (A : List Bool → Set X) (b : List Bool) : Prop :=
  Measure.map (runMap Φ b.length) ((μ.prod ν).restrict (historyStarts Φ O S₀ b))
    = (μ.restrict (A b)).prod (ν.restrict R)

variable [SFinite μ] [SFinite ν] {Φ : ℕ → X × T ≃ᵐ X × T} {O : Bool → Set (X × T)}
  {S₀ : Set (X × T)} {R : Set T} {A : List Bool → Set X}

/-- ★★ **The volume of a carrier set.** `μ (A b) · ν R` is the volume of the starts with the
history `b`. -/
theorem measure_cell_mul {b : List Bool} (h : FreshAt μ ν Φ O S₀ R A b) :
    μ (A b) * ν R = (μ.prod ν) (historyStarts Φ O S₀ b) := by
  have h1 := congrArg (fun k : Measure (X × T) => k univ) h
  simp only [Measure.map_apply (runMap Φ b.length).measurable MeasurableSet.univ, preimage_univ,
    Measure.restrict_apply MeasurableSet.univ, univ_inter, Measure.prod_restrict,
    Measure.prod_prod] at h1
  exact h1.symm

/-- ★★★ **The law of the next run.** After a pointer as good as new on the history `b`, the
starts with the history `o :: b` have the volume of the starts of one run that give `o` with the
carrier in `A b` and a ready pointer. -/
theorem measure_historyStarts_cons {o : Bool} (hO : MeasurableSet (O o)) {b : List Bool}
    (h : FreshAt μ ν Φ O S₀ R A b) :
    (μ.prod ν) (historyStarts Φ O S₀ (o :: b)) = (μ.prod ν) (O o ∩ A b ×ˢ R) := by
  have hm := (runMap Φ b.length).measurable
  have h1 := congrArg (fun k : Measure (X × T) => k (O o)) h
  simp only [Measure.map_apply hm hO, Measure.restrict_apply (hm hO), Measure.prod_restrict,
    Measure.restrict_apply hO] at h1
  rw [← h1, historyStarts, inter_comm]

/-- ★★★ **Different histories leave different carriers.** If the pointer is as good as new
after two different histories of the same length, their carrier sets meet in volume zero. -/
theorem measure_cell_inter_eq_zero [IsFiniteMeasure μ]
    (hΦ : ∀ n, MeasurePreserving (Φ n) (μ.prod ν) (μ.prod ν)) (hO : ∀ o, MeasurableSet (O o))
    (hOd : Disjoint (O true) (O false)) (hS₀ : MeasurableSet S₀) (hR : MeasurableSet R)
    (hR0 : ν R ≠ 0) (hRfin : ν R ≠ ⊤) {b b' : List Bool} (hA : MeasurableSet (A b))
    (hl : b.length = b'.length) (hne : b ≠ b')
    (h : FreshAt μ ν Φ O S₀ R A b) (h' : FreshAt μ ν Φ O S₀ R A b') :
    μ (A b ∩ A b') = 0 := by
  unfold FreshAt at h h'
  rw [← hl] at h'
  obtain ⟨A', B', hA', hB', e1, e2, h0, -⟩ := fresh_reset_two_branches (runMap Φ b.length)
    (measurePreserving_runMap hΦ _) (measurableSet_historyStarts Φ hO hS₀ b)
    (measurableSet_historyStarts Φ hO hS₀ b') (disjoint_historyStarts Φ hOd S₀ hl hne) hR hR0
    hRfin (μ.restrict (A b)) (μ.restrict (A b')) h h'
  calc μ (A b ∩ A b') = (μ.restrict (A b')) (A b) := (Measure.restrict_apply hA).symm
    _ = (μ.restrict B') (A b) := by rw [e2]
    _ = μ (B' ∩ A b) := by rw [Measure.restrict_apply hA, inter_comm]
    _ = (μ.restrict (A b)) B' := (Measure.restrict_apply hB').symm
    _ = (μ.restrict A') B' := by rw [e1]
    _ = μ (A' ∩ B') := by rw [Measure.restrict_apply hB', inter_comm]
    _ = 0 := h0

end Abstract

section Detector

variable {N : ℕ} {P : Matrix (Fin (N + 1)) (Fin (N + 1)) ℂ} {L : ℝ}

/-- The starts of one run of the detector that give `Yes` (`true`) and `No` (`false`), the
carrier anywhere. -/
def outcomeStarts (P : Matrix (Fin (N + 1)) (Fin (N + 1)) ℂ) (L : ℝ) :
    Bool → Set (KSigma (N + 1))
  | true => binaryYesStarts P L univ
  | false => binaryNoStarts P L univ

theorem measurableSet_outcomeStarts (hP : P.IsHermitian) (hPP : P * P = P) (hL0 : 0 < L)
    (hL : L < 1 / 4) (o : Bool) : MeasurableSet (outcomeStarts P L o) := by
  cases o
  · exact measurableSet_binaryNoStarts hP hPP hL0 hL MeasurableSet.univ
  · exact measurableSet_binaryYesStarts hP hPP hL0 hL MeasurableSet.univ

theorem volume_binaryReady_ne_zero (hL0 : 0 < L) (hL : L < 1 / 4) :
    (volume : Measure KTorus) (binaryReady L) ≠ 0 := by
  rw [volume_binaryReady hL0.le (by linarith)]
  simpa using hL0

theorem volume_binaryReady_ne_top (hL0 : 0 < L) (hL : L < 1 / 4) :
    (volume : Measure KTorus) (binaryReady L) ≠ ⊤ := by
  rw [volume_binaryReady hL0.le (by linarith)]
  exact ENNReal.ofReal_ne_top

variable {Φ : ℕ → KSigma (N + 1) ≃ᵐ KSigma (N + 1)} {K : Set (CPN (N + 1))}
  {A : List Bool → Set (CPN (N + 1))} {p₀ : CPN (N + 1)}

/-- ★★★ **After `Yes` on top of the history `b`** the carrier set has volume `∫_{A b} ⟨P⟩`. -/
theorem fsMeasure_cell_yes (hP : P.IsHermitian) (hPP : P * P = P) (hL0 : 0 < L)
    (hL : L < 1 / 4) {b : List Bool} (hA : MeasurableSet (A b))
    (h : FreshAt (fsMeasure p₀) (volume : Measure KTorus) Φ (outcomeStarts P L)
      (K ×ˢ binaryReady L) (binaryReady L) A b)
    (h' : FreshAt (fsMeasure p₀) (volume : Measure KTorus) Φ (outcomeStarts P L)
      (K ×ˢ binaryReady L) (binaryReady L) A (true :: b)) :
    fsMeasure p₀ (A (true :: b))
      = ∫⁻ x in A b, ENNReal.ofReal (expectation P x) ∂(fsMeasure p₀) := by
  have h1 := measure_cell_mul h'
  rw [measure_historyStarts_cons (measurableSet_outcomeStarts hP hPP hL0 hL true) h] at h1
  have h2 : (fsMeasure p₀).prod (volume : Measure KTorus)
        (outcomeStarts P L true ∩ A b ×ˢ binaryReady L)
      = (∫⁻ x in A b, ENNReal.ofReal (expectation P x) ∂(fsMeasure p₀))
        * volume (binaryReady L) := by
    have e : outcomeStarts P L true ∩ A b ×ˢ binaryReady L = binaryYesStarts P L (A b) := by
      show binaryYesStarts P L univ ∩ A b ×ˢ binaryReady L = _
      rw [binaryYesStarts_inter_prod, inter_univ]
    rw [e]
    exact kMuL_binaryYesStarts hP hPP hL0 hL p₀ hA
  rw [h2] at h1
  exact (ENNReal.mul_left_inj (volume_binaryReady_ne_zero hL0 hL)
    (volume_binaryReady_ne_top hL0 hL)).1 h1

/-- ★★★ **After `No` on top of the history `b`** the carrier set has volume
`∫_{A b} (1 − ⟨P⟩)`. -/
theorem fsMeasure_cell_no (hP : P.IsHermitian) (hPP : P * P = P) (hL0 : 0 < L)
    (hL : L < 1 / 4) {b : List Bool} (hA : MeasurableSet (A b))
    (h : FreshAt (fsMeasure p₀) (volume : Measure KTorus) Φ (outcomeStarts P L)
      (K ×ˢ binaryReady L) (binaryReady L) A b)
    (h' : FreshAt (fsMeasure p₀) (volume : Measure KTorus) Φ (outcomeStarts P L)
      (K ×ˢ binaryReady L) (binaryReady L) A (false :: b)) :
    fsMeasure p₀ (A (false :: b))
      = ∫⁻ x in A b, ENNReal.ofReal (1 - expectation P x) ∂(fsMeasure p₀) := by
  have h1 := measure_cell_mul h'
  rw [measure_historyStarts_cons (measurableSet_outcomeStarts hP hPP hL0 hL false) h] at h1
  have h2 : (fsMeasure p₀).prod (volume : Measure KTorus)
        (outcomeStarts P L false ∩ A b ×ˢ binaryReady L)
      = (∫⁻ x in A b, ENNReal.ofReal (1 - expectation P x) ∂(fsMeasure p₀))
        * volume (binaryReady L) := by
    have e : outcomeStarts P L false ∩ A b ×ˢ binaryReady L = binaryNoStarts P L (A b) := by
      show binaryNoStarts P L univ ∩ A b ×ˢ binaryReady L = _
      rw [binaryNoStarts_inter_prod, inter_univ]
    rw [e]
    exact kMuL_binaryNoStarts hP hPP hL0 hL p₀ hA
  rw [h2] at h1
  exact (ENNReal.mul_left_inj (volume_binaryReady_ne_zero hL0 hL)
    (volume_binaryReady_ne_top hL0 hL)).1 h1

/-- ★★ **The two carrier sets after a run share out the carrier set before it.** -/
theorem fsMeasure_cell_add (hP : P.IsHermitian) (hPP : P * P = P) (hL0 : 0 < L)
    (hL : L < 1 / 4) {b : List Bool} (hA : MeasurableSet (A b))
    (h : FreshAt (fsMeasure p₀) (volume : Measure KTorus) Φ (outcomeStarts P L)
      (K ×ˢ binaryReady L) (binaryReady L) A b)
    (hy : FreshAt (fsMeasure p₀) (volume : Measure KTorus) Φ (outcomeStarts P L)
      (K ×ˢ binaryReady L) (binaryReady L) A (true :: b))
    (hn : FreshAt (fsMeasure p₀) (volume : Measure KTorus) Φ (outcomeStarts P L)
      (K ×ˢ binaryReady L) (binaryReady L) A (false :: b)) :
    fsMeasure p₀ (A (true :: b)) + fsMeasure p₀ (A (false :: b)) = fsMeasure p₀ (A b) := by
  have hadd := lintegral_add_left (μ := (fsMeasure p₀).restrict (A b))
    (f := fun x => ENNReal.ofReal (expectation P x))
    (ENNReal.measurable_ofReal.comp (continuous_expectation P).measurable)
    (fun x => ENNReal.ofReal (1 - expectation P x))
  rw [fsMeasure_cell_yes hP hPP hL0 hL hA h hy, fsMeasure_cell_no hP hPP hL0 hL hA h hn,
    ← hadd]
  have e : ∀ x : CPN (N + 1),
      ENNReal.ofReal (expectation P x) + ENNReal.ofReal (1 - expectation P x) = 1 := fun x => by
    rw [← ENNReal.ofReal_add (expectation_nonneg_of_idempotent hP hPP x)
      (by linarith [expectation_le_one_of_idempotent hP hPP x])]
    simp
  simp only [e, lintegral_one, Measure.restrict_apply MeasurableSet.univ, univ_inter]

/-- Before any run the carrier set has the volume of the starting carriers `K`. -/
theorem fsMeasure_cell_nil (hL0 : 0 < L) (hL : L < 1 / 4)
    (h : FreshAt (fsMeasure p₀) (volume : Measure KTorus) Φ (outcomeStarts P L)
      (K ×ˢ binaryReady L) (binaryReady L) A []) :
    fsMeasure p₀ (A []) = fsMeasure p₀ K := by
  have h1 := measure_cell_mul h
  rw [historyStarts, Measure.prod_prod] at h1
  exact (ENNReal.mul_left_inj (volume_binaryReady_ne_zero hL0 hL)
    (volume_binaryReady_ne_top hL0 hL)).1 h1

/-- ★★★ **The `2ⁿ` carrier sets have total volume `μ_FS K`.** If the pointer is as good as new
after every history of length at most `n`, the volumes of the carrier sets of the histories of
length `n` add up to the volume of the starting carriers. -/
theorem sum_fsMeasure_cell (hP : P.IsHermitian) (hPP : P * P = P) (hL0 : 0 < L)
    (hL : L < 1 / 4) (hA : ∀ b, MeasurableSet (A b))
    (h : ∀ b, FreshAt (fsMeasure p₀) (volume : Measure KTorus) Φ (outcomeStarts P L)
      (K ×ˢ binaryReady L) (binaryReady L) A b) (n : ℕ) :
    ∑ b : Fin n → Bool, fsMeasure p₀ (A (List.ofFn b)) = fsMeasure p₀ K := by
  induction n with
  | zero => simpa using fsMeasure_cell_nil hL0 hL (h [])
  | succ n ih =>
    rw [← ih, ← (Fin.consEquiv fun _ : Fin (n + 1) => Bool).sum_comp, Fintype.sum_prod_type,
      Fintype.sum_bool, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun c _ => ?_
    have e : ∀ o : Bool,
        List.ofFn ((Fin.consEquiv fun _ : Fin (n + 1) => Bool) (o, c)) = o :: List.ofFn c :=
      fun o => by simp [List.ofFn_succ, Fin.consEquiv]
    rw [e true, e false]
    exact fsMeasure_cell_add hP hPP hL0 hL (hA _) (h _) (h _) (h _)

/-- ★★★ **The resource bound.** If the pointer is as good as new after every history and every
history of length `n` has a carrier set of volume at least `v`, then `2ⁿ v ≤ μ_FS K`. -/
theorem two_pow_mul_le_of_le_cell (hP : P.IsHermitian) (hPP : P * P = P) (hL0 : 0 < L)
    (hL : L < 1 / 4) (hA : ∀ b, MeasurableSet (A b))
    (h : ∀ b, FreshAt (fsMeasure p₀) (volume : Measure KTorus) Φ (outcomeStarts P L)
      (K ×ˢ binaryReady L) (binaryReady L) A b) (n : ℕ) {v : ℝ≥0∞}
    (hv : ∀ b : Fin n → Bool, v ≤ fsMeasure p₀ (A (List.ofFn b))) :
    2 ^ n * v ≤ fsMeasure p₀ K := by
  rw [← sum_fsMeasure_cell hP hPP hL0 hL hA h n]
  calc (2 : ℝ≥0∞) ^ n * v = ∑ _b : Fin n → Bool, v := by
        rw [Finset.sum_const, Finset.card_univ, Fintype.card_fun, Fintype.card_bool,
          Fintype.card_fin, nsmul_eq_mul]
        push_cast
        rfl
    _ ≤ ∑ b : Fin n → Bool, fsMeasure p₀ (A (List.ofFn b)) :=
        Finset.sum_le_sum fun b _ => hv b

/-- ★★ **Some history has a small carrier set**: of volume at most `μ_FS K / 2ⁿ`. -/
theorem exists_cell_le (hP : P.IsHermitian) (hPP : P * P = P) (hL0 : 0 < L)
    (hL : L < 1 / 4) (hA : ∀ b, MeasurableSet (A b))
    (h : ∀ b, FreshAt (fsMeasure p₀) (volume : Measure KTorus) Φ (outcomeStarts P L)
      (K ×ˢ binaryReady L) (binaryReady L) A b) (n : ℕ) :
    ∃ b : Fin n → Bool, fsMeasure p₀ (A (List.ofFn b)) ≤ fsMeasure p₀ K / 2 ^ n := by
  have h2 : (2 : ℝ≥0∞) ^ n ≠ 0 := by positivity
  have h2t : (2 : ℝ≥0∞) ^ n ≠ ⊤ := ENNReal.pow_ne_top (by norm_num)
  obtain ⟨b₀, -, hmin⟩ := Finset.exists_min_image Finset.univ
    (fun b : Fin n → Bool => fsMeasure p₀ (A (List.ofFn b))) Finset.univ_nonempty
  refine ⟨b₀, ?_⟩
  rw [ENNReal.le_div_iff_mul_le (Or.inl h2) (Or.inl h2t), mul_comm]
  exact two_pow_mul_le_of_le_cell hP hPP hL0 hL hA h n fun b => hmin b (Finset.mem_univ b)

/-- The carrier sets of the reset of `FreshReset.lean`, for one run. -/
def oneRunCells (P : Matrix (Fin (N + 1)) (Fin (N + 1)) ℂ) (K : Set (CPN (N + 1))) :
    List Bool → Set (CPN (N + 1))
  | [] => K
  | [true] => K ∩ {x | 1 / 2 < expectation P x}
  | [false] => K ∩ {x | expectation P x < 1 / 2}
  | _ => ∅

/-- ★★ **One run: the hypothesis is met.** With a flip `c` of the carriers that keeps `K`,
there is one volume-preserving equivalence, used as the run with its reset, after which the
pointer is as good as new before the run and after each of its two outcomes. -/
theorem exists_freshAt_one {c : CPN (N + 1) → CPN (N + 1)} (hP : P.IsHermitian)
    (hPP : P * P = P) (hL0 : 0 < L) (hL : L < 1 / 4) (p₀ : CPN (N + 1)) (hK : MeasurableSet K)
    (hc : ∀ x, c (c x) = x) (hcp : MeasurePreserving c (fsMeasure p₀) (fsMeasure p₀))
    (hce : ∀ x, expectation P (c x) = 1 - expectation P x) (hcK : ∀ x, x ∈ K → c x ∈ K)
    (hhalf : fsMeasure p₀ {x | expectation P x = 1 / 2} = 0) :
    ∃ Φ : KSigma (N + 1) ≃ᵐ KSigma (N + 1), MeasurePreserving Φ (kMuL p₀) (kMuL p₀)
      ∧ ∀ b : List Bool, b.length ≤ 1 →
        FreshAt (fsMeasure p₀) (volume : Measure KTorus) (fun _ => Φ) (outcomeStarts P L)
          (K ×ˢ binaryReady L) (binaryReady L) (oneRunCells P K) b := by
  obtain ⟨Φ, hΦ, -, hy, hn⟩ := exists_fresh_reset hP hPP hL0 hL p₀ hK hc hcp hce hcK hhalf
  refine ⟨Φ, hΦ, fun b hb => ?_⟩
  have eY : K ×ˢ binaryReady L ∩ binaryYesStarts P L univ = binaryYesStarts P L K := by
    rw [inter_comm, binaryYesStarts_inter_prod, inter_univ]
  have eN : K ×ˢ binaryReady L ∩ binaryNoStarts P L univ = binaryNoStarts P L K := by
    rw [inter_comm, binaryNoStarts_inter_prod, inter_univ]
  match b, hb with
  | [], _ =>
    show Measure.map id (((fsMeasure p₀).prod volume).restrict (K ×ˢ binaryReady L)) = _
    rw [Measure.map_id, Measure.prod_restrict]
    rfl
  | [true], _ =>
    show Measure.map Φ (((fsMeasure p₀).prod volume).restrict
      (K ×ˢ binaryReady L ∩ id ⁻¹' binaryYesStarts P L univ)) = _
    rw [preimage_id, eY]
    exact hy
  | [false], _ =>
    show Measure.map Φ (((fsMeasure p₀).prod volume).restrict
      (K ×ˢ binaryReady L ∩ id ⁻¹' binaryNoStarts P L univ)) = _
    rw [preimage_id, eN]
    exact hn
  | _ :: _ :: _, hb => simp at hb

end Detector

end CSD.RecordLayer
