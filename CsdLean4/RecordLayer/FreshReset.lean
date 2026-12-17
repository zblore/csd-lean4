/-
Copyright (c) 2026 Zayn Blore. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zayn Blore
-/
module

public import CsdLean4.RecordLayer.FreshPointerPrice
public import CsdLean4.RecordLayer.NearCalibratedRate

/-!
# RecordLayer/FreshReset: a reset that gives a pointer as good as new

**TERM-SCOPE(Hamiltonian)** — this module uses the *restricted* sense of "Hamiltonian";
`specs/TERMS.md` records what is backed and what is not.

**Category:** 7-SigmaLayer (dynamical measurement). The author's programme of 2026-12-13
("Physical origin of quantum measurement"), Task 5, the fresh pointer. BACKLOG #445.

`FreshPointerPrice.lean` proves what a reset to a pointer as good as new must do: it carries the
`Yes` starts onto `A × ready` and the `No` starts onto `B × ready`, with `μ_FS A = ∫ ⟨P⟩` and
`μ_FS B = ∫ (1 − ⟨P⟩)`. This module builds one.

Suppose the carriers have a flip `c`: a measurable map with `c (c x) = x` that preserves `μ_FS`
and turns the weight `⟨P⟩` into `1 − ⟨P⟩`. Write `p = ⟨P⟩(x)` and `t` for the pointer's first
angle. The `Yes` starts are `t > L (1 − p)`. The reset exchanges two regions and leaves every
other point alone:

* `p < 1/2` and `L (1 − p) < t < L`: the `Yes` starts of the carriers that favour `No`;
* `p > 1/2` and `0 < t < L (1 − p)`: the `No` starts of the carriers that favour `Yes`.

It exchanges them by `(x, t) ↦ (c x, L − t)`. Afterwards the `Yes` starts are the carriers with
`p > 1/2` and every ready pointer, and the `No` starts are the carriers with `p < 1/2` and every
ready pointer, up to volume zero.

## Main results

* `swapOn`, `swapEquiv`, `measurePreserving_swapOn` — exchange a set with itself by an
  involution, as a measure-preserving equivalence.
* `reflectMap`, `swapSet` — the exchange and the two regions.
* ★★★ `exists_fresh_reset` — the reset, for any flip `c` and any set `K` of carriers that the
  flip keeps.
* `sysFlip`, ★★★ `exists_fresh_reset_threeQubit` — the system with two registers on `ℂ⁸` has
  such a flip (exchange the system's two values), and `⟨P⟩ = 1/2` has volume zero there.

## Exact scope

* The reset is a measurable equivalence that preserves `μ_FS ⊗ vol`. It is its own inverse. It
  is not continuous: it is the identity outside the two regions and a reflection inside. **It
  is not a flow, and no flow that does this is built.** A flow preserves more than volume, and
  whether a flow can carry the `Yes` starts onto `A × ready` is not settled here.
  `RecordLayer/FreshResetReadsPointer.lean` excludes the resets whose carrier motion does not
  read the first angle, the detector flows among them.
* The pointer's part of the exchange, `t ↦ L − t`, reverses the pointer torus's orientation.
* The hypothesis is a flip of the carriers. It needs `P` and `1 − P` of the same rank. The
  instance is the system with two registers.
* After this reset the carrier holds the record (`p > 1/2` after `Yes`), as
  `fresh_reset_two_branches` says it must. What a second run reads from such carriers is in
  `RecordLayer/FreshResetSecondRun.lean`.
* The detector's calibration (UA-24) is assumed. The weight is not derived.

## References

`RecordLayer/FreshPointerPrice.lean` (`fresh_reset_price`, `binaryYesStarts`, `binaryNoStarts`);
`RecordLayer/NearCalibratedRate.lean` (`permUnitary`, `fsMeasure_free_eq`);
`RecordLayer/RepeatableBinaryInstance.lean` (`bitProj`, `sysYes`);
`specs/unified-record-spacetime-plan.md` (UA-24); `specs/BACKLOG.md` #445; `specs/future-work.md`.
-/

@[expose] public section

noncomputable section

open Projectivization MeasureTheory Set Filter CSD.LF4 Matrix.UnitaryGroup
open scoped Manifold ContDiff LinearAlgebra.Projectivization Matrix.Norms.L2Operator Topology
open scoped Matrix ENNReal

namespace CSD.RecordLayer

section Swap

variable {α : Type*} [MeasurableSpace α] {σ : α → α} {S : Set α}

open Classical in
/-- Apply `σ` on `S` and leave every other point alone. -/
def swapOn (σ : α → α) (S : Set α) : α → α := S.piecewise σ id

omit [MeasurableSpace α] in
theorem swapOn_of_mem {z : α} (h : z ∈ S) : swapOn σ S z = σ z := by
  classical
  exact Set.piecewise_eq_of_mem _ _ _ h

omit [MeasurableSpace α] in
theorem swapOn_of_notMem {z : α} (h : z ∉ S) : swapOn σ S z = z := by
  classical
  exact Set.piecewise_eq_of_notMem _ _ _ h

omit [MeasurableSpace α] in
theorem swapOn_swapOn (hσ : ∀ z, σ (σ z) = z) (hS : ∀ z, z ∈ S → σ z ∈ S) (z : α) :
    swapOn σ S (swapOn σ S z) = z := by
  by_cases h : z ∈ S
  · rw [swapOn_of_mem h, swapOn_of_mem (hS z h), hσ]
  · rw [swapOn_of_notMem h, swapOn_of_notMem h]

theorem measurable_swapOn (hσm : Measurable σ) (hSm : MeasurableSet S) :
    Measurable (swapOn σ S) := by
  classical
  exact Measurable.piecewise hSm hσm measurable_id

/-- The exchange of `S` with itself by an involution, as a measurable equivalence. -/
def swapEquiv (σ : α → α) (S : Set α) (hσ : ∀ z, σ (σ z) = z) (hS : ∀ z, z ∈ S → σ z ∈ S)
    (hσm : Measurable σ) (hSm : MeasurableSet S) : α ≃ᵐ α where
  toEquiv := ⟨swapOn σ S, swapOn σ S, swapOn_swapOn hσ hS, swapOn_swapOn hσ hS⟩
  measurable_toFun := measurable_swapOn hσm hSm
  measurable_invFun := measurable_swapOn hσm hSm

/-- The exchange preserves every measure that `σ` preserves. -/
theorem measurePreserving_swapOn {m : Measure α} (hσ : ∀ z, σ (σ z) = z)
    (hS : ∀ z, z ∈ S → σ z ∈ S) (hσp : MeasurePreserving σ m m) (hSm : MeasurableSet S) :
    MeasurePreserving (swapOn σ S) m m := by
  refine ⟨measurable_swapOn hσp.measurable hSm, ?_⟩
  ext E hE
  rw [Measure.map_apply (measurable_swapOn hσp.measurable hSm) hE]
  have hback : ∀ z, σ z ∈ S → z ∈ S := fun z h => by
    have := hS _ h
    rwa [hσ] at this
  have hpre : swapOn σ S ⁻¹' E = σ ⁻¹' (S ∩ E) ∪ (E \ S) := by
    ext z
    by_cases h : z ∈ S
    · have h' : σ z ∈ S := hS z h
      simp [swapOn_of_mem h, h, h']
    · have h' : σ z ∉ S := fun h' => h (hback z h')
      simp [swapOn_of_notMem h, h, h']
  have hd : Disjoint (σ ⁻¹' (S ∩ E)) (E \ S) :=
    disjoint_left.2 fun z h1 h2 => h2.2 (hback z h1.1)
  rw [hpre, measure_union hd (hE.diff hSm),
    hσp.measure_preimage (hSm.inter hE).nullMeasurableSet, inter_comm,
    measure_inter_add_sdiff E hSm]

variable {X T : Type*} [MeasurableSpace X] [MeasurableSpace T] {μ : Measure X} {ν : Measure T}
  [SFinite μ] [SFinite ν]

/-- If the image of `Y` is `A × R` up to measure zero, the measure on `Y` is carried to the
product of the measures on `A` and on `R`. -/
theorem map_restrict_eq_prod_of_ae_eq (Φ : X × T ≃ᵐ X × T)
    (hΦ : MeasurePreserving Φ (μ.prod ν) (μ.prod ν)) {Y : Set (X × T)} {A : Set X} {R : Set T}
    (h : Φ '' Y =ᵐ[μ.prod ν] A ×ˢ R) :
    Measure.map Φ ((μ.prod ν).restrict Y) = (μ.restrict A).prod (ν.restrict R) := by
  rw [map_restrict_eq_restrict_image Φ hΦ Y, Measure.restrict_congr_set h, Measure.prod_restrict]

end Swap

section Detector

variable {N : ℕ} {P : Matrix (Fin (N + 1)) (Fin (N + 1)) ℂ} {c : CPN (N + 1) → CPN (N + 1)}
  {L : ℝ} {K : Set (CPN (N + 1))}

/-- The exchange: flip the carrier by `c` and send the pointer's first angle `t` to `L − t`. -/
def reflectMap (c : CPN (N + 1) → CPN (N + 1)) (L : ℝ) (z : KSigma (N + 1)) : KSigma (N + 1) :=
  (c z.1, ((L : CircleFibre) - z.2.1, z.2.2))

theorem reflectMap_reflectMap (hc : ∀ x, c (c x) = x) (z : KSigma (N + 1)) :
    reflectMap c L (reflectMap c L z) = z := by
  simp [reflectMap, hc]

theorem measurePreserving_reflectMap (p₀ : CPN (N + 1))
    (hcp : MeasurePreserving c (fsMeasure p₀) (fsMeasure p₀)) :
    MeasurePreserving (reflectMap c L) (kMuL p₀) (kMuL p₀) := by
  have h1 : MeasurePreserving (fun θ : CircleFibre => (L : CircleFibre) - θ) volume volume :=
    Measure.measurePreserving_sub_left volume _
  have h2 : MeasurePreserving
      (Prod.map (fun θ : CircleFibre => (L : CircleFibre) - θ) (id : CircleFibre → CircleFibre))
      (volume : Measure KTorus) volume := by
    rw [Measure.volume_eq_prod]
    exact h1.prod (MeasurePreserving.id _)
  exact hcp.prod h2

/-- The reflection `t ↦ L − t` in the canonical representative, for `0 < t < L`. -/
theorem rep_coe_sub (hL : L ≤ 1) {θ : CircleFibre} (h : rep θ ∈ Ioo (0 : ℝ) L) :
    rep ((L : CircleFibre) - θ) = L - rep θ := by
  have hθ : (L : CircleFibre) - θ = ((L - rep θ : ℝ) : CircleFibre) := by
    rw [AddCircle.coe_sub, coe_rep]
  rw [hθ, rep_coe_of_mem_Ioc ⟨by linarith [h.2], by linarith [h.1]⟩]

/-- The two regions the reset exchanges: the `Yes` starts of the carriers with `⟨P⟩ < 1/2`, and
the `No` starts of the carriers with `⟨P⟩ > 1/2`, with `0 < t < L`. -/
def swapSet (P : Matrix (Fin (N + 1)) (Fin (N + 1)) ℂ) (L : ℝ) (K : Set (CPN (N + 1))) :
    Set (KSigma (N + 1)) :=
  {z | z.1 ∈ K ∧ rep z.2.2 ∈ Ioc (0 : ℝ) (1 / 32) ∧ rep z.2.1 ∈ Ioo (0 : ℝ) L
    ∧ ((expectation P z.1 < 1 / 2 ∧ L * (1 - expectation P z.1) < rep z.2.1)
      ∨ (1 / 2 < expectation P z.1 ∧ rep z.2.1 < L * (1 - expectation P z.1)))}

theorem measurableSet_swapSet (hK : MeasurableSet K) : MeasurableSet (swapSet P L K) := by
  have hp : Measurable fun z : KSigma (N + 1) => expectation P z.1 :=
    (continuous_expectation P).measurable.comp measurable_fst
  have h1 : Measurable fun z : KSigma (N + 1) => rep z.2.1 :=
    measurable_rep.comp (measurable_fst.comp measurable_snd)
  have h2 : Measurable fun z : KSigma (N + 1) => rep z.2.2 :=
    measurable_rep.comp (measurable_snd.comp measurable_snd)
  have hq : Measurable fun z : KSigma (N + 1) => L * (1 - expectation P z.1) :=
    measurable_const.mul (measurable_const.sub hp)
  exact (measurable_fst hK).inter ((h2 measurableSet_Ioc).inter ((h1 measurableSet_Ioo).inter
    (((measurableSet_lt hp measurable_const).inter (measurableSet_lt hq h1)).union
      ((measurableSet_lt measurable_const hp).inter (measurableSet_lt h1 hq)))))

theorem reflectMap_mem_swapSet (hL : L ≤ 1)
    (hce : ∀ x, expectation P (c x) = 1 - expectation P x) (hcK : ∀ x, x ∈ K → c x ∈ K)
    (z : KSigma (N + 1)) (hz : z ∈ swapSet P L K) : reflectMap c L z ∈ swapSet P L K := by
  obtain ⟨hk, h2, h1, hd⟩ := hz
  have hr : rep (reflectMap c L z).2.1 = L - rep z.2.1 := rep_coe_sub hL h1
  have he : expectation P (reflectMap c L z).1 = 1 - expectation P z.1 := hce z.1
  refine ⟨hcK _ hk, h2, ?_, ?_⟩
  · rw [hr]
    exact ⟨by linarith [h1.2], by linarith [h1.1]⟩
  · rw [hr, he]
    rcases hd with ⟨ha, hb⟩ | ⟨ha, hb⟩
    · exact Or.inr ⟨by linarith, by linarith⟩
    · exact Or.inl ⟨by linarith, by linarith⟩

theorem mem_binaryYesStarts_iff (hP : P.IsHermitian) (hPP : P * P = P) (hL0 : 0 < L)
    (hL : L < 1 / 4) (z : KSigma (N + 1)) :
    z ∈ binaryYesStarts P L K
      ↔ z.1 ∈ K ∧ z.2 ∈ binaryReady L ∧ L * (1 - expectation P z.1) < rep z.2.1 := by
  simp only [binaryYesStarts, binaryYesSet_eq hP hPP hL0 hL, mem_ofPred_eq]

theorem mem_binaryNoStarts_iff (hP : P.IsHermitian) (hPP : P * P = P) (hL0 : 0 < L)
    (hL : L < 1 / 4) (z : KSigma (N + 1)) :
    z ∈ binaryNoStarts P L K
      ↔ z.1 ∈ K ∧ z.2 ∈ binaryReady L ∧ rep z.2.1 ≤ L * (1 - expectation P z.1) := by
  simp only [binaryNoStarts, binaryNoSet_eq hP hPP hL0 hL, mem_ofPred_eq]

/-- Off three sets of volume zero, the reset carries a point into the `Yes` starts exactly when
its carrier has `⟨P⟩ > 1/2` and its pointer is ready. -/
theorem swapOn_mem_binaryYesStarts_iff (hP : P.IsHermitian) (hPP : P * P = P) (hL0 : 0 < L)
    (hL : L < 1 / 4) (hce : ∀ x, expectation P (c x) = 1 - expectation P x)
    (hcK : ∀ x, x ∈ K → c x ∈ K) (z : KSigma (N + 1)) (hne : expectation P z.1 ≠ 1 / 2)
    (hneL : rep z.2.1 ≠ L) (hneT : rep z.2.1 ≠ L * (1 - expectation P z.1)) :
    swapOn (reflectMap c L) (swapSet P L K) z ∈ binaryYesStarts P L K
      ↔ z ∈ (K ∩ {x | 1 / 2 < expectation P x}) ×ˢ binaryReady L := by
  have hp0 := expectation_nonneg_of_idempotent hP hPP z.1
  by_cases hS : z ∈ swapSet P L K
  · rw [swapOn_of_mem hS, mem_binaryYesStarts_iff hP hPP hL0 hL]
    obtain ⟨hk, h2, h1, hd⟩ := hS
    have hr : rep (reflectMap c L z).2.1 = L - rep z.2.1 := rep_coe_sub (by linarith) h1
    have he : expectation P (reflectMap c L z).1 = 1 - expectation P z.1 := hce z.1
    rcases hd with ⟨ha, hb⟩ | ⟨ha, hb⟩
    · constructor
      · rintro ⟨-, -, h⟩
        rw [hr, he] at h
        linarith
      · rintro ⟨⟨-, h⟩, -⟩
        exact absurd h (not_lt.2 ha.le)
    · constructor
      · intro _
        exact ⟨⟨hk, ha⟩, ⟨h1.1, h1.2.le⟩, h2⟩
      · intro _
        refine ⟨hcK _ hk, ⟨?_, h2⟩, ?_⟩
        · rw [hr]
          exact ⟨by linarith [h1.2], by linarith [h1.1]⟩
        · rw [hr, he]
          linarith
  · rw [swapOn_of_notMem hS, mem_binaryYesStarts_iff hP hPP hL0 hL]
    constructor
    · rintro ⟨hk, hr, ht⟩
      refine ⟨⟨hk, ?_⟩, hr⟩
      by_contra hlt
      have hp : expectation P z.1 < 1 / 2 := lt_of_le_of_ne (not_lt.1 hlt) hne
      exact hS ⟨hk, hr.2, ⟨hr.1.1, lt_of_le_of_ne hr.1.2 hneL⟩, Or.inl ⟨hp, ht⟩⟩
    · rintro ⟨⟨hk, hp⟩, hr⟩
      refine ⟨hk, hr, ?_⟩
      by_contra hle
      have hlt : rep z.2.1 < L * (1 - expectation P z.1) := lt_of_le_of_ne (not_lt.1 hle) hneT
      exact hS ⟨hk, hr.2, ⟨hr.1.1, by nlinarith [mul_nonneg hL0.le hp0]⟩, Or.inr ⟨hp, hlt⟩⟩

/-- Off three sets of volume zero, the reset carries a point into the `No` starts exactly when
its carrier has `⟨P⟩ < 1/2` and its pointer is ready. -/
theorem swapOn_mem_binaryNoStarts_iff (hP : P.IsHermitian) (hPP : P * P = P) (hL0 : 0 < L)
    (hL : L < 1 / 4) (hce : ∀ x, expectation P (c x) = 1 - expectation P x)
    (hcK : ∀ x, x ∈ K → c x ∈ K) (z : KSigma (N + 1)) (hne : expectation P z.1 ≠ 1 / 2)
    (hneL : rep z.2.1 ≠ L) (hneT : rep z.2.1 ≠ L * (1 - expectation P z.1)) :
    swapOn (reflectMap c L) (swapSet P L K) z ∈ binaryNoStarts P L K
      ↔ z ∈ (K ∩ {x | expectation P x < 1 / 2}) ×ˢ binaryReady L := by
  have hp0 := expectation_nonneg_of_idempotent hP hPP z.1
  by_cases hS : z ∈ swapSet P L K
  · rw [swapOn_of_mem hS, mem_binaryNoStarts_iff hP hPP hL0 hL]
    obtain ⟨hk, h2, h1, hd⟩ := hS
    have hr : rep (reflectMap c L z).2.1 = L - rep z.2.1 := rep_coe_sub (by linarith) h1
    have he : expectation P (reflectMap c L z).1 = 1 - expectation P z.1 := hce z.1
    rcases hd with ⟨ha, hb⟩ | ⟨ha, hb⟩
    · constructor
      · intro _
        exact ⟨⟨hk, ha⟩, ⟨h1.1, h1.2.le⟩, h2⟩
      · intro _
        refine ⟨hcK _ hk, ⟨?_, h2⟩, ?_⟩
        · rw [hr]
          exact ⟨by linarith [h1.2], by linarith [h1.1]⟩
        · rw [hr, he]
          linarith
    · constructor
      · rintro ⟨-, -, h⟩
        rw [hr, he] at h
        linarith
      · rintro ⟨⟨-, h⟩, -⟩
        exact absurd h (not_lt.2 ha.le)
  · rw [swapOn_of_notMem hS, mem_binaryNoStarts_iff hP hPP hL0 hL]
    constructor
    · rintro ⟨hk, hr, ht⟩
      refine ⟨⟨hk, ?_⟩, hr⟩
      by_contra hlt
      have hp : 1 / 2 < expectation P z.1 := lt_of_le_of_ne (not_lt.1 hlt) (Ne.symm hne)
      have hlt' : rep z.2.1 < L * (1 - expectation P z.1) := lt_of_le_of_ne ht hneT
      exact hS ⟨hk, hr.2, ⟨hr.1.1, by nlinarith [mul_nonneg hL0.le hp0]⟩, Or.inr ⟨hp, hlt'⟩⟩
    · rintro ⟨⟨hk, hp⟩, hr⟩
      refine ⟨hk, hr, ?_⟩
      by_contra hle
      exact hS ⟨hk, hr.2, ⟨hr.1.1, lt_of_le_of_ne hr.1.2 hneL⟩, Or.inl ⟨hp, not_le.1 hle⟩⟩

/-- The starts whose pointer's first angle is a given function of the carrier have volume
zero. -/
theorem kMuL_graph_null (p₀ : CPN (N + 1)) {f : CPN (N + 1) → ℝ} (hf : Measurable f) :
    kMuL p₀ {z : KSigma (N + 1) | rep z.2.1 = f z.1} = 0 := by
  have hm : MeasurableSet {z : KSigma (N + 1) | rep z.2.1 = f z.1} :=
    measurableSet_eq_fun (measurable_rep.comp (measurable_fst.comp measurable_snd))
      (hf.comp measurable_fst)
  have hsec : ∀ x : CPN (N + 1),
      (volume : Measure KTorus) (Prod.mk x ⁻¹' {z : KSigma (N + 1) | rep z.2.1 = f z.1}) = 0 := by
    intro x
    have hs : Prod.mk x ⁻¹' {z : KSigma (N + 1) | rep z.2.1 = f z.1}
        = (rep ⁻¹' {f x}) ×ˢ (univ : Set CircleFibre) := by
      ext q
      simp
    rw [hs, Measure.volume_eq_prod, Measure.prod_prod,
      volume_rep_preimage (measurableSet_singleton _),
      measure_mono_null inter_subset_left Real.volume_singleton, zero_mul]
  show ((fsMeasure p₀).prod (volume : Measure KTorus)) _ = 0
  rw [Measure.prod_apply hm, lintegral_congr hsec, lintegral_zero]

/-- ★★★ **A reset that gives a pointer as good as new.** Let `c` be a flip of the carriers: a
measurable involution that preserves `μ_FS` and turns `⟨P⟩` into `1 − ⟨P⟩`, with `⟨P⟩ = 1/2` of
volume zero, and let `K` be a set of carriers that the flip keeps. There is a volume-preserving
equivalence of the arena, its own inverse, that carries the volume on the `Yes` starts to
`μ_FS` on `K ∩ {⟨P⟩ > 1/2}` times the volume on the ready pairs, and the volume on the `No`
starts to `μ_FS` on `K ∩ {⟨P⟩ < 1/2}` times the volume on the ready pairs. -/
theorem exists_fresh_reset (hP : P.IsHermitian) (hPP : P * P = P) (hL0 : 0 < L)
    (hL : L < 1 / 4) (p₀ : CPN (N + 1)) (hK : MeasurableSet K) (hc : ∀ x, c (c x) = x)
    (hcp : MeasurePreserving c (fsMeasure p₀) (fsMeasure p₀))
    (hce : ∀ x, expectation P (c x) = 1 - expectation P x) (hcK : ∀ x, x ∈ K → c x ∈ K)
    (hhalf : fsMeasure p₀ {x | expectation P x = 1 / 2} = 0) :
    ∃ Φ : KSigma (N + 1) ≃ᵐ KSigma (N + 1), MeasurePreserving Φ (kMuL p₀) (kMuL p₀)
      ∧ (∀ z, Φ (Φ z) = z)
      ∧ Measure.map Φ ((kMuL p₀).restrict (binaryYesStarts P L K))
        = ((fsMeasure p₀).restrict (K ∩ {x | 1 / 2 < expectation P x})).prod
          ((volume : Measure KTorus).restrict (binaryReady L))
      ∧ Measure.map Φ ((kMuL p₀).restrict (binaryNoStarts P L K))
        = ((fsMeasure p₀).restrict (K ∩ {x | expectation P x < 1 / 2})).prod
          ((volume : Measure KTorus).restrict (binaryReady L)) := by
  have hσ : ∀ z, reflectMap c L (reflectMap c L z) = z := reflectMap_reflectMap hc
  have hS : ∀ z, z ∈ swapSet P L K → reflectMap c L z ∈ swapSet P L K :=
    reflectMap_mem_swapSet (by linarith) hce hcK
  have hσp : MeasurePreserving (reflectMap c L) (kMuL p₀) (kMuL p₀) :=
    measurePreserving_reflectMap p₀ hcp
  have hSm : MeasurableSet (swapSet P L K) := measurableSet_swapSet hK
  have hinv : ∀ z, swapOn (reflectMap c L) (swapSet P L K)
      (swapOn (reflectMap c L) (swapSet P L K) z) = z := swapOn_swapOn hσ hS
  have hΦ : MeasurePreserving (swapEquiv (reflectMap c L) (swapSet P L K) hσ hS hσp.measurable hSm)
      (kMuL p₀) (kMuL p₀) := measurePreserving_swapOn hσ hS hσp hSm
  have himg : ∀ Y : Set (KSigma (N + 1)),
      (swapEquiv (reflectMap c L) (swapSet P L K) hσ hS hσp.measurable hSm) '' Y
        = swapOn (reflectMap c L) (swapSet P L K) ⁻¹' Y := by
    intro Y
    ext z
    constructor
    · rintro ⟨w, hw, rfl⟩
      show swapOn (reflectMap c L) (swapSet P L K)
        (swapOn (reflectMap c L) (swapSet P L K) w) ∈ Y
      rw [hinv]
      exact hw
    · intro h
      exact ⟨swapOn (reflectMap c L) (swapSet P L K) z, h, hinv z⟩
  have hpm : Measurable fun x : CPN (N + 1) => expectation P x :=
    (continuous_expectation P).measurable
  have hnull : ∀ᵐ z ∂(kMuL p₀), expectation P z.1 ≠ 1 / 2 ∧ rep z.2.1 ≠ L
      ∧ rep z.2.1 ≠ L * (1 - expectation P z.1) := by
    have ha : kMuL p₀ {z : KSigma (N + 1) | expectation P z.1 = 1 / 2} = 0 := by
      have hs : {z : KSigma (N + 1) | expectation P z.1 = 1 / 2}
          = {x : CPN (N + 1) | expectation P x = 1 / 2} ×ˢ (univ : Set KTorus) := by
        ext z
        simp
      rw [hs]
      show ((fsMeasure p₀).prod (volume : Measure KTorus)) _ = 0
      rw [Measure.prod_prod, hhalf, zero_mul]
    have hb := kMuL_graph_null p₀ (measurable_const : Measurable fun _ : CPN (N + 1) => L)
    have hd := kMuL_graph_null p₀ (measurable_const.mul (measurable_const.sub hpm) :
      Measurable fun x : CPN (N + 1) => L * (1 - expectation P x))
    filter_upwards [measure_eq_zero_iff_ae_notMem.1 ha, measure_eq_zero_iff_ae_notMem.1 hb,
      measure_eq_zero_iff_ae_notMem.1 hd] with z h1 h2 h3 using ⟨h1, h2, h3⟩
  refine ⟨swapEquiv (reflectMap c L) (swapSet P L K) hσ hS hσp.measurable hSm, hΦ, hinv, ?_, ?_⟩
  · refine map_restrict_eq_prod_of_ae_eq (μ := fsMeasure p₀) (ν := (volume : Measure KTorus))
      _ hΦ ?_
    rw [himg]
    refine eventuallyEqSet_iff.2 ?_
    filter_upwards [hnull] with z hz
    exact swapOn_mem_binaryYesStarts_iff hP hPP hL0 hL hce hcK z hz.1 hz.2.1 hz.2.2
  · refine map_restrict_eq_prod_of_ae_eq (μ := fsMeasure p₀) (ν := (volume : Measure KTorus))
      _ hΦ ?_
    rw [himg]
    refine eventuallyEqSet_iff.2 ?_
    filter_upwards [hnull] with z hz
    exact swapOn_mem_binaryNoStarts_iff hP hPP hL0 hL hce hcK z hz.1 hz.2.1 hz.2.2

end Detector

section ThreeQubit

/-- The exchange of the system's two values on `ℂ⁸`: the index `i` goes to `i + 4`. -/
def sysFlip : Equiv.Perm (Fin (7 + 1)) := Equiv.addRight (4 : Fin (7 + 1))

theorem sysFlip_sysFlip (i : Fin (7 + 1)) : sysFlip (sysFlip i) = i := by
  revert i
  decide

theorem permUnitary_sysFlip_smul_smul (x : CPN (7 + 1)) :
    permUnitary sysFlip • permUnitary sysFlip • x = x := by
  have h : permUnitary sysFlip * permUnitary sysFlip = 1 := by
    apply Subtype.ext
    show sysFlip.permMatrix ℂ * sysFlip.permMatrix ℂ = 1
    rw [← Matrix.permMatrix_mul]
    have h1 : sysFlip * sysFlip = 1 := Equiv.ext sysFlip_sysFlip
    rw [h1, Matrix.permMatrix_one]
  rw [smul_smul, h, one_smul]

/-- The flip turns the weight on "the system is `1`" into its complement. -/
theorem expectation_sysYes_sysFlip (x : CPN (7 + 1)) :
    expectation (bitProj sysYes) (permUnitary sysFlip • x)
      = 1 - expectation (bitProj sysYes) x := by
  have hs := momentMap_sum_eq_one x
  have h0 : sysFlip 4 = 0 := by decide
  have h1 : sysFlip 5 = 1 := by decide
  have h2 : sysFlip 6 = 2 := by decide
  have h3 : sysFlip 7 = 3 := by decide
  rw [expectation_bitProj_eq_sum, expectation_bitProj_eq_sum]
  simp only [momentMap_permUnitary_smul]
  rw [Fin.sum_univ_eight] at hs ⊢
  rw [Fin.sum_univ_eight]
  simp [sysYes, h0, h1, h2, h3] at hs ⊢
  linarith

/-- A hyperplane of `ℝ⁷` has Lebesgue volume zero. -/
theorem volume_sum_four_eq_half :
    (volume : Measure (Fin 7 → ℝ)) {r | r 0 + r 1 + r 2 + r 3 = 1 / 2} = 0 := by
  let f : (Fin 7 → ℝ) →ₗ[ℝ] ℝ :=
    (LinearMap.proj 0 : (Fin 7 → ℝ) →ₗ[ℝ] ℝ) + (LinearMap.proj 1 : (Fin 7 → ℝ) →ₗ[ℝ] ℝ)
      + (LinearMap.proj 2 : (Fin 7 → ℝ) →ₗ[ℝ] ℝ) + (LinearMap.proj 3 : (Fin 7 → ℝ) →ₗ[ℝ] ℝ)
  let q : Fin 7 → ℝ := fun i => if i = 0 then 1 / 2 else 0
  have hf : ∀ r : Fin 7 → ℝ, f r = r 0 + r 1 + r 2 + r 3 := fun r => rfl
  have hq : f q = 1 / 2 := by
    rw [hf]
    simp [q]
  have hset : {r : Fin 7 → ℝ | r 0 + r 1 + r 2 + r 3 = 1 / 2}
      = (AffineSubspace.mk' q (LinearMap.ker f) : Set (Fin 7 → ℝ)) := by
    ext r
    show r 0 + r 1 + r 2 + r 3 = 1 / 2 ↔ r - q ∈ LinearMap.ker f
    rw [LinearMap.mem_ker, map_sub, hq, hf]
    constructor <;> intro h <;> linarith
  rw [hset]
  refine Measure.addHaar_affineSubspace _ _ fun htop => ?_
  have h0 : (0 : Fin 7 → ℝ) ∈ AffineSubspace.mk' q (LinearMap.ker f) := by
    rw [htop]
    trivial
  have h1 : (0 : Fin 7 → ℝ) - q ∈ LinearMap.ker f := h0
  rw [LinearMap.mem_ker, map_sub, hq, map_zero] at h1
  norm_num at h1

/-- On `ℂ⁸` the carriers with weight exactly `1/2` on "the system is `1`" have volume zero. -/
theorem fsMeasure_sysYes_eq_half (p₀ : CPN (7 + 1)) :
    fsMeasure p₀ {x | expectation (bitProj sysYes) x = 1 / 2} = 0 := by
  have hR : MeasurableSet {r : Fin 7 → ℝ | r 0 + r 1 + r 2 + r 3 = 1 / 2} :=
    (isClosed_eq (by fun_prop) continuous_const).measurableSet
  have hset : {x : CPN (7 + 1) | expectation (bitProj sysYes) x = 1 / 2}
      = {p | (fun k : Fin 7 => momentMap p (Fin.castSucc k))
          ∈ {r : Fin 7 → ℝ | r 0 + r 1 + r 2 + r 3 = 1 / 2}} := by
    ext x
    have hs := momentMap_sum_eq_one x
    rw [Fin.sum_univ_eight] at hs
    have hc0 : (Fin.castSucc (0 : Fin 7) : Fin (7 + 1)) = 0 := rfl
    have hc1 : (Fin.castSucc (1 : Fin 7) : Fin (7 + 1)) = 1 := rfl
    have hc2 : (Fin.castSucc (2 : Fin 7) : Fin (7 + 1)) = 2 := rfl
    have hc3 : (Fin.castSucc (3 : Fin 7) : Fin (7 + 1)) = 3 := rfl
    show expectation (bitProj sysYes) x = 1 / 2
      ↔ momentMap x (Fin.castSucc 0) + momentMap x (Fin.castSucc 1)
        + momentMap x (Fin.castSucc 2) + momentMap x (Fin.castSucc 3) = 1 / 2
    rw [expectation_bitProj_eq_sum, Fin.sum_univ_eight, hc0, hc1, hc2, hc3]
    simp [sysYes]
    constructor <;> intro h <;> linarith
  rw [hset, fsMeasure_free_eq p₀ hR,
    measure_mono_null inter_subset_left volume_sum_four_eq_half, mul_zero]

/-- ★★★ **The system with two registers has a reset that gives a pointer as good as new.** On
`ℂ⁸` with `P` = "the system is `1`", there is a volume-preserving equivalence of the arena, its
own inverse, that carries the volume on the `Yes` starts to `μ_FS` on the carriers with
`⟨P⟩ > 1/2` times the volume on the ready pairs, and the volume on the `No` starts to `μ_FS` on
the carriers with `⟨P⟩ < 1/2` times the volume on the ready pairs. -/
theorem exists_fresh_reset_threeQubit {L : ℝ} (hL0 : 0 < L) (hL : L < 1 / 4)
    (p₀ : CPN (7 + 1)) :
    ∃ Φ : KSigma (7 + 1) ≃ᵐ KSigma (7 + 1), MeasurePreserving Φ (kMuL p₀) (kMuL p₀)
      ∧ (∀ z, Φ (Φ z) = z)
      ∧ Measure.map Φ ((kMuL p₀).restrict (binaryYesStarts (bitProj sysYes) L univ))
        = ((fsMeasure p₀).restrict {x | 1 / 2 < expectation (bitProj sysYes) x}).prod
          ((volume : Measure KTorus).restrict (binaryReady L))
      ∧ Measure.map Φ ((kMuL p₀).restrict (binaryNoStarts (bitProj sysYes) L univ))
        = ((fsMeasure p₀).restrict {x | expectation (bitProj sysYes) x < 1 / 2}).prod
          ((volume : Measure KTorus).restrict (binaryReady L)) := by
  have h := exists_fresh_reset (P := bitProj sysYes) (K := univ)
    (c := fun x => permUnitary sysFlip • x) (bitProj_isHermitian sysYes)
    (bitProj_mul_self sysYes) hL0 hL p₀ MeasurableSet.univ permUnitary_sysFlip_smul_smul
    ⟨(continuous_const_smul _).measurable, fsMeasure_smul_invariant _ p₀⟩
    expectation_sysYes_sysFlip (fun _ _ => mem_univ _) (fsMeasure_sysYes_eq_half p₀)
  simpa only [univ_inter] using h

end ThreeQubit

end CSD.RecordLayer

end
