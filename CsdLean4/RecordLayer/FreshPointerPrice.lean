/-
Copyright (c) 2026 Zayn Blore. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zayn Blore
-/
module

public import CsdLean4.RecordLayer.FreshPointer
public import CsdLean4.RecordLayer.OutcomeJointLaw

/-!
# RecordLayer/FreshPointerPrice: what a pointer as good as new costs in carrier volume

**TERM-SCOPE(Hamiltonian)** — this module uses the *restricted* sense of "Hamiltonian";
`specs/TERMS.md` records what is backed and what is not.

**Category:** 7-SigmaLayer (dynamical measurement). The author's programme of 2026-12-13
("Physical origin of quantum measurement"), Task 5, the fresh pointer. BACKLOG #445. The author
approved building this item on 2026-12-15.

`FreshPointer.lean` shows that no invertible volume-preserving map of the pointer torus, at one
fixed carrier, gives a pointer as good as new. This module lets the reset move the carrier too.

A reset is a measurable equivalence `Φ` of the arena that preserves its volume. Every flow of a
smooth energy is one. Take the starts `Y` that gave `Yes` and the starts `N` that gave `No`.
The reset gives a *pointer as good as new* on `Y` when the volume on `Y` is carried to a product:
some measure `ρ` on the carriers, times the volume on the ready pairs `R`. The pointer is then
spread evenly over the ready pairs and says nothing about the carrier.

**Then the record is in the carrier.** There is a set `A` of carriers with `ρ` the volume on `A`,
and `Φ` carries `Y` onto `A × R` up to a set of volume zero. The carrier volume of `A` is the
volume of `Y` divided by the volume of `R`. If `N` is reset in the same way, onto `B × R`, then
`A` and `B` meet in a set of volume zero. So after the reset the carrier alone tells `Yes` from
`No`.

For the detector, with the carrier started in a set `K`:
`μ_FS A = ∫_K ⟨P⟩ dμ_FS`, `μ_FS B = ∫_K (1 − ⟨P⟩) dμ_FS`, and `μ_FS (A ∪ B) = μ_FS K`.
The reset uses up carrier volume equal to all of `K`, split in the mean weights.

## Main results

* ★★★ `fresh_reset_carrier_set` — one branch, any product measure space.
* ★★★ `fresh_reset_two_branches` — two branches: the two carrier sets meet in volume zero.
* `binaryYesStarts`, `binaryNoStarts`, `kMuL_binaryYesStarts`, `kMuL_binaryNoStarts` — the
  detector's `Yes` and `No` starts with the carrier in `K`, and their volumes.
* ★★★ `fresh_reset_price` — the statement for the detector.

## Exact scope

* This is a necessary condition. A volume-preserving reset that meets it is built in
  `RecordLayer/FreshReset.lean` (`exists_fresh_reset`); that reset is not a flow, and it is not
  proved that one exists among the flows of this corpus.
* `Φ` is a measurable equivalence that preserves `μ_FS ⊗ vol`. Invertibility is used.
* "As good as new" is the product form above, with the same ready pairs `R` in both branches.
  Nothing is claimed for a reset that sends the two branches to different pointer sets, or that
  leaves the pointer evenly spread only on average over the carriers.
* The sets `A` and `B` are found up to volume zero. Nothing is said about their shape.
* The weights `∫_K ⟨P⟩` come from the detector's calibration (UA-24), which is assumed. The
  weight is not derived: the theorem says where a fresh pointer must put a weight that the
  calibration already supplies.

## References

`RecordLayer/FreshPointer.lean` (`no_fresh_pointer_of_equiv`);
`RecordLayer/BinaryPreparationGap.lean` (`binaryYesSet`, `binaryYesSet_eq`);
`RecordLayer/OutcomeJointLaw.lean` (`binaryNoSet`, `binaryNoSet_eq`);
`RecordLayer/HamiltonianBinaryMeasurement.lean` (`volume_binaryYes`, `volume_binaryNo`);
`LF4/ArenaVolume.lean` (`kMuL_map_hamiltonianFlow`);
`specs/unified-record-spacetime-plan.md` (UA-24); `specs/BACKLOG.md` #445; `specs/future-work.md`.
-/

@[expose] public section

noncomputable section

open Projectivization MeasureTheory Set Filter CSD.LF4 Matrix.UnitaryGroup
open scoped Manifold ContDiff LinearAlgebra.Projectivization Matrix.Norms.L2Operator Topology
open scoped Matrix ENNReal

namespace CSD.RecordLayer

section Abstract

variable {α : Type*} [MeasurableSpace α] {m : Measure α}

/-- A measure-preserving equivalence carries the measure on `Y` to the measure on its image. -/
theorem map_restrict_eq_restrict_image (e : α ≃ᵐ α) (he : MeasurePreserving e m m) (Y : Set α) :
    Measure.map e (m.restrict Y) = m.restrict (e '' Y) := by
  have h := e.restrict_map m (e '' Y)
  rw [e.injective.preimage_image, he.map_eq] at h
  exact h.symm

/-- If the measure on the image of `Y` is the measure on `S`, almost every point of `Y` is
carried into `S`. -/
theorem measure_inter_preimage_compl_eq_zero (e : α ≃ᵐ α) (he : MeasurePreserving e m m)
    {Y S : Set α} (hY : MeasurableSet Y) (hS : MeasurableSet S)
    (h : m.restrict (e '' Y) = m.restrict S) : m (Y ∩ e ⁻¹' Sᶜ) = 0 := by
  have hZ : MeasurableSet (e '' Y) := e.measurableSet_image.2 hY
  have h1 : m (Sᶜ ∩ e '' Y) = 0 := by
    rw [← Measure.restrict_apply hS.compl, h, Measure.restrict_apply hS.compl]
    simp
  have h2 : Y ∩ e ⁻¹' Sᶜ = e ⁻¹' (Sᶜ ∩ e '' Y) := by
    rw [preimage_inter, e.injective.preimage_image, inter_comm]
  rw [h2, he.measure_preimage (hS.compl.inter hZ).nullMeasurableSet]
  exact h1

variable {X T : Type*} [MeasurableSpace X] [MeasurableSpace T] {μ : Measure X} {ν : Measure T}
  [SFinite μ] [SFinite ν]

/-- ★★★ **A pointer as good as new puts the branch on a set of carriers.** Let `Φ` be a
measure-preserving equivalence of `X × T`. If it carries the measure on `Y` to a product `ρ ⊗ ν|R`
then `ρ` is `μ` on a set `A`, the image of `Y` is `A × R` up to measure zero, and
`μ A · ν R` is the measure of `Y`. -/
theorem fresh_reset_carrier_set (Φ : X × T ≃ᵐ X × T)
    (hΦ : MeasurePreserving Φ (μ.prod ν) (μ.prod ν)) {Y : Set (X × T)} (hY : MeasurableSet Y)
    {R : Set T} (hR : MeasurableSet R) (hR0 : ν R ≠ 0) (hRfin : ν R ≠ ⊤)
    (ρ : Measure X) [IsFiniteMeasure ρ]
    (h : Measure.map Φ ((μ.prod ν).restrict Y) = ρ.prod (ν.restrict R)) :
    ∃ A : Set X, MeasurableSet A ∧ ρ = μ.restrict A ∧ μ A * ν R = (μ.prod ν) Y
      ∧ (μ.prod ν).restrict (Φ '' Y) = (μ.prod ν).restrict (A ×ˢ R) := by
  have hZ : MeasurableSet (Φ '' Y) := Φ.measurableSet_image.2 hY
  have hZm : (μ.prod ν).restrict (Φ '' Y) = ρ.prod (ν.restrict R) := by
    rw [← map_restrict_eq_restrict_image Φ hΦ Y, h]
  have hmass : (μ.prod ν) (Φ '' Y) = (μ.prod ν) Y := by
    rw [← hΦ.measure_preimage hZ.nullMeasurableSet, Φ.injective.preimage_image]
  -- the section function
  set g : X → ℝ≥0∞ := fun x => (ν.restrict R) (Prod.mk x ⁻¹' (Φ '' Y)) with hg
  have hgm : Measurable g := measurable_measure_prodMk_left hZ
  have hgle : ∀ x, g x ≤ ν R := fun x => by
    calc g x ≤ (ν.restrict R) univ := measure_mono (subset_univ _)
      _ = ν R := Measure.restrict_apply_univ R
  -- total mass
  have htot : ρ univ * ν R = (μ.prod ν) (Φ '' Y) := by
    have h1 := congrArg (fun k : Measure (X × T) => k univ) hZm
    simp only [Measure.restrict_apply_univ] at h1
    rw [h1, ← univ_prod_univ, Measure.prod_prod, Measure.restrict_apply_univ]
  have hint : ∫⁻ x, g x ∂ρ = ρ univ * ν R := by
    rw [htot, ← Measure.prod_apply hZ, ← hZm, Measure.restrict_apply_self]
  have hae : g =ᵐ[ρ] fun _ => ν R := by
    refine ae_eq_of_ae_le_of_lintegral_le (Eventually.of_forall hgle) ?_ aemeasurable_const ?_
    · rw [hint]
      exact ENNReal.mul_ne_top (measure_ne_top _ _) hRfin
    · rw [hint, lintegral_const, mul_comm]
  -- the key identity
  have hkey : ∀ A' : Set X, MeasurableSet A' → ρ A' * ν R = ∫⁻ x in A', g x ∂μ := by
    intro A' hA'
    have h1 := congrArg (fun k : Measure (X × T) => k (A' ×ˢ R)) hZm
    simp only [Measure.restrict_apply (hA'.prod hR), Measure.prod_prod,
      Measure.restrict_apply_self] at h1
    rw [← h1, Measure.prod_apply ((hA'.prod hR).inter hZ), ← lintegral_indicator hA']
    refine lintegral_congr fun x => ?_
    by_cases hx : x ∈ A'
    · rw [indicator_of_mem hx, hg]
      simp only
      rw [Measure.restrict_apply (measurable_prodMk_left hZ)]
      congr 1
      ext t
      simp [hx, and_comm]
    · rw [indicator_of_notMem hx]
      have : Prod.mk x ⁻¹' (A' ×ˢ R ∩ Φ '' Y) = ∅ := by
        ext t
        simp [hx]
      rw [this, measure_empty]
  -- the set of carriers
  set A : Set X := g ⁻¹' {ν R} with hA
  have hAm : MeasurableSet A := hgm (measurableSet_singleton _)
  have hAc : ρ Aᶜ = 0 := ae_iff.1 hae
  have hρ : ρ = μ.restrict A := by
    ext A' hA'
    rw [Measure.restrict_apply hA']
    have h1 : ρ A' = ρ (A' ∩ A) := by
      rw [← measure_inter_add_sdiff A' hAm,
        measure_mono_null (fun x hx => hx.2 : A' \ A ⊆ Aᶜ) hAc, add_zero]
    have h2 : ρ (A' ∩ A) * ν R = μ (A' ∩ A) * ν R := by
      rw [hkey _ (hA'.inter hAm), setLIntegral_congr_fun (hA'.inter hAm) (fun x hx => hx.2),
        setLIntegral_const, mul_comm]
    rw [h1]
    exact (ENNReal.mul_left_inj hR0 hRfin).1 h2
  refine ⟨A, hAm, hρ, ?_, ?_⟩
  · rw [← hmass, ← htot, hρ, Measure.restrict_apply_univ]
  · rw [hZm, hρ, Measure.prod_restrict]

/-- ★★★ **Two branches reset to pointers as good as new sit on separate carriers.** If `Φ`
carries the measures on two disjoint sets `Y` and `N` to products `ρ_Y ⊗ ν|R` and `ρ_N ⊗ ν|R`,
the two sets of carriers meet in measure zero, and almost every point of each branch is carried
over its own set. -/
theorem fresh_reset_two_branches (Φ : X × T ≃ᵐ X × T)
    (hΦ : MeasurePreserving Φ (μ.prod ν) (μ.prod ν)) {Y N : Set (X × T)} (hY : MeasurableSet Y)
    (hN : MeasurableSet N) (hYN : Disjoint Y N)
    {R : Set T} (hR : MeasurableSet R) (hR0 : ν R ≠ 0) (hRfin : ν R ≠ ⊤)
    (ρY ρN : Measure X) [IsFiniteMeasure ρY] [IsFiniteMeasure ρN]
    (hy : Measure.map Φ ((μ.prod ν).restrict Y) = ρY.prod (ν.restrict R))
    (hn : Measure.map Φ ((μ.prod ν).restrict N) = ρN.prod (ν.restrict R)) :
    ∃ A B : Set X, MeasurableSet A ∧ MeasurableSet B ∧ ρY = μ.restrict A ∧ ρN = μ.restrict B
      ∧ μ (A ∩ B) = 0 ∧ μ A * ν R = (μ.prod ν) Y ∧ μ B * ν R = (μ.prod ν) N
      ∧ (μ.prod ν) (Y ∩ Φ ⁻¹' (A ×ˢ R)ᶜ) = 0 ∧ (μ.prod ν) (N ∩ Φ ⁻¹' (B ×ˢ R)ᶜ) = 0 := by
  obtain ⟨A, hA, hρA, hmA, hZA⟩ := fresh_reset_carrier_set Φ hΦ hY hR hR0 hRfin ρY hy
  obtain ⟨B, hB, hρB, hmB, hZB⟩ := fresh_reset_carrier_set Φ hΦ hN hR hR0 hRfin ρN hn
  refine ⟨A, B, hA, hB, hρA, hρB, ?_, hmA, hmB,
    measure_inter_preimage_compl_eq_zero Φ hΦ hY (hA.prod hR) hZA,
    measure_inter_preimage_compl_eq_zero Φ hΦ hN (hB.prod hR) hZB⟩
  have hZY : MeasurableSet (Φ '' Y) := Φ.measurableSet_image.2 hY
  have hZN : MeasurableSet (Φ '' N) := Φ.measurableSet_image.2 hN
  have hW : MeasurableSet ((A ∩ B) ×ˢ R) := (hA.inter hB).prod hR
  have h1 : (μ.prod ν) ((A ∩ B) ×ˢ R ∩ Φ '' Y) = (μ.prod ν) ((A ∩ B) ×ˢ R) := by
    rw [← Measure.restrict_apply hW, hZA, Measure.restrict_apply hW]
    congr 1
    exact inter_eq_left.2 (prod_mono inter_subset_left subset_rfl)
  have h2 : (μ.prod ν) ((A ∩ B) ×ˢ R ∩ Φ '' N) = (μ.prod ν) ((A ∩ B) ×ˢ R) := by
    rw [← Measure.restrict_apply hW, hZB, Measure.restrict_apply hW]
    congr 1
    exact inter_eq_left.2 (prod_mono inter_subset_right subset_rfl)
  have hdisj : Disjoint ((A ∩ B) ×ˢ R ∩ Φ '' Y) ((A ∩ B) ×ˢ R ∩ Φ '' N) :=
    ((disjoint_image_iff Φ.injective).2 hYN).mono inter_subset_right inter_subset_right
  have h3 : (μ.prod ν) ((A ∩ B) ×ˢ R) + (μ.prod ν) ((A ∩ B) ×ˢ R)
      ≤ (μ.prod ν) ((A ∩ B) ×ˢ R) := by
    calc (μ.prod ν) ((A ∩ B) ×ˢ R) + (μ.prod ν) ((A ∩ B) ×ˢ R)
        = (μ.prod ν) (((A ∩ B) ×ˢ R ∩ Φ '' Y) ∪ ((A ∩ B) ×ˢ R ∩ Φ '' N)) := by
          rw [measure_union hdisj (hW.inter hZN), h1, h2]
      _ ≤ (μ.prod ν) ((A ∩ B) ×ˢ R) :=
          measure_mono (union_subset inter_subset_left inter_subset_left)
  have hfin : (μ.prod ν) ((A ∩ B) ×ˢ R) ≠ ⊤ := by
    refine ne_top_of_le_ne_top ?_
      (measure_mono (prod_mono (inter_subset_left : A ∩ B ⊆ A) subset_rfl))
    have hAfin : μ A ≠ ⊤ := by
      have h := measure_ne_top ρY univ
      rwa [hρA, Measure.restrict_apply_univ] at h
    rw [Measure.prod_prod]
    exact ENNReal.mul_ne_top hAfin hRfin
  have h0 : (μ.prod ν) ((A ∩ B) ×ˢ R) = 0 := by
    by_contra hne
    exact absurd h3 (not_le.2 (ENNReal.lt_add_right hfin hne))
  rw [Measure.prod_prod] at h0
  exact (mul_eq_zero.1 h0).resolve_right hR0

end Abstract

section Detector

variable {N : ℕ} {P : Matrix (Fin (N + 1)) (Fin (N + 1)) ℂ}

/-- The starts with the carrier in `K` and a ready pointer on which the detector says `Yes`. -/
def binaryYesStarts (P : Matrix (Fin (N + 1)) (Fin (N + 1)) ℂ) (L : ℝ)
    (K : Set (CPN (N + 1))) : Set (KSigma (N + 1)) :=
  {z | z.1 ∈ K ∧ z.2 ∈ binaryYesSet P L z.1}

/-- The starts with the carrier in `K` and a ready pointer on which the detector says `No`. -/
def binaryNoStarts (P : Matrix (Fin (N + 1)) (Fin (N + 1)) ℂ) (L : ℝ)
    (K : Set (CPN (N + 1))) : Set (KSigma (N + 1)) :=
  {z | z.1 ∈ K ∧ z.2 ∈ binaryNoSet P L z.1}

theorem measurableSet_binaryYesStarts (hP : P.IsHermitian) (hPP : P * P = P) {L : ℝ}
    (hL0 : 0 < L) (hL : L < 1 / 4) {K : Set (CPN (N + 1))} (hK : MeasurableSet K) :
    MeasurableSet (binaryYesStarts P L K) := by
  have h : binaryYesStarts P L K = (Prod.fst ⁻¹' K) ∩ ((Prod.snd ⁻¹' binaryReady L)
      ∩ {z : KSigma (N + 1) | L * (1 - expectation P z.1) < rep z.2.1}) := by
    ext z
    simp only [binaryYesStarts, binaryYesSet_eq hP hPP hL0 hL, mem_ofPred_eq, mem_inter_iff,
      mem_preimage]
  rw [h]
  refine (measurable_fst hK).inter ((measurable_snd (measurableSet_binaryReady L)).inter ?_)
  exact measurableSet_lt
    (measurable_const.mul (measurable_const.sub
      ((continuous_expectation P).measurable.comp measurable_fst)))
    (measurable_rep.comp (measurable_fst.comp measurable_snd))

theorem measurableSet_binaryNoStarts (hP : P.IsHermitian) (hPP : P * P = P) {L : ℝ}
    (hL0 : 0 < L) (hL : L < 1 / 4) {K : Set (CPN (N + 1))} (hK : MeasurableSet K) :
    MeasurableSet (binaryNoStarts P L K) := by
  have h : binaryNoStarts P L K = (Prod.fst ⁻¹' K) ∩ ((Prod.snd ⁻¹' binaryReady L)
      ∩ {z : KSigma (N + 1) | rep z.2.1 ≤ L * (1 - expectation P z.1)}) := by
    ext z
    simp only [binaryNoStarts, binaryNoSet_eq hP hPP hL0 hL, mem_ofPred_eq, mem_inter_iff,
      mem_preimage]
  rw [h]
  refine (measurable_fst hK).inter ((measurable_snd (measurableSet_binaryReady L)).inter ?_)
  exact measurableSet_le
    (measurable_rep.comp (measurable_fst.comp measurable_snd))
    (measurable_const.mul (measurable_const.sub
      ((continuous_expectation P).measurable.comp measurable_fst)))

theorem disjoint_binaryYesStarts_binaryNoStarts (L : ℝ) (K : Set (CPN (N + 1))) :
    Disjoint (binaryYesStarts P L K) (binaryNoStarts P L K) :=
  disjoint_left.2 fun _ hy hn => binaryFlow_not_no_and_yes _ ⟨hn.2.2, hy.2.2⟩

/-- The `Yes` starts with the carrier in `K` have volume `(∫_K ⟨P⟩ dμ_FS) · L / 32`. -/
theorem kMuL_binaryYesStarts (hP : P.IsHermitian) (hPP : P * P = P) {L : ℝ} (hL0 : 0 < L)
    (hL : L < 1 / 4) (p₀ : CPN (N + 1)) {K : Set (CPN (N + 1))} (hK : MeasurableSet K) :
    kMuL p₀ (binaryYesStarts P L K)
      = (∫⁻ x in K, ENNReal.ofReal (expectation P x) ∂(fsMeasure p₀))
        * volume (binaryReady L) := by
  have hm := measurableSet_binaryYesStarts hP hPP hL0 hL hK
  have hmeas : Measurable fun x : CPN (N + 1) => ENNReal.ofReal (expectation P x) :=
    ENNReal.measurable_ofReal.comp (continuous_expectation P).measurable
  show ((fsMeasure p₀).prod (volume : Measure KTorus)) (binaryYesStarts P L K) = _
  rw [Measure.prod_apply hm, ← lintegral_mul_const _ hmeas, ← lintegral_indicator hK]
  refine lintegral_congr fun x => ?_
  by_cases hx : x ∈ K
  · rw [indicator_of_mem hx,
      ← volume_binaryYes hP hPP rampF_periodic contDiff_rampF rampF_hramp hL0 hL x]
    congr 1
    ext q
    simp [binaryYesStarts, binaryYesSet, hx]
  · rw [indicator_of_notMem hx]
    have : Prod.mk x ⁻¹' binaryYesStarts P L K = ∅ := by
      ext q
      simp [binaryYesStarts, hx]
    rw [this, measure_empty]

/-- The `No` starts with the carrier in `K` have volume `(∫_K (1 − ⟨P⟩) dμ_FS) · L / 32`. -/
theorem kMuL_binaryNoStarts (hP : P.IsHermitian) (hPP : P * P = P) {L : ℝ} (hL0 : 0 < L)
    (hL : L < 1 / 4) (p₀ : CPN (N + 1)) {K : Set (CPN (N + 1))} (hK : MeasurableSet K) :
    kMuL p₀ (binaryNoStarts P L K)
      = (∫⁻ x in K, ENNReal.ofReal (1 - expectation P x) ∂(fsMeasure p₀))
        * volume (binaryReady L) := by
  have hm := measurableSet_binaryNoStarts hP hPP hL0 hL hK
  have hmeas : Measurable fun x : CPN (N + 1) => ENNReal.ofReal (1 - expectation P x) :=
    ENNReal.measurable_ofReal.comp
      (measurable_const.sub (continuous_expectation P).measurable)
  show ((fsMeasure p₀).prod (volume : Measure KTorus)) (binaryNoStarts P L K) = _
  rw [Measure.prod_apply hm, ← lintegral_mul_const _ hmeas, ← lintegral_indicator hK]
  refine lintegral_congr fun x => ?_
  by_cases hx : x ∈ K
  · rw [indicator_of_mem hx,
      ← volume_binaryNo hP hPP rampF_periodic contDiff_rampF rampF_hramp hL0 hL x]
    congr 1
    ext q
    simp [binaryNoStarts, binaryNoSet, hx]
  · rw [indicator_of_notMem hx]
    have : Prod.mk x ⁻¹' binaryNoStarts P L K = ∅ := by
      ext q
      simp [binaryNoStarts, hx]
    rw [this, measure_empty]

/-- ★★★ **The carrier volume a pointer as good as new costs.** Let `Φ` be a volume-preserving
equivalence of the arena that resets the detector's `Yes` starts and its `No` starts, with the
carrier in `K`, to pointers as good as new. Then the `Yes` starts land over a set `A` of carriers
and the `No` starts over a set `B`, the two meet in volume zero, `μ_FS A = ∫_K ⟨P⟩`,
`μ_FS B = ∫_K (1 − ⟨P⟩)` and `μ_FS (A ∪ B) = μ_FS K`. -/
theorem fresh_reset_price (hP : P.IsHermitian) (hPP : P * P = P) {L : ℝ} (hL0 : 0 < L)
    (hL : L < 1 / 4) (p₀ : CPN (N + 1)) {K : Set (CPN (N + 1))} (hK : MeasurableSet K)
    (Φ : KSigma (N + 1) ≃ᵐ KSigma (N + 1)) (hΦ : MeasurePreserving Φ (kMuL p₀) (kMuL p₀))
    (ρY ρN : Measure (CPN (N + 1))) [IsFiniteMeasure ρY] [IsFiniteMeasure ρN]
    (hy : Measure.map Φ ((kMuL p₀).restrict (binaryYesStarts P L K))
      = ρY.prod ((volume : Measure KTorus).restrict (binaryReady L)))
    (hn : Measure.map Φ ((kMuL p₀).restrict (binaryNoStarts P L K))
      = ρN.prod ((volume : Measure KTorus).restrict (binaryReady L))) :
    ∃ A B : Set (CPN (N + 1)), MeasurableSet A ∧ MeasurableSet B
      ∧ ρY = (fsMeasure p₀).restrict A ∧ ρN = (fsMeasure p₀).restrict B
      ∧ fsMeasure p₀ (A ∩ B) = 0
      ∧ fsMeasure p₀ A = ∫⁻ x in K, ENNReal.ofReal (expectation P x) ∂(fsMeasure p₀)
      ∧ fsMeasure p₀ B = ∫⁻ x in K, ENNReal.ofReal (1 - expectation P x) ∂(fsMeasure p₀)
      ∧ fsMeasure p₀ (A ∪ B) = fsMeasure p₀ K
      ∧ kMuL p₀ (binaryYesStarts P L K ∩ Φ ⁻¹' (A ×ˢ binaryReady L)ᶜ) = 0
      ∧ kMuL p₀ (binaryNoStarts P L K ∩ Φ ⁻¹' (B ×ˢ binaryReady L)ᶜ) = 0 := by
  have hR0 : (volume : Measure KTorus) (binaryReady L) ≠ 0 := by
    rw [volume_binaryReady hL0.le (by linarith)]
    simpa using hL0
  have hRfin : (volume : Measure KTorus) (binaryReady L) ≠ ⊤ := by
    rw [volume_binaryReady hL0.le (by linarith)]
    exact ENNReal.ofReal_ne_top
  obtain ⟨A, B, hA, hB, hρA, hρB, hAB, hmA, hmB, hlY, hlN⟩ :=
    fresh_reset_two_branches (μ := fsMeasure p₀) (ν := (volume : Measure KTorus)) Φ hΦ
      (measurableSet_binaryYesStarts hP hPP hL0 hL hK)
      (measurableSet_binaryNoStarts hP hPP hL0 hL hK)
      (disjoint_binaryYesStarts_binaryNoStarts L K) (measurableSet_binaryReady L) hR0 hRfin
      ρY ρN hy hn
  have hYv := kMuL_binaryYesStarts hP hPP hL0 hL p₀ hK
  have hNv := kMuL_binaryNoStarts hP hPP hL0 hL p₀ hK
  have hmA' : fsMeasure p₀ A
      = ∫⁻ x in K, ENNReal.ofReal (expectation P x) ∂(fsMeasure p₀) :=
    (ENNReal.mul_left_inj hR0 hRfin).1 (hmA.trans hYv)
  have hmB' : fsMeasure p₀ B
      = ∫⁻ x in K, ENNReal.ofReal (1 - expectation P x) ∂(fsMeasure p₀) :=
    (ENNReal.mul_left_inj hR0 hRfin).1 (hmB.trans hNv)
  refine ⟨A, B, hA, hB, hρA, hρB, hAB, hmA', hmB', ?_, hlY, hlN⟩
  have hsum : fsMeasure p₀ (A ∪ B) = fsMeasure p₀ A + fsMeasure p₀ B := by
    rw [← measure_union_add_inter A hB, hAB, add_zero]
  have hmeas : Measurable fun x : CPN (N + 1) => ENNReal.ofReal (expectation P x) :=
    ENNReal.measurable_ofReal.comp (continuous_expectation P).measurable
  rw [hsum, hmA', hmB', ← lintegral_add_left hmeas]
  have hone : ∀ x : CPN (N + 1),
      ENNReal.ofReal (expectation P x) + ENNReal.ofReal (1 - expectation P x) = 1 := fun x => by
    rw [← ENNReal.ofReal_add (expectation_nonneg_of_idempotent hP hPP x)
      (by linarith [expectation_le_one_of_idempotent hP hPP x])]
    simp
  simp only [hone, lintegral_const, Measure.restrict_apply_univ, one_mul]

end Detector

end CSD.RecordLayer

end
