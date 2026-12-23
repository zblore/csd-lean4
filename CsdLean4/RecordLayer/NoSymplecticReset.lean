/-
Copyright (c) 2026 Zayn Blore. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zayn Blore
-/
module

public import Mathlib.Geometry.Manifold.PartitionOfUnity
public import CsdLean4.Mathlib.Geometry.Manifold.HamiltonianFlowSymplectic
public import CsdLean4.LF4.ArenaPointerCoupledFlow
public import CsdLean4.LF4.TypicalityForcing
public import CsdLean4.RecordLayer.RecordResourceBounds
public import CsdLean4.RecordLayer.RepeatableBinaryMeasurement
public import CsdLean4.RecordLayer.UnifiedRadarGeometry

/-!
# RecordLayer/NoSymplecticReset: no flow of the arena gives a pointer as good as new

**TERM-SCOPE(Hamiltonian)** — this module uses the *restricted* sense of "Hamiltonian";
`specs/TERMS.md` records what is backed and what is not.

**Category:** 7-SigmaLayer (dynamical measurement). The author's programme "From physical
records to emergent spacetime", RS3 (autonomous record formation and apparatus reuse), tasks 4
and 5. BACKLOG #445. No new assumption.

`FreshPointerPrice.lean` says what a reset to a pointer as good as new must do, and
`FreshReset.lean` builds one that preserves volume but is not continuous.
`FreshResetReadsPointer.lean` excludes the resets whose carrier motion does not read the
pointer's first angle. This module settles the question for flows: **there is none**, whatever
the reset reads.

The reason is a property of flows that volume does not see. A flow preserves the symplectic
form. Take the surface that separates the `Yes` starts from the `No` starts: the pointer's first
angle equals `L (1 − ⟨P⟩)`. It is a level set of the energy `L ⟨P⟩ + θ₁`, and the flow of that
energy runs inside it: the carrier turns, the first angle stays, the second angle moves at unit
speed and leaves the ready window. A reset to a pointer as good as new carries the `Yes` starts
onto `A × ready` and the `No` starts onto `B × ready`. So the image of the separating surface
lies over the common boundary of `A` and `B`, with every ready pointer above it. A map that
preserves the symplectic form carries the lines of the first surface to lines of the second, and
on the second surface they keep the pointer fixed. The first lines leave the ready window; the
second cannot. That is the contradiction.

## Main results

* `measure_image_diff_prod_eq_zero`, `fst_ne_of_image_diff_null` — the measure and topology
  steps, for any product space.
* `edgeEnergy`, `edgeSet`, `yesOpen`, `noOpen` — the energy `L ⟨P⟩ + θ₁` near one first angle,
  the separating surface, and the open parts of the `Yes` and `No` starts.
* ★★ `mfderiv_edgeEnergy_eq_zero_of_fibre` — the energy, carried by the reset, does not change
  to first order along a pointer fibre.
* ★★ `snd_mfderiv_hamiltonianVectorField_edgeEnergy` — the reset carries the energy's field on
  the surface to a vector with no pointer part.
* ★★★ `no_fresh_reset_of_preservesForm` — **no homeomorphism of the arena that preserves the
  volume and the symplectic form, with a differentiable inverse, resets the detector's `Yes` and
  `No` starts to pointers as good as new for every carrier.**
* ★★★ `no_fresh_reset_hamiltonianFlow`, `no_fresh_reset_hamiltonianFlow_comp` — so no flow of a
  smooth energy for any time does, and no flow followed by another flow.
* ★★ `not_freshAt_of_preservesForm` — in the language of `RecordResourceBounds.lean`: no
  sequence of runs with resets whose first map is of this kind has the pointer as good as new
  after both outcomes of the first run.
* ★★ `no_fresh_reset_hamiltonianFlow_threeQubit` — the system with two registers.

## Exact scope

* **Every carrier.** The `Yes` and `No` starts are taken with the carrier anywhere. Nothing is
  excluded for a reset that is asked to work only on a set `K` of carriers: there the lines of
  the separating surface can leave through the boundary of `K`.
* **"As good as new" is the product form** of `FreshPointerPrice.lean`, with the same ready set
  in both branches. Nothing is claimed for a pointer that is evenly spread only on average over
  the carriers, or for an approximate product.
* **The class of maps**: a homeomorphism that preserves `μ_FS ⊗ vol`, is differentiable at every
  point with `ω(dΦ u, dΦ v) = ω(u, v)`, and has a differentiable inverse. The flow of every
  smooth energy for every time is of this kind
  (`IsSymplectic.preservesForm_hamiltonianFlow`), and so is a composition of such flows. The
  reset of `FreshReset.lean` is not continuous and is not of this kind.
* **The projector** must have a carrier with `0 < ⟨P⟩ < 1`. With `P = 0` or `P = 1` there is one
  outcome and nothing to reset.
* The reuse of the apparatus without a reset (`RecordLayer/ReusedPointer.lean`,
  `RecordLayer/ReuseOnOneClock.lean`) and the chain with a new pointer for every run
  (`RecordLayer/ClockedChain.lean`) are not touched: they do not ask for a pointer as good as
  new.
* The detector's calibration (UA-24) is assumed, through the form of the `Yes` and `No` starts.
  The weight is not derived.

## References

`RecordLayer/FreshPointerPrice.lean` (`fresh_reset_price`, `binaryYesStarts`, `binaryNoStarts`);
`RecordLayer/FreshReset.lean` (`mem_binaryYesStarts_iff`, `exists_fresh_reset`);
`RecordLayer/RecordResourceBounds.lean` (`FreshAt`, `outcomeStarts`);
`LF4/ArenaPointerCoupledFlow.lean` (`coupledEnergyFst`, `isMIntegralCurve_coupledCurveFst`);
`Mathlib/Geometry/Manifold/HamiltonianFlowSymplectic.lean` (`PreservesForm`,
`IsSymplectic.preservesForm_hamiltonianFlow`);
`specs/unified-record-spacetime-plan.md` (UA-24); `specs/BACKLOG.md` #445;
`specs/future-work.md`.
-/

@[expose] public section

noncomputable section

open Projectivization DifferentialForm MeasureTheory Set Filter CSD.LF4 Matrix.UnitaryGroup
open scoped Manifold ContDiff LinearAlgebra.Projectivization Matrix.Norms.L2Operator Topology
open scoped Matrix ENNReal

namespace CSD.RecordLayer

/-! ### Measure and topology on a product -/

section Abstract

variable {X T : Type*} [MeasurableSpace X] [MeasurableSpace T] {μ : Measure X} {ν : Measure T}
  [SFinite μ] [SFinite ν]

/-- If a measure-preserving equivalence carries the measure on `Y` to the measure on `A × R`,
the image of `Y` and `A × R` differ by sets of measure zero. -/
theorem measure_image_diff_prod_eq_zero (Φ : X × T ≃ᵐ X × T)
    (hΦ : MeasurePreserving Φ (μ.prod ν) (μ.prod ν)) {Y : Set (X × T)} (hY : MeasurableSet Y)
    {A : Set X} {R : Set T} (hA : MeasurableSet A) (hR : MeasurableSet R)
    (h : Measure.map Φ ((μ.prod ν).restrict Y) = (μ.restrict A).prod (ν.restrict R)) :
    (μ.prod ν) (Φ '' Y \ A ×ˢ R) = 0 ∧ (μ.prod ν) (A ×ˢ R \ Φ '' Y) = 0 := by
  have hS : MeasurableSet (A ×ˢ R) := hA.prod hR
  have hZ : MeasurableSet (Φ '' Y) := Φ.measurableSet_image.2 hY
  rw [Measure.prod_restrict] at h
  constructor
  · have h1 := congrArg (fun k : Measure (X × T) => k (A ×ˢ R)ᶜ) h
    rw [Measure.map_apply Φ.measurable hS.compl, Measure.restrict_apply (Φ.measurable hS.compl),
      Measure.restrict_apply hS.compl, compl_inter_self, measure_empty] at h1
    have h2 : Φ '' Y \ A ×ˢ R = Φ '' (Φ ⁻¹' (A ×ˢ R)ᶜ ∩ Y) := by
      rw [inter_comm, image_inter_preimage, sdiff_eq]
    rw [h2, Φ.image_eq_preimage_symm, (hΦ.symm Φ).measure_preimage_equiv]
    exact h1
  · have h1 := congrArg (fun k : Measure (X × T) => k (Φ '' Y)ᶜ) h
    rw [Measure.map_apply Φ.measurable hZ.compl, Measure.restrict_apply (Φ.measurable hZ.compl),
      Measure.restrict_apply hZ.compl, preimage_compl, Φ.injective.preimage_image,
      compl_inter_self, measure_empty] at h1
    rw [sdiff_eq, inter_comm]
    exact h1.symm

variable [TopologicalSpace X] [TopologicalSpace T] [μ.IsOpenPosMeasure] [ν.IsOpenPosMeasure]

omit [SFinite μ] in
/-- Let a homeomorphism of a product carry the open set `U` into `A × R` and the open set `V`
into `B × R`, up to measure zero, where `A` and `B` meet in measure zero. Then no point of `U`
and point of `V` are carried over the same point of the first factor. -/
theorem fst_ne_of_image_diff_null (Φ : X × T ≃ₜ X × T) {U V : Set (X × T)} (hU : IsOpen U)
    (hV : IsOpen V) {A B : Set X} {R : Set T} (hAB : μ (A ∩ B) = 0)
    (hUA : (μ.prod ν) (Φ '' U \ A ×ˢ R) = 0) (hVB : (μ.prod ν) (Φ '' V \ B ×ˢ R) = 0)
    {u v : X × T} (hu : u ∈ U) (hv : v ∈ V) : (Φ u).1 ≠ (Φ v).1 := by
  intro heq
  obtain ⟨W₁, Q₁, hW₁, hQ₁, hu₁, hu₂, hsub₁⟩ :=
    isOpen_prod_iff.1 (Φ.isOpenMap U hU) (Φ u).1 (Φ u).2 ⟨u, hu, rfl⟩
  obtain ⟨W₂, Q₂, hW₂, hQ₂, hv₁, hv₂, hsub₂⟩ :=
    isOpen_prod_iff.1 (Φ.isOpenMap V hV) (Φ v).1 (Φ v).2 ⟨v, hv, rfl⟩
  have hA0 : μ ((W₁ ∩ W₂) \ A) = 0 := by
    have hsub : ((W₁ ∩ W₂) \ A) ×ˢ Q₁ ⊆ Φ '' U \ A ×ˢ R :=
      fun m hm => ⟨hsub₁ ⟨hm.1.1.1, hm.2⟩, fun hmA => hm.1.2 hmA.1⟩
    have h0 := measure_mono_null hsub hUA
    rw [Measure.prod_prod] at h0
    exact (mul_eq_zero.1 h0).resolve_right (hQ₁.measure_pos ν ⟨_, hu₂⟩).ne'
  have hB0 : μ ((W₁ ∩ W₂) \ B) = 0 := by
    have hsub : ((W₁ ∩ W₂) \ B) ×ˢ Q₂ ⊆ Φ '' V \ B ×ˢ R :=
      fun m hm => ⟨hsub₂ ⟨hm.1.1.2, hm.2⟩, fun hmB => hm.1.2 hmB.1⟩
    have h0 := measure_mono_null hsub hVB
    rw [Measure.prod_prod] at h0
    exact (mul_eq_zero.1 h0).resolve_right (hQ₂.measure_pos ν ⟨_, hv₂⟩).ne'
  have hW : μ (W₁ ∩ W₂) = 0 := by
    refine measure_mono_null (fun x hx => ?_)
      (measure_union_null (measure_union_null hA0 hB0) hAB)
    by_cases hxA : x ∈ A
    · by_cases hxB : x ∈ B
      · exact Or.inr ⟨hxA, hxB⟩
      · exact Or.inl (Or.inr ⟨hx, hxB⟩)
    · exact Or.inl (Or.inl ⟨hx, hxA⟩)
  have hmem : (Φ u).1 ∈ W₁ ∩ W₂ := ⟨hu₁, by rw [heq]; exact hv₁⟩
  exact ((hW₁.inter hW₂).measure_pos μ ⟨_, hmem⟩).ne' hW

end Abstract

/-- A function with a nonzero derivative at `0` takes values below and above its value at `0`
in every neighbourhood of `0`. -/
theorem exists_lt_lt_of_hasDerivAt_ne_zero {h : ℝ → ℝ} {d : ℝ} (hd : HasDerivAt h d 0)
    (hne : d ≠ 0) {S : Set ℝ} (hS : S ∈ 𝓝 (0 : ℝ)) :
    ∃ a ∈ S, ∃ b ∈ S, h a < h 0 ∧ h 0 < h b := by
  have hb : ∃ b ∈ S, h 0 < h b := by
    by_contra hcon
    push Not at hcon
    have hmax : IsLocalMax h 0 := by
      filter_upwards [hS] with y hy using hcon y hy
    exact hne (hmax.hasDerivAt_eq_zero hd)
  have ha : ∃ a ∈ S, h a < h 0 := by
    by_contra hcon
    push Not at hcon
    have hmin : IsLocalMin h 0 := by
      filter_upwards [hS] with y hy using hcon y hy
    exact hne (hmin.hasDerivAt_eq_zero hd)
  obtain ⟨a, haS, ha'⟩ := ha
  obtain ⟨b, hbS, hb'⟩ := hb
  exact ⟨a, haS, b, hbS, ha', hb'⟩

/-! ### The circle's representative is continuous away from the cut -/

theorem continuousAt_rep {θ : CircleFibre} (h : rep θ < 1) : ContinuousAt rep θ := by
  have hne : θ ≠ ((0 : ℝ) : AddCircle (1 : ℝ)) := by
    intro hθ
    have h1 : rep θ = 0 + 1 := by
      rw [hθ, ← AddCircle.coe_add_period (1 : ℝ) (0 : ℝ)]
      exact rep_coe_of_mem_Ioc ⟨by norm_num, by norm_num⟩
    linarith
  exact continuous_subtype_val.continuousAt.comp (AddCircle.continuousAt_equivIoc (1 : ℝ) 0 hne)

section Arena

variable {N : ℕ} {P : Matrix (Fin (N + 1)) (Fin (N + 1)) ℂ} {L : ℝ}

theorem continuousAt_rep_fst {z : KSigma (N + 1)} (h : rep z.2.1 < 1) :
    ContinuousAt (fun z : KSigma (N + 1) => rep z.2.1) z :=
  ContinuousAt.comp (f := fun z : KSigma (N + 1) => z.2.1) (continuousAt_rep h)
    (continuous_fst.comp continuous_snd).continuousAt

theorem continuousAt_rep_snd {z : KSigma (N + 1)} (h : rep z.2.2 < 1) :
    ContinuousAt (fun z : KSigma (N + 1) => rep z.2.2) z :=
  ContinuousAt.comp (f := fun z : KSigma (N + 1) => z.2.2) (continuousAt_rep h)
    (continuous_snd.comp continuous_snd).continuousAt

/-- `μ_FS ⊗ vol` is positive on nonempty open sets. -/
theorem isOpenPosMeasure_kMuL (p₀ : CPN (N + 1)) : (kMuL p₀).IsOpenPosMeasure := by
  have h1 : (fsMeasure p₀).IsOpenPosMeasure :=
    ⟨fun U hU hne => fsMeasure_pos_of_isOpen p₀ hU hne⟩
  have h2 : (volume : Measure KTorus).IsOpenPosMeasure := isOpenPosMeasure_volume_prod
  unfold kMuL
  infer_instance

/-- The starts with both pointer angles in open windows. -/
def repWindow (N : ℕ) (a b c d : ℝ) : Set (KSigma (N + 1)) :=
  {z | rep z.2.1 ∈ Ioo a b ∧ rep z.2.2 ∈ Ioo c d}

theorem isOpen_repWindow {a b c d : ℝ} (hb : b ≤ 1) (hd : d ≤ 1) :
    IsOpen (repWindow N a b c d) := by
  rw [isOpen_iff_mem_nhds]
  rintro z ⟨h1, h2⟩
  have e1 := (continuousAt_rep_fst (z := z) (by linarith [h1.2])).eventually
    (Ioo_mem_nhds h1.1 h1.2)
  have e2 := (continuousAt_rep_snd (z := z) (by linarith [h2.2])).eventually
    (Ioo_mem_nhds h2.1 h2.2)
  filter_upwards [e1, e2] with z' h1' h2' using ⟨h1', h2'⟩

/-- The open part of the `Yes` starts: both angles inside the ready window, the first above
`L (1 − ⟨P⟩)`. -/
def yesOpen (P : Matrix (Fin (N + 1)) (Fin (N + 1)) ℂ) (L : ℝ) : Set (KSigma (N + 1)) :=
  {z | z ∈ repWindow N 0 L 0 (1 / 32) ∧ L * (1 - expectation P z.1) < rep z.2.1}

/-- The open part of the `No` starts. -/
def noOpen (P : Matrix (Fin (N + 1)) (Fin (N + 1)) ℂ) (L : ℝ) : Set (KSigma (N + 1)) :=
  {z | z ∈ repWindow N 0 L 0 (1 / 32) ∧ rep z.2.1 < L * (1 - expectation P z.1)}

theorem continuous_threshold (P : Matrix (Fin (N + 1)) (Fin (N + 1)) ℂ) (L : ℝ) :
    Continuous fun z : KSigma (N + 1) => L * (1 - expectation P z.1) :=
  continuous_const.mul (continuous_const.sub ((continuous_expectation P).comp continuous_fst))

theorem isOpen_yesOpen (hL : L ≤ 1) : IsOpen (yesOpen P L) := by
  rw [isOpen_iff_mem_nhds]
  rintro z ⟨hw, h3⟩
  have e1 := (isOpen_repWindow (N := N) (a := 0) (c := 0) hL
    (by norm_num : (1 / 32 : ℝ) ≤ 1)).mem_nhds hw
  have e3 := (continuous_threshold P L).continuousAt.eventually_lt
    (continuousAt_rep_fst (z := z) (by linarith [hw.1.2])) h3
  filter_upwards [e1, e3] with z' h1' h3' using ⟨h1', h3'⟩

theorem isOpen_noOpen (hL : L ≤ 1) : IsOpen (noOpen P L) := by
  rw [isOpen_iff_mem_nhds]
  rintro z ⟨hw, h3⟩
  have e1 := (isOpen_repWindow (N := N) (a := 0) (c := 0) hL
    (by norm_num : (1 / 32 : ℝ) ≤ 1)).mem_nhds hw
  have e3 := (continuousAt_rep_fst (z := z) (by linarith [hw.1.2])).eventually_lt
    (continuous_threshold P L).continuousAt h3
  filter_upwards [e1, e3] with z' h1' h3' using ⟨h1', h3'⟩

theorem repWindow_subset_ready {z : KSigma (N + 1)} (hz : z ∈ repWindow N 0 L 0 (1 / 32)) :
    z.2 ∈ binaryReady L :=
  ⟨⟨hz.1.1, hz.1.2.le⟩, ⟨hz.2.1, hz.2.2.le⟩⟩

theorem yesOpen_subset (hP : P.IsHermitian) (hPP : P * P = P) (hL0 : 0 < L) (hL : L < 1 / 4) :
    yesOpen P L ⊆ binaryYesStarts P L univ := fun z hz =>
  (mem_binaryYesStarts_iff hP hPP hL0 hL z).2 ⟨mem_univ _, repWindow_subset_ready hz.1, hz.2⟩

theorem noOpen_subset (hP : P.IsHermitian) (hPP : P * P = P) (hL0 : 0 < L) (hL : L < 1 / 4) :
    noOpen P L ⊆ binaryNoStarts P L univ := fun z hz =>
  (mem_binaryNoStarts_iff hP hPP hL0 hL z).2 ⟨mem_univ _, repWindow_subset_ready hz.1, hz.2.le⟩

/-- A start with both angles inside the ready window is a `Yes` start or a `No` start. -/
theorem repWindow_subset_union (hP : P.IsHermitian) (hPP : P * P = P) (hL0 : 0 < L)
    (hL : L < 1 / 4) {z : KSigma (N + 1)} (hz : z ∈ repWindow N 0 L 0 (1 / 32)) :
    z ∈ binaryYesStarts P L univ ∨ z ∈ binaryNoStarts P L univ := by
  rcases lt_or_ge (L * (1 - expectation P z.1)) (rep z.2.1) with h | h
  · exact Or.inl ((mem_binaryYesStarts_iff hP hPP hL0 hL z).2
      ⟨mem_univ _, repWindow_subset_ready hz, h⟩)
  · exact Or.inr ((mem_binaryNoStarts_iff hP hPP hL0 hL z).2
      ⟨mem_univ _, repWindow_subset_ready hz, h⟩)

/-! ### The energy whose level set is the separating surface -/

/-- The carrier part `−(L/2) P` of the energy: `−2⟨·⟩` of it is `L ⟨P⟩`. -/
def edgeA (P : Matrix (Fin (N + 1)) (Fin (N + 1)) ℂ) (L : ℝ) :
    Matrix (Fin (N + 1)) (Fin (N + 1)) ℂ := ((-(L / 2) : ℝ) : ℂ) • P

/-- The matrix `−1/2`: `−2⟨·⟩` of it is `1`. -/
def edgeB (N : ℕ) : Matrix (Fin (N + 1)) (Fin (N + 1)) ℂ :=
  ((-(1 / 2) : ℝ) : ℂ) • (1 : Matrix (Fin (N + 1)) (Fin (N + 1)) ℂ)

theorem edgeA_isHermitian (hP : P.IsHermitian) (L : ℝ) : (edgeA P L).IsHermitian :=
  hP.smul (isSelfAdjoint_iff.2 (by rw [Complex.star_def, Complex.conj_ofReal]))

theorem edgeB_isHermitian (N : ℕ) : (edgeB N).IsHermitian :=
  Matrix.isHermitian_one.smul (isSelfAdjoint_iff.2 (by
    rw [Complex.star_def, Complex.conj_ofReal]))

theorem schrodingerHamiltonian_edgeA (x : CPN (N + 1)) :
    schrodingerHamiltonian (edgeA P L) x = L * expectation P x := by
  rw [schrodingerHamiltonian, edgeA, expectation_real_smul]
  ring

theorem schrodingerHamiltonian_edgeB (x : CPN (N + 1)) :
    schrodingerHamiltonian (edgeB N) x = 1 := by
  rw [schrodingerHamiltonian, edgeB, expectation_real_smul, expectation_one]
  ring

/-- The pointer part: the first angle measured from `t₀`, as a smooth function of period `1`. -/
def edgeG (t₀ t : ℝ) : ℝ := rampF (t - t₀)

theorem edgeG_periodic (t₀ : ℝ) : Function.Periodic (edgeG t₀) 1 := fun t => by
  unfold edgeG
  rw [show t + 1 - t₀ = t - t₀ + 1 by ring]
  exact rampF_periodic _

theorem contDiff_edgeG (t₀ : ℝ) : ContDiff ℝ ∞ (edgeG t₀) :=
  contDiff_rampF.comp (contDiff_id.sub contDiff_const)

theorem deriv_edgeG_self (t₀ : ℝ) : deriv (edgeG t₀) t₀ = 1 := by
  have h : edgeG t₀ = fun t => rampF (t - t₀) := rfl
  rw [h, deriv_comp_sub_const, sub_self]
  exact deriv_rampF (by norm_num)

/-- **The energy** `L ⟨P⟩ + (θ₁ − t₀)`, smooth on the arena; the second term is exact within
`1/16` of `t₀`. -/
def edgeEnergy (P : Matrix (Fin (N + 1)) (Fin (N + 1)) ℂ) (L t₀ : ℝ) : KSigma (N + 1) → ℝ :=
  coupledEnergyFst (edgeA P L) (edgeB N) (edgeG_periodic t₀)

theorem edgeEnergy_apply (t₀ : ℝ) (z : KSigma (N + 1)) :
    edgeEnergy P L t₀ z = L * expectation P z.1 + rampF (rep z.2.1 - t₀) := by
  show schrodingerHamiltonian (edgeA P L) z.1
    + schrodingerHamiltonian (edgeB N) z.1 * (edgeG_periodic t₀).lift z.2.1 = _
  rw [schrodingerHamiltonian_edgeA, schrodingerHamiltonian_edgeB, one_mul, lift_eq_rep]
  rfl

theorem contMDiff_edgeEnergy (t₀ : ℝ) :
    ContMDiff 𝓘(ℝ, ArenaModel N) 𝓘(ℝ, ℝ) ∞ (edgeEnergy P L t₀) :=
  contMDiff_coupledEnergyFst _ _ (edgeG_periodic t₀) (contDiff_edgeG t₀)

/-- **The separating surface** inside the ready window: the first angle is `L (1 − ⟨P⟩)`. -/
def edgeSet (P : Matrix (Fin (N + 1)) (Fin (N + 1)) ℂ) (L : ℝ) : Set (KSigma (N + 1)) :=
  {z | z ∈ repWindow N 0 L 0 (1 / 32) ∧ rep z.2.1 = L * (1 - expectation P z.1)}

/-- Near a point of the separating surface, the energy minus its value there is the first angle
minus `L (1 − ⟨P⟩)`. -/
theorem edgeEnergy_sub {z z' : KSigma (N + 1)} (hz : z ∈ edgeSet P L)
    (h : |rep z'.2.1 - rep z.2.1| ≤ 1 / 16) :
    edgeEnergy P L (rep z.2.1) z' - edgeEnergy P L (rep z.2.1) z
      = rep z'.2.1 - L * (1 - expectation P z'.1) := by
  have h0 : rampF (rep z.2.1 - rep z.2.1) = 0 := by
    rw [sub_self]
    exact rampF_eq_self (by norm_num)
  rw [edgeEnergy_apply, edgeEnergy_apply, rampF_eq_self h, h0]
  have ht := hz.2
  linarith

/-- The arena's form on a vector with no carrier part reads the pointer parts only. -/
theorem arenaForm_apply_vertical (p : KSigma (N + 1)) (a ξ : ArenaModel N) (ha : a.1 = 0) :
    (arenaForm N p ![a, ξ] : ℝ) = a.2.1 * ξ.2.2 - a.2.2 * ξ.2.1 := by
  show ContinuousAlternatingMap.prodSum (toFlat (fsForm (n := N) p.1)) TorusForm.areaForm
    ![a, ξ] = _
  rw [ContinuousAlternatingMap.prodSum_apply, TorusForm.areaForm_apply]
  have h0 : (toFlat (fsForm (n := N) p.1))
      (fun i => ((![a, ξ] : Fin 2 → ArenaModel N) i).1) = 0 :=
    (toFlat (fsForm (n := N) p.1)).map_coord_zero 0 (by simpa using ha)
  rw [h0, zero_add]
  rfl

/-! ### The reset carries the energy's field to a vector with no pointer part -/

/-- ★★ **Along a pointer fibre the carried energy does not change to first order.** Let `Φ` be
a homeomorphism of the arena with a differentiable inverse that carries no `Yes` start and `No`
start over the same carrier. Let `δ` be a curve that keeps the carrier fixed, and suppose `Φ⁻¹`
of its starting point lies on the separating surface. Then the derivative of the energy along
`Φ⁻¹ ∘ δ` vanishes at the start. -/
theorem mfderiv_edgeEnergy_eq_zero_of_fibre (hL : L ≤ 1)
    (Φ : KSigma (N + 1) ≃ₜ KSigma (N + 1))
    (hΨ : ∀ w, MDifferentiableAt 𝓘(ℝ, ArenaModel N) 𝓘(ℝ, ArenaModel N) Φ.symm w)
    (hsep : ∀ u ∈ yesOpen P L, ∀ v ∈ noOpen P L, (Φ u).1 ≠ (Φ v).1)
    {δ : ℝ → KSigma (N + 1)}
    {D : TangentSpace 𝓘(ℝ, ℝ) (0 : ℝ) →L[ℝ] TangentSpace 𝓘(ℝ, ArenaModel N) (δ 0)}
    (hδ : HasMFDerivAt 𝓘(ℝ, ℝ) 𝓘(ℝ, ArenaModel N) δ 0 D) (hδ1 : ∀ σ, (δ σ).1 = (δ 0).1)
    (v : ArenaModel N) (hv : (D (1 : ℝ) : ArenaModel N) = v)
    (hz : Φ.symm (δ 0) ∈ edgeSet P L) :
    mfderiv 𝓘(ℝ, ArenaModel N) 𝓘(ℝ, ℝ) (edgeEnergy P L (rep (Φ.symm (δ 0)).2.1))
      (Φ.symm (δ 0)) (mfderiv 𝓘(ℝ, ArenaModel N) 𝓘(ℝ, ArenaModel N) Φ.symm (δ 0) v) = 0 := by
  by_contra hne
  have hF : MDifferentiableAt 𝓘(ℝ, ArenaModel N) 𝓘(ℝ, ℝ)
      (edgeEnergy P L (rep (Φ.symm (δ 0)).2.1)) (Φ.symm (δ 0)) :=
    (contMDiff_edgeEnergy (P := P) (L := L) _ (Φ.symm (δ 0))).mdifferentiableAt (by simp)
  have hcomp := hF.hasMFDerivAt.comp 0 ((hΨ (δ 0)).hasMFDerivAt.comp 0 hδ)
  have hd : HasDerivAt (fun σ => edgeEnergy P L (rep (Φ.symm (δ 0)).2.1) (Φ.symm (δ σ)))
      (mfderiv 𝓘(ℝ, ArenaModel N) 𝓘(ℝ, ℝ) (edgeEnergy P L (rep (Φ.symm (δ 0)).2.1))
        (Φ.symm (δ 0)) (mfderiv 𝓘(ℝ, ArenaModel N) 𝓘(ℝ, ArenaModel N) Φ.symm (δ 0) v)) 0 := by
    have h1 : HasFDerivAt (edgeEnergy P L (rep (Φ.symm (δ 0)).2.1) ∘ Φ.symm ∘ δ)
        (((mfderiv 𝓘(ℝ, ArenaModel N) 𝓘(ℝ, ℝ) (edgeEnergy P L (rep (Φ.symm (δ 0)).2.1))
          (Φ.symm (δ 0))).comp
          ((mfderiv 𝓘(ℝ, ArenaModel N) 𝓘(ℝ, ArenaModel N) Φ.symm (δ 0)).comp D) : ℝ →L[ℝ] ℝ)) 0 :=
      hasMFDerivAt_iff_hasFDerivAt.mp hcomp
    rw [← hv]
    show HasFDerivAt (edgeEnergy P L (rep (Φ.symm (δ 0)).2.1) ∘ Φ.symm ∘ δ)
      ((1 : ℝ →L[ℝ] ℝ).smulRight
        (mfderiv 𝓘(ℝ, ArenaModel N) 𝓘(ℝ, ℝ) (edgeEnergy P L (rep (Φ.symm (δ 0)).2.1))
          (Φ.symm (δ 0))
          (mfderiv 𝓘(ℝ, ArenaModel N) 𝓘(ℝ, ArenaModel N) Φ.symm (δ 0) (D (1 : ℝ))))) 0
    refine h1.congr_fderiv (ContinuousLinearMap.ext_ring ?_)
    exact (one_smul ℝ _).symm
  -- a neighbourhood of the surface point on which the energy compares the two sides
  have hw := hz.1
  have e1 : ∀ᶠ z' in 𝓝 (Φ.symm (δ 0)), z' ∈ repWindow N 0 L 0 (1 / 32) :=
    (isOpen_repWindow (N := N) (a := 0) (c := 0) hL
      (by norm_num : (1 / 32 : ℝ) ≤ 1)).mem_nhds hw
  have e2 := (continuousAt_rep_fst (z := Φ.symm (δ 0)) (by linarith [hw.1.2])).eventually
    (Metric.ball_mem_nhds (rep (Φ.symm (δ 0)).2.1) (by norm_num : (0 : ℝ) < 1 / 16))
  have hcont : ContinuousAt (fun σ => Φ.symm (δ σ)) 0 :=
    Φ.symm.continuous.continuousAt.comp hδ.continuousAt
  have hS : {σ : ℝ | Φ.symm (δ σ) ∈ repWindow N 0 L 0 (1 / 32)
      ∧ rep (Φ.symm (δ σ)).2.1 ∈ Metric.ball (rep (Φ.symm (δ 0)).2.1) (1 / 16)} ∈ 𝓝 (0 : ℝ) :=
    hcont.eventually (e1.and e2)
  obtain ⟨a, ha, b, hb, hlt, hgt⟩ := exists_lt_lt_of_hasDerivAt_ne_zero hd hne hS
  have hcmp : ∀ σ : ℝ, rep (Φ.symm (δ σ)).2.1 ∈ Metric.ball (rep (Φ.symm (δ 0)).2.1) (1 / 16) →
      edgeEnergy P L (rep (Φ.symm (δ 0)).2.1) (Φ.symm (δ σ))
        - edgeEnergy P L (rep (Φ.symm (δ 0)).2.1) (Φ.symm (δ 0))
        = rep (Φ.symm (δ σ)).2.1 - L * (1 - expectation P (Φ.symm (δ σ)).1) := by
    intro σ hσ
    refine edgeEnergy_sub hz ?_
    rw [Metric.mem_ball, Real.dist_eq] at hσ
    exact hσ.le
  have hyes : Φ.symm (δ b) ∈ yesOpen P L := ⟨hb.1, by linarith [hcmp b hb.2]⟩
  have hno : Φ.symm (δ a) ∈ noOpen P L := ⟨ha.1, by linarith [hcmp a ha.2]⟩
  refine hsep _ hyes _ hno ?_
  rw [Φ.apply_symm_apply, Φ.apply_symm_apply, hδ1 b, hδ1 a]

/-- ★★ **The reset carries the energy's field on the separating surface to a vector with no
pointer part.** Here `Φ` also preserves the symplectic form. -/
theorem snd_mfderiv_hamiltonianVectorField_edgeEnergy (hL : L ≤ 1)
    (Φ : KSigma (N + 1) ≃ₜ KSigma (N + 1)) (hΦ : (arenaForm N).PreservesForm Φ)
    (hΨ : ∀ w, MDifferentiableAt 𝓘(ℝ, ArenaModel N) 𝓘(ℝ, ArenaModel N) Φ.symm w)
    (hsep : ∀ u ∈ yesOpen P L, ∀ v ∈ noOpen P L, (Φ u).1 ≠ (Φ v).1)
    (w : KSigma (N + 1)) {t₀ : ℝ} (ht₀ : rep (Φ.symm w).2.1 = t₀)
    (hz : Φ.symm w ∈ edgeSet P L) :
    ((mfderiv 𝓘(ℝ, ArenaModel N) 𝓘(ℝ, ArenaModel N) Φ (Φ.symm w)
      ((arenaForm_isSymplectic N).hamiltonianVectorField (edgeEnergy P L t₀) (Φ.symm w))
        : ArenaModel N)).2 = 0 := by
  subst ht₀
  have hpair : ∀ ν₂ : ℝ × ℝ,
      ν₂.1 * ((mfderiv 𝓘(ℝ, ArenaModel N) 𝓘(ℝ, ArenaModel N) Φ (Φ.symm w)
          ((arenaForm_isSymplectic N).hamiltonianVectorField
            (edgeEnergy P L (rep (Φ.symm w).2.1)) (Φ.symm w)) : ArenaModel N)).2.2
        - ν₂.2 * ((mfderiv 𝓘(ℝ, ArenaModel N) 𝓘(ℝ, ArenaModel N) Φ (Φ.symm w)
          ((arenaForm_isSymplectic N).hamiltonianVectorField
            (edgeEnergy P L (rep (Φ.symm w).2.1)) (Φ.symm w)) : ArenaModel N)).2.1 = 0 := by
    intro ν₂
    obtain ⟨c₁, hc₁⟩ := QuotientAddGroup.mk_surjective w.2.1
    obtain ⟨c₂, hc₂⟩ := QuotientAddGroup.mk_surjective w.2.2
    -- the curve along the pointer fibre through `w` with velocity `(0, ν₂)`
    have hθ₁ : HasMFDerivAt 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ)
        (fun σ : ℝ => ((c₁ + σ * ν₂.1 : ℝ) : AddCircle (1 : ℝ))) 0
        ((1 : ℝ →L[ℝ] ℝ).smulRight ν₂.1) :=
      AddCircle.hasMFDerivAt_coe_comp
        (by simpa using ((hasDerivAt_id (0 : ℝ)).mul_const ν₂.1).const_add c₁)
    have hθ₂ : HasMFDerivAt 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ)
        (fun σ : ℝ => ((c₂ + σ * ν₂.2 : ℝ) : AddCircle (1 : ℝ))) 0
        ((1 : ℝ →L[ℝ] ℝ).smulRight ν₂.2) :=
      AddCircle.hasMFDerivAt_coe_comp
        (by simpa using ((hasDerivAt_id (0 : ℝ)).mul_const ν₂.2).const_add c₂)
    have hx : HasMFDerivAt 𝓘(ℝ, ℝ) 𝓘(ℝ, Fin N → ℂ) (fun _ : ℝ => w.1) 0
        (0 : TangentSpace 𝓘(ℝ, ℝ) (0 : ℝ) →L[ℝ] TangentSpace 𝓘(ℝ, Fin N → ℂ) w.1) :=
      hasMFDerivAt_const w.1 0
    have hδ := hx.prodMk_self (hθ₁.prodMk_self hθ₂)
    have hδ0 : ((w.1, (((c₁ + 0 * ν₂.1 : ℝ) : AddCircle (1 : ℝ)),
        ((c₂ + 0 * ν₂.2 : ℝ) : AddCircle (1 : ℝ)))) : KSigma (N + 1)) = w := by
      rw [zero_mul, zero_mul, add_zero, add_zero]
      exact Prod.ext rfl (Prod.ext hc₁ hc₂)
    have h2 := mfderiv_edgeEnergy_eq_zero_of_fibre hL Φ hΨ hsep hδ (fun σ => rfl)
      ((0, ν₂) : ArenaModel N)
      (Prod.ext rfl (Prod.ext (one_smul ℝ ν₂.1) (one_smul ℝ ν₂.2)))
      (by rw [hδ0]; exact hz)
    rw [hδ0] at h2
    -- pair the carried field with the vertical vector
    set X := (arenaForm_isSymplectic N).hamiltonianVectorField
      (edgeEnergy P L (rep (Φ.symm w).2.1)) (Φ.symm w) with hX
    set u := mfderiv 𝓘(ℝ, ArenaModel N) 𝓘(ℝ, ArenaModel N) Φ.symm w
      ((0, ν₂) : ArenaModel N) with hu
    have hid : (Φ ∘ Φ.symm : KSigma (N + 1) → KSigma (N + 1)) = id :=
      funext Φ.apply_symm_apply
    have h3 : (mfderiv 𝓘(ℝ, ArenaModel N) 𝓘(ℝ, ArenaModel N) (Φ ∘ Φ.symm) w
        ((0, ν₂) : ArenaModel N) : ArenaModel N) = (0, ν₂) := by
      rw [hid, mfderiv_id]
      rfl
    have h4 : (mfderiv 𝓘(ℝ, ArenaModel N) 𝓘(ℝ, ArenaModel N) (Φ ∘ Φ.symm) w
        ((0, ν₂) : ArenaModel N) : ArenaModel N)
        = mfderiv 𝓘(ℝ, ArenaModel N) 𝓘(ℝ, ArenaModel N) Φ (Φ.symm w) u := by
      rw [mfderiv_comp w (hΦ (Φ.symm w)).1 (hΨ w)]
      rfl
    have hb : (mfderiv 𝓘(ℝ, ArenaModel N) 𝓘(ℝ, ArenaModel N) Φ (Φ.symm w) u : ArenaModel N)
        = (0, ν₂) := h4.symm.trans h3
    have hc : (arenaForm N (Φ.symm w) ![u, X] : ℝ) = 0 := by
      have s1 := apply_swap (fun x => arenaForm N x) (Φ.symm w) u X
      have s2 := (arenaForm_isSymplectic N).hamiltonianVectorField_isHamiltonianVectorField
        (edgeEnergy P L (rep (Φ.symm w).2.1)) (Φ.symm w) u
      have s3 : (arenaForm N (Φ.symm w) ![X, u] : ℝ) = 0 := s2.trans h2
      exact s1.trans ((congrArg Neg.neg s3).trans neg_zero)
    have ha := (hΦ (Φ.symm w)).2 u X
    rw [hc] at ha
    have hform := arenaForm_apply_vertical (Φ (Φ.symm w))
      (mfderiv 𝓘(ℝ, ArenaModel N) 𝓘(ℝ, ArenaModel N) Φ (Φ.symm w) u)
      (mfderiv 𝓘(ℝ, ArenaModel N) 𝓘(ℝ, ArenaModel N) Φ (Φ.symm w) X)
      (by rw [hb])
    rw [ha, hb] at hform
    exact hform.symm
  have h1 := hpair (1, 0)
  have h2 := hpair (0, 1)
  simp only [one_mul, zero_mul, sub_zero, zero_sub, neg_eq_zero] at h1 h2
  exact Prod.ext h2 h1

/-! ### The line of the energy inside the separating surface -/

theorem coupledAccum_edge (hP : P.IsHermitian) (t₀ : ℝ) (φ : AddCircle (1 : ℝ))
    (x : CPN (N + 1)) (τ : ℝ) :
    coupledAccum (edgeA_isHermitian hP L) (edgeB_isHermitian N) (edgeG_periodic t₀) φ x τ
      = τ := by
  unfold coupledAccum
  simp_rw [schrodingerHamiltonian_edgeB]
  rw [intervalIntegral.integral_const, smul_eq_mul, sub_zero, mul_one]

theorem mul_coupledMatrix_edge (t₀ : ℝ) (φ : AddCircle (1 : ℝ)) :
    P * coupledMatrix (edgeA P L) (edgeB N) (edgeG_periodic t₀) φ
      = coupledMatrix (edgeA P L) (edgeB N) (edgeG_periodic t₀) φ * P := by
  simp only [coupledMatrix, edgeA, edgeB, mul_smul_comm, smul_mul_assoc, mul_add, add_mul,
    mul_one, one_mul]

/-- ★★★ **No flow gives a pointer as good as new.** Let `P` be a projector with a carrier of
weight strictly between `0` and `1`. There is no homeomorphism `Φ` of the arena that preserves
`μ_FS ⊗ vol` and the symplectic form, has a differentiable inverse, and carries the volume on
the detector's `Yes` starts and on its `No` starts, the carrier anywhere, to products of a
measure on the carriers with the volume on the ready pointers. -/
theorem no_fresh_reset_of_preservesForm (hP : P.IsHermitian) (hPP : P * P = P) (hL0 : 0 < L)
    (hL : L < 1 / 4) (p₀ : CPN (N + 1)) {x₀ : CPN (N + 1)} (hx0 : 0 < expectation P x₀)
    (hx1 : expectation P x₀ < 1) (Φ : KSigma (N + 1) ≃ₜ KSigma (N + 1))
    (hΦm : MeasurePreserving Φ (kMuL p₀) (kMuL p₀)) (hΦ : (arenaForm N).PreservesForm Φ)
    (hΨ : ∀ w, MDifferentiableAt 𝓘(ℝ, ArenaModel N) 𝓘(ℝ, ArenaModel N) Φ.symm w)
    (ρY ρN : Measure (CPN (N + 1))) [IsFiniteMeasure ρY] [IsFiniteMeasure ρN]
    (hy : Measure.map Φ ((kMuL p₀).restrict (binaryYesStarts P L univ))
      = ρY.prod ((volume : Measure KTorus).restrict (binaryReady L)))
    (hn : Measure.map Φ ((kMuL p₀).restrict (binaryNoStarts P L univ))
      = ρN.prod ((volume : Measure KTorus).restrict (binaryReady L))) : False := by
  have hpos := isOpenPosMeasure_kMuL p₀
  have hposF : (fsMeasure p₀).IsOpenPosMeasure :=
    ⟨fun U hU hne => fsMeasure_pos_of_isOpen p₀ hU hne⟩
  have hposT : (volume : Measure KTorus).IsOpenPosMeasure := isOpenPosMeasure_volume_prod
  have hL1 : L ≤ 1 := by linarith
  have hem : MeasurePreserving Φ.toMeasurableEquiv (kMuL p₀) (kMuL p₀) := hΦm
  obtain ⟨A, B, hA, hB, hρA, hρB, hAB, -, -, hU, -, -⟩ :=
    fresh_reset_price hP hPP hL0 hL p₀ MeasurableSet.univ Φ.toMeasurableEquiv hem ρY ρN hy hn
  subst hρA
  subst hρB
  have hYm : MeasurableSet (binaryYesStarts P L (univ : Set (CPN (N + 1)))) :=
    measurableSet_binaryYesStarts hP hPP hL0 hL MeasurableSet.univ
  have hNm : MeasurableSet (binaryNoStarts P L (univ : Set (CPN (N + 1)))) :=
    measurableSet_binaryNoStarts hP hPP hL0 hL MeasurableSet.univ
  obtain ⟨hYA, hAY⟩ := measure_image_diff_prod_eq_zero (μ := fsMeasure p₀)
    (ν := (volume : Measure KTorus)) (Y := binaryYesStarts P L univ) (A := A)
    (R := binaryReady L) Φ.toMeasurableEquiv hem hYm hA (measurableSet_binaryReady L) hy
  obtain ⟨hNB, hBN⟩ := measure_image_diff_prod_eq_zero (μ := fsMeasure p₀)
    (ν := (volume : Measure KTorus)) (Y := binaryNoStarts P L univ) (A := B)
    (R := binaryReady L) Φ.toMeasurableEquiv hem hNm hB (measurableSet_binaryReady L) hn
  have hcompl : fsMeasure p₀ (A ∪ B)ᶜ = 0 := by
    rw [measure_compl (hA.union hB) (measure_ne_top _ _), hU, tsub_self]
  -- no `Yes` start and `No` start are carried over the same carrier
  have hsep : ∀ u ∈ yesOpen P L, ∀ v ∈ noOpen P L, (Φ u).1 ≠ (Φ v).1 := by
    intro u hu v hv
    refine fst_ne_of_image_diff_null (μ := fsMeasure p₀) (ν := (volume : Measure KTorus))
      (R := binaryReady L) Φ
      (isOpen_yesOpen hL1) (isOpen_noOpen hL1) hAB ?_ ?_ hu hv
    · exact measure_mono_null
        (sdiff_subset_sdiff_left (image_mono (yesOpen_subset hP hPP hL0 hL))) hYA
    · exact measure_mono_null
        (sdiff_subset_sdiff_left (image_mono (noOpen_subset hP hPP hL0 hL))) hNB
  -- the line of the energy inside the separating surface
  set t₀ : ℝ := L * (1 - expectation P x₀) with ht₀
  have ht₀0 : 0 < t₀ := mul_pos hL0 (by linarith)
  have ht₀L : t₀ < L := by nlinarith
  have hφ : rep ((t₀ : ℝ) : AddCircle (1 : ℝ)) = t₀ :=
    rep_coe_of_mem_Ioc ⟨ht₀0, by linarith⟩
  set γ : ℝ → KSigma (N + 1) := coupledCurveFst (edgeA_isHermitian hP L) (edgeB_isHermitian N)
    (edgeG_periodic t₀) x₀ ((t₀ : ℝ) : AddCircle (1 : ℝ)) (1 / 64) with hγdef
  have hγ : IsMIntegralCurve γ
      ((arenaForm_isSymplectic N).hamiltonianVectorField (edgeEnergy P L t₀)) :=
    isMIntegralCurve_coupledCurveFst (edgeA_isHermitian hP L) (edgeB_isHermitian N)
      (edgeG_periodic t₀) ((contDiff_edgeG t₀).differentiable (by simp)) x₀ _ (1 / 64)
  have hγ1 : ∀ τ, (γ τ).2.1 = ((t₀ : ℝ) : AddCircle (1 : ℝ)) := fun τ => rfl
  have hγ2 : ∀ τ, (γ τ).2.2 = ((1 / 64 - τ : ℝ) : AddCircle (1 : ℝ)) := by
    intro τ
    show ((1 / 64 - (edgeG_periodic t₀).deriv_periodic.lift ((t₀ : ℝ) : AddCircle (1 : ℝ))
      * coupledAccum (edgeA_isHermitian hP L) (edgeB_isHermitian N) (edgeG_periodic t₀)
        ((t₀ : ℝ) : AddCircle (1 : ℝ)) x₀ τ : ℝ) : AddCircle (1 : ℝ)) = _
    rw [lift_eq_rep, hφ, deriv_edgeG_self, coupledAccum_edge hP, one_mul]
  have hγp : ∀ τ, expectation P (γ τ).1 = expectation P x₀ := fun τ =>
    (expectation_conserved_iff_commute hP _).2 (mul_coupledMatrix_edge t₀ _) x₀ τ
  have hγedge : ∀ τ ∈ Ico (0 : ℝ) (1 / 64), γ τ ∈ edgeSet P L := by
    intro τ hτ
    have h2 : rep (γ τ).2.2 = 1 / 64 - τ := by
      rw [hγ2]
      exact rep_coe_of_mem_Ioc ⟨by linarith [hτ.2], by linarith [hτ.1]⟩
    refine ⟨⟨?_, ?_⟩, ?_⟩
    · rw [hγ1, hφ]
      exact ⟨ht₀0, ht₀L⟩
    · rw [h2]
      exact ⟨by linarith [hτ.2], by linarith [hτ.1]⟩
    · rw [hγ1, hφ, hγp]
  have hξ : ∀ τ ∈ Ico (0 : ℝ) (1 / 64),
      ((mfderiv 𝓘(ℝ, ArenaModel N) 𝓘(ℝ, ArenaModel N) Φ (γ τ)
        ((arenaForm_isSymplectic N).hamiltonianVectorField (edgeEnergy P L t₀) (γ τ))
          : ArenaModel N)).2 = 0 := by
    intro τ hτ
    have h := snd_mfderiv_hamiltonianVectorField_edgeEnergy hL1 Φ hΦ hΨ hsep (Φ (γ τ))
      (t₀ := t₀) (by rw [Φ.symm_apply_apply, hγ1, hφ])
      (by rw [Φ.symm_apply_apply]; exact hγedge τ hτ)
    rw [Φ.symm_apply_apply] at h
    exact h
  -- a box around the image of the line's start, inside the image of the ready window
  have hI : γ 0 ∈ repWindow N 0 L 0 (1 / 32) := (hγedge 0 ⟨le_rfl, by norm_num⟩).1
  obtain ⟨W, Q, hW, hQ, hW0, hQ0, hsub⟩ := isOpen_prod_iff.1
    (Φ.isOpenMap _ (isOpen_repWindow (N := N) (a := 0) (c := 0) hL1
      (by norm_num : (1 / 32 : ℝ) ≤ 1))) (Φ (γ 0)).1 (Φ (γ 0)).2 ⟨γ 0, hI, rfl⟩
  have hQR : (volume : Measure KTorus) (Q \ binaryReady L) = 0 := by
    have hsub' : W ×ˢ (Q \ binaryReady L)
        ⊆ (Φ '' binaryYesStarts P L univ \ A ×ˢ binaryReady L)
          ∪ (Φ '' binaryNoStarts P L univ \ B ×ˢ binaryReady L) := by
      rintro m ⟨hm1, hm2, hm3⟩
      obtain ⟨z, hz, rfl⟩ := hsub ⟨hm1, hm2⟩
      rcases repWindow_subset_union hP hPP hL0 hL hz with hzY | hzN
      · exact Or.inl ⟨⟨z, hzY, rfl⟩, fun h => hm3 h.2⟩
      · exact Or.inr ⟨⟨z, hzN, rfl⟩, fun h => hm3 h.2⟩
    have h0 : ((fsMeasure p₀).prod (volume : Measure KTorus)) (W ×ˢ (Q \ binaryReady L)) = 0 :=
      measure_mono_null hsub' (measure_union_null hYA hNB)
    rw [Measure.prod_prod] at h0
    exact (mul_eq_zero.1 h0).resolve_left (hW.measure_pos _ ⟨_, hW0⟩).ne'
  -- a smooth function of the pointer that vanishes exactly off `Q`
  obtain ⟨k, hksupp, hkdiff, -⟩ :=
    IsOpen.exists_contMDiff_support_eq 𝓘(ℝ, ℝ × ℝ) hQ (n := 1)
  have hkcont : Continuous fun τ => k (Φ (γ τ)).2 :=
    hkdiff.continuous.comp (continuous_snd.comp (Φ.continuous.comp hγ.continuous))
  have hconst : k (Φ (γ (1 / 64))).2 = k (Φ (γ 0)).2 := by
    refine constant_of_has_deriv_right_zero hkcont.continuousOn (fun τ hτ => ?_) (1 / 64)
      (right_mem_Icc.2 (by norm_num))
    have hk' := ((hkdiff (Φ (γ τ)).2).mdifferentiableAt (by simp)).hasMFDerivAt
    have hs := Prod.hasMFDerivAt_snd_self (E := Fin N → ℂ) (F := ℝ × ℝ) (M := CPN (N + 1))
      (N := KTorus) (Φ (γ τ))
    have hΦz := (hΦ (γ τ)).1.hasMFDerivAt
    have hc := hk'.comp (γ τ) (hs.comp (γ τ) hΦz)
    have hder := hasDerivAt_comp_of_isMIntegralCurve' hγ (t := τ) hc.mdifferentiableAt
    have hzero : mfderiv 𝓘(ℝ, ArenaModel N) 𝓘(ℝ, ℝ) (k ∘ Prod.snd ∘ Φ) (γ τ)
        ((arenaForm_isSymplectic N).hamiltonianVectorField (edgeEnergy P L t₀) (γ τ)) = 0 := by
      rw [hc.mfderiv]
      show mfderiv 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, ℝ) k (Φ (γ τ)).2
        ((mfderiv 𝓘(ℝ, ArenaModel N) 𝓘(ℝ, ArenaModel N) Φ (γ τ)
          ((arenaForm_isSymplectic N).hamiltonianVectorField (edgeEnergy P L t₀) (γ τ))
            : ArenaModel N)).2 = 0
      rw [hξ τ hτ]
      exact map_zero _
    rw [hzero] at hder
    exact hder.hasDerivWithinAt
  have hend : (Φ (γ (1 / 64))).2 ∈ Q := by
    rw [← hksupp, Function.mem_support, hconst, ← Function.mem_support, hksupp]
    exact hQ0
  -- just past the end of the window the line is no longer ready, yet its image is still over `Q`
  have hev : ∀ᶠ τ in 𝓝 (1 / 64 : ℝ), (Φ (γ τ)).2 ∈ Q :=
    (continuous_snd.comp (Φ.continuous.comp hγ.continuous)).continuousAt.eventually
      (hQ.mem_nhds hend)
  obtain ⟨τ₁, hτQ, hτI⟩ := ((hev.filter_mono nhdsWithin_le_nhds).and
    (Ioo_mem_nhdsGT (by norm_num : (1 / 64 : ℝ) < 1 / 64 + 1 / 2))).exists
  have hrep2 : rep (γ τ₁).2.2 = 1 / 64 - τ₁ + 1 := by
    rw [hγ2, ← AddCircle.coe_add_period (1 : ℝ) (1 / 64 - τ₁)]
    exact rep_coe_of_mem_Ioc ⟨by linarith [hτI.2], by linarith [hτI.1]⟩
  have hO : γ τ₁ ∈ repWindow N 0 L (1 / 2) 1 := by
    refine ⟨?_, ?_⟩
    · rw [hγ1, hφ]
      exact ⟨ht₀0, ht₀L⟩
    · rw [hrep2]
      exact ⟨by linarith [hτI.2], by linarith [hτI.1]⟩
  have hOopen : IsOpen (repWindow N 0 L (1 / 2) 1 ∩ Φ ⁻¹' (univ ×ˢ Q)) :=
    (isOpen_repWindow hL1 le_rfl).inter ((isOpen_univ.prod hQ).preimage Φ.continuous)
  have hposO : 0 < kMuL p₀ (repWindow N 0 L (1 / 2) 1 ∩ Φ ⁻¹' (univ ×ˢ Q)) :=
    hOopen.measure_pos _ ⟨γ τ₁, hO, mem_univ _, hτQ⟩
  have hnotY : ∀ z ∈ repWindow N 0 L (1 / 2) 1, z.2 ∉ binaryReady L := by
    intro z hz hr
    have h1 := hr.2.2
    have h2 := hz.2.1
    linarith
  have hnull : kMuL p₀ (repWindow N 0 L (1 / 2) 1 ∩ Φ ⁻¹' (univ ×ˢ Q)) = 0 := by
    have himg : kMuL p₀ (Φ '' (repWindow N 0 L (1 / 2) 1 ∩ Φ ⁻¹' (univ ×ˢ Q)))
        = kMuL p₀ (repWindow N 0 L (1 / 2) 1 ∩ Φ ⁻¹' (univ ×ˢ Q)) := by
      have h := Φ.toMeasurableEquiv.image_eq_preimage_symm
        (repWindow N 0 L (1 / 2) 1 ∩ Φ ⁻¹' (univ ×ˢ Q))
      rw [show Φ '' (repWindow N 0 L (1 / 2) 1 ∩ Φ ⁻¹' (univ ×ˢ Q))
        = Φ.toMeasurableEquiv.symm ⁻¹' (repWindow N 0 L (1 / 2) 1 ∩ Φ ⁻¹' (univ ×ˢ Q)) from h]
      exact (hem.symm Φ.toMeasurableEquiv).measure_preimage_equiv _
    rw [← himg]
    have h1 : ((fsMeasure p₀).prod (volume : Measure KTorus))
        ((univ : Set (CPN (N + 1))) ×ˢ (Q \ binaryReady L)) = 0 := by
      rw [Measure.prod_prod, hQR, mul_zero]
    have h2 : ((fsMeasure p₀).prod (volume : Measure KTorus))
        ((A ∪ B)ᶜ ×ˢ (univ : Set KTorus)) = 0 := by
      rw [Measure.prod_prod, hcompl, zero_mul]
    refine measure_mono_null (fun m hm => ?_)
      (measure_union_null (measure_union_null (measure_union_null h1 h2) hAY) hBN)
    obtain ⟨z, ⟨hzO, hzQ⟩, rfl⟩ := hm
    have hzY : z ∉ binaryYesStarts P L univ := fun h =>
      hnotY z hzO ((mem_binaryYesStarts_iff hP hPP hL0 hL z).1 h).2.1
    have hzN : z ∉ binaryNoStarts P L univ := fun h =>
      hnotY z hzO ((mem_binaryNoStarts_iff hP hPP hL0 hL z).1 h).2.1
    by_cases hR : (Φ z).2 ∈ binaryReady L
    · by_cases hzA : (Φ z).1 ∈ A
      · refine Or.inl (Or.inr ⟨⟨hzA, hR⟩, ?_⟩)
        rintro ⟨y, hy, hyz⟩
        exact hzY (Φ.injective hyz ▸ hy)
      · by_cases hzB : (Φ z).1 ∈ B
        · refine Or.inr ⟨⟨hzB, hR⟩, ?_⟩
          rintro ⟨y, hy, hyz⟩
          exact hzN (Φ.injective hyz ▸ hy)
        · exact Or.inl (Or.inl (Or.inr ⟨fun h => h.elim hzA hzB, mem_univ _⟩))
    · exact Or.inl (Or.inl (Or.inl ⟨mem_univ _, hzQ.2, hR⟩))
  exact hposO.ne' hnull

/-! ### Flows -/

/-- ★★★ **No flow of a smooth energy resets the pointer to as good as new.** For every smooth
energy `H` on the arena and every time `T`, the flow of `H` for the time `T` does not carry the
volume on the detector's `Yes` and `No` starts to products with the volume on the ready
pointers. -/
theorem no_fresh_reset_hamiltonianFlow (hP : P.IsHermitian) (hPP : P * P = P) (hL0 : 0 < L)
    (hL : L < 1 / 4) (p₀ : CPN (N + 1)) {x₀ : CPN (N + 1)} (hx0 : 0 < expectation P x₀)
    (hx1 : expectation P x₀ < 1) {H : KSigma (N + 1) → ℝ}
    (hH : ContMDiff 𝓘(ℝ, ArenaModel N) 𝓘(ℝ, ℝ) ∞ H) (T : ℝ)
    (ρY ρN : Measure (CPN (N + 1))) [IsFiniteMeasure ρY] [IsFiniteMeasure ρN]
    (hy : Measure.map ((arenaForm_isSymplectic N).hamiltonianFlow hH T)
        ((kMuL p₀).restrict (binaryYesStarts P L univ))
      = ρY.prod ((volume : Measure KTorus).restrict (binaryReady L)))
    (hn : Measure.map ((arenaForm_isSymplectic N).hamiltonianFlow hH T)
        ((kMuL p₀).restrict (binaryNoStarts P L univ))
      = ρN.prod ((volume : Measure KTorus).restrict (binaryReady L))) : False :=
  no_fresh_reset_of_preservesForm hP hPP hL0 hL p₀ hx0 hx1
    (integralFlowHomeomorph
      ((arenaForm_isSymplectic N).contMDiff_hamiltonianVectorField_tangent hH) T)
    ⟨((arenaForm_isSymplectic N).continuous_hamiltonianFlow hH T).measurable,
      kMuL_map_hamiltonianFlow N p₀ hH T⟩
    ((arenaForm_isSymplectic N).preservesForm_hamiltonianFlow hH T)
    (fun w => ((arenaForm_isSymplectic N).preservesForm_hamiltonianFlow hH (-T) w).1)
    ρY ρN hy hn

/-- ★★★ **Nor does one flow followed by another**: the run of any smooth energy for the time
`T₁`, then the flow of any smooth energy for the time `T₂`. -/
theorem no_fresh_reset_hamiltonianFlow_comp (hP : P.IsHermitian) (hPP : P * P = P)
    (hL0 : 0 < L) (hL : L < 1 / 4) (p₀ : CPN (N + 1)) {x₀ : CPN (N + 1)}
    (hx0 : 0 < expectation P x₀) (hx1 : expectation P x₀ < 1) {H₁ H₂ : KSigma (N + 1) → ℝ}
    (hH₁ : ContMDiff 𝓘(ℝ, ArenaModel N) 𝓘(ℝ, ℝ) ∞ H₁)
    (hH₂ : ContMDiff 𝓘(ℝ, ArenaModel N) 𝓘(ℝ, ℝ) ∞ H₂) (T₁ T₂ : ℝ)
    (ρY ρN : Measure (CPN (N + 1))) [IsFiniteMeasure ρY] [IsFiniteMeasure ρN]
    (hy : Measure.map ((arenaForm_isSymplectic N).hamiltonianFlow hH₂ T₂
          ∘ (arenaForm_isSymplectic N).hamiltonianFlow hH₁ T₁)
        ((kMuL p₀).restrict (binaryYesStarts P L univ))
      = ρY.prod ((volume : Measure KTorus).restrict (binaryReady L)))
    (hn : Measure.map ((arenaForm_isSymplectic N).hamiltonianFlow hH₂ T₂
          ∘ (arenaForm_isSymplectic N).hamiltonianFlow hH₁ T₁)
        ((kMuL p₀).restrict (binaryNoStarts P L univ))
      = ρN.prod ((volume : Measure KTorus).restrict (binaryReady L))) : False := by
  have hm₁ : MeasurePreserving ((arenaForm_isSymplectic N).hamiltonianFlow hH₁ T₁)
      (kMuL p₀) (kMuL p₀) :=
    ⟨((arenaForm_isSymplectic N).continuous_hamiltonianFlow hH₁ T₁).measurable,
      kMuL_map_hamiltonianFlow N p₀ hH₁ T₁⟩
  have hm₂ : MeasurePreserving ((arenaForm_isSymplectic N).hamiltonianFlow hH₂ T₂)
      (kMuL p₀) (kMuL p₀) :=
    ⟨((arenaForm_isSymplectic N).continuous_hamiltonianFlow hH₂ T₂).measurable,
      kMuL_map_hamiltonianFlow N p₀ hH₂ T₂⟩
  refine no_fresh_reset_of_preservesForm hP hPP hL0 hL p₀ hx0 hx1
    ((integralFlowHomeomorph
      ((arenaForm_isSymplectic N).contMDiff_hamiltonianVectorField_tangent hH₁) T₁).trans
      (integralFlowHomeomorph
        ((arenaForm_isSymplectic N).contMDiff_hamiltonianVectorField_tangent hH₂) T₂))
    (hm₂.comp hm₁)
    (((arenaForm_isSymplectic N).preservesForm_hamiltonianFlow hH₂ T₂).comp
      ((arenaForm_isSymplectic N).preservesForm_hamiltonianFlow hH₁ T₁))
    (fun w => ?_) ρY ρN hy hn
  exact (((arenaForm_isSymplectic N).preservesForm_hamiltonianFlow hH₁ (-T₁) _).1).comp w
    (((arenaForm_isSymplectic N).preservesForm_hamiltonianFlow hH₂ (-T₂) w).1)

/-- ★★ **Runs with resets by flows give no pointer as good as new, already after one run.** In
the language of `RecordResourceBounds.lean`: if the first run with its reset is a homeomorphism
that preserves the volume and the symplectic form, with a differentiable inverse, the pointer is
not as good as new after both `Yes` and `No`, for any carrier sets `A`. -/
theorem not_freshAt_of_preservesForm (hP : P.IsHermitian) (hPP : P * P = P) (hL0 : 0 < L)
    (hL : L < 1 / 4) (p₀ : CPN (N + 1)) {x₀ : CPN (N + 1)} (hx0 : 0 < expectation P x₀)
    (hx1 : expectation P x₀ < 1) (Φ : ℕ → KSigma (N + 1) ≃ᵐ KSigma (N + 1))
    (Φ₀ : KSigma (N + 1) ≃ₜ KSigma (N + 1)) (h0 : (Φ 0 : KSigma (N + 1) → KSigma (N + 1)) = Φ₀)
    (hΦm : MeasurePreserving Φ₀ (kMuL p₀) (kMuL p₀)) (hΦ : (arenaForm N).PreservesForm Φ₀)
    (hΨ : ∀ w, MDifferentiableAt 𝓘(ℝ, ArenaModel N) 𝓘(ℝ, ArenaModel N) Φ₀.symm w)
    (A : List Bool → Set (CPN (N + 1))) :
    ¬ (FreshAt (fsMeasure p₀) (volume : Measure KTorus) Φ (outcomeStarts P L)
          (univ ×ˢ binaryReady L) (binaryReady L) A [true]
        ∧ FreshAt (fsMeasure p₀) (volume : Measure KTorus) Φ (outcomeStarts P L)
          (univ ×ˢ binaryReady L) (binaryReady L) A [false]) := by
  rintro ⟨hT, hF⟩
  have eY : (univ : Set (CPN (N + 1))) ×ˢ binaryReady L ∩ binaryYesStarts P L univ
      = binaryYesStarts P L univ := by
    rw [inter_comm, binaryYesStarts_inter_prod, inter_univ]
  have eN : (univ : Set (CPN (N + 1))) ×ˢ binaryReady L ∩ binaryNoStarts P L univ
      = binaryNoStarts P L univ := by
    rw [inter_comm, binaryNoStarts_inter_prod, inter_univ]
  have hT' : Measure.map (Φ 0) ((kMuL p₀).restrict
      ((univ : Set (CPN (N + 1))) ×ˢ binaryReady L ∩ id ⁻¹' binaryYesStarts P L univ))
      = ((fsMeasure p₀).restrict (A [true])).prod
        ((volume : Measure KTorus).restrict (binaryReady L)) := hT
  have hF' : Measure.map (Φ 0) ((kMuL p₀).restrict
      ((univ : Set (CPN (N + 1))) ×ˢ binaryReady L ∩ id ⁻¹' binaryNoStarts P L univ))
      = ((fsMeasure p₀).restrict (A [false])).prod
        ((volume : Measure KTorus).restrict (binaryReady L)) := hF
  rw [preimage_id, eY, h0] at hT'
  rw [preimage_id, eN, h0] at hF'
  exact no_fresh_reset_of_preservesForm hP hPP hL0 hL p₀ hx0 hx1 Φ₀ hΦm hΦ hΨ _ _ hT' hF'

end Arena

/-! ### The system with two registers -/

/-- ★★ **The system with two registers.** No flow of a smooth energy on its arena, for any
time, resets the detector of the system's value to a pointer as good as new. -/
theorem no_fresh_reset_hamiltonianFlow_threeQubit {L : ℝ} (hL0 : 0 < L) (hL : L < 1 / 4)
    (p₀ : CPN (7 + 1)) {H : KSigma (7 + 1) → ℝ}
    (hH : ContMDiff 𝓘(ℝ, ArenaModel 7) 𝓘(ℝ, ℝ) ∞ H) (T : ℝ)
    (ρY ρN : Measure (CPN (7 + 1))) [IsFiniteMeasure ρY] [IsFiniteMeasure ρN]
    (hy : Measure.map ((arenaForm_isSymplectic 7).hamiltonianFlow hH T)
        ((kMuL p₀).restrict (binaryYesStarts (bitProj sysYes) L univ))
      = ρY.prod ((volume : Measure KTorus).restrict (binaryReady L)))
    (hn : Measure.map ((arenaForm_isSymplectic 7).hamiltonianFlow hH T)
        ((kMuL p₀).restrict (binaryNoStarts (bitProj sysYes) L univ))
      = ρN.prod ((volume : Measure KTorus).restrict (binaryReady L))) : False := by
  have hp0 : (0 : ℝ) ≤ 1 / 2 := by norm_num
  have hp1 : (1 / 2 : ℝ) ≤ 1 := by norm_num
  have he := expectation_sysYes_regRay hp0 hp1
  exact no_fresh_reset_hamiltonianFlow (bitProj_isHermitian sysYes) (bitProj_mul_self sysYes)
    hL0 hL p₀ (x₀ := regRay hp0 hp1) (by rw [he]; norm_num) (by rw [he]; norm_num) hH T
    ρY ρN hy hn

end CSD.RecordLayer

end
