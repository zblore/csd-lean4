/-
Copyright (c) 2026 Zayn Blore. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zayn Blore
-/
module

public import CsdLean4.RecordLayer.FreshPointerPrice

/-!
# RecordLayer/FreshResetReadsPointer: a fresh pointer needs the carrier to read the first angle

**TERM-SCOPE(Hamiltonian)** — this module uses the *restricted* sense of "Hamiltonian";
`specs/TERMS.md` records what is backed and what is not.

**Category:** 7-SigmaLayer (dynamical measurement). The author's programme of 2026-12-13
("Physical origin of quantum measurement"), Task 5, the fresh pointer. BACKLOG #445.

`FreshPointerPrice.lean` proves that a reset to a pointer as good as new must put the record
into the carrier. This module says what the reset's motion must look like for that.

The record is in the pointer's first angle `θ₁`: the detector says `Yes` when `θ₁` started above
`L (1 − ⟨P⟩)`. Suppose the carrier's motion under the reset does not read `θ₁`: where the
carrier ends depends only on where it started and on the pointer's second angle `θ₂`. Then the
reset gives pointers as good as new on the carriers of `K` only if almost every carrier of `K`
has `⟨P⟩ = 0` or `⟨P⟩ = 1`, that is, only where the outcome was certain before the measurement.

The detector's own flow is of this kind, for any projector, any ramp and any duration: its
carrier moves by a unitary that depends on `θ₂` only (`binaryFlow_apply`). So no detector flow
resets the pointer to one as good as new.

## Main results

* ★★★ `fresh_reset_reads_first_angle` — the no-go for every volume-preserving equivalence
  whose carrier part is `γ x θ₂`.
* `fresh_reset_carrier_null` — if `⟨P⟩ = 0` and `⟨P⟩ = 1` have volume zero, `K` has volume zero.
* ★★ `no_fresh_reset_of_fst_eq` — the case where the carrier does not read the pointer at all.
* ★★ `no_fresh_reset_binaryFlow` — the case of a detector flow.

## Exact scope

* **This is a no-go for a class of resets, not for every flow.** A reset whose carrier motion
  reads the first angle is not excluded. The exchanges controlled by a window of the first
  angle (`RecordLayer/RecordControlledChain.lean`) are of that kind. Whether some flow of the
  arena gives a pointer as good as new is still not settled: the volume-preserving reset of
  `RecordLayer/FreshReset.lean` is not a flow.
* The class is given by one equation, `(Φ (x, q)).1 = γ x q.2` with `γ` measurable. Nothing is
  assumed about the pointer's part of `Φ`, and the second angle need not be conserved.
* `Φ` is a measurable equivalence that preserves `μ_FS ⊗ vol`, and "as good as new" is the
  product form of `fresh_reset_price`, with the same ready pairs in both branches.
* The conclusion is for almost every carrier of `K`. Nothing is said about a set of volume `0`.
* The detector's calibration (UA-24) is assumed, through the form of the `Yes` and `No` starts.
  The weight is not derived.

## References

`RecordLayer/FreshPointerPrice.lean` (`fresh_reset_price`, `binaryYesStarts`, `binaryNoStarts`);
`RecordLayer/FreshPointer.lean` (`no_fresh_pointer_of_equiv`, the case of one fixed carrier);
`RecordLayer/FreshReset.lean` (`exists_fresh_reset`);
`RecordLayer/BinaryPreparationGap.lean` (`binaryYesSet_eq`);
`RecordLayer/OutcomeJointLaw.lean` (`binaryNoSet_eq`);
`RecordLayer/HamiltonianBinaryMeasurement.lean` (`binaryFlow_apply`, `binaryReady`);
`RecordLayer/ShearWitness.lean` (`volume_repPreimage`);
`specs/unified-record-spacetime-plan.md` (UA-24); `specs/BACKLOG.md` #445;
`specs/future-work.md`.
-/

@[expose] public section

noncomputable section

open Projectivization MeasureTheory Set Filter CSD.LF4 Matrix.UnitaryGroup
open scoped Manifold ContDiff LinearAlgebra.Projectivization Matrix.Norms.L2Operator Topology
open scoped Matrix ENNReal

namespace CSD.RecordLayer

variable {N : ℕ} {P : Matrix (Fin (N + 1)) (Fin (N + 1)) ℂ}

/-- ★★★ **A reset to a pointer as good as new must let the carrier read the first angle.** Let
`Φ` be a volume-preserving equivalence of the arena that resets the detector's `Yes` starts and
its `No` starts, with the carrier in `K`, to pointers as good as new. Suppose the carrier's part
of `Φ` depends only on the carrier and on the pointer's second angle. Then almost every carrier
of `K` has `⟨P⟩ = 0` or `⟨P⟩ = 1`. -/
theorem fresh_reset_reads_first_angle (hP : P.IsHermitian) (hPP : P * P = P) {L : ℝ}
    (hL0 : 0 < L) (hL : L < 1 / 4) (p₀ : CPN (N + 1)) {K : Set (CPN (N + 1))}
    (hK : MeasurableSet K) (Φ : KSigma (N + 1) ≃ᵐ KSigma (N + 1))
    (hΦ : MeasurePreserving Φ (kMuL p₀) (kMuL p₀))
    (ρY ρN : Measure (CPN (N + 1))) [IsFiniteMeasure ρY] [IsFiniteMeasure ρN]
    (hy : Measure.map Φ ((kMuL p₀).restrict (binaryYesStarts P L K))
      = ρY.prod ((volume : Measure KTorus).restrict (binaryReady L)))
    (hn : Measure.map Φ ((kMuL p₀).restrict (binaryNoStarts P L K))
      = ρN.prod ((volume : Measure KTorus).restrict (binaryReady L)))
    (γ : CPN (N + 1) → AddCircle (1 : ℝ) → CPN (N + 1))
    (hγ : Measurable (Function.uncurry γ)) (hcar : ∀ z, (Φ z).1 = γ z.1 z.2.2) :
    ∀ᵐ x ∂(fsMeasure p₀).restrict K, expectation P x = 0 ∨ expectation P x = 1 := by
  obtain ⟨A, B, hA, hB, hρA, -, hAB, -, -, -, -, hlN⟩ :=
    fresh_reset_price hP hPP hL0 hL p₀ hK Φ hΦ ρY ρN hy hn
  set E : Set (KSigma (N + 1)) := {z | γ z.1 z.2.2 ∈ B} with hE
  have hEm : MeasurableSet E :=
    (hγ.comp (measurable_fst.prodMk (measurable_snd.comp measurable_snd))) hB
  have hpre : Φ ⁻¹' (B ×ˢ (univ : Set KTorus)) = E := by
    ext z
    simp [hE, hcar]
  have hYm := measurableSet_binaryYesStarts hP hPP hL0 hL hK
  have hNm := measurableSet_binaryNoStarts hP hPP hL0 hL hK
  -- the `Yes` starts that land over `B` have volume zero
  have hY0 : kMuL p₀ (E ∩ binaryYesStarts P L K) = 0 := by
    have h1 := congrArg (fun k : Measure (KSigma (N + 1)) => k (B ×ˢ (univ : Set KTorus))) hy
    rw [Measure.map_apply Φ.measurable (hB.prod MeasurableSet.univ), hpre,
      Measure.restrict_apply hEm, Measure.prod_prod, hρA, Measure.restrict_apply hB,
      inter_comm B A, hAB, zero_mul] at h1
    exact h1
  -- the `No` starts that land over the complement of `B` have volume zero
  have hN0 : kMuL p₀ (Eᶜ ∩ binaryNoStarts P L K) = 0 := by
    have hsub : Eᶜ ∩ binaryNoStarts P L K
        ⊆ binaryNoStarts P L K ∩ Φ ⁻¹' (B ×ˢ binaryReady L)ᶜ := by
      intro z hz
      refine ⟨hz.2, fun hmem => ?_⟩
      have h1 : (Φ z).1 ∈ B := (mem_prod.1 hmem).1
      rw [hcar] at h1
      exact hz.1 h1
    exact measure_mono_null hsub hlN
  have hY1 : (fun x => (volume : Measure KTorus)
      (Prod.mk x ⁻¹' (E ∩ binaryYesStarts P L K))) =ᵐ[fsMeasure p₀] 0 :=
    (Measure.measure_prod_null (hEm.inter hYm)).1 hY0
  have hN1 : (fun x => (volume : Measure KTorus)
      (Prod.mk x ⁻¹' (Eᶜ ∩ binaryNoStarts P L K))) =ᵐ[fsMeasure p₀] 0 :=
    (Measure.measure_prod_null (hEm.compl.inter hNm)).1 hN0
  refine (ae_restrict_iff' hK).2 ?_
  filter_upwards [hY1, hN1] with x hxY hxN hxK
  simp only [Pi.zero_apply] at hxY hxN
  have hp0 := expectation_nonneg_of_idempotent hP hPP x
  have hp1 := expectation_le_one_of_idempotent hP hPP x
  have hLp : 0 ≤ L * (1 - expectation P x) := mul_nonneg hL0.le (by linarith)
  have hLp1 : L * (1 - expectation P x) ≤ L := by nlinarith
  set S : Set (AddCircle (1 : ℝ)) := {θ | γ x θ ∈ B} with hS
  -- the two slices contain products
  have hsubY : (rep ⁻¹' Ioc (L * (1 - expectation P x)) L)
        ×ˢ (rep ⁻¹' Ioc (0 : ℝ) (1 / 32) ∩ S)
      ⊆ Prod.mk x ⁻¹' (E ∩ binaryYesStarts P L K) := by
    rintro q ⟨hq1, hq2, hq3⟩
    refine ⟨hq3, hxK, ?_⟩
    show q ∈ binaryYesSet P L x
    rw [binaryYesSet_eq hP hPP hL0 hL]
    exact ⟨⟨⟨lt_of_le_of_lt hLp hq1.1, hq1.2⟩, hq2⟩, hq1.1⟩
  have hsubN : (rep ⁻¹' Ioc (0 : ℝ) (L * (1 - expectation P x)))
        ×ˢ (rep ⁻¹' Ioc (0 : ℝ) (1 / 32) ∩ Sᶜ)
      ⊆ Prod.mk x ⁻¹' (Eᶜ ∩ binaryNoStarts P L K) := by
    rintro q ⟨hq1, hq2, hq3⟩
    refine ⟨hq3, hxK, ?_⟩
    show q ∈ binaryNoSet P L x
    rw [binaryNoSet_eq hP hPP hL0 hL]
    exact ⟨⟨⟨hq1.1, hq1.2.trans hLp1⟩, hq2⟩, hq1.2⟩
  have hvY := measure_mono_null hsubY hxY
  have hvN := measure_mono_null hsubN hxN
  rw [Measure.volume_eq_prod, Measure.prod_prod,
    volume_repPreimage hLp hLp1 (by linarith)] at hvY
  rw [Measure.volume_eq_prod, Measure.prod_prod,
    volume_repPreimage le_rfl hLp (by linarith)] at hvN
  -- the two sets of second angles cover the ready ones
  have hcover : (volume : Measure (AddCircle (1 : ℝ))) (rep ⁻¹' Ioc (0 : ℝ) (1 / 32))
      ≤ volume (rep ⁻¹' Ioc (0 : ℝ) (1 / 32) ∩ S)
        + volume (rep ⁻¹' Ioc (0 : ℝ) (1 / 32) ∩ Sᶜ) := by
    refine (measure_mono fun θ hθ => ?_).trans (measure_union_le _ _)
    by_cases h : θ ∈ S
    · exact Or.inl ⟨hθ, h⟩
    · exact Or.inr ⟨hθ, h⟩
  have hpos : (volume : Measure (AddCircle (1 : ℝ))) (rep ⁻¹' Ioc (0 : ℝ) (1 / 32)) ≠ 0 := by
    rw [volume_repPreimage le_rfl (by norm_num) (by norm_num)]
    simp
  rcases mul_eq_zero.1 hvY with h | h
  · left
    have h2 : L - L * (1 - expectation P x) ≤ 0 := ENNReal.ofReal_eq_zero.1 h
    nlinarith
  · rcases mul_eq_zero.1 hvN with h' | h'
    · right
      have h2 : L * (1 - expectation P x) - 0 ≤ 0 := ENNReal.ofReal_eq_zero.1 h'
      nlinarith
    · rw [h, h', add_zero] at hcover
      exact absurd (le_antisymm hcover bot_le) hpos

/-- **Where the outcome is never certain, no such reset exists on a set of positive volume.**
If the carriers with `⟨P⟩ = 0` and those with `⟨P⟩ = 1` have volume zero, then `K` has volume
zero. -/
theorem fresh_reset_carrier_null (hP : P.IsHermitian) (hPP : P * P = P) {L : ℝ}
    (hL0 : 0 < L) (hL : L < 1 / 4) (p₀ : CPN (N + 1)) {K : Set (CPN (N + 1))}
    (hK : MeasurableSet K) (Φ : KSigma (N + 1) ≃ᵐ KSigma (N + 1))
    (hΦ : MeasurePreserving Φ (kMuL p₀) (kMuL p₀))
    (ρY ρN : Measure (CPN (N + 1))) [IsFiniteMeasure ρY] [IsFiniteMeasure ρN]
    (hy : Measure.map Φ ((kMuL p₀).restrict (binaryYesStarts P L K))
      = ρY.prod ((volume : Measure KTorus).restrict (binaryReady L)))
    (hn : Measure.map Φ ((kMuL p₀).restrict (binaryNoStarts P L K))
      = ρN.prod ((volume : Measure KTorus).restrict (binaryReady L)))
    (γ : CPN (N + 1) → AddCircle (1 : ℝ) → CPN (N + 1))
    (hγ : Measurable (Function.uncurry γ)) (hcar : ∀ z, (Φ z).1 = γ z.1 z.2.2)
    (h0 : fsMeasure p₀ {x | expectation P x = 0} = 0)
    (h1 : fsMeasure p₀ {x | expectation P x = 1} = 0) : fsMeasure p₀ K = 0 := by
  have h := fresh_reset_reads_first_angle hP hPP hL0 hL p₀ hK Φ hΦ ρY ρN hy hn γ hγ hcar
  have h' := (ae_restrict_iff' hK).1 h
  have hsub : K ⊆ {x | ¬ (x ∈ K → expectation P x = 0 ∨ expectation P x = 1)}
      ∪ ({x | expectation P x = 0} ∪ {x | expectation P x = 1}) := fun x hx => by
    by_cases hc : expectation P x = 0 ∨ expectation P x = 1
    · exact Or.inr hc
    · exact Or.inl fun himp => hc (himp hx)
  refine measure_mono_null hsub (measure_union_null (ae_iff.1 h') (measure_union_null h0 h1))

/-- ★★ **A reset whose carrier motion does not read the pointer gives no pointer as good as
new**, except on carriers where the outcome was certain. -/
theorem no_fresh_reset_of_fst_eq (hP : P.IsHermitian) (hPP : P * P = P) {L : ℝ}
    (hL0 : 0 < L) (hL : L < 1 / 4) (p₀ : CPN (N + 1)) {K : Set (CPN (N + 1))}
    (hK : MeasurableSet K) (Φ : KSigma (N + 1) ≃ᵐ KSigma (N + 1))
    (hΦ : MeasurePreserving Φ (kMuL p₀) (kMuL p₀))
    (ρY ρN : Measure (CPN (N + 1))) [IsFiniteMeasure ρY] [IsFiniteMeasure ρN]
    (hy : Measure.map Φ ((kMuL p₀).restrict (binaryYesStarts P L K))
      = ρY.prod ((volume : Measure KTorus).restrict (binaryReady L)))
    (hn : Measure.map Φ ((kMuL p₀).restrict (binaryNoStarts P L K))
      = ρN.prod ((volume : Measure KTorus).restrict (binaryReady L)))
    (g : CPN (N + 1) → CPN (N + 1)) (hg : Measurable g) (hcar : ∀ z, (Φ z).1 = g z.1) :
    ∀ᵐ x ∂(fsMeasure p₀).restrict K, expectation P x = 0 ∨ expectation P x = 1 :=
  fresh_reset_reads_first_angle hP hPP hL0 hL p₀ hK Φ hΦ ρY ρN hy hn (fun x _ => g x)
    (hg.comp measurable_fst) hcar

section DetectorFlow

variable {f : ℝ → ℝ}

/-- ★★ **No detector flow resets the pointer to one as good as new.** Let `Φ` agree with the
flow of a detector, for any projector `Q`, any ramp `f` and any duration `t`. If `Φ` gave
pointers as good as new on the `Yes` and the `No` starts of the detector of `P` with the carrier
in `K`, almost every carrier of `K` would have `⟨P⟩ = 0` or `⟨P⟩ = 1`. -/
theorem no_fresh_reset_binaryFlow (hP : P.IsHermitian) (hPP : P * P = P) {L : ℝ}
    (hL0 : 0 < L) (hL : L < 1 / 4) (p₀ : CPN (N + 1)) {K : Set (CPN (N + 1))}
    (hK : MeasurableSet K) (Φ : KSigma (N + 1) ≃ᵐ KSigma (N + 1))
    (hΦ : MeasurePreserving Φ (kMuL p₀) (kMuL p₀))
    (ρY ρN : Measure (CPN (N + 1))) [IsFiniteMeasure ρY] [IsFiniteMeasure ρN]
    (hy : Measure.map Φ ((kMuL p₀).restrict (binaryYesStarts P L K))
      = ρY.prod ((volume : Measure KTorus).restrict (binaryReady L)))
    (hn : Measure.map Φ ((kMuL p₀).restrict (binaryNoStarts P L K))
      = ρN.prod ((volume : Measure KTorus).restrict (binaryReady L)))
    {Q : Matrix (Fin (N + 1)) (Fin (N + 1)) ℂ} (hQ : Q.IsHermitian)
    (hf : Function.Periodic f 1) (hc : ContDiff ℝ ∞ f) (t : ℝ)
    (hflow : ∀ z, Φ z = binaryFlow Q hf hc t z) :
    ∀ᵐ x ∂(fsMeasure p₀).restrict K, expectation P x = 0 ∨ expectation P x = 1 := by
  have hm : Measurable (binaryFlow Q hf hc t) :=
    ((arenaForm_isSymplectic N).continuous_hamiltonianFlow _ t).measurable
  refine fresh_reset_reads_first_angle hP hPP hL0 hL p₀ hK Φ hΦ ρY ρN hy hn
    (fun x θ => (binaryFlow Q hf hc t (x, ((0 : AddCircle (1 : ℝ)), θ))).1) ?_ ?_
  · exact measurable_fst.comp (hm.comp (measurable_fst.prodMk
      (measurable_const.prodMk measurable_snd)))
  · rintro ⟨x, q⟩
    rw [hflow, binaryFlow_apply hQ hf hc t x q,
      binaryFlow_apply hQ hf hc t x ((0 : AddCircle (1 : ℝ)), q.2)]

end DetectorFlow

end CSD.RecordLayer

end
