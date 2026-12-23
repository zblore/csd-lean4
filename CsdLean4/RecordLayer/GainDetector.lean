/-
Copyright (c) 2026 Zayn Blore. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zayn Blore
-/
module

public import CsdLean4.RecordLayer.PointerCalibration
public import CsdLean4.RecordLayer.HamiltonianBinaryMeasurement
public import CsdLean4.RecordLayer.RepeatableBinaryInstance

/-!
# RecordLayer/GainDetector: the family of detectors around the calibrated one

**TERM-SCOPE(Hamiltonian)** — this module uses the *restricted* sense of "Hamiltonian";
`specs/TERMS.md` records what is backed and what is not.

**Category:** 7-SigmaLayer (dynamical measurement). The author's programme "From physical
records to emergent spacetime", RS4 (physical origin of UA-24), tasks 1, 2, 3, 4, 8 and 10.
BACKLOG #445. No new assumption.

The detector of `HamiltonianBinaryMeasurement.lean` (UA-24) is one member of a family. Here the
family is opened in every direction that UA-24 fixes:

* **the coupling**: any Hermitian `B`, energy `−2⟨B⟩ f(θ₂)`; within it the couplings
  `gainB g c P = −c/2 − (g/2) P`, with energy `(c + g ⟨P⟩) f(θ₂)`: gain `g`, background `c`;
* **the profile** `f`: any smooth function of period `1`; only its slope `s` on the ready fibres
  enters;
* **the time** `T`;
* **the ready law**: any law `lam` of the first angle on an interval, times any law `ν₂` of the
  second angle on fibres of slope `s`;
* **the readout interval** `(j, j + ℓ]`.

**The flow** (`detectorFlow_apply`): for every Hermitian `B` the first angle advances by
`f'(θ₂) T (−2⟨B⟩)` and `⟨B⟩` is conserved. So the detector reads the carrier through the one
number `⟨B⟩` (`detectorYes_congr`).

**The reduction** (`real_detectorYes_gain`): while nothing wraps round the circle and the upper
edge is not reached, the share of `Yes` at a carrier of weight `p` is
`yesWeight lam (j − s T c) (s T g) p` of `PointerCalibration.lean`. Gain, slope and time enter
only as the product `κ = s T g`; background and edge only as `τ₀ = j − s T c`.

**Which members give the weight** (`gainDetector_exact_iff`): the share is `⟨P⟩` at every
carrier exactly when the first angle is uniform on `(τ₀ − κ, τ₀]`.

**What calibration fixes** (`gainDetector_calibrated_iff`): with the first angle uniform on
`(u₀, u₀ + L]`, the three calibrations against definite and indefinite preparations hold exactly
when `τ₀ = u₀ + L` and `κ = L`.

**A pointer spread over its whole circle reads nothing** (`volume_detectorYes_haar`): with the
Haar law on the pointer torus the share of `Yes` is the length `ℓ` of the readout interval, for
every carrier, coupling, profile and time. The uniform law that the detector needs is the
volume of a ready cell, not the volume of the circle.

## Exact scope

* The hypotheses `h0`, `h1`, `h2` of the reduction say that the ready interval, displaced, stays
  inside `(0, j + ℓ]`. Outside them the pointer wraps or passes the upper edge and the share is
  another function, not computed here.
* One slope `s` on almost every ready fibre. A profile with several slopes on the ready fibres
  is a mixture of these detectors and is not classified.
* The equivalences ask for a carrier of every weight in `[0, 1]`
  (`exists_expectation_sysYes_eq` for the system with two registers).
* `B` with `⟨B⟩` not a function of `⟨P⟩` is covered by the flow and by `detectorYes_congr`
  only; that such a detector cannot read `⟨P⟩` is not stated as a theorem here.
* **The uniform ready law is not derived**, and by `volume_detectorYes_haar` it is not what
  mixing of the pointer over its circle gives. It stays an assumption about the preparation of
  the apparatus. UA-24 is reduced to it together with the calibrations; Posit 1 is not
  discharged.

## References

`RecordLayer/PointerCalibration.lean` (`yesWeight`, `yesWeight_eq_iff_intervalLaw`,
`matched_iff_calibrated`, `exists_calibrated_not_born`, `abs_yesWeight_sub_le`);
`RecordLayer/HamiltonianBinaryMeasurement.lean` (`binaryFlow`, `binaryB`, `volume_binaryYes`);
`LF4/ArenaCoupledFlow.lean` (`hamiltonianFlow_coupledEnergy`, `coupledAccum`);
`specs/unified-record-spacetime-plan.md` (UA-24); `specs/POSITS.md` (Posit 1);
`specs/BACKLOG.md` #445; `specs/future-work.md`.
-/

@[expose] public section

noncomputable section

open Projectivization MeasureTheory Set Filter CSD.LF4
open scoped Manifold ContDiff LinearAlgebra.Projectivization Matrix.Norms.L2Operator Topology
open scoped Matrix ENNReal

namespace CSD.RecordLayer

section Flow

variable {N : ℕ} {f : ℝ → ℝ} {B : Matrix (Fin (N + 1)) (Fin (N + 1)) ℂ}

/-- `B` commutes with the state-dependent matrix `f(φ) B`. -/
theorem mul_coupledMatrix_self (hf : Function.Periodic f 1) (φ : AddCircle (1 : ℝ)) :
    B * coupledMatrix 0 B hf φ = coupledMatrix 0 B hf φ * B := by
  simp only [coupledMatrix, zero_add, mul_smul_comm, smul_mul_assoc]

/-- The accumulated energy density of any coupling over a time `t` is `t (−2⟨B⟩)`: the coupling
conserves its own expectation. -/
theorem coupledAccum_self (hB : B.IsHermitian) (hf : Function.Periodic f 1)
    (φ : AddCircle (1 : ℝ)) (x : CPN (N + 1)) (t : ℝ) :
    coupledAccum Matrix.isHermitian_zero hB hf φ x t = t * schrodingerHamiltonian B x := by
  have h : ∀ s : ℝ, schrodingerHamiltonian B (Matrix.schrodingerUnitary
      (coupledMatrix_isHermitian Matrix.isHermitian_zero hB hf φ) s • x)
      = schrodingerHamiltonian B x := fun s => by
    unfold schrodingerHamiltonian
    rw [(expectation_conserved_iff_commute hB _).2 (mul_coupledMatrix_self hf φ) x s]
  unfold coupledAccum
  simp_rw [h]
  rw [intervalIntegral.integral_const, smul_eq_mul, sub_zero]

/-- **The flow of a detector with coupling `B`**: the flow of `−2⟨B⟩ f(θ₂)` on the arena. -/
def detectorFlow (B : Matrix (Fin (N + 1)) (Fin (N + 1)) ℂ) (hf : Function.Periodic f 1)
    (hc : ContDiff ℝ ∞ f) (t : ℝ) : KSigma (N + 1) → KSigma (N + 1) :=
  (arenaForm_isSymplectic N).hamiltonianFlow (contMDiff_coupledEnergy 0 B hf hc) t

/-- ★★ **The flow in closed form, for every Hermitian coupling.** The first angle advances by
`f'(θ₂) t (−2⟨B⟩)`; the second angle stays. -/
theorem detectorFlow_apply (hB : B.IsHermitian) (hf : Function.Periodic f 1)
    (hc : ContDiff ℝ ∞ f) (t : ℝ) (x : CPN (N + 1)) (θ : KTorus) :
    detectorFlow B hf hc t (x, θ)
      = (Matrix.schrodingerUnitary (coupledMatrix_isHermitian
            Matrix.isHermitian_zero hB hf θ.2) t • x,
          (θ.1 + ((hf.deriv_periodic.lift θ.2 * (t * schrodingerHamiltonian B x) : ℝ) :
            AddCircle (1 : ℝ)), θ.2)) := by
  rw [detectorFlow, hamiltonianFlow_coupledEnergy Matrix.isHermitian_zero hB hf hc t x θ,
    coupledAccum_self hB hf θ.2 x t]

theorem detectorFlow_snd_fst (hB : B.IsHermitian) (hf : Function.Periodic f 1)
    (hc : ContDiff ℝ ∞ f) (t : ℝ) (x : CPN (N + 1)) (a φ : AddCircle (1 : ℝ)) :
    (detectorFlow B hf hc t (x, (a, φ))).2.1
      = a + ((hf.deriv_periodic.lift φ * (t * schrodingerHamiltonian B x) : ℝ) :
        AddCircle (1 : ℝ)) := by
  rw [detectorFlow_apply hB hf hc t x (a, φ)]

/-- The detector of UA-24 is the member with coupling `−1 − P/2`. -/
theorem binaryFlow_eq_detectorFlow (P : Matrix (Fin (N + 1)) (Fin (N + 1)) ℂ)
    (hf : Function.Periodic f 1) (hc : ContDiff ℝ ∞ f) (t : ℝ) :
    binaryFlow P hf hc t = detectorFlow (binaryB P) hf hc t := rfl

/-- **The starts that end in the readout interval `(j, j + ℓ]`**, for the carrier `x`: the first
angle is given by a real number, the second by a point of the circle. -/
def detectorYes (B : Matrix (Fin (N + 1)) (Fin (N + 1)) ℂ) (hf : Function.Periodic f 1)
    (hc : ContDiff ℝ ∞ f) (T : ℝ) (x : CPN (N + 1)) (j ℓ : ℝ) : Set (ℝ × AddCircle (1 : ℝ)) :=
  {z | rep (detectorFlow B hf hc T (x, ((z.1 : AddCircle (1 : ℝ)), z.2))).2.1 ∈ Ioc j (j + ℓ)}

/-- ★★ **The detector reads the carrier through `⟨B⟩` alone.** Two carriers with the same
`⟨B⟩` have the same `Yes` starts. -/
theorem detectorYes_congr (hB : B.IsHermitian) (hf : Function.Periodic f 1)
    (hc : ContDiff ℝ ∞ f) (T : ℝ) {x y : CPN (N + 1)}
    (h : schrodingerHamiltonian B x = schrodingerHamiltonian B y) (j ℓ : ℝ) :
    detectorYes B hf hc T x j ℓ = detectorYes B hf hc T y j ℓ := by
  ext z
  simp only [detectorYes, mem_ofPred_eq, detectorFlow_snd_fst hB, h]

/-- ★★ **The share of `Yes` for a general ready law.** Let the first angle have the law `lam`
on `(u₀, u₀ + w]` and the second a law on fibres of slope `s`. If the displaced interval stays
inside `(0, j + ℓ]`, the `Yes` starts have the measure of the half-line above
`j − s T (−2⟨B⟩)`. -/
theorem prod_detectorYes (hB : B.IsHermitian) (hf : Function.Periodic f 1)
    (hc : ContDiff ℝ ∞ f) (lam : Measure ℝ) (ν₂ : Measure (AddCircle (1 : ℝ)))
    [SFinite ν₂] {u₀ w s T j ℓ : ℝ} (x : CPN (N + 1))
    (hlam : lam (Ioc u₀ (u₀ + w))ᶜ = 0) (hν : ν₂ {φ | hf.deriv_periodic.lift φ ≠ s} = 0)
    (h0 : 0 ≤ u₀ + s * (T * schrodingerHamiltonian B x))
    (h1 : u₀ + w + s * (T * schrodingerHamiltonian B x) ≤ j + ℓ) (h2 : j + ℓ ≤ 1) :
    (lam.prod ν₂) (detectorYes B hf hc T x j ℓ)
      = lam (Ioi (j - s * (T * schrodingerHamiltonian B x))) * ν₂ univ := by
  rw [← Measure.prod_prod]
  refine measure_congr ?_
  have hnull : (lam.prod ν₂) ((Ioc u₀ (u₀ + w))ᶜ ×ˢ (univ : Set (AddCircle (1 : ℝ)))
      ∪ (univ : Set ℝ) ×ˢ {φ | hf.deriv_periodic.lift φ ≠ s}) = 0 := by
    refine measure_union_null ?_ ?_
    · rw [Measure.prod_prod, hlam, zero_mul]
    · rw [Measure.prod_prod, hν, mul_zero]
  have hgood : ∀ᵐ z ∂(lam.prod ν₂),
      z.1 ∈ Ioc u₀ (u₀ + w) ∧ hf.deriv_periodic.lift z.2 = s := by
    rw [ae_iff]
    refine measure_mono_null (fun z hz => ?_) hnull
    by_cases hz1 : z.1 ∈ Ioc u₀ (u₀ + w)
    · exact Or.inr ⟨mem_univ _, fun hs => hz ⟨hz1, hs⟩⟩
    · exact Or.inl ⟨hz1, mem_univ _⟩
  refine Filter.eventuallyEqSet_iff.2 ?_
  filter_upwards [hgood] with z hz
  have hrep : rep (detectorFlow B hf hc T (x, ((z.1 : AddCircle (1 : ℝ)), z.2))).2.1
      = z.1 + s * (T * schrodingerHamiltonian B x) := by
    rw [detectorFlow_snd_fst hB, hz.2, ← AddCircle.coe_add]
    exact rep_coe_of_mem_Ioc ⟨by linarith [hz.1.1], by linarith [hz.1.2]⟩
  show rep (detectorFlow B hf hc T (x, ((z.1 : AddCircle (1 : ℝ)), z.2))).2.1 ∈ Ioc j (j + ℓ)
    ↔ z ∈ Ioi (j - s * (T * schrodingerHamiltonian B x)) ×ˢ (univ : Set (AddCircle (1 : ℝ)))
  rw [hrep]
  constructor
  · intro h
    exact ⟨by rw [mem_Ioi]; linarith [h.1], mem_univ _⟩
  · rintro ⟨h, -⟩
    rw [mem_Ioi] at h
    exact ⟨by linarith, by linarith [hz.1.2]⟩

/-- ★★ **A pointer spread over its whole circle reads nothing.** With the Haar law on the
pointer torus, the starts that end in the readout interval have volume `ℓ`, for every carrier,
every Hermitian coupling, every profile and every time. -/
theorem volume_detectorYes_haar (hB : B.IsHermitian) (hf : Function.Periodic f 1)
    (hc : ContDiff ℝ ∞ f) (T : ℝ) (x : CPN (N + 1)) {j ℓ : ℝ} (hj : 0 ≤ j) (hℓ : 0 ≤ ℓ)
    (hjl : j + ℓ ≤ 1) :
    (volume : Measure KTorus)
        {q | rep (detectorFlow B hf hc T (x, q)).2.1 ∈ Ioc j (j + ℓ)}
      = ENNReal.ofReal ℓ := by
  have hcont : Continuous fun q : KTorus => (detectorFlow B hf hc T (x, q)).2.1 :=
    (continuous_fst.comp continuous_snd).comp
      (((arenaForm_isSymplectic N).continuous_hamiltonianFlow
        (contMDiff_coupledEnergy 0 B hf hc) T).comp (continuous_const.prodMk continuous_id))
  have hm : MeasurableSet {q : KTorus | rep (detectorFlow B hf hc T (x, q)).2.1 ∈ Ioc j (j + ℓ)} :=
    (measurable_rep.comp hcont.measurable) measurableSet_Ioc
  rw [Measure.volume_eq_prod, Measure.prod_apply_symm hm]
  have hsec : ∀ φ : AddCircle (1 : ℝ),
      (volume : Measure (AddCircle (1 : ℝ))) ((fun a => (a, φ)) ⁻¹'
        {q : KTorus | rep (detectorFlow B hf hc T (x, q)).2.1 ∈ Ioc j (j + ℓ)})
        = ENNReal.ofReal ℓ := by
    intro φ
    have hset : (fun a : AddCircle (1 : ℝ) => (a, φ)) ⁻¹'
        {q : KTorus | rep (detectorFlow B hf hc T (x, q)).2.1 ∈ Ioc j (j + ℓ)}
        = (fun a : AddCircle (1 : ℝ) => a
            + ((hf.deriv_periodic.lift φ * (T * schrodingerHamiltonian B x) : ℝ) :
              AddCircle (1 : ℝ))) ⁻¹' (rep ⁻¹' Ioc j (j + ℓ)) := by
      ext a
      simp only [mem_preimage, mem_ofPred_eq, detectorFlow_snd_fst hB]
    rw [hset, measure_preimage_add_right, volume_repPreimage hj (by linarith) hjl]
    congr 1
    ring
  rw [lintegral_congr hsec, lintegral_const, measure_univ, mul_one]

end Flow

/-! ### Gain and background -/

section Gain

variable {N : ℕ} {f : ℝ → ℝ} {P : Matrix (Fin (N + 1)) (Fin (N + 1)) ℂ}

/-- **The coupling with gain `g` and background `c`**: `−c/2 − (g/2) P`. -/
def gainB (g c : ℝ) (P : Matrix (Fin (N + 1)) (Fin (N + 1)) ℂ) :
    Matrix (Fin (N + 1)) (Fin (N + 1)) ℂ :=
  ((-(c / 2) : ℝ) : ℂ) • (1 : Matrix (Fin (N + 1)) (Fin (N + 1)) ℂ) + ((-(g / 2) : ℝ) : ℂ) • P

theorem gainB_isHermitian (g c : ℝ) (hP : P.IsHermitian) : (gainB g c P).IsHermitian :=
  (Matrix.isHermitian_one.smul (isSelfAdjoint_iff.2 (by
    rw [Complex.star_def, Complex.conj_ofReal]))).add
    (hP.smul (isSelfAdjoint_iff.2 (by rw [Complex.star_def, Complex.conj_ofReal])))

/-- The energy density of the coupling is `c + g ⟨P⟩`. -/
theorem schrodingerHamiltonian_gainB (g c : ℝ) (x : CPN (N + 1)) :
    schrodingerHamiltonian (gainB g c P) x = c + g * expectation P x := by
  rw [schrodingerHamiltonian, gainB, expectation_add, expectation_real_smul,
    expectation_real_smul, expectation_one]
  ring

/-- The coupling of UA-24 has gain `1` and background `2`. -/
theorem binaryB_eq_gainB (P : Matrix (Fin (N + 1)) (Fin (N + 1)) ℂ) :
    binaryB P = gainB 1 2 P := by
  unfold binaryB gainB
  norm_num

/-- ★★★ **The family reduces to the pointer law.** For the coupling with gain `g` and
background `c`, a ready law `lam` of the first angle on `(u₀, u₀ + w]`, a law of the second
angle on fibres of slope `s`, the time `T` and the readout interval `(j, j + ℓ]`: while the
displaced ready interval stays inside `(0, j + ℓ]`, the share of `Yes` at the carrier `x` is
`yesWeight lam (j − s T c) (s T g) ⟨P⟩(x)`. -/
theorem real_detectorYes_gain (hP : P.IsHermitian) (hPP : P * P = P)
    (hf : Function.Periodic f 1) (hc : ContDiff ℝ ∞ f) (lam : Measure ℝ)
    (ν₂ : Measure (AddCircle (1 : ℝ))) [IsProbabilityMeasure ν₂]
    {g c u₀ w s T j ℓ : ℝ} (hlam : lam (Ioc u₀ (u₀ + w))ᶜ = 0)
    (hν : ν₂ {φ | hf.deriv_periodic.lift φ ≠ s} = 0) (hκ : 0 ≤ s * T * g)
    (h0 : 0 ≤ u₀ + s * T * c) (h1 : u₀ + w + s * T * c + s * T * g ≤ j + ℓ) (h2 : j + ℓ ≤ 1)
    (x : CPN (N + 1)) :
    (lam.prod ν₂).real (detectorYes (gainB g c P) hf hc T x j ℓ)
      = yesWeight lam (j - s * T * c) (s * T * g) (expectation P x) := by
  have hp0 := expectation_nonneg_of_idempotent hP hPP x
  have hp1 := expectation_le_one_of_idempotent hP hPP x
  have hd : s * (T * schrodingerHamiltonian (gainB g c P) x)
      = s * T * c + s * T * g * expectation P x := by
    rw [schrodingerHamiltonian_gainB]
    ring
  have hκp0 : 0 ≤ s * T * g * expectation P x := mul_nonneg hκ hp0
  have hκp1 : s * T * g * expectation P x ≤ s * T * g := mul_le_of_le_one_right hκ hp1
  rw [measureReal_def, prod_detectorYes (gainB_isHermitian g c hP) hf hc lam ν₂ x hlam hν
    (by rw [hd]; linarith) (by rw [hd]; linarith) h2, measure_univ, mul_one, hd, yesWeight,
    measureReal_def]
  congr 3
  ring

/-- ★★★ **Which members of the family give the weight.** Under the hypotheses of the reduction,
with a positive total gain `κ = s T g` and a carrier of every weight in `[0, 1]`: the share of
`Yes` is `⟨P⟩` at every carrier exactly when the first angle is uniform on the interval of
length `κ` that ends at `j − s T c`. -/
theorem gainDetector_exact_iff (hP : P.IsHermitian) (hPP : P * P = P)
    (hsurj : ∀ p ∈ Icc (0 : ℝ) 1, ∃ x : CPN (N + 1), expectation P x = p)
    (hf : Function.Periodic f 1) (hc : ContDiff ℝ ∞ f) (lam : Measure ℝ)
    (ν₂ : Measure (AddCircle (1 : ℝ))) [IsProbabilityMeasure lam] [IsProbabilityMeasure ν₂]
    {g c u₀ w s T j ℓ : ℝ} (hlam : lam (Ioc u₀ (u₀ + w))ᶜ = 0)
    (hν : ν₂ {φ | hf.deriv_periodic.lift φ ≠ s} = 0) (hκ : 0 < s * T * g)
    (h0 : 0 ≤ u₀ + s * T * c) (h1 : u₀ + w + s * T * c + s * T * g ≤ j + ℓ) (h2 : j + ℓ ≤ 1) :
    (∀ x : CPN (N + 1),
        (lam.prod ν₂).real (detectorYes (gainB g c P) hf hc T x j ℓ) = expectation P x)
      ↔ lam = intervalLaw (j - s * T * c - s * T * g) (s * T * g) := by
  rw [← yesWeight_eq_iff_intervalLaw lam hκ]
  constructor
  · intro h p hp
    obtain ⟨x, rfl⟩ := hsurj p hp
    rw [← real_detectorYes_gain hP hPP hf hc lam ν₂ hlam hν hκ.le h0 h1 h2 x]
    exact h x
  · intro h x
    rw [real_detectorYes_gain hP hPP hf hc lam ν₂ hlam hν hκ.le h0 h1 h2 x]
    exact h _ ⟨expectation_nonneg_of_idempotent hP hPP x,
      expectation_le_one_of_idempotent hP hPP x⟩

/-- The uniform law on `(u₀, u₀ + L]` gives no weight to the rest of the line. -/
theorem intervalLaw_compl (u₀ : ℝ) (L : ℝ) : intervalLaw u₀ L (Ioc u₀ (u₀ + L))ᶜ = 0 := by
  unfold intervalLaw
  rw [Measure.smul_apply, Measure.restrict_apply measurableSet_Ioc.compl, compl_inter_self,
    measure_empty, smul_zero]

/-- ★★★ **What calibration fixes, on the arena.** Let the first angle be uniform on
`(u₀, u₀ + L]`. Then: a carrier of weight `0` never says `Yes`, a carrier of weight `1` always
does, and a carrier of weight strictly between says `Yes` on a share strictly between `0` and
`1`, exactly when `j − s T c = u₀ + L` and `s T g = L`. Gain, slope, time, background and edge
are fixed by the calibrations up to these two equations. -/
theorem gainDetector_calibrated_iff (hP : P.IsHermitian) (hPP : P * P = P)
    (hsurj : ∀ p ∈ Icc (0 : ℝ) 1, ∃ x : CPN (N + 1), expectation P x = p)
    (hf : Function.Periodic f 1) (hc : ContDiff ℝ ∞ f) (ν₂ : Measure (AddCircle (1 : ℝ)))
    [IsProbabilityMeasure ν₂] {g c u₀ L s T j ℓ : ℝ} (hL : 0 < L)
    (hν : ν₂ {φ | hf.deriv_periodic.lift φ ≠ s} = 0) (hκ : 0 < s * T * g)
    (h0 : 0 ≤ u₀ + s * T * c) (h1 : u₀ + L + s * T * c + s * T * g ≤ j + ℓ) (h2 : j + ℓ ≤ 1) :
    ((∀ x : CPN (N + 1), expectation P x = 0 →
          ((intervalLaw u₀ L).prod ν₂).real (detectorYes (gainB g c P) hf hc T x j ℓ) = 0)
        ∧ (∀ x : CPN (N + 1), expectation P x = 1 →
          ((intervalLaw u₀ L).prod ν₂).real (detectorYes (gainB g c P) hf hc T x j ℓ) = 1)
        ∧ ∀ x : CPN (N + 1), expectation P x ∈ Ioo (0 : ℝ) 1 →
          0 < ((intervalLaw u₀ L).prod ν₂).real (detectorYes (gainB g c P) hf hc T x j ℓ)
            ∧ ((intervalLaw u₀ L).prod ν₂).real (detectorYes (gainB g c P) hf hc T x j ℓ) < 1)
      ↔ j - s * T * c = u₀ + L ∧ s * T * g = L := by
  have := isProbabilityMeasure_intervalLaw u₀ hL
  have hred := real_detectorYes_gain hP hPP hf hc (intervalLaw u₀ L) ν₂
    (intervalLaw_compl u₀ L) hν hκ.le h0 h1 h2
  rw [← matched_iff_calibrated u₀ hL hκ]
  constructor
  · rintro ⟨ha, hb, hm⟩
    refine ⟨?_, ?_, fun p hp => ?_⟩
    · obtain ⟨x, hx⟩ := hsurj 0 ⟨le_rfl, zero_le_one⟩
      have h := ha x hx
      rwa [hred x, hx] at h
    · obtain ⟨x, hx⟩ := hsurj 1 ⟨zero_le_one, le_rfl⟩
      have h := hb x hx
      rwa [hred x, hx] at h
    · obtain ⟨x, hx⟩ := hsurj p ⟨hp.1.le, hp.2.le⟩
      rw [← hx, ← hred x]
      exact hm x (by rw [hx]; exact hp)
  · rintro ⟨ha, hb, hm⟩
    refine ⟨fun x hx => ?_, fun x hx => ?_, fun x hx => ?_⟩
    · rw [hred x, hx]
      exact ha
    · rw [hred x, hx]
      exact hb
    · rw [hred x]
      exact hm _ hx

end Gain

/-! ### The system with two registers has a carrier of every weight -/

theorem exists_expectation_sysYes_eq :
    ∀ p ∈ Icc (0 : ℝ) 1, ∃ x : CPN (7 + 1), expectation (bitProj sysYes) x = p :=
  fun _ hp => ⟨regRay hp.1 hp.2, expectation_sysYes_regRay hp.1 hp.2⟩

end CSD.RecordLayer

end
