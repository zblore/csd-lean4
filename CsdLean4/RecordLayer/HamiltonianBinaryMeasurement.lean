/-
Copyright (c) 2026 Zayn Blore. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zayn Blore
-/
module

public import CsdLean4.LF4.ArenaCoupledFlow
public import CsdLean4.Mathlib.Geometry.Manifold.Instances.ProjectiveSpacePoissonBracket
public import CsdLean4.RecordLayer.ShearWitness
public import Mathlib.Analysis.Calculus.BumpFunction.InnerProduct
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.InverseDeriv

/-!
# RecordLayer/HamiltonianBinaryMeasurement: a smooth binary detector that reads `⟨P⟩` exactly

**TERM-SCOPE(Hamiltonian)** — this module uses the *restricted* sense of "Hamiltonian";
`specs/TERMS.md` records what is backed and what is not.

**Category:** 7-SigmaLayer (dynamical measurement). The author's programme of 2026-12-13
("Physical origin of quantum measurement"), Task 2, built at the author's instruction of the same
day. Assumption UA-24 of `specs/unified-record-spacetime-plan.md`.

On the arena `ℂℙᴺ × 𝕋²` take the coupled energy of `LF4/ArenaCoupledFlow.lean` with `A = 0` and
`B = −1 − P/2`, `P` a Hermitian projector:

  `𝓗(x, θ₁, θ₂) = (2 + p(x)) f(θ₂)`,   `p = ⟨P⟩`.

Its flow conserves `p` and `θ₂` and turns `θ₁` at the rate `(2 + p) f'(θ₂)`. With a profile whose
derivative is `1` on the ready fibres `0 < θ₂ ≤ 1/32`, a pointer ready in `0 < θ₁ ≤ L` stands at
`θ₁ + L (2 + p)` after the flow time `L`. The readout regions `No = (2L, 3L]`, `Yes = (3L, 4L]` are
fixed; the pointer is in `Yes` exactly when `θ₁ > L (1 − p)`, a fraction `p` of the ready interval.

## Main results

* `rampF`, `contDiff_rampF`, `rampF_periodic`, `deriv_rampF` — a `C^∞` profile of period `1`
  equal to the identity for `|x| < 1/16`, built from `arcsin ∘ sin` and a bump.
* ★ `expectation_binaryFlow` — `⟨P⟩` is conserved along the flow, for every start and time.
* ★ `binaryFlow_apply` — the flow in closed form.
* ★★ `volume_binaryYes` — for a carrier `x`, the Haar volume of the ready pointer pairs that end
  in `Yes` is `p(x)` times the volume of the ready pairs. `volume_binaryNo` gives `1 − p(x)`.
* `binaryFlow_mem_no_or_yes`, `binaryFlow_not_no_and_yes` — every ready pointer ends in exactly
  one of the two regions.
* ★★★ `binaryMeasurement_ramp` — the package for `rampF`, with Liouville for the flow.

## Exact scope

* **What is computed.** The fraction `p` is the Haar volume, at a fixed carrier `x`, of a set of
  pointer pairs, read through the flow map. No rate field is used.
* **What is calibrated (UA-24).** The fraction is `p` because four choices are matched: the
  coupling `B = −1 − P/2`, whose gain in `p` is `1`; the profile's slope `1` on the ready fibres;
  the flow time `L` equal to the width of the ready interval; and the readout edge at `3L`. The
  preparation is uniform on the ready rectangle. With another gain, time or density the same
  argument gives another function of `p`. The result is a property of this calibration. It is not
  a derivation of the weight `p` from the arena, and it does not discharge Posit 1.
* **What it is not.** The regions are intervals of the pointer's angle and no record persistence,
  conditional update or repeat is shown here. The carrier is not left in an eigenstate of `P`: the
  flow moves it by the unitary of `f(θ₂) B`, which commutes with `P`.
* The detector of `DiracPointerClick.lean` is a different coupling; its click law is not an
  operator's expectation (`diracPointer_clickLaw_ensemble`). Here the `Yes` fraction is `⟨P⟩`, an
  operator's expectation, so the two ensembles of that module are not told apart.

## References

`LF4/ArenaCoupledFlow.lean` (`coupledEnergy`, `hamiltonianFlow_coupledEnergy`);
`LF4/ArenaSymplectic.lean` (`arenaVolume_map_hamiltonianFlow`);
`Geometry/Manifold/Instances/ProjectiveSpacePoissonBracket.lean`
(`expectation_conserved_iff_commute`); `RecordLayer/ShearWitness.lean` (`volume_repPreimage`);
`specs/unified-record-spacetime-plan.md` (UA-24); `specs/POSITS.md` (Posit 1);
`specs/BACKLOG.md` #445; `specs/future-work.md`.
-/

@[expose] public section

noncomputable section

open Projectivization MeasureTheory Set CSD.LF4
open scoped Manifold ContDiff LinearAlgebra.Projectivization Matrix.Norms.L2Operator Topology

namespace CSD.RecordLayer

/-! ### A smooth periodic profile with slope `1` near `0` -/

/-- The bump used to cut `arcsin` off before `±1`: `1` on `[-1/2, 1/2]`, `0` outside
`(-3/4, 3/4)`. -/
def rampBump : ContDiffBump (0 : ℝ) := ⟨1 / 2, 3 / 4, by norm_num, by norm_num⟩

/-- `y ↦ χ(y) arcsin y`, smooth on the line. -/
def rampG (y : ℝ) : ℝ := rampBump y * Real.arcsin y

theorem contDiff_rampG : ContDiff ℝ ∞ rampG := by
  rw [contDiff_iff_contDiffAt]
  intro y
  by_cases hy : |y| < 1
  · have h1 : y ≠ -1 := fun h => by rw [h] at hy; norm_num at hy
    have h2 : y ≠ 1 := fun h => by rw [h] at hy; norm_num at hy
    exact rampBump.contDiff.contDiffAt.mul (Real.contDiffAt_arcsin h1 h2)
  · have hy' : (3 / 4 : ℝ) < |y| := by linarith [not_lt.mp hy]
    have hev : rampG =ᶠ[𝓝 y] fun _ => (0 : ℝ) := by
      have hopen : IsOpen {z : ℝ | (3 / 4 : ℝ) < |z|} :=
        isOpen_lt continuous_const continuous_abs
      filter_upwards [hopen.mem_nhds hy'] with z hz
      have hz0 : rampBump z = 0 :=
        rampBump.zero_of_le_dist (by rw [Real.dist_eq, sub_zero]; exact hz.le)
      rw [rampG, hz0, zero_mul]
    exact contDiffAt_const.congr_of_eventuallyEq hev

/-- **The profile**: `χ(sin 2πx) arcsin(sin 2πx) / (2π)`. -/
def rampF (x : ℝ) : ℝ := rampG (Real.sin (2 * Real.pi * x)) / (2 * Real.pi)

theorem contDiff_rampF : ContDiff ℝ ∞ rampF :=
  (contDiff_rampG.comp (Real.contDiff_sin.comp (contDiff_const.mul contDiff_id))).div_const _

theorem rampF_periodic : Function.Periodic rampF 1 := fun x => by
  unfold rampF
  rw [show 2 * Real.pi * (x + 1) = 2 * Real.pi * x + 2 * Real.pi by ring, Real.sin_add_two_pi]

/-- The profile is the identity for `|x| ≤ 1/16`. -/
theorem rampF_eq_self {x : ℝ} (hx : |x| ≤ 1 / 16) : rampF x = x := by
  have hπ := Real.pi_pos
  have hπ4 := Real.pi_le_four
  have hx' := abs_le.mp hx
  have hy : |2 * Real.pi * x| ≤ 1 / 2 := by
    rw [abs_mul, abs_of_pos (by positivity : (0 : ℝ) < 2 * Real.pi)]
    nlinarith [abs_nonneg x]
  have hy' := abs_le.mp hy
  have hsin : |Real.sin (2 * Real.pi * x)| ≤ 1 / 2 :=
    Real.abs_sin_le_abs.trans hy
  have hb : rampBump (Real.sin (2 * Real.pi * x)) = 1 :=
    rampBump.one_of_mem_closedBall (by
      rw [Metric.mem_closedBall, Real.dist_eq, sub_zero]
      exact hsin)
  have ha : Real.arcsin (Real.sin (2 * Real.pi * x)) = 2 * Real.pi * x :=
    Real.arcsin_sin (by linarith [hy'.1, Real.one_le_pi_div_two])
      (by linarith [hy'.2, Real.one_le_pi_div_two])
  rw [rampF, rampG, hb, one_mul, ha]
  field_simp

/-- The profile has slope `1` for `|x| < 1/16`. -/
theorem deriv_rampF {x : ℝ} (hx : |x| < 1 / 16) : deriv rampF x = 1 := by
  have hopen : IsOpen {z : ℝ | |z| < 1 / 16} := isOpen_lt continuous_abs continuous_const
  have hev : rampF =ᶠ[𝓝 x] id := by
    filter_upwards [hopen.mem_nhds hx] with z hz
    exact rampF_eq_self (le_of_lt hz)
  rw [hev.deriv_eq, deriv_id]

/-- On the ready fibres `0 < θ₂ ≤ 1/32` the profile's slope is `1`. -/
theorem rampF_deriv_lift {φ : AddCircle (1 : ℝ)} (hφ : rep φ ∈ Ioc (0 : ℝ) (1 / 32)) :
    rampF_periodic.deriv_periodic.lift φ = 1 := by
  rw [← coe_rep φ, Function.Periodic.lift_coe]
  exact deriv_rampF (by rw [abs_of_pos hφ.1]; linarith [hφ.2])

/-! ### Expectations of a projector -/

section Expectation

variable {N : ℕ}

/-- The real part of `⟪v, v⟫` is `‖v‖²`. -/
theorem inner_self_re_eq (v : EuclideanSpace ℂ (Fin (N + 1))) : (inner ℂ v v).re = ‖v‖ ^ 2 := by
  rw [← RCLike.re_to_complex]
  exact inner_self_eq_norm_sq v

/-- The identity has expectation `1`. -/
theorem expectation_one (p : CPN (N + 1)) :
    expectation (1 : Matrix (Fin (N + 1)) (Fin (N + 1)) ℂ) p = 1 := by
  have hne : ‖p.rep‖ ^ 2 ≠ 0 := pow_ne_zero _ (norm_ne_zero_iff.mpr (rep_nonzero p))
  unfold expectation
  rw [Matrix.toLpLin_one, LinearMap.id_apply, inner_self_re_eq]
  exact div_self hne

/-- A Hermitian idempotent has non-negative expectation. -/
theorem expectation_nonneg_of_idempotent {P : Matrix (Fin (N + 1)) (Fin (N + 1)) ℂ}
    (hP : P.IsHermitian) (hPP : P * P = P) (p : CPN (N + 1)) : 0 ≤ expectation P p := by
  have hsym := Matrix.isSymmetric_toEuclideanLin_iff.mpr hP
  unfold expectation
  refine div_nonneg ?_ (sq_nonneg _)
  have hmul : Matrix.toEuclideanLin P (Matrix.toEuclideanLin P p.rep)
      = Matrix.toEuclideanLin P p.rep := by
    conv_rhs => rw [← hPP, Matrix.toLpLin_mul_same]
    rfl
  have h : inner ℂ p.rep (Matrix.toEuclideanLin P p.rep)
      = inner ℂ (Matrix.toEuclideanLin P p.rep) (Matrix.toEuclideanLin P p.rep) := by
    rw [hsym, hmul]
  rw [h, inner_self_re_eq]
  exact sq_nonneg _

/-- A Hermitian idempotent has expectation at most `1`. -/
theorem expectation_le_one_of_idempotent {P : Matrix (Fin (N + 1)) (Fin (N + 1)) ℂ}
    (hP : P.IsHermitian) (hPP : P * P = P) (p : CPN (N + 1)) : expectation P p ≤ 1 := by
  have hQ : (1 + ((-1 : ℝ) : ℂ) • P).IsHermitian := isHermitian_add_real_smul
    Matrix.isHermitian_one hP _
  have hQQ : (1 + ((-1 : ℝ) : ℂ) • P) * (1 + ((-1 : ℝ) : ℂ) • P) = 1 + ((-1 : ℝ) : ℂ) • P := by
    simp only [Complex.ofReal_neg, Complex.ofReal_one, neg_smul, one_smul, mul_add, add_mul,
      mul_one, one_mul, mul_neg, neg_mul, hPP]
    abel
  have h := expectation_nonneg_of_idempotent hQ hQQ p
  rw [expectation_add, expectation_real_smul, expectation_one] at h
  linarith

end Expectation

/-! ### The detector's energy and flow -/

section Flow

variable {N : ℕ} {f : ℝ → ℝ} (P : Matrix (Fin (N + 1)) (Fin (N + 1)) ℂ)

/-- **The detector's coupling matrix** `−1 − P/2`. -/
def binaryB : Matrix (Fin (N + 1)) (Fin (N + 1)) ℂ :=
  ((-1 : ℝ) : ℂ) • (1 : Matrix (Fin (N + 1)) (Fin (N + 1)) ℂ) + ((-1 / 2 : ℝ) : ℂ) • P

variable {P}

theorem binaryB_isHermitian (hP : P.IsHermitian) : (binaryB P).IsHermitian :=
  (Matrix.isHermitian_one.smul (isSelfAdjoint_iff.2 (by
    rw [Complex.star_def, Complex.conj_ofReal]))).add
    (hP.smul (isSelfAdjoint_iff.2 (by rw [Complex.star_def, Complex.conj_ofReal])))

/-- The coupling's energy density is `2 + ⟨P⟩`. -/
theorem schrodingerHamiltonian_binaryB (p : CPN (N + 1)) :
    schrodingerHamiltonian (binaryB P) p = 2 + expectation P p := by
  rw [schrodingerHamiltonian, binaryB, expectation_add, expectation_real_smul,
    expectation_real_smul, expectation_one]
  ring

/-- **The detector's energy** is `(2 + ⟨P⟩) f(θ₂)`. -/
theorem coupledEnergy_binaryB (hf : Function.Periodic f 1) (x : CPN (N + 1)) (θ : KTorus) :
    coupledEnergy 0 (binaryB P) hf (x, θ) = (2 + expectation P x) * hf.lift θ.2 := by
  show schrodingerHamiltonian 0 x + schrodingerHamiltonian (binaryB P) x * hf.lift θ.2 = _
  rw [schrodingerHamiltonian_binaryB]
  have h0 : schrodingerHamiltonian (0 : Matrix (Fin (N + 1)) (Fin (N + 1)) ℂ) x = 0 := by
    simp [schrodingerHamiltonian, expectation]
  rw [h0, zero_add]

/-- `P` commutes with the state-dependent matrix `f(φ) (−1 − P/2)`. -/
theorem mul_coupledMatrix_binaryB (hf : Function.Periodic f 1) (φ : AddCircle (1 : ℝ)) :
    P * coupledMatrix 0 (binaryB P) hf φ = coupledMatrix 0 (binaryB P) hf φ * P := by
  simp only [coupledMatrix, binaryB, zero_add, mul_smul_comm, smul_mul_assoc, mul_add, add_mul,
    mul_one, one_mul]

/-- `⟨P⟩` is conserved along the detuned orbit at every angle. -/
theorem expectation_binaryOrbit (hP : P.IsHermitian) (hf : Function.Periodic f 1)
    (φ : AddCircle (1 : ℝ)) (x : CPN (N + 1)) (t : ℝ) :
    expectation P (Matrix.schrodingerUnitary (coupledMatrix_isHermitian
        Matrix.isHermitian_zero (binaryB_isHermitian hP) hf φ) t • x) = expectation P x :=
  (expectation_conserved_iff_commute hP _).2 (mul_coupledMatrix_binaryB hf φ) x t

/-- The accumulated energy density over a time `t` is `t (2 + ⟨P⟩)`. -/
theorem coupledAccum_binaryB (hP : P.IsHermitian) (hf : Function.Periodic f 1)
    (φ : AddCircle (1 : ℝ)) (x : CPN (N + 1)) (t : ℝ) :
    coupledAccum Matrix.isHermitian_zero (binaryB_isHermitian hP) hf φ x t
      = t * (2 + expectation P x) := by
  unfold coupledAccum
  simp_rw [schrodingerHamiltonian_binaryB, expectation_binaryOrbit hP hf φ x]
  rw [intervalIntegral.integral_const, smul_eq_mul, sub_zero]

/-- **The detector's flow**: the Hamiltonian flow of `(2 + ⟨P⟩) f(θ₂)` on the arena. -/
def binaryFlow (P : Matrix (Fin (N + 1)) (Fin (N + 1)) ℂ) (hf : Function.Periodic f 1)
    (hc : ContDiff ℝ ∞ f) (t : ℝ) : KSigma (N + 1) → KSigma (N + 1) :=
  (arenaForm_isSymplectic N).hamiltonianFlow (contMDiff_coupledEnergy 0 (binaryB P) hf hc) t

/-- ★ **The flow in closed form.** The carrier moves by the unitary of `f(θ₂) (−1 − P/2)`, the
pointer angle `θ₁` advances by `f'(θ₂) t (2 + ⟨P⟩)`, and `θ₂` is unchanged. -/
theorem binaryFlow_apply (hP : P.IsHermitian) (hf : Function.Periodic f 1)
    (hc : ContDiff ℝ ∞ f) (t : ℝ) (x : CPN (N + 1)) (θ : KTorus) :
    binaryFlow P hf hc t (x, θ)
      = (Matrix.schrodingerUnitary (coupledMatrix_isHermitian
            Matrix.isHermitian_zero (binaryB_isHermitian hP) hf θ.2) t • x,
          (θ.1 + ((hf.deriv_periodic.lift θ.2 * (t * (2 + expectation P x)) : ℝ) :
            AddCircle (1 : ℝ)), θ.2)) := by
  rw [binaryFlow, hamiltonianFlow_coupledEnergy Matrix.isHermitian_zero (binaryB_isHermitian hP)
    hf hc t x θ, coupledAccum_binaryB hP hf θ.2 x t]

/-- ★ **The measured expectation is conserved** along the flow, for every start and time. -/
theorem expectation_binaryFlow (hP : P.IsHermitian) (hf : Function.Periodic f 1)
    (hc : ContDiff ℝ ∞ f) (t : ℝ) (x : CPN (N + 1)) (θ : KTorus) :
    expectation P (binaryFlow P hf hc t (x, θ)).1 = expectation P x := by
  rw [binaryFlow_apply hP hf hc t x θ]
  exact expectation_binaryOrbit hP hf θ.2 x t

/-- The flow preserves the arena's Liouville volume. -/
theorem arenaVolume_map_binaryFlow (hf : Function.Periodic f 1) (hc : ContDiff ℝ ∞ f) (t : ℝ) :
    Measure.map (binaryFlow P hf hc t) (arenaVolume N) = arenaVolume N :=
  arenaVolume_map_hamiltonianFlow (contMDiff_coupledEnergy 0 (binaryB P) hf hc) t

end Flow

/-! ### The readout -/

section Readout

variable {N : ℕ} {f : ℝ → ℝ} {P : Matrix (Fin (N + 1)) (Fin (N + 1)) ℂ}

/-- **The ready pointer pairs**: `0 < θ₁ ≤ L` and `0 < θ₂ ≤ 1/32`. -/
def binaryReady (L : ℝ) : Set KTorus :=
  {q | rep q.1 ∈ Ioc (0 : ℝ) L ∧ rep q.2 ∈ Ioc (0 : ℝ) (1 / 32)}

/-- The ready pairs have Haar volume `L / 32`. -/
theorem volume_binaryReady {L : ℝ} (hL0 : 0 ≤ L) (hL : L ≤ 1) :
    volume (binaryReady L) = ENNReal.ofReal (L / 32) := by
  have h : binaryReady L = (rep ⁻¹' Ioc (0 : ℝ) L) ×ˢ (rep ⁻¹' Ioc (0 : ℝ) (1 / 32)) := rfl
  rw [h, Measure.volume_eq_prod, Measure.prod_prod, volume_repPreimage le_rfl hL0 hL,
    volume_repPreimage le_rfl (by norm_num) (by norm_num), ← ENNReal.ofReal_mul (by linarith)]
  congr 1
  ring

/-- The pointer's angle after the flow time `L`, from a ready pair: `θ₁ + L (2 + ⟨P⟩)`. -/
theorem rep_binaryFlow (hP : P.IsHermitian) (hPP : P * P = P) (hf : Function.Periodic f 1)
    (hc : ContDiff ℝ ∞ f)
    (hramp : ∀ φ : AddCircle (1 : ℝ), rep φ ∈ Ioc (0 : ℝ) (1 / 32)
      → hf.deriv_periodic.lift φ = 1)
    {L : ℝ} (hL0 : 0 < L) (hL : L < 1 / 4) (x : CPN (N + 1)) {q : KTorus}
    (hq : q ∈ binaryReady L) :
    rep (binaryFlow P hf hc L (x, q)).2.1 = rep q.1 + L * (2 + expectation P x) := by
  have h0 := expectation_nonneg_of_idempotent hP hPP x
  have h1 := expectation_le_one_of_idempotent hP hPP x
  rw [binaryFlow_apply hP hf hc L x q, hramp q.2 hq.2, one_mul]
  refine rep_add_coe ⟨?_, ?_⟩
  · nlinarith [hq.1.1, mul_nonneg hL0.le h0]
  · nlinarith [hq.1.2, mul_le_mul_of_nonneg_left h1 hL0.le]

/-- A ready pointer ends in `Yes = (3L, 4L]` exactly when `θ₁ > L (1 − ⟨P⟩)`. -/
theorem binaryFlow_mem_yes_iff (hP : P.IsHermitian) (hPP : P * P = P)
    (hf : Function.Periodic f 1) (hc : ContDiff ℝ ∞ f)
    (hramp : ∀ φ : AddCircle (1 : ℝ), rep φ ∈ Ioc (0 : ℝ) (1 / 32)
      → hf.deriv_periodic.lift φ = 1)
    {L : ℝ} (hL0 : 0 < L) (hL : L < 1 / 4) (x : CPN (N + 1)) {q : KTorus}
    (hq : q ∈ binaryReady L) :
    rep (binaryFlow P hf hc L (x, q)).2.1 ∈ Ioc (3 * L) (4 * L)
      ↔ L * (1 - expectation P x) < rep q.1 := by
  have h1 := expectation_le_one_of_idempotent hP hPP x
  rw [rep_binaryFlow hP hPP hf hc hramp hL0 hL x hq, mem_Ioc]
  constructor
  · rintro ⟨h, -⟩
    linarith
  · intro h
    exact ⟨by linarith, by nlinarith [hq.1.2, mul_le_mul_of_nonneg_left h1 hL0.le]⟩

/-- A ready pointer ends in `No = (2L, 3L]` exactly when `θ₁ ≤ L (1 − ⟨P⟩)`. -/
theorem binaryFlow_mem_no_iff (hP : P.IsHermitian) (hPP : P * P = P)
    (hf : Function.Periodic f 1) (hc : ContDiff ℝ ∞ f)
    (hramp : ∀ φ : AddCircle (1 : ℝ), rep φ ∈ Ioc (0 : ℝ) (1 / 32)
      → hf.deriv_periodic.lift φ = 1)
    {L : ℝ} (hL0 : 0 < L) (hL : L < 1 / 4) (x : CPN (N + 1)) {q : KTorus}
    (hq : q ∈ binaryReady L) :
    rep (binaryFlow P hf hc L (x, q)).2.1 ∈ Ioc (2 * L) (3 * L)
      ↔ rep q.1 ≤ L * (1 - expectation P x) := by
  have h0 := expectation_nonneg_of_idempotent hP hPP x
  rw [rep_binaryFlow hP hPP hf hc hramp hL0 hL x hq, mem_Ioc]
  constructor
  · rintro ⟨-, h⟩
    linarith
  · intro h
    exact ⟨by nlinarith [hq.1.1, mul_nonneg hL0.le h0], by linarith⟩

/-- Every ready pointer ends in `No` or in `Yes`. -/
theorem binaryFlow_mem_no_or_yes (hP : P.IsHermitian) (hPP : P * P = P)
    (hf : Function.Periodic f 1) (hc : ContDiff ℝ ∞ f)
    (hramp : ∀ φ : AddCircle (1 : ℝ), rep φ ∈ Ioc (0 : ℝ) (1 / 32)
      → hf.deriv_periodic.lift φ = 1)
    {L : ℝ} (hL0 : 0 < L) (hL : L < 1 / 4) (x : CPN (N + 1)) {q : KTorus}
    (hq : q ∈ binaryReady L) :
    rep (binaryFlow P hf hc L (x, q)).2.1 ∈ Ioc (2 * L) (3 * L)
      ∨ rep (binaryFlow P hf hc L (x, q)).2.1 ∈ Ioc (3 * L) (4 * L) := by
  rw [binaryFlow_mem_no_iff hP hPP hf hc hramp hL0 hL x hq,
    binaryFlow_mem_yes_iff hP hPP hf hc hramp hL0 hL x hq]
  exact le_or_gt _ _

/-- No pointer is in both regions. -/
theorem binaryFlow_not_no_and_yes {L : ℝ} (z : ℝ) :
    ¬ (z ∈ Ioc (2 * L) (3 * L) ∧ z ∈ Ioc (3 * L) (4 * L)) := fun h =>
  absurd h.1.2 (not_le.mpr h.2.1)

/-- ★★ **The `Yes` fraction is `⟨P⟩`.** At a carrier `x`, the Haar volume of the ready pointer
pairs that the flow carries into `Yes` in the time `L` is `⟨P⟩(x)` times the volume of the ready
pairs. -/
theorem volume_binaryYes (hP : P.IsHermitian) (hPP : P * P = P)
    (hf : Function.Periodic f 1) (hc : ContDiff ℝ ∞ f)
    (hramp : ∀ φ : AddCircle (1 : ℝ), rep φ ∈ Ioc (0 : ℝ) (1 / 32)
      → hf.deriv_periodic.lift φ = 1)
    {L : ℝ} (hL0 : 0 < L) (hL : L < 1 / 4) (x : CPN (N + 1)) :
    volume {q : KTorus | q ∈ binaryReady L
        ∧ rep (binaryFlow P hf hc L (x, q)).2.1 ∈ Ioc (3 * L) (4 * L)}
      = ENNReal.ofReal (expectation P x) * volume (binaryReady L) := by
  have h0 := expectation_nonneg_of_idempotent hP hPP x
  have h1 := expectation_le_one_of_idempotent hP hPP x
  have hset : {q : KTorus | q ∈ binaryReady L
        ∧ rep (binaryFlow P hf hc L (x, q)).2.1 ∈ Ioc (3 * L) (4 * L)}
      = (rep ⁻¹' Ioc (L * (1 - expectation P x)) L) ×ˢ (rep ⁻¹' Ioc (0 : ℝ) (1 / 32)) := by
    ext q
    constructor
    · rintro ⟨hq, hy⟩
      exact ⟨⟨(binaryFlow_mem_yes_iff hP hPP hf hc hramp hL0 hL x hq).mp hy, hq.1.2⟩, hq.2⟩
    · rintro ⟨⟨ha, hb⟩, hφ⟩
      have hq : q ∈ binaryReady L :=
        ⟨⟨lt_of_le_of_lt (mul_nonneg hL0.le (by linarith)) ha, hb⟩, hφ⟩
      exact ⟨hq, (binaryFlow_mem_yes_iff hP hPP hf hc hramp hL0 hL x hq).mpr ha⟩
  rw [hset, volume_binaryReady hL0.le (by linarith), Measure.volume_eq_prod, Measure.prod_prod,
    volume_repPreimage (mul_nonneg hL0.le (by linarith)) (by nlinarith) (by linarith),
    volume_repPreimage le_rfl (by norm_num) (by norm_num),
    ← ENNReal.ofReal_mul (by nlinarith), ← ENNReal.ofReal_mul h0]
  congr 1
  ring

/-- The `No` fraction is `1 − ⟨P⟩`. -/
theorem volume_binaryNo (hP : P.IsHermitian) (hPP : P * P = P)
    (hf : Function.Periodic f 1) (hc : ContDiff ℝ ∞ f)
    (hramp : ∀ φ : AddCircle (1 : ℝ), rep φ ∈ Ioc (0 : ℝ) (1 / 32)
      → hf.deriv_periodic.lift φ = 1)
    {L : ℝ} (hL0 : 0 < L) (hL : L < 1 / 4) (x : CPN (N + 1)) :
    volume {q : KTorus | q ∈ binaryReady L
        ∧ rep (binaryFlow P hf hc L (x, q)).2.1 ∈ Ioc (2 * L) (3 * L)}
      = ENNReal.ofReal (1 - expectation P x) * volume (binaryReady L) := by
  have h0 := expectation_nonneg_of_idempotent hP hPP x
  have h1 := expectation_le_one_of_idempotent hP hPP x
  have hset : {q : KTorus | q ∈ binaryReady L
        ∧ rep (binaryFlow P hf hc L (x, q)).2.1 ∈ Ioc (2 * L) (3 * L)}
      = (rep ⁻¹' Ioc (0 : ℝ) (L * (1 - expectation P x)))
          ×ˢ (rep ⁻¹' Ioc (0 : ℝ) (1 / 32)) := by
    ext q
    constructor
    · rintro ⟨hq, hy⟩
      exact ⟨⟨hq.1.1, (binaryFlow_mem_no_iff hP hPP hf hc hramp hL0 hL x hq).mp hy⟩, hq.2⟩
    · rintro ⟨⟨ha, hb⟩, hφ⟩
      have hq : q ∈ binaryReady L := ⟨⟨ha, hb.trans (by nlinarith)⟩, hφ⟩
      exact ⟨hq, (binaryFlow_mem_no_iff hP hPP hf hc hramp hL0 hL x hq).mpr hb⟩
  rw [hset, volume_binaryReady hL0.le (by linarith), Measure.volume_eq_prod, Measure.prod_prod,
    volume_repPreimage le_rfl (mul_nonneg hL0.le (by linarith)) (by nlinarith),
    volume_repPreimage le_rfl (by norm_num) (by norm_num),
    ← ENNReal.ofReal_mul (by nlinarith), ← ENNReal.ofReal_mul (by linarith)]
  congr 1
  ring

end Readout

/-! ### The package for the profile `rampF` -/

/-- ★★★ **A smooth binary detector on the arena, the package.** For a Hermitian projector `P`, a
width `0 < L < 1/4` and the profile `rampF`, the flow of `(2 + ⟨P⟩) rampF(θ₂)` satisfies:

* the ready pointer pairs have Haar volume `L / 32`;
* at every carrier `x`, the ready pairs carried into `Yes = (3L, 4L]` in the time `L` have volume
  `⟨P⟩(x)` times that, and those carried into `No = (2L, 3L]` have `1 − ⟨P⟩(x)` times that;
* every ready pointer ends in one of the two regions;
* `⟨P⟩` is conserved along the flow, for every start and time;
* the flow preserves the arena's Liouville volume.

The fraction is `⟨P⟩` by the calibration UA-24. Posit 1 is not discharged. -/
theorem binaryMeasurement_ramp {N : ℕ} {P : Matrix (Fin (N + 1)) (Fin (N + 1)) ℂ}
    (hP : P.IsHermitian) (hPP : P * P = P) {L : ℝ} (hL0 : 0 < L) (hL : L < 1 / 4) :
    volume (binaryReady L) = ENNReal.ofReal (L / 32)
      ∧ (∀ x : CPN (N + 1), volume {q : KTorus | q ∈ binaryReady L
            ∧ rep (binaryFlow P rampF_periodic contDiff_rampF L (x, q)).2.1
              ∈ Ioc (3 * L) (4 * L)}
          = ENNReal.ofReal (expectation P x) * volume (binaryReady L))
      ∧ (∀ x : CPN (N + 1), volume {q : KTorus | q ∈ binaryReady L
            ∧ rep (binaryFlow P rampF_periodic contDiff_rampF L (x, q)).2.1
              ∈ Ioc (2 * L) (3 * L)}
          = ENNReal.ofReal (1 - expectation P x) * volume (binaryReady L))
      ∧ (∀ (x : CPN (N + 1)) (q : KTorus), q ∈ binaryReady L →
          rep (binaryFlow P rampF_periodic contDiff_rampF L (x, q)).2.1 ∈ Ioc (2 * L) (3 * L)
          ∨ rep (binaryFlow P rampF_periodic contDiff_rampF L (x, q)).2.1
              ∈ Ioc (3 * L) (4 * L))
      ∧ (∀ (t : ℝ) (x : CPN (N + 1)) (θ : KTorus),
          expectation P (binaryFlow P rampF_periodic contDiff_rampF t (x, θ)).1
            = expectation P x)
      ∧ ∀ t : ℝ, Measure.map (binaryFlow P rampF_periodic contDiff_rampF t) (arenaVolume N)
          = arenaVolume N :=
  ⟨volume_binaryReady hL0.le (by linarith),
    fun x => volume_binaryYes hP hPP rampF_periodic contDiff_rampF
      (fun _ hφ => rampF_deriv_lift hφ) hL0 hL x,
    fun x => volume_binaryNo hP hPP rampF_periodic contDiff_rampF
      (fun _ hφ => rampF_deriv_lift hφ) hL0 hL x,
    fun x _ hq => binaryFlow_mem_no_or_yes hP hPP rampF_periodic contDiff_rampF
      (fun _ hφ => rampF_deriv_lift hφ) hL0 hL x hq,
    fun t x θ => expectation_binaryFlow hP rampF_periodic contDiff_rampF t x θ,
    fun t => arenaVolume_map_binaryFlow rampF_periodic contDiff_rampF t⟩

end CSD.RecordLayer

end
