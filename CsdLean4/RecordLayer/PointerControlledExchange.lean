/-
Copyright (c) 2026 Zayn Blore. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zayn Blore
-/
module

public import CsdLean4.LF4.ArenaPointerCoupledFlow
public import CsdLean4.LF4.ReleasedFlow
public import CsdLean4.RecordLayer.CompositeCellLawDrift
public import CsdLean4.RecordLayer.DiracArrival
public import CsdLean4.RecordLayer.HamiltonianBinaryMeasurement
public import CsdLean4.RecordLayer.MacrostateStability

/-!
# RecordLayer/PointerControlledExchange: an exchange of the carrier switched by the pointer's record

**TERM-SCOPE(Hamiltonian)** — this module uses the *restricted* sense of "Hamiltonian";
`specs/TERMS.md` records what is backed and what is not.

**Category:** 7-SigmaLayer (dynamical measurement). The author's programme of 2026-12-13
("Physical origin of quantum measurement"), Task 4, the exchange stage. BACKLOG #445.

Let `S` be a Hermitian matrix with `S² = 1` on the carrier's space: an exchange. Its generator is
the projector `Q = (1 − S)/2`, because `exp(−iπ Q) = S`. On the arena `ℂℙᴺ × 𝕋²` take the energy
of `LF4/ArenaPointerCoupledFlow.lean` with `A = 0`, `B = Q` and a control `g` of the pointer's
angle `θ₁`:

  `𝓗(x, θ) = −2⟨Q⟩(x) g(θ₁)`.

Its flow keeps `θ₁`. Where the control is `0` and flat the flow does nothing; where it is `1` and
flat the flow at the time `π` applies `S` to the carrier and leaves the pointer pair alone.

## Main results

* ★ `exp_neg_pi_I_smul_exchangeQ` — `exp(−iπ Q) = S`.
* `exchangeFlow`, ★ `exchangeFlow_pointer` — **the record is preserved**: `θ₁` is unchanged, for
  every start and time.
* ★★ `exchangeFlow_of_open`, `exchangeFlow_of_closed` — the exchange is exact where the control is
  `1` and flat, and absent where it is `0` and flat.
* `expectation_exchange` — `⟨P⟩` after the exchange is `⟨S P S⟩` before it.
* ★★ `expectation_exchange_after_binary` — after the detector of
  `HamiltonianBinaryMeasurement.lean` and then the exchange, at a pointer where the control is
  open, `⟨P⟩` of the carrier is `⟨S P S⟩` of the carrier that entered the detector.
* ★★ `volume_binaryYes_after_exchange` — the repeat: a fresh ready pointer run through the same
  detector on that carrier ends in `Yes` on a fraction `⟨S P S⟩` of the ready pairs. If `⟨S P S⟩`
  was `1` on entry the repeat says `Yes` on all of them, and if `0` on none.
* ★ `volume_binaryCorridor_le` — the ready pointer pairs that the detector leaves within `ε` of
  the threshold `3L` have Haar volume at most `2ε / 32`.

## Exact scope

* The protocol is flows of different energies run one after another: the detector's, then the
  exchange's. It is not the flow of one time-independent energy.
* The control `g` is a hypothesis: smooth, of period `1`, with stated values and zero slope at the
  pointer in question. No control with a plateau on each side of the threshold is exhibited here,
  and nothing is proved inside the corridor.
* `S` is any Hermitian involution. The carrier is not factored into a system and registers here;
  that `⟨S P S⟩` is `0` or `1` on entry is the calibration of a register, a hypothesis where it is
  used. With one exchange only one branch is updated; the other needs a second exchange.
* The repeat uses a fresh pointer pair, uniform on the ready rectangle, on a second copy of the
  detector's arena. The two measurements are not run on one arena with two pointers.
* `volume_binaryCorridor_le` bounds a volume. That the disagreement is at most that volume needs
  the two plateaus and is not stated.

## References

`LF4/ArenaPointerCoupledFlow.lean` (`hamiltonianFlow_coupledEnergyFst`);
`RecordLayer/HamiltonianBinaryMeasurement.lean` (`binaryFlow`, `volume_binaryYes`);
`RecordLayer/DiracArrival.lean` (`exp_mulVec_of_mulVec_eq_smul`); `LF4/ReleasedFlow.lean`
(`schrodingerUnitary_val`); `RecordLayer/ContinuousRepeatability.lean` (the obstruction inside the
corridor); `specs/unified-record-spacetime-plan.md` (UA-24); `specs/BACKLOG.md` #445;
`specs/future-work.md`.
-/

@[expose] public section

noncomputable section

open Projectivization MeasureTheory Set CSD.LF4
open scoped Manifold ContDiff LinearAlgebra.Projectivization Matrix.Norms.L2Operator Topology
open scoped Matrix

namespace CSD.RecordLayer

variable {N : ℕ}

/-! ### The exchange and its generator -/

section Matrix

variable (S : Matrix (Fin (N + 1)) (Fin (N + 1)) ℂ)

/-- **The generator of the exchange** `S`: the projector `(1 − S)/2`. -/
def exchangeQ : Matrix (Fin (N + 1)) (Fin (N + 1)) ℂ :=
  (1 / 2 : ℂ) • (1 : Matrix (Fin (N + 1)) (Fin (N + 1)) ℂ) + (-1 / 2 : ℂ) • S

variable {S}

theorem exchangeQ_isHermitian (hS : S.IsHermitian) : (exchangeQ S).IsHermitian := by
  have h1 : IsSelfAdjoint (1 / 2 : ℂ) := by
    rw [isSelfAdjoint_iff, Complex.star_def,
      show (1 / 2 : ℂ) = ((1 / 2 : ℝ) : ℂ) by push_cast; ring, Complex.conj_ofReal]
  have h2 : IsSelfAdjoint (-1 / 2 : ℂ) := by
    rw [isSelfAdjoint_iff, Complex.star_def,
      show (-1 / 2 : ℂ) = ((-1 / 2 : ℝ) : ℂ) by push_cast; ring, Complex.conj_ofReal]
  exact (Matrix.isHermitian_one.smul h1).add (hS.smul h2)

/-- The exponential of a multiple of the generator, on a vector: the part fixed by `S` stays and
the part reversed by `S` takes the phase. -/
theorem exp_smul_exchangeQ_mulVec (hSS : S * S = 1) (z : ℂ) (v : Fin (N + 1) → ℂ) :
    NormedSpace.exp (z • exchangeQ S) *ᵥ v
      = (1 / 2 : ℂ) • (v + S *ᵥ v) + NormedSpace.exp z • ((1 / 2 : ℂ) • (v - S *ᵥ v)) := by
  have hS2 : S *ᵥ (S *ᵥ v) = v := by rw [Matrix.mulVec_mulVec, hSS, Matrix.one_mulVec]
  have hp : (z • exchangeQ S) *ᵥ ((1 / 2 : ℂ) • (v + S *ᵥ v))
      = (0 : ℂ) • ((1 / 2 : ℂ) • (v + S *ᵥ v)) := by
    simp only [exchangeQ, Matrix.smul_mulVec, Matrix.add_mulVec, Matrix.one_mulVec,
      Matrix.mulVec_smul, Matrix.mulVec_add, hS2]
    ext i
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    ring
  have hm : (z • exchangeQ S) *ᵥ ((1 / 2 : ℂ) • (v - S *ᵥ v))
      = z • ((1 / 2 : ℂ) • (v - S *ᵥ v)) := by
    simp only [exchangeQ, Matrix.smul_mulVec, Matrix.add_mulVec, Matrix.one_mulVec,
      Matrix.mulVec_smul, Matrix.mulVec_sub, hS2]
    ext i
    simp only [Pi.add_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
    ring
  have hv : v = (1 / 2 : ℂ) • (v + S *ᵥ v) + (1 / 2 : ℂ) • (v - S *ᵥ v) := by
    ext i
    simp only [Pi.add_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
    ring
  conv_lhs => rw [hv]
  rw [Matrix.mulVec_add, exp_mulVec_of_mulVec_eq_smul hp, exp_mulVec_of_mulVec_eq_smul hm,
    NormedSpace.exp_zero, one_smul]

/-- ★ **`exp(−iπ Q) = S`.** -/
theorem exp_neg_pi_I_smul_exchangeQ (hSS : S * S = 1) :
    NormedSpace.exp ((-(Real.pi : ℂ) * Complex.I) • exchangeQ S) = S := by
  have he : NormedSpace.exp (-(Real.pi : ℂ) * Complex.I) = -1 := by
    rw [← Complex.exp_eq_exp_ℂ, neg_mul, Complex.exp_neg, Complex.exp_pi_mul_I]
    norm_num
  ext i j
  have h := congrFun (exp_smul_exchangeQ_mulVec hSS (-(Real.pi : ℂ) * Complex.I)
    (Pi.single j 1)) i
  rw [he] at h
  simp only [Matrix.mulVec_single_one, Pi.add_apply, Pi.sub_apply, Pi.smul_apply,
    smul_eq_mul] at h
  rw [show NormedSpace.exp ((-(Real.pi : ℂ) * Complex.I) • exchangeQ S) i j
    = (NormedSpace.exp ((-(Real.pi : ℂ) * Complex.I) • exchangeQ S)).col j i from rfl, h]
  simp only [Matrix.col_apply]
  ring

/-- The exchange as an element of the unitary group. -/
def exchangeU (hS : S.IsHermitian) (hSS : S * S = 1) : Matrix.unitaryGroup (Fin (N + 1)) ℂ :=
  ⟨S, by rw [Matrix.mem_unitaryGroup_iff, Matrix.star_eq_conjTranspose, hS.eq, hSS]⟩

/-- The unitary of the generator at the time `π` is the exchange. -/
theorem schrodingerUnitary_exchangeQ_pi (hS : S.IsHermitian) (hSS : S * S = 1)
    {H : Matrix (Fin (N + 1)) (Fin (N + 1)) ℂ} (hH : H.IsHermitian) (h : H = exchangeQ S) :
    Matrix.schrodingerUnitary hH Real.pi = exchangeU hS hSS := by
  subst h
  apply Subtype.ext
  rw [schrodingerUnitary_val]
  have e : Real.pi • ((-Complex.I) • exchangeQ S)
      = (-(Real.pi : ℂ) * Complex.I) • exchangeQ S := by
    rw [← Complex.coe_smul, smul_smul]
    congr 1
    ring
  rw [e, exp_neg_pi_I_smul_exchangeQ hSS]
  rfl

/-- `⟨P⟩` after the exchange is `⟨S P S⟩` before it. -/
theorem expectation_exchange (hS : S.IsHermitian) (hSS : S * S = 1)
    (P : Matrix (Fin (N + 1)) (Fin (N + 1)) ℂ) (x : CPN (N + 1)) :
    expectation P (exchangeU hS hSS • x) = expectation (S * P * S) x := by
  have hsym := Matrix.isSymmetric_toEuclideanLin_iff.mpr hS
  have hTT : ∀ w, Matrix.toEuclideanLin S (Matrix.toEuclideanLin S w) = w := by
    intro w
    have h : Matrix.toEuclideanLin (S * S) w = w := by
      rw [hSS, Matrix.toLpLin_one, LinearMap.id_apply]
    rw [Matrix.toLpLin_mul_same] at h
    exact h
  induction x using Projectivization.ind with
  | h v hv =>
    rw [Matrix.UnitaryGroup.smul_mk_eq_mk, expectation_mk, expectation_mk]
    show (inner ℂ (Matrix.toEuclideanLin S v)
        (Matrix.toEuclideanLin P (Matrix.toEuclideanLin S v))).re
          / ‖Matrix.toEuclideanLin S v‖ ^ 2
      = (inner ℂ v (Matrix.toEuclideanLin (S * P * S) v)).re / ‖v‖ ^ 2
    have hn : ‖Matrix.toEuclideanLin S v‖ ^ 2 = ‖v‖ ^ 2 := by
      rw [← inner_self_re_eq, hsym, hTT, inner_self_re_eq]
    have hi : Matrix.toEuclideanLin (S * P * S) v
        = Matrix.toEuclideanLin S (Matrix.toEuclideanLin P (Matrix.toEuclideanLin S v)) := by
      rw [Matrix.toLpLin_mul_same, Matrix.toLpLin_mul_same]
      rfl
    rw [hn, hi, hsym]

end Matrix

/-! ### The exchange flow on the arena -/

section Flow

variable {g : ℝ → ℝ} {S : Matrix (Fin (N + 1)) (Fin (N + 1)) ℂ}

/-- **The exchange flow**: the Hamiltonian flow of `−2⟨Q⟩ g(θ₁)` on the arena. -/
def exchangeFlow (S : Matrix (Fin (N + 1)) (Fin (N + 1)) ℂ) (hg : Function.Periodic g 1)
    (hc : ContDiff ℝ ∞ g) (t : ℝ) : KSigma (N + 1) → KSigma (N + 1) :=
  (arenaForm_isSymplectic N).hamiltonianFlow (contMDiff_coupledEnergyFst 0 (exchangeQ S) hg hc) t

/-- The exchange flow in closed form. -/
theorem exchangeFlow_apply (hS : S.IsHermitian) (hg : Function.Periodic g 1)
    (hc : ContDiff ℝ ∞ g) (t : ℝ) (x : CPN (N + 1)) (θ : KTorus) :
    exchangeFlow S hg hc t (x, θ)
      = (Matrix.schrodingerUnitary (coupledMatrix_isHermitian Matrix.isHermitian_zero
            (exchangeQ_isHermitian hS) hg θ.1) t • x,
          (θ.1, θ.2 - ((hg.deriv_periodic.lift θ.1 * coupledAccum Matrix.isHermitian_zero
            (exchangeQ_isHermitian hS) hg θ.1 x t : ℝ) : AddCircle (1 : ℝ)))) :=
  hamiltonianFlow_coupledEnergyFst Matrix.isHermitian_zero (exchangeQ_isHermitian hS) hg hc t x θ

/-- ★ **The record is preserved**: the exchange flow does not move `θ₁`. -/
theorem exchangeFlow_pointer (hS : S.IsHermitian) (hg : Function.Periodic g 1)
    (hc : ContDiff ℝ ∞ g) (t : ℝ) (x : CPN (N + 1)) (θ : KTorus) :
    (exchangeFlow S hg hc t (x, θ)).2.1 = θ.1 := by
  rw [exchangeFlow_apply hS hg hc t x θ]

/-- Where the control is `0` and flat the exchange flow does nothing. -/
theorem exchangeFlow_of_closed (hS : S.IsHermitian) (hg : Function.Periodic g 1)
    (hc : ContDiff ℝ ∞ g) (t : ℝ) (x : CPN (N + 1)) {θ : KTorus} (h0 : hg.lift θ.1 = 0)
    (hd : hg.deriv_periodic.lift θ.1 = 0) :
    exchangeFlow S hg hc t (x, θ) = (x, θ) := by
  rw [exchangeFlow_apply hS hg hc t x θ,
    schrodingerUnitary_of_eq_zero _ (by simp [coupledMatrix, h0]) t, one_smul, hd, zero_mul]
  simp

/-- ★★ **Where the control is `1` and flat, the exchange is exact.** At the time `π` the carrier
is moved by `S` and the pointer pair is unchanged. -/
theorem exchangeFlow_of_open (hS : S.IsHermitian) (hSS : S * S = 1)
    (hg : Function.Periodic g 1) (hc : ContDiff ℝ ∞ g) (x : CPN (N + 1)) {θ : KTorus}
    (h1 : hg.lift θ.1 = 1) (hd : hg.deriv_periodic.lift θ.1 = 0) :
    exchangeFlow S hg hc Real.pi (x, θ) = (exchangeU hS hSS • x, θ) := by
  rw [exchangeFlow_apply hS hg hc Real.pi x θ,
    schrodingerUnitary_exchangeQ_pi hS hSS _ (by simp [coupledMatrix, h1]), hd, zero_mul]
  simp

end Flow

/-! ### After the detector: the repeat, and the corridor -/

section Protocol

variable {f g : ℝ → ℝ} {P S : Matrix (Fin (N + 1)) (Fin (N + 1)) ℂ}

/-- An observable that commutes with `P` is conserved along the detector's orbit. -/
theorem expectation_binaryOrbit_of_commute {M : Matrix (Fin (N + 1)) (Fin (N + 1)) ℂ}
    (hM : M.IsHermitian) (hMP : M * P = P * M) (hP : P.IsHermitian)
    (hf : Function.Periodic f 1) (φ : AddCircle (1 : ℝ)) (x : CPN (N + 1)) (t : ℝ) :
    expectation M (Matrix.schrodingerUnitary (coupledMatrix_isHermitian
        Matrix.isHermitian_zero (binaryB_isHermitian hP) hf φ) t • x) = expectation M x := by
  refine (expectation_conserved_iff_commute hM _).2 ?_ x t
  simp only [coupledMatrix, binaryB, zero_add, mul_smul_comm, smul_mul_assoc, mul_add, add_mul,
    mul_one, one_mul, hMP]

/-- `S P S` is Hermitian. -/
theorem isHermitian_exchange_conj (hS : S.IsHermitian) (hP : P.IsHermitian) :
    (S * P * S).IsHermitian := by
  rw [Matrix.IsHermitian, Matrix.conjTranspose_mul, Matrix.conjTranspose_mul, hS.eq, hP.eq,
    mul_assoc]

/-- ★★ **The carrier after the detector and the exchange.** For a pointer at which the control is
open after the detector's flow, `⟨P⟩` of the final carrier is `⟨S P S⟩` of the carrier that
entered, provided `S P S` commutes with `P`. -/
theorem expectation_exchange_after_binary (hP : P.IsHermitian) (hS : S.IsHermitian)
    (hSS : S * S = 1) (hcomm : S * P * S * P = P * (S * P * S))
    (hf : Function.Periodic f 1) (hcf : ContDiff ℝ ∞ f)
    (hg : Function.Periodic g 1) (hcg : ContDiff ℝ ∞ g) (L : ℝ) (x : CPN (N + 1)) (q : KTorus)
    (h1 : hg.lift (binaryFlow P hf hcf L (x, q)).2.1 = 1)
    (hd : hg.deriv_periodic.lift (binaryFlow P hf hcf L (x, q)).2.1 = 0) :
    expectation P (exchangeFlow S hg hcg Real.pi (binaryFlow P hf hcf L (x, q))).1
      = expectation (S * P * S) x := by
  have hy : binaryFlow P hf hcf L (x, q)
      = ((binaryFlow P hf hcf L (x, q)).1, (binaryFlow P hf hcf L (x, q)).2) := rfl
  rw [hy, exchangeFlow_of_open hS hSS hg hcg _ h1 hd, expectation_exchange hS hSS,
    binaryFlow_apply hP hf hcf L x q]
  exact expectation_binaryOrbit_of_commute (isHermitian_exchange_conj hS hP) hcomm hP hf q.2 x L

/-- The pointer's record after the detector and the exchange is the detector's. -/
theorem pointer_exchange_after_binary (hS : S.IsHermitian)
    (hf : Function.Periodic f 1) (hcf : ContDiff ℝ ∞ f)
    (hg : Function.Periodic g 1) (hcg : ContDiff ℝ ∞ g) (L t : ℝ) (x : CPN (N + 1))
    (q : KTorus) :
    (exchangeFlow S hg hcg t (binaryFlow P hf hcf L (x, q))).2.1
      = (binaryFlow P hf hcf L (x, q)).2.1 :=
  exchangeFlow_pointer hS hg hcg t _ _

/-- ★★ **The repeat.** Run a fresh ready pointer through the same detector on the carrier that
the detector and the exchange left. The fraction of the fresh ready pairs that end in `Yes` is
`⟨S P S⟩` of the carrier that entered the first detector. -/
theorem volume_binaryYes_after_exchange (hP : P.IsHermitian) (hPP : P * P = P)
    (hS : S.IsHermitian) (hSS : S * S = 1) (hcomm : S * P * S * P = P * (S * P * S))
    (hf : Function.Periodic f 1) (hcf : ContDiff ℝ ∞ f)
    (hramp : ∀ φ : AddCircle (1 : ℝ), rep φ ∈ Ioc (0 : ℝ) (1 / 32)
      → hf.deriv_periodic.lift φ = 1)
    (hg : Function.Periodic g 1) (hcg : ContDiff ℝ ∞ g) {L : ℝ} (hL0 : 0 < L) (hL : L < 1 / 4)
    (x : CPN (N + 1)) (q : KTorus)
    (h1 : hg.lift (binaryFlow P hf hcf L (x, q)).2.1 = 1)
    (hd : hg.deriv_periodic.lift (binaryFlow P hf hcf L (x, q)).2.1 = 0) :
    volume {q' : KTorus | q' ∈ binaryReady L
        ∧ rep (binaryFlow P hf hcf L
            ((exchangeFlow S hg hcg Real.pi (binaryFlow P hf hcf L (x, q))).1, q')).2.1
          ∈ Ioc (3 * L) (4 * L)}
      = ENNReal.ofReal (expectation (S * P * S) x) * volume (binaryReady L) := by
  rw [volume_binaryYes hP hPP hf hcf hramp hL0 hL,
    expectation_exchange_after_binary hP hS hSS hcomm hf hcf hg hcg L x q h1 hd]

/-- ★ **The corridor.** The ready pointer pairs that the detector leaves within `ε` of the
threshold `3L` have Haar volume at most `2ε / 32`. -/
theorem volume_binaryCorridor_le (hP : P.IsHermitian) (hPP : P * P = P)
    (hf : Function.Periodic f 1) (hcf : ContDiff ℝ ∞ f)
    (hramp : ∀ φ : AddCircle (1 : ℝ), rep φ ∈ Ioc (0 : ℝ) (1 / 32)
      → hf.deriv_periodic.lift φ = 1)
    {L : ℝ} (hL0 : 0 < L) (hL : L < 1 / 4) (x : CPN (N + 1)) (ε : ℝ) :
    volume {q : KTorus | q ∈ binaryReady L
        ∧ rep (binaryFlow P hf hcf L (x, q)).2.1 ∈ Ioc (3 * L - ε) (3 * L + ε)}
      ≤ ENNReal.ofReal (2 * ε) * ENNReal.ofReal (1 / 32) := by
  have hsub : {q : KTorus | q ∈ binaryReady L
        ∧ rep (binaryFlow P hf hcf L (x, q)).2.1 ∈ Ioc (3 * L - ε) (3 * L + ε)}
      ⊆ (rep ⁻¹' Ioc (L * (1 - expectation P x) - ε) (L * (1 - expectation P x) + ε))
          ×ˢ (rep ⁻¹' Ioc (0 : ℝ) (1 / 32)) := by
    rintro q ⟨hq, hc⟩
    rw [rep_binaryFlow hP hPP hf hcf hramp hL0 hL x hq] at hc
    exact ⟨⟨by linarith [hc.1], by linarith [hc.2]⟩, hq.2⟩
  refine (measure_mono hsub).trans ?_
  rw [Measure.volume_eq_prod, Measure.prod_prod,
    volume_repPreimage le_rfl (by norm_num) (by norm_num), sub_zero]
  refine mul_le_mul_left ((volume_rep_preimage_Ioc_le _ _).trans (le_of_eq ?_)) _
  congr 1
  ring

end Protocol

end CSD.RecordLayer

end
