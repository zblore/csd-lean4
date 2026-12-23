/-
Copyright (c) 2026 Zayn Blore. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zayn Blore
-/
module

public import CsdLean4.RecordLayer.RecordReuseHamiltonian
public import CsdLean4.RecordLayer.ClockedChain

/-!
# RecordLayer/ReuseEnergies: three fixed energies that run the reused pointer

**TERM-SCOPE(Hamiltonian)** — this module uses the *restricted* sense of "Hamiltonian";
`specs/TERMS.md` records what is backed and what is not.

**Category:** 7-SigmaLayer (dynamical measurement). The author's programme "From physical
records to emergent spacetime", RS3 (autonomous record formation and apparatus reuse), task 2.
BACKLOG #445. No new assumption.

`ReusedPointer.lean` uses the same pointer for every run with no reset. Its run is chosen from
the earlier records in three places: the projector of the detector, the two exchanges, and the
turn of the exchange controls. `RecordReuseHamiltonian.lean` shows that each of the three can be
read from what the arena holds. This module builds the energies and proves that their flows are
the run.

**The three energies.** `L = 1/M`, and `a₀` is the turn of the first run.

1. The detector with the projector on the indices with two digits `1`,
   `(2 + ⟨weightTwo⟩) f(θ₂)`.
2. `reuseEnergy (lowInd δ) M a₀ κ 1`: the sum over the three factors `c` of
   `χ₀(⟨c holds 1⟩) · (−2⟨Q_c⟩)`, times a gate. `Q_c` generates the exchange of the two factors
   other than `c`. `χ₀` is `1` below `δ/2` and `0` above `δ`, so the sum is the generator named
   by the register of `0`. The gate is `1` where `reuseGap > κ` and `0` where `reuseGap ≤ 0`, with
   `reuseGap = cos(2πM(θ₁ − a₀) − πw) − cos(πw)` and `w = ⟨weightTwo⟩`.
3. `reuseEnergy (highInd δ) M a₀ κ (−1)`: the same with `χ₁`, which is `1` above `1 − δ/2` and
   `0` below `1 − δ`, and the gate of `−reuseGap`.

None of them mentions the roles or the turn.

**The run.** `autoRun M a₀ ε δ` is the detector for the time `1/M`, then the flow of the second
energy for the time `π`, then the flow of the third for the time `π`, with
`κ = sin²(π M ε)`.

**The equality** (`autoRun_eq_reusedProtocol`). The state is calibrated with weights `p, 1, 0`
and `δ < p < 1 − δ`. The turn is `a₀ + j L` for a whole number `j`. The pointer is in the branch
set of an outcome at that turn, and read from the turn its first angle is in `[ε, L − ε]`. Then
`autoRun` is the run of `ReusedPointer.lean` for the roles and the turn of the state. So the
same three energies do every run of a history (`autoRun_iterate`), where `autoHistory` is a
realised history of `ReusedPointer.lean` with the second margin at every run.

## Main results

* `exp_smul_one_add_smul_mulVec`, `binaryUnitary_smul_congr`, ★★ `binaryFlow_congr_of_mulVec`,
  ★★ `binaryFlow_weightTwo_eq`.
* `lowInd`, `highInd`, `roleSum`, `reuseGap`, `reuseGate`, `reuseEnergy`,
  `contMDiff_reuseEnergy`, `reuseFlow`.
* ★★ `reuseFlow_of_closed`, ★★★ `reuseFlow_of_open`, ★★ `reuseFlow_low_of_open`,
  ★★ `reuseFlow_high_of_open`.
* `sq_sin_lt_gap_yes`, `sq_sin_lt_gap_no`, `reuseGap_eq`.
* `reusedProtocol_yes_apply`, `reusedProtocol_no_apply`.
* `gapCut`, `autoRun`, ★★★ `autoRun_eq_reusedProtocol`, `autoHistory`, `reusedState`,
  ★★★ `autoRun_iterate`.
* `autoAngles`, `autoHistory_one_iff`, ★★ `volume_autoHistory_one`.

## Exact scope

* **A second margin is needed, and it is necessary for any such gate.** The gate is a smooth
  function with period `L` in the first angle that is `1` on the pointers of `Yes` and `0` on
  those of `No`, so it changes twice in every cell. One change is in the corridor of
  `ReusedPointer.lean`. The other is where the pointer, read from the turn before the detector,
  is at the ends `0` and `L` of the ready cell. So the equality is proved for first angles in
  `[ε, L − ε]`, not in `(0, L]`.
* **The weight must be away from `0` and `1`**: `δ < p < 1 − δ`, with `δ` fixed in the
  energies. The indicators `χ₀`, `χ₁` tell the registers from the measured factor by their
  weights.
* **Calibrated carriers only**, as in `ReusedPointer.lean`. By `FirstLink.lean` they are a set
  of carriers of volume `0`. For other carriers the three flows are defined and nothing is
  proved about them here.
* **Times `≥ 0`**, from the locality of flows (`HamiltonianFlowLocality.lean`).
* **The volume of the pointers is computed for one run only** (`volume_autoHistory_one`):
  `(L p − 2ε)/32` for `Yes` and `(L (1 − p) − 2ε)/32` for `No`. For `n` runs the volume of the
  pointers that satisfy `autoHistory` is not computed.
* The detector's calibration (UA-24) is assumed. The weight is not derived.
* Three qubits, `N = 7`; `L = 1/M` with `M > 8` a whole number.

## References

`RecordLayer/RecordReuseHamiltonian.lean` (`weightTwo`, `weightTwo_mulVec_rep`, `otherSwap`,
`factorSwap_yes_eq`, `factorSwap_no_eq`); `RecordLayer/ReusedPointer.lean` (`reusedProtocol`,
`reusedStep`, `reusedPointer`, `reusedFinal`, `reusedProtocol_eq`);
`Mathlib/Geometry/Manifold/HamiltonianFlowLocality.lean`
(`IsSymplectic.hamiltonianFlow_eq_of_eqOn_isOpen`); `LF4/ArenaSymplectic.lean`
(`hamiltonianFlow_sectorEnergy_schrodinger`); `RecordLayer/PointerControlledExchange.lean`
(`exchangeQ`, `schrodingerUnitary_exchangeQ_pi`, `exchangeFlow_of_open`);
`RecordLayer/RecordControlledChain.lean` (the same method for the chain with a new torus for
every run); `RecordLayer/ReuseOnOneClock.lean` (the run as one lap of one energy);
`specs/unified-record-spacetime-plan.md` (UA-24); `specs/BACKLOG.md` #445;
`specs/future-work.md`.
-/

@[expose] public section

noncomputable section

open Projectivization MeasureTheory Set Filter CSD.LF4 Matrix.UnitaryGroup DifferentialForm
open scoped Manifold ContDiff LinearAlgebra.Projectivization Matrix.Norms.L2Operator Topology
open scoped Matrix ENNReal

namespace CSD.RecordLayer

/-! ### The detector does not need the roles -/

section Detector

variable {N : ℕ}

/-- The exponential of `a + b P`, `P` idempotent, on a vector. -/
theorem exp_smul_one_add_smul_mulVec {P : Matrix (Fin (N + 1)) (Fin (N + 1)) ℂ}
    (hPP : P * P = P) (a b : ℂ) (v : Fin (N + 1) → ℂ) :
    NormedSpace.exp (a • (1 : Matrix (Fin (N + 1)) (Fin (N + 1)) ℂ) + b • P) *ᵥ v
      = NormedSpace.exp a • (v - P *ᵥ v) + NormedSpace.exp (a + b) • (P *ᵥ v) := by
  have hP2 : P *ᵥ (P *ᵥ v) = P *ᵥ v := by rw [Matrix.mulVec_mulVec, hPP]
  have h0 : (a • (1 : Matrix (Fin (N + 1)) (Fin (N + 1)) ℂ) + b • P) *ᵥ (v - P *ᵥ v)
      = a • (v - P *ᵥ v) := by
    simp only [Matrix.smul_mulVec, Matrix.add_mulVec, Matrix.one_mulVec, Matrix.mulVec_sub, hP2]
    ext i
    simp only [Pi.add_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
    ring
  have h1 : (a • (1 : Matrix (Fin (N + 1)) (Fin (N + 1)) ℂ) + b • P) *ᵥ (P *ᵥ v)
      = (a + b) • (P *ᵥ v) := by
    simp only [Matrix.smul_mulVec, Matrix.add_mulVec, Matrix.one_mulVec, hP2]
    ext i
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    ring
  have hv : v = (v - P *ᵥ v) + P *ᵥ v := (sub_add_cancel _ _).symm
  conv_lhs => rw [hv]
  rw [Matrix.mulVec_add, exp_mulVec_of_mulVec_eq_smul h0, exp_mulVec_of_mulVec_eq_smul h1]

/-- The generator of the detector's unitary is `a + b P` with `a`, `b` free of `P`. -/
theorem binaryGen_eq (P : Matrix (Fin (N + 1)) (Fin (N + 1)) ℂ) {f : ℝ → ℝ}
    (hf : Function.Periodic f 1) (φ : AddCircle (1 : ℝ)) (t : ℝ) :
    t • ((-Complex.I) • coupledMatrix 0 (binaryB P) hf φ)
      = ((t : ℂ) * Complex.I * ((hf.lift φ : ℝ) : ℂ))
          • (1 : Matrix (Fin (N + 1)) (Fin (N + 1)) ℂ)
        + ((t : ℂ) * Complex.I * ((hf.lift φ : ℝ) : ℂ) / 2) • P := by
  ext i j
  simp only [coupledMatrix, binaryB, zero_add, Matrix.smul_apply, Matrix.add_apply,
    Complex.real_smul, smul_eq_mul, Complex.ofReal_neg, Complex.ofReal_one, Complex.ofReal_div,
    Complex.ofReal_ofNat]
  ring

/-- Two idempotents that act alike on the carrier's vector give the same detector unitary on
the carrier. -/
theorem binaryUnitary_smul_congr {P P' : Matrix (Fin (N + 1)) (Fin (N + 1)) ℂ}
    (hP : P.IsHermitian) (hP' : P'.IsHermitian) (hPP : P * P = P) (hPP' : P' * P' = P')
    {f : ℝ → ℝ} (hf : Function.Periodic f 1) (φ : AddCircle (1 : ℝ)) (t : ℝ)
    (x : CPN (N + 1)) (h : P *ᵥ WithLp.ofLp x.rep = P' *ᵥ WithLp.ofLp x.rep) :
    Matrix.schrodingerUnitary (coupledMatrix_isHermitian Matrix.isHermitian_zero
        (binaryB_isHermitian hP) hf φ) t • x
      = Matrix.schrodingerUnitary (coupledMatrix_isHermitian Matrix.isHermitian_zero
        (binaryB_isHermitian hP') hf φ) t • x := by
  have hvec : Matrix.toEuclideanLin (Matrix.schrodingerUnitary (coupledMatrix_isHermitian
        Matrix.isHermitian_zero (binaryB_isHermitian hP) hf φ) t).val x.rep
      = Matrix.toEuclideanLin (Matrix.schrodingerUnitary (coupledMatrix_isHermitian
        Matrix.isHermitian_zero (binaryB_isHermitian hP') hf φ) t).val x.rep := by
    rw [Matrix.toLpLin_apply, Matrix.toLpLin_apply, schrodingerUnitary_val,
      schrodingerUnitary_val, binaryGen_eq, binaryGen_eq, exp_smul_one_add_smul_mulVec hPP,
      exp_smul_one_add_smul_mulVec hPP', h]
  conv_lhs => rw [← x.mk_rep]
  conv_rhs => rw [← x.mk_rep]
  rw [smul_mk_eq_mk, smul_mk_eq_mk]
  exact (Projectivization.mk_eq_mk_iff' ℂ _ _ _ _).2 ⟨1, by rw [one_smul, hvec]⟩

/-- ★★ **Two detectors whose projectors act alike on the carrier's vector have the same
flow from that carrier.** -/
theorem binaryFlow_congr_of_mulVec {P P' : Matrix (Fin (N + 1)) (Fin (N + 1)) ℂ}
    (hP : P.IsHermitian) (hP' : P'.IsHermitian) (hPP : P * P = P) (hPP' : P' * P' = P')
    {f : ℝ → ℝ} (hf : Function.Periodic f 1) (hc : ContDiff ℝ ∞ f) (t : ℝ) (x : CPN (N + 1))
    (θ : KTorus) (h : P *ᵥ WithLp.ofLp x.rep = P' *ᵥ WithLp.ofLp x.rep)
    (he : expectation P x = expectation P' x) :
    binaryFlow P hf hc t (x, θ) = binaryFlow P' hf hc t (x, θ) := by
  rw [binaryFlow_apply hP hf hc t x θ, binaryFlow_apply hP' hf hc t x θ,
    binaryUnitary_smul_congr hP hP' hPP hPP' hf θ.2 t x h, he]

/-- ★★ **The detector of two digits `1` is the detector of the measured factor**, from a
carrier that holds `1` on the factor `b` and `0` on the factor `c`. -/
theorem binaryFlow_weightTwo_eq {a b c : Fin 3} (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c)
    {x : CPN (7 + 1)} (hb : expectation (bitProj (factorYes b)) x = 1)
    (hc : expectation (bitProj (factorYes c)) x = 0) {f : ℝ → ℝ} (hf : Function.Periodic f 1)
    (hcf : ContDiff ℝ ∞ f) (t : ℝ) (θ : KTorus) :
    binaryFlow (bitProj weightTwo) hf hcf t (x, θ)
      = binaryFlow (bitProj (factorYes a)) hf hcf t (x, θ) :=
  binaryFlow_congr_of_mulVec (bitProj_isHermitian _) (bitProj_isHermitian _)
    (bitProj_mul_self _) (bitProj_mul_self _) hf hcf t x θ
    (weightTwo_mulVec_rep hab hac hbc hb hc) (expectation_weightTwo hab hac hbc hb hc)

end Detector

/-! ### The readings of the carrier -/

/-- An indicator of a weight near `0`: `1` up to `δ/2`, `0` from `δ` on. -/
def lowInd (δ e : ℝ) : ℝ := Real.smoothTransition ((δ - e) / (δ / 2))

/-- An indicator of a weight near `1`: `1` from `1 − δ/2` on, `0` up to `1 − δ`. -/
def highInd (δ e : ℝ) : ℝ := lowInd δ (1 - e)

theorem contDiff_lowInd (δ : ℝ) : ContDiff ℝ ∞ (lowInd δ) :=
  Real.smoothTransition.contDiff.comp ((contDiff_const.sub contDiff_id).div_const _)

theorem contDiff_highInd (δ : ℝ) : ContDiff ℝ ∞ (highInd δ) :=
  (contDiff_lowInd δ).comp (contDiff_const.sub contDiff_id)

theorem lowInd_mem (δ e : ℝ) : lowInd δ e ∈ Icc (0 : ℝ) 1 :=
  ⟨Real.smoothTransition.nonneg _, Real.smoothTransition.le_one _⟩

theorem highInd_mem (δ e : ℝ) : highInd δ e ∈ Icc (0 : ℝ) 1 := lowInd_mem δ _

theorem lowInd_eq_one {δ e : ℝ} (hδ : 0 < δ) (he : e ≤ δ / 2) : lowInd δ e = 1 :=
  Real.smoothTransition.one_of_one_le ((one_le_div (by linarith)).2 (by linarith))

theorem lowInd_eq_zero {δ e : ℝ} (hδ : 0 < δ) (he : δ ≤ e) : lowInd δ e = 0 :=
  Real.smoothTransition.zero_of_nonpos (div_nonpos_of_nonpos_of_nonneg (by linarith)
    (by linarith))

theorem highInd_eq_one {δ e : ℝ} (hδ : 0 < δ) (he : 1 - δ / 2 ≤ e) : highInd δ e = 1 :=
  lowInd_eq_one hδ (by linarith)

theorem highInd_eq_zero {δ e : ℝ} (hδ : 0 < δ) (he : e ≤ 1 - δ) : highInd δ e = 0 :=
  lowInd_eq_zero hδ (by linarith)

theorem otherSwap_otherSwap :
    ∀ (c : Fin 3) (i : Fin (7 + 1)), otherSwap c (otherSwap c i) = i := by decide

theorem otherSwap_mem_weightTwo :
    ∀ (c : Fin 3) (i : Fin (7 + 1)), otherSwap c i ∈ weightTwo ↔ i ∈ weightTwo := by decide

theorem otherSwap_mem_factorYes_self :
    ∀ (c : Fin 3) (i : Fin (7 + 1)), otherSwap c i ∈ factorYes c ↔ i ∈ factorYes c := by
  decide

theorem otherSwap_mem_factorYes : ∀ a b c : Fin 3, a ≠ b → a ≠ c → b ≠ c →
    ∀ i : Fin (7 + 1), otherSwap c i ∈ factorYes a ↔ i ∈ factorYes b := by decide

theorem fin3_eq_or_eq_of_ne : ∀ a b c c' : Fin 3, a ≠ b → a ≠ c → b ≠ c → c' ≠ c →
    c' = a ∨ c' = b := by decide

/-- The matrix of the exchange of the two factors other than `c`. -/
def otherMat (c : Fin 3) : Matrix (Fin (7 + 1)) (Fin (7 + 1)) ℂ := (otherSwap c).permMatrix ℂ

theorem otherMat_isHermitian (c : Fin 3) : (otherMat c).IsHermitian :=
  permMatrix_isHermitian (otherSwap_otherSwap c)

theorem otherMat_mul_self (c : Fin 3) : otherMat c * otherMat c = 1 :=
  permMatrix_mul_self (otherSwap_otherSwap c)

/-- A matrix that an involution `S` conjugates to itself commutes with the generator of `S`. -/
theorem mul_exchangeQ_comm_of_conj {N : ℕ} {A S : Matrix (Fin (N + 1)) (Fin (N + 1)) ℂ}
    (hSS : S * S = 1) (h : S * A * S = A) : A * exchangeQ S = exchangeQ S * A := by
  have hc : A * S = S * A := by
    calc A * S = S * A * S * S := by rw [h]
      _ = S * A * (S * S) := by simp only [Matrix.mul_assoc]
      _ = S * A := by rw [hSS, Matrix.mul_one]
  unfold exchangeQ
  rw [mul_add, add_mul, mul_smul_comm, smul_mul_assoc, mul_smul_comm, smul_mul_assoc, mul_one,
    one_mul, hc]

/-- The weights along the orbit of the exchange of the two factors other than `c`: the weight
of two digits `1` and the weight of `c` are constant, and so is the sum of the other two. -/
theorem expectation_otherOrbit {a b c : Fin 3} (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c)
    (x : CPN (7 + 1)) (u : ℝ) :
    expectation (bitProj weightTwo)
        (Matrix.schrodingerUnitary (exchangeQ_isHermitian (otherMat_isHermitian c)) u • x)
      = expectation (bitProj weightTwo) x
    ∧ expectation (bitProj (factorYes c))
        (Matrix.schrodingerUnitary (exchangeQ_isHermitian (otherMat_isHermitian c)) u • x)
      = expectation (bitProj (factorYes c)) x
    ∧ expectation (bitProj (factorYes a))
          (Matrix.schrodingerUnitary (exchangeQ_isHermitian (otherMat_isHermitian c)) u • x)
        + expectation (bitProj (factorYes b))
          (Matrix.schrodingerUnitary (exchangeQ_isHermitian (otherMat_isHermitian c)) u • x)
      = expectation (bitProj (factorYes a)) x + expectation (bitProj (factorYes b)) x := by
  have hσ := otherSwap_otherSwap c
  have hQ := exchangeQ_isHermitian (otherMat_isHermitian c)
  refine ⟨?_, ?_, ?_⟩
  · exact (expectation_conserved_iff_commute (bitProj_isHermitian _) hQ).2
      (mul_exchangeQ_comm_of_conj (otherMat_mul_self c)
        (permMatrix_mul_bitProj_mul hσ (otherSwap_mem_weightTwo c))) x u
  · exact (expectation_conserved_iff_commute (bitProj_isHermitian _) hQ).2
      (mul_exchangeQ_comm_of_conj (otherMat_mul_self c)
        (permMatrix_mul_bitProj_mul hσ (otherSwap_mem_factorYes_self c))) x u
  · have h1 : otherMat c * bitProj (factorYes a) * otherMat c = bitProj (factorYes b) :=
      permMatrix_mul_bitProj_mul hσ (otherSwap_mem_factorYes a b c hab hac hbc)
    have h2 : otherMat c * bitProj (factorYes b) * otherMat c = bitProj (factorYes a) :=
      permMatrix_mul_bitProj_mul hσ (otherSwap_mem_factorYes b a c hab.symm hbc hac)
    have hsum : otherMat c * (bitProj (factorYes a) + bitProj (factorYes b)) * otherMat c
        = bitProj (factorYes a) + bitProj (factorYes b) := by
      rw [mul_add, add_mul, h1, h2]
      exact add_comm _ _
    have h := (expectation_conserved_iff_commute
      ((bitProj_isHermitian (factorYes a)).add (bitProj_isHermitian (factorYes b))) hQ).2
      (mul_exchangeQ_comm_of_conj (otherMat_mul_self c) hsum) x u
    rwa [expectation_add, expectation_add] at h

/-! ### The two exchange energies -/

/-- **The generator named by the carrier**: the sum over the factors `c` of the indicator `χ`
of the weight of `c` times the energy of the exchange of the two other factors. -/
def roleSum (χ : ℝ → ℝ) (x : CPN (7 + 1)) : ℝ :=
  ∑ c : Fin 3, χ (expectation (bitProj (factorYes c)) x)
    * schrodingerHamiltonian (exchangeQ (otherMat c)) x

theorem contMDiff_roleSum {χ : ℝ → ℝ} (hχ : ContDiff ℝ ∞ χ) :
    ContMDiff 𝓘(ℝ, Fin 7 → ℂ) 𝓘(ℝ, ℝ) ∞ (roleSum χ) := by
  have h : ∀ c : Fin 3, ContMDiff 𝓘(ℝ, Fin 7 → ℂ) 𝓘(ℝ, ℝ) ∞
      (fun x : CPN (7 + 1) => χ (expectation (bitProj (factorYes c)) x)
        * schrodingerHamiltonian (exchangeQ (otherMat c)) x) := fun c =>
    (hχ.contMDiff.comp (contMDiff_expectation (m := ∞) (bitProj (factorYes c)))).mul
      (contMDiff_schrodingerHamiltonian (m := ∞) (exchangeQ (otherMat c)))
  have e : roleSum χ = fun x : CPN (7 + 1) =>
      χ (expectation (bitProj (factorYes 0)) x)
          * schrodingerHamiltonian (exchangeQ (otherMat 0)) x
        + χ (expectation (bitProj (factorYes 1)) x)
          * schrodingerHamiltonian (exchangeQ (otherMat 1)) x
        + χ (expectation (bitProj (factorYes 2)) x)
          * schrodingerHamiltonian (exchangeQ (otherMat 2)) x := by
    funext x
    simp only [roleSum, Fin.sum_univ_three]
  rw [e]
  exact ((h 0).add (h 1)).add (h 2)

/-- The generator named by the carrier is at most `6` in size, for an indicator with values in
`[0, 1]`. -/
theorem abs_roleSum_le {χ : ℝ → ℝ} (hχ : ∀ e, χ e ∈ Icc (0 : ℝ) 1) (x : CPN (7 + 1)) :
    |roleSum χ x| ≤ 6 := by
  have h : ∀ c : Fin 3, |χ (expectation (bitProj (factorYes c)) x)
      * schrodingerHamiltonian (exchangeQ (otherMat c)) x| ≤ 2 := fun c => by
    have h1 := hχ (expectation (bitProj (factorYes c)) x)
    have h2 := schrodingerHamiltonian_exchangeQ_mem (otherMat_isHermitian c)
      (otherMat_mul_self c) x
    rw [abs_mul, abs_of_nonneg h1.1]
    have h3 : |schrodingerHamiltonian (exchangeQ (otherMat c)) x| ≤ 2 :=
      abs_le.mpr ⟨h2.1, by linarith [h2.2]⟩
    nlinarith [abs_nonneg (schrodingerHamiltonian (exchangeQ (otherMat c)) x), h1.2]
  unfold roleSum
  rw [Fin.sum_univ_three]
  have h0 := h 0
  have h1 := h 1
  have h2 := h 2
  rw [abs_le] at h0 h1 h2 ⊢
  constructor <;> linarith [h0.1, h0.2, h1.1, h1.2, h2.1, h2.2]

/-- The cosine of the pointer's place in its cell. -/
def cellCos (M : ℕ) (a₀ x : ℝ) : ℝ := Real.cos (2 * Real.pi * M * (x - a₀))

/-- The sine of the pointer's place in its cell. -/
def cellSin (M : ℕ) (a₀ x : ℝ) : ℝ := Real.sin (2 * Real.pi * M * (x - a₀))

theorem cellCos_periodic (M : ℕ) (a₀ : ℝ) : Function.Periodic (cellCos M a₀) 1 := fun x => by
  unfold cellCos
  rw [show 2 * Real.pi * M * (x + 1 - a₀) = 2 * Real.pi * M * (x - a₀) + M * (2 * Real.pi) by
    ring, Real.cos_add_nat_mul_two_pi]

theorem cellSin_periodic (M : ℕ) (a₀ : ℝ) : Function.Periodic (cellSin M a₀) 1 := fun x => by
  unfold cellSin
  rw [show 2 * Real.pi * M * (x + 1 - a₀) = 2 * Real.pi * M * (x - a₀) + M * (2 * Real.pi) by
    ring, Real.sin_add_nat_mul_two_pi]

theorem contDiff_cellCos (M : ℕ) (a₀ : ℝ) : ContDiff ℝ ∞ (cellCos M a₀) :=
  Real.contDiff_cos.comp (contDiff_const.mul (contDiff_id.sub contDiff_const))

theorem contDiff_cellSin (M : ℕ) (a₀ : ℝ) : ContDiff ℝ ∞ (cellSin M a₀) :=
  Real.contDiff_sin.comp (contDiff_const.mul (contDiff_id.sub contDiff_const))

/-- **The gap between the pointer's place in its cell and the carrier's weight**:
`cos(2πM(θ₁ − a₀) − πw) − cos(πw)`, with `w` the weight of two digits `1`. It is positive
where the place, in units of the cell, is in `(0, w)` and negative where it is in `(w, 1)`. -/
def reuseGap (M : ℕ) (a₀ : ℝ) (z : KSigma (7 + 1)) : ℝ :=
  Real.cos (Real.pi * expectation (bitProj weightTwo) z.1)
      * (torusWindow (cellCos_periodic M a₀) z.2 - 1)
    + Real.sin (Real.pi * expectation (bitProj weightTwo) z.1)
      * torusWindow (cellSin_periodic M a₀) z.2

theorem contMDiff_reuseGap (M : ℕ) (a₀ : ℝ) :
    ContMDiff 𝓘(ℝ, ArenaModel 7) 𝓘(ℝ, ℝ) ∞ (reuseGap M a₀) := by
  have hcos : ContMDiff 𝓘(ℝ, ArenaModel 7) 𝓘(ℝ, ℝ) ∞
      (sectorEnergy fun x : CPN (7 + 1) =>
        Real.cos (Real.pi * expectation (bitProj weightTwo) x)) :=
    contMDiff_sectorEnergy ((Real.contDiff_cos.comp
      (contDiff_const.mul contDiff_id)).contMDiff.comp
        (contMDiff_expectation (m := ∞) (bitProj weightTwo)))
  have hsin : ContMDiff 𝓘(ℝ, ArenaModel 7) 𝓘(ℝ, ℝ) ∞
      (sectorEnergy fun x : CPN (7 + 1) =>
        Real.sin (Real.pi * expectation (bitProj weightTwo) x)) :=
    contMDiff_sectorEnergy ((Real.contDiff_sin.comp
      (contDiff_const.mul contDiff_id)).contMDiff.comp
        (contMDiff_expectation (m := ∞) (bitProj weightTwo)))
  have hwc : ContMDiff 𝓘(ℝ, ArenaModel 7) 𝓘(ℝ, ℝ) ∞
      (fun z : KSigma (7 + 1) => torusWindow (cellCos_periodic M a₀) z.2) :=
    (contMDiff_torusWindow _ (contDiff_cellCos M a₀)).comp
      (Prod.contMDiff_snd_self (E := Fin 7 → ℂ) (F := ℝ × ℝ) (M := CPN (7 + 1)) (N := KTorus))
  have hws : ContMDiff 𝓘(ℝ, ArenaModel 7) 𝓘(ℝ, ℝ) ∞
      (fun z : KSigma (7 + 1) => torusWindow (cellSin_periodic M a₀) z.2) :=
    (contMDiff_torusWindow _ (contDiff_cellSin M a₀)).comp
      (Prod.contMDiff_snd_self (E := Fin 7 → ℂ) (F := ℝ × ℝ) (M := CPN (7 + 1)) (N := KTorus))
  exact (hcos.mul (hwc.sub contMDiff_const)).add (hsin.mul hws)

/-- The gap reads the carrier through the weight of two digits `1` only. -/
theorem reuseGap_congr (M : ℕ) (a₀ : ℝ) {x x' : CPN (7 + 1)} (θ : KTorus)
    (h : expectation (bitProj weightTwo) x' = expectation (bitProj weightTwo) x) :
    reuseGap M a₀ (x', θ) = reuseGap M a₀ (x, θ) := by
  unfold reuseGap
  rw [h]

/-- **The gate**: `1` where `σ · reuseGap ≥ κ`, `0` where `σ · reuseGap ≤ 0`. -/
def reuseGate (M : ℕ) (a₀ κ σ : ℝ) (z : KSigma (7 + 1)) : ℝ :=
  Real.smoothTransition (σ * reuseGap M a₀ z / κ)

/-- **An exchange energy of the reused pointer**: the generator named by the carrier, times
the gate. It does not mention the roles or the turn. -/
def reuseEnergy (χ : ℝ → ℝ) (M : ℕ) (a₀ κ σ : ℝ) (z : KSigma (7 + 1)) : ℝ :=
  roleSum χ z.1 * reuseGate M a₀ κ σ z

theorem contMDiff_reuseEnergy {χ : ℝ → ℝ} (hχ : ContDiff ℝ ∞ χ) (M : ℕ) (a₀ κ σ : ℝ) :
    ContMDiff 𝓘(ℝ, ArenaModel 7) 𝓘(ℝ, ℝ) ∞ (reuseEnergy χ M a₀ κ σ) := by
  have hg : ContMDiff 𝓘(ℝ, ArenaModel 7) 𝓘(ℝ, ℝ) ∞ (reuseGate M a₀ κ σ) :=
    (Real.smoothTransition.contDiff.comp
      ((contDiff_const.mul contDiff_id).div_const κ)).contMDiff.comp (contMDiff_reuseGap M a₀)
  exact (contMDiff_sectorEnergy (contMDiff_roleSum hχ)).mul hg

/-- The exchange energy is at most `6` in size, everywhere. -/
theorem abs_reuseEnergy_le {χ : ℝ → ℝ} (hχ : ∀ e, χ e ∈ Icc (0 : ℝ) 1) (M : ℕ) (a₀ κ σ : ℝ)
    (z : KSigma (7 + 1)) : |reuseEnergy χ M a₀ κ σ z| ≤ 6 := by
  unfold reuseEnergy reuseGate
  rw [abs_mul, abs_of_nonneg (Real.smoothTransition.nonneg _)]
  have h1 := abs_roleSum_le hχ z.1
  have h2 := Real.smoothTransition.le_one (σ * reuseGap M a₀ z / κ)
  nlinarith [abs_nonneg (roleSum χ z.1), Real.smoothTransition.nonneg (σ * reuseGap M a₀ z / κ)]

/-- **The flow of an exchange energy of the reused pointer.** -/
def reuseFlow {χ : ℝ → ℝ} (hχ : ContDiff ℝ ∞ χ) (M : ℕ) (a₀ κ σ t : ℝ) :
    KSigma (7 + 1) → KSigma (7 + 1) :=
  (arenaForm_isSymplectic 7).hamiltonianFlow (contMDiff_reuseEnergy hχ M a₀ κ σ) t

/-- ★★ **Where the gate is shut the flow does nothing**, for times `t ≥ 0`. -/
theorem reuseFlow_of_closed {χ : ℝ → ℝ} (hχ : ContDiff ℝ ∞ χ) (M : ℕ) (a₀ : ℝ) {κ σ : ℝ}
    (hκ : 0 < κ) {z : KSigma (7 + 1)} (hz : σ * reuseGap M a₀ z < 0) {t : ℝ} (ht : 0 ≤ t) :
    reuseFlow hχ M a₀ κ σ t z = z := by
  obtain ⟨x, θ⟩ := z
  have hH0 : ContMDiff 𝓘(ℝ, ArenaModel 7) 𝓘(ℝ, ℝ) ∞
      (sectorEnergy (schrodingerHamiltonian (n := 7) 0)) :=
    contMDiff_sectorEnergy (contMDiff_schrodingerHamiltonian (m := ∞) 0)
  have hflow : ∀ u : ℝ, (arenaForm_isSymplectic 7).hamiltonianFlow hH0 u (x, θ) = (x, θ) :=
    fun u => by
      rw [hamiltonianFlow_sectorEnergy_schrodinger Matrix.isHermitian_zero u x θ,
        schrodingerUnitary_of_eq_zero _ rfl u, one_smul]
  have hopen : IsOpen {w : KSigma (7 + 1) | σ * reuseGap M a₀ w < 0} :=
    isOpen_lt (continuous_const.mul (contMDiff_reuseGap M a₀).continuous) continuous_const
  have h := (arenaForm_isSymplectic 7).hamiltonianFlow_eq_of_eqOn_isOpen
    (contMDiff_reuseEnergy hχ M a₀ κ σ) hH0 hopen (fun w hw => ?_) ht
    (fun u _ _ => by rw [hflow u]; exact hz) ht le_rfl
  · rw [reuseFlow, h, hflow t]
  · have hw' : σ * reuseGap M a₀ w < 0 := hw
    show roleSum χ w.1 * Real.smoothTransition (σ * reuseGap M a₀ w / κ)
      = schrodingerHamiltonian 0 w.1
    rw [Real.smoothTransition.zero_of_nonpos (div_nonpos_of_nonpos_of_nonneg hw'.le hκ.le),
      mul_zero, schrodingerHamiltonian_zero_matrix]

/-- ★★★ **Where the gate is open and the carrier names the factor `c`, the flow is the exchange
of the two other factors**, for times `t ≥ 0`. `V` is an open set of carriers on which the
indicator is `1` at the weight of `c` and `0` at the weights of the other two factors, and the
orbit of the exchange from `x` stays in `V`. -/
theorem reuseFlow_of_open {χ : ℝ → ℝ} (hχ : ContDiff ℝ ∞ χ) (M : ℕ) (a₀ : ℝ) {κ σ : ℝ}
    (hκ : 0 < κ) {c : Fin 3} {V : Set (CPN (7 + 1))} (hV : IsOpen V)
    (h1 : ∀ y ∈ V, χ (expectation (bitProj (factorYes c)) y) = 1)
    (h0 : ∀ y ∈ V, ∀ c' : Fin 3, c' ≠ c → χ (expectation (bitProj (factorYes c')) y) = 0)
    {x : CPN (7 + 1)} {θ : KTorus} (hgap : κ < σ * reuseGap M a₀ (x, θ))
    (horb : ∀ u : ℝ,
      Matrix.schrodingerUnitary (exchangeQ_isHermitian (otherMat_isHermitian c)) u • x ∈ V)
    {t : ℝ} (ht : 0 ≤ t) :
    reuseFlow hχ M a₀ κ σ t (x, θ)
      = (Matrix.schrodingerUnitary (exchangeQ_isHermitian (otherMat_isHermitian c)) t • x,
          θ) := by
  have hQ := exchangeQ_isHermitian (otherMat_isHermitian c)
  have hHc : ContMDiff 𝓘(ℝ, ArenaModel 7) 𝓘(ℝ, ℝ) ∞
      (sectorEnergy (schrodingerHamiltonian (n := 7) (exchangeQ (otherMat c)))) :=
    contMDiff_sectorEnergy (contMDiff_schrodingerHamiltonian (m := ∞) _)
  have hflow : ∀ u : ℝ, (arenaForm_isSymplectic 7).hamiltonianFlow hHc u (x, θ)
      = (Matrix.schrodingerUnitary hQ u • x, θ) := fun u =>
    hamiltonianFlow_sectorEnergy_schrodinger hQ u x θ
  have hopen : IsOpen {w : KSigma (7 + 1) | κ < σ * reuseGap M a₀ w ∧ w.1 ∈ V} :=
    (isOpen_lt continuous_const
      (continuous_const.mul (contMDiff_reuseGap M a₀).continuous)).inter
      (hV.preimage continuous_fst)
  have hw2 : ∀ u : ℝ, expectation (bitProj weightTwo) (Matrix.schrodingerUnitary hQ u • x)
      = expectation (bitProj weightTwo) x := fun u =>
    (expectation_conserved_iff_commute (bitProj_isHermitian _) hQ).2
      (mul_exchangeQ_comm_of_conj (otherMat_mul_self c)
        (permMatrix_mul_bitProj_mul (otherSwap_otherSwap c) (otherSwap_mem_weightTwo c))) x u
  have h := (arenaForm_isSymplectic 7).hamiltonianFlow_eq_of_eqOn_isOpen
    (contMDiff_reuseEnergy hχ M a₀ κ σ) hHc hopen (fun w hw => ?_) ht
    (fun u _ _ => by
      rw [hflow u]
      exact ⟨by rw [reuseGap_congr M a₀ θ (hw2 u)]; exact hgap, horb u⟩) ht le_rfl
  · rw [reuseFlow, h, hflow t]
  · obtain ⟨hw1, hwV⟩ : κ < σ * reuseGap M a₀ w ∧ w.1 ∈ V := hw
    show roleSum χ w.1 * Real.smoothTransition (σ * reuseGap M a₀ w / κ)
      = schrodingerHamiltonian (exchangeQ (otherMat c)) w.1
    rw [Real.smoothTransition.one_of_one_le ((one_le_div hκ).2 hw1.le), mul_one]
    unfold roleSum
    rw [Finset.sum_eq_single c (fun c' _ hc' => by rw [h0 _ hwV c' hc', zero_mul])
      (fun hc => absurd (Finset.mem_univ c) hc), h1 _ hwV, one_mul]

/-- ★★ **The exchange named by the register of `0`.** The carrier holds less than `δ/2` on the
factor `c` and more than `1 + δ` on the other two together, and the gate is open. Then the flow
of the energy with the indicator `lowInd δ` is the exchange of the other two factors; at the
time `π` it is the exchange itself. -/
theorem reuseFlow_low_of_open {a b c : Fin 3} (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c)
    (M : ℕ) (a₀ : ℝ) {κ σ δ : ℝ} (hκ : 0 < κ) (hδ : 0 < δ) {x : CPN (7 + 1)} {θ : KTorus}
    (hgap : κ < σ * reuseGap M a₀ (x, θ))
    (hc : expectation (bitProj (factorYes c)) x < δ / 2)
    (hsum : 1 + δ
      < expectation (bitProj (factorYes a)) x + expectation (bitProj (factorYes b)) x)
    {S : Matrix (Fin (7 + 1)) (Fin (7 + 1)) ℂ} (hS : S.IsHermitian) (hSS : S * S = 1)
    (hSc : S = otherMat c) :
    reuseFlow (contDiff_lowInd δ) M a₀ κ σ Real.pi (x, θ) = (exchangeU hS hSS • x, θ) := by
  subst hSc
  have hV : IsOpen {y : CPN (7 + 1) | expectation (bitProj (factorYes c)) y < δ / 2
      ∧ δ < expectation (bitProj (factorYes a)) y
      ∧ δ < expectation (bitProj (factorYes b)) y} :=
    (isOpen_lt (continuous_expectation _) continuous_const).inter
      ((isOpen_lt continuous_const (continuous_expectation _)).inter
        (isOpen_lt continuous_const (continuous_expectation _)))
  rw [reuseFlow_of_open (contDiff_lowInd δ) M a₀ hκ hV
    (fun y hy => lowInd_eq_one hδ hy.1.le)
    (fun y hy c' hc' => by
      rcases fin3_eq_or_eq_of_ne a b c c' hab hac hbc hc' with rfl | rfl
      · exact lowInd_eq_zero hδ hy.2.1.le
      · exact lowInd_eq_zero hδ hy.2.2.le) hgap
    (fun u => by
      obtain ⟨-, e1, e2⟩ := expectation_otherOrbit hab hac hbc x u
      have ha1 := expectation_le_one_of_idempotent (bitProj_isHermitian (factorYes a))
        (bitProj_mul_self _)
        (Matrix.schrodingerUnitary (exchangeQ_isHermitian (otherMat_isHermitian c)) u • x)
      have hb1 := expectation_le_one_of_idempotent (bitProj_isHermitian (factorYes b))
        (bitProj_mul_self _)
        (Matrix.schrodingerUnitary (exchangeQ_isHermitian (otherMat_isHermitian c)) u • x)
      exact ⟨by rw [e1]; exact hc, by linarith, by linarith⟩) Real.pi_pos.le,
    schrodingerUnitary_exchangeQ_pi hS hSS _ rfl]

/-- ★★ **The exchange named by the register of `1`.** The carrier holds more than `1 − δ/2` on
the factor `c` and less than `1 − δ` on the other two together, and the gate is open. Then the
flow of the energy with the indicator `highInd δ` at the time `π` is the exchange of the other
two factors. -/
theorem reuseFlow_high_of_open {a b c : Fin 3} (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c)
    (M : ℕ) (a₀ : ℝ) {κ σ δ : ℝ} (hκ : 0 < κ) (hδ : 0 < δ) {x : CPN (7 + 1)} {θ : KTorus}
    (hgap : κ < σ * reuseGap M a₀ (x, θ))
    (hc : 1 - δ / 2 < expectation (bitProj (factorYes c)) x)
    (hsum : expectation (bitProj (factorYes a)) x + expectation (bitProj (factorYes b)) x
      < 1 - δ)
    {S : Matrix (Fin (7 + 1)) (Fin (7 + 1)) ℂ} (hS : S.IsHermitian) (hSS : S * S = 1)
    (hSc : S = otherMat c) :
    reuseFlow (contDiff_highInd δ) M a₀ κ σ Real.pi (x, θ) = (exchangeU hS hSS • x, θ) := by
  subst hSc
  have hV : IsOpen {y : CPN (7 + 1) | 1 - δ / 2 < expectation (bitProj (factorYes c)) y
      ∧ expectation (bitProj (factorYes a)) y < 1 - δ
      ∧ expectation (bitProj (factorYes b)) y < 1 - δ} :=
    (isOpen_lt continuous_const (continuous_expectation _)).inter
      ((isOpen_lt (continuous_expectation _) continuous_const).inter
        (isOpen_lt (continuous_expectation _) continuous_const))
  rw [reuseFlow_of_open (contDiff_highInd δ) M a₀ hκ hV
    (fun y hy => highInd_eq_one hδ hy.1.le)
    (fun y hy c' hc' => by
      rcases fin3_eq_or_eq_of_ne a b c c' hab hac hbc hc' with rfl | rfl
      · exact highInd_eq_zero hδ hy.2.1.le
      · exact highInd_eq_zero hδ hy.2.2.le) hgap
    (fun u => by
      obtain ⟨-, e1, e2⟩ := expectation_otherOrbit hab hac hbc x u
      have ha0 := expectation_nonneg_of_idempotent (bitProj_isHermitian (factorYes a))
        (bitProj_mul_self _)
        (Matrix.schrodingerUnitary (exchangeQ_isHermitian (otherMat_isHermitian c)) u • x)
      have hb0 := expectation_nonneg_of_idempotent (bitProj_isHermitian (factorYes b))
        (bitProj_mul_self _)
        (Matrix.schrodingerUnitary (exchangeQ_isHermitian (otherMat_isHermitian c)) u • x)
      exact ⟨by rw [e1]; exact hc, by linarith, by linarith⟩) Real.pi_pos.le,
    schrodingerUnitary_exchangeQ_pi hS hSS _ rfl]

/-! ### The gap at the pointer after the detector -/

theorem sin_le_sin_of_mem_Icc {μ x : ℝ} (hμ : 0 ≤ μ) (h1 : μ ≤ x) (h2 : x ≤ Real.pi - μ) :
    Real.sin μ ≤ Real.sin x := by
  rcases le_total x (Real.pi / 2) with h | h
  · exact Real.sin_le_sin_of_le_of_le_pi_div_two (by linarith [Real.pi_pos]) h h1
  · rw [← Real.sin_pi_sub x]
    exact Real.sin_le_sin_of_le_of_le_pi_div_two (by linarith [Real.pi_pos]) (by linarith)
      (by linarith)

theorem cos_two_mul_sub_sub_cos (A B : ℝ) :
    Real.cos (2 * A - B) - Real.cos B = 2 * Real.sin A * Real.sin (B - A) := by
  rw [Real.cos_sub_cos, show (2 * A - B + B) / 2 = A by ring,
    show (2 * A - B - B) / 2 = -(B - A) by ring, Real.sin_neg]
  ring

/-- The gap is above `sin²(π m)` where the place in the cell is in `[m, p − m]`. -/
theorem sq_sin_lt_gap_yes {m V p : ℝ} (hm : 0 < m) (hp1 : p ≤ 1) (k : ℕ) (h1 : m ≤ V - k)
    (h2 : V - k ≤ p - m) :
    Real.sin (Real.pi * m) ^ 2
      < Real.cos (2 * (Real.pi * V) - Real.pi * p) - Real.cos (Real.pi * p) := by
  have hπ := Real.pi_pos
  have e : 2 * (Real.pi * V) - Real.pi * p
      = 2 * (Real.pi * (V - k)) - Real.pi * p + k * (2 * Real.pi) := by ring
  rw [e, Real.cos_add_nat_mul_two_pi, cos_two_mul_sub_sub_cos]
  have i1 := mul_le_mul_of_nonneg_left h1 hπ.le
  have i2 := mul_le_mul_of_nonneg_left h2 hπ.le
  have i3 := mul_le_mul_of_nonneg_left hp1 hπ.le
  have hs : 0 < Real.sin (Real.pi * m) :=
    Real.sin_pos_of_pos_of_lt_pi (mul_pos hπ hm) (by nlinarith)
  have ha : Real.sin (Real.pi * m) ≤ Real.sin (Real.pi * (V - k)) :=
    sin_le_sin_of_mem_Icc (mul_pos hπ hm).le i1 (by linarith)
  have hb : Real.sin (Real.pi * m) ≤ Real.sin (Real.pi * p - Real.pi * (V - k)) :=
    sin_le_sin_of_mem_Icc (mul_pos hπ hm).le (by linarith) (by linarith)
  nlinarith [mul_le_mul ha hb hs.le (hs.le.trans ha), mul_pos hs hs]

/-- Minus the gap is above `sin²(π m)` where the place in the cell is in `[p + m, 1 − m]`. -/
theorem sq_sin_lt_gap_no {m V p : ℝ} (hm : 0 < m) (hp0 : 0 ≤ p) (k : ℕ) (h1 : p + m ≤ V - k)
    (h2 : V - k ≤ 1 - m) :
    Real.sin (Real.pi * m) ^ 2
      < -(Real.cos (2 * (Real.pi * V) - Real.pi * p) - Real.cos (Real.pi * p)) := by
  have hπ := Real.pi_pos
  have e : 2 * (Real.pi * V) - Real.pi * p
      = 2 * (Real.pi * (V - k)) - Real.pi * p + k * (2 * Real.pi) := by ring
  rw [e, Real.cos_add_nat_mul_two_pi, cos_two_mul_sub_sub_cos,
    show Real.pi * p - Real.pi * (V - k) = -(Real.pi * (V - k) - Real.pi * p) by ring,
    Real.sin_neg]
  have i1 := mul_le_mul_of_nonneg_left h1 hπ.le
  have i2 := mul_le_mul_of_nonneg_left h2 hπ.le
  have i3 := mul_nonneg hπ.le hp0
  have hs : 0 < Real.sin (Real.pi * m) :=
    Real.sin_pos_of_pos_of_lt_pi (mul_pos hπ hm) (by nlinarith)
  have ha : Real.sin (Real.pi * m) ≤ Real.sin (Real.pi * (V - k)) :=
    sin_le_sin_of_mem_Icc (mul_pos hπ hm).le (by linarith) (by linarith)
  have hb : Real.sin (Real.pi * m) ≤ Real.sin (Real.pi * (V - k) - Real.pi * p) :=
    sin_le_sin_of_mem_Icc (mul_pos hπ hm).le (by linarith) (by linarith)
  nlinarith [mul_le_mul ha hb hs.le (hs.le.trans ha), mul_pos hs hs]

/-- **The gap through the first angle read from a turn.** The turn is a whole number `j` of
cells from `a₀`. -/
theorem reuseGap_eq {M : ℕ} (hM : 0 < M) (a₀ : ℝ) (j : ℤ) (x : CPN (7 + 1)) (θ : KTorus) :
    reuseGap M a₀ (x, θ)
      = Real.cos (2 * (Real.pi
            * (M * rep (θ.1 - (((a₀ + j * (1 / (M : ℝ)) : ℝ)) : AddCircle (1 : ℝ)))))
          - Real.pi * expectation (bitProj weightTwo) x)
        - Real.cos (Real.pi * expectation (bitProj weightTwo) x) := by
  have hMr : (M : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hM.ne'
  obtain ⟨r, hr⟩ : ∃ r : ℝ,
      r = rep (θ.1 - (((a₀ + j * (1 / (M : ℝ)) : ℝ)) : AddCircle (1 : ℝ))) := ⟨_, rfl⟩
  have hθ : θ.1 = ((r + (a₀ + j * (1 / (M : ℝ))) : ℝ) : AddCircle (1 : ℝ)) := by
    rw [AddCircle.coe_add, hr, coe_rep, sub_add_cancel]
  have e : 2 * Real.pi * M * (r + (a₀ + j * (1 / (M : ℝ))) - a₀)
      = 2 * (Real.pi * (M * r)) + j * (2 * Real.pi) := by
    field_simp
    ring
  rw [← hr]
  show Real.cos (Real.pi * expectation (bitProj weightTwo) x)
        * ((cellCos_periodic M a₀).lift θ.1 - 1)
      + Real.sin (Real.pi * expectation (bitProj weightTwo) x)
        * (cellSin_periodic M a₀).lift θ.1 = _
  rw [hθ, Function.Periodic.lift_coe, Function.Periodic.lift_coe]
  unfold cellCos cellSin
  rw [e, Real.cos_add_int_mul_two_pi, Real.sin_add_int_mul_two_pi, Real.cos_sub]
  ring

/-! ### The run of `ReusedPointer.lean` in closed form -/

section Protocol

variable {N : ℕ} {P Sy Sn : Matrix (Fin (N + 1)) (Fin (N + 1)) ℂ}

/-- The protocol after `Yes`, outside the corridor: the exchange `S_y` on the carrier that the
detector leaves, and the pointer that the detector leaves. -/
theorem repeatProtocol_yes_apply (hSy : Sy.IsHermitian) (hSyy : Sy * Sy = 1)
    (hSn : Sn.IsHermitian) {L ε : ℝ} (hL : L < 1 / 8) (hε0 : 0 < ε) (hε : ε < L)
    (z : KSigma (N + 1))
    (hq : rep (binaryFlow P rampF_periodic contDiff_rampF L z).2.1 ∈ Ioc (3 * L + ε) (4 * L)) :
    repeatProtocol P Sy Sn L ε z
      = (exchangeU hSy hSyy • (binaryFlow P rampF_periodic contDiff_rampF L z).1,
          (binaryFlow P rampF_periodic contDiff_rampF L z).2) := by
  set y := binaryFlow P rampF_periodic contDiff_rampF L z with hy
  have hu : (0 : ℝ) ≤ 3 * L - ε / 2 := by linarith
  have huw : 3 * L - ε / 2 < 3 * L + ε / 2 := by linarith
  have h1 : (exchangeCtrl_periodic (3 * L - ε / 2) (3 * L + ε / 2)).lift y.2.1 = 1 := by
    rw [lift_eq_rep]
    exact exchangeCtrl_eq_one hu huw (by linarith [hq.1]) (by linarith [hq.2])
  have hd : (exchangeCtrl_periodic (3 * L - ε / 2) (3 * L + ε / 2)).deriv_periodic.lift y.2.1
      = 0 := by
    rw [lift_eq_rep]
    exact deriv_exchangeCtrl_of_gt hu huw (by linarith [hq.1]) (by linarith [hq.2])
  have h0' : (exchangeCtrlNeg_periodic (3 * L - ε / 2) (3 * L + ε / 2)).lift y.2.1 = 0 := by
    rw [lift_eq_rep, exchangeCtrlNeg, ← lift_eq_rep (exchangeCtrl_periodic _ _), h1, sub_self]
  have hd' : (exchangeCtrlNeg_periodic (3 * L - ε / 2) (3 * L + ε / 2)).deriv_periodic.lift y.2.1
      = 0 := by
    rw [lift_eq_rep, deriv_exchangeCtrlNeg,
      ← lift_eq_rep (exchangeCtrl_periodic _ _).deriv_periodic, hd, neg_zero]
  have hyy : y = (y.1, y.2) := rfl
  have hstage2 : exchangeFlow Sy (exchangeCtrl_periodic (3 * L - ε / 2) (3 * L + ε / 2))
      (contDiff_exchangeCtrl _ _) Real.pi y = (exchangeU hSy hSyy • y.1, y.2) := by
    rw [hyy]
    exact exchangeFlow_of_open hSy hSyy _ _ _ h1 hd
  unfold repeatProtocol
  rw [← hy, hstage2]
  exact exchangeFlow_of_closed hSn _ _ _ _ h0' hd'

/-- The protocol after `No`, outside the corridor: the exchange `S_n` on the carrier that the
detector leaves, and the pointer that the detector leaves. -/
theorem repeatProtocol_no_apply (hSy : Sy.IsHermitian) (hSn : Sn.IsHermitian)
    (hSnn : Sn * Sn = 1) {L ε : ℝ} (hL : L < 1 / 8) (hε0 : 0 < ε) (hε : ε < L)
    (z : KSigma (N + 1))
    (hq : rep (binaryFlow P rampF_periodic contDiff_rampF L z).2.1 ∈ Ioc (2 * L) (3 * L - ε)) :
    repeatProtocol P Sy Sn L ε z
      = (exchangeU hSn hSnn • (binaryFlow P rampF_periodic contDiff_rampF L z).1,
          (binaryFlow P rampF_periodic contDiff_rampF L z).2) := by
  set y := binaryFlow P rampF_periodic contDiff_rampF L z with hy
  have huw : 3 * L - ε / 2 < 3 * L + ε / 2 := by linarith
  have hw2 : 3 * L + ε / 2 ≤ 1 / 2 := by linarith
  have h0 : (exchangeCtrl_periodic (3 * L - ε / 2) (3 * L + ε / 2)).lift y.2.1 = 0 := by
    rw [lift_eq_rep]
    exact exchangeCtrl_eq_zero huw hw2 (by linarith [hq.1]) (by linarith [hq.2])
  have hd : (exchangeCtrl_periodic (3 * L - ε / 2) (3 * L + ε / 2)).deriv_periodic.lift y.2.1
      = 0 := by
    rw [lift_eq_rep]
    exact deriv_exchangeCtrl_of_lt huw hw2 (by linarith [hq.1]) (by linarith [hq.2])
  have h1' : (exchangeCtrlNeg_periodic (3 * L - ε / 2) (3 * L + ε / 2)).lift y.2.1 = 1 := by
    rw [lift_eq_rep, exchangeCtrlNeg, ← lift_eq_rep (exchangeCtrl_periodic _ _), h0, sub_zero]
  have hd' : (exchangeCtrlNeg_periodic (3 * L - ε / 2) (3 * L + ε / 2)).deriv_periodic.lift y.2.1
      = 0 := by
    rw [lift_eq_rep, deriv_exchangeCtrlNeg,
      ← lift_eq_rep (exchangeCtrl_periodic _ _).deriv_periodic, hd, neg_zero]
  have hyy : y = (y.1, y.2) := rfl
  have hstage2 : exchangeFlow Sy (exchangeCtrl_periodic (3 * L - ε / 2) (3 * L + ε / 2))
      (contDiff_exchangeCtrl _ _) Real.pi y = y := by
    rw [hyy]
    exact exchangeFlow_of_closed hSy _ _ _ _ h0 hd
  unfold repeatProtocol
  rw [← hy, hstage2, hyy]
  exact exchangeFlow_of_open hSn hSnn _ _ _ h1' hd'

/-- The detector's first angle read from the turn `a` is its first angle from the pointer
turned back. -/
theorem binaryFlow_sub_turn (hP : P.IsHermitian) (L a : ℝ) (x : CPN (N + 1)) (q : KTorus) :
    binaryFlow P rampF_periodic contDiff_rampF L (x, q)
      = turnPointer a (binaryFlow P rampF_periodic contDiff_rampF L
          (x, (q.1 - ((a : ℝ) : AddCircle (1 : ℝ)), q.2))) := by
  rw [← binaryFlow_turnPointer hP, turnPointer_sub]

/-- **The turned protocol after `Yes`**, outside the corridor. -/
theorem reusedProtocol_yes_apply (hP : P.IsHermitian) (hSy : Sy.IsHermitian)
    (hSyy : Sy * Sy = 1) (hSn : Sn.IsHermitian) {L ε : ℝ} (hL : L < 1 / 8) (hε0 : 0 < ε)
    (hε : ε < L) (a : ℝ) (x : CPN (N + 1)) (q : KTorus)
    (hq : rep ((binaryFlow P rampF_periodic contDiff_rampF L (x, q)).2.1
      - ((a : ℝ) : AddCircle (1 : ℝ))) ∈ Ioc (3 * L + ε) (4 * L)) :
    reusedProtocol P Sy Sn L ε a (x, q)
      = (exchangeU hSy hSyy • (binaryFlow P rampF_periodic contDiff_rampF L (x, q)).1,
          (binaryFlow P rampF_periodic contDiff_rampF L (x, q)).2) := by
  have hb := binaryFlow_sub_turn hP L a x q
  have e : (binaryFlow P rampF_periodic contDiff_rampF L (x, q)).2.1
        - ((a : ℝ) : AddCircle (1 : ℝ))
      = (binaryFlow P rampF_periodic contDiff_rampF L
          (x, (q.1 - ((a : ℝ) : AddCircle (1 : ℝ)), q.2))).2.1 := by
    rw [hb]
    exact add_sub_cancel_right _ _
  rw [e] at hq
  rw [reusedProtocol_eq hP hSy hSn, repeatProtocol_yes_apply hSy hSyy hSn hL hε0 hε _ hq, hb]
  rfl

/-- **The turned protocol after `No`**, outside the corridor. -/
theorem reusedProtocol_no_apply (hP : P.IsHermitian) (hSy : Sy.IsHermitian)
    (hSn : Sn.IsHermitian) (hSnn : Sn * Sn = 1) {L ε : ℝ} (hL : L < 1 / 8) (hε0 : 0 < ε)
    (hε : ε < L) (a : ℝ) (x : CPN (N + 1)) (q : KTorus)
    (hq : rep ((binaryFlow P rampF_periodic contDiff_rampF L (x, q)).2.1
      - ((a : ℝ) : AddCircle (1 : ℝ))) ∈ Ioc (2 * L) (3 * L - ε)) :
    reusedProtocol P Sy Sn L ε a (x, q)
      = (exchangeU hSn hSnn • (binaryFlow P rampF_periodic contDiff_rampF L (x, q)).1,
          (binaryFlow P rampF_periodic contDiff_rampF L (x, q)).2) := by
  have hb := binaryFlow_sub_turn hP L a x q
  have e : (binaryFlow P rampF_periodic contDiff_rampF L (x, q)).2.1
        - ((a : ℝ) : AddCircle (1 : ℝ))
      = (binaryFlow P rampF_periodic contDiff_rampF L
          (x, (q.1 - ((a : ℝ) : AddCircle (1 : ℝ)), q.2))).2.1 := by
    rw [hb]
    exact add_sub_cancel_right _ _
  rw [e] at hq
  rw [reusedProtocol_eq hP hSy hSn, repeatProtocol_no_apply hSy hSn hSnn hL hε0 hε _ hq, hb]
  rfl

end Protocol

/-! ### The run with three fixed energies -/

/-- The level of the gate: `sin²(π M ε)`. -/
def gapCut (M : ℕ) (ε : ℝ) : ℝ := Real.sin (Real.pi * (M * ε)) ^ 2

/-- **One run with three energies fixed in advance**: the detector of two digits `1` for the
time `1/M`, then the two exchange energies for the time `π` each. -/
def autoRun (M : ℕ) (a₀ ε δ : ℝ) (z : KSigma (7 + 1)) : KSigma (7 + 1) :=
  reuseFlow (contDiff_highInd δ) M a₀ (gapCut M ε) (-1) Real.pi
    (reuseFlow (contDiff_lowInd δ) M a₀ (gapCut M ε) 1 Real.pi
      (binaryFlow (bitProj weightTwo) rampF_periodic contDiff_rampF (1 / (M : ℝ)) z))

/-- ★★★ **The three fixed energies do the run of the reused pointer.** `L = 1/M`, `M > 8`. The
state is calibrated with the weights `p, 1, 0` and `δ < p < 1 − δ`. The turn is
`a₀ + j L`. The pointer is in the branch set of the outcome `b` at that turn, and read from the
turn its first angle is in `[ε, L − ε]`. Then `autoRun` is the turned protocol with the roles
of the state. -/
theorem autoRun_eq_reusedProtocol {M : ℕ} (hM : 8 < M) {ε δ p : ℝ} (hε0 : 0 < ε)
    (hδ : 0 < δ) (hpδ : δ < p) (hp1 : p < 1 - δ) (a₀ : ℝ) (j : ℤ) (s : ChainState)
    (h : ChainHolds ![p, 1, 0] s) {q : KTorus} {b : Bool}
    (hq : (q.1 - (((a₀ + j * (1 / (M : ℝ)) : ℝ)) : AddCircle (1 : ℝ)), q.2)
      ∈ chainBranch (1 / (M : ℝ)) ε s b)
    (hm : rep (q.1 - (((a₀ + j * (1 / (M : ℝ)) : ℝ)) : AddCircle (1 : ℝ)))
      ∈ Icc ε (1 / (M : ℝ) - ε)) :
    autoRun M a₀ ε δ (s.2, q)
      = reusedProtocol (bitProj (factorYes (s.1 0)))
          ((factorSwap (s.1 0) (s.1 1)).permMatrix ℂ)
          ((factorSwap (s.1 0) (s.1 2)).permMatrix ℂ) (1 / (M : ℝ)) ε
          (a₀ + j * (1 / (M : ℝ))) (s.2, q) := by
  have hM0 : 0 < M := by omega
  have hMr : (8 : ℝ) < M := by exact_mod_cast hM
  have hMpos : (0 : ℝ) < M := by linarith
  have hML : (M : ℝ) * (1 / (M : ℝ)) = 1 := by field_simp
  have hL0 : (0 : ℝ) < 1 / (M : ℝ) := by positivity
  have hL : (1 : ℝ) / M < 1 / 8 := by
    rw [div_lt_div_iff₀ hMpos (by norm_num)]
    linarith
  have hε : ε < 1 / (M : ℝ) := by linarith [hm.1, hm.2]
  have hp0 : 0 < p := hδ.trans hpδ
  have hp1' : p < 1 := by linarith
  have h01 : s.1 0 ≠ s.1 1 := s.1.injective.ne (by decide)
  have h02 : s.1 0 ≠ s.1 2 := s.1.injective.ne (by decide)
  have h12 : s.1 1 ≠ s.1 2 := s.1.injective.ne (by decide)
  have hP := bitProj_isHermitian (N := 7) (factorYes (s.1 0))
  have hSy := permMatrix_isHermitian (factorSwap_factorSwap (s.1 0) (s.1 1))
  have hSyy := permMatrix_mul_self (factorSwap_factorSwap (s.1 0) (s.1 1))
  have hSn := permMatrix_isHermitian (factorSwap_factorSwap (s.1 0) (s.1 2))
  have hSnn := permMatrix_mul_self (factorSwap_factorSwap (s.1 0) (s.1 2))
  have hw0 : expectation (bitProj (factorYes (s.1 0))) s.2 = p := h.1
  have hw1 : expectation (bitProj (factorYes (s.1 1))) s.2 = 1 := h.2.1
  have hw2 : expectation (bitProj (factorYes (s.1 2))) s.2 = 0 := h.2.2
  have hκ : 0 < gapCut M ε := by
    have hMε : (M : ℝ) * ε ≤ 1 / 2 := by
      have := mul_le_mul_of_nonneg_left (show ε ≤ 1 / (M : ℝ) - ε by linarith [hm.1, hm.2])
        hMpos.le
      rw [mul_sub, hML] at this
      linarith
    exact pow_pos (Real.sin_pos_of_pos_of_lt_pi (mul_pos Real.pi_pos (mul_pos hMpos hε0))
      (by nlinarith [Real.pi_pos])) 2
  have hdet : binaryFlow (bitProj weightTwo) rampF_periodic contDiff_rampF (1 / (M : ℝ))
        (s.2, q)
      = binaryFlow (bitProj (factorYes (s.1 0))) rampF_periodic contDiff_rampF (1 / (M : ℝ))
        (s.2, q) :=
    binaryFlow_weightTwo_eq h01 h02 h12 hw1 hw2 _ _ _ _
  rw [chainBranch_eq hL0 (by linarith) hε0.le s h b] at hq
  have hready : rep q.2 ∈ Ioc (0 : ℝ) (1 / 32) := by
    cases b
    · exact (show rep (q.1 - (((a₀ + j * (1 / (M : ℝ)) : ℝ)) : AddCircle (1 : ℝ)))
          ∈ Ioc 0 (1 / (M : ℝ) * (1 - p) - ε) ∧ rep q.2 ∈ Ioc (0 : ℝ) (1 / 32) from hq).2
    · exact (show rep (q.1 - (((a₀ + j * (1 / (M : ℝ)) : ℝ)) : AddCircle (1 : ℝ)))
          ∈ Ioc (1 / (M : ℝ) * (1 - p) + ε) (1 / (M : ℝ))
            ∧ rep q.2 ∈ Ioc (0 : ℝ) (1 / 32) from hq).2
  obtain ⟨y, hy⟩ : ∃ y : KSigma (7 + 1), y = binaryFlow (bitProj (factorYes (s.1 0)))
      rampF_periodic contDiff_rampF (1 / (M : ℝ)) (s.2, q) := ⟨_, rfl⟩
  have hE : ∀ A : Finset (Fin (7 + 1)),
      expectation (bitProj A) y.1 = expectation (bitProj A) s.2 := fun A => by
    rw [hy, binaryFlow_apply hP rampF_periodic contDiff_rampF _ s.2 q]
    exact expectation_binaryOrbit_of_commute (bitProj_isHermitian A) (bitProj_mul_comm A _) hP
      rampF_periodic q.2 s.2 _
  have hy1 : y.2.1 = q.1 + ((1 / (M : ℝ) * (2 + p) : ℝ) : AddCircle (1 : ℝ)) := by
    rw [hy, binaryFlow_apply hP rampF_periodic contDiff_rampF _ s.2 q, rampF_deriv_lift hready,
      one_mul, hw0]
  have hwt : expectation (bitProj weightTwo) y.1 = p := by
    rw [hE, chainHolds_expectation_weightTwo h]
  have hpre0 : 0 < rep (q.1 - (((a₀ + j * (1 / (M : ℝ)) : ℝ)) : AddCircle (1 : ℝ))) :=
    rep_pos _
  have hr : rep (y.2.1 - (((a₀ + j * (1 / (M : ℝ)) : ℝ)) : AddCircle (1 : ℝ)))
      = rep (q.1 - (((a₀ + j * (1 / (M : ℝ)) : ℝ)) : AddCircle (1 : ℝ)))
        + 1 / (M : ℝ) * (2 + p) := by
    have e : y.2.1 - (((a₀ + j * (1 / (M : ℝ)) : ℝ)) : AddCircle (1 : ℝ))
        = q.1 - (((a₀ + j * (1 / (M : ℝ)) : ℝ)) : AddCircle (1 : ℝ))
          + ((1 / (M : ℝ) * (2 + p) : ℝ) : AddCircle (1 : ℝ)) := by
      rw [hy1]
      abel
    rw [e]
    refine rep_add_coe ⟨by nlinarith, ?_⟩
    nlinarith [hm.2]
  have hgapeq := reuseGap_eq hM0 a₀ j y.1 y.2
  rw [hr, hwt] at hgapeq
  have hV : (M : ℝ) * (rep (q.1 - (((a₀ + j * (1 / (M : ℝ)) : ℝ)) : AddCircle (1 : ℝ)))
        + 1 / (M : ℝ) * (2 + p))
      = M * rep (q.1 - (((a₀ + j * (1 / (M : ℝ)) : ℝ)) : AddCircle (1 : ℝ))) + 2 + p := by
    rw [mul_add, ← mul_assoc, hML]
    ring
  have hyy : y = (y.1, y.2) := rfl
  unfold autoRun
  rw [hdet, ← hy]
  cases b
  · -- `No`
    obtain ⟨h1, -⟩ : rep (q.1 - (((a₀ + j * (1 / (M : ℝ)) : ℝ)) : AddCircle (1 : ℝ)))
        ∈ Ioc 0 (1 / (M : ℝ) * (1 - p) - ε) ∧ rep q.2 ∈ Ioc (0 : ℝ) (1 / 32) := hq
    have hb1 := mul_le_mul_of_nonneg_left hm.1 hMpos.le
    have hb2 := mul_le_mul_of_nonneg_left h1.2 hMpos.le
    rw [mul_sub, ← mul_assoc, hML] at hb2
    have hgap : gapCut M ε < -reuseGap M a₀ (y.1, y.2) := by
      rw [hgapeq]
      exact sq_sin_lt_gap_no (mul_pos hMpos hε0) hp0.le 2 (by rw [hV]; push_cast; linarith)
        (by rw [hV]; push_cast; linarith)
    have hqN : rep ((binaryFlow (bitProj (factorYes (s.1 0))) rampF_periodic contDiff_rampF
        (1 / (M : ℝ)) (s.2, q)).2.1 - (((a₀ + j * (1 / (M : ℝ)) : ℝ)) : AddCircle (1 : ℝ)))
        ∈ Ioc (2 * (1 / (M : ℝ))) (3 * (1 / (M : ℝ)) - ε) := by
      rw [← hy, hr]
      exact ⟨by nlinarith, by nlinarith [h1.2]⟩
    rw [reusedProtocol_no_apply hP hSy hSn hSnn hL hε0 hε _ s.2 q hqN, ← hy,
      reuseFlow_of_closed (contDiff_lowInd δ) M a₀ hκ (z := y)
        (by rw [hyy]; linarith) Real.pi_pos.le, hyy]
    exact reuseFlow_high_of_open h02 h01 h12.symm M a₀ hκ hδ (by linarith)
      (by rw [hE, hw1]; linarith) (by rw [hE, hE, hw0, hw2]; linarith) hSn hSnn
      (by unfold otherMat; rw [factorSwap_no_eq])
  · -- `Yes`
    obtain ⟨h1, -⟩ : rep (q.1 - (((a₀ + j * (1 / (M : ℝ)) : ℝ)) : AddCircle (1 : ℝ)))
        ∈ Ioc (1 / (M : ℝ) * (1 - p) + ε) (1 / (M : ℝ))
          ∧ rep q.2 ∈ Ioc (0 : ℝ) (1 / 32) := hq
    have hb1 := mul_le_mul_of_nonneg_left h1.1.le hMpos.le
    have hb2 := mul_le_mul_of_nonneg_left hm.2 hMpos.le
    rw [mul_add, ← mul_assoc, hML] at hb1
    rw [mul_sub, hML] at hb2
    have hgap : gapCut M ε < reuseGap M a₀ (y.1, y.2) := by
      rw [hgapeq]
      exact sq_sin_lt_gap_yes (mul_pos hMpos hε0) hp1'.le 3 (by rw [hV]; push_cast; linarith)
        (by rw [hV]; push_cast; linarith)
    have hqY : rep ((binaryFlow (bitProj (factorYes (s.1 0))) rampF_periodic contDiff_rampF
        (1 / (M : ℝ)) (s.2, q)).2.1 - (((a₀ + j * (1 / (M : ℝ)) : ℝ)) : AddCircle (1 : ℝ)))
        ∈ Ioc (3 * (1 / (M : ℝ)) + ε) (4 * (1 / (M : ℝ))) := by
      rw [← hy, hr]
      exact ⟨by nlinarith [h1.1], by nlinarith [h1.2]⟩
    have hwx : expectation (bitProj weightTwo) (exchangeU hSy hSyy • y.1)
        = expectation (bitProj weightTwo) y.1 := by
      rw [expectation_exchange hSy hSyy, permMatrix_mul_bitProj_mul
        (factorSwap_factorSwap (s.1 0) (s.1 1)) (factorSwap_mem_weightTwo (s.1 0) (s.1 1))]
    have hstageY : reuseFlow (contDiff_lowInd δ) M a₀ (gapCut M ε) 1 Real.pi y
        = (exchangeU hSy hSyy • y.1, y.2) := by
      rw [hyy]
      exact reuseFlow_low_of_open h01 h02 h12 M a₀ hκ hδ (by linarith)
        (by rw [hE, hw2]; linarith) (by rw [hE, hE, hw0, hw1]; linarith) hSy hSyy
        (by unfold otherMat; rw [factorSwap_yes_eq])
    rw [reusedProtocol_yes_apply hP hSy hSyy hSn hL hε0 hε _ s.2 q hqY, ← hy, hstageY]
    exact reuseFlow_of_closed (contDiff_highInd δ) M a₀ hκ
      (by rw [reuseGap_congr M a₀ y.2 hwx]; linarith) Real.pi_pos.le

/-! ### The same three energies for every run -/

/-- **A realised history of the reused pointer with the second margin**: every run outside its
corridor, and the first angle read from the turn in `[ε, L − ε]`. -/
def autoHistory (L ε : ℝ) : (n : ℕ) → ℝ → ChainState → KTorus → (Fin n → Bool) → Prop
  | 0, _, _, _, _ => True
  | n + 1, a, s, q, b =>
      (q.1 - ((a : ℝ) : AddCircle (1 : ℝ)), q.2) ∈ chainBranch L ε s (b 0)
      ∧ rep (q.1 - ((a : ℝ) : AddCircle (1 : ℝ))) ∈ Icc ε (L - ε)
      ∧ autoHistory L ε n (a + 2 * L + cond (b 0) L 0) (reusedStep L ε a s q)
          (reusedPointer L ε a s q) (Fin.tail b)

/-- Such a history is a realised history of `ReusedPointer.lean`. -/
theorem reusedHistory_of_autoHistory {L ε : ℝ} :
    ∀ (n : ℕ) (a : ℝ) (s : ChainState) (q : KTorus) (b : Fin n → Bool),
      autoHistory L ε n a s q b → reusedHistory L ε n a s q b
  | 0, _, _, _, _, _ => trivial
  | n + 1, _, _, _, b, ⟨hq, _, hrest⟩ =>
    ⟨hq, reusedHistory_of_autoHistory n _ _ _ (Fin.tail b) hrest⟩

/-- **The state of the chain after `n` runs of the reused pointer**, for the outcomes `b`. -/
def reusedState (L ε : ℝ) : (n : ℕ) → ℝ → ChainState → KTorus → (Fin n → Bool) → ChainState
  | 0, _, s, _, _ => s
  | n + 1, a, s, q, b =>
      reusedState L ε n (a + 2 * L + cond (b 0) L 0) (reusedStep L ε a s q)
        (reusedPointer L ε a s q) (Fin.tail b)

/-- ★★★ **The same three energies do every run of a history.** From a calibrated state with
`δ < p < 1 − δ` and a pointer that realises the outcomes `b` with the second margin, `n`
applications of `autoRun` give the carrier and the pointer that `n` runs of
`ReusedPointer.lean` give. The turns and the roles of those runs are chosen from the records;
`autoRun` does not mention them. -/
theorem autoRun_iterate {M : ℕ} (hM : 8 < M) {ε δ p : ℝ} (hε0 : 0 < ε) (hδ : 0 < δ)
    (hpδ : δ < p) (hp1 : p < 1 - δ) (a₀ : ℝ) :
    ∀ (n : ℕ) (j : ℤ) (s : ChainState) (q : KTorus) (b : Fin n → Bool),
      ChainHolds ![p, 1, 0] s →
      autoHistory (1 / (M : ℝ)) ε n (a₀ + j * (1 / (M : ℝ))) s q b →
      (autoRun M a₀ ε δ)^[n] (s.2, q)
        = ((reusedState (1 / (M : ℝ)) ε n (a₀ + j * (1 / (M : ℝ))) s q b).2,
            reusedFinal (1 / (M : ℝ)) ε n (a₀ + j * (1 / (M : ℝ))) s q b)
  | 0, _, _, _, _, _, _ => rfl
  | n + 1, j, s, q, b, h, ⟨hq, hm, hrest⟩ => by
    have hMr : (8 : ℝ) < M := by exact_mod_cast hM
    have hL0 : (0 : ℝ) < 1 / (M : ℝ) := by positivity
    have hL : (1 : ℝ) / M < 1 / 8 := by
      rw [div_lt_div_iff₀ (by linarith) (by norm_num)]
      linarith
    have hε : ε < 1 / (M : ℝ) := by linarith [hm.1, hm.2]
    have hturn : ∀ c : Bool, a₀ + j * (1 / (M : ℝ)) + 2 * (1 / (M : ℝ)) + cond c (1 / (M : ℝ)) 0
        = a₀ + ((j + 2 + cond c 1 0 : ℤ) : ℝ) * (1 / (M : ℝ)) := fun c => by
      cases c
      · simp only [Bool.cond_false]
        push_cast
        ring
      · simp only [Bool.cond_true]
        push_cast
        ring
    have hrun := autoRun_eq_reusedProtocol hM hε0 hδ hpδ hp1 a₀ j s h hq hm
    have hcal := (reusedRun_spec hL0 hL hε0 hε _ s h hq).1
    rw [hturn (b 0)] at hrest
    have ih := autoRun_iterate hM hε0 hδ hpδ hp1 a₀ n (j + 2 + cond (b 0) 1 0) _ _ (Fin.tail b)
      hcal hrest
    rw [Function.iterate_succ_apply, hrun]
    show (autoRun M a₀ ε δ)^[n]
        ((reusedStep (1 / (M : ℝ)) ε (a₀ + j * (1 / (M : ℝ))) s q).2,
          reusedPointer (1 / (M : ℝ)) ε (a₀ + j * (1 / (M : ℝ))) s q)
      = ((reusedState (1 / (M : ℝ)) ε n
            (a₀ + j * (1 / (M : ℝ)) + 2 * (1 / (M : ℝ)) + cond (b 0) (1 / (M : ℝ)) 0)
            (reusedStep (1 / (M : ℝ)) ε (a₀ + j * (1 / (M : ℝ))) s q)
            (reusedPointer (1 / (M : ℝ)) ε (a₀ + j * (1 / (M : ℝ))) s q) (Fin.tail b)).2,
          reusedFinal (1 / (M : ℝ)) ε n
            (a₀ + j * (1 / (M : ℝ)) + 2 * (1 / (M : ℝ)) + cond (b 0) (1 / (M : ℝ)) 0)
            (reusedStep (1 / (M : ℝ)) ε (a₀ + j * (1 / (M : ℝ))) s q)
            (reusedPointer (1 / (M : ℝ)) ε (a₀ + j * (1 / (M : ℝ))) s q) (Fin.tail b))
    rw [hturn (b 0)]
    exact ih

/-! ### The pointers of one run with the second margin -/

section OneRun

variable {L ε p : ℝ}

/-- The first angles, read from the turn, of the pointers of one run with the second margin. -/
def autoAngles (L ε p : ℝ) (b : Bool) : Set ℝ :=
  cond b (Ioc (L * (1 - p) + ε) (L - ε)) (Icc ε (L * (1 - p) - ε))

/-- **One run with the second margin**, as a condition on the pointer. -/
theorem autoHistory_one_iff (hL0 : 0 < L) (hL : L < 1 / 4) (hε0 : 0 < ε) (hp0 : 0 ≤ p)
    (hp1 : p ≤ 1) (a : ℝ) (s : ChainState) (h : ChainHolds ![p, 1, 0] s) (q : KTorus)
    (b : Fin 1 → Bool) :
    autoHistory L ε 1 a s q b
      ↔ rep (q.1 - ((a : ℝ) : AddCircle (1 : ℝ))) ∈ autoAngles L ε p (b 0)
        ∧ rep q.2 ∈ Ioc (0 : ℝ) (1 / 32) := by
  have h1 : 0 ≤ L * (1 - p) := mul_nonneg hL0.le (sub_nonneg.2 hp1)
  have h2 : L * (1 - p) ≤ L := by nlinarith
  show ((q.1 - ((a : ℝ) : AddCircle (1 : ℝ)), q.2) ∈ chainBranch L ε s (b 0)
      ∧ rep (q.1 - ((a : ℝ) : AddCircle (1 : ℝ))) ∈ Icc ε (L - ε) ∧ True) ↔ _
  rw [chainBranch_eq hL0 hL hε0.le s h (b 0)]
  generalize b 0 = c
  cases c
  · show ((rep (q.1 - ((a : ℝ) : AddCircle (1 : ℝ))) ∈ Ioc 0 (L * (1 - p) - ε)
          ∧ rep q.2 ∈ Ioc (0 : ℝ) (1 / 32))
        ∧ rep (q.1 - ((a : ℝ) : AddCircle (1 : ℝ))) ∈ Icc ε (L - ε) ∧ True)
      ↔ rep (q.1 - ((a : ℝ) : AddCircle (1 : ℝ))) ∈ Icc ε (L * (1 - p) - ε)
        ∧ rep q.2 ∈ Ioc (0 : ℝ) (1 / 32)
    constructor
    · rintro ⟨⟨i1, i2⟩, i3, -⟩
      exact ⟨⟨i3.1, i1.2⟩, i2⟩
    · rintro ⟨i1, i2⟩
      exact ⟨⟨⟨by linarith [i1.1], i1.2⟩, i2⟩, ⟨i1.1, by linarith [i1.2]⟩, trivial⟩
  · show ((rep (q.1 - ((a : ℝ) : AddCircle (1 : ℝ))) ∈ Ioc (L * (1 - p) + ε) L
          ∧ rep q.2 ∈ Ioc (0 : ℝ) (1 / 32))
        ∧ rep (q.1 - ((a : ℝ) : AddCircle (1 : ℝ))) ∈ Icc ε (L - ε) ∧ True)
      ↔ rep (q.1 - ((a : ℝ) : AddCircle (1 : ℝ))) ∈ Ioc (L * (1 - p) + ε) (L - ε)
        ∧ rep q.2 ∈ Ioc (0 : ℝ) (1 / 32)
    constructor
    · rintro ⟨⟨i1, i2⟩, i3, -⟩
      exact ⟨⟨i1.1, i3.2⟩, i2⟩
    · rintro ⟨i1, i2⟩
      exact ⟨⟨⟨i1.1, by linarith [i1.2]⟩, i2⟩, ⟨by linarith [i1.1], i1.2⟩, trivial⟩

/-- ★★ **The pointers of one run with the second margin have volume
`(L p − 2ε)/32` for `Yes` and `(L (1 − p) − 2ε)/32` for `No`.** Without the second margin the
volumes are `(L p − ε)/32` and `(L (1 − p) − ε)/32`. -/
theorem volume_autoHistory_one (hL0 : 0 < L) (hL : L < 1 / 4) (hε0 : 0 < ε) (hp0 : 0 ≤ p)
    (hp1 : p ≤ 1) (a : ℝ) (s : ChainState) (h : ChainHolds ![p, 1, 0] s) (b : Fin 1 → Bool) :
    volume {q : KTorus | autoHistory L ε 1 a s q b}
      = ENNReal.ofReal (cond (b 0) (L * p) (L * (1 - p)) - 2 * ε)
        * ENNReal.ofReal (1 / 32) := by
  have h1 : 0 ≤ L * (1 - p) := mul_nonneg hL0.le (sub_nonneg.2 hp1)
  have h2 : L * (1 - p) ≤ L := by nlinarith
  have hset : {q : KTorus | autoHistory L ε 1 a s q b}
      = (fun q : KTorus => q + ((-((a : ℝ) : AddCircle (1 : ℝ)), 0) : KTorus))
        ⁻¹' ((rep ⁻¹' autoAngles L ε p (b 0)) ×ˢ (rep ⁻¹' Ioc (0 : ℝ) (1 / 32))) := by
    ext q
    have e : q + ((-((a : ℝ) : AddCircle (1 : ℝ)), 0) : KTorus)
        = (q.1 - ((a : ℝ) : AddCircle (1 : ℝ)), q.2) :=
      Prod.ext (sub_eq_add_neg _ _).symm (add_zero _)
    show autoHistory L ε 1 a s q b
      ↔ q + ((-((a : ℝ) : AddCircle (1 : ℝ)), 0) : KTorus)
        ∈ (rep ⁻¹' autoAngles L ε p (b 0)) ×ˢ (rep ⁻¹' Ioc (0 : ℝ) (1 / 32))
    rw [e]
    exact autoHistory_one_iff hL0 hL hε0 hp0 hp1 a s h q b
  have hmeas : MeasurableSet (autoAngles L ε p (b 0)) := by
    unfold autoAngles
    cases b 0
    · exact measurableSet_Icc
    · exact measurableSet_Ioc
  have hsub : autoAngles L ε p (b 0) ⊆ Ioc (0 : ℝ) 1 := fun θ hθ => by
    unfold autoAngles at hθ
    cases hb : b 0 <;> rw [hb] at hθ
    · exact ⟨by linarith [hθ.1], by linarith [hθ.2]⟩
    · exact ⟨by linarith [hθ.1], by linarith [hθ.2]⟩
  have hvol : volume (autoAngles L ε p (b 0))
      = ENNReal.ofReal (cond (b 0) (L * p) (L * (1 - p)) - 2 * ε) := by
    unfold autoAngles
    cases b 0
    · show volume (Icc ε (L * (1 - p) - ε)) = ENNReal.ofReal (L * (1 - p) - 2 * ε)
      rw [Real.volume_Icc]
      congr 1
      ring
    · show volume (Ioc (L * (1 - p) + ε) (L - ε)) = ENNReal.ofReal (L * p - 2 * ε)
      rw [Real.volume_Ioc]
      congr 1
      ring
  rw [hset, measure_preimage_add_right, Measure.volume_eq_prod, Measure.prod_prod,
    volume_rep_preimage hmeas, Set.inter_eq_self_of_subset_left hsub, hvol,
    volume_rep_preimage_Ioc le_rfl (by norm_num : (1 / 32 : ℝ) ≤ 1), sub_zero]

end OneRun

end CSD.RecordLayer
