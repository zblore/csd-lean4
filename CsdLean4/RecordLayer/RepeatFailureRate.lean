/-
Copyright (c) 2026 Zayn Blore. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zayn Blore
-/
module

public import CsdLean4.RecordLayer.BinaryMeasurementTradeoff

/-!
# RecordLayer/RepeatFailureRate: the repeat fails on a set of volume exactly `ε / 32`

**TERM-SCOPE(Hamiltonian)** — this module uses the *restricted* sense of "Hamiltonian";
`specs/TERMS.md` records what is backed and what is not.

**Category:** 7-SigmaLayer (dynamical measurement). The author's programme of 2026-12-13
("Physical origin of quantum measurement"), Task 6. BACKLOG #445.

`BinaryMeasurementTradeoff.lean` bounds the failure volume of the protocol of
`RepeatableBinaryMeasurement.lean` by `0 < · ≤ 2ε / 32`, the lower bound with no rate. This
module computes the carrier that the two exchanges leave for a pointer inside the rise of the
control, and closes the gap for the system with two registers.

## Main results

* `repeatProtocol_fst` — the carrier after the protocol, for every pointer: the two exchange
  unitaries at the control values of the record angle, applied to the detector's carrier.
* ★★ `repeatFailure_subset_rise`, `volume_repeatFailure_le_rise` — for every `P`, `S_y`, `S_n`
  with calibrated registers: the repeat fails only for pointers left strictly inside the rise
  `(3L − ε/2, 3L + ε/2)` of the control, so the failure volume is at most `ε / 32` (half the
  earlier bound).
* ★★ `repeatResponse_mem_Ioo_threeQubit` — for the system with two registers and every
  `p ∈ [0, 1]`: a pointer left strictly inside the rise gives a response strictly between `0`
  and `1`.
* ★★★ `repeatFailure_threeQubit_eq` — the failure set is exactly the ready pairs left strictly
  inside the rise.
* ★★★ `volume_repeatFailure_threeQubit` — **the rate**: when the rise fits inside both branches
  (`ε/2 ≤ L p`, `ε/2 ≤ L (1 − p)`), the failure volume is exactly `ε / 32`.

## Exact scope

* **Proved.** The upper bound `ε / 32` for the whole family. The equality `ε / 32` for the
  system `ℂ⁸` with `P` "the system is `1`", the two exchanges of the system with the registers
  and the carrier `regRay`. The failure volume is linear in `ε`, with constant `1/32`, the width
  of the ready interval of the second angle.
* **Constructed.** Nothing new: the protocol, the control and the carrier are those of the
  earlier modules.
* **Calibrated.** The detector (UA-24) and the registers, as before. The weight is not derived:
  Posit 1 stands.
* **Not proved.** The value of the response inside the rise is not computed, only that it is
  strictly between `0` and `1`. The equality is for this control, whose rise has width `ε`; a
  lower bound for every control, or for every apparatus, is not proved. When the rise does not
  fit inside a branch the failure volume is smaller and is not computed.

## References

`RecordLayer/BinaryMeasurementTradeoff.lean` (`repeatFailure`, `repeatResponse`,
`volume_repeatFailure_le`, `volume_repeatFailure_pos`);
`RecordLayer/RepeatableBinaryMeasurement.lean` (`repeatProtocol`, `exchangeCtrl`);
`RecordLayer/PointerControlledExchange.lean` (`exp_smul_exchangeQ_mulVec`, `exchangeFlow_apply`);
`RecordLayer/RepeatableBinaryInstance.lean` (`regRay`, `swapSY`, `swapSN`);
`specs/unified-record-spacetime-plan.md` (UA-24); `specs/BACKLOG.md` #445; `specs/future-work.md`.
-/

@[expose] public section

noncomputable section

open Projectivization MeasureTheory Set Filter CSD.LF4
open scoped Manifold ContDiff LinearAlgebra.Projectivization Matrix.Norms.L2Operator Topology
open scoped Matrix

namespace CSD.RecordLayer

/-! ### The control strictly inside its rise, and the phases -/

/-- The control is strictly between `0` and `1` strictly inside its rise. -/
theorem exchangeCtrl_mem_Ioo {u w x : ℝ} (hu : 0 ≤ u) (hw2 : w ≤ 1 / 2) (hx : x ∈ Ioo u w) :
    exchangeCtrl u w x ∈ Ioo (0 : ℝ) 1 := by
  have h1 := cos_two_pi_lt hu hx.1 (hx.2.le.trans hw2)
  have h2 := cos_two_pi_lt (hu.trans hx.1.le) hx.2 hw2
  have hden : 0 < Real.cos (2 * Real.pi * u) - Real.cos (2 * Real.pi * w) := by linarith
  refine ⟨Real.smoothTransition.pos_of_pos (div_pos (by linarith) hden),
    Real.smoothTransition.lt_one_of_lt_one ?_⟩
  rw [div_lt_one hden]
  linarith

/-- For `0 < c < 1` the phase `exp(−iπc)` is neither `1` nor `−1`. -/
theorem exp_neg_pi_mul_I_ne {c : ℝ} (hc : c ∈ Ioo (0 : ℝ) 1) :
    Complex.exp (-((Real.pi : ℂ) * (c : ℂ)) * Complex.I) ≠ 1
      ∧ Complex.exp (-((Real.pi : ℂ) * (c : ℂ)) * Complex.I) ≠ -1 := by
  have hπ := Real.pi_pos
  have hre : (Complex.exp (-((Real.pi : ℂ) * (c : ℂ)) * Complex.I)).re
      = Real.cos (Real.pi * c) := by
    rw [show -((Real.pi : ℂ) * (c : ℂ)) * Complex.I = ((-(Real.pi * c) : ℝ) : ℂ) * Complex.I by
      push_cast; ring, Complex.exp_ofReal_mul_I_re, Real.cos_neg]
  have hlt : Real.cos (Real.pi * c) < 1 := by
    have h := Real.cos_lt_cos_of_nonneg_of_le_pi (le_refl (0 : ℝ))
      (by nlinarith [hc.2] : Real.pi * c ≤ Real.pi) (by nlinarith [hc.1] : 0 < Real.pi * c)
    rwa [Real.cos_zero] at h
  have hgt : -1 < Real.cos (Real.pi * c) := by
    have h := Real.cos_lt_cos_of_nonneg_of_le_pi (by nlinarith [hc.1] : 0 ≤ Real.pi * c)
      (le_refl Real.pi) (by nlinarith [hc.2] : Real.pi * c < Real.pi)
    rwa [Real.cos_pi] at h
  constructor
  · intro h
    rw [h, Complex.one_re] at hre
    linarith
  · intro h
    rw [h, Complex.neg_re, Complex.one_re] at hre
    linarith

/-! ### Diagonal projectors on a representative -/

section General

variable {N : ℕ}

/-- A component inside `A` gives the diagonal projector a positive expectation. -/
theorem expectation_bitProj_pos (A : Finset (Fin (N + 1))) (ψ : EuclideanSpace ℂ (Fin (N + 1)))
    (hψ : ψ ≠ 0) {i : Fin (N + 1)} (hi : i ∈ A) (hne : ψ i ≠ 0) :
    0 < expectation (bitProj A) (mk ℂ ψ hψ) := by
  rw [expectation_bitProj_mk]
  refine div_pos ?_ (pow_pos (norm_pos_iff.2 hψ) 2)
  refine lt_of_lt_of_le ?_ (Finset.single_le_sum
    (f := fun j => if j ∈ A then ‖ψ j‖ ^ 2 else 0)
    (fun j _ => by split_ifs <;> positivity) (Finset.mem_univ i))
  simp only [hi, ↓reduceIte]
  exact pow_pos (norm_pos_iff.2 hne) 2

/-- A component outside `A` keeps the expectation of the diagonal projector below `1`. -/
theorem expectation_bitProj_lt_one (A : Finset (Fin (N + 1)))
    (ψ : EuclideanSpace ℂ (Fin (N + 1))) (hψ : ψ ≠ 0) {i : Fin (N + 1)} (hi : i ∉ A)
    (hne : ψ i ≠ 0) : expectation (bitProj A) (mk ℂ ψ hψ) < 1 := by
  rw [expectation_bitProj_mk, div_lt_one (pow_pos (norm_pos_iff.2 hψ) 2),
    EuclideanSpace.norm_sq_eq]
  refine Finset.sum_lt_sum (fun j _ => ?_) ⟨i, Finset.mem_univ i, ?_⟩
  · split_ifs
    · exact le_rfl
    · positivity
  · simp only [hi, ↓reduceIte]
    exact pow_pos (norm_pos_iff.2 hne) 2

/-- Where the diagonal projector has expectation `0` the components inside `A` vanish. -/
theorem eq_zero_of_expectation_bitProj_eq_zero (A : Finset (Fin (N + 1)))
    (ψ : EuclideanSpace ℂ (Fin (N + 1))) (hψ : ψ ≠ 0)
    (h : expectation (bitProj A) (mk ℂ ψ hψ) = 0) {i : Fin (N + 1)} (hi : i ∈ A) : ψ i = 0 := by
  by_contra hne
  exact (expectation_bitProj_pos A ψ hψ hi hne).ne' h

/-- **A partial exchange on a representative.** The exchange unitary of a permutation of the
basis vectors, at the control value `c` of the angle `θ` and the time `π`, takes the ray of `ψ` to
the ray of a vector with the components
`(ψ i + ψ (σ i))/2 + exp(−iπc) (ψ i − ψ (σ i))/2`. -/
theorem exchangeUnitary_smul_mk {σ : Equiv.Perm (Fin (N + 1))} (hσ : ∀ i, σ (σ i) = i)
    {g : ℝ → ℝ} (hg : Function.Periodic g 1) (θ : AddCircle (1 : ℝ))
    (ψ : EuclideanSpace ℂ (Fin (N + 1))) (hψ : ψ ≠ 0) :
    ∃ (φ : EuclideanSpace ℂ (Fin (N + 1))) (hφ : φ ≠ 0),
      Matrix.schrodingerUnitary (coupledMatrix_isHermitian Matrix.isHermitian_zero
          (exchangeQ_isHermitian (permMatrix_isHermitian hσ)) hg θ) Real.pi • mk ℂ ψ hψ
        = mk ℂ φ hφ
      ∧ ∀ i, φ i = (1 / 2 : ℂ) * (ψ i + ψ (σ i))
          + Complex.exp (-((Real.pi : ℂ) * ((hg.lift θ : ℝ) : ℂ)) * Complex.I)
            * ((1 / 2 : ℂ) * (ψ i - ψ (σ i))) := by
  refine ⟨_, _, Matrix.UnitaryGroup.smul_mk_eq_mk _ ψ hψ, fun i => ?_⟩
  show ((Matrix.schrodingerUnitary (coupledMatrix_isHermitian Matrix.isHermitian_zero
      (exchangeQ_isHermitian (permMatrix_isHermitian hσ)) hg θ) Real.pi :
        Matrix (Fin (N + 1)) (Fin (N + 1)) ℂ) *ᵥ WithLp.ofLp ψ) i = _
  have e : Real.pi • ((-Complex.I) • coupledMatrix 0 (exchangeQ (σ.permMatrix ℂ)) hg θ)
      = (-((Real.pi : ℂ) * ((hg.lift θ : ℝ) : ℂ)) * Complex.I) • exchangeQ (σ.permMatrix ℂ) := by
    rw [coupledMatrix, zero_add, ← Complex.coe_smul, smul_smul, smul_smul]
    congr 1
    ring
  rw [schrodingerUnitary_val, e, exp_smul_exchangeQ_mulVec (permMatrix_mul_self hσ),
    Matrix.permMatrix_mulVec, ← Complex.exp_eq_exp_ℂ]
  simp only [Pi.add_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul, Function.comp_apply]

end General

/-! ### The carrier after the protocol -/

section Protocol

variable {N : ℕ} {P Sy Sn : Matrix (Fin (N + 1)) (Fin (N + 1)) ℂ}

/-- **The carrier after the protocol**, for every pointer: the two exchange unitaries at the
control values of the record angle, applied to the carrier that the detector leaves. -/
theorem repeatProtocol_fst (hSy : Sy.IsHermitian) (hSn : Sn.IsHermitian) (L ε : ℝ)
    (x : CPN (N + 1)) (q : KTorus) :
    (repeatProtocol P Sy Sn L ε (x, q)).1
      = Matrix.schrodingerUnitary (coupledMatrix_isHermitian Matrix.isHermitian_zero
          (exchangeQ_isHermitian hSn) (exchangeCtrlNeg_periodic (3 * L - ε / 2) (3 * L + ε / 2))
          (binaryFlow P rampF_periodic contDiff_rampF L (x, q)).2.1) Real.pi
        • (Matrix.schrodingerUnitary (coupledMatrix_isHermitian Matrix.isHermitian_zero
          (exchangeQ_isHermitian hSy) (exchangeCtrl_periodic (3 * L - ε / 2) (3 * L + ε / 2))
          (binaryFlow P rampF_periodic contDiff_rampF L (x, q)).2.1) Real.pi
        • (binaryFlow P rampF_periodic contDiff_rampF L (x, q)).1) := by
  set y := binaryFlow P rampF_periodic contDiff_rampF L (x, q) with hy
  have hyy : y = (y.1, y.2) := rfl
  unfold repeatProtocol
  rw [← hy, hyy, exchangeFlow_apply hSy _ _ Real.pi y.1 y.2, exchangeFlow_apply hSn]

/-- **Control open: the `Yes` exchange is exact.** Where the control is `1` at the record angle,
the final carrier has `⟨P⟩ = ⟨S_y P S_y⟩` of the carrier on entry. -/
theorem expectation_repeatProtocol_of_ctrl_one (hP : P.IsHermitian) (hSy : Sy.IsHermitian)
    (hSyy : Sy * Sy = 1) (hSn : Sn.IsHermitian)
    (hcomm : Sy * P * Sy * P = P * (Sy * P * Sy)) (L ε : ℝ) (x : CPN (N + 1)) (q : KTorus)
    (h1 : exchangeCtrl (3 * L - ε / 2) (3 * L + ε / 2)
      (rep (binaryFlow P rampF_periodic contDiff_rampF L (x, q)).2.1) = 1) :
    expectation P (repeatProtocol P Sy Sn L ε (x, q)).1 = expectation (Sy * P * Sy) x := by
  have hY : Matrix.schrodingerUnitary (coupledMatrix_isHermitian Matrix.isHermitian_zero
      (exchangeQ_isHermitian hSy) (exchangeCtrl_periodic (3 * L - ε / 2) (3 * L + ε / 2))
      (binaryFlow P rampF_periodic contDiff_rampF L (x, q)).2.1) Real.pi = exchangeU hSy hSyy :=
    schrodingerUnitary_exchangeQ_pi hSy hSyy _ (by simp [coupledMatrix, lift_eq_rep, h1])
  have hN : Matrix.schrodingerUnitary (coupledMatrix_isHermitian Matrix.isHermitian_zero
      (exchangeQ_isHermitian hSn) (exchangeCtrlNeg_periodic (3 * L - ε / 2) (3 * L + ε / 2))
      (binaryFlow P rampF_periodic contDiff_rampF L (x, q)).2.1) Real.pi = 1 :=
    schrodingerUnitary_of_eq_zero _
      (by simp [coupledMatrix, lift_eq_rep, exchangeCtrlNeg, h1]) Real.pi
  rw [repeatProtocol_fst hSy hSn, hY, hN, one_smul, expectation_exchange hSy hSyy,
    binaryFlow_apply hP rampF_periodic contDiff_rampF L x q]
  exact expectation_binaryOrbit_of_commute (isHermitian_exchange_conj hSy hP) hcomm hP
    rampF_periodic q.2 x L

/-- **Control closed: the `No` exchange is exact.** Where the control is `0` at the record
angle, the final carrier has `⟨P⟩ = ⟨S_n P S_n⟩` of the carrier on entry. -/
theorem expectation_repeatProtocol_of_ctrl_zero (hP : P.IsHermitian) (hSy : Sy.IsHermitian)
    (hSn : Sn.IsHermitian) (hSnn : Sn * Sn = 1)
    (hcomm : Sn * P * Sn * P = P * (Sn * P * Sn)) (L ε : ℝ) (x : CPN (N + 1)) (q : KTorus)
    (h0 : exchangeCtrl (3 * L - ε / 2) (3 * L + ε / 2)
      (rep (binaryFlow P rampF_periodic contDiff_rampF L (x, q)).2.1) = 0) :
    expectation P (repeatProtocol P Sy Sn L ε (x, q)).1 = expectation (Sn * P * Sn) x := by
  have hY : Matrix.schrodingerUnitary (coupledMatrix_isHermitian Matrix.isHermitian_zero
      (exchangeQ_isHermitian hSy) (exchangeCtrl_periodic (3 * L - ε / 2) (3 * L + ε / 2))
      (binaryFlow P rampF_periodic contDiff_rampF L (x, q)).2.1) Real.pi = 1 :=
    schrodingerUnitary_of_eq_zero _ (by simp [coupledMatrix, lift_eq_rep, h0]) Real.pi
  have hN : Matrix.schrodingerUnitary (coupledMatrix_isHermitian Matrix.isHermitian_zero
      (exchangeQ_isHermitian hSn) (exchangeCtrlNeg_periodic (3 * L - ε / 2) (3 * L + ε / 2))
      (binaryFlow P rampF_periodic contDiff_rampF L (x, q)).2.1) Real.pi = exchangeU hSn hSnn :=
    schrodingerUnitary_exchangeQ_pi hSn hSnn _
      (by simp [coupledMatrix, lift_eq_rep, exchangeCtrlNeg, h0])
  rw [repeatProtocol_fst hSy hSn, hY, hN, one_smul, expectation_exchange hSn hSnn,
    binaryFlow_apply hP rampF_periodic contDiff_rampF L x q]
  exact expectation_binaryOrbit_of_commute (isHermitian_exchange_conj hSn hP) hcomm hP
    rampF_periodic q.2 x L

/-- ★★ **The repeat fails only strictly inside the rise of the control.** -/
theorem repeatFailure_subset_rise (hP : P.IsHermitian) (hPP : P * P = P)
    (hSy : Sy.IsHermitian) (hSyy : Sy * Sy = 1) (hSn : Sn.IsHermitian) (hSnn : Sn * Sn = 1)
    (hcy : Sy * P * Sy * P = P * (Sy * P * Sy)) (hcn : Sn * P * Sn * P = P * (Sn * P * Sn))
    {L ε : ℝ} (hL0 : 0 < L) (hL : L < 1 / 8) (hε0 : 0 < ε) (hε : ε < L) (x : CPN (N + 1))
    (hcaly : expectation (Sy * P * Sy) x = 1) (hcaln : expectation (Sn * P * Sn) x = 0) :
    repeatFailure P Sy Sn L ε x ⊆ {q : KTorus | q ∈ binaryReady L
      ∧ rep (binaryFlow P rampF_periodic contDiff_rampF L (x, q)).2.1
        ∈ Ioo (3 * L - ε / 2) (3 * L + ε / 2)} := by
  have hL4 : L < 1 / 4 := by linarith
  have hu : (0 : ℝ) ≤ 3 * L - ε / 2 := by linarith
  have huw : 3 * L - ε / 2 < 3 * L + ε / 2 := by linarith
  have hw2 : 3 * L + ε / 2 ≤ 1 / 2 := by linarith
  rintro q ⟨hq, hy, hn⟩
  refine ⟨hq, ?_⟩
  by_contra hc
  rcases binaryFlow_mem_no_or_yes hP hPP rampF_periodic contDiff_rampF rampF_hramp hL0 hL4 x hq
    with h | h
  · by_cases hle : rep (binaryFlow P rampF_periodic contDiff_rampF L (x, q)).2.1
        ≤ 3 * L - ε / 2
    · exact hn ⟨h, (expectation_repeatProtocol_of_ctrl_zero hP hSy hSn hSnn hcn L ε x q
        (exchangeCtrl_eq_zero huw hw2 (by linarith [h.1]) hle)).trans hcaln⟩
    · exact hc ⟨not_le.1 hle, by linarith [h.2]⟩
  · by_cases hle : 3 * L + ε / 2
        ≤ rep (binaryFlow P rampF_periodic contDiff_rampF L (x, q)).2.1
    · exact hy ⟨h, (expectation_repeatProtocol_of_ctrl_one hP hSy hSyy hSn hcy L ε x q
        (exchangeCtrl_eq_one hu huw hle (by linarith [h.2]))).trans hcaly⟩
    · exact hc ⟨by linarith [h.1], not_le.1 hle⟩

/-- ★★ **The failure volume is at most `ε / 32`**, for every `P`, `S_y`, `S_n` with calibrated
registers. -/
theorem volume_repeatFailure_le_rise (hP : P.IsHermitian) (hPP : P * P = P)
    (hSy : Sy.IsHermitian) (hSyy : Sy * Sy = 1) (hSn : Sn.IsHermitian) (hSnn : Sn * Sn = 1)
    (hcy : Sy * P * Sy * P = P * (Sy * P * Sy)) (hcn : Sn * P * Sn * P = P * (Sn * P * Sn))
    {L ε : ℝ} (hL0 : 0 < L) (hL : L < 1 / 8) (hε0 : 0 < ε) (hε : ε < L) (x : CPN (N + 1))
    (hcaly : expectation (Sy * P * Sy) x = 1) (hcaln : expectation (Sn * P * Sn) x = 0) :
    volume (repeatFailure P Sy Sn L ε x) ≤ ENNReal.ofReal ε * ENNReal.ofReal (1 / 32) := by
  have hL4 : L < 1 / 4 := by linarith
  have hsub : repeatFailure P Sy Sn L ε x
      ⊆ (rep ⁻¹' Ioc (L * (1 - expectation P x) - ε / 2) (L * (1 - expectation P x) + ε / 2))
          ×ˢ (rep ⁻¹' Ioc (0 : ℝ) (1 / 32)) := by
    intro q hqf
    obtain ⟨hq, hc⟩ := repeatFailure_subset_rise hP hPP hSy hSyy hSn hSnn hcy hcn hL0 hL hε0 hε x
      hcaly hcaln hqf
    rw [rep_binaryFlow hP hPP rampF_periodic contDiff_rampF rampF_hramp hL0 hL4 x hq] at hc
    exact ⟨⟨by linarith [hc.1], by linarith [hc.2]⟩, hq.2⟩
  refine (measure_mono hsub).trans ?_
  rw [Measure.volume_eq_prod, Measure.prod_prod,
    volume_repPreimage le_rfl (by norm_num) (by norm_num), sub_zero]
  refine mul_le_mul_left ((volume_rep_preimage_Ioc_le _ _).trans (le_of_eq ?_)) _
  congr 1
  ring

end Protocol

/-! ### The volume of an open interval of representatives -/

/-- The representatives in an open interval inside `[0, 1]` have the volume of its length. -/
theorem volume_repPreimage_Ioo {a b : ℝ} (h0 : 0 ≤ a) (hab : a ≤ b) (hb : b ≤ 1) :
    (volume : Measure (AddCircle (1 : ℝ))) (rep ⁻¹' Ioo a b) = ENNReal.ofReal (b - a) := by
  refine le_antisymm ?_ ?_
  · rw [← volume_repPreimage h0 hab hb]
    exact measure_mono (preimage_mono Ioo_subset_Ioc_self)
  · have hpt : (volume : Measure (AddCircle (1 : ℝ))) (rep ⁻¹' {b}) = 0 := by
      rw [volume_rep_preimage (measurableSet_singleton b)]
      exact measure_mono_null inter_subset_left Real.volume_singleton
    have hsub : rep ⁻¹' Ioc a b ⊆ rep ⁻¹' Ioo a b ∪ rep ⁻¹' {b} := fun θ hθ => by
      have h : rep θ ∈ Ioc a b := hθ
      rcases h.2.eq_or_lt with he | hlt
      · exact Or.inr he
      · exact Or.inl ⟨h.1, hlt⟩
    calc ENNReal.ofReal (b - a) = volume (rep ⁻¹' Ioc a b) := (volume_repPreimage h0 hab hb).symm
      _ ≤ volume (rep ⁻¹' Ioo a b ∪ rep ⁻¹' {b}) := measure_mono hsub
      _ ≤ volume (rep ⁻¹' Ioo a b) + volume (rep ⁻¹' {b}) := measure_union_le _ _
      _ = volume (rep ⁻¹' Ioo a b) := by rw [hpt, add_zero]

/-! ### The system with two registers -/

section ThreeQubit

/-- The indices other than `2` and `6`: where the calibrated carrier has no component. -/
def regOff : Finset (Fin (7 + 1)) := {0, 1, 3, 4, 5, 7}

theorem mem_regOff_or : ∀ i : Fin (7 + 1), i ∈ regOff ∨ i = 2 ∨ i = 6 := by decide

/-- The calibrated carrier has no weight off the indices `2` and `6`. -/
theorem expectation_regOff_regRay {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) :
    expectation (bitProj regOff) (regRay hp0 hp1) = 0 := by
  rw [regRay, expectation_bitProj_mk, norm_regVec_sq hp0 hp1, div_one]
  simp only [norm_regVec_apply_sq hp0 hp1]
  refine (Fin.sum_univ_eight _).trans ?_
  simp [regOff]

/-- ★ **Two partial exchanges on a vector supported on the indices `2` and `6`.** With both
controls strictly between `0` and `1`, the ray that the exchanges leave has `⟨P⟩` strictly
between `0` and `1`. -/
theorem expectation_partialExchange_mem_Ioo {u w : ℝ} (θ : AddCircle (1 : ℝ))
    (hc : exchangeCtrl u w (rep θ) ∈ Ioo (0 : ℝ) 1)
    (ψ : EuclideanSpace ℂ (Fin (7 + 1))) (hψ : ψ ≠ 0) (hsupp : ∀ i ∈ regOff, ψ i = 0) :
    expectation (bitProj sysYes)
      (Matrix.schrodingerUnitary (coupledMatrix_isHermitian Matrix.isHermitian_zero
          (exchangeQ_isHermitian (permMatrix_isHermitian swapSN_swapSN))
          (exchangeCtrlNeg_periodic u w) θ) Real.pi
        • (Matrix.schrodingerUnitary (coupledMatrix_isHermitian Matrix.isHermitian_zero
          (exchangeQ_isHermitian (permMatrix_isHermitian swapSY_swapSY))
          (exchangeCtrl_periodic u w) θ) Real.pi • mk ℂ ψ hψ)) ∈ Ioo (0 : ℝ) 1 := by
  obtain ⟨χ, hχ, hχe, hχc⟩ := exchangeUnitary_smul_mk swapSY_swapSY (exchangeCtrl_periodic u w)
    θ ψ hψ
  obtain ⟨φ, hφ, hφe, hφc⟩ := exchangeUnitary_smul_mk swapSN_swapSN
    (exchangeCtrlNeg_periodic u w) θ χ hχ
  rw [hχe, hφe]
  rw [lift_eq_rep] at hχc hφc
  have hc' : exchangeCtrlNeg u w (rep θ) ∈ Ioo (0 : ℝ) 1 := by
    unfold exchangeCtrlNeg
    exact ⟨by linarith [hc.2], by linarith [hc.1]⟩
  obtain ⟨hE1, hE2⟩ := exp_neg_pi_mul_I_ne hc
  obtain ⟨hF1, hF2⟩ := exp_neg_pi_mul_I_ne hc'
  set E := Complex.exp (-((Real.pi : ℂ) * ((exchangeCtrl u w (rep θ) : ℝ) : ℂ)) * Complex.I)
  set F := Complex.exp (-((Real.pi : ℂ) * ((exchangeCtrlNeg u w (rep θ) : ℝ) : ℂ)) * Complex.I)
  have hEp : (1 : ℂ) + E ≠ 0 := fun h => hE2 (by linear_combination h)
  have hEm : (1 : ℂ) - E ≠ 0 := fun h => hE1 (by linear_combination -h)
  have hFp : (1 : ℂ) + F ≠ 0 := fun h => hF2 (by linear_combination h)
  have hFm : (1 : ℂ) - F ≠ 0 := fun h => hF1 (by linear_combination -h)
  have h0 := hsupp 0 (by decide)
  have h1 := hsupp 1 (by decide)
  have h3 := hsupp 3 (by decide)
  have h4 := hsupp 4 (by decide)
  have h5 := hsupp 5 (by decide)
  have s1 : swapSY 1 = 1 := by decide
  have s2 : swapSY 2 = 4 := by decide
  have s3 : swapSY 3 = 5 := by decide
  have s4 : swapSY 4 = 2 := by decide
  have s6 : swapSY 6 = 6 := by decide
  have n2 : swapSN 2 = 2 := by decide
  have n3 : swapSN 3 = 6 := by decide
  have n4 : swapSN 4 = 1 := by decide
  have n6 : swapSN 6 = 3 := by decide
  have χ1 : χ 1 = 0 := by rw [hχc, s1, h1]; ring
  have χ2 : χ 2 = (1 / 2 : ℂ) * (1 + E) * ψ 2 := by rw [hχc, s2, h4]; ring
  have χ3 : χ 3 = 0 := by rw [hχc, s3, h3, h5]; ring
  have χ4 : χ 4 = (1 / 2 : ℂ) * (1 - E) * ψ 2 := by rw [hχc, s4, h4]; ring
  have χ6 : χ 6 = ψ 6 := by rw [hχc, s6]; ring
  have φ2 : φ 2 = (1 / 2 : ℂ) * (1 + E) * ψ 2 := by rw [hφc, n2, χ2]; ring
  have φ3 : φ 3 = (1 / 2 : ℂ) * (1 - F) * ψ 6 := by rw [hφc, n3, χ3, χ6]; ring
  have φ4 : φ 4 = (1 / 2 : ℂ) * (1 + F) * ((1 / 2 : ℂ) * (1 - E) * ψ 2) := by
    rw [hφc, n4, χ4, χ1]; ring
  have φ6 : φ 6 = (1 / 2 : ℂ) * (1 + F) * ψ 6 := by rw [hφc, n6, χ6, χ3]; ring
  have hhalf : (1 / 2 : ℂ) ≠ 0 := by norm_num
  by_cases h6 : ψ 6 = 0
  · have h2 : ψ 2 ≠ 0 := fun h2 => hψ (by
      ext i
      rcases mem_regOff_or i with hi | hi | hi
      · rw [hsupp i hi]; rfl
      · rw [hi, h2]; rfl
      · rw [hi, h6]; rfl)
    have hφ4 : φ 4 ≠ 0 := by
      rw [φ4]
      exact mul_ne_zero (mul_ne_zero hhalf hFp) (mul_ne_zero (mul_ne_zero hhalf hEm) h2)
    have hφ2 : φ 2 ≠ 0 := by
      rw [φ2]
      exact mul_ne_zero (mul_ne_zero hhalf hEp) h2
    exact ⟨expectation_bitProj_pos sysYes φ hφ (i := 4) (by decide) hφ4,
      expectation_bitProj_lt_one sysYes φ hφ (i := 2) (by decide) hφ2⟩
  · have hφ6 : φ 6 ≠ 0 := by
      rw [φ6]
      exact mul_ne_zero (mul_ne_zero hhalf hFp) h6
    have hφ3 : φ 3 ≠ 0 := by
      rw [φ3]
      exact mul_ne_zero (mul_ne_zero hhalf hFm) h6
    exact ⟨expectation_bitProj_pos sysYes φ hφ (i := 6) (by decide) hφ6,
      expectation_bitProj_lt_one sysYes φ hφ (i := 3) (by decide) hφ3⟩

/-- ★★ **Inside the rise the response is partial.** For the system with two registers and every
`p ∈ [0, 1]`: a pointer that the detector leaves strictly inside the rise of the control gives a
response strictly between `0` and `1`. -/
theorem repeatResponse_mem_Ioo_threeQubit {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) {L ε : ℝ}
    (hL : L < 1 / 8) (hε0 : 0 < ε) (hε : ε < L) (q : KTorus)
    (hr : rep (binaryFlow (bitProj sysYes) rampF_periodic contDiff_rampF L
      (regRay hp0 hp1, q)).2.1 ∈ Ioo (3 * L - ε / 2) (3 * L + ε / 2)) :
    repeatResponse (bitProj sysYes) (swapSY.permMatrix ℂ) (swapSN.permMatrix ℂ) L ε
      (regRay hp0 hp1) q ∈ Ioo (0 : ℝ) 1 := by
  have hP := bitProj_isHermitian sysYes
  set y := binaryFlow (bitProj sysYes) rampF_periodic contDiff_rampF L (regRay hp0 hp1, q)
    with hy
  have hoff : expectation (bitProj regOff) y.1 = 0 := by
    rw [hy, binaryFlow_apply hP rampF_periodic contDiff_rampF L (regRay hp0 hp1) q]
    exact (expectation_binaryOrbit_of_commute (bitProj_isHermitian regOff)
      (bitProj_mul_comm _ _) hP rampF_periodic q.2 (regRay hp0 hp1) L).trans
      (expectation_regOff_regRay hp0 hp1)
  have hmk : y.1 = mk ℂ y.1.rep (rep_nonzero y.1) := (mk_rep y.1).symm
  have hsupp : ∀ i ∈ regOff, y.1.rep i = 0 := fun i hi =>
    eq_zero_of_expectation_bitProj_eq_zero regOff y.1.rep (rep_nonzero y.1)
      (by rw [← hmk]; exact hoff) hi
  have hc : exchangeCtrl (3 * L - ε / 2) (3 * L + ε / 2) (rep y.2.1) ∈ Ioo (0 : ℝ) 1 :=
    exchangeCtrl_mem_Ioo (by linarith) (by linarith) hr
  unfold repeatResponse
  rw [repeatProtocol_fst (permMatrix_isHermitian swapSY_swapSY)
    (permMatrix_isHermitian swapSN_swapSN), ← hy, hmk]
  exact expectation_partialExchange_mem_Ioo y.2.1 hc y.1.rep (rep_nonzero y.1) hsupp

/-- ★★★ **The failure set of the system with two registers**: exactly the ready pairs that the
detector leaves strictly inside the rise of the control. -/
theorem repeatFailure_threeQubit_eq {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) {L ε : ℝ}
    (hL0 : 0 < L) (hL : L < 1 / 8) (hε0 : 0 < ε) (hε : ε < L) :
    repeatFailure (bitProj sysYes) (swapSY.permMatrix ℂ) (swapSN.permMatrix ℂ) L ε
        (regRay hp0 hp1)
      = {q : KTorus | q ∈ binaryReady L
        ∧ rep (binaryFlow (bitProj sysYes) rampF_periodic contDiff_rampF L
          (regRay hp0 hp1, q)).2.1 ∈ Ioo (3 * L - ε / 2) (3 * L + ε / 2)} := by
  refine Subset.antisymm (repeatFailure_subset_rise (bitProj_isHermitian sysYes)
    (bitProj_mul_self sysYes) (permMatrix_isHermitian swapSY_swapSY)
    (permMatrix_mul_self swapSY_swapSY) (permMatrix_isHermitian swapSN_swapSN)
    (permMatrix_mul_self swapSN_swapSN)
    (by rw [swapSY_conj_sysYes]; exact bitProj_mul_comm _ _)
    (by rw [swapSN_conj_sysYes]; exact bitProj_mul_comm _ _) hL0 hL hε0 hε (regRay hp0 hp1)
    (expectation_swapSY_regRay hp0 hp1) (expectation_swapSN_regRay hp0 hp1)) ?_
  rintro q ⟨hq, hr⟩
  have hR := repeatResponse_mem_Ioo_threeQubit hp0 hp1 hL hε0 hε q hr
  exact ⟨hq, fun h => hR.2.ne h.2, fun h => hR.1.ne' h.2⟩

/-- ★★★ **The rate.** For the system with two registers, when the rise of the control fits
inside both branches (`ε/2 ≤ L p` and `ε/2 ≤ L (1 − p)`), the repeat fails on a set of first
pointers of volume exactly `ε / 32`. -/
theorem volume_repeatFailure_threeQubit {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) {L ε : ℝ}
    (hL0 : 0 < L) (hL : L < 1 / 8) (hε0 : 0 < ε) (hε : ε < L) (hεy : ε / 2 ≤ L * p)
    (hεn : ε / 2 ≤ L * (1 - p)) :
    volume (repeatFailure (bitProj sysYes) (swapSY.permMatrix ℂ) (swapSN.permMatrix ℂ) L ε
        (regRay hp0 hp1)) = ENNReal.ofReal ε * ENNReal.ofReal (1 / 32) := by
  have hL4 : L < 1 / 4 := by linarith
  have hP := bitProj_isHermitian sysYes
  have hPP := bitProj_mul_self sysYes
  have hset : repeatFailure (bitProj sysYes) (swapSY.permMatrix ℂ) (swapSN.permMatrix ℂ) L ε
        (regRay hp0 hp1)
      = (rep ⁻¹' Ioo (L * (1 - p) - ε / 2) (L * (1 - p) + ε / 2))
          ×ˢ (rep ⁻¹' Ioc (0 : ℝ) (1 / 32)) := by
    rw [repeatFailure_threeQubit_eq hp0 hp1 hL0 hL hε0 hε]
    ext q
    constructor
    · rintro ⟨hq, hc⟩
      rw [rep_binaryFlow hP hPP rampF_periodic contDiff_rampF rampF_hramp hL0 hL4 _ hq,
        expectation_sysYes_regRay hp0 hp1] at hc
      exact ⟨⟨by linarith [hc.1], by linarith [hc.2]⟩, hq.2⟩
    · rintro ⟨h1, h2⟩
      have h1' : rep q.1 ∈ Ioo (L * (1 - p) - ε / 2) (L * (1 - p) + ε / 2) := h1
      have hq : q ∈ binaryReady L :=
        ⟨⟨by linarith [h1'.1], by nlinarith [h1'.2]⟩, h2⟩
      refine ⟨hq, ?_⟩
      rw [rep_binaryFlow hP hPP rampF_periodic contDiff_rampF rampF_hramp hL0 hL4 _ hq,
        expectation_sysYes_regRay hp0 hp1]
      exact ⟨by linarith [h1'.1], by linarith [h1'.2]⟩
  rw [hset, Measure.volume_eq_prod, Measure.prod_prod,
    volume_repPreimage_Ioo (by linarith) (by linarith) (by nlinarith),
    volume_repPreimage le_rfl (by norm_num) (by norm_num), sub_zero]
  congr 2
  ring

end ThreeQubit

end CSD.RecordLayer

end
