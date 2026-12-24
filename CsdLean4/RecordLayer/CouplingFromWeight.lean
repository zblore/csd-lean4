/-
Copyright (c) 2026 Zayn Blore. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zayn Blore
-/
module

public import CsdLean4.RecordLayer.GainDetector

/-!
# A detector that reads the carrier through `⟨P⟩` alone couples through `a + b P`

**Category:** 7-SigmaLayer (the record layer). BACKLOG #445 (RS4, task 3; the first missing
link of `Owed for RS4`). No new assumption.

`RecordLayer/GainDetector.lean` shows that a detector of the family reads the carrier through
`⟨B⟩` alone, `B` its coupling (`detectorYes_congr`), and that a coupling which conserves the
measured weight need not be `P` (`conserving_detector_reads_other_weight`). Assumption (A) of
RS4 was therefore "the coupling is through `P` itself". This module derives it from either of
two conditions on the detector, and shows that each is also necessary.

* `inner_toEuclideanLin_conj`, `eq_zero_of_forall_inner_re`, `eq_of_forall_inner_re`,
  `norm_toEuclideanLin_refl`, `expectation_proj_mk`, `expectation_compl_mk`,
  `proj_mul_mul_eq_smul` — the steps;
* ★★★ `coupling_affine_of_expectation` — **if two carriers with the same `⟨P⟩` always have the
  same `⟨B⟩`, then `B = a + b P`** for real `a`, `b`; `P` any Hermitian idempotent, `B` any
  Hermitian matrix;
* ★ `expectation_of_coupling_affine` — the converse: then `⟨B⟩ = a + b ⟨P⟩`;
* ★★ `coupling_affine_of_share` — **a detector whose share of `Yes` is an injective function
  of `⟨B⟩` and depends on the carrier through `⟨P⟩` alone couples through `a + b P`**;
* ★★★ `coupling_affine_of_symmetry` — **the role of symmetry**: for `P` the projector on a set
  `S` of basis states, a Hermitian coupling that commutes with every change of sign of a basis
  state and is unchanged when two basis states on the same side of `S` are exchanged is
  `a + b P`;
* ★ `symmetry_of_coupling_affine` — and `a + b P` has those symmetries.

## Exact scope

* **The first statement is about `⟨B⟩`, not about the share.** The share of `Yes` is a
  function of `⟨B⟩` fixed by the ready law, the profile and the time. Where that function is
  injective the two conditions are the same (`coupling_affine_of_share`); where it clamps, as
  with the dead zones of `yesWeight_intervalLaw`, the share can depend on `⟨P⟩` alone without
  `⟨B⟩` doing so, and nothing is claimed.
* **The symmetry statement is for a diagonal projector**, the form every measured `P` of the
  corpus has (`bitProj`). The symmetries are the sign changes of single basis states and the
  exchanges of two basis states on the same side of `S`; they generate less than the group of
  unitaries that commute with `P`, and they are enough.
* **Conservation alone is not enough**, as before: a coupling that commutes with `P` and is
  not `a + b P` exists (`conserving_detector_reads_other_weight`). It fails the first
  condition and, in the diagonal case, the exchange symmetry.
* **Nothing here fixes `a`, `b`**, the gain and the background; those are fixed by the
  calibrations (`gainDetector_calibrated_iff`). UA-24 is not derived: assumption (B), the
  uniform law of the ready pointer, stands.

References: `specs/BACKLOG.md` #445; `RecordLayer/GainDetector.lean` (`detectorYes_congr`,
`gainB`, `prod_detectorYes`, `conserving_detector_reads_other_weight`);
`RecordLayer/PointerCalibration.lean` (`yesWeight`, `yesWeight_intervalLaw`);
`Mathlib/Geometry/Manifold/Instances/ProjectiveSpacePoissonBracket.lean`
(`expectation_eq_zero_iff`); `RecordLayer/RepeatableBinaryInstance.lean` (`bitProj`);
`specs/unified-record-spacetime-plan.md` (UA-24); `specs/future-work.md`.
-/

@[expose] public section

noncomputable section

open Projectivization MeasureTheory Set Filter CSD.LF4 Matrix.UnitaryGroup DifferentialForm
open scoped Manifold ContDiff LinearAlgebra.Projectivization Matrix.Norms.L2Operator Topology
open scoped Matrix ENNReal

namespace CSD.RecordLayer

section Forms

variable {N : ℕ} {A B C E P S : Matrix (Fin (N + 1)) (Fin (N + 1)) ℂ}

/-- For Hermitian `S`: `⟨v, S A S v⟩ = ⟨S v, A S v⟩`. -/
theorem inner_toEuclideanLin_conj (hS : S.IsHermitian) (A : Matrix (Fin (N + 1)) (Fin (N + 1)) ℂ)
    (v : Ambient N) :
    inner ℂ v (Matrix.toEuclideanLin (S * A * S) v)
      = inner ℂ (Matrix.toEuclideanLin S v)
          (Matrix.toEuclideanLin A (Matrix.toEuclideanLin S v)) := by
  have hT := Matrix.isSymmetric_toEuclideanLin_iff.2 hS
  have e1 : Matrix.toEuclideanLin (S * (A * S)) v
      = Matrix.toEuclideanLin S (Matrix.toEuclideanLin (A * S) v) :=
    DFunLike.congr_fun (Matrix.toLpLin_mul_same 2 S (A * S)) v
  have e2 : Matrix.toEuclideanLin (A * S) v
      = Matrix.toEuclideanLin A (Matrix.toEuclideanLin S v) :=
    DFunLike.congr_fun (Matrix.toLpLin_mul_same 2 A S) v
  rw [Matrix.mul_assoc, e1, e2]
  exact (hT v (Matrix.toEuclideanLin A (Matrix.toEuclideanLin S v))).symm

/-- A Hermitian matrix whose form has zero real part on every vector is zero. -/
theorem eq_zero_of_forall_inner_re (hC : C.IsHermitian)
    (h : ∀ v : Ambient N, (inner ℂ v (Matrix.toEuclideanLin C v)).re = 0) : C = 0 :=
  (expectation_eq_zero_iff hC).1 fun p => by
    induction p using Projectivization.ind with
    | h v hv => rw [expectation_mk, h v, zero_div]

/-- Two Hermitian matrices whose forms have the same real part on every vector are equal. -/
theorem eq_of_forall_inner_re (hA : A.IsHermitian) (hB : B.IsHermitian)
    (h : ∀ v : Ambient N, (inner ℂ v (Matrix.toEuclideanLin A v)).re
      = (inner ℂ v (Matrix.toEuclideanLin B v)).re) : A = B :=
  sub_eq_zero.1 (eq_zero_of_forall_inner_re (hA.sub hB) fun v => by
    rw [map_sub, LinearMap.sub_apply, inner_sub_right, Complex.sub_re, h v, sub_self])

theorem toEuclideanLin_one_apply (v : Ambient N) :
    Matrix.toEuclideanLin (1 : Matrix (Fin (N + 1)) (Fin (N + 1)) ℂ) v = v := by
  simp

/-- The real part of `⟨x, x⟩` is the squared norm. -/
theorem inner_self_re (x : Ambient N) : (inner ℂ x x).re = ‖x‖ ^ 2 := by
  have h := inner_self_eq_norm_sq (𝕜 := ℂ) x
  simpa using h

/-- A Hermitian `R` with `R R = 1` keeps the norm. -/
theorem norm_toEuclideanLin_refl (hS : S.IsHermitian) (hSS : S * S = 1) (v : Ambient N) :
    ‖Matrix.toEuclideanLin S v‖ = ‖v‖ := by
  have h := inner_toEuclideanLin_conj hS 1 v
  rw [Matrix.mul_one, hSS, toEuclideanLin_one_apply, toEuclideanLin_one_apply] at h
  have h2 := congrArg Complex.re h
  rw [inner_self_re, inner_self_re] at h2
  rw [← Real.sqrt_sq (norm_nonneg v), ← Real.sqrt_sq (norm_nonneg (Matrix.toEuclideanLin S v)),
    h2]

/-- The real part of the form of a Hermitian idempotent is the squared norm of the image. -/
theorem inner_proj_re (hE : E.IsHermitian) (hEE : E * E = E) (v : Ambient N) :
    (inner ℂ v (Matrix.toEuclideanLin E v)).re = ‖Matrix.toEuclideanLin E v‖ ^ 2 := by
  have h := inner_toEuclideanLin_conj hE 1 v
  rw [Matrix.mul_one, hEE, toEuclideanLin_one_apply] at h
  rw [h, inner_self_re]

/-- A vector in the range of a Hermitian idempotent `E` has `⟨E⟩ = 1`. -/
theorem expectation_proj_mk (hE : E.IsHermitian) (hEE : E * E = E) (v : Ambient N)
    (hv : Matrix.toEuclideanLin E v ≠ 0) :
    expectation E (mk ℂ (Matrix.toEuclideanLin E v) hv) = 1 := by
  have hfix : Matrix.toEuclideanLin E (Matrix.toEuclideanLin E v) = Matrix.toEuclideanLin E v := by
    have e : Matrix.toEuclideanLin (E * E) v
        = Matrix.toEuclideanLin E (Matrix.toEuclideanLin E v) :=
      DFunLike.congr_fun (Matrix.toLpLin_mul_same 2 E E) v
    rw [hEE] at e
    exact e.symm
  rw [expectation_mk, inner_proj_re hE hEE, hfix]
  exact div_self (pow_ne_zero 2 (norm_ne_zero_iff.2 hv))

/-- A vector in the range of `1 − P` has `⟨P⟩ = 0`. -/
theorem expectation_compl_mk (hP : P.IsHermitian) (hPP : P * P = P) (v : Ambient N)
    (hv : Matrix.toEuclideanLin (1 - P) v ≠ 0) :
    expectation P (mk ℂ (Matrix.toEuclideanLin (1 - P) v) hv) = 0 := by
  have hz : Matrix.toEuclideanLin P (Matrix.toEuclideanLin (1 - P) v) = 0 := by
    have e : Matrix.toEuclideanLin (P * (1 - P)) v
        = Matrix.toEuclideanLin P (Matrix.toEuclideanLin (1 - P) v) :=
      DFunLike.congr_fun (Matrix.toLpLin_mul_same 2 P (1 - P)) v
    have hz0 : P * (1 - P) = 0 := by rw [Matrix.mul_sub, Matrix.mul_one, hPP, sub_self]
    rw [← e, hz0]
    simp
  rw [expectation_mk, inner_proj_re hP hPP, hz, norm_zero]
  simp

/-- If `⟨B⟩` has the one value `c` on every vector in the range of a Hermitian idempotent `E`,
then `E B E = c E`. -/
theorem proj_mul_mul_eq_smul (hB : B.IsHermitian) (hE : E.IsHermitian) (hEE : E * E = E)
    (c : ℝ)
    (hc : ∀ (v : Ambient N) (hv : Matrix.toEuclideanLin E v ≠ 0),
      expectation B (mk ℂ (Matrix.toEuclideanLin E v) hv) = c) :
    E * B * E = (c : ℂ) • E := by
  have hEBE : (E * B * E).IsHermitian := by
    rw [Matrix.IsHermitian, Matrix.conjTranspose_mul, Matrix.conjTranspose_mul, hE.eq, hB.eq,
      Matrix.mul_assoc]
  have hcE : ((c : ℂ) • E).IsHermitian :=
    hE.smul (isSelfAdjoint_iff.2 (by rw [Complex.star_def, Complex.conj_ofReal]))
  refine eq_of_forall_inner_re hEBE hcE fun v => ?_
  rw [inner_toEuclideanLin_conj hE B v, map_smul, LinearMap.smul_apply, inner_smul_right,
    Complex.re_ofReal_mul, inner_proj_re hE hEE]
  by_cases hv : Matrix.toEuclideanLin E v = 0
  · rw [hv]
    simp
  · have h := hc v hv
    rw [expectation_mk, div_eq_iff (pow_ne_zero 2 (norm_ne_zero_iff.2 hv))] at h
    exact h

end Forms

/-! ### The coupling from the dependence on `⟨P⟩` -/

section Affine

variable {N : ℕ} {B P : Matrix (Fin (N + 1)) (Fin (N + 1)) ℂ}

set_option maxHeartbeats 800000 in
/-- ★★★ **If `⟨B⟩` depends on the carrier through `⟨P⟩` alone, then `B = a + b P`.** `P` is a
Hermitian idempotent and `B` a Hermitian matrix. -/
theorem coupling_affine_of_expectation (hB : B.IsHermitian) (hP : P.IsHermitian)
    (hPP : P * P = P)
    (h : ∀ x y : CPN (N + 1), expectation P x = expectation P y →
      expectation B x = expectation B y) :
    ∃ a b : ℝ, B = (a : ℂ) • (1 : Matrix (Fin (N + 1)) (Fin (N + 1)) ℂ) + (b : ℂ) • P := by
  -- the reflection `R = 2 P − 1`
  obtain ⟨R, hRdef⟩ : ∃ R : Matrix (Fin (N + 1)) (Fin (N + 1)) ℂ, R = P + P - 1 := ⟨_, rfl⟩
  have hR : R.IsHermitian := by
    rw [hRdef]
    exact (hP.add hP).sub Matrix.isHermitian_one
  have hRR : R * R = 1 := by
    rw [hRdef]
    simp only [Matrix.sub_mul, Matrix.mul_sub, Matrix.add_mul, Matrix.mul_add, hPP,
      Matrix.mul_one, Matrix.one_mul]
    abel
  have hRPR : R * P * R = P := by
    rw [hRdef]
    simp only [Matrix.sub_mul, Matrix.mul_sub, Matrix.add_mul, Matrix.mul_add, hPP,
      Matrix.mul_one, Matrix.one_mul]
    abel
  -- `R B R = B`
  have hRBR : R * B * R = B := by
    have hH : (R * B * R).IsHermitian := by
      rw [Matrix.IsHermitian, Matrix.conjTranspose_mul, Matrix.conjTranspose_mul, hR.eq, hB.eq,
        Matrix.mul_assoc]
    refine eq_of_forall_inner_re hH hB fun v => ?_
    by_cases hv : v = 0
    · rw [hv]
      simp
    have hw : Matrix.toEuclideanLin R v ≠ 0 := by
      rw [← norm_ne_zero_iff, norm_toEuclideanLin_refl hR hRR]
      exact norm_ne_zero_iff.2 hv
    have hn := norm_toEuclideanLin_refl hR hRR v
    have hPw : expectation P (mk ℂ (Matrix.toEuclideanLin R v) hw) = expectation P (mk ℂ v hv) := by
      rw [expectation_mk, expectation_mk, ← inner_toEuclideanLin_conj hR P v, hRPR, hn]
    have hBw := h _ _ hPw
    rw [expectation_mk, expectation_mk, ← inner_toEuclideanLin_conj hR B v, hn,
      div_left_inj' (pow_ne_zero 2 (norm_ne_zero_iff.2 hv))] at hBw
    exact hBw
  have hRB : R * B = B * R := by
    calc R * B = R * B * (R * R) := by rw [hRR, Matrix.mul_one]
      _ = R * B * R * R := by rw [Matrix.mul_assoc (R * B)]
      _ = B * R := by rw [hRBR]
  have hcomm : P * B = B * P := by
    rw [hRdef] at hRB
    simp only [Matrix.sub_mul, Matrix.mul_sub, Matrix.add_mul, Matrix.mul_add, Matrix.mul_one,
      Matrix.one_mul] at hRB
    have h2 : P * B + P * B = B * P + B * P := by
      have := congrArg (fun M => M + B) hRB
      simpa using this
    have h3 : (2 : ℂ) • (P * B) = (2 : ℂ) • (B * P) := by
      rw [two_smul, two_smul]
      exact h2
    exact smul_right_injective _ (by norm_num : (2 : ℂ) ≠ 0) h3
  -- the two constants
  obtain ⟨c₁, hc₁⟩ : ∃ c₁ : ℝ, ∀ x, expectation P x = 1 → expectation B x = c₁ := by
    by_cases h1 : ∃ x, expectation P x = 1
    · obtain ⟨x₁, hx₁⟩ := h1
      exact ⟨expectation B x₁, fun x hx => h x x₁ (hx.trans hx₁.symm)⟩
    · exact ⟨0, fun x hx => absurd ⟨x, hx⟩ h1⟩
  obtain ⟨c₀, hc₀⟩ : ∃ c₀ : ℝ, ∀ x, expectation P x = 0 → expectation B x = c₀ := by
    by_cases h1 : ∃ x, expectation P x = 0
    · obtain ⟨x₁, hx₁⟩ := h1
      exact ⟨expectation B x₁, fun x hx => h x x₁ (hx.trans hx₁.symm)⟩
    · exact ⟨0, fun x hx => absurd ⟨x, hx⟩ h1⟩
  have hQ : (1 - P).IsHermitian := Matrix.isHermitian_one.sub hP
  have hQQ : (1 - P) * (1 - P) = 1 - P := by
    simp only [Matrix.sub_mul, Matrix.mul_sub, Matrix.mul_one, Matrix.one_mul, hPP]
    abel
  have hPBP := proj_mul_mul_eq_smul hB hP hPP c₁ fun v hv =>
    hc₁ _ (expectation_proj_mk hP hPP v hv)
  have hQBQ := proj_mul_mul_eq_smul hB hQ hQQ c₀ fun v hv =>
    hc₀ _ (expectation_compl_mk hP hPP v hv)
  have hBP : P * B * P = B * P := by rw [hcomm, Matrix.mul_assoc, hPP]
  have hsum : B = P * B * P + (1 - P) * B * (1 - P) := by
    simp only [Matrix.sub_mul, Matrix.mul_sub, Matrix.mul_one, Matrix.one_mul, hBP]
    rw [hcomm]
    abel
  refine ⟨c₀, c₁ - c₀, ?_⟩
  rw [hsum, hPBP, hQBQ, smul_sub, Complex.ofReal_sub, sub_smul]
  abel

/-- ★ **The converse**: a coupling `a + b P` has `⟨B⟩ = a + b ⟨P⟩` at every carrier. -/
theorem expectation_of_coupling_affine (a b : ℝ) (x : CPN (N + 1)) :
    expectation ((a : ℂ) • (1 : Matrix (Fin (N + 1)) (Fin (N + 1)) ℂ) + (b : ℂ) • P) x
      = a + b * expectation P x := by
  rw [expectation_add, expectation_real_smul, expectation_real_smul]
  congr 1
  induction x using Projectivization.ind with
  | h v hv =>
    rw [expectation_mk, toEuclideanLin_one_apply, inner_self_re,
      div_self (pow_ne_zero 2 (norm_ne_zero_iff.2 hv)), mul_one]

/-- ★★ **A detector whose share depends on the carrier through `⟨P⟩` alone couples through
`a + b P`**, when the share is an injective function of `⟨B⟩`. -/
theorem coupling_affine_of_share (hB : B.IsHermitian) (hP : P.IsHermitian) (hPP : P * P = P)
    {share : CPN (N + 1) → ℝ} {F : ℝ → ℝ} (hF : Function.Injective F)
    (hshare : ∀ x, share x = F (expectation B x))
    (hdep : ∀ x y : CPN (N + 1), expectation P x = expectation P y → share x = share y) :
    ∃ a b : ℝ, B = (a : ℂ) • (1 : Matrix (Fin (N + 1)) (Fin (N + 1)) ℂ) + (b : ℂ) • P :=
  coupling_affine_of_expectation hB hP hPP fun x y hxy =>
    hF (by rw [← hshare x, ← hshare y]; exact hdep x y hxy)

end Affine

/-! ### The coupling from the symmetries of `P` -/

section Symmetry

variable {N : ℕ} {B : Matrix (Fin (N + 1)) (Fin (N + 1)) ℂ}

/-- The change of sign of the basis state `i`. -/
def signFlip (N : ℕ) (i : Fin (N + 1)) : Matrix (Fin (N + 1)) (Fin (N + 1)) ℂ :=
  Matrix.diagonal fun j => if j = i then -1 else 1

/-- ★★★ **The role of symmetry.** For `P` the projector on a set `S` of basis states: a
Hermitian coupling that commutes with the change of sign of every basis state, and is
unchanged when two basis states on the same side of `S` are exchanged, is `a + b P`. -/
theorem coupling_affine_of_symmetry (S : Finset (Fin (N + 1))) (hB : B.IsHermitian)
    (hsign : ∀ i, signFlip N i * B = B * signFlip N i)
    (hswap : ∀ i j, (i ∈ S ↔ j ∈ S) →
      B.submatrix (Equiv.swap i j) (Equiv.swap i j) = B) :
    ∃ a b : ℝ, B = (a : ℂ) • (1 : Matrix (Fin (N + 1)) (Fin (N + 1)) ℂ)
      + (b : ℂ) • bitProj S := by
  -- off the diagonal `B` vanishes
  have hoff : ∀ i j, i ≠ j → B i j = 0 := fun i j hij => by
    have h := congrFun (congrFun (hsign i) i) j
    rw [signFlip, Matrix.diagonal_mul, Matrix.mul_diagonal] at h
    simp only [↓reduceIte] at h
    have hji : ¬ j = i := fun e => hij e.symm
    simp only [hji, ↓reduceIte, mul_one, neg_mul, one_mul] at h
    have h2 : (2 : ℂ) * B i j = 0 := by linear_combination -h
    exact (mul_eq_zero.1 h2).resolve_left (by norm_num)
  -- the diagonal is real
  have hre : ∀ i, B i i = ((B i i).re : ℂ) := fun i => by
    have h := hB.apply i i
    rw [Complex.star_def] at h
    exact (Complex.conj_eq_iff_re.1 h).symm
  -- and constant on each side of `S`
  have hdiag : ∀ i j, (i ∈ S ↔ j ∈ S) → B i i = B j j := fun i j hij => by
    have h := congrFun (congrFun (hswap i j hij) i) i
    rw [Matrix.submatrix_apply, Equiv.swap_apply_left] at h
    exact h.symm
  obtain ⟨c₁, hc₁⟩ : ∃ c₁ : ℝ, ∀ i ∈ S, B i i = (c₁ : ℂ) := by
    by_cases h1 : ∃ i, i ∈ S
    · obtain ⟨i₁, hi₁⟩ := h1
      exact ⟨(B i₁ i₁).re, fun i hi => by
        rw [hdiag i i₁ ⟨fun _ => hi₁, fun _ => hi⟩]
        exact hre i₁⟩
    · exact ⟨0, fun i hi => absurd ⟨i, hi⟩ h1⟩
  obtain ⟨c₀, hc₀⟩ : ∃ c₀ : ℝ, ∀ i, i ∉ S → B i i = (c₀ : ℂ) := by
    by_cases h1 : ∃ i, i ∉ S
    · obtain ⟨i₁, hi₁⟩ := h1
      exact ⟨(B i₁ i₁).re, fun i hi => by
        rw [hdiag i i₁ ⟨fun h => absurd h hi, fun h => absurd h hi₁⟩]
        exact hre i₁⟩
    · exact ⟨0, fun i hi => absurd ⟨i, hi⟩ h1⟩
  refine ⟨c₀, c₁ - c₀, ?_⟩
  ext i j
  by_cases hij : i = j
  · subst hij
    by_cases hi : i ∈ S
    · rw [hc₁ i hi]
      simp [bitProj, hi]
    · rw [hc₀ i hi]
      simp [bitProj, hi]
  · rw [hoff i j hij]
    simp [bitProj, hij]

/-- ★ **`a + b P` has those symmetries.** -/
theorem symmetry_of_coupling_affine (S : Finset (Fin (N + 1))) (a b : ℂ) :
    (∀ i, signFlip N i * (a • (1 : Matrix (Fin (N + 1)) (Fin (N + 1)) ℂ) + b • bitProj S)
        = (a • (1 : Matrix (Fin (N + 1)) (Fin (N + 1)) ℂ) + b • bitProj S) * signFlip N i)
      ∧ ∀ i j, (i ∈ S ↔ j ∈ S) →
        (a • (1 : Matrix (Fin (N + 1)) (Fin (N + 1)) ℂ) + b • bitProj S).submatrix
            (Equiv.swap i j) (Equiv.swap i j)
          = a • (1 : Matrix (Fin (N + 1)) (Fin (N + 1)) ℂ) + b • bitProj S := by
  have hD : a • (1 : Matrix (Fin (N + 1)) (Fin (N + 1)) ℂ) + b • bitProj S
      = Matrix.diagonal fun i => a + b * (if i ∈ S then 1 else 0) := by
    ext i j
    by_cases hij : i = j
    · subst hij
      simp [bitProj]
    · simp [bitProj, hij]
  refine ⟨fun i => ?_, fun i j hij => ?_⟩
  · rw [hD, signFlip, Matrix.diagonal_mul_diagonal, Matrix.diagonal_mul_diagonal]
    exact congrArg Matrix.diagonal (funext fun _ => mul_comm _ _)
  · rw [hD]
    ext x y
    rw [Matrix.submatrix_apply, Matrix.diagonal_apply, Matrix.diagonal_apply]
    have hinj : (Equiv.swap i j x = Equiv.swap i j y) ↔ x = y := (Equiv.swap i j).injective.eq_iff
    by_cases hxy : x = y
    · subst hxy
      simp only [↓reduceIte]
      have hmem : (Equiv.swap i j x ∈ S) ↔ x ∈ S := by
        by_cases hxi : x = i
        · rw [hxi, Equiv.swap_apply_left]
          exact hij.symm
        · by_cases hxj : x = j
          · rw [hxj, Equiv.swap_apply_right]
            exact hij
          · rw [Equiv.swap_apply_of_ne_of_ne hxi hxj]
      simp only [hmem]
    · have hne : ¬ Equiv.swap i j x = Equiv.swap i j y := fun e => hxy (hinj.1 e)
      simp only [hne, hxy, ↓reduceIte]

end Symmetry

end CSD.RecordLayer

end
