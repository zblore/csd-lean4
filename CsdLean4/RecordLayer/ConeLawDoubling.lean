/-
Copyright (c) 2026 Zayn Blore. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zayn Blore
-/
module

public import CsdLean4.RecordLayer.ConeLawForcing

/-!
# Four internal components: doubled levels and trace zero give one shell

**Category:** 7-SigmaLayer (the record layer). The author's programme "Emergence of
Lorentzian Spacetime and Relativistic Causality from Sigma" (2026-12-31), item M3 of
`specs/lorentzian-causality-programme.md` §7, the search (the author, 2027-01-01), second
step; BACKLOG #449. No new assumption.

**What was there.** `RecordLayer/ConeLawForcing.lean`: with two internal components a
Hermitian law of trace zero has one shell, and with four components it need not
(`not_singleShell_fourSpeeds`). So for the corpus's family in three dimensions with a rest
energy, which has four components, the Clifford relations stayed supplied. No module has a
statement about an anti-linear symmetry of the law or about doubled levels.

**What is here.** A property for four components that gives the shell and does not contain
it. The internal index is `Fin 2 × Fin 2`. `kramersJ = σ_z ⊗ iσ_y` is real, antisymmetric
and squares to `−1`; the anti-linear map "conjugate, then `kramersJ`" squares to `−1`. A
matrix is **doubled** when it commutes with that map: `H J = J H̄`. Every level of a
Hermitian doubled matrix has even multiplicity (not proved here; it is why the name).

* `kramersJ`, `IsDoubled`, `IsDoubled.add`, `IsDoubled.real_smul`, `isDoubled_linSymbol`;
* ★★★ `mul_self_of_doubled` — **a Hermitian doubled matrix of trace zero squares to a
  multiple of the identity**: `(H₀₀)² + |u|² + |v|²`, `u`, `v` two of its entries;
* ★★★ `singleShell_of_doubled` — **a Hermitian first-order law on four components whose
  matrices are doubled and of trace zero has one shell.** No Clifford relation is assumed;
* ★★ `cliffordThree_isDoubled`, `cliffordThree_trace`, `cliffordThree_singleShell` — **the
  corpus's family has both properties**: `σ_x ⊗ σ_i` and `σ_z ⊗ 1` are doubled and of trace
  zero, so its one shell follows from them; the hypotheses are not empty;
* ★★ `doubledLevels`, `doubledLevels_isDoubled`, `not_singleShell_doubledLevels` — **trace
  zero cannot be dropped**: a Hermitian doubled law with two energy magnitudes;
* ★★ `cliffordThree_inversion`, `cliffordThree_reflection` — **the family has both
  reflections** (UA-29): `σ_y ⊗ 1` carries it to its negative, and its rest matrix
  `σ_z ⊗ 1` reverses the hop's variables and keeps the rest energy;
* ★★★ `singleShell_of_inversion_doubled` — UA-29 (b) and UA-30 together give one shell on
  four components.

Since 2027-01-01 the reflection and the doubling are assumptions about `Σ`'s law, by the
author's decision: UA-29 and UA-30 of `specs/unified-record-spacetime-plan.md`.

## What this establishes

For four components the list of what gives the shell becomes: first order; every level
doubled at each momentum; trace zero (which a first-order law carried to its negative has,
`trace_eq_zero_of_inversion`). Each is needed: without doubling,
`not_singleShell_fourSpeeds`; without trace zero, `not_singleShell_doubledLevels`. None of
them is the Clifford relations or the mass shell.

## Exact scope

* **Symbols**, as in the two modules before.
* **The doubling is in one form**, `J = σ_z ⊗ iσ_y`. Any anti-linear symmetry of square `−1`
  is this one in another basis; that is not proved, and the theorem is stated for this `J`.
* **The symmetry keeps the momentum**: it commutes with the symbol at each `x`. It is
  therefore not the reversal of motion alone, which reverses the momentum, but that
  reversal with the inversion of space.
* **That doubled means even multiplicity** is not proved; the theorems use the commutation.
* **`not_singleShell_fourSpeeds` is not shown to have no doubling of any form.** It is on
  another index type. The failure without doubling is therefore argued, not proved.
* **Not derived from `Σ`.** Doubling and trace zero are properties of the law.

References: `specs/future-work.md` (records to spacetime); `specs/BACKLOG.md` #449;
`specs/lorentzian-causality-programme.md` (§7 M3, §17, §18);
`specs/unified-record-spacetime-plan.md` (UA-8, UA-29, UA-30, UD-551, UD-553, UD-554,
UD-556);
`RecordLayer/ConeLawForcing.lean` (`singleShell_of_trace_zero_two`,
`trace_eq_zero_of_inversion`, `not_singleShell_fourSpeeds`);
`RecordLayer/ConeLawClassification.lean` (`linSymbol`, `SingleShell`,
`linSymbol_isHermitian`); `CV/DiracLatticeD.lean` (`cliffordThree`, `pauli`).
-/

@[expose] public section

noncomputable section

open CSD.CV Matrix
open scoped Kronecker

namespace CSD.RecordLayer

/-- `σ_z ⊗ iσ_y`: real, antisymmetric, of square `−1`. -/
def kramersJ : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ :=
  (Matrix.diagonal ![1, -1] : Matrix (Fin 2) (Fin 2) ℂ)
    ⊗ₖ (!![0, 1; -1, 0] : Matrix (Fin 2) (Fin 2) ℂ)

/-- **Doubled**: the matrix commutes with "conjugate, then `kramersJ`". -/
def IsDoubled (H : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ) : Prop :=
  H * kramersJ = kramersJ * H.map (starRingEnd ℂ)

theorem IsDoubled.add {H K : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ} (hH : IsDoubled H)
    (hK : IsDoubled K) : IsDoubled (H + K) := by
  unfold IsDoubled at *
  have e : (H + K).map (starRingEnd ℂ) = H.map (starRingEnd ℂ) + K.map (starRingEnd ℂ) := by
    ext i j
    simp
  rw [e, Matrix.add_mul, Matrix.mul_add, hH, hK]

theorem IsDoubled.real_smul {H : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ}
    (hH : IsDoubled H) (c : ℝ) : IsDoubled ((c : ℂ) • H) := by
  unfold IsDoubled at *
  have e : ((c : ℂ) • H).map (starRingEnd ℂ) = (c : ℂ) • H.map (starRingEnd ℂ) := by
    ext i j
    simp
  rw [e, Matrix.smul_mul, Matrix.mul_smul, hH]

theorem isDoubled_zero : IsDoubled 0 := by
  unfold IsDoubled
  have e : (0 : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ).map (starRingEnd ℂ) = 0 := by
    ext i j
    simp
  rw [e, Matrix.zero_mul, Matrix.mul_zero]

/-- The symbol of a law whose matrices are doubled is doubled. -/
theorem isDoubled_linSymbol {κ : Type*} [Fintype κ]
    {A : κ → Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ} (hA : ∀ a, IsDoubled (A a))
    (x : κ → ℝ) : IsDoubled (linSymbol A x) := by
  unfold linSymbol
  exact Finset.sum_induction _ IsDoubled (fun _ _ h k => h.add k) isDoubled_zero
    fun a _ => (hA a).real_smul (x a)

/-- ★★★ **A Hermitian doubled matrix of trace zero squares to a multiple of the
identity.** -/
theorem mul_self_of_doubled {H : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ}
    (hH : H.IsHermitian) (hd : IsDoubled H) (ht : H.trace = 0) :
    H * H = (((H (0, 0) (0, 0)).re ^ 2 + ‖H (0, 0) (1, 0)‖ ^ 2 + ‖H (0, 0) (1, 1)‖ ^ 2 : ℝ) : ℂ)
      • (1 : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ) := by
  unfold IsDoubled at hd
  have e1 := congrFun (congrFun hd (0, 0)) (0, 1)
  have e2 := congrFun (congrFun hd (0, 0)) (0, 0)
  have e3 := congrFun (congrFun hd (0, 0)) (1, 0)
  have e4 := congrFun (congrFun hd (0, 0)) (1, 1)
  have e5 := congrFun (congrFun hd (1, 0)) (1, 1)
  have e6 := congrFun (congrFun hd (1, 0)) (1, 0)
  simp [kramersJ, Matrix.mul_apply, Fintype.sum_prod_type, Fin.sum_univ_two,
    Matrix.kroneckerMap_apply, Matrix.diagonal_apply] at e1 e2 e3 e4 e5 e6
  have hc : ∀ r c, H r c = (starRingEnd ℂ) (H c r) := fun r c => (hH.apply r c).symm
  have cc : ∀ z : ℂ, (starRingEnd ℂ) ((starRingEnd ℂ) z) = z := fun z => Complex.conj_conj z
  have ha : ((H (0, 0) (0, 0)).re : ℂ) = H (0, 0) (0, 0) :=
    Complex.conj_eq_iff_re.1 (hH.apply _ _)
  have f11 : H (0, 1) (0, 1) = H (0, 0) (0, 0) := by
    have := congrArg (starRingEnd ℂ) e1
    rw [cc] at this
    rw [← this, ← hc]
  have f01 : H (0, 0) (0, 1) = 0 := by
    have h1 := hc (0, 0) (0, 1)
    rw [← e2] at h1
    linear_combination h1 / 2
  have f10 : H (0, 1) (0, 0) = 0 := by rw [hc, f01, map_zero]
  have f12 : H (0, 1) (1, 0) = (starRingEnd ℂ) (H (0, 0) (1, 1)) := by rw [e3, cc]
  have f13 : H (0, 1) (1, 1) = -(starRingEnd ℂ) (H (0, 0) (1, 0)) := by
    have := congrArg (starRingEnd ℂ) e4
    rw [cc, map_neg] at this
    rw [← this]
  have f20 : H (1, 0) (0, 0) = (starRingEnd ℂ) (H (0, 0) (1, 0)) := hc _ _
  have f30 : H (1, 1) (0, 0) = (starRingEnd ℂ) (H (0, 0) (1, 1)) := hc _ _
  have f21 : H (1, 0) (0, 1) = H (0, 0) (1, 1) := by rw [hc, f12, cc]
  have f31 : H (1, 1) (0, 1) = -H (0, 0) (1, 0) := by rw [hc, f13, map_neg, cc]
  have f33 : H (1, 1) (1, 1) = H (1, 0) (1, 0) := by
    have := congrArg (starRingEnd ℂ) e5
    rw [cc] at this
    rw [← this, ← hc]
  have f23 : H (1, 0) (1, 1) = 0 := by
    rw [hc (1, 1) (1, 0), cc] at e6
    linear_combination e6 / 2
  have f32 : H (1, 1) (1, 0) = 0 := by rw [hc, f23, map_zero]
  have f22 : H (1, 0) (1, 0) = -H (0, 0) (0, 0) := by
    rw [Matrix.trace, Fintype.sum_prod_type] at ht
    simp only [Fin.sum_univ_two, Matrix.diag_apply, f11, f33] at ht
    linear_combination ht / 2
  have f33' : H (1, 1) (1, 1) = -H (0, 0) (0, 0) := by rw [f33, f22]
  have hu := Complex.mul_conj' (H (0, 0) (1, 0))
  have hv := Complex.mul_conj' (H (0, 0) (1, 1))
  ext ⟨i, x⟩ ⟨j, y⟩
  fin_cases i <;> fin_cases x <;> fin_cases j <;> fin_cases y <;>
    simp [Matrix.mul_apply, Fintype.sum_prod_type, Fin.sum_univ_two, f01, f10, f11, f12, f13,
      f20, f21, f22, f23, f30, f31, f32, f33'] <;>
    first
      | ring1
      | (rw [ha]; linear_combination hu + hv)

/-- ★★★ **A Hermitian first-order law on four components whose matrices are doubled and of
trace zero has one shell.** -/
theorem singleShell_of_doubled {κ : Type*} [Fintype κ]
    {A : κ → Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ} (hA : ∀ a, (A a).IsHermitian)
    (hd : ∀ a, IsDoubled (A a)) (ht : ∀ a, (A a).trace = 0) : SingleShell A := by
  intro x
  have h0 : (linSymbol A x).trace = 0 := by
    rw [linSymbol_trace]
    exact Finset.sum_eq_zero fun a _ => by rw [ht a, mul_zero]
  exact ⟨_, mul_self_of_doubled (linSymbol_isHermitian hA x) (isDoubled_linSymbol hd x) h0⟩

/-! ### The corpus's family has both properties -/

/-- The four matrices of the corpus's family in three dimensions: `σ_x ⊗ σ_i` and
`σ_z ⊗ 1`. -/
def cliffordThreeLaw : Fin 3 ⊕ Unit → Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ :=
  Sum.elim (fun i => pauli 0 ⊗ₖ pauli i) (fun _ => pauli 2 ⊗ₖ (1 : Matrix (Fin 2) (Fin 2) ℂ))

/-- ★★ **The family's matrices are doubled.** -/
theorem cliffordThree_isDoubled (a : Fin 3 ⊕ Unit) : IsDoubled (cliffordThreeLaw a) := by
  unfold IsDoubled
  rcases a with i | u
  · ext ⟨p, x⟩ ⟨q, y⟩
    fin_cases i <;> fin_cases p <;> fin_cases x <;> fin_cases q <;> fin_cases y <;>
      simp [cliffordThreeLaw, kramersJ, pauli, diracSx, diracSy, diracSz, Matrix.mul_apply,
        Fintype.sum_prod_type, Fin.sum_univ_two, Matrix.kroneckerMap_apply,
        Matrix.diagonal_apply]
  · ext ⟨p, x⟩ ⟨q, y⟩
    fin_cases p <;> fin_cases x <;> fin_cases q <;> fin_cases y <;>
      simp [cliffordThreeLaw, kramersJ, pauli, diracSx, diracSy, diracSz, Matrix.mul_apply,
        Fintype.sum_prod_type, Fin.sum_univ_two, Matrix.kroneckerMap_apply,
        Matrix.diagonal_apply, Matrix.one_apply]

/-- The family's matrices have trace zero. -/
theorem cliffordThree_trace (a : Fin 3 ⊕ Unit) : (cliffordThreeLaw a).trace = 0 := by
  rcases a with i | u
  · simp [cliffordThreeLaw, Matrix.trace_kronecker, pauli, diracSx, Matrix.trace_fin_two]
  · simp [cliffordThreeLaw, Matrix.trace_kronecker, pauli, diracSz, Matrix.trace_fin_two]

theorem cliffordThreeLaw_isHermitian (a : Fin 3 ⊕ Unit) : (cliffordThreeLaw a).IsHermitian := by
  rcases a with i | u
  · exact cliffordThree.isHermitian_α i
  · exact cliffordThree.isHermitian_β

/-- ★★ **The family's one shell, from doubling and trace zero.** -/
theorem cliffordThree_singleShell : SingleShell cliffordThreeLaw :=
  singleShell_of_doubled cliffordThreeLaw_isHermitian cliffordThree_isDoubled
    cliffordThree_trace

/-! ### The two reflections, for the family -/

/-- If `P` carries each matrix of a law to its negative, it carries the symbol at `x` to the
symbol at `−x`. -/
theorem inversion_of_generators {κ S : Type*} [Fintype κ] [Fintype S]
    {A : κ → Matrix S S ℂ} {P Pinv : Matrix S S ℂ} (h : ∀ a, P * A a * Pinv = -A a)
    (x : κ → ℝ) : P * linSymbol A x * Pinv = linSymbol A (-x) := by
  rw [linSymbol_neg]
  simp only [linSymbol, Finset.mul_sum, Finset.sum_mul, Matrix.mul_smul, Matrix.smul_mul, h,
    smul_neg, Finset.sum_neg_distrib]

/-- ★★ **The family is carried to its negative** by `σ_y ⊗ 1` (UA-29 (b)). -/
theorem cliffordThree_inversion (x : Fin 3 ⊕ Unit → ℝ) :
    (pauli 1 ⊗ₖ (1 : Matrix (Fin 2) (Fin 2) ℂ)) * linSymbol cliffordThreeLaw x
        * (pauli 1 ⊗ₖ (1 : Matrix (Fin 2) (Fin 2) ℂ))
      = linSymbol cliffordThreeLaw (-x) := by
  refine inversion_of_generators (fun a => ?_) x
  rcases a with i | u
  · ext ⟨p, y⟩ ⟨q, z⟩
    fin_cases i <;> fin_cases p <;> fin_cases y <;> fin_cases q <;> fin_cases z <;>
      simp [cliffordThreeLaw, pauli, diracSx, diracSy, diracSz, Matrix.mul_apply,
        Fintype.sum_prod_type, Fin.sum_univ_two, Matrix.kroneckerMap_apply, Matrix.one_apply]
  · ext ⟨p, y⟩ ⟨q, z⟩
    fin_cases p <;> fin_cases y <;> fin_cases q <;> fin_cases z <;>
      simp [cliffordThreeLaw, pauli, diracSx, diracSy, diracSz, Matrix.mul_apply,
        Fintype.sum_prod_type, Fin.sum_univ_two, Matrix.kroneckerMap_apply, Matrix.one_apply]

theorem pauliOne_kronecker_one_mul_self :
    (pauli 1 ⊗ₖ (1 : Matrix (Fin 2) (Fin 2) ℂ)) * (pauli 1 ⊗ₖ (1 : Matrix (Fin 2) (Fin 2) ℂ))
      = 1 := by
  rw [← Matrix.mul_kronecker_mul, pauli_mul_self, Matrix.one_mul, Matrix.one_kronecker_one]

/-- ★★ **The family has no preferred direction**: its rest matrix `σ_z ⊗ 1` carries the
symbol to the symbol with the hop's three variables reversed and the rest energy kept
(UA-29 (a)). -/
theorem cliffordThree_reflection (x : Fin 3 ⊕ Unit → ℝ) :
    (pauli 2 ⊗ₖ (1 : Matrix (Fin 2) (Fin 2) ℂ)) * linSymbol cliffordThreeLaw x
        * (pauli 2 ⊗ₖ (1 : Matrix (Fin 2) (Fin 2) ℂ))
      = linSymbol cliffordThreeLaw
          (fun a => Sum.elim (fun _ => (-1 : ℝ)) (fun _ => 1) a * x a) := by
  have h : ∀ a, (pauli 2 ⊗ₖ (1 : Matrix (Fin 2) (Fin 2) ℂ)) * cliffordThreeLaw a
        * (pauli 2 ⊗ₖ (1 : Matrix (Fin 2) (Fin 2) ℂ))
      = ((Sum.elim (fun _ => (-1 : ℝ)) (fun _ => 1) a : ℝ) : ℂ) • cliffordThreeLaw a := by
    intro a
    rcases a with i | u
    · ext ⟨p, y⟩ ⟨q, z⟩
      fin_cases i <;> fin_cases p <;> fin_cases y <;> fin_cases q <;> fin_cases z <;>
        simp [cliffordThreeLaw, pauli, diracSx, diracSy, diracSz, Matrix.mul_apply,
          Fintype.sum_prod_type, Fin.sum_univ_two, Matrix.kroneckerMap_apply, Matrix.one_apply]
    · ext ⟨p, y⟩ ⟨q, z⟩
      fin_cases p <;> fin_cases y <;> fin_cases q <;> fin_cases z <;>
        simp [cliffordThreeLaw, pauli, diracSx, diracSy, diracSz, Matrix.mul_apply,
          Fintype.sum_prod_type, Fin.sum_univ_two, Matrix.kroneckerMap_apply, Matrix.one_apply]
  simp only [linSymbol, Finset.mul_sum, Finset.sum_mul, Matrix.mul_smul, Matrix.smul_mul, h,
    smul_smul]
  refine Finset.sum_congr rfl fun a _ => ?_
  congr 1
  push_cast
  ring

/-- ★★★ **Four components: carried to its negative and doubled, so one shell** (UA-29 (b)
and UA-30 together). -/
theorem singleShell_of_inversion_doubled {κ : Type*} [Fintype κ] [DecidableEq κ]
    {A : κ → Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ} (hA : ∀ a, (A a).IsHermitian)
    (hd : ∀ a, IsDoubled (A a)) {P Pinv : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ}
    (hP : Pinv * P = 1) (h : ∀ x : κ → ℝ, P * linSymbol A x * Pinv = linSymbol A (-x)) :
    SingleShell A :=
  singleShell_of_doubled hA hd (trace_eq_zero_of_inversion hP h)

/-! ### Trace zero cannot be dropped -/

/-- A doubled law with the two levels `1` and `2`, each twice. -/
def doubledLevels : Unit → Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ := fun _ =>
  (Matrix.diagonal ![1, 2] : Matrix (Fin 2) (Fin 2) ℂ) ⊗ₖ (1 : Matrix (Fin 2) (Fin 2) ℂ)

theorem doubledLevels_isDoubled (a : Unit) : IsDoubled (doubledLevels a) := by
  unfold IsDoubled
  ext ⟨p, x⟩ ⟨q, y⟩
  fin_cases p <;> fin_cases x <;> fin_cases q <;> fin_cases y <;>
    simp [doubledLevels, kramersJ, Matrix.mul_apply, Fintype.sum_prod_type, Fin.sum_univ_two,
      Matrix.kroneckerMap_apply, Matrix.diagonal_apply, Matrix.one_apply, map_ofNat]

/-- ★★ **Hermitian and doubled, not of trace zero, and no single shell.** -/
theorem not_singleShell_doubledLevels : ¬ SingleShell doubledLevels := by
  intro h
  obtain ⟨q, hq⟩ := h (fun _ => 1)
  have h0 := congrFun (congrFun hq (0, 0)) (0, 0)
  have h2 := congrFun (congrFun hq (1, 0)) (1, 0)
  simp [linSymbol, doubledLevels, Matrix.mul_apply, Fintype.sum_prod_type,
    Matrix.kroneckerMap_apply, Matrix.diagonal_apply, Matrix.one_apply] at h0 h2
  rw [← h0] at h2
  norm_num at h2

end CSD.RecordLayer

end
