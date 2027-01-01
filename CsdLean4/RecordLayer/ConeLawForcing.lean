/-
Copyright (c) 2026 Zayn Blore. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zayn Blore
-/
module

public import CsdLean4.RecordLayer.ConeLawClassification

/-!
# What forces one shell: two internal components and no preferred direction

**Category:** 7-SigmaLayer (the record layer). The author's programme "Emergence of
Lorentzian Spacetime and Relativistic Causality from Sigma" (2026-12-31), item M3 of
`specs/lorentzian-causality-programme.md` §7, the search the author asked for on 2027-01-01
("I said search"); BACKLOG #449. No new assumption.

**What was there.** `RecordLayer/ConeLawClassification.lean` shows that the supplied law is
equivalent to the mass shell: a first-order law has one energy magnitude for all internal
states exactly when its matrices satisfy Clifford relations. That left the shell as an
assumption. Milestone M8 (UO-18) of the plan compares laws by the observers' own check and
rejects some; it forces nothing. No module asks which simpler property gives the shell.

**What is here.** A search among properties simpler than the shell, at the symbol.

* `mul_self_fin_two` — every `2 × 2` matrix satisfies `H² = tr(H) H − det(H) · 1`;
* ★★ `mul_self_of_trace_eq_zero_two` — **a `2 × 2` matrix of trace zero squares to a multiple
  of the identity**; `neg_det_of_isHermitian_trace_zero` (for a Hermitian one the multiple is
  `(H₀₀)² + |H₀₁|²`);
* ★★ `trace_eq_zero_or_scalar_of_mul_self` — the converse: a `2 × 2` matrix whose square is
  a multiple of the identity has trace zero or is itself a multiple of the identity;
* ★★★ `singleShell_of_trace_zero_two` — **with two internal components, a Hermitian law
  whose matrices have trace zero has one shell.** No Clifford relation is assumed;
* ★★ `trace_eq_zero_of_inversion` — **no preferred direction gives trace zero**: if some
  invertible `P` carries the symbol at `x` to the symbol at `−x`, every matrix of a
  first-order law has trace zero (any internal dimension);
* ★★★ `singleShell_of_inversion_two` — **two internal components, first order, no preferred
  direction: one shell follows**;
* ★★ `eq_zero_of_inversion_one` — **with one internal component a first-order law with no
  preferred direction is zero**: a one-component carrier cannot propagate at first order;
* `fourSpeeds`, `fourSpeeds_isHermitian`, `fourSpeeds_trace`, `fourSpeeds_inversion`,
  ★★ `not_singleShell_fourSpeeds` — **with four internal components the same properties do
  not give one shell**: a Hermitian first-order law of trace zero with no preferred
  direction and two internal speeds.

## What this establishes

In the smallest internal space in which a first-order law can propagate, the mass shell is
not a separate assumption. It follows from the law being of first order and having no
preferred direction. With one component those two properties leave no law at all, which is
why the one-component carrier of the corpus is of second order and its clock is not
dilated. With four components (the corpus's family in three dimensions with a rest energy)
the shell does not follow, and the Clifford relations remain supplied there.

## Exact scope

* **Symbols.** The statements are about the matrices of the law at a momentum. The lattice
  statements are the existing corpus for the Clifford family.
* **First order is still a hypothesis** of `singleShell_of_inversion_two`.
  `singleShell_of_trace_zero_two` and `mul_self_of_trace_eq_zero_two` do not need it: any
  two-component symbol of trace zero has one shell at each momentum.
* **"No preferred direction" is the inversion only**: one invertible matrix `P` with
  `P H(x) P⁻¹ = H(−x)`. Rotations are not used.
* **Not derived from `Σ`.** Two components, first order and no preferred direction are
  properties of the law. They are simpler than the shell and do not contain it; whether the
  account's `Σ` has them is not answered here.
* **That a shell is quadratic near its least value**, so of the Lorentz form there, is not
  proved.

References: `specs/future-work.md` (records to spacetime); `specs/BACKLOG.md` #449;
`specs/lorentzian-causality-programme.md` (§7 M3, §15, §17);
`specs/unified-record-spacetime-plan.md` (UA-8, UO-18, UD-350, UD-353, UD-551, UD-553);
`RecordLayer/ConeLawClassification.lean` (`linSymbol`, `SingleShell`,
`singleShell_iff_exists_cliffordForm`, `not_singleShell_twoSpeeds`);
`CV/SchrodingerLatticeD.lean` (`lattice_schr_clock`, the one-component carrier);
`RecordLayer/SchrodingerClockCount.lean` (`schr_clock_count`).
-/

@[expose] public section

noncomputable section

open CSD.CV Matrix

namespace CSD.RecordLayer

/-! ### Two internal components -/

/-- Every `2 × 2` matrix satisfies its characteristic equation. -/
theorem mul_self_fin_two (H : Matrix (Fin 2) (Fin 2) ℂ) :
    H * H = H.trace • H - H.det • (1 : Matrix (Fin 2) (Fin 2) ℂ) := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [Matrix.mul_apply, Fin.sum_univ_two, Matrix.trace_fin_two, Matrix.det_fin_two] <;>
    ring

/-- ★★ **A `2 × 2` matrix of trace zero squares to a multiple of the identity.** -/
theorem mul_self_of_trace_eq_zero_two {H : Matrix (Fin 2) (Fin 2) ℂ} (h : H.trace = 0) :
    H * H = (-H.det) • (1 : Matrix (Fin 2) (Fin 2) ℂ) := by
  rw [mul_self_fin_two, h, zero_smul, zero_sub, neg_smul]

/-- For a Hermitian `2 × 2` matrix of trace zero the multiple is `(H₀₀)² + |H₀₁|²`. -/
theorem neg_det_of_isHermitian_trace_zero {H : Matrix (Fin 2) (Fin 2) ℂ}
    (hH : H.IsHermitian) (h : H.trace = 0) :
    -H.det = (((H 0 0).re ^ 2 + ‖H 0 1‖ ^ 2 : ℝ) : ℂ) := by
  have h11 : H 1 1 = -H 0 0 := by
    rw [Matrix.trace_fin_two] at h
    linear_combination h
  have h10 : H 1 0 = (starRingEnd ℂ) (H 0 1) := (hH.apply 1 0).symm
  have h00 : ((H 0 0).re : ℂ) = H 0 0 := Complex.conj_eq_iff_re.1 (hH.apply 0 0)
  rw [Matrix.det_fin_two, h11, h10]
  push_cast
  rw [h00, ← Complex.mul_conj']
  ring

/-- ★★ **The converse**: a `2 × 2` matrix whose square is a multiple of the identity has
trace zero or is a multiple of the identity. -/
theorem trace_eq_zero_or_scalar_of_mul_self {H : Matrix (Fin 2) (Fin 2) ℂ} {q : ℂ}
    (h : H * H = q • (1 : Matrix (Fin 2) (Fin 2) ℂ)) :
    H.trace = 0 ∨ ∃ c : ℂ, H = c • (1 : Matrix (Fin 2) (Fin 2) ℂ) := by
  by_cases ht : H.trace = 0
  · exact Or.inl ht
  · refine Or.inr ⟨(q + H.det) / H.trace, ?_⟩
    have h1 : H.trace • H = (q + H.det) • (1 : Matrix (Fin 2) (Fin 2) ℂ) := by
      have h2 := mul_self_fin_two H
      rw [h] at h2
      rw [add_smul, h2]
      abel
    have h3 : H = (H.trace)⁻¹ • (H.trace • H) := by
      rw [smul_smul, inv_mul_cancel₀ ht, one_smul]
    rw [h1, smul_smul] at h3
    rw [div_eq_inv_mul]
    exact h3

section Law

variable {κ : Type*} [Fintype κ]

theorem linSymbol_trace {S : Type*} [Fintype S] (A : κ → Matrix S S ℂ)
    (x : κ → ℝ) : (linSymbol A x).trace = ∑ a, (x a : ℂ) * (A a).trace := by
  simp only [linSymbol, Matrix.trace_sum, Matrix.trace_smul, smul_eq_mul]

/-- ★★★ **With two internal components, a Hermitian law whose matrices have trace zero has
one shell.** -/
theorem singleShell_of_trace_zero_two {A : κ → Matrix (Fin 2) (Fin 2) ℂ}
    (hA : ∀ a, (A a).IsHermitian) (ht : ∀ a, (A a).trace = 0) : SingleShell A := by
  intro x
  have h0 : (linSymbol A x).trace = 0 := by
    rw [linSymbol_trace]
    exact Finset.sum_eq_zero fun a _ => by rw [ht a, mul_zero]
  refine ⟨(linSymbol A x 0 0).re ^ 2 + ‖linSymbol A x 0 1‖ ^ 2, ?_⟩
  rw [mul_self_of_trace_eq_zero_two h0,
    neg_det_of_isHermitian_trace_zero (linSymbol_isHermitian hA x) h0]

end Law

/-! ### No preferred direction -/

section Inversion

variable {κ S : Type*} [Fintype κ] [DecidableEq κ] [Fintype S] [DecidableEq S]

omit [DecidableEq κ] [Fintype S] [DecidableEq S] in
theorem linSymbol_neg (A : κ → Matrix S S ℂ) (x : κ → ℝ) :
    linSymbol A (-x) = -linSymbol A x := by
  simp only [linSymbol, Pi.neg_apply, Complex.ofReal_neg, neg_smul, Finset.sum_neg_distrib]

/-- ★★ **No preferred direction gives trace zero.** If an invertible `P` carries the symbol
at `x` to the symbol at `−x`, every matrix of the law has trace zero. -/
theorem trace_eq_zero_of_inversion {A : κ → Matrix S S ℂ} {P Pinv : Matrix S S ℂ}
    (hP : Pinv * P = 1) (h : ∀ x : κ → ℝ, P * linSymbol A x * Pinv = linSymbol A (-x))
    (a : κ) : (A a).trace = 0 := by
  have h1 := h (Pi.single a 1)
  rw [linSymbol_neg, linSymbol_single] at h1
  have h2 := congrArg Matrix.trace h1
  rw [Matrix.trace_mul_comm, ← Matrix.mul_assoc, hP, Matrix.one_mul, Matrix.trace_neg] at h2
  have h3 : (2 : ℂ) * (A a).trace = 0 := by linear_combination h2
  exact (mul_eq_zero.1 h3).resolve_left two_ne_zero

end Inversion

/-- ★★★ **Two internal components, first order, no preferred direction: one shell.** -/
theorem singleShell_of_inversion_two {κ : Type*} [Fintype κ] [DecidableEq κ]
    {A : κ → Matrix (Fin 2) (Fin 2) ℂ} (hA : ∀ a, (A a).IsHermitian)
    {P Pinv : Matrix (Fin 2) (Fin 2) ℂ} (hP : Pinv * P = 1)
    (h : ∀ x : κ → ℝ, P * linSymbol A x * Pinv = linSymbol A (-x)) : SingleShell A :=
  singleShell_of_trace_zero_two hA (trace_eq_zero_of_inversion hP h)

/-- ★★ **With one internal component a first-order law with no preferred direction is
zero.** -/
theorem eq_zero_of_inversion_one {κ : Type*} [Fintype κ] [DecidableEq κ]
    {A : κ → Matrix (Fin 1) (Fin 1) ℂ} {P Pinv : Matrix (Fin 1) (Fin 1) ℂ}
    (hP : Pinv * P = 1) (h : ∀ x : κ → ℝ, P * linSymbol A x * Pinv = linSymbol A (-x))
    (a : κ) : A a = 0 := by
  have ht := trace_eq_zero_of_inversion hP h a
  rw [Matrix.trace_fin_one] at ht
  ext i j
  rw [Subsingleton.elim i 0, Subsingleton.elim j 0, ht]
  rfl

/-! ### Four internal components: the same properties do not give one shell -/

/-- A law on four internal components with the speeds `1` and `2`, each in both senses. -/
def fourSpeeds : Unit → Matrix (Fin 4) (Fin 4) ℂ := fun _ => Matrix.diagonal ![1, -1, 2, -2]

/-- The exchange of the two senses. -/
def fourSwap : Matrix (Fin 4) (Fin 4) ℂ := !![0, 1, 0, 0; 1, 0, 0, 0; 0, 0, 0, 1; 0, 0, 1, 0]

theorem fourSpeeds_isHermitian (a : Unit) : (fourSpeeds a).IsHermitian := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [fourSpeeds, Matrix.conjTranspose_apply]

theorem fourSpeeds_trace (a : Unit) : (fourSpeeds a).trace = 0 := by
  simp [fourSpeeds, Matrix.trace, Fin.sum_univ_four]

theorem fourSwap_mul_self : fourSwap * fourSwap = 1 := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [fourSwap, Matrix.mul_apply, Fin.sum_univ_four]

/-- The law has no preferred direction: the exchange carries `H(x)` to `H(−x)`. -/
theorem fourSpeeds_inversion (x : Unit → ℝ) :
    fourSwap * linSymbol fourSpeeds x * fourSwap = linSymbol fourSpeeds (-x) := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [fourSwap, fourSpeeds, linSymbol, Matrix.mul_apply, Fin.sum_univ_four,
      Matrix.vecMul, dotProduct, Matrix.diagonal_apply]

/-- ★★ **Hermitian, first order, trace zero, no preferred direction, and no single
shell.** -/
theorem not_singleShell_fourSpeeds : ¬ SingleShell fourSpeeds := by
  intro h
  obtain ⟨q, hq⟩ := h (fun _ => 1)
  have h0 := congrFun (congrFun hq 0) 0
  have h2 := congrFun (congrFun hq 2) 2
  simp [linSymbol, fourSpeeds, Matrix.mul_apply, Matrix.diagonal_apply] at h0 h2
  rw [← h0] at h2
  norm_num at h2

end CSD.RecordLayer

end
