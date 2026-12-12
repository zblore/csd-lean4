/-
Copyright (c) 2026 Zayn Blore. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zayn Blore
-/
module

public import CsdLean4.RecordLayer.ScalarCellLawUniqueness

/-!
# RecordLayer/CompositeCellLawUniqueness: which joint cell laws on two qubits are Born's

**Category:** 7-SigmaLayer (the record layer's own foundations). BACKLOG #19, composite
route. No new assumption is adopted: the four conditions below are hypotheses of a theorem,
and whether the record layer meets them is not decided here.

A joint cell law is a map `F` from the four joint weights to four rates. The composition
rule is the one of `RecordLayer/CompositeCellLawFreedom.lean`.

## The theorems

A law `F` is assumed to be a function of the four weights, so the phases of the amplitudes
do not enter (A, in the type of `F`), and to map the simplex to itself.

★★ `compositeCellLaw_eq_self_of_factorisations`: `F` is the identity on the simplex (the
Born law) if

* (B) a zero weight gets rate zero;
* (D₃) in each of the three ways of reading the four cells as the outcomes of two parties
  (first party's outcome `0` is cells `{0, 1}`, or `{0, 2}`, or `{0, 3}`), the Hadamard
  matrix on the second party does not change the first party's marginal.

No symmetry of `F` under permutations of the cells is assumed, no continuity, and Gleason's
theorem is not used. The proof: by (D₃) on amplitudes `(√a, i√b, √c, i√d)`, each of the
three pair sums `F₀ + Fⱼ` is a function `gⱼ` of `p₀ + pⱼ`. By (B) on points with two zero
weights the three functions agree, `g(1) = 1` and `g(y) + g(1 − y) = 1`. By (B) on
`(x, y, 1 − x − y, 0)`, `g` is additive. It is non-negative, so `g(t) = t`
(`eq_mul_of_add_of_nonneg`). The three pair sums and the total give each coordinate.

★★ `compositeCellLaw_eq_self`, a corollary: the same conclusion from (B), no signalling in
the given factorisation only (D), and (C) `F` commutes with **every** permutation of the
four joint cells.

★★ `contextField_eq_momentMap_of_composite`: the corollary for a `ContextField 4` whose rate
is a function of the moment coordinates, with (D) stated as equality of the measures of the
first party's fibre basin. The conclusion is `c.rate = momentMap`.

## No signalling alone is not enough: the regression counterexample

`mixLaw p = (1 − w) p + w (r ⊗ c)` with `w = p₀₀ p₀₁ p₁₀ p₁₁` and `r`, `c` the two
marginals. ★ `mixLaw_regression`: it is simplex-valued, keeps both marginals, is continuous,
is the identity when any weight vanishes and on product distributions, commutes with
relabelling either party's outcomes and with exchanging the parties, does not signal under
any unitary on the second qubit, and is not the identity at `(1/2, 1/8, 1/8, 1/4)`. It fails
(C): `mixLaw_not_permCovariant`, at the exchange of cells `10` and `11`, which relabels
the second party's outcome when the first party's is `1`. It fails (D₃) in the diagonal
factorisation only: `mixLaw_signals_diagonal`. Every later uniqueness claim has to exclude
this law.

## Each hypothesis is needed

* without (B): `uniformLaw`, every rate `1/4` (`uniformLaw_meets_ACD`, `uniformLaw_not_zero`);
* without (C), or with (D) in two of the three factorisations only: `mixLaw`
  (`mixLaw_meets_ABD`, `mixLaw_signals_diagonal`);
* without (D): the squares law (`sqLaw_meets_ABC`, `sqLaw_signals`).

Exact scope: four outcomes on two qubits, one local unitary (the Hadamard matrix), one
party's marginal. The diagonal factorisation is the one in which a party's outcome is the
parity of the two qubits' outcomes; `mixLaw` shows that no condition on the given
factorisation alone, with relabelling by either party and exchange of the parties, is
enough. (D₃) and (C) each say that the cell law of a four-cell context does not depend on
how the cells are shared between two devices. Whether records written on the arena meet
that is open and is not claimed. Each package is equivalent to its conclusion (the identity
law meets it), so these are characterisations. Posit 1 and UO-20 are not discharged by this
module.

## References

`RecordLayer/ScalarCellLawUniqueness.lean` (`eq_mul_of_add_of_nonneg`, `NoSignalAlice`,
`scalarLaw`, `sqLaw_signals`); `RecordLayer/CompositeCellLawFreedom.lean` (`cellWeights`,
`bobAct`, `hadamard2`, `aliceBasin`, `unitRay`); `RecordLayer/GlobalBasin.lean`
(`ContextField`, `epistemicMeasure`); `RecordLayer/CellLawForced.lean`
(`torusGenerated_eq_momentMap`, the generation route, whose premise is about one system);
`specs/POSITS.md` (Posit 1); `specs/cell-law-scoping.md` (argument D and its cost);
`specs/future-work.md`.
-/

@[expose] public section

open MeasureTheory Matrix

namespace CSD
namespace RecordLayer

open LF4

/-- A point of the simplex of four joint weights: non-negative, with sum one. -/
def IsWeightVec (p : Fin 4 → ℝ) : Prop := (∀ i, 0 ≤ p i) ∧ ∑ i, p i = 1

/-! ### The marginal-preserving law -/

/-- The mixing weight `w = p₀₀ p₀₁ p₁₀ p₁₁`. -/
def mixWeight (p : Fin 4 → ℝ) : ℝ := p 0 * p 1 * p 2 * p 3

/-- **The marginal-preserving law** `(1 − w) p + w (r ⊗ c)`: the weights, mixed with the
product of their own two marginals. -/
def mixLaw (p : Fin 4 → ℝ) : Fin 4 → ℝ :=
  ![(1 - mixWeight p) * p 0 + mixWeight p * ((p 0 + p 1) * (p 0 + p 2)),
    (1 - mixWeight p) * p 1 + mixWeight p * ((p 0 + p 1) * (p 1 + p 3)),
    (1 - mixWeight p) * p 2 + mixWeight p * ((p 2 + p 3) * (p 0 + p 2)),
    (1 - mixWeight p) * p 3 + mixWeight p * ((p 2 + p 3) * (p 1 + p 3))]

lemma le_one_of_isWeightVec {p : Fin 4 → ℝ} (hp : IsWeightVec p) (i : Fin 4) :
    p i ≤ 1 := by
  rw [← hp.2]
  exact Finset.single_le_sum (fun j _ => hp.1 j) (Finset.mem_univ i)

lemma mixWeight_nonneg {p : Fin 4 → ℝ} (hp : IsWeightVec p) : 0 ≤ mixWeight p :=
  mul_nonneg (mul_nonneg (mul_nonneg (hp.1 0) (hp.1 1)) (hp.1 2)) (hp.1 3)

lemma mixWeight_le_one {p : Fin 4 → ℝ} (hp : IsWeightVec p) : mixWeight p ≤ 1 := by
  have h : ∀ a b : ℝ, a ≤ 1 → 0 ≤ b → b ≤ 1 → a * b ≤ 1 := fun a b ha hb hb1 =>
    (mul_le_mul ha hb1 hb zero_le_one).trans (by norm_num)
  exact h _ _ (h _ _ (h _ _ (le_one_of_isWeightVec hp 0) (hp.1 1)
    (le_one_of_isWeightVec hp 1)) (hp.1 2) (le_one_of_isWeightVec hp 2)) (hp.1 3)
    (le_one_of_isWeightVec hp 3)

/-- (1), (2) **Non-negative and normalised.** -/
theorem isWeightVec_mixLaw {p : Fin 4 → ℝ} (hp : IsWeightVec p) :
    IsWeightVec (mixLaw p) := by
  have hw0 := mixWeight_nonneg hp
  have hw1 := mixWeight_le_one hp
  have h0 := hp.1 0
  have h1 := hp.1 1
  have h2 := hp.1 2
  have h3 := hp.1 3
  have hs := hp.2
  rw [Fin.sum_univ_four] at hs
  refine ⟨fun k => ?_, ?_⟩
  · fin_cases k <;> simp only [mixLaw, Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons, Matrix.cons_val_two,
      Matrix.tail_cons, Matrix.cons_val_three] <;>
      exact add_nonneg (mul_nonneg (by linarith) (by assumption))
        (mul_nonneg hw0 (mul_nonneg (by linarith) (by linarith)))
  · simp only [mixLaw, Fin.sum_univ_four, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.head_cons, Matrix.cons_val_two, Matrix.tail_cons, Matrix.cons_val_three]
    have h3' : p 3 = 1 - p 0 - p 1 - p 2 := by linarith
    rw [h3']
    ring

/-- (3) **The first party's marginal is kept.** -/
theorem aliceFirst_mixLaw {p : Fin 4 → ℝ} (hsum : ∑ k, p k = 1) :
    aliceFirst (mixLaw p) = aliceFirst p := by
  rw [Fin.sum_univ_four] at hsum
  have h3' : p 3 = 1 - p 0 - p 1 - p 2 := by linarith
  simp only [aliceFirst, mixLaw, Matrix.cons_val_zero, Matrix.cons_val_one]
  rw [h3']
  ring

/-- (3) **The second party's marginal is kept.** -/
theorem bobFirst_mixLaw {p : Fin 4 → ℝ} (hsum : ∑ k, p k = 1) :
    mixLaw p 0 + mixLaw p 2 = p 0 + p 2 := by
  rw [Fin.sum_univ_four] at hsum
  have h3' : p 3 = 1 - p 0 - p 1 - p 2 := by linarith
  simp only [mixLaw, Matrix.cons_val_zero, Matrix.cons_val_two, Matrix.head_cons,
    Matrix.tail_cons]
  rw [h3']
  ring

/-- (4) **Continuous.** -/
theorem continuous_mixLaw : Continuous mixLaw := by
  refine continuous_pi fun k => ?_
  fin_cases k <;> simp only [mixLaw, mixWeight, Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk,
    Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons, Matrix.cons_val_two,
    Matrix.tail_cons, Matrix.cons_val_three] <;> fun_prop

/-- (5) **The identity when any weight vanishes.** -/
theorem mixLaw_eq_self_of_zero {p : Fin 4 → ℝ} (h : ∃ i, p i = 0) : mixLaw p = p := by
  have hw : mixWeight p = 0 := by
    obtain ⟨i, hi⟩ := h
    fin_cases i <;> simp_all [mixWeight]
  funext k
  fin_cases k <;> simp [mixLaw, hw]

/-- The product distribution with first-party weight `r` and second-party weight `c`. -/
def prodDist (r c : ℝ) : Fin 4 → ℝ := ![r * c, r * (1 - c), (1 - r) * c, (1 - r) * (1 - c)]

/-- (6) **The identity on product distributions.** -/
theorem mixLaw_prodDist (r c : ℝ) : mixLaw (prodDist r c) = prodDist r c := by
  funext k
  fin_cases k <;> simp [mixLaw, mixWeight, prodDist] <;> ring

/-- The witness `(1/2, 1/8, 1/8, 1/4)`. -/
noncomputable def mixWit : Fin 4 → ℝ := ![1 / 2, 1 / 8, 1 / 8, 1 / 4]

lemma isWeightVec_mixWit : IsWeightVec (mixWit) := by
  refine ⟨fun k => ?_, ?_⟩
  · fin_cases k <;> simp [mixWit]
  · simp [mixWit, Fin.sum_univ_four]
    norm_num

/-- (7) **Not the identity** at the correlated, positive witness. -/
theorem mixLaw_mixWit_ne : mixLaw mixWit ≠ mixWit := by
  intro h
  have := congrFun h 0
  simp [mixLaw, mixWeight, mixWit] at this
  norm_num at this

/-- Relabelling the first party's outcomes: cells `00 ↔ 10` and `01 ↔ 11`. -/
def rowSwap : Equiv.Perm (Fin 4) := Equiv.swap 0 2 * Equiv.swap 1 3

/-- Relabelling the second party's outcomes: cells `00 ↔ 01` and `10 ↔ 11`. -/
def colSwap : Equiv.Perm (Fin 4) := Equiv.swap 0 1 * Equiv.swap 2 3

/-- Exchanging the two parties: cells `01 ↔ 10`. -/
def partySwap : Equiv.Perm (Fin 4) := Equiv.swap 1 2

/-- Relabelling the second party's outcome when the first party's is `1`: cells
`10 ↔ 11`. It is not a relabelling by either party alone. -/
def condSwap : Equiv.Perm (Fin 4) := Equiv.swap 2 3

theorem mixLaw_rowSwap (p : Fin 4 → ℝ) : mixLaw (p ∘ rowSwap) = mixLaw p ∘ rowSwap := by
  funext k
  fin_cases k <;>
    simp [mixLaw, mixWeight, rowSwap, Equiv.swap_apply_def] <;> ring

theorem mixLaw_colSwap (p : Fin 4 → ℝ) : mixLaw (p ∘ colSwap) = mixLaw p ∘ colSwap := by
  funext k
  fin_cases k <;>
    simp [mixLaw, mixWeight, colSwap, Equiv.swap_apply_def] <;> ring

theorem mixLaw_partySwap (p : Fin 4 → ℝ) :
    mixLaw (p ∘ partySwap) = mixLaw p ∘ partySwap := by
  funext k
  fin_cases k <;>
    simp [mixLaw, mixWeight, partySwap, Equiv.swap_apply_def] <;> ring

/-- **`mixLaw` does not commute with every permutation of the joint cells.** It fails at
`condSwap`, on the witness. -/
theorem mixLaw_not_permCovariant :
    mixLaw (mixWit ∘ condSwap) ≠ mixLaw mixWit ∘ condSwap := by
  intro h
  have := congrFun h 0
  simp [mixLaw, mixWeight, mixWit, condSwap, Equiv.swap_apply_def] at this
  norm_num at this

/-- **`mixLaw` does not signal** under any unitary on the second qubit. -/
theorem noSignal_mixLaw {U : Matrix (Fin 2) (Fin 2) ℂ} (hU : Uᴴ * U = 1) :
    NoSignalAlice mixLaw U := by
  intro ψ h
  rw [aliceFirst_mixLaw h, aliceFirst_mixLaw ((sum_cellWeights_bobAct hU ψ).trans h),
    rowWeight_bobAct hU]

/-- ★ **The regression counterexample.** `mixLaw` is simplex-valued, keeps both marginals,
is continuous, is the identity when a weight vanishes and on product distributions, commutes
with relabelling either party's outcomes and with exchanging the parties, does not signal
under any unitary on the second qubit, and is not the identity. So no uniqueness theorem for
the Born law can rest on these conditions alone. -/
theorem mixLaw_regression :
    (∀ p, IsWeightVec p → IsWeightVec (mixLaw p)) ∧
    (∀ p : Fin 4 → ℝ, ∑ k, p k = 1 →
      aliceFirst (mixLaw p) = aliceFirst p ∧ mixLaw p 0 + mixLaw p 2 = p 0 + p 2) ∧
    Continuous mixLaw ∧
    (∀ p : Fin 4 → ℝ, (∃ i, p i = 0) → mixLaw p = p) ∧
    (∀ r c : ℝ, mixLaw (prodDist r c) = prodDist r c) ∧
    (∀ p : Fin 4 → ℝ, mixLaw (p ∘ rowSwap) = mixLaw p ∘ rowSwap ∧
      mixLaw (p ∘ colSwap) = mixLaw p ∘ colSwap ∧
      mixLaw (p ∘ partySwap) = mixLaw p ∘ partySwap) ∧
    (∀ U : Matrix (Fin 2) (Fin 2) ℂ, Uᴴ * U = 1 → NoSignalAlice mixLaw U) ∧
    IsWeightVec (mixWit) ∧ (∀ i, 0 < mixWit i) ∧ mixLaw mixWit ≠ mixWit :=
  ⟨fun _ hp => isWeightVec_mixLaw hp,
    fun _ hs => ⟨aliceFirst_mixLaw hs, bobFirst_mixLaw hs⟩, continuous_mixLaw,
    fun _ h => mixLaw_eq_self_of_zero h, mixLaw_prodDist,
    fun p => ⟨mixLaw_rowSwap p, mixLaw_colSwap p, mixLaw_partySwap p⟩,
    fun _ hU => noSignal_mixLaw hU, isWeightVec_mixWit,
    fun i => by fin_cases i <;> simp [mixWit], mixLaw_mixWit_ne⟩

/-! ### The amplitudes of the uniqueness proof -/

/-- The weights of `(√a, i√b, √c, i√d)` are `(a, b, c, d)`. -/
lemma cellWeights_phaseAmp {a b c d : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 ≤ c)
    (hd : 0 ≤ d) :
    cellWeights ![(Real.sqrt a : ℂ), Complex.I * Real.sqrt b, (Real.sqrt c : ℂ),
      Complex.I * Real.sqrt d] = ![a, b, c, d] := by
  funext k
  fin_cases k <;>
    simp [cellWeights, sq_abs, Real.sq_sqrt ha, Real.sq_sqrt hb, Real.sq_sqrt hc,
      Real.sq_sqrt hd]

/-- After the Hadamard matrix on the second qubit each row's weight is split evenly. -/
lemma cellWeights_bobAct_hadamard2_phaseAmp {a b c d : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b)
    (hc : 0 ≤ c) (hd : 0 ≤ d) :
    cellWeights (bobAct hadamard2 ![(Real.sqrt a : ℂ), Complex.I * Real.sqrt b,
      (Real.sqrt c : ℂ), Complex.I * Real.sqrt d])
      = ![(a + b) / 2, (a + b) / 2, (c + d) / 2, (c + d) / 2] := by
  have h2 : Real.sqrt 2 * Real.sqrt 2 = 2 := Real.mul_self_sqrt (by norm_num)
  have ha' : Real.sqrt a * Real.sqrt a = a := Real.mul_self_sqrt ha
  have hb' : Real.sqrt b * Real.sqrt b = b := Real.mul_self_sqrt hb
  have hc' : Real.sqrt c * Real.sqrt c = c := Real.mul_self_sqrt hc
  have hd' : Real.sqrt d * Real.sqrt d = d := Real.mul_self_sqrt hd
  funext k
  fin_cases k <;>
    simp [cellWeights, bobAct, hadamard2, Matrix.mulVec, dotProduct, Fin.sum_univ_two,
      Complex.sq_norm, Complex.normSq_apply]
  · linear_combination (Real.sqrt a * Real.sqrt a + Real.sqrt b * Real.sqrt b) / 4 * h2
      + (1 / 2 : ℝ) * ha' + (1 / 2 : ℝ) * hb'
  · linear_combination (Real.sqrt a * Real.sqrt a + Real.sqrt b * Real.sqrt b) / 4 * h2
      + (1 / 2 : ℝ) * ha' + (1 / 2 : ℝ) * hb'
  · linear_combination (Real.sqrt c * Real.sqrt c + Real.sqrt d * Real.sqrt d) / 4 * h2
      + (1 / 2 : ℝ) * hc' + (1 / 2 : ℝ) * hd'
  · linear_combination (Real.sqrt c * Real.sqrt c + Real.sqrt d * Real.sqrt d) / 4 * h2
      + (1 / 2 : ℝ) * hc' + (1 / 2 : ℝ) * hd'

/-- Every point of the simplex is the weight vector of a normalised amplitude vector. -/
lemma exists_amp_of_isWeightVec {p : Fin 4 → ℝ} (hp : IsWeightVec p) :
    ∃ ψ : Fin 4 → ℂ, cellWeights ψ = p := by
  refine ⟨![(Real.sqrt (p 0) : ℂ), Complex.I * Real.sqrt (p 1), (Real.sqrt (p 2) : ℂ),
    Complex.I * Real.sqrt (p 3)], ?_⟩
  rw [cellWeights_phaseAmp (hp.1 0) (hp.1 1) (hp.1 2) (hp.1 3)]
  funext k
  fin_cases k <;> rfl

/-- Any two distinct cells are the images of cells `0` and `1` under a permutation. -/
lemma exists_perm_zero_one {i j : Fin 4} (hij : i ≠ j) :
    ∃ σ : Equiv.Perm (Fin 4), σ 0 = i ∧ σ 1 = j := by
  have hki : i ≠ Equiv.swap (0 : Fin 4) i 1 := by
    intro h
    have h' : Equiv.swap (0 : Fin 4) i 0 = Equiv.swap (0 : Fin 4) i 1 := by
      rw [Equiv.swap_apply_left]
      exact h
    exact absurd ((Equiv.swap (0 : Fin 4) i).injective h') (by decide)
  refine ⟨Equiv.swap (Equiv.swap (0 : Fin 4) i 1) j * Equiv.swap 0 i, ?_, ?_⟩
  · rw [Equiv.Perm.mul_apply, Equiv.swap_apply_left, Equiv.swap_apply_of_ne_of_ne hki hij]
  · rw [Equiv.Perm.mul_apply, Equiv.swap_apply_left]

/-! ### The uniqueness theorems -/

lemma isWeightVec_mk {a b c d : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 ≤ c) (hd : 0 ≤ d)
    (h : a + b + c + d = 1) : IsWeightVec ![a, b, c, d] := by
  refine ⟨fun k => ?_, ?_⟩
  · fin_cases k
    exacts [ha, hb, hc, hd]
  · rw [Fin.sum_univ_four]
    exact h

lemma isWeightVec_comp {p : Fin 4 → ℝ} (hp : IsWeightVec p) (σ : Equiv.Perm (Fin 4)) :
    IsWeightVec (p ∘ σ) :=
  ⟨fun x => hp.1 _, by rw [← hp.2]; exact Equiv.sum_comp σ p⟩

lemma isWeightVec_cellWeights {ψ : Fin 4 → ℂ} (h : ∑ k, cellWeights ψ k = 1) :
    IsWeightVec (cellWeights ψ) :=
  ⟨fun _ => sq_nonneg _, h⟩

/-- **The law read in another factorisation.** `σ` says which cell each label of the
two-party indexing stands for: the first party's outcome `0` is cells `σ 0` and `σ 1`. The
weights `q` are listed in the two-party indexing, and so are the rates returned. -/
def relabelLaw (σ : Equiv.Perm (Fin 4)) (F : (Fin 4 → ℝ) → Fin 4 → ℝ) :
    (Fin 4 → ℝ) → Fin 4 → ℝ := fun q => F (q ∘ σ.symm) ∘ σ

/-- (D) on amplitudes `(√a, i√b, √c, i√d)`: the first row's rate is the rate at the evenly
split weights, which depend on the first row's weight alone. -/
lemma rowRate_of_noSignal {F : (Fin 4 → ℝ) → Fin 4 → ℝ} (hns : NoSignalAlice F hadamard2)
    (p : Fin 4 → ℝ) (hp : IsWeightVec p) :
    F p 0 + F p 1 = aliceFirst (F ![(p 0 + p 1) / 2, (p 0 + p 1) / 2,
      (1 - (p 0 + p 1)) / 2, (1 - (p 0 + p 1)) / 2]) := by
  obtain ⟨hnn, hsum⟩ := hp
  have hw := cellWeights_phaseAmp (hnn 0) (hnn 1) (hnn 2) (hnn 3)
  have hpe : ![p 0, p 1, p 2, p 3] = p := by
    funext k
    fin_cases k <;> rfl
  rw [hpe] at hw
  have h := hns _ (by rw [hw]; exact hsum)
  rw [cellWeights_bobAct_hadamard2_phaseAmp (hnn 0) (hnn 1) (hnn 2) (hnn 3), hw] at h
  have h23 : p 2 + p 3 = 1 - (p 0 + p 1) := by
    rw [Fin.sum_univ_four] at hsum
    linarith
  rw [h23] at h
  exact h.symm

/-- The same for the pair of cells `σ 0`, `σ 1`, when the law read in the factorisation `σ`
does not signal. -/
lemma pairRate_of_noSignal {F : (Fin 4 → ℝ) → Fin 4 → ℝ} (σ : Equiv.Perm (Fin 4))
    (hns : NoSignalAlice (relabelLaw σ F) hadamard2) :
    ∃ g : ℝ → ℝ, ∀ p, IsWeightVec p → F p (σ 0) + F p (σ 1) = g (p (σ 0) + p (σ 1)) := by
  refine ⟨fun t => aliceFirst (relabelLaw σ F ![t / 2, t / 2, (1 - t) / 2, (1 - t) / 2]),
    fun p hp => ?_⟩
  have h := rowRate_of_noSignal hns (p ∘ σ) (isWeightVec_comp hp σ)
  have e : (p ∘ σ) ∘ σ.symm = p := by
    funext k
    simp
  simp only [relabelLaw, e, Function.comp_apply] at h
  exact h

/-- ★★ **A joint cell law that does not signal in any of the three factorisations is the
Born law.** Let `F` map the four joint weights to four rates, simplex to simplex, and give a
zero weight rate zero (B). The four cells can be read as the outcomes of two parties in
three ways: first party's outcome `0` is cells `{0, 1}`, or `{0, 2}`, or `{0, 3}`. If in
each of the three the Hadamard matrix on the second party does not change the first party's
marginal (D), then `F p = p` on the simplex. No symmetry under permutations of the cells is
assumed, and no continuity. -/
theorem compositeCellLaw_eq_self_of_factorisations {F : (Fin 4 → ℝ) → Fin 4 → ℝ}
    (hsimp : ∀ p, IsWeightVec p → IsWeightVec (F p))
    (hzero : ∀ p, IsWeightVec p → ∀ i, p i = 0 → F p i = 0)
    (h1 : NoSignalAlice F hadamard2)
    (h2 : NoSignalAlice (relabelLaw (Equiv.swap 1 2) F) hadamard2)
    (h3 : NoSignalAlice (relabelLaw (Equiv.swap 1 3) F) hadamard2) :
    ∀ p, IsWeightVec p → F p = p := by
  obtain ⟨g1, E1⟩ : ∃ g : ℝ → ℝ, ∀ p, IsWeightVec p → F p 0 + F p 1 = g (p 0 + p 1) :=
    ⟨fun t => aliceFirst (F ![t / 2, t / 2, (1 - t) / 2, (1 - t) / 2]),
      fun p hp => rowRate_of_noSignal h1 p hp⟩
  obtain ⟨g2, E2⟩ := pairRate_of_noSignal (Equiv.swap 1 2) h2
  obtain ⟨g3, E3⟩ := pairRate_of_noSignal (Equiv.swap 1 3) h3
  rw [show Equiv.swap (1 : Fin 4) 2 0 = 0 from by decide,
    show Equiv.swap (1 : Fin 4) 2 1 = 2 from by decide] at E2
  rw [show Equiv.swap (1 : Fin 4) 3 0 = 0 from by decide,
    show Equiv.swap (1 : Fin 4) 3 1 = 3 from by decide] at E3
  -- the three equations at a point given by its coordinates
  have E1' : ∀ (a b c d : ℝ) (h : IsWeightVec ![a, b, c, d]),
      F ![a, b, c, d] 0 + F ![a, b, c, d] 1 = g1 (a + b) := fun a b c d h => E1 _ h
  have E2' : ∀ (a b c d : ℝ) (h : IsWeightVec ![a, b, c, d]),
      F ![a, b, c, d] 0 + F ![a, b, c, d] 2 = g2 (a + c) := fun a b c d h => E2 _ h
  have E3' : ∀ (a b c d : ℝ) (h : IsWeightVec ![a, b, c, d]),
      F ![a, b, c, d] 0 + F ![a, b, c, d] 3 = g3 (a + d) := fun a b c d h => E3 _ h
  have S' : ∀ (a b c d : ℝ) (h : IsWeightVec ![a, b, c, d]),
      F ![a, b, c, d] 0 + F ![a, b, c, d] 1 + F ![a, b, c, d] 2 + F ![a, b, c, d] 3 = 1 :=
    fun a b c d h => by
      have := (hsimp _ h).2
      rwa [Fin.sum_univ_four] at this
  -- the three functions agree on `[0, 1]`
  have h13 : ∀ x : ℝ, 0 ≤ x → x ≤ 1 → g3 x = g1 x ∧ 0 ≤ g1 x := by
    intro x hx hx1
    have hm : IsWeightVec ![x, 0, 1 - x, 0] :=
      isWeightVec_mk hx le_rfl (by linarith) le_rfl (by ring)
    have a := E1' _ _ _ _ hm
    have b := E3' _ _ _ _ hm
    have z1 : F ![x, 0, 1 - x, 0] 1 = 0 := hzero _ hm 1 rfl
    have z3 : F ![x, 0, 1 - x, 0] 3 = 0 := hzero _ hm 3 rfl
    rw [z1, add_zero, add_zero] at a
    rw [z3, add_zero, add_zero] at b
    exact ⟨by rw [← a, ← b], by rw [← a]; exact (hsimp _ hm).1 0⟩
  have h12 : ∀ x : ℝ, 0 ≤ x → x ≤ 1 → g2 x = g1 x := by
    intro x hx hx1
    have hm : IsWeightVec ![x, 0, 0, 1 - x] :=
      isWeightVec_mk hx le_rfl le_rfl (by linarith) (by ring)
    have a := E1' _ _ _ _ hm
    have b := E2' _ _ _ _ hm
    have z1 : F ![x, 0, 0, 1 - x] 1 = 0 := hzero _ hm 1 rfl
    have z2 : F ![x, 0, 0, 1 - x] 2 = 0 := hzero _ hm 2 rfl
    rw [z1, add_zero, add_zero] at a
    rw [z2, add_zero, add_zero] at b
    rw [← a, ← b]
  have hg1 : g1 1 = 1 := by
    have hm : IsWeightVec ![1, 0, 0, 0] :=
      isWeightVec_mk zero_le_one le_rfl le_rfl le_rfl (by ring)
    have a := E1' _ _ _ _ hm
    have s := S' _ _ _ _ hm
    have z1 : F ![1, 0, 0, 0] 1 = 0 := hzero _ hm 1 rfl
    have z2 : F ![1, 0, 0, 0] 2 = 0 := hzero _ hm 2 rfl
    have z3 : F ![1, 0, 0, 0] 3 = 0 := hzero _ hm 3 rfl
    rw [z1, add_zero, add_zero] at a
    rw [z1, z2, z3] at s
    rw [← a]
    linarith
  -- `g(y) + g(1 − y) = 1`
  have hcompl : ∀ y : ℝ, 0 ≤ y → y ≤ 1 → g1 y + g1 (1 - y) = 1 := by
    intro y hy hy1
    have hm : IsWeightVec ![0, y, 1 - y, 0] :=
      isWeightVec_mk le_rfl hy (by linarith) le_rfl (by ring)
    have a := E1' _ _ _ _ hm
    have b := E2' _ _ _ _ hm
    have s := S' _ _ _ _ hm
    have z0 : F ![0, y, 1 - y, 0] 0 = 0 := hzero _ hm 0 rfl
    have z3 : F ![0, y, 1 - y, 0] 3 = 0 := hzero _ hm 3 rfl
    rw [z0, zero_add, zero_add] at a b
    rw [h12 (1 - y) (by linarith) (by linarith)] at b
    rw [z0, z3, a, b] at s
    linarith
  -- additivity
  have hadd : ∀ x y : ℝ, 0 ≤ x → 0 ≤ y → x + y ≤ 1 → g1 (x + y) = g1 x + g1 y := by
    intro x y hx hy hxy
    have hm : IsWeightVec ![x, y, 1 - x - y, 0] :=
      isWeightVec_mk hx hy (by linarith) le_rfl (by ring)
    have a := E1' _ _ _ _ hm
    have b := E2' _ _ _ _ hm
    have c := E3' _ _ _ _ hm
    have s := S' _ _ _ _ hm
    have z3 : F ![x, y, 1 - x - y, 0] 3 = 0 := hzero _ hm 3 rfl
    rw [z3, add_zero, add_zero, (h13 x hx (by linarith)).1] at c
    rw [show x + (1 - x - y) = 1 - y by ring, h12 (1 - y) (by linarith) (by linarith)] at b
    have hc := hcompl y hy (by linarith)
    rw [← a]
    rw [z3] at s
    linarith
  have hghalf : g1 (1 / 2) = 1 / 2 := by
    have := hcompl (1 / 2) (by norm_num) (by norm_num)
    rw [show (1 : ℝ) - 1 / 2 = 1 / 2 by norm_num] at this
    linarith
  have hgid : ∀ t : ℝ, 0 ≤ t → t ≤ 1 → g1 t = t := by
    intro t ht0 ht1
    rcases eq_or_lt_of_le ht1 with h | h
    · rw [h, hg1]
    · rw [eq_mul_of_add_of_nonneg (fun x y hx hy hxy => hadd x y hx hy hxy.le)
        (fun x hx hx1 => (h13 x hx hx1.le).2) t ht0 h, hghalf]
      ring
  -- the three equations and the sum give each coordinate
  intro p hp
  have hs := hp.2
  rw [Fin.sum_univ_four] at hs
  have h0 := hp.1 0
  have h1' := hp.1 1
  have h2' := hp.1 2
  have h3' := hp.1 3
  have a := E1 p hp
  have b := E2 p hp
  have c := E3 p hp
  rw [hgid _ (by linarith) (by linarith)] at a
  rw [h12 _ (by linarith) (by linarith), hgid _ (by linarith) (by linarith)] at b
  rw [(h13 _ (by linarith) (by linarith)).1, hgid _ (by linarith) (by linarith)] at c
  have s := (hsimp p hp).2
  rw [Fin.sum_univ_four] at s
  funext k
  fin_cases k <;> simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk] <;> linarith

/-- A law that commutes with a permutation of the cells reads the same in that
factorisation, on the simplex. -/
lemma noSignal_relabelLaw {F : (Fin 4 → ℝ) → Fin 4 → ℝ}
    (hperm : ∀ σ : Equiv.Perm (Fin 4), ∀ p, IsWeightVec p → F (p ∘ σ) = F p ∘ σ)
    (hns : NoSignalAlice F hadamard2) (σ : Equiv.Perm (Fin 4)) :
    NoSignalAlice (relabelLaw σ F) hadamard2 := by
  have hrel : ∀ q, IsWeightVec q → relabelLaw σ F q = F q := fun q hq => by
    funext k
    simp [relabelLaw, hperm σ.symm q hq]
  intro ψ h
  rw [hrel _ (isWeightVec_cellWeights h), hrel _ (isWeightVec_cellWeights
    ((sum_cellWeights_bobAct hadamard2_unitary ψ).trans h))]
  exact hns ψ h

/-- ★★ **A joint cell law on two qubits with (B), (C) and (D) is the Born law.** Let `F` map
the four joint weights to four rates, simplex to simplex. If a zero weight gets rate zero,
`F` commutes with every permutation of the four cells, and the Hadamard matrix on the second
qubit does not change the first party's marginal, then `F p = p` on the simplex. A corollary
of `compositeCellLaw_eq_self_of_factorisations`. -/
theorem compositeCellLaw_eq_self {F : (Fin 4 → ℝ) → Fin 4 → ℝ}
    (hsimp : ∀ p, IsWeightVec p → IsWeightVec (F p))
    (hzero : ∀ p, IsWeightVec p → ∀ i, p i = 0 → F p i = 0)
    (hperm : ∀ σ : Equiv.Perm (Fin 4), ∀ p, IsWeightVec p → F (p ∘ σ) = F p ∘ σ)
    (hns : NoSignalAlice F hadamard2) :
    ∀ p, IsWeightVec p → F p = p :=
  compositeCellLaw_eq_self_of_factorisations hsimp hzero hns
    (noSignal_relabelLaw hperm hns _) (noSignal_relabelLaw hperm hns _)

/-- **`mixLaw` signals in the diagonal factorisation.** Read with the first party's outcome
`0` as cells `{00, 11}`, the Hadamard matrix on the second party changes the first party's
marginal at some state. It does not signal in the other two factorisations. -/
theorem mixLaw_signals_diagonal :
    ¬ NoSignalAlice (relabelLaw (Equiv.swap 1 3) mixLaw) hadamard2 := by
  intro h3
  have h2 : NoSignalAlice (relabelLaw (Equiv.swap 1 2) mixLaw) hadamard2 := by
    have hrel : relabelLaw (Equiv.swap 1 2) mixLaw = mixLaw := by
      funext q
      have := mixLaw_partySwap (q ∘ partySwap)
      have e : (q ∘ partySwap) ∘ partySwap = q := by
        funext k
        simp [partySwap]
      rw [e] at this
      simp only [relabelLaw, Equiv.symm_swap]
      rw [show (Equiv.swap (1 : Fin 4) 2) = partySwap from rfl, this]
    rw [hrel]
    exact noSignal_mixLaw hadamard2_unitary
  exact mixLaw_mixWit_ne (compositeCellLaw_eq_self_of_factorisations
    (fun _ hp => isWeightVec_mixLaw hp)
    (fun p _ i hi => by rw [mixLaw_eq_self_of_zero ⟨i, hi⟩, hi])
    (noSignal_mixLaw hadamard2_unitary) h2 h3 mixWit isWeightVec_mixWit)

/-- ★★ **The same for a context field, at the level of fibre basins.** Let `c` be a
`ContextField 4` whose rate is a function `L` of the moment coordinates (A). If `L` gives a
zero weight rate zero (B), commutes with every permutation of the four cells (C), and the
measure of the first party's basin is unchanged by the Hadamard matrix on the second qubit
at every normalised state (D), then `c`'s rate is the moment map. -/
theorem contextField_eq_momentMap_of_composite (c : ContextField 4)
    (L : (Fin 4 → ℝ) → Fin 4 → ℝ) (hL : ∀ p, c.rate p = L (momentMap p))
    (hzero : ∀ p, IsWeightVec p → ∀ i, p i = 0 → L p i = 0)
    (hperm : ∀ σ : Equiv.Perm (Fin 4), ∀ p, IsWeightVec p → L (p ∘ σ) = L p ∘ σ)
    (hns : ∀ (ψ : Fin 4 → ℂ) (h : ∑ k, cellWeights ψ k = 1)
      (h' : ∑ k, cellWeights (bobAct hadamard2 ψ) k = 1),
      epistemicMeasure (unitRay (bobAct hadamard2 ψ) h') (aliceBasin c)
        = epistemicMeasure (unitRay ψ h) (aliceBasin c)) :
    c.rate = momentMap := by
  have hrate : ∀ (ψ : Fin 4 → ℂ) (h : ∑ k, cellWeights ψ k = 1),
      c.rate (unitRay ψ h) = L (cellWeights ψ) := fun ψ h => by
    rw [hL, momentMap_unitRay]
  have hsimp : ∀ p, IsWeightVec p → IsWeightVec (L p) := by
    intro p hp
    obtain ⟨ψ, hψ⟩ := exists_amp_of_isWeightVec hp
    have h : ∑ k, cellWeights ψ k = 1 := by rw [hψ]; exact hp.2
    rw [← hψ, ← hrate ψ h]
    exact ⟨c.nonneg _, c.sum_one _⟩
  have hns' : NoSignalAlice L hadamard2 := by
    intro ψ h
    have h' : ∑ k, cellWeights (bobAct hadamard2 ψ) k = 1 :=
      (sum_cellWeights_bobAct hadamard2_unitary ψ).trans h
    have hnn : ∀ q, 0 ≤ aliceFirst (c.rate q) := fun q =>
      add_nonneg (c.nonneg q 0) (c.nonneg q 1)
    have hm := hns ψ h h'
    rw [aliceBasin_prob, aliceBasin_prob, ENNReal.ofReal_eq_ofReal_iff (hnn _) (hnn _),
      hrate, hrate] at hm
    exact hm
  funext p
  rw [hL]
  exact compositeCellLaw_eq_self hsimp hzero hperm hns' (momentMap p)
    ⟨momentMap_nonneg p, momentMap_sum_eq_one p⟩

/-! ### Each hypothesis is needed -/

/-- The law that gives every cell rate `1/4`. -/
noncomputable def uniformLaw : (Fin 4 → ℝ) → Fin 4 → ℝ := fun _ _ => 1 / 4

/-- **Without (B).** The uniform law is simplex-valued, commutes with every permutation and
does not signal under any map on the second qubit. -/
theorem uniformLaw_meets_ACD :
    (∀ p : Fin 4 → ℝ, IsWeightVec (uniformLaw p)) ∧
    (∀ (σ : Equiv.Perm (Fin 4)) (p : Fin 4 → ℝ), uniformLaw (p ∘ σ) = uniformLaw p ∘ σ) ∧
    (∀ U : Matrix (Fin 2) (Fin 2) ℂ, NoSignalAlice uniformLaw U) := by
  refine ⟨fun p => ⟨fun _ => by simp [uniformLaw], ?_⟩, fun _ _ => rfl, fun _ _ _ => rfl⟩
  simp [uniformLaw]

/-- It gives a zero weight the rate `1/4`. -/
theorem uniformLaw_not_zero : uniformLaw ![1, 0, 0, 0] 1 ≠ 0 := by
  simp [uniformLaw]

/-- A scalar law commutes with every permutation of the cells. -/
theorem scalarLaw_comp_perm (f : ℝ → ℝ) {ι : Type*} [Fintype ι] (σ : Equiv.Perm ι)
    (p : ι → ℝ) : scalarLaw f (p ∘ σ) = scalarLaw f p ∘ σ := by
  funext i
  simp only [scalarLaw, Function.comp_apply]
  rw [Equiv.sum_comp σ fun j => f (p j)]

/-- **Without (D).** The squares law is simplex-valued, gives a zero weight rate zero and
commutes with every permutation. It signals (`sqLaw_signals`). -/
theorem sqLaw_meets_ABC :
    (∀ p, IsWeightVec p → IsWeightVec (scalarLaw (fun x => x ^ 2) p)) ∧
    (∀ (p : Fin 4 → ℝ) (i : Fin 4), p i = 0 → scalarLaw (fun x => x ^ 2) p i = 0) ∧
    (∀ (σ : Equiv.Perm (Fin 4)) (p : Fin 4 → ℝ),
      scalarLaw (fun x => x ^ 2) (p ∘ σ) = scalarLaw (fun x => x ^ 2) p ∘ σ) := by
  refine ⟨fun p hp => ?_, fun p i hi => by simp [scalarLaw, hi],
    fun σ p => scalarLaw_comp_perm _ σ p⟩
  have hden : (∑ j, (p j) ^ 2) ≠ 0 := by
    intro h0
    have hz := (Finset.sum_eq_zero_iff_of_nonneg fun j _ => sq_nonneg (p j)).mp h0
    have : ∑ j, p j = 0 := Finset.sum_eq_zero fun j hj => by
      have := hz j hj
      exact pow_eq_zero_iff (two_ne_zero) |>.mp this
    rw [hp.2] at this
    exact one_ne_zero this
  refine ⟨fun i => div_nonneg (sq_nonneg _) (Finset.sum_nonneg fun j _ => sq_nonneg _), ?_⟩
  simp only [scalarLaw]
  rw [← Finset.sum_div]
  exact div_self hden

/-- **Without (C)**: `mixLaw` meets (B) and (D), and is simplex-valued. -/
theorem mixLaw_meets_ABD :
    (∀ p, IsWeightVec p → IsWeightVec (mixLaw p)) ∧
    (∀ (p : Fin 4 → ℝ) (i : Fin 4), p i = 0 → mixLaw p i = 0) ∧
    NoSignalAlice mixLaw hadamard2 :=
  ⟨fun _ hp => isWeightVec_mixLaw hp,
    fun p i hi => by rw [mixLaw_eq_self_of_zero ⟨i, hi⟩, hi],
    noSignal_mixLaw hadamard2_unitary⟩

end RecordLayer
end CSD
