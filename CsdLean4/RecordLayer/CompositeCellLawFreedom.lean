/-
Copyright (c) 2026 Zayn Blore. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zayn Blore
-/
module

public import CsdLean4.RecordLayer.CellLawFreedom

/-!
# RecordLayer/CompositeCellLawFreedom: the squared-weight cell law signals on two qubits

**Category:** 7-SigmaLayer (the record layer's own foundations). BACKLOG #19, composite
route: `sqContext`, the rival cell law of `RecordLayer/CellLawFreedom.lean`, is tested on a
two-qubit carrier against a local operation on the second qubit. No new assumption.

## The joint composition rule being tested

The rule is stated here because the result is about this rule and no other. The two-qubit
carrier is `ℂ⁴` with the four joint cells indexed by `Fin 4`: cell `2a + b` is "the first
party reads `a`, the second reads `b`", so cells `0, 1` are the first party's outcome `0`.
The joint cell law is the single-system `ContextField 4` applied to the four joint weights.
For `sqContext 4` that is the squared weights divided by their sum over all four joint cells.
The first party's marginal for outcome `0` is the sum of the rates of cells `0` and `1`, and
at the level of the fibre it is the measure of the union of the two basins (`aliceBasin`).

Other ways to extend `sqContext` to a composite are not tested. A rule that applied the
squares to each party's reduced weights separately is a different rule, and nothing here
says it signals.

## What is proved

* `bobAct U ψ` is the local operation `1 ⊗ U` on the second qubit in this indexing
  (`bobAct_eq_kronecker`), `hadamard2` is unitary (`hadamard2_unitary`), and a unitary on the
  second qubit keeps each row's weight (`rowWeight_bobAct`) and the total
  (`sum_cellWeights_bobAct`).
* `bobAct_hadamard2_compAmp`: `1 ⊗ H` takes `ψ = (√2, 0, 1, 1)/2` to `ψ' = (1, 1, √2, 0)/2`.
* ★ `aliceBasin_sqContext_compRay` and `aliceBasin_sqContext_compRay'`: the first party's
  basin has measure `2/3` at `ψ` and `1/3` at `ψ'`, under the isolation-conditioned measure
  `epistemicMeasure` of `RecordLayer/GlobalBasin.lean`.
* ★ `aliceBasin_momentContext_compRay` and its primed twin: with the moment map as the cell
  law the measure is `1/2` at both.
* ★★ `sqContext_signals`: the three facts in one statement.
* `aliceBasin_momentContext_bobAct`: for the moment map, every unitary on the second qubit
  keeps the first party's basin measure, at every normalised state.

Exact scope: one pair of states and one local unitary, for the composition rule above. The
measures are of fibre basins under `δ_p ⊗ Haar`. Nothing dynamical is used.

## References

`RecordLayer/CellLawFreedom.lean` (`sqContext`, `sqRate`); `RecordLayer/GlobalBasin.lean`
(`ContextField`, `globalBasin`, `globalBasin_prob`, `epistemicMeasure`, `momentContext`);
`RecordLayer/CellLawForced.lean` (`torusGenerated_eq_momentMap`, the other route);
`RecordLayer/ScalarCellLawUniqueness.lean` and `RecordLayer/CompositeCellLawUniqueness.lean`
(the uniqueness theorems that use this module's definitions); `specs/POSITS.md` (Posit 1);
`specs/cell-law-scoping.md` (argument D); `specs/future-work.md`.
-/

@[expose] public section

open MeasureTheory Matrix
open scoped Kronecker

namespace CSD
namespace RecordLayer

open LF4

/-! ### The composition rule -/

/-- The four joint weights of an amplitude vector on two qubits. -/
noncomputable def cellWeights (ψ : Fin 4 → ℂ) : Fin 4 → ℝ := fun k => ‖ψ k‖ ^ 2

/-- The first party's marginal for outcome `0`: cells `0` and `1`. -/
def aliceFirst (q : Fin 4 → ℝ) : ℝ := q 0 + q 1

/-- A linear map `U` on the second qubit, acting on a two-qubit amplitude vector. Cells
`0, 1` are one row and cells `2, 3` the other, and `U` acts on each row. -/
def bobAct (U : Matrix (Fin 2) (Fin 2) ℂ) (ψ : Fin 4 → ℂ) : Fin 4 → ℂ :=
  ![(U *ᵥ ![ψ 0, ψ 1]) 0, (U *ᵥ ![ψ 0, ψ 1]) 1, (U *ᵥ ![ψ 2, ψ 3]) 0, (U *ᵥ ![ψ 2, ψ 3]) 1]

/-- `bobAct U` is `1 ⊗ U` in the indexing `(a, b) ↦ 2a + b`. -/
theorem bobAct_eq_kronecker (U : Matrix (Fin 2) (Fin 2) ℂ) (ψ : Fin 4 → ℂ) (a b : Fin 2) :
    bobAct U ψ (finProdFinEquiv (a, b))
      = (((1 : Matrix (Fin 2) (Fin 2) ℂ) ⊗ₖ U) *ᵥ fun x => ψ (finProdFinEquiv x)) (a, b) := by
  fin_cases a <;> fin_cases b <;>
    simp [bobAct, Matrix.mulVec, dotProduct, Fintype.sum_prod_type, Fin.sum_univ_two,
      Matrix.kroneckerMap_apply, Matrix.one_apply, finProdFinEquiv]

/-- The Hadamard matrix, with entries `±√2/2`. -/
noncomputable def hadamard2 : Matrix (Fin 2) (Fin 2) ℂ :=
  !![(Real.sqrt 2 : ℂ) / 2, (Real.sqrt 2 : ℂ) / 2; (Real.sqrt 2 : ℂ) / 2, -((Real.sqrt 2 : ℂ) / 2)]

theorem hadamard2_unitary : hadamard2ᴴ * hadamard2 = 1 := by
  have h : (Real.sqrt 2 : ℂ) * (Real.sqrt 2 : ℂ) = 2 := by
    rw [← Complex.ofReal_mul, Real.mul_self_sqrt (by norm_num)]
    norm_num
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [hadamard2, Matrix.mul_apply, Fin.sum_univ_two, Matrix.conjTranspose_apply,
      map_ofNat] <;>
    linear_combination (1 / 2 : ℂ) * h

/-- A unitary keeps the squared length of a pair of amplitudes. -/
lemma norm_sq_mulVec_two {U : Matrix (Fin 2) (Fin 2) ℂ} (hU : Uᴴ * U = 1) (x y : ℂ) :
    ‖(U *ᵥ ![x, y]) 0‖ ^ 2 + ‖(U *ᵥ ![x, y]) 1‖ ^ 2 = ‖x‖ ^ 2 + ‖y‖ ^ 2 := by
  have h : star (U *ᵥ ![x, y]) ⬝ᵥ (U *ᵥ ![x, y]) = star ![x, y] ⬝ᵥ ![x, y] := by
    rw [Matrix.star_mulVec, Matrix.dotProduct_mulVec, Matrix.vecMul_vecMul, hU,
      Matrix.vecMul_one]
  simp only [dotProduct, Fin.sum_univ_two, Pi.star_apply, RCLike.star_def,
    Complex.conj_mul'] at h
  have h' : ((‖(U *ᵥ ![x, y]) 0‖ ^ 2 + ‖(U *ᵥ ![x, y]) 1‖ ^ 2 : ℝ) : ℂ)
      = ((‖x‖ ^ 2 + ‖y‖ ^ 2 : ℝ) : ℂ) := by
    push_cast
    simpa using h
  exact_mod_cast h'

/-- **A unitary on the second qubit keeps the first row's weight.** -/
theorem rowWeight_bobAct {U : Matrix (Fin 2) (Fin 2) ℂ} (hU : Uᴴ * U = 1) (ψ : Fin 4 → ℂ) :
    aliceFirst (cellWeights (bobAct U ψ)) = aliceFirst (cellWeights ψ) := by
  simpa [aliceFirst, cellWeights, bobAct] using norm_sq_mulVec_two hU (ψ 0) (ψ 1)

/-- A unitary on the second qubit keeps the second row's weight. -/
theorem rowWeight_bobAct' {U : Matrix (Fin 2) (Fin 2) ℂ} (hU : Uᴴ * U = 1) (ψ : Fin 4 → ℂ) :
    cellWeights (bobAct U ψ) 2 + cellWeights (bobAct U ψ) 3
      = cellWeights ψ 2 + cellWeights ψ 3 := by
  simpa [cellWeights, bobAct] using norm_sq_mulVec_two hU (ψ 2) (ψ 3)

/-- A unitary on the second qubit keeps the total weight. -/
theorem sum_cellWeights_bobAct {U : Matrix (Fin 2) (Fin 2) ℂ} (hU : Uᴴ * U = 1)
    (ψ : Fin 4 → ℂ) : ∑ k, cellWeights (bobAct U ψ) k = ∑ k, cellWeights ψ k := by
  have h1 := rowWeight_bobAct hU ψ
  have h2 := rowWeight_bobAct' hU ψ
  simp only [aliceFirst] at h1
  rw [Fin.sum_univ_four, Fin.sum_univ_four]
  linarith

/-! ### Rays of normalised amplitude vectors -/

lemma toLp_ne_zero_of_sum {ψ : Fin 4 → ℂ} (h : ∑ k, cellWeights ψ k = 1) :
    (WithLp.toLp 2 ψ : EuclideanSpace ℂ (Fin 4)) ≠ 0 := by
  intro h0
  have hz : ∀ k, ψ k = 0 := fun k => by
    have := congrArg (fun v : EuclideanSpace ℂ (Fin 4) => v k) h0
    simpa using this
  have : ∑ k, cellWeights ψ k = 0 := Finset.sum_eq_zero fun k _ => by simp [cellWeights, hz k]
  rw [h] at this
  exact one_ne_zero this

/-- The ray of a normalised amplitude vector. -/
noncomputable def unitRay (ψ : Fin 4 → ℂ) (h : ∑ k, cellWeights ψ k = 1) : CPN 4 :=
  Projectivization.mk ℂ (WithLp.toLp 2 ψ) (toLp_ne_zero_of_sum h)

/-- **The moment coordinates of the ray are the joint weights.** -/
theorem momentMap_unitRay (ψ : Fin 4 → ℂ) (h : ∑ k, cellWeights ψ k = 1) :
    momentMap (unitRay ψ h) = cellWeights ψ := by
  funext k
  have hn : ‖(WithLp.toLp 2 ψ : EuclideanSpace ℂ (Fin 4))‖ ^ 2 = 1 := by
    rw [EuclideanSpace.norm_eq, Real.sq_sqrt (by positivity)]
    simpa [cellWeights] using h
  rw [unitRay, momentMap_mk _ _ k, hn, div_one]
  rfl

/-! ### The first party's basin -/

/-- **The first party's basin for outcome `0`**: the union of the basins of cells `0` and
`1`. It is fixed by the context field alone. -/
noncomputable def aliceBasin (c : ContextField 4) : Set (KSigma 4) :=
  globalBasin c 0 ∪ globalBasin c 1

/-- The basin's measure at a preparation is the sum of the two rates. -/
theorem aliceBasin_prob (c : ContextField 4) (p : CPN 4) :
    epistemicMeasure p (aliceBasin c) = ENNReal.ofReal (aliceFirst (c.rate p)) := by
  have hd : Disjoint (globalBasin c 0) (globalBasin c 1) :=
    globalBasin_pairwiseDisjoint c (by decide)
  rw [aliceBasin, measure_union hd (measurableSet_globalBasin c 1), globalBasin_prob,
    globalBasin_prob, ← ENNReal.ofReal_add (c.nonneg p 0) (c.nonneg p 1)]
  rfl

/-- For the moment map, every unitary on the second qubit keeps the first party's basin
measure, at every normalised state. -/
theorem aliceBasin_momentContext_bobAct {U : Matrix (Fin 2) (Fin 2) ℂ} (hU : Uᴴ * U = 1)
    (ψ : Fin 4 → ℂ) (h : ∑ k, cellWeights ψ k = 1)
    (h' : ∑ k, cellWeights (bobAct U ψ) k = 1) :
    epistemicMeasure (unitRay (bobAct U ψ) h') (aliceBasin (momentContext 4))
      = epistemicMeasure (unitRay ψ h) (aliceBasin (momentContext 4)) := by
  rw [aliceBasin_prob, aliceBasin_prob, momentContext_rate, momentContext_rate,
    momentMap_unitRay, momentMap_unitRay, rowWeight_bobAct hU]

/-! ### The two states -/

/-- `ψ = (√2, 0, 1, 1)/2`. -/
noncomputable def compAmp : Fin 4 → ℂ := ![(Real.sqrt 2 : ℂ) / 2, 0, 1 / 2, 1 / 2]

/-- `ψ' = (1, 1, √2, 0)/2`. -/
noncomputable def compAmp' : Fin 4 → ℂ := ![1 / 2, 1 / 2, (Real.sqrt 2 : ℂ) / 2, 0]

/-- **`1 ⊗ H` takes `ψ` to `ψ'`.** -/
theorem bobAct_hadamard2_compAmp : bobAct hadamard2 compAmp = compAmp' := by
  have h : (Real.sqrt 2 : ℂ) * (Real.sqrt 2 : ℂ) = 2 := by
    rw [← Complex.ofReal_mul, Real.mul_self_sqrt (by norm_num)]
    norm_num
  funext k
  fin_cases k <;>
    simp [bobAct, hadamard2, compAmp, compAmp', Matrix.mulVec, dotProduct, Fin.sum_univ_two]
  · linear_combination (1 / 4 : ℂ) * h
  · linear_combination (1 / 4 : ℂ) * h
  · ring

theorem cellWeights_compAmp : cellWeights compAmp = ![1 / 2, 0, 1 / 4, 1 / 4] := by
  have hs : |Real.sqrt 2| = Real.sqrt 2 := abs_of_nonneg (Real.sqrt_nonneg 2)
  have h2 : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  funext k
  fin_cases k <;> simp [cellWeights, compAmp, hs, div_pow, h2] <;> norm_num

theorem cellWeights_compAmp' : cellWeights compAmp' = ![1 / 4, 1 / 4, 1 / 2, 0] := by
  have hs : |Real.sqrt 2| = Real.sqrt 2 := abs_of_nonneg (Real.sqrt_nonneg 2)
  have h2 : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  funext k
  fin_cases k <;> simp [cellWeights, compAmp', hs, div_pow, h2] <;> norm_num

lemma sum_cellWeights_compAmp : ∑ k, cellWeights compAmp k = 1 := by
  rw [cellWeights_compAmp]
  simp [Fin.sum_univ_four]
  norm_num

lemma sum_cellWeights_compAmp' : ∑ k, cellWeights compAmp' k = 1 := by
  rw [cellWeights_compAmp']
  simp [Fin.sum_univ_four]
  norm_num

/-- The ray of `ψ`. -/
noncomputable def compRay : CPN 4 := unitRay compAmp sum_cellWeights_compAmp

/-- The ray of `ψ' = (1 ⊗ H) ψ`. -/
noncomputable def compRay' : CPN 4 := unitRay compAmp' sum_cellWeights_compAmp'

/-! ### The squared-weight law signals; the moment map does not -/

/-- ★ **Under the squared-weight joint law the first party's basin has measure `2/3` at
`ψ`.** -/
theorem aliceBasin_sqContext_compRay :
    epistemicMeasure compRay (aliceBasin (sqContext 4)) = ENNReal.ofReal (2 / 3) := by
  rw [aliceBasin_prob]
  congr 1
  simp only [aliceFirst, sqContext_rate, sqRate, compRay, momentMap_unitRay,
    cellWeights_compAmp, Fin.sum_univ_four]
  norm_num

/-- ★ **At `ψ' = (1 ⊗ H) ψ` the same basin has measure `1/3`.** -/
theorem aliceBasin_sqContext_compRay' :
    epistemicMeasure compRay' (aliceBasin (sqContext 4)) = ENNReal.ofReal (1 / 3) := by
  rw [aliceBasin_prob]
  congr 1
  simp only [aliceFirst, sqContext_rate, sqRate, compRay', momentMap_unitRay,
    cellWeights_compAmp', Fin.sum_univ_four]
  norm_num

/-- ★ **With the moment map as the cell law the measure is `1/2` at `ψ`.** -/
theorem aliceBasin_momentContext_compRay :
    epistemicMeasure compRay (aliceBasin (momentContext 4)) = ENNReal.ofReal (1 / 2) := by
  rw [aliceBasin_prob]
  congr 1
  simp only [aliceFirst, momentContext_rate, compRay, momentMap_unitRay, cellWeights_compAmp]
  norm_num

/-- ★ **And `1/2` at `ψ'`.** -/
theorem aliceBasin_momentContext_compRay' :
    epistemicMeasure compRay' (aliceBasin (momentContext 4)) = ENNReal.ofReal (1 / 2) := by
  rw [aliceBasin_prob]
  congr 1
  simp only [aliceFirst, momentContext_rate, compRay', momentMap_unitRay,
    cellWeights_compAmp']
  norm_num

/-- ★★ **The squared-weight joint cell law signals.** A unitary on the second qubit takes
`ψ` to `ψ'`, the first party's basin measure under `sqContext 4` differs between the two,
and under the moment map it does not. The composition rule is the one in this module's
header: the single-system field on the four joint weights. -/
theorem sqContext_signals :
    hadamard2ᴴ * hadamard2 = 1 ∧ bobAct hadamard2 compAmp = compAmp' ∧
    epistemicMeasure compRay (aliceBasin (sqContext 4))
      ≠ epistemicMeasure compRay' (aliceBasin (sqContext 4)) ∧
    epistemicMeasure compRay (aliceBasin (momentContext 4))
      = epistemicMeasure compRay' (aliceBasin (momentContext 4)) := by
  refine ⟨hadamard2_unitary, bobAct_hadamard2_compAmp, ?_, ?_⟩
  · rw [aliceBasin_sqContext_compRay, aliceBasin_sqContext_compRay']
    intro h
    have := (ENNReal.ofReal_eq_ofReal_iff (by norm_num) (by norm_num)).mp h
    norm_num at this
  · rw [aliceBasin_momentContext_compRay, aliceBasin_momentContext_compRay']

end RecordLayer
end CSD
