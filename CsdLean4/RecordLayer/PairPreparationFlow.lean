/-
Copyright (c) 2026 Zayn Blore. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zayn Blore
-/
module

public import CsdLean4.RecordLayer.PreparationAfterDetector
public import CsdLean4.RecordLayer.BellRecordAtTwoSites
public import CsdLean4.Mathlib.Analysis.Normed.Algebra.ExpUnique

/-!
# A flow that prepares the singlet from a product ray

**Category:** 7-SigmaLayer (the record layer). The author's programme "Emergence of
Lorentzian Spacetime and Relativistic Causality from Sigma" (2026-12-31), item M7 (b) of
`specs/lorentzian-causality-programme.md` §7 ("still owed is a flow of the corpus that
prepares a pair from an unread coordinate"); BACKLOG #449. UA-28 is examined, not changed;
no new assumption.

**What was there.** A circuit of two gates that carries `|00⟩` to another Bell state
(`qmBellPrep_yields_phiplus`, `Empirical/QM/Gates/BellPrep.lean`): gates, not a flow, and
not the singlet. The singlet as a given ray (`LF3.singlet`, `singletSpinRay`). That a
coordinate a detector's flow has not touched keeps its product law with the apparatus
(`fibre_independent_after_binaryFlow`, `RecordLayer/PreparationAfterDetector.lean`). No flow
of one energy that makes the singlet from a product ray.

**What is here.** On the internal pair `Fin 2 × Fin 2`:

* `prepK`, `prepP`, `prepK_mul_self`, `prepK_mul_prepP` — the rotation between the two
  product states `(0, 1)` and `(1, 0)` and the projector on their span;
* `prepH`, `prepH_isHermitian` — **the preparing energy**, `i` times the rotation: a
  Hermitian term that exchanges the two particles' internal states;
* `prepU`, ★★ `exp_smul_prepK` — its propagator in closed form:
  `exp(t K) = 1 + (cos t − 1) P + sin t · K`;
* ★★★ `prepFlow_product_to_singlet` — **the flow of the one energy `prepH`, for the time
  `π/4`, carries the product ray of `(0, 1)` to the singlet's ray**;
* ★★★ `prepared_pair_independent_of_used_apparatus` — **M7 (b), assembled**: the ray the
  flow prepares is the singlet's, and a coordinate that neither the preparing flow nor an
  apparatus's detector flow has touched keeps its product law with the apparatus.

## What this establishes

A pair in the singlet is prepared by a flow of one energy from a product ray; the flow
acts on the carrier and reads no fibre coordinate. So a coordinate that the apparatus's
own history has not read is untouched by the pair's preparation too, and after both it is
independent of the apparatus, which is the premise UA-28 states.

## Exact scope

* **The internal pair, not the lattice.** The preparing energy is on `Fin 2 × Fin 2`. On
  the pair of carriers at two sites it would be that energy placed by `pairPlace`; that
  the placed energy's flow is the placed flow is not proved here.
* **The energy joins the two particles**: it exchanges their internal states. It is an
  interaction at a meeting, not a free flow.
* **The independence is kept, not produced**, as in
  `RecordLayer/PreparationAfterDetector.lean`: the product law at the start is assumed, and
  that the pair's fibre point is a coordinate no flow has touched is what UA-28 says.
* **One preparing time**, `π/4`; at other times the ray is a superposition with other
  weights.

References: `specs/future-work.md` (records to spacetime); `specs/BACKLOG.md` #449;
`specs/lorentzian-causality-programme.md` (§7 M7, §9, §25.4, §29);
`specs/unified-record-spacetime-plan.md` (UA-28, UD-545, UD-564, UD-568);
`Mathlib/Analysis/Normed/Algebra/ExpUnique.lean` (`exp_smul_eq_of_hasDerivAt`);
`RecordLayer/UnifiedDiracClock.lean` (`idxFreeU`, `idxFreeU_val`); `CV/ArenaBridge.lean`
(`arenaKick_mk`); `LF3/Singlet/State.lean` (`singlet`); `LF3/Singlet/Expectations.lean`
(`singlet_apply_00`, `singlet_apply_01`, `singlet_apply_10`, `singlet_apply_11`);
`RecordLayer/BellRecordAtTwoSites.lean` (`singletSpinRay`, `singlet_ne_zero`);
`RecordLayer/PreparationAfterDetector.lean` (`fibre_independent_after_binaryFlow`);
`Empirical/QM/Gates/BellPrep.lean` (`qmBellPrep_yields_phiplus`).
-/

@[expose] public section

noncomputable section

open CSD.CV CSD.LF3 CSD.LF4 MeasureTheory Matrix NormedSpace
open scoped Matrix.Norms.L2Operator ContDiff

namespace CSD.RecordLayer

/-! ### The rotation between two product states -/

/-- The rotation between the product states `(0, 1)` and `(1, 0)`. -/
def prepK : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ :=
  Matrix.of fun p q =>
    if p = (0, 1) ∧ q = (1, 0) then 1 else if p = (1, 0) ∧ q = (0, 1) then -1 else 0

/-- The projector on the span of `(0, 1)` and `(1, 0)`. -/
def prepP : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ :=
  Matrix.diagonal fun p => if p = (0, 1) ∨ p = (1, 0) then 1 else 0

theorem prepK_mul_self : prepK * prepK = -prepP := by
  ext ⟨a, b⟩ ⟨c, d⟩
  fin_cases a <;> fin_cases b <;> fin_cases c <;> fin_cases d <;>
    simp [prepK, prepP, Matrix.mul_apply]

theorem prepK_mul_prepP : prepK * prepP = prepK := by
  ext ⟨a, b⟩ ⟨c, d⟩
  fin_cases a <;> fin_cases b <;> fin_cases c <;> fin_cases d <;>
    simp [prepK, prepP, Matrix.mul_apply, Matrix.diagonal_apply]

theorem prepK_conjTranspose : prepKᴴ = -prepK := by
  ext ⟨a, b⟩ ⟨c, d⟩
  fin_cases a <;> fin_cases b <;> fin_cases c <;> fin_cases d <;>
    simp [prepK, Matrix.conjTranspose_apply]

/-- **The preparing energy**: `i` times the rotation. -/
def prepH : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ := Complex.I • prepK

theorem prepH_isHermitian : prepH.IsHermitian := by
  rw [Matrix.IsHermitian, prepH, Matrix.conjTranspose_smul, prepK_conjTranspose]
  simp

theorem neg_I_smul_prepH : (-Complex.I) • prepH = prepK := by
  rw [prepH, smul_smul]
  simp

/-- The propagator in closed form. -/
def prepU (t : ℝ) : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ :=
  1 + (Real.cos t - 1) • prepP + Real.sin t • prepK

/-- ★★ **The rotation's exponential**: `exp(t K) = 1 + (cos t − 1) P + sin t · K`. -/
theorem exp_smul_prepK (t : ℝ) : exp (t • prepK) = prepU t := by
  refine (exp_smul_eq_of_hasDerivAt (𝕂 := ℝ) prepK (U := prepU) ?_ ?_ t).symm
  · simp [prepU]
  · intro a
    have h1 : HasDerivAt (fun s : ℝ => (Real.cos s - 1) • prepP) ((-Real.sin a) • prepP) a :=
      ((Real.hasDerivAt_cos a).sub_const 1).smul_const prepP
    have h2 : HasDerivAt (fun s : ℝ => Real.sin s • prepK) (Real.cos a • prepK) a :=
      (Real.hasDerivAt_sin a).smul_const prepK
    have h3 := ((hasDerivAt_const a (1 : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ)).add
      h1).add h2
    refine h3.congr_deriv ?_
    simp only [prepU, mul_add, mul_one, Matrix.mul_smul, prepK_mul_prepP, prepK_mul_self,
      zero_add]
    module

/-! ### From a product ray to the singlet -/

theorem single_zero_one_ne_zero :
    (EuclideanSpace.single ((0, 1) : Fin 2 × Fin 2) (1 : ℂ)) ≠ 0 := by
  intro h
  have := congrArg (fun v : EuclideanSpace ℂ (Fin 2 × Fin 2) => v (0, 1)) h
  simp at this

/-- The propagator at `π/4` carries the product state `(0, 1)` to the singlet. -/
theorem toEuclideanLin_prepU_single :
    Matrix.toEuclideanLin (prepU (Real.pi / 4))
        (EuclideanSpace.single ((0, 1) : Fin 2 × Fin 2) (1 : ℂ)) = singlet := by
  have hc : Real.cos (Real.pi / 4) = (Real.sqrt 2)⁻¹ := by
    rw [Real.cos_pi_div_four]
    have h2 : (0 : ℝ) < Real.sqrt 2 := Real.sqrt_pos.2 (by norm_num)
    field_simp
    exact (Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)).symm ▸ by ring
  have hs : Real.sin (Real.pi / 4) = (Real.sqrt 2)⁻¹ := by
    rw [Real.sin_pi_div_four]
    have h2 : (0 : ℝ) < Real.sqrt 2 := Real.sqrt_pos.2 (by norm_num)
    field_simp
    exact (Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)).symm ▸ by ring
  refine PiLp.ext fun p => ?_
  rw [toEuclideanLin_coord]
  obtain ⟨a, b⟩ := p
  fin_cases a <;> fin_cases b
  · simpa [prepU, prepP, prepK, Matrix.mulVec, dotProduct, Fintype.sum_prod_type,
      Fin.sum_univ_two, Matrix.diagonal_apply] using singlet_apply_00.symm
  · simpa [prepU, prepP, prepK, Matrix.mulVec, dotProduct, Fintype.sum_prod_type,
      Fin.sum_univ_two, Matrix.diagonal_apply, hc] using singlet_apply_01.symm
  · simpa [prepU, prepP, prepK, Matrix.mulVec, dotProduct, Fintype.sum_prod_type,
      Fin.sum_univ_two, Matrix.diagonal_apply, hs] using singlet_apply_10.symm
  · simpa [prepU, prepP, prepK, Matrix.mulVec, dotProduct, Fintype.sum_prod_type,
      Fin.sum_univ_two, Matrix.diagonal_apply] using singlet_apply_11.symm

/-- ★★★ **The flow of the one energy `prepH`, for the time `π/4`, carries the product ray of
`(0, 1)` to the singlet's ray.** -/
theorem prepFlow_product_to_singlet :
    arenaKick (idxFreeU prepH_isHermitian (Real.pi / 4))
        (Projectivization.mk ℂ (EuclideanSpace.single ((0, 1) : Fin 2 × Fin 2) (1 : ℂ))
          single_zero_one_ne_zero)
      = singletSpinRay := by
  rw [arenaKick_mk, singletSpinRay]
  congr 1
  rw [idxFreeU_val, neg_I_smul_prepH, exp_smul_prepK]
  exact toEuclideanLin_prepU_single

/-- ★★★ **M7 (b), assembled.** The flow of `prepH` prepares the singlet's ray from a
product ray; and for an apparatus used by a detector's flow (any projector, any time), a
coordinate that no flow has touched keeps its product law with the apparatus. -/
theorem prepared_pair_independent_of_used_apparatus {N : ℕ} {Λ : Type*} [MeasurableSpace Λ]
    (P : Matrix (Fin (N + 1)) (Fin (N + 1)) ℂ) {f : ℝ → ℝ} (hf : Function.Periodic f 1)
    (hc : ContDiff ℝ ∞ f) (t : ℝ) (μ : Measure Λ) [SFinite μ] :
    arenaKick (idxFreeU prepH_isHermitian (Real.pi / 4))
        (Projectivization.mk ℂ (EuclideanSpace.single ((0, 1) : Fin 2 × Fin 2) (1 : ℂ))
          single_zero_one_ne_zero) = singletSpinRay
      ∧ ((arenaVolume N).prod μ).map (fun p => (binaryFlow P hf hc t p.1, p.2))
          = (arenaVolume N).prod μ :=
  ⟨prepFlow_product_to_singlet, fibre_independent_after_binaryFlow P hf hc t μ⟩

end CSD.RecordLayer

end
