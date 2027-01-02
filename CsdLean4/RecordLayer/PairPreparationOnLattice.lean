/-
Copyright (c) 2026 Zayn Blore. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zayn Blore
-/
module

public import CsdLean4.RecordLayer.PairPreparationFlow
public import CsdLean4.RecordLayer.RegionTransfer
public import CsdLean4.RecordLayer.ConeStateTransfer

/-!
# The pair prepared at a site of the lattice by a flow

**Category:** 7-SigmaLayer (the record layer). The author's programme "Emergence of
Lorentzian Spacetime and Relativistic Causality from Sigma" (2026-12-31), item M1 of
`specs/lorentzian-causality-programme.md` §7 (and the item §29 left owed); BACKLOG #449. No
new assumption.

**What was there.** `RecordLayer/PairPreparationFlow.lean`: the flow of the energy `prepH`
carries a product ray of the internal pair to the singlet's in the time `π/4`, and says
that the energy placed on the lattice is not treated. `RecordLayer/RegionTransfer.lean`
(#447): the exponential of a matrix embedded by an isometry is the embedded exponential
plus the identity off the image (`exp_conj_isometry`).
`RecordLayer/BellRecordAtTwoSites.lean`: the placement `pairPlace` of the internal pair at
two sites, an isometry.

**What is here.**

* ★★ `arenaKick_idxFreeU_placed` — **a ray placed through an isometry flows, under the
  placed energy, as the placed flow**: for `Jᴴ J = 1` and a Hermitian `B`, the flow of
  `J B Jᴴ` carries the ray of `J χ` to the ray of `J (e^{−itB} χ)`;
* `placed_apply_eq_zero_of_left`, `placed_apply_eq_zero_of_right` — the placed energy
  `pairPlace · B · pairPlaceᴴ` has no entry at an index where the two particles are not
  both at their sites;
* `latticePrepH`, `latticePrepH_isHermitian` — the preparing energy with both particles on
  the site `x`;
* ★★★ `prepFlow_on_lattice` — **the flow of one energy supported where both particles are
  on the site `x` carries, in the time `π/4`, the product ray with both particles on `x`
  to the singlet placed on `x`.**

## What this establishes

On the pair of carriers the singlet is not only a ray that is written down: a flow of one
energy, an interaction of the two particles at one site, prepares it from a product ray.
From there the pair's free flow, the readings of the weights after it and the detector's
record are the theorems already proved for the singlet placed at any two sites, these two
equal (`bell_weights_after_flow`, `bell_outcome_record_after_flow`).

## Exact scope

* **Both particles on one site.** The preparation is where they meet. Carrying them apart
  is the free flow of `RecordLayer/BellRecordAfterFlow.lean`, a second flow after this one.
* **Two flows in turn** here; as the time-`1` map of one energy on a clock,
  `RecordLayer/PairChainOneEnergy.lean` (UD-570).
* **The preparing energy is put in**: that two carriers of the corpus's law meet and
  interact so is not derived.
* **Distinguishable factors.**

References: `specs/future-work.md` (records to spacetime); `specs/BACKLOG.md` #449, #447;
`specs/lorentzian-causality-programme.md` (§7 M1, §13, §14, §29, §30);
`specs/unified-record-spacetime-plan.md` (UD-549, UD-550, UD-568, UD-569);
`RecordLayer/RegionTransfer.lean` (`exp_conj_isometry`, `mul_isometry_cancel`);
`RecordLayer/PairPreparationFlow.lean` (`prepH`, `prepFlow_product_to_singlet`,
`toEuclideanLin_prepU_single`, `exp_smul_prepK`); `RecordLayer/BellRecordAtTwoSites.lean`
(`pairPlace`, `pairPlace_isometry`, `placedPair`, `latticeSinglet`);
`RecordLayer/ConeStateTransfer.lean` (`toEuclideanLin_isometry_ne_zero`).
-/

@[expose] public section

noncomputable section

open CSD.CV CSD.LF3 CSD.LF4 Matrix NormedSpace
open scoped Matrix.Norms.L2Operator

namespace CSD.RecordLayer

/-! ### A placed ray under the placed energy -/

section Placed

variable {m r : Type*} [Fintype m] [DecidableEq m] [Fintype r] [DecidableEq r]

/-- ★★ **A ray placed through an isometry flows, under the placed energy, as the placed
flow.** -/
theorem arenaKick_idxFreeU_placed {J : Matrix m r ℂ} (hJ : Jᴴ * J = 1) {B : Matrix r r ℂ}
    (hB : B.IsHermitian) (t : ℝ) {χ : EuclideanSpace ℂ r} (hχ : χ ≠ 0) :
    arenaKick (idxFreeU (Matrix.isHermitian_mul_mul_conjTranspose J hB) t)
        (Projectivization.mk ℂ (Matrix.toEuclideanLin J χ)
          (toEuclideanLin_isometry_ne_zero hJ hχ))
      = Projectivization.mk ℂ
          (Matrix.toEuclideanLin J (Matrix.toEuclideanLin (idxFreeU hB t).val χ))
          (toEuclideanLin_isometry_ne_zero hJ
            (Matrix.UnitaryGroup.toEuclideanLin_unitary_ne_zero (idxFreeU hB t) hχ)) := by
  rw [arenaKick_mk]
  congr 1
  have hE : (idxFreeU (Matrix.isHermitian_mul_mul_conjTranspose J hB) t).val * J
      = J * (idxFreeU hB t).val := by
    rw [idxFreeU_val, idxFreeU_val,
      show (-Complex.I) • (J * B * Jᴴ) = J * ((-Complex.I) • B) * Jᴴ by
        rw [Matrix.mul_smul, Matrix.smul_mul],
      exp_conj_isometry hJ]
    simp only [Matrix.add_mul, Matrix.sub_mul, Matrix.one_mul, Matrix.mul_assoc, hJ,
      Matrix.mul_one]
    abel
  rw [← LinearMap.comp_apply, ← Matrix.toLpLin_mul_same, hE, Matrix.toLpLin_mul_same,
    LinearMap.comp_apply]

end Placed

/-! ### The preparing energy at a site -/

section Site

variable {Q : Type*} [Fintype Q] [DecidableEq Q]

omit [Fintype Q] in
/-- The placed matrix has no entry in a row where the particles are not at their sites. -/
theorem placed_apply_eq_zero_of_left (xA xB : Q) (B : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ)
    {p : (Q × Fin 2) × (Q × Fin 2)} (hp : ∀ a, p ≠ pairIdx xA xB a)
    (q : (Q × Fin 2) × (Q × Fin 2)) :
    (pairPlace xA xB * B * (pairPlace xA xB)ᴴ
      : Matrix ((Q × Fin 2) × (Q × Fin 2)) ((Q × Fin 2) × (Q × Fin 2)) ℂ) p q = 0 := by
  rw [Matrix.mul_assoc, Matrix.mul_apply]
  refine Finset.sum_eq_zero fun a _ => ?_
  simp [pairPlace, hp a]

omit [Fintype Q] in
/-- Nor in a column where they are not. -/
theorem placed_apply_eq_zero_of_right (xA xB : Q)
    (B : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ) (p : (Q × Fin 2) × (Q × Fin 2))
    {q : (Q × Fin 2) × (Q × Fin 2)} (hq : ∀ a, q ≠ pairIdx xA xB a) :
    (pairPlace xA xB * B * (pairPlace xA xB)ᴴ
      : Matrix ((Q × Fin 2) × (Q × Fin 2)) ((Q × Fin 2) × (Q × Fin 2)) ℂ) p q = 0 := by
  rw [Matrix.mul_apply]
  refine Finset.sum_eq_zero fun a _ => ?_
  simp [pairPlace, Matrix.conjTranspose_apply, hq a]

/-- **The preparing energy with both particles on the site `x`.** -/
def latticePrepH (x : Q) :
    Matrix ((Q × Fin 2) × (Q × Fin 2)) ((Q × Fin 2) × (Q × Fin 2)) ℂ :=
  pairPlace x x * prepH * (pairPlace x x)ᴴ

omit [Fintype Q] in
theorem latticePrepH_isHermitian (x : Q) : (latticePrepH x).IsHermitian :=
  Matrix.isHermitian_mul_mul_conjTranspose _ prepH_isHermitian

/-- ★★★ **The flow of the preparing energy on the site `x` carries, in the time `π/4`, the
product ray with both particles on `x` to the singlet placed on `x`.** -/
theorem prepFlow_on_lattice (x : Q) :
    arenaKick (idxFreeU (latticePrepH_isHermitian x) (Real.pi / 4))
        (placedPair x x single_zero_one_ne_zero)
      = latticeSinglet x x := by
  have h := arenaKick_idxFreeU_placed (pairPlace_isometry (S := Fin 2) x x) prepH_isHermitian
    (Real.pi / 4) single_zero_one_ne_zero
  have hv : Matrix.toEuclideanLin (idxFreeU prepH_isHermitian (Real.pi / 4)).val
      (EuclideanSpace.single ((0, 1) : Fin 2 × Fin 2) (1 : ℂ)) = singlet := by
    rw [idxFreeU_val, neg_I_smul_prepH, exp_smul_prepK]
    exact toEuclideanLin_prepU_single
  rw [latticeSinglet, placedPair, placedPair]
  refine h.trans ?_
  congr 1
  rw [hv]

end Site

end CSD.RecordLayer

end
