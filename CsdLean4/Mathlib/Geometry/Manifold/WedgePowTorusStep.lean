/-
Copyright (c) 2026 Zayn Blore. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zayn Blore
-/
module

public import CsdLean4.Mathlib.Geometry.Manifold.WedgePowPairs
public import CsdLean4.Mathlib.Geometry.Manifold.ProductForm
public import CsdLean4.Mathlib.Geometry.Manifold.TranslationAtlasForm

/-!
# Adding a torus pair to a weighted pair tuple

**Category:** 1-Mathlib (CSD-free; upstream target `Mathlib.Analysis.Normed.Module.Alternating`).

If a tuple of `2k` vectors of `E` is a weighted pair tuple for the 2-form `β`
(`WedgePowPairs.lean`), then the same vectors followed by the two coordinate vectors of
`ℝ × ℝ` are a weighted pair tuple for `β ⊕ dθ₁ ∧ dθ₂` on `E × (ℝ × ℝ)`, with one more
weight, `1`. So the `(k + 1)`-st power of the sum on a product basis is `(k + 1)!` times the
product of the weights of `β`.

* `IsWeightedPairTuple.prodSum_areaForm` — the family form;
* ★ `IsWeightedPairTuple.prodSum_areaForm_basis` — for a basis `b` of `E`, the basis
  `(b.prod (finTwoProd ℝ)).reindex (powEquiv k)` of `E × (ℝ × ℝ)`;
* ★★ `wedgePow_prodSum_areaForm_basis` — **the count**:
  `(β ⊕ area)^{∧(k+1)} = (k + 1)! · ∏ⱼ c j` on that basis.

## Honest scope

⚠️ The basis of `E` must be paired by `β` exactly. Nothing is said about
`(β ⊕ area)^{∧(k+1)}` for a general `β`: the general statement, that it is `(k + 1)` times
`β^{∧k}` wedged with the area form, is not proved (`ProductForm.lean`, honest scope).

References: `Geometry/Manifold/WedgePowPairs.lean` (`IsWeightedPairTuple`,
`wedgePow_apply_of_isWeightedPairTuple`); `Geometry/Manifold/ProductForm.lean` (`prodSum`,
`prodSum_pair`); `Geometry/Manifold/TranslationAtlasForm.lean` (`TorusForm.areaForm`);
`Instances/ProjectiveSpaceTorusVolume.lean` (`isWeightedPairFamily_prodTorus`: the same step
for the standard form, proved there directly).
-/

@[expose] public section

namespace ContinuousAlternatingMap

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {k : ℕ}

/-- A weighted pair tuple of `E`, followed by the two coordinate vectors of `ℝ × ℝ`, is a
weighted pair family for `β ⊕ dθ₁ ∧ dθ₂`, with the weight `1` on the new pair. -/
theorem IsWeightedPairTuple.prodSum_areaForm {β : E [⋀^Fin 2]→L[ℝ] ℝ} {c : Fin k → ℝ}
    {u : Fin (2 * k) → E} (hu : IsWeightedPairTuple β c u) :
    IsWeightedPairFamily (prodSum β TorusForm.areaForm) (Fin.snoc (α := fun _ => ℝ) c 1)
      (Sum.elim (fun p => ((u p, 0) : E × (ℝ × ℝ)))
        fun b => ((0, Module.Basis.finTwoProd ℝ b) : E × (ℝ × ℝ))) := by
  intro x y
  have hne' : ∀ i : Fin k, Fin.castSucc i ≠ Fin.last k := fun i => (Fin.castSucc_lt_last i).ne
  rw [prodSum_pair]
  rcases x with p | a <;> rcases y with q | b
  · have h2 : TorusForm.areaForm ![(0 : ℝ × ℝ), 0] = 0 :=
      ContinuousMultilinearMap.map_coord_zero _ 0 rfl
    show β ![u p, u q] + TorusForm.areaForm ![(0 : ℝ × ℝ), 0] = _
    rw [h2, add_zero, hu p q, slotPair_inl_eq_castSucc, slotPair_inl_eq_castSucc,
      slotMem_inl_eq_memIdx, slotMem_inl_eq_memIdx, Fin.snoc_castSucc]
    simp only [Fin.castSucc_inj]
  · have h1 : β ![u p, 0] = 0 := ContinuousMultilinearMap.map_coord_zero _ 1 rfl
    have h2 : TorusForm.areaForm ![(0 : ℝ × ℝ), Module.Basis.finTwoProd ℝ b] = 0 :=
      ContinuousMultilinearMap.map_coord_zero _ 0 rfl
    show β ![u p, 0] + TorusForm.areaForm ![(0 : ℝ × ℝ), Module.Basis.finTwoProd ℝ b] = _
    rw [h1, h2, add_zero, slotPair_inr, slotPair_inl_eq_castSucc, ite_eq_right (hne' _)]
  · have h1 : β ![0, u q] = 0 := ContinuousMultilinearMap.map_coord_zero _ 0 rfl
    have h2 : TorusForm.areaForm ![Module.Basis.finTwoProd ℝ a, (0 : ℝ × ℝ)] = 0 :=
      ContinuousMultilinearMap.map_coord_zero _ 1 rfl
    show β ![0, u q] + TorusForm.areaForm ![Module.Basis.finTwoProd ℝ a, (0 : ℝ × ℝ)] = _
    rw [h1, h2, add_zero, slotPair_inr, slotPair_inl_eq_castSucc, ite_eq_right (hne' _).symm]
  · have h1 : β ![0, 0] = 0 := ContinuousMultilinearMap.map_coord_zero _ 0 rfl
    show β ![0, 0] + TorusForm.areaForm
      ![Module.Basis.finTwoProd ℝ a, Module.Basis.finTwoProd ℝ b] = _
    rw [h1, zero_add, slotPair_inr, slotPair_inr, slotMem_inr, slotMem_inr, ite_eq_left rfl,
      Fin.snoc_last, one_mul, TorusForm.areaForm_apply]
    fin_cases a <;> fin_cases b <;>
      simp [TorusForm.area, Module.Basis.finTwoProd_zero, Module.Basis.finTwoProd_one, pairSign]

/-- ★ **A basis paired by `β`, followed by the two coordinate vectors of `ℝ × ℝ`, is paired
by `β ⊕ dθ₁ ∧ dθ₂`**, with the weight `1` on the new pair. -/
theorem IsWeightedPairTuple.prodSum_areaForm_basis {β : E [⋀^Fin 2]→L[ℝ] ℝ} {c : Fin k → ℝ}
    {b : Module.Basis (Fin (2 * k)) ℝ E} (hb : IsWeightedPairTuple β c b) :
    IsWeightedPairTuple (prodSum β TorusForm.areaForm) (Fin.snoc (α := fun _ => ℝ) c 1)
      ((b.prod (Module.Basis.finTwoProd ℝ)).reindex (DifferentialForm.powEquiv k)) := by
  rw [isWeightedPairTuple_iff]
  have hfam : (fun x => ((b.prod (Module.Basis.finTwoProd ℝ)).reindex
      (DifferentialForm.powEquiv k)) (DifferentialForm.powEquiv k x))
      = Sum.elim (fun p => ((b p, 0) : E × (ℝ × ℝ)))
        fun a => ((0, Module.Basis.finTwoProd ℝ a) : E × (ℝ × ℝ)) := by
    funext x
    rw [Module.Basis.reindex_apply, Equiv.symm_apply_apply]
    rcases x with p | a
    · exact Prod.ext (Module.Basis.prod_apply_inl_fst _ _ p)
        (Module.Basis.prod_apply_inl_snd _ _ p)
    · exact Prod.ext (Module.Basis.prod_apply_inr_fst _ _ a)
        (Module.Basis.prod_apply_inr_snd _ _ a)
  rw [hfam]
  exact hb.prodSum_areaForm

/-- ★★ **The count with one more torus pair**: `(β ⊕ area)^{∧(k+1)} = (k + 1)! · ∏ⱼ c j` on
the product basis. -/
theorem wedgePow_prodSum_areaForm_basis {β : E [⋀^Fin 2]→L[ℝ] ℝ} {c : Fin k → ℝ}
    {b : Module.Basis (Fin (2 * k)) ℝ E} (hb : IsWeightedPairTuple β c b) :
    wedgePow (prodSum β TorusForm.areaForm) (k + 1)
        ((b.prod (Module.Basis.finTwoProd ℝ)).reindex (DifferentialForm.powEquiv k))
      = ((k + 1).factorial : ℝ) * ∏ j, c j := by
  rw [wedgePow_apply_of_isWeightedPairTuple _ _ _ _ hb.prodSum_areaForm_basis,
    Fin.prod_univ_castSucc]
  simp only [Fin.snoc_castSucc, Fin.snoc_last, mul_one]

end ContinuousAlternatingMap
