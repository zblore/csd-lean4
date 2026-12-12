/-
Copyright (c) 2026 Zayn Blore. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zayn Blore
-/
module

public import CsdLean4.RecordLayer.CompositeCellLawDrift

/-!
# RecordLayer/CompositeCellLawGeometry: a party's pointer reads the party's own point

**Category:** 7-SigmaLayer (the record layer's own foundations). BACKLOG #19, composite
route. Assumption UA-23 of `specs/unified-record-spacetime-plan.md`, the author's decision of
2026-12-12: *the same point in the fabric cannot have several values*.

The reading used here is stated as a predicate, so that nothing rests on it silently. A
party of a two-qubit carrier has its own point: the carrier's state with the other party
traced out (`alicePoint`, a `2 × 2` matrix). A function of the ray is *a function of the
party's point* (`IsPartyPointFn`) when two rays with the same point for that party give it
the same value. UA-23 says that what a party's pointer is coupled to is such a function.

## What is proved

* `alicePoint_bobAct`: a unitary on the second qubit does not move the first party's point.
* ★ `IsPartyPointFn.bobAct_eq` and ★★ `partyFlow_noSignal_of_partyPoint`: a pointer driven
  by a function of the party's point does not signal. The runs from `ψ` and from `(1 ⊗ U)ψ`
  have the same pointer angle at every time, for every unitary `U`. Under UA-23 no
  signalling is a consequence and not a separate requirement.
* `isPartyPointFn_aliceMomentRate`: the moment map's first-party rate is a function of the
  party's point (it is the point's first diagonal entry, `aliceMomentRate_unitRay`).
* ★ `not_isPartyPointFn_aliceSqRate`: the squares law's first-party rate is not. It takes
  the values `2/3` and `1/3` at one point of the first party.
* ★★ `contextField_eq_momentMap_of_partyPoint`: let `c` be a `ContextField 4` whose rate is a
  function of the moment coordinates and gives a zero weight rate zero. If in each of the
  three ways of sharing the four cells between two parties the first party's rate is a
  function of that party's point, then `c.rate = momentMap`.

* ★★ `mixContext_partyPoint_not_momentMap`: the reading for the two qubits alone does not
  force the cell law. `mixContext`, the marginal-preserving law as a context field, meets it
  for each qubit, gives a zero weight rate zero, and is not the moment map.

Exact scope: UA-23 holds for the two qubits. The three-split theorem uses the reading a
third time, for a party whose outcome is the parity of the two qubits' outcomes. The author
decided on 2026-12-12 that a device reporting the parity is a composite of two readings at
two points and has no point of its own, so that hypothesis is **not** granted by UA-23 and
the three-split theorem stays conditional. What UA-23 gives is no signalling, and
`mixContext_partyPoint_not_momentMap` shows that is all. Posit 1 and UO-20 are not
discharged: UA-23 does not single out the moment map, and nothing here derives UA-23 from a
flow.

## References

`RecordLayer/CompositeCellLawDrift.lean` (`partyFlow`, `partyFlow_of_lift_eq_zero`,
`aliceMomentRate`, `aliceSqRate`); `RecordLayer/CompositeCellLawUniqueness.lean`
(`compositeCellLaw_eq_self_of_factorisations`, `relabelLaw`, `mixLaw_regression`);
`RecordLayer/CompositeCellLawFreedom.lean` (`bobAct`, `unitRay`, `compAmp`);
`RecordLayer/CompositeRecord.lean` (`reduceBDensity`, the corpus's partial trace on rays);
`specs/unified-record-spacetime-plan.md` (UA-23); `specs/POSITS.md` (Posit 1);
`specs/cell-law-scoping.md` (argument D); `specs/future-work.md`.
-/

@[expose] public section

open MeasureTheory Matrix
open scoped Manifold ContDiff

namespace CSD
namespace RecordLayer

open LF4

/-! ### A party's point -/

/-- The amplitudes of the first party's outcome `a`, as a vector over the second party's
outcomes. -/
def aliceRow (ψ : Fin 4 → ℂ) (a : Fin 2) : Fin 2 → ℂ := ![![ψ 0, ψ 1], ![ψ 2, ψ 3]] a

/-- **The first party's point**: the state with the second qubit traced out,
`ρ a a' = ∑_b ψ(a, b) conj ψ(a', b)`. -/
def alicePoint (ψ : Fin 4 → ℂ) : Matrix (Fin 2) (Fin 2) ℂ :=
  Matrix.of fun a a' => star (aliceRow ψ a') ⬝ᵥ aliceRow ψ a

lemma aliceRow_bobAct (U : Matrix (Fin 2) (Fin 2) ℂ) (ψ : Fin 4 → ℂ) (a : Fin 2) :
    aliceRow (bobAct U ψ) a = U *ᵥ aliceRow ψ a := by
  fin_cases a <;> funext b <;> fin_cases b <;> simp [aliceRow, bobAct]

/-- **A unitary on the second qubit does not move the first party's point.** -/
theorem alicePoint_bobAct {U : Matrix (Fin 2) (Fin 2) ℂ} (hU : Uᴴ * U = 1) (ψ : Fin 4 → ℂ) :
    alicePoint (bobAct U ψ) = alicePoint ψ := by
  ext a a'
  simp only [alicePoint, Matrix.of_apply, aliceRow_bobAct]
  rw [Matrix.star_mulVec, Matrix.dotProduct_mulVec, Matrix.vecMul_vecMul, hU,
    Matrix.vecMul_one]

/-- **A function of a party's point.** `σ` names the split: the party's outcome `0` is cells
`σ 0` and `σ 1`, and `ψ ∘ σ` is the amplitude vector listed in that split. `G` is a function
of the party's point when two rays with the same point for that party give the same
value. -/
def IsPartyPointFn (σ : Equiv.Perm (Fin 4)) (G : CPN 4 → ℝ) : Prop :=
  ∀ (ψ φ : Fin 4 → ℂ) (h : ∑ k, cellWeights ψ k = 1) (h' : ∑ k, cellWeights φ k = 1),
    alicePoint (ψ ∘ σ) = alicePoint (φ ∘ σ) → G (unitRay ψ h) = G (unitRay φ h')

/-- ★ **A function of the first party's point has one value before and after a unitary on
the second qubit.** -/
theorem IsPartyPointFn.bobAct_eq {G : CPN 4 → ℝ} (hG : IsPartyPointFn 1 G)
    {U : Matrix (Fin 2) (Fin 2) ℂ} (hU : Uᴴ * U = 1) (φ : Fin 4 → ℂ)
    (h : ∑ k, cellWeights φ k = 1) (h' : ∑ k, cellWeights (bobAct U φ) k = 1) :
    G (unitRay (bobAct U φ) h') = G (unitRay φ h) :=
  hG _ _ h' h (by simpa using alicePoint_bobAct hU φ)

variable {f g : ℝ → ℝ}

/-- ★★ **A pointer driven by a function of the party's point does not signal.** For every
unitary `U` on the second qubit and every normalised `φ`, the runs from `φ` and from
`(1 ⊗ U)φ` have the same pointer angle at every time. -/
theorem partyFlow_noSignal_of_partyPoint {G : CPN 4 → ℝ} (hpt : IsPartyPointFn 1 G)
    (hG : ContMDiff 𝓘(ℝ, Fin 3 → ℂ) 𝓘(ℝ, ℝ) ∞ G) {U : Matrix (Fin 2) (Fin 2) ℂ}
    (hU : Uᴴ * U = 1) (φ : Fin 4 → ℂ) (h : ∑ k, cellWeights φ k = 1)
    (h' : ∑ k, cellWeights (bobAct U φ) k = 1) (hf : Function.Periodic f 1)
    (hg : Function.Periodic g 1) (hc : ContDiff ℝ ∞ f) (hcg : ContDiff ℝ ∞ g) (t : ℝ)
    (θ θ' : KTorus) {ψ : KTorus} (hψ : hg.lift ψ.2 = 0) :
    (partyFlow hG hf hg hc hcg t ((unitRay (bobAct U φ) h', θ), ψ)).2
      = (partyFlow hG hf hg hc hcg t ((unitRay φ h, θ'), ψ)).2 := by
  rw [(partyFlow_of_lift_eq_zero hG hf hg hc hcg t _ θ hψ).2,
    (partyFlow_of_lift_eq_zero hG hf hg hc hcg t _ θ' hψ).2, hpt.bobAct_eq hU φ h h']

/-! ### The two laws -/

/-- The moment map's first-party rate is the first diagonal entry of the party's point. -/
theorem aliceMomentRate_unitRay (ψ : Fin 4 → ℂ) (h : ∑ k, cellWeights ψ k = 1) :
    aliceMomentRate (unitRay ψ h) = (alicePoint ψ 0 0).re := by
  simp only [aliceMomentRate, momentMap_unitRay]
  simp [alicePoint, aliceRow, dotProduct, Fin.sum_univ_two, cellWeights, Complex.sq_norm,
    Complex.normSq_apply]

/-- **The moment map's first-party rate is a function of the party's point.** -/
theorem isPartyPointFn_aliceMomentRate : IsPartyPointFn 1 aliceMomentRate := by
  intro ψ φ h h' he
  rw [aliceMomentRate_unitRay, aliceMomentRate_unitRay]
  have he' : alicePoint ψ = alicePoint φ := by simpa using he
  rw [he']

/-- ★ **The squares law's first-party rate is not a function of the party's point.** At the
point shared by `ψ` and `(1 ⊗ H)ψ` it takes the values `2/3` and `1/3`. -/
theorem not_isPartyPointFn_aliceSqRate : ¬ IsPartyPointFn 1 aliceSqRate := by
  intro hG
  have h' : ∑ k, cellWeights (bobAct hadamard2 compAmp) k = 1 := by
    rw [bobAct_hadamard2_compAmp]
    exact sum_cellWeights_compAmp'
  have e := hG.bobAct_eq hadamard2_unitary compAmp sum_cellWeights_compAmp h'
  have e1 : aliceSqRate (unitRay (bobAct hadamard2 compAmp) h') = 1 / 3 := by
    simp only [aliceSqRate, sqRate, momentMap_unitRay, bobAct_hadamard2_compAmp,
      cellWeights_compAmp', Fin.sum_univ_four]
    norm_num
  have e2 : aliceSqRate (unitRay compAmp sum_cellWeights_compAmp) = 2 / 3 :=
    aliceSqRate_compRay
  rw [e1, e2] at e
  norm_num at e

/-! ### The cell law from the three splits -/

/-- If the first party's rate in the split `σ` is a function of that party's point, the law
read in that split does not signal under the Hadamard matrix. -/
lemma noSignal_relabelLaw_of_partyPoint (c : ContextField 4) (L : (Fin 4 → ℝ) → Fin 4 → ℝ)
    (hL : ∀ p, c.rate p = L (momentMap p)) (σ : Equiv.Perm (Fin 4))
    (hpt : IsPartyPointFn σ fun p => c.rate p (σ 0) + c.rate p (σ 1)) :
    NoSignalAlice (relabelLaw σ L) hadamard2 := by
  intro χ hχ
  have hsum : ∀ ξ : Fin 4 → ℂ, ∑ k, cellWeights ξ k = 1 →
      ∑ k, cellWeights (ξ ∘ σ.symm) k = 1 := fun ξ hξ => by
    rw [← hξ]
    exact Equiv.sum_comp σ.symm (cellWeights ξ)
  have hval : ∀ (ξ : Fin 4 → ℂ) (hξ : ∑ k, cellWeights ξ k = 1),
      aliceFirst (relabelLaw σ L (cellWeights ξ))
        = c.rate (unitRay (ξ ∘ σ.symm) (hsum ξ hξ)) (σ 0)
          + c.rate (unitRay (ξ ∘ σ.symm) (hsum ξ hξ)) (σ 1) := fun ξ hξ => by
    rw [hL, momentMap_unitRay]
    rfl
  have hχ' : ∑ k, cellWeights (bobAct hadamard2 χ) k = 1 :=
    (sum_cellWeights_bobAct hadamard2_unitary χ).trans hχ
  rw [hval χ hχ, hval _ hχ']
  refine hpt _ _ (hsum _ hχ') (hsum _ hχ) ?_
  have e1 : (bobAct hadamard2 χ ∘ σ.symm) ∘ σ = bobAct hadamard2 χ := by
    funext k
    simp
  have e2 : (χ ∘ σ.symm) ∘ σ = χ := by
    funext k
    simp
  rw [e1, e2]
  exact alicePoint_bobAct hadamard2_unitary χ

/-- ★★ **The cell law from the party's point in the three splits.** Let `c` be a
`ContextField 4` whose rate is a function `L` of the moment coordinates, and let `L` give a
zero weight rate zero. If in each of the three ways of sharing the four cells between two
parties (first party's outcome `0` is cells `{0, 1}`, `{0, 2}` or `{0, 3}`) the first
party's rate is a function of that party's point, then `c`'s rate is the moment map. -/
theorem contextField_eq_momentMap_of_partyPoint (c : ContextField 4)
    (L : (Fin 4 → ℝ) → Fin 4 → ℝ) (hL : ∀ p, c.rate p = L (momentMap p))
    (hzero : ∀ p, IsWeightVec p → ∀ i, p i = 0 → L p i = 0)
    (h1 : IsPartyPointFn 1 fun p => c.rate p ((1 : Equiv.Perm (Fin 4)) 0)
      + c.rate p ((1 : Equiv.Perm (Fin 4)) 1))
    (h2 : IsPartyPointFn (Equiv.swap 1 2) fun p => c.rate p (Equiv.swap (1 : Fin 4) 2 0)
      + c.rate p (Equiv.swap (1 : Fin 4) 2 1))
    (h3 : IsPartyPointFn (Equiv.swap 1 3) fun p => c.rate p (Equiv.swap (1 : Fin 4) 3 0)
      + c.rate p (Equiv.swap (1 : Fin 4) 3 1)) :
    c.rate = momentMap := by
  have hsimp : ∀ p, IsWeightVec p → IsWeightVec (L p) := by
    intro p hp
    obtain ⟨ψ, hψ⟩ := exists_amp_of_isWeightVec hp
    have h : ∑ k, cellWeights ψ k = 1 := by rw [hψ]; exact hp.2
    have hr : c.rate (unitRay ψ h) = L p := by rw [hL, momentMap_unitRay, hψ]
    rw [← hr]
    exact ⟨c.nonneg _, c.sum_one _⟩
  have n1 : NoSignalAlice L hadamard2 := by
    have := noSignal_relabelLaw_of_partyPoint c L hL 1 h1
    have e : relabelLaw 1 L = L := rfl
    rwa [e] at this
  funext p
  rw [hL]
  exact compositeCellLaw_eq_self_of_factorisations hsimp hzero n1
    (noSignal_relabelLaw_of_partyPoint c L hL _ h2)
    (noSignal_relabelLaw_of_partyPoint c L hL _ h3) (momentMap p)
    ⟨momentMap_nonneg p, momentMap_sum_eq_one p⟩

/-! ### The reading for the two physical parties does not force the cell law

The author's decision of 2026-12-12: a device that reports whether the two outcomes agree is
a composite of two readings at two points and has no point of its own. So UA-23 holds for
the two qubits and says nothing about the parity split. -/

/-- The first diagonal entry of a party's point is the weight of the party's outcome `0`. -/
lemma alicePoint_zero_zero_re (χ : Fin 4 → ℂ) :
    (alicePoint χ 0 0).re = cellWeights χ 0 + cellWeights χ 1 := by
  simp [alicePoint, aliceRow, dotProduct, Fin.sum_univ_two, cellWeights, Complex.sq_norm,
    Complex.normSq_apply]

/-- **`mixLaw` as a context field** on `ℂℙ³`: the marginal-preserving law of the moment
coordinates. -/
noncomputable def mixContext : ContextField 4 where
  rate p := mixLaw (momentMap p)
  measurable_rate i := by
    have m0 : Measurable fun p : CPN 4 => momentMap p 0 := measurable_momentMap 0
    have m1 : Measurable fun p : CPN 4 => momentMap p 1 := measurable_momentMap 1
    have m2 : Measurable fun p : CPN 4 => momentMap p 2 := measurable_momentMap 2
    have m3 : Measurable fun p : CPN 4 => momentMap p 3 := measurable_momentMap 3
    fin_cases i <;> simp only [mixLaw, mixWeight, Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons, Matrix.cons_val_two,
      Matrix.tail_cons, Matrix.cons_val_three] <;> fun_prop
  nonneg p := (isWeightVec_mixLaw ⟨momentMap_nonneg p, momentMap_sum_eq_one p⟩).1
  sum_one p := (isWeightVec_mixLaw ⟨momentMap_nonneg p, momentMap_sum_eq_one p⟩).2

/-- ★★ **UA-23 for the two qubits does not force the cell law.** `mixContext` is a context
field, a function of the moment coordinates, that gives a zero weight rate zero. Each
qubit's rate under it is a function of that qubit's point, so neither party's pointer
signals. It is not the moment map. -/
theorem mixContext_partyPoint_not_momentMap :
    IsPartyPointFn 1 (fun p => mixContext.rate p 0 + mixContext.rate p 1) ∧
    IsPartyPointFn (Equiv.swap 1 2) (fun p => mixContext.rate p 0 + mixContext.rate p 2) ∧
    (∀ p i, momentMap p i = 0 → mixContext.rate p i = 0) ∧
    ∃ p, mixContext.rate p ≠ momentMap p := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro ψ φ h h' he
    have he' : alicePoint ψ = alicePoint φ := by simpa using he
    have e : cellWeights ψ 0 + cellWeights ψ 1 = cellWeights φ 0 + cellWeights φ 1 := by
      rw [← alicePoint_zero_zero_re, ← alicePoint_zero_zero_re, he']
    show mixLaw (momentMap (unitRay ψ h)) 0 + mixLaw (momentMap (unitRay ψ h)) 1
      = mixLaw (momentMap (unitRay φ h')) 0 + mixLaw (momentMap (unitRay φ h')) 1
    rw [momentMap_unitRay, momentMap_unitRay]
    have a := aliceFirst_mixLaw h
    have b := aliceFirst_mixLaw h'
    simp only [aliceFirst] at a b
    rw [a, b, e]
  · intro ψ φ h h' he
    have e : cellWeights ψ 0 + cellWeights ψ 2 = cellWeights φ 0 + cellWeights φ 2 := by
      have := congrArg (fun M : Matrix (Fin 2) (Fin 2) ℂ => (M 0 0).re) he
      simp only [alicePoint_zero_zero_re] at this
      exact this
    show mixLaw (momentMap (unitRay ψ h)) 0 + mixLaw (momentMap (unitRay ψ h)) 2
      = mixLaw (momentMap (unitRay φ h')) 0 + mixLaw (momentMap (unitRay φ h')) 2
    rw [momentMap_unitRay, momentMap_unitRay, bobFirst_mixLaw h, bobFirst_mixLaw h', e]
  · intro p i hi
    show mixLaw (momentMap p) i = 0
    rw [mixLaw_eq_self_of_zero ⟨i, hi⟩, hi]
  · obtain ⟨ψ, hψ⟩ := exists_amp_of_isWeightVec isWeightVec_mixWit
    have h : ∑ k, cellWeights ψ k = 1 := by rw [hψ]; exact isWeightVec_mixWit.2
    refine ⟨unitRay ψ h, ?_⟩
    show mixLaw (momentMap (unitRay ψ h)) ≠ momentMap (unitRay ψ h)
    rw [momentMap_unitRay, hψ]
    exact mixLaw_mixWit_ne

end RecordLayer
end CSD
