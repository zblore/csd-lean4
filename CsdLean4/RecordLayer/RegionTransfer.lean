/-
Copyright (c) 2026 Zayn Blore. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zayn Blore
-/
module

public import CsdLean4.RecordLayer.GraphCone
public import CsdLean4.Mathlib.Analysis.Normed.Algebra.ExpUnique

/-!
# Transfer: a system observed inside a region evolves as the region's own model

**Category:** 7-SigmaLayer (the record layer). BACKLOG #447, RS11, task 7, owed item (a) of
block (33): the transfer of estimates between two lattices that agree on a region; the
architecture is `specs/operational-spacetime-architecture.md` §8 (node C7). No new
assumption.

The propagation bound of #439 compares two generators on one system. To carry what is known
on the flat lattice to a lattice with a disclination, two systems on different sets of sites
have to be compared where they agree. Here that is done through a common model of the
region: an isometry `J` from the region's index into the system's, with the region's
generator `B` and the system's generator `S` such that `S − J B J†` lives away from where one
looks.

* `mul_isometry_cancel` — `J† (J Y) = Y`;
* ★★ `exp_conj_isometry` — `exp(t J B J†) = J exp(t B) J† + (1 − J J†)`;
* ★★★ `heisenbergFlow_conj_isometry` — **the region's model, embedded, evolves as the model**:
  `τ_t^{J B J†}(J D J†) = J τ_t^B(D) J†`;
* ★★★ `norm_heisenbergFlow_region_sub_le` — **transfer to one system**: if `J B J†` hops along
  the system's graph, `J D J†` lives on the sites `X`, `S − J B J†` on the sites `Y`, and `d`
  steps of growth from `X` miss `Y`, then
  `‖τ_t^S(J D J†) − J τ_t^B(D) J†‖ ≤ 2 (2 ‖J B J†‖ t)^d / d! · ‖J D J†‖ ‖S − J B J†‖ t`;
* `norm_isometry_le_one`, ★★ `norm_compress_sub_le` — the same after compressing to the
  region: `‖J† τ_t^S(J D J†) J − τ_t^B(D)‖` has that bound;
* ★★★ `norm_compress_two_systems_le` — **two systems that share a region's model**: the
  observable `D` of the region, evolved in the one system and in the other and compressed to
  the region, differs by at most the sum of the two bounds. Every expectation in a state of
  the region differs by at most that.

## Exact scope

* **Operators, in the Heisenberg picture, for one carrier's index.** A composite of two
  carriers is the case of a product index and the product of the two graphs; it is not
  written out. A pointer's displacement is an integral of such expectations and is not
  written out either.
* **For a bounded time**, as every use of the propagation bound: the bound is small while
  `2 ‖J B J†‖ t` is well below the distance `d` from where one looks to where the system
  differs from the model.
* The model `B` is any skew-Hermitian matrix on the region's index; that it is a piece of a
  flat lattice is a property of an instance (`RecordLayer/DisclinationTransfer.lean`).

References: `specs/future-work.md` (records to spacetime); `specs/BACKLOG.md` #447, #439;
`specs/operational-spacetime-architecture.md` (§8, C7);
`specs/unified-record-spacetime-plan.md` (UD-480, UD-485, UD-489);
`RecordLayer/GraphCone.lean` (`norm_heisenbergFlow_sub_graph_le`, `HopsG`, `SiteSuppG`);
`CV/LiebRobinson.lean` (`heisenbergFlow`);
`Mathlib/Analysis/Normed/Algebra/ExpUnique.lean` (`exp_smul_eq_of_hasDerivAt`).
-/

@[expose] public section

noncomputable section

open CSD.CV Matrix NormedSpace
open scoped Matrix.Norms.L2Operator

namespace CSD.RecordLayer

variable {n r : Type*} [Fintype n] [DecidableEq n] [Fintype r] [DecidableEq r]
  {J : Matrix n r ℂ}

omit [DecidableEq n] in
theorem mul_isometry_cancel (hJ : Jᴴ * J = 1) {k : Type*} (Y : Matrix r k ℂ) :
    Jᴴ * (J * Y) = Y := by
  rw [← Matrix.mul_assoc, hJ, Matrix.one_mul]

/-- The map `M ↦ J M J†` as a continuous linear map. -/
def conjIsometryCLM (J : Matrix n r ℂ) : Matrix r r ℂ →L[ℝ] Matrix n n ℂ :=
  LinearMap.toContinuousLinearMap
    { toFun := fun M => J * M * Jᴴ
      map_add' := fun M N => by rw [Matrix.mul_add, Matrix.add_mul]
      map_smul' := fun c M => by
        rw [Matrix.mul_smul, Matrix.smul_mul]
        rfl }

omit [Fintype n] [DecidableEq n] [DecidableEq r] in
theorem conjIsometryCLM_apply (J : Matrix n r ℂ) (M : Matrix r r ℂ) :
    conjIsometryCLM J M = J * M * Jᴴ := rfl

/-- ★★ **The exponential of an embedded matrix.** -/
theorem exp_conj_isometry (hJ : Jᴴ * J = 1) (B : Matrix r r ℂ) (t : ℝ) :
    exp (t • (J * B * Jᴴ)) = J * exp (t • B) * Jᴴ + (1 - J * Jᴴ) := by
  refine (exp_smul_eq_of_hasDerivAt (𝕂 := ℝ) (J * B * Jᴴ)
    (U := fun a : ℝ => J * exp (a • B) * Jᴴ + (1 - J * Jᴴ)) ?_ (fun a => ?_) t).symm
  · simp
  · have h1 := (conjIsometryCLM J).hasFDerivAt.comp_hasDerivAt a
      (hasDerivAt_exp_smul_const' (𝕂 := ℝ) B a)
    have h2 := h1.add_const (1 - J * Jᴴ)
    refine h2.congr_deriv ?_
    rw [conjIsometryCLM_apply]
    simp only [Matrix.mul_add, Matrix.mul_sub, Matrix.mul_one, Matrix.mul_assoc,
      mul_isometry_cancel hJ]
    abel

/-- ★★★ **The region's model, embedded, evolves as the model.** -/
theorem heisenbergFlow_conj_isometry (hJ : Jᴴ * J = 1) (B D : Matrix r r ℂ) (t : ℝ) :
    heisenbergFlow (J * B * Jᴴ) t (J * D * Jᴴ) = J * heisenbergFlow B t D * Jᴴ := by
  unfold heisenbergFlow
  rw [exp_conj_isometry hJ, exp_conj_isometry hJ]
  simp only [Matrix.mul_add, Matrix.add_mul, Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_one,
    Matrix.one_mul, Matrix.mul_assoc, mul_isometry_cancel hJ]
  abel

/-- ★★★ **Transfer to one system.** -/
theorem norm_heisenbergFlow_region_sub_le [Nonempty n] {V : Type*} {adj : V → V → Prop}
    {σ : n → V} (hJ : Jᴴ * J = 1) {S : Matrix n n ℂ} {B D : Matrix r r ℂ} (hS : Sᴴ = -S)
    (hB : Bᴴ = -B) (hhop : HopsG adj σ (J * B * Jᴴ)) {X Y : Set V}
    (hD : SiteSuppG σ X (J * D * Jᴴ)) (hΔ : SiteSuppG σ Y (S - J * B * Jᴴ)) {d : ℕ}
    (hcone : Disjoint (growIterG adj X d) Y) {t : ℝ} (ht : 0 ≤ t) :
    ‖heisenbergFlow S t (J * D * Jᴴ) - J * heisenbergFlow B t D * Jᴴ‖
      ≤ 2 * ((2 * ‖J * B * Jᴴ‖ * t) ^ d / d.factorial) * ‖J * D * Jᴴ‖ * ‖S - J * B * Jᴴ‖
        * t := by
  have hS' : (J * B * Jᴴ)ᴴ = -(J * B * Jᴴ) := by
    rw [Matrix.conjTranspose_mul, Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose,
      hB, Matrix.neg_mul, Matrix.mul_neg, Matrix.mul_assoc]
  rw [← heisenbergFlow_conj_isometry hJ]
  exact norm_heisenbergFlow_sub_graph_le hS hS' hhop hD hΔ hcone ht

omit [DecidableEq n] in
theorem norm_isometry_le_one [Nonempty r] (hJ : Jᴴ * J = 1) : ‖J‖ ≤ 1 := by
  have h := Matrix.l2_opNorm_conjTranspose_mul_self J
  rw [hJ, norm_one] at h
  nlinarith [norm_nonneg J]

/-- ★★ **The same, compressed to the region.** -/
theorem norm_compress_sub_le [Nonempty n] [Nonempty r] {V : Type*} {adj : V → V → Prop}
    {σ : n → V} (hJ : Jᴴ * J = 1) {S : Matrix n n ℂ} {B D : Matrix r r ℂ} (hS : Sᴴ = -S)
    (hB : Bᴴ = -B) (hhop : HopsG adj σ (J * B * Jᴴ)) {X Y : Set V}
    (hD : SiteSuppG σ X (J * D * Jᴴ)) (hΔ : SiteSuppG σ Y (S - J * B * Jᴴ)) {d : ℕ}
    (hcone : Disjoint (growIterG adj X d) Y) {t : ℝ} (ht : 0 ≤ t) :
    ‖Jᴴ * heisenbergFlow S t (J * D * Jᴴ) * J - heisenbergFlow B t D‖
      ≤ 2 * ((2 * ‖J * B * Jᴴ‖ * t) ^ d / d.factorial) * ‖J * D * Jᴴ‖ * ‖S - J * B * Jᴴ‖
        * t := by
  have h := norm_heisenbergFlow_region_sub_le hJ hS hB hhop hD hΔ hcone ht
  have hn := norm_isometry_le_one hJ
  have e : Jᴴ * heisenbergFlow S t (J * D * Jᴴ) * J - heisenbergFlow B t D
      = Jᴴ * (heisenbergFlow S t (J * D * Jᴴ) - J * heisenbergFlow B t D * Jᴴ) * J := by
    rw [Matrix.mul_sub, Matrix.sub_mul]
    congr 1
    rw [Matrix.mul_assoc, Matrix.mul_assoc, hJ, Matrix.mul_one, mul_isometry_cancel hJ]
  rw [e]
  calc ‖Jᴴ * (heisenbergFlow S t (J * D * Jᴴ) - J * heisenbergFlow B t D * Jᴴ) * J‖
      ≤ ‖Jᴴ * (heisenbergFlow S t (J * D * Jᴴ) - J * heisenbergFlow B t D * Jᴴ)‖ * ‖J‖ :=
        Matrix.l2_opNorm_mul _ _
    _ ≤ ‖Jᴴ‖ * ‖heisenbergFlow S t (J * D * Jᴴ) - J * heisenbergFlow B t D * Jᴴ‖ * ‖J‖ :=
        mul_le_mul_of_nonneg_right (Matrix.l2_opNorm_mul _ _) (norm_nonneg _)
    _ ≤ 1 * ‖heisenbergFlow S t (J * D * Jᴴ) - J * heisenbergFlow B t D * Jᴴ‖ * 1 := by
        rw [Matrix.l2_opNorm_conjTranspose]
        exact mul_le_mul (mul_le_mul_of_nonneg_right hn (norm_nonneg _)) hn (norm_nonneg _)
          (by positivity)
    _ ≤ _ := by
        rw [one_mul, mul_one]
        exact h

/-- ★★★ **Two systems that share a region's model.** -/
theorem norm_compress_two_systems_le {n' : Type*} [Fintype n'] [DecidableEq n'] [Nonempty n]
    [Nonempty n'] [Nonempty r] {J' : Matrix n' r ℂ} {V V' : Type*} {adj : V → V → Prop}
    {adj' : V' → V' → Prop} {σ : n → V} {σ' : n' → V'} (hJ : Jᴴ * J = 1)
    (hJ' : J'ᴴ * J' = 1) {S : Matrix n n ℂ} {S' : Matrix n' n' ℂ} {B D : Matrix r r ℂ}
    (hS : Sᴴ = -S) (hS' : S'ᴴ = -S') (hB : Bᴴ = -B) (hhop : HopsG adj σ (J * B * Jᴴ))
    (hhop' : HopsG adj' σ' (J' * B * J'ᴴ)) {X Y : Set V} {X' Y' : Set V'}
    (hD : SiteSuppG σ X (J * D * Jᴴ)) (hD' : SiteSuppG σ' X' (J' * D * J'ᴴ))
    (hΔ : SiteSuppG σ Y (S - J * B * Jᴴ)) (hΔ' : SiteSuppG σ' Y' (S' - J' * B * J'ᴴ))
    {d d' : ℕ} (hcone : Disjoint (growIterG adj X d) Y)
    (hcone' : Disjoint (growIterG adj' X' d') Y') {t : ℝ} (ht : 0 ≤ t) :
    ‖Jᴴ * heisenbergFlow S t (J * D * Jᴴ) * J
        - J'ᴴ * heisenbergFlow S' t (J' * D * J'ᴴ) * J'‖
      ≤ 2 * ((2 * ‖J * B * Jᴴ‖ * t) ^ d / d.factorial) * ‖J * D * Jᴴ‖ * ‖S - J * B * Jᴴ‖ * t
        + 2 * ((2 * ‖J' * B * J'ᴴ‖ * t) ^ d' / d'.factorial) * ‖J' * D * J'ᴴ‖
          * ‖S' - J' * B * J'ᴴ‖ * t := by
  have h1 := norm_compress_sub_le hJ hS hB hhop hD hΔ hcone ht
  have h2 := norm_compress_sub_le hJ' hS' hB hhop' hD' hΔ' hcone' ht
  have := norm_sub_le_norm_sub_add_norm_sub
    (Jᴴ * heisenbergFlow S t (J * D * Jᴴ) * J) (heisenbergFlow B t D)
    (J'ᴴ * heisenbergFlow S' t (J' * D * J'ᴴ) * J')
  rw [norm_sub_rev (heisenbergFlow B t D)] at this
  linarith

end CSD.RecordLayer

end
