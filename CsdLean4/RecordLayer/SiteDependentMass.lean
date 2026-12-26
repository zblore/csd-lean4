/-
Copyright (c) 2026 Zayn Blore. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zayn Blore
-/
module

public import CsdLean4.RecordLayer.GraphCone
public import CsdLean4.RecordLayer.UnifiedDiracClock

/-!
# A member with a site-dependent rest energy: local readings are the local member's

**Category:** 7-SigmaLayer (the record layer). BACKLOG #447, RS11, tasks 1 and 2, owed item
(b) of block (30); the architecture is `specs/operational-spacetime-architecture.md` §8
(nodes C1, C2). No new assumption.

The corpus's family is homogeneous: one rest energy `μ` at every site. Here the rest energy
is a function `m` of the site. The matrix is still Hermitian and still hops along the
torus's graph, so the propagation bound of #439 holds for it. The theorem: wherever `m`
equals a constant `μ₁` on the sites within `d` steps of the sites an observable reads, the
observable's expectation along the run is that of the homogeneous member with rest energy
`μ₁`, up to the cone's bound. So every reading the corpus proves for a homogeneous member
(a clock's rate as a function of its rest energy, a messenger's speed) holds for a clock or
messenger inside a region of constant `m`, for as long as the cone from the region's
boundary has not arrived.

* `massOp`, `massOp_isHermitian`, `siteSuppG_massOp`;
* `latticeDiracHamVar`, `latticeDiracHamVar_isHermitian`, `latticeDiracHamVar_const` (a
  constant `m` gives the family's matrix), `latticeDiracHamVar_sub`;
* ★★★ `abs_arenaObs_varMass_sub_le` — **the local reading is the local member's**: for an
  observable `D` on the sites `X`, with `m = μ₁` off the set `Y` and `d` steps of growth from
  `X` missing `Y`, the expectations of `D` at the flow time `t ≥ 0` in the member with `m`
  and in the homogeneous member with `μ₁`, from the same ray, differ by at most
  `2 (2 ‖H_{μ₁}‖ t)^d / d! · ‖D‖ · ‖(m − μ₁) β‖ · t`.

## Exact scope

* **The rest energy varies; the hopping strength `J` does not.** The limiting speed is set
  by `J`, so in this member signals have one speed and clocks have place-dependent rates:
  by `rate_chain_closed` (UD-472) such a member has no holonomy of clock rates. A
  site-dependent `J` changes the matrix on edges and is not built.
* **For a bounded time.** The bound is small while `2 ‖H‖ t` is well below `d`; after the
  cone from where `m ≠ μ₁` arrives nothing is said. What a clock reads while it crosses
  from one region to another is not computed.
* **The corpus's readings are not restated here.** They transfer through this bound one by
  one; the transfer of a named reading (a tick count) is not carried out, since a tick count
  is a statement about a pointer, and this bound is for the carrier's expectations.
* The bound is the propagation bound's, with `‖H‖` in place of the sharp speed `2J`.

References: `specs/future-work.md` (records to spacetime); `specs/BACKLOG.md` #447, #439;
`specs/operational-spacetime-architecture.md` (§8, C1, C2);
`specs/unified-record-spacetime-plan.md` (UD-472, UD-475, UD-479);
`RecordLayer/GraphCone.lean` (`abs_arenaObs_flow_sub_flow_graph_le`,
`hopsG_latticeDiracHam`, `torusAdj`); `CV/DiracLatticeD.lean` (`latticeDiracHam`,
`latticeDiracHam_isHermitian`); `CV/DiracClockDilationD.lean` (`levelClockRateD_mem`).
-/

@[expose] public section

noncomputable section

open CSD.CV CSD.LF4 Matrix NormedSpace
open scoped Matrix.Norms.L2Operator

namespace CSD.RecordLayer

variable {ι S : Type*} [Fintype ι] [DecidableEq ι] [Fintype S] [DecidableEq S] {L : ℕ}
  [NeZero L] {α : ι → Matrix S S ℂ} {β : Matrix S S ℂ}

/-- **A site-dependent rest energy**: `m x · β` on the site `x`. -/
def massOp (β : Matrix S S ℂ) (m : (ι → ZMod L) → ℝ) :
    Matrix ((ι → ZMod L) × S) ((ι → ZMod L) × S) ℂ :=
  Matrix.of fun p q => if q.1 = p.1 then (m p.1 : ℂ) * β p.2 q.2 else 0

omit [DecidableEq ι] [Fintype S] [DecidableEq S] [NeZero L] in
theorem massOp_isHermitian (hβ : β.IsHermitian) (m : (ι → ZMod L) → ℝ) :
    (massOp β m).IsHermitian := by
  ext ⟨x, a⟩ ⟨y, b⟩
  simp only [Matrix.conjTranspose_apply, massOp, Matrix.of_apply]
  have hb : star (β b a) = β a b := by
    have := congrFun (congrFun hβ a) b
    simpa [Matrix.conjTranspose_apply] using this
  by_cases h : y = x
  · subst h
    simp [hb]
  · have h' : ¬ x = y := fun e => h e.symm
    simp [h, h']

omit [DecidableEq ι] [Fintype S] [DecidableEq S] [NeZero L] in
/-- The rest-energy term lives on the sites where `m` is not zero. -/
theorem siteSuppG_massOp {m : (ι → ZMod L) → ℝ} {Y : Set (ι → ZMod L)}
    (hY : ∀ x, m x ≠ 0 → x ∈ Y) : SiteSuppG Prod.fst Y (massOp β m) := by
  intro p q hne
  simp only [massOp, Matrix.of_apply] at hne
  by_cases h : q.1 = p.1
  · simp only [h, ↓reduceIte] at hne
    have hm : m p.1 ≠ 0 := fun h0 => hne (by rw [h0]; simp)
    exact ⟨hY _ hm, by rw [h]; exact hY _ hm⟩
  · simp only [h, ↓reduceIte] at hne
    exact absurd rfl hne

/-- **The lattice matrix with a site-dependent rest energy.** -/
def latticeDiracHamVar (α : ι → Matrix S S ℂ) (β : Matrix S S ℂ) (J : ℝ)
    (m : (ι → ZMod L) → ℝ) : Matrix ((ι → ZMod L) × S) ((ι → ZMod L) × S) ℂ :=
  latticeDiracHam (L := L) α β J 0 + massOp β m

omit [NeZero L] in
theorem latticeDiracHamVar_isHermitian (h : IsCliffordFamily α β) (J : ℝ)
    (m : (ι → ZMod L) → ℝ) : (latticeDiracHamVar (L := L) α β J m).IsHermitian :=
  (latticeDiracHam_isHermitian h J 0).add (massOp_isHermitian h.isHermitian_β m)

omit [NeZero L] [Fintype S] [DecidableEq S] in
/-- A constant rest energy gives the family's matrix. -/
theorem latticeDiracHamVar_const (J μ : ℝ) :
    latticeDiracHamVar (L := L) α β J (fun _ => μ) = latticeDiracHam (L := L) α β J μ := by
  ext p q
  simp only [latticeDiracHamVar, latticeDiracHam, massOp, Matrix.add_apply, Matrix.of_apply]
  by_cases h : q.1 = p.1 <;> simp [h]

omit [NeZero L] [Fintype S] [DecidableEq S] in
theorem latticeDiracHamVar_sub (J μ₁ : ℝ) (m : (ι → ZMod L) → ℝ) :
    latticeDiracHamVar (L := L) α β J m - latticeDiracHam (L := L) α β J μ₁
      = massOp β fun x => m x - μ₁ := by
  rw [← latticeDiracHamVar_const, latticeDiracHamVar, latticeDiracHamVar,
    add_sub_add_left_eq_sub]
  ext p q
  simp only [massOp, Matrix.sub_apply, Matrix.of_apply]
  by_cases h : q.1 = p.1 <;> simp [h, sub_mul]

/-- ★★★ **The local reading is the local member's.** With the rest energy equal to `μ₁` off
`Y`, an observable on `X` whose cone of `d` steps misses `Y` has, at the flow time `t ≥ 0`,
the expectation it has in the homogeneous member with `μ₁`, up to the propagation bound. -/
theorem abs_arenaObs_varMass_sub_le [Nonempty S] (h : IsCliffordFamily α β) (J μ₁ : ℝ)
    {m : (ι → ZMod L) → ℝ} {X Y : Set (ι → ZMod L)} (hY : ∀ x, m x ≠ μ₁ → x ∈ Y)
    {D : Matrix ((ι → ZMod L) × S) ((ι → ZMod L) × S) ℂ} (hD : SiteSuppG Prod.fst X D)
    {d : ℕ} (hcone : Disjoint (growIterG torusAdj X d) Y) {t : ℝ} (ht : 0 ≤ t)
    (p : GenArena ((ι → ZMod L) × S)) :
    |arenaObs D (arenaKick (idxFreeU (latticeDiracHamVar_isHermitian h J m) t) p)
        - arenaObs D (arenaKick (idxFreeU (latticeDiracHam_isHermitian h J μ₁) t) p)|
      ≤ 2 * ((2 * ‖latticeDiracHam (L := L) α β J μ₁‖ * t) ^ d / d.factorial) * ‖D‖
        * ‖massOp (L := L) β fun x => m x - μ₁‖ * t := by
  have hS : ((-Complex.I) • latticeDiracHamVar (L := L) α β J m)ᴴ
      = -((-Complex.I) • latticeDiracHamVar (L := L) α β J m) := by
    rw [Matrix.conjTranspose_smul, (latticeDiracHamVar_isHermitian h J m).eq]
    simp
  have hS' : ((-Complex.I) • latticeDiracHam (L := L) α β J μ₁)ᴴ
      = -((-Complex.I) • latticeDiracHam (L := L) α β J μ₁) := by
    rw [Matrix.conjTranspose_smul, (latticeDiracHam_isHermitian h J μ₁).eq]
    simp
  have hsub : (-Complex.I) • latticeDiracHamVar (L := L) α β J m
      - (-Complex.I) • latticeDiracHam (L := L) α β J μ₁
      = (-Complex.I) • massOp (L := L) β fun x => m x - μ₁ := by
    rw [← smul_sub, latticeDiracHamVar_sub]
  have hΔ : SiteSuppG Prod.fst Y ((-Complex.I) • latticeDiracHamVar (L := L) α β J m
      - (-Complex.I) • latticeDiracHam (L := L) α β J μ₁) := by
    rw [hsub]
    intro a b hne
    exact siteSuppG_massOp (m := fun x => m x - μ₁)
      (fun x hx => hY x fun e => hx (by rw [e, sub_self])) a b
      (fun h0 => hne (by rw [Matrix.smul_apply, h0, smul_zero]))
  have key := abs_arenaObs_flow_sub_flow_graph_le hS hS'
    ((hopsG_latticeDiracHam α β J μ₁).smul _) hD hΔ hcone ht
    (U := idxFreeU (latticeDiracHamVar_isHermitian h J m) t)
    (U' := idxFreeU (latticeDiracHam_isHermitian h J μ₁) t) rfl rfl p
  rwa [hsub, norm_neg_I_smul, norm_neg_I_smul] at key

end CSD.RecordLayer

end
