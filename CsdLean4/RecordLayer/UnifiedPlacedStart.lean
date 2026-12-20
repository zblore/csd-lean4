/-
Copyright (c) 2026 Zayn Blore. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zayn Blore
-/
module

public import CsdLean4.RecordLayer.UnifiedTripleCarrier
public import CsdLean4.RecordLayer.UnifiedTorusTwoEvents
public import CsdLean4.RecordLayer.DiracPointerHamiltonian

/-!
# A clock placed on the lattice: the offset in the start, not in the gate

**Category:** 7-SigmaLayer (the record layer; the geometry half of records→spacetime).
BACKLOG #446 (towards #298; the cone route, the clocks placed apart on the lattice). No new
assumption.

Until here two clocks that meet both start with their boxes at one site, and the gate between
them carries the offset (`shiftedDeviceSiteD`). Here the offset is in the starts. A translation
of the lattice by `x` is a change of index of the device (`siteShiftEquiv x`), and a ray moved
by it (`idxArenaEquiv (siteShiftEquiv x) p`) is the same packet with its box `x` sites further.
The device's energy matrix does not change under it, so the moved ray's orbit is the moved
orbit, and a gate that compares the two sites as they are reads on two moved clocks what the
gate with the offset `b − a` reads on the two clocks at one site.

* `idxArenaEquiv_refl`, `idxArenaEquiv_prodCongr_prodRay`, `reindex_prodCongr_compositeH` —
  changes of index, of one carrier and of a pair;
* ★ `arenaKick_idxFreeU_idxArenaEquiv`, ★ `freeShift_reindex_self` — a change of index that
  fixes the energy matrix commutes with the uncoupled orbit, and a pointer's displacement for
  the reindexed observable from the reindexed ray is the displacement before;
* `siteShiftEquiv`, ★ `reindex_siteShiftEquiv_deviceHamD` — the translation, and the device's
  energy matrix is invariant under it;
* ★ `reindex_gateOp_shifted` — the gate with the offset `b − a`, translated by `a` on the first
  clock and `b` on the second, is the gate with no offset;
* ★★ `freeShift_gateOp_placed` — **the displacement of the pointer of the gate with no offset,
  from the two clocks placed at `a` and `b`, is the displacement of the pointer of the gate with
  the offset `b − a` from the two clocks at one site.**

## Exact scope

* **An identity, not an estimate.** Nothing about where a packet is at a time is proved here;
  the statement carries the counts already proved with the offsets in the gates to starts that
  are placed.
* **Only the uncoupled orbit of a product ray** (`freeShift`): the fibre where the profiles
  vanish.
* **The translation is by whole sites of the torus `(ZMod L)^ι`**, and the relation of the gate
  is "not within `w` on every axis", which depends only on the difference of the sites
  (`torusNear_add_add`).

References: `specs/BACKLOG.md` #446, #298; `specs/unified-record-spacetime-plan.md` (UD-329,
UD-344); `RecordLayer/UnifiedTorusMovingClock.lean` (`shiftedDeviceSiteD`);
`RecordLayer/UnifiedTorusTwoEvents.lean` (`torusNear_add_add`);
`RecordLayer/UnifiedPentaRun.lean` (`freeShift`); `CV/ArenaIndexBridge.lean`
(`idxArenaEquiv`, `arenaObs_reindex`, `arenaKick_reindex`);
`RecordLayer/DiracPointerHamiltonian.lean` (`reindex_exp_smul`); `specs/future-work.md`.
-/

@[expose] public section

noncomputable section

open CSD.CV CSD.LF4 Projectivization Matrix.UnitaryGroup MeasureTheory NormedSpace Set
open scoped Manifold ContDiff Matrix Matrix.Norms.L2Operator LinearAlgebra.Projectivization
open scoped Topology Kronecker

namespace CSD.RecordLayer

/-! ### Changes of index -/

section Index

variable {ν ι κ ι' κ' : Type*} [Fintype ν] [DecidableEq ν] [Fintype ι] [DecidableEq ι]
  [Fintype κ] [DecidableEq κ] [Fintype ι'] [DecidableEq ι'] [Fintype κ'] [DecidableEq κ']
  {H : Matrix ν ν ℂ}

omit [DecidableEq ν] in
/-- The identity change of index does not move a ray. -/
theorem idxArenaEquiv_refl (p : GenArena ν) : idxArenaEquiv (Equiv.refl ν) p = p := by
  induction p using Projectivization.ind with | h u hu
  rw [idxArenaEquiv_mk]
  refine (Projectivization.mk_eq_mk_iff' ℂ _ _ _ _).mpr ⟨1, ?_⟩
  rw [one_smul]
  exact PiLp.ext fun _ => rfl

omit [DecidableEq ι] [DecidableEq κ] [DecidableEq ι'] [DecidableEq κ'] in
/-- A change of index of each carrier of a pair carries a product ray to the product of the
two changed rays. -/
theorem idxArenaEquiv_prodCongr_prodRay (σ : ι ≃ ι') (τ : κ ≃ κ') (p : GenArena ι)
    (q : GenArena κ) :
    idxArenaEquiv (Equiv.prodCongr σ τ) (prodRay p q)
      = prodRay (idxArenaEquiv σ p) (idxArenaEquiv τ q) := by
  induction p using Projectivization.ind with | h u hu
  induction q using Projectivization.ind with | h v hv
  simp only [prodRay_mk, idxArenaEquiv_mk]
  refine (Projectivization.mk_eq_mk_iff' ℂ _ _ _ _).mpr ⟨1, ?_⟩
  rw [one_smul]
  exact PiLp.ext fun _ => rfl

omit [Fintype ι] [Fintype κ] [Fintype ι'] [Fintype κ'] in
/-- The composite's uncoupled energy matrix under a change of index of each carrier. -/
theorem reindex_prodCongr_compositeH (σ : ι ≃ ι') (τ : κ ≃ κ') (A : Matrix ι ι ℂ)
    (C : Matrix κ κ ℂ) :
    Matrix.reindex (Equiv.prodCongr σ τ) (Equiv.prodCongr σ τ) (compositeH A C)
      = compositeH (Matrix.reindex σ σ A) (Matrix.reindex τ τ C) := by
  ext ⟨a, b⟩ ⟨a', b'⟩
  simp [compositeH, Matrix.kroneckerMap_apply, Matrix.one_apply]

/-- A change of index that fixes the energy matrix fixes the uncoupled propagator. -/
theorem idxUnitary_idxFreeU_of_reindex_eq (σ : ν ≃ ν) (hH : H.IsHermitian)
    (hσ : Matrix.reindex σ σ H = H) (t : ℝ) :
    idxUnitary σ (idxFreeU hH t) = idxFreeU hH t := by
  apply Subtype.ext
  rw [idxUnitary_val, idxFreeU_val, reindex_exp_smul]
  congr 2
  conv_rhs => rw [← hσ]
  rfl

/-- ★ **A change of index that fixes the energy matrix commutes with the uncoupled orbit.** -/
theorem arenaKick_idxFreeU_idxArenaEquiv (σ : ν ≃ ν) (hH : H.IsHermitian)
    (hσ : Matrix.reindex σ σ H = H) (t : ℝ) (p : GenArena ν) :
    arenaKick (idxFreeU hH t) (idxArenaEquiv σ p)
      = idxArenaEquiv σ (arenaKick (idxFreeU hH t) p) := by
  rw [← arenaKick_reindex, idxUnitary_idxFreeU_of_reindex_eq σ hH hσ]

/-- ★ **The displacement for the reindexed observable from the reindexed ray** is the
displacement before, when the change of index fixes the energy matrix. -/
theorem freeShift_reindex_self (σ : ν ≃ ν) (hH : H.IsHermitian)
    (hσ : Matrix.reindex σ σ H = H) (G : Matrix ν ν ℂ) (z : ℝ) (p : GenArena ν) (t : ℝ) :
    freeShift hH (Matrix.reindex σ σ G) z (idxArenaEquiv σ p) t = freeShift hH G z p t := by
  unfold freeShift
  simp only [arenaKick_idxFreeU_idxArenaEquiv σ hH hσ, arenaObs_reindex]

end Index

/-! ### The translation of the lattice -/

section Shift

variable {ι S : Type*} [Fintype ι] [DecidableEq ι] [Fintype S] [DecidableEq S] {L : ℕ}
  [NeZero L]

/-- **The translation of the device's index by `x` sites.** -/
def siteShiftEquiv (x : ι → ZMod L) :
    ((ι → ZMod L) × S) × Fin 2 ≃ ((ι → ZMod L) × S) × Fin 2 :=
  Equiv.prodCongr (Equiv.prodCongr (Equiv.addRight x) (Equiv.refl S)) (Equiv.refl (Fin 2))

omit [Fintype ι] [DecidableEq ι] [Fintype S] [DecidableEq S] [NeZero L] in
theorem siteShiftEquiv_symm_apply (x : ι → ZMod L) (p : ((ι → ZMod L) × S) × Fin 2) :
    (siteShiftEquiv x).symm p = ((p.1.1 - x, p.1.2), p.2) := by
  obtain ⟨⟨s, a⟩, i⟩ := p
  simp [siteShiftEquiv, sub_eq_add_neg]

omit [Fintype ι] [DecidableEq ι] [Fintype S] [DecidableEq S] [NeZero L] in
/-- The translation by no sites is the identity. -/
theorem siteShiftEquiv_zero :
    siteShiftEquiv (S := S) (0 : ι → ZMod L) = Equiv.refl _ := by
  ext p <;> simp [siteShiftEquiv]

variable (α : ι → Matrix S S ℂ) (β : Matrix S S ℂ)

omit [Fintype S] [DecidableEq S] [NeZero L] in
/-- ★ **The device's energy matrix is invariant under translations of the lattice.** -/
theorem reindex_siteShiftEquiv_deviceHamD (J μ₀ μ₁ : ℝ) (x : ι → ZMod L) :
    Matrix.reindex (siteShiftEquiv x) (siteShiftEquiv x) (deviceHamD (L := L) α β J μ₀ μ₁)
      = deviceHamD (L := L) α β J μ₀ μ₁ := by
  ext ⟨p, i⟩ ⟨q, j⟩
  have h1 : ∀ e : ι → ZMod L, (q.1 - x = p.1 - x + e) = (q.1 = p.1 + e) := fun e => by
    rw [sub_add_eq_add_sub, sub_left_inj]
  have h2 : ∀ e : ι → ZMod L, (q.1 - x = p.1 - x - e) = (q.1 = p.1 - e) := fun e => by
    rw [sub_right_comm, sub_left_inj]
  simp only [Matrix.reindex_apply, Matrix.submatrix_apply, siteShiftEquiv_symm_apply,
    deviceHamD, Matrix.blockDiagonal_apply, latticeDiracHam, Matrix.of_apply, h1, h2,
    sub_left_inj]

omit [DecidableEq ι] [Fintype S] [NeZero L] in
/-- The level swap is invariant under translations of the lattice. -/
theorem reindex_siteShiftEquiv_levelSwap (x : ι → ZMod L) :
    Matrix.reindex (siteShiftEquiv x) (siteShiftEquiv x) (levelSwap ((ι → ZMod L) × S))
      = levelSwap ((ι → ZMod L) × S) := by
  ext ⟨p, i⟩ ⟨q, j⟩
  simp only [Matrix.reindex_apply, Matrix.submatrix_apply, siteShiftEquiv_symm_apply,
    levelSwap, Matrix.of_apply, Prod.mk.injEq, sub_left_inj]
  simp only [Prod.ext_iff]

/-- ★ **The gate with the offset `b − a`, translated by `a` on the first clock and by `b` on
the second, is the gate with no offset.** -/
theorem reindex_gateOp_shifted (w : ι → ℝ) (a b : ι → ZMod L) :
    Matrix.reindex (Equiv.prodCongr (siteShiftEquiv (S := S) a) (siteShiftEquiv (S := S) b))
        (Equiv.prodCongr (siteShiftEquiv (S := S) a) (siteShiftEquiv (S := S) b))
        (gateOp (deviceSiteD (ι := ι) (S := S) (L := L)) (shiftedDeviceSiteD (S := S) (b - a))
          (fun k' k'' => ¬ torusNear L w k' k'') (levelSwap ((ι → ZMod L) × S)))
      = gateOp (deviceSiteD (ι := ι) (S := S) (L := L)) (deviceSiteD (ι := ι) (S := S) (L := L))
          (fun k' k'' => ¬ torusNear L w k' k'') (levelSwap ((ι → ZMod L) × S)) := by
  have hY := reindex_siteShiftEquiv_levelSwap (S := S) b
  ext ⟨u, v⟩ ⟨u', v'⟩
  have hY' := congrFun (congrFun hY v) v'
  simp only [Matrix.reindex_apply, Matrix.submatrix_apply] at hY'
  have hr : torusNear L w (u.1.1 - a) (v.1.1 - b + (b - a)) ↔ torusNear L w u.1.1 v.1.1 := by
    rw [show v.1.1 - b + (b - a) = v.1.1 + -a by abel, sub_eq_add_neg, torusNear_add_add]
  simp only [Matrix.reindex_apply, Matrix.submatrix_apply, gateOp, coincProj,
    Matrix.diagonal_mul, Equiv.prodCongr_symm, Equiv.prodCongr_apply, Matrix.kroneckerMap_apply,
    Matrix.one_apply, Prod.map_apply, hY', EmbeddingLike.apply_eq_iff_eq]
  simp only [siteShiftEquiv_symm_apply, deviceSiteD, shiftedDeviceSiteD, hr]
  congr!

variable {α β}

/-- ★★ **Two clocks placed on the lattice.** The pointer of the gate with no offset, from the
first clock translated by `a` and the second by `b`, has the displacement of the pointer of the
gate with the offset `b − a` from the two clocks untranslated. -/
theorem freeShift_gateOp_placed {J μ₀ μ₁ : ℝ}
    (hD : (deviceHamD (L := L) α β J μ₀ μ₁).IsHermitian) (w : ι → ℝ) (a b : ι → ZMod L)
    (z : ℝ) (p q : GenArena (((ι → ZMod L) × S) × Fin 2)) (t : ℝ) :
    freeShift (compositeH_isHermitian hD hD)
        (gateOp (deviceSiteD (ι := ι) (S := S) (L := L)) (deviceSiteD (ι := ι) (S := S) (L := L))
          (fun k' k'' => ¬ torusNear L w k' k'') (levelSwap ((ι → ZMod L) × S))) z
        (prodRay (idxArenaEquiv (siteShiftEquiv a) p) (idxArenaEquiv (siteShiftEquiv b) q)) t
      = freeShift (compositeH_isHermitian hD hD)
          (gateOp (deviceSiteD (ι := ι) (S := S) (L := L)) (shiftedDeviceSiteD (S := S) (b - a))
            (fun k' k'' => ¬ torusNear L w k' k'') (levelSwap ((ι → ZMod L) × S))) z
          (prodRay p q) t := by
  rw [← idxArenaEquiv_prodCongr_prodRay, ← reindex_gateOp_shifted w a b]
  exact freeShift_reindex_self _ _ (by
    rw [reindex_prodCongr_compositeH, reindex_siteShiftEquiv_deviceHamD,
      reindex_siteShiftEquiv_deviceHamD]) _ _ _ _

end Shift

end CSD.RecordLayer
