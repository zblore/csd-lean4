/-
Copyright (c) 2026 Zayn Blore. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zayn Blore
-/
module

public import CsdLean4.RecordLayer.NonzeroHolonomyFromRecords
public import CsdLean4.RecordLayer.ConeDiracHops

/-!
# The recorded holonomy: change of frames, spinor against space, where the curvature is

**Category:** 7-SigmaLayer (the record layer). BACKLOG #448 (SP1, tasks 10, 11, 13, 14 and
15), #447. No new assumption.

Around `nonzero_holonomy_from_records` (UD-529):

* ★★ `holonomy_change_of_frames`, `holonomy_ne_id_iff_of_frames` — **task 10**: if each
  chart's coordinates are changed by an invertible linear map, the fitted transitions change
  to `A_i T_i A_{i+1}⁻¹` and the loop's composite to its conjugate by the first chart's map;
  it is the identity exactly when the original is;
* ★★ `cliffordTurn_mul_self`, `cliffordTurn_pow_four` — **task 11**: the spinor's turn `W`
  has `W² = α₀ α₁` and `W⁴ = −1`. On the lattice with four quadrants the plane's holonomy is
  the identity (`quarterTurnCLM_four`) and the spinor's is `−1`, which no ray shows; the
  third axis and the mass matrix are not turned (`cliffordTurn_conj_two`,
  `cliffordTurn_conj_β`). So what the records of UD-529 show is the plane's holonomy;
* ★★ `one_le_norm_quarterTurn_sub_id`, `one_le_norm_quarterTurn_sq_sub_id`,
  `one_le_norm_quarterTurn_cube_sub_id` — **tasks 13, 14**: every loop of chart transitions on
  these lattices has a power of the quarter turn as its composite, and the three that are
  not the identity are at distance at least `1` from it. Each chart is flat
  (`coneDiracMat_chart`, UD-506) and a box of a chart evolves as the torus (UD-519), so the
  curvature is at the apex alone; and a curvature spread smoothly over a region is not
  approached by loops of small holonomy on a lattice of this kind;
* ★★ `cone_dirac_radial_cone` — **task 15**: the family's carrier on the disclinated lattice
  obeys the radial cone of UD-487: a change beyond the radius `r₀ + d` alters an observable
  within `r₀` by at most `2 (2 ‖H‖ t)^d / d! · ‖D‖`.

## Exact scope

* Task 12 (robustness) is in UD-529's statement: the readings hold from open sets of starts,
  on any fibre. No radius is given.
* Task 14 is answered in the negative for single loops; a density of defects whose loops
  average to a smooth curvature is not constructed.
* The change of frames is by linear maps of the plane; a change that mixes time is not
  treated.

References: `specs/BACKLOG.md` #448, #447; `specs/operational-spacetime-architecture.md`
(§8.11); `specs/unified-record-spacetime-plan.md` (UD-487, UD-506, UD-517, UD-519, UD-529,
UD-530); `RecordLayer/NonzeroHolonomyFromRecords.lean` (`nonzero_holonomy_from_records`,
`flat_control_from_records`, `quarterTurnCLM_four`); `RecordLayer/CliffordTurn.lean`
(`cliffordTurn`); `RecordLayer/RunTranslation.lean` (`cone_kick_response_general`);
`RecordLayer/ConeDiracHops.lean` (`hopsG_coneDiracMat`); `specs/future-work.md`.
-/

@[expose] public section

noncomputable section

open CSD.CV CSD.LF4 Projectivization Matrix.UnitaryGroup NormedSpace
open scoped Matrix Matrix.Norms.L2Operator LinearAlgebra.Projectivization

namespace CSD.RecordLayer

/-! ### Change of frames -/

/-- ★★ **The loop's composite under a change of every chart's frame** is its conjugate by the
first chart's map. -/
theorem holonomy_change_of_frames (e₁ e₂ e₃ : (ℝ × ℝ) ≃L[ℝ] (ℝ × ℝ))
    (T₁ T₂ T₃ : ℝ × ℝ →L[ℝ] ℝ × ℝ) :
    ((e₁ : ℝ × ℝ →L[ℝ] ℝ × ℝ).comp (T₁.comp (e₂.symm : ℝ × ℝ →L[ℝ] ℝ × ℝ))).comp
        (((e₂ : ℝ × ℝ →L[ℝ] ℝ × ℝ).comp (T₂.comp (e₃.symm : ℝ × ℝ →L[ℝ] ℝ × ℝ))).comp
          ((e₃ : ℝ × ℝ →L[ℝ] ℝ × ℝ).comp (T₃.comp (e₁.symm : ℝ × ℝ →L[ℝ] ℝ × ℝ))))
      = (e₁ : ℝ × ℝ →L[ℝ] ℝ × ℝ).comp
        ((T₁.comp (T₂.comp T₃)).comp (e₁.symm : ℝ × ℝ →L[ℝ] ℝ × ℝ)) := by
  refine ContinuousLinearMap.ext fun v => ?_
  simp

/-- **It is the identity exactly when the original is.** -/
theorem holonomy_ne_id_iff_of_frames (e₁ : (ℝ × ℝ) ≃L[ℝ] (ℝ × ℝ))
    (H : ℝ × ℝ →L[ℝ] ℝ × ℝ) :
    (e₁ : ℝ × ℝ →L[ℝ] ℝ × ℝ).comp (H.comp (e₁.symm : ℝ × ℝ →L[ℝ] ℝ × ℝ))
        = ContinuousLinearMap.id ℝ (ℝ × ℝ)
      ↔ H = ContinuousLinearMap.id ℝ (ℝ × ℝ) := by
  constructor
  · intro h
    refine ContinuousLinearMap.ext fun v => ?_
    have := congrArg (fun F : ℝ × ℝ →L[ℝ] ℝ × ℝ => e₁.symm (F (e₁ v))) h
    simpa using this
  · intro h
    rw [h]
    refine ContinuousLinearMap.ext fun v => ?_
    simp

/-! ### The spinor's turn -/

section Spinor

variable {S : Type*} [Fintype S] [DecidableEq S] {α : Fin 3 → Matrix S S ℂ} {β : Matrix S S ℂ}

/-- ★★ **The spinor's turn squared is `α₀ α₁`.** -/
theorem cliffordTurn_mul_self (h : IsCliffordFamily α β) :
    cliffordTurn α * cliffordTurn α = α 0 * α 1 := by
  have hx : α 0 * α 1 * (α 0 * α 1) = -1 := by
    have h10 := clifford_anticomm_10 h
    calc α 0 * α 1 * (α 0 * α 1) = α 0 * (α 1 * α 0) * α 1 := by
          simp only [Matrix.mul_assoc]
      _ = -(α 0 * α 0 * (α 1 * α 1)) := by
          rw [h10]
          simp only [Matrix.mul_neg, Matrix.neg_mul, Matrix.mul_assoc]
      _ = -1 := by rw [h.α_mul_self 0, h.α_mul_self 1, Matrix.one_mul]
  have hc : (((Real.sqrt 2)⁻¹ : ℝ) : ℂ) * (((Real.sqrt 2)⁻¹ : ℝ) : ℂ) = 1 / 2 := by
    rw [← Complex.ofReal_mul, ← mul_inv, Real.mul_self_sqrt (by norm_num)]
    norm_num
  have hsq : (1 + α 0 * α 1) * (1 + α 0 * α 1) = (2 : ℂ) • (α 0 * α 1) := by
    rw [add_mul, mul_add, mul_add, one_mul, mul_one, one_mul, hx, two_smul]
    abel
  rw [cliffordTurn, Matrix.smul_mul, Matrix.mul_smul, smul_smul, hc, hsq, smul_smul]
  norm_num

/-- ★★ **Four turns of the spinor are `−1`.** -/
theorem cliffordTurn_pow_four (h : IsCliffordFamily α β) :
    cliffordTurn α * cliffordTurn α * (cliffordTurn α * cliffordTurn α) = -1 := by
  rw [cliffordTurn_mul_self h]
  have h10 := clifford_anticomm_10 h
  calc α 0 * α 1 * (α 0 * α 1) = α 0 * (α 1 * α 0) * α 1 := by
        simp only [Matrix.mul_assoc]
    _ = -(α 0 * α 0 * (α 1 * α 1)) := by
        rw [h10]
        simp only [Matrix.mul_neg, Matrix.neg_mul, Matrix.mul_assoc]
    _ = -1 := by rw [h.α_mul_self 0, h.α_mul_self 1, Matrix.one_mul]

end Spinor

/-! ### The loops' composites are powers of the quarter turn -/

/-- ★★ One quarter turn is at distance at least `1` from the identity. -/
theorem one_le_norm_quarterTurn_sub_id :
    1 ≤ ‖quarterTurnCLM - ContinuousLinearMap.id ℝ (ℝ × ℝ)‖ := by
  have hv := (quarterTurnCLM - ContinuousLinearMap.id ℝ (ℝ × ℝ)).le_opNorm ((1 : ℝ), (0 : ℝ))
  have e : (quarterTurnCLM - ContinuousLinearMap.id ℝ (ℝ × ℝ)) ((1 : ℝ), (0 : ℝ))
      = ((-1 : ℝ), (1 : ℝ)) := by
    simp [quarterTurnCLM_apply]
  have n1 : ‖((-1 : ℝ), (1 : ℝ))‖ = 1 := by simp [Prod.norm_def]
  have n2 : ‖((1 : ℝ), (0 : ℝ))‖ = 1 := by simp [Prod.norm_def]
  rw [e, n1, n2, mul_one] at hv
  exact hv

/-- ★★ Two quarter turns are at distance at least `1` from the identity. -/
theorem one_le_norm_quarterTurn_sq_sub_id :
    1 ≤ ‖quarterTurnCLM.comp quarterTurnCLM - ContinuousLinearMap.id ℝ (ℝ × ℝ)‖ := by
  have hv := (quarterTurnCLM.comp quarterTurnCLM
    - ContinuousLinearMap.id ℝ (ℝ × ℝ)).le_opNorm ((1 : ℝ), (0 : ℝ))
  have e : (quarterTurnCLM.comp quarterTurnCLM - ContinuousLinearMap.id ℝ (ℝ × ℝ))
      ((1 : ℝ), (0 : ℝ)) = ((-2 : ℝ), (0 : ℝ)) := by
    simp [quarterTurnCLM_apply]
    norm_num
  have n1 : ‖((-2 : ℝ), (0 : ℝ))‖ = 2 := by simp [Prod.norm_def]
  have n2 : ‖((1 : ℝ), (0 : ℝ))‖ = 1 := by simp [Prod.norm_def]
  rw [e, n1, n2, mul_one] at hv
  linarith

/-- ★★ Three quarter turns are at distance at least `1` from the identity. -/
theorem one_le_norm_quarterTurn_cube_sub_id :
    1 ≤ ‖quarterTurnCLM.comp (quarterTurnCLM.comp quarterTurnCLM)
      - ContinuousLinearMap.id ℝ (ℝ × ℝ)‖ := by
  have hv := (quarterTurnCLM.comp (quarterTurnCLM.comp quarterTurnCLM)
    - ContinuousLinearMap.id ℝ (ℝ × ℝ)).le_opNorm ((1 : ℝ), (0 : ℝ))
  have e : (quarterTurnCLM.comp (quarterTurnCLM.comp quarterTurnCLM)
      - ContinuousLinearMap.id ℝ (ℝ × ℝ)) ((1 : ℝ), (0 : ℝ)) = ((-1 : ℝ), (-1 : ℝ)) := by
    simp [quarterTurnCLM_apply]
  have n1 : ‖((-1 : ℝ), (-1 : ℝ))‖ = 1 := by simp [Prod.norm_def]
  have n2 : ‖((1 : ℝ), (0 : ℝ))‖ = 1 := by simp [Prod.norm_def]
  rw [e, n1, n2, mul_one] at hv
  exact hv

/-! ### The cone on the disclinated lattice -/

section Cone

variable {n R : ℕ} [NeZero n] [Fact (2 < n)] {S : Type*} [Fintype S] [DecidableEq S]
  [Nonempty S] {α : Fin 3 → Matrix S S ℂ} {β : Matrix S S ℂ}

/-- ★★ **The family's carrier on the disclinated lattice has the radial cone.** -/
theorem cone_dirac_radial_cone [NeZero R] (h : IsCliffordFamily α β) (J μ : ℝ) (Lz : ℕ)
    [NeZero Lz] {r₀ d : ℕ} {D : Matrix ((ConeSite n R × ZMod Lz) × S)
      ((ConeSite n R × ZMod Lz) × S) ℂ}
    (hD : SiteSuppG (fun x : (ConeSite n R × ZMod Lz) × S => x.1.1)
      {s | coneRadius s ≤ r₀} D)
    {W : Matrix.unitaryGroup ((ConeSite n R × ZMod Lz) × S) ℂ}
    (hW : IdOffG (fun x : (ConeSite n R × ZMod Lz) × S => x.1.1)
      {s | r₀ + d < coneRadius s} W.val) {t : ℝ} (ht : 0 ≤ t)
    (p : GenArena ((ConeSite n R × ZMod Lz) × S)) :
    |arenaObs D (arenaKick (idxFreeU (coneDiracMat_isHermitian (n := n) (R := R) h J μ Lz) t)
          (arenaKick W p))
        - arenaObs D (arenaKick (idxFreeU (coneDiracMat_isHermitian (n := n) (R := R) h J μ Lz)
          t) p)|
      ≤ 2 * ((2 * ‖coneDiracMat n R α β J μ Lz‖ * t) ^ d / d.factorial) * ‖D‖ :=
  cone_kick_response_general (coneDiracMat_isHermitian (n := n) (R := R) h J μ Lz)
    (hopsG_coneDiracMat h J μ Lz) hD hW ht p

end Cone

end CSD.RecordLayer

end
