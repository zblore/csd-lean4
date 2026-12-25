/-
Copyright (c) 2026 Zayn Blore. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zayn Blore
-/
module

public import CsdLean4.RecordLayer.UnifiedWallHistories

/-!
# A gated history when one carrier follows any path

**Category:** 7-SigmaLayer (the record layer). BACKLOG #447, RS8, stage 2 of the link owed after
UD-403, second brick. No new assumption. Plan row UD-405 of
`specs/unified-record-spacetime-plan.md`; the route is `specs/future-work.md` §9.6, criterion 2.

`isGatedHistory_coincShift` (#419) reads a pointer gated by a relation between two carriers that
both run on their own free orbits. A released carrier does not: it rests until its release and
then runs at a clock set by another pointer. The history theorem does not use the first
carrier's orbit, only where it is. Here it is stated for a first carrier at any ray `P s`.

* `pathShift`, `pathShift_zero`, `abs_pathShift_sub_le`;
* ★★★ `isGatedHistory_pathShift` — **a pointer coupled to `gateOp r Y`, the second carrier (the
  clock) on its free orbit and the first at any ray: the conditions of
  `isGatedHistory_coincShift` on the weights and on the clock's swing give a gated history.**

## Exact scope

* The continuity of the two gate readings along the path is a hypothesis.
* The conditions on the weights are hypotheses, as in #419; nothing here says where a released
  carrier is.

References: `specs/BACKLOG.md` #447 (RS8), #419; `specs/unified-record-spacetime-plan.md` (UD-163,
UD-404); `RecordLayer/UnifiedWallHistories.lean` (`isGatedHistory_coincShift`);
`RecordLayer/UnifiedGatedReading.lean` (`abs_arenaObs_gateOp_prodRay_le`);
`RecordLayer/ReleasedCascade.lean` (`relRay`); `specs/future-work.md`.
-/

@[expose] public section

noncomputable section

open CSD.CV CSD.LF4 Projectivization Matrix.UnitaryGroup MeasureTheory NormedSpace Set
open scoped Manifold ContDiff Matrix Matrix.Norms.L2Operator LinearAlgebra.Projectivization
open scoped Topology Kronecker

namespace CSD.RecordLayer

section PathHistory

variable {ι κ S : Type*} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ] [Fintype S]
  [DecidableEq S] (σ : ι → S) (τ : κ → S) (r : S → S → Prop) [DecidableRel r]
  {C₀ : Matrix κ κ ℂ} {Y : Matrix κ κ ℂ}

/-- **A pointer's displacement along a path of rays**: `−2 z` times the accumulated expectation
of `G` along `γ`. -/
def pathShift (G : Matrix (ι × κ) (ι × κ) ℂ) (z : ℝ) (γ : ℝ → GenArena (ι × κ)) (t : ℝ) : ℝ :=
  -2 * z * ∫ s in (0 : ℝ)..t, arenaObs G (γ s)

omit [DecidableEq ι] [DecidableEq κ] in
theorem pathShift_zero (G : Matrix (ι × κ) (ι × κ) ℂ) (z : ℝ) (γ : ℝ → GenArena (ι × κ)) :
    pathShift G z γ 0 = 0 := by
  rw [pathShift, intervalIntegral.integral_same, mul_zero]

omit [DecidableEq ι] [DecidableEq κ] in
/-- The displacement moves by at most `2|z| ε` per unit time while `|⟨G⟩| ≤ ε`. -/
theorem abs_pathShift_sub_le (G : Matrix (ι × κ) (ι × κ) ℂ) (z : ℝ) {γ : ℝ → GenArena (ι × κ)}
    (hc : Continuous fun s => arenaObs G (γ s)) {ε s t : ℝ} (hst : s ≤ t)
    (hε : ∀ u, s ≤ u → u ≤ t → |arenaObs G (γ u)| ≤ ε) :
    |pathShift G z γ t - pathShift G z γ s| ≤ 2 * |z| * ε * (t - s) := by
  have hi : ∀ x y : ℝ, IntervalIntegrable (fun u : ℝ => arenaObs G (γ u)) volume x y :=
    fun x y => hc.intervalIntegrable _ _
  have hI := intervalIntegral.norm_integral_le_of_norm_le_const (a := s) (b := t) (C := ε)
    (f := fun u : ℝ => arenaObs G (γ u))
    (fun u hu => by
      rw [Set.uIoc_of_le hst] at hu
      rw [Real.norm_eq_abs]
      exact hε u hu.1.le hu.2)
  rw [Real.norm_eq_abs, abs_of_nonneg (sub_nonneg.2 hst)] at hI
  have h2 : |(-2 : ℝ)| = 2 := by norm_num
  unfold pathShift
  rw [← mul_sub, intervalIntegral.integral_interval_sub_left (hi 0 t) (hi 0 s), abs_mul,
    abs_mul, h2]
  calc 2 * |z| * |∫ u in s..t, arenaObs G (γ u)|
      ≤ 2 * |z| * (ε * (t - s)) := mul_le_mul_of_nonneg_left hI (by positivity)
    _ = 2 * |z| * ε * (t - s) := by ring

/-- ★★★ **A gated history when the first carrier follows any path.** A pointer coupled to
`gateOp r Y` with profile derivative `z`, read along product rays whose second carrier is on
its own free orbit and whose first carrier is at any ray `P s`. If up to `t_a` the two have
weight at most `ε` outside the relation and the second carrier's own displacement is within
`δ₀` of `(1/4)(1 − cos R t)`, and on `[t_b, t_c]` they have weight at most `ε` inside the
relation with `2|z| ε (t_c − t_b) ≤ 1/6`, the displacement is a gated history with error
`δ₀ + 2|z| ε t_a` and speed `2|z|`. `isGatedHistory_coincShift` is the case in which the first
carrier is on its own free orbit. -/
theorem isGatedHistory_pathShift (hC : C₀.IsHermitian)
    (hY : ∀ s' (q : GenArena κ), |arenaObs (siteSel τ s' * Y) q| ≤ arenaObs (siteSel τ s') q)
    (z : ℝ) (P : ℝ → GenArena ι) (q : GenArena κ)
    (hc1 : Continuous fun s =>
      arenaObs (gateOp σ τ r Y) (prodRay (P s) (arenaKick (idxFreeU hC s) q)))
    (hc2 : Continuous fun s =>
      arenaObs (gateOp σ τ (fun x y => ¬ r x y) Y) (prodRay (P s) (arenaKick (idxFreeU hC s) q)))
    {R δ₀ ε ta tb tc : ℝ} (hR : 0 < R) (hδ₀ : 0 ≤ δ₀) (hε : 0 ≤ ε) (hta : 0 ≤ ta)
    (hab : ta ≤ tb) (hbc : tb ≤ tc)
    (hclock : ∀ t, 0 ≤ t → t ≤ ta →
      |-2 * z * (∫ s in (0 : ℝ)..t, arenaObs Y (arenaKick (idxFreeU hC s) q))
          - 1 / 4 * (1 - Real.cos (R * t))| ≤ δ₀)
    (hopen : ∀ s, 0 ≤ s → s ≤ ta →
      arenaObs (coincProj σ τ fun x y => ¬ r x y)
        (prodRay (P s) (arenaKick (idxFreeU hC s) q)) ≤ ε)
    (hclosed : ∀ s, tb ≤ s → s ≤ tc →
      arenaObs (coincProj σ τ r) (prodRay (P s) (arenaKick (idxFreeU hC s) q)) ≤ ε)
    (hsmall : 2 * |z| * ε * (tc - tb) ≤ 1 / 6)
    (hδ : δ₀ + 2 * |z| * ε * ta < 1 / 12) :
    IsGatedHistory
      (pathShift (gateOp σ τ r Y) z fun s => prodRay (P s) (arenaKick (idxFreeU hC s) q))
      R (δ₀ + 2 * |z| * ε * ta) (2 * |z|) ta tb tc := by
  have hz0 : 0 ≤ |z| := abs_nonneg z
  refine
    { rate_pos := hR
      err_nonneg := add_nonneg hδ₀ (by positivity)
      err_lt := hδ
      ta_nonneg := hta
      ta_le := hab
      tb_le := hbc
      swing := fun t ht0 htta => ?_
      mid := fun s t _ hst _ => ?_
      closed := fun s t hbs hst htc => ?_ }
  · have e : pathShift (gateOp σ τ r Y) z
          (fun s => prodRay (P s) (arenaKick (idxFreeU hC s) q)) t
        + pathShift (gateOp σ τ (fun x y => ¬ r x y) Y) z
          (fun s => prodRay (P s) (arenaKick (idxFreeU hC s) q)) t
        = -2 * z * ∫ s in (0 : ℝ)..t, arenaObs Y (arenaKick (idxFreeU hC s) q) := by
      unfold pathShift
      rw [← mul_add, ← intervalIntegral.integral_add (hc1.intervalIntegrable _ _)
        (hc2.intervalIntegrable _ _)]
      congr 1
      refine intervalIntegral.integral_congr fun s _ => ?_
      show arenaObs (gateOp σ τ r Y) _ + arenaObs (gateOp σ τ (fun x y => ¬ r x y) Y) _ = _
      rw [← arenaObs_add, gateOp_add_gateOp_not, arenaObs_one_kronecker]
    have hnot := abs_pathShift_sub_le (gateOp σ τ (fun x y => ¬ r x y) Y) z hc2 (ε := ε) ht0
      (fun u hu0 hut =>
        (abs_arenaObs_gateOp_prodRay_le σ τ (fun x y => ¬ r x y) hY _ _).trans
          (hopen u hu0 (hut.trans htta)))
    rw [pathShift_zero, sub_zero] at hnot
    have hcl := hclock t ht0 htta
    have hmono : 2 * |z| * ε * t ≤ 2 * |z| * ε * ta :=
      mul_le_mul_of_nonneg_left htta (by positivity)
    rw [sub_zero] at hnot
    rw [abs_le] at hnot hcl ⊢
    constructor <;> linarith [hnot.1, hnot.2, hcl.1, hcl.2]
  · have h := abs_pathShift_sub_le (gateOp σ τ r Y) z hc1 (ε := 1) hst
      (fun u _ _ => (abs_arenaObs_gateOp_prodRay_le σ τ r hY _ _).trans
        (arenaObs_coincProj_prodRay_le_one σ τ r _ _))
    linarith
  · have h := abs_pathShift_sub_le (gateOp σ τ r Y) z hc1 (ε := ε) hst
      (fun u hsu hut => (abs_arenaObs_gateOp_prodRay_le σ τ r hY _ _).trans
        (hclosed u (hbs.trans hsu) (hut.trans htc)))
    have hmono : 2 * |z| * ε * (t - s) ≤ 2 * |z| * ε * (tc - tb) :=
      mul_le_mul_of_nonneg_left (by linarith) (by positivity)
    linarith

end PathHistory

end CSD.RecordLayer

end
