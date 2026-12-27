/-
Copyright (c) 2026 Zayn Blore. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zayn Blore
-/
module

public import CsdLean4.RecordLayer.SiteDependentMass
public import CsdLean4.RecordLayer.LatticeMomentum
public import CsdLean4.RecordLayer.UnifiedCompositeCarrier
public import CsdLean4.RecordLayer.UnifiedPentaRun

/-!
# An inhomogeneous member: any local change, a pointer's reading, and the force on momentum

**Category:** 7-SigmaLayer (the record layer). BACKLOG #447, RS11, tasks 1, 2 and 13, owed
items (c) and (f) of block (31); the architecture is
`specs/operational-spacetime-architecture.md` §8 (nodes C1, C2, C13). No new assumption.

`RecordLayer/SiteDependentMass.lean` (UD-479) changes the rest energy from site to site. Here
the change is any Hermitian matrix supported on a set of sites, which includes a hopping
strength that varies there; the bound is carried from the carrier's expectations to a
pointer's displacement, the quantity from which tick counts are read; and the rate at which
a site-dependent rest energy changes the lattice's shift is computed.

* ★★★ `abs_arenaObs_localChange_sub_le` — **any local change**: for Hermitian `H` hopping
  along a graph and Hermitian `V` supported on the sites `Y`, an observable on `X` whose
  cone of `d` steps misses `Y` has, in the member `H + V` and in the member `H`, expectations
  that differ at `t ≥ 0` by at most `2 (2 ‖H‖ t)^d / d! · ‖D‖ ‖V‖ t`;
* ★★★ `abs_freeShift_localChange_sub_le` — **a pointer's displacement**: a pointer coupled to
  an observable `G` on `X` is displaced, up to `t`, by amounts that differ between the two
  members by at most `2 |z| t · 2 (2 ‖H‖ t)^d / d! · ‖G‖ ‖V‖ t`;
* `massOp_sub`, `siteShiftOp_mul_massOp`;
* ★★★ `hasDerivAt_shift_varMass` — **the force on momentum**: along the Heisenberg flow of
  the member with the rest energy `m`, the derivative of the shift by `a` is the flow of
  `−i ((m(· + a) − m) β) · shift`: the difference of the rest energy across the shift.

## Exact scope

* **A site-dependent hopping strength is a case of the first theorem** (`V` the change of the
  hopping terms on `Y`); no member with a named hopping profile is defined, and the limiting
  speed inside the changed region is not computed.
* **The pointer's statement is a bound on its displacement, not yet a tick count.** A tick
  count is fixed by the displacement up to the margins of its thresholds; with the bound
  below those margins the count is the homogeneous member's. That last step is not written
  out for any named run.
* **The force law is the operator statement.** It shows where momentum goes when the
  configuration is not homogeneous: into the term `(m(· + a) − m) β`. A momentum of the
  configuration that would balance it, and a stress tensor, are not built; in this corpus
  the configuration is fixed and carries no dynamics of its own.

References: `specs/future-work.md` (records to spacetime); `specs/BACKLOG.md` #447, #439;
`specs/operational-spacetime-architecture.md` (§8, C1, C2, C13);
`specs/unified-record-spacetime-plan.md` (UD-478, UD-479, UD-482, UD-485);
`RecordLayer/GraphCone.lean` (`abs_arenaObs_flow_sub_flow_graph_le`);
`RecordLayer/SiteDependentMass.lean` (`massOp`, `latticeDiracHamVar`);
`RecordLayer/LatticeMomentum.lean` (`siteShiftOp`, `siteShiftOp_commute`);
`RecordLayer/UnifiedPentaRun.lean` (`freeShift`).
-/

@[expose] public section

noncomputable section

open CSD.CV CSD.LF4 Matrix NormedSpace MeasureTheory
open scoped Matrix.Norms.L2Operator

namespace CSD.RecordLayer

section Local

variable {V n : Type*} [Fintype n] [DecidableEq n] [Nonempty n] {adj : V → V → Prop}
  {σ : n → V} {H W : Matrix n n ℂ}

/-- ★★★ **Any local change.** -/
theorem abs_arenaObs_localChange_sub_le (hH : H.IsHermitian) (hW : W.IsHermitian)
    (hhop : HopsG adj σ H) {X Y : Set V} {D : Matrix n n ℂ} (hD : SiteSuppG σ X D)
    (hWY : SiteSuppG σ Y W) {d : ℕ} (hcone : Disjoint (growIterG adj X d) Y) {t : ℝ}
    (ht : 0 ≤ t) (p : GenArena n) :
    |arenaObs D (arenaKick (idxFreeU (hH.add hW) t) p)
        - arenaObs D (arenaKick (idxFreeU hH t) p)|
      ≤ 2 * ((2 * ‖H‖ * t) ^ d / d.factorial) * ‖D‖ * ‖W‖ * t := by
  have hS : ((-Complex.I) • (H + W))ᴴ = -((-Complex.I) • (H + W)) := by
    rw [Matrix.conjTranspose_smul, (hH.add hW).eq]
    simp [add_comm]
  have hS' : ((-Complex.I) • H)ᴴ = -((-Complex.I) • H) := by
    rw [Matrix.conjTranspose_smul, hH.eq]
    simp
  have hsub : (-Complex.I) • (H + W) - (-Complex.I) • H = (-Complex.I) • W := by
    rw [← smul_sub, add_sub_cancel_left]
  have hΔ : SiteSuppG σ Y ((-Complex.I) • (H + W) - (-Complex.I) • H) := by
    rw [hsub]
    intro a b hne
    exact hWY a b fun h0 => hne (by rw [Matrix.smul_apply, h0, smul_zero])
  have key := abs_arenaObs_flow_sub_flow_graph_le hS hS' (hhop.smul _) hD hΔ hcone ht
    (U := idxFreeU (hH.add hW) t) (U' := idxFreeU hH t) rfl rfl p
  rwa [hsub, norm_neg_I_smul, norm_neg_I_smul] at key

/-- ★★★ **A pointer's displacement under a local change.** -/
theorem abs_freeShift_localChange_sub_le (hH : H.IsHermitian) (hW : W.IsHermitian)
    (hhop : HopsG adj σ H) {X Y : Set V} {G : Matrix n n ℂ} (hG : SiteSuppG σ X G)
    (hWY : SiteSuppG σ Y W) {d : ℕ} (hcone : Disjoint (growIterG adj X d) Y) (z : ℝ)
    {t : ℝ} (ht : 0 ≤ t) (p : GenArena n) :
    |freeShift (hH.add hW) G z p t - freeShift hH G z p t|
      ≤ 2 * |z| * t * (2 * ((2 * ‖H‖ * t) ^ d / d.factorial) * ‖G‖ * ‖W‖ * t) := by
  have c1 := continuous_arenaObs_idxFreeU (hH.add hW) G p
  have c2 := continuous_arenaObs_idxFreeU hH G p
  have e : freeShift (hH.add hW) G z p t - freeShift hH G z p t
      = -2 * z * ∫ u in (0 : ℝ)..t, (arenaObs G (arenaKick (idxFreeU (hH.add hW) u) p)
        - arenaObs G (arenaKick (idxFreeU hH u) p)) := by
    rw [freeShift, freeShift, intervalIntegral.integral_sub (c1.intervalIntegrable 0 t)
      (c2.intervalIntegrable 0 t)]
    ring
  have hb : ∀ u ∈ Set.uIoc (0 : ℝ) t,
      ‖arenaObs G (arenaKick (idxFreeU (hH.add hW) u) p)
        - arenaObs G (arenaKick (idxFreeU hH u) p)‖
        ≤ 2 * ((2 * ‖H‖ * t) ^ d / d.factorial) * ‖G‖ * ‖W‖ * t := by
    intro u hu
    rw [Set.uIoc_of_le ht] at hu
    have hu0 : 0 ≤ u := hu.1.le
    have h1 := abs_arenaObs_localChange_sub_le hH hW hhop hG hWY hcone hu0 p
    rw [Real.norm_eq_abs]
    refine h1.trans ?_
    have hp : (2 * ‖H‖ * u) ^ d ≤ (2 * ‖H‖ * t) ^ d :=
      pow_le_pow_left₀ (by positivity)
        (mul_le_mul_of_nonneg_left hu.2 (by positivity)) d
    have hf : (0 : ℝ) < d.factorial := by exact_mod_cast d.factorial_pos
    have h2 : (2 * ‖H‖ * u) ^ d / d.factorial ≤ (2 * ‖H‖ * t) ^ d / d.factorial :=
      div_le_div_of_nonneg_right hp hf.le
    have h3 : 2 * ((2 * ‖H‖ * u) ^ d / d.factorial) * ‖G‖ * ‖W‖
        ≤ 2 * ((2 * ‖H‖ * t) ^ d / d.factorial) * ‖G‖ * ‖W‖ := by
      have := mul_le_mul_of_nonneg_left h2 (by norm_num : (0 : ℝ) ≤ 2)
      exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right this (norm_nonneg _))
        (norm_nonneg _)
    exact mul_le_mul h3 hu.2 hu0 (by positivity)
  have hi := intervalIntegral.norm_integral_le_of_norm_le_const hb
  rw [Real.norm_eq_abs, sub_zero, abs_of_nonneg ht] at hi
  rw [e, abs_mul, abs_mul, abs_neg, abs_two]
  calc 2 * |z| * |∫ u in (0 : ℝ)..t, (arenaObs G (arenaKick (idxFreeU (hH.add hW) u) p)
          - arenaObs G (arenaKick (idxFreeU hH u) p))|
      ≤ 2 * |z| * (2 * ((2 * ‖H‖ * t) ^ d / d.factorial) * ‖G‖ * ‖W‖ * t * t) :=
        mul_le_mul_of_nonneg_left hi (by positivity)
    _ = 2 * |z| * t * (2 * ((2 * ‖H‖ * t) ^ d / d.factorial) * ‖G‖ * ‖W‖ * t) := by ring

end Local

/-! ### The force on momentum -/

section Force

variable {ι S : Type*} [Fintype ι] [DecidableEq ι] [Fintype S] [DecidableEq S] {L : ℕ}
  [NeZero L] {α : ι → Matrix S S ℂ} {β : Matrix S S ℂ}

omit [DecidableEq ι] [Fintype S] [DecidableEq S] [NeZero L] in
theorem massOp_sub (m m' : (ι → ZMod L) → ℝ) :
    massOp β m' - massOp β m = massOp β fun x => m' x - m x := by
  ext p q
  simp only [massOp, Matrix.sub_apply, Matrix.of_apply]
  by_cases h : q.1 = p.1 <;> simp [h, sub_mul]

/-- The shift carries the rest energy at `x` to the rest energy at `x + a`. -/
theorem siteShiftOp_mul_massOp (a : ι → ZMod L) (m : (ι → ZMod L) → ℝ) :
    siteShiftOp a * massOp β m = massOp β (fun x => m (x + a)) * siteShiftOp a := by
  ext p q
  rw [siteShiftOp_mul_apply, mul_siteShiftOp_apply]
  have e : (q.1 = p.1 + a) = (q.1 - a = p.1) :=
    propext ⟨fun h => by rw [h]; abel, fun h => by rw [← sub_add_cancel q.1 a, h]⟩
  simp only [massOp, Matrix.of_apply, e]

/-- ★★★ **The force on momentum.** In the member with the rest energy `m`, the derivative of
the shift by `a` along the Heisenberg flow is the flow of
`−i ((m(· + a) − m) β) · shift`. -/
theorem hasDerivAt_shift_varMass (J : ℝ) (m : (ι → ZMod L) → ℝ) (a : ι → ZMod L) (t : ℝ) :
    HasDerivAt
      (fun u => heisenbergFlow ((-Complex.I) • latticeDiracHamVar (L := L) α β J m) u
        (siteShiftOp a))
      (heisenbergFlow ((-Complex.I) • latticeDiracHamVar (L := L) α β J m) t
        ((-Complex.I) • (massOp β (fun x => m (x + a) - m x) * siteShiftOp a))) t := by
  have hd := hasDerivAt_heisenbergFlow ((-Complex.I) • latticeDiracHamVar (L := L) α β J m)
    (siteShiftOp a) t
  refine hd.congr_deriv ?_
  rw [← heisenbergFlow_commutator]
  congr 1
  rw [Matrix.mul_smul, Matrix.smul_mul, ← smul_sub, latticeDiracHamVar, Matrix.mul_add,
    Matrix.add_mul, siteShiftOp_commute, siteShiftOp_mul_massOp, add_sub_add_left_eq_sub,
    ← Matrix.sub_mul, massOp_sub]

end Force

end CSD.RecordLayer

end
