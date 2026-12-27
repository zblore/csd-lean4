/-
Copyright (c) 2026 Zayn Blore. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zayn Blore
-/
module

public import CsdLean4.RecordLayer.LatticeMomentum
public import CsdLean4.RecordLayer.UnifiedPentaRun
public import CsdLean4.RecordLayer.DisclinationLattice
public import CsdLean4.RecordLayer.UniformStrengthScaling

/-!
# A run moved by a symmetry; and carriers on the disclinated lattice

**Category:** 7-SigmaLayer (the record layer). BACKLOG #447, RS11, tasks 4, 7 and 10, owed
items (a), (b) and (f) of block (32); the architecture is
`specs/operational-spacetime-architecture.md` §8 (nodes C4, C7, C10). No new assumption.

`torus_recorded_holonomy` (UD-484) reads four further events with the first event's clocks
moved to them, and supplies that a moved run gives the same counts. Here that is proved for
the pointer's displacement, for any symmetry of the carrier's matrix. And two statements
about carriers on the lattice with a disclination that hold for every carrier, whatever
its internal space.

* ★★ `idxFreeU_mul_of_commute`, ★★★ `arenaObs_run_moved` — **a run from a start moved by a
  symmetry `W`, read with the observable `G`, is the run from the original start read with
  the moved observable `W† G W`**;
* ★★★ `freeShift_moved` — the same for a pointer's displacement: an event elsewhere on a
  homogeneous lattice is read by the same pointer history;
* `siteShiftOp_conjTranspose_mul_self`, `siteShiftUnitary` — the lattice's shift is a
  symmetry of the family's matrix to which this applies;
* ★★★ `cone_kick_response_general` — **every carrier on the disclinated lattice has the
  radial cone**: for any Hermitian matrix that hops along the disclinated lattice's graph,
  on any index with a site map (a spinor, a two-level device, both), the bound of
  `cone_kick_response_le` (UD-480) holds;
* ★★ `coneHop_real_smul`, ★★★ `cone_species_time_unit` — **two species on the disclinated
  lattice with different hopping strengths differ by the unit of time only**: the carrier
  with strength `c J` at `t` is the carrier with strength `J` at `c t`. They see one graph.

## Exact scope

* **Displacements, on the fibre.** `freeShift_moved` is for the displacement from which the
  corpus's tick counts are read on the fibre where the profiles vanish; the composite of
  two carriers moved together, with its gate moved, is the case `W = W₁ ⊗ W₂` and is not
  written out for the family's runs. So the supplied step of UD-484 is reduced to this
  identity and is not yet removed from that theorem's statement.
* **The general cone on the disclinated lattice is a limiting speed, not a clock.** It
  covers any carrier one may define there, but no spinor matrix with a turn of the spinor
  across the seam is defined, no packet is propagated, and no chart is read from records on
  that lattice. **The chain of UD-484 on a configuration that is not flat is still not
  built.**
* The species' statement is for scalar carriers with one hopping strength each. It shows the
  graph is common; that two species' charts on it have the same holonomy is not shown.

References: `specs/future-work.md` (records to spacetime); `specs/BACKLOG.md` #447;
`specs/operational-spacetime-architecture.md` (§8, C4, C7, C10);
`specs/unified-record-spacetime-plan.md` (UD-475, UD-480, UD-482, UD-484, UD-487);
`RecordLayer/LatticeMomentum.lean` (`siteShiftOp`, `siteShiftOp_commute`);
`RecordLayer/DisclinationLattice.lean` (`coneAdj`, `coneRadius_le_of_adj`,
`cone_kick_response_le`); `RecordLayer/UniformStrengthScaling.lean`
(`idxFreeU_real_smul`); `RecordLayer/GraphCone.lean`
(`abs_arenaObs_flow_kick_sub_graph_le`); `CV/ArenaBridge.lean` (`arenaObs_kick_conj`).
-/

@[expose] public section

noncomputable section

open CSD.CV CSD.LF4 Matrix NormedSpace MeasureTheory
open scoped Matrix.Norms.L2Operator

namespace CSD.RecordLayer

section Moved

variable {ν : Type*} [Fintype ν] [DecidableEq ν] {H : Matrix ν ν ℂ}

/-- ★★ **A symmetry of the matrix commutes with its propagator.** -/
theorem idxFreeU_mul_of_commute (hH : H.IsHermitian) {W : Matrix ν ν ℂ}
    (hW : W * H = H * W) (t : ℝ) :
    (idxFreeU hH t).val * W = W * (idxFreeU hH t).val := by
  rw [idxFreeU_val]
  have h1 : Commute W (t • ((-Complex.I) • H)) :=
    ((show Commute W H from hW).smul_right (-Complex.I)).smul_right t
  exact h1.exp_right.eq.symm

/-- ★★★ **A run from a moved start is the run read with the moved observable.** -/
theorem arenaObs_run_moved (hH : H.IsHermitian) {W : Matrix.unitaryGroup ν ℂ}
    (hW : W.val * H = H * W.val) (G : Matrix ν ν ℂ) (t : ℝ) (p : GenArena ν) :
    arenaObs G (arenaKick (idxFreeU hH t) (arenaKick W p))
      = arenaObs (star W.val * G * W.val) (arenaKick (idxFreeU hH t) p) := by
  have hUW := idxFreeU_mul_of_commute hH hW t
  have h1 : star W.val * star (idxFreeU hH t).val = star (idxFreeU hH t).val * star W.val := by
    rw [← star_mul, ← star_mul, hUW]
  rw [arenaObs_kick_conj, arenaObs_kick_conj, arenaObs_kick_conj]
  congr 1
  calc star W.val * (star (idxFreeU hH t).val * G * (idxFreeU hH t).val) * W.val
      = star W.val * star (idxFreeU hH t).val * G * ((idxFreeU hH t).val * W.val) := by
        simp only [Matrix.mul_assoc]
    _ = star (idxFreeU hH t).val * star W.val * G * (W.val * (idxFreeU hH t).val) := by
        rw [h1, hUW]
    _ = star (idxFreeU hH t).val * (star W.val * G * W.val) * (idxFreeU hH t).val := by
        simp only [Matrix.mul_assoc]

/-- ★★★ **A pointer's displacement in a moved run.** -/
theorem freeShift_moved (hH : H.IsHermitian) {W : Matrix.unitaryGroup ν ℂ}
    (hW : W.val * H = H * W.val) (G : Matrix ν ν ℂ) (z : ℝ) (p : GenArena ν) (t : ℝ) :
    freeShift hH G z (arenaKick W p) t = freeShift hH (star W.val * G * W.val) z p t := by
  unfold freeShift
  rw [intervalIntegral.integral_congr fun u _ => arenaObs_run_moved hH hW G u p]

end Moved

section Shift

variable {ι S : Type*} [Fintype ι] [DecidableEq ι] [Fintype S] [DecidableEq S] {L : ℕ}
  [NeZero L]

theorem siteShiftOp_conjTranspose_mul_self (a : ι → ZMod L) :
    star (siteShiftOp (S := S) a) * siteShiftOp a = 1 := by
  have hs : star (siteShiftOp (S := S) a) = siteShiftOp (-a) := by
    ext p q
    have e : (p = (q.1 + a, q.2)) = (q = (p.1 + -a, p.2)) :=
      propext ⟨fun h => by rw [h]; simp, fun h => by rw [h]; simp⟩
    simp only [Matrix.star_apply, siteShiftOp, Matrix.of_apply, e]
    split_ifs <;> simp
  rw [hs]
  ext p q
  rw [siteShiftOp_mul_apply]
  have e : (q = (p.1 + -a + a, p.2)) = (p = q) :=
    propext ⟨fun h => by rw [h]; simp, fun h => by rw [← h]; simp⟩
  simp only [siteShiftOp, Matrix.of_apply, e, Matrix.one_apply]

/-- The lattice's shift as a unitary. -/
def siteShiftUnitary (a : ι → ZMod L) : Matrix.unitaryGroup ((ι → ZMod L) × S) ℂ :=
  ⟨siteShiftOp a, Matrix.mem_unitaryGroup_iff'.2 (siteShiftOp_conjTranspose_mul_self a)⟩

end Shift

/-! ### Carriers on the disclinated lattice -/

section Cone

variable {n R : ℕ} {m : Type*} [Fintype m] [DecidableEq m] [Nonempty m]

/-- ★★★ **Every carrier on the disclinated lattice has the radial cone.** -/
theorem cone_kick_response_general {σ : m → ConeSite n R} {H : Matrix m m ℂ}
    (hH : H.IsHermitian) (hhop : HopsG coneAdj σ H) {r₀ d : ℕ} {D : Matrix m m ℂ}
    (hD : SiteSuppG σ {s | coneRadius s ≤ r₀} D) {W : Matrix.unitaryGroup m ℂ}
    (hW : IdOffG σ {s | r₀ + d < coneRadius s} W.val) {t : ℝ} (ht : 0 ≤ t)
    (p : GenArena m) :
    |arenaObs D (arenaKick (idxFreeU hH t) (arenaKick W p))
        - arenaObs D (arenaKick (idxFreeU hH t) p)|
      ≤ 2 * ((2 * ‖H‖ * t) ^ d / d.factorial) * ‖D‖ := by
  have hS : ((-Complex.I) • H)ᴴ = -((-Complex.I) • H) := by
    rw [Matrix.conjTranspose_smul, hH.eq]
    simp
  have hcone : Disjoint (growIterG coneAdj {s : ConeSite n R | coneRadius s ≤ r₀} d)
      {s | r₀ + d < coneRadius s} :=
    disjoint_growIterG_of_rank (g := fun s => coneRadius s - r₀)
      (fun x hx => Nat.sub_eq_zero_of_le hx)
      (fun a b hab => by
        have := coneRadius_le_of_adj hab
        show coneRadius a - r₀ ≤ coneRadius b - r₀ + 1
        omega)
      (fun y hy => by
        have : r₀ + d < coneRadius y := hy
        show d < coneRadius y - r₀
        omega)
  have key := abs_arenaObs_flow_kick_sub_graph_le hS (hhop.smul _) hD hW hcone ht
    (U := idxFreeU hH t) rfl p
  rwa [norm_neg_I_smul] at key

end Cone

section Species

variable {n R : ℕ} [NeZero n]

omit [NeZero n] in
/-- The hopping strength is a factor of the carrier's matrix. -/
theorem coneHop_real_smul (c J : ℝ) :
    coneHop n R (c * J) = ((c : ℝ) : ℂ) • coneHop n R J := by
  classical
  ext p q
  simp only [coneHop, Matrix.of_apply, Matrix.smul_apply, smul_eq_mul]
  by_cases h : coneAdj p q <;> simp [h]

/-- ★★★ **Two species on the disclinated lattice differ by the unit of time.** -/
theorem cone_species_time_unit (c J t : ℝ) (p : GenArena (ConeSite n R)) :
    arenaKick (idxFreeU (coneHop_isHermitian (n := n) (R := R) (c * J)) t) p
      = arenaKick (idxFreeU (coneHop_isHermitian (n := n) (R := R) J) (c * t)) p := by
  have h := arenaKick_idxFreeU_real_smul (coneHop_isHermitian (n := n) (R := R) J) c t p
  rw [← h]
  congr 1
  apply Subtype.ext
  rw [idxFreeU_val, idxFreeU_val, coneHop_real_smul]

end Species

end CSD.RecordLayer

end
