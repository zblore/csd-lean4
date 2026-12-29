/-
Copyright (c) 2026 Zayn Blore. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zayn Blore
-/
module

public import CsdLean4.RecordLayer.ConeDiracNorm
public import CsdLean4.RecordLayer.RunTranslation
public import CsdLean4.RecordLayer.TorusConeRecord

/-!
# A chart's box and the torus: which sites are which

**Category:** 7-SigmaLayer (the record layer). BACKLOG #448 (SP1, tasks 4 and 5), #447. No
new assumption.

The transfer of UD-519 is between a box of a chart and its image in the torus. To use it for
a run one must know that the torus's sets of sites that the run's estimates speak of (the
sites near a clock, the sites of the source) are images of the box's sites, and where in the
box they are. On the torus nearness is in angles; in the box it is in integer coordinates.

* `ringDist0_sub_le_of_ringNear` — sites within the angle `w` are within the ring distance
  `L (2w)/(2π)`;
* `abs_le_of_ringDist0_intCast_le` — an integer short of a turn is as small as its ring
  distance;
* `boxTorusSite_zero`, `boxTorusSite_one`, `boxTorusSite_two`;
* ★★ `mem_range_boxTorusSite` — **a torus site within the ring distance `m` of a box site's
  image, on the two plane axes, is the image of a box site**, when the box site is `m` inside
  the box;
* ★★ `abs_flatCoord_sub_le_of_ringDist0` — **and a box site whose image is that near is that
  near in the chart's coordinates**;
* `one_sub_cutP`, `norm_sub_cutP_le_of_imp` — a larger diagonal cut leaves less out;
* `siteShiftOp_mul_cutP`, `norm_shift_sub_cutP`, `shift_conj_cutP` — the lattice's shift
  carries a cut to the shifted cut.

## Exact scope

* Sets and coordinates only; no dynamics. The third axis is a ring in both and is not cut.

References: `specs/BACKLOG.md` #448, #447; `specs/operational-spacetime-architecture.md`
(§8.11); `specs/unified-record-spacetime-plan.md` (UD-518, UD-519, UD-525);
`RecordLayer/ChartBoxTransfer.lean` (`boxTorusSite`, `chart_point_exists`);
`RecordLayer/TwistedEmbedding.lean` (`exists_int_ringDist0`);
`RecordLayer/RunTranslation.lean` (`siteShiftUnitary`); `specs/future-work.md`.
-/

@[expose] public section

noncomputable section

open CSD.CV CSD.LF4 NormedSpace
open scoped Matrix Matrix.Norms.L2Operator

namespace CSD.RecordLayer

section Ring

variable {L : ℕ} [NeZero L]

/-- Sites within the angle `w` are within the ring distance `L (2w)/(2π)`. -/
theorem ringDist0_sub_le_of_ringNear {w : ℝ} (hw0 : 0 < w) (hw : 2 * w ≤ Real.pi)
    {k k' : ZMod L} (h : ringNear L w k k') :
    ringDist0 L (k - k') ≤ L * (2 * w) / (2 * Real.pi) := by
  refine ringDist0_le_of_mem_ringArc_zero (by linarith) ?_
  rw [mem_ringArc]
  have h1 := (ringNear_iff_sub w k k').1 h
  exact lt_of_lt_of_le (Real.cos_lt_cos_of_nonneg_of_le_pi hw0.le hw (by linarith)) h1

/-- An integer short of a turn is as small as its ring distance. -/
theorem abs_le_of_ringDist0_intCast_le {D m : ℤ}
    (h : ringDist0 L ((D : ℤ) : ZMod L) ≤ (m : ℝ)) (hD : |D| + m < L) : |D| ≤ m := by
  obtain ⟨d, hd, hdist⟩ := exists_int_ringDist0 (L := L) ((D : ℤ) : ZMod L)
  have hdm : |d| ≤ m := by
    have : ((|d| : ℤ) : ℝ) ≤ (m : ℝ) := by rw [hdist]; exact h
    exact_mod_cast this
  have hlt : |d - D| < (L : ℤ) := lt_of_le_of_lt (abs_sub d D) (by linarith)
  have e : d = D := (intCast_zmod_eq_iff (L := L) hlt).1 hd
  rw [← e]
  exact hdm

end Ring

section Box

variable {R L : ℕ} {ρ c : ℤ}

theorem boxTorusSite_zero (u : BoxSite R L ρ c) :
    boxTorusSite u 0 = (((flatCoord u.1.1).1 : ℤ) : ZMod L) := by
  simp [boxTorusSite, torusOf]

theorem boxTorusSite_one (u : BoxSite R L ρ c) :
    boxTorusSite u 1 = ((((flatCoord u.1.1).2 - c : ℤ)) : ZMod L) := by
  simp [boxTorusSite, torusOf]

theorem boxTorusSite_two (u : BoxSite R L ρ c) : boxTorusSite u 2 = u.1.2 := by
  simp [boxTorusSite, torusOf]

variable [NeZero L]

/-- ★★ **A torus site near a box site's image is the image of a box site.** -/
theorem mem_range_boxTorusSite (h1 : 1 ≤ c - ρ) (h2 : c + ρ ≤ (R : ℤ) - 1)
    (h3 : ρ ≤ (R : ℤ) - 1) (b : BoxSite R L ρ c) {m : ℤ}
    (hx : |(flatCoord b.1.1).1| + m ≤ ρ) (hy : |(flatCoord b.1.1).2 - c| + m ≤ ρ)
    {s : Fin 3 → ZMod L} (h0 : ringDist0 L (s 0 - boxTorusSite b 0) ≤ (m : ℝ))
    (h1' : ringDist0 L (s 1 - boxTorusSite b 1) ≤ (m : ℝ)) :
    s ∈ Set.range (boxTorusSite (R := R) (L := L) (ρ := ρ) (c := c)) := by
  obtain ⟨d0, hd0, e0⟩ := exists_int_ringDist0 (L := L) (s 0 - boxTorusSite b 0)
  obtain ⟨d1, hd1, e1⟩ := exists_int_ringDist0 (L := L) (s 1 - boxTorusSite b 1)
  have hd0m : |d0| ≤ m := by
    have : ((|d0| : ℤ) : ℝ) ≤ (m : ℝ) := by rw [e0]; exact h0
    exact_mod_cast this
  have hd1m : |d1| ≤ m := by
    have : ((|d1| : ℤ) : ℝ) ≤ (m : ℝ) := by rw [e1]; exact h1'
    exact_mod_cast this
  have hX : |(flatCoord b.1.1).1 + d0| ≤ ρ :=
    (abs_add_le _ _).trans (by linarith)
  have hY : |(flatCoord b.1.1).2 + d1 - c| ≤ ρ := by
    have e : (flatCoord b.1.1).2 + d1 - c = ((flatCoord b.1.1).2 - c) + d1 := by ring
    rw [e]
    exact (abs_add_le _ _).trans (by linarith)
  obtain ⟨u, hu⟩ := chart_point_exists (R := R) h1 h2 h3 hX hY
  have hin : inBox ρ c u := by
    unfold inBox
    rw [hu]
    exact ⟨hX, hY⟩
  refine ⟨⟨(u, s 2), hin⟩, ?_⟩
  funext i
  fin_cases i
  · show boxTorusSite (⟨(u, s 2), hin⟩ : BoxSite R L ρ c) 0 = s 0
    rw [boxTorusSite_zero]
    show (((flatCoord u).1 : ℤ) : ZMod L) = s 0
    rw [hu]
    have := boxTorusSite_zero b
    push_cast
    rw [hd0, ← this]
    abel
  · show boxTorusSite (⟨(u, s 2), hin⟩ : BoxSite R L ρ c) 1 = s 1
    rw [boxTorusSite_one]
    show ((((flatCoord u).2 - c : ℤ)) : ZMod L) = s 1
    rw [hu]
    have := boxTorusSite_one b
    have e : ((((flatCoord b.1.1).2 + d1 - c : ℤ)) : ZMod L)
        = ((((flatCoord b.1.1).2 - c : ℤ)) : ZMod L) + ((d1 : ℤ) : ZMod L) := by
      push_cast
      ring
    rw [e, hd1, ← this]
    abel
  · show boxTorusSite (⟨(u, s 2), hin⟩ : BoxSite R L ρ c) 2 = s 2
    rw [boxTorusSite_two]

/-- ★★ **A box site whose image is near another's is near it in the chart's coordinates.** -/
theorem abs_flatCoord_sub_le_of_ringDist0 (b u : BoxSite R L ρ c) {m : ℤ}
    (hL : 2 * ρ + m < L)
    (h0 : ringDist0 L (boxTorusSite u 0 - boxTorusSite b 0) ≤ (m : ℝ))
    (h1 : ringDist0 L (boxTorusSite u 1 - boxTorusSite b 1) ≤ (m : ℝ)) :
    |(flatCoord u.1.1).1 - (flatCoord b.1.1).1| ≤ m
      ∧ |(flatCoord u.1.1).2 - (flatCoord b.1.1).2| ≤ m := by
  have hu1 := abs_le.1 u.2.1
  have hu2 := abs_le.1 u.2.2
  have hb1 := abs_le.1 b.2.1
  have hb2 := abs_le.1 b.2.2
  constructor
  · refine abs_le_of_ringDist0_intCast_le (L := L) ?_ ?_
    · rw [boxTorusSite_zero, boxTorusSite_zero] at h0
      push_cast
      exact h0
    · have : |(flatCoord u.1.1).1 - (flatCoord b.1.1).1| ≤ 2 * ρ := by
        rw [abs_le]
        constructor <;> linarith
      linarith
  · refine abs_le_of_ringDist0_intCast_le (L := L) ?_ ?_
    · rw [boxTorusSite_one, boxTorusSite_one] at h1
      have e : ((((flatCoord u.1.1).2 - (flatCoord b.1.1).2 : ℤ)) : ZMod L)
          = ((((flatCoord u.1.1).2 - c : ℤ)) : ZMod L)
            - ((((flatCoord b.1.1).2 - c : ℤ)) : ZMod L) := by
        push_cast
        ring
      rw [e]
      exact h1
    · have : |(flatCoord u.1.1).2 - (flatCoord b.1.1).2| ≤ 2 * ρ := by
        rw [abs_le]
        constructor <;> linarith
      linarith

end Box

section Cut

variable {ν : Type*} [Fintype ν] [DecidableEq ν]

omit [Fintype ν] in
theorem one_sub_cutP (c : ν → Prop) : 1 - cutP c = cutP fun p => ¬ c p := by
  classical
  ext p q
  simp only [cutP, Matrix.sub_apply, Matrix.one_apply, Matrix.diagonal_apply]
  by_cases hpq : p = q
  · subst hpq
    by_cases hc : c p <;> simp [hc]
  · simp [hpq]

/-- **A larger diagonal cut leaves less out.** -/
theorem norm_sub_cutP_le_of_imp {c₁ c₂ : ν → Prop} (h : ∀ p, c₁ p → c₂ p)
    (x : EuclideanSpace ℂ ν) :
    ‖x - Matrix.toEuclideanLin (cutP c₂) x‖ ≤ ‖x - Matrix.toEuclideanLin (cutP c₁) x‖ := by
  have e : ∀ c : ν → Prop, x - Matrix.toEuclideanLin (cutP c) x
      = Matrix.toEuclideanLin (cutP fun p => ¬ c p) x := fun c => by
    rw [← one_sub_cutP, map_sub, LinearMap.sub_apply, Matrix.toLpLin_one, LinearMap.id_apply]
  have hmul : cutP (fun p => ¬ c₂ p) = cutP (fun p => ¬ c₂ p) * cutP fun p => ¬ c₁ p := by
    rw [cutP_mul_cutP]
    exact cutP_congr fun p => ⟨fun h2 => ⟨h2, fun h1 => h2 (h p h1)⟩, fun h2 => h2.1⟩
  rw [e, e, hmul, Matrix.toLpLin_mul_same, LinearMap.comp_apply]
  refine (norm_toEuclideanLin_le _ _).trans ?_
  have := norm_cutP_le_one (fun p => ¬ c₂ p)
  nlinarith [norm_nonneg (Matrix.toEuclideanLin (cutP fun p => ¬ c₁ p) x)]

end Cut

section Shift

variable {ι S : Type*} [Fintype ι] [DecidableEq ι] [Fintype S] [DecidableEq S] {L : ℕ}
  [NeZero L]

/-- The shift carries a cut to the shifted cut. -/
theorem siteShiftOp_mul_cutP (a : ι → ZMod L) (c : (ι → ZMod L) × S → Prop) :
    siteShiftOp a * cutP c = cutP (fun p => c (p.1 + a, p.2)) * siteShiftOp a := by
  classical
  ext p q
  rw [siteShiftOp_mul_apply, cutP_mul_apply]
  simp only [cutP, Matrix.diagonal_apply, siteShiftOp, Matrix.of_apply]
  by_cases hq : q = (p.1 + a, p.2)
  · subst hq
    simp
  · have hq' : ¬ (p.1 + a, p.2) = q := fun h => hq h.symm
    simp [hq, hq']

/-- A shifted vector less its shifted cut has the norm of the vector less its cut. -/
theorem norm_shift_sub_cutP (a : ι → ZMod L) (c : (ι → ZMod L) × S → Prop)
    (v : EuclideanSpace ℂ ((ι → ZMod L) × S)) :
    ‖Matrix.toEuclideanLin (siteShiftOp a) v
        - Matrix.toEuclideanLin (cutP fun p => c (p.1 + a, p.2))
          (Matrix.toEuclideanLin (siteShiftOp a) v)‖
      = ‖v - Matrix.toEuclideanLin (cutP c) v‖ := by
  have e : Matrix.toEuclideanLin (cutP fun p => c (p.1 + a, p.2))
        (Matrix.toEuclideanLin (siteShiftOp a) v)
      = Matrix.toEuclideanLin (siteShiftOp a) (Matrix.toEuclideanLin (cutP c) v) := by
    rw [← LinearMap.comp_apply, ← LinearMap.comp_apply, ← Matrix.toLpLin_mul_same,
      ← Matrix.toLpLin_mul_same, siteShiftOp_mul_cutP]
  rw [e, ← map_sub]
  exact Projectivization.norm_toEuclideanLin_unitary (siteShiftUnitary a) _

/-- The shifted cut, seen from the unshifted lattice, is the cut. -/
theorem shift_conj_cutP (a : ι → ZMod L) (c : (ι → ZMod L) × S → Prop) :
    star (siteShiftOp (S := S) a) * cutP (fun p => c (p.1 + a, p.2)) * siteShiftOp a
      = cutP c := by
  rw [Matrix.mul_assoc, ← siteShiftOp_mul_cutP, ← Matrix.mul_assoc,
    siteShiftOp_conjTranspose_mul_self, Matrix.one_mul]

end Shift

end CSD.RecordLayer

end
