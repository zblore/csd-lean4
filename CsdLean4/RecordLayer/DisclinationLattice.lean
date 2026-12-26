/-
Copyright (c) 2026 Zayn Blore. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zayn Blore
-/
module

public import CsdLean4.RecordLayer.GraphCone
public import CsdLean4.RecordLayer.UnifiedDiracClock

/-!
# A carrier on a lattice with a disclination: its flow and its limiting speed

**Category:** 7-SigmaLayer (the record layer). BACKLOG #447, RS11, task 7, owed item (a) of
block (30); the architecture is `specs/operational-spacetime-architecture.md` §8 (node C7).
No new assumption: the propagation bound of #439 on a new graph.

`RecordLayer/ConeLattice.lean` (UD-477) has the configuration: quadrants of the square
lattice joined around a point, with a holonomy. Here a carrier is put on a finite piece of
it and run. The sites are `n` quadrants of side `R`; a site is a sheet and a place
`(a, b)` with `a ≥ 1`, `b ≥ 0`; neighbours are the unit steps within a sheet and, across the
seam, the site `(1, b)` of one sheet and the site `(b, 0)` of the next. The carrier hops
between neighbours with the strength `J`.

* `ConeSite`, `coneRadius`, `coneStep`, `coneAdj`, `coneAdj_symm`;
* ★★ `coneRadius_le_of_adj` — **every edge, the seams included, changes the radius `a + b`
  by at most one**: the seam does not shorten any path to or from the point;
* `coneHop`, `coneHop_isHermitian`, `hopsG_coneHop`;
* ★★★ `cone_kick_response_le` — **a limiting speed on the disclinated lattice, from the
  flow.** The carrier moves by `exp(−i t H)`. A kick that acts only on sites of radius above
  `r₀ + d` changes the expectation at time `t ≥ 0` of an observable on sites of radius at
  most `r₀` by at most `2 (2 ‖H‖ t)^d / d! · ‖D‖`.

## Exact scope

* **A scalar carrier, one hopping strength.** No spinor, no two-level clock, no pointer: a
  clock or a messenger packet of the corpus's kind is not built on this lattice, and no
  chart is read from records of this flow. What is derived from the flow is the cone, in
  the radial direction, with the seams in place.
* **The bound is the propagation bound's**, with `‖H‖` in place of a sharp speed. It says
  that what happens at radius above `r₀ + d` does not reach radius `r₀` before a time of
  order `d / ‖H‖`; it does not give the carrier's actual speed.
* **Radial only.** That signals within one chart follow the flat lattice's cone in every
  direction, and that a loop of signals around the point returns turned by the holonomy
  `iⁿ`, is not proved.
* Finite: `R` sites along each side of each quadrant; the outer edge is open.

References: `specs/future-work.md` (records to spacetime); `specs/BACKLOG.md` #447, #439;
`specs/operational-spacetime-architecture.md` (§8, C7);
`specs/unified-record-spacetime-plan.md` (UD-477, UD-480);
`RecordLayer/ConeLattice.lean` (`squareCone`, `squareCone_recordHolonomy`);
`RecordLayer/GraphCone.lean` (`abs_arenaObs_flow_kick_sub_graph_le`,
`disjoint_growIterG_of_rank`, `HopsG`).
-/

@[expose] public section

noncomputable section

open CSD.CV CSD.LF4 Matrix NormedSpace
open scoped Matrix.Norms.L2Operator

namespace CSD.RecordLayer

/-- **A site of `n` quadrants of side `R`**: the sheet, then `a − 1` and `b` for the place
`(a, b)`, `a ≥ 1`, `b ≥ 0`. -/
abbrev ConeSite (n R : ℕ) : Type := ZMod n × Fin R × Fin R

variable {n R : ℕ}

/-- The radius of a site less one: `(a − 1) + b`. -/
def coneRadius (s : ConeSite n R) : ℕ := s.2.1.val + s.2.2.val

/-- **One step outward or across the seam.** Within a sheet: `a` or `b` grows by one. Across
the seam: from `(1, b)` on a sheet to `(b, 0)` on the next. -/
def coneStep (s t : ConeSite n R) : Prop :=
  (t.1 = s.1 ∧ ((t.2.1.val = s.2.1.val + 1 ∧ t.2.2 = s.2.2)
      ∨ (t.2.1 = s.2.1 ∧ t.2.2.val = s.2.2.val + 1)))
    ∨ (t.1 = s.1 + 1 ∧ s.2.1.val = 0 ∧ t.2.2.val = 0 ∧ t.2.1.val + 1 = s.2.2.val)

/-- **Neighbours on the disclinated lattice.** -/
def coneAdj (s t : ConeSite n R) : Prop := coneStep s t ∨ coneStep t s

theorem coneAdj_symm {s t : ConeSite n R} (h : coneAdj s t) : coneAdj t s := h.symm

theorem coneRadius_le_of_step {s t : ConeSite n R} (h : coneStep s t) :
    coneRadius s ≤ coneRadius t + 1 ∧ coneRadius t ≤ coneRadius s + 1 := by
  unfold coneRadius
  rcases h with ⟨-, ⟨h1, h2⟩ | ⟨h1, h2⟩⟩ | ⟨-, h1, h2, h3⟩
  · rw [h2]
    omega
  · rw [h1]
    omega
  · omega

/-- ★★ **Every edge changes the radius by at most one**, the seams included. -/
theorem coneRadius_le_of_adj {s t : ConeSite n R} (h : coneAdj s t ∨ coneAdj t s) :
    coneRadius s ≤ coneRadius t + 1 := by
  rcases h with (h | h) | (h | h)
  · exact (coneRadius_le_of_step h).1
  · exact (coneRadius_le_of_step h).2
  · exact (coneRadius_le_of_step h).2
  · exact (coneRadius_le_of_step h).1

open scoped Classical in
/-- **The carrier's matrix**: the strength `J` between neighbours. -/
def coneHop (n R : ℕ) (J : ℝ) : Matrix (ConeSite n R) (ConeSite n R) ℂ :=
  Matrix.of fun p q => if coneAdj p q then (J : ℂ) else 0

theorem coneHop_isHermitian (J : ℝ) : (coneHop n R J).IsHermitian := by
  classical
  ext p q
  simp only [Matrix.conjTranspose_apply, coneHop, Matrix.of_apply]
  by_cases h : coneAdj p q
  · simp [h, coneAdj_symm h]
  · have h' : ¬ coneAdj q p := fun e => h (coneAdj_symm e)
    simp [h, h']

/-- The carrier hops along the disclinated lattice's graph. -/
theorem hopsG_coneHop (J : ℝ) : HopsG coneAdj (id : ConeSite n R → ConeSite n R)
    (coneHop n R J) := by
  classical
  intro p q hne
  simp only [coneHop, Matrix.of_apply] at hne
  by_cases h : coneAdj p q
  · exact Or.inr h
  · simp [h] at hne

variable [NeZero n] [NeZero R]

/-- ★★★ **A limiting speed on the disclinated lattice, from the flow.** A kick that acts only
on sites of radius above `r₀ + d` changes the expectation, at the flow time `t ≥ 0`, of an
observable on sites of radius at most `r₀` by at most `2 (2 ‖H‖ t)^d / d! · ‖D‖`. -/
theorem cone_kick_response_le (J : ℝ) {r₀ d : ℕ}
    {D : Matrix (ConeSite n R) (ConeSite n R) ℂ}
    (hD : SiteSuppG (id : ConeSite n R → ConeSite n R) {s | coneRadius s ≤ r₀} D)
    {W : Matrix.unitaryGroup (ConeSite n R) ℂ}
    (hW : IdOffG (id : ConeSite n R → ConeSite n R) {s | r₀ + d < coneRadius s} W.val)
    {t : ℝ} (ht : 0 ≤ t) (p : GenArena (ConeSite n R)) :
    |arenaObs D (arenaKick (idxFreeU (coneHop_isHermitian (n := n) (R := R) J) t)
          (arenaKick W p))
        - arenaObs D (arenaKick (idxFreeU (coneHop_isHermitian (n := n) (R := R) J) t) p)|
      ≤ 2 * ((2 * ‖coneHop n R J‖ * t) ^ d / d.factorial) * ‖D‖ := by
  have hS : ((-Complex.I) • coneHop n R J)ᴴ = -((-Complex.I) • coneHop n R J) := by
    rw [Matrix.conjTranspose_smul, (coneHop_isHermitian J).eq]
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
  have key := abs_arenaObs_flow_kick_sub_graph_le hS ((hopsG_coneHop J).smul _) hD hW hcone
    ht (U := idxFreeU (coneHop_isHermitian (n := n) (R := R) J) t) rfl p
  rwa [norm_neg_I_smul] at key

end CSD.RecordLayer

end
