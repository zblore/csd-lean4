/-
Copyright (c) 2026 Zayn Blore. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zayn Blore
-/
module

public import CsdLean4.RecordLayer.CliffordTurn

/-!
# The carrier on the disclinated lattice hops along the lattice's graph

**Category:** 7-SigmaLayer (the record layer). The author's programme "Completion of emergent
spacetime and resolution of locality" (2026-12-27), SP1, tasks 3 and 15; BACKLOG #448
block (4), item (ii); `specs/operational-spacetime-architecture.md` §8.11. No new
assumption.

`RecordLayer/CliffordTurn.lean` (UD-506) defines the family's carrier on the disclinated
lattice and shows it Hermitian and flat in every chart. Here its locality is shown: a
nonzero entry joins two indices at one plane site or at two neighbouring plane sites of the
disclinated lattice, the seams included. With this the propagation bounds of #439 and of
SP0.6 hold for the carrier on the curved lattice, and the support of what a cut removes can
be located.

* `flatCoord_injective`, `flatAdj_of_step` — the chart's coordinates;
* `chartKernelMat_hops` — in a chart, a nonzero entry joins equal or adjacent chart points,
  for a kernel that vanishes off the unit steps;
* ★★★ `coneKernelMat_hops` — **a carrier built from a covariant kernel that vanishes off the
  unit steps hops along the disclinated lattice's graph**, for three quadrants or more;
* `diracKernel_step` — the family's kernel vanishes off the unit steps of the plane;
* ★★★ `hopsG_coneDiracMat` — **the family's carrier on the disclinated lattice hops along its
  graph.**

## Exact scope

* **The plane's graph.** Along the third axis, a ring, the carrier moves one step at a fixed
  plane site; the statement places such an entry at one plane site.
* Three quadrants or more, as for the chart lemma it rests on.

References: `specs/future-work.md` (records to spacetime); `specs/BACKLOG.md` #448, #447, #439;
`specs/operational-spacetime-architecture.md` (§8.11, §9);
`specs/unified-record-spacetime-plan.md` (UD-480, UD-490, UD-491, UD-499, UD-506, UD-517);
`RecordLayer/CliffordTurn.lean` (`coneDiracMat`, `diracKernel`, `diracKernel_covariant`);
`RecordLayer/ConeSpinorLattice.lean` (`coneKernelMat`, `coneKernelMat_chart`,
`chartKernelMat`); `RecordLayer/DisclinationTransfer.lean` (`coneAdj_iff_flatAdj`,
`flatCoord`, `flatAdj`); `RecordLayer/GraphCone.lean` (`HopsG`).
-/

@[expose] public section

noncomputable section

open CSD.CV Matrix

namespace CSD.RecordLayer

variable {n R : ℕ} {Z S : Type*} [Fintype S] [DecidableEq S]

theorem flatCoord_injective : Function.Injective (flatCoord (R := R)) := by
  rintro ⟨s, a, b⟩ ⟨s', a', b'⟩ h
  cases s <;> cases s' <;>
    simp only [flatCoord, Bool.false_eq_true, ↓reduceIte, Prod.mk.injEq] at h
  · obtain ⟨h1, h2⟩ := h
    have ea : a = a' := Fin.ext (by omega)
    have eb : b = b' := Fin.ext (by omega)
    rw [ea, eb]
  · omega
  · omega
  · obtain ⟨h1, h2⟩ := h
    have ea : a = a' := Fin.ext (by omega)
    have eb : b = b' := Fin.ext (by omega)
    rw [ea, eb]

/-- A unit step of the chart's coordinates is an adjacency of the chart. -/
theorem flatAdj_of_step {u v : ConeChart R}
    (h : ((flatCoord v - flatCoord u).1 = 1 ∧ (flatCoord v - flatCoord u).2 = 0)
      ∨ ((flatCoord v - flatCoord u).1 = -1 ∧ (flatCoord v - flatCoord u).2 = 0)
      ∨ ((flatCoord v - flatCoord u).1 = 0 ∧ (flatCoord v - flatCoord u).2 = 1)
      ∨ ((flatCoord v - flatCoord u).1 = 0 ∧ (flatCoord v - flatCoord u).2 = -1)) :
    flatAdj u v := by
  simp only [Prod.fst_sub, Prod.snd_sub] at h
  unfold flatAdj
  omega

/-- The step condition on a kernel: it vanishes off the origin and the four unit steps. -/
def KernelStep (K : ℤ × ℤ → Z → Z → Matrix S S ℂ) : Prop :=
  ∀ d z z', K d z z' ≠ 0 →
    (d.1 = 0 ∧ d.2 = 0) ∨ (d.1 = 1 ∧ d.2 = 0) ∨ (d.1 = -1 ∧ d.2 = 0)
      ∨ (d.1 = 0 ∧ d.2 = 1) ∨ (d.1 = 0 ∧ d.2 = -1)

theorem chartKernelMat_hops {K : ℤ × ℤ → Z → Z → Matrix S S ℂ} (hK : KernelStep K)
    (W : Matrix S S ℂ) {u v : ConeChart R} {z z' : Z} {a b : S}
    (h : chartKernelMat K W ((u, z), a) ((v, z'), b) ≠ 0) : u = v ∨ flatAdj u v := by
  have hne : K (flatCoord v - flatCoord u) z z' ≠ 0 := by
    intro h0
    apply h
    simp [chartKernelMat, h0]
  rcases hK _ _ _ hne with ⟨h1, h2⟩ | h'
  · left
    refine flatCoord_injective (Prod.ext ?_ ?_)
    · have := h1
      rw [Prod.fst_sub] at this
      omega
    · have := h2
      rw [Prod.snd_sub] at this
      omega
  · exact Or.inr (flatAdj_of_step h')

/-- ★★★ **A carrier built from a covariant step kernel hops along the disclinated lattice's
graph.** -/
theorem coneKernelMat_hops [Fact (2 < n)] {K : ℤ × ℤ → Z → Z → Matrix S S ℂ}
    {W : Matrix S S ℂ} (hK : KernelStep K)
    (hW : ∀ d z z', W * K (latticeTurn d) z z' * Wᴴ = K d z z') :
    HopsG coneAdj (fun x : (ConeSite n R × Z) × S => x.1.1)
      (coneKernelMat (n := n) (R := R) K W) := by
  rintro ⟨⟨⟨s, pp⟩, z⟩, a⟩ ⟨⟨⟨s', pq⟩, z'⟩, b⟩ hne
  -- both indices as points of one chart `i`, with flags `f`, `f'`
  have key : ∀ (i : ZMod n) (f f' : Bool),
      coneKernelMat (n := n) (R := R) K W (coneChartIdx i (((f, pp), z), a))
        (coneChartIdx i (((f', pq), z'), b)) ≠ 0 →
      coneChartSite i (f, pp) = coneChartSite i (f', pq)
        ∨ coneAdj (coneChartSite (n := n) i (f, pp)) (coneChartSite i (f', pq)) := by
    intro i f f' h
    rw [coneKernelMat_chart hW] at h
    rcases chartKernelMat_hops hK W h with e | e
    · exact Or.inl (by rw [e])
    · exact Or.inr ((coneAdj_iff_flatAdj i _ _).2 e)
  by_cases h1 : s' = s
  · subst h1
    have := key s' false false (by simpa [coneChartIdx, coneChartSite] using hne)
    simpa [coneChartSite] using this
  by_cases h2 : s' = s + 1
  · subst h2
    have := key s false true (by simpa [coneChartIdx, coneChartSite] using hne)
    simpa [coneChartSite] using this
  by_cases h3 : s = s' + 1
  · subst h3
    have := key s' true false (by simpa [coneChartIdx, coneChartSite] using hne)
    simpa [coneChartSite] using this
  · exfalso
    apply hne
    simp [coneKernelMat, h1, h2, h3]

omit [Fintype S] [DecidableEq S] in
/-- The family's kernel vanishes off the origin and the unit steps of the plane. -/
theorem diracKernel_step (α : Fin 3 → Matrix S S ℂ) (β : Matrix S S ℂ) (J μ : ℝ) (Lz : ℕ) :
    KernelStep (diracKernel α β J μ Lz) := by
  intro d z z' hne
  by_contra hcon
  simp only [not_or] at hcon
  obtain ⟨n0, n1, n2, n3, n4⟩ := hcon
  apply hne
  simp [diracKernel, diracPlaneStep, n0, n1, n2, n3, n4]

/-- ★★★ **The family's carrier on the disclinated lattice hops along its graph.** -/
theorem hopsG_coneDiracMat [Fact (2 < n)] {α : Fin 3 → Matrix S S ℂ} {β : Matrix S S ℂ}
    (h : IsCliffordFamily α β) (J μ : ℝ) (Lz : ℕ) :
    HopsG coneAdj (fun x : (ConeSite n R × ZMod Lz) × S => x.1.1)
      (coneDiracMat n R α β J μ Lz) :=
  coneKernelMat_hops (diracKernel_step α β J μ Lz) (diracKernel_covariant h J μ Lz)

end CSD.RecordLayer

end
