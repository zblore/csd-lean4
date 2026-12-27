/-
Copyright (c) 2026 Zayn Blore. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zayn Blore
-/
module

public import CsdLean4.RecordLayer.RegionTransfer
public import CsdLean4.RecordLayer.DisclinationLattice

/-!
# The disclinated lattice inside a chart evolves as a piece of the flat lattice

**Category:** 7-SigmaLayer (the record layer). BACKLOG #447, RS11, task 7, owed item (a) of
block (33); the architecture is `specs/operational-spacetime-architecture.md` §8 (node C7).
No new assumption.

A chart of the disclinated lattice (UD-480) covers two neighbouring quadrants. Its sites,
with the chart's coordinates (the second quadrant turned by a quarter turn), are sites of
the square lattice `ℤ × ℤ`, and two of them are neighbours on the disclinated lattice
exactly when their coordinates are one step apart. So the chart's region is a piece of the
flat lattice. By `RecordLayer/RegionTransfer.lean` the carrier on the disclinated lattice,
observed inside a chart away from the chart's edge, evolves as the carrier on that flat
piece, up to the propagation bound.

* `embedMat`, `embedMat_isometry`, `embedMat_conj_apply`, `embedMat_conj_apply_left`,
  `embedMat_conj_apply_right` — the isometry of an injective map of indices;
* `ConeChart`, `coneChartSite`, `coneChartSite_injective`, `flatCoord`, `flatAdj`;
* ★★★ `coneAdj_iff_flatAdj` — **in a chart, neighbours on the disclinated lattice are the
  sites one step apart in the chart's coordinates**, the seam between the chart's two
  quadrants included (three quadrants or more);
* `flatHop`, `chartOutside`, `hopsG_embed_flatHop`, `siteSuppG_coneHop_sub`,
  `siteSuppG_embed`;
* ★★★ `cone_chart_transfer` — **transfer.** For an observable `D` of the chart's region on
  the sites `Xr`, with `d` steps of growth from them missing the chart's edge: the
  observable evolved on the disclinated lattice and compressed to the chart differs from
  the observable evolved on the flat piece by at most
  `2 (2 ‖J B J†‖ t)^d / d! · ‖J D J†‖ ‖S − J B J†‖ t`.

## Exact scope

* **This is the transfer, for a scalar carrier.** It carries every statement about a scalar
  carrier on the flat piece (a signal's spread, an occupancy) to the disclinated lattice,
  chart by chart, for a bounded time. The corpus's clocks and messengers are spinor
  carriers with two-level devices on a three-dimensional torus; their matrix on a
  disclinated lattice, with the spinor's turn across the seam, is not constructed, so their
  estimates are not carried here. `norm_compress_two_systems_le` (UD-489) is the theorem
  that would carry them once that matrix exists and agrees with the family's on each chart.
* **The flat piece is the chart's image**, a slit half plane of side `R`; its comparison with
  a torus is a second use of the same theorem and is not written out.
* **No chart is read from records here, and no holonomy.** What is proved is that inside
  each chart the dynamics is flat; the charts' transitions are the quarter turns of UD-477.
  The holonomy `iⁿ` read from records of this flow needs a carrier whose records carry a
  direction (the spinor), which is the part not built.
* The bound is stated with the norms as they come; `‖J B J†‖ ≤ 4 |J_hop|` is not proved.

References: `specs/future-work.md` (records to spacetime); `specs/BACKLOG.md` #447, #439;
`specs/operational-spacetime-architecture.md` (§8, C7);
`specs/unified-record-spacetime-plan.md` (UD-477, UD-480, UD-489, UD-490);
`RecordLayer/RegionTransfer.lean` (`norm_compress_sub_le`, `norm_compress_two_systems_le`);
`RecordLayer/DisclinationLattice.lean` (`ConeSite`, `coneAdj`, `coneHop`);
`RecordLayer/ConeLattice.lean` (`squareCone_step_consistent`, `squareCone_recordHolonomy`).
-/

@[expose] public section

noncomputable section

open CSD.CV Matrix NormedSpace
open scoped Matrix.Norms.L2Operator

namespace CSD.RecordLayer

/-! ### The isometry of an injective map of indices -/

section Embed

variable {n r : Type*} [Fintype n] [DecidableEq n] [Fintype r] [DecidableEq r]

/-- The matrix that carries the index `u` of a region to the index `j u` of the system. -/
def embedMat (j : r → n) : Matrix n r ℂ := Matrix.of fun p u => if p = j u then 1 else 0

omit [Fintype r] in
theorem embedMat_isometry {j : r → n} (hj : Function.Injective j) :
    (embedMat j)ᴴ * embedMat j = 1 := by
  ext u v
  simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, embedMat, Matrix.of_apply,
    Matrix.one_apply]
  have e : ∀ p : n, star (if p = j u then (1 : ℂ) else 0) * (if p = j v then 1 else 0)
      = if p = j u then (if u = v then 1 else 0) else 0 := by
    intro p
    by_cases hp : p = j u
    · simp [hp, hj.eq_iff]
    · simp [hp]
  rw [Finset.sum_congr rfl fun p _ => e p, Finset.sum_ite_eq']
  simp

omit [Fintype n] in
theorem embedMat_mul_apply {j : r → n} (hj : Function.Injective j) (A : Matrix r r ℂ)
    (u v : r) : (embedMat j * A) (j u) v = A u v := by
  simp only [Matrix.mul_apply, embedMat, Matrix.of_apply]
  have e : ∀ w : r, (if j u = j w then (1 : ℂ) else 0) * A w v
      = if w = u then A w v else 0 := by
    intro w
    by_cases h : w = u
    · simp [h]
    · have h' : j u ≠ j w := fun e => h (hj e).symm
      simp [h, h']
  rw [Finset.sum_congr rfl fun w _ => e w, Finset.sum_ite_eq']
  simp

omit [Fintype n] in
theorem embedMat_conj_apply {j : r → n} (hj : Function.Injective j) (A : Matrix r r ℂ)
    (u v : r) : (embedMat j * A * (embedMat j)ᴴ) (j u) (j v) = A u v := by
  rw [Matrix.mul_apply]
  simp only [embedMat_mul_apply hj, Matrix.conjTranspose_apply]
  simp only [embedMat, Matrix.of_apply]
  have e : ∀ w : r, A u w * star (if j v = j w then (1 : ℂ) else 0)
      = if w = v then A u w else 0 := by
    intro w
    by_cases h : w = v
    · simp [h]
    · have h' : j v ≠ j w := fun e => h (hj e).symm
      simp [h, h']
  rw [Finset.sum_congr rfl fun w _ => e w, Finset.sum_ite_eq']
  simp

omit [Fintype n] [DecidableEq r] in
theorem embedMat_conj_apply_left {j : r → n} (A : Matrix r r ℂ) {p : n}
    (hp : p ∉ Set.range j) (q : n) : (embedMat j * A * (embedMat j)ᴴ) p q = 0 := by
  have h : ∀ u, p ≠ j u := fun u e => hp ⟨u, e.symm⟩
  have h1 : ∀ v, (embedMat j * A) p v = 0 := fun v => by
    simp [Matrix.mul_apply, embedMat, h]
  rw [Matrix.mul_apply]
  simp [h1]

omit [Fintype n] [DecidableEq r] in
theorem embedMat_conj_apply_right {j : r → n} (A : Matrix r r ℂ) (p : n) {q : n}
    (hq : q ∉ Set.range j) : (embedMat j * A * (embedMat j)ᴴ) p q = 0 := by
  have h : ∀ u, q ≠ j u := fun u e => hq ⟨u, e.symm⟩
  rw [Matrix.mul_apply]
  simp [Matrix.conjTranspose_apply, embedMat, h]

omit [Fintype n] in
/-- An embedded observable lives on the images of the sites it lives on. -/
theorem siteSuppG_embed {j : r → n} (hj : Function.Injective j) {D : Matrix r r ℂ}
    {Xr : Set r} (hD : ∀ u v, D u v ≠ 0 → u ∈ Xr ∧ v ∈ Xr) :
    SiteSuppG (id : n → n) (j '' Xr) (embedMat j * D * (embedMat j)ᴴ) := by
  intro p q hne
  by_cases hp : p ∈ Set.range j
  · by_cases hq : q ∈ Set.range j
    · obtain ⟨u, rfl⟩ := hp
      obtain ⟨v, rfl⟩ := hq
      rw [embedMat_conj_apply hj] at hne
      obtain ⟨h1, h2⟩ := hD u v hne
      exact ⟨⟨u, h1, rfl⟩, ⟨v, h2, rfl⟩⟩
    · exact absurd (embedMat_conj_apply_right D p hq) hne
  · exact absurd (embedMat_conj_apply_left D hp q) hne

end Embed

/-! ### A chart of the disclinated lattice -/

/-- **The index of a chart**: which of its two quadrants, then the place. -/
abbrev ConeChart (R : ℕ) : Type := Bool × Fin R × Fin R

variable {n R : ℕ}

/-- The site of the disclinated lattice at a chart's index: the quadrant `i` or `i + 1`. -/
def coneChartSite (i : ZMod n) (u : ConeChart R) : ConeSite n R :=
  (if u.1 then i + 1 else i, u.2.1, u.2.2)

/-- **The chart's coordinates in the square lattice**: the first quadrant as it is, the
second turned by a quarter turn. -/
def flatCoord (u : ConeChart R) : ℤ × ℤ :=
  if u.1 then (-(u.2.2.val : ℤ), (u.2.1.val : ℤ) + 1) else ((u.2.1.val : ℤ) + 1, (u.2.2.val : ℤ))

/-- One step apart in the chart's coordinates. -/
def flatAdj (u v : ConeChart R) : Prop :=
  ((flatCoord v).1 = (flatCoord u).1 + 1 ∧ (flatCoord v).2 = (flatCoord u).2)
    ∨ ((flatCoord u).1 = (flatCoord v).1 + 1 ∧ (flatCoord v).2 = (flatCoord u).2)
    ∨ ((flatCoord v).1 = (flatCoord u).1 ∧ (flatCoord v).2 = (flatCoord u).2 + 1)
    ∨ ((flatCoord v).1 = (flatCoord u).1 ∧ (flatCoord u).2 = (flatCoord v).2 + 1)

section Three

variable [Fact (2 < n)]

theorem zmod_one_ne_zero_of_two_lt : (1 : ZMod n) ≠ 0 := by
  have h : 2 < n := Fact.out
  have : Fact (1 < n) := ⟨by omega⟩
  exact one_ne_zero

theorem zmod_two_ne_zero_of_two_lt : (1 + 1 : ZMod n) ≠ 0 := by
  have h : 2 < n := Fact.out
  intro h0
  have h2 : ((2 : ℕ) : ZMod n) = 0 := by
    rw [← h0]
    push_cast
    ring
  have := (ZMod.natCast_eq_zero_iff 2 n).1 h2
  have := Nat.le_of_dvd (by norm_num) this
  omega

theorem coneChartSite_injective (i : ZMod n) :
    Function.Injective (coneChartSite (R := R) i) := by
  have h1 := zmod_one_ne_zero_of_two_lt (n := n)
  rintro ⟨s, a, b⟩ ⟨s', a', b'⟩ h
  simp only [coneChartSite, Prod.mk.injEq] at h
  obtain ⟨hs, ha, hb⟩ := h
  have : s = s' := by
    cases s <;> cases s' <;> simp_all
  rw [this, ha, hb]

/-- ★★★ **In a chart, neighbours on the disclinated lattice are the sites one step apart in
the chart's coordinates.** -/
theorem coneAdj_iff_flatAdj (i : ZMod n) (u v : ConeChart R) :
    coneAdj (coneChartSite i u) (coneChartSite i v) ↔ flatAdj u v := by
  have h1 := zmod_one_ne_zero_of_two_lt (n := n)
  have h2 := zmod_two_ne_zero_of_two_lt (n := n)
  have e1 : (i + 1 = i) = False := by simpa using h1
  have e2 : (i = i + 1) = False := by simpa using h1
  have e3 : (i = i + 1 + 1) = False := by
    simp only [eq_iff_iff, iff_false]
    intro h
    exact h2 (by linear_combination -h)
  have e4 : (i + 1 = i + 1 + 1) = False := by simpa using h1
  obtain ⟨s, a, b⟩ := u
  obtain ⟨s', a', b'⟩ := v
  cases s <;> cases s' <;>
    simp only [coneAdj, coneStep, coneChartSite, flatAdj, flatCoord, e1, e2, e3, e4,
      Bool.false_eq_true, ↓reduceIte, true_and, false_and, or_false, false_or, Fin.ext_iff] <;>
    omega

end Three

/-! ### The carrier on the flat piece, and the transfer -/

open scoped Classical in
/-- **The carrier on the chart's flat piece**: the strength `J` between sites one step apart
in the chart's coordinates. -/
def flatHop (R : ℕ) (J : ℝ) : Matrix (ConeChart R) (ConeChart R) ℂ :=
  Matrix.of fun u v => if flatAdj u v then (J : ℂ) else 0

/-- **The chart's edge**: the sites outside the chart, and the sites next to one. -/
def chartOutside (i : ZMod n) : Set (ConeSite n R) :=
  {p | p ∉ Set.range (coneChartSite (R := R) i)
    ∨ ∃ q, q ∉ Set.range (coneChartSite (R := R) i) ∧ coneAdj p q}

section Transfer

variable [NeZero n] [Fact (2 < n)]

omit [NeZero n] in
/-- The flat piece's carrier, embedded, hops along the disclinated lattice's graph. -/
theorem hopsG_embed_flatHop (i : ZMod n) (J : ℝ) :
    HopsG coneAdj (id : ConeSite n R → ConeSite n R)
      (embedMat (coneChartSite i) * flatHop R J * (embedMat (coneChartSite i))ᴴ) := by
  classical
  intro p q hne
  by_cases hp : p ∈ Set.range (coneChartSite (R := R) i)
  · by_cases hq : q ∈ Set.range (coneChartSite (R := R) i)
    · obtain ⟨u, rfl⟩ := hp
      obtain ⟨v, rfl⟩ := hq
      rw [embedMat_conj_apply (coneChartSite_injective i)] at hne
      simp only [flatHop, Matrix.of_apply] at hne
      by_cases h : flatAdj u v
      · exact Or.inr ((coneAdj_iff_flatAdj i u v).2 h)
      · simp [h] at hne
    · exact absurd (embedMat_conj_apply_right _ p hq) hne
  · exact absurd (embedMat_conj_apply_left _ hp q) hne

omit [NeZero n] in
/-- The two carriers differ only at the chart's edge. -/
theorem siteSuppG_coneHop_sub (i : ZMod n) (J : ℝ) :
    SiteSuppG (id : ConeSite n R → ConeSite n R) (chartOutside i)
      (coneHop n R J
        - embedMat (coneChartSite i) * flatHop R J * (embedMat (coneChartSite i))ᴴ) := by
  classical
  intro p q hne
  rw [Matrix.sub_apply] at hne
  by_cases hp : p ∈ Set.range (coneChartSite (R := R) i)
  · by_cases hq : q ∈ Set.range (coneChartSite (R := R) i)
    · exfalso
      obtain ⟨u, rfl⟩ := hp
      obtain ⟨v, rfl⟩ := hq
      rw [embedMat_conj_apply (coneChartSite_injective i)] at hne
      simp only [coneHop, flatHop, Matrix.of_apply, coneAdj_iff_flatAdj i u v, sub_self,
        ne_eq, not_true_eq_false] at hne
    · rw [embedMat_conj_apply_right _ p hq, sub_zero] at hne
      have hadj : coneAdj p q := by
        simp only [coneHop, Matrix.of_apply] at hne
        by_contra h
        simp [h] at hne
      exact ⟨Or.inr ⟨q, hq, hadj⟩, Or.inl hq⟩
  · rw [embedMat_conj_apply_left _ hp q, sub_zero] at hne
    have hadj : coneAdj p q := by
      simp only [coneHop, Matrix.of_apply] at hne
      by_contra h
      simp [h] at hne
    by_cases hq : q ∈ Set.range (coneChartSite (R := R) i)
    · exact ⟨Or.inl hp, Or.inr ⟨p, hp, coneAdj_symm hadj⟩⟩
    · exact ⟨Or.inl hp, Or.inl hq⟩

theorem flatHop_isHermitian (J : ℝ) : (flatHop R J).IsHermitian := by
  classical
  have hsymm : ∀ u v : ConeChart R, flatAdj u v → flatAdj v u := by
    intro u v h
    unfold flatAdj at h ⊢
    omega
  ext u v
  simp only [Matrix.conjTranspose_apply, flatHop, Matrix.of_apply]
  by_cases h : flatAdj u v
  · simp [h, hsymm u v h]
  · have h' : ¬ flatAdj v u := fun e => h (hsymm v u e)
    simp [h, h']

/-- ★★★ **Transfer: inside a chart the disclinated lattice's carrier evolves as the flat
piece's.** -/
theorem cone_chart_transfer [NeZero R] (i : ZMod n) (J : ℝ)
    {D : Matrix (ConeChart R) (ConeChart R) ℂ} {Xr : Set (ConeChart R)}
    (hD : ∀ u v, D u v ≠ 0 → u ∈ Xr ∧ v ∈ Xr) {d : ℕ}
    (hcone : Disjoint (growIterG coneAdj (coneChartSite (n := n) i '' Xr) d)
      (chartOutside i)) {t : ℝ} (ht : 0 ≤ t) :
    ‖(embedMat (coneChartSite i))ᴴ
          * heisenbergFlow ((-Complex.I) • coneHop n R J) t
            (embedMat (coneChartSite i) * D * (embedMat (coneChartSite i))ᴴ)
          * embedMat (coneChartSite i)
        - heisenbergFlow ((-Complex.I) • flatHop R J) t D‖
      ≤ 2 * ((2 * ‖embedMat (coneChartSite (n := n) i) * ((-Complex.I) • flatHop R J)
            * (embedMat (coneChartSite i))ᴴ‖ * t) ^ d / d.factorial)
        * ‖embedMat (coneChartSite (n := n) i) * D * (embedMat (coneChartSite i))ᴴ‖
        * ‖(-Complex.I) • coneHop n R J
            - embedMat (coneChartSite i) * ((-Complex.I) • flatHop R J)
              * (embedMat (coneChartSite i))ᴴ‖ * t := by
  have hJ := embedMat_isometry (coneChartSite_injective (n := n) (R := R) i)
  have hS : ((-Complex.I) • coneHop n R J)ᴴ = -((-Complex.I) • coneHop n R J) := by
    rw [Matrix.conjTranspose_smul, (coneHop_isHermitian J).eq]
    simp
  have hB : ((-Complex.I) • flatHop R J)ᴴ = -((-Complex.I) • flatHop R J) := by
    rw [Matrix.conjTranspose_smul, (flatHop_isHermitian J).eq]
    simp
  have e : embedMat (coneChartSite (n := n) i) * ((-Complex.I) • flatHop R J)
        * (embedMat (coneChartSite i))ᴴ
      = (-Complex.I) • (embedMat (coneChartSite (n := n) i) * flatHop R J
        * (embedMat (coneChartSite i))ᴴ) := by
    rw [Matrix.mul_smul, Matrix.smul_mul]
  have hhop : HopsG coneAdj (id : ConeSite n R → ConeSite n R)
      (embedMat (coneChartSite i) * ((-Complex.I) • flatHop R J)
        * (embedMat (coneChartSite i))ᴴ) := by
    rw [e]
    exact (hopsG_embed_flatHop i J).smul _
  have hΔ : SiteSuppG (id : ConeSite n R → ConeSite n R) (chartOutside i)
      ((-Complex.I) • coneHop n R J
        - embedMat (coneChartSite i) * ((-Complex.I) • flatHop R J)
          * (embedMat (coneChartSite i))ᴴ) := by
    rw [e, ← smul_sub]
    intro p q hne
    exact siteSuppG_coneHop_sub i J p q fun h0 => hne (by
      rw [Matrix.smul_apply, h0, smul_zero])
  exact norm_compress_sub_le hJ hS hB hhop
    (siteSuppG_embed (coneChartSite_injective i) hD) hΔ hcone ht

end Transfer

end CSD.RecordLayer

end
