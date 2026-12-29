/-
Copyright (c) 2026 Zayn Blore. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zayn Blore
-/
module

public import CsdLean4.RecordLayer.TwistedEmbedding
public import CsdLean4.RecordLayer.ConeDiracHops
public import CsdLean4.RecordLayer.TorusBoxTransfer

/-!
# A box in a chart of the disclinated lattice against the same box in the torus

**Category:** 7-SigmaLayer (the record layer). The author's programme "Completion of emergent
spacetime and resolution of locality" (2026-12-27), SP1, task 4; BACKLOG #448 block (4),
item (ii); `specs/operational-spacetime-architecture.md` §8.11. No new assumption.

The family's carrier lives on the three-dimensional torus (UD-343) and, by UD-506, on the
disclinated lattice times a ring. Here the two are compared where they agree: on a box of
half-side `ρ` that lies inside one chart of the disclinated lattice, across the seam between
the chart's two quadrants, at the height `c` above the point of the disclination.

* `inBox`, `BoxSite`, `boxConeSite`, `boxTwist`, `boxTorusSite`, `boxKernel` — the box, its
  two embeddings (through the chart with the spinor turned on the second quadrant; into the
  torus with the box's centre at the origin), and its own model, the flat kernel;
* ★★★ `cone_block`, ★★★ `torus_block` — **both carriers, seen on the box, are the box's
  model**;
* `chart_point_exists`, `coneAdj_chart_of_high` — every integer point of the box is a chart
  point; a chart point at height `2` or more has all its neighbours in the chart;
* `coneCutY`, `coneCutX`, `cone_proj_eq`, `coneFarY_of_adj`, `coneFarX_of_adj` — the
  disclinated lattice cut down to the box in two cuts, height first, and where each cut
  passes;
* `boxWeight`, `coneWeightY`, `coneWeightX` and their values; `torus_proj_eq`;
* `siteSuppG_cut_sub_cut`, `norm_sub_cut_le`, `norm_cut_conj_le`;
* ★★★ `box_weighted_bound` — the box's model has the torus's weighted bound, at the
  records' own speed;
* ★★★ `chart_box_transfer` — **the comparison.** For an observable `D` of the box on sites
  within `r_X` of its centre, `λ ≥ 0`, `t ≥ 0`:
  `‖J_C† τ_t^{cone}(J_C D J_C†) J_C − J_T† τ_t^{torus}(J_T D J_T†) J_T‖`
  `≤ 8 ‖D‖ (‖H_cone‖ + ‖H_torus‖) e^{−λ (ρ − 1 − r_X) + 2|J| sinh(λ) t} t`.

## What this is

One carrier of the family, on a lattice with a disclination, observed in a box that spans a
seam, evolves as the same carrier on the flat torus, up to an error exponentially small in
the margin `ρ − 1 − r_X` less the distance `2|J| (sinh λ/λ) t` that records travel. The
spinor's turn across the seam is in the embedding `J_C`, not in the error.

## Exact scope

* **One carrier's operators.** The family's readings are tick counts of pointers gated on
  two carriers and a device; the comparison for that composite energy, on arena points, is
  not done here. So no clock reading on the disclinated lattice follows yet.
* **Conditions on the box**: `0 ≤ ρ`, `2ρ + 1 < L`, `c − ρ ≥ 1`, `c + ρ ≤ R − 1`,
  `ρ ≤ R − 1`: the box inside the chart, clear of the point, and not wrapping the ring.
* Three quadrants or more. The third axis of the disclinated lattice is a ring of the
  torus's length `L`.
* `‖H_cone‖` and `‖H_torus‖` are left as they are.

References: `specs/future-work.md` (records to spacetime); `specs/BACKLOG.md` #448, #447;
`specs/operational-spacetime-architecture.md` (§8.11);
`specs/unified-record-spacetime-plan.md` (UD-506, UD-507, UD-516, UD-517, UD-518);
`RecordLayer/TwistedEmbedding.lean` (`twEmbed`, `two_cut_pieces`);
`RecordLayer/WeightedTwoSystems.lean` (`norm_compress_two_systems_weighted_le`);
`RecordLayer/CliffordTurn.lean` (`coneDiracMat`, `coneDiracMat_chart`);
`RecordLayer/FlatKernelTorus.lean` (`latticeDiracHam_torusOf`).
-/

@[expose] public section

noncomputable section

open CSD.CV Matrix NormedSpace
open scoped Matrix.Norms.L2Operator

namespace CSD.RecordLayer

variable {n R L : ℕ} {S : Type*} [Fintype S] [DecidableEq S]

/-- **A box of the chart's coordinates**: within `ρ` of the line `x = 0` and of the height
`c`. -/
def inBox (ρ c : ℤ) (u : ConeChart R) : Prop :=
  |(flatCoord u).1| ≤ ρ ∧ |(flatCoord u).2 - c| ≤ ρ

instance (ρ c : ℤ) : DecidablePred (inBox (R := R) ρ c) := fun u => by
  unfold inBox
  infer_instance

/-- **The box's sites**: a chart point in the box and a place on the third axis. -/
abbrev BoxSite (R L : ℕ) (ρ c : ℤ) : Type := {u : ConeChart R × ZMod L // inBox ρ c u.1}

/-- The box's sites in the disclinated lattice, through the chart `i`. -/
def boxConeSite (i : ZMod n) {ρ c : ℤ} (u : BoxSite R L ρ c) : ConeSite n R × ZMod L :=
  (coneChartSite i u.1.1, u.1.2)

/-- The turn of the spinor at each site of the box: none on the chart's first quadrant. -/
def boxTwist (α : Fin 3 → Matrix S S ℂ) {ρ c : ℤ} (u : BoxSite R L ρ c) : Matrix S S ℂ :=
  chartTwist (cliffordTurn α) u.1.1

/-- The box's sites in the torus, the box's centre at the torus's origin. -/
def boxTorusSite {ρ c : ℤ} (u : BoxSite R L ρ c) : Fin 3 → ZMod L :=
  torusOf L (flatCoord u.1.1 - (0, c)) u.1.2

/-- **The box's own model**: the flat kernel between its sites. -/
def boxKernel (α : Fin 3 → Matrix S S ℂ) (β : Matrix S S ℂ) (J μ : ℝ) (R L : ℕ) (ρ c : ℤ) :
    Matrix (BoxSite R L ρ c × S) (BoxSite R L ρ c × S) ℂ :=
  Matrix.of fun x y =>
    diracKernel α β J μ L (flatCoord y.1.1.1 - flatCoord x.1.1.1) x.1.1.2 y.1.1.2 x.2 y.2

variable {α : Fin 3 → Matrix S S ℂ} {β : Matrix S S ℂ}

theorem chartTwist_unitary (h : IsCliffordFamily α β) (u : ConeChart R) :
    (chartTwist (cliffordTurn α) u)ᴴ * chartTwist (cliffordTurn α) u = 1
      ∧ chartTwist (cliffordTurn α) u * (chartTwist (cliffordTurn α) u)ᴴ = 1 := by
  have h1 := cliffordTurn_mul_conjTranspose h
  have h2 : (cliffordTurn α)ᴴ * cliffordTurn α = 1 := mul_eq_one_comm.1 h1
  unfold chartTwist
  split_ifs <;> simp [h1, h2]

/-- ★★★ **The disclinated lattice's carrier, seen through the chart on the box, is the box's
model.** -/
theorem cone_block [NeZero n] [Fact (2 < n)] [NeZero L] (h : IsCliffordFamily α β) (J μ : ℝ)
    (i : ZMod n) (ρ c : ℤ) :
    (twEmbed (boxConeSite (n := n) (R := R) (L := L) (ρ := ρ) (c := c) i) (boxTwist α))ᴴ
        * coneDiracMat n R α β J μ L * twEmbed (boxConeSite i) (boxTwist α)
      = boxKernel α β J μ R L ρ c := by
  ext x y
  rw [twEmbed_conj_apply]
  have hb : (Matrix.of fun a b => coneDiracMat n R α β J μ L (boxConeSite i x.1, a)
        (boxConeSite i y.1, b))
      = chartTwist (cliffordTurn α) x.1.1.1
        * diracKernel α β J μ L (flatCoord y.1.1.1 - flatCoord x.1.1.1) x.1.1.2 y.1.1.2
        * (chartTwist (cliffordTurn α) y.1.1.1)ᴴ := by
    ext a b
    exact coneDiracMat_chart h J μ L i ((x.1.1, a)) ((y.1.1, b))
  rw [hb, boxTwist, boxTwist, ← Matrix.mul_assoc, ← Matrix.mul_assoc,
    (chartTwist_unitary h _).1, Matrix.one_mul, Matrix.mul_assoc, (chartTwist_unitary h _).1,
    Matrix.mul_one]
  rfl

/-- ★★★ **The torus's carrier on the box is the box's model.** -/
theorem torus_block [NeZero L] (α : Fin 3 → Matrix S S ℂ) (β : Matrix S S ℂ) (J μ : ℝ)
    {ρ c : ℤ} (hL : 2 * ρ + 1 < L) :
    (twEmbed (boxTorusSite (R := R) (L := L) (ρ := ρ) (c := c))
          (fun _ => (1 : Matrix S S ℂ)))ᴴ
        * latticeDiracHam (L := L) α β J μ * twEmbed boxTorusSite (fun _ => 1)
      = boxKernel α β J μ R L ρ c := by
  ext x y
  rw [twEmbed_conj_apply]
  have hx := x.1.2
  have hy := y.1.2
  have hb : (Matrix.of fun a b => latticeDiracHam (L := L) α β J μ (boxTorusSite x.1, a)
        (boxTorusSite y.1, b))
      = diracKernel α β J μ L (flatCoord y.1.1.1 - flatCoord x.1.1.1) x.1.1.2 y.1.1.2 := by
    ext a b
    have hx1 := abs_le.1 hx.1
    have hx2 := abs_le.1 hx.2
    have hy1 := abs_le.1 hy.1
    have hy2 := abs_le.1 hy.2
    have e := latticeDiracHam_torusOf (L := L) α β J μ
      (c := flatCoord x.1.1.1 - (0, c)) (c' := flatCoord y.1.1.1 - (0, c)) x.1.1.2 y.1.1.2 a b
      (by
        simp only [Prod.fst_sub]
        have : |(flatCoord y.1.1.1).1 - 0 - ((flatCoord x.1.1.1).1 - 0)| ≤ 2 * ρ :=
          abs_le.2 ⟨by linarith, by linarith⟩
        linarith)
      (by
        simp only [Prod.snd_sub]
        have : |(flatCoord y.1.1.1).2 - c - ((flatCoord x.1.1.1).2 - c)| ≤ 2 * ρ :=
          abs_le.2 ⟨by linarith, by linarith⟩
        linarith)
    rw [sub_sub_sub_cancel_right] at e
    exact e
  rw [hb]
  simp [boxKernel]

/-! ### The box's points -/

/-- Every integer point of the box is a point of the chart, when the box lies inside it. -/
theorem chart_point_exists {ρ c : ℤ} (h1 : 1 ≤ c - ρ) (h2 : c + ρ ≤ (R : ℤ) - 1)
    (h3 : ρ ≤ (R : ℤ) - 1) {X Y : ℤ} (hX : |X| ≤ ρ) (hY : |Y - c| ≤ ρ) :
    ∃ u : ConeChart R, flatCoord u = (X, Y) := by
  have hX' := abs_le.1 hX
  have hY' := abs_le.1 hY
  by_cases hx : 1 ≤ X
  · refine ⟨(false, ⟨(X - 1).toNat, by omega⟩, ⟨Y.toNat, by omega⟩), ?_⟩
    simp only [flatCoord, Bool.false_eq_true, ↓reduceIte, Prod.mk.injEq]
    constructor <;> omega
  · refine ⟨(true, ⟨(Y - 1).toNat, by omega⟩, ⟨(-X).toNat, by omega⟩), ?_⟩
    simp only [flatCoord, ↓reduceIte, Prod.mk.injEq]
    constructor <;> omega

/-- A chart point high enough has all its neighbours in the chart. -/
theorem coneAdj_chart_of_high [Fact (2 < n)] (i : ZMod n) {u : ConeChart R}
    (hu : 2 ≤ (flatCoord u).2) {s : ConeSite n R} (h : coneAdj (coneChartSite i u) s) :
    ∃ v : ConeChart R, coneChartSite i v = s ∧ flatAdj u v := by
  have key : ∀ v : ConeChart R, coneChartSite i v = s →
      ∃ v : ConeChart R, coneChartSite i v = s ∧ flatAdj u v := fun v hv =>
    ⟨v, hv, (coneAdj_iff_flatAdj i u v).1 (hv ▸ h)⟩
  obtain ⟨f, a, b⟩ := u
  obtain ⟨q, a', b'⟩ := s
  cases f
  · simp only [flatCoord, Bool.false_eq_true, ↓reduceIte] at hu
    have h' := h
    simp only [coneAdj, coneStep, coneChartSite, Bool.false_eq_true, ↓reduceIte] at h'
    rcases h' with (⟨hq, -⟩ | ⟨hq, -, -, -⟩) | (⟨hq, -⟩ | ⟨hq, -, hb, -⟩)
    · exact key (false, a', b') (by simp [coneChartSite, hq])
    · exact key (true, a', b') (by simp [coneChartSite, hq])
    · exact key (false, a', b') (by simp [coneChartSite, hq])
    · omega
  · simp only [flatCoord, ↓reduceIte] at hu
    have h' := h
    simp only [coneAdj, coneStep, coneChartSite, ↓reduceIte] at h'
    rcases h' with (⟨hq, -⟩ | ⟨hq, ha, -, -⟩) | (⟨hq, -⟩ | ⟨hq, -, -, -⟩)
    · exact key (true, a', b') (by simp [coneChartSite, hq])
    · omega
    · exact key (true, a', b') (by simp [coneChartSite, hq])
    · exact key (false, a', b') (by simp [coneChartSite, add_right_cancel hq])

/-! ### The disclinated lattice's side: two cuts and what they remove -/

/-- The first cut: chart points within `ρ` of the height `c`. -/
def coneCutY (i : ZMod n) (ρ c : ℤ) (p : (ConeSite n R × ZMod L) × S) : Prop :=
  ∃ u : ConeChart R, coneChartSite i u = p.1.1 ∧ |(flatCoord u).2 - c| ≤ ρ

/-- The second cut: chart points within `ρ` of the line `x = 0`. -/
def coneCutX (i : ZMod n) (ρ : ℤ) (p : (ConeSite n R × ZMod L) × S) : Prop :=
  ∃ u : ConeChart R, coneChartSite i u = p.1.1 ∧ |(flatCoord u).1| ≤ ρ

/-- The sites far in height: outside the chart, or more than `ρ − 1` from the height `c`. -/
def coneFarY (i : ZMod n) (ρ c : ℤ) : Set (ConeSite n R × ZMod L) :=
  {s | ∀ u : ConeChart R, coneChartSite i u = s.1 → ρ - 1 < |(flatCoord u).2 - c|}

/-- The sites far in width. -/
def coneFarX (i : ZMod n) (ρ : ℤ) : Set (ConeSite n R × ZMod L) :=
  {s | ∀ u : ConeChart R, coneChartSite i u = s.1 → ρ - 1 < |(flatCoord u).1|}

section ConeSide

variable [NeZero n] [Fact (2 < n)] [NeZero L] {α : Fin 3 → Matrix S S ℂ} {β : Matrix S S ℂ}

omit [NeZero n] [NeZero L] [Fintype S] [DecidableEq S] in
theorem boxConeSite_injective (i : ZMod n) (ρ c : ℤ) :
    Function.Injective (boxConeSite (n := n) (R := R) (L := L) (ρ := ρ) (c := c) i) := by
  intro u v h
  simp only [boxConeSite, Prod.mk.injEq] at h
  exact Subtype.ext (Prod.ext (coneChartSite_injective i h.1) h.2)

/-- The projection on the box's sites is the two cuts together. -/
theorem cone_proj_eq (h : IsCliffordFamily α β) (i : ZMod n) (ρ c : ℤ) :
    twEmbed (boxConeSite (n := n) (R := R) (L := L) (ρ := ρ) (c := c) i) (boxTwist α)
        * (twEmbed (boxConeSite i) (boxTwist α))ᴴ
      = cutP (coneCutY (S := S) i ρ c) * cutP (coneCutX i ρ) := by
  rw [twEmbed_mul_conjTranspose (T := boxTwist α) (boxConeSite_injective i ρ c)
    (fun b => (chartTwist_unitary h b.1.1).2), cutP_mul_cutP]
  refine cutP_congr fun p => ⟨?_, ?_⟩
  · rintro ⟨b, hb⟩
    have h1 : coneChartSite i b.1.1 = p.1.1 := congrArg Prod.fst hb
    exact ⟨⟨b.1.1, h1, b.2.2⟩, ⟨b.1.1, h1, b.2.1⟩⟩
  · rintro ⟨⟨u, hu, hy⟩, ⟨u', hu', hx⟩⟩
    have e : u' = u := coneChartSite_injective i (hu'.trans hu.symm)
    rw [e] at hx
    exact ⟨⟨(u, p.1.2), ⟨hx, hy⟩⟩, Prod.ext hu rfl⟩

omit [NeZero n] [NeZero L] [Fintype S] [DecidableEq S] in
/-- A site with a neighbour outside the first cut is far in height. -/
theorem coneFarY_of_adj {i : ZMod n} {ρ c : ℤ} (hc : 1 ≤ c - ρ)
    {p q : (ConeSite n R × ZMod L) × S} (hadj : p.1.1 = q.1.1 ∨ coneAdj p.1.1 q.1.1)
    (hq : ¬ coneCutY i ρ c q) : p.1 ∈ coneFarY i ρ c := by
  intro u hu
  by_contra hle
  have hle' := abs_le.1 (not_lt.1 hle)
  apply hq
  rcases hadj with he | ha
  · exact ⟨u, hu.trans he, abs_le.2 ⟨by omega, by omega⟩⟩
  · rw [← hu] at ha
    obtain ⟨v, hv, hf⟩ := coneAdj_chart_of_high i (by omega) ha
    refine ⟨v, hv, ?_⟩
    unfold flatAdj at hf
    exact abs_le.2 ⟨by omega, by omega⟩

omit [NeZero n] [NeZero L] [Fintype S] [DecidableEq S] in
/-- Inside the first cut, a site with a neighbour outside the second cut is far in width. -/
theorem coneFarX_of_adj {i : ZMod n} {ρ c : ℤ} {p q : (ConeSite n R × ZMod L) × S}
    (hadj : p.1.1 = q.1.1 ∨ coneAdj p.1.1 q.1.1) (hqY : coneCutY i ρ c q)
    (hq : ¬ coneCutX i ρ q) : p.1 ∈ coneFarX i ρ := by
  intro u hu
  by_contra hle
  have hle' := abs_le.1 (not_lt.1 hle)
  apply hq
  rcases hadj with he | ha
  · exact ⟨u, hu.trans he, abs_le.2 ⟨by omega, by omega⟩⟩
  · obtain ⟨v, hv, -⟩ := hqY
    rw [← hu, ← hv] at ha
    have hf := (coneAdj_iff_flatAdj i u v).1 ha
    refine ⟨v, hv, ?_⟩
    unfold flatAdj at hf
    exact abs_le.2 ⟨by omega, by omega⟩

end ConeSide

/-! ### Weights -/

/-- **The region's weight along an axis**: minus the torus's distance of the box's site from
the box's centre along that axis. -/
def boxWeight (k : Fin 3) {ρ c : ℤ} (u : BoxSite R L ρ c) : ℝ :=
  -ringDist0 L (boxTorusSite u k)

section Weights

variable [NeZero L]

theorem boxWeight_zero {ρ c : ℤ} (hL : 2 * ρ ≤ L) (u : BoxSite R L ρ c) :
    boxWeight 0 u = -((|(flatCoord u.1.1).1| : ℤ) : ℝ) := by
  have h := u.2.1
  have e : boxTorusSite u 0 = (((flatCoord u.1.1).1 : ℤ) : ZMod L) := by
    simp [boxTorusSite, torusOf]
  rw [boxWeight, e, ringDist0_intCast (by omega)]

theorem boxWeight_one {ρ c : ℤ} (hL : 2 * ρ ≤ L) (u : BoxSite R L ρ c) :
    boxWeight 1 u = -((|(flatCoord u.1.1).2 - c| : ℤ) : ℝ) := by
  have h := u.2.2
  have e : boxTorusSite u 1 = ((((flatCoord u.1.1).2 - c : ℤ)) : ZMod L) := by
    simp [boxTorusSite, torusOf]
  rw [boxWeight, e, ringDist0_intCast (by omega)]

end Weights

open scoped Classical in
/-- The disclinated lattice's weight in height: minus the chart's distance from the height
`c` on the chart's sites, `−ρ` elsewhere. -/
def coneWeightY (i : ZMod n) (ρ c : ℤ) (s : ConeSite n R × ZMod L) : ℝ :=
  if h : ∃ u : ConeChart R, coneChartSite i u = s.1 then
    -((|(flatCoord h.choose).2 - c| : ℤ) : ℝ)
  else -(ρ : ℝ)

open scoped Classical in
/-- The disclinated lattice's weight in width. -/
def coneWeightX (i : ZMod n) (ρ : ℤ) (s : ConeSite n R × ZMod L) : ℝ :=
  if h : ∃ u : ConeChart R, coneChartSite i u = s.1 then
    -((|(flatCoord h.choose).1| : ℤ) : ℝ)
  else -(ρ : ℝ)

section ConeWeights

variable [Fact (2 < n)]

theorem coneWeightY_chart (i : ZMod n) (ρ c : ℤ) (u : ConeChart R) (z : ZMod L) :
    coneWeightY i ρ c (coneChartSite i u, z) = -((|(flatCoord u).2 - c| : ℤ) : ℝ) := by
  have hex : ∃ v : ConeChart R, coneChartSite i v = (coneChartSite i u, z).1 := ⟨u, rfl⟩
  have e : hex.choose = u := coneChartSite_injective i hex.choose_spec
  simp only [coneWeightY, hex, ↓reduceDIte, e]

theorem coneWeightX_chart (i : ZMod n) (ρ : ℤ) (u : ConeChart R) (z : ZMod L) :
    coneWeightX i ρ (coneChartSite i u, z) = -((|(flatCoord u).1| : ℤ) : ℝ) := by
  have hex : ∃ v : ConeChart R, coneChartSite i v = (coneChartSite i u, z).1 := ⟨u, rfl⟩
  have e : hex.choose = u := coneChartSite_injective i hex.choose_spec
  simp only [coneWeightX, hex, ↓reduceDIte, e]

omit [Fact (2 < n)] in
theorem coneWeightY_le_of_far {i : ZMod n} {ρ c : ℤ} {s : ConeSite n R × ZMod L}
    (hs : s ∈ coneFarY i ρ c) : coneWeightY i ρ c s ≤ -((ρ : ℝ) - 1) := by
  unfold coneWeightY
  split_ifs with h
  · have := hs h.choose h.choose_spec
    have h' : (ρ : ℝ) - 1 < ((|(flatCoord h.choose).2 - c| : ℤ) : ℝ) := by
      exact_mod_cast this
    linarith
  · linarith

omit [Fact (2 < n)] in
theorem coneWeightX_le_of_far {i : ZMod n} {ρ : ℤ} {s : ConeSite n R × ZMod L}
    (hs : s ∈ coneFarX i ρ) : coneWeightX i ρ s ≤ -((ρ : ℝ) - 1) := by
  unfold coneWeightX
  split_ifs with h
  · have := hs h.choose h.choose_spec
    have h' : (ρ : ℝ) - 1 < ((|(flatCoord h.choose).1| : ℤ) : ℝ) := by
      exact_mod_cast this
    linarith
  · linarith

end ConeWeights

/-! ### The torus's side -/

section TorusSide

variable [NeZero L]

omit [Fintype S] [DecidableEq S] [NeZero L] in
theorem boxTorusSite_injective {ρ c : ℤ} (hL : 2 * ρ + 1 < L) :
    Function.Injective (boxTorusSite (R := R) (L := L) (ρ := ρ) (c := c)) := by
  intro u v h
  have hu1 := abs_le.1 u.2.1
  have hu2 := abs_le.1 u.2.2
  have hv1 := abs_le.1 v.2.1
  have hv2 := abs_le.1 v.2.2
  have e := (torusOf_eq_iff (L := L) (c := flatCoord v.1.1 - (0, c))
    (c' := flatCoord u.1.1 - (0, c)) v.1.2 u.1.2
    (by simp only [Prod.fst_sub]; rw [abs_lt]; constructor <;> omega)
    (by simp only [Prod.snd_sub]; rw [abs_lt]; constructor <;> omega)).1 h
  simp only [Prod.fst_sub, Prod.snd_sub] at e
  have hf : flatCoord u.1.1 = flatCoord v.1.1 := Prod.ext (by omega) (by omega)
  exact Subtype.ext (Prod.ext (flatCoord_injective hf) e.2)

/-- The projection on the box's sites in the torus is the two slabs together. -/
theorem torus_proj_eq {ρ c : ℤ} (hL : 2 * ρ + 1 < L) (h1 : 1 ≤ c - ρ)
    (h2 : c + ρ ≤ (R : ℤ) - 1) (h3 : ρ ≤ (R : ℤ) - 1) :
    twEmbed (boxTorusSite (R := R) (L := L) (ρ := ρ) (c := c)) (fun _ => (1 : Matrix S S ℂ))
        * (twEmbed boxTorusSite (fun _ => (1 : Matrix S S ℂ)))ᴴ
      = cutP (slabC L S (ρ : ℝ) 0) * cutP (slabC L S (ρ : ℝ) 1) := by
  rw [twEmbed_mul_conjTranspose (T := fun _ => (1 : Matrix S S ℂ)) (boxTorusSite_injective hL)
    (fun _ => by simp), cutP_mul_cutP]
  refine cutP_congr fun p => ⟨?_, ?_⟩
  · rintro ⟨b, hb⟩
    have e0 := boxWeight_zero (L := L) (by omega) b
    have e1 := boxWeight_one (L := L) (by omega) b
    simp only [boxWeight, neg_inj] at e0 e1
    refine ⟨?_, ?_⟩
    · show ringDist0 L (p.1 0) ≤ ρ
      rw [← hb, e0]
      exact_mod_cast b.2.1
    · show ringDist0 L (p.1 1) ≤ ρ
      rw [← hb, e1]
      exact_mod_cast b.2.2
  · rintro ⟨hp0, hp1⟩
    obtain ⟨d0, hd0, ha0⟩ := exists_int_ringDist0 (p.1 0)
    obtain ⟨d1, hd1, ha1⟩ := exists_int_ringDist0 (p.1 1)
    have hx : |d0| ≤ ρ := by
      have : ((|d0| : ℤ) : ℝ) ≤ (ρ : ℝ) := by rw [ha0]; exact hp0
      exact_mod_cast this
    have hy : |d1 + c - c| ≤ ρ := by
      have : ((|d1| : ℤ) : ℝ) ≤ (ρ : ℝ) := by rw [ha1]; exact hp1
      rw [add_sub_cancel_right]
      exact_mod_cast this
    obtain ⟨u, hu⟩ := chart_point_exists (R := R) h1 h2 h3 hx hy
    refine ⟨⟨(u, p.1 2), by rw [inBox, hu]; exact ⟨hx, hy⟩⟩, ?_⟩
    ext k
    fin_cases k
    · simp [boxTorusSite, torusOf, hu, hd0]
    · simp [boxTorusSite, torusOf, hu, hd1]
    · simp [boxTorusSite, torusOf]

end TorusSide

/-! ### Supports and norms of what two cuts remove -/

section CutGeneral

variable {m V : Type*} [Fintype m] [DecidableEq m]

/-- What the second cut removes inside the first lies where the second cut passes. -/
theorem siteSuppG_cut_sub_cut {σ : m → V} {Y : Set V} {H : Matrix m m ℂ} {c0 c1 : m → Prop}
    (hs : ∀ p q, H p q ≠ 0 → c0 p → c0 q → (¬ c1 p ∨ ¬ c1 q) → σ p ∈ Y ∧ σ q ∈ Y) :
    SiteSuppG σ Y (cutP c0 * (H - cutP c1 * H * cutP c1) * cutP c0) := by
  classical
  intro p q hne
  rw [mul_cutP_apply, cutP_mul_apply, Matrix.sub_apply, mul_cutP_apply, cutP_mul_apply] at hne
  by_cases hq0 : c0 q
  · by_cases hp0 : c0 p
    · simp only [hq0, hp0, ↓reduceIte] at hne
      by_cases hq1 : c1 q
      · by_cases hp1 : c1 p
        · simp [hq1, hp1] at hne
        · simp only [hq1, hp1, ↓reduceIte, sub_zero] at hne
          exact hs p q hne hp0 hq0 (Or.inl hp1)
      · simp only [hq1, ↓reduceIte, sub_zero] at hne
        exact hs p q hne hp0 hq0 (Or.inr hq1)
    · simp [hq0, hp0] at hne
  · simp [hq0] at hne

theorem norm_sub_cut_le (H : Matrix m m ℂ) (c : m → Prop) :
    ‖H - cutP c * H * cutP c‖ ≤ 2 * ‖H‖ := by
  have hP := norm_cutP_le_one c
  have : ‖cutP c * H * cutP c‖ ≤ 1 * ‖H‖ * 1 :=
    (Matrix.l2_opNorm_mul _ _).trans (mul_le_mul
      ((Matrix.l2_opNorm_mul _ _).trans (mul_le_mul_of_nonneg_right hP (norm_nonneg _)))
      hP (norm_nonneg _) (by positivity))
  exact (norm_sub_le _ _).trans (by linarith)

theorem norm_cut_conj_le (A : Matrix m m ℂ) (c : m → Prop) :
    ‖cutP c * A * cutP c‖ ≤ ‖A‖ := by
  have hP := norm_cutP_le_one c
  have : ‖cutP c * A * cutP c‖ ≤ 1 * ‖A‖ * 1 :=
    (Matrix.l2_opNorm_mul _ _).trans (mul_le_mul
      ((Matrix.l2_opNorm_mul _ _).trans (mul_le_mul_of_nonneg_right hP (norm_nonneg _)))
      hP (norm_nonneg _) (by positivity))
  linarith

end CutGeneral

/-! ### The box's weighted bound, and the comparison -/

section Final

variable [NeZero L] [Nonempty S] {α : Fin 3 → Matrix S S ℂ} {β : Matrix S S ℂ}

omit [NeZero L] in
theorem boxSite_nonempty {ρ c : ℤ} (hρ : 0 ≤ ρ) (h1 : 1 ≤ c - ρ) (h2 : c + ρ ≤ (R : ℤ) - 1)
    (h3 : ρ ≤ (R : ℤ) - 1) : Nonempty (BoxSite R L ρ c) := by
  obtain ⟨u, hu⟩ := chart_point_exists (R := R) (ρ := ρ) (c := c) h1 h2 h3
    (X := 0) (Y := c) (by simpa using hρ) (by simpa using hρ)
  exact ⟨⟨(u, 0), by rw [inBox, hu]; simpa using hρ⟩⟩

/-- ★★★ **The box's model has the torus's weighted bound**, along either axis of the
plane. -/
theorem box_weighted_bound (h : IsCliffordFamily α β) (J μ : ℝ) (k : Fin 3) {ρ c : ℤ}
    (hρ : 0 ≤ ρ) (hL : 2 * ρ + 1 < L) (h1 : 1 ≤ c - ρ) (h2 : c + ρ ≤ (R : ℤ) - 1)
    (h3 : ρ ≤ (R : ℤ) - 1) {lam : ℝ} (hlam : 0 ≤ lam) {u : ℝ} (hu : 0 ≤ u) :
    ‖expW (Prod.fst : BoxSite R L ρ c × S → BoxSite R L ρ c) (boxWeight k) lam
        * exp (u • ((-Complex.I) • boxKernel α β J μ R L ρ c))
        * expW (Prod.fst : BoxSite R L ρ c × S → BoxSite R L ρ c) (boxWeight k) (-lam)‖
      ≤ Real.exp (2 * |J| * Real.sinh lam * u) := by
  have := boxSite_nonempty (R := R) (L := L) hρ h1 h2 h3
  have hinj := boxTorusSite_injective (R := R) (L := L) (ρ := ρ) (c := c) hL
  have hJ := twEmbed_isometry (T := fun _ => (1 : Matrix S S ℂ)) hinj (fun _ => by simp)
  have hint : ∀ c' : ℝ,
      expW (Prod.fst : (Fin 3 → ZMod L) × S → Fin 3 → ZMod L)
          (fun x => -ringDist0 L (x k)) c'
        * twEmbed (boxTorusSite (R := R) (L := L) (ρ := ρ) (c := c)) (fun _ => (1 : Matrix S S ℂ))
      = twEmbed boxTorusSite (fun _ => (1 : Matrix S S ℂ))
        * expW (Prod.fst : BoxSite R L ρ c × S → BoxSite R L ρ c) (boxWeight k) c' :=
    fun c' => expW_mul_twEmbed _ (fun _ _ _ => rfl) c'
  refine (norm_weighted_exp_of_embed_le hJ hint _ lam u).trans ?_
  have hK := torus_block (R := R) (L := L) α β J μ (ρ := ρ) (c := c) hL
  have e : twEmbed (boxTorusSite (R := R) (L := L) (ρ := ρ) (c := c))
        (fun _ => (1 : Matrix S S ℂ)) * ((-Complex.I) • boxKernel α β J μ R L ρ c)
        * (twEmbed boxTorusSite (fun _ => (1 : Matrix S S ℂ)))ᴴ
      = (-Complex.I) • (cutP (fun p : (Fin 3 → ZMod L) × S => p.1 ∈ Set.range
          (boxTorusSite (R := R) (L := L) (ρ := ρ) (c := c)))
        * latticeDiracHam (L := L) α β J μ
        * cutP (fun p : (Fin 3 → ZMod L) × S => p.1 ∈ Set.range
          (boxTorusSite (R := R) (L := L) (ρ := ρ) (c := c)))) := by
    rw [← hK, Matrix.mul_smul, Matrix.smul_mul,
      ← twEmbed_mul_conjTranspose (T := fun _ => (1 : Matrix S S ℂ)) hinj (fun _ => by simp)]
    simp only [Matrix.mul_assoc]
  rw [e]
  have hw : AxisLip (fun x : Fin 3 → ZMod L => -ringDist0 L (x k))
      (fun i => if i = k then 1 else 0) := fun i x => by
    rw [neg_sub_neg, abs_sub_comm]
    exact axisLip_axis (L := L) k i x
  have es : ∑ i : Fin 3, Real.sinh (lam * (if i = k then (1 : ℝ) else 0)) = Real.sinh lam := by
    rw [Finset.sum_eq_single k]
    · simp
    · intro i _ hi
      simp [hi]
    · simp
  have hb := norm_torus_weighted_symm_le h J μ hw hlam
  rw [es] at hb
  exact norm_weighted_cut_exp_le _ _ _ _ hb hu

set_option maxHeartbeats 1600000 in
/-- ★★★ **A box in a chart of the disclinated lattice against the same box in the torus.**
For an observable `D` of the box on sites within `r_X` of the box's centre: evolved by the
family's carrier on the disclinated lattice and seen through the chart (spinor turned on
the second quadrant), and evolved by the family's carrier on the torus, it differs by at
most `8 ‖D‖ (‖H_cone‖ + ‖H_torus‖) e^{−λ (ρ − 1 − r_X) + 2|J| sinh(λ) t} t`. -/
theorem chart_box_transfer [NeZero n] [Fact (2 < n)] (h : IsCliffordFamily α β) (J μ : ℝ)
    (i : ZMod n) {ρ c rX : ℤ} (hρ : 0 ≤ ρ) (hL : 2 * ρ + 1 < L) (h1 : 1 ≤ c - ρ)
    (h2 : c + ρ ≤ (R : ℤ) - 1) (h3 : ρ ≤ (R : ℤ) - 1) {Xr : Set (BoxSite R L ρ c)}
    {D : Matrix (BoxSite R L ρ c × S) (BoxSite R L ρ c × S) ℂ}
    (hD : SiteSuppG (Prod.fst : BoxSite R L ρ c × S → BoxSite R L ρ c) Xr D)
    (hXr : ∀ u ∈ Xr, |(flatCoord u.1.1).1| ≤ rX ∧ |(flatCoord u.1.1).2 - c| ≤ rX)
    {lam : ℝ} (hlam : 0 ≤ lam) {t : ℝ} (ht : 0 ≤ t) :
    ‖(twEmbed (boxConeSite (n := n) (R := R) (L := L) (ρ := ρ) (c := c) i) (boxTwist α))ᴴ
          * heisenbergFlow ((-Complex.I) • coneDiracMat n R α β J μ L) t
            (twEmbed (boxConeSite (n := n) (R := R) (L := L) (ρ := ρ) (c := c) i) (boxTwist α) *
              D * (twEmbed (boxConeSite (n := n) (R := R) (L := L) (ρ := ρ) (c := c) i)
              (boxTwist α))ᴴ)
          * twEmbed (boxConeSite (n := n) (R := R) (L := L) (ρ := ρ) (c := c) i) (boxTwist α)
        - (twEmbed (boxTorusSite (R := R) (L := L) (ρ := ρ) (c := c)) (fun _ => (1 : Matrix S S
          ℂ)))ᴴ
          * heisenbergFlow ((-Complex.I) • latticeDiracHam (L := L) α β J μ) t
            (twEmbed (boxTorusSite (R := R) (L := L) (ρ := ρ) (c := c)) (fun _ => (1 : Matrix S
              S ℂ)) * D
              * (twEmbed (boxTorusSite (R := R) (L := L) (ρ := ρ) (c := c)) (fun _ => (1 :
                Matrix S S ℂ)))ᴴ)
          * twEmbed (boxTorusSite (R := R) (L := L) (ρ := ρ) (c := c)) (fun _ => (1 : Matrix S S
            ℂ))‖
      ≤ 8 * ‖D‖ * (‖coneDiracMat n R α β J μ L‖ + ‖latticeDiracHam (L := L) α β J μ‖)
        * Real.exp (-lam * ((ρ : ℝ) - 1 - rX) + 2 * |J| * Real.sinh lam * t) * t := by
  classical
  have hne := boxSite_nonempty (R := R) (L := L) hρ h1 h2 h3
  have hR : NeZero R := ⟨by omega⟩
  set HC := coneDiracMat n R α β J μ L with hHC
  set HT := latticeDiracHam (L := L) α β J μ with hHT
  set JC := twEmbed (boxConeSite (n := n) (R := R) (L := L) (ρ := ρ) (c := c) i) (boxTwist α)
    with hJC
  set JT := twEmbed (boxTorusSite (R := R) (L := L) (ρ := ρ) (c := c))
    (fun _ => (1 : Matrix S S ℂ)) with hJT
  have hKC : JCᴴ * HC * JC = boxKernel α β J μ R L ρ c := cone_block h J μ i ρ c
  have hKT : JTᴴ * HT * JT = boxKernel α β J μ R L ρ c := torus_block α β J μ hL
  have hJCiso : JCᴴ * JC = 1 :=
    twEmbed_isometry (T := boxTwist α) (boxConeSite_injective i ρ c)
      (fun b => (chartTwist_unitary h b.1.1).1)
  have hJTiso : JTᴴ * JT = 1 :=
    twEmbed_isometry (T := fun _ => (1 : Matrix S S ℂ)) (boxTorusSite_injective hL)
      (fun _ => by simp)
  have hHCh : HCᴴ = HC := (coneDiracMat_isHermitian h J μ L).eq
  have hHTh : HTᴴ = HT := (latticeDiracHam_isHermitian h J μ).eq
  have hSC : ((-Complex.I) • HC)ᴴ = -((-Complex.I) • HC) := by
    rw [Matrix.conjTranspose_smul, hHCh]
    simp
  have hST : ((-Complex.I) • HT)ᴴ = -((-Complex.I) • HT) := by
    rw [Matrix.conjTranspose_smul, hHTh]
    simp
  have hBr : ((-Complex.I) • boxKernel α β J μ R L ρ c)ᴴ
      = -((-Complex.I) • boxKernel α β J μ R L ρ c) := by
    rw [← hKT, Matrix.conjTranspose_smul, Matrix.conjTranspose_mul, Matrix.conjTranspose_mul,
      Matrix.conjTranspose_conjTranspose, hHTh, ← Matrix.mul_assoc]
    simp
  -- the two systems' pieces
  have pC := two_cut_pieces HC (cone_proj_eq (R := R) (L := L) h i ρ c)
  rw [hKC] at pC
  have pT := two_cut_pieces HT (torus_proj_eq (R := R) (L := L) (S := S) hL h1 h2 h3)
  rw [hKT] at pT
  have sm : ∀ {m' V' : Type _} {σ' : m' → V'} {Y : Set V'} {A : Matrix m' m' ℂ},
      SiteSuppG σ' Y A → SiteSuppG σ' Y ((-Complex.I) • A) :=
    fun hA p q hne' => hA p q fun h0 => hne' (by rw [Matrix.smul_apply, h0, smul_zero])
  have hnI : ∀ {m' : Type _} [Fintype m'] [DecidableEq m'] (A : Matrix m' m' ℂ),
      ‖(-Complex.I) • A‖ = ‖A‖ := fun A => by
    rw [norm_smul, norm_neg, Complex.norm_I, one_mul]
  -- supports on the disclinated lattice
  have hopC := hopsG_coneDiracMat (n := n) (R := R) h J μ L
  have sC0 : SiteSuppG (Prod.fst : (ConeSite n R × ZMod L) × S → ConeSite n R × ZMod L)
      (coneFarY i ρ c) (HC - cutP (coneCutY i ρ c) * HC * cutP (coneCutY i ρ c)) :=
    siteSuppG_sub_cut fun p q hpq hc => by
      have hadj := hopC p q hpq
      rcases hc with hp | hq
      · exact ⟨coneFarY_of_adj h1 (Or.inl rfl) hp,
          coneFarY_of_adj h1 (hadj.imp Eq.symm coneAdj_symm) hp⟩
      · exact ⟨coneFarY_of_adj h1 hadj hq, coneFarY_of_adj h1 (Or.inl rfl) hq⟩
  have sC1 : SiteSuppG (Prod.fst : (ConeSite n R × ZMod L) × S → ConeSite n R × ZMod L)
      (coneFarX i ρ) (cutP (coneCutY i ρ c)
        * (HC - cutP (coneCutX i ρ) * HC * cutP (coneCutX i ρ)) * cutP (coneCutY i ρ c)) :=
    siteSuppG_cut_sub_cut fun p q hpq hp0 hq0 hc => by
      have hadj := hopC p q hpq
      rcases hc with hp | hq
      · exact ⟨coneFarX_of_adj (Or.inl rfl) hp0 hp,
          coneFarX_of_adj (hadj.imp Eq.symm coneAdj_symm) hp0 hp⟩
      · exact ⟨coneFarX_of_adj hadj hq0 hq, coneFarX_of_adj (Or.inl rfl) hq0 hq⟩
  -- supports on the torus
  have hstepT : ∀ (k : Fin 3) (p q : (Fin 3 → ZMod L) × S), HT p q ≠ 0 →
      (¬ slabC L S (ρ : ℝ) k p ∨ ¬ slabC L S (ρ : ℝ) k q) →
      p.1 ∈ {x : Fin 3 → ZMod L | (ρ : ℝ) - 1 < ringDist0 L (x k)}
        ∧ q.1 ∈ {x : Fin 3 → ZMod L | (ρ : ℝ) - 1 < ringDist0 L (x k)} := by
    intro k p q hpq hc
    have hs := abs_le.1 (latticeDiracHam_step J μ k hpq)
    simp only [slabC, not_le] at hc
    change (ρ : ℝ) - 1 < ringDist0 L (p.1 k) ∧ (ρ : ℝ) - 1 < ringDist0 L (q.1 k)
    rcases hc with hc | hc <;> constructor <;> linarith [hs.1, hs.2]
  have sT0 : SiteSuppG (Prod.fst : (Fin 3 → ZMod L) × S → Fin 3 → ZMod L)
      {x : Fin 3 → ZMod L | (ρ : ℝ) - 1 < ringDist0 L (x 0)}
      (HT - cutP (slabC L S (ρ : ℝ) 0) * HT * cutP (slabC L S (ρ : ℝ) 0)) :=
    siteSuppG_sub_cut (hstepT 0)
  have sT1 : SiteSuppG (Prod.fst : (Fin 3 → ZMod L) × S → Fin 3 → ZMod L)
      {x : Fin 3 → ZMod L | (ρ : ℝ) - 1 < ringDist0 L (x 1)}
      (cutP (slabC L S (ρ : ℝ) 0)
        * (HT - cutP (slabC L S (ρ : ℝ) 1) * HT * cutP (slabC L S (ρ : ℝ) 1))
        * cutP (slabC L S (ρ : ℝ) 0)) :=
    siteSuppG_cut_sub_cut fun p q hpq _ _ hc => hstepT 1 p q hpq hc
  -- the region's weights on the observable's sites
  have hL' : 2 * ρ ≤ L := by omega
  have hX0 : ∀ u : BoxSite R L ρ c × S, u.1 ∈ Xr → -(rX : ℝ) ≤ boxWeight 0 u.1 := by
    intro u hu
    rw [boxWeight_zero hL']
    have : ((|(flatCoord u.1.1.1).1| : ℤ) : ℝ) ≤ (rX : ℝ) := by exact_mod_cast (hXr u.1 hu).1
    linarith
  have hX1 : ∀ u : BoxSite R L ρ c × S, u.1 ∈ Xr → -(rX : ℝ) ≤ boxWeight 1 u.1 := by
    intro u hu
    rw [boxWeight_one hL']
    have : ((|(flatCoord u.1.1.1).2 - c| : ℤ) : ℝ) ≤ (rX : ℝ) := by
      exact_mod_cast (hXr u.1 hu).2
    linarith
  have key := norm_compress_two_systems_weighted_le (κ := Fin 2) (κ' := Fin 2) hJCiso hJTiso
    hSC hST hBr hD
    -- the disclinated lattice
    ![(-Complex.I) • (HC - cutP (coneCutY i ρ c) * HC * cutP (coneCutY i ρ c)),
      (-Complex.I) • (cutP (coneCutY i ρ c)
        * (HC - cutP (coneCutX i ρ) * HC * cutP (coneCutX i ρ)) * cutP (coneCutY i ρ c))]
    (by rw [Fin.sum_univ_two]; exact pC)
    ![coneFarY i ρ c, coneFarX i ρ]
    (Fin.forall_fin_two.2 ⟨sm sC0, sm sC1⟩)
    ![coneWeightY i ρ c, coneWeightX i ρ] ![boxWeight 1, boxWeight 0]
    (Fin.forall_fin_two.2
      ⟨fun c' => expW_mul_twEmbed (boxTwist α) (fun b _ _ => by
          show coneWeightY i ρ c (coneChartSite i b.1.1, b.1.2) = boxWeight 1 b
          rw [coneWeightY_chart, boxWeight_one hL']) c',
        fun c' => expW_mul_twEmbed (boxTwist α) (fun b _ _ => by
          show coneWeightX i ρ (coneChartSite i b.1.1, b.1.2) = boxWeight 0 b
          rw [coneWeightX_chart, boxWeight_zero hL']) c'⟩)
    (fun _ => lam) (fun _ => -(rX : ℝ)) (fun _ => -((ρ : ℝ) - 1))
    (fun _ => 2 * |J| * Real.sinh lam) (fun _ => hlam)
    (fun _ => mul_nonneg (by positivity) (Real.sinh_nonneg_iff.2 hlam))
    (Fin.forall_fin_two.2 ⟨fun u hu => hX1 u hu, fun u hu => hX0 u hu⟩)
    (Fin.forall_fin_two.2
      ⟨fun p hp => coneWeightY_le_of_far hp, fun p hp => coneWeightX_le_of_far hp⟩)
    -- the torus
    ![(-Complex.I) • (HT - cutP (slabC L S (ρ : ℝ) 0) * HT * cutP (slabC L S (ρ : ℝ) 0)),
      (-Complex.I) • (cutP (slabC L S (ρ : ℝ) 0)
        * (HT - cutP (slabC L S (ρ : ℝ) 1) * HT * cutP (slabC L S (ρ : ℝ) 1))
        * cutP (slabC L S (ρ : ℝ) 0))]
    (by rw [Fin.sum_univ_two]; exact pT)
    ![{x : Fin 3 → ZMod L | (ρ : ℝ) - 1 < ringDist0 L (x 0)},
      {x : Fin 3 → ZMod L | (ρ : ℝ) - 1 < ringDist0 L (x 1)}]
    (Fin.forall_fin_two.2 ⟨sm sT0, sm sT1⟩)
    ![fun x : Fin 3 → ZMod L => -ringDist0 L (x 0), fun x : Fin 3 → ZMod L => -ringDist0 L (x 1)]
    ![boxWeight 0, boxWeight 1]
    (Fin.forall_fin_two.2
      ⟨fun c' => expW_mul_twEmbed _ (fun _ _ _ => rfl) c',
        fun c' => expW_mul_twEmbed _ (fun _ _ _ => rfl) c'⟩)
    (fun _ => lam) (fun _ => -(rX : ℝ)) (fun _ => -((ρ : ℝ) - 1))
    (fun _ => 2 * |J| * Real.sinh lam) (fun _ => hlam)
    (fun _ => mul_nonneg (by positivity) (Real.sinh_nonneg_iff.2 hlam))
    (Fin.forall_fin_two.2 ⟨fun u hu => hX0 u hu, fun u hu => hX1 u hu⟩)
    (Fin.forall_fin_two.2
      ⟨fun p hp => by
          have : (ρ : ℝ) - 1 < ringDist0 L (p.1 0) := hp
          show -ringDist0 L (p.1 0) ≤ -((ρ : ℝ) - 1)
          linarith,
        fun p hp => by
          have : (ρ : ℝ) - 1 < ringDist0 L (p.1 1) := hp
          show -ringDist0 L (p.1 1) ≤ -((ρ : ℝ) - 1)
          linarith⟩)
    ht
    (Fin.forall_fin_two.2
      ⟨fun u hu _ => box_weighted_bound h J μ 1 hρ hL h1 h2 h3 hlam hu,
        fun u hu _ => box_weighted_bound h J μ 0 hρ hL h1 h2 h3 hlam hu⟩)
    (Fin.forall_fin_two.2
      ⟨fun u hu _ => box_weighted_bound h J μ 0 hρ hL h1 h2 h3 hlam hu,
        fun u hu _ => box_weighted_bound h J μ 1 hρ hL h1 h2 h3 hlam hu⟩)
  refine key.trans ?_
  have hexp : -lam * (-(rX : ℝ) - -((ρ : ℝ) - 1)) + 2 * |J| * Real.sinh lam * t
      = -lam * ((ρ : ℝ) - 1 - rX) + 2 * |J| * Real.sinh lam * t := by ring
  set E := Real.exp (-lam * ((ρ : ℝ) - 1 - rX) + 2 * |J| * Real.sinh lam * t) with hE
  have hE0 : 0 ≤ E := (Real.exp_pos _).le
  have hD0 := norm_nonneg D
  have nC0 : ‖(-Complex.I) • (HC - cutP (coneCutY i ρ c) * HC * cutP (coneCutY i ρ c))‖
      ≤ 2 * ‖HC‖ := (hnI _).le.trans (norm_sub_cut_le _ _)
  have nC1 : ‖(-Complex.I) • (cutP (coneCutY i ρ c)
        * (HC - cutP (coneCutX i ρ) * HC * cutP (coneCutX i ρ)) * cutP (coneCutY i ρ c))‖
      ≤ 2 * ‖HC‖ := (hnI _).le.trans ((norm_cut_conj_le _ _).trans (norm_sub_cut_le _ _))
  have nT0 : ‖(-Complex.I) • (HT - cutP (slabC L S (ρ : ℝ) 0) * HT
        * cutP (slabC L S (ρ : ℝ) 0))‖ ≤ 2 * ‖HT‖ := (hnI _).le.trans (norm_sub_cut_le _ _)
  have nT1 : ‖(-Complex.I) • (cutP (slabC L S (ρ : ℝ) 0)
        * (HT - cutP (slabC L S (ρ : ℝ) 1) * HT * cutP (slabC L S (ρ : ℝ) 1))
        * cutP (slabC L S (ρ : ℝ) 0))‖ ≤ 2 * ‖HT‖ :=
    (hnI _).le.trans ((norm_cut_conj_le _ _).trans (norm_sub_cut_le _ _))
  simp only [Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one, hexp]
  have m : ∀ {x b : ℝ}, x ≤ 2 * b → 2 * ‖D‖ * x * E ≤ 2 * ‖D‖ * (2 * b) * E := fun hx =>
    mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hx (by positivity)) hE0
  have a1 := m nC0
  have a2 := m nC1
  have a3 := m nT0
  have a4 := m nT1
  have hfin : (2 * ‖D‖ * (2 * ‖HC‖) * E + 2 * ‖D‖ * (2 * ‖HC‖) * E) * t
      + (2 * ‖D‖ * (2 * ‖HT‖) * E + 2 * ‖D‖ * (2 * ‖HT‖) * E) * t
      = 8 * ‖D‖ * (‖HC‖ + ‖HT‖) * E * t := by ring
  rw [← hfin]
  exact add_le_add (mul_le_mul_of_nonneg_right (add_le_add a1 a2) ht)
    (mul_le_mul_of_nonneg_right (add_le_add a3 a4) ht)

end Final

end CSD.RecordLayer

end
