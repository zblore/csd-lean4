/-
Copyright (c) 2026 Zayn Blore. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zayn Blore
-/
module

public import CsdLean4.RecordLayer.DisclinationTransfer

/-!
# A spinor carrier on the disclinated lattice, with its turn across the seam

**Category:** 7-SigmaLayer (the record layer). BACKLOG #447, RS11, task 7, owed item (a) of
block (34): the first of the three steps of `specs/operational-spacetime-architecture.md`
§8.11 (node C7). No new assumption.

`RecordLayer/DisclinationTransfer.lean` (UD-490) carries a scalar carrier's dynamics between
the disclinated lattice and the flat one. A carrier whose records carry a direction has an
internal space `S` on which a quarter turn of the plane acts by a matrix `W`. Here its
matrix on the disclinated lattice is built from the flat lattice's kernel: within a quadrant
the kernel itself, and across the seam the kernel in the first quadrant's coordinates
followed by the turn `W†`. The lattice may have further directions (`Z`: a circle for the
family's third axis).

* `quadPos`, `latticeTurn`, `latticeTurn_sub`, `flatCoord_eq`;
* `coneKernelMat` — the carrier's matrix on the disclinated lattice, from a kernel
  `K : ℤ × ℤ → Z → Z → Matrix S S ℂ` and a turn `W`;
* ★★ `coneKernelMat_isHermitian` — it is Hermitian when the kernel is
  (`(K d z z')† = K (−d) z' z`), for three quadrants or more;
* `chartTwist`, `chartKernelMat` — the flat lattice's kernel on a chart's coordinates, with
  the spinor turned on the chart's second quadrant;
* ★★★ `coneKernelMat_chart` — **in every chart the matrix on the disclinated lattice is the
  flat lattice's**, with the spinor turned on the second quadrant, when the kernel is
  covariant under the quarter turn (`W K (turn d) W† = K d`);
* `compressMat`, `regionEdge`, `hopsG_embed_compress`, `siteSuppG_sub_embed_compress`,
  `compressMat_isHermitian`, ★★★ `norm_compress_flow_sub_le`,
  ★★ `norm_compress_flow_sub_le_of_le` — **any system against its own compression to a
  region**, on the matrix's own graph; the index may be a product (two carriers, a carrier
  and a device), and the second form holds at every earlier time, as a time integral needs;
* ★★★ `coneKernel_chart_transfer` — **transfer for the spinor carrier**: an observable of a
  chart's region, evolved on the disclinated lattice and compressed to the chart, differs
  from the same observable evolved by the flat lattice's kernel (spinor turned) by at most
  the propagation bound;
* `pauliTurn`, `pauliStep`, `pauliKernel`, ★★ `pauliKernel_covariant`,
  `pauliKernel_adjoint` — **an instance**: the two-component lattice kernel in the plane
  (`± iJ σ_x`, `± iJ σ_y` on the steps, `μ σ_z` on the site) is covariant under the turn
  `diag(1, −i)`.

## Exact scope

* **The construction is by charts and the theorem is that the charts agree.** A covariant
  kernel is turned consistently around one seam; around the point the turns compose to `Wⁿ`,
  which need not be `1`: that is the spinor's holonomy, and it is the reason the matrix
  cannot be the flat one globally.
* **The family's four-component matrix in three dimensions is not instantiated.** The
  instance is the two-component kernel in the plane. The family's kernel is covariant under
  the corresponding turn of its spinor; that is not proved here.
* **The transfer is for one carrier's operators and for a bounded time**, with the
  propagation bound of #439 on the matrix's own graph. See
  `RecordLayer/ConeRecordedHolonomy.lean` for what that bound can and cannot carry.

References: `specs/future-work.md` (records to spacetime); `specs/BACKLOG.md` #447, #439;
`specs/operational-spacetime-architecture.md` (§8.11, C7);
`specs/unified-record-spacetime-plan.md` (UD-477, UD-480, UD-489, UD-490, UD-491);
`RecordLayer/DisclinationTransfer.lean` (`ConeChart`, `coneChartSite`, `flatCoord`,
`embedMat`, `zmod_one_ne_zero_of_two_lt`); `RecordLayer/RegionTransfer.lean`
(`norm_compress_sub_le`); `CV/DiracLatticeD.lean` (`latticeDiracHam`).
-/

@[expose] public section

noncomputable section

open CSD.CV Matrix NormedSpace
open scoped Matrix.Norms.L2Operator

namespace CSD.RecordLayer

/-! ### A system against its own compression to a region -/

section Compress

variable {m r : Type*} [Fintype m] [DecidableEq m] [Fintype r] [DecidableEq r]

/-- The block of `H` on the indices `j u`. -/
def compressMat (j : r → m) (H : Matrix m m ℂ) : Matrix r r ℂ :=
  Matrix.of fun u v => H (j u) (j v)

omit [Fintype m] [DecidableEq m] [Fintype r] [DecidableEq r] in
theorem compressMat_isHermitian (j : r → m) {H : Matrix m m ℂ} (hH : H.IsHermitian) :
    (compressMat j H).IsHermitian := by
  ext u v
  have := congrFun (congrFun hH (j u)) (j v)
  simpa [compressMat, Matrix.conjTranspose_apply] using this

omit [Fintype m] in
/-- The compression, embedded back, hops along the matrix's own graph. -/
theorem hopsG_embed_compress {j : r → m} (hj : Function.Injective j) (H : Matrix m m ℂ)
    (c : ℂ) :
    HopsG (fun p q : m => H p q ≠ 0) (id : m → m)
      (embedMat j * (c • compressMat j H) * (embedMat j)ᴴ) := by
  intro p q hne
  by_cases hp : p ∈ Set.range j
  · by_cases hq : q ∈ Set.range j
    · obtain ⟨u, rfl⟩ := hp
      obtain ⟨v, rfl⟩ := hq
      rw [embedMat_conj_apply hj] at hne
      refine Or.inr fun h0 => hne ?_
      show c • H (j u) (j v) = 0
      rw [show H (j u) (j v) = 0 from h0, smul_zero]
    · exact absurd (embedMat_conj_apply_right _ p hq) hne
  · exact absurd (embedMat_conj_apply_left _ hp q) hne

/-- **The region's edge for the matrix `H`**: the indices outside the region, and those
joined to one by a nonzero entry. -/
def regionEdge (j : r → m) (H : Matrix m m ℂ) : Set m :=
  {p | p ∉ Set.range j ∨ ∃ q, q ∉ Set.range j ∧ (H p q ≠ 0 ∨ H q p ≠ 0)}

omit [Fintype m] in
/-- A system and its embedded compression differ only at the region's edge. -/
theorem siteSuppG_sub_embed_compress {j : r → m} (hj : Function.Injective j)
    (H : Matrix m m ℂ) (c : ℂ) :
    SiteSuppG (id : m → m) (regionEdge j H)
      (c • H - embedMat j * (c • compressMat j H) * (embedMat j)ᴴ) := by
  intro p q hne
  rw [Matrix.sub_apply] at hne
  by_cases hp : p ∈ Set.range j
  · by_cases hq : q ∈ Set.range j
    · exfalso
      obtain ⟨u, rfl⟩ := hp
      obtain ⟨v, rfl⟩ := hq
      rw [embedMat_conj_apply hj] at hne
      simp [compressMat] at hne
    · rw [embedMat_conj_apply_right _ p hq, sub_zero] at hne
      have h : H p q ≠ 0 := fun h0 => hne (by rw [Matrix.smul_apply, h0, smul_zero])
      exact ⟨Or.inr ⟨q, hq, Or.inl h⟩, Or.inl hq⟩
  · rw [embedMat_conj_apply_left _ hp q, sub_zero] at hne
    have h : H p q ≠ 0 := fun h0 => hne (by rw [Matrix.smul_apply, h0, smul_zero])
    by_cases hq : q ∈ Set.range j
    · exact ⟨Or.inl hp, Or.inr ⟨p, hp, Or.inr h⟩⟩
    · exact ⟨Or.inl hp, Or.inl hq⟩

/-- ★★★ **Transfer to a system's own compression.** For any Hermitian `H` and any region
`j`, an observable `D` of the region on the indices `Xr`, with `d` steps of growth along
`H`'s own graph from them missing the region's edge: evolved by `H` and compressed to the
region, it differs from `D` evolved by the block of `H` on the region by at most the
propagation bound. The index may be a product (two carriers, a carrier and a device). -/
theorem norm_compress_flow_sub_le [Nonempty m] [Nonempty r] {j : r → m}
    (hj : Function.Injective j) {H : Matrix m m ℂ} (hH : H.IsHermitian) {D : Matrix r r ℂ}
    {Xr : Set r} (hD : ∀ u v, D u v ≠ 0 → u ∈ Xr ∧ v ∈ Xr) {d : ℕ}
    (hcone : Disjoint (growIterG (fun p q => H p q ≠ 0) (j '' Xr) d) (regionEdge j H))
    {t : ℝ} (ht : 0 ≤ t) :
    ‖(embedMat j)ᴴ * heisenbergFlow ((-Complex.I) • H) t (embedMat j * D * (embedMat j)ᴴ)
          * embedMat j
        - heisenbergFlow ((-Complex.I) • compressMat j H) t D‖
      ≤ 2 * ((2 * ‖embedMat j * ((-Complex.I) • compressMat j H) * (embedMat j)ᴴ‖ * t) ^ d
            / d.factorial)
        * ‖embedMat j * D * (embedMat j)ᴴ‖
        * ‖(-Complex.I) • H - embedMat j * ((-Complex.I) • compressMat j H) * (embedMat j)ᴴ‖
        * t := by
  have hS : ((-Complex.I) • H)ᴴ = -((-Complex.I) • H) := by
    rw [Matrix.conjTranspose_smul, hH.eq]
    simp
  have hB : ((-Complex.I) • compressMat j H)ᴴ = -((-Complex.I) • compressMat j H) := by
    rw [Matrix.conjTranspose_smul, (compressMat_isHermitian j hH).eq]
    simp
  exact norm_compress_sub_le (embedMat_isometry hj) hS hB (hopsG_embed_compress hj _ _)
    (siteSuppG_embed hj hD) (siteSuppG_sub_embed_compress hj _ _) hcone ht

/-- ★★ **The same at every earlier time**, with the bound of the latest: the form a
pointer's displacement (a time integral of such expectations) needs. -/
theorem norm_compress_flow_sub_le_of_le [Nonempty m] [Nonempty r] {j : r → m}
    (hj : Function.Injective j) {H : Matrix m m ℂ} (hH : H.IsHermitian) {D : Matrix r r ℂ}
    {Xr : Set r} (hD : ∀ u v, D u v ≠ 0 → u ∈ Xr ∧ v ∈ Xr) {d : ℕ}
    (hcone : Disjoint (growIterG (fun p q => H p q ≠ 0) (j '' Xr) d) (regionEdge j H))
    {u t : ℝ} (hu : 0 ≤ u) (hut : u ≤ t) :
    ‖(embedMat j)ᴴ * heisenbergFlow ((-Complex.I) • H) u (embedMat j * D * (embedMat j)ᴴ)
          * embedMat j
        - heisenbergFlow ((-Complex.I) • compressMat j H) u D‖
      ≤ 2 * ((2 * ‖embedMat j * ((-Complex.I) • compressMat j H) * (embedMat j)ᴴ‖ * t) ^ d
            / d.factorial)
        * ‖embedMat j * D * (embedMat j)ᴴ‖
        * ‖(-Complex.I) • H - embedMat j * ((-Complex.I) • compressMat j H) * (embedMat j)ᴴ‖
        * t := by
  refine (norm_compress_flow_sub_le hj hH hD hcone hu).trans ?_
  have ht : 0 ≤ t := hu.trans hut
  gcongr

end Compress

/-! ### The matrix on the disclinated lattice -/

/-- The place of a quadrant's site in the square lattice: `(a, b)` with `a ≥ 1`, `b ≥ 0`. -/
def quadPos {R : ℕ} (p : Fin R × Fin R) : ℤ × ℤ := ((p.1.val : ℤ) + 1, (p.2.val : ℤ))

/-- A quarter turn of the plane. -/
def latticeTurn (d : ℤ × ℤ) : ℤ × ℤ := (-d.2, d.1)

theorem latticeTurn_sub (d e : ℤ × ℤ) : latticeTurn d - latticeTurn e = latticeTurn (d - e) := by
  refine Prod.ext ?_ ?_
  · show -d.2 - -e.2 = -(d.2 - e.2)
    ring
  · rfl

theorem flatCoord_eq {R : ℕ} (u : ConeChart R) :
    flatCoord u = if u.1 then latticeTurn (quadPos u.2) else quadPos u.2 := rfl

variable {n R : ℕ} {Z S : Type*} [Fintype S] [DecidableEq S]

/-- **The carrier's matrix on the disclinated lattice**, from the flat kernel `K` and the
turn `W` of the internal space: the kernel within a quadrant, and across the seam the kernel
in the first quadrant's coordinates with the turn. -/
def coneKernelMat (K : ℤ × ℤ → Z → Z → Matrix S S ℂ) (W : Matrix S S ℂ) :
    Matrix ((ConeSite n R × Z) × S) ((ConeSite n R × Z) × S) ℂ :=
  Matrix.of fun x y =>
    if y.1.1.1 = x.1.1.1 then K (quadPos y.1.1.2 - quadPos x.1.1.2) x.1.2 y.1.2 x.2 y.2
    else if y.1.1.1 = x.1.1.1 + 1 then
      (K (latticeTurn (quadPos y.1.1.2) - quadPos x.1.1.2) x.1.2 y.1.2 * Wᴴ) x.2 y.2
    else if x.1.1.1 = y.1.1.1 + 1 then
      (W * K (quadPos y.1.1.2 - latticeTurn (quadPos x.1.1.2)) x.1.2 y.1.2) x.2 y.2
    else 0

/-- The turn of the internal space on a chart: none on the first quadrant, `W` on the
second. -/
def chartTwist {R : ℕ} (W : Matrix S S ℂ) (u : ConeChart R) : Matrix S S ℂ :=
  if u.1 then W else 1

/-- **The flat kernel on a chart's coordinates**, the internal space turned on the second
quadrant. -/
def chartKernelMat (K : ℤ × ℤ → Z → Z → Matrix S S ℂ) (W : Matrix S S ℂ) :
    Matrix ((ConeChart R × Z) × S) ((ConeChart R × Z) × S) ℂ :=
  Matrix.of fun x y =>
    (chartTwist W x.1.1 * K (flatCoord y.1.1 - flatCoord x.1.1) x.1.2 y.1.2
      * (chartTwist W y.1.1)ᴴ) x.2 y.2

/-- The index of the disclinated lattice at a chart's index. -/
def coneChartIdx (i : ZMod n) (x : (ConeChart R × Z) × S) : (ConeSite n R × Z) × S :=
  ((coneChartSite i x.1.1, x.1.2), x.2)

section Three

variable [Fact (2 < n)]

omit [Fintype S] [DecidableEq S] in
theorem coneChartIdx_injective (i : ZMod n) :
    Function.Injective (coneChartIdx (R := R) (Z := Z) (S := S) i) := by
  rintro ⟨⟨u, z⟩, a⟩ ⟨⟨v, z'⟩, b⟩ h
  simp only [coneChartIdx, Prod.mk.injEq] at h
  obtain ⟨⟨h1, h2⟩, h3⟩ := h
  rw [coneChartSite_injective i h1, h2, h3]

/-- ★★★ **In every chart the matrix on the disclinated lattice is the flat lattice's**, with
the internal space turned on the second quadrant. -/
theorem coneKernelMat_chart {K : ℤ × ℤ → Z → Z → Matrix S S ℂ} {W : Matrix S S ℂ}
    (hW : ∀ d z z', W * K (latticeTurn d) z z' * Wᴴ = K d z z') (i : ZMod n)
    (x y : (ConeChart R × Z) × S) :
    coneKernelMat K W (coneChartIdx i x) (coneChartIdx i y) = chartKernelMat K W x y := by
  have h1 := zmod_one_ne_zero_of_two_lt (n := n)
  have h2 := zmod_two_ne_zero_of_two_lt (n := n)
  have e1 : (i + 1 = i) = False := by simpa using h1
  have e2 : (i = i + 1) = False := by simpa using h1
  have e3 : (i = i + 1 + 1) = False := by
    simp only [eq_iff_iff, iff_false]
    intro h
    exact h2 (by linear_combination -h)
  obtain ⟨⟨⟨s, p⟩, z⟩, a⟩ := x
  obtain ⟨⟨⟨s', p'⟩, z'⟩, b⟩ := y
  cases s <;> cases s'
  · simp [coneKernelMat, chartKernelMat, coneChartIdx, coneChartSite, chartTwist,
      flatCoord_eq]
  · simp [coneKernelMat, chartKernelMat, coneChartIdx, coneChartSite, chartTwist,
      flatCoord_eq, e1]
  · simp [coneKernelMat, chartKernelMat, coneChartIdx, coneChartSite, chartTwist,
      flatCoord_eq, e2, e3]
  · simp only [coneKernelMat, chartKernelMat, coneChartIdx, coneChartSite, chartTwist,
      flatCoord_eq, Matrix.of_apply, ↓reduceIte]
    rw [latticeTurn_sub, hW]

omit [DecidableEq S] in
/-- ★★ **The matrix on the disclinated lattice is Hermitian** when the kernel is. -/
theorem coneKernelMat_isHermitian {K : ℤ × ℤ → Z → Z → Matrix S S ℂ} (W : Matrix S S ℂ)
    (hK : ∀ d z z', (K d z z')ᴴ = K (-d) z' z) :
    (coneKernelMat (n := n) (R := R) K W).IsHermitian := by
  have h1 := zmod_one_ne_zero_of_two_lt (n := n)
  have h2 := zmod_two_ne_zero_of_two_lt (n := n)
  ext x y
  obtain ⟨⟨⟨s, p⟩, z⟩, a⟩ := x
  obtain ⟨⟨⟨s', p'⟩, z'⟩, b⟩ := y
  simp only [Matrix.conjTranspose_apply, coneKernelMat, Matrix.of_apply]
  by_cases hs : s' = s
  · subst hs
    simp only [↓reduceIte]
    have := congrFun (congrFun (hK (quadPos p - quadPos p') z' z) a) b
    rw [neg_sub] at this
    rw [← this, Matrix.conjTranspose_apply]
  · have hs' : ¬ s = s' := fun e => hs e.symm
    by_cases ht : s' = s + 1
    · subst ht
      have e3 : ¬ s = s + 1 + 1 := fun h => h2 (by linear_combination -h)
      simp only [hs, hs', e3, ↓reduceIte]
      have hc : (W * K (quadPos p - latticeTurn (quadPos p')) z' z)ᴴ
          = K (latticeTurn (quadPos p') - quadPos p) z z' * Wᴴ := by
        rw [Matrix.conjTranspose_mul, hK, neg_sub]
      rw [← hc, Matrix.conjTranspose_apply]
    · by_cases hu : s = s' + 1
      · subst hu
        simp only [hs, hs', ht, ↓reduceIte]
        have hc : (K (latticeTurn (quadPos p) - quadPos p') z' z * Wᴴ)ᴴ
            = W * K (quadPos p' - latticeTurn (quadPos p)) z z' := by
          rw [Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose, hK, neg_sub]
        rw [← hc, Matrix.conjTranspose_apply]
      · simp [hs, hs', ht, hu]

end Three

/-! ### Transfer -/

section Transfer

variable [NeZero n] [NeZero R] [Fact (2 < n)] [Fintype Z] [DecidableEq Z] [Nonempty Z]
  [Nonempty S]

/-- ★★★ **Transfer for the spinor carrier.** For a Hermitian kernel covariant under the
quarter turn, an observable `D` of a chart's region on the indices `Xr`, with `d` steps of
growth along the matrix's own graph from them missing the chart's edge: evolved on the
disclinated lattice and compressed to the chart, it differs from `D` evolved by the flat
kernel on the chart's coordinates (the internal space turned on the second quadrant) by at
most the propagation bound. -/
theorem coneKernel_chart_transfer {K : ℤ × ℤ → Z → Z → Matrix S S ℂ} {W : Matrix S S ℂ}
    (hK : ∀ d z z', (K d z z')ᴴ = K (-d) z' z)
    (hW : ∀ d z z', W * K (latticeTurn d) z z' * Wᴴ = K d z z') (i : ZMod n)
    {D : Matrix ((ConeChart R × Z) × S) ((ConeChart R × Z) × S) ℂ}
    {Xr : Set ((ConeChart R × Z) × S)} (hD : ∀ u v, D u v ≠ 0 → u ∈ Xr ∧ v ∈ Xr) {d : ℕ}
    (hcone : Disjoint
      (growIterG (fun p q => coneKernelMat (n := n) (R := R) K W p q ≠ 0)
        (coneChartIdx i '' Xr) d)
      (regionEdge (coneChartIdx i) (coneKernelMat (n := n) (R := R) K W))) {t : ℝ}
    (ht : 0 ≤ t) :
    ‖(embedMat (coneChartIdx i))ᴴ
          * heisenbergFlow ((-Complex.I) • coneKernelMat (n := n) (R := R) K W) t
            (embedMat (coneChartIdx i) * D * (embedMat (coneChartIdx i))ᴴ)
          * embedMat (coneChartIdx i)
        - heisenbergFlow ((-Complex.I) • chartKernelMat K W) t D‖
      ≤ 2 * ((2 * ‖embedMat (coneChartIdx (n := n) (R := R) i)
            * ((-Complex.I) • chartKernelMat K W)
            * (embedMat (coneChartIdx i))ᴴ‖ * t) ^ d / d.factorial)
        * ‖embedMat (coneChartIdx (n := n) i) * D * (embedMat (coneChartIdx i))ᴴ‖
        * ‖(-Complex.I) • coneKernelMat (n := n) (R := R) K W
            - embedMat (coneChartIdx i) * ((-Complex.I) • chartKernelMat K W)
              * (embedMat (coneChartIdx i))ᴴ‖ * t := by
  have hinj := coneChartIdx_injective (n := n) (R := R) (Z := Z) (S := S) i
  have hH := coneKernelMat_isHermitian (n := n) (R := R) W hK
  have hC : chartKernelMat K W
      = compressMat (coneChartIdx i) (coneKernelMat (n := n) (R := R) K W) := by
    ext x y
    rw [compressMat, Matrix.of_apply, coneKernelMat_chart hW]
  rw [hC]
  exact norm_compress_flow_sub_le hinj hH hD hcone ht

end Transfer

/-! ### An instance: the two-component kernel in the plane -/

section Pauli

open Complex

/-- The turn of the two-component internal space under a quarter turn of the plane. -/
def pauliTurn : Matrix (Fin 2) (Fin 2) ℂ := !![1, 0; 0, -I]

/-- `σ_x`. -/
def coneSigmaX : Matrix (Fin 2) (Fin 2) ℂ := !![0, 1; 1, 0]

/-- `σ_y`. -/
def coneSigmaY : Matrix (Fin 2) (Fin 2) ℂ := !![0, -I; I, 0]

/-- `σ_z`. -/
def coneSigmaZ : Matrix (Fin 2) (Fin 2) ℂ := !![1, 0; 0, -1]

theorem pauliTurn_X : pauliTurn * coneSigmaX * pauliTurnᴴ = -coneSigmaY := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [pauliTurn, coneSigmaX, coneSigmaY, Matrix.mul_apply, Fin.sum_univ_two,
      Matrix.conjTranspose_apply]

theorem pauliTurn_Y : pauliTurn * coneSigmaY * pauliTurnᴴ = coneSigmaX := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [pauliTurn, coneSigmaX, coneSigmaY, Matrix.mul_apply, Fin.sum_univ_two,
      Matrix.conjTranspose_apply]

theorem pauliTurn_Z : pauliTurn * coneSigmaZ * pauliTurnᴴ = coneSigmaZ := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [pauliTurn, coneSigmaZ, Matrix.mul_apply, Fin.sum_univ_two,
      Matrix.conjTranspose_apply]

theorem coneSigmaX_conjTranspose : coneSigmaXᴴ = coneSigmaX := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [coneSigmaX, Matrix.conjTranspose_apply]

theorem coneSigmaY_conjTranspose : coneSigmaYᴴ = coneSigmaY := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [coneSigmaY, Matrix.conjTranspose_apply]

theorem coneSigmaZ_conjTranspose : coneSigmaZᴴ = coneSigmaZ := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [coneSigmaZ, Matrix.conjTranspose_apply]

/-- **The two-component lattice kernel in the plane**: `± iJ σ_x` on the steps along the
first axis, `± iJ σ_y` along the second, `μ σ_z` on the site. -/
def pauliStep (J μ : ℝ) (d : ℤ × ℤ) : Matrix (Fin 2) (Fin 2) ℂ :=
  if d.1 = 1 ∧ d.2 = 0 then (I * J) • coneSigmaX
  else if d.1 = -1 ∧ d.2 = 0 then -((I * J) • coneSigmaX)
  else if d.1 = 0 ∧ d.2 = 1 then (I * J) • coneSigmaY
  else if d.1 = 0 ∧ d.2 = -1 then -((I * J) • coneSigmaY)
  else if d.1 = 0 ∧ d.2 = 0 then (μ : ℂ) • coneSigmaZ
  else 0

/-- ★★ **The kernel is covariant under the quarter turn.** -/
theorem pauliStep_covariant (J μ : ℝ) (d : ℤ × ℤ) :
    pauliTurn * pauliStep J μ (latticeTurn d) * pauliTurnᴴ = pauliStep J μ d := by
  obtain ⟨a, b⟩ := d
  by_cases h1 : a = 1 ∧ b = 0
  · obtain ⟨rfl, rfl⟩ := h1
    simp [pauliStep, latticeTurn, pauliTurn_Y]
  by_cases h2 : a = -1 ∧ b = 0
  · obtain ⟨rfl, rfl⟩ := h2
    simp [pauliStep, latticeTurn, pauliTurn_Y]
  by_cases h3 : a = 0 ∧ b = 1
  · obtain ⟨rfl, rfl⟩ := h3
    simp [pauliStep, latticeTurn, pauliTurn_X]
  by_cases h4 : a = 0 ∧ b = -1
  · obtain ⟨rfl, rfl⟩ := h4
    simp [pauliStep, latticeTurn, pauliTurn_X]
  by_cases h5 : a = 0 ∧ b = 0
  · obtain ⟨rfl, rfl⟩ := h5
    simp [pauliStep, latticeTurn, pauliTurn_Z]
  have g1 : ¬(-b = 1 ∧ a = 0) := by omega
  have g2 : ¬(-b = -1 ∧ a = 0) := by omega
  have g3 : ¬(-b = 0 ∧ a = 1) := by omega
  have g4 : ¬(-b = 0 ∧ a = -1) := by omega
  have g5 : ¬(-b = 0 ∧ a = 0) := by omega
  simp only [pauliStep, latticeTurn, h1, h2, h3, h4, h5, g1, g2, g3, g4, g5, ↓reduceIte,
    Matrix.mul_zero, Matrix.zero_mul]

theorem pauliStep_adjoint (J μ : ℝ) (d : ℤ × ℤ) :
    (pauliStep J μ d)ᴴ = pauliStep J μ (-d) := by
  obtain ⟨a, b⟩ := d
  by_cases h1 : a = 1 ∧ b = 0
  · obtain ⟨rfl, rfl⟩ := h1
    simp [pauliStep, Matrix.conjTranspose_smul, coneSigmaX_conjTranspose]
  by_cases h2 : a = -1 ∧ b = 0
  · obtain ⟨rfl, rfl⟩ := h2
    simp [pauliStep, Matrix.conjTranspose_smul, coneSigmaX_conjTranspose]
  by_cases h3 : a = 0 ∧ b = 1
  · obtain ⟨rfl, rfl⟩ := h3
    simp [pauliStep, Matrix.conjTranspose_smul, coneSigmaY_conjTranspose]
  by_cases h4 : a = 0 ∧ b = -1
  · obtain ⟨rfl, rfl⟩ := h4
    simp [pauliStep, Matrix.conjTranspose_smul, coneSigmaY_conjTranspose]
  by_cases h5 : a = 0 ∧ b = 0
  · obtain ⟨rfl, rfl⟩ := h5
    simp [pauliStep, Matrix.conjTranspose_smul, coneSigmaZ_conjTranspose]
  have g1 : ¬(-a = 1 ∧ -b = 0) := by omega
  have g2 : ¬(-a = -1 ∧ -b = 0) := by omega
  have g3 : ¬(-a = 0 ∧ -b = 1) := by omega
  have g4 : ¬(-a = 0 ∧ -b = -1) := by omega
  have g5 : ¬(-a = 0 ∧ -b = 0) := by omega
  simp only [pauliStep, Prod.neg_mk, h1, h2, h3, h4, h5, g1, g2, g3, g4, g5, ↓reduceIte,
    Matrix.conjTranspose_zero]

/-- The kernel on a lattice with further directions `Z`, on which it does not move. -/
def pauliKernel (Z : Type*) [DecidableEq Z] (J μ : ℝ) :
    ℤ × ℤ → Z → Z → Matrix (Fin 2) (Fin 2) ℂ :=
  fun d z z' => if z = z' then pauliStep J μ d else 0

theorem pauliKernel_covariant (Z : Type*) [DecidableEq Z] (J μ : ℝ) (d : ℤ × ℤ) (z z' : Z) :
    pauliTurn * pauliKernel Z J μ (latticeTurn d) z z' * pauliTurnᴴ
      = pauliKernel Z J μ d z z' := by
  by_cases h : z = z'
  · simp only [pauliKernel, h, ↓reduceIte, pauliStep_covariant]
  · simp only [pauliKernel, h, ↓reduceIte, Matrix.mul_zero, Matrix.zero_mul]

theorem pauliKernel_adjoint (Z : Type*) [DecidableEq Z] (J μ : ℝ) (d : ℤ × ℤ) (z z' : Z) :
    (pauliKernel Z J μ d z z')ᴴ = pauliKernel Z J μ (-d) z' z := by
  by_cases h : z = z'
  · subst h
    simp only [pauliKernel, ↓reduceIte, pauliStep_adjoint]
  · have h' : ¬ z' = z := fun e => h e.symm
    simp only [pauliKernel, h, h', ↓reduceIte, Matrix.conjTranspose_zero]

end Pauli

end CSD.RecordLayer

end
