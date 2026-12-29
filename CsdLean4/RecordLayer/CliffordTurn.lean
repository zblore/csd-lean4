/-
Copyright (c) 2026 Zayn Blore. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zayn Blore
-/
module

public import CsdLean4.RecordLayer.ConeSpinorLattice
public import CsdLean4.CV.DiracLatticeD

/-!
# The turn of the spinor under a quarter turn of the plane, for any Clifford family

**Category:** 7-SigmaLayer (the record layer). The author's programme "Completion of emergent
spacetime and resolution of locality" (2026-12-27), SP1, tasks 1 to 3; BACKLOG #448
block (4), item (iii); `specs/operational-spacetime-architecture.md` §8.11. No new
assumption.

`RecordLayer/ConeSpinorLattice.lean` (UD-491) builds a carrier on the disclinated lattice
from a kernel covariant under the quarter turn, and has only a two-component instance. The
torus family's carrier is the lattice carrier of a Clifford family `α₀, α₁, α₂, β`. Here its
turn is found and its kernel shown covariant.

* `turn_core_fst`, `turn_core_snd`, `turn_core_one`, `turn_core_comm` — in any ring, for
  `a² = b² = 1`, `ba = −ab`: `(1 + ab) a (1 − ab) = −2b`, `(1 + ab) b (1 − ab) = 2a`,
  `(1 + ab)(1 − ab) = 2`, and `(1 + ab) x (1 − ab) = 2x` for `x` anticommuting with both;
* `cliffordTurn` — **the turn** `W = (1 + α₀ α₁)/√2`;
* ★★ `cliffordTurn_mul_conjTranspose` — `W W† = 1`;
* ★★★ `cliffordTurn_conj_zero`, `cliffordTurn_conj_one`, `cliffordTurn_conj_two`,
  `cliffordTurn_conj_β` — **`W α₀ W† = −α₁`, `W α₁ W† = α₀`, `W α₂ W† = α₂`, `W β W† = β`**;
* `diracPlaneStep`, `diracKernel` — the carrier's kernel: the hops of the plane, the hops
  along the third axis (a ring `ZMod Lz`), and the mass;
* ★★★ `diracKernel_covariant` — **the kernel is covariant under the quarter turn**;
* ★★ `diracKernel_adjoint` — and Hermitian in the sense `coneKernelMat` needs;
* `coneDiracMat`, ★★★ `coneDiracMat_isHermitian`, ★★★ `coneDiracMat_chart` — **the family's
  carrier on the disclinated lattice times a ring**: Hermitian, and in every chart the flat
  kernel with the spinor turned on the second quadrant.

## What this gives

`coneKernelMat (diracKernel α β J μ Lz) (cliffordTurn α)` is a Hermitian carrier on the
disclinated lattice times a ring, flat in every chart with the spinor turned on the second
quadrant (`coneKernelMat_isHermitian`, `coneKernelMat_chart`, UD-491), for the family's own
Clifford family and couplings.

## Exact scope

* **The kernel, not yet the comparison.** That the flat kernel on a chart's coordinates is
  the torus's `latticeDiracHam` on a box, entry by entry, is not proved here.
* Four quarter turns compose to `W⁴ = −1`, not `1`: the spinor's holonomy around the point.
  It is not computed here.

References: `specs/future-work.md` (records to spacetime); `specs/BACKLOG.md` #448, #447;
`specs/operational-spacetime-architecture.md` (§8.11);
`specs/unified-record-spacetime-plan.md` (UD-491, UD-505, UD-506);
`RecordLayer/ConeSpinorLattice.lean` (`coneKernelMat`, `coneKernelMat_chart`,
`coneKernelMat_isHermitian`, `latticeTurn`); `CV/DiracLatticeD.lean` (`IsCliffordFamily`,
`latticeDiracHam`).
-/

@[expose] public section

noncomputable section

open CSD.CV Matrix

namespace CSD.RecordLayer

section Ring

variable {R : Type*} [Ring R] {a b : R}

theorem turn_core_fst (ha : a * a = 1) (hb : b * b = 1) (hab : b * a = -(a * b)) :
    (1 + a * b) * a * (1 - a * b) = -(b + b) := by
  have ha' : ∀ x, a * (a * x) = x := fun x => by rw [← mul_assoc, ha, one_mul]
  have hb' : ∀ x, b * (b * x) = x := fun x => by rw [← mul_assoc, hb, one_mul]
  have hab' : ∀ x, b * (a * x) = -(a * (b * x)) := fun x => by
    rw [← mul_assoc, hab, neg_mul, mul_assoc]
  simp only [add_mul, mul_sub, mul_one, one_mul, mul_assoc, mul_neg, neg_mul,
    neg_neg, hb, hab, ha', hab']
  abel

theorem turn_core_snd (ha : a * a = 1) (hb : b * b = 1) (hab : b * a = -(a * b)) :
    (1 + a * b) * b * (1 - a * b) = a + a := by
  have ha' : ∀ x, a * (a * x) = x := fun x => by rw [← mul_assoc, ha, one_mul]
  have hb' : ∀ x, b * (b * x) = x := fun x => by rw [← mul_assoc, hb, one_mul]
  have hab' : ∀ x, b * (a * x) = -(a * (b * x)) := fun x => by
    rw [← mul_assoc, hab, neg_mul, mul_assoc]
  simp only [add_mul, mul_sub, mul_one, one_mul, mul_assoc, 
    hb, ha', hab']
  abel

theorem turn_core_one (ha : a * a = 1) (hb : b * b = 1) (hab : b * a = -(a * b)) :
    (1 + a * b) * (1 - a * b) = 1 + 1 := by
  have ha' : ∀ x, a * (a * x) = x := fun x => by rw [← mul_assoc, ha, one_mul]
  have hb' : ∀ x, b * (b * x) = x := fun x => by rw [← mul_assoc, hb, one_mul]
  have hab' : ∀ x, b * (a * x) = -(a * (b * x)) := fun x => by
    rw [← mul_assoc, hab, neg_mul, mul_assoc]
  simp only [add_mul, mul_sub, mul_one, one_mul, mul_assoc, mul_neg, 
    ha, hb, hab']
  abel

theorem turn_core_comm (ha : a * a = 1) (hb : b * b = 1) (hab : b * a = -(a * b)) {x : R}
    (hxa : x * a = -(a * x)) (hxb : x * b = -(b * x)) :
    (1 + a * b) * x * (1 - a * b) = x + x := by
  have ha' : ∀ y, a * (a * y) = y := fun y => by rw [← mul_assoc, ha, one_mul]
  have hb' : ∀ y, b * (b * y) = y := fun y => by rw [← mul_assoc, hb, one_mul]
  have hab' : ∀ y, b * (a * y) = -(a * (b * y)) := fun y => by
    rw [← mul_assoc, hab, neg_mul, mul_assoc]
  have hxa' : ∀ y, x * (a * y) = -(a * (x * y)) := fun y => by
    rw [← mul_assoc, hxa, neg_mul, mul_assoc]
  have hxb' : ∀ y, x * (b * y) = -(b * (x * y)) := fun y => by
    rw [← mul_assoc, hxb, neg_mul, mul_assoc]
  simp only [add_mul, mul_sub, mul_one, one_mul, mul_assoc, mul_neg, 
    neg_neg, ha', hb', hab', hxb, hxa']
  abel

end Ring

variable {S : Type*} [Fintype S] [DecidableEq S]

/-- **The turn of the spinor** under a quarter turn of the plane of the axes `0` and `1`. -/
def cliffordTurn (α : Fin 3 → Matrix S S ℂ) : Matrix S S ℂ :=
  (((Real.sqrt 2)⁻¹ : ℝ) : ℂ) • (1 + α 0 * α 1)

variable {α : Fin 3 → Matrix S S ℂ} {β : Matrix S S ℂ}

theorem cliffordTurn_conjTranspose (h : IsCliffordFamily α β) :
    (cliffordTurn α)ᴴ = (((Real.sqrt 2)⁻¹ : ℝ) : ℂ) • (1 - α 0 * α 1) := by
  have h10 : α 1 * α 0 = -(α 0 * α 1) := by
    have := h.α_anticomm 0 1 (by decide)
    exact eq_neg_of_add_eq_zero_right this
  rw [cliffordTurn, Matrix.conjTranspose_smul, Matrix.conjTranspose_add,
    Matrix.conjTranspose_one, Matrix.conjTranspose_mul, (h.isHermitian_α 0).eq,
    (h.isHermitian_α 1).eq, h10, sub_eq_add_neg]
  congr 1
  exact Complex.conj_ofReal _

/-- Conjugation by the turn is half of conjugation by `1 + α₀ α₁`. -/
theorem cliffordTurn_conj (h : IsCliffordFamily α β) (X : Matrix S S ℂ) :
    cliffordTurn α * X * (cliffordTurn α)ᴴ
      = (2⁻¹ : ℂ) • ((1 + α 0 * α 1) * X * (1 - α 0 * α 1)) := by
  rw [cliffordTurn_conjTranspose h, cliffordTurn, Matrix.smul_mul, Matrix.smul_mul,
    Matrix.mul_smul, smul_smul]
  congr 1
  rw [← Complex.ofReal_mul, ← mul_inv, Real.mul_self_sqrt (by norm_num)]
  push_cast
  rfl

theorem clifford_anticomm_10 (h : IsCliffordFamily α β) : α 1 * α 0 = -(α 0 * α 1) :=
  eq_neg_of_add_eq_zero_right (h.α_anticomm 0 1 (by decide))

/-- ★★ **The turn is unitary.** -/
theorem cliffordTurn_mul_conjTranspose (h : IsCliffordFamily α β) :
    cliffordTurn α * (cliffordTurn α)ᴴ = 1 := by
  have e := cliffordTurn_conj h (1 : Matrix S S ℂ)
  rw [Matrix.mul_one] at e
  rw [e, Matrix.mul_one, turn_core_one (h.α_mul_self 0) (h.α_mul_self 1)
    (clifford_anticomm_10 h), ← two_smul ℂ (1 : Matrix S S ℂ), smul_smul]
  norm_num

/-- ★★★ `W α₀ W† = −α₁`. -/
theorem cliffordTurn_conj_zero (h : IsCliffordFamily α β) :
    cliffordTurn α * α 0 * (cliffordTurn α)ᴴ = -α 1 := by
  rw [cliffordTurn_conj h, turn_core_fst (h.α_mul_self 0) (h.α_mul_self 1)
    (clifford_anticomm_10 h), ← two_smul ℂ (α 1), smul_neg, smul_smul]
  norm_num

/-- ★★★ `W α₁ W† = α₀`. -/
theorem cliffordTurn_conj_one (h : IsCliffordFamily α β) :
    cliffordTurn α * α 1 * (cliffordTurn α)ᴴ = α 0 := by
  rw [cliffordTurn_conj h, turn_core_snd (h.α_mul_self 0) (h.α_mul_self 1)
    (clifford_anticomm_10 h), ← two_smul ℂ (α 0), smul_smul]
  norm_num

/-- ★★★ `W α₂ W† = α₂`. -/
theorem cliffordTurn_conj_two (h : IsCliffordFamily α β) :
    cliffordTurn α * α 2 * (cliffordTurn α)ᴴ = α 2 := by
  rw [cliffordTurn_conj h, turn_core_comm (h.α_mul_self 0) (h.α_mul_self 1)
    (clifford_anticomm_10 h) (eq_neg_of_add_eq_zero_right (h.α_anticomm 0 2 (by decide)))
    (eq_neg_of_add_eq_zero_right (h.α_anticomm 1 2 (by decide))), ← two_smul ℂ (α 2),
    smul_smul]
  norm_num

/-- ★★★ `W β W† = β`. -/
theorem cliffordTurn_conj_β (h : IsCliffordFamily α β) :
    cliffordTurn α * β * (cliffordTurn α)ᴴ = β := by
  rw [cliffordTurn_conj h, turn_core_comm (h.α_mul_self 0) (h.α_mul_self 1)
    (clifford_anticomm_10 h) (eq_neg_of_add_eq_zero_right (h.α_β_anticomm 0))
    (eq_neg_of_add_eq_zero_right (h.α_β_anticomm 1)), ← two_smul ℂ β, smul_smul]
  norm_num

/-- **The carrier's hops in the plane**, as a kernel: `−iJ α₀`, `−iJ α₁` on the forward
steps, their negatives on the backward ones. -/
def diracPlaneStep (α : Fin 3 → Matrix S S ℂ) (J : ℝ) (d : ℤ × ℤ) : Matrix S S ℂ :=
  if d.1 = 1 ∧ d.2 = 0 then ((J : ℂ) * (-Complex.I)) • α 0
  else if d.1 = -1 ∧ d.2 = 0 then -(((J : ℂ) * (-Complex.I)) • α 0)
  else if d.1 = 0 ∧ d.2 = 1 then ((J : ℂ) * (-Complex.I)) • α 1
  else if d.1 = 0 ∧ d.2 = -1 then -(((J : ℂ) * (-Complex.I)) • α 1)
  else 0

/-- ★★ **The hops of the plane are covariant under the quarter turn.** -/
theorem diracPlaneStep_covariant (h : IsCliffordFamily α β) (J : ℝ) (d : ℤ × ℤ) :
    cliffordTurn α * diracPlaneStep α J (latticeTurn d) * (cliffordTurn α)ᴴ
      = diracPlaneStep α J d := by
  obtain ⟨a, b⟩ := d
  by_cases h1 : a = 1 ∧ b = 0
  · obtain ⟨rfl, rfl⟩ := h1
    simp [diracPlaneStep, latticeTurn, cliffordTurn_conj_one h]
  by_cases h2 : a = -1 ∧ b = 0
  · obtain ⟨rfl, rfl⟩ := h2
    simp [diracPlaneStep, latticeTurn, cliffordTurn_conj_one h]
  by_cases h3 : a = 0 ∧ b = 1
  · obtain ⟨rfl, rfl⟩ := h3
    simp [diracPlaneStep, latticeTurn, cliffordTurn_conj_zero h]
  by_cases h4 : a = 0 ∧ b = -1
  · obtain ⟨rfl, rfl⟩ := h4
    simp [diracPlaneStep, latticeTurn, cliffordTurn_conj_zero h]
  have g1 : ¬(-b = 1 ∧ a = 0) := by omega
  have g2 : ¬(-b = -1 ∧ a = 0) := by omega
  have g3 : ¬(-b = 0 ∧ a = 1) := by omega
  have g4 : ¬(-b = 0 ∧ a = -1) := by omega
  simp only [diracPlaneStep, latticeTurn, h1, h2, h3, h4, g1, g2, g3, g4, ↓reduceIte,
    Matrix.mul_zero, Matrix.zero_mul]

theorem diracPlaneStep_adjoint (h : IsCliffordFamily α β) (J : ℝ) (d : ℤ × ℤ) :
    (diracPlaneStep α J d)ᴴ = diracPlaneStep α J (-d) := by
  have s0 : ∀ c : ℂ, (c • α 0)ᴴ = star c • α 0 := fun c => by
    rw [Matrix.conjTranspose_smul, (h.isHermitian_α 0).eq]
  have s1 : ∀ c : ℂ, (c • α 1)ᴴ = star c • α 1 := fun c => by
    rw [Matrix.conjTranspose_smul, (h.isHermitian_α 1).eq]
  obtain ⟨a, b⟩ := d
  by_cases h1 : a = 1 ∧ b = 0
  · obtain ⟨rfl, rfl⟩ := h1
    simp [diracPlaneStep, s0]
  by_cases h2 : a = -1 ∧ b = 0
  · obtain ⟨rfl, rfl⟩ := h2
    simp [diracPlaneStep, s0]
  by_cases h3 : a = 0 ∧ b = 1
  · obtain ⟨rfl, rfl⟩ := h3
    simp [diracPlaneStep, s1]
  by_cases h4 : a = 0 ∧ b = -1
  · obtain ⟨rfl, rfl⟩ := h4
    simp [diracPlaneStep, s1]
  have g1 : ¬(-a = 1 ∧ -b = 0) := by omega
  have g2 : ¬(-a = -1 ∧ -b = 0) := by omega
  have g3 : ¬(-a = 0 ∧ -b = 1) := by omega
  have g4 : ¬(-a = 0 ∧ -b = -1) := by omega
  simp only [diracPlaneStep, Prod.neg_mk, h1, h2, h3, h4, g1, g2, g3, g4, ↓reduceIte,
    Matrix.conjTranspose_zero]

/-- **The hops along the third axis, a ring, and the mass.** -/
def diracAxisPart (α : Fin 3 → Matrix S S ℂ) (β : Matrix S S ℂ) (J μ : ℝ) {Lz : ℕ}
    (z z' : ZMod Lz) : Matrix S S ℂ :=
  (((J : ℂ) * (-Complex.I))
      * ((if z' = z + 1 then 1 else 0) - (if z' = z - 1 then 1 else 0))) • α 2
    + (if z' = z then (μ : ℂ) • β else 0)

/-- **The carrier's kernel**: the hops of the plane, the hops along the third axis, the
mass. -/
def diracKernel (α : Fin 3 → Matrix S S ℂ) (β : Matrix S S ℂ) (J μ : ℝ) (Lz : ℕ) :
    ℤ × ℤ → ZMod Lz → ZMod Lz → Matrix S S ℂ :=
  fun d z z' => (if z' = z then diracPlaneStep α J d else 0)
    + (if d.1 = 0 ∧ d.2 = 0 then diracAxisPart α β J μ z z' else 0)

theorem diracAxisPart_conj (h : IsCliffordFamily α β) (J μ : ℝ) {Lz : ℕ} (z z' : ZMod Lz) :
    cliffordTurn α * diracAxisPart α β J μ z z' * (cliffordTurn α)ᴴ
      = diracAxisPart α β J μ z z' := by
  rw [diracAxisPart, Matrix.mul_add, Matrix.add_mul, Matrix.mul_smul, Matrix.smul_mul,
    cliffordTurn_conj_two h]
  congr 1
  by_cases p : z' = z
  · simp only [p, ↓reduceIte, Matrix.mul_smul, Matrix.smul_mul, cliffordTurn_conj_β h]
  · simp only [p, ↓reduceIte, Matrix.mul_zero, Matrix.zero_mul]

/-- ★★★ **The kernel is covariant under the quarter turn.** -/
theorem diracKernel_covariant (h : IsCliffordFamily α β) (J μ : ℝ) (Lz : ℕ) (d : ℤ × ℤ)
    (z z' : ZMod Lz) :
    cliffordTurn α * diracKernel α β J μ Lz (latticeTurn d) z z' * (cliffordTurn α)ᴴ
      = diracKernel α β J μ Lz d z z' := by
  simp only [diracKernel, Matrix.mul_add, Matrix.add_mul]
  congr 1
  · by_cases p : z' = z
    · simp only [p, ↓reduceIte, diracPlaneStep_covariant h]
    · simp only [p, ↓reduceIte, Matrix.mul_zero, Matrix.zero_mul]
  · by_cases h0 : d.1 = 0 ∧ d.2 = 0
    · have h0' : (latticeTurn d).1 = 0 ∧ (latticeTurn d).2 = 0 := by
        simp [latticeTurn, h0.1, h0.2]
      simp only [h0, h0', and_self, ↓reduceIte, diracAxisPart_conj h]
    · have h0' : ¬ ((latticeTurn d).1 = 0 ∧ (latticeTurn d).2 = 0) := by
        simp only [latticeTurn]
        omega
      simp only [h0, h0', ↓reduceIte, Matrix.mul_zero, Matrix.zero_mul]

theorem diracAxisPart_adjoint (h : IsCliffordFamily α β) (J μ : ℝ) {Lz : ℕ} (z z' : ZMod Lz) :
    (diracAxisPart α β J μ z z')ᴴ = diracAxisPart α β J μ z' z := by
  have e1 : (z = z' + 1) ↔ (z' = z - 1) :=
    ⟨fun e => by rw [e]; ring, fun e => by rw [e]; ring⟩
  have e2 : (z = z' - 1) ↔ (z' = z + 1) :=
    ⟨fun e => by rw [e]; ring, fun e => by rw [e]; ring⟩
  simp only [diracAxisPart, Matrix.conjTranspose_add, Matrix.conjTranspose_smul,
    (h.isHermitian_α 2).eq, e1, e2]
  congr 1
  · congr 1
    split_ifs <;> simp
  · by_cases p : z' = z
    · subst p
      simp [Matrix.conjTranspose_smul, h.isHermitian_β.eq]
    · have p' : ¬ z = z' := fun e => p e.symm
      simp [p, p']

/-- ★★ **The kernel is Hermitian**, in the form `coneKernelMat_isHermitian` asks. -/
theorem diracKernel_adjoint (h : IsCliffordFamily α β) (J μ : ℝ) (Lz : ℕ) (d : ℤ × ℤ)
    (z z' : ZMod Lz) :
    (diracKernel α β J μ Lz d z z')ᴴ = diracKernel α β J μ Lz (-d) z' z := by
  simp only [diracKernel, Matrix.conjTranspose_add]
  congr 1
  · by_cases p : z' = z
    · subst p
      simp only [↓reduceIte, diracPlaneStep_adjoint h]
    · have p' : ¬ z = z' := fun e => p e.symm
      simp only [p, p', ↓reduceIte, Matrix.conjTranspose_zero]
  · by_cases h0 : d.1 = 0 ∧ d.2 = 0
    · have h0' : (-d).1 = 0 ∧ (-d).2 = 0 := by simp [h0.1, h0.2]
      simp only [h0, h0', and_self, ↓reduceIte, diracAxisPart_adjoint h]
    · have h0' : ¬ ((-d).1 = 0 ∧ (-d).2 = 0) := by
        simp only [Prod.fst_neg, Prod.snd_neg, neg_eq_zero]
        exact h0
      simp only [h0, h0', ↓reduceIte, Matrix.conjTranspose_zero]

/-- **The family's carrier on the disclinated lattice times a ring.** -/
def coneDiracMat (n R : ℕ) (α : Fin 3 → Matrix S S ℂ) (β : Matrix S S ℂ) (J μ : ℝ) (Lz : ℕ) :
    Matrix ((ConeSite n R × ZMod Lz) × S) ((ConeSite n R × ZMod Lz) × S) ℂ :=
  coneKernelMat (diracKernel α β J μ Lz) (cliffordTurn α)

/-- ★★★ **It is Hermitian**, for three quadrants or more. -/
theorem coneDiracMat_isHermitian {n R : ℕ} [Fact (2 < n)] (h : IsCliffordFamily α β)
    (J μ : ℝ) (Lz : ℕ) : (coneDiracMat n R α β J μ Lz).IsHermitian :=
  coneKernelMat_isHermitian (cliffordTurn α) (diracKernel_adjoint h J μ Lz)

/-- ★★★ **In every chart it is the flat kernel**, the spinor turned on the second
quadrant. -/
theorem coneDiracMat_chart {n R : ℕ} [Fact (2 < n)] (h : IsCliffordFamily α β) (J μ : ℝ)
    (Lz : ℕ) (i : ZMod n) (x y : (ConeChart R × ZMod Lz) × S) :
    coneDiracMat n R α β J μ Lz (coneChartIdx i x) (coneChartIdx i y)
      = chartKernelMat (diracKernel α β J μ Lz) (cliffordTurn α) x y :=
  coneKernelMat_chart (diracKernel_covariant h J μ Lz) i x y

end CSD.RecordLayer

end
