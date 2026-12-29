/-
Copyright (c) 2026 Zayn Blore. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zayn Blore
-/
module

public import CsdLean4.RecordLayer.CliffordTurn

/-!
# The flat kernel on integer coordinates is the torus's carrier

**Category:** 7-SigmaLayer (the record layer). The author's programme "Completion of emergent
spacetime and resolution of locality" (2026-12-27), SP1, task 3; BACKLOG #448 block (4),
item (ii); `specs/operational-spacetime-architecture.md` §8.11. No new assumption.

`RecordLayer/CliffordTurn.lean` (UD-506) gives the family's carrier on the disclinated
lattice as, in every chart, the kernel `diracKernel` on the chart's integer coordinates.
The torus family's carrier is `latticeDiracHam` on `Fin 3 → ZMod L`. Here the two are
identified on any set of plane points that does not wrap around the torus.

* `torusOf` — the torus site of a plane point `(c₁, c₂)` and a third coordinate `z`;
* `intCast_zmod_eq_iff`, `torusOf_add`, `torusOf_eq_iff`, `single_zero_eq`,
  `single_one_eq`, `single_two_eq`;
* ★★★ `latticeDiracHam_torusOf` — **entry by entry**: for two plane points whose
  coordinates differ by less than `L − 1`,
  `latticeDiracHam (torusOf c z, s) (torusOf c' z', s') = diracKernel (c' − c) z z' s s'`.

## Exact scope

* **The identification of entries.** The box as a region with its two embeddings (into the
  torus by `torusOf`, into the disclinated lattice by a chart with the spinor turned), and
  the transfer through it, are not assembled here.
* The third axis of the disclinated lattice is a ring of the torus's own length `L`.

References: `specs/future-work.md` (records to spacetime); `specs/BACKLOG.md` #448, #447;
`specs/operational-spacetime-architecture.md` (§8.11);
`specs/unified-record-spacetime-plan.md` (UD-504, UD-505, UD-506, UD-507);
`RecordLayer/CliffordTurn.lean` (`diracKernel`, `diracPlaneStep`, `diracAxisPart`,
`coneDiracMat_chart`); `CV/DiracLatticeD.lean` (`latticeDiracHam`).
-/

@[expose] public section

noncomputable section

open CSD.CV Matrix

namespace CSD.RecordLayer

variable {L : ℕ}

/-- Two integers closer than `L` are equal when they are equal modulo `L`. -/
theorem intCast_zmod_eq_iff {a b : ℤ} (h : |a - b| < L) :
    ((a : ZMod L) = (b : ZMod L)) ↔ a = b := by
  constructor
  · intro e
    have hd := (ZMod.intCast_eq_intCast_iff_dvd_sub a b L).1 e
    have h' : |b - a| < (L : ℤ) := by rwa [abs_sub_comm]
    have := Int.eq_zero_of_abs_lt_dvd hd h'
    omega
  · rintro rfl
    rfl

/-- **The torus site** of the plane point `c` and the third coordinate `z`. -/
def torusOf (L : ℕ) (c : ℤ × ℤ) (z : ZMod L) : Fin 3 → ZMod L :=
  ![(c.1 : ZMod L), (c.2 : ZMod L), z]

theorem torusOf_add (c e : ℤ × ℤ) (z ez : ZMod L) :
    torusOf L c z + torusOf L e ez = torusOf L (c + e) (z + ez) := by
  ext k
  fin_cases k <;> simp [torusOf]

theorem torusOf_eq_iff {c c' : ℤ × ℤ} (z z' : ZMod L) (h1 : |c'.1 - c.1| < L)
    (h2 : |c'.2 - c.2| < L) :
    torusOf L c' z' = torusOf L c z ↔ (c'.1 = c.1 ∧ c'.2 = c.2) ∧ z' = z := by
  constructor
  · intro h
    have a0 := congrFun h 0
    have a1 := congrFun h 1
    have a2 := congrFun h 2
    simp only [torusOf, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
      Matrix.head_cons, Matrix.tail_cons] at a0 a1 a2
    exact ⟨⟨(intCast_zmod_eq_iff h1).1 a0, (intCast_zmod_eq_iff h2).1 a1⟩, a2⟩
  · rintro ⟨⟨e1, e2⟩, rfl⟩
    rw [show c' = c from Prod.ext e1 e2]

theorem single_zero_eq : (Pi.single 0 1 : Fin 3 → ZMod L) = torusOf L (1, 0) 0 := by
  ext k
  fin_cases k <;> simp [torusOf]

theorem single_one_eq : (Pi.single 1 1 : Fin 3 → ZMod L) = torusOf L (0, 1) 0 := by
  ext k
  fin_cases k <;> simp [torusOf]

theorem single_two_eq : (Pi.single 2 1 : Fin 3 → ZMod L) = torusOf L (0, 0) 1 := by
  ext k
  fin_cases k <;> simp [torusOf]

theorem sub_single_zero_eq (c : ℤ × ℤ) (z : ZMod L) :
    torusOf L c z - Pi.single 0 1 = torusOf L c z + torusOf L (-1, 0) 0 := by
  ext k
  fin_cases k <;> simp [torusOf, sub_eq_add_neg]

theorem sub_single_one_eq (c : ℤ × ℤ) (z : ZMod L) :
    torusOf L c z - Pi.single 1 1 = torusOf L c z + torusOf L (0, -1) 0 := by
  ext k
  fin_cases k <;> simp [torusOf, sub_eq_add_neg]

theorem sub_single_two_eq (c : ℤ × ℤ) (z : ZMod L) :
    torusOf L c z - Pi.single 2 1 = torusOf L c z + torusOf L (0, 0) (-1) := by
  ext k
  fin_cases k <;> simp [torusOf, sub_eq_add_neg]

/-- A step of at most one in each plane coordinate, without wrapping. -/
theorem torusOf_eq_add_iff {c c' e : ℤ × ℤ} (z z' ez : ZMod L) (he1 : |e.1| ≤ 1)
    (he2 : |e.2| ≤ 1) (h1 : |c'.1 - c.1| + 1 < L) (h2 : |c'.2 - c.2| + 1 < L) :
    torusOf L c' z' = torusOf L c z + torusOf L e ez
      ↔ (c'.1 - c.1 = e.1 ∧ c'.2 - c.2 = e.2) ∧ z' = z + ez := by
  have b1 : |c'.1 - (c + e).1| < L := by
    rw [Prod.fst_add]
    have := abs_le.1 he1
    have := abs_lt.1 (lt_of_le_of_lt (le_add_of_nonneg_right zero_le_one) h1)
    have h1' := h1
    rw [abs_lt]
    rcases abs_cases (c'.1 - c.1) with ⟨e', _⟩ | ⟨e', _⟩ <;> rw [e'] at h1' <;>
      constructor <;> omega
  have b2 : |c'.2 - (c + e).2| < L := by
    rw [Prod.snd_add]
    have := abs_le.1 he2
    have h2' := h2
    rw [abs_lt]
    rcases abs_cases (c'.2 - c.2) with ⟨e', _⟩ | ⟨e', _⟩ <;> rw [e'] at h2' <;>
      constructor <;> omega
  rw [torusOf_add, torusOf_eq_iff _ _ b1 b2, Prod.fst_add, Prod.snd_add]
  constructor <;> rintro ⟨⟨p, q⟩, r⟩ <;> exact ⟨⟨by omega, by omega⟩, r⟩

variable {S : Type*}

/-- ★★★ **The torus's carrier between two plane points is the flat kernel of their
difference.** -/
theorem latticeDiracHam_torusOf (α : Fin 3 → Matrix S S ℂ) (β : Matrix S S ℂ)
    (J μ : ℝ) {c c' : ℤ × ℤ} (z z' : ZMod L) (s s' : S) (h1 : |c'.1 - c.1| + 1 < L)
    (h2 : |c'.2 - c.2| + 1 < L) :
    latticeDiracHam (L := L) α β J μ (torusOf L c z, s) (torusOf L c' z', s')
      = diracKernel α β J μ L (c' - c) z z' s s' := by
  have hp0 := torusOf_eq_add_iff (L := L) (c := c) (c' := c') (e := (1, 0)) z z' 0
    (by norm_num) (by norm_num) h1 h2
  have hm0 := torusOf_eq_add_iff (L := L) (c := c) (c' := c') (e := (-1, 0)) z z' 0
    (by norm_num) (by norm_num) h1 h2
  have hp1 := torusOf_eq_add_iff (L := L) (c := c) (c' := c') (e := (0, 1)) z z' 0
    (by norm_num) (by norm_num) h1 h2
  have hm1 := torusOf_eq_add_iff (L := L) (c := c) (c' := c') (e := (0, -1)) z z' 0
    (by norm_num) (by norm_num) h1 h2
  have hp2 := torusOf_eq_add_iff (L := L) (c := c) (c' := c') (e := (0, 0)) z z' 1
    (by norm_num) (by norm_num) h1 h2
  have hm2 := torusOf_eq_add_iff (L := L) (c := c) (c' := c') (e := (0, 0)) z z' (-1)
    (by norm_num) (by norm_num) h1 h2
  have heq : torusOf L c' z' = torusOf L c z
      ↔ (c'.1 - c.1 = 0 ∧ c'.2 - c.2 = 0) ∧ z' = z := by
    have := torusOf_eq_add_iff (L := L) (c := c) (c' := c') (e := (0, 0)) z z' 0
      (by norm_num) (by norm_num) h1 h2
    rwa [show torusOf L c z + torusOf L (0, 0) 0 = torusOf L c z by
      rw [torusOf_add, show c + ((0 : ℤ), (0 : ℤ)) = c from Prod.ext (add_zero _) (add_zero _),
        add_zero], add_zero] at this
  simp only [add_zero] at hp0 hm0 hp1 hm1
  rw [latticeDiracHam, Matrix.of_apply]
  simp only [Fin.sum_univ_three, sub_single_zero_eq, sub_single_one_eq, sub_single_two_eq]
  simp only [single_zero_eq, single_one_eq, single_two_eq, hp0, hm0, hp1, hm1, hp2, hm2, heq]
  simp only [diracKernel, diracPlaneStep, diracAxisPart, Prod.fst_sub, Prod.snd_sub,
    Matrix.add_apply]
  by_cases hA : c'.1 - c.1 = 1 ∧ c'.2 - c.2 = 0
  · by_cases hz : z' = z <;> simp [hA, hz, Matrix.smul_apply]
  by_cases hB : c'.1 - c.1 = -1 ∧ c'.2 - c.2 = 0
  · by_cases hz : z' = z <;> simp [hB, hz, Matrix.smul_apply]
  by_cases hC : c'.1 - c.1 = 0 ∧ c'.2 - c.2 = 1
  · by_cases hz : z' = z <;> simp [hC, hz, Matrix.smul_apply]
  by_cases hD : c'.1 - c.1 = 0 ∧ c'.2 - c.2 = -1
  · by_cases hz : z' = z <;> simp [hD, hz, Matrix.smul_apply]
  by_cases hE : c'.1 - c.1 = 0 ∧ c'.2 - c.2 = 0
  · by_cases hz : z' = z <;>
      simp [hE, hz, Matrix.smul_apply, Matrix.add_apply, ← sub_eq_add_neg]
  · simp [hA, hB, hC, hD, hE]

end CSD.RecordLayer

end
