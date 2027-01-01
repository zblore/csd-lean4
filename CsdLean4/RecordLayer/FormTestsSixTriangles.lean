/-
Copyright (c) 2026 Zayn Blore. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zayn Blore
-/
module

public import CsdLean4.RecordLayer.SixTrianglesOneFlow

/-!
# The eight tests of the form of six triangles

**Category:** 7-SigmaLayer (the record layer; the geometry half of records→spacetime). The
author's programme "Emergence of Lorentzian Spacetime and Relativistic Causality from
Sigma" (2026-12-31), item M5 of `specs/lorentzian-causality-programme.md` §7; BACKLOG #449,
#447. No new assumption.

**What was there.** `RecordLayer/FormFromTriangles.lean` builds the ten entries of a form on
`3 + 1` dimensions from the eighteen readings of six triangles (`gram6`) and says: "Of the
eighteen readings ten combinations are used ... Those eight agreements are tests of the
form. They are not stated here." `RecordLayer/ClockReadingSixTriangles.lean` says the same.
`RecordLayer/SixTrianglesOneFlow.lean` has the six readings of the one resting clock within
`42 Q` of each other, as a consequence of its bounds. So the form was a fit with nothing it
could fail.

**What is here.** The eight tests, stated.

* `formTestTT c T j` — the time entry from the triangle `j` less the time entry from the
  triangle `0` (five tests, `j = 1, …, 5`);
* `formTestTN a b T i` — the time–space entry of the oblique triangle `3 + i`, from its own
  readings, less the combination of the three axes' time–space entries that a form gives
  (three tests);
* ★★★ `formTests_of_bilinear` — **every symmetric bilinear form passes all eight exactly**:
  if the eighteen squared readings are the values of one form on the legs of the six
  triangles, the eight tests are zero. The form need not be the Minkowski one;
* ★★ `abs_formTestTT_le`, `abs_formTestTN_le` — readings within `δ` of `(4/5) T`, `(4/5) T`,
  `2 T` pass within `δ (4T + δ)/(2T²)` and `20 δ (4T + δ)/(9T²)`;
* `badA`, ★★★ `formTest_detects` — **the fit can fail**: readings whose form has the
  Minkowski time row, and whose sixth test is `3/20`. The form's entries do not use the
  oblique triangles' time–space readings, so the form cannot show it; the test does;
* ★★★ `torus_family_six_triangles_tests` — **in the one flow of thirteen clocks and
  thirty-six pointers, the readings pass the eight tests**: the five within `17/(1000 k)`,
  the three within `3/(40 k)`;
* `formTestSpace`, `gram6_seventh` — **a test of the space part**: the space entry of a
  seventh triangle, in the direction `(2, 2, −1)/3`, less the value the form of the six
  gives there;
* ★★★ `formTestSpace_of_bilinear` — every symmetric bilinear form passes it exactly;
  ★★ `abs_formTestSpace_le` — space entries within `η` of `−1` pass within `6 η`;
  `formTestSpace_detects` — readings that fail it;
* ★★★ `torus_family_seventh_direction_test` — **the family's triangle in the seventh
  direction passes**, within `5/(8 k)`: forty-two counts of forty-two runs.

## What this establishes

The form of six triangles is a fit of ten numbers to eighteen readings, and the eight
remaining combinations test whether the readings are those of any one quadratic form at
all. The tests are homogeneous in the readings: they do not use the unit `T`. The family's
readings pass them, within errors that fall as `1/k`.

## Exact scope

* **The family passes as a consequence of its bounds**: each reading is within `21 Q` of
  its Minkowski value, and the tests follow. No reading is shown to pass the tests that is
  not already known to be near the Minkowski value.
* **The eight tests are of the time row only.** The six space entries are fixed by six
  readings' combinations with nothing left over. The seventh direction gives one test of the
  space part; it is **forty-two separate runs**, not the one flow, whose arena has the six
  directions only. The bound `5/(8 k)` is weak: the tested entries are of size `1`.
* **The directions are the lattice's**, supplied: the three axes and `(2, 2, 1)/3`,
  `(2, 1, 2)/3`, `(1, 2, 2)/3`, and the legs' speed `3/5`.
* **`formTest_detects` is an example of readings**, not of a flow: no carrier of the corpus
  is shown to produce them.
* **The coordinates are the latent ones** (flow time and lattice axes), not coordinates
  fitted by the observers.

References: `specs/future-work.md` (records to spacetime); `specs/BACKLOG.md` #449, #447;
`specs/lorentzian-causality-programme.md` (§7 M5, §21);
`specs/unified-record-spacetime-plan.md` (UD-557, UD-559);
`RecordLayer/FormFromTriangles.lean` (`triTT`, `triTN`, `gram6`, `mink4`,
`triangle_form_entries`, `tri_entries_near`); `RecordLayer/SixTrianglesOneFlow.lean`
(`six_triangles_dir`, `torus_family_six_triangles_one_flow`, `sixTrianglesRun`,
`IsPtrCount`); `RecordLayer/ClockReadingSixTriangles.lean`
(`torus_family_form_of_six_triangles`).
-/

@[expose] public section

noncomputable section

open CSD.CV CSD.LF4 Projectivization Matrix.UnitaryGroup MeasureTheory NormedSpace Set
open scoped Manifold ContDiff Matrix Matrix.Norms.L2Operator LinearAlgebra.Projectivization
open scoped Topology Kronecker RealInnerProductSpace

namespace CSD.RecordLayer

/-! ### The tests -/

/-- **A test of the time entry**: the triangle `j` gives it again. -/
def formTestTT (c : Fin 6 → ℝ) (T : ℝ) (j : Fin 6) : ℝ := triTT (c j) T - triTT (c 0) T

/-- **The tests of the time–space entries**: each oblique triangle's own time–space entry
less the combination of the axes' that a form gives. -/
def formTestTN (a b : Fin 6 → ℝ) (T : ℝ) : Fin 3 → ℝ :=
  ![triTN (a 3) (b 3) T
      - (2 * triTN (a 0) (b 0) T + 2 * triTN (a 1) (b 1) T + triTN (a 2) (b 2) T) / 3,
    triTN (a 4) (b 4) T
      - (2 * triTN (a 0) (b 0) T + triTN (a 1) (b 1) T + 2 * triTN (a 2) (b 2) T) / 3,
    triTN (a 5) (b 5) T
      - (triTN (a 0) (b 0) T + 2 * triTN (a 1) (b 1) T + 2 * triTN (a 2) (b 2) T) / 3]

/-- The six directions from three vectors. -/
def sixVec {V : Type*} [AddCommGroup V] [Module ℝ V] (x y z : V) : Fin 6 → V :=
  ![x, y, z, (1 / 3 : ℝ) • (2 • x + 2 • y + z), (1 / 3 : ℝ) • (2 • x + y + 2 • z),
    (1 / 3 : ℝ) • (x + 2 • y + 2 • z)]

/-- ★★★ **Every symmetric bilinear form passes the eight tests exactly.** -/
theorem formTests_of_bilinear {V : Type*} [AddCommGroup V] [Module ℝ V]
    (B : V →ₗ[ℝ] V →ₗ[ℝ] ℝ) (hB : ∀ x y, B x y = B y x) {t x y z : V} {T : ℝ} (hT : T ≠ 0)
    {a b c : Fin 6 → ℝ}
    (ha : ∀ j, B (T • (t + (3 / 5 : ℝ) • sixVec x y z j)) (T • (t + (3 / 5 : ℝ) • sixVec x y z j))
      = a j ^ 2)
    (hb : ∀ j, B (T • (t - (3 / 5 : ℝ) • sixVec x y z j)) (T • (t - (3 / 5 : ℝ) • sixVec x y z j))
      = b j ^ 2)
    (hc : ∀ j, B (T • (t + (3 / 5 : ℝ) • sixVec x y z j) + T • (t - (3 / 5 : ℝ) • sixVec x y z j))
        (T • (t + (3 / 5 : ℝ) • sixVec x y z j) + T • (t - (3 / 5 : ℝ) • sixVec x y z j))
      = c j ^ 2) :
    (∀ j, formTestTT c T j = 0) ∧ ∀ i, formTestTN a b T i = 0 := by
  have h := fun j => triangle_form_entries B hB hT (ha j) (hb j) (hc j)
  refine ⟨fun j => ?_, fun i => ?_⟩
  · rw [formTestTT, ← (h j).1, ← (h 0).1, sub_self]
  · have e0 : B t x = triTN (a 0) (b 0) T := (h 0).2.2
    have e1 : B t y = triTN (a 1) (b 1) T := (h 1).2.2
    have e2 : B t z = triTN (a 2) (b 2) T := (h 2).2.2
    have e3 : B t ((1 / 3 : ℝ) • (2 • x + 2 • y + z)) = triTN (a 3) (b 3) T := (h 3).2.2
    have e4 : B t ((1 / 3 : ℝ) • (2 • x + y + 2 • z)) = triTN (a 4) (b 4) T := (h 4).2.2
    have e5 : B t ((1 / 3 : ℝ) • (x + 2 • y + 2 • z)) = triTN (a 5) (b 5) T := (h 5).2.2
    simp only [map_add, map_smul, smul_eq_mul, two_smul] at e3 e4 e5
    fin_cases i
    · show triTN (a 3) (b 3) T
          - (2 * triTN (a 0) (b 0) T + 2 * triTN (a 1) (b 1) T + triTN (a 2) (b 2) T) / 3 = 0
      rw [← e0, ← e1, ← e2, ← e3]
      ring
    · show triTN (a 4) (b 4) T
          - (2 * triTN (a 0) (b 0) T + triTN (a 1) (b 1) T + 2 * triTN (a 2) (b 2) T) / 3 = 0
      rw [← e0, ← e1, ← e2, ← e4]
      ring
    · show triTN (a 5) (b 5) T
          - (triTN (a 0) (b 0) T + 2 * triTN (a 1) (b 1) T + 2 * triTN (a 2) (b 2) T) / 3 = 0
      rw [← e0, ← e1, ← e2, ← e5]
      ring

/-! ### Readings near the Minkowski values pass -/

/-- ★★ The five tests of the time entry, for readings within `δ`. -/
theorem abs_formTestTT_le {c : Fin 6 → ℝ} {T δ : ℝ} (hT : 0 < T) (hδ : 0 ≤ δ)
    (hc : ∀ j, |c j - 2 * T| ≤ δ) (j : Fin 6) :
    |formTestTT c T j| ≤ δ * (4 * T + δ) / (2 * T ^ 2) := by
  have h4 : |(4 / 5 * T : ℝ) - 4 / 5 * T| ≤ δ := by simpa using hδ
  have h1 := abs_le.1 (tri_entries_near hT h4 h4 (hc j)).1
  have h0 := abs_le.1 (tri_entries_near hT h4 h4 (hc 0)).1
  have e : δ * (4 * T + δ) / (2 * T ^ 2) = 2 * (δ * (4 * T + δ) / (4 * T ^ 2)) := by
    field_simp
    ring
  rw [formTestTT, e, abs_le]
  constructor <;> linarith [h1.1, h1.2, h0.1, h0.2]

/-- ★★ The three tests of the time–space entries, for readings within `δ`. -/
theorem abs_formTestTN_le {a b : Fin 6 → ℝ} {T δ : ℝ} (hT : 0 < T) (hδ : 0 ≤ δ)
    (ha : ∀ j, |a j - 4 / 5 * T| ≤ δ) (hb : ∀ j, |b j - 4 / 5 * T| ≤ δ) (i : Fin 3) :
    |formTestTN a b T i| ≤ 20 * (δ * (4 * T + δ)) / (9 * T ^ 2) := by
  have h2 : |(2 * T : ℝ) - 2 * T| ≤ δ := by simpa using hδ
  have h := fun m => abs_le.1 (tri_entries_near hT (ha m) (hb m) h2).2.2
  obtain ⟨E, hE⟩ : ∃ E : ℝ, E = δ * (4 * T + δ) / T ^ 2 := ⟨_, rfl⟩
  have e3 : 5 * (δ * (4 * T + δ)) / (6 * T ^ 2) = 5 / 6 * E := by rw [hE]; field_simp
  have e4 : 20 * (δ * (4 * T + δ)) / (9 * T ^ 2) = 20 / 9 * E := by rw [hE]; field_simp
  simp only [e3] at h
  rw [e4]
  have n0 := h 0
  have n1 := h 1
  have n2 := h 2
  have n3 := h 3
  have n4 := h 4
  have n5 := h 5
  fin_cases i
  · show |triTN (a 3) (b 3) T
        - (2 * triTN (a 0) (b 0) T + 2 * triTN (a 1) (b 1) T + triTN (a 2) (b 2) T) / 3| ≤ _
    rw [abs_le]
    constructor <;> linarith [n0.1, n0.2, n1.1, n1.2, n2.1, n2.2, n3.1, n3.2]
  · show |triTN (a 4) (b 4) T
        - (2 * triTN (a 0) (b 0) T + triTN (a 1) (b 1) T + 2 * triTN (a 2) (b 2) T) / 3| ≤ _
    rw [abs_le]
    constructor <;> linarith [n0.1, n0.2, n1.1, n1.2, n2.1, n2.2, n4.1, n4.2]
  · show |triTN (a 5) (b 5) T
        - (triTN (a 0) (b 0) T + 2 * triTN (a 1) (b 1) T + 2 * triTN (a 2) (b 2) T) / 3| ≤ _
    rw [abs_le]
    constructor <;> linarith [n0.1, n0.2, n1.1, n1.2, n2.1, n2.2, n5.1, n5.2]

/-! ### The fit can fail -/

/-- Out readings with one oblique triangle's changed: `1` in place of `4/5`. -/
def badA : Fin 6 → ℝ := ![4 / 5, 4 / 5, 4 / 5, 1, 4 / 5, 4 / 5]

/-- ★★★ **Readings whose form has the Minkowski time row and that fail a test.** With the
unit `T = 1`: the time row of `gram6` is `(1, 0, 0, 0)`, and the first test of the
time–space entries is `3/20`. -/
theorem formTest_detects :
    (∀ i, gram6 badA (fun _ => 4 / 5) (fun _ => 2) 1 0 i = mink4 0 i)
      ∧ formTestTN badA (fun _ => 4 / 5) 1 0 = 3 / 20 := by
  refine ⟨fun i => ?_, ?_⟩
  · fin_cases i <;> (simp [gram6, mink4, badA, triTT, triTN]; try norm_num)
  · simp [formTestTN, badA, triTN]
    norm_num

/-! ### A test of the space part: a seventh direction -/

/-- **The test of the space part.** `q j` is the space entry `triQ` of the triangle `j` of
the six, `q₇` that of the triangle in the direction `(2, 2, −1)/3`; the form of the six
gives `2 q₃ − q₄ − q₅ + (q₀ + q₁ + 7 q₂)/9` there. -/
def formTestSpace (q : Fin 6 → ℝ) (q₇ : ℝ) : ℝ :=
  q₇ - (2 * q 3 - q 4 - q 5 + (q 0 + q 1 + 7 * q 2) / 9)

/-- The value subtracted is the value of the form of the six on `(2, 2, −1)/3`. -/
theorem gram6_seventh (a b c : Fin 6 → ℝ) (T : ℝ) :
    (4 * gram6 a b c T 1 1 + 4 * gram6 a b c T 2 2 + gram6 a b c T 3 3
        + 8 * gram6 a b c T 1 2 - 4 * gram6 a b c T 1 3 - 4 * gram6 a b c T 2 3) / 9
      = 2 * triQ (a 3) (b 3) (c 3) T - triQ (a 4) (b 4) (c 4) T - triQ (a 5) (b 5) (c 5) T
        + (triQ (a 0) (b 0) (c 0) T + triQ (a 1) (b 1) (c 1) T
          + 7 * triQ (a 2) (b 2) (c 2) T) / 9 := by
  simp only [gram6, Fin.isValue, Matrix.cons_val_one, Matrix.cons_val_zero, Matrix.cons_val]
  ring

/-- ★★★ **Every symmetric bilinear form passes the test of the space part exactly.** -/
theorem formTestSpace_of_bilinear {V : Type*} [AddCommGroup V] [Module ℝ V]
    (B : V →ₗ[ℝ] V →ₗ[ℝ] ℝ) (hB : ∀ x y, B x y = B y x) (x y z : V) :
    formTestSpace (fun j => B (sixVec x y z j) (sixVec x y z j))
      (B ((1 / 3 : ℝ) • (2 • x + 2 • y - z)) ((1 / 3 : ℝ) • (2 • x + 2 • y - z))) = 0 := by
  have h1 := hB y x
  have h2 := hB z x
  have h3 := hB z y
  simp only [formTestSpace, sixVec, Fin.isValue, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val, map_add, map_sub, map_smul, LinearMap.add_apply, LinearMap.sub_apply,
    LinearMap.smul_apply, smul_eq_mul, two_smul, h1, h2, h3]
  ring

/-- ★★ The test of the space part, for space entries within `η` of `−1`. -/
theorem abs_formTestSpace_le {q : Fin 6 → ℝ} {q₇ η : ℝ} (hq : ∀ j, |q j - -1| ≤ η)
    (hq₇ : |q₇ - -1| ≤ η) : |formTestSpace q q₇| ≤ 6 * η := by
  have h0 := abs_le.1 (hq 0)
  have h1 := abs_le.1 (hq 1)
  have h2 := abs_le.1 (hq 2)
  have h3 := abs_le.1 (hq 3)
  have h4 := abs_le.1 (hq 4)
  have h5 := abs_le.1 (hq 5)
  have h7 := abs_le.1 hq₇
  rw [formTestSpace, abs_le]
  constructor <;> linarith [h0.1, h0.2, h1.1, h1.2, h2.1, h2.2, h3.1, h3.2, h4.1, h4.2,
    h5.1, h5.2, h7.1, h7.2]

/-- Readings that fail the test of the space part: the six with the Minkowski value `−1`,
the seventh with `0`. -/
theorem formTestSpace_detects : formTestSpace (fun _ => -1) 0 = 1 := by
  simp [formTestSpace]
  norm_num

end CSD.RecordLayer

/-! ### The family's readings pass, in the one flow -/

namespace CSD.RecordLayer

variable {L : ℕ} [NeZero L]

set_option maxHeartbeats 800000 in
/-- ★★★ **In the one flow of thirteen clocks and thirty-six pointers, the readings pass the
eight tests.** The family and the starts of `torus_family_six_triangles_one_flow`. With the
readings `a i`, `b i`, `c i` of the triangle `i` (differences of tick counts times the rest
tick) and `T = 2560 Q k`: the five tests of the time entry are within `17/(1000 k)` of zero
and the three tests of the time–space entries within `3/(40 k)`. -/
theorem torus_family_six_triangles_tests {Q k : ℕ} (hk : 1 ≤ k) (hQ : 10 ^ 40 * k ^ 8 ≤ Q)
    (hL : L = 65536 * Q * k) {N : ℕ} (e : ThirteenIdx L ≃ Fin (N + 1))
    {tAp tCp tAq tBq tBs tCs : ℝ}
    (hAp : |tAp - 1000 * (Q : ℝ) * k| ≤ 1000 * Q * k / (4600 * k))
    (hCp : |tCp - 1000 * (Q : ℝ) * k| ≤ 1000 * Q * k / (4600 * k))
    (hAq : |tAq - 3560 * (Q : ℝ) * k| ≤ 3560 * Q * k / (35000 * k))
    (hBq : |tBq - 3560 * (Q : ℝ) * k| ≤ 3560 * Q * k / (35000 * k))
    (hBs : |tBs - 6120 * (Q : ℝ) * k| ≤ 6120 * Q * k / (32500 * k))
    (hCs : |tCs - 6120 * (Q : ℝ) * k| ≤ 6120 * Q * k / (32500 * k))
    (θ : ℕ → KTorus) (hθ : ∀ j, NearStart (1 / (2 * 10 ^ 12 * (k : ℝ) ^ 2)) (θ j))
    (V : Matrix.unitaryGroup (ThirteenIdx L) ℂ)
    (hV : ‖V.val - 1‖ ≤ 1 / (5 * 10 ^ 6 * (k : ℝ))) :
    ∃ N0 N1 N2 N3 N4 N5 : Fin 6 → ℕ,
      (∀ i : Fin 6,
        IsPtrCount (sixTrianglesRun hk hQ hL e V θ) ⟨6 * i + 0, by omega⟩ tAp (N0 i)
        ∧ IsPtrCount (sixTrianglesRun hk hQ hL e V θ) ⟨6 * i + 1, by omega⟩ tCp (N1 i)
        ∧ IsPtrCount (sixTrianglesRun hk hQ hL e V θ) ⟨6 * i + 2, by omega⟩ tAq (N2 i)
        ∧ IsPtrCount (sixTrianglesRun hk hQ hL e V θ) ⟨6 * i + 3, by omega⟩ tBq (N3 i)
        ∧ IsPtrCount (sixTrianglesRun hk hQ hL e V θ) ⟨6 * i + 4, by omega⟩ tBs (N4 i)
        ∧ IsPtrCount (sixTrianglesRun hk hQ hL e V θ) ⟨6 * i + 5, by omega⟩ tCs (N5 i))
      ∧ (∀ j : Fin 6,
          |formTestTT
              (fun i => (N5 i : ℝ) * (2 * Real.pi / (16 / (Q : ℝ)))
                - (N1 i : ℝ) * (2 * Real.pi / (16 / (Q : ℝ))))
              (2560 * (Q : ℝ) * k) j| ≤ 17 / (1000 * (k : ℝ)))
      ∧ (∀ i : Fin 3,
          |formTestTN
              (fun i => (N2 i : ℝ) * (2 * Real.pi / (16 / (Q : ℝ)))
                - (N0 i : ℝ) * (2 * Real.pi / (16 / (Q : ℝ))))
              (fun i => (N4 i : ℝ) * (2 * Real.pi / (16 / (Q : ℝ)))
                - (N3 i : ℝ) * (2 * Real.pi / (16 / (Q : ℝ))))
              (2560 * (Q : ℝ) * k) i| ≤ 3 / (40 * (k : ℝ))) := by
  have hk1 : (1 : ℝ) ≤ k := by exact_mod_cast hk
  have hk0 : (0 : ℝ) < k := by linarith
  have hQr : (10 : ℝ) ^ 40 * (k : ℝ) ^ 8 ≤ Q := by exact_mod_cast hQ
  have hQ0 : (0 : ℝ) < Q := lt_of_lt_of_le (by positivity) hQr
  have hT : (0 : ℝ) < 2560 * (Q : ℝ) * k := by positivity
  have hδ : (0 : ℝ) ≤ 21 * Q := by positivity
  have hQ2 : (0 : ℝ) < (Q : ℝ) ^ 2 := by positivity
  choose N0 N1 N2 N3 N4 N5 hN using fun i : Fin 6 =>
    six_triangles_dir hk hQ hL e hAp hCp hAq hBq hBs hCs θ hθ V hV i
  refine ⟨N0, N1, N2, N3, N4, N5,
    fun i => ⟨(hN i).1, (hN i).2.1, (hN i).2.2.1, (hN i).2.2.2.1, (hN i).2.2.2.2.1,
      (hN i).2.2.2.2.2.1⟩, fun j => ?_, fun i => ?_⟩
  · refine (abs_formTestTT_le (δ := 21 * Q) hT hδ
      (fun i => (hN i).2.2.2.2.2.2.2.2) j).trans ?_
    rw [div_le_div_iff₀ (by positivity) (by positivity)]
    have e1 : 21 * (Q : ℝ) * (4 * (2560 * (Q : ℝ) * k) + 21 * Q) * (1000 * k)
        = (Q : ℝ) ^ 2 * (215040000 * (k : ℝ) ^ 2 + 441000 * k) := by ring
    have e2 : 17 * (2 * (2560 * (Q : ℝ) * k) ^ 2) = (Q : ℝ) ^ 2 * (222822400 * (k : ℝ) ^ 2) := by
      ring
    rw [e1, e2]
    exact mul_le_mul_of_nonneg_left (by nlinarith) hQ2.le
  · refine (abs_formTestTN_le (δ := 21 * Q) hT hδ
      (fun i => (hN i).2.2.2.2.2.2.1.trans (by linarith))
      (fun i => (hN i).2.2.2.2.2.2.2.1.trans (by linarith)) i).trans ?_
    rw [div_le_div_iff₀ (by positivity) (by positivity)]
    have e1 : 20 * (21 * (Q : ℝ) * (4 * (2560 * (Q : ℝ) * k) + 21 * Q)) * (40 * k)
        = (Q : ℝ) ^ 2 * (172032000 * (k : ℝ) ^ 2 + 352800 * k) := by ring
    have e2 : 3 * (9 * (2560 * (Q : ℝ) * k) ^ 2) = (Q : ℝ) ^ 2 * (176947200 * (k : ℝ) ^ 2) := by
      ring
    rw [e1, e2]
    exact mul_le_mul_of_nonneg_left (by nlinarith) hQ2.le

/-! ### The seventh direction, from the family's runs -/

/-- The seventh direction, `(2, 2, −1)`, of length `3`. -/
def seventhDir : Fin 3 → ℤ := ![2, 2, -1]

theorem seventhDir_sq : ∑ l, ((seventhDir l : ℤ) : ℝ) ^ 2 = 9 := by
  simp [seventhDir, Fin.sum_univ_three]
  norm_num

theorem seventhDir_two : 2 ≤ |((seventhDir 0 : ℤ) : ℝ)| := by
  simp [seventhDir]

set_option maxHeartbeats 800000 in
/-- ★★★ **The family's triangle in the seventh direction passes the test of the space
part.** For every member of the family there are the thirty-six counts of the six triangles
and the six counts of the triangle in the direction `(2, 2, −1)`, each of its own run, such
that the seventh triangle's space entry is within `5/(8 k)` of the value the form of the six
gives in that direction. -/
theorem torus_family_seventh_direction_test {m n : ℕ} {Q k : ℕ} (hk : 1 ≤ k)
    (hQ : 10 ^ 40 * k ^ 8 ≤ Q) (hL : L = 65536 * Q * k)
    (e₁ : ((Fin 3 → ZMod L) × (Fin 2 × Fin 2)) × Fin 2 ≃ Fin (m + 1))
    (e₂ : ((Fin 3 → ZMod L) × (Fin 2 × Fin 2)) × Fin 2 ≃ Fin (n + 1))
    {tAp tCp tAq tBq tBs tCs : ℝ}
    (hAp : |tAp - 1000 * (Q : ℝ) * k| ≤ 1000 * Q * k / (4600 * k))
    (hCp : |tCp - 1000 * (Q : ℝ) * k| ≤ 1000 * Q * k / (4600 * k))
    (hAq : |tAq - 3560 * (Q : ℝ) * k| ≤ 3560 * Q * k / (35000 * k))
    (hBq : |tBq - 3560 * (Q : ℝ) * k| ≤ 3560 * Q * k / (35000 * k))
    (hBs : |tBs - 6120 * (Q : ℝ) * k| ≤ 6120 * Q * k / (32500 * k))
    (hCs : |tCs - 6120 * (Q : ℝ) * k| ≤ 6120 * Q * k / (32500 * k)) :
    ∃ (NAp NCp NAq NBq NBs NCs : Fin 6 → ℕ) (MAp MCp MAq MBq MBs MCs : ℕ),
      (∀ j, IsDirTriangle hk hQ hL e₁ e₂ (sixDir j) tAp tCp tAq tBq tBs tCs
        (NAp j) (NCp j) (NAq j) (NBq j) (NBs j) (NCs j))
      ∧ IsDirTriangle hk hQ hL e₁ e₂ seventhDir tAp tCp tAq tBq tBs tCs MAp MCp MAq MBq MBs MCs
      ∧ |formTestSpace
            (fun j => triQ
              ((NAq j : ℝ) * (2 * Real.pi / (16 / (Q : ℝ)))
                - (NAp j : ℝ) * (2 * Real.pi / (16 / (Q : ℝ))))
              ((NBs j : ℝ) * (2 * Real.pi / (16 / (Q : ℝ)))
                - (NBq j : ℝ) * (2 * Real.pi / (16 / (Q : ℝ))))
              ((NCs j : ℝ) * (2 * Real.pi / (16 / (Q : ℝ)))
                - (NCp j : ℝ) * (2 * Real.pi / (16 / (Q : ℝ))))
              (2560 * (Q : ℝ) * k))
            (triQ
              ((MAq : ℝ) * (2 * Real.pi / (16 / (Q : ℝ)))
                - (MAp : ℝ) * (2 * Real.pi / (16 / (Q : ℝ))))
              ((MBs : ℝ) * (2 * Real.pi / (16 / (Q : ℝ)))
                - (MBq : ℝ) * (2 * Real.pi / (16 / (Q : ℝ))))
              ((MCs : ℝ) * (2 * Real.pi / (16 / (Q : ℝ)))
                - (MCp : ℝ) * (2 * Real.pi / (16 / (Q : ℝ))))
              (2560 * (Q : ℝ) * k))| ≤ 5 / (8 * (k : ℝ)) := by
  have hk1 : (1 : ℝ) ≤ k := by exact_mod_cast hk
  have hk0 : (0 : ℝ) < k := by linarith
  have hQr : (10 : ℝ) ^ 40 * (k : ℝ) ^ 8 ≤ Q := by exact_mod_cast hQ
  have hQ0 : (0 : ℝ) < Q := lt_of_lt_of_le (by positivity) hQr
  have hT : (0 : ℝ) < 2560 * (Q : ℝ) * k := by positivity
  have hQ2 : (0 : ℝ) < (Q : ℝ) ^ 2 := by positivity
  choose NAp NCp NAq NBq NBs NCs hN using fun j : Fin 6 =>
    torus_dir_triangle_readings hk hQ hL (sixDir_sq j) (sixAxis_two j) e₁ e₂ hAp hCp hAq hBq
      hBs hCs
  obtain ⟨MAp, MCp, MAq, MBq, MBs, MCs, hM⟩ :=
    torus_dir_triangle_readings hk hQ hL seventhDir_sq seventhDir_two e₁ e₂ hAp hCp hAq hBq
      hBs hCs
  refine ⟨NAp, NCp, NAq, NBq, NBs, NCs, MAp, MCp, MAq, MBq, MBs, MCs, fun j => (hN j).1,
    hM.1, ?_⟩
  have hq : ∀ j, _ := fun j => (tri_entries_near (δ := 19 * Q) hT
    ((hN j).2.1.trans (by linarith)) ((hN j).2.2.1.trans (by linarith)) (hN j).2.2.2).2.1
  have hq₇ := (tri_entries_near (δ := 19 * Q) hT
    (hM.2.1.trans (by linarith)) (hM.2.2.1.trans (by linarith)) hM.2.2.2).2.1
  refine (abs_formTestSpace_le hq hq₇).trans ?_
  rw [show 6 * (125 * (19 * (Q : ℝ) * (4 * (2560 * (Q : ℝ) * k) + 19 * Q))
        / (36 * (2560 * (Q : ℝ) * k) ^ 2))
      = 125 * (19 * (Q : ℝ) * (4 * (2560 * (Q : ℝ) * k) + 19 * Q))
        / (6 * (2560 * (Q : ℝ) * k) ^ 2) by ring,
    div_le_div_iff₀ (by positivity) (by positivity)]
  have e1 : 125 * (19 * (Q : ℝ) * (4 * (2560 * (Q : ℝ) * k) + 19 * Q)) * (8 * k)
      = (Q : ℝ) ^ 2 * (194560000 * (k : ℝ) ^ 2 + 361000 * k) := by ring
  have e2 : 5 * (6 * (2560 * (Q : ℝ) * k) ^ 2) = (Q : ℝ) ^ 2 * (196608000 * (k : ℝ) ^ 2) := by
    ring
  rw [e1, e2]
  exact mul_le_mul_of_nonneg_left (by nlinarith) hQ2.le

end CSD.RecordLayer

end
