/-
Copyright (c) 2026 Zayn Blore. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zayn Blore
-/
module

public import CsdLean4.RecordLayer.TriangleVelocityFamily
public import CsdLean4.RecordLayer.FormFromTriangles

/-!
# A Lorentzian form on `3 + 1` dimensions from the tick counts of six triangles

**Category:** 7-SigmaLayer (the record layer; the geometry half of records→spacetime).
BACKLOG #447 (work packages 1 and 2; the edge N8 → N9 of
`specs/operational-spacetime-architecture.md` in `3 + 1`), towards #298 and #446. No new
assumption.

`torus_family_triangle_dir` gives a triangle of readings in every lattice direction of length
`3`. Six of them, along the three axes and along `(2, 2, 1)/3`, `(2, 1, 2)/3`, `(1, 2, 2)/3`,
give the ten entries of a symmetric form on `3 + 1` dimensions (`gram6`,
`RecordLayer/FormFromTriangles.lean`), with the one speed of the family.

* `IsDirTriangle` — the six gate-read counts of the triangle in a direction;
* ★★ `torus_dir_triangle_readings` — the triangle's three readings against numbers: within
  `15 Q`, `16 Q`, `19 Q` of `(4/5) T`, `(4/5) T`, `2T`, `T = 2560 Q k`;
* `sixDir`, `sixAxis`, `sixDir_sq`, `sixAxis_two` — the six directions;
* ★★★ `torus_family_form_of_six_triangles` — **there are thirty-six tick counts, six in each of
  the six directions, such that every entry of the form of the eighteen readings is within
  `21/(50 k)` of the Minkowski entry, and for `k ≥ 2` the form is positive on the time axis and
  negative on every nonzero vector orthogonal to it: signature `(1, 3)`.**

## Exact scope

* **Thirty-six runs.** Each count is a count of its own flow with one pointer, on the fibre
  where the profiles vanish; the six triangles are not in one flow, and nothing in a flow says
  that the resting clock of one triangle is that of another.
* **The form is in the unit `T = 2560 Q k` of time and of length**, with the limiting speed `1`
  and the legs' speed `3/5` supplied; the rest tick is supplied. The comparison is with the
  Minkowski entries, not with a form obtained from weaker conditions.
* **The signature needs `k ≥ 2`**: at `k = 1` the bound `21/50` on the entries is above the
  `1/3` of `form4_lorentzian_of_near`.
* **Ten of the eighteen readings' combinations are used.** The six resting readings and the
  three oblique triangles' time entries give eight more values of entries already fixed; their
  agreement is a test of the form and is not stated here.
* **One speed.** The directions are six of the thirty of length `3`.

References: `specs/BACKLOG.md` #447, #446, #298; `specs/operational-spacetime-architecture.md`
(N8, N9); `RecordLayer/TriangleVelocityFamily.lean` (`torus_family_triangle_dir`, `dirLo`);
`RecordLayer/FormFromTriangles.lean` (`gram6`, `abs_gram6_sub_le`,
`form4_lorentzian_of_near`); `RecordLayer/ClockReadingTriangleForm.lean`
(`torus_family_triangle_form`, the plane); `specs/future-work.md`.
-/

@[expose] public section

noncomputable section

open CSD.CV CSD.LF4 Projectivization Matrix.UnitaryGroup MeasureTheory NormedSpace Set
open scoped Manifold ContDiff Matrix Matrix.Norms.L2Operator LinearAlgebra.Projectivization
open scoped Topology Kronecker RealInnerProductSpace

namespace CSD.RecordLayer

section Run

variable {L : ℕ} [NeZero L] {a b : ℕ}

/-- **The six gate-read counts of the triangle in the direction `d/3`.** -/
def IsDirTriangle {Q k : ℕ} (hk : 1 ≤ k) (hQ : 10 ^ 40 * k ^ 8 ≤ Q) (hL : L = 65536 * Q * k)
    (e₁ : ((Fin 3 → ZMod L) × (Fin 2 × Fin 2)) × Fin 2 ≃ Fin (a + 1))
    (e₂ : ((Fin 3 → ZMod L) × (Fin 2 × Fin 2)) × Fin 2 ≃ Fin (b + 1)) (d : Fin 3 → ℤ)
    (tAp tCp tAq tBq tBs tCs : ℝ) (NAp NCp NAq NBq NBs NCs : ℕ) : Prop :=
  IsMeetCount hk hQ hL e₁ e₂ 0 (dirLo Q d) (fun l => -800 * d l) tAp NAp
    ∧ IsMeetCount hk hQ hL e₁ e₂ (dirLo Q d) 0 (fun l => 800 * d l) tCp NCp
    ∧ IsMeetCount hk hQ hL e₁ e₂ (dirLo Q (-d)) (dirLo Q d) (fun l => -5696 * d l) tAq NAq
    ∧ IsMeetCount hk hQ hL e₁ e₂ (dirLo Q d) (dirLo Q (-d)) (fun l => 5696 * d l) tBq NBq
    ∧ IsMeetCount hk hQ hL e₁ e₂ 0 (dirLo Q (-d)) (fun l => 4896 * d l) tBs NBs
    ∧ IsMeetCount hk hQ hL e₁ e₂ (dirLo Q (-d)) 0 (fun l => -4896 * d l) tCs NCs

/-- ★★ **The triangle's three readings in a direction, against numbers.** With `T = 2560 Q k`:
the moving clock's reading is within `15 Q` of `(4/5) T`, the returning clock's within `16 Q`
of `(4/5) T`, and the resting clock's within `19 Q` of `2T`. -/
theorem torus_dir_triangle_readings {Q k : ℕ} (hk : 1 ≤ k) (hQ : 10 ^ 40 * k ^ 8 ≤ Q)
    (hL : L = 65536 * Q * k) {d : Fin 3 → ℤ} (hd : ∑ l, ((d l : ℤ) : ℝ) ^ 2 = 9) {i₀ : Fin 3}
    (hi₀ : 2 ≤ |((d i₀ : ℤ) : ℝ)|)
    (e₁ : ((Fin 3 → ZMod L) × (Fin 2 × Fin 2)) × Fin 2 ≃ Fin (a + 1))
    (e₂ : ((Fin 3 → ZMod L) × (Fin 2 × Fin 2)) × Fin 2 ≃ Fin (b + 1))
    {tAp tCp tAq tBq tBs tCs : ℝ}
    (hAp : |tAp - 1000 * (Q : ℝ) * k| ≤ 1000 * Q * k / (4600 * k))
    (hCp : |tCp - 1000 * (Q : ℝ) * k| ≤ 1000 * Q * k / (4600 * k))
    (hAq : |tAq - 3560 * (Q : ℝ) * k| ≤ 3560 * Q * k / (35000 * k))
    (hBq : |tBq - 3560 * (Q : ℝ) * k| ≤ 3560 * Q * k / (35000 * k))
    (hBs : |tBs - 6120 * (Q : ℝ) * k| ≤ 6120 * Q * k / (32500 * k))
    (hCs : |tCs - 6120 * (Q : ℝ) * k| ≤ 6120 * Q * k / (32500 * k)) :
    ∃ NAp NCp NAq NBq NBs NCs : ℕ,
      IsDirTriangle hk hQ hL e₁ e₂ d tAp tCp tAq tBq tBs tCs NAp NCp NAq NBq NBs NCs
      ∧ |((NAq : ℝ) * (2 * Real.pi / (16 / (Q : ℝ))) - (NAp : ℝ) * (2 * Real.pi / (16 / (Q : ℝ))))
            - 4 / 5 * (2560 * (Q : ℝ) * k)| ≤ (15 : ℝ) * Q
      ∧ |((NBs : ℝ) * (2 * Real.pi / (16 / (Q : ℝ))) - (NBq : ℝ) * (2 * Real.pi / (16 / (Q : ℝ))))
            - 4 / 5 * (2560 * (Q : ℝ) * k)| ≤ (16 : ℝ) * Q
      ∧ |((NCs : ℝ) * (2 * Real.pi / (16 / (Q : ℝ))) - (NCp : ℝ) * (2 * Real.pi / (16 / (Q : ℝ))))
            - 2 * (2560 * (Q : ℝ) * k)| ≤ (19 : ℝ) * Q := by
  have hk1 : (1 : ℝ) ≤ k := by exact_mod_cast hk
  have hQr : (10 : ℝ) ^ 40 * (k : ℝ) ^ 8 ≤ Q := by exact_mod_cast hQ
  have hQ0 : (0 : ℝ) < Q := lt_of_lt_of_le (by positivity) hQr
  have hT : (0 : ℝ) < 2560 * (Q : ℝ) * k := by positivity
  have hn : ‖(1 : ℝ)‖ = 1 := norm_one
  have hpq : ((2560 * (Q : ℝ) * k, (2560 * (Q : ℝ) * k) • ((3 / 5 : ℝ) • (1 : ℝ))) : ℝ × ℝ)
      - (0 : ℝ × ℝ)
      = (2560 * (Q : ℝ) * k, (2560 * (Q : ℝ) * k) • ((3 / 5 : ℝ) • (1 : ℝ))) := sub_zero _
  have hqs : ((2560 * (Q : ℝ) * k, (2560 * (Q : ℝ) * k) • ((3 / 5 : ℝ) • (1 : ℝ)))
        + (2560 * (Q : ℝ) * k, (2560 * (Q : ℝ) * k) • (-((3 / 5 : ℝ) • (1 : ℝ)))) : ℝ × ℝ)
      - (2560 * (Q : ℝ) * k, (2560 * (Q : ℝ) * k) • ((3 / 5 : ℝ) • (1 : ℝ)))
      = (2560 * (Q : ℝ) * k, (2560 * (Q : ℝ) * k) • (-((3 / 5 : ℝ) • (1 : ℝ)))) :=
    add_sub_cancel_left _ _
  obtain ⟨NAp, NCp, NAq, NBq, NBs, NCs, h1, h2, h3, h4, h5, h6, b1, b2, b3, -⟩ :=
    torus_family_triangle_dir hk hQ hL hd hi₀ e₁ e₂ hAp hCp hAq hBq hBs hCs hn hpq hqs
  have hu : ‖(3 / 5 : ℝ) • (1 : ℝ)‖ = 3 / 5 := by
    rw [norm_smul, hn, mul_one, Real.norm_eq_abs, abs_of_pos (by norm_num)]
  have pA := properTime_worldline ((3 / 5 : ℝ) • (1 : ℝ)) hT.le
  have pB := properTime_worldline (-((3 / 5 : ℝ) • (1 : ℝ))) hT.le
  have pC := properTime_out_back hT.le hpq hqs
  rw [hu, sqrt_one_sub_three_fifths_sq] at pA
  rw [norm_neg, hu, sqrt_one_sub_three_fifths_sq] at pB
  rw [hpq, pA] at b1
  rw [hqs, pB] at b2
  rw [pC] at b3
  exact ⟨NAp, NCp, NAq, NBq, NBs, NCs, ⟨h1, h2, h3, h4, h5, h6⟩, b1, b2, b3⟩

/-- **The six directions**: the three axes and `(2, 2, 1)`, `(2, 1, 2)`, `(1, 2, 2)`. -/
def sixDir : Fin 6 → Fin 3 → ℤ :=
  ![![3, 0, 0], ![0, 3, 0], ![0, 0, 3], ![2, 2, 1], ![2, 1, 2], ![1, 2, 2]]

/-- For each of the six directions an axis on which it is at least `2`. -/
def sixAxis : Fin 6 → Fin 3 := ![0, 1, 2, 0, 0, 1]

theorem sixDir_sq (j : Fin 6) : ∑ l, ((sixDir j l : ℤ) : ℝ) ^ 2 = 9 := by
  fin_cases j <;> simp [sixDir, Fin.sum_univ_three] <;> norm_num

theorem sixAxis_two (j : Fin 6) : 2 ≤ |((sixDir j (sixAxis j) : ℤ) : ℝ)| := by
  fin_cases j <;> simp [sixDir, sixAxis] <;> norm_num

set_option maxHeartbeats 800000 in
/-- ★★★ **A Lorentzian form on `3 + 1` dimensions from thirty-six tick counts.** The family
`k ≥ 1`, `L = 65536 Q k`, `Q ≥ 10⁴⁰ k⁸`, `T = 2560 Q k`. For each of the six directions `sixDir j`
there are the six gate-read counts of its triangle such that, with the readings
`a j = (N_A(q) − N_A(p))`, `b j = (N_B(s) − N_B(q))`, `c j = (N_C(s) − N_C(p))` times the rest
tick `2π/(16/Q)`: every entry of the form `gram6 a b c T` is within `21/(50 k)` of the Minkowski
entry; and for `k ≥ 2` the form is positive on the time axis and negative on every nonzero
vector orthogonal to the time axis. -/
theorem torus_family_form_of_six_triangles {Q k : ℕ} (hk : 1 ≤ k) (hQ : 10 ^ 40 * k ^ 8 ≤ Q)
    (hL : L = 65536 * Q * k)
    (e₁ : ((Fin 3 → ZMod L) × (Fin 2 × Fin 2)) × Fin 2 ≃ Fin (a + 1))
    (e₂ : ((Fin 3 → ZMod L) × (Fin 2 × Fin 2)) × Fin 2 ≃ Fin (b + 1))
    {tAp tCp tAq tBq tBs tCs : ℝ}
    (hAp : |tAp - 1000 * (Q : ℝ) * k| ≤ 1000 * Q * k / (4600 * k))
    (hCp : |tCp - 1000 * (Q : ℝ) * k| ≤ 1000 * Q * k / (4600 * k))
    (hAq : |tAq - 3560 * (Q : ℝ) * k| ≤ 3560 * Q * k / (35000 * k))
    (hBq : |tBq - 3560 * (Q : ℝ) * k| ≤ 3560 * Q * k / (35000 * k))
    (hBs : |tBs - 6120 * (Q : ℝ) * k| ≤ 6120 * Q * k / (32500 * k))
    (hCs : |tCs - 6120 * (Q : ℝ) * k| ≤ 6120 * Q * k / (32500 * k)) :
    ∃ NAp NCp NAq NBq NBs NCs : Fin 6 → ℕ,
      (∀ j, IsDirTriangle hk hQ hL e₁ e₂ (sixDir j) tAp tCp tAq tBq tBs tCs
        (NAp j) (NCp j) (NAq j) (NBq j) (NBs j) (NCs j))
      ∧ (∀ i i' : Fin 4,
          |gram6
              (fun j => (NAq j : ℝ) * (2 * Real.pi / (16 / (Q : ℝ)))
                - (NAp j : ℝ) * (2 * Real.pi / (16 / (Q : ℝ))))
              (fun j => (NBs j : ℝ) * (2 * Real.pi / (16 / (Q : ℝ)))
                - (NBq j : ℝ) * (2 * Real.pi / (16 / (Q : ℝ))))
              (fun j => (NCs j : ℝ) * (2 * Real.pi / (16 / (Q : ℝ)))
                - (NCp j : ℝ) * (2 * Real.pi / (16 / (Q : ℝ))))
              (2560 * (Q : ℝ) * k) i i' - mink4 i i'| ≤ 21 / (50 * (k : ℝ)))
      ∧ (2 ≤ k →
          0 < form4 (gram6
              (fun j => (NAq j : ℝ) * (2 * Real.pi / (16 / (Q : ℝ)))
                - (NAp j : ℝ) * (2 * Real.pi / (16 / (Q : ℝ))))
              (fun j => (NBs j : ℝ) * (2 * Real.pi / (16 / (Q : ℝ)))
                - (NBq j : ℝ) * (2 * Real.pi / (16 / (Q : ℝ))))
              (fun j => (NCs j : ℝ) * (2 * Real.pi / (16 / (Q : ℝ)))
                - (NCp j : ℝ) * (2 * Real.pi / (16 / (Q : ℝ))))
              (2560 * (Q : ℝ) * k)) (Pi.single 0 1) (Pi.single 0 1)
          ∧ ∀ w : Fin 4 → ℝ, w ≠ 0 →
            form4 (gram6
              (fun j => (NAq j : ℝ) * (2 * Real.pi / (16 / (Q : ℝ)))
                - (NAp j : ℝ) * (2 * Real.pi / (16 / (Q : ℝ))))
              (fun j => (NBs j : ℝ) * (2 * Real.pi / (16 / (Q : ℝ)))
                - (NBq j : ℝ) * (2 * Real.pi / (16 / (Q : ℝ))))
              (fun j => (NCs j : ℝ) * (2 * Real.pi / (16 / (Q : ℝ)))
                - (NCp j : ℝ) * (2 * Real.pi / (16 / (Q : ℝ))))
              (2560 * (Q : ℝ) * k)) w (Pi.single 0 1) = 0 →
            form4 (gram6
              (fun j => (NAq j : ℝ) * (2 * Real.pi / (16 / (Q : ℝ)))
                - (NAp j : ℝ) * (2 * Real.pi / (16 / (Q : ℝ))))
              (fun j => (NBs j : ℝ) * (2 * Real.pi / (16 / (Q : ℝ)))
                - (NBq j : ℝ) * (2 * Real.pi / (16 / (Q : ℝ))))
              (fun j => (NCs j : ℝ) * (2 * Real.pi / (16 / (Q : ℝ)))
                - (NCp j : ℝ) * (2 * Real.pi / (16 / (Q : ℝ))))
              (2560 * (Q : ℝ) * k)) w w < 0) := by
  have hk1 : (1 : ℝ) ≤ k := by exact_mod_cast hk
  have hk0 : (0 : ℝ) < k := by linarith
  have hQr : (10 : ℝ) ^ 40 * (k : ℝ) ^ 8 ≤ Q := by exact_mod_cast hQ
  have hQ0 : (0 : ℝ) < Q := lt_of_lt_of_le (by positivity) hQr
  have hT : (0 : ℝ) < 2560 * (Q : ℝ) * k := by positivity
  choose NAp NCp NAq NBq NBs NCs hN using fun j : Fin 6 =>
    torus_dir_triangle_readings hk hQ hL (sixDir_sq j) (sixAxis_two j) e₁ e₂ hAp hCp hAq hBq
      hBs hCs
  have hent : ∀ i i' : Fin 4,
      |gram6
          (fun j => (NAq j : ℝ) * (2 * Real.pi / (16 / (Q : ℝ)))
            - (NAp j : ℝ) * (2 * Real.pi / (16 / (Q : ℝ))))
          (fun j => (NBs j : ℝ) * (2 * Real.pi / (16 / (Q : ℝ)))
            - (NBq j : ℝ) * (2 * Real.pi / (16 / (Q : ℝ))))
          (fun j => (NCs j : ℝ) * (2 * Real.pi / (16 / (Q : ℝ)))
            - (NCp j : ℝ) * (2 * Real.pi / (16 / (Q : ℝ))))
          (2560 * (Q : ℝ) * k) i i' - mink4 i i'| ≤ 21 / (50 * (k : ℝ)) := by
    intro i i'
    refine (abs_gram6_sub_le (δ := 19 * Q) hT
      (fun j => (hN j).2.1.trans (by linarith))
      (fun j => (hN j).2.2.1.trans (by linarith))
      (fun j => (hN j).2.2.2) i i').trans ?_
    rw [div_le_div_iff₀ (by positivity) (by positivity)]
    have hQ2 : (0 : ℝ) < (Q : ℝ) ^ 2 := by positivity
    have e : 14 * (19 * (Q : ℝ) * (4 * (2560 * (Q : ℝ) * k) + 19 * Q)) * (50 * k)
        = (Q : ℝ) ^ 2 * (136192000 * (k : ℝ) ^ 2 + 252700 * k) := by ring
    have e2 : 21 * (2560 * (Q : ℝ) * k) ^ 2 = (Q : ℝ) ^ 2 * (137625600 * (k : ℝ) ^ 2) := by ring
    rw [e, e2]
    exact mul_le_mul_of_nonneg_left (by nlinarith) hQ2.le
  refine ⟨NAp, NCp, NAq, NBq, NBs, NCs, fun j => (hN j).1, hent, fun hk2 => ?_⟩
  have hk2r : (2 : ℝ) ≤ k := by exact_mod_cast hk2
  refine form4_lorentzian_of_near (ε := 21 / (50 * (k : ℝ))) ?_ (gram6_symm _ _ _ _) hent
  rw [div_lt_iff₀ (by positivity)]
  linarith

end Run

end CSD.RecordLayer
