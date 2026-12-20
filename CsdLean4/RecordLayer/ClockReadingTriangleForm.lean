/-
Copyright (c) 2026 Zayn Blore. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zayn Blore
-/
module

public import CsdLean4.RecordLayer.ClockReadingTrianglePlacedClocks
public import CsdLean4.RecordLayer.FormFromReadings

/-!
# A Lorentzian form from the six tick counts of the triangle

**Category:** 7-SigmaLayer (the record layer; the geometry half of records→spacetime).
BACKLOG #447 (work package 1; the edge N8 → N9 of `specs/operational-spacetime-architecture.md`
in a plane), towards #298 and #446. No new assumption.

The triangle of events has two legs, `q − p` (out) and `s − q` (back), and their sum `s − p`.
The three readings of `torus_family_triangle_placed_clocks` are readings along the two legs and
along their sum: the net of `RecordLayer/FormFromReadings.lean` for a plane. So the six tick
counts give a symmetric bilinear form on the plane of the two legs, in the legs' coordinates.

* ★★★ `torus_family_triangle_form` — **in the one flow `placedClocksRun` the six pointers have
  tick counts such that the form of the three readings is positive on the out leg, negative on
  every nonzero vector orthogonal to it, and within `215334 Q · Q k · (|v₀| + |v₁|)(|w₀| + |w₁|)`
  of the Minkowski form of the supplied events, at every pair of vectors `v`, `w` of the plane
  in the legs' coordinates.**

## Exact scope

* **The signature comes from the counts.** It is the measured gap: the resting clock's reading
  exceeds the sum of the other two (`recForm_two_lorentzian`). It does not use the Minkowski
  form.
* **The comparison is with the supplied events.** The Minkowski form of the legs is about
  `(2560 Q k)²`, so the bound is about `0.033/k` of it. The events are the nominal ones from the
  lattice's speeds.
* **Three readings, three entries: the form fits its net exactly and nothing tests it.** A test
  needs a fourth reading in the plane, along a vector outside the net.
* **A plane, not `3 + 1`**: the two legs are along one axis. The unit of the form is the unit
  of the readings, the rest tick being supplied.
* **Only the fibre where the six profiles vanish**; each count is read at its own flow time
  (UA-7).

References: `specs/BACKLOG.md` #447, #446, #298; `specs/operational-spacetime-architecture.md`
(N8, N9); `RecordLayer/FormFromReadings.lean` (`recForm`, `recForm_two_lorentzian`,
`abs_recForm_sub_le`); `RecordLayer/ClockReadingTrianglePlacedClocks.lean`
(`torus_family_triangle_placed_clocks`); `RecordLayer/ProperTimeSeparation.lean`
(`minkowskiForm`); `specs/future-work.md`.
-/

@[expose] public section

noncomputable section

open CSD.CV CSD.LF4 Projectivization Matrix.UnitaryGroup MeasureTheory NormedSpace Set
open scoped Manifold ContDiff Matrix Matrix.Norms.L2Operator LinearAlgebra.Projectivization
open scoped Topology Kronecker RealInnerProductSpace

namespace CSD.RecordLayer

section Run

variable {L : ℕ} [NeZero L] {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

set_option maxHeartbeats 1600000 in
set_option synthInstance.maxSize 4096 in
/-- ★★★ **A Lorentzian form from the six tick counts.** The family `k ≥ 1`, `L = 65536 Q k`,
`Q ≥ 10⁴⁰ k⁸`, `T = 2560 Q k`, `n` a unit vector, events with `q − p = (T, T • (3/5) n)` and
`s − q = (T, −T • (3/5) n)`. In the one flow `placedClocksRun` the six pointers have tick counts
such that the form of the readings `r_A`, `r_B` (along the two legs) and `r_C` (along their sum),
in the legs' coordinates, is positive on the out leg, negative on every nonzero vector
orthogonal to it, and within `215334 Q · Q k · (|v₀| + |v₁|)(|w₀| + |w₁|)` of the Minkowski form
of `v₀ (q − p) + v₁ (s − q)` and `w₀ (q − p) + w₁ (s − q)`. -/
theorem torus_family_triangle_form {Q k : ℕ} (hk : 1 ≤ k) (hQ : 10 ^ 40 * k ^ 8 ≤ Q)
    (hL : L = 65536 * Q * k) {m : ℕ} (e : ThreeIdx L ≃ Fin (m + 1))
    {tAp tCp tAq tBq tBs tCs : ℝ}
    (hAp : |tAp - 1000 * (Q : ℝ) * k| ≤ 1000 * Q * k / (4600 * k))
    (hCp : |tCp - 1000 * (Q : ℝ) * k| ≤ 1000 * Q * k / (4600 * k))
    (hAq : |tAq - 3560 * (Q : ℝ) * k| ≤ 3560 * Q * k / (35000 * k))
    (hBq : |tBq - 3560 * (Q : ℝ) * k| ≤ 3560 * Q * k / (35000 * k))
    (hBs : |tBs - 6120 * (Q : ℝ) * k| ≤ 6120 * Q * k / (32500 * k))
    (hCs : |tCs - 6120 * (Q : ℝ) * k| ≤ 6120 * Q * k / (32500 * k)) {n : E} (hn : ‖n‖ = 1)
    {p q s : ℝ × E}
    (hpq : q - p = (2560 * (Q : ℝ) * k, (2560 * (Q : ℝ) * k) • ((3 / 5 : ℝ) • n)))
    (hqs : s - q = (2560 * (Q : ℝ) * k, (2560 * (Q : ℝ) * k) • (-((3 / 5 : ℝ) • n)))) :
    ∃ NAp NCp NAq NBq NBs NCs : ℕ,
      IsTickCount {x : HexaSigma m | x.1.1.1.1.1.2 ∈ readyArc 2}
          {x : HexaSigma m | x.1.1.1.1.1.2 ∈ displayArc} (placedClocksRun hk hQ hL e) tAp NAp
      ∧ IsTickCount {x : HexaSigma m | x.1.1.1.1.2 ∈ readyArc 2}
          {x : HexaSigma m | x.1.1.1.1.2 ∈ displayArc} (placedClocksRun hk hQ hL e) tCp NCp
      ∧ IsTickCount {x : HexaSigma m | x.1.1.1.2 ∈ readyArc 2}
          {x : HexaSigma m | x.1.1.1.2 ∈ displayArc} (placedClocksRun hk hQ hL e) tAq NAq
      ∧ IsTickCount {x : HexaSigma m | x.1.1.2 ∈ readyArc 2}
          {x : HexaSigma m | x.1.1.2 ∈ displayArc} (placedClocksRun hk hQ hL e) tBq NBq
      ∧ IsTickCount {x : HexaSigma m | x.1.2 ∈ readyArc 2}
          {x : HexaSigma m | x.1.2 ∈ displayArc} (placedClocksRun hk hQ hL e) tBs NBs
      ∧ IsTickCount {x : HexaSigma m | x.2 ∈ readyArc 2}
          {x : HexaSigma m | x.2 ∈ displayArc} (placedClocksRun hk hQ hL e) tCs NCs
      ∧ (0 < (recForm (Pi.basisFun ℝ (Fin 2))
        ![((NAq : ℝ) * (2 * Real.pi / (16 / (Q : ℝ))) - (NAp : ℝ) * (2 * Real.pi / (16 / (Q : ℝ)))),
          ((NBs : ℝ) * (2 * Real.pi / (16 / (Q : ℝ))) - (NBq : ℝ) * (2 * Real.pi / (16 / (Q : ℝ))))]
        (fun _ _ =>
          ((NCs : ℝ) * (2 * Real.pi / (16 / (Q : ℝ)))
            - (NCp : ℝ) * (2 * Real.pi / (16 / (Q : ℝ)))))) (Pi.single 0 1) (Pi.single 0 1))
      ∧ (∀ w : Fin 2 → ℝ, w ≠ 0 →
          (recForm (Pi.basisFun ℝ (Fin 2))
        ![((NAq : ℝ) * (2 * Real.pi / (16 / (Q : ℝ))) - (NAp : ℝ) * (2 * Real.pi / (16 / (Q : ℝ)))),
          ((NBs : ℝ) * (2 * Real.pi / (16 / (Q : ℝ))) - (NBq : ℝ) * (2 * Real.pi / (16 / (Q : ℝ))))]
        (fun _ _ =>
          ((NCs : ℝ) * (2 * Real.pi / (16 / (Q : ℝ)))
            - (NCp : ℝ) * (2 * Real.pi / (16 / (Q : ℝ)))))) w (Pi.single 0 1) = 0 →
          (recForm (Pi.basisFun ℝ (Fin 2))
        ![((NAq : ℝ) * (2 * Real.pi / (16 / (Q : ℝ))) - (NAp : ℝ) * (2 * Real.pi / (16 / (Q : ℝ)))),
          ((NBs : ℝ) * (2 * Real.pi / (16 / (Q : ℝ))) - (NBq : ℝ) * (2 * Real.pi / (16 / (Q : ℝ))))]
        (fun _ _ =>
          ((NCs : ℝ) * (2 * Real.pi / (16 / (Q : ℝ)))
            - (NCp : ℝ) * (2 * Real.pi / (16 / (Q : ℝ)))))) w w < 0)
      ∧ ∀ v w : Fin 2 → ℝ,
          |(recForm (Pi.basisFun ℝ (Fin 2))
        ![((NAq : ℝ) * (2 * Real.pi / (16 / (Q : ℝ))) - (NAp : ℝ) * (2 * Real.pi / (16 / (Q : ℝ)))),
          ((NBs : ℝ) * (2 * Real.pi / (16 / (Q : ℝ))) - (NBq : ℝ) * (2 * Real.pi / (16 / (Q : ℝ))))]
        (fun _ _ =>
          ((NCs : ℝ) * (2 * Real.pi / (16 / (Q : ℝ)))
            - (NCp : ℝ) * (2 * Real.pi / (16 / (Q : ℝ)))))) v w
              - minkowskiForm (v 0 • (q - p) + v 1 • (s - q)) (w 0 • (q - p) + w 1 • (s - q))|
            ≤ 215334 * (Q : ℝ) * (Q * k) * ((|v 0| + |v 1|) * (|w 0| + |w 1|)) := by
  obtain ⟨NAp, NCp, NAq, NBq, NBs, NCs, h1, h2, h3, h4, h5, h6, b1, b2, b3, b4⟩ :=
    torus_family_triangle_placed_clocks hk hQ hL e hAp hCp hAq hBq hBs hCs hn hpq hqs
  have hk1 : (1 : ℝ) ≤ k := by exact_mod_cast hk
  have hQr : (10 : ℝ) ^ 40 * (k : ℝ) ^ 8 ≤ Q := by exact_mod_cast hQ
  have hQ0 : (0 : ℝ) < Q := lt_of_lt_of_le (by positivity) hQr
  have hT : (0 : ℝ) < 2560 * (Q : ℝ) * k := by positivity
  have hm : (Q : ℝ) ≤ (Q : ℝ) * k := le_mul_of_one_le_right hQ0.le hk1
  have hm0 : (0 : ℝ) < (Q : ℝ) * k := hQ0.trans_le hm
  have hu : ‖(3 / 5 : ℝ) • n‖ = 3 / 5 := by
    rw [norm_smul, hn, mul_one, Real.norm_eq_abs, abs_of_pos (by norm_num)]
  have pA : properTime (q - p) = 2048 * ((Q : ℝ) * k) := by
    rw [hpq, properTime_worldline _ hT.le, hu, sqrt_one_sub_three_fifths_sq]
    ring
  have pB : properTime (s - q) = 2048 * ((Q : ℝ) * k) := by
    rw [hqs, properTime_worldline _ hT.le, norm_neg, hu, sqrt_one_sub_three_fifths_sq]
    ring
  have pC : properTime (s - p) = 5120 * ((Q : ℝ) * k) := by
    rw [properTime_out_back hT.le hpq hqs]
    ring
  rw [pA] at b1
  rw [pB] at b2
  rw [pC] at b3
  set rA := (NAq : ℝ) * (2 * Real.pi / (16 / (Q : ℝ))) - (NAp : ℝ) * (2 * Real.pi / (16 / (Q : ℝ)))
  set rB := (NBs : ℝ) * (2 * Real.pi / (16 / (Q : ℝ))) - (NBq : ℝ) * (2 * Real.pi / (16 / (Q : ℝ)))
  set rC := (NCs : ℝ) * (2 * Real.pi / (16 / (Q : ℝ))) - (NCp : ℝ) * (2 * Real.pi / (16 / (Q : ℝ)))
  have hA0 : 0 < rA := by linarith [(abs_le.1 b1).1]
  have hB0 : 0 < rB := by linarith [(abs_le.1 b2).1]
  have hgap : rA + rB < rC := by linarith
  have hb0 : (Pi.basisFun ℝ (Fin 2)) 0 = Pi.single 0 1 := Pi.basisFun_apply ℝ (Fin 2) 0
  obtain ⟨s1, s2⟩ := recForm_two_lorentzian (Pi.basisFun ℝ (Fin 2)) ![rA, rB] (fun _ _ => rC)
    rfl hA0 hB0 hgap
  rw [hb0] at s1 s2
  refine ⟨NAp, NCp, NAq, NBq, NBs, NCs, h1, h2, h3, h4, h5, h6, s1, s2, fun v w => ?_⟩
  -- the Minkowski form of the legs, in the legs' coordinates
  let φ : (Fin 2 → ℝ) →ₗ[ℝ] ℝ × E :=
    (LinearMap.proj 0).smulRight (q - p) + (LinearMap.proj 1).smulRight (s - q)
  have hφ : ∀ v : Fin 2 → ℝ, φ v = v 0 • (q - p) + v 1 • (s - q) := fun v => rfl
  let B₀ : (Fin 2 → ℝ) →ₗ[ℝ] (Fin 2 → ℝ) →ₗ[ℝ] ℝ := minkowskiForm.compl₁₂ φ φ
  have hB₀ : ∀ x y, B₀ x y = minkowskiForm (φ x) (φ y) := fun x y => rfl
  have sA : minkowskiForm (q - p) (q - p) = (2048 * ((Q : ℝ) * k)) ^ 2 := by
    rw [← minkowskiSqD_eq_form, ← pA, properTime_sq]
    rw [hpq]
    exact worldline_mem_futureCone (by rw [hu]; norm_num) hT.le
  have sB : minkowskiForm (s - q) (s - q) = (2048 * ((Q : ℝ) * k)) ^ 2 := by
    rw [← minkowskiSqD_eq_form, ← pB, properTime_sq]
    rw [hqs]
    exact worldline_mem_futureCone (by rw [norm_neg, hu]; norm_num) hT.le
  have hps : s - p = (5120 * (Q : ℝ) * k, (0 : E)) := by
    rw [← sub_add_sub_cancel s q p, hqs, hpq]
    refine Prod.ext ?_ ?_
    · simp only [Prod.mk_add_mk]
      ring
    · simp
  have sC : minkowskiForm (q - p + (s - q)) (q - p + (s - q)) = (5120 * ((Q : ℝ) * k)) ^ 2 := by
    rw [show q - p + (s - q) = s - p by abel, ← minkowskiSqD_eq_form, minkowskiSqD_eq, hps]
    simp
    ring
  have key := abs_recForm_sub_le (Pi.basisFun ℝ (Fin 2)) ![rA, rB] (fun _ _ => rC)
    (fun _ _ => rfl) (B₀ := B₀) (fun x y => by rw [hB₀, hB₀]; exact minkowskiInner_swap _ _)
    (τ₁ := fun _ => 2048 * ((Q : ℝ) * k)) (τ₂ := fun _ _ => 5120 * ((Q : ℝ) * k))
    (δ := 14 * Q) (M := 5120 * ((Q : ℝ) * k))
    (fun i => by
      fin_cases i
      · rw [hB₀, hφ]
        simpa using sA
      · rw [hB₀, hφ]
        simpa using sB)
    (fun i j hij => by
      fin_cases i <;> fin_cases j
      · exact absurd rfl hij
      · rw [hB₀, hφ]
        simpa using sC
      · rw [hB₀, hφ]
        simpa [add_comm] using sC
      · exact absurd rfl hij)
    (fun _ => by positivity) (fun _ _ _ => by positivity) (fun _ => by linarith)
    (fun _ _ _ => le_rfl)
    (fun i => by
      fin_cases i
      · exact b1.trans (by linarith)
      · exact b2.trans (by linarith))
    (fun _ _ _ => b3) v w
  rw [hB₀, hφ, hφ] at key
  refine key.trans ?_
  simp only [Pi.basisFun_repr, Fin.sum_univ_two]
  refine mul_le_mul_of_nonneg_right ?_ (by positivity)
  nlinarith [mul_le_mul_of_nonneg_left hm hQ0.le]

end Run

end CSD.RecordLayer
