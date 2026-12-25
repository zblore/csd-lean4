/-
Copyright (c) 2026 Zayn Blore. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zayn Blore
-/
module

public import CsdLean4.RecordLayer.TriangleVelocityFamily
public import CsdLean4.RecordLayer.ReceptionChartFive
public import CsdLean4.RecordLayer.BoostComposition

/-!
# Three observers on one line, from the flow: the composed boost and the reading `8/17`

**Category:** 7-SigmaLayer (the record layer; the geometry half of records→spacetime).
BACKLOG #447, RS10, tasks 11 and 12, owed item (a). No new assumption: the six counts of
`torus_family_triangle_dir` (RS2) read as three observers on one line.

The triangle of RS2 has three clocks on one line of the lattice: one at rest, one at `3/5` of
the lattice's speed, one at `−3/5`. Their pairwise relative speeds are `3/5`, `3/5` and the sum
`15/17`. `boostD_boostD` (UD-432) says the chart of the returning observer is the out observer's
chart boosted at `−15/17`. Here that composed chart is compared with the returning clock's
reading from the flow.

* ★★ `boostD_comoving` — an observer's chart of its own clock's displacement `(T, T v n)` is
  `(√(1 − v²) T, 0)`;
* `boostD_three_fifths_back`, `velAdd_three_fifths`, `velAdd_three_fifths_back`;
* ★★★ `torus_three_observers_one_line` — **the six counts of the triangle, and with them: the
  out observer's chart of the returning clock's leg is `(4352 Q k, −3840 Q k · n)`, the speed
  `15/17`; the chart composed from the two boosts gives that leg `(2048 Q k, 0)`; the returning
  clock's reading from the flow is within `16 Q` of `2048 Q k`, which is `8/17` of the
  duration the out observer gives the leg; the other two readings are within `15 Q` and `19 Q`
  of the times of their own observers' charts.**

## Exact scope

* **Three clocks, not three groups of five.** Each observer is one clock that reads one side
  of the triangle. No observer builds a chart of an event from records here; the charts are
  the boosts of the supplied displacements. `three_groups_consistent` (UD-432), which needs
  three groups' chart points, is not applied.
* **The three velocities are `−3/5`, `0`, `3/5` along one lattice direction `d/3`.** A third
  speed that is not the reverse of the second is not used.
* **The readings are those of `torus_family_triangle_dir`**; what is added is the kinematics
  of the three charts and the factor `8/17`.
* Six runs, each with one pointer; the events are supplied; flow times (UA-7).

References: `specs/BACKLOG.md` #447; `specs/unified-record-spacetime-plan.md` (UD-346, UD-432,
UD-435); `RecordLayer/TriangleVelocityFamily.lean` (`torus_family_triangle_dir`);
`RecordLayer/BoostComposition.lean` (`boostD_boostD`); `RecordLayer/FrameCovariance.lean`
(`velAdd`); `RecordLayer/ReceptionChartFive.lean` (`boostGamma_three_fifths`);
`RecordLayer/LorentzKinematics.lean` (`boostD`, `properTime_worldline`); `specs/future-work.md`.
-/

@[expose] public section

noncomputable section

open CSD.CV CSD.LF4 Projectivization Matrix.UnitaryGroup MeasureTheory NormedSpace Set
open scoped Manifold ContDiff Matrix Matrix.Norms.L2Operator LinearAlgebra.Projectivization
open scoped Topology Kronecker RealInnerProductSpace

namespace CSD.RecordLayer

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- ★★ **An observer's chart of its own clock's displacement**: the boost at `v` carries
`(T, T v n)` to `(√(1 − v²) T, 0)`. -/
theorem boostD_comoving {n : E} (hn : ‖n‖ = 1) {v : ℝ} (hv : |v| < 1) (T : ℝ) :
    boostD n v ((T, T • (v • n)) : ℝ × E) = (Real.sqrt (1 - v ^ 2) * T, 0) := by
  have hnn : ⟪n, n⟫ = 1 := by rw [real_inner_self_eq_norm_sq, hn, one_pow]
  have h0 := one_sub_sq_pos hv
  have hγ : boostGamma v * (1 - v ^ 2) = Real.sqrt (1 - v ^ 2) := by
    rw [boostGamma, inv_mul_eq_div, Real.div_sqrt]
  refine Prod.ext ?_ ?_
  · show boostGamma v * (T - v * ⟪n, T • (v • n)⟫) = Real.sqrt (1 - v ^ 2) * T
    rw [real_inner_smul_right, real_inner_smul_right, hnn, ← hγ]
    ring
  · show T • (v • n) + ((boostGamma v - 1) * ⟪n, T • (v • n)⟫ - boostGamma v * v * T) • n = 0
    rw [real_inner_smul_right, real_inner_smul_right, hnn, smul_smul, ← add_smul]
    have : T * v + ((boostGamma v - 1) * (T * (v * 1)) - boostGamma v * v * T) = 0 := by ring
    rw [this, zero_smul]

/-- The out observer's chart of the returning clock's leg: `(17/10 T, −(3/2) T n)`. -/
theorem boostD_three_fifths_back {n : E} (hn : ‖n‖ = 1) (T : ℝ) :
    boostD n (3 / 5) ((T, T • (-((3 / 5 : ℝ) • n))) : ℝ × E)
      = (17 / 10 * T, -((3 / 2 * T) • n)) := by
  have hnn : ⟪n, n⟫ = 1 := by rw [real_inner_self_eq_norm_sq, hn, one_pow]
  refine Prod.ext ?_ ?_
  · show boostGamma (3 / 5) * (T - 3 / 5 * ⟪n, T • (-((3 / 5 : ℝ) • n))⟫) = 17 / 10 * T
    rw [boostGamma_three_fifths, real_inner_smul_right, inner_neg_right,
      real_inner_smul_right, hnn]
    ring
  · show T • (-((3 / 5 : ℝ) • n)) + ((boostGamma (3 / 5) - 1)
        * ⟪n, T • (-((3 / 5 : ℝ) • n))⟫ - boostGamma (3 / 5) * (3 / 5) * T) • n
      = -((3 / 2 * T) • n)
    rw [boostGamma_three_fifths, real_inner_smul_right, inner_neg_right,
      real_inner_smul_right, hnn, smul_neg, smul_smul, ← neg_smul, ← add_smul, ← neg_smul]
    congr 1
    ring

theorem velAdd_three_fifths : velAdd (3 / 5) (3 / 5) = 15 / 17 := by
  unfold velAdd
  norm_num

theorem velAdd_three_fifths_back : velAdd (3 / 5) (-(15 / 17)) = -(3 / 5) := by
  unfold velAdd
  norm_num

section Run

variable {L : ℕ} [NeZero L] {a b : ℕ}

/-- ★★★ **Three observers on one line, from the flow.** The six counts of
`torus_family_triangle_dir`: a clock at rest, one at `3/5` of the lattice's speed along `d/3`
and one at its reverse. The out observer's chart of a displacement is its boost at `3/5`; the
returning observer's is the boost of the out observer's at `−15/17`, the two speeds `−3/5`,
`−3/5` summed. In the out observer's chart its own leg is `(2048 Q k, 0)` and the returning
clock's leg is `(4352 Q k, −3840 Q k · n)`: the returning clock moves at `15/17`. In the
composed chart the returning clock's leg is `(2048 Q k, 0)`. The three readings from the flow
are within `15 Q`, `16 Q`, `19 Q` of the times `2048 Q k`, `2048 Q k`, `5120 Q k` of the three
observers' own charts, and the returning clock's reading is within `16 Q` of `8/17` of the
duration `4352 Q k` that the out observer gives its leg. -/
theorem torus_three_observers_one_line {Q k : ℕ} (hk : 1 ≤ k) (hQ : 10 ^ 40 * k ^ 8 ≤ Q)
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
    (hCs : |tCs - 6120 * (Q : ℝ) * k| ≤ 6120 * Q * k / (32500 * k)) {n : E} (hn : ‖n‖ = 1)
    {p q s : ℝ × E}
    (hpq : q - p = (2560 * (Q : ℝ) * k, (2560 * (Q : ℝ) * k) • ((3 / 5 : ℝ) • n)))
    (hqs : s - q = (2560 * (Q : ℝ) * k, (2560 * (Q : ℝ) * k) • (-((3 / 5 : ℝ) • n)))) :
    ∃ NAp NCp NAq NBq NBs NCs : ℕ,
      IsMeetCount hk hQ hL e₁ e₂ 0 (dirLo Q d) (fun l => -800 * d l) tAp NAp
      ∧ IsMeetCount hk hQ hL e₁ e₂ (dirLo Q d) 0 (fun l => 800 * d l) tCp NCp
      ∧ IsMeetCount hk hQ hL e₁ e₂ (dirLo Q (-d)) (dirLo Q d)
          (fun l => -5696 * d l) tAq NAq
      ∧ IsMeetCount hk hQ hL e₁ e₂ (dirLo Q d) (dirLo Q (-d))
          (fun l => 5696 * d l) tBq NBq
      ∧ IsMeetCount hk hQ hL e₁ e₂ 0 (dirLo Q (-d)) (fun l => 4896 * d l) tBs NBs
      ∧ IsMeetCount hk hQ hL e₁ e₂ (dirLo Q (-d)) 0 (fun l => -4896 * d l) tCs NCs
      ∧ boostD n (3 / 5) (q - p) = (2048 * (Q : ℝ) * k, 0)
      ∧ boostD n (3 / 5) (s - q) = (4352 * (Q : ℝ) * k, -((3840 * (Q : ℝ) * k) • n))
      ∧ boostD n (-(15 / 17)) (boostD n (3 / 5) (s - q)) = (2048 * (Q : ℝ) * k, 0)
      ∧ (|((NAq : ℝ) * (2 * Real.pi / (16 / (Q : ℝ))) - (NAp : ℝ) * (2 * Real.pi / (16 / (Q : ℝ))))
            - 2048 * (Q : ℝ) * k| ≤ (15 : ℝ) * Q)
      ∧ (|((NBs : ℝ) * (2 * Real.pi / (16 / (Q : ℝ))) - (NBq : ℝ) * (2 * Real.pi / (16 / (Q : ℝ))))
            - 8 / 17 * (4352 * (Q : ℝ) * k)| ≤ (16 : ℝ) * Q)
      ∧ (|((NCs : ℝ) * (2 * Real.pi / (16 / (Q : ℝ))) - (NCp : ℝ) * (2 * Real.pi / (16 / (Q : ℝ))))
            - 5120 * (Q : ℝ) * k| ≤ (19 : ℝ) * Q) := by
  obtain ⟨NAp, NCp, NAq, NBq, NBs, NCs, h1, h2, h3, h4, h5, h6, b1, b2, b3, -⟩ :=
    torus_family_triangle_dir hk hQ hL hd hi₀ e₁ e₂ hAp hCp hAq hBq hBs hCs hn hpq hqs
  have hk1 : (1 : ℝ) ≤ k := by exact_mod_cast hk
  have hQ0 : (0 : ℝ) ≤ Q := Nat.cast_nonneg _
  have hT : (0 : ℝ) ≤ 2560 * (Q : ℝ) * k := by positivity
  have h35 : |(3 / 5 : ℝ)| < 1 := by rw [abs_of_pos (by norm_num)]; norm_num
  have h35' : |(-(3 / 5) : ℝ)| < 1 := by rw [abs_neg]; exact h35
  have h1517 : |(-(15 / 17) : ℝ)| < 1 := by rw [abs_neg, abs_of_pos (by norm_num)]; norm_num
  have hs45 : Real.sqrt (1 - (3 / 5 : ℝ) ^ 2) = 4 / 5 := sqrt_one_sub_three_fifths_sq
  have hs45' : Real.sqrt (1 - (-(3 / 5) : ℝ) ^ 2) = 4 / 5 := by rw [neg_sq]; exact hs45
  have hnu : ‖(3 / 5 : ℝ) • n‖ = 3 / 5 := by
    rw [norm_smul, hn, mul_one, Real.norm_of_nonneg (by norm_num)]
  have eO : boostD n (3 / 5) (q - p) = (2048 * (Q : ℝ) * k, 0) := by
    rw [hpq, boostD_comoving hn h35, hs45]
    refine Prod.ext ?_ rfl
    show 4 / 5 * (2560 * (Q : ℝ) * k) = 2048 * Q * k
    ring
  have eOB : boostD n (3 / 5) (s - q) = (4352 * (Q : ℝ) * k, -((3840 * (Q : ℝ) * k) • n)) := by
    rw [hqs, boostD_three_fifths_back hn]
    refine Prod.ext ?_ ?_
    · show 17 / 10 * (2560 * (Q : ℝ) * k) = 4352 * Q * k
      ring
    · show -((3 / 2 * (2560 * (Q : ℝ) * k)) • n) = -((3840 * (Q : ℝ) * k) • n)
      congr 2
      ring
  have eB : boostD n (-(15 / 17)) (boostD n (3 / 5) (s - q)) = (2048 * (Q : ℝ) * k, 0) := by
    rw [boostD_boostD hn h35 h1517, velAdd_three_fifths_back, hqs,
      show -((3 / 5 : ℝ) • n) = (-(3 / 5) : ℝ) • n by rw [neg_smul],
      boostD_comoving hn h35', hs45']
    refine Prod.ext ?_ rfl
    show 4 / 5 * (2560 * (Q : ℝ) * k) = 2048 * Q * k
    ring
  have p1 : properTime (q - p) = 2048 * (Q : ℝ) * k := by
    rw [hpq, properTime_worldline _ hT, hnu, hs45]
    ring
  have p2 : properTime (s - q) = 2048 * (Q : ℝ) * k := by
    rw [hqs, properTime_worldline _ hT, norm_neg, hnu, hs45]
    ring
  have p3 : properTime (s - p) = 5120 * (Q : ℝ) * k := by
    have e : s - p = ((5120 * (Q : ℝ) * k, (5120 * (Q : ℝ) * k) • (0 : E)) : ℝ × E) := by
      rw [← sub_add_sub_cancel s q p, hqs, hpq]
      refine Prod.ext ?_ ?_
      · show 2560 * (Q : ℝ) * k + 2560 * Q * k = 5120 * Q * k
        ring
      · show (2560 * (Q : ℝ) * k) • (-((3 / 5 : ℝ) • n)) + (2560 * (Q : ℝ) * k) • ((3 / 5 : ℝ) • n)
          = (5120 * (Q : ℝ) * k) • (0 : E)
        rw [smul_neg, neg_add_cancel, smul_zero]
    rw [e, properTime_worldline _ (by positivity)]
    simp
  rw [p1] at b1
  rw [p2] at b2
  rw [p3] at b3
  refine ⟨NAp, NCp, NAq, NBq, NBs, NCs, h1, h2, h3, h4, h5, h6, eO, eOB, eB, b1, ?_, b3⟩
  rw [show (8 / 17 : ℝ) * (4352 * (Q : ℝ) * k) = 2048 * Q * k by ring]
  exact b2

end Run

end CSD.RecordLayer

end
