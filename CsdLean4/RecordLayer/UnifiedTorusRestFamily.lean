/-
Copyright (c) 2026 Zayn Blore. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zayn Blore
-/
module

public import CsdLean4.RecordLayer.ReceptionChartLinear

/-!
# The resting group's chart along a family whose readings improve

**Category:** 7-SigmaLayer (the record layer). BACKLOG #444, thirty-second brick: the first
part of the dynamical half of obligation UO-31, for the resting group of UD-339 and the first
event. No new assumption: the arena, the clock and the coupling are those of UD-321.

The family of the plan (UO-31, stated 2026-12-09), indexed by `k ≥ 1`: the lattice and all
lengths and flow times grow by `k` (`L = 65536 Q k` sites, clocks `24576 Q k` away, arrival at
the flow time `6144 Q k`) while the clock's rate `50/Q`, the window's modes `Q m n̂` and the
gate's width in sites stay. So the messengers' momenta are `1/k` of UD-321's in the lattice's
units, the rest energy is `10⁻⁶/k²`, the gate's half-width `π/(20000 k)`, the box tolerance
`π/(60000 k)`, the windows `1/k` of UD-321's, and the window holds `10¹⁷ k³` momenta per axis.
For `Q ≥ 10⁴⁰ k⁸` every count is within the same `≈ 19 Q/4` of its arrival time as in UD-321,
while the distances are `k` times as large: the readings' error relative to the distances is
`1/k` of UD-321's.

* `famMu`, `famMom`, `famN`, `famSite` — the family's rest energy, momenta, window and sites;
* `famMom_sq_sum`, `famMom_eq_angle`, ★ `abs_groupVelD_fam_sub_le` — **the messengers' velocity
  is `4 n̂/3` within `148/(10⁷ k²)`**: the lattice's direction term falls as `1/k²`;
* `famMu_pos`, `fam_angle_le` — each box within `π/(200000 k²)` of its clock's angles;
* `flatTailD_two_eq`, ★★ `flatTailD_fam_le` — the packets' tails stay below `10⁻⁶/k`;
* `famN_lt`, `famPacket_ne_zero`;
* ★★ `torus_family_count` — **one resting clock of the family: its count is within
  `(3π/2)(T/(5900 k) − T/(46000 k)) + 7πQ/50` of `T (1 − 1/(5900 k))`, `T = τ Q k`**;
* `family_reading_le`;
* ★★★ `torus_rest_family_chart` — **the resting group's chart of the first event along the
  family: readings within `24 Q` of distances `k` times UD-321's, and every point that fits them
  within `528 Q` of the event in place and `216 Q` in time**, so within `528/(24576 k)` of the
  clocks' distance.

## Exact scope

* **The resting group and the first event only.** The moving group's counts along the family
  (with the slowed clock of UD-329) and the second event are owed.
* **Absolute error fixed, distances growing.** The readings' error is `24 Q` for every `k`;
  what shrinks is its ratio to the distances, `24 Q` against `24576 Q k`. In the chart's own
  unit `Q k` the error is `24/k`.
* **`Q ≥ 10⁴⁰ k⁸`**: the family runs for `k ≤ (Q/10⁴⁰)^{1/8}`, so `k_max(Q) → ∞` as `Q → ∞`
  but slowly; the exponent is not optimised.
* **Ten flows, not one arena**; the event is the common start of the packets; flow times
  (UA-7); the places are the fabric's (the author's decision under UO-28).

References: `specs/future-work.md` (records to spacetime); `specs/BACKLOG.md` #444;
`specs/unified-record-spacetime-plan.md` (UO-31, UD-321, UD-331, UD-339, UD-342);
`RecordLayer/UnifiedTorusChartFast.lean` (`torus_fast_counts`, `abs_groupVelD_sub_light_le`,
`fast_defect_le`, `flatTailD_fast_le`); `RecordLayer/UnifiedTorusPinnedClock.lean`
(`torus_tickClock_aimed_time`); `RecordLayer/ReceptionChartLinear.lean`
(`rest_chart_linear_first`).
-/

@[expose] public section

noncomputable section

open CSD.CV CSD.LF4 Projectivization Matrix.UnitaryGroup MeasureTheory NormedSpace Set
open scoped Manifold ContDiff Matrix Matrix.Norms.L2Operator LinearAlgebra.Projectivization
open scoped Topology Kronecker RealInnerProductSpace

namespace CSD.RecordLayer

/-! ### The family's numbers -/

/-- The family's rest energy: `10⁻⁶/k²`. -/
def famMu (k : ℕ) : ℝ := 1 / (10 ^ 6 * (k : ℝ) ^ 2)

/-- The family's momenta: `1/k` of UD-321's. -/
def famMom (k : ℕ) (j : Fin 4) : Fin 3 → ℝ := fun l => fastMom j l / k

/-- The family's number of momenta per axis in a window: `10¹⁷ k³`. -/
def famN (k : ℕ) : ℕ := 10 ^ 17 * k ^ 3

/-- The site `sv Q k` of a clock of the family. -/
def famSite (L Q k : ℕ) (sv : Fin 3 → ℕ) : Fin 3 → ZMod L := fun l => ((sv l * Q * k : ℕ) : ZMod L)

theorem famMu_pos {k : ℕ} (hk : 1 ≤ k) : 0 < famMu k := by
  have : (1 : ℝ) ≤ k := by exact_mod_cast hk
  unfold famMu
  positivity

theorem famMom_sq_sum {k : ℕ} (hk : 1 ≤ k) (j : Fin 4) :
    ∑ l, famMom k j l ^ 2 = (∑ l, fastMom j l ^ 2) / (k : ℝ) ^ 2 := by
  have hk0 : (k : ℝ) ≠ 0 := by
    have : (1 : ℝ) ≤ k := by exact_mod_cast hk
    linarith
  simp only [famMom, div_pow, ← Finset.sum_div]

/-- ★ **The family's velocities are `4 n̂/3` within `148/(10⁷ k²)` of the speed**: the
lattice's direction term and the rest energy's term both fall as `1/k²`. -/
theorem abs_groupVelD_fam_sub_le {k : ℕ} (hk : 1 ≤ k) (j : Fin 4) (l : Fin 3) :
    |groupVelD 2 (famMu k) (famMom k j) l - 4 * (isoDir j l : ℝ) / 3|
      ≤ (isoDir j l : ℝ) / 3 * (148 / 10 ^ 7 / (k : ℝ) ^ 2) := by
  have hk1 : (1 : ℝ) ≤ k := by exact_mod_cast hk
  have hk0 : (0 : ℝ) < k := by linarith
  have hS := fastMom_sq_sum_pos j
  have habs : ∀ l, |famMom k j l| ≤ 1 / 2 := fun l => by
    have h := abs_fastMom_le j l
    simp only [famMom, abs_div, abs_of_pos hk0]
    rw [div_le_iff₀ hk0]
    nlinarith [abs_nonneg (fastMom j l)]
  have hSk : 0 < ∑ l, famMom k j l ^ 2 := by
    rw [famMom_sq_sum hk]
    positivity
  have h := abs_groupVelD_sub_light_le (μ := famMu k) (J := 2) two_pos (famMom k j) habs hSk l
  have hsq : Real.sqrt (∑ l, famMom k j l ^ 2) = (fastMult j : ℝ) * fastK / k := by
    rw [famMom_sq_sum hk, Real.sqrt_div hS.le, Real.sqrt_sq hk0.le, sqrt_fastMom_sq_sum]
  obtain ⟨hm1, hm4⟩ := fastMult_cast_bounds j
  have hm : (fastMult j : ℝ) ≠ 0 := by linarith
  have hκ := fastK_pos.ne'
  have hfm : famMom k j l = fastMom j l / k := rfl
  rw [abs_of_nonneg (show 0 ≤ famMom k j l by
    rw [hfm]; exact div_nonneg (fastMom_nonneg j l) hk0.le)] at h
  have e1 : 2 * 2 * famMom k j l / Real.sqrt (∑ l, famMom k j l ^ 2)
      = 4 * (isoDir j l : ℝ) / 3 := by
    rw [hsq, hfm, fastMom_eq]
    field_simp
    ring
  have e2 : famMom k j l / Real.sqrt (∑ l, famMom k j l ^ 2) = (isoDir j l : ℝ) / 3 := by
    rw [hsq, hfm, fastMom_eq]
    field_simp
  have e3 : 4 * 2 * (∑ l, famMom k j l ^ 2)
        + 2 * famMu k ^ 2 / (3 * 2 * ∑ l, famMom k j l ^ 2)
      = (4 * 2 * (∑ l, fastMom j l ^ 2) + 2 * fastMu ^ 2 / (3 * 2 * ∑ l, fastMom j l ^ 2))
        / (k : ℝ) ^ 2 := by
    rw [famMom_sq_sum hk]
    unfold famMu fastMu
    field_simp
  rw [e1, e2, e3] at h
  refine h.trans (mul_le_mul_of_nonneg_left ?_ (by positivity))
  exact div_le_div_of_nonneg_right (fast_defect_le j) (by positivity)

/-- The family's window starts at the momentum `famMom`: `2π Q m n̂ / (65536 Q k)`. -/
theorem famMom_eq_angle {L Q k : ℕ} (hk : 1 ≤ k) (hQ : 1 ≤ Q) (hL : L = 65536 * Q * k)
    (j : Fin 4) (l : Fin 3) :
    famMom k j l = 2 * Real.pi * ((fastLo Q j l : ℤ) : ℝ) / L := by
  have hk1 : (1 : ℝ) ≤ k := by exact_mod_cast hk
  have hQ1 : (1 : ℝ) ≤ Q := by exact_mod_cast hQ
  have hLr : (L : ℝ) = 65536 * Q * k := by rw [hL]; push_cast; ring
  simp only [famMom, fastMom, fastLo, hLr]
  push_cast
  field_simp
  ring

/-- **The box's angle at the arrival time `τ Q k`** is within `π/(200000 k²)` of the angle
`π τ n̂_l/24576`, for `τ ≤ 6144`. -/
theorem fam_angle_le {L Q k τ : ℕ} (hk : 1 ≤ k) (hQ : 1 ≤ Q) (hL : L = 65536 * Q * k)
    (hτ : τ ≤ 6144) (j : Fin 4) (l : Fin 3) :
    |2 * Real.pi / L * groupVelD 2 (famMu k) (famMom k j) l * ((τ : ℝ) * Q * k)
        - Real.pi * (τ : ℝ) * (isoDir j l : ℝ) / 24576|
      ≤ Real.pi / (200000 * (k : ℝ) ^ 2) := by
  have hk1 : (1 : ℝ) ≤ k := by exact_mod_cast hk
  have hQ1 : (1 : ℝ) ≤ Q := by exact_mod_cast hQ
  have hτr : (τ : ℝ) ≤ 6144 := by exact_mod_cast hτ
  have hτ0 : (0 : ℝ) ≤ τ := Nat.cast_nonneg _
  have hπ := Real.pi_pos
  have hLr : (L : ℝ) = 65536 * Q * k := by rw [hL]; push_cast; ring
  have hc : 2 * Real.pi / (L : ℝ) * ((τ : ℝ) * Q * k) = Real.pi * τ / 32768 := by
    rw [hLr]
    field_simp
    ring
  have e : 2 * Real.pi / L * groupVelD 2 (famMu k) (famMom k j) l * ((τ : ℝ) * Q * k)
        - Real.pi * (τ : ℝ) * (isoDir j l : ℝ) / 24576
      = Real.pi * τ / 32768
        * (groupVelD 2 (famMu k) (famMom k j) l - 4 * (isoDir j l : ℝ) / 3) := by
    linear_combination groupVelD 2 (famMu k) (famMom k j) l * hc
  rw [e, abs_mul, abs_of_nonneg (by positivity : (0 : ℝ) ≤ Real.pi * τ / 32768)]
  have h := abs_groupVelD_fam_sub_le hk j l
  have hn := isoDir_cast_le j l
  have hn0 : (0 : ℝ) ≤ isoDir j l := Nat.cast_nonneg _
  have hk2 : (0 : ℝ) < (k : ℝ) ^ 2 := by positivity
  calc Real.pi * τ / 32768
        * |groupVelD 2 (famMu k) (famMom k j) l - 4 * (isoDir j l : ℝ) / 3|
      ≤ Real.pi * τ / 32768 * ((isoDir j l : ℝ) / 3 * (148 / 10 ^ 7 / (k : ℝ) ^ 2)) :=
        mul_le_mul_of_nonneg_left h (by positivity)
    _ ≤ Real.pi * 6144 / 32768 * (3 / 3 * (148 / 10 ^ 7 / (k : ℝ) ^ 2)) := by
        have hc0 : (0 : ℝ) ≤ 148 / 10 ^ 7 / (k : ℝ) ^ 2 := by positivity
        have h1 : Real.pi * τ ≤ Real.pi * 6144 := mul_le_mul_of_nonneg_left hτr hπ.le
        have h2 : (isoDir j l : ℝ) / 3 * (148 / 10 ^ 7 / (k : ℝ) ^ 2)
            ≤ 3 / 3 * (148 / 10 ^ 7 / (k : ℝ) ^ 2) :=
          mul_le_mul_of_nonneg_right (by linarith) hc0
        exact mul_le_mul (div_le_div_of_nonneg_right h1 (by norm_num)) h2
          (by positivity) (by positivity)
    _ = Real.pi / (k : ℝ) ^ 2 * (6144 * 148 / (32768 * 10 ^ 7)) := by
        field_simp
    _ ≤ Real.pi / (k : ℝ) ^ 2 * (1 / 200000) :=
        mul_le_mul_of_nonneg_left (by norm_num) (by positivity)
    _ = Real.pi / (200000 * (k : ℝ) ^ 2) := by
        field_simp

/-- The tail bound of a flat packet on three axes with `J = 2`, written out. -/
theorem flatTailD_two_eq (L n : ℕ) (μ δ τ : ℝ) :
    flatTailD L 2 μ (fun _ : Fin 3 => n) (fun _ => n * (2 * Real.pi / L))
        (fun _ => Real.cos δ) τ
      = 3 * ((1 / (n : ℝ) + (2 * Real.pi * 2 / (L * μ)) ^ 2
          + τ * (2 * Real.pi / L) ^ 2 * (4 * n + 4 + 16 / μ * (4 * n + 2)))
            / (1 - Real.cos δ)) := by
  simp only [flatTailD, alignDefect, windowStepErrD, Fin.sum_univ_three, abs_two]
  ring

/-- ★★ **The family's packets keep their tails below `10⁻⁶/k`** up to the flow time
`7000 Q k`, outside the box of half-angle `π/(60000 k)`, for `Q ≥ 10⁴⁰ k⁸`. -/
theorem flatTailD_fam_le {L Q k : ℕ} (hk : 1 ≤ k) (hQ : 10 ^ 40 * k ^ 8 ≤ Q)
    (hL : L = 65536 * Q * k) {τ : ℝ} (hτ0 : 0 ≤ τ) (hτ : τ ≤ 7000 * Q * k) :
    flatTailD L 2 (famMu k) (fun _ : Fin 3 => famN k)
        (fun _ => (famN k : ℕ) * (2 * Real.pi / L))
        (fun _ => Real.cos (Real.pi / (60000 * k))) τ ≤ 1 / (10 ^ 6 * k) := by
  have hk1 : (1 : ℝ) ≤ k := by exact_mod_cast hk
  have hk0 : (0 : ℝ) < k := by linarith
  have hQr : (10 : ℝ) ^ 40 * (k : ℝ) ^ 8 ≤ Q := by exact_mod_cast hQ
  have hLr : (L : ℝ) = 65536 * Q * k := by rw [hL]; push_cast; ring
  have hπ := Real.pi_lt_d2
  have hπ1 := Real.pi_gt_d2
  have hπ0 := Real.pi_pos
  rw [flatTailD_two_eq]
  have hn : ((famN k : ℕ) : ℝ) = 10 ^ 17 * (k : ℝ) ^ 3 := by unfold famN; push_cast; ring
  have hμ : famMu k = 1 / (10 ^ 6 * (k : ℝ) ^ 2) := rfl
  rw [hn, hμ]
  -- the angle per site, and its size
  have hK : (10 : ℝ) ^ 40 * (k : ℝ) ^ 9 ≤ Q * k := by
    have := mul_le_mul_of_nonneg_right hQr hk0.le
    linarith [show (10 : ℝ) ^ 40 * (k : ℝ) ^ 8 * k = 10 ^ 40 * (k : ℝ) ^ 9 by ring]
  have hK0 : (0 : ℝ) < Q * k := lt_of_lt_of_le (by positivity) hK
  have hQ0 : (0 : ℝ) < Q := lt_of_lt_of_le (by positivity) hQr
  have hxK : 2 * Real.pi / (L : ℝ) * (Q * k) = Real.pi / 32768 := by
    rw [hLr]
    field_simp
    ring
  generalize hx : 2 * Real.pi / (L : ℝ) = x at hxK ⊢
  have hx0 : 0 < x := by
    by_contra h
    rw [not_lt] at h
    nlinarith
  have hx9 : x * (k : ℝ) ^ 9 ≤ 1 / 10 ^ 44 := by
    have h1 : x * (10 ^ 40 * (k : ℝ) ^ 9) ≤ x * (Q * k) := mul_le_mul_of_nonneg_left hK hx0.le
    rw [hxK] at h1
    have : x * (k : ℝ) ^ 9 * 10 ^ 40 ≤ Real.pi / 32768 := by linarith
    have h2 : Real.pi / 32768 ≤ 1 / 10 ^ 4 := by
      rw [div_le_div_iff₀ (by norm_num) (by norm_num)]
      linarith
    nlinarith
  have hk9 : (1 : ℝ) ≤ (k : ℝ) ^ 9 := one_le_pow₀ hk1
  have hxs : x ≤ 1 / 10 ^ 44 := by nlinarith
  -- the three terms, times `k³`
  have hA : (k : ℝ) ^ 3 * (1 / (10 ^ 17 * (k : ℝ) ^ 3)) = 1 / 10 ^ 17 := by
    field_simp
  have hB : (k : ℝ) ^ 3 * (2 * Real.pi * 2 / (L * (1 / (10 ^ 6 * (k : ℝ) ^ 2)))) ^ 2
      ≤ 1 / 10 ^ 30 := by
    have e : 2 * Real.pi * 2 / (L * (1 / (10 ^ 6 * (k : ℝ) ^ 2)))
        = 2 * x * (10 ^ 6 * (k : ℝ) ^ 2) := by
      rw [← hx]
      field_simp
    rw [e]
    have e2 : (k : ℝ) ^ 3 * (2 * x * (10 ^ 6 * (k : ℝ) ^ 2)) ^ 2
        = 4 * 10 ^ 12 * ((x * (k : ℝ) ^ 9) * (x * (k : ℝ) ^ 9)) / (k : ℝ) ^ 11 := by
      field_simp
      ring
    rw [e2, div_le_iff₀ (by positivity)]
    have hk11 : (1 : ℝ) ≤ (k : ℝ) ^ 11 := one_le_pow₀ hk1
    have hxx : (x * (k : ℝ) ^ 9) * (x * (k : ℝ) ^ 9) ≤ 1 / 10 ^ 44 * (1 / 10 ^ 44) :=
      mul_le_mul hx9 hx9 (by positivity) (by positivity)
    linarith
  have hτx : τ * x ^ 2 ≤ 7 / 10 * x := by
    have h1 : τ * x ^ 2 ≤ 7000 * (Q * k) * x ^ 2 := by
      have := mul_le_mul_of_nonneg_right hτ (sq_nonneg x)
      linarith [show (7000 : ℝ) * Q * k * x ^ 2 = 7000 * (Q * k) * x ^ 2 by ring]
    have h2 : 7000 * (Q * k) * x ^ 2 = 7000 * (Real.pi / 32768) * x := by
      rw [← hxK]
      ring
    have h3 : 7000 * (Real.pi / 32768) ≤ 7 / 10 := by linarith
    calc τ * x ^ 2 ≤ 7000 * (Q * k) * x ^ 2 := h1
      _ = 7000 * (Real.pi / 32768) * x := h2
      _ ≤ 7 / 10 * x := mul_le_mul_of_nonneg_right h3 hx0.le
  have hbr : 4 * (10 ^ 17 * (k : ℝ) ^ 3) + 4
      + 16 / (1 / (10 ^ 6 * (k : ℝ) ^ 2)) * (4 * (10 ^ 17 * (k : ℝ) ^ 3) + 2)
      ≤ 10 ^ 25 * (k : ℝ) ^ 5 := by
    have e : 16 / (1 / (10 ^ 6 * (k : ℝ) ^ 2)) = 16 * 10 ^ 6 * (k : ℝ) ^ 2 := by
      field_simp
    rw [e]
    have hk3 : (1 : ℝ) ≤ (k : ℝ) ^ 3 := one_le_pow₀ hk1
    have hk2 : (1 : ℝ) ≤ (k : ℝ) ^ 2 := one_le_pow₀ hk1
    have hk5 : (k : ℝ) ^ 3 ≤ (k : ℝ) ^ 5 := pow_le_pow_right₀ hk1 (by norm_num)
    have hk25 : (k : ℝ) ^ 2 ≤ (k : ℝ) ^ 5 := pow_le_pow_right₀ hk1 (by norm_num)
    have hk15 : (1 : ℝ) ≤ (k : ℝ) ^ 5 := one_le_pow₀ hk1
    have e2 : 4 * (10 ^ 17 * (k : ℝ) ^ 3) + 4
        + 16 * 10 ^ 6 * (k : ℝ) ^ 2 * (4 * (10 ^ 17 * (k : ℝ) ^ 3) + 2)
        = 4 * 10 ^ 17 * (k : ℝ) ^ 3 + 4 + 64 * 10 ^ 23 * (k : ℝ) ^ 5
          + 32 * 10 ^ 6 * (k : ℝ) ^ 2 := by ring
    rw [e2]
    linarith
  have hC : (k : ℝ) ^ 3 * (τ * x ^ 2 * (4 * (10 ^ 17 * (k : ℝ) ^ 3) + 4
      + 16 / (1 / (10 ^ 6 * (k : ℝ) ^ 2)) * (4 * (10 ^ 17 * (k : ℝ) ^ 3) + 2)))
      ≤ 7 / 10 ^ 20 := by
    have hb0 : 0 ≤ 4 * (10 ^ 17 * (k : ℝ) ^ 3) + 4
        + 16 / (1 / (10 ^ 6 * (k : ℝ) ^ 2)) * (4 * (10 ^ 17 * (k : ℝ) ^ 3) + 2) := by
      positivity
    have h1 := mul_le_mul hτx hbr hb0 (by positivity)
    have h2 : (k : ℝ) ^ 3 * (7 / 10 * x * (10 ^ 25 * (k : ℝ) ^ 5))
        = 7 * 10 ^ 24 * (x * (k : ℝ) ^ 9) / k := by
      field_simp
    have h3 : 7 * 10 ^ 24 * (x * (k : ℝ) ^ 9) / k ≤ 7 * 10 ^ 24 * (x * (k : ℝ) ^ 9) :=
      div_le_self (by positivity) hk1
    have h4 := mul_le_mul_of_nonneg_left h1 (by positivity : (0 : ℝ) ≤ (k : ℝ) ^ 3)
    calc _ ≤ (k : ℝ) ^ 3 * (7 / 10 * x * (10 ^ 25 * (k : ℝ) ^ 5)) := h4
      _ = 7 * 10 ^ 24 * (x * (k : ℝ) ^ 9) / k := h2
      _ ≤ 7 * 10 ^ 24 * (x * (k : ℝ) ^ 9) := h3
      _ ≤ 7 * 10 ^ 24 * (1 / 10 ^ 44) := mul_le_mul_of_nonneg_left hx9 (by norm_num)
      _ = 7 / 10 ^ 20 := by norm_num
  -- the denominator
  have hcos := sq_div_four_le_one_sub_cos (δ := Real.pi / (60000 * k))
    (by
      rw [abs_of_pos (by positivity), div_le_iff₀ (by positivity)]
      nlinarith)
  have hδ2 : (27 : ℝ) / 10 ^ 10 ≤ (Real.pi / (60000 * k)) ^ 2 * (k : ℝ) ^ 2 := by
    have e : (Real.pi / (60000 * k)) ^ 2 * (k : ℝ) ^ 2 = Real.pi ^ 2 / 3600000000 := by
      field_simp
      ring
    rw [e]
    have : (9.8596 : ℝ) ≤ Real.pi ^ 2 := by nlinarith
    linarith
  have hD : (27 : ℝ) / 10 ^ 10 / 4 ≤ (1 - Real.cos (Real.pi / (60000 * k))) * (k : ℝ) ^ 2 := by
    have := mul_le_mul_of_nonneg_right hcos (by positivity : (0 : ℝ) ≤ (k : ℝ) ^ 2)
    have e : (Real.pi / (60000 * k)) ^ 2 / 4 * (k : ℝ) ^ 2
        = (Real.pi / (60000 * k)) ^ 2 * (k : ℝ) ^ 2 / 4 := by ring
    linarith
  have hDpos : 0 < 1 - Real.cos (Real.pi / (60000 * k)) := by
    have h0 : 0 < (1 - Real.cos (Real.pi / (60000 * k))) * (k : ℝ) ^ 2 :=
      lt_of_lt_of_le (by norm_num) hD
    exact (mul_pos_iff_of_pos_right (by positivity)).1 h0
  rw [← mul_div_assoc, div_le_div_iff₀ hDpos (by positivity)]
  have hk2 : (0 : ℝ) < (k : ℝ) ^ 2 := by positivity
  refine le_of_mul_le_mul_right ?_ hk2
  have hsum : (k : ℝ) ^ 3 * (1 / (10 ^ 17 * (k : ℝ) ^ 3)
      + (2 * Real.pi * 2 / (L * (1 / (10 ^ 6 * (k : ℝ) ^ 2)))) ^ 2
      + τ * x ^ 2 * (4 * (10 ^ 17 * (k : ℝ) ^ 3) + 4
        + 16 / (1 / (10 ^ 6 * (k : ℝ) ^ 2)) * (4 * (10 ^ 17 * (k : ℝ) ^ 3) + 2)))
      ≤ 1 / 10 ^ 17 + 1 / 10 ^ 30 + 7 / 10 ^ 20 := by
    rw [mul_add, mul_add, hA]
    linarith
  have e : 3 * (1 / (10 ^ 17 * (k : ℝ) ^ 3)
      + (2 * Real.pi * 2 / (L * (1 / (10 ^ 6 * (k : ℝ) ^ 2)))) ^ 2
      + τ * x ^ 2 * (4 * (10 ^ 17 * (k : ℝ) ^ 3) + 4
        + 16 / (1 / (10 ^ 6 * (k : ℝ) ^ 2)) * (4 * (10 ^ 17 * (k : ℝ) ^ 3) + 2)))
        * (10 ^ 6 * k) * (k : ℝ) ^ 2
      = 3 * 10 ^ 6 * ((k : ℝ) ^ 3 * (1 / (10 ^ 17 * (k : ℝ) ^ 3)
      + (2 * Real.pi * 2 / (L * (1 / (10 ^ 6 * (k : ℝ) ^ 2)))) ^ 2
      + τ * x ^ 2 * (4 * (10 ^ 17 * (k : ℝ) ^ 3) + 4
        + 16 / (1 / (10 ^ 6 * (k : ℝ) ^ 2)) * (4 * (10 ^ 17 * (k : ℝ) ^ 3) + 2)))) := by
    ring
  rw [e]
  linarith

/-! ### One resting clock of the family -/

section Count

variable {L : ℕ} [NeZero L] {a : ℕ}

theorem famN_lt {L Q k : ℕ} (hk : 1 ≤ k) (hQ : 10 ^ 40 * k ^ 8 ≤ Q) (hL : L = 65536 * Q * k) :
    famN k < L := by
  have h1 : k ^ 3 ≤ k ^ 8 := Nat.pow_le_pow_right hk (by norm_num)
  have h2 : 1 ≤ k ^ 8 := Nat.one_le_pow _ _ hk
  have h3 : Q ≤ L := by
    rw [hL]
    calc Q = 1 * Q * 1 := by ring
      _ ≤ 65536 * Q * k := Nat.mul_le_mul (Nat.mul_le_mul_right _ (by norm_num)) hk
  unfold famN
  calc 10 ^ 17 * k ^ 3 ≤ 10 ^ 17 * k ^ 8 := Nat.mul_le_mul_left _ h1
    _ < 10 ^ 40 * k ^ 8 := Nat.mul_lt_mul_of_pos_right (by norm_num) (by omega)
    _ ≤ Q := hQ
    _ ≤ L := h3

/-- The family's messenger packet `j` is not zero. -/
theorem famPacket_ne_zero {Q k : ℕ} (hk : 1 ≤ k) (hQ : 10 ^ 40 * k ^ 8 ≤ Q)
    (hL : L = 65536 * Q * k) (j : Fin 4) :
    (WithLp.toLp 2 (packetD (L := L) (fun i : Fin 3 => pauli 0 ⊗ₖ pauli i)
      (pauli 2 ⊗ₖ (1 : Matrix (Fin 2) (Fin 2) ℂ)) 2 (famMu k) chartSpinor
      (boxWindowD (fastLo Q j) (fun _ : Fin 3 => famN k))
      (unitAmpD L 2 (famMu k) (flatAmpD (fastLo Q j) (fun _ : Fin 3 => famN k))) 0) :
        EuclideanSpace ℂ ((Fin 3 → ZMod L) × (Fin 2 × Fin 2))) ≠ 0 :=
  flatPacketD_ne_zero cliffordThree chartSpinor_fixed star_chartSpinor_dotProduct
    (famMu_pos hk) _ (fun _ => by unfold famN; positivity) (fun _ => famN_lt hk hQ hL)

set_option maxHeartbeats 1600000 in
/-- ★★ **One resting clock of the family.** The lattice `L = 65536 Q k`, `Q ≥ 10⁴⁰ k⁸`; the
messenger `j` of UD-321 with momentum `1/k` of its own and rest energy `10⁻⁶/k²`, its window of
`10¹⁷ k³` momenta per axis; a two-level clock of rate `50/Q` at the site `sv Q k` with
`3 sv = 4 τ n̂_j`, `τ ≤ 6144`, so `4 τ Q k` from the origin, and one axis `i₀` with
`τ n̂_{j,i₀} ≥ 12288`; the gate "not within `π/(20000 k)` on every axis". With `T = τ Q k`: at
every reading time within `T/(46000 k)` of `T` the pointer has a tick count `N`, and `N` ticks
of `2π/(50/Q)` are within `(3π/2)(T/(5900 k) − T/(46000 k)) + 7πQ/50` of
`T (1 − 1/(5900 k))`. -/
theorem torus_family_count {Q k τ : ℕ} (hk : 1 ≤ k) (hQ : 10 ^ 40 * k ^ 8 ≤ Q)
    (hL : L = 65536 * Q * k) (e₁ : (Fin 3 → ZMod L) × (Fin 2 × Fin 2) ≃ Fin (a + 1))
    (j : Fin 4) (sv : Fin 3 → ℕ) (hsv : ∀ l, 3 * sv l = 4 * τ * isoDir j l) (hτ : τ ≤ 6144)
    (i₀ : Fin 3) (hi₀ : 12288 ≤ τ * isoDir j i₀) {t : ℝ}
    (ht1 : (τ : ℝ) * Q * k - (τ : ℝ) * Q * k / (46000 * k) ≤ t)
    (ht2 : t ≤ (τ : ℝ) * Q * k + (τ : ℝ) * Q * k / (46000 * k)) :
    ∃ N : ℕ, IsTickCount {x : EchoSigma (a * (1 + 1) + 1) | x.2 ∈ readyArc 2}
          {x : EchoSigma (a * (1 + 1) + 1) | x.2 ∈ displayArc}
          (fun s => coincFlow e₁ (Equiv.refl (Fin 2))
            (latticeDiracHam (L := L) (fun i : Fin 3 => pauli 0 ⊗ₖ pauli i)
              (pauli 2 ⊗ₖ (1 : Matrix (Fin 2) (Fin 2) ℂ)) 2 (famMu k))
            (tickClockH (50 / (Q : ℝ))) 0
            (gateOp (Prod.fst : (Fin 3 → ZMod L) × (Fin 2 × Fin 2) → Fin 3 → ZMod L)
              (fun _ : Fin 2 => famSite L Q k sv)
              (fun k' k'' => ¬ torusNear L (fun _ => Real.pi / (20000 * k)) k' k'') tickClockY)
            trainF_periodic (scaledTrainF_periodic (50 / (8 * (Q : ℝ)))) contDiff_trainF
            (contDiff_scaledTrainF (50 / (8 * (Q : ℝ)))) s
            ((idxArenaEquiv (prodIdx e₁ (Equiv.refl (Fin 2)))
              (prodRay (Projectivization.mk ℂ _ (famPacket_ne_zero hk hQ hL j))
                (Projectivization.mk ℂ tickClockVec tickClockVec_ne_zero)), arrivalFibre),
              ((((1 / 12 : ℝ) : CircleFibre)), (0 : AddCircle (1 : ℝ)))))
          t N
        ∧ |(N : ℝ) * (2 * Real.pi / (50 / (Q : ℝ)))
            - ((τ : ℝ) * Q * k - (τ : ℝ) * Q * k / (5900 * k))|
          ≤ 3 * Real.pi / 2 * (((τ : ℝ) * Q * k - (τ : ℝ) * Q * k / (46000 * k))
              - ((τ : ℝ) * Q * k - (τ : ℝ) * Q * k / (5900 * k)))
            + 7 * Real.pi / (50 / (Q : ℝ)) := by
  have hk1 : (1 : ℝ) ≤ k := by exact_mod_cast hk
  have hk0 : (0 : ℝ) < k := by linarith
  have hQr : (10 : ℝ) ^ 40 * (k : ℝ) ^ 8 ≤ Q := by exact_mod_cast hQ
  have hk8 : (1 : ℝ) ≤ (k : ℝ) ^ 8 := one_le_pow₀ hk1
  have hQ0 : (0 : ℝ) < Q := lt_of_lt_of_le (by positivity) hQr
  have hQ1 : 1 ≤ Q := by
    have : 1 ≤ 10 ^ 40 * k ^ 8 := Nat.one_le_iff_ne_zero.2 (by positivity)
    omega
  have hLr : (L : ℝ) = 65536 * Q * k := by rw [hL]; push_cast; ring
  have hπ := Real.pi_lt_d2
  have hπ1 := Real.pi_gt_d2
  have hπ0 := Real.pi_pos
  have hτr : (τ : ℝ) ≤ 6144 := by exact_mod_cast hτ
  have hτ0 : (0 : ℝ) ≤ τ := Nat.cast_nonneg _
  have hi₀r : (12288 : ℝ) ≤ (τ : ℝ) * (isoDir j i₀ : ℝ) := by exact_mod_cast hi₀
  have hn3 := isoDir_cast_le j
  have hn0 : ∀ l, (0 : ℝ) ≤ isoDir j l := fun l => Nat.cast_nonneg _
  set T : ℝ := (τ : ℝ) * Q * k with hT
  have hT0 : 0 ≤ T := by positivity
  have hTpos : 0 < T := by
    have : (0 : ℝ) < τ := by
      by_contra h
      rw [not_lt] at h
      have : (τ : ℝ) = 0 := le_antisymm h hτ0
      rw [this] at hi₀r
      linarith
    positivity
  set εa : ℝ := Real.pi / (200000 * (k : ℝ) ^ 2) with hεa
  have hεa0 : 0 ≤ εa := by positivity
  have hεak : εa * k ≤ Real.pi / 200000 := by
    have e : εa * k = Real.pi / 200000 / k := by
      rw [hεa]
      field_simp
    rw [e]
    exact div_le_self (by positivity) hk1
  -- the box's angles at `T`, in absolute value
  have hA : ∀ l, Real.pi * τ * (isoDir j l : ℝ) / 24576 - εa
        ≤ |2 * Real.pi / L * groupVelD 2 (famMu k) (famMom k j) l| * T
      ∧ |2 * Real.pi / L * groupVelD 2 (famMu k) (famMom k j) l| * T
        ≤ Real.pi * τ * (isoDir j l : ℝ) / 24576 + εa := fun l => by
    have h := fam_angle_le hk hQ1 hL hτ j l
    have e : |2 * Real.pi / L * groupVelD 2 (famMu k) (famMom k j) l| * T
        = |2 * Real.pi / L * groupVelD 2 (famMu k) (famMom k j) l * T| := by
      rw [abs_mul (2 * Real.pi / L * groupVelD 2 (famMu k) (famMom k j) l) T,
        abs_of_nonneg hT0]
    rw [e]
    have hθ : 0 ≤ Real.pi * τ * (isoDir j l : ℝ) / 24576 := by positivity
    have h1 := (abs_le.1 h).1
    have h2 := abs_sub_abs_le_abs_sub
      (2 * Real.pi / L * groupVelD 2 (famMu k) (famMom k j) l * T)
      (Real.pi * τ * (isoDir j l : ℝ) / 24576)
    rw [abs_of_nonneg hθ] at h2
    exact ⟨by
      linarith [le_abs_self (2 * Real.pi / L * groupVelD 2 (famMu k) (famMom k j) l * T)],
      by linarith⟩
  have hθhi : ∀ l, Real.pi * τ * (isoDir j l : ℝ) / 24576 ≤ 3 * Real.pi / 4 := fun l => by
    have h1 : (τ : ℝ) * (isoDir j l : ℝ) ≤ 6144 * 3 :=
      mul_le_mul hτr (hn3 l) (hn0 l) (by norm_num)
    have := mul_le_mul_of_nonneg_left h1 hπ0.le
    linarith
  have hθlo : Real.pi / 2 ≤ Real.pi * τ * (isoDir j i₀ : ℝ) / 24576 := by
    have := mul_le_mul_of_nonneg_left hi₀r hπ0.le
    linarith
  -- the site
  have hsvr : ∀ l, (sv l : ℝ) = 4 * τ * (isoDir j l : ℝ) / 3 := fun l => by
    have h := hsv l
    have h' : (3 : ℝ) * sv l = 4 * τ * isoDir j l := by exact_mod_cast h
    linarith
  have hsite : ∀ l, (famSite L Q k sv l).val = sv l * Q * k := fun l => by
    refine ZMod.val_natCast_of_lt ?_
    have h1 : sv l ≤ 24576 := by
      have := hsv l
      have h2 : τ * isoDir j l ≤ 6144 * 3 := Nat.mul_le_mul hτ (isoDir_le j l)
      have h3 : 4 * τ * isoDir j l = 4 * (τ * isoDir j l) := by ring
      omega
    rw [hL]
    calc sv l * Q * k ≤ 24576 * Q * k := Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ h1)
      _ < 65536 * Q * k := by
        have : 0 < Q * k := Nat.mul_pos (by omega) (by omega)
        nlinarith
  have harg : ∀ l, 2 * Real.pi * ((famSite L Q k sv l).val : ℝ) / L
      = Real.pi * τ * (isoDir j l : ℝ) / 24576 := fun l => by
    rw [hsite, hLr]
    push_cast
    rw [hsvr]
    field_simp
    ring
  -- the widths
  have hδ0 : (0 : ℝ) ≤ Real.pi / (60000 * k) := by positivity
  have hδπ : Real.pi / (60000 * k) ≤ Real.pi := by
    rw [div_le_iff₀ (by positivity)]
    nlinarith
  have hδ1 : Real.pi / (60000 * k) ≤ 1 := by
    rw [div_le_iff₀ (by positivity)]
    nlinarith
  have hγ : Real.cos (Real.pi / (60000 * k)) < 1 := by
    have h1 := sq_div_four_le_one_sub_cos (δ := Real.pi / (60000 * k))
      (by rw [abs_of_pos (by positivity)]; exact hδ1)
    have h2 : 0 < (Real.pi / (60000 * k)) ^ 2 / 4 := by positivity
    linarith
  have hw2 : 2 * (Real.pi / (60000 * k)) ≤ Real.pi / (20000 * k) := by
    have e : 2 * (Real.pi / (60000 * k)) = Real.pi / (20000 * k) * (2 / 3) := by
      field_simp
      ring
    rw [e]
    have : 0 < Real.pi / (20000 * k) := by positivity
    linarith
  have hwπ : Real.pi / (20000 * k) + 2 * (Real.pi / (60000 * k)) ≤ Real.pi := by
    have a1 : Real.pi / (20000 * k) ≤ Real.pi / 20000 :=
      div_le_div_of_nonneg_left hπ0.le (by norm_num) (by linarith)
    have a2 : Real.pi / (60000 * k) ≤ Real.pi / 60000 :=
      div_le_div_of_nonneg_left hπ0.le (by norm_num) (by linarith)
    linarith
  have hεaδ : εa < Real.pi / (60000 * k) := by
    rw [hεa, div_lt_div_iff₀ (by positivity) (by positivity)]
    nlinarith
  have hwT : ∀ (D : ℝ), 0 < D → (T - (T - T / (D * k))) = T / (D * k) := fun D _ => by ring
  have hTk : ∀ (c D : ℝ), 0 < D → c * (T / (D * k)) = c * T / D / k := fun c D hD => by
    field_simp
  -- the tail
  have htc : T + T / (46000 * k) ≤ 7000 * Q * k := by
    have h1 : T / (46000 * k) ≤ T := div_le_self hT0 (by nlinarith)
    have h2 : T ≤ 6144 * Q * k := by
      rw [hT]
      have := mul_le_mul_of_nonneg_right hτr (by positivity : (0 : ℝ) ≤ Q * k)
      linarith [show (τ : ℝ) * Q * k = τ * (Q * k) by ring,
        show (6144 : ℝ) * Q * k = 6144 * (Q * k) by ring]
    have h3 : T / (46000 * k) ≤ 6144 * Q * k / 46000 := by
      rw [div_le_div_iff₀ (by positivity) (by norm_num)]
      nlinarith [mul_le_mul_of_nonneg_right h2 (by norm_num : (0 : ℝ) ≤ 46000)]
    nlinarith
  obtain ⟨N, hN, hb⟩ := torus_tickClock_aimed_time e₁ (G₁ := 0) cliffordThree chartSpinor_fixed
    star_chartSpinor_dotProduct (famMu_pos hk) Matrix.isHermitian_zero trainF_periodic
    (scaledTrainF_periodic (50 / (8 * (Q : ℝ)))) contDiff_trainF
    (contDiff_scaledTrainF (50 / (8 * (Q : ℝ)))) (fastLo Q j)
    (Nw := fun _ => famN k) (fun _ => by unfold famN; positivity)
    (fun _ => famN_lt hk hQ hL) (famMom k j)
    (wk := fun _ => (famN k : ℕ) * (2 * Real.pi / L)) (fun _ => by positivity)
    (abs_angleZD_window_le (fastLo Q j) (famMom k j)
      (fun l => famMom_eq_angle hk hQ1 hL j l) (famN k))
    (famPacket_ne_zero hk hQ hL j)
    (θ := arrivalFibre)
    (ψ := ((((1 / 12 : ℝ) : CircleFibre)), (0 : AddCircle (1 : ℝ))))
    trainF_lift_zero (scaledTrainF_lift_zero _)
    (R := 50 / (Q : ℝ)) (by positivity)
    (by rw [scaledTrainF_deriv_lift_zero]; ring)
    (rep_coe_of_mem_Ioc ⟨by norm_num, by norm_num⟩)
    (famSite L Q k sv)
    (w := fun _ => Real.pi / (20000 * k)) (δ := fun _ => Real.pi / (60000 * k))
    (fun _ => hδ0) (fun _ => hγ)
    (fun _ => hw2)
    (fun _ => hwπ)
    (ε := 1 / (10 ^ 6 * k)) (ta := T - T / (5900 * k)) (tb := T - T / (46000 * k))
    (tc := T + T / (46000 * k)) (T := T)
    (fun l => by
      have h := (hA l)
      rw [harg l]
      have hd : |Real.pi * τ * (isoDir j l : ℝ) / 24576
          - 2 * Real.pi / L * groupVelD 2 (famMu k) (famMom k j) l * T| ≤ εa := by
        have := fam_angle_le hk hQ1 hL hτ j l
        rw [abs_sub_comm]
        exact this
      rw [← Real.cos_abs (Real.pi * τ * (isoDir j l : ℝ) / 24576 - _)]
      exact Real.cos_lt_cos_of_nonneg_of_le_pi (abs_nonneg _) hδπ (lt_of_le_of_lt hd hεaδ))
    (by positivity)
    (flatTailD_fam_le hk hQ hL (by positivity) htc)
    (by
      have : T / (5900 * k) ≤ T := div_le_self hT0 (by nlinarith)
      linarith)
    (by
      have : T / (46000 * k) ≤ T / (5900 * k) :=
        div_le_div_of_nonneg_left hT0 (by positivity) (by nlinarith)
      linarith)
    (by
      have : 0 ≤ T / (46000 * k) := by positivity
      linarith)
    (by
      have : 0 ≤ T / (46000 * k) := by positivity
      linarith)
    (i₀ := i₀)
    (by
      rw [hwT 5900 (by norm_num)]
      have h := (hA i₀).1
      have e : |2 * Real.pi / L * groupVelD 2 (famMu k) (famMom k j) i₀| * (T / (5900 * k))
          = |2 * Real.pi / L * groupVelD 2 (famMu k) (famMom k j) i₀| * T / 5900 / k := by
        field_simp
      have e2 : Real.pi / (20000 * k) + 2 * (Real.pi / (60000 * k))
          = Real.pi / 12000 / k := by
        field_simp
        ring
      rw [e, e2, div_lt_div_iff_of_pos_right hk0]
      have h3 : εa ≤ Real.pi / 200000 := by
        have := hεak
        nlinarith
      linarith)
    (by
      have h := (hA i₀).2
      have h2 := hθhi i₀
      have e2 : Real.pi / (20000 * k) + 2 * (Real.pi / (60000 * k)) ≤ Real.pi / 12000 := by
        have : Real.pi / (20000 * k) + 2 * (Real.pi / (60000 * k))
            = Real.pi / 12000 / k := by
          field_simp
          ring
        rw [this]
        exact div_le_self (by positivity) hk1
      have h3 : εa ≤ Real.pi / 200000 := by
        have := hεak
        nlinarith
      linarith)
    (fun l => by
      rw [hwT 46000 (by norm_num)]
      have h := (hA l).2
      have h2 := hθhi l
      have e : |2 * Real.pi / L * groupVelD 2 (famMu k) (famMom k j) l| * (T / (46000 * k))
          = |2 * Real.pi / L * groupVelD 2 (famMu k) (famMom k j) l| * T / 46000 / k := by
        field_simp
      have e2 : Real.pi / (20000 * k) - 2 * (Real.pi / (60000 * k))
          = Real.pi / 60000 / k := by
        field_simp
        ring
      rw [e, e2, div_le_div_iff_of_pos_right hk0]
      have h3 : εa ≤ Real.pi / 200000 := by
        have := hεak
        nlinarith
      linarith)
    (fun l => by
      have e0 : T + T / (46000 * k) - T = T / (46000 * k) := by ring
      rw [e0]
      have h := (hA l).2
      have h2 := hθhi l
      have e : |2 * Real.pi / L * groupVelD 2 (famMu k) (famMom k j) l| * (T / (46000 * k))
          = |2 * Real.pi / L * groupVelD 2 (famMu k) (famMom k j) l| * T / 46000 / k := by
        field_simp
      have e2 : Real.pi / (20000 * k) - 2 * (Real.pi / (60000 * k))
          = Real.pi / 60000 / k := by
        field_simp
        ring
      rw [e, e2, div_le_div_iff_of_pos_right hk0]
      have h3 : εa ≤ Real.pi / 200000 := by
        have := hεak
        nlinarith
      linarith)
    (by
      have e : 50 / (Q : ℝ) / 4 * (1 / (10 ^ 6 * k))
          * (T + T / (46000 * k) - (T - T / (46000 * k)))
          = τ / (1840000000 * (k : ℝ)) := by
        rw [hT]
        field_simp
        ring
      rw [e, div_le_iff₀ (by positivity)]
      nlinarith)
    (by
      have e : 50 / (Q : ℝ) / 4 * (1 / (10 ^ 6 * k)) * (T - T / (5900 * k))
          = τ / 80000 - τ / (472000000 * (k : ℝ)) := by
        rw [hT]
        field_simp
        ring
      rw [e]
      have : 0 ≤ (τ : ℝ) / (472000000 * (k : ℝ)) := by positivity
      linarith)
    t ht1 ht2
  exact ⟨N, hN, hb⟩

/-- **A reading of the family, as a length**: within `24 Q` of `4 τ Q k`, for `τ ≤ 6144`. -/
theorem family_reading_le {Q k τ N : ℕ} (hk : 1 ≤ k) (hQ : 0 < (Q : ℝ)) (hτ : τ ≤ 6144)
    (h : |(N : ℝ) * (2 * Real.pi / (50 / (Q : ℝ)))
        - ((τ : ℝ) * Q * k - (τ : ℝ) * Q * k / (5900 * k))|
      ≤ 3 * Real.pi / 2 * (((τ : ℝ) * Q * k - (τ : ℝ) * Q * k / (46000 * k))
          - ((τ : ℝ) * Q * k - (τ : ℝ) * Q * k / (5900 * k)))
        + 7 * Real.pi / (50 / (Q : ℝ))) :
    |restReading Q N - 4 * ((τ : ℝ) * Q * k)| ≤ 24 * Q := by
  have hk0 : (0 : ℝ) < k := by
    have : (1 : ℝ) ≤ k := by exact_mod_cast hk
    linarith
  have hτr : (τ : ℝ) ≤ 6144 := by exact_mod_cast hτ
  have hτ0 : (0 : ℝ) ≤ τ := Nat.cast_nonneg _
  have hπ := Real.pi_lt_d2
  have hπ0 := Real.pi_pos
  have e1 : (τ : ℝ) * Q * k / (5900 * k) = τ * Q / 5900 := by field_simp
  have e2 : (τ : ℝ) * Q * k / (46000 * k) = τ * Q / 46000 := by field_simp
  have e3 : 7 * Real.pi / (50 / (Q : ℝ)) = 7 * Real.pi * Q / 50 := by field_simp
  rw [e1, e2, e3] at h
  have a := abs_le.1 h
  have hu : (τ : ℝ) * Q ≤ 6144 * Q := mul_le_mul_of_nonneg_right hτr hQ.le
  have hu0 : (0 : ℝ) ≤ τ * Q := by positivity
  have hπu : Real.pi * (τ * Q) ≤ 3.15 * (6144 * Q) :=
    mul_le_mul hπ.le hu hu0 (by norm_num)
  have hπQ : Real.pi * Q ≤ 3.15 * Q := mul_le_mul_of_nonneg_right hπ.le hQ.le
  have hπu0 : 0 ≤ Real.pi * (τ * Q) := by positivity
  rw [restReading, abs_le]
  constructor <;> nlinarith

set_option maxHeartbeats 3200000 in
/-- ★★★ **The resting group's chart of the first event along the family.** For `k ≥ 1`,
`Q ≥ 10⁴⁰ k⁸`, `L = 65536 Q k`: the four clocks of UD-321 at `8192 Q k n̂_j` and the fifth of
UD-331 at `20480 Q k` on the first axis, with the family's messengers. At reading times within
`1/(46000 k)` of the arrival times `6144 Q k` and `5120 Q k` there are tick counts `M j`, `MF`,
each of its own flow, whose readings `4 · M · 2π/(50/Q)` are within `24 Q` of the clocks'
distances `24576 Q k` and `20480 Q k`; and every point `(T, y)` that fits them within `24 Q`
has `‖y‖ ≤ 528 Q` and `|T| ≤ 216 Q`. The distances grow as `k`, the bounds do not. -/
theorem torus_rest_family_chart {L : ℕ} [NeZero L] {a Q k : ℕ} (hk : 1 ≤ k)
    (hQ : 10 ^ 40 * k ^ 8 ≤ Q) (hL : L = 65536 * Q * k)
    (e₁ : (Fin 3 → ZMod L) × (Fin 2 × Fin 2) ≃ Fin (a + 1)) (t : Fin 4 → ℝ)
    (ht1 : ∀ j, (6144 : ℕ) * (Q : ℝ) * k - (6144 : ℕ) * (Q : ℝ) * k / (46000 * k) ≤ t j)
    (ht2 : ∀ j, t j ≤ (6144 : ℕ) * (Q : ℝ) * k + (6144 : ℕ) * (Q : ℝ) * k / (46000 * k))
    {tF : ℝ}
    (htF1 : (5120 : ℕ) * (Q : ℝ) * k - (5120 : ℕ) * (Q : ℝ) * k / (46000 * k) ≤ tF)
    (htF2 : tF ≤ (5120 : ℕ) * (Q : ℝ) * k + (5120 : ℕ) * (Q : ℝ) * k / (46000 * k)) :
    ∃ (M : Fin 4 → ℕ) (MF : ℕ),
      (∀ j, IsTickCount {x : EchoSigma (a * (1 + 1) + 1) | x.2 ∈ readyArc 2}
          {x : EchoSigma (a * (1 + 1) + 1) | x.2 ∈ displayArc}
          (fun s => coincFlow e₁ (Equiv.refl (Fin 2))
            (latticeDiracHam (L := L) (fun i : Fin 3 => pauli 0 ⊗ₖ pauli i)
              (pauli 2 ⊗ₖ (1 : Matrix (Fin 2) (Fin 2) ℂ)) 2 (famMu k))
            (tickClockH (50 / (Q : ℝ))) 0
            (gateOp (Prod.fst : (Fin 3 → ZMod L) × (Fin 2 × Fin 2) → Fin 3 → ZMod L)
              (fun _ : Fin 2 => famSite L Q k (fun l => 8192 * isoDir j l))
              (fun k' k'' => ¬ torusNear L (fun _ => Real.pi / (20000 * k)) k' k'') tickClockY)
            trainF_periodic (scaledTrainF_periodic (50 / (8 * (Q : ℝ)))) contDiff_trainF
            (contDiff_scaledTrainF (50 / (8 * (Q : ℝ)))) s
            ((idxArenaEquiv (prodIdx e₁ (Equiv.refl (Fin 2)))
              (prodRay (Projectivization.mk ℂ _ (famPacket_ne_zero hk hQ hL j))
                (Projectivization.mk ℂ tickClockVec tickClockVec_ne_zero)), arrivalFibre),
              ((((1 / 12 : ℝ) : CircleFibre)), (0 : AddCircle (1 : ℝ)))))
          (t j) (M j))
      ∧ IsTickCount {x : EchoSigma (a * (1 + 1) + 1) | x.2 ∈ readyArc 2}
          {x : EchoSigma (a * (1 + 1) + 1) | x.2 ∈ displayArc}
          (fun s => coincFlow e₁ (Equiv.refl (Fin 2))
            (latticeDiracHam (L := L) (fun i : Fin 3 => pauli 0 ⊗ₖ pauli i)
              (pauli 2 ⊗ₖ (1 : Matrix (Fin 2) (Fin 2) ℂ)) 2 (famMu k))
            (tickClockH (50 / (Q : ℝ))) 0
            (gateOp (Prod.fst : (Fin 3 → ZMod L) × (Fin 2 × Fin 2) → Fin 3 → ZMod L)
              (fun _ : Fin 2 => famSite L Q k (![20480, 0, 0] : Fin 3 → ℕ))
              (fun k' k'' => ¬ torusNear L (fun _ => Real.pi / (20000 * k)) k' k'') tickClockY)
            trainF_periodic (scaledTrainF_periodic (50 / (8 * (Q : ℝ)))) contDiff_trainF
            (contDiff_scaledTrainF (50 / (8 * (Q : ℝ)))) s
            ((idxArenaEquiv (prodIdx e₁ (Equiv.refl (Fin 2)))
              (prodRay (Projectivization.mk ℂ _ (famPacket_ne_zero hk hQ hL 0))
                (Projectivization.mk ℂ tickClockVec tickClockVec_ne_zero)), arrivalFibre),
              ((((1 / 12 : ℝ) : CircleFibre)), (0 : AddCircle (1 : ℝ)))))
          tF MF
      ∧ FiveReadingsNear ![restReading Q (M 0), restReading Q (M 1), restReading Q (M 2),
          restReading Q (M 3), restReading Q MF] (restDistsFirst ((Q : ℝ) * k)) 0 (24 * Q)
      ∧ ∀ T y, FitsFive (restPlacesFirst ((Q : ℝ) * k))
          ![restReading Q (M 0), restReading Q (M 1), restReading Q (M 2),
            restReading Q (M 3), restReading Q MF] (24 * Q) T y →
          ‖y‖ ≤ 528 * Q ∧ |T| ≤ 216 * Q := by
  have hk1 : (1 : ℝ) ≤ k := by exact_mod_cast hk
  have hQr : (10 : ℝ) ^ 40 * (k : ℝ) ^ 8 ≤ Q := by exact_mod_cast hQ
  have hk8 : (1 : ℝ) ≤ (k : ℝ) ^ 8 := one_le_pow₀ hk1
  have hQ0 : (0 : ℝ) < Q := lt_of_lt_of_le (by positivity) hQr
  have hQk : (0 : ℝ) < Q * k := by positivity
  have hcount := fun j => torus_family_count (τ := 6144) hk hQ hL e₁ j
    (fun l => 8192 * isoDir j l) (fun l => by ring) le_rfl
    ((![0, 1, 2, 0] : Fin 4 → Fin 3) j) (by fin_cases j <;> decide) (ht1 j) (ht2 j)
  choose M hM using hcount
  obtain ⟨MF, hMF, hMFb⟩ := torus_family_count (τ := 5120) hk hQ hL e₁ 0
    (![20480, 0, 0] : Fin 3 → ℕ) (fun l => by fin_cases l <;> decide) (by norm_num) 0
    (by decide) htF1 htF2
  have hr : ∀ j, |restReading Q (M j) - 4 * (((6144 : ℕ) : ℝ) * Q * k)| ≤ 24 * Q :=
    fun j => family_reading_le hk hQ0 (by norm_num) (hM j).2
  have hrF : |restReading Q MF - 4 * (((5120 : ℕ) : ℝ) * Q * k)| ≤ 24 * Q :=
    family_reading_le hk hQ0 (by norm_num) hMFb
  have hnear : FiveReadingsNear ![restReading Q (M 0), restReading Q (M 1),
      restReading Q (M 2), restReading Q (M 3), restReading Q MF]
      (restDistsFirst ((Q : ℝ) * k)) 0 (24 * Q) := by
    intro i
    fin_cases i
    · exact (show |restReading Q (M 0) - 0 - 1024 * ((Q : ℝ) * k) * 24| ≤ 24 * Q by
        convert hr 0 using 2
        push_cast
        ring)
    · exact (show |restReading Q (M 1) - 0 - 1024 * ((Q : ℝ) * k) * 24| ≤ 24 * Q by
        convert hr 1 using 2
        push_cast
        ring)
    · exact (show |restReading Q (M 2) - 0 - 1024 * ((Q : ℝ) * k) * 24| ≤ 24 * Q by
        convert hr 2 using 2
        push_cast
        ring)
    · exact (show |restReading Q (M 3) - 0 - 1024 * ((Q : ℝ) * k) * 24| ≤ 24 * Q by
        convert hr 3 using 2
        push_cast
        ring)
    · exact (show |restReading Q MF - 0 - 1024 * ((Q : ℝ) * k) * 20| ≤ 24 * Q by
        convert hrF using 2
        push_cast
        ring)
  refine ⟨M, MF, fun j => (hM j).1, hMF, hnear, fun T y hf => ?_⟩
  have he : 24 * (Q : ℝ) ≤ 24 * ((Q : ℝ) * k) := by nlinarith
  have := rest_chart_linear_first hQk he hnear hf
  rw [sub_zero] at this
  exact ⟨this.1.trans (by linarith), this.2.trans (by linarith)⟩

end Count

end CSD.RecordLayer

end
