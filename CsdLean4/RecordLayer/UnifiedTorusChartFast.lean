/-
Copyright (c) 2026 Zayn Blore. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zayn Blore
-/
module

public import CsdLean4.RecordLayer.UnifiedTorusChartIsotropic

/-!
# Messengers of one speed, whatever the size of the momentum

**Category:** 7-SigmaLayer (the record layer). BACKLOG #444 — the author's programme "From `Σ`
to physical spacetime", statement S1 of `specs/unified-m7-feasibility.md`, obligations UO-17
and UO-29; ninth brick: a chart in which every observer converts its count with the lattice's
own speed `2J`, for messengers whose momenta have different sizes. No new assumption.

UD-320's messengers have one speed because they were given one size of momentum. Here the
carrier's rest energy `μ` is small against the energy of its momentum. The lattice's group
velocity at the momentum `k`, `S = Σ_j k_j²`, is then `2J k/√S` within the fraction
`2S + μ²/(3J² S)` of `2J`: the speed is `2J` whatever the direction and whatever the size of
`k`, as long as `μ²/J² ≪ S ≪ 1`. No `1/μ` enters, and `μ = 0` is allowed in this bound.

The instance: three axes, `L = 65536 Q` sites per axis, `J = 2`, `μ = 10⁻⁶`. Four messengers
with the momenta `(π/32768) m n̂`, `n̂ = (3, 0, 0)`, `(0, 3, 0)`, `(0, 0, 3)`, `(2, 2, 1)` and
`m = 1, 2, 3, 4`: sizes `κ, 2κ, 3κ, 4κ` with `κ = 3π/32768`. Four clocks at the sites
`8192 Q n̂`, all at the distance `24576 Q` from the origin. Every observer converts its count
with the speed `4 = 2J`.

* ★★ `abs_groupVelD_sub_light_le` — **each component of the lattice's group velocity is within
  `(|k_i|/√S) (4J S + 2μ²/(3J S))` of `2J k_i/√S`**, for `J > 0`, `|k_j| ≤ 1/2`, `S > 0`, and
  any `μ`;
* `norm_groupVelVec_sub_light_le`, ★★ `abs_norm_groupVelVec_sub_light_le` — **the speed is
  `2J` within `4J S + 2μ²/(3J S)`**;
* `fastMu`, `fastMult`, `fastMom`, `fastK`, `fastT`, `fastLo`, `fastSite` and their values;
  `fast_defect_le`; ★ `abs_norm_groupVelVec_fast_sub_le` — the four speeds are `4` within
  `148/10⁷`; `fast_angle_le` — each box is within `π/200000` of its clock's angles at the
  time `fastT`;
* `flatTailD_fast_eq`, `flatTailD_fast_le`, `fastPacket_ne_zero`;
* ★★ `torus_fast_counts` — the four counts with the flow time each is near;
* ★★★ `torus_fast_chart_instance` — **four resting clocks at one distance, four messengers
  with momenta of four sizes, and the lattice's speed for all**: the four counts are at least
  `48800` and agree within `76`, and every point whose distance to each site is `4` times
  that observer's count times the tick length is within `865 Q` of the origin. The clocks are
  `24576 Q` away.

## Exact scope

* **Nearly massless, not massless.** The packet estimates need `μ > 0`. Here `μ = 10⁻⁶`,
  under a thousandth of the energy of the smallest momentum. The speed is `2J` only for
  momenta with `μ²/J² ≪ S ≪ 1`: a messenger with a much smaller momentum is slower, and one
  with a much larger momentum meets the lattice's anisotropy. The kinematic bound itself holds
  at `μ = 0`; no packet is run there.
* **Four sizes and four directions in the instance**, each messenger with its own of both;
  the sizes span a factor `4`. The kinematic bound holds for every momentum with `|k_j| ≤ 1/2`
  and `S > 0`. No direction with a negative component is run.
* **The speed is the lattice's `2J`, a constant of the dynamics, and it is still supplied to
  the chart.** The observers do not find it from their records here. UD-319 reads a speed
  from a count and a distance; that is not combined with this instance.
* **The departures from `2J` are bounded, not removed, and they enter at the gate.** Each box
  arrives within `π/200000` of its clock's angles, inside the half-width `π/60000` of the
  gate's tolerance. One accuracy, not a limit: `865 Q` against `24576 Q`.
* **The counts agree, they are not shown equal.** Within `76` of each other out of at least
  `48800`.
* **The places, the rate and the geometry constant are supplied; a point with the read
  distances is supposed; four flows, not put in one arena here; fixed clocks; one fibre and
  one start for each pointer.** All times are flow times (UA-7). UO-17 and UO-29 are not met.

## References

`specs/future-work.md` (records to spacetime); `specs/unified-record-spacetime-plan.md` (UA-18,
UO-17, UO-29, UD-207, UD-316, UD-318, UD-319, UD-320); `specs/unified-m7-feasibility.md` (S1);
`RecordLayer/UnifiedTorusChart.lean` (`torus_resting_counts`, `groupVelVec`);
`RecordLayer/UnifiedTorusChartIsotropic.lean` (UD-320: `isoDir`, `isoPlace`,
`iso_geometry_const`, `sq_sub_sin_sq_le`, `norm_contVel`);
`RecordLayer/UnifiedTorusChartInstance.lean` (UD-316: `chartSpinor`,
`sq_div_four_le_one_sub_cos`); `RecordLayer/UnifiedTorusChartOblique.lean` (UD-318:
`abs_angleZD_window_le`); `RecordLayer/RadarTrilateration.lean` (`trilateration_stable`);
`RecordLayer/TorusArrivalInstance.lean` (`flatPacketD_ne_zero`); `CV/DiracAnisotropy.lean`
(`groupVelD`, `latticeED_sq`, `massless_groupSpeed_defect`, `lattice_dilation_defect_d`,
`massless_anisotropy`).
-/

@[expose] public section

noncomputable section

open CSD.CV CSD.LF4 Projectivization Matrix.UnitaryGroup MeasureTheory NormedSpace Set
open scoped Manifold ContDiff Matrix Matrix.Norms.L2Operator LinearAlgebra.Projectivization
open scoped Topology Kronecker RealInnerProductSpace

namespace CSD.RecordLayer

/-! ### The lattice's velocity when the rest energy is small -/

section Kinematics

variable {ι : Type*} [Fintype ι]

/-- ★★ **The lattice's group velocity is `2J` along the momentum, when the rest energy is
small against the momentum's.** For `J > 0`, any `μ`, `|k_j| ≤ 1/2` and `S = Σ_j k_j² > 0`:
each component is within `(|k_i|/√S) (4J S + 2μ²/(3J S))` of `2J k_i/√S`. -/
theorem abs_groupVelD_sub_light_le {J μ : ℝ} (hJ : 0 < J) (k : ι → ℝ)
    (hk : ∀ i, |k i| ≤ 1 / 2) (hS : 0 < ∑ j, k j ^ 2) (i : ι) :
    |groupVelD J μ k i - 2 * J * k i / Real.sqrt (∑ j, k j ^ 2)|
      ≤ |k i| / Real.sqrt (∑ j, k j ^ 2)
        * (4 * J * (∑ j, k j ^ 2) + 2 * μ ^ 2 / (3 * J * ∑ j, k j ^ 2)) := by
  have hkS : ∀ j, k j ^ 2 ≤ ∑ j, k j ^ 2 := fun j =>
    Finset.single_le_sum (f := fun j => k j ^ 2) (fun j _ => sq_nonneg _) (Finset.mem_univ j)
  have hE2 : latticeED J μ k ^ 2 = μ ^ 2 + ∑ j, (2 * J * Real.sin (k j)) ^ 2 :=
    latticeED_sq J μ k
  have hE0 : 0 ≤ latticeED J μ k := latticeED_nonneg J μ k
  have hv : groupVelD J μ k i = 2 * J ^ 2 * Real.sin (2 * k i) / latticeED J μ k := by
    show 2 * J * (2 * J * Real.sin (k i)) * Real.cos (k i) / latticeED J μ k = _
    rw [Real.sin_two_mul]
    ring
  have hsum1 : ∑ j, (2 * J * Real.sin (k j)) ^ 2 ≤ 4 * J ^ 2 * ∑ j, k j ^ 2 := by
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun j _ => ?_
    have h1 := Real.sin_sq_le_sq (x := k j)
    have h2 := mul_le_mul_of_nonneg_left h1 (by positivity : (0 : ℝ) ≤ 4 * J ^ 2)
    calc (2 * J * Real.sin (k j)) ^ 2 = 4 * J ^ 2 * Real.sin (k j) ^ 2 := by ring
      _ ≤ 4 * J ^ 2 * k j ^ 2 := h2
  have hsum2 : 4 * J ^ 2 * ∑ j, k j ^ 2 - ∑ j, (2 * J * Real.sin (k j)) ^ 2
      ≤ 2 * J ^ 2 * (∑ j, k j ^ 2) ^ 2 := by
    have h1 : ∀ j, k j ^ 2 - Real.sin (k j) ^ 2 ≤ k j ^ 2 * (∑ j, k j ^ 2) / 2 := fun j => by
      have h := sq_sub_sin_sq_le (x := k j) ((hk j).trans (by norm_num))
      have h' := mul_le_mul_of_nonneg_left (hkS j) (sq_nonneg (k j))
      have e : k j ^ 4 = k j ^ 2 * k j ^ 2 := by ring
      linarith
    have hq : ∑ j, 4 * J ^ 2 * (k j ^ 2 * (∑ j, k j ^ 2) / 2)
        = 2 * J ^ 2 * (∑ j, k j ^ 2) ^ 2 := by
      rw [← Finset.mul_sum, ← Finset.sum_div, ← Finset.sum_mul]
      ring
    calc 4 * J ^ 2 * ∑ j, k j ^ 2 - ∑ j, (2 * J * Real.sin (k j)) ^ 2
        = ∑ j, 4 * J ^ 2 * (k j ^ 2 - Real.sin (k j) ^ 2) := by
          rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
          exact Finset.sum_congr rfl fun j _ => by ring
      _ ≤ ∑ j, 4 * J ^ 2 * (k j ^ 2 * (∑ j, k j ^ 2) / 2) :=
          Finset.sum_le_sum fun j _ => mul_le_mul_of_nonneg_left (h1 j) (by positivity)
      _ = 2 * J ^ 2 * (∑ j, k j ^ 2) ^ 2 := hq
  have hsum3 : 7 / 2 * J ^ 2 * ∑ j, k j ^ 2 ≤ ∑ j, (2 * J * Real.sin (k j)) ^ 2 := by
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun j _ => ?_
    have h := sq_sub_sin_sq_le (x := k j) ((hk j).trans (by norm_num))
    have h1 : k j ^ 2 ≤ 1 / 4 := by
      have := pow_le_pow_left₀ (abs_nonneg (k j)) (hk j) 2
      rw [sq_abs] at this
      linarith [show ((1 : ℝ) / 2) ^ 2 = 1 / 4 by norm_num]
    have h2 := mul_le_mul_of_nonneg_left h1 (sq_nonneg (k j))
    have e : k j ^ 4 = k j ^ 2 * k j ^ 2 := by ring
    have h5 : 7 / 8 * k j ^ 2 ≤ Real.sin (k j) ^ 2 := by linarith
    calc 7 / 2 * J ^ 2 * k j ^ 2 = 4 * J ^ 2 * (7 / 8 * k j ^ 2) := by ring
      _ ≤ 4 * J ^ 2 * Real.sin (k j) ^ 2 := mul_le_mul_of_nonneg_left h5 (by positivity)
      _ = (2 * J * Real.sin (k j)) ^ 2 := by ring
  have hsin : |Real.sin (2 * k i) - 2 * k i| ≤ 2 * |k i| * ∑ j, k j ^ 2 := by
    have h := abs_sin_sub_le_cube (x := 2 * k i) (by
      rw [abs_mul, abs_two]
      linarith [hk i])
    rw [abs_mul, abs_two] at h
    have h2 : |k i| ^ 2 ≤ ∑ j, k j ^ 2 := by
      rw [sq_abs]
      exact hkS i
    have h3 := mul_le_mul_of_nonneg_left h2 (abs_nonneg (k i))
    have e : (2 * |k i|) ^ 3 / 4 = 2 * (|k i| * |k i| ^ 2) := by ring
    linarith
  have hr2 : Real.sqrt (∑ j, k j ^ 2) ^ 2 = ∑ j, k j ^ 2 := Real.sq_sqrt hS.le
  have hr0 : 0 < Real.sqrt (∑ j, k j ^ 2) := Real.sqrt_pos.2 hS
  generalize Real.sqrt (∑ j, k j ^ 2) = r at hr2 hr0 ⊢
  generalize (∑ j, k j ^ 2) = S at hkS hsum1 hsum2 hsum3 hS hsin hr2 ⊢
  generalize (∑ j, (2 * J * Real.sin (k j)) ^ 2) = A at hE2 hsum1 hsum2 hsum3
  generalize latticeED J μ k = E at hE2 hE0 hv
  have hJS : 0 ≤ J ^ 2 * S := mul_nonneg (sq_nonneg J) hS.le
  have hJr : 0 < 3 / 2 * J * r := by positivity
  have hElow : 3 / 2 * J * r ≤ E := by
    by_contra hlt
    rw [not_le] at hlt
    have h1 := mul_self_lt_mul_self hE0 hlt
    have e : 3 / 2 * J * r * (3 / 2 * J * r) = 9 / 4 * (J ^ 2 * S) := by
      rw [← hr2]
      ring
    have e2 : E ^ 2 = E * E := sq E
    linarith [sq_nonneg μ]
  have hEpos : 0 < E := hJr.trans_le hElow
  have h2Jr : 0 < 2 * J * r := by positivity
  have h2JS : 0 ≤ 2 * J ^ 2 * S ^ 2 := by positivity
  have hnum0 : 0 ≤ (2 * J ^ 2 * S ^ 2 + μ ^ 2) / (2 * J * r) := by positivity
  have hdiff : |2 * J * r - E| ≤ (2 * J ^ 2 * S ^ 2 + μ ^ 2) / (2 * J * r) := by
    rw [le_div_iff₀ h2Jr]
    have h1 : |2 * J * r - E| * (2 * J * r) ≤ |2 * J * r - E| * (2 * J * r + E) :=
      mul_le_mul_of_nonneg_left (by linarith) (abs_nonneg _)
    have h2 : |2 * J * r - E| * (2 * J * r + E) = |(2 * J * r - E) * (2 * J * r + E)| := by
      rw [abs_mul, abs_of_nonneg (by positivity : (0 : ℝ) ≤ 2 * J * r + E)]
    have h3 : (2 * J * r - E) * (2 * J * r + E) = 4 * J ^ 2 * S - A - μ ^ 2 := by
      linear_combination 4 * J ^ 2 * hr2 - hE2
    have h4 : |4 * J ^ 2 * S - A - μ ^ 2| ≤ 2 * J ^ 2 * S ^ 2 + μ ^ 2 := by
      rw [abs_le]
      constructor <;> linarith [sq_nonneg μ]
    rw [h2, h3] at h1
    exact h1.trans h4
  have einv : 1 / E - 1 / (2 * J * r) = (2 * J * r - E) / (E * (2 * J * r)) := by
    field_simp
  have key : groupVelD J μ k i - 2 * J * k i / r
      = 2 * J ^ 2 * (Real.sin (2 * k i) - 2 * k i) / E
        + 4 * J ^ 2 * k i * (1 / E - 1 / (2 * J * r)) := by
    rw [hv]
    field_simp
    ring
  have hJ2 : (0 : ℝ) ≤ 2 * J ^ 2 := by positivity
  have hJ4 : (0 : ℝ) ≤ 4 * J ^ 2 := by positivity
  have t1 : |2 * J ^ 2 * (Real.sin (2 * k i) - 2 * k i) / E|
      ≤ |k i| / r * (8 / 3 * J * S) := by
    rw [abs_div, abs_mul, abs_of_nonneg hJ2, abs_of_pos hEpos]
    calc 2 * J ^ 2 * |Real.sin (2 * k i) - 2 * k i| / E
        ≤ 2 * J ^ 2 * (2 * |k i| * S) / (3 / 2 * J * r) :=
          div_le_div₀ (mul_nonneg hJ2 (mul_nonneg (by positivity) hS.le))
            (mul_le_mul_of_nonneg_left hsin hJ2) hJr hElow
      _ = |k i| / r * (8 / 3 * J * S) := by
          field_simp
          ring
  have t2 : |4 * J ^ 2 * k i * (1 / E - 1 / (2 * J * r))|
      ≤ |k i| / r * (4 / 3 * J * S + 2 * μ ^ 2 / (3 * J * S)) := by
    rw [einv, abs_mul, abs_mul, abs_of_nonneg hJ4, abs_div,
      abs_of_pos (mul_pos hEpos h2Jr)]
    calc 4 * J ^ 2 * |k i| * (|2 * J * r - E| / (E * (2 * J * r)))
        ≤ 4 * J ^ 2 * |k i| * ((2 * J ^ 2 * S ^ 2 + μ ^ 2) / (2 * J * r)
            / (3 / 2 * J * r * (2 * J * r))) :=
          mul_le_mul_of_nonneg_left
            (div_le_div₀ hnum0 hdiff (mul_pos hJr h2Jr)
              (mul_le_mul_of_nonneg_right hElow h2Jr.le))
            (mul_nonneg hJ4 (abs_nonneg _))
      _ = |k i| / r * (4 / 3 * J * S + 2 * μ ^ 2 / (3 * J * S)) := by
          rw [← hr2]
          field_simp
          ring
  rw [key]
  refine (abs_add_le _ _).trans ?_
  have e : |k i| / r * (4 * J * S + 2 * μ ^ 2 / (3 * J * S))
      = |k i| / r * (8 / 3 * J * S) + |k i| / r * (4 / 3 * J * S + 2 * μ ^ 2 / (3 * J * S)) := by
    ring
  linarith

/-- The same as a vector: the velocity is within `4J S + 2μ²/(3J S)` of `2J k/√S`. -/
theorem norm_groupVelVec_sub_light_le {J μ : ℝ} (hJ : 0 < J) (k : ι → ℝ)
    (hk : ∀ i, |k i| ≤ 1 / 2) (hS : 0 < ∑ j, k j ^ 2) :
    ‖groupVelVec J μ k - (WithLp.toLp 2 (fun i =>
        2 * J / Real.sqrt (∑ j, k j ^ 2) * k i) : EuclideanSpace ℝ ι)‖
      ≤ 4 * J * (∑ j, k j ^ 2) + 2 * μ ^ 2 / (3 * J * ∑ j, k j ^ 2) := by
  have hB : 0 ≤ 4 * J * (∑ j, k j ^ 2) + 2 * μ ^ 2 / (3 * J * ∑ j, k j ^ 2) := by
    positivity
  have hle : ∀ i, ‖(groupVelVec J μ k - (WithLp.toLp 2 (fun i =>
        2 * J / Real.sqrt (∑ j, k j ^ 2) * k i) : EuclideanSpace ℝ ι)) i‖ ^ 2
      ≤ k i ^ 2 / (∑ j, k j ^ 2)
        * (4 * J * (∑ j, k j ^ 2) + 2 * μ ^ 2 / (3 * J * ∑ j, k j ^ 2)) ^ 2 := fun i => by
    have h := abs_groupVelD_sub_light_le (μ := μ) hJ k hk hS i
    show ‖groupVelD J μ k i - 2 * J / Real.sqrt (∑ j, k j ^ 2) * k i‖ ^ 2 ≤ _
    rw [Real.norm_eq_abs, show 2 * J / Real.sqrt (∑ j, k j ^ 2) * k i
      = 2 * J * k i / Real.sqrt (∑ j, k j ^ 2) by ring]
    calc |groupVelD J μ k i - 2 * J * k i / Real.sqrt (∑ j, k j ^ 2)| ^ 2
        ≤ (|k i| / Real.sqrt (∑ j, k j ^ 2)
          * (4 * J * (∑ j, k j ^ 2) + 2 * μ ^ 2 / (3 * J * ∑ j, k j ^ 2))) ^ 2 :=
          pow_le_pow_left₀ (abs_nonneg _) h 2
      _ = k i ^ 2 / (∑ j, k j ^ 2)
          * (4 * J * (∑ j, k j ^ 2) + 2 * μ ^ 2 / (3 * J * ∑ j, k j ^ 2)) ^ 2 := by
          rw [mul_pow, div_pow, sq_abs, Real.sq_sqrt hS.le]
  have hterm : ∑ i, ‖(groupVelVec J μ k - (WithLp.toLp 2 (fun i =>
        2 * J / Real.sqrt (∑ j, k j ^ 2) * k i) : EuclideanSpace ℝ ι)) i‖ ^ 2
      ≤ (4 * J * (∑ j, k j ^ 2) + 2 * μ ^ 2 / (3 * J * ∑ j, k j ^ 2)) ^ 2 := by
    refine (Finset.sum_le_sum fun i _ => hle i).trans (le_of_eq ?_)
    rw [← Finset.sum_mul, ← Finset.sum_div, div_self hS.ne', one_mul]
  rw [EuclideanSpace.norm_eq]
  exact (Real.sqrt_le_sqrt hterm).trans (le_of_eq (Real.sqrt_sq hB))

/-- ★★ **The speed is the lattice's `2J`, whatever the direction and the size of the
momentum, within a bound.** For `J > 0`, any `μ`, `|k_j| ≤ 1/2` and `S = Σ_j k_j² > 0`: the
lattice's group speed is within `4J S + 2μ²/(3J S)` of `2J`. -/
theorem abs_norm_groupVelVec_sub_light_le {J μ : ℝ} (hJ : 0 < J) (k : ι → ℝ)
    (hk : ∀ i, |k i| ≤ 1 / 2) (hS : 0 < ∑ j, k j ^ 2) :
    |‖groupVelVec J μ k‖ - 2 * J|
      ≤ 4 * J * (∑ j, k j ^ 2) + 2 * μ ^ 2 / (3 * J * ∑ j, k j ^ 2) := by
  have h := norm_groupVelVec_sub_light_le (μ := μ) hJ k hk hS
  have hr := Real.sqrt_pos.2 hS
  have hc : (0 : ℝ) ≤ 2 * J / Real.sqrt (∑ j, k j ^ 2) := by positivity
  have h2 := abs_norm_sub_norm_le (groupVelVec J μ k) (WithLp.toLp 2 (fun i =>
    2 * J / Real.sqrt (∑ j, k j ^ 2) * k i) : EuclideanSpace ℝ ι)
  rw [norm_contVel hc, div_mul_cancel₀ _ hr.ne'] at h2
  exact h2.trans h

end Kinematics

/-! ### Four momenta of four sizes -/

/-- The carrier's rest energy in the instance: `10⁻⁶`. -/
def fastMu : ℝ := 1 / 10 ^ 6

theorem fastMu_pos : 0 < fastMu := by
  unfold fastMu
  positivity

/-- The sizes of the four momenta, in units of `κ = 3π/32768`. -/
def fastMult : Fin 4 → ℕ := ![1, 2, 3, 4]

theorem one_le_fastMult : ∀ j, 1 ≤ fastMult j := by decide

theorem fastMult_le : ∀ j, fastMult j ≤ 4 := by decide

/-- The momentum of the messenger `j`: `(π/32768) m n̂`. -/
def fastMom (j : Fin 4) : Fin 3 → ℝ :=
  fun l => Real.pi * ((fastMult j : ℝ) * (isoDir j l : ℝ)) / 32768

/-- The unit of the sizes of the momenta: `3π/32768`. -/
def fastK : ℝ := 3 * Real.pi / 32768

/-- The arrival time: the distance `24576 Q` over the speed `4`. -/
def fastT (Q : ℝ) : ℝ := 6144 * Q

theorem fastK_pos : 0 < fastK := by
  unfold fastK
  positivity

theorem fastK_sq_bounds : 82 / 10 ^ 9 ≤ fastK ^ 2 ∧ fastK ^ 2 ≤ 83 / 10 ^ 9 := by
  have h1 := Real.pi_lt_d4
  have h1' := Real.pi_gt_d4
  have h0 := Real.pi_pos
  have h2 : Real.pi ^ 2 ≤ 3.1416 ^ 2 := pow_le_pow_left₀ h0.le h1.le 2
  have h3 : (3.1415 : ℝ) ^ 2 ≤ Real.pi ^ 2 := pow_le_pow_left₀ (by norm_num) h1'.le 2
  have e : fastK ^ 2 = 9 * Real.pi ^ 2 / 1073741824 := by
    unfold fastK
    ring
  rw [e]
  constructor
  · norm_num at h3 ⊢
    linarith
  · norm_num at h2 ⊢
    linarith

theorem fastMult_cast_bounds (j : Fin 4) :
    (1 : ℝ) ≤ fastMult j ∧ (fastMult j : ℝ) ≤ 4 :=
  ⟨by exact_mod_cast one_le_fastMult j, by exact_mod_cast fastMult_le j⟩

theorem fastMom_nonneg (j : Fin 4) (l : Fin 3) : 0 ≤ fastMom j l := by
  unfold fastMom
  positivity

theorem fastMom_eq (j : Fin 4) (l : Fin 3) :
    fastMom j l = (fastMult j : ℝ) * fastK * (isoDir j l : ℝ) / 3 := by
  unfold fastMom fastK
  ring

/-- The momentum of the messenger `j` has the size `m_j κ`. -/
theorem fastMom_sq_sum (j : Fin 4) : ∑ l, fastMom j l ^ 2 = ((fastMult j : ℝ) * fastK) ^ 2 := by
  have h9 : ∑ l, (isoDir j l : ℝ) ^ 2 = 9 := by exact_mod_cast isoDir_sq_sum j
  have e : ∑ l, fastMom j l ^ 2
      = (Real.pi * (fastMult j : ℝ) / 32768) ^ 2 * ∑ l, (isoDir j l : ℝ) ^ 2 := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun l _ => ?_
    unfold fastMom
    ring
  rw [e, h9]
  unfold fastK
  ring

theorem fastMom_sq_sum_bounds (j : Fin 4) :
    82 / 10 ^ 9 ≤ ∑ l, fastMom j l ^ 2 ∧ ∑ l, fastMom j l ^ 2 ≤ 1328 / 10 ^ 9 := by
  obtain ⟨hm1, hm4⟩ := fastMult_cast_bounds j
  obtain ⟨hK1, hK2⟩ := fastK_sq_bounds
  have hK0 := sq_nonneg fastK
  have hlo : (1 : ℝ) ≤ (fastMult j : ℝ) ^ 2 := by nlinarith
  have hhi : (fastMult j : ℝ) ^ 2 ≤ 16 := by nlinarith
  have h1 := mul_le_mul_of_nonneg_right hlo hK0
  have h2 := mul_le_mul_of_nonneg_right hhi hK0
  rw [fastMom_sq_sum, mul_pow]
  constructor <;> linarith

theorem fastMom_sq_sum_pos (j : Fin 4) : 0 < ∑ l, fastMom j l ^ 2 :=
  lt_of_lt_of_le (by norm_num) (fastMom_sq_sum_bounds j).1

theorem sqrt_fastMom_sq_sum (j : Fin 4) :
    Real.sqrt (∑ l, fastMom j l ^ 2) = (fastMult j : ℝ) * fastK := by
  rw [fastMom_sq_sum, Real.sqrt_sq (mul_nonneg (Nat.cast_nonneg _) fastK_pos.le)]

theorem abs_fastMom_le (j : Fin 4) (l : Fin 3) : |fastMom j l| ≤ 1 / 2 := by
  rw [abs_of_nonneg (fastMom_nonneg j l)]
  obtain ⟨hm1, hm4⟩ := fastMult_cast_bounds j
  have hn := isoDir_cast_le j l
  have hn0 : (0 : ℝ) ≤ isoDir j l := Nat.cast_nonneg _
  have hmn : (fastMult j : ℝ) * (isoDir j l : ℝ) ≤ 4 * 3 :=
    mul_le_mul hm4 hn hn0 (by norm_num)
  have h3 := Real.pi_lt_d2
  have h4 := mul_le_mul_of_nonneg_left hmn Real.pi_pos.le
  unfold fastMom
  rw [div_le_iff₀ (by norm_num)]
  linarith

/-- The departure of the four speeds from `4`, as a number: at most `148/10⁷`. -/
theorem fast_defect_le (j : Fin 4) :
    4 * 2 * (∑ l, fastMom j l ^ 2) + 2 * fastMu ^ 2 / (3 * 2 * ∑ l, fastMom j l ^ 2)
      ≤ 148 / 10 ^ 7 := by
  obtain ⟨hS1, hS2⟩ := fastMom_sq_sum_bounds j
  generalize (∑ l, fastMom j l ^ 2) = S at hS1 hS2
  have hS0 : (0 : ℝ) < S := lt_of_lt_of_le (by norm_num) hS1
  have h1 : 2 * fastMu ^ 2 / (3 * 2 * S) ≤ 2 * fastMu ^ 2 / (3 * 2 * (82 / 10 ^ 9)) :=
    div_le_div_of_nonneg_left (by positivity) (by norm_num)
      (mul_le_mul_of_nonneg_left hS1 (by norm_num))
  have h2 : 2 * fastMu ^ 2 / (3 * 2 * (82 / 10 ^ 9)) ≤ 41 / 10 ^ 7 := by
    unfold fastMu
    norm_num
  linarith

/-- Each component of the velocity of the messenger `j` is within `(n̂_l/3) · 148/10⁷` of
`4 n̂_l/3`. -/
theorem abs_groupVelD_fast_sub_le (j : Fin 4) (l : Fin 3) :
    |groupVelD 2 fastMu (fastMom j) l - 4 * (isoDir j l : ℝ) / 3|
      ≤ (isoDir j l : ℝ) / 3 * (148 / 10 ^ 7) := by
  have h := abs_groupVelD_sub_light_le (μ := fastMu) (J := 2) two_pos (fastMom j)
    (abs_fastMom_le j) (fastMom_sq_sum_pos j) l
  rw [abs_of_nonneg (fastMom_nonneg j l)] at h
  obtain ⟨hm1, hm4⟩ := fastMult_cast_bounds j
  have hm : (fastMult j : ℝ) ≠ 0 := by linarith
  have hκ := fastK_pos.ne'
  have e1 : 2 * 2 * fastMom j l / Real.sqrt (∑ l, fastMom j l ^ 2)
      = 4 * (isoDir j l : ℝ) / 3 := by
    rw [sqrt_fastMom_sq_sum, fastMom_eq]
    field_simp
    ring
  have e2 : fastMom j l / Real.sqrt (∑ l, fastMom j l ^ 2) = (isoDir j l : ℝ) / 3 := by
    rw [sqrt_fastMom_sq_sum, fastMom_eq]
    field_simp
  rw [e1, e2] at h
  exact h.trans (mul_le_mul_of_nonneg_left (fast_defect_le j) (by positivity))

/-- ★ **The four speeds are the lattice's `4` within `148/10⁷`**, for momenta of the sizes
`κ, 2κ, 3κ, 4κ`. -/
theorem abs_norm_groupVelVec_fast_sub_le (j : Fin 4) :
    |‖groupVelVec 2 fastMu (fastMom j)‖ - 4| ≤ 148 / 10 ^ 7 := by
  have h := abs_norm_groupVelVec_sub_light_le (μ := fastMu) (J := 2) two_pos (fastMom j)
    (abs_fastMom_le j) (fastMom_sq_sum_pos j)
  rw [show (2 : ℝ) * 2 = 4 by norm_num] at h
  exact h.trans (fast_defect_le j)

/-- ★ **Each box is within `π/200000` of its clock's angles at the arrival time.** -/
theorem fast_angle_le {L : ℕ} {Q : ℝ} (hL : (L : ℝ) = 65536 * Q) (hQ : 0 < Q) (j : Fin 4)
    (l : Fin 3) :
    |2 * Real.pi / L * groupVelD 2 fastMu (fastMom j) l * fastT Q
        - Real.pi * (isoDir j l : ℝ) / 4| ≤ Real.pi / 200000 := by
  have hπ := Real.pi_pos
  have hc : 2 * Real.pi / (L : ℝ) * fastT Q = 3 * Real.pi / 16 := by
    rw [hL]
    unfold fastT
    field_simp
    ring
  have e : 2 * Real.pi / L * groupVelD 2 fastMu (fastMom j) l * fastT Q
        - Real.pi * (isoDir j l : ℝ) / 4
      = 3 * Real.pi / 16 * (groupVelD 2 fastMu (fastMom j) l - 4 * (isoDir j l : ℝ) / 3) := by
    linear_combination groupVelD 2 fastMu (fastMom j) l * hc
  rw [e, abs_mul, abs_of_pos (by positivity : (0 : ℝ) < 3 * Real.pi / 16)]
  have h := abs_groupVelD_fast_sub_le j l
  have hn := isoDir_cast_le j l
  have hn0 : (0 : ℝ) ≤ isoDir j l := Nat.cast_nonneg _
  calc 3 * Real.pi / 16 * |groupVelD 2 fastMu (fastMom j) l - 4 * (isoDir j l : ℝ) / 3|
      ≤ 3 * Real.pi / 16 * ((isoDir j l : ℝ) / 3 * (148 / 10 ^ 7)) :=
        mul_le_mul_of_nonneg_left h (by positivity)
    _ ≤ 3 * Real.pi / 16 * (3 / 3 * (148 / 10 ^ 7)) := by
        gcongr
    _ ≤ Real.pi / 200000 := by
        linarith

/-! ### The windows, the sites and the tail -/

/-- The first mode of the messenger `j`'s window: `Q m n̂`. -/
def fastLo (Q : ℕ) (j : Fin 4) : Fin 3 → ℤ :=
  fun l => ((Q * (fastMult j * isoDir j l) : ℕ) : ℤ)

/-- The site of the observer `j`'s clock: `8192 Q n̂`. -/
def fastSite (L Q : ℕ) (j : Fin 4) : Fin 3 → ZMod L :=
  fun l => ((8192 * Q * isoDir j l : ℕ) : ZMod L)

/-- The tail bound of a flat packet on three axes with `J = 2` and the rest energy `fastMu`,
written out. -/
theorem flatTailD_fast_eq (L : ℕ) (n : ℕ) (δ τ : ℝ) :
    flatTailD L 2 fastMu (fun _ : Fin 3 => n) (fun _ => n * (2 * Real.pi / L))
        (fun _ => Real.cos δ) τ
      = 3 * ((1 / (n : ℝ) + 4 * 10 ^ 12 * (2 * Real.pi / L) ^ 2
          + τ * (2 * Real.pi / L) ^ 2 * (4 * n + 4 + 16 * 10 ^ 6 * (4 * n + 2)))
            / (1 - Real.cos δ)) := by
  simp only [flatTailD, alignDefect, windowStepErrD, Fin.sum_univ_three, abs_two, fastMu]
  ring

/-- With `L = 65536 Q`, `Q ≥ 10⁴⁰`, `10¹⁶` momenta per axis and the half-angle `π/60000`,
the tail of the flat packet is at most `10⁻⁶` up to the flow time `7000 Q`. -/
theorem flatTailD_fast_le {L Q : ℕ} (hL : L = 65536 * Q) (hQ : 10 ^ 40 ≤ Q) {τ : ℝ}
    (hτ : τ ≤ 7000 * Q) :
    flatTailD L 2 fastMu (fun _ : Fin 3 => 10 ^ 16)
        (fun _ => (10 ^ 16 : ℕ) * (2 * Real.pi / L))
        (fun _ => Real.cos (Real.pi / 60000)) τ ≤ 1 / 10 ^ 6 := by
  have hQr : (10 ^ 40 : ℝ) ≤ Q := by exact_mod_cast hQ
  have hQ0 : (0 : ℝ) < Q := by linarith [show (0 : ℝ) < 10 ^ 40 by positivity]
  have hLr : (L : ℝ) = 65536 * Q := by rw [hL, Nat.cast_mul]; norm_num
  have hπ := Real.pi_lt_d2
  have hπ1 := Real.pi_gt_d2
  have hπ0 := Real.pi_pos
  have hh : 2 * Real.pi / (L : ℝ) * Q = Real.pi / 32768 := by
    rw [hLr]
    field_simp
    ring
  have hcos := sq_div_four_le_one_sub_cos (δ := Real.pi / 60000)
    (by rw [abs_of_pos (by positivity)]; linarith)
  have hδ2 : (27 : ℝ) / 10 ^ 10 ≤ (Real.pi / 60000) ^ 2 := by
    rw [div_pow]
    rw [div_le_div_iff₀ (by positivity) (by positivity)]
    nlinarith
  rw [flatTailD_fast_eq]
  push_cast
  generalize 2 * Real.pi / (L : ℝ) = x at hh ⊢
  have hpos : 0 < x := by
    by_contra hx
    rw [not_lt] at hx
    nlinarith
  have h5 : x * 10 ^ 40 ≤ x * Q := mul_le_mul_of_nonneg_left hQr hpos.le
  have hs : x ≤ 1 / 10 ^ 44 := by
    rw [le_div_iff₀ (by positivity)]
    linarith
  have h6 : τ * x ^ 2 ≤ x := by
    calc τ * x ^ 2 ≤ 7000 * Q * x ^ 2 := mul_le_mul_of_nonneg_right hτ (sq_nonneg x)
      _ = 7000 * (x * Q) * x := by ring
      _ ≤ x := by
          rw [hh]
          nlinarith [mul_pos hpos (show (0 : ℝ) < 32768 - 7000 * Real.pi by linarith)]
  have h7 : τ * x ^ 2 * (4 * 10 ^ 16 + 4 + 16 * 10 ^ 6 * (4 * 10 ^ 16 + 2))
      ≤ 1 / 10 ^ 44 * (4 * 10 ^ 16 + 4 + 16 * 10 ^ 6 * (4 * 10 ^ 16 + 2)) :=
    mul_le_mul_of_nonneg_right (h6.trans hs) (by positivity)
  have h8 : x ^ 2 ≤ 1 / 10 ^ 44 := by
    have : x ^ 2 ≤ x := by nlinarith [show (1 : ℝ) / 10 ^ 44 ≤ 1 by norm_num]
    linarith
  have hden : (0 : ℝ) < 1 - Real.cos (Real.pi / 60000) := by
    have : (0 : ℝ) < 27 / 10 ^ 10 := by positivity
    linarith
  rw [← mul_div_assoc, div_le_iff₀ hden]
  have hnum : 3 * (1 / (10 : ℝ) ^ 16 + 4 * 10 ^ 12 * x ^ 2
      + τ * x ^ 2 * (4 * 10 ^ 16 + 4 + 16 * 10 ^ 6 * (4 * 10 ^ 16 + 2))) ≤ 4 / 10 ^ 16 := by
    have e1 : (1 : ℝ) / 10 ^ 44 * (4 * 10 ^ 16 + 4 + 16 * 10 ^ 6 * (4 * 10 ^ 16 + 2))
        ≤ 1 / 10 ^ 20 := by norm_num
    have e2 : (4 : ℝ) * 10 ^ 12 * x ^ 2 ≤ 1 / 10 ^ 20 := by
      have : (4 : ℝ) * 10 ^ 12 * (1 / 10 ^ 44) ≤ 1 / 10 ^ 20 := by norm_num
      linarith [mul_le_mul_of_nonneg_left h8 (show (0 : ℝ) ≤ 4 * 10 ^ 12 by positivity)]
    have e3 : (3 : ℝ) * (1 / 10 ^ 16 + 1 / 10 ^ 20 + 1 / 10 ^ 20) ≤ 4 / 10 ^ 16 := by norm_num
    linarith
  have hlow : (4 : ℝ) / 10 ^ 16 ≤ 1 / 10 ^ 6 * (27 / 10 ^ 10 / 4) := by norm_num
  have hmono : (1 : ℝ) / 10 ^ 6 * (27 / 10 ^ 10 / 4)
      ≤ 1 / 10 ^ 6 * (1 - Real.cos (Real.pi / 60000)) :=
    mul_le_mul_of_nonneg_left (by linarith) (by positivity)
  linarith

/-! ### The instance -/

section Instance

variable {L : ℕ} [NeZero L] {a : ℕ}

/-- The messenger packet of the observer `j` is not zero. -/
theorem fastPacket_ne_zero {Q : ℕ} (hQ : 10 ^ 40 ≤ Q) (hL : L = 65536 * Q) (j : Fin 4) :
    (WithLp.toLp 2 (packetD (L := L) (fun i : Fin 3 => pauli 0 ⊗ₖ pauli i)
      (pauli 2 ⊗ₖ (1 : Matrix (Fin 2) (Fin 2) ℂ)) 2 fastMu chartSpinor
      (boxWindowD (fastLo Q j) (fun _ : Fin 3 => 10 ^ 16))
      (unitAmpD L 2 fastMu (flatAmpD (fastLo Q j) (fun _ : Fin 3 => 10 ^ 16))) 0) :
        EuclideanSpace ℂ ((Fin 3 → ZMod L) × (Fin 2 × Fin 2))) ≠ 0 :=
  flatPacketD_ne_zero cliffordThree chartSpinor_fixed star_chartSpinor_dotProduct fastMu_pos _
    (fun _ => by positivity) (fun _ => by
      have : 10 ^ 16 < 10 ^ 40 := by norm_num
      omega)

/-- ★★ **The four counts of the instance, with the flow time each is near.** For reading
times within `fastT Q/46000` of the arrival time `fastT Q`: `N j · 2π/(50/Q)` is within
`(3π/2)(fastT Q/5900 − fastT Q/46000) + 7π Q/50` of `fastT Q (1 − 1/5900)`. -/
theorem torus_fast_counts {Q : ℕ} (hL : L = 65536 * Q) (hQ : 10 ^ 40 ≤ Q)
    (e₁ : (Fin 3 → ZMod L) × (Fin 2 × Fin 2) ≃ Fin (a + 1)) (t : Fin 4 → ℝ)
    (ht1 : ∀ j, fastT Q - fastT Q / 46000 ≤ t j)
    (ht2 : ∀ j, t j ≤ fastT Q + fastT Q / 46000) :
    ∃ N : Fin 4 → ℕ,
      ∀ j, IsTickCount {x : EchoSigma (a * (1 + 1) + 1) | x.2 ∈ readyArc 2}
          {x : EchoSigma (a * (1 + 1) + 1) | x.2 ∈ displayArc}
          (fun s => coincFlow e₁ (Equiv.refl (Fin 2))
            (latticeDiracHam (L := L) (fun i : Fin 3 => pauli 0 ⊗ₖ pauli i)
              (pauli 2 ⊗ₖ (1 : Matrix (Fin 2) (Fin 2) ℂ)) 2 fastMu)
            (tickClockH (50 / (Q : ℝ))) 0
            (gateOp (Prod.fst : (Fin 3 → ZMod L) × (Fin 2 × Fin 2) → Fin 3 → ZMod L)
              (fun _ : Fin 2 => fastSite L Q j)
              (fun k k' => ¬ torusNear L (fun _ => Real.pi / 20000) k k') tickClockY)
            trainF_periodic (scaledTrainF_periodic (50 / (8 * (Q : ℝ)))) contDiff_trainF
            (contDiff_scaledTrainF (50 / (8 * (Q : ℝ)))) s
            ((idxArenaEquiv (prodIdx e₁ (Equiv.refl (Fin 2)))
              (prodRay (Projectivization.mk ℂ _ (fastPacket_ne_zero hQ hL j))
                (Projectivization.mk ℂ tickClockVec tickClockVec_ne_zero)), arrivalFibre),
              ((((1 / 12 : ℝ) : CircleFibre)), (0 : AddCircle (1 : ℝ)))))
          (t j) (N j)
        ∧ |(N j : ℝ) * (2 * Real.pi / (50 / (Q : ℝ))) - (fastT Q - fastT Q / 5900)|
          ≤ 3 * Real.pi / 2 * (fastT Q - fastT Q / 46000 - (fastT Q - fastT Q / 5900))
            + 7 * Real.pi / (50 / (Q : ℝ)) := by
  have hQr : (10 ^ 40 : ℝ) ≤ Q := by exact_mod_cast hQ
  have hQ0 : (0 : ℝ) < Q := by linarith [show (0 : ℝ) < 10 ^ 40 by positivity]
  have hQn : 0 < Q := by exact_mod_cast hQ0
  have hLr : (L : ℝ) = 65536 * Q := by rw [hL, Nat.cast_mul]; norm_num
  have hπ := Real.pi_lt_d2
  have hπ1 := Real.pi_gt_d2
  have hπ0 := Real.pi_pos
  have hTe : fastT (Q : ℝ) = 6144 * Q := rfl
  have hT0 : 0 ≤ fastT (Q : ℝ) := by rw [hTe]; positivity
  have hTQ : fastT (Q : ℝ) / Q = 6144 := by
    rw [hTe]
    field_simp
  have hγ : Real.cos (Real.pi / 60000) < 1 := by
    have h1 := sq_div_four_le_one_sub_cos (δ := Real.pi / 60000)
      (by rw [abs_of_pos (by positivity)]; linarith)
    have h2 : 0 < (Real.pi / 60000) ^ 2 / 4 := by positivity
    linarith
  have hang := fun j l => fast_angle_le (L := L) hLr hQ0 j l
  -- the angle each box has turned at the arrival time, in absolute value
  have hA : ∀ j l, Real.pi * (isoDir j l : ℝ) / 4 - Real.pi / 200000
        ≤ |2 * Real.pi / L * groupVelD 2 fastMu (fastMom j) l| * fastT Q
      ∧ |2 * Real.pi / L * groupVelD 2 fastMu (fastMom j) l| * fastT Q
        ≤ Real.pi * (isoDir j l : ℝ) / 4 + Real.pi / 200000 := fun j l => by
    have h := hang j l
    have e : |2 * Real.pi / L * groupVelD 2 fastMu (fastMom j) l| * fastT Q
        = |2 * Real.pi / L * groupVelD 2 fastMu (fastMom j) l * fastT Q| := by
      rw [abs_mul (2 * Real.pi / L * groupVelD 2 fastMu (fastMom j) l) (fastT Q),
        abs_of_nonneg hT0]
    rw [e]
    have hθ : 0 ≤ Real.pi * (isoDir j l : ℝ) / 4 := by positivity
    have h1 := (abs_le.1 h).1
    have h2 := abs_sub_abs_le_abs_sub
      (2 * Real.pi / L * groupVelD 2 fastMu (fastMom j) l * fastT Q)
      (Real.pi * (isoDir j l : ℝ) / 4)
    rw [abs_of_nonneg hθ] at h2
    exact ⟨by
      linarith [le_abs_self (2 * Real.pi / L * groupVelD 2 fastMu (fastMom j) l * fastT Q)],
      by linarith⟩
  have hn3 := isoDir_cast_le
  have hn0 : ∀ j l, (0 : ℝ) ≤ isoDir j l := fun j l => Nat.cast_nonneg _
  have hi₀ : ∀ j : Fin 4, (2 : ℝ) ≤ isoDir j ((![0, 1, 2, 0] : Fin 4 → Fin 3) j) := by
    have h : ∀ j : Fin 4, 2 ≤ isoDir j ((![0, 1, 2, 0] : Fin 4 → Fin 3) j) := by decide
    intro j
    exact_mod_cast h j
  have hθhi : ∀ j l, Real.pi * (isoDir j l : ℝ) / 4 ≤ 3 * Real.pi / 4 := fun j l => by
    have := mul_le_mul_of_nonneg_left (hn3 j l) hπ0.le
    linarith
  have hθlo : ∀ j : Fin 4, Real.pi / 2
      ≤ Real.pi * (isoDir j ((![0, 1, 2, 0] : Fin 4 → Fin 3) j) : ℝ) / 4 := fun j => by
    have := mul_le_mul_of_nonneg_left (hi₀ j) hπ0.le
    linarith
  have hsite : ∀ j l, (fastSite L Q j l).val = 8192 * Q * isoDir j l := fun j l => by
    refine ZMod.val_natCast_of_lt ?_
    calc 8192 * Q * isoDir j l ≤ 8192 * Q * 3 := Nat.mul_le_mul_left _ (isoDir_le j l)
      _ < L := by omega
  exact torus_resting_counts (O := Fin 4) e₁ cliffordThree chartSpinor_fixed
    star_chartSpinor_dotProduct (J := 2) (μ := fastMu) fastMu_pos
    (G₁ := fun _ => 0) (fun _ => Matrix.isHermitian_zero) trainF_periodic
    (scaledTrainF_periodic (50 / (8 * (Q : ℝ)))) contDiff_trainF
    (contDiff_scaledTrainF (50 / (8 * (Q : ℝ))))
    (fun j => fastLo Q j)
    (Nw := fun _ _ => 10 ^ 16) (fun _ _ => by positivity)
    (fun _ _ => by
      have : 10 ^ 16 < 10 ^ 40 := by norm_num
      omega)
    (fun j => fastMom j)
    (wk := fun _ _ => ((10 ^ 16 : ℕ) : ℝ) * (2 * Real.pi / L)) (fun _ _ => by positivity)
    (fun j => abs_angleZD_window_le (fastLo Q j) (fastMom j) (fun l => by
      simp only [fastMom, fastLo]
      rw [hLr]
      push_cast
      field_simp
      ring) (10 ^ 16))
    (fun j => fastPacket_ne_zero hQ hL j)
    (θ := fun _ => arrivalFibre)
    (ψ := fun _ => ((((1 / 12 : ℝ) : CircleFibre)), (0 : AddCircle (1 : ℝ))))
    (fun _ => trainF_lift_zero) (fun _ => scaledTrainF_lift_zero _)
    (R := fun _ => 50 / (Q : ℝ)) (fun _ => by positivity)
    (fun _ => by rw [scaledTrainF_deriv_lift_zero]; ring)
    (fun _ => rep_coe_of_mem_Ioc ⟨by norm_num, by norm_num⟩)
    (fun j => fastSite L Q j)
    (w := fun _ _ => Real.pi / 20000) (δ := fun _ _ => Real.pi / 60000)
    (fun _ _ => by positivity) (fun _ _ => hγ) (fun _ _ => by linarith)
    (fun _ _ => by linarith)
    (ε := fun _ => 1 / 10 ^ 6)
    (ta := fun _ => fastT Q - fastT Q / 5900)
    (tb := fun _ => fastT Q - fastT Q / 46000)
    (tc := fun _ => fastT Q + fastT Q / 46000)
    (T := fun _ => fastT Q)
    (fun j l => by
      have h := hang j l
      have harg : 2 * Real.pi * (fastSite L Q j l).val / L
          = Real.pi * (isoDir j l : ℝ) / 4 := by
        rw [hsite, hLr]
        push_cast
        field_simp
        ring
      rw [harg, ← Real.cos_abs (Real.pi * (isoDir j l : ℝ) / 4 - _)]
      rw [abs_sub_comm] at h
      exact Real.cos_lt_cos_of_nonneg_of_le_pi (abs_nonneg _) (by linarith) (by linarith))
    (fun _ => by positivity)
    (fun _ => flatTailD_fast_le hL hQ (by rw [hTe]; linarith))
    (fun _ => by linarith) (fun _ => by linarith)
    (fun _ => by linarith) (fun _ => by linarith)
    (i₀ := ![0, 1, 2, 0])
    (fun j => by
      have h := (hA j ((![0, 1, 2, 0] : Fin 4 → Fin 3) j)).1
      have h2 := hθlo j
      linarith)
    (fun j => by
      have h := (hA j ((![0, 1, 2, 0] : Fin 4 → Fin 3) j)).2
      have h2 := hθhi j ((![0, 1, 2, 0] : Fin 4 → Fin 3) j)
      linarith)
    (fun j l => by
      have h := (hA j l).2
      have h2 := hθhi j l
      linarith)
    (fun j l => by
      have h := (hA j l).2
      have h2 := hθhi j l
      linarith)
    (fun _ => by
      have e : 50 / (Q : ℝ) / 4 * (1 / 10 ^ 6)
          * (fastT Q + fastT Q / 46000 - (fastT Q - fastT Q / 46000))
            = 1 / 1840000000 * (fastT Q / Q) := by
        field_simp
        ring
      rw [e, hTQ]
      norm_num)
    (fun _ => by
      have e : 50 / (Q : ℝ) / 4 * (1 / 10 ^ 6) * (fastT Q - fastT Q / 5900)
            = 5899 / 472000000 * (fastT Q / Q) := by
        field_simp
        ring
      rw [e, hTQ]
      norm_num)
    t ht1 ht2

/-- ★★★ **Four resting clocks at one distance, four messengers with momenta of four sizes,
and the lattice's speed for all.** Three axes, `L = 65536 Q` sites per axis with `Q ≥ 10⁴⁰`,
`J = 2`, `μ = 10⁻⁶`, the Clifford family `σ_x ⊗ σ_i` with `σ_z ⊗ 1`. Four two-level clocks of
rate `50/Q` at the sites `(24576 Q, 0, 0)`, `(0, 24576 Q, 0)`, `(0, 0, 24576 Q)` and
`(16384 Q, 16384 Q, 8192 Q)`, all `24576 Q` from the origin. To each a flat messenger packet
goes from the origin, with `10¹⁶` momenta per axis about `(π/32768) m n̂`,
`n̂ = (3, 0, 0)`, `(0, 3, 0)`, `(0, 0, 3)`, `(2, 2, 1)`, `m = 1, 2, 3, 4`: four momenta of the
sizes `κ, 2κ, 3κ, 4κ`, `κ = 3π/32768`. Each pointer has the profile `(50/(8Q)) · trainF` and
starts at `(1/12, 0)`; its gate is "not within `π/20000` on every axis". At any reading
times within `fastT Q/46000` of the arrival time `fastT Q = 24576 Q/4` there are tick counts
`N j`, each of its own flow, such that: every count is at least `48800`; any two differ by at
most `76`; and every point `y` of space whose distance to each observer's site is the
lattice's speed `4 = 2J` times `N j · 2π/(50/Q)` is within `865 Q` of the origin. -/
theorem torus_fast_chart_instance {Q : ℕ} (hL : L = 65536 * Q) (hQ : 10 ^ 40 ≤ Q)
    (e₁ : (Fin 3 → ZMod L) × (Fin 2 × Fin 2) ≃ Fin (a + 1)) (t : Fin 4 → ℝ)
    (ht1 : ∀ j, fastT Q - fastT Q / 46000 ≤ t j)
    (ht2 : ∀ j, t j ≤ fastT Q + fastT Q / 46000) :
    ∃ N : Fin 4 → ℕ,
      (∀ j, IsTickCount {x : EchoSigma (a * (1 + 1) + 1) | x.2 ∈ readyArc 2}
          {x : EchoSigma (a * (1 + 1) + 1) | x.2 ∈ displayArc}
          (fun s => coincFlow e₁ (Equiv.refl (Fin 2))
            (latticeDiracHam (L := L) (fun i : Fin 3 => pauli 0 ⊗ₖ pauli i)
              (pauli 2 ⊗ₖ (1 : Matrix (Fin 2) (Fin 2) ℂ)) 2 fastMu)
            (tickClockH (50 / (Q : ℝ))) 0
            (gateOp (Prod.fst : (Fin 3 → ZMod L) × (Fin 2 × Fin 2) → Fin 3 → ZMod L)
              (fun _ : Fin 2 => fastSite L Q j)
              (fun k k' => ¬ torusNear L (fun _ => Real.pi / 20000) k k') tickClockY)
            trainF_periodic (scaledTrainF_periodic (50 / (8 * (Q : ℝ)))) contDiff_trainF
            (contDiff_scaledTrainF (50 / (8 * (Q : ℝ)))) s
            ((idxArenaEquiv (prodIdx e₁ (Equiv.refl (Fin 2)))
              (prodRay (Projectivization.mk ℂ _ (fastPacket_ne_zero hQ hL j))
                (Projectivization.mk ℂ tickClockVec tickClockVec_ne_zero)), arrivalFibre),
              ((((1 / 12 : ℝ) : CircleFibre)), (0 : AddCircle (1 : ℝ)))))
          (t j) (N j))
      ∧ (∀ j, 48800 ≤ N j) ∧ (∀ j j', |(N j : ℝ) - (N j' : ℝ)| ≤ 76)
      ∧ ∀ y : EuclideanSpace ℝ (Fin 3),
          (∀ j, ‖y - isoPlace (8192 * Q) j‖
            = 4 * ((N j : ℝ) * (2 * Real.pi / (50 / (Q : ℝ))))) →
          ‖y‖ ≤ 865 * Q := by
  have hQr : (10 ^ 40 : ℝ) ≤ Q := by exact_mod_cast hQ
  have hQ0 : (0 : ℝ) < Q := by linarith [show (0 : ℝ) < 10 ^ 40 by positivity]
  have hπ1 := Real.pi_gt_d4
  have hπ2 := Real.pi_lt_d4
  have hπ0 := Real.pi_pos
  have hTe : fastT (Q : ℝ) = 6144 * Q := rfl
  obtain ⟨N, hNb⟩ := torus_fast_counts hL hQ e₁ t ht1 ht2
  have hτ : 2 * Real.pi / (50 / (Q : ℝ)) = 2 * Real.pi * Q / 50 := by
    field_simp
  have h7 : 7 * Real.pi / (50 / (Q : ℝ)) = 7 * Real.pi * Q / 50 := by
    field_simp
  have hπQ : 0 < Real.pi * (Q : ℝ) := mul_pos hπ0 hQ0
  have hπQu : Real.pi * (Q : ℝ) ≤ 3.1416 * Q := mul_le_mul_of_nonneg_right hπ2.le hQ0.le
  have hπQl : 3.1415 * (Q : ℝ) ≤ Real.pi * Q := mul_le_mul_of_nonneg_right hπ1.le hQ0.le
  -- the error of each count, in flow time
  have he : 3 * Real.pi / 2 * (fastT Q - fastT Q / 46000 - (fastT Q - fastT Q / 5900))
      + 7 * Real.pi / (50 / (Q : ℝ)) ≤ 19 / 4 * Q := by
    rw [h7, hTe]
    nlinarith
  have hc : ∀ j, |(N j : ℝ) * (2 * Real.pi * Q / 50) - (fastT Q - fastT Q / 5900)|
      ≤ 19 / 4 * Q := fun j => by
    have h := (hNb j).2
    rw [hτ] at h
    exact h.trans he
  refine ⟨N, fun j => (hNb j).1, fun j => ?_, fun j j' => ?_, fun y hy => ?_⟩
  · -- each count is large
    by_contra hlt
    rw [not_le] at hlt
    have h1 : (N j : ℝ) ≤ 48800 := by exact_mod_cast hlt.le
    have h2 := (abs_le.1 (hc j)).1
    rw [hTe] at h2
    have h3 : (N j : ℝ) * (Real.pi * Q) ≤ 48800 * (Real.pi * Q) :=
      mul_le_mul_of_nonneg_right h1 hπQ.le
    nlinarith
  · -- two counts agree
    have h1 := hc j
    have h2 := hc j'
    have h3 := abs_sub_le ((N j : ℝ) * (2 * Real.pi * Q / 50)) (fastT Q - fastT Q / 5900)
      ((N j' : ℝ) * (2 * Real.pi * Q / 50))
    rw [abs_sub_comm (fastT Q - fastT Q / 5900)] at h3
    have e : (N j : ℝ) * (2 * Real.pi * Q / 50) - (N j' : ℝ) * (2 * Real.pi * Q / 50)
        = ((N j : ℝ) - (N j' : ℝ)) * (2 * (Real.pi * Q) / 50) := by ring
    rw [e, abs_mul, abs_of_pos (by positivity : (0 : ℝ) < 2 * (Real.pi * Q) / 50)] at h3
    by_contra hlt
    rw [not_le] at hlt
    have h4 : 76 * (Real.pi * Q) ≤ |(N j : ℝ) - (N j' : ℝ)| * (Real.pi * Q) :=
      mul_le_mul_of_nonneg_right hlt.le hπQ.le
    nlinarith
  · -- the chart
    have hD0 : (0 : ℝ) < 8192 * Q := by positivity
    have hK0 : (0 : ℝ) ≤ 3 / (2 * (8192 * (Q : ℝ))) := by positivity
    have hread : ∀ j, |‖y - isoPlace (8192 * Q) j‖ - ‖(0 : EuclideanSpace ℝ (Fin 3))
        - isoPlace (8192 * Q) j‖| ≤ 24 * Q := fun j => by
      rw [hy j, zero_sub, norm_neg, norm_isoPlace hD0.le, hτ]
      have h := hc j
      have e : 4 * ((N j : ℝ) * (2 * Real.pi * Q / 50)) - 3 * (8192 * (Q : ℝ))
          = 4 * ((N j : ℝ) * (2 * Real.pi * Q / 50) - (fastT Q - fastT Q / 5900))
            - 24576 * Q / 5900 := by
        rw [hTe]
        ring
      rw [e]
      have h1 : |4 * ((N j : ℝ) * (2 * Real.pi * Q / 50) - (fastT Q - fastT Q / 5900))|
          ≤ 4 * (19 / 4 * Q) := by
        rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 4)]
        linarith
      have h2 := abs_sub (4 * ((N j : ℝ) * (2 * Real.pi * Q / 50)
        - (fastT Q - fastT Q / 5900))) (24576 * (Q : ℝ) / 5900)
      rw [abs_of_nonneg (by positivity : (0 : ℝ) ≤ 24576 * Q / 5900)] at h2
      linarith
    have H := trilateration_stable (o := isoPlace (8192 * Q) 0)
      (p := fun j => isoPlace (8192 * Q) j) hK0 (iso_geometry_const hD0)
      (x := (0 : EuclideanSpace ℝ (Fin 3))) (y := y) (δ₀ := 24 * Q) (δ := fun _ => 24 * Q)
      (hread 0) hread
    simp only [zero_sub, norm_neg, norm_isoPlace hD0.le, sub_zero, Finset.sum_const,
      Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at H
    refine H.trans ?_
    have e : 3 / (2 * (8192 * (Q : ℝ))) * (((4 : ℕ) : ℝ) * ((24 * Q * (2 * (3 * (8192 * Q))
        + 24 * Q) + 24 * Q * (2 * (3 * (8192 * Q)) + 24 * Q)) / 2))
        = 55323 / 64 * Q := by
      push_cast
      field_simp
      ring
    rw [e]
    linarith

end Instance

end CSD.RecordLayer

end
