/-
Copyright (c) 2026 Zayn Blore. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zayn Blore
-/
module

public import CsdLean4.RecordLayer.UnifiedTorusChartSpeeds

/-!
# Messengers of one speed, on and off the axes

**Category:** 7-SigmaLayer (the record layer). BACKLOG #444 — the author's programme "From `Σ`
to physical spacetime", statement S1 of `specs/unified-m7-feasibility.md`, obligations UO-17
and UO-29; eighth brick: a chart in which every observer converts its count with the same
speed. No new assumption.

UD-318's messengers have momenta of different sizes, so their speeds differ. Here the momenta
have one size `κ`, small against the lattice's. The lattice's group velocity is then the
continuum one, `4J² k/√(μ² + 4J² κ²)`, within the fraction `κ²/μ + J² κ⁴/μ³` of `4J² κ`: the
speed depends on the direction of the momentum only at that order.

The instance: three axes, `L = 8192 Q` sites per axis, `J = 2`, `μ = 1`. Four messengers with
the momenta `(π/4096) n̂`, `n̂ = (3, 0, 0)`, `(0, 3, 0)`, `(0, 0, 3)`, `(2, 2, 1)`: all of the
size `κ = 3π/4096`. Four clocks at the sites `1024 Q n̂`, all at the distance `3072 Q` from
the origin. Every observer converts its count with the one speed
`u = 16 κ/√(1 + 16 κ²)`. The lattice's anisotropy moves each messenger's box off its clock by
less than the half-width of the gate, and that is the only place it enters.

* `abs_sin_sub_le_cube`, `sq_sub_sin_sq_le` — `|sin x − x| ≤ |x|³/4`,
  `x² − sin² x ≤ x⁴/2` for `|x| ≤ 1`;
* ★★ `abs_groupVelD_sub_cont_le` — **each component of the lattice's group velocity is within
  `|k_i| (4J² S/μ + 4J⁴ S²/μ³)` of `4J² k_i/√(μ² + 4J² S)`**, `S = Σ_j k_j²`, for
  `|k_j| ≤ 1/2`;
* `norm_groupVelVec_sub_le`, `norm_contVel`, ★★ `abs_norm_groupVelVec_sub_le` — **the speed is
  `4J² √S/√(μ² + 4J² S)` within `√S (4J² S/μ + 4J⁴ S²/μ³)`, whatever the direction**;
* `isoDir`, `isoMom`, `isoLo`, `isoSite`, `isoK`, `isoE`, `isoSpeed`, `isoT`, `isoPlace` and
  their values; ★ `abs_norm_groupVelVec_iso_sub_le` — the four speeds are `isoSpeed` within
  one part in `10⁵`; `iso_angle_le` — each box is within `π/200000` of its clock's angles at
  the time `isoT`;
* `flatTailD_iso_le`, `isoPacket_ne_zero`, ★ `iso_geometry_const`;
* ★★ `torus_iso_counts` — the four counts with the flow time each is near;
* ★★★ `torus_iso_chart_instance` — **four resting clocks at one distance, one of them off the
  axes, and one speed for all**: the four counts are at least `39000` and agree within `63`,
  and every point whose distance to each site is `isoSpeed` times that observer's count times
  the tick length is within `110 Q` of the origin. The clocks are `3072 Q` away.

## Exact scope

* **One speed for one size of momentum.** The carrier has a rest energy, so its speed
  depends on the size of its momentum: `u ≈ 0.0368` sites per unit of flow time here, far
  below the lattice's largest speed `4`. The four messengers have one size of momentum. This
  is not a signal speed that is the same for every momentum.
* **Every direction in the kinematic bound, four directions in the instance.**
  `abs_norm_groupVelVec_sub_le` holds for every momentum with `|k_j| ≤ 1/2`. The instance has
  the three axes and `(2, 2, 1)/3`, chosen because `(2, 2, 1)` has the whole length `3`, so
  the fourth clock sits on a site at exactly the same distance. No direction with a negative
  component and no general direction is run.
* **The anisotropy is bounded, not removed, and it enters at the gate.** Each box arrives
  within `π/200000` of its clock's angles (`iso_angle_le`), inside the half-width `π/60000`
  of the gate's tolerance; the chart is then exact in the places and in the speed. One
  accuracy, not a limit: `110 Q` against `3072 Q`.
* **The counts agree, they are not shown equal.** The four clocks are at one distance and
  their counts are within `63` of each other out of at least `39000`. This is the one speed
  read in the records, with the distances supplied by the lattice's labelling of its sites.
* **The speed, the places, the rate and the geometry constant are supplied; a point with the
  read distances is supposed; four flows, not put in one arena here; fixed clocks; one fibre
  and one start for each pointer.** All times are flow times (UA-7). UO-17 and UO-29 are not
  met.

## References

`specs/future-work.md` (records to spacetime); `specs/unified-record-spacetime-plan.md` (UA-18,
UO-17, UO-29, UD-207, UD-315, UD-316, UD-318, UD-319); `specs/unified-m7-feasibility.md` (S1);
`RecordLayer/UnifiedTorusChart.lean` (`torus_resting_counts`, `groupVelVec`);
`RecordLayer/UnifiedTorusChartInstance.lean` (UD-316: `flatTailD_fin_three`, `chartSpinor`,
`sq_div_four_le_one_sub_cos`); `RecordLayer/UnifiedTorusChartOblique.lean` (UD-318:
`abs_angleZD_window_le`, `torus_oblique_counts`); `RecordLayer/UnifiedTorusChartSpeeds.lean`
(UD-319); `RecordLayer/RadarTrilateration.lean` (`trilateration_stable`);
`RecordLayer/TorusArrivalInstance.lean` (`flatPacketD_ne_zero`); `CV/DiracAnisotropy.lean`
(`groupVelD`, `latticeED_sq`, `massless_anisotropy`, `abs_scaledVelD_sub_le`).
-/

@[expose] public section

noncomputable section

open CSD.CV CSD.LF4 Projectivization Matrix.UnitaryGroup MeasureTheory NormedSpace Set
open scoped Manifold ContDiff Matrix Matrix.Norms.L2Operator LinearAlgebra.Projectivization
open scoped Topology Kronecker RealInnerProductSpace

namespace CSD.RecordLayer

/-! ### The lattice's velocity at a small momentum -/

section Kinematics

/-- `|sin x − x| ≤ |x|³/4` for `|x| ≤ 1`. -/
theorem abs_sin_sub_le_cube {x : ℝ} (hx : |x| ≤ 1) : |Real.sin x - x| ≤ |x| ^ 3 / 4 := by
  have h := Real.sin_bound hx
  have h0 := abs_nonneg x
  have h5 : |x| ^ 5 ≤ |x| ^ 3 := by
    calc |x| ^ 5 = |x| ^ 3 * (|x| * |x|) := by ring
      _ ≤ |x| ^ 3 * (1 * 1) := by gcongr
      _ = |x| ^ 3 := by ring
  have h3 : |x ^ 3 / 6| = |x| ^ 3 / 6 := by
    rw [abs_div, abs_pow, abs_of_pos (by norm_num : (0 : ℝ) < 6)]
  have e : Real.sin x - x = (Real.sin x - (x - x ^ 3 / 6)) - x ^ 3 / 6 := by ring
  rw [e]
  refine (abs_sub _ _).trans ?_
  rw [h3]
  have h6 : 0 ≤ |x| ^ 3 := by positivity
  linarith

/-- `x² − sin² x ≤ x⁴/2` for `|x| ≤ 1`. -/
theorem sq_sub_sin_sq_le {x : ℝ} (hx : |x| ≤ 1) : x ^ 2 - Real.sin x ^ 2 ≤ x ^ 4 / 2 := by
  have h1 := abs_sin_sub_le_cube hx
  have h2 : |x + Real.sin x| ≤ 2 * |x| :=
    (abs_add_le _ _).trans (by linarith [Real.abs_sin_le_abs (x := x)])
  have e : x ^ 2 - Real.sin x ^ 2 = -((Real.sin x - x) * (x + Real.sin x)) := by ring
  have h3 : |(Real.sin x - x) * (x + Real.sin x)| ≤ |x| ^ 3 / 4 * (2 * |x|) := by
    rw [abs_mul]
    exact mul_le_mul h1 h2 (abs_nonneg _) (by positivity)
  have h4 : |x| ^ 3 / 4 * (2 * |x|) = x ^ 4 / 2 := by
    rw [show |x| ^ 3 / 4 * (2 * |x|) = (|x| ^ 2) ^ 2 / 2 by ring, sq_abs]
    ring
  rw [e]
  linarith [neg_abs_le ((Real.sin x - x) * (x + Real.sin x))]

variable {ι : Type*} [Fintype ι]

/-- ★★ **The lattice's group velocity at a small momentum is the continuum one.** For
`μ > 0` and `|k_j| ≤ 1/2`, with `S = Σ_j k_j²`: each component is within
`|k_i| (4J² S/μ + 4J⁴ S²/μ³)` of `4J² k_i/√(μ² + 4J² S)`. -/
theorem abs_groupVelD_sub_cont_le {J μ : ℝ} (hμ : 0 < μ) (k : ι → ℝ)
    (hk : ∀ i, |k i| ≤ 1 / 2) (i : ι) :
    |groupVelD J μ k i - 4 * J ^ 2 * k i / Real.sqrt (μ ^ 2 + 4 * J ^ 2 * ∑ j, k j ^ 2)|
      ≤ |k i| * (4 * J ^ 2 * (∑ j, k j ^ 2) / μ
        + 4 * J ^ 4 * (∑ j, k j ^ 2) ^ 2 / μ ^ 3) := by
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
  have hS0 : 0 ≤ ∑ j, k j ^ 2 := Finset.sum_nonneg fun j _ => sq_nonneg _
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
  generalize (∑ j, k j ^ 2) = S at hkS hsum1 hsum2 hS0 hsin ⊢
  generalize latticeED J μ k = E at hE2 hE0 hv
  have hE₀2 : Real.sqrt (μ ^ 2 + 4 * J ^ 2 * S) ^ 2 = μ ^ 2 + 4 * J ^ 2 * S :=
    Real.sq_sqrt (by positivity)
  have hE₀0 : 0 ≤ Real.sqrt (μ ^ 2 + 4 * J ^ 2 * S) := Real.sqrt_nonneg _
  generalize Real.sqrt (μ ^ 2 + 4 * J ^ 2 * S) = E₀ at hE₀2 hE₀0 ⊢
  have hsn : 0 ≤ ∑ j, (2 * J * Real.sin (k j)) ^ 2 :=
    Finset.sum_nonneg fun j _ => sq_nonneg _
  have hJS : 0 ≤ 4 * J ^ 2 * S := by positivity
  have hμE : μ ≤ E := by
    by_contra hlt
    rw [not_le] at hlt
    nlinarith
  have hμE₀ : μ ≤ E₀ := by
    by_contra hlt
    rw [not_le] at hlt
    nlinarith
  have hEE₀ : E ≤ E₀ := by
    by_contra hlt
    rw [not_le] at hlt
    nlinarith
  have hEpos : 0 < E := hμ.trans_le hμE
  have hE₀pos : 0 < E₀ := hμ.trans_le hμE₀
  have hdiff : E₀ - E ≤ J ^ 2 * S ^ 2 / μ := by
    rw [le_div_iff₀ hμ]
    have h1 : (E₀ - E) * (2 * μ) ≤ (E₀ - E) * (E₀ + E) :=
      mul_le_mul_of_nonneg_left (by linarith) (by linarith)
    have h2 : (E₀ - E) * (E₀ + E) = E₀ ^ 2 - E ^ 2 := by ring
    linarith
  have hJS2 : 0 ≤ J ^ 2 * S ^ 2 / μ := by positivity
  have einv : 1 / E - 1 / E₀ = (E₀ - E) / (E * E₀) := by
    field_simp
  have hinv0 : 0 ≤ 1 / E - 1 / E₀ := by
    rw [einv]
    exact div_nonneg (by linarith) (by positivity)
  have hinvU : 1 / E - 1 / E₀ ≤ J ^ 2 * S ^ 2 / μ ^ 3 := by
    rw [einv]
    calc (E₀ - E) / (E * E₀) ≤ J ^ 2 * S ^ 2 / μ / (μ * μ) :=
          div_le_div₀ hJS2 hdiff (by positivity) (mul_le_mul hμE hμE₀ hμ.le hE0)
      _ = J ^ 2 * S ^ 2 / μ ^ 3 := by
          field_simp
  have key : groupVelD J μ k i - 4 * J ^ 2 * k i / E₀
      = 2 * J ^ 2 * (Real.sin (2 * k i) - 2 * k i) / E
        + 4 * J ^ 2 * k i * (1 / E - 1 / E₀) := by
    rw [hv]
    field_simp
    ring
  have hJ2 : (0 : ℝ) ≤ 2 * J ^ 2 := by positivity
  have hJ4 : (0 : ℝ) ≤ 4 * J ^ 2 := by positivity
  have t1 : |2 * J ^ 2 * (Real.sin (2 * k i) - 2 * k i) / E|
      ≤ |k i| * (4 * J ^ 2 * S / μ) := by
    rw [abs_div, abs_mul, abs_of_nonneg hJ2, abs_of_pos hEpos]
    calc 2 * J ^ 2 * |Real.sin (2 * k i) - 2 * k i| / E
        ≤ 2 * J ^ 2 * (2 * |k i| * S) / μ :=
          div_le_div₀ (mul_nonneg hJ2 (mul_nonneg (by positivity) hS0))
            (mul_le_mul_of_nonneg_left hsin hJ2) hμ hμE
      _ = |k i| * (4 * J ^ 2 * S / μ) := by ring
  have t2 : |4 * J ^ 2 * k i * (1 / E - 1 / E₀)| ≤ |k i| * (4 * J ^ 4 * S ^ 2 / μ ^ 3) := by
    rw [abs_mul, abs_mul, abs_of_nonneg hJ4, abs_of_nonneg hinv0]
    calc 4 * J ^ 2 * |k i| * (1 / E - 1 / E₀)
        ≤ 4 * J ^ 2 * |k i| * (J ^ 2 * S ^ 2 / μ ^ 3) :=
          mul_le_mul_of_nonneg_left hinvU (mul_nonneg hJ4 (abs_nonneg _))
      _ = |k i| * (4 * J ^ 4 * S ^ 2 / μ ^ 3) := by ring
  rw [key]
  refine (abs_add_le _ _).trans ?_
  linarith

/-- The same as a vector: the velocity is within `√S (4J² S/μ + 4J⁴ S²/μ³)` of the continuum
one. -/
theorem norm_groupVelVec_sub_le {J μ : ℝ} (hμ : 0 < μ) (k : ι → ℝ)
    (hk : ∀ i, |k i| ≤ 1 / 2) :
    ‖groupVelVec J μ k - (WithLp.toLp 2 (fun i =>
        4 * J ^ 2 * k i / Real.sqrt (μ ^ 2 + 4 * J ^ 2 * ∑ j, k j ^ 2)) :
          EuclideanSpace ℝ ι)‖
      ≤ Real.sqrt (∑ j, k j ^ 2) * (4 * J ^ 2 * (∑ j, k j ^ 2) / μ
        + 4 * J ^ 4 * (∑ j, k j ^ 2) ^ 2 / μ ^ 3) := by
  have hS0 : 0 ≤ ∑ j, k j ^ 2 := Finset.sum_nonneg fun j _ => sq_nonneg _
  have hB : 0 ≤ 4 * J ^ 2 * (∑ j, k j ^ 2) / μ + 4 * J ^ 4 * (∑ j, k j ^ 2) ^ 2 / μ ^ 3 := by
    positivity
  have hterm : ∑ i, ‖(groupVelVec J μ k - (WithLp.toLp 2 (fun i =>
        4 * J ^ 2 * k i / Real.sqrt (μ ^ 2 + 4 * J ^ 2 * ∑ j, k j ^ 2)) :
          EuclideanSpace ℝ ι)) i‖ ^ 2
      ≤ (∑ j, k j ^ 2) * (4 * J ^ 2 * (∑ j, k j ^ 2) / μ
        + 4 * J ^ 4 * (∑ j, k j ^ 2) ^ 2 / μ ^ 3) ^ 2 := by
    rw [Finset.sum_mul]
    refine Finset.sum_le_sum fun i _ => ?_
    have h := abs_groupVelD_sub_cont_le (J := J) hμ k hk i
    show ‖groupVelD J μ k i
      - 4 * J ^ 2 * k i / Real.sqrt (μ ^ 2 + 4 * J ^ 2 * ∑ j, k j ^ 2)‖ ^ 2 ≤ _
    rw [Real.norm_eq_abs]
    calc |groupVelD J μ k i
          - 4 * J ^ 2 * k i / Real.sqrt (μ ^ 2 + 4 * J ^ 2 * ∑ j, k j ^ 2)| ^ 2
        ≤ (|k i| * (4 * J ^ 2 * (∑ j, k j ^ 2) / μ
          + 4 * J ^ 4 * (∑ j, k j ^ 2) ^ 2 / μ ^ 3)) ^ 2 :=
          pow_le_pow_left₀ (abs_nonneg _) h 2
      _ = k i ^ 2 * (4 * J ^ 2 * (∑ j, k j ^ 2) / μ
          + 4 * J ^ 4 * (∑ j, k j ^ 2) ^ 2 / μ ^ 3) ^ 2 := by rw [mul_pow, sq_abs]
  rw [EuclideanSpace.norm_eq]
  calc Real.sqrt (∑ i, ‖(groupVelVec J μ k - (WithLp.toLp 2 (fun i =>
        4 * J ^ 2 * k i / Real.sqrt (μ ^ 2 + 4 * J ^ 2 * ∑ j, k j ^ 2)) :
          EuclideanSpace ℝ ι)) i‖ ^ 2)
      ≤ Real.sqrt ((∑ j, k j ^ 2) * (4 * J ^ 2 * (∑ j, k j ^ 2) / μ
        + 4 * J ^ 4 * (∑ j, k j ^ 2) ^ 2 / μ ^ 3) ^ 2) := Real.sqrt_le_sqrt hterm
    _ = Real.sqrt (∑ j, k j ^ 2) * (4 * J ^ 2 * (∑ j, k j ^ 2) / μ
        + 4 * J ^ 4 * (∑ j, k j ^ 2) ^ 2 / μ ^ 3) := by
        rw [Real.sqrt_mul hS0, Real.sqrt_sq hB]

/-- The continuum velocity `c k` has the speed `c √(Σ_j k_j²)`, for `c ≥ 0`. -/
theorem norm_contVel {c : ℝ} (hc : 0 ≤ c) (k : ι → ℝ) :
    ‖(WithLp.toLp 2 (fun i => c * k i) : EuclideanSpace ℝ ι)‖
      = c * Real.sqrt (∑ j, k j ^ 2) := by
  have hterm : ∑ i, ‖(WithLp.toLp 2 (fun i => c * k i) : EuclideanSpace ℝ ι) i‖ ^ 2
      = c ^ 2 * ∑ j, k j ^ 2 := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    show ‖c * k i‖ ^ 2 = _
    rw [Real.norm_eq_abs, sq_abs]
    ring
  rw [EuclideanSpace.norm_eq, hterm, Real.sqrt_mul (sq_nonneg c), Real.sqrt_sq hc]

/-- ★★ **The speed at a small momentum does not depend on its direction, within a bound.**
For `μ > 0` and `|k_j| ≤ 1/2`, with `S = Σ_j k_j²`: the lattice's group speed is
`4J² √S/√(μ² + 4J² S)` within `√S (4J² S/μ + 4J⁴ S²/μ³)`. -/
theorem abs_norm_groupVelVec_sub_le {J μ : ℝ} (hμ : 0 < μ) (k : ι → ℝ)
    (hk : ∀ i, |k i| ≤ 1 / 2) :
    |‖groupVelVec J μ k‖
        - 4 * J ^ 2 / Real.sqrt (μ ^ 2 + 4 * J ^ 2 * ∑ j, k j ^ 2)
          * Real.sqrt (∑ j, k j ^ 2)|
      ≤ Real.sqrt (∑ j, k j ^ 2) * (4 * J ^ 2 * (∑ j, k j ^ 2) / μ
        + 4 * J ^ 4 * (∑ j, k j ^ 2) ^ 2 / μ ^ 3) := by
  have h := norm_groupVelVec_sub_le (J := J) hμ k hk
  have hc : (0 : ℝ) ≤ 4 * J ^ 2 / Real.sqrt (μ ^ 2 + 4 * J ^ 2 * ∑ j, k j ^ 2) := by
    positivity
  have e : (WithLp.toLp 2 (fun i =>
        4 * J ^ 2 * k i / Real.sqrt (μ ^ 2 + 4 * J ^ 2 * ∑ j, k j ^ 2)) :
          EuclideanSpace ℝ ι)
      = WithLp.toLp 2 (fun i =>
        4 * J ^ 2 / Real.sqrt (μ ^ 2 + 4 * J ^ 2 * ∑ j, k j ^ 2) * k i) := by
    congr 1
    funext i
    ring
  rw [e] at h
  have h2 := abs_norm_sub_norm_le (groupVelVec J μ k) (WithLp.toLp 2 (fun i =>
    4 * J ^ 2 / Real.sqrt (μ ^ 2 + 4 * J ^ 2 * ∑ j, k j ^ 2) * k i) : EuclideanSpace ℝ ι)
  rw [norm_contVel hc] at h2
  exact h2.trans h

end Kinematics

/-! ### The four momenta of one size -/

/-- The directions of the four messengers, as whole vectors of the length `3`: the three
axes and `(2, 2, 1)`. -/
def isoDir : Fin 4 → Fin 3 → ℕ := ![![3, 0, 0], ![0, 3, 0], ![0, 0, 3], ![2, 2, 1]]

theorem isoDir_le : ∀ j l, isoDir j l ≤ 3 := by decide

theorem isoDir_sq_sum : ∀ j, ∑ l, isoDir j l ^ 2 = 9 := by decide

/-- The momentum of the messenger `j`: `(π/4096) n̂`. -/
def isoMom (j : Fin 4) : Fin 3 → ℝ := fun l => Real.pi * (isoDir j l : ℝ) / 4096

/-- The size of the four momenta: `3π/4096`. -/
def isoK : ℝ := 3 * Real.pi / 4096

/-- The continuum energy at that size, for `J = 2`, `μ = 1`. -/
def isoE : ℝ := Real.sqrt (1 + 16 * isoK ^ 2)

/-- **The one speed**: `16 κ/√(1 + 16 κ²)` with `κ = 3π/4096`. -/
def isoSpeed : ℝ := 16 * isoK / isoE

/-- The arrival time: the distance `3072 Q` over the one speed. -/
def isoT (Q : ℝ) : ℝ := 3072 * Q / isoSpeed

theorem isoK_pos : 0 < isoK := by
  unfold isoK
  positivity

theorem isoK_sq_le : isoK ^ 2 ≤ 53 / 10 ^ 7 := by
  have h1 := Real.pi_lt_d4
  have h0 := Real.pi_pos
  have h2 : Real.pi ^ 2 ≤ 3.1416 ^ 2 := pow_le_pow_left₀ h0.le h1.le 2
  have e : isoK ^ 2 = 9 * Real.pi ^ 2 / 16777216 := by
    unfold isoK
    ring
  rw [e]
  norm_num at h2 ⊢
  linarith

theorem isoE_sq : isoE ^ 2 = 1 + 16 * isoK ^ 2 := Real.sq_sqrt (by positivity)

theorem one_le_isoE : 1 ≤ isoE := by
  have h0 : 0 ≤ isoE := Real.sqrt_nonneg _
  have h2 := isoE_sq
  have h3 := sq_nonneg isoK
  by_contra hlt
  rw [not_le] at hlt
  nlinarith

theorem isoE_le : isoE ≤ 1 + 1 / 10 ^ 4 := by
  have h0 : 0 ≤ isoE := Real.sqrt_nonneg _
  have h2 := isoE_sq
  have h3 := isoK_sq_le
  by_contra hlt
  rw [not_le] at hlt
  nlinarith

theorem isoE_pos : 0 < isoE := one_pos.trans_le one_le_isoE

theorem isoSpeed_pos : 0 < isoSpeed := div_pos (mul_pos (by norm_num) isoK_pos) isoE_pos

/-- The one speed is at most `3π/256`. -/
theorem isoSpeed_le : isoSpeed ≤ 3 * Real.pi / 256 := by
  unfold isoSpeed
  rw [div_le_iff₀ isoE_pos]
  have h := one_le_isoE
  have e : 16 * isoK = 3 * Real.pi / 256 := by
    unfold isoK
    ring
  rw [e]
  have hπ : 0 ≤ 3 * Real.pi / 256 := by positivity
  nlinarith

theorem isoMom_nonneg (j : Fin 4) (l : Fin 3) : 0 ≤ isoMom j l := by
  unfold isoMom
  positivity

theorem isoMom_eq (j : Fin 4) (l : Fin 3) : isoMom j l = isoK * (isoDir j l : ℝ) / 3 := by
  unfold isoMom isoK
  ring

theorem isoDir_cast_le (j : Fin 4) (l : Fin 3) : (isoDir j l : ℝ) ≤ 3 := by
  exact_mod_cast isoDir_le j l

/-- The four momenta have the size `isoK`. -/
theorem isoMom_sq_sum (j : Fin 4) : ∑ l, isoMom j l ^ 2 = isoK ^ 2 := by
  have h9 : ∑ l, (isoDir j l : ℝ) ^ 2 = 9 := by exact_mod_cast isoDir_sq_sum j
  have e : ∑ l, isoMom j l ^ 2 = (Real.pi / 4096) ^ 2 * ∑ l, (isoDir j l : ℝ) ^ 2 := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun l _ => ?_
    unfold isoMom
    ring
  rw [e, h9]
  unfold isoK
  ring

theorem abs_isoMom_le (j : Fin 4) (l : Fin 3) : |isoMom j l| ≤ 1 / 2 := by
  rw [abs_of_nonneg (isoMom_nonneg j l), isoMom_eq]
  have h1 := isoDir_cast_le j l
  have h2 : (0 : ℝ) ≤ isoDir j l := Nat.cast_nonneg _
  have h3 := Real.pi_lt_d2
  have h4 : isoK ≤ 1 / 100 := by
    unfold isoK
    linarith
  have h5 := isoK_pos
  nlinarith

/-- Each component of the velocity of the messenger `j` is within
`κ (n̂_l/3) (16 κ² + 64 κ⁴)` of `isoSpeed · n̂_l/3`. -/
theorem abs_groupVelD_iso_sub_le (j : Fin 4) (l : Fin 3) :
    |groupVelD 2 1 (isoMom j) l - isoSpeed * (isoDir j l : ℝ) / 3|
      ≤ isoK * (isoDir j l : ℝ) / 3 * (16 * isoK ^ 2 + 64 * isoK ^ 4) := by
  have h := abs_groupVelD_sub_cont_le (J := 2) one_pos (isoMom j) (abs_isoMom_le j) l
  rw [isoMom_sq_sum, abs_of_nonneg (isoMom_nonneg j l)] at h
  have e1 : (1 : ℝ) ^ 2 + 4 * 2 ^ 2 * isoK ^ 2 = 1 + 16 * isoK ^ 2 := by ring
  have hE := isoE_pos.ne'
  have e2 : 4 * 2 ^ 2 * isoMom j l / isoE = isoSpeed * (isoDir j l : ℝ) / 3 := by
    rw [isoMom_eq]
    unfold isoSpeed
    field_simp
    ring
  have e3 : isoMom j l * (4 * 2 ^ 2 * isoK ^ 2 / 1 + 4 * 2 ^ 4 * (isoK ^ 2) ^ 2 / 1 ^ 3)
      = isoK * (isoDir j l : ℝ) / 3 * (16 * isoK ^ 2 + 64 * isoK ^ 4) := by
    rw [isoMom_eq]
    ring
  rw [e1] at h
  rw [show Real.sqrt (1 + 16 * isoK ^ 2) = isoE from rfl, e2, e3] at h
  exact h

/-- ★ **The four speeds are the one speed within one part in `10⁵`.** -/
theorem abs_norm_groupVelVec_iso_sub_le (j : Fin 4) :
    |‖groupVelVec 2 1 (isoMom j)‖ - isoSpeed| ≤ isoSpeed / 10 ^ 5 := by
  have h := abs_norm_groupVelVec_sub_le (J := 2) one_pos (isoMom j) (abs_isoMom_le j)
  rw [isoMom_sq_sum, Real.sqrt_sq isoK_pos.le] at h
  have e1 : (1 : ℝ) ^ 2 + 4 * 2 ^ 2 * isoK ^ 2 = 1 + 16 * isoK ^ 2 := by ring
  rw [e1, show Real.sqrt (1 + 16 * isoK ^ 2) = isoE from rfl] at h
  have hE := isoE_pos
  have e2 : 4 * 2 ^ 2 / isoE * isoK = isoSpeed := by
    unfold isoSpeed
    ring
  rw [e2] at h
  refine h.trans ?_
  have hK := isoK_pos
  have hK2 := isoK_sq_le
  have hEle := isoE_le
  have hs0 : 0 ≤ isoK ^ 2 := sq_nonneg _
  have hprod : isoE * (isoK ^ 2 * (1 + 4 * isoK ^ 2))
      ≤ (1 + 1 / 10 ^ 4) * (53 / 10 ^ 7 * (1 + 4 * (53 / 10 ^ 7))) := by
    gcongr
  have hnum : (1 + 1 / 10 ^ 4) * (53 / 10 ^ 7 * (1 + 4 * (53 / 10 ^ 7))) ≤ (1 : ℝ) / 10 ^ 5 := by
    norm_num
  unfold isoSpeed
  rw [div_div, le_div_iff₀ (by positivity)]
  calc isoK * (4 * 2 ^ 2 * isoK ^ 2 / 1 + 4 * 2 ^ 4 * (isoK ^ 2) ^ 2 / 1 ^ 3) * (isoE * 10 ^ 5)
      = 16 * isoK * (isoE * (isoK ^ 2 * (1 + 4 * isoK ^ 2))) * 10 ^ 5 := by ring
    _ ≤ 16 * isoK * (1 / 10 ^ 5) * 10 ^ 5 := by
        have := hprod.trans hnum
        gcongr
    _ = 16 * isoK := by ring

theorem isoT_eq (Q : ℝ) : isoT Q = 262144 * Q * isoE / Real.pi := by
  have hE := isoE_pos.ne'
  have hπ := Real.pi_pos.ne'
  unfold isoT isoSpeed isoK
  field_simp
  ring

theorem isoSpeed_mul_isoT (Q : ℝ) : isoSpeed * isoT Q = 3072 * Q := by
  have h := isoSpeed_pos.ne'
  unfold isoT
  field_simp

/-- `π · isoT Q` is between `262144 Q` and `262171 Q`. -/
theorem pi_mul_isoT_bounds {Q : ℝ} (hQ : 0 ≤ Q) :
    262144 * Q ≤ Real.pi * isoT Q ∧ Real.pi * isoT Q ≤ 262171 * Q := by
  have hπ := Real.pi_pos.ne'
  have e : Real.pi * isoT Q = 262144 * Q * isoE := by
    rw [isoT_eq]
    field_simp
  rw [e]
  have h1 := one_le_isoE
  have h2 := isoE_le
  constructor <;> nlinarith

/-- `isoT Q` is between `83400 Q` and `83500 Q`. -/
theorem isoT_bounds {Q : ℝ} (hQ : 0 ≤ Q) : 83400 * Q ≤ isoT Q ∧ isoT Q ≤ 83500 * Q := by
  obtain ⟨h1, h2⟩ := pi_mul_isoT_bounds hQ
  have hπ1 := Real.pi_gt_d4
  have hπ2 := Real.pi_lt_d4
  constructor
  · by_contra hlt
    rw [not_le] at hlt
    have h0 : 0 ≤ isoT Q := by
      unfold isoT
      exact div_nonneg (by positivity) isoSpeed_pos.le
    nlinarith
  · by_contra hlt
    rw [not_le] at hlt
    nlinarith

/-- ★ **Each box is within `π/200000` of its clock's angles at the arrival time**: the
lattice's anisotropy, in the angles of the torus. -/
theorem iso_angle_le {L : ℕ} {Q : ℝ} (hL : (L : ℝ) = 8192 * Q) (hQ : 0 < Q) (j : Fin 4)
    (l : Fin 3) :
    |2 * Real.pi / L * groupVelD 2 1 (isoMom j) l * isoT Q
        - Real.pi * (isoDir j l : ℝ) / 4| ≤ Real.pi / 200000 := by
  have hE := isoE_pos
  have hπ := Real.pi_pos
  have hc : 2 * Real.pi / (L : ℝ) * isoT Q = 64 * isoE := by
    rw [hL, isoT_eq]
    field_simp
    ring
  have hθ : Real.pi * (isoDir j l : ℝ) / 4 = 64 * isoE * (isoSpeed * (isoDir j l : ℝ) / 3) := by
    unfold isoSpeed isoK
    field_simp
    ring
  have e : 2 * Real.pi / L * groupVelD 2 1 (isoMom j) l * isoT Q
        - Real.pi * (isoDir j l : ℝ) / 4
      = 64 * isoE * (groupVelD 2 1 (isoMom j) l - isoSpeed * (isoDir j l : ℝ) / 3) := by
    rw [hθ, ← hc]
    ring
  rw [e, abs_mul, abs_of_pos (by positivity : (0 : ℝ) < 64 * isoE)]
  have h := abs_groupVelD_iso_sub_le j l
  have hK := isoK_pos
  have hK2 := isoK_sq_le
  have hEle := isoE_le
  have hs0 : 0 ≤ isoK ^ 2 := sq_nonneg _
  have hn := isoDir_cast_le j l
  have hn0 : (0 : ℝ) ≤ isoDir j l := Nat.cast_nonneg _
  have hprod : isoE * (isoK ^ 2 * (1 + 4 * isoK ^ 2))
      ≤ (1 + 1 / 10 ^ 4) * (53 / 10 ^ 7 * (1 + 4 * (53 / 10 ^ 7))) := by
    gcongr
  have hnum : (3 : ℝ) / 4 * ((1 + 1 / 10 ^ 4) * (53 / 10 ^ 7 * (1 + 4 * (53 / 10 ^ 7))))
      ≤ 1 / 200000 := by norm_num
  have hb0 : 0 ≤ 16 * isoK ^ 2 + 64 * isoK ^ 4 := by positivity
  calc 64 * isoE * |groupVelD 2 1 (isoMom j) l - isoSpeed * (isoDir j l : ℝ) / 3|
      ≤ 64 * isoE * (isoK * (isoDir j l : ℝ) / 3 * (16 * isoK ^ 2 + 64 * isoK ^ 4)) :=
        mul_le_mul_of_nonneg_left h (by positivity)
    _ ≤ 64 * isoE * (isoK * 3 / 3 * (16 * isoK ^ 2 + 64 * isoK ^ 4)) := by
        gcongr
    _ = Real.pi * (3 / 4 * (isoE * (isoK ^ 2 * (1 + 4 * isoK ^ 2)))) := by
        unfold isoK
        ring
    _ ≤ Real.pi * (1 / 200000) := by
        have := hprod
        gcongr
        linarith
    _ = Real.pi / 200000 := by ring

/-! ### The windows, the sites, the tail and the places -/

/-- The first mode of the messenger `j`'s window: `Q n̂`. -/
def isoLo (Q : ℕ) (j : Fin 4) : Fin 3 → ℤ := fun l => ((Q * isoDir j l : ℕ) : ℤ)

/-- The site of the observer `j`'s clock: `1024 Q n̂`. -/
def isoSite (L Q : ℕ) (j : Fin 4) : Fin 3 → ZMod L :=
  fun l => ((1024 * Q * isoDir j l : ℕ) : ZMod L)

/-- The place `D n̂` of the observer `j`. -/
def isoPlace (D : ℝ) (j : Fin 4) : EuclideanSpace ℝ (Fin 3) :=
  WithLp.toLp 2 (fun l => (isoDir j l : ℝ) * D)

/-- The four places are at the distance `3D` from the origin. -/
theorem norm_isoPlace {D : ℝ} (hD : 0 ≤ D) (j : Fin 4) : ‖isoPlace D j‖ = 3 * D := by
  have h9 : ∑ l, (isoDir j l : ℝ) ^ 2 = 9 := by exact_mod_cast isoDir_sq_sum j
  have hterm : ∑ l, ‖isoPlace D j l‖ ^ 2 = (3 * D) ^ 2 := by
    have e : ∑ l, ‖isoPlace D j l‖ ^ 2 = (∑ l, (isoDir j l : ℝ) ^ 2) * D ^ 2 := by
      rw [Finset.sum_mul]
      refine Finset.sum_congr rfl fun l _ => ?_
      show ‖(isoDir j l : ℝ) * D‖ ^ 2 = _
      rw [Real.norm_eq_abs, sq_abs]
      ring
    rw [e, h9]
    ring
  rw [EuclideanSpace.norm_eq, hterm, Real.sqrt_sq (by positivity)]

/-- ★ **The four places are in general position, with the constant `3/(2D)`**: `(3D, 0, 0)`,
`(0, 3D, 0)`, `(0, 0, 3D)` and `(2D, 2D, D)`. -/
theorem iso_geometry_const {D : ℝ} (hD : 0 < D) (z : EuclideanSpace ℝ (Fin 3)) :
    ‖z‖ ≤ 3 / (2 * D) * ∑ j, |⟪z, isoPlace D j - isoPlace D 0⟫| := by
  have hn : ‖z‖ ≤ |z 0| + |z 1| + |z 2| := by
    rw [EuclideanSpace.norm_eq, Real.sqrt_le_left (by positivity), Fin.sum_univ_three]
    simp only [Real.norm_eq_abs, sq_abs]
    nlinarith [abs_nonneg (z 0), abs_nonneg (z 1), abs_nonneg (z 2), sq_abs (z 0),
      sq_abs (z 1), sq_abs (z 2), mul_nonneg (abs_nonneg (z 0)) (abs_nonneg (z 1)),
      mul_nonneg (abs_nonneg (z 0)) (abs_nonneg (z 2)),
      mul_nonneg (abs_nonneg (z 1)) (abs_nonneg (z 2))]
  have p0 : isoPlace D 0 = EuclideanSpace.single (0 : Fin 3) (3 * D) := by
    ext l
    fin_cases l <;> simp [isoPlace, isoDir]
  have p1 : isoPlace D 1 = EuclideanSpace.single (1 : Fin 3) (3 * D) := by
    ext l
    fin_cases l <;> simp [isoPlace, isoDir]
  have p2 : isoPlace D 2 = EuclideanSpace.single (2 : Fin 3) (3 * D) := by
    ext l
    fin_cases l <;> simp [isoPlace, isoDir]
  have p3 : isoPlace D 3 = EuclideanSpace.single (0 : Fin 3) (2 * D)
      + EuclideanSpace.single 1 (2 * D) + EuclideanSpace.single 2 D := by
    ext l
    fin_cases l <;> simp [isoPlace, isoDir]
  rw [Fin.sum_univ_four, p0, p1, p2, p3]
  simp only [inner_sub_right, inner_add_right, EuclideanSpace.inner_single_right,
    conj_trivial, sub_self, inner_zero_right, abs_zero, zero_add]
  have e1 : |3 * D * z 1 - 3 * D * z 0| = 3 * D * |z 1 - z 0| := by
    rw [← mul_sub, abs_mul, abs_of_pos (by positivity)]
  have e2 : |3 * D * z 2 - 3 * D * z 0| = 3 * D * |z 2 - z 0| := by
    rw [← mul_sub, abs_mul, abs_of_pos (by positivity)]
  have e3 : |2 * D * z 0 + 2 * D * z 1 + D * z 2 - 3 * D * z 0|
      = D * |2 * z 1 + z 2 - z 0| := by
    rw [show 2 * D * z 0 + 2 * D * z 1 + D * z 2 - 3 * D * z 0
      = D * (2 * z 1 + z 2 - z 0) by ring, abs_mul, abs_of_pos hD]
  rw [e1, e2, e3]
  have e4 : 3 / (2 * D) * (3 * D * |z 1 - z 0| + 3 * D * |z 2 - z 0|
        + D * |2 * z 1 + z 2 - z 0|)
      = 9 / 2 * |z 1 - z 0| + 9 / 2 * |z 2 - z 0| + 3 / 2 * |2 * z 1 + z 2 - z 0| := by
    field_simp
    ring
  rw [e4]
  have a1 := le_abs_self (z 1 - z 0)
  have a2 := neg_abs_le (z 1 - z 0)
  have b1 := le_abs_self (z 2 - z 0)
  have b2 := neg_abs_le (z 2 - z 0)
  have c1 := le_abs_self (2 * z 1 + z 2 - z 0)
  have c2 := neg_abs_le (2 * z 1 + z 2 - z 0)
  have t0 : |z 0| ≤ (|2 * z 1 + z 2 - z 0| + 2 * |z 1 - z 0| + |z 2 - z 0|) / 2 :=
    abs_le.2 ⟨by linarith, by linarith⟩
  have t1 : |z 1| ≤ |z 1 - z 0| + |z 0| := by
    have := abs_add_le (z 1 - z 0) (z 0)
    rwa [sub_add_cancel] at this
  have t2 : |z 2| ≤ |z 2 - z 0| + |z 0| := by
    have := abs_add_le (z 2 - z 0) (z 0)
    rwa [sub_add_cancel] at this
  linarith [abs_nonneg (z 1 - z 0), abs_nonneg (z 2 - z 0)]

/-- With `L = 8192 Q`, `Q ≥ 10³⁴`, `10¹⁶` momenta per axis and the half-angle `π/60000`,
the tail of the flat packet is at most `10⁻⁶` up to the flow time `10⁵ Q`. -/
theorem flatTailD_iso_le {L Q : ℕ} (hL : L = 8192 * Q) (hQ : 10 ^ 34 ≤ Q) {τ : ℝ}
    (hτ0 : 0 ≤ τ) (hτ : τ ≤ 10 ^ 5 * Q) :
    flatTailD L 2 1 (fun _ : Fin 3 => 10 ^ 16) (fun _ => (10 ^ 16 : ℕ) * (2 * Real.pi / L))
        (fun _ => Real.cos (Real.pi / 60000)) τ ≤ 1 / 10 ^ 6 := by
  have hQr : (10 ^ 34 : ℝ) ≤ Q := by exact_mod_cast hQ
  have hQ0 : (0 : ℝ) < Q := by linarith [show (0 : ℝ) < 10 ^ 34 by positivity]
  have hLr : (L : ℝ) = 8192 * Q := by rw [hL, Nat.cast_mul]; norm_num
  have hπ := Real.pi_lt_d2
  have hπ1 := Real.pi_gt_d2
  have hπ0 := Real.pi_pos
  have hh : 2 * Real.pi / (L : ℝ) * Q = Real.pi / 4096 := by
    rw [hLr]
    field_simp
    ring
  have hcos := sq_div_four_le_one_sub_cos (δ := Real.pi / 60000)
    (by rw [abs_of_pos (by positivity)]; linarith)
  have hδ2 : (27 : ℝ) / 10 ^ 10 ≤ (Real.pi / 60000) ^ 2 := by
    rw [div_pow]
    rw [div_le_div_iff₀ (by positivity) (by positivity)]
    nlinarith
  rw [flatTailD_fin_three]
  push_cast
  generalize 2 * Real.pi / (L : ℝ) = x at hh ⊢
  have hpos : 0 < x := by
    by_contra hx
    rw [not_lt] at hx
    nlinarith
  have h5 : x * 10 ^ 34 ≤ x * Q := mul_le_mul_of_nonneg_left hQr hpos.le
  have hs : x ≤ 1 / 10 ^ 37 := by
    rw [le_div_iff₀ (by positivity)]
    linarith
  have h6 : τ * x ^ 2 ≤ 100 * x := by
    calc τ * x ^ 2 ≤ 10 ^ 5 * Q * x ^ 2 := mul_le_mul_of_nonneg_right hτ (sq_nonneg x)
      _ = 10 ^ 5 * (x * Q) * x := by ring
      _ ≤ 100 * x := by rw [hh]; nlinarith
  have h60 : 0 ≤ τ * x ^ 2 := by positivity
  have h7 : τ * x ^ 2 * (68 * 10 ^ 16 + 36) ≤ 100 * (1 / 10 ^ 37) * (68 * 10 ^ 16 + 36) :=
    mul_le_mul_of_nonneg_right (h6.trans (by linarith)) (by positivity)
  have h8 : x ^ 2 ≤ 1 / 10 ^ 35 := by
    have h9 : (1 : ℝ) / 10 ^ 37 ≤ 1 / 10 ^ 35 := by norm_num
    have : x ^ 2 ≤ x := by nlinarith [show (1 : ℝ) / 10 ^ 37 ≤ 1 by norm_num]
    linarith
  have hden : (0 : ℝ) < 1 - Real.cos (Real.pi / 60000) := by
    have : (0 : ℝ) < 27 / 10 ^ 10 := by positivity
    linarith
  rw [← mul_div_assoc, div_le_iff₀ hden]
  have hnum : 3 * (1 / (10 : ℝ) ^ 16 + 4 * x ^ 2 + τ * x ^ 2 * (68 * 10 ^ 16 + 36))
      ≤ 4 / 10 ^ 16 := by
    have e1 : (100 : ℝ) * (1 / 10 ^ 37) * (68 * 10 ^ 16 + 36) ≤ 2 / 10 ^ 17 := by norm_num
    have e2 : (4 : ℝ) * (1 / 10 ^ 35) ≤ 1 / 10 ^ 17 := by norm_num
    have e3 : (3 : ℝ) * (1 / 10 ^ 16 + 1 / 10 ^ 17 + 2 / 10 ^ 17) ≤ 4 / 10 ^ 16 := by norm_num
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
theorem isoPacket_ne_zero {Q : ℕ} (hQ : 10 ^ 34 ≤ Q) (hL : L = 8192 * Q) (j : Fin 4) :
    (WithLp.toLp 2 (packetD (L := L) (fun i : Fin 3 => pauli 0 ⊗ₖ pauli i)
      (pauli 2 ⊗ₖ (1 : Matrix (Fin 2) (Fin 2) ℂ)) 2 1 chartSpinor
      (boxWindowD (isoLo Q j) (fun _ : Fin 3 => 10 ^ 16))
      (unitAmpD L 2 1 (flatAmpD (isoLo Q j) (fun _ : Fin 3 => 10 ^ 16))) 0) :
        EuclideanSpace ℂ ((Fin 3 → ZMod L) × (Fin 2 × Fin 2))) ≠ 0 :=
  flatPacketD_ne_zero cliffordThree chartSpinor_fixed star_chartSpinor_dotProduct one_pos _
    (fun _ => by positivity) (fun _ => by
      have : 10 ^ 16 < 10 ^ 34 := by norm_num
      omega)

/-- ★★ **The four counts of the instance, with the flow time each is near.** For reading
times within `isoT Q/46000` of the arrival time `isoT Q`: `N j · 2π/(3/Q)` is within
`(3π/2)(isoT Q/5900 − isoT Q/46000) + 7π Q/3` of `isoT Q (1 − 1/5900)`. -/
theorem torus_iso_counts {Q : ℕ} (hL : L = 8192 * Q) (hQ : 10 ^ 34 ≤ Q)
    (e₁ : (Fin 3 → ZMod L) × (Fin 2 × Fin 2) ≃ Fin (a + 1)) (t : Fin 4 → ℝ)
    (ht1 : ∀ j, isoT Q - isoT Q / 46000 ≤ t j) (ht2 : ∀ j, t j ≤ isoT Q + isoT Q / 46000) :
    ∃ N : Fin 4 → ℕ,
      ∀ j, IsTickCount {x : EchoSigma (a * (1 + 1) + 1) | x.2 ∈ readyArc 2}
          {x : EchoSigma (a * (1 + 1) + 1) | x.2 ∈ displayArc}
          (fun s => coincFlow e₁ (Equiv.refl (Fin 2))
            (latticeDiracHam (L := L) (fun i : Fin 3 => pauli 0 ⊗ₖ pauli i)
              (pauli 2 ⊗ₖ (1 : Matrix (Fin 2) (Fin 2) ℂ)) 2 1)
            (tickClockH (3 / (Q : ℝ))) 0
            (gateOp (Prod.fst : (Fin 3 → ZMod L) × (Fin 2 × Fin 2) → Fin 3 → ZMod L)
              (fun _ : Fin 2 => isoSite L Q j)
              (fun k k' => ¬ torusNear L (fun _ => Real.pi / 20000) k k') tickClockY)
            trainF_periodic (scaledTrainF_periodic (3 / (8 * (Q : ℝ)))) contDiff_trainF
            (contDiff_scaledTrainF (3 / (8 * (Q : ℝ)))) s
            ((idxArenaEquiv (prodIdx e₁ (Equiv.refl (Fin 2)))
              (prodRay (Projectivization.mk ℂ _ (isoPacket_ne_zero hQ hL j))
                (Projectivization.mk ℂ tickClockVec tickClockVec_ne_zero)), arrivalFibre),
              ((((1 / 12 : ℝ) : CircleFibre)), (0 : AddCircle (1 : ℝ)))))
          (t j) (N j)
        ∧ |(N j : ℝ) * (2 * Real.pi / (3 / (Q : ℝ))) - (isoT Q - isoT Q / 5900)|
          ≤ 3 * Real.pi / 2 * (isoT Q - isoT Q / 46000 - (isoT Q - isoT Q / 5900))
            + 7 * Real.pi / (3 / (Q : ℝ)) := by
  have hQr : (10 ^ 34 : ℝ) ≤ Q := by exact_mod_cast hQ
  have hQ0 : (0 : ℝ) < Q := by linarith [show (0 : ℝ) < 10 ^ 34 by positivity]
  have hQn : 0 < Q := by exact_mod_cast hQ0
  have hLr : (L : ℝ) = 8192 * Q := by rw [hL, Nat.cast_mul]; norm_num
  have hπ := Real.pi_lt_d2
  have hπ1 := Real.pi_gt_d2
  have hπ0 := Real.pi_pos
  obtain ⟨hT1, hT2⟩ := isoT_bounds hQ0.le
  have hT0 : 0 ≤ isoT Q := by nlinarith
  have hγ : Real.cos (Real.pi / 60000) < 1 := by
    have h1 := sq_div_four_le_one_sub_cos (δ := Real.pi / 60000)
      (by rw [abs_of_pos (by positivity)]; linarith)
    have h2 : 0 < (Real.pi / 60000) ^ 2 / 4 := by positivity
    linarith
  have hang := fun j l => iso_angle_le (L := L) hLr hQ0 j l
  -- the angle each box has turned at the arrival time, in absolute value
  have hA : ∀ j l, Real.pi * (isoDir j l : ℝ) / 4 - Real.pi / 200000
        ≤ |2 * Real.pi / L * groupVelD 2 1 (isoMom j) l| * isoT Q
      ∧ |2 * Real.pi / L * groupVelD 2 1 (isoMom j) l| * isoT Q
        ≤ Real.pi * (isoDir j l : ℝ) / 4 + Real.pi / 200000 := fun j l => by
    have h := hang j l
    have e : |2 * Real.pi / L * groupVelD 2 1 (isoMom j) l| * isoT Q
        = |2 * Real.pi / L * groupVelD 2 1 (isoMom j) l * isoT Q| := by
      rw [abs_mul (2 * Real.pi / L * groupVelD 2 1 (isoMom j) l) (isoT Q), abs_of_nonneg hT0]
    rw [e]
    have hθ : 0 ≤ Real.pi * (isoDir j l : ℝ) / 4 := by positivity
    have h1 := (abs_le.1 h).1
    have h2 := abs_sub_abs_le_abs_sub (2 * Real.pi / L * groupVelD 2 1 (isoMom j) l * isoT Q)
      (Real.pi * (isoDir j l : ℝ) / 4)
    rw [abs_of_nonneg hθ] at h2
    exact ⟨by linarith [le_abs_self (2 * Real.pi / L * groupVelD 2 1 (isoMom j) l * isoT Q)],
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
  have hsite : ∀ j l, (isoSite L Q j l).val = 1024 * Q * isoDir j l := fun j l => by
    refine ZMod.val_natCast_of_lt ?_
    calc 1024 * Q * isoDir j l ≤ 1024 * Q * 3 := Nat.mul_le_mul_left _ (isoDir_le j l)
      _ < L := by omega
  have hTQ : isoT Q / Q ≤ 83500 := by
    rw [div_le_iff₀ hQ0]
    exact hT2
  exact torus_resting_counts (O := Fin 4) e₁ cliffordThree chartSpinor_fixed
    star_chartSpinor_dotProduct (J := 2) (μ := 1) one_pos
    (G₁ := fun _ => 0) (fun _ => Matrix.isHermitian_zero) trainF_periodic
    (scaledTrainF_periodic (3 / (8 * (Q : ℝ)))) contDiff_trainF
    (contDiff_scaledTrainF (3 / (8 * (Q : ℝ))))
    (fun j => isoLo Q j)
    (Nw := fun _ _ => 10 ^ 16) (fun _ _ => by positivity)
    (fun _ _ => by
      have : 10 ^ 16 < 10 ^ 34 := by norm_num
      omega)
    (fun j => isoMom j)
    (wk := fun _ _ => ((10 ^ 16 : ℕ) : ℝ) * (2 * Real.pi / L)) (fun _ _ => by positivity)
    (fun j => abs_angleZD_window_le (isoLo Q j) (isoMom j) (fun l => by
      simp only [isoMom, isoLo]
      rw [hLr]
      push_cast
      field_simp
      ring) (10 ^ 16))
    (fun j => isoPacket_ne_zero hQ hL j)
    (θ := fun _ => arrivalFibre)
    (ψ := fun _ => ((((1 / 12 : ℝ) : CircleFibre)), (0 : AddCircle (1 : ℝ))))
    (fun _ => trainF_lift_zero) (fun _ => scaledTrainF_lift_zero _)
    (R := fun _ => 3 / (Q : ℝ)) (fun _ => by positivity)
    (fun _ => by rw [scaledTrainF_deriv_lift_zero]; ring)
    (fun _ => rep_coe_of_mem_Ioc ⟨by norm_num, by norm_num⟩)
    (fun j => isoSite L Q j)
    (w := fun _ _ => Real.pi / 20000) (δ := fun _ _ => Real.pi / 60000)
    (fun _ _ => by positivity) (fun _ _ => hγ) (fun _ _ => by linarith)
    (fun _ _ => by linarith)
    (ε := fun _ => 1 / 10 ^ 6)
    (ta := fun _ => isoT Q - isoT Q / 5900)
    (tb := fun _ => isoT Q - isoT Q / 46000)
    (tc := fun _ => isoT Q + isoT Q / 46000)
    (T := fun _ => isoT Q)
    (fun j l => by
      have h := hang j l
      have harg : 2 * Real.pi * (isoSite L Q j l).val / L
          = Real.pi * (isoDir j l : ℝ) / 4 := by
        rw [hsite, hLr]
        push_cast
        field_simp
        ring
      rw [harg, ← Real.cos_abs (Real.pi * (isoDir j l : ℝ) / 4 - _)]
      rw [abs_sub_comm] at h
      exact Real.cos_lt_cos_of_nonneg_of_le_pi (abs_nonneg _) (by linarith) (by linarith))
    (fun _ => by positivity)
    (fun _ => flatTailD_iso_le hL hQ (by linarith) (by linarith))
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
      have e : 3 / (Q : ℝ) / 4 * (1 / 10 ^ 6)
          * (isoT Q + isoT Q / 46000 - (isoT Q - isoT Q / 46000))
            = 3 / 92000000000 * (isoT Q / Q) := by
        field_simp
        ring
      rw [e]
      linarith)
    (fun _ => by
      have e : 3 / (Q : ℝ) / 4 * (1 / 10 ^ 6) * (isoT Q - isoT Q / 5900)
            = 17697 / 23600000000 * (isoT Q / Q) := by
        field_simp
        ring
      rw [e]
      linarith)
    t ht1 ht2

/-- ★★★ **Four resting clocks at one distance, one of them off the axes, and one speed for
all.** Three axes, `L = 8192 Q` sites per axis with `Q ≥ 10³⁴`, `J = 2`, `μ = 1`, the
Clifford family `σ_x ⊗ σ_i` with `σ_z ⊗ 1`. Four two-level clocks of rate `3/Q` at the sites
`(3072 Q, 0, 0)`, `(0, 3072 Q, 0)`, `(0, 0, 3072 Q)` and `(2048 Q, 2048 Q, 1024 Q)`, all
`3072 Q` from the origin. To each a flat messenger packet goes from the origin, with `10¹⁶`
momenta per axis about `(π/4096) n̂`, `n̂ = (3, 0, 0)`, `(0, 3, 0)`, `(0, 0, 3)`, `(2, 2, 1)`:
four momenta of the one size `3π/4096`. Each pointer has the profile `(3/(8Q)) · trainF` and
starts at `(1/12, 0)`; its gate is "not within `π/20000` on every axis". At any reading
times within `isoT Q/46000` of the arrival time `isoT Q = 3072 Q/isoSpeed` there are tick
counts `N j`, each of its own flow, such that: every count is at least `39000`; any two
differ by at most `63`; and every point `y` of space whose distance to each observer's site
is the one speed `isoSpeed` times `N j · 2π/(3/Q)` is within `110 Q` of the origin. -/
theorem torus_iso_chart_instance {Q : ℕ} (hL : L = 8192 * Q) (hQ : 10 ^ 34 ≤ Q)
    (e₁ : (Fin 3 → ZMod L) × (Fin 2 × Fin 2) ≃ Fin (a + 1)) (t : Fin 4 → ℝ)
    (ht1 : ∀ j, isoT Q - isoT Q / 46000 ≤ t j) (ht2 : ∀ j, t j ≤ isoT Q + isoT Q / 46000) :
    ∃ N : Fin 4 → ℕ,
      (∀ j, IsTickCount {x : EchoSigma (a * (1 + 1) + 1) | x.2 ∈ readyArc 2}
          {x : EchoSigma (a * (1 + 1) + 1) | x.2 ∈ displayArc}
          (fun s => coincFlow e₁ (Equiv.refl (Fin 2))
            (latticeDiracHam (L := L) (fun i : Fin 3 => pauli 0 ⊗ₖ pauli i)
              (pauli 2 ⊗ₖ (1 : Matrix (Fin 2) (Fin 2) ℂ)) 2 1)
            (tickClockH (3 / (Q : ℝ))) 0
            (gateOp (Prod.fst : (Fin 3 → ZMod L) × (Fin 2 × Fin 2) → Fin 3 → ZMod L)
              (fun _ : Fin 2 => isoSite L Q j)
              (fun k k' => ¬ torusNear L (fun _ => Real.pi / 20000) k k') tickClockY)
            trainF_periodic (scaledTrainF_periodic (3 / (8 * (Q : ℝ)))) contDiff_trainF
            (contDiff_scaledTrainF (3 / (8 * (Q : ℝ)))) s
            ((idxArenaEquiv (prodIdx e₁ (Equiv.refl (Fin 2)))
              (prodRay (Projectivization.mk ℂ _ (isoPacket_ne_zero hQ hL j))
                (Projectivization.mk ℂ tickClockVec tickClockVec_ne_zero)), arrivalFibre),
              ((((1 / 12 : ℝ) : CircleFibre)), (0 : AddCircle (1 : ℝ)))))
          (t j) (N j))
      ∧ (∀ j, 39000 ≤ N j) ∧ (∀ j j', |(N j : ℝ) - (N j' : ℝ)| ≤ 63)
      ∧ ∀ y : EuclideanSpace ℝ (Fin 3),
          (∀ j, ‖y - isoPlace (1024 * Q) j‖
            = isoSpeed * ((N j : ℝ) * (2 * Real.pi / (3 / (Q : ℝ))))) →
          ‖y‖ ≤ 110 * Q := by
  have hQr : (10 ^ 34 : ℝ) ≤ Q := by exact_mod_cast hQ
  have hQ0 : (0 : ℝ) < Q := by linarith [show (0 : ℝ) < 10 ^ 34 by positivity]
  have hπ1 := Real.pi_gt_d4
  have hπ2 := Real.pi_lt_d4
  have hπ0 := Real.pi_pos
  obtain ⟨hT1, hT2⟩ := isoT_bounds hQ0.le
  obtain ⟨hP1, hP2⟩ := pi_mul_isoT_bounds hQ0.le
  have hu0 := isoSpeed_pos
  have hu := isoSpeed_le
  have huT := isoSpeed_mul_isoT (Q : ℝ)
  obtain ⟨N, hNb⟩ := torus_iso_counts hL hQ e₁ t ht1 ht2
  have hτ : 2 * Real.pi / (3 / (Q : ℝ)) = 2 * Real.pi * Q / 3 := by
    field_simp
  have h7 : 7 * Real.pi / (3 / (Q : ℝ)) = 7 * Real.pi * Q / 3 := by
    field_simp
  have hπQ : 0 < Real.pi * (Q : ℝ) := mul_pos hπ0 hQ0
  -- the error of each count, in flow time
  have he : 3 * Real.pi / 2 * (isoT Q - isoT Q / 46000 - (isoT Q - isoT Q / 5900))
      + 7 * Real.pi / (3 / (Q : ℝ)) ≤ 131 / 2 * Q := by
    rw [h7]
    nlinarith
  have hc : ∀ j, |(N j : ℝ) * (2 * Real.pi * Q / 3) - (isoT Q - isoT Q / 5900)|
      ≤ 131 / 2 * Q := fun j => by
    have h := (hNb j).2
    rw [hτ] at h
    exact h.trans he
  refine ⟨N, fun j => (hNb j).1, fun j => ?_, fun j j' => ?_, fun y hy => ?_⟩
  · -- each count is large
    by_contra hlt
    rw [not_le] at hlt
    have h1 : (N j : ℝ) ≤ 39000 := by exact_mod_cast hlt.le
    have h2 := (abs_le.1 (hc j)).1
    have h3 : (N j : ℝ) * (Real.pi * Q) ≤ 39000 * (Real.pi * Q) :=
      mul_le_mul_of_nonneg_right h1 hπQ.le
    nlinarith
  · -- two counts agree
    have h1 := hc j
    have h2 := hc j'
    have h3 := abs_sub_le ((N j : ℝ) * (2 * Real.pi * Q / 3)) (isoT Q - isoT Q / 5900)
      ((N j' : ℝ) * (2 * Real.pi * Q / 3))
    rw [abs_sub_comm (isoT Q - isoT Q / 5900)] at h3
    have e : (N j : ℝ) * (2 * Real.pi * Q / 3) - (N j' : ℝ) * (2 * Real.pi * Q / 3)
        = ((N j : ℝ) - (N j' : ℝ)) * (2 * (Real.pi * Q) / 3) := by ring
    rw [e, abs_mul, abs_of_pos (by positivity : (0 : ℝ) < 2 * (Real.pi * Q) / 3)] at h3
    by_contra hlt
    rw [not_le] at hlt
    have h4 : 63 * (Real.pi * Q) ≤ |(N j : ℝ) - (N j' : ℝ)| * (Real.pi * Q) :=
      mul_le_mul_of_nonneg_right hlt.le hπQ.le
    nlinarith
  · -- the chart
    have hD0 : (0 : ℝ) < 1024 * Q := by positivity
    have hK0 : (0 : ℝ) ≤ 3 / (2 * (1024 * (Q : ℝ))) := by positivity
    have hread : ∀ j, |‖y - isoPlace (1024 * Q) j‖ - ‖(0 : EuclideanSpace ℝ (Fin 3))
        - isoPlace (1024 * Q) j‖| ≤ 3 * Q := fun j => by
      rw [hy j, zero_sub, norm_neg, norm_isoPlace hD0.le, hτ]
      have h := hc j
      have e : isoSpeed * ((N j : ℝ) * (2 * Real.pi * Q / 3)) - 3 * (1024 * (Q : ℝ))
          = isoSpeed * ((N j : ℝ) * (2 * Real.pi * Q / 3) - (isoT Q - isoT Q / 5900))
            - 3072 * Q / 5900 := by
        linear_combination (1 - 1 / 5900 : ℝ) * huT
      rw [e]
      have h1 : |isoSpeed * ((N j : ℝ) * (2 * Real.pi * Q / 3) - (isoT Q - isoT Q / 5900))|
          ≤ 3 * Real.pi / 256 * (131 / 2 * Q) := by
        rw [abs_mul, abs_of_pos hu0]
        exact mul_le_mul hu h (abs_nonneg _) (by positivity)
      have h2 := abs_sub (isoSpeed * ((N j : ℝ) * (2 * Real.pi * Q / 3)
        - (isoT Q - isoT Q / 5900))) (3072 * (Q : ℝ) / 5900)
      rw [abs_of_nonneg (by positivity : (0 : ℝ) ≤ 3072 * Q / 5900)] at h2
      nlinarith
    have H := trilateration_stable (o := isoPlace (1024 * Q) 0)
      (p := fun j => isoPlace (1024 * Q) j) hK0 (iso_geometry_const hD0)
      (x := (0 : EuclideanSpace ℝ (Fin 3))) (y := y) (δ₀ := 3 * Q) (δ := fun _ => 3 * Q)
      (hread 0) hread
    simp only [zero_sub, norm_neg, norm_isoPlace hD0.le, sub_zero, Finset.sum_const,
      Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at H
    refine H.trans ?_
    have e : 3 / (2 * (1024 * (Q : ℝ))) * (((4 : ℕ) : ℝ) * ((3 * Q * (2 * (3 * (1024 * Q))
        + 3 * Q) + 3 * Q * (2 * (3 * (1024 * Q)) + 3 * Q)) / 2))
        = 55323 / 512 * Q := by
      push_cast
      field_simp
      ring
    rw [e]
    linarith

end Instance

end CSD.RecordLayer

end
