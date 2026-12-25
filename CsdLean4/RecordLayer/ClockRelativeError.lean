/-
Copyright (c) 2026 Zayn Blore. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zayn Blore
-/
module

public import CsdLean4.RecordLayer.ClockReadingAnySpeed
public import CsdLean4.RecordLayer.OperationalSeparationNear

/-!
# The clock's error as a fraction of the duration; histories of several legs

**Category:** 7-SigmaLayer (the record layer; the geometry half of records→spacetime).
BACKLOG #446 remainder (vi)(b) and (vi)(e), #447 (RS9). No new assumption.

`abs_opSep_sub_le_of_relative` (`RecordLayer/OperationalSeparationNear.lean`) needs clocks whose
error is a fraction `ε` of the duration. Two sources of such a bound are stated here, and a
history of several legs is read as a velocity on a finite measure space.

* `latticeTerm_le`, ★ `sqrt_latticeTerm_le_of_abs_le` — **the lattice's departure from the
  Lorentz factor is at most the largest angle `κ` of the momentum**;
* ★★ `clock_reading_relative` — **at any momentum with angles at most `κ`: a count within
  `β (μ₁ − μ₀) t` of the rate times the flow time gives a reading within
  `(β + (μ₁ − μ₀)/μ₀ + κ) t` of the proper time of the clock's displacement**;
* ★ `family_readings_relative` — the three readings of the family's triangle are within
  `11/(2560 k)` of the duration of their sides;
* ★★ `varyingReading_legs` — **a history of `n` legs with durations `d i` and velocities `v i`
  is a velocity on `n` weighted points, and its reading `∫ √(1 − ‖u‖²)` is
  `∑ d i √(1 − ‖v i‖²)`**; `varyingReading_legs_properTime` — the sum of the legs' proper times;
* ★★ `relay_reading_near_varyingReading` — **the out clock's reading plus the returning clock's
  is within `21 Q` of that integral for the velocity `(3/5) n` then `−(3/5) n`**.

## Exact scope

* **`clock_reading_relative` carries the count's bound as a hypothesis**, as
  `clock_reading_interval` does. It is the conclusion of `torus_moving_clock_reading`; its own
  hypotheses are met in this library at the family's momentum only. What is new is that the
  error is a fraction of the duration with three named parts: the count (`β`), the level
  splitting over the rest energy, and the momentum's largest angle.
* **`family_readings_relative` is at the family's three displacements**: durations `2560 Q k`
  and `5120 Q k`, speed `3/5`. Not every displacement.
* **The history of several legs is a relay**: each leg is another clock. A single clock of the
  library whose velocity changes during the run is not exhibited; the device's energy matrix
  has no term that accelerates a packet. `relay_reading_near_varyingReading` takes the two
  readings' bounds as hypotheses; they are conclusions of
  `torus_family_triangle_placed_clocks`.

References: `specs/BACKLOG.md` #446, #447; `specs/unified-record-spacetime-plan.md` (UD-328,
UD-344, UD-420, UD-424); `RecordLayer/ClockReadingAnySpeed.lean` (`clock_reading_interval`,
`latticeTerm`, `clockErr`); `RecordLayer/OperationalSeparationNear.lean`
(`abs_opSep_sub_le_of_relative`, `varyingReading`, `varyingReading_le_properTime`);
`RecordLayer/ClockReadingTrianglePlacedClocks.lean` (`torus_family_triangle_placed_clocks`);
`specs/future-work.md`.
-/

@[expose] public section

open CSD.CV MeasureTheory
open scoped RealInnerProductSpace NNReal

noncomputable section

namespace CSD.RecordLayer

/-! ### The error as a fraction of the duration, at any momentum -/

section Lattice

variable {ι : Type*} [Fintype ι]

/-- The lattice's departure from the Lorentz factor is at most any bound of `sin² k_i`. -/
theorem latticeTerm_le {J μ : ℝ} (hJ : J ≠ 0) (hμ : 0 < μ) (k : ι → ℝ) {m : ℝ} (hm0 : 0 ≤ m)
    (hm : ∀ i, Real.sin (k i) ^ 2 ≤ m) : latticeTerm J μ k ≤ m := by
  have hE : 0 < latticeED J μ k := dispE_pos hμ _
  have hJ2 : 0 < (2 * J) ^ 2 := by positivity
  rw [latticeTerm, div_le_iff₀ (mul_pos hJ2 (pow_pos hE 2)), latticeED_sq]
  have hsum : ∑ i, sinS J k i ^ 4 ≤ (2 * J) ^ 2 * m * ∑ i, (2 * J * Real.sin (k i)) ^ 2 := by
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun i _ => ?_
    have e : sinS J k i ^ 4
        = (2 * J) ^ 2 * Real.sin (k i) ^ 2 * (2 * J * Real.sin (k i)) ^ 2 := by
      simp only [sinS]
      ring
    rw [e]
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (hm i) hJ2.le) (sq_nonneg _)
  have h2 : 0 ≤ (2 * J) ^ 2 * m * μ ^ 2 := by positivity
  nlinarith only [hsum, h2]

/-- ★ **The lattice's departure from the Lorentz factor is at most the largest angle of the
momentum.** -/
theorem sqrt_latticeTerm_le_of_abs_le {J μ : ℝ} (hJ : J ≠ 0) (hμ : 0 < μ) (k : ι → ℝ) {κ : ℝ}
    (hκ0 : 0 ≤ κ) (hκ : ∀ i, |k i| ≤ κ) : √(latticeTerm J μ k) ≤ κ := by
  refine Real.sqrt_le_iff.2 ⟨hκ0, latticeTerm_le hJ hμ k (sq_nonneg κ) fun i => ?_⟩
  exact Real.sin_sq_le_sq.trans (sq_le_sq' (by linarith only [(abs_le.1 (hκ i)).1])
    (abs_le.1 (hκ i)).2)

/-- ★★ **A clock at any momentum, with its error as a fraction of the duration.** Rest energies
`0 < μ₀ < μ₁`, angles `k` of size at most `κ`. If the count is within `β (μ₁ − μ₀) t_a` of
`R t_a` in angle, then for events with `q − p = (t_a, t_a • clockVel)` the displacement is in the
future cone and the count times the rest tick is within
`(β + (μ₁ − μ₀)/μ₀ + κ) · (q − p).1` of its proper time. -/
theorem clock_reading_relative {J μ₀ μ₁ : ℝ} (hJ : J ≠ 0) (h0 : 0 < μ₀) (h01 : μ₀ < μ₁)
    (k : ι → ℝ) {N ta β κ : ℝ} (hta : 0 ≤ ta) (hκ0 : 0 ≤ κ) (hκ : ∀ i, |k i| ≤ κ)
    (h : |N * (2 * Real.pi) - (latticeED J μ₁ k - latticeED J μ₀ k) * ta|
      ≤ β * (μ₁ - μ₀) * ta)
    {p q : ℝ × EuclideanSpace ℝ ι} (hpq : q - p = (ta, ta • clockVel J μ₀ k)) :
    q - p ∈ futureCone
      ∧ |N * (2 * Real.pi / (μ₁ - μ₀)) - properTime (q - p)|
          ≤ (β + (μ₁ - μ₀) / μ₀ + κ) * (q - p).1 := by
  obtain ⟨hmem, hnear, -⟩ := clock_reading_interval hJ h0 h01 k hta h hpq
  refine ⟨hmem, hnear.trans ?_⟩
  have hd : 0 < μ₁ - μ₀ := by linarith only [h01]
  have h1 : (q - p).1 = ta := by rw [hpq]
  have h2 : (μ₁ - μ₀) / latticeED J μ₀ k ≤ (μ₁ - μ₀) / μ₀ :=
    div_le_div_of_nonneg_left hd.le h0 (le_dispE _ _)
  have h3 := sqrt_latticeTerm_le_of_abs_le hJ h0 k hκ0 hκ
  have h4 : β * (μ₁ - μ₀) * ta / (μ₁ - μ₀) = β * ta := by
    field_simp
  rw [clockErr, h4, h1]
  nlinarith only [mul_le_mul_of_nonneg_left h2 hta, mul_le_mul_of_nonneg_left h3 hta]

end Lattice

/-! ### The family's three readings -/

section Family

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- ★ **The family's three readings are within `11/(2560 k)` of the duration of their sides.**
The bounds `10 Q`, `11 Q`, `14 Q` of `torus_family_triangle_placed_clocks`, for the sides of
durations `2560 Q k`, `2560 Q k` and `5120 Q k`. -/
theorem family_readings_relative {Q k : ℕ} (hk : 1 ≤ k) {n : E} {p q s : ℝ × E}
    {r₁ r₂ r₃ : ℝ}
    (hpq : q - p = (2560 * (Q : ℝ) * k, (2560 * (Q : ℝ) * k) • ((3 / 5 : ℝ) • n)))
    (hqs : s - q = (2560 * (Q : ℝ) * k, (2560 * (Q : ℝ) * k) • (-((3 / 5 : ℝ) • n))))
    (b1 : |r₁ - properTime (q - p)| ≤ (10 : ℝ) * Q)
    (b2 : |r₂ - properTime (s - q)| ≤ (11 : ℝ) * Q)
    (b3 : |r₃ - properTime (s - p)| ≤ (14 : ℝ) * Q) :
    |r₁ - properTime (q - p)| ≤ 11 / (2560 * (k : ℝ)) * (q - p).1
      ∧ |r₂ - properTime (s - q)| ≤ 11 / (2560 * (k : ℝ)) * (s - q).1
      ∧ |r₃ - properTime (s - p)| ≤ 11 / (2560 * (k : ℝ)) * (s - p).1 := by
  have hk0 : (0 : ℝ) < k := by exact_mod_cast hk
  have hQ0 : (0 : ℝ) ≤ Q := Nat.cast_nonneg _
  have e1 : (q - p).1 = 2560 * (Q : ℝ) * k := by rw [hpq]
  have e2 : (s - q).1 = 2560 * (Q : ℝ) * k := by rw [hqs]
  have e3 : (s - p).1 = 5120 * (Q : ℝ) * k := by
    have : s - p = (s - q) + (q - p) := by abel
    rw [this, Prod.fst_add, e1, e2]
    ring
  have c1 : 11 / (2560 * (k : ℝ)) * (2560 * (Q : ℝ) * k) = 11 * Q := by
    field_simp
  have c2 : 11 / (2560 * (k : ℝ)) * (5120 * (Q : ℝ) * k) = 22 * Q := by
    field_simp
    ring
  rw [e1, e2, e3, c1, c2]
  exact ⟨b1.trans (by linarith only [hQ0]), b2, b3.trans (by linarith only [hQ0])⟩

/-! ### A history of several legs -/

omit [InnerProductSpace ℝ E] in
/-- ★★ **A history of `n` legs is a velocity on `n` weighted points.** With the durations `d i`
as the weights, the reading `∫ √(1 − ‖u‖²)` is `∑ d i √(1 − ‖v i‖²)`. -/
theorem varyingReading_legs {n : ℕ} (d : Fin n → ℝ≥0) (v : Fin n → E) :
    varyingReading (∑ i, d i • Measure.dirac i) v = ∑ i, (d i : ℝ) * √(1 - ‖v i‖ ^ 2) := by
  unfold varyingReading
  rw [integral_finsetSum_measure fun i _ => Integrable.of_finite]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [integral_smul_nnreal_measure, integral_dirac, NNReal.smul_def, smul_eq_mul]

/-- The same as the sum of the legs' proper times. -/
theorem varyingReading_legs_properTime {n : ℕ} (d : Fin n → ℝ≥0) (v : Fin n → E) :
    varyingReading (∑ i, d i • Measure.dirac i) v
      = ∑ i, properTime (((d i : ℝ), (d i : ℝ) • v i) : ℝ × E) := by
  rw [varyingReading_legs]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [mul_comm]
  exact (properTime_worldline (v i) (d i).2).symm

/-- ★★ **The relay's two readings against the integral.** For the velocity `(3/5) n` over
`2560 Q k` and then `−(3/5) n` over `2560 Q k`, readings within `10 Q` and `11 Q` of the proper
times of the two sides sum to within `21 Q` of `∫ √(1 − ‖u‖²)`. -/
theorem relay_reading_near_varyingReading {Q k : ℕ} {n : E} {p q s : ℝ × E} {r₁ r₂ : ℝ}
    (hpq : q - p = (2560 * (Q : ℝ) * k, (2560 * (Q : ℝ) * k) • ((3 / 5 : ℝ) • n)))
    (hqs : s - q = (2560 * (Q : ℝ) * k, (2560 * (Q : ℝ) * k) • (-((3 / 5 : ℝ) • n))))
    (b1 : |r₁ - properTime (q - p)| ≤ (10 : ℝ) * Q)
    (b2 : |r₂ - properTime (s - q)| ≤ (11 : ℝ) * Q) :
    |(r₁ + r₂) - varyingReading
        (∑ i : Fin 2, (![(2560 * Q * k : ℝ≥0), (2560 * Q * k : ℝ≥0)] i) • Measure.dirac i)
        ![(3 / 5 : ℝ) • n, -((3 / 5 : ℝ) • n)]| ≤ 21 * Q := by
  have hc : (((2560 * Q * k : ℝ≥0) : ℝ≥0) : ℝ) = 2560 * (Q : ℝ) * k := by push_cast; ring
  rw [varyingReading_legs_properTime, Fin.sum_univ_two]
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, hc]
  rw [← hpq, ← hqs]
  have a1 := abs_le.1 b1
  have a2 := abs_le.1 b2
  rw [abs_le]
  constructor <;> linarith only [a1.1, a1.2, a2.1, a2.2]

end Family

end CSD.RecordLayer
