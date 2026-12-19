/-
Copyright (c) 2026 Zayn Blore. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zayn Blore
-/
module

public import CsdLean4.RecordLayer.ClockReadingSeparation

/-!
# A clock at any momentum reads the interval of its own displacement; three events compared

**Category:** 7-SigmaLayer (the record layer; the geometry half of records→spacetime).
BACKLOG #446 (towards #298; the cone route, readings at other speeds and directions).

`RecordLayer/ClockReadingSeparation.lean` reads one clock at the speed `3/5` along one axis. The
count of `torus_moving_clock_reading` (UD-328) is stated for a device at any momentum `k` of the
`d`-dimensional lattice: `|2π N − R t_a| ≤ B` with `R` the splitting of its two levels at `k`.
This file turns that bound, at any `k`, into a reading of the interval between two events, and
says what three such readings give.

The velocity of the clock in units of the lattice's speed is
`clockVel J μ₀ k = groupVelD J μ₀ k / (2J)`, a vector of `EuclideanSpace ℝ ι`. Over the flow time
`t_a` the displacement is `(t_a, t_a • clockVel)`.

## What is proved

* `abs_sqrt_sub_sqrt_le` — `|√a − √b| ≤ √|a − b|`;
* `clockVel`, `norm_clockVel_sq`, `latticeTerm`, `latticeTerm_nonneg`, `sq_div_latticeED_eq`
  (`(μ/E)² = 1 − ‖clockVel‖² − latticeTerm`, UD-238's identity in these terms),
  ★ `norm_clockVel_le_one` (**the clock's velocity is at most the lattice's speed, at every
  momentum**), ★★ `abs_div_latticeED_sub_sqrt_le` (`μ/E` is within `√latticeTerm` of
  `√(1 − ‖clockVel‖²)`);
* `clockErr`, ★★★ `clock_reading_interval` — **for any momentum and any direction: a count within
  `B` of `R t_a` in angle, times the rest tick, is within
  `B/(μ₁ − μ₀) + t_a ((μ₁ − μ₀)/E⁰ + √latticeTerm)` of the proper time of the clock's own
  displacement, which lies in the future cone**; with the bound on its square;
* ★★ `abs_reading_deficit_sub_le` — **three readings within `δ₁`, `δ₂`, `δ₃` of the proper times of
  the three sides of a triangle of events give the triangle's deficit within `δ₁ + δ₂ + δ₃`**;
  `three_readings_add_le` — so they obey the reverse triangle inequality within that sum;
* ★★★ `twin_readings_gap` — **out at velocity `u` for a time `T` and back at `−u`: the reading of
  the clock that stays exceeds the sum of the two moving readings by at least
  `2T (1 − √(1 − ‖u‖²))` less the three errors.**

## Exact scope

* **`clock_reading_interval` carries the count's bound as a hypothesis.** It is the conclusion of
  `torus_moving_clock_reading`, whose own hypotheses (the gate's geometry, the tails, the bands)
  are met in this library only at the momentum of UD-329 and its family. No run at a second
  velocity is exhibited here.
* **The displacement is the nominal one**: `t_a` times the group velocity of the lower level. The
  two levels' velocities differ (`abs_groupVelD_levels_sub_le`), the events are not read from
  records, and the reading is of `t_a`.
* **The error does not vanish with the count's error**: `t_a √latticeTerm` is the lattice's
  departure from the Lorentz factor and `t_a (μ₁ − μ₀)/E⁰` is the finite level splitting. Neither
  is bounded here by a lattice spacing.
* **The three readings are hypotheses.** `abs_reading_deficit_sub_le` and `twin_readings_gap`
  are kinematics of three numbers near three proper times; no three clocks of one run sharing
  three events are exhibited, and no clock moving at `−u` is.

No new assumption.

References: `specs/BACKLOG.md` #446, #444, #296, #298; `specs/unified-record-spacetime-plan.md`
(UD-238, UD-328, UD-329); `CV/DiracClockDilationD.lean` (`sq_div_latticeED`,
`levelClockRateD_dilation`); `RecordLayer/UnifiedTorusMovingClock.lean`
(`torus_moving_clock_reading`); `RecordLayer/UnifiedTorusMovingGate.lean`
(`count_mul_rest_tick_sub_le`); `RecordLayer/ClockReadingSeparation.lean`
(`abs_sq_sub_minkowskiSqD_le_of_near`); `RecordLayer/ApproximateSeparation.lean`
(`reading_add_le`); `specs/future-work.md`.
-/

@[expose] public section

noncomputable section

open CSD.CV

namespace CSD.RecordLayer

/-- `|√a − √b| ≤ √|a − b|` for nonnegative `a`, `b`. -/
theorem abs_sqrt_sub_sqrt_le {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) :
    |Real.sqrt a - Real.sqrt b| ≤ Real.sqrt |a - b| := by
  have key : ∀ {x y : ℝ}, 0 ≤ y → y ≤ x → Real.sqrt x - Real.sqrt y ≤ Real.sqrt (x - y) := by
    intro x y hy hyx
    have h1 : Real.sqrt x ≤ Real.sqrt y + Real.sqrt (x - y) := by
      rw [Real.sqrt_le_iff]
      refine ⟨by positivity, ?_⟩
      nlinarith [Real.sq_sqrt hy, Real.sq_sqrt (sub_nonneg.2 hyx),
        mul_nonneg (Real.sqrt_nonneg y) (Real.sqrt_nonneg (x - y))]
    linarith
  rcases le_total b a with h | h
  · rw [abs_of_nonneg (sub_nonneg.2 (Real.sqrt_le_sqrt h)), abs_of_nonneg (sub_nonneg.2 h)]
    exact key hb h
  · rw [abs_sub_comm (Real.sqrt a), abs_sub_comm a,
      abs_of_nonneg (sub_nonneg.2 (Real.sqrt_le_sqrt h)), abs_of_nonneg (sub_nonneg.2 h)]
    exact key ha h

section Lattice

variable {ι : Type*} [Fintype ι]

/-- The clock's velocity in units of the lattice's speed `2J`. -/
def clockVel (J μ : ℝ) (k : ι → ℝ) : EuclideanSpace ℝ ι :=
  WithLp.toLp 2 fun i => groupVelD J μ k i / (2 * J)

theorem norm_clockVel_sq (J μ : ℝ) (k : ι → ℝ) :
    ‖clockVel J μ k‖ ^ 2 = (∑ i, groupVelD J μ k i ^ 2) / (2 * J) ^ 2 := by
  rw [EuclideanSpace.norm_eq, Real.sq_sqrt (Finset.sum_nonneg fun i _ => sq_nonneg _),
    Finset.sum_div]
  refine Finset.sum_congr rfl fun i _ => ?_
  simp only [clockVel, Real.norm_eq_abs, sq_abs, div_pow]

/-- The lattice's departure from the Lorentz factor: `(Σ s_i⁴)/((2J)² E²)`. -/
def latticeTerm (J μ : ℝ) (k : ι → ℝ) : ℝ :=
  (∑ i, sinS J k i ^ 4) / ((2 * J) ^ 2 * latticeED J μ k ^ 2)

theorem latticeTerm_nonneg (J μ : ℝ) (k : ι → ℝ) : 0 ≤ latticeTerm J μ k :=
  div_nonneg (Finset.sum_nonneg fun i _ => by positivity) (by positivity)

theorem sq_div_latticeED_eq {J μ : ℝ} (hJ : J ≠ 0) (hμ : 0 < μ) (k : ι → ℝ) :
    (μ / latticeED J μ k) ^ 2 = 1 - ‖clockVel J μ k‖ ^ 2 - latticeTerm J μ k := by
  rw [norm_clockVel_sq, latticeTerm]
  exact sq_div_latticeED hJ μ (dispE_pos hμ _)

/-- ★ **The clock's velocity is at most the lattice's speed.** -/
theorem norm_clockVel_le_one {J μ : ℝ} (hJ : J ≠ 0) (hμ : 0 < μ) (k : ι → ℝ) :
    ‖clockVel J μ k‖ ≤ 1 := by
  have h1 := sq_div_latticeED_eq hJ hμ k
  have h2 := latticeTerm_nonneg J μ k
  have h3 := sq_nonneg (μ / latticeED J μ k)
  refine le_of_not_gt fun h => ?_
  nlinarith [norm_nonneg (clockVel J μ k)]

/-- ★★ **`μ/E` is within `√latticeTerm` of the Lorentz factor's inverse.** -/
theorem abs_div_latticeED_sub_sqrt_le {J μ : ℝ} (hJ : J ≠ 0) (hμ : 0 < μ) (k : ι → ℝ) :
    |μ / latticeED J μ k - Real.sqrt (1 - ‖clockVel J μ k‖ ^ 2)|
      ≤ Real.sqrt (latticeTerm J μ k) := by
  have hE : 0 < latticeED J μ k := dispE_pos hμ _
  have h1 := sq_div_latticeED_eq hJ hμ k
  have h2 := latticeTerm_nonneg J μ k
  have hm : μ / latticeED J μ k = Real.sqrt ((μ / latticeED J μ k) ^ 2) :=
    (Real.sqrt_sq (div_nonneg hμ.le hE.le)).symm
  have h3 := abs_sqrt_sub_sqrt_le (a := (μ / latticeED J μ k) ^ 2)
    (b := 1 - ‖clockVel J μ k‖ ^ 2) (sq_nonneg _) (by linarith [sq_nonneg (μ / latticeED J μ k)])
  rw [← hm, show (μ / latticeED J μ k) ^ 2 - (1 - ‖clockVel J μ k‖ ^ 2)
    = -latticeTerm J μ k by linarith, abs_neg, abs_of_nonneg h2] at h3
  exact h3

/-- The error of a clock's reading against the proper time of its displacement: the count's
error over the rest splitting, and the flow time times the residue of the level splitting and the
lattice's departure from the Lorentz factor. -/
def clockErr (J μ₀ μ₁ : ℝ) (k : ι → ℝ) (ta B : ℝ) : ℝ :=
  B / (μ₁ - μ₀) + ta * ((μ₁ - μ₀) / latticeED J μ₀ k + Real.sqrt (latticeTerm J μ₀ k))

/-- ★★★ **A clock at any momentum reads the interval of its own displacement.** Rest energies
`0 < μ₀ < μ₁`, any angles `k`. If the count `N` is within `B` of `R t_a` in angle, `R` the
splitting of the levels at `k` (the conclusion of `torus_moving_clock_reading`), then for events
`p`, `q` with `q − p = (t_a, t_a • clockVel)` the displacement is in the future cone, the count
times the rest tick `2π/(μ₁ − μ₀)` is within `clockErr` of its proper time, and the square of
that reading is within `clockErr (2 · proper time + clockErr)` of the Minkowski interval. -/
theorem clock_reading_interval {J μ₀ μ₁ : ℝ} (hJ : J ≠ 0) (h0 : 0 < μ₀) (h01 : μ₀ < μ₁)
    (k : ι → ℝ) {N ta B : ℝ} (hta : 0 ≤ ta)
    (h : |N * (2 * Real.pi) - (latticeED J μ₁ k - latticeED J μ₀ k) * ta| ≤ B)
    {p q : ℝ × EuclideanSpace ℝ ι} (hpq : q - p = (ta, ta • clockVel J μ₀ k)) :
    q - p ∈ futureCone
      ∧ |N * (2 * Real.pi / (μ₁ - μ₀)) - properTime (q - p)| ≤ clockErr J μ₀ μ₁ k ta B
      ∧ |(N * (2 * Real.pi / (μ₁ - μ₀))) ^ 2 - minkowskiSqD (q - p)|
          ≤ clockErr J μ₀ μ₁ k ta B * (2 * properTime (q - p) + clockErr J μ₀ μ₁ k ta B) := by
  have hd : 0 < μ₁ - μ₀ := by linarith
  have hmem : q - p ∈ futureCone := by
    rw [hpq]
    exact worldline_mem_futureCone (norm_clockVel_le_one hJ h0 k) hta
  have h1 := count_mul_rest_tick_sub_le
    (lam := (latticeED J μ₁ k - latticeED J μ₀ k) / (μ₁ - μ₀)) hd
    (div_mul_cancel₀ _ hd.ne').symm h
  have a1 := abs_le.1 h1
  have a2 := abs_le.1 (levelClockRateD_dilation h0 h01 J k)
  have a3 := abs_le.1 (abs_div_latticeED_sub_sqrt_le hJ h0 k)
  have hpt : properTime (q - p) = Real.sqrt (1 - ‖clockVel J μ₀ k‖ ^ 2) * ta := by
    rw [hpq, properTime_worldline _ hta]
  have hnear : |N * (2 * Real.pi / (μ₁ - μ₀)) - properTime (q - p)|
      ≤ clockErr J μ₀ μ₁ k ta B := by
    have b1 := mul_le_mul_of_nonneg_left a2.1 hta
    have b2 := mul_le_mul_of_nonneg_left a2.2 hta
    have b3 := mul_le_mul_of_nonneg_left a3.1 hta
    have b4 := mul_le_mul_of_nonneg_left a3.2 hta
    rw [hpt, clockErr, abs_le]
    constructor <;> nlinarith
  exact ⟨hmem, hnear, abs_sq_sub_minkowskiSqD_le_of_near hmem hnear⟩

end Lattice

section Three

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- ★★ **Three readings give the triangle's deficit within the sum of their errors.** -/
theorem abs_reading_deficit_sub_le {p q s : ℝ × E} {r₁ r₂ r₃ δ₁ δ₂ δ₃ : ℝ}
    (h1 : |r₁ - properTime (q - p)| ≤ δ₁) (h2 : |r₂ - properTime (s - q)| ≤ δ₂)
    (h3 : |r₃ - properTime (s - p)| ≤ δ₃) :
    |(r₃ - r₁ - r₂) - (properTime (s - p) - properTime (q - p) - properTime (s - q))|
      ≤ δ₁ + δ₂ + δ₃ := by
  have a1 := abs_le.1 h1
  have a2 := abs_le.1 h2
  have a3 := abs_le.1 h3
  rw [abs_le]
  constructor <;> linarith

/-- Three readings obey the reverse triangle inequality within the sum of their errors. -/
theorem three_readings_add_le {p q s : ℝ × E} (hpq : q - p ∈ futureCone)
    (hqs : s - q ∈ futureCone) {r₁ r₂ r₃ δ₁ δ₂ δ₃ : ℝ}
    (h1 : |r₁ - properTime (q - p)| ≤ δ₁) (h2 : |r₂ - properTime (s - q)| ≤ δ₂)
    (h3 : |r₃ - properTime (s - p)| ≤ δ₃) : r₁ + r₂ ≤ r₃ + (δ₁ + δ₂ + δ₃) := by
  have h4 := isHyperbolicNorm_properTime.add_le hpq hqs
  rw [sub_add_sub_cancel'] at h4
  have a := abs_le.1 (abs_reading_deficit_sub_le h1 h2 h3)
  linarith

/-- ★★★ **The clock that stays reads more, by a stated amount.** Out at velocity `u` for a time
`T` and back at `−u`, `‖u‖ ≤ 1`: three readings within `δ₁`, `δ₂`, `δ₃` of the three proper times
satisfy `r₃ − r₁ − r₂ ≥ 2T (1 − √(1 − ‖u‖²)) − (δ₁ + δ₂ + δ₃)`. -/
theorem twin_readings_gap {u : E} {T : ℝ} (hT : 0 ≤ T) {p q s : ℝ × E}
    (hpq : q - p = (T, T • u)) (hqs : s - q = (T, T • (-u))) {r₁ r₂ r₃ δ₁ δ₂ δ₃ : ℝ}
    (h1 : |r₁ - properTime (q - p)| ≤ δ₁) (h2 : |r₂ - properTime (s - q)| ≤ δ₂)
    (h3 : |r₃ - properTime (s - p)| ≤ δ₃) :
    2 * T * (1 - Real.sqrt (1 - ‖u‖ ^ 2)) - (δ₁ + δ₂ + δ₃) ≤ r₃ - r₁ - r₂ := by
  have hps : s - p = (2 * T, (2 * T) • (0 : E)) := by
    rw [← sub_add_sub_cancel s q p, hqs, hpq]
    refine Prod.ext ?_ ?_
    · simp only [Prod.mk_add_mk]
      ring
    · simp
  have e1 : properTime (q - p) = Real.sqrt (1 - ‖u‖ ^ 2) * T := by
    rw [hpq, properTime_worldline _ hT]
  have e2 : properTime (s - q) = Real.sqrt (1 - ‖u‖ ^ 2) * T := by
    rw [hqs, properTime_worldline _ hT, norm_neg]
  have e3 : properTime (s - p) = 2 * T := by
    rw [hps, properTime_worldline _ (by positivity), norm_zero]
    norm_num
  have a := abs_le.1 (abs_reading_deficit_sub_le h1 h2 h3)
  rw [e1, e2, e3] at a
  linarith

end Three

end CSD.RecordLayer
