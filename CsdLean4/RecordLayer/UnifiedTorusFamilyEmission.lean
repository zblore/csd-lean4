/-
Copyright (c) 2026 Zayn Blore. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zayn Blore
-/
module

public import CsdLean4.RecordLayer.UnifiedTorusFamilyEther

/-!
# The emission world: caught by the resting group's fifth clock

**Category:** 7-SigmaLayer (the record layer). BACKLOG #444, thirty-eighth brick: the second
alternative kinematics of obligation UO-18's dispersion comparison, as a kinematic skeleton.
No new assumption.

The **emission world**: time is absolute, clocks are not slowed and places are not
contracted, and a messenger travels at speed `1` relative to its source. The source of the
first event moves with the moving group (at `3/5` along the first axis), as the event is at
the moving group's origin. So in the moving group's frame every messenger travels at `1`: the
moving group reads exactly its distances, and its five-clock check passes (UD-348's ether test
does not see this world). In the lattice's frame a messenger aimed at a resting clock at `q`
arrives at the time `s` with `‖q − (3/5) s n̂‖ = s`.

The resting group reads the first event at `15360 Q`, `30720 Q`, `30720 Q`, `s_D` and
`12800 Q`, with `18985.9 Q ≤ s_D ≤ 18986.1 Q`. Each four of the five clocks are consistent with
a point; the five are not. The certificate: four differences of squared distances are linear
in the place, and with the errors of the readings they fix the distance to the first clock
within `11.57` and `12.53` (in units of `1024 Q`); the fifth relation, that distance squared,
then misses by more than `11`.

* `IsEmissionArrival`, `emissionArrival_sq`, `emission_rest_zero`, `emission_rest_one`,
  `emission_rest_two`, `emission_rest_four`, `emission_rest_three` — the resting group's
  arrival times in the emission world;
* `emission_core` — the certificate, on the real numbers;
* `scaled_sq` — a squared distance in units of `1024 Q`;
* ★★ `rest_emission_no_chart` — **readings within `e ≤ 25 Q` of the emission world's admit no
  point of the resting group's chart of the first event**;
* `moving_emission_fits` — **the moving group's emission readings fit the event exactly**;
* ★★ `family_rest_emission_no_chart` — **along the family (`k ≥ 3`), readings within the
  family's `52 Q` of the emission world's admit no resting chart point, in the unit `Q k`**.

## Exact scope

* **Kinematics, not a carrier**, as UD-348: the emission world is stated, not generated.
* **Caught by the fifth clock only.** Each four of the resting group's five clocks fit the
  emission readings exactly (checked numerically, not in Lean); only the redundancy of all five
  rejects them. The moving group cannot reject them at the first event.
* **The first event only.** The resting group's chart of the second event in the emission world
  is not examined.
* **The source moves with the moving group.** A messenger source at rest in the lattice is the
  ether world of UD-348 for the moving group.
* **UO-18 is not met**: these are two kinematic alternatives of one of its three comparisons.

References: `specs/future-work.md` (records to spacetime); `specs/BACKLOG.md` #444;
`specs/unified-record-spacetime-plan.md` (UO-18, UO-31, UD-342, UD-348);
`RecordLayer/UnifiedTorusFamilyEther.lean` (`fits_event_of_near`, `norm_movPlaces`);
`RecordLayer/ReceptionChartFive.lean` (`norm_sub_sq_three`, `fivePlace`).
-/

@[expose] public section

noncomputable section

open CSD.CV CSD.LF4 Projectivization Matrix.UnitaryGroup MeasureTheory NormedSpace Set Filter
open scoped Manifold ContDiff Matrix Matrix.Norms.L2Operator LinearAlgebra.Projectivization
open scoped Topology Kronecker RealInnerProductSpace

namespace CSD.RecordLayer

/-! ### The emission world's readings -/

/-- **The emission world's arrival time** `s` at a resting clock at `q` (relative to the
event's place): the source moves at `v` along the first axis, the messenger at speed `1`
relative to it, so it is at `q` at time `s` when `‖q − v s n̂‖ = s`; the clock reads `s`. -/
def IsEmissionArrival (v : ℝ) (q : EuclideanSpace ℝ (Fin 3)) (s : ℝ) : Prop :=
  0 ≤ s ∧ ‖q - (v * s) • fiveDir‖ = s

theorem emissionArrival_sq {v Q a b c s : ℝ} (h : IsEmissionArrival v (fivePlace Q a b c) s) :
    (1024 * Q * a - v * s) ^ 2 + (1024 * Q * b) ^ 2 + (1024 * Q * c) ^ 2 = s ^ 2 := by
  obtain ⟨-, hn⟩ := h
  have h2 := norm_sub_sq_three (fivePlace Q a b c) ((v * s) • fiveDir)
  rw [hn] at h2
  simp [fivePlace_zero, fivePlace_one, fivePlace_two, fiveDir] at h2
  linarith

theorem emission_rest_zero {Q s : ℝ} (hQ : 0 < Q)
    (h : IsEmissionArrival (3 / 5) (restPlacesFirst Q 0) s) : s = 15360 * Q := by
  have hs := h.1
  simp only [restPlacesFirst, Matrix.cons_val_zero] at h
  have h2 := emissionArrival_sq h
  have h3 : (s - 15360 * Q) * (s + 61440 * Q) = 0 := by linear_combination (-25 / 16) * h2
  rcases mul_eq_zero.1 h3 with h4 | h4
  · linarith
  · nlinarith

theorem emission_rest_one {Q s : ℝ} (hQ : 0 < Q)
    (h : IsEmissionArrival (3 / 5) (restPlacesFirst Q 1) s) : s = 30720 * Q := by
  have hs := h.1
  simp only [restPlacesFirst, Matrix.cons_val_one] at h
  have h2 := emissionArrival_sq h
  have h3 : (s - 30720 * Q) * (s + 30720 * Q) = 0 := by linear_combination (-25 / 16) * h2
  rcases mul_eq_zero.1 h3 with h4 | h4
  · linarith
  · nlinarith

theorem emission_rest_two {Q s : ℝ} (hQ : 0 < Q)
    (h : IsEmissionArrival (3 / 5) (restPlacesFirst Q 2) s) : s = 30720 * Q := by
  have hs := h.1
  simp only [restPlacesFirst, Matrix.cons_val_two, Matrix.tail_cons, Matrix.head_cons] at h
  have h2 := emissionArrival_sq h
  have h3 : (s - 30720 * Q) * (s + 30720 * Q) = 0 := by linear_combination (-25 / 16) * h2
  rcases mul_eq_zero.1 h3 with h4 | h4
  · linarith
  · nlinarith

theorem emission_rest_four {Q s : ℝ} (hQ : 0 < Q)
    (h : IsEmissionArrival (3 / 5) (restPlacesFirst Q 4) s) : s = 12800 * Q := by
  have hs := h.1
  simp only [restPlacesFirst, Matrix.cons_val_four, Matrix.tail_cons, Matrix.head_cons] at h
  have h2 := emissionArrival_sq h
  have h3 : (s - 12800 * Q) * (s + 51200 * Q) = 0 := by linear_combination (-25 / 16) * h2
  rcases mul_eq_zero.1 h3 with h4 | h4
  · linarith
  · nlinarith

theorem emission_rest_three {Q s : ℝ} (hQ : 0 < Q)
    (h : IsEmissionArrival (3 / 5) (restPlacesFirst Q 3) s) :
    189859 / 10 * Q ≤ s ∧ s ≤ 189861 / 10 * Q := by
  have hs := h.1
  simp only [restPlacesFirst, Matrix.cons_val_three, Matrix.tail_cons, Matrix.head_cons] at h
  have h2 := emissionArrival_sq h
  constructor
  · by_contra hlt
    replace hlt := not_le.1 hlt
    linarith [mul_pos (show 0 < 189859 / 10 * Q - s by linarith)
      (show 0 < 189859 / 10 * Q + s by linarith),
      mul_pos hQ (show 0 < 189859 / 10 * Q - s by linarith),
      mul_pos hQ hQ]
  · by_contra hlt
    replace hlt := not_le.1 hlt
    linarith [mul_pos (show 0 < s - 189861 / 10 * Q by linarith)
      (show 0 < s + 189861 / 10 * Q by linarith),
      mul_pos hQ (show 0 < s - 189861 / 10 * Q by linarith),
      mul_pos hQ hQ]

/-! ### The certificate -/

set_option maxHeartbeats 1600000 in
/-- **The five-clock certificate** for the resting group's first event in the emission world,
in units of `1024 Q`: squared distances `ρ i²` from a point `(a, b, c)` to the five clocks, with
the differences `ρ i − ρ 0` within `1/10` of the emission world's, are impossible. -/
theorem emission_core {a b c ρ₀ ρ₁ ρ₂ ρ₃ ρ₄ : ℝ} (h₀ : 0 ≤ ρ₀)
    (q₀ : ρ₀ ^ 2 = (a - 24) ^ 2 + (b - 0) ^ 2 + (c - 0) ^ 2)
    (q₁ : ρ₁ ^ 2 = (a - 0) ^ 2 + (b - 24) ^ 2 + (c - 0) ^ 2)
    (q₂ : ρ₂ ^ 2 = (a - 0) ^ 2 + (b - 0) ^ 2 + (c - 24) ^ 2)
    (q₃ : ρ₃ ^ 2 = (a - 16) ^ 2 + (b - 16) ^ 2 + (c - 8) ^ 2)
    (q₄ : ρ₄ ^ 2 = (a - 20) ^ 2 + (b - 0) ^ 2 + (c - 0) ^ 2)
    (d₁ : 149 / 10 ≤ ρ₁ - ρ₀ ∧ ρ₁ - ρ₀ ≤ 151 / 10)
    (d₂ : 149 / 10 ≤ ρ₂ - ρ₀ ∧ ρ₂ - ρ₀ ≤ 151 / 10)
    (d₃ : 3441 / 1000 ≤ ρ₃ - ρ₀ ∧ ρ₃ - ρ₀ ≤ 36411 / 10000)
    (d₄ : -13 / 5 ≤ ρ₄ - ρ₀ ∧ ρ₄ - ρ₀ ≤ -12 / 5) : False := by
  obtain ⟨dB, rfl⟩ : ∃ d, ρ₁ = ρ₀ + d := ⟨ρ₁ - ρ₀, by ring⟩
  obtain ⟨dC, rfl⟩ : ∃ d, ρ₂ = ρ₀ + d := ⟨ρ₂ - ρ₀, by ring⟩
  obtain ⟨dD, rfl⟩ : ∃ d, ρ₃ = ρ₀ + d := ⟨ρ₃ - ρ₀, by ring⟩
  obtain ⟨dE, rfl⟩ : ∃ d, ρ₄ = ρ₀ + d := ⟨ρ₄ - ρ₀, by ring⟩
  simp only [add_sub_cancel_left] at d₁ d₂ d₃ d₄
  obtain ⟨b₁, b₂⟩ := d₁
  obtain ⟨c₁, c₂⟩ := d₂
  obtain ⟨e₁, e₂⟩ := d₃
  obtain ⟨f₁, f₂⟩ := d₄
  have eE : 8 * a - 176 = 2 * ρ₀ * dE + dE ^ 2 := by linear_combination q₀ - q₄
  have eB : 48 * (a - b) = 2 * ρ₀ * dB + dB ^ 2 := by linear_combination q₀ - q₁
  have eC : 48 * (a - c) = 2 * ρ₀ * dC + dC ^ 2 := by linear_combination q₀ - q₂
  have eD : 16 * a - 32 * b - 16 * c = 2 * ρ₀ * dD + dD ^ 2 := by linear_combination q₀ - q₃
  have hK : (4 / 3 * dB + 2 / 3 * dC - 2 * dD - 8 * dE) * ρ₀
      = dD ^ 2 + 704 + 4 * dE ^ 2 - 2 / 3 * dB ^ 2 - 1 / 3 * dC ^ 2 := by
    linear_combination eD - 2 / 3 * eB - 1 / 3 * eC + 4 * eE
  clear q₁ q₂ q₃ q₄
  have sB₁ : (149 / 10 : ℝ) ^ 2 ≤ dB ^ 2 := by
    linarith [mul_nonneg (show 0 ≤ dB - 149 / 10 by linarith) (show 0 ≤ dB + 149 / 10 by linarith)]
  have sB₂ : dB ^ 2 ≤ (151 / 10 : ℝ) ^ 2 := by
    linarith [mul_nonneg (show 0 ≤ 151 / 10 - dB by linarith) (show 0 ≤ 151 / 10 + dB by linarith)]
  have sC₁ : (149 / 10 : ℝ) ^ 2 ≤ dC ^ 2 := by
    linarith [mul_nonneg (show 0 ≤ dC - 149 / 10 by linarith) (show 0 ≤ dC + 149 / 10 by linarith)]
  have sC₂ : dC ^ 2 ≤ (151 / 10 : ℝ) ^ 2 := by
    linarith [mul_nonneg (show 0 ≤ 151 / 10 - dC by linarith) (show 0 ≤ 151 / 10 + dC by linarith)]
  have sD₁ : (3441 / 1000 : ℝ) ^ 2 ≤ dD ^ 2 := by
    linarith [mul_nonneg (show 0 ≤ dD - 3441 / 1000 by linarith)
      (show 0 ≤ dD + 3441 / 1000 by linarith)]
  have sD₂ : dD ^ 2 ≤ (36411 / 10000 : ℝ) ^ 2 := by
    linarith [mul_nonneg (show 0 ≤ 36411 / 10000 - dD by linarith)
      (show 0 ≤ 36411 / 10000 + dD by linarith)]
  have sE₁ : (12 / 5 : ℝ) ^ 2 ≤ dE ^ 2 := by
    linarith [mul_nonneg (show 0 ≤ -dE - 12 / 5 by linarith) (show 0 ≤ -dE + 12 / 5 by linarith)]
  have sE₂ : dE ^ 2 ≤ (13 / 5 : ℝ) ^ 2 := by
    linarith [mul_nonneg (show 0 ≤ 13 / 5 + dE by linarith) (show 0 ≤ 13 / 5 - dE by linarith)]
  have hKlo : 417 / 10 ≤ 4 / 3 * dB + 2 / 3 * dC - 2 * dD - 8 * dE := by linarith
  have hKhi : 4 / 3 * dB + 2 / 3 * dC - 2 * dD - 8 * dE ≤ 4412 / 100 := by linarith
  have hRhi : ρ₀ ≤ 1253 / 100 := by linarith [mul_le_mul_of_nonneg_right hKlo h₀]
  have hRlo : 1157 / 100 ≤ ρ₀ := by linarith [mul_le_mul_of_nonneg_right hKhi h₀]
  have pE₁ : 1253 / 100 * (-13 / 5) ≤ ρ₀ * dE := by
    linarith [mul_nonneg h₀ (show 0 ≤ dE + 13 / 5 by linarith)]
  have pE₂ : ρ₀ * dE ≤ 1157 / 100 * (-12 / 5) := by
    linarith [mul_nonneg h₀ (show 0 ≤ -12 / 5 - dE by linarith)]
  have pB₁ : 1157 / 100 * (149 / 10) ≤ ρ₀ * dB := by
    linarith [mul_nonneg h₀ (show 0 ≤ dB - 149 / 10 by linarith)]
  have pB₂ : ρ₀ * dB ≤ 1253 / 100 * (151 / 10) := by
    linarith [mul_nonneg h₀ (show 0 ≤ 151 / 10 - dB by linarith)]
  have pC₁ : 1157 / 100 * (149 / 10) ≤ ρ₀ * dC := by
    linarith [mul_nonneg h₀ (show 0 ≤ dC - 149 / 10 by linarith)]
  have pC₂ : ρ₀ * dC ≤ 1253 / 100 * (151 / 10) := by
    linarith [mul_nonneg h₀ (show 0 ≤ 151 / 10 - dC by linarith)]
  have ha₁ : 1457 / 100 ≤ a := by linarith
  have ha₂ : a ≤ 1591 / 100 := by linarith
  have hb₁ : 193 / 100 ≤ b := by linarith
  have hb₂ : b ≤ 411 / 100 := by linarith
  have hc₁ : 193 / 100 ≤ c := by linarith
  have hc₂ : c ≤ 411 / 100 := by linarith
  have hA : (a - 24) ^ 2 ≤ (943 / 100 : ℝ) ^ 2 := by
    linarith [mul_nonneg (show 0 ≤ a - 1457 / 100 by linarith)
      (show 0 ≤ 3343 / 100 - a by linarith)]
  have hB : (b - 0) ^ 2 ≤ (411 / 100 : ℝ) ^ 2 := by
    linarith [mul_nonneg (show 0 ≤ 411 / 100 - b by linarith) (show 0 ≤ 411 / 100 + b by linarith)]
  have hC : (c - 0) ^ 2 ≤ (411 / 100 : ℝ) ^ 2 := by
    linarith [mul_nonneg (show 0 ≤ 411 / 100 - c by linarith) (show 0 ≤ 411 / 100 + c by linarith)]
  have hR2 : (1157 / 100 : ℝ) ^ 2 ≤ ρ₀ ^ 2 := by
    linarith [mul_nonneg (show 0 ≤ ρ₀ - 1157 / 100 by linarith)
      (show 0 ≤ ρ₀ + 1157 / 100 by linarith)]
  linarith

/-- A squared distance in units of `L`. -/
theorem scaled_sq {L r x₀ x₁ x₂ p₀ p₁ p₂ : ℝ} (hL : L ≠ 0)
    (h : r ^ 2 = (x₀ - L * p₀) ^ 2 + (x₁ - L * p₁) ^ 2 + (x₂ - L * p₂) ^ 2) :
    (r / L) ^ 2 = (x₀ / L - p₀) ^ 2 + (x₁ / L - p₁) ^ 2 + (x₂ / L - p₂) ^ 2 := by
  rw [show x₀ / L - p₀ = (x₀ - L * p₀) / L by rw [sub_div, mul_div_cancel_left₀ _ hL],
    show x₁ / L - p₁ = (x₁ - L * p₁) / L by rw [sub_div, mul_div_cancel_left₀ _ hL],
    show x₂ / L - p₂ = (x₂ - L * p₂) / L by rw [sub_div, mul_div_cancel_left₀ _ hL],
    div_pow, div_pow, div_pow, div_pow, ← add_div, ← add_div, h]

/-- Bounds on a difference in units of `1024 Q`. -/
theorem div_unit_bounds {x Q lo hi : ℝ} (hQ : 0 < Q) (h₁ : 1024 * Q * lo ≤ x)
    (h₂ : x ≤ 1024 * Q * hi) : lo ≤ x / (1024 * Q) ∧ x / (1024 * Q) ≤ hi :=
  ⟨(le_div_iff₀ (by positivity)).2 (by linarith), (div_le_iff₀ (by positivity)).2 (by linarith)⟩

/-! ### The resting group rejects the emission world -/

/-- ★★ **The emission world admits no resting chart.** Readings of the resting group's five
clocks within `e ≤ 25 Q` of the emission world's arrival times at the first event admit no
point `(T, y)` that fits them within `e`. -/
theorem rest_emission_no_chart {Q e : ℝ} (hQ : 0 < Q) (he : e ≤ 25 * Q) {σ s : Fin 5 → ℝ}
    (hs : ∀ i, IsEmissionArrival (3 / 5) (restPlacesFirst Q i) (s i))
    (hσ : ∀ i, |σ i - s i| ≤ e) (T : ℝ) (y : EuclideanSpace ℝ (Fin 3)) :
    ¬ FitsFive (restPlacesFirst Q) σ e T y := by
  intro hf
  have hL : (1024 * Q : ℝ) ≠ 0 := by positivity
  have s₀ := emission_rest_zero hQ (hs 0)
  have s₁ := emission_rest_one hQ (hs 1)
  have s₂ := emission_rest_two hQ (hs 2)
  have s₃ := emission_rest_three hQ (hs 3)
  have s₄ := emission_rest_four hQ (hs 4)
  have w : ∀ i, |‖y - restPlacesFirst Q i‖ - (s i - T)| ≤ 2 * e := fun i => by
    have h1 := abs_le.1 (hf i)
    have h2 := abs_le.1 (hσ i)
    rw [abs_le]
    constructor <;> linarith [h1.1, h1.2, h2.1, h2.2]
  have w₀ := abs_le.1 (w 0)
  have w₁ := abs_le.1 (w 1)
  have w₂ := abs_le.1 (w 2)
  have w₃ := abs_le.1 (w 3)
  have w₄ := abs_le.1 (w 4)
  have n₀ := norm_sub_sq_three y (restPlacesFirst Q 0)
  have n₁ := norm_sub_sq_three y (restPlacesFirst Q 1)
  have n₂ := norm_sub_sq_three y (restPlacesFirst Q 2)
  have n₃ := norm_sub_sq_three y (restPlacesFirst Q 3)
  have n₄ := norm_sub_sq_three y (restPlacesFirst Q 4)
  simp only [restPlacesFirst, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
    Matrix.cons_val_three, Matrix.cons_val_four, Matrix.tail_cons, Matrix.head_cons,
    fivePlace_zero, fivePlace_one, fivePlace_two] at n₀ n₁ n₂ n₃ n₄ w₀ w₁ w₂ w₃ w₄
  have dsub : ∀ u v : ℝ, u / (1024 * Q) - v / (1024 * Q) = (u - v) / (1024 * Q) :=
    fun u v => (sub_div u v _).symm
  refine emission_core (div_nonneg (norm_nonneg _) (by positivity)) (scaled_sq hL n₀)
    (scaled_sq hL n₁) (scaled_sq hL n₂) (scaled_sq hL n₃) (scaled_sq hL n₄) ?_ ?_ ?_ ?_
  · rw [dsub]
    exact div_unit_bounds hQ (by linarith) (by linarith)
  · rw [dsub]
    exact div_unit_bounds hQ (by linarith) (by linarith)
  · rw [dsub]
    exact div_unit_bounds hQ (by linarith [s₃.1, s₃.2]) (by linarith [s₃.1, s₃.2])
  · rw [dsub]
    exact div_unit_bounds hQ (by linarith) (by linarith)

/-- **The moving group's emission readings fit the event.** In the emission world the moving
group's clocks read their distances from the event (the messenger travels at `1` relative to
the group), and the event fits them exactly. -/
theorem moving_emission_fits {Q : ℝ} (hQ : 0 ≤ Q) {σ : Fin 5 → ℝ}
    (hσ : ∀ i, σ i = ‖movPlaces Q i‖) : FitsFive (movPlaces Q) σ 0 0 0 :=
  fits_event_of_near (norm_movPlaces hQ) fun i => by
    rw [hσ i, norm_movPlaces hQ, sub_zero, sub_self, abs_zero]

/-- ★★ **At the family's precision the emission world admits no resting chart.** For `k ≥ 3`,
in the unit `Q k`, readings within the family's error `52 Q` of the emission world's arrival
times admit no point fitting them within `52 Q`. -/
theorem family_rest_emission_no_chart {Q k : ℕ} (hQ : 0 < Q) (hk : 3 ≤ k) {σ s : Fin 5 → ℝ}
    (hs : ∀ i, IsEmissionArrival (3 / 5) (restPlacesFirst ((Q : ℝ) * k) i) (s i))
    (hσ : ∀ i, |σ i - s i| ≤ 52 * Q) (T : ℝ) (y : EuclideanSpace ℝ (Fin 3)) :
    ¬ FitsFive (restPlacesFirst ((Q : ℝ) * k)) σ (52 * Q) T y := by
  have hQ0 : (0 : ℝ) < Q := by exact_mod_cast hQ
  have hk3 : (3 : ℝ) ≤ k := by exact_mod_cast hk
  exact rest_emission_no_chart (by positivity) (by nlinarith) hs hσ T y

end CSD.RecordLayer

end
