/-
Copyright (c) 2026 Zayn Blore. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zayn Blore
-/
module

public import CsdLean4.RecordLayer.ClockRelativeError

/-!
# The lattice's axes in the clocks' rates: detectable at a finite momentum, not in the limit

**Category:** 7-SigmaLayer (the record layer; the geometry half of records→spacetime).
BACKLOG #447, RS10, tasks 5 (finite lattice anisotropy), 10 and 14. No new assumption.

`sq_div_latticeED_eq` (UD-238 in the terms of `RecordLayer/ClockReadingAnySpeed.lean`) is the
exact relation `(μ/E)² = 1 − ‖v‖² − latticeTerm`, `v` the clock's velocity in units of the
lattice's speed. The first two terms are the Lorentz relation between a clock's rate and its
speed. The third is the lattice's, `(2J)² Σ_i sin⁴ k_i / E²`, and it depends on the direction
of the momentum. So two observers who compare a clock's rate with its speed can tell the
lattice's axes from its diagonals at a finite momentum. The size of what they can tell is at
most the largest `sin² k_i`.

* `latticeTerm_eq_sin`, `latticeED_eq_of_sum_sin_sq_eq`;
* ★★★ `norm_clockVel_sq_sub_of_sum_sin_sq_eq` — **at one energy the squared speeds of two
  momenta differ by the difference of their lattice terms**;
* ★★ `abs_norm_clockVel_sq_sub_le` — **that difference is at most the largest `sin² k_i`**;
* `axisMom`, `faceMom`, `exists_faceMom_same_energy`, `sum_sin_sq_axisMom`,
  `sum_sin_sq_faceMom`;
* ★★★ `axis_face_same_rate_different_speed` — **a clock along an axis and a clock along a face
  diagonal with the same energy at every rest energy, so the same splitting of every pair of
  levels: the diagonal one is faster by `(2J)² sin⁴ K/(2 E²)` in the squared speed**;
* ★★ `axis_face_speed_gap_bounds` — the gap is positive for `sin K ≠ 0` and at most `sin² K`.

## Exact scope

* **Exact identities of the lattice's energy.** No flow and no count: the rates are the
  splittings of levels, which the counts of `torus_moving_clock_reading` read within their
  errors; the speeds are group velocities, which no theorem here has an observer measure.
* **Detectable in principle, at this size.** Whether a run of the route resolves a gap of
  `sin² K` against its own errors is not examined; for the family `sin² K ≤ 83/(10⁹ k²)`.
* **Not in the limit.** The bound tends to `0` with the momentum, in every direction and
  dimension; this is a bound on this one effect, not a statement that no other trace of the
  lattice's frame survives.
* **An axis against a face diagonal** in three dimensions; other pairs of directions follow
  from the general statement and are not written out.

References: `specs/BACKLOG.md` #447, #446; `specs/unified-record-spacetime-plan.md` (UD-207,
UD-238, UD-424, UD-427, UD-431); `RecordLayer/ClockReadingAnySpeed.lean` (`clockVel`,
`latticeTerm`, `sq_div_latticeED_eq`); `RecordLayer/ClockRelativeError.lean` (`latticeTerm_le`);
`CV/DiracAnisotropy.lean` (`latticeED`, `sinS`, UD-207); `RecordLayer/DiagonalClock.lean`
(`torus_diagonal_clock_reading`); `specs/future-work.md`.
-/

@[expose] public section

noncomputable section

open CSD.CV

namespace CSD.RecordLayer

section General

variable {ι : Type*} [Fintype ι]

/-- The lattice's departure from the Lorentz factor in the sines of the angles:
`(2J)² (Σ sin⁴ k_i)/E²`. -/
theorem latticeTerm_eq_sin {J : ℝ} (hJ : J ≠ 0) (μ : ℝ) (k : ι → ℝ) :
    latticeTerm J μ k = (2 * J) ^ 2 * (∑ i, Real.sin (k i) ^ 4) / latticeED J μ k ^ 2 := by
  have e : ∑ i, sinS J k i ^ 4 = (2 * J) ^ 4 * ∑ i, Real.sin (k i) ^ 4 := by
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun i _ => by simp only [sinS]; ring
  have hJ2 : (2 * J) ^ 2 ≠ 0 := by positivity
  rw [latticeTerm, e, show (2 * J) ^ 4 * ∑ i, Real.sin (k i) ^ 4
    = (2 * J) ^ 2 * ((2 * J) ^ 2 * ∑ i, Real.sin (k i) ^ 4) by ring, mul_div_mul_left _ _ hJ2]

/-- **Two momenta with the same `Σ sin² k_i` have the same energy, at every rest energy**: so
the same splitting of any two levels, and the same count per flow time for every clock. -/
theorem latticeED_eq_of_sum_sin_sq_eq (J μ : ℝ) {k k' : ι → ℝ}
    (h : ∑ i, Real.sin (k i) ^ 2 = ∑ i, Real.sin (k' i) ^ 2) :
    latticeED J μ k = latticeED J μ k' := by
  have e : ∀ q : ι → ℝ, ∑ i, sinS J q i ^ 2 = (2 * J) ^ 2 * ∑ i, Real.sin (q i) ^ 2 := fun q => by
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun i _ => by simp only [sinS]; ring
  unfold latticeED sNorm
  rw [e k, e k', h]

/-- ★★★ **At one energy the speed depends on the direction of the momentum.** For two momenta
with the same `Σ sin² k_i`, so the same energy and the same rate of every clock, the squared
speeds in units of the lattice's speed differ by the difference of the lattice terms. -/
theorem norm_clockVel_sq_sub_of_sum_sin_sq_eq {J μ : ℝ} (hJ : J ≠ 0) (hμ : 0 < μ)
    {k k' : ι → ℝ} (h : ∑ i, Real.sin (k i) ^ 2 = ∑ i, Real.sin (k' i) ^ 2) :
    ‖clockVel J μ k'‖ ^ 2 - ‖clockVel J μ k‖ ^ 2 = latticeTerm J μ k - latticeTerm J μ k' := by
  have h1 := sq_div_latticeED_eq hJ hμ k
  have h2 := sq_div_latticeED_eq hJ hμ k'
  rw [latticeED_eq_of_sum_sin_sq_eq J μ h] at h1
  linarith

/-- ★★ **The dependence on the direction is at most the largest `sin² k_i`**: it vanishes with
the momentum. -/
theorem abs_norm_clockVel_sq_sub_le {J μ : ℝ} (hJ : J ≠ 0) (hμ : 0 < μ) {k k' : ι → ℝ}
    (h : ∑ i, Real.sin (k i) ^ 2 = ∑ i, Real.sin (k' i) ^ 2) {m : ℝ} (hm0 : 0 ≤ m)
    (hm : ∀ i, Real.sin (k i) ^ 2 ≤ m) (hm' : ∀ i, Real.sin (k' i) ^ 2 ≤ m) :
    |‖clockVel J μ k'‖ ^ 2 - ‖clockVel J μ k‖ ^ 2| ≤ m := by
  rw [norm_clockVel_sq_sub_of_sum_sin_sq_eq hJ hμ h, abs_le]
  have a := latticeTerm_le hJ hμ k hm0 hm
  have b := latticeTerm_le hJ hμ k' hm0 hm'
  have a0 := latticeTerm_nonneg J μ k
  have b0 := latticeTerm_nonneg J μ k'
  constructor <;> linarith

end General

/-! ### An axis against a face diagonal -/

/-- The momentum `K` along the first axis. -/
def axisMom (K : ℝ) : Fin 3 → ℝ := ![K, 0, 0]

/-- The momentum `K'` along each of the first two axes. -/
def faceMom (K' : ℝ) : Fin 3 → ℝ := ![K', K', 0]

/-- For every `K` there is `K'` with `2 sin² K' = sin² K`: a face-diagonal momentum of the
energy of the axis momentum `K`. -/
theorem exists_faceMom_same_energy (K : ℝ) : ∃ K' : ℝ, 2 * Real.sin K' ^ 2 = Real.sin K ^ 2 := by
  have h2 : (0 : ℝ) < Real.sqrt 2 := Real.sqrt_pos.2 (by norm_num)
  have hsq : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  have h1 : (1 : ℝ) ≤ Real.sqrt 2 := by nlinarith
  have hb : |Real.sin K / Real.sqrt 2| ≤ 1 := by
    rw [abs_div, abs_of_pos h2, div_le_one h2]
    exact (Real.abs_sin_le_one K).trans h1
  refine ⟨Real.arcsin (Real.sin K / Real.sqrt 2), ?_⟩
  rw [Real.sin_arcsin (abs_le.1 hb).1 (abs_le.1 hb).2, div_pow, hsq]
  ring

theorem sum_sin_sq_axisMom (K : ℝ) : ∑ i, Real.sin (axisMom K i) ^ 2 = Real.sin K ^ 2 := by
  simp [axisMom, Fin.sum_univ_three]

theorem sum_sin_sq_faceMom (K' : ℝ) :
    ∑ i, Real.sin (faceMom K' i) ^ 2 = 2 * Real.sin K' ^ 2 := by
  simp [faceMom, Fin.sum_univ_three]
  ring

/-- ★★★ **The lattice's axes are detectable at a finite momentum.** A clock with the momentum
`K` along an axis and one with `K'` along each of two axes, `2 sin² K' = sin² K`, of the same
rest energies: they have the same energy at every rest energy, so every pair of levels has the
same splitting and the two clocks tick at the same rate in the flow time; and the clock along
the diagonal is faster, by `(2J)² sin⁴ K/(2 E²)` in the squared speed. -/
theorem axis_face_same_rate_different_speed {J μ : ℝ} (hJ : J ≠ 0) (hμ : 0 < μ) {K K' : ℝ}
    (hK : 2 * Real.sin K' ^ 2 = Real.sin K ^ 2) :
    (∀ ν : ℝ, latticeED J ν (faceMom K') = latticeED J ν (axisMom K))
      ∧ ‖clockVel J μ (faceMom K')‖ ^ 2 - ‖clockVel J μ (axisMom K)‖ ^ 2
        = (2 * J) ^ 2 * Real.sin K ^ 4 / (2 * latticeED J μ (axisMom K) ^ 2) := by
  have hs : ∑ i, Real.sin (axisMom K i) ^ 2 = ∑ i, Real.sin (faceMom K' i) ^ 2 := by
    rw [sum_sin_sq_axisMom, sum_sin_sq_faceMom, hK]
  refine ⟨fun ν => (latticeED_eq_of_sum_sin_sq_eq J ν hs).symm, ?_⟩
  rw [norm_clockVel_sq_sub_of_sum_sin_sq_eq hJ hμ hs, latticeTerm_eq_sin hJ,
    latticeTerm_eq_sin hJ, ← latticeED_eq_of_sum_sin_sq_eq J μ hs]
  have ea : ∑ i, Real.sin (axisMom K i) ^ 4 = Real.sin K ^ 4 := by
    simp [axisMom, Fin.sum_univ_three]
  have ef : ∑ i, Real.sin (faceMom K' i) ^ 4 = Real.sin K ^ 4 / 2 := by
    have : Real.sin K' ^ 4 = (Real.sin K ^ 2 / 2) ^ 2 := by
      rw [← hK]
      ring
    simp [faceMom, Fin.sum_univ_three, this]
    ring
  have hE : 0 < latticeED J μ (axisMom K) := dispE_pos hμ _
  rw [ea, ef]
  field_simp
  ring

/-- ★★ **The gap is positive wherever the momentum is not zero, and at most `sin² K`.** -/
theorem axis_face_speed_gap_bounds {J μ : ℝ} (hJ : J ≠ 0) (hμ : 0 < μ) {K K' : ℝ}
    (hK : 2 * Real.sin K' ^ 2 = Real.sin K ^ 2) (hK0 : Real.sin K ≠ 0) :
    0 < ‖clockVel J μ (faceMom K')‖ ^ 2 - ‖clockVel J μ (axisMom K)‖ ^ 2
      ∧ ‖clockVel J μ (faceMom K')‖ ^ 2 - ‖clockVel J μ (axisMom K)‖ ^ 2 ≤ Real.sin K ^ 2 := by
  have hE : 0 < latticeED J μ (axisMom K) := dispE_pos hμ _
  constructor
  · rw [(axis_face_same_rate_different_speed hJ hμ hK).2]
    have : 0 < Real.sin K ^ 4 := by positivity
    positivity
  · have hs : ∑ i, Real.sin (axisMom K i) ^ 2 = ∑ i, Real.sin (faceMom K' i) ^ 2 := by
      rw [sum_sin_sq_axisMom, sum_sin_sq_faceMom, hK]
    refine (le_abs_self _).trans (abs_norm_clockVel_sq_sub_le hJ hμ hs (sq_nonneg _)
      (fun i => ?_) (fun i => ?_))
    · fin_cases i <;> simp [axisMom]
      all_goals positivity
    · have h2 : Real.sin K' ^ 2 ≤ Real.sin K ^ 2 := by nlinarith [sq_nonneg (Real.sin K')]
      fin_cases i <;> simp [faceMom, h2]
      all_goals positivity

end CSD.RecordLayer

end
