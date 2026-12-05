/-
Copyright (c) 2026 Zayn Blore. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zayn Blore
-/
module

public import CsdLean4.RecordLayer.UnifiedTorusChartOblique

/-!
# A messenger's speed from its count and the clock's distance

**Category:** 7-SigmaLayer (the record layer). BACKLOG #444 — the author's programme "From `Σ`
to physical spacetime", statement S1 of `specs/unified-m7-feasibility.md`, obligations UO-17
and UO-29; seventh brick: what the counts say about the speeds. No new assumption.

UD-318 hands each observer the speed of its messenger. Here the count is turned round: the
distance of the clock's site from the origin, divided by the count times the tick length, is
the messenger's speed within one part in 500. The three speeds of UD-318 differ by more
than that, so the counts and the distances tell them apart.

* `abs_speed_of_reading_sub_le` — a reading within `e` of a flow time `t_a` at most `g`
  before the arrival: the distance over the reading is the speed within the fraction
  `(e + g)/(t_a − e)`;
* `abs_common_speed_distance_sub_le`, ★ `chart_of_arrival_counts_common_speed` — **the chart
  with one speed `u` for every observer**: `chart_of_arrival_counts` with each read distance
  `u c`, and the extra term `|u − ‖V‖| (T + e)` in each observer's error;
* `diagSpeed`, `diagSpeed_sq`, `diagSpeed_of_card_one`, ★ `diagSpeed_card_two_ge`,
  ★ `diagSpeed_card_three_ge` — the three speeds of UD-318: `8/3`, then at least `1/40`
  more, then at least `1/120` more again;
* ★★★ `torus_oblique_speeds_from_counts` — **for the four observers of UD-318 the distance of
  the site over the count times the tick length is the messenger's speed within `1/500` of
  it.**

## Exact scope

* **The distance is supplied.** The speed comes from a count and the distance `2M √m` of the
  clock's site from the origin, which is read off the lattice's labelling of its sites. A
  one-way speed from records alone is not obtained, and is not expected: it needs a distance
  or a second clock.
* **This does not locate anything.** With the speeds taken from the same counts the chart of
  UD-318 says nothing new. The theorem is a statement about the speeds.
* **The three speeds differ because the three momenta differ in size**, `π/4` times `1`,
  `√2`, `√3`. A carrier with a rest energy is faster at a larger momentum in an isotropic
  medium too. The lattice's anisotropy at one size of momentum (UD-207) is not isolated.
* **No messenger with the same speed in every direction is exhibited.** That needs momenta
  of one size and small against the lattice's, and is owed. Until then the chart with one
  speed is only the general statement `chart_of_arrival_counts_common_speed`; it is not
  instantiated, and for the messengers of UD-318 with `u = 8/3` its extra term is up to
  about 4% of the distance.
* **Four flows**, one accuracy, one fibre and one start for each pointer, fixed clocks, as
  in UD-318. UO-17 and UO-29 are not met.

## References

`specs/future-work.md` (records to spacetime); `specs/unified-record-spacetime-plan.md` (UO-17,
UO-29, UD-207, UD-315, UD-318); `specs/unified-m7-feasibility.md` (S1);
`RecordLayer/UnifiedTorusChart.lean` (`chart_of_arrival_counts`, `abs_read_distance_sub_le`,
`torus_resting_counts`); `RecordLayer/UnifiedTorusChartOblique.lean` (UD-318:
`torus_oblique_counts`, `diagE`, `norm_groupVelVec_diag`, `obliqueDir`);
`RecordLayer/RadarTrilateration.lean` (`trilateration_stable`).
-/

@[expose] public section

noncomputable section

open CSD.CV CSD.LF4 Projectivization Matrix.UnitaryGroup MeasureTheory NormedSpace Set
open scoped Manifold ContDiff Matrix Matrix.Norms.L2Operator LinearAlgebra.Projectivization
open scoped Topology Kronecker RealInnerProductSpace

namespace CSD.RecordLayer

/-! ### A speed from a reading, and a chart with one speed -/

section Join

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

omit [InnerProductSpace ℝ E] in
/-- **The distance over the reading is the speed.** A reading `c` within `e < t_a` of a flow
time `t_a` that is at most `g` before the arrival time `T`: the distance `T ‖V‖` divided by
`c` is `‖V‖` within the fraction `(e + g)/(t_a − e)`. -/
theorem abs_speed_of_reading_sub_le (V : E) {T ta c e g : ℝ} (hc : |c - ta| ≤ e)
    (hta : ta ≤ T) (hg : T - ta ≤ g) (he : e < ta) :
    |T * ‖V‖ / c - ‖V‖| ≤ ‖V‖ * ((e + g) / (ta - e)) := by
  have hc1 : ta - e ≤ c := by linarith [(abs_le.1 hc).1]
  have hd : 0 < ta - e := by linarith
  have hc0 : 0 < c := by linarith
  have h1 : |c - T| ≤ e + g := by
    rw [abs_le]
    constructor <;> linarith [(abs_le.1 hc).1, (abs_le.1 hc).2]
  have e1 : T * ‖V‖ / c - ‖V‖ = ‖V‖ * ((T - c) / c) := by
    field_simp
  rw [e1, abs_mul, abs_of_nonneg (norm_nonneg V), abs_div, abs_of_pos hc0, abs_sub_comm]
  refine mul_le_mul_of_nonneg_left ?_ (norm_nonneg V)
  calc |c - T| / c ≤ (e + g) / c := div_le_div_of_nonneg_right h1 hc0.le
    _ ≤ (e + g) / (ta - e) :=
        div_le_div_of_nonneg_left ((abs_nonneg _).trans h1) hd hc1

/-- A reading times a speed `u` that is not the messenger's: the distance within
`‖V‖ (e + g) + |u − ‖V‖| (T + e)`. -/
theorem abs_common_speed_distance_sub_le (x V : E) {T ta c e g u : ℝ} (hT : 0 ≤ T)
    (hc0 : 0 ≤ c) (hc : |c - ta| ≤ e) (hta : ta ≤ T) (hg : T - ta ≤ g) :
    |u * c - ‖x - (x + T • V)‖| ≤ ‖V‖ * (e + g) + |u - ‖V‖| * (T + e) := by
  have h := abs_read_distance_sub_le x V hT hc hta hg
  have hcle : c ≤ T + e := by linarith [(abs_le.1 hc).2]
  have h2 : |u * c - ‖V‖ * c| ≤ |u - ‖V‖| * (T + e) := by
    rw [← sub_mul, abs_mul, abs_of_nonneg hc0]
    exact mul_le_mul_of_nonneg_left hcle (abs_nonneg _)
  have h3 := abs_sub_le (u * c) (‖V‖ * c) ‖x - (x + T • V)‖
  linarith

variable {P : Type*} [Fintype P]

/-- ★ **The chart with one speed for every observer.** As `chart_of_arrival_counts`, with
every observer converting its reading with the same speed `u`: every point `y` whose
distance to each observer is `u` times that observer's reading lies within
`K Σ_i (Δ_i (2 T_i ‖V_i‖ + Δ_i) + Δ₀ (2 T₀ ‖V₀‖ + Δ₀))/2` of `x`, with
`Δ = ‖V‖ (e + g) + |u − ‖V‖| (T + e)`. -/
theorem chart_of_arrival_counts_common_speed {K : ℝ} (hK0 : 0 ≤ K) {x : E} (V₀ : E)
    (V : P → E) {T₀ : ℝ} {T : P → ℝ}
    (hK : ∀ z : E, ‖z‖ ≤ K * ∑ i, |⟪z, (x + T i • V i) - (x + T₀ • V₀)⟫|) (u : ℝ)
    {c₀ ta₀ e₀ g₀ : ℝ} {c ta e g : P → ℝ} (hT₀ : 0 ≤ T₀) (hT : ∀ i, 0 ≤ T i)
    (hc₀0 : 0 ≤ c₀) (hc0 : ∀ i, 0 ≤ c i)
    (hc₀ : |c₀ - ta₀| ≤ e₀) (hc : ∀ i, |c i - ta i| ≤ e i) (hta₀ : ta₀ ≤ T₀)
    (hta : ∀ i, ta i ≤ T i) (hg₀ : T₀ - ta₀ ≤ g₀) (hg : ∀ i, T i - ta i ≤ g i) {y : E}
    (hy₀ : ‖y - (x + T₀ • V₀)‖ = u * c₀) (hy : ∀ i, ‖y - (x + T i • V i)‖ = u * c i) :
    ‖y - x‖ ≤ K * ∑ i,
      ((‖V i‖ * (e i + g i) + |u - ‖V i‖| * (T i + e i))
          * (2 * (T i * ‖V i‖) + (‖V i‖ * (e i + g i) + |u - ‖V i‖| * (T i + e i)))
        + (‖V₀‖ * (e₀ + g₀) + |u - ‖V₀‖| * (T₀ + e₀))
          * (2 * (T₀ * ‖V₀‖) + (‖V₀‖ * (e₀ + g₀) + |u - ‖V₀‖| * (T₀ + e₀)))) / 2 := by
  have H := trilateration_stable (o := x + T₀ • V₀) (p := fun i => x + T i • V i) hK0 hK
    (x := x) (y := y) (δ₀ := ‖V₀‖ * (e₀ + g₀) + |u - ‖V₀‖| * (T₀ + e₀))
    (δ := fun i => ‖V i‖ * (e i + g i) + |u - ‖V i‖| * (T i + e i))
    (by rw [hy₀]; exact abs_common_speed_distance_sub_le x V₀ hT₀ hc₀0 hc₀ hta₀ hg₀)
    (fun i => by
      rw [hy i]
      exact abs_common_speed_distance_sub_le x (V i) (hT i) (hc0 i) (hc i) (hta i) (hg i))
  have hn : ∀ i, ‖x - (x + T i • V i)‖ = T i * ‖V i‖ := fun i =>
    norm_sub_add_smul x (V i) (hT i)
  simp only [hn, norm_sub_add_smul x V₀ hT₀] at H
  exact H

end Join

/-! ### The three speeds -/

section Speeds

variable {ι : Type*}

/-- **The speed of the messenger with the momentum `π/4` along each axis of `D`**, for
`J = 2`, `μ = 1`: `8 √|D| / √(1 + 8 |D|)` (`norm_groupVelVec_diag`). -/
def diagSpeed (D : Finset ι) : ℝ := 8 / diagE D * Real.sqrt (D.card : ℝ)

theorem diagSpeed_nonneg (D : Finset ι) : 0 ≤ diagSpeed D := by
  have := diagE_pos D
  unfold diagSpeed
  positivity

theorem diagSpeed_sq (D : Finset ι) :
    diagSpeed D ^ 2 = 64 * (D.card : ℝ) / (1 + 8 * (D.card : ℝ)) := by
  rw [diagSpeed, mul_pow, div_pow, diagE_sq, Real.sq_sqrt (Nat.cast_nonneg _)]
  ring

/-- Along one axis the speed is `8/3`. -/
theorem diagSpeed_of_card_one {D : Finset ι} (h : D.card = 1) : diagSpeed D = 8 / 3 := by
  rw [diagSpeed, diagE_of_card_one h, h]
  simp

/-- ★ Along a face diagonal the speed is at least a fortieth more than along an axis. -/
theorem diagSpeed_card_two_ge {D : Finset ι} (h : D.card = 2) :
    8 / 3 * (1 + 1 / 40) ≤ diagSpeed D := by
  have hsq := diagSpeed_sq D
  rw [h] at hsq
  refine (pow_le_pow_iff_left₀ (by norm_num) (diagSpeed_nonneg D) two_ne_zero).1 ?_
  rw [hsq]
  norm_num

/-- ★ Along the body diagonal the speed is at least a hundred-and-twentieth more than along a
face diagonal. -/
theorem diagSpeed_card_three_ge {D D' : Finset ι} (h : D.card = 2) (h' : D'.card = 3) :
    diagSpeed D * (1 + 1 / 120) ≤ diagSpeed D' := by
  have hsq := diagSpeed_sq D
  have hsq' := diagSpeed_sq D'
  rw [h] at hsq
  rw [h'] at hsq'
  refine (pow_le_pow_iff_left₀ (mul_nonneg (diagSpeed_nonneg D) (by norm_num))
    (diagSpeed_nonneg D') two_ne_zero).1 ?_
  rw [mul_pow, hsq, hsq']
  norm_num

end Speeds

/-! ### The speeds of the four messengers of UD-318, from the counts -/

section Instance

variable {L : ℕ} [NeZero L] {a : ℕ}

/-- ★★★ **Each messenger's speed, from its observer's count and the distance of the clock.**
The lattice, the four clocks, the four messengers, the gates, the profile and the starts of
`torus_oblique_chart_instance` (UD-318). At reading times in the four windows there are
tick counts `N j`, each of its own flow, such that the distance `2M √m` of the observer's
site from the origin, divided by `N j · 2π/(220000/M)`, is the speed `diagSpeed` of that
observer's messenger within `1/500` of it. The speeds are `8/3`, at least `1/40` more, and
at least `1/120` more again (`diagSpeed_card_two_ge`, `diagSpeed_card_three_ge`). -/
theorem torus_oblique_speeds_from_counts {M : ℕ} (hL : L = 8 * M) (hM : 10 ^ 35 ≤ M)
    (e₁ : (Fin 3 → ZMod L) × (Fin 2 × Fin 2) ≃ Fin (a + 1)) (t : Fin 4 → ℝ)
    (ht1 : ∀ j, diagE (obliqueDir j) * (2 * M) / 8 - diagE (obliqueDir j) * M / 120000 ≤ t j)
    (ht2 : ∀ j, t j ≤ diagE (obliqueDir j) * (2 * M) / 8
      + diagE (obliqueDir j) * M / 120000) :
    ∃ N : Fin 4 → ℕ,
      (∀ j, IsTickCount {x : EchoSigma (a * (1 + 1) + 1) | x.2 ∈ readyArc 2}
          {x : EchoSigma (a * (1 + 1) + 1) | x.2 ∈ displayArc}
          (fun s => coincFlow e₁ (Equiv.refl (Fin 2))
            (latticeDiracHam (L := L) (fun i : Fin 3 => pauli 0 ⊗ₖ pauli i)
              (pauli 2 ⊗ₖ (1 : Matrix (Fin 2) (Fin 2) ℂ)) 2 1)
            (tickClockH (220000 / (M : ℝ))) 0
            (gateOp (Prod.fst : (Fin 3 → ZMod L) × (Fin 2 × Fin 2) → Fin 3 → ZMod L)
              (fun _ : Fin 2 => obliqueSite L M j)
              (fun k k' => ¬ torusNear L (fun _ => Real.pi / 20000) k k') tickClockY)
            trainF_periodic (scaledTrainF_periodic (27500 / (M : ℝ))) contDiff_trainF
            (contDiff_scaledTrainF (27500 / (M : ℝ))) s
            ((idxArenaEquiv (prodIdx e₁ (Equiv.refl (Fin 2)))
              (prodRay (Projectivization.mk ℂ _ (obliquePacket_ne_zero hM hL j))
                (Projectivization.mk ℂ tickClockVec tickClockVec_ne_zero)), arrivalFibre),
              ((((1 / 12 : ℝ) : CircleFibre)), (0 : AddCircle (1 : ℝ)))))
          (t j) (N j))
      ∧ ∀ j, |2 * (M : ℝ) * Real.sqrt ((obliqueDir j).card : ℝ)
              / ((N j : ℝ) * (2 * Real.pi / (220000 / (M : ℝ))))
            - diagSpeed (obliqueDir j)| ≤ diagSpeed (obliqueDir j) / 500 := by
  have hMr : (10 ^ 35 : ℝ) ≤ M := by exact_mod_cast hM
  have hM0 : (0 : ℝ) < M := by linarith [show (0 : ℝ) < 10 ^ 35 by positivity]
  have hπ := Real.pi_lt_d2
  have hπ0 := Real.pi_pos
  have hσ0 : ∀ j, 0 < diagE (obliqueDir j) := fun j => diagE_pos _
  have hσ3 : ∀ j, 3 ≤ diagE (obliqueDir j) := fun j => by
    have h1 : (1 : ℝ) ≤ (obliqueDir j).card := by exact_mod_cast (obliqueDir_card j).1
    nlinarith [diagE_sq (obliqueDir j), hσ0 j]
  obtain ⟨N, hNb⟩ := torus_oblique_counts hL hM e₁ t ht1 ht2
  refine ⟨N, fun j => (hNb j).1, fun j => ?_⟩
  have hσ := hσ0 j
  have hσne := hσ.ne'
  have hs3 : 3 * (M : ℝ) ≤ diagE (obliqueDir j) * M :=
    mul_le_mul_of_nonneg_right (hσ3 j) hM0.le
  have hs0 : 0 < diagE (obliqueDir j) * (M : ℝ) := mul_pos hσ hM0
  have hR : 7 * Real.pi / (220000 / (M : ℝ)) = 7 * (Real.pi * M) / 220000 := by
    field_simp
  have hπs : Real.pi * (diagE (obliqueDir j) * (M : ℝ))
      ≤ 3.15 * (diagE (obliqueDir j) * M) :=
    mul_le_mul_of_nonneg_right (by linarith) hs0.le
  have hπs0 : 0 < Real.pi * (diagE (obliqueDir j) * (M : ℝ)) := mul_pos hπ0 hs0
  have hπM : Real.pi * (M : ℝ) ≤ 3.15 * M := mul_le_mul_of_nonneg_right (by linarith) hM0.le
  have hπM0 : 0 < Real.pi * (M : ℝ) := mul_pos hπ0 hM0
  have he : 3 * Real.pi / 2
        * (diagE (obliqueDir j) * (2 * M) / 8 - diagE (obliqueDir j) * M / 120000
          - (diagE (obliqueDir j) * (2 * M) / 8 - diagE (obliqueDir j) * M / 20000))
      + 7 * Real.pi / (220000 / (M : ℝ))
      < diagE (obliqueDir j) * (2 * M) / 8 - diagE (obliqueDir j) * M / 20000 := by
    rw [hR]
    linarith
  have h := abs_speed_of_reading_sub_le (groupVelVec 2 1 (diagK (obliqueDir j)))
    (T := diagE (obliqueDir j) * (2 * M) / 8) (hNb j).2 (by linarith) le_rfl he
  have eT : diagE (obliqueDir j) * (2 * M) / 8
        * (8 / diagE (obliqueDir j) * Real.sqrt ((obliqueDir j).card : ℝ))
      = 2 * M * Real.sqrt ((obliqueDir j).card : ℝ) := by
    field_simp
  rw [norm_groupVelVec_diag, eT] at h
  refine h.trans ?_
  rw [diagSpeed, div_eq_mul_one_div
    (8 / diagE (obliqueDir j) * Real.sqrt ((obliqueDir j).card : ℝ)) 500]
  refine mul_le_mul_of_nonneg_left ?_ (diagSpeed_nonneg (obliqueDir j))
  rw [div_le_iff₀ (by linarith), hR]
  linarith

end Instance

end CSD.RecordLayer

end
