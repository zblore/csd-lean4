/-
Copyright (c) 2026 Zayn Blore. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zayn Blore
-/
module

public import CsdLean4.RecordLayer.RadarTrilateration

/-!
# The chart from receptions alone: a moving group needs no return

**Category:** 7-SigmaLayer (the record layer). BACKLOG #444 (UD-323;
`specs/unified-record-spacetime-plan.md` §9.5, the second form of the experiment; obligations
UO-29 and UO-30).

`trilateration_chart_boostD` gives a moving group's chart of an event when every observer runs
radar, and so needs a return from the event to each observer. This file gives the chart when the
observers only receive. One messenger leaves the event toward each observer, and each observer
reads its own clock when its messenger arrives. No signal goes back.

Two things replace the return.

* **The time of the event is found with the place.** A point `(T, y)` is consistent with the
  receptions when `‖y − q i‖ = s i − T` for every observer. Two consistent points differ by a
  vector that is Minkowski orthogonal to every difference of two reception events, so when those
  differences span spacetime the consistent point is unique. This takes `d + 2` observers in `d`
  space dimensions, one more than radar needs.
* **The offsets of the clocks are computed, not exchanged.** The clocks of a moving group that
  were started together in the resting frame are not synchronous in their own frame. A clock that
  started at `p` reads `t/γ` at the resting time `t`, and in the group's frame that event has the
  time `t/γ − v ⟪n, q⟫` at the fixed place `q = p + (γ − 1) ⟪n, p⟫ n`. So the reading wanted is
  the clock's reading less `v ⟪n, q⟫`, a function of the velocity and of the clock's place in its
  group.

## Results

* `minkowskiFunctional`, `eq_zero_of_minkowskiInner_eq_zero` (a vector Minkowski orthogonal to a
  spanning family is zero);
* `ReceptionGeneralPosition` (the differences of the reception events from one of them span
  `ℝ × E`), ★★★ `reception_unique` (**the receptions fix the time and the place**);
* ★★ `reception_boostD` (an observer at rest at `q` in the boosted frame that receives at its
  reading `s` is at the distance `s − t'` from the boosted event, `t'` the boosted time);
* `comovingPlace`, ★★ `boostD_started_worldline` (**the offset of a clock started in the resting
  frame**);
* ★★★ `reception_chart_boostD` (**a moving group's chart from receptions is the Lorentz boost of
  the event**: clocks started together in the resting frame, each read at its reception and
  corrected by `v ⟪n, q i⟫`; the only consistent time and place are the boosted event's);
* ★★★ `reception_charts_boost` (**two groups, one transformation**: a resting group and a moving
  group each chart the event from receptions, and the moving group's time and place are the
  boost of the resting group's, for every event);
* `minkowskiInner_comm`, ★★ `exists_reception_const` (the geometry constant),
  `abs_sq_sub_sq_le_left`, ★★★ `reception_stable` (**a time and place that fit the readings
  within `δ i` are within `K Σ (…)` of the event; the event itself fits with `δ = 0`**),
  ★★★ `reception_chart_boostD_stable` (the same for the moving group against the boosted event).

## Honest scope

⚠️ **Kinematic.** Messengers move at speed `1` on null lines, each clock reads its proper time,
and each observer keeps a fixed place in its group's frame. No arena, no flow and no count is in
this file. The resting group's readings are counts of a flow since UD-322; a moving clock's count
at a reception on the torus is owed.

⚠️ **Supplied.** The velocity `(n, v)` of the moving group, the places of the observers in their
groups, and that the moving clocks were started together in the resting frame. The offsets are
computed from the first two.

⚠️ **The error bound is in the candidate's own distances.** `reception_stable` bounds the distance
of a candidate from the event by the misfits `δ i` and the candidate's distances from the
observers, which the observers have. The geometry constant `K` exists in finite dimension
(`exists_reception_const`) and is a hypothesis of the bound; no value of it is computed. The
bound is in the supremum norm of `ℝ × E`, so it bounds the time and the place.

⚠️ **General position is a condition on the readings as well as the places.** It can be checked
from the records, and it is a hypothesis here.

References: `specs/BACKLOG.md` #444, #443, #293; `specs/unified-record-spacetime-plan.md` §9.5,
UO-29, UO-30; `RecordLayer/RadarTrilateration.lean` (`trilateration_chart_boostD`,
`null_future_boostD`); `RecordLayer/LorentzKinematics.lean` (`boostD`);
`RecordLayer/UnifiedTorusChartRatio.lean` (`torus_fast_chart_from_counts`);
B. Coll, J. M. Pozo, Class. Quantum Grav. 23 (2006) 7395; `specs/future-work.md`.
-/

@[expose] public section

open RealInnerProductSpace

noncomputable section

namespace CSD.RecordLayer

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] {ι : Type*}

/-! ### Receptions fix the time and the place -/

/-- The Minkowski product with a fixed vector, as a linear functional. -/
def minkowskiFunctional (z : ℝ × E) : ℝ × E →ₗ[ℝ] ℝ where
  toFun w := minkowskiInner z w
  map_add' a b := by
    simp only [minkowskiInner, Prod.fst_add, Prod.snd_add, inner_add_right]
    ring
  map_smul' c a := by
    simp only [minkowskiInner, Prod.smul_fst, Prod.smul_snd, real_inner_smul_right, smul_eq_mul,
      RingHom.id_apply]
    ring

/-- A vector that is Minkowski orthogonal to a spanning family is zero. -/
theorem eq_zero_of_minkowskiInner_eq_zero {w : ι → ℝ × E}
    (hG : Submodule.span ℝ (Set.range w) = ⊤) {z : ℝ × E}
    (hz : ∀ i, minkowskiInner z (w i) = 0) : z = 0 := by
  have h0 : minkowskiFunctional z = 0 := by
    refine LinearMap.ext_on hG ?_
    rintro _ ⟨i, rfl⟩
    exact hz i
  have h1 : minkowskiInner z (1, 0) = 0 := LinearMap.congr_fun h0 (1, 0)
  have h2 : minkowskiInner z (0, z.2) = 0 := LinearMap.congr_fun h0 (0, z.2)
  simp only [minkowskiInner, inner_zero_right, sub_zero, mul_one] at h1
  simp only [minkowskiInner, mul_zero, zero_sub, neg_eq_zero, inner_self_eq_zero] at h2
  exact Prod.ext h1 h2

/-- The receptions are in general position: the differences of the reception events `(s i, q i)`
from the one of index `i₀` span spacetime. -/
def ReceptionGeneralPosition (s : ι → ℝ) (q : ι → E) (i₀ : ι) : Prop :=
  Submodule.span ℝ (Set.range fun i => ((s i - s i₀, q i - q i₀) : ℝ × E)) = ⊤

/-- ★★★ **The receptions fix the time and the place.** Observers at `q i` receive at the readings
`s i`. Two points `(T, y)` and `(T', y')` at which every observer's distance is its reading less
the time are the same point, when the receptions are in general position. -/
theorem reception_unique {s : ι → ℝ} {q : ι → E} {i₀ : ι}
    (hG : ReceptionGeneralPosition s q i₀) {T T' : ℝ} {y y' : E}
    (h : ∀ i, ‖y - q i‖ = s i - T) (h' : ∀ i, ‖y' - q i‖ = s i - T') :
    (T', y') = (T, y) := by
  have hz : ((T' - T, y' - y) : ℝ × E) = 0 := by
    refine eq_zero_of_minkowskiInner_eq_zero hG fun i => ?_
    have h2 := two_inner_sub_eq y y' (q i₀) (q i)
    rw [h i₀, h' i₀, h i, h' i] at h2
    simp only [minkowskiInner]
    linear_combination (-1 / 2 : ℝ) * h2
  have h1 : T' - T = 0 := congrArg Prod.fst hz
  have h2 : y' - y = 0 := congrArg Prod.snd hz
  exact Prod.ext (sub_eq_zero.1 h1) (sub_eq_zero.1 h2)

/-! ### A reception by an observer of a moving group -/

/-- ★★ **A reception in the boosted frame.** The observer rests at `q` in the frame boosted by
`(n, v)` and receives at the event `b`, at its reading `s`; the messenger runs future null from
the event `e` to `b`. Then the observer's distance from the boosted event is its reading less the
boosted event's time. -/
theorem reception_boostD {n : E} (hn : ‖n‖ = 1) {v : ℝ} (hv : |v| < 1) {q : E} {s : ℝ}
    {b e : ℝ × E} (hb : boostD n v b = (s, q)) (heb : minkowskiSqD (b - e) = 0)
    (heb0 : 0 ≤ (b - e).1) :
    ‖(boostD n v e).2 - q‖ = s - (boostD n v e).1 := by
  obtain ⟨h1, h1'⟩ := null_future_boostD hn hv heb heb0
  have t1 := null_future_time_eq h1 h1'
  rw [boostD_sub, hb] at t1
  simp only [Prod.fst_sub, Prod.snd_sub] at t1
  rw [norm_sub_rev]
  exact t1.symm

/-- The place, in the frame boosted by `(n, v)`, of an observer that is at `p` at the resting
time `0` and moves with the group. -/
def comovingPlace (n : E) (v : ℝ) (p : E) : E := p + ((boostGamma v - 1) * ⟪n, p⟫) • n

/-- ★★ **The offset of a clock started in the resting frame.** An observer of the group moving
at `(n, v)` is at `p` at the resting time `0`. At the resting time `t` it is at `p + v t n`, and
that event is at the fixed place `comovingPlace n v p` of the group's frame at the time
`t/γ − v ⟪n, q⟫`. A clock started at the resting time `0` reads `t/γ` there. -/
theorem boostD_started_worldline {n : E} (hn : ‖n‖ = 1) {v : ℝ} (hv : |v| < 1) (p : E) (t : ℝ) :
    boostD n v (t, p + (v * t) • n)
      = (t / boostGamma v - v * ⟪n, comovingPlace n v p⟫, comovingPlace n v p) := by
  have hγ := boostGamma_sq_mul hv
  have hγ0 := boostGamma_pos hv
  have hnn : ⟪n, n⟫ = 1 := by rw [real_inner_self_eq_norm_sq, hn, one_pow]
  have hdiv : t / boostGamma v = boostGamma v * (1 - v ^ 2) * t := by
    rw [div_eq_iff hγ0.ne']
    linear_combination (-t) * hγ
  refine Prod.ext ?_ ?_
  · simp only [boostD, comovingPlace, inner_add_right, real_inner_smul_right, hnn]
    rw [hdiv]
    ring
  · simp only [boostD, comovingPlace, inner_add_right, real_inner_smul_right, hnn]
    rw [add_assoc, ← add_smul]
    congr 2
    ring

/-! ### The chart -/

/-- ★★★ **A moving group's chart from receptions is the Lorentz boost of the event.** The
observers of a group moving at `(n, v)` are at `p i` at the resting time `0`, when their clocks
are started. A messenger runs future null from the event `e` to each, and arrives at the resting
time `t i`, when the observer's clock reads `t i/γ`. Each observer corrects its reading by
`v ⟪n, q i⟫`, `q i` its place in the group's frame. Then every observer's distance from the
boosted event is its corrected reading less the boosted time, and when the receptions are in
general position the boosted event is the only time and place of which that holds. -/
theorem reception_chart_boostD {n : E} (hn : ‖n‖ = 1) {v : ℝ} (hv : |v| < 1) {p : ι → E}
    {t : ι → ℝ} {e : ℝ × E}
    (hnull : ∀ i, minkowskiSqD ((t i, p i + (v * t i) • n) - e) = 0)
    (hfut : ∀ i, 0 ≤ ((t i, p i + (v * t i) • n) - e).1) {i₀ : ι}
    (hG : ReceptionGeneralPosition
      (fun i => t i / boostGamma v - v * ⟪n, comovingPlace n v (p i)⟫)
      (fun i => comovingPlace n v (p i)) i₀) :
    (∀ i, ‖(boostD n v e).2 - comovingPlace n v (p i)‖
        = t i / boostGamma v - v * ⟪n, comovingPlace n v (p i)⟫ - (boostD n v e).1) ∧
      ∀ (T : ℝ) (y : E),
        (∀ i, ‖y - comovingPlace n v (p i)‖
          = t i / boostGamma v - v * ⟪n, comovingPlace n v (p i)⟫ - T) →
        (T, y) = boostD n v e := by
  have hr : ∀ i, ‖(boostD n v e).2 - comovingPlace n v (p i)‖
      = t i / boostGamma v - v * ⟪n, comovingPlace n v (p i)⟫ - (boostD n v e).1 := fun i =>
    reception_boostD hn hv (boostD_started_worldline hn hv (p i) (t i)) (hnull i) (hfut i)
  exact ⟨hr, fun T y hy => reception_unique hG hr hy⟩

/-- ★★★ **Two groups, one transformation.** A resting group at `r j` receives at its readings
`u j`, and a group moving at `(n, v)`, started together in the resting frame, receives as in
`reception_chart_boostD`; the messengers run future null from one event `e`. If `(T₀, y₀)` is
consistent with the resting group's receptions and `(T, y)` with the moving group's corrected
ones, then `(T, y)` is the boost of `(T₀, y₀)`. The event does not appear in the conclusion, and
the boost is the same for every event. -/
theorem reception_charts_boost {κ : Type*} {n : E} (hn : ‖n‖ = 1) {v : ℝ} (hv : |v| < 1)
    {e : ℝ × E} {r : κ → E} {u : κ → ℝ}
    (hnull₀ : ∀ j, minkowskiSqD ((u j, r j) - e) = 0) (hfut₀ : ∀ j, 0 ≤ ((u j, r j) - e).1)
    {j₀ : κ} (hG₀ : ReceptionGeneralPosition u r j₀) {p : ι → E} {t : ι → ℝ}
    (hnull : ∀ i, minkowskiSqD ((t i, p i + (v * t i) • n) - e) = 0)
    (hfut : ∀ i, 0 ≤ ((t i, p i + (v * t i) • n) - e).1) {i₀ : ι}
    (hG : ReceptionGeneralPosition
      (fun i => t i / boostGamma v - v * ⟪n, comovingPlace n v (p i)⟫)
      (fun i => comovingPlace n v (p i)) i₀)
    {T₀ : ℝ} {y₀ : E} (h₀ : ∀ j, ‖y₀ - r j‖ = u j - T₀) {T : ℝ} {y : E}
    (h : ∀ i, ‖y - comovingPlace n v (p i)‖
      = t i / boostGamma v - v * ⟪n, comovingPlace n v (p i)⟫ - T) :
    (T, y) = boostD n v (T₀, y₀) := by
  have hr₀ : ∀ j, ‖e.2 - r j‖ = u j - e.1 := fun j => by
    have ht := null_future_time_eq (hnull₀ j) (hfut₀ j)
    simp only [Prod.fst_sub, Prod.snd_sub] at ht
    rw [norm_sub_rev]
    exact ht.symm
  have he : (T₀, y₀) = e := reception_unique hG₀ hr₀ h₀
  rw [he]
  exact (reception_chart_boostD hn hv hnull hfut hG).2 T y h

/-! ### With errors -/

theorem minkowskiInner_comm (e f : ℝ × E) : minkowskiInner e f = minkowskiInner f e := by
  simp only [minkowskiInner, real_inner_comm f.2 e.2]
  ring

/-- ★★ **The geometry constant of a reception chart.** In finite dimension, a spanning family
bounds every vector of spacetime by its Minkowski products with the family. -/
theorem exists_reception_const [Fintype ι] [FiniteDimensional ℝ E] {w : ι → ℝ × E}
    (hG : Submodule.span ℝ (Set.range w) = ⊤) :
    ∃ K : ℝ, 0 < K ∧ ∀ z : ℝ × E, ‖z‖ ≤ K * ∑ i, |minkowskiInner z (w i)| := by
  set f : ℝ × E →ₗ[ℝ] (ι → ℝ) := LinearMap.pi fun i => minkowskiFunctional (w i) with hf
  have hfa : ∀ z i, f z i = minkowskiInner z (w i) := fun z i => by
    simp only [hf, LinearMap.pi_apply]
    exact minkowskiInner_comm _ _
  have hinj : Function.Injective f := by
    rw [injective_iff_map_eq_zero]
    intro z hz0
    exact eq_zero_of_minkowskiInner_eq_zero hG fun i => by rw [← hfa, hz0, Pi.zero_apply]
  obtain ⟨K, hK, hA⟩ := (LinearMap.injective_iff_antilipschitz f).1 hinj
  refine ⟨K, by exact_mod_cast hK, fun z => ?_⟩
  have h1 := hA.le_mul_norm (map_zero f) z
  have h2 : ‖f z‖ ≤ ∑ i, |minkowskiInner z (w i)| := by
    refine (pi_norm_le_iff_of_nonneg (Finset.sum_nonneg fun i _ => abs_nonneg _)).2 fun i => ?_
    rw [Real.norm_eq_abs, hfa]
    exact Finset.single_le_sum (f := fun i => |minkowskiInner z (w i)|)
      (fun i _ => abs_nonneg _) (Finset.mem_univ i)
  exact h1.trans (mul_le_mul_of_nonneg_left h2 K.coe_nonneg)

/-- The squares of two close numbers are close, in terms of the nonnegative one. -/
theorem abs_sq_sub_sq_le_left {a b δ : ℝ} (ha : 0 ≤ a) (h : |a - b| ≤ δ) :
    |b ^ 2 - a ^ 2| ≤ δ * (2 * a + δ) := by
  have hab := abs_le.1 h
  have h2 : |b + a| ≤ 2 * a + δ := by
    rw [abs_le]
    constructor <;> linarith [hab.1, hab.2]
  rw [show b ^ 2 - a ^ 2 = (b - a) * (b + a) by ring, abs_mul, abs_sub_comm b a]
  exact mul_le_mul h h2 (abs_nonneg _) ((abs_nonneg _).trans h)

/-- ★★★ **The reception chart is stable.** The event is at `(T, y)`: `‖y − q i‖ = s i − T`. A
candidate `(T', y')` that fits the readings within `δ i`, `|‖y' − q i‖ − (s i − T')| ≤ δ i`, is
within `K Σ_i (δ i (2a_i + δ i) + δ i₀ (2a_{i₀} + δ i₀))/2` of the event in time and in place,
where `a_i = ‖y' − q i‖` are the candidate's own distances and `K` is the geometry constant. The
event itself is a candidate with every `δ i = 0`. -/
theorem reception_stable [Fintype ι] {s : ι → ℝ} {q : ι → E} {i₀ : ι} {K : ℝ} (hK0 : 0 ≤ K)
    (hK : ∀ z : ℝ × E, ‖z‖ ≤ K * ∑ i, |minkowskiInner z (s i - s i₀, q i - q i₀)|)
    {T T' : ℝ} {y y' : E} (h : ∀ i, ‖y - q i‖ = s i - T) {δ : ι → ℝ}
    (h' : ∀ i, |‖y' - q i‖ - (s i - T')| ≤ δ i) :
    ‖((T' - T, y' - y) : ℝ × E)‖
      ≤ K * ∑ i, (δ i * (2 * ‖y' - q i‖ + δ i) + δ i₀ * (2 * ‖y' - q i₀‖ + δ i₀)) / 2 := by
  refine (hK _).trans (mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun i _ => ?_) hK0)
  have he := two_inner_sub_eq y y' (q i₀) (q i)
  rw [h i₀, h i] at he
  have h1 := abs_sq_sub_sq_le_left (norm_nonneg (y' - q i₀)) (h' i₀)
  have h2 := abs_sq_sub_sq_le_left (norm_nonneg (y' - q i)) (h' i)
  have e2 : 2 * minkowskiInner ((T' - T, y' - y) : ℝ × E) (s i - s i₀, q i - q i₀)
      = ((s i₀ - T') ^ 2 - ‖y' - q i₀‖ ^ 2) - ((s i - T') ^ 2 - ‖y' - q i‖ ^ 2) := by
    simp only [minkowskiInner]
    linear_combination (-1 : ℝ) * he
  have h3 : |2 * minkowskiInner ((T' - T, y' - y) : ℝ × E) (s i - s i₀, q i - q i₀)|
      ≤ δ i * (2 * ‖y' - q i‖ + δ i) + δ i₀ * (2 * ‖y' - q i₀‖ + δ i₀) := by
    rw [e2]
    exact (abs_sub _ _).trans (by linarith)
  rw [abs_mul, abs_two] at h3
  linarith

/-- ★★★ **A moving group's chart from receptions, with errors.** In the setting of
`reception_chart_boostD`, a time and place `(T, y)` that fit the corrected readings within
`δ i` are within the bound of `reception_stable` of the boost of the event. -/
theorem reception_chart_boostD_stable [Fintype ι] {n : E} (hn : ‖n‖ = 1) {v : ℝ}
    (hv : |v| < 1) {p : ι → E} {t : ι → ℝ} {e : ℝ × E}
    (hnull : ∀ i, minkowskiSqD ((t i, p i + (v * t i) • n) - e) = 0)
    (hfut : ∀ i, 0 ≤ ((t i, p i + (v * t i) • n) - e).1) {i₀ : ι} {K : ℝ} (hK0 : 0 ≤ K)
    (hK : ∀ z : ℝ × E, ‖z‖ ≤ K * ∑ i, |minkowskiInner z
      ((t i / boostGamma v - v * ⟪n, comovingPlace n v (p i)⟫)
        - (t i₀ / boostGamma v - v * ⟪n, comovingPlace n v (p i₀)⟫),
        comovingPlace n v (p i) - comovingPlace n v (p i₀))|)
    {T : ℝ} {y : E} {δ : ι → ℝ}
    (h : ∀ i, |‖y - comovingPlace n v (p i)‖
      - (t i / boostGamma v - v * ⟪n, comovingPlace n v (p i)⟫ - T)| ≤ δ i) :
    ‖((T - (boostD n v e).1, y - (boostD n v e).2) : ℝ × E)‖
      ≤ K * ∑ i, (δ i * (2 * ‖y - comovingPlace n v (p i)‖ + δ i)
        + δ i₀ * (2 * ‖y - comovingPlace n v (p i₀)‖ + δ i₀)) / 2 :=
  reception_stable (s := fun i => t i / boostGamma v - v * ⟪n, comovingPlace n v (p i)⟫)
    (q := fun i => comovingPlace n v (p i)) hK0 hK
    (fun i => reception_boostD hn hv (boostD_started_worldline hn hv (p i) (t i)) (hnull i)
      (hfut i)) h

end CSD.RecordLayer
