/-
Copyright (c) 2026 Zayn Blore. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zayn Blore
-/
module

public import CsdLean4.RecordLayer.RecordedHolonomy
public import CsdLean4.RecordLayer.EffectiveMetric
public import CsdLean4.RecordLayer.ThreeGroupsLimit
public import CsdLean4.RecordLayer.TwoSpeedsFamily

/-!
# The family's holonomy, read from records: flow to counts to charts to transitions

**Category:** 7-SigmaLayer (the record layer). BACKLOG #447, RS11, tasks 4, 5, 6 and 7, owed
item (b) of block (31): the gap between the flow and the holonomy test; the architecture is
`specs/operational-spacetime-architecture.md` §8 (nodes C4, C6, C7). No new assumption.

`twoEvent_transitions` (UD-481) showed that the family's two shared events do not fix the map
between two groups' charts, so no holonomy could be read from its records. Here five events
are read by each of three groups (at rest, at `3/5` along the first axis, at `3/5` along the
second), the maps between the groups' charts are whatever linear maps fit the recorded
separations, and the product of those maps around the triangle of groups is bounded.

* `stdEvent`, ★★ `isFrame_stdEvent` — four separations of size `U` along the time and the
  three axes are a frame with conditioning `4/U`;
* `boostCLM`, `norm_boostCLM_le`, `famBx`, `famBx'`, `famBy`, `famBy'` and their norms and
  inverses — the family's boosts as bounded linear maps;
* `fitsFive_shift` — a point fits readings shifted by a time, at places shifted by a place,
  exactly when the point shifted back fits the unshifted ones;
* ★★★ `recorded_holonomy_three_groups` — **kinematic.** Three groups' chart points of five
  events, each within the groups' chart errors (`22 e`, `18 e`, `18 e`) of the events'
  coordinates, `e ≤ U/10000`. **Any three linear maps that fit the recorded separations
  within `e` have a product around the triangle within `53456 e / U` of the identity**;
* ★★★ `recorded_holonomy_three_overlaps` — the same with **different events on each
  overlap**, at three scales: within `28080 e/U₁ + 17376 e/U₂ + 8000 e/U₃`;
* ★★★ `torus_recorded_holonomy` — **dynamical: from the flow to the holonomy.** For
  `k ≥ 508`, `Q ≥ 10⁴⁰ k⁸`, `L = 65536 Q k` and reading times in the windows there are tick
  counts, each of its own flow, such that for any points fitting the three groups' readings
  of the five events within `52 Q`, **every triple of linear maps fitted to the recorded
  separations within `52 Q` has a product within `2715/k` of the identity.**

## Exact scope

* **This is the flat case, and the answer is the expected one**: a holonomy within `2715/k`
  of the identity, tending to none along the family. What it adds is that the holonomy is
  now a quantity read from records of the flow, with a bound, and no longer a property of
  maps written down in advance.
* **The events' coordinates in each group's chart are supplied.** The four further events
  are read by the first event's clocks moved to the event: the same five places about the
  event's place, the same counts, the event's time in the group's chart added to each
  reading. That an event elsewhere is read by the same runs is the lattice's translation
  symmetry (`siteShiftOp_conserved`, UD-482) and is not proved for these flows. So the
  boosts between the groups enter through the supplied places and offsets (the author's
  decision under UO-28), and the dynamics contributes the bound on the errors.
* **The dynamical theorem uses the same five events on the three overlaps.** The kinematic
  theorem for different events on each overlap is `recorded_holonomy_three_overlaps`; its
  dynamical form (more runs, as the first event's, moved) is not written out.
* **Any fitted maps**: nothing is assumed about them, not even that they are boosts. The
  bound is in the operator norm for the norm `max(|t|, ‖x‖)` of space-time.
* Fifteen of the thirty flows are used (each group's five clocks of the first event);
  `k ≥ 508`; each run from its prepared start on the fibre; flow times (UA-7).

References: `specs/future-work.md` (records to spacetime); `specs/BACKLOG.md` #447;
`specs/operational-spacetime-architecture.md` (§8, C4, C6, C7);
`specs/unified-record-spacetime-plan.md` (UO-28, UD-342, UD-346, UD-447, UD-474, UD-481,
UD-482, UD-483, UD-484); `RecordLayer/RecordedHolonomy.lean` (`transition_determined`,
`norm_comp₃_sub_le`, `IsFrame`); `RecordLayer/EffectiveMetric.lean` (`boostLin`);
`RecordLayer/ReceptionChartLinear.lean` (`moving_chart_linear`, `rest_chart_linear_first`);
`RecordLayer/ThirdGroupFamily.lean` (`cross_chart_linear`, `torus_cross_family_charts`);
`RecordLayer/UnifiedTorusFamilyLimit.lean` (`torus_family_counts_readings`);
`RecordLayer/MetricConditions.lean` (`twoEvent_transitions`).
-/

@[expose] public section

open RealInnerProductSpace

noncomputable section

namespace CSD.RecordLayer

/-! ### The boosts as bounded maps -/

section Boost

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- The boost as a bounded linear map. -/
def boostCLM {n : E} (hn : ‖n‖ = 1) {v : ℝ} (hv : |v| < 1) : (ℝ × E) →L[ℝ] (ℝ × E) :=
  (boostLin n v).mkContinuous (boostGamma v * (1 + |v|)) fun e => norm_boostD_le hn hv e

theorem boostCLM_apply {n : E} (hn : ‖n‖ = 1) {v : ℝ} (hv : |v| < 1) (e : ℝ × E) :
    boostCLM hn hv e = boostD n v e := rfl

theorem norm_boostCLM_le {n : E} (hn : ‖n‖ = 1) {v : ℝ} (hv : |v| < 1) :
    ‖boostCLM hn hv‖ ≤ boostGamma v * (1 + |v|) :=
  LinearMap.mkContinuous_norm_le _ (mul_nonneg (boostGamma_pos hv).le (by positivity)) _

end Boost

/-- Space-time of the family's charts. -/
abbrev FamST : Type := ℝ × EuclideanSpace ℝ (Fin 3)

/-- The boost at `3/5` along the first axis: the resting chart to the moving group's. -/
def famBx : FamST →L[ℝ] FamST := boostCLM norm_fiveDir abs_three_fifths_lt_one

/-- Its inverse. -/
def famBx' : FamST →L[ℝ] FamST := boostCLM norm_fiveDir abs_neg_three_fifths_lt_one

/-- The boost at `3/5` along the second axis: the resting chart to the third group's. -/
def famBy : FamST →L[ℝ] FamST := boostCLM norm_crossE abs_three_fifths_lt_one

/-- Its inverse. -/
def famBy' : FamST →L[ℝ] FamST := boostCLM norm_crossE abs_neg_three_fifths_lt_one

theorem norm_famBx_le : ‖famBx‖ ≤ 2 :=
  (norm_boostCLM_le _ _).trans_eq boostGamma_three_fifths_mul

theorem norm_famBx'_le : ‖famBx'‖ ≤ 2 :=
  (norm_boostCLM_le _ _).trans_eq boostGamma_neg_three_fifths_mul

theorem norm_famBy_le : ‖famBy‖ ≤ 2 :=
  (norm_boostCLM_le _ _).trans_eq boostGamma_three_fifths_mul

theorem norm_famBy'_le : ‖famBy'‖ ≤ 2 :=
  (norm_boostCLM_le _ _).trans_eq boostGamma_neg_three_fifths_mul

theorem famBx'_famBx (v : FamST) : famBx' (famBx v) = v :=
  boostD_neg_boostD norm_fiveDir abs_three_fifths_lt_one v

theorem famBx_famBx' (v : FamST) : famBx (famBx' v) = v := by
  have h := boostD_neg_boostD norm_fiveDir abs_neg_three_fifths_lt_one v
  rwa [neg_neg] at h

theorem famBy'_famBy (v : FamST) : famBy' (famBy v) = v :=
  boostD_neg_boostD norm_crossE abs_three_fifths_lt_one v

theorem famBy_famBy' (v : FamST) : famBy (famBy' v) = v := by
  have h := boostD_neg_boostD norm_crossE abs_neg_three_fifths_lt_one v
  rwa [neg_neg] at h

/-! ### Four separations that span -/

/-- **Four separations of size `U`**: along the time and along the three axes. -/
def stdEvent (U : ℝ) : Fin 4 → FamST :=
  ![(U, 0), (0, U • EuclideanSpace.single 0 1), (0, U • EuclideanSpace.single 1 1),
    (0, U • EuclideanSpace.single 2 1)]

/-- ★★ **They are a frame with conditioning `4/U`.** -/
theorem isFrame_stdEvent {U : ℝ} (hU : 0 < U) : IsFrame (stdEvent U) (4 / U) := by
  intro v
  refine ⟨![v.1 / U, v.2 0 / U, v.2 1 / U, v.2 2 / U], ?_, ?_⟩
  · rw [Fin.sum_univ_four]
    refine Prod.ext ?_ ?_
    · simp [stdEvent]
      field_simp
    · ext j
      fin_cases j <;> simp [stdEvent] <;> field_simp
  · rw [Fin.sum_univ_four]
    have h0 : |v.1| ≤ ‖v‖ := norm_fst_le v
    have hs := norm_snd_le v
    have h1 : |v.2 0| ≤ ‖v‖ := (PiLp.norm_apply_le v.2 0).trans hs
    have h2 : |v.2 1| ≤ ‖v‖ := (PiLp.norm_apply_le v.2 1).trans hs
    have h3 : |v.2 2| ≤ ‖v‖ := (PiLp.norm_apply_le v.2 2).trans hs
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
      Matrix.cons_val_three, Matrix.head_cons, Matrix.tail_cons, abs_div, abs_of_pos hU]
    rw [div_mul_eq_mul_div, ← add_div, ← add_div, ← add_div, div_le_div_iff_of_pos_right hU]
    linarith

/-- A point fits readings shifted by `T'`, at places shifted by `y'`, when the point shifted
back fits the unshifted ones. -/
theorem fitsFive_shift {P : Fin 5 → EuclideanSpace ℝ (Fin 3)} {σ : Fin 5 → ℝ}
    {e T T' : ℝ} {y y' : EuclideanSpace ℝ (Fin 3)}
    (h : FitsFive (fun i => y' + P i) (fun i => σ i + T') e T y) :
    FitsFive P σ e (T - T') (y - y') := by
  intro i
  have h1 : |‖y - (y' + P i)‖ - (σ i + T' - T)| ≤ e := h i
  rwa [show y - (y' + P i) = y - y' - P i by abel,
    show σ i + T' - T = σ i - (T - T') by ring] at h1

/-! ### The kinematic half -/

set_option maxHeartbeats 1600000 in
/-- ★★★ **A holonomy read from three groups' records of five events.** `a`, `b`, `c` are the
chart points of five events (the origin and four at `stdEvent U`) by the resting group, the
group at `3/5` along the first axis and the group at `3/5` along the second, within `22 e`,
`18 e`, `18 e` of the events' coordinates in each chart, `e ≤ U/10000`. Any linear maps
`T_AB`, `T_BC`, `T_CA` that carry the recorded separations of one chart to those of the
other within `e` have a product within `53456 e/U` of the identity. -/
theorem recorded_holonomy_three_groups {U e : ℝ} (hU : 0 < U) (he0 : 0 ≤ e)
    (he : e ≤ U / 10000) {a b c : Fin 5 → FamST}
    (ha0 : ‖a 0‖ ≤ 22 * e) (ha : ∀ k : Fin 4, ‖a k.succ - stdEvent U k‖ ≤ 22 * e)
    (hb0 : ‖b 0‖ ≤ 18 * e) (hb : ∀ k : Fin 4, ‖b k.succ - famBx (stdEvent U k)‖ ≤ 18 * e)
    (hc0 : ‖c 0‖ ≤ 18 * e) (hc : ∀ k : Fin 4, ‖c k.succ - famBy (stdEvent U k)‖ ≤ 18 * e)
    {TAB TBC TCA : FamST →L[ℝ] FamST}
    (fAB : ∀ k : Fin 4, ‖(a k.succ - a 0) - TAB (b k.succ - b 0)‖ ≤ e)
    (fBC : ∀ k : Fin 4, ‖(b k.succ - b 0) - TBC (c k.succ - c 0)‖ ≤ e)
    (fCA : ∀ k : Fin 4, ‖(c k.succ - c 0) - TCA (a k.succ - a 0)‖ ≤ e) :
    ‖TAB.comp (TBC.comp TCA) - ContinuousLinearMap.id ℝ FamST‖ ≤ 53456 * e / U := by
  have hκA : (0 : ℝ) ≤ 4 / U := by positivity
  have hκB : (0 : ℝ) ≤ 8 / U := by positivity
  have FA := isFrame_stdEvent hU
  have FB : IsFrame (fun k => famBx (stdEvent U k)) (8 / U) :=
    (FA.map hκA (Λ := famBx) (Λ' := famBx') famBx_famBx').mono (by
      rw [show (8 : ℝ) / U = 4 / U * 2 by ring]
      exact mul_le_mul_of_nonneg_left norm_famBx'_le hκA)
  have FC : IsFrame (fun k => famBy (stdEvent U k)) (8 / U) :=
    (FA.map hκA (Λ := famBy) (Λ' := famBy') famBy_famBy').mono (by
      rw [show (8 : ℝ) / U = 4 / U * 2 by ring]
      exact mul_le_mul_of_nonneg_left norm_famBy'_le hκA)
  -- the recorded separations against the ideal ones
  have sa : ∀ k : Fin 4, ‖a k.succ - a 0 - stdEvent U k‖ ≤ 44 * e := fun k => by
    rw [show a k.succ - a 0 - stdEvent U k = (a k.succ - stdEvent U k) - a 0 by abel]
    exact (norm_sub_le _ _).trans (by linarith [ha k])
  have sb : ∀ k : Fin 4, ‖b k.succ - b 0 - famBx (stdEvent U k)‖ ≤ 36 * e := fun k => by
    rw [show b k.succ - b 0 - famBx (stdEvent U k)
      = (b k.succ - famBx (stdEvent U k)) - b 0 by abel]
    exact (norm_sub_le _ _).trans (by linarith [hb k])
  have sc : ∀ k : Fin 4, ‖c k.succ - c 0 - famBy (stdEvent U k)‖ ≤ 36 * e := fun k => by
    rw [show c k.succ - c 0 - famBy (stdEvent U k)
      = (c k.succ - famBy (stdEvent U k)) - c 0 by abel]
    exact (norm_sub_le _ _).trans (by linarith [hc k])
  have hx : e / U ≤ 1 / 10000 := by
    rw [div_le_iff₀ hU]
    linarith
  have hx0 : 0 ≤ e / U := div_nonneg he0 hU.le
  -- the three transitions are determined
  have dAB : ‖TAB - famBx'‖ ≤ 1872 * (e / U) := by
    have h := transition_determined FB hκB (T := TAB) (Λ := famBx')
      (u := fun k => b k.succ - b 0) (w := fun k => a k.succ - a 0) sb
      (fun k => by rw [famBx'_famBx]; exact sa k) fAB (by
        rw [show 8 / U * (36 * e) = 288 * (e / U) by ring]
        linarith)
    refine h.trans ?_
    have hn := norm_famBx'_le
    have : 36 * e * ‖famBx'‖ ≤ 36 * e * 2 := mul_le_mul_of_nonneg_left hn (by positivity)
    have h2 : 2 * (8 / U) * (e + 44 * e + 36 * e * ‖famBx'‖)
        ≤ 2 * (8 / U) * (e + 44 * e + 36 * e * 2) :=
      mul_le_mul_of_nonneg_left (by linarith) (by positivity)
    rw [show 2 * (8 / U) * (e + 44 * e + 36 * e * 2) = 1872 * (e / U) by ring] at h2
    exact h2
  have nBC : ‖famBx.comp famBy'‖ ≤ 4 := by
    refine (ContinuousLinearMap.opNorm_comp_le _ _).trans ?_
    have := mul_le_mul norm_famBx_le norm_famBy'_le (norm_nonneg _) (by norm_num)
    linarith
  have dBC : ‖TBC - famBx.comp famBy'‖ ≤ 2896 * (e / U) := by
    have h := transition_determined FC hκB (T := TBC) (Λ := famBx.comp famBy')
      (u := fun k => c k.succ - c 0) (w := fun k => b k.succ - b 0) sc
      (fun k => by
        rw [ContinuousLinearMap.comp_apply, famBy'_famBy]
        exact sb k) fBC (by
        rw [show 8 / U * (36 * e) = 288 * (e / U) by ring]
        linarith)
    refine h.trans ?_
    have : 36 * e * ‖famBx.comp famBy'‖ ≤ 36 * e * 4 :=
      mul_le_mul_of_nonneg_left nBC (by positivity)
    have h2 : 2 * (8 / U) * (e + 36 * e + 36 * e * ‖famBx.comp famBy'‖)
        ≤ 2 * (8 / U) * (e + 36 * e + 36 * e * 4) :=
      mul_le_mul_of_nonneg_left (by linarith) (by positivity)
    rw [show 2 * (8 / U) * (e + 36 * e + 36 * e * 4) = 2896 * (e / U) by ring] at h2
    exact h2
  have dCA : ‖TCA - famBy‖ ≤ 1000 * (e / U) := by
    have h := transition_determined FA hκA (T := TCA) (Λ := famBy)
      (u := fun k => a k.succ - a 0) (w := fun k => c k.succ - c 0) sa sc fCA (by
        rw [show 4 / U * (44 * e) = 176 * (e / U) by ring]
        linarith)
    refine h.trans ?_
    have hn := norm_famBy_le
    have : 44 * e * ‖famBy‖ ≤ 44 * e * 2 := mul_le_mul_of_nonneg_left hn (by positivity)
    have h2 : 2 * (4 / U) * (e + 36 * e + 44 * e * ‖famBy‖)
        ≤ 2 * (4 / U) * (e + 36 * e + 44 * e * 2) :=
      mul_le_mul_of_nonneg_left (by linarith) (by positivity)
    rw [show 2 * (4 / U) * (e + 36 * e + 44 * e * 2) = 1000 * (e / U) by ring] at h2
    exact h2
  -- the ideal product is the identity
  have hid : famBx'.comp ((famBx.comp famBy').comp famBy) = ContinuousLinearMap.id ℝ FamST := by
    refine ContinuousLinearMap.ext fun v => ?_
    show famBx' (famBx (famBy' (famBy v))) = v
    rw [famBy'_famBy, famBx'_famBx]
  have hprod := norm_comp₃_sub_le dAB dBC dCA
  rw [hid] at hprod
  refine hprod.trans ?_
  have n1 := norm_famBx'_le
  have n3 := norm_famBy_le
  have p1 : ‖famBx.comp famBy'‖ + 2896 * (e / U) ≤ 5 := by linarith
  have p3 : ‖famBy‖ + 1000 * (e / U) ≤ 3 := by linarith
  have q1 : (0 : ℝ) ≤ 1872 * (e / U) := by positivity
  have q2 : (0 : ℝ) ≤ 2896 * (e / U) := by positivity
  have q3 : (0 : ℝ) ≤ 1000 * (e / U) := by positivity
  have t1 : 1872 * (e / U) * (‖famBx.comp famBy'‖ + 2896 * (e / U))
        * (‖famBy‖ + 1000 * (e / U)) ≤ 1872 * (e / U) * 5 * 3 :=
    mul_le_mul (mul_le_mul_of_nonneg_left p1 q1) p3 (by positivity) (by positivity)
  have t2 : ‖famBx'‖ * (2896 * (e / U)) * (‖famBy‖ + 1000 * (e / U))
      ≤ 2 * (2896 * (e / U)) * 3 :=
    mul_le_mul (mul_le_mul_of_nonneg_right n1 q2) p3 (by positivity) (by positivity)
  have t3 : ‖famBx'‖ * ‖famBx.comp famBy'‖ * (1000 * (e / U)) ≤ 2 * 4 * (1000 * (e / U)) :=
    mul_le_mul_of_nonneg_right (mul_le_mul n1 nBC (norm_nonneg _) (by norm_num)) q3
  rw [show 53456 * e / U = 53456 * (e / U) by ring]
  linarith

/-! ### Different events on the three overlaps -/

/-- The frame of a group's chart at the scale `U`, from the resting frame's. -/
theorem isFrame_famBx_stdEvent {U : ℝ} (hU : 0 < U) :
    IsFrame (fun k => famBx (stdEvent U k)) (8 / U) :=
  ((isFrame_stdEvent hU).map (by positivity) (Λ := famBx) (Λ' := famBx') famBx_famBx').mono (by
    rw [show (8 : ℝ) / U = 4 / U * 2 by ring]
    exact mul_le_mul_of_nonneg_left norm_famBx'_le (by positivity))

theorem isFrame_famBy_stdEvent {U : ℝ} (hU : 0 < U) :
    IsFrame (fun k => famBy (stdEvent U k)) (8 / U) :=
  ((isFrame_stdEvent hU).map (by positivity) (Λ := famBy) (Λ' := famBy') famBy_famBy').mono (by
    rw [show (8 : ℝ) / U = 4 / U * 2 by ring]
    exact mul_le_mul_of_nonneg_left norm_famBy'_le (by positivity))

/-- A recorded separation against the ideal one, from the two chart points' errors. -/
theorem norm_sep_sub_le {p : Fin 5 → FamST} {f : Fin 4 → FamST} {ε : ℝ} (h0 : ‖p 0‖ ≤ ε)
    (h : ∀ k : Fin 4, ‖p k.succ - f k‖ ≤ ε) (k : Fin 4) :
    ‖p k.succ - p 0 - f k‖ ≤ 2 * ε := by
  rw [show p k.succ - p 0 - f k = (p k.succ - f k) - p 0 by abel]
  exact (norm_sub_le _ _).trans (by linarith [h k])

set_option maxHeartbeats 1600000 in
/-- ★★★ **A holonomy read from different events on each overlap.** The resting group and the
group at `3/5` along the first axis share five events at the scale `U₁`; that group and the
group at `3/5` along the second axis share five at the scale `U₂`; the third and the resting
group share five at the scale `U₃`. With chart points within the groups' errors and
`e ≤ Uᵢ/10000`, any three linear maps fitted to the recorded separations within `e` have a
product within `28080 e/U₁ + 17376 e/U₂ + 8000 e/U₃` of the identity. -/
theorem recorded_holonomy_three_overlaps {U₁ U₂ U₃ e : ℝ} (hU₁ : 0 < U₁) (hU₂ : 0 < U₂)
    (hU₃ : 0 < U₃) (he0 : 0 ≤ e) (he₁ : e ≤ U₁ / 10000) (he₂ : e ≤ U₂ / 10000)
    (he₃ : e ≤ U₃ / 10000) {a b b' c c' a' : Fin 5 → FamST}
    (ha0 : ‖a 0‖ ≤ 22 * e) (ha : ∀ k : Fin 4, ‖a k.succ - stdEvent U₁ k‖ ≤ 22 * e)
    (hb0 : ‖b 0‖ ≤ 18 * e) (hb : ∀ k : Fin 4, ‖b k.succ - famBx (stdEvent U₁ k)‖ ≤ 18 * e)
    (hb'0 : ‖b' 0‖ ≤ 18 * e)
    (hb' : ∀ k : Fin 4, ‖b' k.succ - famBx (stdEvent U₂ k)‖ ≤ 18 * e)
    (hc0 : ‖c 0‖ ≤ 18 * e) (hc : ∀ k : Fin 4, ‖c k.succ - famBy (stdEvent U₂ k)‖ ≤ 18 * e)
    (hc'0 : ‖c' 0‖ ≤ 18 * e)
    (hc' : ∀ k : Fin 4, ‖c' k.succ - famBy (stdEvent U₃ k)‖ ≤ 18 * e)
    (ha'0 : ‖a' 0‖ ≤ 22 * e) (ha' : ∀ k : Fin 4, ‖a' k.succ - stdEvent U₃ k‖ ≤ 22 * e)
    {TAB TBC TCA : FamST →L[ℝ] FamST}
    (fAB : ∀ k : Fin 4, ‖(a k.succ - a 0) - TAB (b k.succ - b 0)‖ ≤ e)
    (fBC : ∀ k : Fin 4, ‖(b' k.succ - b' 0) - TBC (c k.succ - c 0)‖ ≤ e)
    (fCA : ∀ k : Fin 4, ‖(c' k.succ - c' 0) - TCA (a' k.succ - a' 0)‖ ≤ e) :
    ‖TAB.comp (TBC.comp TCA) - ContinuousLinearMap.id ℝ FamST‖
      ≤ 28080 * (e / U₁) + 17376 * (e / U₂) + 8000 * (e / U₃) := by
  have hx₁ : e / U₁ ≤ 1 / 10000 := by rw [div_le_iff₀ hU₁]; linarith
  have hx₂ : e / U₂ ≤ 1 / 10000 := by rw [div_le_iff₀ hU₂]; linarith
  have hx₃ : e / U₃ ≤ 1 / 10000 := by rw [div_le_iff₀ hU₃]; linarith
  have h0₁ : 0 ≤ e / U₁ := div_nonneg he0 hU₁.le
  have h0₂ : 0 ≤ e / U₂ := div_nonneg he0 hU₂.le
  have h0₃ : 0 ≤ e / U₃ := div_nonneg he0 hU₃.le
  have sa := norm_sep_sub_le ha0 ha
  have sb := norm_sep_sub_le hb0 hb
  have sb' := norm_sep_sub_le hb'0 hb'
  have sc := norm_sep_sub_le hc0 hc
  have sc' := norm_sep_sub_le hc'0 hc'
  have sa' := norm_sep_sub_le ha'0 ha'
  have dAB : ‖TAB - famBx'‖ ≤ 1872 * (e / U₁) := by
    have h := transition_determined (isFrame_famBx_stdEvent hU₁) (by positivity) (T := TAB)
      (Λ := famBx') (u := fun k => b k.succ - b 0) (w := fun k => a k.succ - a 0) sb
      (fun k => by rw [famBx'_famBx]; exact sa k) fAB (by
        rw [show 8 / U₁ * (2 * (18 * e)) = 288 * (e / U₁) by ring]
        linarith)
    refine h.trans ?_
    have : 2 * (18 * e) * ‖famBx'‖ ≤ 2 * (18 * e) * 2 :=
      mul_le_mul_of_nonneg_left norm_famBx'_le (by positivity)
    have h2 : 2 * (8 / U₁) * (e + 2 * (22 * e) + 2 * (18 * e) * ‖famBx'‖)
        ≤ 2 * (8 / U₁) * (e + 2 * (22 * e) + 2 * (18 * e) * 2) :=
      mul_le_mul_of_nonneg_left (by linarith) (by positivity)
    rw [show 2 * (8 / U₁) * (e + 2 * (22 * e) + 2 * (18 * e) * 2) = 1872 * (e / U₁) by
      ring] at h2
    exact h2
  have nBC : ‖famBx.comp famBy'‖ ≤ 4 := by
    refine (ContinuousLinearMap.opNorm_comp_le _ _).trans ?_
    have := mul_le_mul norm_famBx_le norm_famBy'_le (norm_nonneg _) (by norm_num)
    linarith
  have dBC : ‖TBC - famBx.comp famBy'‖ ≤ 2896 * (e / U₂) := by
    have h := transition_determined (isFrame_famBy_stdEvent hU₂) (by positivity) (T := TBC)
      (Λ := famBx.comp famBy') (u := fun k => c k.succ - c 0)
      (w := fun k => b' k.succ - b' 0) sc
      (fun k => by
        rw [ContinuousLinearMap.comp_apply, famBy'_famBy]
        exact sb' k) fBC (by
        rw [show 8 / U₂ * (2 * (18 * e)) = 288 * (e / U₂) by ring]
        linarith)
    refine h.trans ?_
    have : 2 * (18 * e) * ‖famBx.comp famBy'‖ ≤ 2 * (18 * e) * 4 :=
      mul_le_mul_of_nonneg_left nBC (by positivity)
    have h2 : 2 * (8 / U₂) * (e + 2 * (18 * e) + 2 * (18 * e) * ‖famBx.comp famBy'‖)
        ≤ 2 * (8 / U₂) * (e + 2 * (18 * e) + 2 * (18 * e) * 4) :=
      mul_le_mul_of_nonneg_left (by linarith) (by positivity)
    rw [show 2 * (8 / U₂) * (e + 2 * (18 * e) + 2 * (18 * e) * 4) = 2896 * (e / U₂) by
      ring] at h2
    exact h2
  have dCA : ‖TCA - famBy‖ ≤ 1000 * (e / U₃) := by
    have h := transition_determined (isFrame_stdEvent hU₃) (by positivity) (T := TCA)
      (Λ := famBy) (u := fun k => a' k.succ - a' 0) (w := fun k => c' k.succ - c' 0) sa' sc'
      fCA (by
        rw [show 4 / U₃ * (2 * (22 * e)) = 176 * (e / U₃) by ring]
        linarith)
    refine h.trans ?_
    have : 2 * (22 * e) * ‖famBy‖ ≤ 2 * (22 * e) * 2 :=
      mul_le_mul_of_nonneg_left norm_famBy_le (by positivity)
    have h2 : 2 * (4 / U₃) * (e + 2 * (18 * e) + 2 * (22 * e) * ‖famBy‖)
        ≤ 2 * (4 / U₃) * (e + 2 * (18 * e) + 2 * (22 * e) * 2) :=
      mul_le_mul_of_nonneg_left (by linarith) (by positivity)
    rw [show 2 * (4 / U₃) * (e + 2 * (18 * e) + 2 * (22 * e) * 2) = 1000 * (e / U₃) by
      ring] at h2
    exact h2
  have hid : famBx'.comp ((famBx.comp famBy').comp famBy) = ContinuousLinearMap.id ℝ FamST := by
    refine ContinuousLinearMap.ext fun v => ?_
    show famBx' (famBx (famBy' (famBy v))) = v
    rw [famBy'_famBy, famBx'_famBx]
  have hprod := norm_comp₃_sub_le dAB dBC dCA
  rw [hid] at hprod
  refine hprod.trans ?_
  have n1 := norm_famBx'_le
  have n3 := norm_famBy_le
  have p1 : ‖famBx.comp famBy'‖ + 2896 * (e / U₂) ≤ 5 := by linarith
  have p3 : ‖famBy‖ + 1000 * (e / U₃) ≤ 3 := by linarith
  have q1 : (0 : ℝ) ≤ 1872 * (e / U₁) := by positivity
  have q2 : (0 : ℝ) ≤ 2896 * (e / U₂) := by positivity
  have q3 : (0 : ℝ) ≤ 1000 * (e / U₃) := by positivity
  have t1 : 1872 * (e / U₁) * (‖famBx.comp famBy'‖ + 2896 * (e / U₂))
        * (‖famBy‖ + 1000 * (e / U₃)) ≤ 1872 * (e / U₁) * 5 * 3 :=
    mul_le_mul (mul_le_mul_of_nonneg_left p1 q1) p3 (by positivity) (by positivity)
  have t2 : ‖famBx'‖ * (2896 * (e / U₂)) * (‖famBy‖ + 1000 * (e / U₃))
      ≤ 2 * (2896 * (e / U₂)) * 3 :=
    mul_le_mul (mul_le_mul_of_nonneg_right n1 q2) p3 (by positivity) (by positivity)
  have t3 : ‖famBx'‖ * ‖famBx.comp famBy'‖ * (1000 * (e / U₃)) ≤ 2 * 4 * (1000 * (e / U₃)) :=
    mul_le_mul_of_nonneg_right (mul_le_mul n1 nBC (norm_nonneg _) (by norm_num)) q3
  linarith

/-! ### The dynamical half -/

set_option maxHeartbeats 1600000 in
/-- ★★★ **From the flow to the holonomy.** For `k ≥ 508`, `Q ≥ 10⁴⁰ k⁸`, `L = 65536 Q k`
and reading times in the windows there are tick counts, each of its own flow, such that for
any chart points of five events (the first event and four at `stdEvent (1024 Q k)`) that fit
the three groups' readings within `52 Q`, every triple of linear maps fitted to the recorded
separations within `52 Q` has a product within `2715/k` of the identity. -/
theorem torus_recorded_holonomy {L a b Q k : ℕ} [NeZero L] (hk : 508 ≤ k)
    (hQ : 10 ^ 40 * k ^ 8 ≤ Q) (hL : L = 65536 * Q * k)
    (e₁ : (Fin 3 → ZMod L) × (Fin 2 × Fin 2) ≃ Fin (a + 1))
    (e₂ : ((Fin 3 → ZMod L) × (Fin 2 × Fin 2)) × Fin 2 ≃ Fin (b + 1))
    {t₁ t₂ s₁ s₂ u₁ u₂ : Fin 4 → ℝ} {tE₁ tE₂ sF₁ sF₂ uE₁ uE₂ : ℝ}
    (hw : FamilyWindows Q k t₁ t₂ s₁ s₂ tE₁ tE₂ sF₁ sF₂)
    (hwc : CrossWindows Q k u₁ u₂ uE₁ uE₂) :
    ∃ (N₁ N₂ M₁ M₂ C₁ C₂ : Fin 4 → ℕ) (NE₁ NE₂ MF₁ MF₂ CE₁ CE₂ : ℕ),
      FamilyTickCounts (le_trans (by norm_num) hk) hQ hL e₁ e₂ t₁ t₂ s₁ s₂ tE₁ tE₂ sF₁ sF₂
        N₁ N₂ M₁ M₂ NE₁ NE₂ MF₁ MF₂
      ∧ CrossTickCounts (le_trans (by norm_num) hk) hQ hL e₁ e₂ u₁ u₂ uE₁ uE₂ C₁ C₂ CE₁ CE₂
      ∧ ∀ {pa pb pc : Fin 5 → FamST},
        FitsFive (restPlacesFirst ((Q : ℝ) * k)) (famRestReadings Q M₁ MF₁) (52 * Q)
          (pa 0).1 (pa 0).2 →
        (∀ j : Fin 4, FitsFive
          (fun i => (stdEvent (1024 * ((Q : ℝ) * k)) j).2 + restPlacesFirst ((Q : ℝ) * k) i)
          (fun i => famRestReadings Q M₁ MF₁ i + (stdEvent (1024 * ((Q : ℝ) * k)) j).1)
          (52 * Q) (pa j.succ).1 (pa j.succ).2) →
        FitsFive (movPlaces ((Q : ℝ) * k)) (famMovReadings Q k N₁ NE₁) (52 * Q)
          (pb 0).1 (pb 0).2 →
        (∀ j : Fin 4, FitsFive
          (fun i => (famBx (stdEvent (1024 * ((Q : ℝ) * k)) j)).2 + movPlaces ((Q : ℝ) * k) i)
          (fun i => famMovReadings Q k N₁ NE₁ i
            + (famBx (stdEvent (1024 * ((Q : ℝ) * k)) j)).1)
          (52 * Q) (pb j.succ).1 (pb j.succ).2) →
        FitsFive (crossPlaces ((Q : ℝ) * k)) (crossReadingsFirst Q k C₁ CE₁) (52 * Q)
          (pc 0).1 (pc 0).2 →
        (∀ j : Fin 4, FitsFive
          (fun i => (famBy (stdEvent (1024 * ((Q : ℝ) * k)) j)).2
            + crossPlaces ((Q : ℝ) * k) i)
          (fun i => crossReadingsFirst Q k C₁ CE₁ i
            + (famBy (stdEvent (1024 * ((Q : ℝ) * k)) j)).1)
          (52 * Q) (pc j.succ).1 (pc j.succ).2) →
        ∀ {TAB TBC TCA : FamST →L[ℝ] FamST},
          (∀ j : Fin 4, ‖(pa j.succ - pa 0) - TAB (pb j.succ - pb 0)‖ ≤ 52 * Q) →
          (∀ j : Fin 4, ‖(pb j.succ - pb 0) - TBC (pc j.succ - pc 0)‖ ≤ 52 * Q) →
          (∀ j : Fin 4, ‖(pc j.succ - pc 0) - TCA (pa j.succ - pa 0)‖ ≤ 52 * Q) →
          ‖TAB.comp (TBC.comp TCA) - ContinuousLinearMap.id ℝ FamST‖ ≤ 2715 / k := by
  have hk1 : 1 ≤ k := le_trans (by norm_num) hk
  obtain ⟨N₁, N₂, M₁, M₂, NE₁, NE₂, MF₁, MF₂, hcnt, hrn⟩ :=
    torus_family_counts_readings (a := a) (b := b) hk1 hQ hL e₁ e₂ hw
  obtain ⟨hm₁, -, hr₁, -⟩ := hrn
  obtain ⟨C₁, C₂, CE₁, CE₂, hcc, hn₁, -⟩ :=
    torus_cross_family_charts (a := a) (b := b) hk1 hQ hL e₁ e₂ hwc
  refine ⟨N₁, N₂, M₁, M₂, C₁, C₂, NE₁, NE₂, MF₁, MF₂, CE₁, CE₂, hcnt, hcc, ?_⟩
  intro pa pb pc fa0 fa fb0 fb fc0 fc TAB TBC TCA gAB gBC gCA
  have hQ0 : (0 : ℝ) < Q := by
    have : 0 < Q := lt_of_lt_of_le (Nat.mul_pos (by norm_num) (pow_pos (by omega) 8)) hQ
    exact_mod_cast this
  have hkr : (508 : ℝ) ≤ k := by exact_mod_cast hk
  have hk0 : (0 : ℝ) < k := by linarith
  have hu : (0 : ℝ) < (Q : ℝ) * k := by positivity
  have hU : (0 : ℝ) < 1024 * ((Q : ℝ) * k) := by positivity
  have he52 : 52 * (Q : ℝ) ≤ 52 * ((Q : ℝ) * k) := by nlinarith
  have he24 : 52 * (Q : ℝ) ≤ 24 * ((Q : ℝ) * k) := by nlinarith
  have he : 52 * (Q : ℝ) ≤ 1024 * ((Q : ℝ) * k) / 10000 := by
    rw [le_div_iff₀ (by norm_num)]
    nlinarith
  -- the three groups' chart points
  have a0 : ‖pa 0‖ ≤ 22 * (52 * Q) := by
    obtain ⟨h1, h2⟩ := rest_chart_linear_first hu he24 hr₁ fa0
    rw [sub_zero] at h2
    exact norm_pair_le (h2.trans (by nlinarith)) h1
  have ak : ∀ j : Fin 4, ‖pa j.succ - stdEvent (1024 * ((Q : ℝ) * k)) j‖ ≤ 22 * (52 * Q) :=
    fun j => by
      obtain ⟨h1, h2⟩ := rest_chart_linear_first hu he24 hr₁ (fitsFive_shift (fa j))
      rw [sub_zero] at h2
      exact norm_pair_le (x := pa j.succ - stdEvent (1024 * ((Q : ℝ) * k)) j)
        (h2.trans (by nlinarith)) h1
  have b0 : ‖pb 0‖ ≤ 18 * (52 * Q) := by
    obtain ⟨h1, h2⟩ := moving_chart_linear hu he52 hm₁ fb0
    rw [sub_zero] at h2
    exact norm_pair_le (h2.trans (by nlinarith)) h1
  have bk : ∀ j : Fin 4,
      ‖pb j.succ - famBx (stdEvent (1024 * ((Q : ℝ) * k)) j)‖ ≤ 18 * (52 * Q) := fun j => by
    obtain ⟨h1, h2⟩ := moving_chart_linear hu he52 hm₁ (fitsFive_shift (fb j))
    rw [sub_zero] at h2
    exact norm_pair_le (x := pb j.succ - famBx (stdEvent (1024 * ((Q : ℝ) * k)) j))
      (h2.trans (by nlinarith)) h1
  have c0 : ‖pc 0‖ ≤ 18 * (52 * Q) := by
    obtain ⟨h1, h2⟩ := cross_chart_linear hu he52 hn₁ fc0
    rw [sub_zero] at h2
    exact norm_pair_le (h2.trans (by nlinarith)) h1
  have ck : ∀ j : Fin 4,
      ‖pc j.succ - famBy (stdEvent (1024 * ((Q : ℝ) * k)) j)‖ ≤ 18 * (52 * Q) := fun j => by
    obtain ⟨h1, h2⟩ := cross_chart_linear hu he52 hn₁ (fitsFive_shift (fc j))
    rw [sub_zero] at h2
    exact norm_pair_le (x := pc j.succ - famBy (stdEvent (1024 * ((Q : ℝ) * k)) j))
      (h2.trans (by nlinarith)) h1
  have key := recorded_holonomy_three_groups hU (by positivity) he a0 ak b0 bk c0 ck
    gAB gBC gCA
  refine key.trans ?_
  rw [div_le_div_iff₀ hU hk0]
  nlinarith [mul_pos hQ0 hk0]

end CSD.RecordLayer

end
