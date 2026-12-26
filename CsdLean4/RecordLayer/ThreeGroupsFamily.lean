/-
Copyright (c) 2026 Zayn Blore. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zayn Blore
-/
module

public import CsdLean4.RecordLayer.ThirdGroupFamily
public import CsdLean4.RecordLayer.UnifiedTorusFamilyLimit
public import CsdLean4.RecordLayer.BoostComposition

/-!
# Three groups of five clocks, two events: the charts agree through the boosts

**Category:** 7-SigmaLayer (the record layer). BACKLOG #447, RS10, tasks 9, 11, 12 and 13, owed
item (a); obligations UO-28, UO-30, UO-31. No new assumption.

The family's two groups (UD-346) and the third group of UD-447, which moves at `3/5` of the
lattice's speed along the second axis. The first group is at rest, the second moves at `3/5`
along the first axis, so the three velocities are not on one line. Each group has a chart of
each of the two events from its own clocks' counts. Here the three charts of each event are
compared: the third against the first by the boost along the second axis, and the third
against the second by the inverse boost along the first axis followed by the boost along the
second. The three groups' squared intervals between the two events, each from its own charts
and with no velocity, agree.

* `boostGamma_neg`; ★★★ `three_groups_transverse` — **three groups on two lines are consistent
  within their errors**: if the boost along `n₁` at `u` carries `A`'s chart point within `η₁` of
  `B`'s and the boost along `n₂` at `v` carries `A`'s within `η₂` of `C`'s, then the inverse
  boost along `n₁` followed by the boost along `n₂` carries `B`'s within
  `γ(v)(1 + |v|) γ(u)(1 + |u|) η₁ + η₂` of `C`'s;
* ★★★ `three_groups_charts_linear` — **kinematic**: readings of both events by the three groups
  within `e ≤ 24 Q` of the configuration's distances give: the third group's charts within
  `18 e`, `6 e` of the events; the boost of every resting chart point within `62 e` of every
  third-group chart point; the composite of the two boosts carrying every moving chart point
  within `274 e` of every third-group chart point; and the third group's squared interval
  within `524000 Q e` of the moving group's and `1028000 Q e` of the resting group's;
* ★★★ `torus_three_groups_family` — **dynamical: for `k ≥ 3` there are thirty tick counts, each
  of its own flow, whose readings give those comparisons with `e = 52 Q`, in the unit `Q k`.**

## Exact scope

* **What shrinks.** Every error is a constant times `Q`; the events' separation and the unit
  are of order `Q k`. Against the unit the chart comparisons fall as `1/k`, and the intervals'
  differences against the interval `3072² Q² k²` as `1/k`. The constants are large
  (`274 · 52`, `524000 · 52`). No limit is stated here.
* **The composite of the two boosts is not a boost.** Along two lines the composition carries a
  rotation; the theorem states the composite as it is. It is identified in
  `RecordLayer/BoostRotation.lean` (UD-455): the boost at `3√41/25` along `(−5, 4, 0)/√41`
  followed by the rotation with cosine `40/41`.
* **Thirty flows, not one arena.** The third group's ten runs are those of UD-447, with their
  scope: the second event is read by five further clocks of the group, and each of those runs
  is the configuration's translated so that its messenger starts at the origin.
* **The velocities, the places and the offsets are supplied** (the places are the fabric's,
  the author's decision under UO-28); points that fit are supposed; `k ≥ 3`;
  `Q ≥ 10⁴⁰ k⁸`; flow times (UA-7).
* **Three groups, two lines, one speed.** Agreement of all admissible observers is not
  claimed: a third group at another speed, or on a line that is not an axis, is not built.

References: `specs/future-work.md` (records to spacetime); `specs/BACKLOG.md` #447, #444;
`specs/unified-record-spacetime-plan.md` (UO-28, UO-30, UO-31, UD-342 to UD-347, UD-432,
UD-447, UD-448); `RecordLayer/ThirdGroupFamily.lean` (`torus_cross_family_charts`,
`cross_chart_linear`, `boostD_crossE_second_event`); `RecordLayer/ReceptionChartLinear.lean`
(`two_groups_charts_linear`, `interval_near`); `RecordLayer/UnifiedTorusFamilyLimit.lean`
(`torus_family_counts_readings`, `FamilyTickCounts`, `FamilyWindows`);
`RecordLayer/BoostComposition.lean` (`three_groups_consistent`, `norm_boostD_le`,
`boostD_neg_boostD`).
-/

@[expose] public section

noncomputable section

open CSD.CV CSD.LF4 Projectivization Matrix.UnitaryGroup MeasureTheory NormedSpace Set
open scoped Manifold ContDiff Matrix Matrix.Norms.L2Operator LinearAlgebra.Projectivization
open scoped Topology Kronecker RealInnerProductSpace

namespace CSD.RecordLayer

/-! ### Three groups on two lines -/

section Transverse

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

theorem boostGamma_neg (v : ℝ) : boostGamma (-v) = boostGamma v := by
  simp [boostGamma]

/-- ★★★ **Three observer groups on two lines are consistent within their errors.** Group `B`
moves at `u` along `n₁` relative to `A`, and group `C` at `v` along `n₂` relative to `A`. If the
boost along `n₁` carries `A`'s chart point of an event within `η₁` of `B`'s, and the boost along
`n₂` carries `A`'s within `η₂` of `C`'s, then the inverse boost along `n₁` followed by the boost
along `n₂` carries `B`'s within `γ(v)(1 + |v|) γ(u)(1 + |u|) η₁ + η₂` of `C`'s. -/
theorem three_groups_transverse {n₁ n₂ : E} (hn₁ : ‖n₁‖ = 1) (hn₂ : ‖n₂‖ = 1) {u v : ℝ}
    (hu : |u| < 1) (hv : |v| < 1) {eA eB eC : ℝ × E} {η₁ η₂ : ℝ}
    (h1 : ‖boostD n₁ u eA - eB‖ ≤ η₁) (h2 : ‖boostD n₂ v eA - eC‖ ≤ η₂) :
    ‖boostD n₂ v (boostD n₁ (-u) eB) - eC‖
      ≤ boostGamma v * (1 + |v|) * (boostGamma u * (1 + |u|) * η₁) + η₂ := by
  have hu' : |-u| < 1 := by rwa [abs_neg]
  have e : boostD n₂ v (boostD n₁ (-u) eB) - eC
      = boostD n₂ v (boostD n₁ (-u) (eB - boostD n₁ u eA)) + (boostD n₂ v eA - eC) := by
    rw [boostD_sub n₁, boostD_neg_boostD hn₁ hu, boostD_sub n₂]
    abel
  rw [e]
  refine (norm_add_le _ _).trans (add_le_add ?_ h2)
  have hγv : 0 ≤ boostGamma v * (1 + |v|) := mul_nonneg (boostGamma_pos hv).le (by positivity)
  have hγu : 0 ≤ boostGamma u * (1 + |u|) := mul_nonneg (boostGamma_pos hu).le (by positivity)
  have k1 := norm_boostD_le hn₁ hu' (eB - boostD n₁ u eA)
  rw [boostGamma_neg, abs_neg, norm_sub_rev] at k1
  exact (norm_boostD_le hn₂ hv _).trans
    (mul_le_mul_of_nonneg_left (k1.trans (mul_le_mul_of_nonneg_left h1 hγu)) hγv)

end Transverse

/-! ### The kinematic half -/

/-- A pair is small when its time and its place are. -/
theorem norm_pair_le {x : ℝ × EuclideanSpace ℝ (Fin 3)} {r : ℝ} (h1 : |x.1| ≤ r)
    (h2 : ‖x.2‖ ≤ r) : ‖x‖ ≤ r := by
  rw [norm_prod_le_iff]
  exact ⟨by rwa [Real.norm_eq_abs], h2⟩

theorem abs_three_fifths_lt_one : |(3 / 5 : ℝ)| < 1 := by
  rw [abs_of_pos (by norm_num)]
  norm_num

theorem boostGamma_three_fifths_mul : boostGamma (3 / 5) * (1 + |(3 / 5 : ℝ)|) = 2 := by
  rw [boostGamma_three_fifths, abs_of_pos (by norm_num : (0 : ℝ) < 3 / 5)]
  norm_num

theorem norm_crossEvent_le {Q : ℝ} (hQ : 0 ≤ Q) : ‖crossEvent Q‖ ≤ 3689 * Q :=
  (le_abs_self _).trans (abs_le_of_sq_le_sq (by
    rw [norm_crossEvent_sq, mul_pow]
    nlinarith [sq_nonneg Q]) (by positivity))

set_option maxHeartbeats 1600000 in
/-- ★★★ **Three groups' charts of two events, linear in the readings' error.** Let the readings
of the first and second events be within `e ≤ 24 Q` of: `0` and `3072 Q` plus its distances for
the group moving along the first axis; `0` and `3840 Q` plus its distances for the resting
group; `0` and `4800 Q` plus its distances for the group moving along the second axis. Then for
every point fitting each set of readings: the third group's charts are within `18 e` in place
and `6 e` in time of `(0, 0)` and of `(4800 Q, 1024 Q · (9/4, −45/16, 0))`; the boost along the
second axis of every resting chart point is within `62 e` of every third-group chart point; the
inverse boost along the first axis followed by the boost along the second carries every moving
chart point within `274 e` of every third-group chart point; and the third group's squared
interval between the events, from its own charts, is within `524000 Q e` of the moving group's
and `1028000 Q e` of the resting group's. -/
theorem three_groups_charts_linear {Q e : ℝ} {σm₁ σm₂ σr₁ σr₂ σc₁ σc₂ : Fin 5 → ℝ}
    (hQ : 0 < Q) (he : e ≤ 24 * Q) (hm₁ : FiveReadingsNear σm₁ (movDists Q) 0 e)
    (hm₂ : FiveReadingsNear σm₂ (movDists Q) (3072 * Q) e)
    (hr₁ : FiveReadingsNear σr₁ (restDistsFirst Q) 0 e)
    (hr₂ : FiveReadingsNear σr₂ (restDistsSecond Q) (3840 * Q) e)
    (hc₁ : FiveReadingsNear σc₁ (movDists Q) 0 e)
    (hc₂ : FiveReadingsNear σc₂ (movDists Q) (4800 * Q) e)
    {T₁ T₂ T₁' T₂' T₁c T₂c : ℝ} {y₁ z₂ y₁' y₂' y₁c y₂c : EuclideanSpace ℝ (Fin 3)}
    (f₁ : FitsFive (restPlacesFirst Q) σr₁ e T₁ y₁)
    (f₂ : FitsFive (restPlacesSecond Q) σr₂ e T₂ z₂)
    (f₁' : FitsFive (movPlaces Q) σm₁ e T₁' y₁') (f₂' : FitsFive (movPlaces Q) σm₂ e T₂' y₂')
    (fc₁ : FitsFive (crossPlaces Q) σc₁ e T₁c y₁c)
    (fc₂ : FitsFive (fun i => crossEvent Q + crossPlaces Q i) σc₂ e T₂c y₂c) :
    (‖y₁c‖ ≤ 18 * e ∧ |T₁c| ≤ 6 * e)
    ∧ (‖y₂c - crossEvent Q‖ ≤ 18 * e ∧ |T₂c - 4800 * Q| ≤ 6 * e)
    ∧ ‖boostD crossE (3 / 5) (T₁, y₁) - (T₁c, y₁c)‖ ≤ 62 * e
    ∧ ‖boostD crossE (3 / 5) (T₂, fivePlace Q (9 / 4) 0 0 + z₂) - (T₂c, y₂c)‖ ≤ 62 * e
    ∧ ‖boostD crossE (3 / 5) (boostD fiveDir (-(3 / 5)) (T₁', y₁')) - (T₁c, y₁c)‖ ≤ 274 * e
    ∧ ‖boostD crossE (3 / 5) (boostD fiveDir (-(3 / 5)) (T₂', y₂')) - (T₂c, y₂c)‖ ≤ 274 * e
    ∧ |((T₂c - T₁c) ^ 2 - ‖y₂c - y₁c‖ ^ 2) - ((T₂' - T₁') ^ 2 - ‖y₂' - y₁'‖ ^ 2)|
        ≤ 524000 * Q * e
    ∧ |((T₂c - T₁c) ^ 2 - ‖y₂c - y₁c‖ ^ 2)
        - ((T₂ - T₁) ^ 2 - ‖fivePlace Q (9 / 4) 0 0 + z₂ - y₁‖ ^ 2)| ≤ 1028000 * Q * e := by
  have he0 : 0 ≤ e := (abs_nonneg _).trans (hm₁ 0)
  have he52 : e ≤ 52 * Q := by linarith
  have hv := abs_three_fifths_lt_one
  obtain ⟨cm1', cm2', cr1', cr2', b1', b2', -, I'⟩ :=
    two_groups_charts_linear hQ he hm₁ hm₂ hr₁ hr₂
  obtain ⟨cr1y, cr1T⟩ := cr1' _ _ f₁
  obtain ⟨cr2y, cr2T⟩ := cr2' _ _ f₂
  obtain ⟨cm1y, cm1T⟩ := cm1' _ _ f₁'
  obtain ⟨cm2y, cm2T⟩ := cm2' _ _ f₂'
  obtain ⟨b1T, b1y⟩ := b1' _ _ _ _ f₁ f₁'
  obtain ⟨b2T, b2y, -⟩ := b2' _ _ _ _ f₂ f₂'
  have I := I' _ _ _ _ _ _ _ _ f₁ f₂ f₁' f₂'
  have cc1 := cross_chart_linear hQ he52 hc₁ fc₁
  rw [sub_zero] at cc1
  obtain ⟨cc1y, cc1T⟩ := cc1
  obtain ⟨cc2y, cc2T⟩ := cross_chart_linear_at hQ he52 hc₂ fc₂
  -- the boosts of the resting charts against the third group's
  have hAB₁ : ‖boostD fiveDir (3 / 5) (T₁, y₁) - (T₁', y₁')‖ ≤ 53 * e :=
    norm_pair_le (b1T.trans (by linarith)) b1y
  have hAB₂ : ‖boostD fiveDir (3 / 5) (T₂, fivePlace Q (9 / 4) 0 0 + z₂) - (T₂', y₂')‖
      ≤ 53 * e := norm_pair_le (b2T.trans (by linarith)) b2y
  have hAC₁ : ‖boostD crossE (3 / 5) (T₁, y₁) - (T₁c, y₁c)‖ ≤ 62 * e := by
    have nA : ‖((T₁, y₁) : ℝ × EuclideanSpace ℝ (Fin 3))‖ ≤ 22 * e :=
      norm_pair_le (cr1T.trans (by linarith)) cr1y
    have nC : ‖((T₁c, y₁c) : ℝ × EuclideanSpace ℝ (Fin 3))‖ ≤ 18 * e :=
      norm_pair_le (cc1T.trans (by linarith)) cc1y
    have k := norm_boostD_le norm_crossE hv (T₁, y₁)
    rw [boostGamma_three_fifths_mul] at k
    have := norm_sub_le (boostD crossE (3 / 5) (T₁, y₁)) (T₁c, y₁c)
    linarith
  have hAC₂ : ‖boostD crossE (3 / 5) (T₂, fivePlace Q (9 / 4) 0 0 + z₂) - (T₂c, y₂c)‖
      ≤ 62 * e := by
    have nA : ‖((T₂, fivePlace Q (9 / 4) 0 0 + z₂) : ℝ × EuclideanSpace ℝ (Fin 3))
        - (3840 * Q, fivePlace Q (9 / 4) 0 0)‖ ≤ 22 * e :=
      norm_pair_le (x := ((T₂, fivePlace Q (9 / 4) 0 0 + z₂) : ℝ × EuclideanSpace ℝ (Fin 3))
          - (3840 * Q, fivePlace Q (9 / 4) 0 0))
        (by
          show |T₂ - 3840 * Q| ≤ 22 * e
          linarith)
        (by
          show ‖fivePlace Q (9 / 4) 0 0 + z₂ - fivePlace Q (9 / 4) 0 0‖ ≤ 22 * e
          rw [add_sub_cancel_left]
          exact cr2y)
    have nC : ‖((4800 * Q, crossEvent Q) : ℝ × EuclideanSpace ℝ (Fin 3)) - (T₂c, y₂c)‖
        ≤ 18 * e :=
      norm_pair_le (x := ((4800 * Q, crossEvent Q) : ℝ × EuclideanSpace ℝ (Fin 3))
          - (T₂c, y₂c))
        (by
          show |4800 * Q - T₂c| ≤ 18 * e
          rw [abs_sub_comm]
          linarith)
        (by
          show ‖crossEvent Q - y₂c‖ ≤ 18 * e
          rw [norm_sub_rev]
          exact cc2y)
    have eq : boostD crossE (3 / 5) (T₂, fivePlace Q (9 / 4) 0 0 + z₂) - (T₂c, y₂c)
        = boostD crossE (3 / 5) ((T₂, fivePlace Q (9 / 4) 0 0 + z₂)
            - (3840 * Q, fivePlace Q (9 / 4) 0 0))
          + ((4800 * Q, crossEvent Q) - (T₂c, y₂c)) := by
      rw [boostD_sub, boostD_crossE_second_event]
      abel
    have k := norm_boostD_le norm_crossE hv
      (((T₂, fivePlace Q (9 / 4) 0 0 + z₂) : ℝ × EuclideanSpace ℝ (Fin 3))
        - (3840 * Q, fivePlace Q (9 / 4) 0 0))
    rw [boostGamma_three_fifths_mul] at k
    rw [eq]
    refine (norm_add_le _ _).trans ?_
    linarith
  have t1 := three_groups_transverse norm_fiveDir norm_crossE hv hv hAB₁ hAC₁
  have t2 := three_groups_transverse norm_fiveDir norm_crossE hv hv hAB₂ hAC₂
  rw [boostGamma_three_fifths_mul] at t1 t2
  -- the intervals
  have hTc : |(T₂c - T₁c) - 4800 * Q| ≤ 12 * e := by
    have a1 := abs_le.1 cc1T
    have a2 := abs_le.1 cc2T
    rw [abs_le]
    constructor <;> linarith [a1.1, a1.2, a2.1, a2.2]
  have hyc : ‖(y₂c - y₁c) - crossEvent Q‖ ≤ 36 * e := by
    rw [show y₂c - y₁c - crossEvent Q = (y₂c - crossEvent Q) - y₁c by abel]
    exact (norm_sub_le _ _).trans (by linarith)
  have iC := interval_near (A := 4800 * Q) (by positivity) hTc hyc
  have hTm : |(T₂' - T₁') - 3072 * Q| ≤ 12 * e := by
    have a1 := abs_le.1 cm1T
    have a2 := abs_le.1 cm2T
    rw [abs_le]
    constructor <;> linarith [a1.1, a1.2, a2.1, a2.2]
  have hym : ‖(y₂' - y₁') - 0‖ ≤ 36 * e := by
    rw [sub_zero]
    exact (norm_sub_le _ _).trans (by linarith)
  have iM := interval_near (A := 3072 * Q) (by positivity) hTm hym
  rw [norm_zero] at iM
  have hP := norm_crossEvent_le hQ.le
  have hP0 := norm_nonneg (crossEvent Q)
  have key : (4800 * Q) ^ 2 - ‖crossEvent Q‖ ^ 2 = (3072 * Q) ^ 2 - 0 ^ 2 := by
    rw [norm_crossEvent_sq]
    ring
  rw [key] at iC
  have hee : e * e ≤ e * (24 * Q) := mul_le_mul_of_nonneg_left he he0
  have hQe : 0 ≤ Q * e := mul_nonneg hQ.le he0
  have hPe : e * ‖crossEvent Q‖ ≤ e * (3689 * Q) := mul_le_mul_of_nonneg_left hP he0
  have iC' : |((T₂c - T₁c) ^ 2 - ‖y₂c - y₁c‖ ^ 2) - ((3072 * Q) ^ 2 - 0 ^ 2)|
      ≤ 415368 * Q * e := by
    refine iC.trans ?_
    nlinarith
  have iM' : |((T₂' - T₁') ^ 2 - ‖y₂' - y₁'‖ ^ 2) - ((3072 * Q) ^ 2 - 0 ^ 2)|
      ≤ 108288 * Q * e := by
    refine iM.trans ?_
    nlinarith
  have hCM : |((T₂c - T₁c) ^ 2 - ‖y₂c - y₁c‖ ^ 2) - ((T₂' - T₁') ^ 2 - ‖y₂' - y₁'‖ ^ 2)|
      ≤ 524000 * Q * e := by
    have a1 := abs_le.1 iC'
    have a2 := abs_le.1 iM'
    rw [abs_le]
    constructor <;> linarith [a1.1, a1.2, a2.1, a2.2]
  refine ⟨⟨cc1y, cc1T⟩, ⟨cc2y, cc2T⟩, hAC₁, hAC₂, t1.trans (by linarith),
    t2.trans (by linarith), hCM, ?_⟩
  have a1 := abs_le.1 hCM
  have a2 := abs_le.1 I
  rw [abs_le]
  constructor <;> linarith [a1.1, a1.2, a2.1, a2.2]

/-! ### The dynamical half -/

/-- ★★★ **Three groups of five clocks, two events, from the flow.** For `k ≥ 3`,
`Q ≥ 10⁴⁰ k⁸`, `L = 65536 Q k`, and reading times in the family's eight windows and the third
group's four: there are thirty tick counts, each of its own flow (the twenty of UD-346 and the
ten of UD-447), such that for any points fitting the three groups' readings of the two events
within `52 Q`, every conclusion of `three_groups_charts_linear` holds with `e = 52 Q` in the
unit `Q k`. -/
theorem torus_three_groups_family {L a b Q k : ℕ} [NeZero L] (hk3 : 3 ≤ k)
    (hQ : 10 ^ 40 * k ^ 8 ≤ Q) (hL : L = 65536 * Q * k)
    (e₁ : (Fin 3 → ZMod L) × (Fin 2 × Fin 2) ≃ Fin (a + 1))
    (e₂ : ((Fin 3 → ZMod L) × (Fin 2 × Fin 2)) × Fin 2 ≃ Fin (b + 1))
    {t₁ t₂ s₁ s₂ u₁ u₂ : Fin 4 → ℝ} {tE₁ tE₂ sF₁ sF₂ uE₁ uE₂ : ℝ}
    (hw : FamilyWindows Q k t₁ t₂ s₁ s₂ tE₁ tE₂ sF₁ sF₂)
    (hwc : CrossWindows Q k u₁ u₂ uE₁ uE₂) :
    ∃ (N₁ N₂ M₁ M₂ C₁ C₂ : Fin 4 → ℕ) (NE₁ NE₂ MF₁ MF₂ CE₁ CE₂ : ℕ),
      FamilyTickCounts (le_trans (by norm_num) hk3) hQ hL e₁ e₂ t₁ t₂ s₁ s₂ tE₁ tE₂ sF₁ sF₂
        N₁ N₂ M₁ M₂ NE₁ NE₂ MF₁ MF₂
      ∧ CrossTickCounts (le_trans (by norm_num) hk3) hQ hL e₁ e₂ u₁ u₂ uE₁ uE₂ C₁ C₂ CE₁ CE₂
      ∧ ∀ {T₁ T₂ T₁' T₂' T₁c T₂c : ℝ} {y₁ z₂ y₁' y₂' y₁c y₂c : EuclideanSpace ℝ (Fin 3)},
        FitsFive (restPlacesFirst ((Q : ℝ) * k)) (famRestReadings Q M₁ MF₁) (52 * Q) T₁ y₁ →
        FitsFive (restPlacesSecond ((Q : ℝ) * k)) (famRestReadings Q M₂ MF₂) (52 * Q) T₂ z₂ →
        FitsFive (movPlaces ((Q : ℝ) * k)) (famMovReadings Q k N₁ NE₁) (52 * Q) T₁' y₁' →
        FitsFive (movPlaces ((Q : ℝ) * k)) (famMovReadings Q k N₂ NE₂) (52 * Q) T₂' y₂' →
        FitsFive (crossPlaces ((Q : ℝ) * k)) (crossReadingsFirst Q k C₁ CE₁) (52 * Q)
          T₁c y₁c →
        FitsFive (fun i => crossEvent ((Q : ℝ) * k) + crossPlaces ((Q : ℝ) * k) i)
          (crossReadingsSecond Q k C₂ CE₂) (52 * Q) T₂c y₂c →
        (‖y₁c‖ ≤ 18 * (52 * Q) ∧ |T₁c| ≤ 6 * (52 * Q))
        ∧ (‖y₂c - crossEvent ((Q : ℝ) * k)‖ ≤ 18 * (52 * Q)
          ∧ |T₂c - 4800 * ((Q : ℝ) * k)| ≤ 6 * (52 * Q))
        ∧ ‖boostD crossE (3 / 5) (T₁, y₁) - (T₁c, y₁c)‖ ≤ 62 * (52 * Q)
        ∧ ‖boostD crossE (3 / 5) (T₂, fivePlace ((Q : ℝ) * k) (9 / 4) 0 0 + z₂)
            - (T₂c, y₂c)‖ ≤ 62 * (52 * Q)
        ∧ ‖boostD crossE (3 / 5) (boostD fiveDir (-(3 / 5)) (T₁', y₁')) - (T₁c, y₁c)‖
            ≤ 274 * (52 * Q)
        ∧ ‖boostD crossE (3 / 5) (boostD fiveDir (-(3 / 5)) (T₂', y₂')) - (T₂c, y₂c)‖
            ≤ 274 * (52 * Q)
        ∧ |((T₂c - T₁c) ^ 2 - ‖y₂c - y₁c‖ ^ 2) - ((T₂' - T₁') ^ 2 - ‖y₂' - y₁'‖ ^ 2)|
            ≤ 524000 * ((Q : ℝ) * k) * (52 * Q)
        ∧ |((T₂c - T₁c) ^ 2 - ‖y₂c - y₁c‖ ^ 2)
            - ((T₂ - T₁) ^ 2 - ‖fivePlace ((Q : ℝ) * k) (9 / 4) 0 0 + z₂ - y₁‖ ^ 2)|
            ≤ 1028000 * ((Q : ℝ) * k) * (52 * Q) := by
  have hk1 : 1 ≤ k := le_trans (by norm_num) hk3
  obtain ⟨N₁, N₂, M₁, M₂, NE₁, NE₂, MF₁, MF₂, hc, hrn⟩ :=
    torus_family_counts_readings (a := a) (b := b) hk1 hQ hL e₁ e₂ hw
  obtain ⟨hm₁, hm₂, hr₁, hr₂⟩ := hrn
  obtain ⟨C₁, C₂, CE₁, CE₂, hcc, hn₁, hn₂⟩ :=
    torus_cross_family_charts (a := a) (b := b) hk1 hQ hL e₁ e₂ hwc
  refine ⟨N₁, N₂, M₁, M₂, C₁, C₂, NE₁, NE₂, MF₁, MF₂, CE₁, CE₂, hc, hcc, ?_⟩
  intro T₁ T₂ T₁' T₂' T₁c T₂c y₁ z₂ y₁' y₂' y₁c y₂c f₁ f₂ f₁' f₂' fc₁ fc₂
  have hQ0 : (0 : ℝ) < Q := by
    have : 0 < Q := lt_of_lt_of_le (Nat.mul_pos (by norm_num) (pow_pos (by omega) 8)) hQ
    exact_mod_cast this
  have hk3r : (3 : ℝ) ≤ k := by exact_mod_cast hk3
  have hu : (0 : ℝ) < (Q : ℝ) * k := by positivity
  have he : 52 * (Q : ℝ) ≤ 24 * ((Q : ℝ) * k) := by nlinarith
  exact three_groups_charts_linear hu he hm₁ hm₂ hr₁ hr₂ hn₁ hn₂ f₁ f₂ f₁' f₂' fc₁ fc₂

end CSD.RecordLayer

end
