/-
Copyright (c) 2026 Zayn Blore. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zayn Blore
-/
module

public import CsdLean4.RecordLayer.OppositeGroupFamily
public import CsdLean4.RecordLayer.UnifiedTorusFamilyLimit

/-!
# Two moving groups at the relative speed `15/17`

**Category:** 7-SigmaLayer (the record layer). BACKLOG #447, RS10, tasks 9, 11, 12 and 13, owed
item (c) of block (25): a second speed; obligations UO-28, UO-30, UO-31. No new assumption.

The group moving at `3/5` along the first axis (UD-345) and the group moving at `−3/5`
(UD-459) are on one line, so the transformation between their charts is a boost
(`boostD_boostD`, UD-432), at the composed speed `15/17`. Here the charts of both events by
the three groups (the two and the resting group) are compared, from the counts.

* `abs_neg_three_fifths_lt_one`, `boostGamma_neg_three_fifths_mul`, `velAdd_neg_three_fifths`
  (`velAdd (−3/5) (−3/5) = −15/17`);
* ★★★ `opposite_groups_charts_linear` — **kinematic**: for readings within `e ≤ 24 Q`, the
  boost at `−3/5` carries the resting charts within `62 e` of the opposite group's, **the boost
  at `−15/17` carries the first moving group's charts within `274 e` of the opposite group's**,
  and the opposite group's squared interval is within `715000 Q e` of the first moving
  group's and `1219000 Q e` of the resting group's;
* ★★★ `torus_opposite_groups_family` — **dynamical: for `k ≥ 3` there are thirty tick counts,
  each of its own flow, whose readings give those comparisons with `e = 52 Q`.**

## Exact scope

* **A second relative speed between observer groups, `15/17`**, with the transformation a
  boost. Each group's speed against the lattice is `3/5`; a group at another speed against
  the resting group is not built, since its five places would need the chart's kinematics
  anew.
* **Four groups are now built** (at rest, `±3/5` along the first axis, `3/5` along the
  second); this file compares three of them. The opposite group against the group along the
  second axis is not compared.
* What shrinks, the thirty flows, the supplied velocities, places and offsets, `k ≥ 3`: as
  UD-448.

References: `specs/future-work.md` (records to spacetime); `specs/BACKLOG.md` #447, #444;
`specs/unified-record-spacetime-plan.md` (UO-28, UO-30, UO-31, UD-342 to UD-347, UD-432,
UD-448, UD-459, UD-460); `RecordLayer/OppositeGroupFamily.lean` (`torus_opp_family_charts`,
`opp_chart_linear`, `boostD_fiveDir_neg_second_event`); `RecordLayer/ThreeGroupsFamily.lean`
(`three_groups_transverse`, `three_groups_charts_linear`);
`RecordLayer/BoostComposition.lean` (`boostD_boostD`); `RecordLayer/ReceptionChartLinear.lean`
(`two_groups_charts_linear`, `interval_near`).
-/

@[expose] public section

noncomputable section

open CSD.CV CSD.LF4 Projectivization Matrix.UnitaryGroup MeasureTheory NormedSpace Set
open scoped Manifold ContDiff Matrix Matrix.Norms.L2Operator LinearAlgebra.Projectivization
open scoped Topology Kronecker RealInnerProductSpace

namespace CSD.RecordLayer

theorem abs_neg_three_fifths_lt_one : |(-(3 / 5) : ℝ)| < 1 := by
  rw [abs_neg]
  exact abs_three_fifths_lt_one

theorem boostGamma_neg_three_fifths_mul :
    boostGamma (-(3 / 5)) * (1 + |(-(3 / 5) : ℝ)|) = 2 := by
  rw [boostGamma_neg, abs_neg]
  exact boostGamma_three_fifths_mul

theorem velAdd_neg_three_fifths : velAdd (-(3 / 5)) (-(3 / 5)) = -(15 / 17) := by
  unfold velAdd
  norm_num

set_option maxHeartbeats 1600000 in
/-- ★★★ **Two moving groups at the relative speed `15/17`, and the resting group: charts of
two events, linear in the readings' error.** Let the readings of the first and second events be
within `e ≤ 24 Q` of: `0` and `3072 Q` plus its distances for the group moving at `3/5`; `0` and
`3840 Q` plus its distances for the resting group; `0` and `6528 Q` plus its distances for the
group moving at `−3/5`. Then for every point fitting each set of readings: the opposite group's
charts are within `18 e` in place and `6 e` in time of `(0, 0)` and of
`(6528 Q, 1024 Q · (45/8, 0, 0))`; the boost at `−3/5` of every resting chart point is within
`62 e` of every opposite-group chart point; **the boost at `−15/17` carries every chart point
of the group moving at `3/5` within `274 e` of every opposite-group chart point**; and the
opposite group's squared interval between the events is within `715000 Q e` of the other
moving group's and `1219000 Q e` of the resting group's. -/
theorem opposite_groups_charts_linear {Q e : ℝ} {σm₁ σm₂ σr₁ σr₂ σc₁ σc₂ : Fin 5 → ℝ}
    (hQ : 0 < Q) (he : e ≤ 24 * Q) (hm₁ : FiveReadingsNear σm₁ (movDists Q) 0 e)
    (hm₂ : FiveReadingsNear σm₂ (movDists Q) (3072 * Q) e)
    (hr₁ : FiveReadingsNear σr₁ (restDistsFirst Q) 0 e)
    (hr₂ : FiveReadingsNear σr₂ (restDistsSecond Q) (3840 * Q) e)
    (hc₁ : FiveReadingsNear σc₁ (movDists Q) 0 e)
    (hc₂ : FiveReadingsNear σc₂ (movDists Q) (6528 * Q) e)
    {T₁ T₂ T₁' T₂' T₁c T₂c : ℝ} {y₁ z₂ y₁' y₂' y₁c y₂c : EuclideanSpace ℝ (Fin 3)}
    (f₁ : FitsFive (restPlacesFirst Q) σr₁ e T₁ y₁)
    (f₂ : FitsFive (restPlacesSecond Q) σr₂ e T₂ z₂)
    (f₁' : FitsFive (movPlaces Q) σm₁ e T₁' y₁') (f₂' : FitsFive (movPlaces Q) σm₂ e T₂' y₂')
    (fc₁ : FitsFive (oppPlaces Q) σc₁ e T₁c y₁c)
    (fc₂ : FitsFive (fun i => oppEvent Q + oppPlaces Q i) σc₂ e T₂c y₂c) :
    (‖y₁c‖ ≤ 18 * e ∧ |T₁c| ≤ 6 * e)
    ∧ (‖y₂c - oppEvent Q‖ ≤ 18 * e ∧ |T₂c - 6528 * Q| ≤ 6 * e)
    ∧ ‖boostD fiveDir (-(3 / 5)) (T₁, y₁) - (T₁c, y₁c)‖ ≤ 62 * e
    ∧ ‖boostD fiveDir (-(3 / 5)) (T₂, fivePlace Q (9 / 4) 0 0 + z₂) - (T₂c, y₂c)‖ ≤ 62 * e
    ∧ ‖boostD fiveDir (-(15 / 17)) (T₁', y₁') - (T₁c, y₁c)‖ ≤ 274 * e
    ∧ ‖boostD fiveDir (-(15 / 17)) (T₂', y₂') - (T₂c, y₂c)‖ ≤ 274 * e
    ∧ |((T₂c - T₁c) ^ 2 - ‖y₂c - y₁c‖ ^ 2) - ((T₂' - T₁') ^ 2 - ‖y₂' - y₁'‖ ^ 2)|
        ≤ 715000 * Q * e
    ∧ |((T₂c - T₁c) ^ 2 - ‖y₂c - y₁c‖ ^ 2)
        - ((T₂ - T₁) ^ 2 - ‖fivePlace Q (9 / 4) 0 0 + z₂ - y₁‖ ^ 2)| ≤ 1219000 * Q * e := by
  have he0 : 0 ≤ e := (abs_nonneg _).trans (hm₁ 0)
  have he52 : e ≤ 52 * Q := by linarith
  have hv := abs_three_fifths_lt_one
  have hv' := abs_neg_three_fifths_lt_one
  obtain ⟨cm1', cm2', cr1', cr2', b1', b2', -, I'⟩ :=
    two_groups_charts_linear hQ he hm₁ hm₂ hr₁ hr₂
  obtain ⟨cr1y, cr1T⟩ := cr1' _ _ f₁
  obtain ⟨cr2y, cr2T⟩ := cr2' _ _ f₂
  obtain ⟨cm1y, cm1T⟩ := cm1' _ _ f₁'
  obtain ⟨cm2y, cm2T⟩ := cm2' _ _ f₂'
  obtain ⟨b1T, b1y⟩ := b1' _ _ _ _ f₁ f₁'
  obtain ⟨b2T, b2y, -⟩ := b2' _ _ _ _ f₂ f₂'
  have I := I' _ _ _ _ _ _ _ _ f₁ f₂ f₁' f₂'
  have cc1 := opp_chart_linear hQ he52 hc₁ fc₁
  rw [sub_zero] at cc1
  obtain ⟨cc1y, cc1T⟩ := cc1
  obtain ⟨cc2y, cc2T⟩ := opp_chart_linear_at hQ he52 hc₂ fc₂
  -- the boosts of the resting charts against the third group's
  have hAB₁ : ‖boostD fiveDir (3 / 5) (T₁, y₁) - (T₁', y₁')‖ ≤ 53 * e :=
    norm_pair_le (b1T.trans (by linarith)) b1y
  have hAB₂ : ‖boostD fiveDir (3 / 5) (T₂, fivePlace Q (9 / 4) 0 0 + z₂) - (T₂', y₂')‖
      ≤ 53 * e := norm_pair_le (b2T.trans (by linarith)) b2y
  have hAC₁ : ‖boostD fiveDir (-(3 / 5)) (T₁, y₁) - (T₁c, y₁c)‖ ≤ 62 * e := by
    have nA : ‖((T₁, y₁) : ℝ × EuclideanSpace ℝ (Fin 3))‖ ≤ 22 * e :=
      norm_pair_le (cr1T.trans (by linarith)) cr1y
    have nC : ‖((T₁c, y₁c) : ℝ × EuclideanSpace ℝ (Fin 3))‖ ≤ 18 * e :=
      norm_pair_le (cc1T.trans (by linarith)) cc1y
    have k := norm_boostD_le norm_fiveDir hv' (T₁, y₁)
    rw [boostGamma_neg_three_fifths_mul] at k
    have := norm_sub_le (boostD fiveDir (-(3 / 5)) (T₁, y₁)) (T₁c, y₁c)
    linarith
  have hAC₂ : ‖boostD fiveDir (-(3 / 5)) (T₂, fivePlace Q (9 / 4) 0 0 + z₂) - (T₂c, y₂c)‖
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
    have nC : ‖((6528 * Q, oppEvent Q) : ℝ × EuclideanSpace ℝ (Fin 3)) - (T₂c, y₂c)‖
        ≤ 18 * e :=
      norm_pair_le (x := ((6528 * Q, oppEvent Q) : ℝ × EuclideanSpace ℝ (Fin 3))
          - (T₂c, y₂c))
        (by
          show |6528 * Q - T₂c| ≤ 18 * e
          rw [abs_sub_comm]
          linarith)
        (by
          show ‖oppEvent Q - y₂c‖ ≤ 18 * e
          rw [norm_sub_rev]
          exact cc2y)
    have eq : boostD fiveDir (-(3 / 5)) (T₂, fivePlace Q (9 / 4) 0 0 + z₂) - (T₂c, y₂c)
        = boostD fiveDir (-(3 / 5)) ((T₂, fivePlace Q (9 / 4) 0 0 + z₂)
            - (3840 * Q, fivePlace Q (9 / 4) 0 0))
          + ((6528 * Q, oppEvent Q) - (T₂c, y₂c)) := by
      rw [boostD_sub, boostD_fiveDir_neg_second_event]
      abel
    have k := norm_boostD_le norm_fiveDir hv'
      (((T₂, fivePlace Q (9 / 4) 0 0 + z₂) : ℝ × EuclideanSpace ℝ (Fin 3))
        - (3840 * Q, fivePlace Q (9 / 4) 0 0))
    rw [boostGamma_neg_three_fifths_mul] at k
    rw [eq]
    refine (norm_add_le _ _).trans ?_
    linarith
  have t1 := three_groups_transverse norm_fiveDir norm_fiveDir hv hv' hAB₁ hAC₁
  have t2 := three_groups_transverse norm_fiveDir norm_fiveDir hv hv' hAB₂ hAC₂
  rw [boostGamma_neg_three_fifths_mul, boostGamma_three_fifths_mul,
    boostD_boostD norm_fiveDir hv' hv', velAdd_neg_three_fifths] at t1 t2
  -- the intervals
  have hTc : |(T₂c - T₁c) - 6528 * Q| ≤ 12 * e := by
    have a1 := abs_le.1 cc1T
    have a2 := abs_le.1 cc2T
    rw [abs_le]
    constructor <;> linarith [a1.1, a1.2, a2.1, a2.2]
  have hyc : ‖(y₂c - y₁c) - oppEvent Q‖ ≤ 36 * e := by
    rw [show y₂c - y₁c - oppEvent Q = (y₂c - oppEvent Q) - y₁c by abel]
    exact (norm_sub_le _ _).trans (by linarith)
  have iC := interval_near (A := 6528 * Q) (by positivity) hTc hyc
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
  have hP := (norm_oppEvent hQ.le).le
  have hP0 := norm_nonneg (oppEvent Q)
  have key : (6528 * Q) ^ 2 - ‖oppEvent Q‖ ^ 2 = (3072 * Q) ^ 2 - 0 ^ 2 := by
    rw [norm_oppEvent hQ.le]
    ring
  rw [key] at iC
  have hee : e * e ≤ e * (24 * Q) := mul_le_mul_of_nonneg_left he he0
  have hQe : 0 ≤ Q * e := mul_nonneg hQ.le he0
  have hPe : e * ‖oppEvent Q‖ ≤ e * (5760 * Q) := mul_le_mul_of_nonneg_left hP he0
  have iC' : |((T₂c - T₁c) ^ 2 - ‖y₂c - y₁c‖ ^ 2) - ((3072 * Q) ^ 2 - 0 ^ 2)|
      ≤ 605952 * Q * e := by
    refine iC.trans ?_
    nlinarith
  have iM' : |((T₂' - T₁') ^ 2 - ‖y₂' - y₁'‖ ^ 2) - ((3072 * Q) ^ 2 - 0 ^ 2)|
      ≤ 108288 * Q * e := by
    refine iM.trans ?_
    nlinarith
  have hCM : |((T₂c - T₁c) ^ 2 - ‖y₂c - y₁c‖ ^ 2) - ((T₂' - T₁') ^ 2 - ‖y₂' - y₁'‖ ^ 2)|
      ≤ 715000 * Q * e := by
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

/-- ★★★ **Two moving groups at the relative speed `15/17`, from the flow.** For `k ≥ 3`,
`Q ≥ 10⁴⁰ k⁸`, `L = 65536 Q k`, and reading times in the windows: there are thirty tick counts,
each of its own flow (the twenty of UD-346 and the ten of the opposite group), such that for
any points fitting the three groups' readings of the two events within `52 Q`, every
conclusion of `opposite_groups_charts_linear` holds with `e = 52 Q` in the unit `Q k`. -/
theorem torus_opposite_groups_family {L a b Q k : ℕ} [NeZero L] (hk3 : 3 ≤ k)
    (hQ : 10 ^ 40 * k ^ 8 ≤ Q) (hL : L = 65536 * Q * k)
    (e₁ : (Fin 3 → ZMod L) × (Fin 2 × Fin 2) ≃ Fin (a + 1))
    (e₂ : ((Fin 3 → ZMod L) × (Fin 2 × Fin 2)) × Fin 2 ≃ Fin (b + 1))
    {t₁ t₂ s₁ s₂ u₁ u₂ : Fin 4 → ℝ} {tE₁ tE₂ sF₁ sF₂ uE₁ uE₂ : ℝ}
    (hw : FamilyWindows Q k t₁ t₂ s₁ s₂ tE₁ tE₂ sF₁ sF₂)
    (hwc : CrossWindows Q k u₁ u₂ uE₁ uE₂) :
    ∃ (N₁ N₂ M₁ M₂ C₁ C₂ : Fin 4 → ℕ) (NE₁ NE₂ MF₁ MF₂ CE₁ CE₂ : ℕ),
      FamilyTickCounts (le_trans (by norm_num) hk3) hQ hL e₁ e₂ t₁ t₂ s₁ s₂ tE₁ tE₂ sF₁ sF₂
        N₁ N₂ M₁ M₂ NE₁ NE₂ MF₁ MF₂
      ∧ OppTickCounts (le_trans (by norm_num) hk3) hQ hL e₁ e₂ u₁ u₂ uE₁ uE₂ C₁ C₂ CE₁ CE₂
      ∧ ∀ {T₁ T₂ T₁' T₂' T₁c T₂c : ℝ} {y₁ z₂ y₁' y₂' y₁c y₂c : EuclideanSpace ℝ (Fin 3)},
        FitsFive (restPlacesFirst ((Q : ℝ) * k)) (famRestReadings Q M₁ MF₁) (52 * Q) T₁ y₁ →
        FitsFive (restPlacesSecond ((Q : ℝ) * k)) (famRestReadings Q M₂ MF₂) (52 * Q) T₂ z₂ →
        FitsFive (movPlaces ((Q : ℝ) * k)) (famMovReadings Q k N₁ NE₁) (52 * Q) T₁' y₁' →
        FitsFive (movPlaces ((Q : ℝ) * k)) (famMovReadings Q k N₂ NE₂) (52 * Q) T₂' y₂' →
        FitsFive (oppPlaces ((Q : ℝ) * k)) (oppReadingsFirst Q k C₁ CE₁) (52 * Q)
          T₁c y₁c →
        FitsFive (fun i => oppEvent ((Q : ℝ) * k) + oppPlaces ((Q : ℝ) * k) i)
          (oppReadingsSecond Q k C₂ CE₂) (52 * Q) T₂c y₂c →
        (‖y₁c‖ ≤ 18 * (52 * Q) ∧ |T₁c| ≤ 6 * (52 * Q))
        ∧ (‖y₂c - oppEvent ((Q : ℝ) * k)‖ ≤ 18 * (52 * Q)
          ∧ |T₂c - 6528 * ((Q : ℝ) * k)| ≤ 6 * (52 * Q))
        ∧ ‖boostD fiveDir (-(3 / 5)) (T₁, y₁) - (T₁c, y₁c)‖ ≤ 62 * (52 * Q)
        ∧ ‖boostD fiveDir (-(3 / 5)) (T₂, fivePlace ((Q : ℝ) * k) (9 / 4) 0 0 + z₂)
            - (T₂c, y₂c)‖ ≤ 62 * (52 * Q)
        ∧ ‖boostD fiveDir (-(15 / 17)) (T₁', y₁') - (T₁c, y₁c)‖
            ≤ 274 * (52 * Q)
        ∧ ‖boostD fiveDir (-(15 / 17)) (T₂', y₂') - (T₂c, y₂c)‖
            ≤ 274 * (52 * Q)
        ∧ |((T₂c - T₁c) ^ 2 - ‖y₂c - y₁c‖ ^ 2) - ((T₂' - T₁') ^ 2 - ‖y₂' - y₁'‖ ^ 2)|
            ≤ 715000 * ((Q : ℝ) * k) * (52 * Q)
        ∧ |((T₂c - T₁c) ^ 2 - ‖y₂c - y₁c‖ ^ 2)
            - ((T₂ - T₁) ^ 2 - ‖fivePlace ((Q : ℝ) * k) (9 / 4) 0 0 + z₂ - y₁‖ ^ 2)|
            ≤ 1219000 * ((Q : ℝ) * k) * (52 * Q) := by
  have hk1 : 1 ≤ k := le_trans (by norm_num) hk3
  obtain ⟨N₁, N₂, M₁, M₂, NE₁, NE₂, MF₁, MF₂, hc, hrn⟩ :=
    torus_family_counts_readings (a := a) (b := b) hk1 hQ hL e₁ e₂ hw
  obtain ⟨hm₁, hm₂, hr₁, hr₂⟩ := hrn
  obtain ⟨C₁, C₂, CE₁, CE₂, hcc, hn₁, hn₂⟩ :=
    torus_opp_family_charts (a := a) (b := b) hk1 hQ hL e₁ e₂ hwc
  refine ⟨N₁, N₂, M₁, M₂, C₁, C₂, NE₁, NE₂, MF₁, MF₂, CE₁, CE₂, hc, hcc, ?_⟩
  intro T₁ T₂ T₁' T₂' T₁c T₂c y₁ z₂ y₁' y₂' y₁c y₂c f₁ f₂ f₁' f₂' fc₁ fc₂
  have hQ0 : (0 : ℝ) < Q := by
    have : 0 < Q := lt_of_lt_of_le (Nat.mul_pos (by norm_num) (pow_pos (by omega) 8)) hQ
    exact_mod_cast this
  have hk3r : (3 : ℝ) ≤ k := by exact_mod_cast hk3
  have hu : (0 : ℝ) < (Q : ℝ) * k := by positivity
  have he : 52 * (Q : ℝ) ≤ 24 * ((Q : ℝ) * k) := by nlinarith
  exact opposite_groups_charts_linear hu he hm₁ hm₂ hr₁ hr₂ hn₁ hn₂ f₁ f₂ f₁' f₂' fc₁ fc₂

end CSD.RecordLayer

end
