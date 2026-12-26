/-
Copyright (c) 2026 Zayn Blore. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zayn Blore
-/
module

public import CsdLean4.RecordLayer.TwoSpeedsFamily
public import CsdLean4.RecordLayer.ThreeGroupsLimit

/-!
# The limit along the family for the opposite group

**Category:** 7-SigmaLayer (the record layer). BACKLOG #447, RS10, tasks 9, 11, 12 and 13, owed
item (a) of block (26); obligation UO-31. No new assumption.

`torus_opposite_groups_family` (UD-460) gives, at each member of the family, the bounds that
relate the charts of the group moving at `−3/5` to the resting group's and to those of the
group moving at `3/5`. Here the limit is stated.

* `OppositeGroupsLimits` — the nine limits;
* ★★★ `opposite_groups_family_tendsto` — kinematic;
* ★★★ `torus_opposite_groups_family_tendsto` — **dynamical: along any sequence of members with
  `k n → ∞` there are thirty tick counts for each member whose readings give the fifteen
  limits of UD-347 and these nine: in the limit the boost at `−15/17` carries the charts of
  the group at `3/5` to the charts of the group at `−3/5`, and the squared interval of the
  opposite group tends to `3072²`, the other groups' limit.**

## Exact scope

* The limit follows from the bounds of UD-460 and adds no estimate. In the unit `Q n · k n`
  the opposite group's chart of the second event tends to `(6528, (45/8, 0, 0) · 1024)`.
* Points that fit are supposed; thirty flows for each member, not one arena; `k ≥ 3`; the
  velocities, places and offsets are supplied; flow times (UA-7); the linear coupling.

References: `specs/future-work.md` (records to spacetime); `specs/BACKLOG.md` #447, #444;
`specs/unified-record-spacetime-plan.md` (UO-31, UD-347, UD-457, UD-459, UD-460, UD-461);
`RecordLayer/TwoSpeedsFamily.lean` (`opposite_groups_charts_linear`,
`torus_opposite_groups_family`); `RecordLayer/ThreeGroupsLimit.lean` (the same for the third
group); `RecordLayer/UnifiedTorusFamilyLimit.lean` (`two_groups_family_tendsto`,
`TwoGroupsLimits`).
-/

@[expose] public section

noncomputable section

open CSD.CV CSD.LF4 Projectivization Matrix.UnitaryGroup MeasureTheory NormedSpace Set Filter
open scoped Manifold ContDiff Matrix Matrix.Norms.L2Operator LinearAlgebra.Projectivization
open scoped Topology Kronecker RealInnerProductSpace

namespace CSD.RecordLayer

/-- **The opposite group's nine limits** along a sequence of members, in the unit `Q n · k n`,
for fitting points `(T₁, y₁)`, `(T₂, z₂)` of the resting group's charts, `(T₁', y₁')`,
`(T₂', y₂')` of the group moving at `3/5` and `(T₁c, y₁c)`, `(T₂c, y₂c)` of the group moving
at `−3/5`. -/
def OppositeGroupsLimits (Q k : ℕ → ℕ) (T₁ T₂ T₁' T₂' T₁c T₂c : ℕ → ℝ)
    (y₁ z₂ y₁' y₂' y₁c y₂c : ℕ → EuclideanSpace ℝ (Fin 3)) : Prop :=
  Tendsto (fun n => T₁c n / ((Q n : ℝ) * k n)) atTop (𝓝 0)
  ∧ Tendsto (fun n => ((Q n : ℝ) * k n)⁻¹ • y₁c n) atTop (𝓝 0)
  ∧ Tendsto (fun n => T₂c n / ((Q n : ℝ) * k n)) atTop (𝓝 6528)
  ∧ Tendsto (fun n => ((Q n : ℝ) * k n)⁻¹ • (y₂c n - oppEvent ((Q n : ℝ) * k n))) atTop
      (𝓝 0)
  ∧ Tendsto (fun n => ‖boostD fiveDir (-(3 / 5)) (T₁ n, y₁ n) - (T₁c n, y₁c n)‖
      / ((Q n : ℝ) * k n)) atTop (𝓝 0)
  ∧ Tendsto (fun n => ‖boostD fiveDir (-(3 / 5))
        (T₂ n, fivePlace ((Q n : ℝ) * k n) (9 / 4) 0 0 + z₂ n) - (T₂c n, y₂c n)‖
      / ((Q n : ℝ) * k n)) atTop (𝓝 0)
  ∧ Tendsto (fun n => ‖boostD fiveDir (-(15 / 17)) (T₁' n, y₁' n)
        - (T₁c n, y₁c n)‖ / ((Q n : ℝ) * k n)) atTop (𝓝 0)
  ∧ Tendsto (fun n => ‖boostD fiveDir (-(15 / 17)) (T₂' n, y₂' n)
        - (T₂c n, y₂c n)‖ / ((Q n : ℝ) * k n)) atTop (𝓝 0)
  ∧ Tendsto (fun n => ((T₂c n - T₁c n) ^ 2 - ‖y₂c n - y₁c n‖ ^ 2)
      / ((Q n : ℝ) * k n) ^ 2) atTop (𝓝 (3072 ^ 2))

/-- ★★★ **The limit along the family for the opposite group, kinematic.** Along a sequence with
`k n ≥ 3`, `k n → ∞`, and readings of both events by the three groups (at rest, at `3/5`, at
    `−3/5`) within `52 Q n` of the
configuration's distances in the unit `Q n · k n`, any fitting points give the fifteen limits
of `TwoGroupsLimits` and the nine of `OppositeGroupsLimits`. -/
theorem opposite_groups_family_tendsto {Q k : ℕ → ℕ} (hk3 : ∀ n, 3 ≤ k n)
    (hk : Tendsto k atTop atTop) (hQ : ∀ n, 0 < Q n)
    {σm₁ σm₂ σr₁ σr₂ σc₁ σc₂ : ℕ → Fin 5 → ℝ}
    (hm₁ : ∀ n, FiveReadingsNear (σm₁ n) (movDists ((Q n : ℝ) * k n)) 0 (52 * Q n))
    (hm₂ : ∀ n, FiveReadingsNear (σm₂ n) (movDists ((Q n : ℝ) * k n))
      (3072 * ((Q n : ℝ) * k n)) (52 * Q n))
    (hr₁ : ∀ n, FiveReadingsNear (σr₁ n) (restDistsFirst ((Q n : ℝ) * k n)) 0 (52 * Q n))
    (hr₂ : ∀ n, FiveReadingsNear (σr₂ n) (restDistsSecond ((Q n : ℝ) * k n))
      (3840 * ((Q n : ℝ) * k n)) (52 * Q n))
    (hc₁ : ∀ n, FiveReadingsNear (σc₁ n) (movDists ((Q n : ℝ) * k n)) 0 (52 * Q n))
    (hc₂ : ∀ n, FiveReadingsNear (σc₂ n) (movDists ((Q n : ℝ) * k n))
      (6528 * ((Q n : ℝ) * k n)) (52 * Q n))
    {T₁ T₂ T₁' T₂' T₁c T₂c : ℕ → ℝ} {y₁ z₂ y₁' y₂' y₁c y₂c : ℕ → EuclideanSpace ℝ (Fin 3)}
    (f₁ : ∀ n, FitsFive (restPlacesFirst ((Q n : ℝ) * k n)) (σr₁ n) (52 * Q n) (T₁ n) (y₁ n))
    (f₂ : ∀ n, FitsFive (restPlacesSecond ((Q n : ℝ) * k n)) (σr₂ n) (52 * Q n) (T₂ n) (z₂ n))
    (f₁' : ∀ n, FitsFive (movPlaces ((Q n : ℝ) * k n)) (σm₁ n) (52 * Q n) (T₁' n) (y₁' n))
    (f₂' : ∀ n, FitsFive (movPlaces ((Q n : ℝ) * k n)) (σm₂ n) (52 * Q n) (T₂' n) (y₂' n))
    (fc₁ : ∀ n, FitsFive (oppPlaces ((Q n : ℝ) * k n)) (σc₁ n) (52 * Q n) (T₁c n) (y₁c n))
    (fc₂ : ∀ n, FitsFive (fun i => oppEvent ((Q n : ℝ) * k n)
      + oppPlaces ((Q n : ℝ) * k n) i) (σc₂ n) (52 * Q n) (T₂c n) (y₂c n)) :
    TwoGroupsLimits Q k T₁ T₂ T₁' T₂' y₁ z₂ y₁' y₂'
      ∧ OppositeGroupsLimits Q k T₁ T₂ T₁' T₂' T₁c T₂c y₁ z₂ y₁' y₂' y₁c y₂c := by
  have h2 := two_groups_family_tendsto hk3 hk hQ hm₁ hm₂ hr₁ hr₂ f₁ f₂ f₁' f₂'
  refine ⟨h2, ?_⟩
  obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, -, t14, -⟩ := h2
  have hQ0 : ∀ n, (0 : ℝ) < Q n := fun n => by exact_mod_cast hQ n
  have hk0 : ∀ n, (0 : ℝ) < k n := fun n => by
    have := hk3 n
    exact_mod_cast (show 0 < k n by omega)
  have hu : ∀ n, (0 : ℝ) < ((Q n : ℝ) * k n) := fun n => mul_pos (hQ0 n) (hk0 n)
  have he : ∀ n, 52 * (Q n : ℝ) ≤ 24 * ((Q n : ℝ) * k n) := fun n => by
    have : (3 : ℝ) ≤ k n := by exact_mod_cast hk3 n
    nlinarith [hQ0 n]
  have H := fun n => opposite_groups_charts_linear (hu n) (he n) (hm₁ n) (hm₂ n) (hr₁ n) (hr₂ n)
    (hc₁ n) (hc₂ n) (f₁ n) (f₂ n) (f₁' n) (f₂' n) (fc₁ n) (fc₂ n)
  have lT : ∀ {x : ℕ → ℝ} {c D : ℝ}, (∀ n, |x n - c * ((Q n : ℝ) * k n)| ≤ D * Q n) →
      Tendsto (fun n => x n / ((Q n : ℝ) * k n)) atTop (𝓝 c) := fun h =>
    tendsto_of_norm_sub_le_div_nat hk fun n => norm_div_unit_sub_le (hQ0 n) (hk0 n) (h n)
  have lY : ∀ {y : ℕ → EuclideanSpace ℝ (Fin 3)} {D : ℝ}, (∀ n, ‖y n‖ ≤ D * Q n) →
      Tendsto (fun n => ((Q n : ℝ) * k n)⁻¹ • y n) atTop (𝓝 0) := fun h =>
    tendsto_of_norm_sub_le_div_nat hk fun n => norm_smul_unit_le (hQ0 n) (hk0 n) (h n)
  have lN : ∀ {x : ℕ → ℝ} {D : ℝ}, (∀ n, 0 ≤ x n) → (∀ n, x n ≤ D * Q n) →
      Tendsto (fun n => x n / ((Q n : ℝ) * k n)) atTop (𝓝 0) := fun h0 h =>
    lT (D := _) fun n => by
      rw [zero_mul, sub_zero, abs_of_nonneg (h0 n)]
      exact h n
  have c1 : Tendsto (fun n => T₁c n / ((Q n : ℝ) * k n)) atTop (𝓝 0) :=
    lT (D := 6 * 52) fun n => by rw [zero_mul, sub_zero]; linarith [(H n).1.2]
  have c2 : Tendsto (fun n => ((Q n : ℝ) * k n)⁻¹ • y₁c n) atTop (𝓝 0) :=
    lY (D := 18 * 52) fun n => by linarith [(H n).1.1]
  have c3 : Tendsto (fun n => T₂c n / ((Q n : ℝ) * k n)) atTop (𝓝 6528) :=
    lT (D := 6 * 52) fun n => by linarith [(H n).2.1.2]
  have c4 : Tendsto (fun n => ((Q n : ℝ) * k n)⁻¹ • (y₂c n - oppEvent ((Q n : ℝ) * k n)))
      atTop (𝓝 0) :=
    lY (D := 18 * 52) fun n => by linarith [(H n).2.1.1]
  have c5 := lN (D := 62 * 52) (fun n => norm_nonneg
    (boostD fiveDir (-(3 / 5)) (T₁ n, y₁ n) - (T₁c n, y₁c n)))
    fun n => by linarith [(H n).2.2.1]
  have c6 := lN (D := 62 * 52) (fun n => norm_nonneg
    (boostD fiveDir (-(3 / 5)) (T₂ n, fivePlace ((Q n : ℝ) * k n) (9 / 4) 0 0 + z₂ n)
      - (T₂c n, y₂c n)))
    fun n => by linarith [(H n).2.2.2.1]
  have c7 := lN (D := 274 * 52) (fun n => norm_nonneg
    (boostD fiveDir (-(15 / 17)) (T₁' n, y₁' n) - (T₁c n, y₁c n)))
    fun n => by linarith [(H n).2.2.2.2.1]
  have c8 := lN (D := 274 * 52) (fun n => norm_nonneg
    (boostD fiveDir (-(15 / 17)) (T₂' n, y₂' n) - (T₂c n, y₂c n)))
    fun n => by linarith [(H n).2.2.2.2.2.1]
  have hd : Tendsto (fun n => ((T₂c n - T₁c n) ^ 2 - ‖y₂c n - y₁c n‖ ^ 2)
        / ((Q n : ℝ) * k n) ^ 2
      - ((T₂' n - T₁' n) ^ 2 - ‖y₂' n - y₁' n‖ ^ 2) / ((Q n : ℝ) * k n) ^ 2) atTop (𝓝 0) := by
    refine tendsto_of_norm_sub_le_div_nat hk (C := 715000 * 52) fun n => ?_
    have hu2 := pow_pos (hu n) 2
    rw [sub_zero, ← sub_div, Real.norm_eq_abs, abs_div, abs_of_pos hu2,
      div_le_div_iff₀ hu2 (hk0 n)]
    calc _ ≤ 715000 * ((Q n : ℝ) * k n) * (52 * Q n) * k n :=
          mul_le_mul_of_nonneg_right (H n).2.2.2.2.2.2.1 (hk0 n).le
      _ = 715000 * 52 * ((Q n : ℝ) * k n) ^ 2 := by ring
  have c9 := t14.add hd
  rw [add_zero] at c9
  refine ⟨c1, c2, c3, c4, c5, c6, c7, c8, Tendsto.congr (fun n => ?_) c9⟩
  ring

/-- ★★★ **The limit along the family for the opposite group, from the dynamics.** Along any sequence
of members of the family (`k n ≥ 3`, `k n → ∞`, `Q n ≥ 10⁴⁰ k n⁸`, `L n = 65536 Q n k n`,
reading times in the windows) there are thirty tick counts for each member such that, for any
points fitting the three groups' readings of those counts, the fifteen limits of
`TwoGroupsLimits` and the nine of `OppositeGroupsLimits` hold. -/
theorem torus_opposite_groups_family_tendsto {L a b Q k : ℕ → ℕ} [∀ n, NeZero (L n)]
    (hk3 : ∀ n, 3 ≤ k n) (hk : Tendsto k atTop atTop) (hQ : ∀ n, 10 ^ 40 * k n ^ 8 ≤ Q n)
    (hL : ∀ n, L n = 65536 * Q n * k n)
    (e₁ : ∀ n, (Fin 3 → ZMod (L n)) × (Fin 2 × Fin 2) ≃ Fin (a n + 1))
    (e₂ : ∀ n, ((Fin 3 → ZMod (L n)) × (Fin 2 × Fin 2)) × Fin 2 ≃ Fin (b n + 1))
    {t₁ t₂ s₁ s₂ u₁ u₂ : ℕ → Fin 4 → ℝ} {tE₁ tE₂ sF₁ sF₂ uE₁ uE₂ : ℕ → ℝ}
    (hw : ∀ n, FamilyWindows (Q n) (k n) (t₁ n) (t₂ n) (s₁ n) (s₂ n) (tE₁ n) (tE₂ n) (sF₁ n)
      (sF₂ n))
    (hwc : ∀ n, CrossWindows (Q n) (k n) (u₁ n) (u₂ n) (uE₁ n) (uE₂ n)) :
    ∃ (N₁ N₂ M₁ M₂ C₁ C₂ : ℕ → Fin 4 → ℕ) (NE₁ NE₂ MF₁ MF₂ CE₁ CE₂ : ℕ → ℕ),
      (∀ n, FamilyTickCounts (le_trans (by norm_num) (hk3 n)) (hQ n) (hL n) (e₁ n) (e₂ n)
        (t₁ n) (t₂ n) (s₁ n) (s₂ n) (tE₁ n) (tE₂ n) (sF₁ n) (sF₂ n)
        (N₁ n) (N₂ n) (M₁ n) (M₂ n) (NE₁ n) (NE₂ n) (MF₁ n) (MF₂ n))
      ∧ (∀ n, OppTickCounts (le_trans (by norm_num) (hk3 n)) (hQ n) (hL n) (e₁ n) (e₂ n)
        (u₁ n) (u₂ n) (uE₁ n) (uE₂ n) (C₁ n) (C₂ n) (CE₁ n) (CE₂ n))
      ∧ ∀ {T₁ T₂ T₁' T₂' T₁c T₂c : ℕ → ℝ}
          {y₁ z₂ y₁' y₂' y₁c y₂c : ℕ → EuclideanSpace ℝ (Fin 3)},
        (∀ n, FitsFive (restPlacesFirst ((Q n : ℝ) * k n))
          (famRestReadings (Q n) (M₁ n) (MF₁ n)) (52 * Q n) (T₁ n) (y₁ n)) →
        (∀ n, FitsFive (restPlacesSecond ((Q n : ℝ) * k n))
          (famRestReadings (Q n) (M₂ n) (MF₂ n)) (52 * Q n) (T₂ n) (z₂ n)) →
        (∀ n, FitsFive (movPlaces ((Q n : ℝ) * k n))
          (famMovReadings (Q n) (k n) (N₁ n) (NE₁ n)) (52 * Q n) (T₁' n) (y₁' n)) →
        (∀ n, FitsFive (movPlaces ((Q n : ℝ) * k n))
          (famMovReadings (Q n) (k n) (N₂ n) (NE₂ n)) (52 * Q n) (T₂' n) (y₂' n)) →
        (∀ n, FitsFive (oppPlaces ((Q n : ℝ) * k n))
          (oppReadingsFirst (Q n) (k n) (C₁ n) (CE₁ n)) (52 * Q n) (T₁c n) (y₁c n)) →
        (∀ n, FitsFive (fun i => oppEvent ((Q n : ℝ) * k n)
            + oppPlaces ((Q n : ℝ) * k n) i)
          (oppReadingsSecond (Q n) (k n) (C₂ n) (CE₂ n)) (52 * Q n) (T₂c n) (y₂c n)) →
        TwoGroupsLimits Q k T₁ T₂ T₁' T₂' y₁ z₂ y₁' y₂'
          ∧ OppositeGroupsLimits Q k T₁ T₂ T₁' T₂' T₁c T₂c y₁ z₂ y₁' y₂' y₁c y₂c := by
  choose N₁ N₂ M₁ M₂ NE₁ NE₂ MF₁ MF₂ hc hr using fun n =>
    torus_family_counts_readings (a := a n) (b := b n) (le_trans (by norm_num) (hk3 n)) (hQ n)
      (hL n) (e₁ n) (e₂ n) (hw n)
  choose C₁ C₂ CE₁ CE₂ hcc hn₁ hn₂ using fun n =>
    torus_opp_family_charts (a := a n) (b := b n) (le_trans (by norm_num) (hk3 n)) (hQ n)
      (hL n) (e₁ n) (e₂ n) (hwc n)
  refine ⟨N₁, N₂, M₁, M₂, C₁, C₂, NE₁, NE₂, MF₁, MF₂, CE₁, CE₂, hc, hcc, ?_⟩
  intro T₁ T₂ T₁' T₂' T₁c T₂c y₁ z₂ y₁' y₂' y₁c y₂c f₁ f₂ f₁' f₂' fc₁ fc₂
  have hQ0 : ∀ n, 0 < Q n := fun n =>
    lt_of_lt_of_le (Nat.mul_pos (by norm_num) (pow_pos (by have := hk3 n; omega) 8)) (hQ n)
  exact opposite_groups_family_tendsto hk3 hk hQ0
    (fun n => by obtain ⟨r, -, -, -⟩ := hr n; exact r)
    (fun n => by obtain ⟨-, r, -, -⟩ := hr n; exact r)
    (fun n => by obtain ⟨-, -, r, -⟩ := hr n; exact r)
    (fun n => by obtain ⟨-, -, -, r⟩ := hr n; exact r) hn₁ hn₂ f₁ f₂ f₁' f₂' fc₁ fc₂

end CSD.RecordLayer

end
