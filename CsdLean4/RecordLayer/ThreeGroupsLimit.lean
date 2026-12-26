/-
Copyright (c) 2026 Zayn Blore. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zayn Blore
-/
module

public import CsdLean4.RecordLayer.ThreeGroupsFamily

/-!
# The limit along the family for three groups

**Category:** 7-SigmaLayer (the record layer). BACKLOG #447, RS10, tasks 9, 11, 12 and 13, the
acceptance criterion's limit for the third group; obligation UO-31. No new assumption.

`torus_two_groups_family_tendsto` (UD-347) is the limit along the family for the resting
group and the group moving along the first axis. `torus_three_groups_family` (UD-448) gives
the third group's bounds at each member, every one a constant times `Q` against the unit
`Q k`. Here the limit is stated for the third group and joined to UD-347's.

* `ThreeGroupsLimits` — the nine limits of the third group;
* ★★★ `three_groups_family_tendsto` — **kinematic: readings of both events by the three groups
  within `52 Q` along a sequence with `k n → ∞` give the fifteen limits of UD-347 and the nine
  of the third group**;
* ★★★ `torus_three_groups_family_tendsto` — **dynamical: along any sequence of members of the
  family with `k n → ∞` there are thirty tick counts for each member whose readings give
  those limits.**

## Exact scope

* **What the nine limits say.** Rescaled by `Q n · k n`: the third group's chart of the first
  event tends to `(0, 0)` and of the second to `(4800, (9/4, −45/16, 0) · 1024)`; the boost
  along the second axis of the resting charts tends to the third group's charts, at both
  events; the composite of the two boosts carries the moving group's charts to the third
  group's, at both events; and the third group's squared interval tends to `3072²`, the two
  other groups' limit. **So the three groups share one limiting interval, and their charts
  are related in the limit by the boosts.**
* **The limit follows from the bounds** of UD-448; it adds no estimate. The limits are the
  configuration's: `4800` is the second event's time in the third group's frame.
* **Three groups, two lines, one speed, the linear coupling.** The limit for a class of
  response laws is UD-454's, for two groups.
* **Points that fit are supposed; thirty flows for each member, not one arena; `k ≥ 3`; the
  velocities, places and offsets are supplied; flow times (UA-7)**, as UD-347 and UD-448.

References: `specs/future-work.md` (records to spacetime); `specs/BACKLOG.md` #447, #444;
`specs/unified-record-spacetime-plan.md` (UO-31, UD-347, UD-447, UD-448, UD-455, UD-457);
`RecordLayer/ThreeGroupsFamily.lean` (`three_groups_charts_linear`,
`torus_three_groups_family`); `RecordLayer/UnifiedTorusFamilyLimit.lean`
(`two_groups_family_tendsto`, `TwoGroupsLimits`, `tendsto_of_norm_sub_le_div_nat`);
`RecordLayer/ThirdGroupFamily.lean` (`torus_cross_family_charts`).
-/

@[expose] public section

noncomputable section

open CSD.CV CSD.LF4 Projectivization Matrix.UnitaryGroup MeasureTheory NormedSpace Set Filter
open scoped Manifold ContDiff Matrix Matrix.Norms.L2Operator LinearAlgebra.Projectivization
open scoped Topology Kronecker RealInnerProductSpace

namespace CSD.RecordLayer

/-- **The third group's nine limits** along a sequence of members, in the unit `Q n · k n`,
for fitting points `(T₁, y₁)`, `(T₂, z₂)` of the resting group's charts, `(T₁', y₁')`,
`(T₂', y₂')` of the group moving along the first axis and `(T₁c, y₁c)`, `(T₂c, y₂c)` of the
group moving along the second. -/
def ThreeGroupsLimits (Q k : ℕ → ℕ) (T₁ T₂ T₁' T₂' T₁c T₂c : ℕ → ℝ)
    (y₁ z₂ y₁' y₂' y₁c y₂c : ℕ → EuclideanSpace ℝ (Fin 3)) : Prop :=
  Tendsto (fun n => T₁c n / ((Q n : ℝ) * k n)) atTop (𝓝 0)
  ∧ Tendsto (fun n => ((Q n : ℝ) * k n)⁻¹ • y₁c n) atTop (𝓝 0)
  ∧ Tendsto (fun n => T₂c n / ((Q n : ℝ) * k n)) atTop (𝓝 4800)
  ∧ Tendsto (fun n => ((Q n : ℝ) * k n)⁻¹ • (y₂c n - crossEvent ((Q n : ℝ) * k n))) atTop
      (𝓝 0)
  ∧ Tendsto (fun n => ‖boostD crossE (3 / 5) (T₁ n, y₁ n) - (T₁c n, y₁c n)‖
      / ((Q n : ℝ) * k n)) atTop (𝓝 0)
  ∧ Tendsto (fun n => ‖boostD crossE (3 / 5)
        (T₂ n, fivePlace ((Q n : ℝ) * k n) (9 / 4) 0 0 + z₂ n) - (T₂c n, y₂c n)‖
      / ((Q n : ℝ) * k n)) atTop (𝓝 0)
  ∧ Tendsto (fun n => ‖boostD crossE (3 / 5) (boostD fiveDir (-(3 / 5)) (T₁' n, y₁' n))
        - (T₁c n, y₁c n)‖ / ((Q n : ℝ) * k n)) atTop (𝓝 0)
  ∧ Tendsto (fun n => ‖boostD crossE (3 / 5) (boostD fiveDir (-(3 / 5)) (T₂' n, y₂' n))
        - (T₂c n, y₂c n)‖ / ((Q n : ℝ) * k n)) atTop (𝓝 0)
  ∧ Tendsto (fun n => ((T₂c n - T₁c n) ^ 2 - ‖y₂c n - y₁c n‖ ^ 2)
      / ((Q n : ℝ) * k n) ^ 2) atTop (𝓝 (3072 ^ 2))

/-- ★★★ **The limit along the family for three groups, kinematic.** Along a sequence with
`k n ≥ 3`, `k n → ∞`, and readings of both events by the three groups within `52 Q n` of the
configuration's distances in the unit `Q n · k n`, any fitting points give the fifteen limits
of `TwoGroupsLimits` and the nine of `ThreeGroupsLimits`. -/
theorem three_groups_family_tendsto {Q k : ℕ → ℕ} (hk3 : ∀ n, 3 ≤ k n)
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
      (4800 * ((Q n : ℝ) * k n)) (52 * Q n))
    {T₁ T₂ T₁' T₂' T₁c T₂c : ℕ → ℝ} {y₁ z₂ y₁' y₂' y₁c y₂c : ℕ → EuclideanSpace ℝ (Fin 3)}
    (f₁ : ∀ n, FitsFive (restPlacesFirst ((Q n : ℝ) * k n)) (σr₁ n) (52 * Q n) (T₁ n) (y₁ n))
    (f₂ : ∀ n, FitsFive (restPlacesSecond ((Q n : ℝ) * k n)) (σr₂ n) (52 * Q n) (T₂ n) (z₂ n))
    (f₁' : ∀ n, FitsFive (movPlaces ((Q n : ℝ) * k n)) (σm₁ n) (52 * Q n) (T₁' n) (y₁' n))
    (f₂' : ∀ n, FitsFive (movPlaces ((Q n : ℝ) * k n)) (σm₂ n) (52 * Q n) (T₂' n) (y₂' n))
    (fc₁ : ∀ n, FitsFive (crossPlaces ((Q n : ℝ) * k n)) (σc₁ n) (52 * Q n) (T₁c n) (y₁c n))
    (fc₂ : ∀ n, FitsFive (fun i => crossEvent ((Q n : ℝ) * k n)
      + crossPlaces ((Q n : ℝ) * k n) i) (σc₂ n) (52 * Q n) (T₂c n) (y₂c n)) :
    TwoGroupsLimits Q k T₁ T₂ T₁' T₂' y₁ z₂ y₁' y₂'
      ∧ ThreeGroupsLimits Q k T₁ T₂ T₁' T₂' T₁c T₂c y₁ z₂ y₁' y₂' y₁c y₂c := by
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
  have H := fun n => three_groups_charts_linear (hu n) (he n) (hm₁ n) (hm₂ n) (hr₁ n) (hr₂ n)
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
  have c3 : Tendsto (fun n => T₂c n / ((Q n : ℝ) * k n)) atTop (𝓝 4800) :=
    lT (D := 6 * 52) fun n => by linarith [(H n).2.1.2]
  have c4 : Tendsto (fun n => ((Q n : ℝ) * k n)⁻¹ • (y₂c n - crossEvent ((Q n : ℝ) * k n)))
      atTop (𝓝 0) :=
    lY (D := 18 * 52) fun n => by linarith [(H n).2.1.1]
  have c5 := lN (D := 62 * 52) (fun n => norm_nonneg
    (boostD crossE (3 / 5) (T₁ n, y₁ n) - (T₁c n, y₁c n)))
    fun n => by linarith [(H n).2.2.1]
  have c6 := lN (D := 62 * 52) (fun n => norm_nonneg
    (boostD crossE (3 / 5) (T₂ n, fivePlace ((Q n : ℝ) * k n) (9 / 4) 0 0 + z₂ n)
      - (T₂c n, y₂c n)))
    fun n => by linarith [(H n).2.2.2.1]
  have c7 := lN (D := 274 * 52) (fun n => norm_nonneg
    (boostD crossE (3 / 5) (boostD fiveDir (-(3 / 5)) (T₁' n, y₁' n)) - (T₁c n, y₁c n)))
    fun n => by linarith [(H n).2.2.2.2.1]
  have c8 := lN (D := 274 * 52) (fun n => norm_nonneg
    (boostD crossE (3 / 5) (boostD fiveDir (-(3 / 5)) (T₂' n, y₂' n)) - (T₂c n, y₂c n)))
    fun n => by linarith [(H n).2.2.2.2.2.1]
  have hd : Tendsto (fun n => ((T₂c n - T₁c n) ^ 2 - ‖y₂c n - y₁c n‖ ^ 2)
        / ((Q n : ℝ) * k n) ^ 2
      - ((T₂' n - T₁' n) ^ 2 - ‖y₂' n - y₁' n‖ ^ 2) / ((Q n : ℝ) * k n) ^ 2) atTop (𝓝 0) := by
    refine tendsto_of_norm_sub_le_div_nat hk (C := 524000 * 52) fun n => ?_
    have hu2 := pow_pos (hu n) 2
    rw [sub_zero, ← sub_div, Real.norm_eq_abs, abs_div, abs_of_pos hu2,
      div_le_div_iff₀ hu2 (hk0 n)]
    calc _ ≤ 524000 * ((Q n : ℝ) * k n) * (52 * Q n) * k n :=
          mul_le_mul_of_nonneg_right (H n).2.2.2.2.2.2.1 (hk0 n).le
      _ = 524000 * 52 * ((Q n : ℝ) * k n) ^ 2 := by ring
  have c9 := t14.add hd
  rw [add_zero] at c9
  refine ⟨c1, c2, c3, c4, c5, c6, c7, c8, Tendsto.congr (fun n => ?_) c9⟩
  ring

/-- ★★★ **The limit along the family for three groups, from the dynamics.** Along any sequence
of members of the family (`k n ≥ 3`, `k n → ∞`, `Q n ≥ 10⁴⁰ k n⁸`, `L n = 65536 Q n k n`,
reading times in the windows) there are thirty tick counts for each member such that, for any
points fitting the three groups' readings of those counts, the fifteen limits of
`TwoGroupsLimits` and the nine of `ThreeGroupsLimits` hold. -/
theorem torus_three_groups_family_tendsto {L a b Q k : ℕ → ℕ} [∀ n, NeZero (L n)]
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
      ∧ (∀ n, CrossTickCounts (le_trans (by norm_num) (hk3 n)) (hQ n) (hL n) (e₁ n) (e₂ n)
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
        (∀ n, FitsFive (crossPlaces ((Q n : ℝ) * k n))
          (crossReadingsFirst (Q n) (k n) (C₁ n) (CE₁ n)) (52 * Q n) (T₁c n) (y₁c n)) →
        (∀ n, FitsFive (fun i => crossEvent ((Q n : ℝ) * k n)
            + crossPlaces ((Q n : ℝ) * k n) i)
          (crossReadingsSecond (Q n) (k n) (C₂ n) (CE₂ n)) (52 * Q n) (T₂c n) (y₂c n)) →
        TwoGroupsLimits Q k T₁ T₂ T₁' T₂' y₁ z₂ y₁' y₂'
          ∧ ThreeGroupsLimits Q k T₁ T₂ T₁' T₂' T₁c T₂c y₁ z₂ y₁' y₂' y₁c y₂c := by
  choose N₁ N₂ M₁ M₂ NE₁ NE₂ MF₁ MF₂ hc hr using fun n =>
    torus_family_counts_readings (a := a n) (b := b n) (le_trans (by norm_num) (hk3 n)) (hQ n)
      (hL n) (e₁ n) (e₂ n) (hw n)
  choose C₁ C₂ CE₁ CE₂ hcc hn₁ hn₂ using fun n =>
    torus_cross_family_charts (a := a n) (b := b n) (le_trans (by norm_num) (hk3 n)) (hQ n)
      (hL n) (e₁ n) (e₂ n) (hwc n)
  refine ⟨N₁, N₂, M₁, M₂, C₁, C₂, NE₁, NE₂, MF₁, MF₂, CE₁, CE₂, hc, hcc, ?_⟩
  intro T₁ T₂ T₁' T₂' T₁c T₂c y₁ z₂ y₁' y₂' y₁c y₂c f₁ f₂ f₁' f₂' fc₁ fc₂
  have hQ0 : ∀ n, 0 < Q n := fun n =>
    lt_of_lt_of_le (Nat.mul_pos (by norm_num) (pow_pos (by have := hk3 n; omega) 8)) (hQ n)
  exact three_groups_family_tendsto hk3 hk hQ0
    (fun n => by obtain ⟨r, -, -, -⟩ := hr n; exact r)
    (fun n => by obtain ⟨-, r, -, -⟩ := hr n; exact r)
    (fun n => by obtain ⟨-, -, r, -⟩ := hr n; exact r)
    (fun n => by obtain ⟨-, -, -, r⟩ := hr n; exact r) hn₁ hn₂ f₁ f₂ f₁' f₂' fc₁ fc₂

end CSD.RecordLayer

end
