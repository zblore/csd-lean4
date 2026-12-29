/-
Copyright (c) 2026 Zayn Blore. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zayn Blore
-/
module

public import CsdLean4.RecordLayer.UnifiedTorusFamilyLimit
public import CsdLean4.RecordLayer.UnifiedTorusFamilyEther

/-!
# Points that fit the family's readings exist

**Category:** 7-SigmaLayer (the record layer). The author's programme "Completion of emergent
spacetime and resolution of locality" (2026-12-27), SP2, task 11; BACKLOG #448 block (6),
item (a); `specs/operational-spacetime-architecture.md` §10. No new assumption.

The charts of the torus family (`moving_chart_linear`, `rest_chart_linear_first`, UD-346)
say where any point that fits a group's five readings must lie. The limit theorem
(`torus_two_groups_family_tendsto`, conjunct 18 of `operationalSpacetime_from_sigma`)
holds "for any points fitting the readings", and that one exists was not shown. It is shown
here: the event itself, at the group's own time of it, fits.

* ★★ `fitsFive_zero_of_readingsNear` — readings within `e` of the distances of the places
  from a point, counted from the time `T₀`, are fitted within `e` by that point at `T₀`;
* ★★★ `torus_family_fitting_points` — **for every member of the family there are the twenty
  tick counts, with readings within `52 Q` of the configuration's distances, and each of
  the four charts (two groups, two events) has a point that fits its five readings within
  `52 Q`.**

## Exact scope

* **Existence of a fitting point**, the event at the origin of each chart. Where every
  fitting point lies is the charts' theorem, not this one.
* The tolerance is the readings' own, `52 Q`.
* The places of each group are the fabric's (UA-25).

References: `specs/future-work.md` (records to spacetime); `specs/BACKLOG.md` #448, #447;
`specs/operational-spacetime-architecture.md` (§10);
`specs/unified-record-spacetime-plan.md` (UA-25, UD-346, UD-508, UD-513);
`RecordLayer/UnifiedTorusFamilyLimit.lean` (`torus_family_counts_readings`,
`FamilyTickCounts`, `FamilyReadingsNear`, `torus_two_groups_family_tendsto`);
`RecordLayer/ReceptionChartLinear.lean` (`FitsFive`, `FiveReadingsNear`,
`moving_chart_linear`); `RecordLayer/UnifiedTorusFamilyEther.lean` (`norm_movPlaces`,
`norm_restPlacesFirst`, `norm_restPlacesSecond`).
-/

@[expose] public section

noncomputable section

namespace CSD.RecordLayer

/-- ★★ Readings near the distances from a point are fitted by that point. -/
theorem fitsFive_zero_of_readingsNear {p : Fin 5 → EuclideanSpace ℝ (Fin 3)} {σ d : Fin 5 → ℝ}
    {T₀ e : ℝ} (hd : ∀ i, ‖p i‖ = d i) (h : FiveReadingsNear σ d T₀ e) :
    FitsFive p σ e T₀ 0 := fun i => by
  rw [zero_sub, norm_neg, hd, abs_sub_comm]
  exact h i

/-- ★★★ **Points that fit the family's readings exist.** -/
theorem torus_family_fitting_points {L : ℕ} [NeZero L] {a b Q k : ℕ} (hk : 1 ≤ k)
    (hQ : 10 ^ 40 * k ^ 8 ≤ Q) (hL : L = 65536 * Q * k)
    (e₁ : (Fin 3 → ZMod L) × (Fin 2 × Fin 2) ≃ Fin (a + 1))
    (e₂ : ((Fin 3 → ZMod L) × (Fin 2 × Fin 2)) × Fin 2 ≃ Fin (b + 1))
    {t₁ t₂ s₁ s₂ : Fin 4 → ℝ} {tE₁ tE₂ sF₁ sF₂ : ℝ}
    (hw : FamilyWindows Q k t₁ t₂ s₁ s₂ tE₁ tE₂ sF₁ sF₂) :
    ∃ (N₁ N₂ M₁ M₂ : Fin 4 → ℕ) (NE₁ NE₂ MF₁ MF₂ : ℕ),
      FamilyTickCounts hk hQ hL e₁ e₂ t₁ t₂ s₁ s₂ tE₁ tE₂ sF₁ sF₂ N₁ N₂ M₁ M₂ NE₁ NE₂ MF₁ MF₂
      ∧ FamilyReadingsNear Q k N₁ N₂ M₁ M₂ NE₁ NE₂ MF₁ MF₂
      ∧ FitsFive (movPlaces ((Q : ℝ) * k)) (famMovReadings Q k N₁ NE₁) (52 * Q) 0 0
      ∧ FitsFive (movPlaces ((Q : ℝ) * k)) (famMovReadings Q k N₂ NE₂) (52 * Q)
          (3072 * ((Q : ℝ) * k)) 0
      ∧ FitsFive (restPlacesFirst ((Q : ℝ) * k)) (famRestReadings Q M₁ MF₁) (52 * Q) 0 0
      ∧ FitsFive (restPlacesSecond ((Q : ℝ) * k)) (famRestReadings Q M₂ MF₂) (52 * Q)
          (3840 * ((Q : ℝ) * k)) 0 := by
  obtain ⟨N₁, N₂, M₁, M₂, NE₁, NE₂, MF₁, MF₂, hc, hr⟩ :=
    torus_family_counts_readings (a := a) (b := b) hk hQ hL e₁ e₂ hw
  have hQk : (0 : ℝ) ≤ (Q : ℝ) * k := by positivity
  obtain ⟨h1, h2, h3, h4⟩ := hr
  exact ⟨N₁, N₂, M₁, M₂, NE₁, NE₂, MF₁, MF₂, hc, ⟨h1, h2, h3, h4⟩,
    fitsFive_zero_of_readingsNear (norm_movPlaces hQk) h1,
    fitsFive_zero_of_readingsNear (norm_movPlaces hQk) h2,
    fitsFive_zero_of_readingsNear (norm_restPlacesFirst hQk) h3,
    fitsFive_zero_of_readingsNear (norm_restPlacesSecond hQk) h4⟩

end CSD.RecordLayer

end
