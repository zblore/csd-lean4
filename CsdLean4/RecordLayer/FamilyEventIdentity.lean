/-
Copyright (c) 2026 Zayn Blore. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zayn Blore
-/
module

public import CsdLean4.RecordLayer.FamilyFittingPoints

/-!
# Which chart point is of which event, for the family's two groups

**Category:** 7-SigmaLayer (the record layer). The author's programme "Completion of emergent
spacetime and resolution of locality" (2026-12-27), SP2, task 4; BACKLOG #448 block (6),
item (c); `specs/operational-spacetime-architecture.md` §10. No new assumption.

`RecordLayer/RecordEventIdentity.lean` (UO-27) shows that two observers' logs of the same
events are matched by the order of their counts. The torus family's two groups each make
two charts, of two events. Here the same is shown for them: from the readings alone each
group can tell which of its two chart points is the earlier, the two groups agree on it,
and the other pairing of chart points fails the boost by more than the boost's own error.

* ★★★ `two_groups_event_identity` — **kinematic.** For readings within `e ≤ 24 Q` of the
  configuration's: any fitting point of a group's first chart is earlier than any fitting
  point of its second, for both groups; and the boost of the resting group's first chart
  point misses the moving group's second chart point in time by more than `34 e`, the
  bound within which it meets the first (`two_groups_charts_linear`);
* ★★★ `torus_family_event_identity` — **dynamical**: for every member of the family with
  `k ≥ 3` there are the twenty tick counts, from the flow, whose readings have that property
  with `e = 52 Q` in the unit `Q k`.

## Exact scope

* **Two events, timelike separated** (interval `3072 Q k`); the order of their times is the
  same for every observer, and that is what identifies them. Events at spacelike separation
  are not identified this way (`exists_boostD_reverses_spacelike`).
* The pairing is tested by the boost at the supplied velocity `3/5`.
* The places of each group are the fabric's (UA-25).

References: `specs/future-work.md` (records to spacetime); `specs/BACKLOG.md` #448, #447;
`specs/operational-spacetime-architecture.md` (§10);
`specs/unified-record-spacetime-plan.md` (UA-25, UD-346, UD-508, UD-513, UD-514);
`RecordLayer/ReceptionChartLinear.lean` (`two_groups_charts_linear`, `FitsFive`);
`RecordLayer/FamilyFittingPoints.lean` (`fitsFive_zero_of_readingsNear`);
`RecordLayer/RecordEventIdentity.lean` (`LogsRelated.apply_eq_iff_of_near`);
`RecordLayer/UnifiedTorusFamilyLimit.lean` (`torus_family_counts_readings`).
-/

@[expose] public section

noncomputable section

namespace CSD.RecordLayer

/-- ★★★ **Which chart point is of which event: kinematic.** -/
theorem two_groups_event_identity {Q e : ℝ} {σm₁ σm₂ σr₁ σr₂ : Fin 5 → ℝ} (hQ : 0 < Q)
    (he : e ≤ 24 * Q) (hm₁ : FiveReadingsNear σm₁ (movDists Q) 0 e)
    (hm₂ : FiveReadingsNear σm₂ (movDists Q) (3072 * Q) e)
    (hr₁ : FiveReadingsNear σr₁ (restDistsFirst Q) 0 e)
    (hr₂ : FiveReadingsNear σr₂ (restDistsSecond Q) (3840 * Q) e) :
    (∀ T₁ y₁ T₂ y₂, FitsFive (movPlaces Q) σm₁ e T₁ y₁ → FitsFive (movPlaces Q) σm₂ e T₂ y₂ →
        T₁ < T₂)
    ∧ (∀ T₁ y₁ T₂ z₂, FitsFive (restPlacesFirst Q) σr₁ e T₁ y₁ →
        FitsFive (restPlacesSecond Q) σr₂ e T₂ z₂ → T₁ < T₂)
    ∧ (∀ T y T' y', FitsFive (restPlacesFirst Q) σr₁ e T y →
        FitsFive (movPlaces Q) σm₂ e T' y' →
        34 * e < |(boostD fiveDir (3 / 5) (T, y)).1 - T'|) := by
  have he0 : 0 ≤ e := (abs_nonneg _).trans (hm₁ 0)
  have h := two_groups_charts_linear hQ he hm₁ hm₂ hr₁ hr₂
  obtain ⟨c1, c2, c3, c4, c5, -⟩ := h
  refine ⟨fun T₁ y₁ T₂ y₂ f1 f2 => ?_, fun T₁ y₁ T₂ z₂ f1 f2 => ?_,
    fun T y T' y' f1 f2 => ?_⟩
  · have a := abs_le.1 (c1 T₁ y₁ f1).2
    have b := abs_le.1 (c2 T₂ y₂ f2).2
    linarith
  · have a := abs_le.1 (c3 T₁ y₁ f1).2
    have b := abs_le.1 (c4 T₂ z₂ f2).2
    linarith
  · have f0 : FitsFive (movPlaces Q) σm₁ e 0 0 :=
      fitsFive_zero_of_readingsNear (norm_movPlaces hQ.le) hm₁
    have a := abs_le.1 (c5 T y 0 0 f1 f0).1
    have b := abs_le.1 (c2 T' y' f2).2
    rw [sub_zero] at a
    rw [lt_abs]
    right
    linarith

/-- ★★★ **Which chart point is of which event: from the flow.** -/
theorem torus_family_event_identity {L : ℕ} [NeZero L] {a b Q k : ℕ} (hk : 3 ≤ k)
    (hQ : 10 ^ 40 * k ^ 8 ≤ Q) (hL : L = 65536 * Q * k)
    (e₁ : (Fin 3 → ZMod L) × (Fin 2 × Fin 2) ≃ Fin (a + 1))
    (e₂ : ((Fin 3 → ZMod L) × (Fin 2 × Fin 2)) × Fin 2 ≃ Fin (b + 1))
    {t₁ t₂ s₁ s₂ : Fin 4 → ℝ} {tE₁ tE₂ sF₁ sF₂ : ℝ}
    (hw : FamilyWindows Q k t₁ t₂ s₁ s₂ tE₁ tE₂ sF₁ sF₂) :
    ∃ (N₁ N₂ M₁ M₂ : Fin 4 → ℕ) (NE₁ NE₂ MF₁ MF₂ : ℕ),
      FamilyTickCounts (by omega : 1 ≤ k) hQ hL e₁ e₂ t₁ t₂ s₁ s₂ tE₁ tE₂ sF₁ sF₂ N₁ N₂ M₁ M₂
        NE₁ NE₂ MF₁ MF₂
      ∧ (∀ T₁ y₁ T₂ y₂,
          FitsFive (movPlaces ((Q : ℝ) * k)) (famMovReadings Q k N₁ NE₁) (52 * Q) T₁ y₁ →
          FitsFive (movPlaces ((Q : ℝ) * k)) (famMovReadings Q k N₂ NE₂) (52 * Q) T₂ y₂ →
          T₁ < T₂)
      ∧ (∀ T₁ y₁ T₂ z₂,
          FitsFive (restPlacesFirst ((Q : ℝ) * k)) (famRestReadings Q M₁ MF₁) (52 * Q) T₁ y₁ →
          FitsFive (restPlacesSecond ((Q : ℝ) * k)) (famRestReadings Q M₂ MF₂) (52 * Q) T₂ z₂ →
          T₁ < T₂)
      ∧ (∀ T y T' y',
          FitsFive (restPlacesFirst ((Q : ℝ) * k)) (famRestReadings Q M₁ MF₁) (52 * Q) T y →
          FitsFive (movPlaces ((Q : ℝ) * k)) (famMovReadings Q k N₂ NE₂) (52 * Q) T' y' →
          34 * (52 * (Q : ℝ)) < |(boostD fiveDir (3 / 5) (T, y)).1 - T'|) := by
  obtain ⟨N₁, N₂, M₁, M₂, NE₁, NE₂, MF₁, MF₂, hc, h1, h2, h3, h4⟩ :=
    torus_family_counts_readings (a := a) (b := b) (by omega : 1 ≤ k) hQ hL e₁ e₂ hw
  have hQ0 : (0 : ℝ) < Q := by
    have : (0 : ℕ) < Q := lt_of_lt_of_le (by positivity) hQ
    exact_mod_cast this
  have hk3 : (3 : ℝ) ≤ k := by exact_mod_cast hk
  have hQk : (0 : ℝ) < (Q : ℝ) * k := by positivity
  have he : 52 * (Q : ℝ) ≤ 24 * ((Q : ℝ) * k) := by nlinarith
  obtain ⟨i1, i2, i3⟩ := two_groups_event_identity hQk he h1 h2 h3 h4
  exact ⟨N₁, N₂, M₁, M₂, NE₁, NE₂, MF₁, MF₂, hc, i1, i2, i3⟩

end CSD.RecordLayer

end
