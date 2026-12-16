/-
Copyright (c) 2026 Zayn Blore. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zayn Blore
-/
module

public import CsdLean4.RecordLayer.SelectingTower

/-!
# RecordLayer/SelectingTowerVolume: the selected starts as a symplectic volume of one arena

**Category:** 7-SigmaLayer (dynamical measurement). The author's programme of 2026-12-13
("Physical origin of quantum measurement"), Task 5, the first link. BACKLOG #445.

`SelectingTower.lean` composes the selecting runs on the arena `Tower N n` with `n + 1` tori and
shows which starts end with a record of `Yes` on every torus. This module gives the symplectic
volume of those starts, and restates the concentration of `RecordSelectedRegister.lean` and
`RecordSelectedChain.lean` as a statement about that volume.

## Main results

* `selectedTower`, `mem_selectedTower_iff_records` — the starts with the carrier in `D` and
  every torus in the `Yes` set of the carrier; they are the starts with the carrier in `D`,
  every torus ready, and a record of `Yes` on every torus after the composed runs.
* ★★★ `towerVolume_selectedTower` — their symplectic volume is the total mass of the arena
  times `∫_D (⟨Q⟩ · vol(ready))ⁿ⁺¹ dμ_FS`.
* `towerVolume_selectedTower_div` — the fraction of the selected starts with the carrier in `D`
  is the fraction computed in `RecordSelectedRegister.lean` with `n + 1` pointers.
* ★★★ `tendsto_towerVolume_not_near_threeQubit`, ★★★ `tendsto_towerVolume_not_chainGood` —
  for the system with two registers, the fraction of the selected starts, by symplectic volume
  of the one arena, whose carrier is not nearly calibrated, or not good for the chain, goes to
  `0` as the number of tori grows.

## Exact scope

* The arena changes with the number of runs: `n + 1` runs are on the arena with `n + 1` tori.
  The limit is over this family of arenas.
* The selecting runs keep `⟨Q⟩`, so the carrier at the end is nearly calibrated when the
  carrier at the start has weight at least `1 − δ`
  (`towerCarrier_selectTower_mem_chainGood`). The fractions here are stated for the carrier at
  the start.
* The chain that follows the selection is not composed with it on one arena here.
* The detector's calibration (UA-24) is assumed. The weight is not derived.

## References

`RecordLayer/SelectingTower.lean` (`selectTower`, `selectTower_records_iff`);
`LF4/TowerVolume.lean` (`towerVolume`, `towerCoords`, `measurePreserving_towerCoords`,
`towerVolume_apply`); `RecordLayer/RecordSelectedRegister.lean` (`allYesStarts`,
`volume_allYesStarts`, `tendsto_allYes_not_near_threeQubit`);
`RecordLayer/RecordSelectedChain.lean` (`chainGoodCarriers`);
`specs/unified-record-spacetime-plan.md` (UA-24); `specs/BACKLOG.md` #445; `specs/future-work.md`.
-/

@[expose] public section

noncomputable section

open Projectivization MeasureTheory Set Filter CSD.LF4 DifferentialForm
open Matrix.UnitaryGroup
open scoped Manifold ContDiff LinearAlgebra.Projectivization Matrix.Norms.L2Operator Topology
open scoped Matrix ENNReal

namespace CSD.RecordLayer

section General

variable {N : ℕ} {Q : Matrix (Fin (N + 1)) (Fin (N + 1)) ℂ} {L : ℝ}

/-- The starts of the arena with `n + 1` tori whose carrier is in `D` and whose every torus is
in the `Yes` set of the carrier. -/
def selectedTower (Q : Matrix (Fin (N + 1)) (Fin (N + 1)) ℂ) (L : ℝ) (n : ℕ)
    (D : Set (CPN (N + 1))) : Set (Tower N n) :=
  {z | towerCarrier N n z ∈ D ∧ ∀ i, towerPointers N n z i ∈ binaryYesSet Q L (towerCarrier N n z)}

theorem selectedTower_mono (n : ℕ) {D D' : Set (CPN (N + 1))} (h : D ⊆ D') :
    selectedTower Q L n D ⊆ selectedTower Q L n D' := fun _ hz => ⟨h hz.1, hz.2⟩

theorem selectedTower_eq_preimage (Q : Matrix (Fin (N + 1)) (Fin (N + 1)) ℂ) (L : ℝ) (n : ℕ)
    (D : Set (CPN (N + 1))) :
    selectedTower Q L n D = towerCoords N n ⁻¹' allYesStarts Q L (n + 1) D := rfl

/-- The selected starts are the starts with the carrier in `D`, every torus ready, and a record
of `Yes` on every torus after the composed selecting runs. -/
theorem mem_selectedTower_iff_records (hQ : Q.IsHermitian) (hQQ : Q * Q = Q) (hL0 : 0 < L)
    (hL : L < 1 / 4) (n : ℕ) (D : Set (CPN (N + 1))) (z : Tower N n) :
    z ∈ selectedTower Q L n D ↔ towerCarrier N n z ∈ D
      ∧ ∀ i, towerPointers N n z i ∈ binaryReady L
        ∧ rep (towerPointers N n (selectTower Q L n z) i).1 ∈ Ioc (3 * L) (4 * L) :=
  and_congr_right fun _ => (selectTower_records_iff hQ hQQ hL0 hL n z).symm

/-- The symplectic volume of the selected starts is the total mass times their volume in the
coordinates carrier, pointers. -/
theorem towerVolume_selectedTower_coords (hQ : Q.IsHermitian) (hQQ : Q * Q = Q) (hL0 : 0 < L)
    (hL : L < 1 / 4) (p₀ : CPN (N + 1)) (n : ℕ) {D : Set (CPN (N + 1))}
    (hD : MeasurableSet D) :
    towerVolume N n (selectedTower Q L n D)
      = towerVolume N n Set.univ
        * ((fsMeasure p₀).prod (volume : Measure (Fin (n + 1) → KTorus)))
          (allYesStarts Q L (n + 1) D) := by
  rw [selectedTower_eq_preimage, towerVolume_apply N p₀,
    (measurePreserving_towerCoords N p₀ n).measure_preimage
      (measurableSet_allYesStarts hQ hQQ hL0 hL (n + 1) hD).nullMeasurableSet]

/-- ★★★ **The symplectic volume of the selected starts** of the arena with `n + 1` tori is the
total mass of the arena times `∫_D (⟨Q⟩ · vol(ready))ⁿ⁺¹ dμ_FS`. -/
theorem towerVolume_selectedTower (hQ : Q.IsHermitian) (hQQ : Q * Q = Q) (hL0 : 0 < L)
    (hL : L < 1 / 4) (p₀ : CPN (N + 1)) (n : ℕ) {D : Set (CPN (N + 1))}
    (hD : MeasurableSet D) :
    towerVolume N n (selectedTower Q L n D)
      = towerVolume N n Set.univ
        * ∫⁻ x in D, (ENNReal.ofReal (expectation Q x)
          * (volume : Measure KTorus) (binaryReady L)) ^ (n + 1) ∂(fsMeasure p₀) := by
  rw [towerVolume_selectedTower_coords hQ hQQ hL0 hL p₀ n hD,
    volume_allYesStarts hQ hQQ hL0 hL p₀ (n + 1) hD]

/-- The fraction of the selected starts with the carrier in `D`, by symplectic volume of the
arena, is the fraction in the coordinates carrier, pointers. -/
theorem towerVolume_selectedTower_div (hQ : Q.IsHermitian) (hQQ : Q * Q = Q) (hL0 : 0 < L)
    (hL : L < 1 / 4) (p₀ : CPN (N + 1)) (n : ℕ) {D : Set (CPN (N + 1))}
    (hD : MeasurableSet D) :
    towerVolume N n (selectedTower Q L n D) / towerVolume N n (selectedTower Q L n univ)
      = ((fsMeasure p₀).prod (volume : Measure (Fin (n + 1) → KTorus)))
          (allYesStarts Q L (n + 1) D)
        / ((fsMeasure p₀).prod (volume : Measure (Fin (n + 1) → KTorus)))
          (allYesStarts Q L (n + 1) univ) := by
  rw [towerVolume_selectedTower_coords hQ hQQ hL0 hL p₀ n hD,
    towerVolume_selectedTower_coords hQ hQQ hL0 hL p₀ n MeasurableSet.univ]
  exact ENNReal.mul_div_mul_left _ _ (towerVolume_univ_ne_zero N n)
    (towerVolume_univ_ne_top N n)

end General

section ThreeQubit

variable {L ε δ : ℝ}

theorem measurableSet_nearSet {N : ℕ} (B C : Finset (Fin (N + 1))) (δ : ℝ) :
    MeasurableSet (nearSet B C δ) :=
  ((isClosed_le continuous_const (continuous_expectation _)).inter
    (isClosed_le (continuous_expectation _) continuous_const)).measurableSet

/-- ★★★ **The selected starts of the one arena are nearly calibrated.** For the system with two
registers and `Q` = "the register `y` holds `1` and the register `n` holds `0`", the fraction
of the selected starts, by symplectic volume of the arena with `n + 1` tori, whose carrier is
not nearly calibrated goes to `0` as `n` grows. -/
theorem tendsto_towerVolume_not_near_threeQubit (hL0 : 0 < L) (hL : L < 1 / 4)
    (hδ0 : 0 < δ) (hδ : δ ≤ 1) :
    Tendsto (fun n : ℕ =>
      towerVolume 7 n (selectedTower (bitProj (regYYes \ regNYes)) L n
          (nearSet regYYes regNYes δ)ᶜ)
        / towerVolume 7 n (selectedTower (bitProj (regYYes \ regNYes)) L n univ))
      atTop (𝓝 0) := by
  obtain ⟨p₀⟩ : Nonempty (CPN (7 + 1)) := inferInstance
  have h := (tendsto_allYes_not_near_threeQubit hL0 hL p₀ hδ0 hδ).comp (tendsto_add_atTop_nat 1)
  refine h.congr fun n => ?_
  exact (towerVolume_selectedTower_div (bitProj_isHermitian _) (bitProj_mul_self _) hL0 hL p₀ n
    (measurableSet_nearSet regYYes regNYes δ).compl).symm

/-- ★★★ **The selected starts of the one arena are good for the chain.** The fraction of the
selected starts, by symplectic volume of the arena with `n + 1` tori, whose carrier is not good
for the chain goes to `0` as `n` grows. -/
theorem tendsto_towerVolume_not_chainGood (hL0 : 0 < L) (hL : L < 1 / 8) (hε0 : 0 < ε)
    (hε : ε < L) (hδ0 : 0 < δ) (hδ : δ ≤ 1) :
    Tendsto (fun n : ℕ =>
      towerVolume 7 n (selectedTower (bitProj (regYYes \ regNYes)) L n
          (chainGoodCarriers L ε δ)ᶜ)
        / towerVolume 7 n (selectedTower (bitProj (regYYes \ regNYes)) L n univ))
      atTop (𝓝 0) := by
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
    (tendsto_towerVolume_not_near_threeQubit hL0 (by linarith : L < 1 / 4) hδ0 hδ)
    (fun n => zero_le) fun n => ?_
  exact ENNReal.div_le_div_right (measure_mono (selectedTower_mono n
    (compl_subset_compl.2 (nearSet_subset_chainGoodCarriers hL0 hL hε0 hε)))) _

end ThreeQubit

end CSD.RecordLayer

end
