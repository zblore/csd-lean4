/-
Copyright (c) 2026 Zayn Blore. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zayn Blore
-/
module

public import CsdLean4.RecordLayer.FamilyDeviceLawCount
public import CsdLean4.RecordLayer.UnifiedTorusFamilyTwoGroups

/-!
# The family's two groups with the moving clocks read through the squares law

**Category:** 7-SigmaLayer (the record layer). BACKLOG #447, RS10, tasks 4 and 5, owed item
(f); obligation UO-18's rate-law comparison for an odd law on the family's two events and two
groups. No new assumption.

UD-364 passes the five-clock check for the squares law at one event on one lattice. Here the
moving group's ten clocks along the whole family, at both events, are read through the squares
law, and the two groups are compared as in UD-346.

* ★★ `torus_family_moving_law_count` — `torus_family_moving_count` (UD-345) with the pointer
  coupled through `halfSqLaw`;
* ★★★ `torus_moving_family_law_chart` — the moving group's chart of the first event;
* ★★★ `torus_moving_family_law_second_event` — its chart of the second event;
* ★★★ `torus_two_groups_family_law` — **the two groups compared, for `k ≥ 3`: every conclusion
  of `two_groups_charts_linear` with the bounds of the linear coupling.**

## Exact scope

* **The statements and proofs are those of UD-344 to UD-346** with the moving clocks' flow
  `coincFlow` replaced by `coincLawFlow` at `halfSqLaw` and the pointers started at `127/1000`
  of a turn; the counts come from `torus_family_device_law_count_long` (UD-439).
* **The resting group's clocks are the tick clocks of UD-343** and are not read through a law:
  they have no level reading for a law to act on.
* **One law other than the linear one.** Other odd laws are covered symbolically by UD-362 and
  not with values.
* **The limit along the family (UD-347) is not restated** for this law.
* Twenty runs, not one arena; what UD-346 supplies to the observers is supplied here.

References: `specs/future-work.md` (records to spacetime); `specs/BACKLOG.md` #447, #444;
`specs/unified-record-spacetime-plan.md` (UO-18, UO-31, UD-343, UD-344, UD-345, UD-346, UD-364,
UD-439); `RecordLayer/FamilyDeviceLawCount.lean` (`torus_family_device_law_count_long`);
`RecordLayer/UnifiedTorusMovingFamily.lean` (`torus_moving_family_chart`);
`RecordLayer/UnifiedTorusFamilySecondEvent.lean` (`torus_moving_family_second_event`);
`RecordLayer/UnifiedTorusFamilyTwoGroups.lean` (`torus_two_groups_family`);
`RecordLayer/ReceptionChartLinear.lean` (`two_groups_charts_linear`).
-/

@[expose] public section

noncomputable section

open CSD.CV CSD.LF4 Projectivization Matrix.UnitaryGroup MeasureTheory NormedSpace Set
open scoped Manifold ContDiff Matrix Matrix.Norms.L2Operator LinearAlgebra.Projectivization
open scoped Topology Kronecker RealInnerProductSpace

namespace CSD.RecordLayer

section Law

variable {L : ℕ} [NeZero L] {a b : ℕ}

set_option maxHeartbeats 1600000 in
/-- ★★ **One moving clock of the family, read through the squares law.** The run of
`torus_family_moving_count` (UD-345) with the last pointer coupled through `halfSqLaw`, started
at `127/1000` of a turn: the same count, with the same bound `Q · famMovB τ D W`. -/
theorem torus_family_moving_law_count {Q k τ D W : ℕ} (hk : 1 ≤ k) (hQ : 10 ^ 40 * k ^ 8 ≤ Q)
    (hL : L = 65536 * Q * k) (j : Fin 4) (e₁ : (Fin 3 → ZMod L) × (Fin 2 × Fin 2) ≃ Fin (a + 1))
    (e₂ : ((Fin 3 → ZMod L) × (Fin 2 × Fin 2)) × Fin 2 ≃ Fin (b + 1)) (cv : Fin 3 → ℤ)
    (hτ0 : 0 < τ) (hτ : τ ≤ 6144) (hcv : ∀ l, famRelV j l * τ = (cv l : ℝ))
    (hsn : ∀ l, 60000 * (|(cv l : ℝ)| / W + 152 * τ / 10 ^ 7) ≤ 32768)
    (i₀ : Fin 3) (hci : |(cv i₀ : ℝ)| ≤ 30000) (hD1 : 1 ≤ D) (hDW : D ≤ W) (hW : 1000 ≤ W)
    (hap : 32768 < 12000 * (|(cv i₀ : ℝ)| / D - 151 * τ / 10 ^ 7)) {t : ℝ}
    (ht1 : (τ : ℝ) * Q * k - (τ : ℝ) * Q * k / (W * k) ≤ t)
    (ht2 : t ≤ (τ : ℝ) * Q * k + (τ : ℝ) * Q * k / (W * k)) :
    ∃ N : ℕ, IsTickCount {x : EchoSigma (a * (b + 1) + b) | x.2 ∈ readyArc 2}
        {x : EchoSigma (a * (b + 1) + b) | x.2 ∈ displayArc}
        (fun s => coincLawFlow e₁ e₂
          (latticeDiracHam (L := L) (fun i : Fin 3 => pauli 0 ⊗ₖ pauli i)
            (pauli 2 ⊗ₖ (1 : Matrix (Fin 2) (Fin 2) ℂ)) 2 (famMu k))
          (deviceHamD (L := L) (fun i : Fin 3 => pauli 0 ⊗ₖ pauli i)
            (pauli 2 ⊗ₖ (1 : Matrix (Fin 2) (Fin 2) ℂ)) 2 (famMovMu k)
            (famMovMu k + 16 / (Q : ℝ))) 0
          (gateOp (Prod.fst : (Fin 3 → ZMod L) × (Fin 2 × Fin 2) → Fin 3 → ZMod L)
            (shiftedDeviceSiteD (S := Fin 2 × Fin 2) (famMovSite L Q k cv))
            (fun k' k'' => ¬ torusNear L (fun _ => Real.pi / (20000 * k)) k' k'')
            (levelSwap ((Fin 3 → ZMod L) × (Fin 2 × Fin 2))))
          contDiff_halfSqLaw
          trainF_periodic (scaledTrainF_periodic (16 / (10 * (Q : ℝ)))) contDiff_trainF
          (contDiff_scaledTrainF (16 / (10 * (Q : ℝ)))) s
          ((idxArenaEquiv (prodIdx e₁ e₂)
            (prodRay (Projectivization.mk ℂ _ (famPacket_ne_zero hk hQ hL j))
              (Projectivization.mk ℂ _ (famMovDevice_ne_zero hk hQ hL))), arrivalFibre),
            ((((127 / 1000 : ℝ) : CircleFibre)), (0 : AddCircle (1 : ℝ))))) t N
      ∧ |(N : ℝ) * (2 * Real.pi / (16 / (Q : ℝ))) - 4 / 5 * ((τ : ℝ) * Q * k)|
          ≤ Q * famMovB τ D W := by
  have hk1 : (1 : ℝ) ≤ k := by exact_mod_cast hk
  have hQr : (10 : ℝ) ^ 40 * (k : ℝ) ^ 8 ≤ Q := by exact_mod_cast hQ
  have hk8 : (1 : ℝ) ≤ (k : ℝ) ^ 8 := one_le_pow₀ hk1
  have hQ0 : (0 : ℝ) < Q := lt_of_lt_of_le (by positivity) hQr
  have hQ1 : 1 ≤ Q := by
    have : 1 ≤ 10 ^ 40 * k ^ 8 := Nat.one_le_iff_ne_zero.2 (by positivity)
    omega
  have hΔ0 : (0 : ℝ) < 16 / (Q : ℝ) := by positivity
  have hΔμ : 16 / (Q : ℝ) ≤ 1 / (10 ^ 12 * (k : ℝ) ^ 2) := by
    rw [div_le_div_iff₀ hQ0 (by positivity)]
    have : (k : ℝ) ^ 2 ≤ (k : ℝ) ^ 8 := pow_le_pow_right₀ hk1 (by norm_num)
    nlinarith
  have hΔ : 16 / (Q : ℝ) ≤ famMovMu k / (10 ^ 9 * k) := by
    have h1 : 1 / (10 ^ 12 * (k : ℝ) ^ 2) = 1 / (1000 * (k : ℝ)) / (10 ^ 9 * k) := by
      field_simp
      ring
    have h2 : 1 / (1000 * (k : ℝ)) / (10 ^ 9 * k) ≤ famMovMu k / (10 ^ 9 * k) :=
      div_le_div_of_nonneg_right (one_div_le_famMovMu hk) (by positivity)
    linarith
  obtain ⟨N, hN, hb⟩ := torus_family_device_law_count_long hk hQ hL j e₁ e₂ (famMovMu_pos hk)
    (one_div_le_famMovMu hk) (fastLo Q 0) (fun l => famMom_eq_angle hk hQ1 hL 0 l)
    (r := 4 / 5) le_rfl le_rfl (famMovRate_mem hk hΔ0 hΔ) (famRelV j) (fam_rel_le hk j) cv hτ0
    hτ hcv hsn i₀ hci hD1 hDW hW hap ht1 ht2
  refine ⟨N, hN, ?_⟩
  have e : movDevB (4 / 5) τ D W = famMovB τ D W := by
    unfold movDevB famMovB
    ring
  rw [e] at hb
  exact hb

set_option maxHeartbeats 3200000 in
/-- ★★★ **The moving group's chart of the first event along the family, its clocks read
through the squares law.** The statement of `torus_moving_family_chart` (UD-345) with every
moving clock's pointer coupled through `halfSqLaw` from the start `127/1000`: five readings
within `52 Q` of the five distances, and every point that fits them within `52 Q` has
`‖y‖ ≤ 936 Q` and `|T| ≤ 312 Q`. -/
theorem torus_moving_family_law_chart {L : ℕ} [NeZero L] {a b Q k : ℕ} (hk : 1 ≤ k)
    (hQ : 10 ^ 40 * k ^ 8 ≤ Q) (hL : L = 65536 * Q * k)
    (e₁ : (Fin 3 → ZMod L) × (Fin 2 × Fin 2) ≃ Fin (a + 1))
    (e₂ : ((Fin 3 → ZMod L) × (Fin 2 × Fin 2)) × Fin 2 ≃ Fin (b + 1)) (t : Fin 4 → ℝ)
    (ht1 : ∀ j, (3840 : ℕ) * (Q : ℝ) * k - (3840 : ℕ) * (Q : ℝ) * k / (32000 * k) ≤ t j)
    (ht2 : ∀ j, t j ≤ (3840 : ℕ) * (Q : ℝ) * k + (3840 : ℕ) * (Q : ℝ) * k / (32000 * k))
    {tE : ℝ}
    (htE1 : (5120 : ℕ) * (Q : ℝ) * k - (5120 : ℕ) * (Q : ℝ) * k / (32000 * k) ≤ tE)
    (htE2 : tE ≤ (5120 : ℕ) * (Q : ℝ) * k + (5120 : ℕ) * (Q : ℝ) * k / (32000 * k)) :
    ∃ (N : Fin 4 → ℕ) (NE : ℕ),
      (∀ j, IsTickCount {x : EchoSigma (a * (b + 1) + b) | x.2 ∈ readyArc 2}
        {x : EchoSigma (a * (b + 1) + b) | x.2 ∈ displayArc}
        (fun s => coincLawFlow e₁ e₂
          (latticeDiracHam (L := L) (fun i : Fin 3 => pauli 0 ⊗ₖ pauli i)
            (pauli 2 ⊗ₖ (1 : Matrix (Fin 2) (Fin 2) ℂ)) 2 (famMu k))
          (deviceHamD (L := L) (fun i : Fin 3 => pauli 0 ⊗ₖ pauli i)
            (pauli 2 ⊗ₖ (1 : Matrix (Fin 2) (Fin 2) ℂ)) 2 (famMovMu k)
            (famMovMu k + 16 / (Q : ℝ))) 0
          (gateOp (Prod.fst : (Fin 3 → ZMod L) × (Fin 2 × Fin 2) → Fin 3 → ZMod L)
            (shiftedDeviceSiteD (S := Fin 2 × Fin 2) (famMovSite L Q k (fun l => 1024 * recC j l)))
            (fun k' k'' => ¬ torusNear L (fun _ => Real.pi / (20000 * k)) k' k'')
            (levelSwap ((Fin 3 → ZMod L) × (Fin 2 × Fin 2))))
          contDiff_halfSqLaw
          trainF_periodic (scaledTrainF_periodic (16 / (10 * (Q : ℝ)))) contDiff_trainF
          (contDiff_scaledTrainF (16 / (10 * (Q : ℝ)))) s
          ((idxArenaEquiv (prodIdx e₁ e₂)
            (prodRay (Projectivization.mk ℂ _ (famPacket_ne_zero hk hQ hL j))
              (Projectivization.mk ℂ _ (famMovDevice_ne_zero hk hQ hL))), arrivalFibre),
            ((((127 / 1000 : ℝ) : CircleFibre)), (0 : AddCircle (1 : ℝ))))) (t j) (N j))
      ∧ IsTickCount {x : EchoSigma (a * (b + 1) + b) | x.2 ∈ readyArc 2}
        {x : EchoSigma (a * (b + 1) + b) | x.2 ∈ displayArc}
        (fun s => coincLawFlow e₁ e₂
          (latticeDiracHam (L := L) (fun i : Fin 3 => pauli 0 ⊗ₖ pauli i)
            (pauli 2 ⊗ₖ (1 : Matrix (Fin 2) (Fin 2) ℂ)) 2 (famMu k))
          (deviceHamD (L := L) (fun i : Fin 3 => pauli 0 ⊗ₖ pauli i)
            (pauli 2 ⊗ₖ (1 : Matrix (Fin 2) (Fin 2) ℂ)) 2 (famMovMu k)
            (famMovMu k + 16 / (Q : ℝ))) 0
          (gateOp (Prod.fst : (Fin 3 → ZMod L) × (Fin 2 × Fin 2) → Fin 3 → ZMod L)
            (shiftedDeviceSiteD (S := Fin 2 × Fin 2)
              (famMovSite L Q k (![8192, 0, 0] : Fin 3 → ℤ)))
            (fun k' k'' => ¬ torusNear L (fun _ => Real.pi / (20000 * k)) k' k'')
            (levelSwap ((Fin 3 → ZMod L) × (Fin 2 × Fin 2))))
          contDiff_halfSqLaw
          trainF_periodic (scaledTrainF_periodic (16 / (10 * (Q : ℝ)))) contDiff_trainF
          (contDiff_scaledTrainF (16 / (10 * (Q : ℝ)))) s
          ((idxArenaEquiv (prodIdx e₁ e₂)
            (prodRay (Projectivization.mk ℂ _ (famPacket_ne_zero hk hQ hL 0))
              (Projectivization.mk ℂ _ (famMovDevice_ne_zero hk hQ hL))), arrivalFibre),
            ((((127 / 1000 : ℝ) : CircleFibre)), (0 : AddCircle (1 : ℝ))))) tE NE
      ∧ FiveReadingsNear
          ![movReading ((Q : ℝ) * k) ((N 0 : ℝ) * (2 * Real.pi / (16 / (Q : ℝ)))) 6,
            movReading ((Q : ℝ) * k) ((N 1 : ℝ) * (2 * Real.pi / (16 / (Q : ℝ)))) (-9),
            movReading ((Q : ℝ) * k) ((N 2 : ℝ) * (2 * Real.pi / (16 / (Q : ℝ)))) (-9),
            movReading ((Q : ℝ) * k) ((N 3 : ℝ) * (2 * Real.pi / (16 / (Q : ℝ)))) 1,
            movReading ((Q : ℝ) * k) ((NE : ℝ) * (2 * Real.pi / (16 / (Q : ℝ)))) 8]
          (movDists ((Q : ℝ) * k)) 0 (52 * Q)
      ∧ ∀ T y, FitsFive (movPlaces ((Q : ℝ) * k))
          ![movReading ((Q : ℝ) * k) ((N 0 : ℝ) * (2 * Real.pi / (16 / (Q : ℝ)))) 6,
            movReading ((Q : ℝ) * k) ((N 1 : ℝ) * (2 * Real.pi / (16 / (Q : ℝ)))) (-9),
            movReading ((Q : ℝ) * k) ((N 2 : ℝ) * (2 * Real.pi / (16 / (Q : ℝ)))) (-9),
            movReading ((Q : ℝ) * k) ((N 3 : ℝ) * (2 * Real.pi / (16 / (Q : ℝ)))) 1,
            movReading ((Q : ℝ) * k) ((NE : ℝ) * (2 * Real.pi / (16 / (Q : ℝ)))) 8]
          (52 * Q) T y →
          ‖y‖ ≤ 936 * Q ∧ |T| ≤ 312 * Q := by
  have hk1 : (1 : ℝ) ≤ k := by exact_mod_cast hk
  have hQr : (10 : ℝ) ^ 40 * (k : ℝ) ^ 8 ≤ Q := by exact_mod_cast hQ
  have hk8 : (1 : ℝ) ≤ (k : ℝ) ^ 8 := one_le_pow₀ hk1
  have hQ0 : (0 : ℝ) < Q := lt_of_lt_of_le (by positivity) hQr
  have hQk : (0 : ℝ) < Q * k := by positivity
  have hrec : ∀ j l, famRelV j l * ((3840 : ℕ) : ℝ) = (((1024 * recC j l : ℤ)) : ℝ) := by
    intro j l
    fin_cases j <;> fin_cases l <;> norm_num [famRelV, recC, isoDir]
  have hcl : ∀ j l, |(((1024 * recC j l : ℤ)) : ℝ)| ≤ 15360 := fun j l => by
    have := abs_recC_le j l
    have h : |((recC j l : ℤ) : ℝ)| ≤ 15 := by exact_mod_cast this
    push_cast
    rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 1024)]
    linarith
  have hc5 : ∀ j, (5120 : ℝ) ≤ |(((1024 * recC j (recAx j) : ℤ)) : ℝ)| := fun j => by
    have := le_abs_recC_recAx j
    have h : (5 : ℝ) ≤ |((recC j (recAx j) : ℤ) : ℝ)| := by exact_mod_cast this
    push_cast
    rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 1024)]
    linarith
  have hcount := fun j => torus_family_moving_law_count (τ := 3840) (D := 1500) (W := 32000)
    hk hQ hL j e₁ e₂ (fun l => 1024 * recC j l) (by norm_num) (by norm_num) (hrec j)
    (fun l => by
      have := hcl j l
      push_cast at this ⊢
      linarith)
    (recAx j) ((hcl j _).trans (by norm_num)) (by norm_num) (by norm_num) (by norm_num)
    (by
      have := hc5 j
      push_cast at this ⊢
      linarith)
    (by have := ht1 j; push_cast at this ⊢; exact this)
    (by have := ht2 j; push_cast at this ⊢; exact this)
  choose N hN using hcount
  have hE8 : ∀ l, famRelV 0 l * ((5120 : ℕ) : ℝ)
      = (((![8192, 0, 0] : Fin 3 → ℤ) l : ℤ) : ℝ) := by
    intro l
    fin_cases l <;> norm_num [famRelV, isoDir]
  obtain ⟨NE, hNE, hNEb⟩ := torus_family_moving_law_count (τ := 5120) (D := 2800) (W := 32000)
    hk hQ hL 0 e₁ e₂ (![8192, 0, 0] : Fin 3 → ℤ) (by norm_num) (by norm_num) hE8
    (fun l => by fin_cases l <;> norm_num)
    0 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by have := htE1; push_cast at this ⊢; exact this)
    (by have := htE2; push_cast at this ⊢; exact this)
  have hr : ∀ (j : Fin 4) (c₀ : ℝ),
      |movReading ((Q : ℝ) * k) ((N j : ℝ) * (2 * Real.pi / (16 / (Q : ℝ)))) c₀
        - (16 / 5 * (((3840 : ℕ) : ℝ) * Q * k) - 3 / 4 * c₀ * (1024 * ((Q : ℝ) * k)))|
        ≤ 52 * Q := fun j c₀ =>
    family_mov_reading_le hQ0 c₀ (by
      have := famMovB_reception
      push_cast
      exact this) (hN j).2
  have hrE : |movReading ((Q : ℝ) * k) ((NE : ℝ) * (2 * Real.pi / (16 / (Q : ℝ)))) 8
      - (16 / 5 * (((5120 : ℕ) : ℝ) * Q * k) - 3 / 4 * 8 * (1024 * ((Q : ℝ) * k)))| ≤ 52 * Q :=
    family_mov_reading_le hQ0 8 (by
      have := famMovB_fifth
      push_cast
      exact this) hNEb
  have hnear : FiveReadingsNear
      ![movReading ((Q : ℝ) * k) ((N 0 : ℝ) * (2 * Real.pi / (16 / (Q : ℝ)))) 6,
        movReading ((Q : ℝ) * k) ((N 1 : ℝ) * (2 * Real.pi / (16 / (Q : ℝ)))) (-9),
        movReading ((Q : ℝ) * k) ((N 2 : ℝ) * (2 * Real.pi / (16 / (Q : ℝ)))) (-9),
        movReading ((Q : ℝ) * k) ((N 3 : ℝ) * (2 * Real.pi / (16 / (Q : ℝ)))) 1,
        movReading ((Q : ℝ) * k) ((NE : ℝ) * (2 * Real.pi / (16 / (Q : ℝ)))) 8]
      (movDists ((Q : ℝ) * k)) 0 (52 * Q) := by
    intro i
    fin_cases i
    · exact (show |movReading ((Q : ℝ) * k) ((N 0 : ℝ) * (2 * Real.pi / (16 / (Q : ℝ)))) 6
          - 0 - 1024 * ((Q : ℝ) * k) * (15 / 2)| ≤ 52 * Q by
        convert hr 0 6 using 2
        push_cast
        ring)
    · exact (show |movReading ((Q : ℝ) * k) ((N 1 : ℝ) * (2 * Real.pi / (16 / (Q : ℝ)))) (-9)
          - 0 - 1024 * ((Q : ℝ) * k) * (75 / 4)| ≤ 52 * Q by
        convert hr 1 (-9) using 2
        push_cast
        ring)
    · exact (show |movReading ((Q : ℝ) * k) ((N 2 : ℝ) * (2 * Real.pi / (16 / (Q : ℝ)))) (-9)
          - 0 - 1024 * ((Q : ℝ) * k) * (75 / 4)| ≤ 52 * Q by
        convert hr 2 (-9) using 2
        push_cast
        ring)
    · exact (show |movReading ((Q : ℝ) * k) ((N 3 : ℝ) * (2 * Real.pi / (16 / (Q : ℝ)))) 1
          - 0 - 1024 * ((Q : ℝ) * k) * (45 / 4)| ≤ 52 * Q by
        convert hr 3 1 using 2
        push_cast
        ring)
    · exact (show |movReading ((Q : ℝ) * k) ((NE : ℝ) * (2 * Real.pi / (16 / (Q : ℝ)))) 8
          - 0 - 1024 * ((Q : ℝ) * k) * 10| ≤ 52 * Q by
        convert hrE using 2
        push_cast
        ring)
  refine ⟨N, NE, fun j => (hN j).1, hNE, hnear, fun T y hf => ?_⟩
  have he : 52 * (Q : ℝ) ≤ 52 * ((Q : ℝ) * k) := by nlinarith
  have := moving_chart_linear hQk he hnear hf
  rw [sub_zero] at this
  exact ⟨this.1.trans (by linarith), this.2.trans (by linarith)⟩

set_option maxHeartbeats 3200000 in
/-- ★★★ **The moving group's chart of the second event along the family, its clocks read
through the squares law.** The statement of `torus_moving_family_second_event` (UD-344) with
every moving clock's pointer coupled through `halfSqLaw` from the start `127/1000`. -/
theorem torus_moving_family_law_second_event {Q k : ℕ} (hk : 1 ≤ k) (hQ : 10 ^ 40 * k ^ 8 ≤ Q)
    (hL : L = 65536 * Q * k)
    (e₁ : (Fin 3 → ZMod L) × (Fin 2 × Fin 2) ≃ Fin (a + 1))
    (e₂ : ((Fin 3 → ZMod L) × (Fin 2 × Fin 2)) × Fin 2 ≃ Fin (b + 1)) (t : Fin 4 → ℝ)
    (ht1 : ∀ j, (4800 : ℕ) * (Q : ℝ) * k - (4800 : ℕ) * (Q : ℝ) * k / (48000 * k) ≤ t j)
    (ht2 : ∀ j, t j ≤ (4800 : ℕ) * (Q : ℝ) * k + (4800 : ℕ) * (Q : ℝ) * k / (48000 * k))
    {tE : ℝ}
    (htE1 : (6080 : ℕ) * (Q : ℝ) * k - (6080 : ℕ) * (Q : ℝ) * k / (24000 * k) ≤ tE)
    (htE2 : tE ≤ (6080 : ℕ) * (Q : ℝ) * k + (6080 : ℕ) * (Q : ℝ) * k / (24000 * k)) :
    ∃ (N : Fin 4 → ℕ) (NE : ℕ),
      (∀ j, IsTickCount {x : EchoSigma (a * (b + 1) + b) | x.2 ∈ readyArc 2}
        {x : EchoSigma (a * (b + 1) + b) | x.2 ∈ displayArc}
        (fun s => coincLawFlow e₁ e₂
          (latticeDiracHam (L := L) (fun i : Fin 3 => pauli 0 ⊗ₖ pauli i)
            (pauli 2 ⊗ₖ (1 : Matrix (Fin 2) (Fin 2) ℂ)) 2 (famMu k))
          (deviceHamD (L := L) (fun i : Fin 3 => pauli 0 ⊗ₖ pauli i)
            (pauli 2 ⊗ₖ (1 : Matrix (Fin 2) (Fin 2) ℂ)) 2 (famMovMu k)
            (famMovMu k + 16 / (Q : ℝ))) 0
          (gateOp (fun p : (Fin 3 → ZMod L) × (Fin 2 × Fin 2) => p.1 + famLaterStart L Q k j)
            (shiftedDeviceSiteD (S := Fin 2 × Fin 2) (famMovSite L Q k (fun l => 1024 * recC j l)))
            (fun k' k'' => ¬ torusNear L (fun _ => Real.pi / (20000 * k)) k' k'')
            (levelSwap ((Fin 3 → ZMod L) × (Fin 2 × Fin 2))))
          contDiff_halfSqLaw
          trainF_periodic (scaledTrainF_periodic (16 / (10 * (Q : ℝ)))) contDiff_trainF
          (contDiff_scaledTrainF (16 / (10 * (Q : ℝ)))) s
          ((idxArenaEquiv (prodIdx e₁ e₂)
            (prodRay (Projectivization.mk ℂ _ (famPacket_ne_zero hk hQ hL j))
              (Projectivization.mk ℂ _ (famMovDevice_ne_zero hk hQ hL))), arrivalFibre),
            ((((127 / 1000 : ℝ) : CircleFibre)), (0 : AddCircle (1 : ℝ))))) (t j) (N j))
      ∧ IsTickCount {x : EchoSigma (a * (b + 1) + b) | x.2 ∈ readyArc 2}
        {x : EchoSigma (a * (b + 1) + b) | x.2 ∈ displayArc}
        (fun s => coincLawFlow e₁ e₂
          (latticeDiracHam (L := L) (fun i : Fin 3 => pauli 0 ⊗ₖ pauli i)
            (pauli 2 ⊗ₖ (1 : Matrix (Fin 2) (Fin 2) ℂ)) 2 (famMu k))
          (deviceHamD (L := L) (fun i : Fin 3 => pauli 0 ⊗ₖ pauli i)
            (pauli 2 ⊗ₖ (1 : Matrix (Fin 2) (Fin 2) ℂ)) 2 (famMovMu k)
            (famMovMu k + 16 / (Q : ℝ))) 0
          (gateOp (fun p : (Fin 3 → ZMod L) × (Fin 2 × Fin 2) => p.1 + famMovLaterStart L Q k)
            (shiftedDeviceSiteD (S := Fin 2 × Fin 2)
              (famMovSite L Q k (![8192, 0, 0] : Fin 3 → ℤ)))
            (fun k' k'' => ¬ torusNear L (fun _ => Real.pi / (20000 * k)) k' k'')
            (levelSwap ((Fin 3 → ZMod L) × (Fin 2 × Fin 2))))
          contDiff_halfSqLaw
          trainF_periodic (scaledTrainF_periodic (16 / (10 * (Q : ℝ)))) contDiff_trainF
          (contDiff_scaledTrainF (16 / (10 * (Q : ℝ)))) s
          ((idxArenaEquiv (prodIdx e₁ e₂)
            (prodRay (Projectivization.mk ℂ _ (famPacket_ne_zero hk hQ hL 0))
              (Projectivization.mk ℂ _ (famMovDevice_ne_zero hk hQ hL))), arrivalFibre),
            ((((127 / 1000 : ℝ) : CircleFibre)), (0 : AddCircle (1 : ℝ))))) tE NE
      ∧ FiveReadingsNear
          ![movReading ((Q : ℝ) * k) ((N 0 : ℝ) * (2 * Real.pi / (16 / (Q : ℝ)))) 6,
            movReading ((Q : ℝ) * k) ((N 1 : ℝ) * (2 * Real.pi / (16 / (Q : ℝ)))) (-9),
            movReading ((Q : ℝ) * k) ((N 2 : ℝ) * (2 * Real.pi / (16 / (Q : ℝ)))) (-9),
            movReading ((Q : ℝ) * k) ((N 3 : ℝ) * (2 * Real.pi / (16 / (Q : ℝ)))) 1,
            movReading ((Q : ℝ) * k) ((NE : ℝ) * (2 * Real.pi / (16 / (Q : ℝ)))) 8]
          (movDists ((Q : ℝ) * k)) (3072 * ((Q : ℝ) * k)) (52 * Q)
      ∧ ∀ T y, FitsFive (movPlaces ((Q : ℝ) * k))
          ![movReading ((Q : ℝ) * k) ((N 0 : ℝ) * (2 * Real.pi / (16 / (Q : ℝ)))) 6,
            movReading ((Q : ℝ) * k) ((N 1 : ℝ) * (2 * Real.pi / (16 / (Q : ℝ)))) (-9),
            movReading ((Q : ℝ) * k) ((N 2 : ℝ) * (2 * Real.pi / (16 / (Q : ℝ)))) (-9),
            movReading ((Q : ℝ) * k) ((N 3 : ℝ) * (2 * Real.pi / (16 / (Q : ℝ)))) 1,
            movReading ((Q : ℝ) * k) ((NE : ℝ) * (2 * Real.pi / (16 / (Q : ℝ)))) 8]
          (52 * Q) T y →
          ‖y‖ ≤ 936 * Q ∧ |T - 3072 * ((Q : ℝ) * k)| ≤ 312 * Q := by
  have hk1 : (1 : ℝ) ≤ k := by exact_mod_cast hk
  have hQr : (10 : ℝ) ^ 40 * (k : ℝ) ^ 8 ≤ Q := by exact_mod_cast hQ
  have hk8 : (1 : ℝ) ≤ (k : ℝ) ^ 8 := one_le_pow₀ hk1
  have hQ0 : (0 : ℝ) < Q := lt_of_lt_of_le (by positivity) hQr
  have hQk : (0 : ℝ) < Q * k := by positivity
  have hrec : ∀ j l, famRelV j l * ((4800 : ℕ) : ℝ) = (((1280 * recC j l : ℤ)) : ℝ) := by
    intro j l
    fin_cases j <;> fin_cases l <;> norm_num [famRelV, recC, isoDir]
  have hcl : ∀ j l, |(((1280 * recC j l : ℤ)) : ℝ)| ≤ 19200 := fun j l => by
    have := abs_recC_le j l
    have h : |((recC j l : ℤ) : ℝ)| ≤ 15 := by exact_mod_cast this
    push_cast
    rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 1280)]
    linarith
  have hc5 : ∀ j, (6400 : ℝ) ≤ |(((1280 * recC j (recAx j) : ℤ)) : ℝ)| := fun j => by
    have := le_abs_recC_recAx j
    have h : (5 : ℝ) ≤ |((recC j (recAx j) : ℤ) : ℝ)| := by exact_mod_cast this
    push_cast
    rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 1280)]
    linarith
  have hcount := fun j => torus_family_moving_law_count (τ := 4800) (D := 2000) (W := 48000)
    hk hQ hL j e₁ e₂ (fun l => 1280 * recC j l) (by norm_num) (by norm_num) (hrec j)
    (fun l => by
      have := hcl j l
      push_cast at this ⊢
      linarith)
    (recAx j) ((hcl j _).trans (by norm_num)) (by norm_num) (by norm_num) (by norm_num)
    (by
      have := hc5 j
      push_cast at this ⊢
      linarith)
    (by have := ht1 j; push_cast at this ⊢; exact this)
    (by have := ht2 j; push_cast at this ⊢; exact this)
  choose N hN using hcount
  have hE : ∀ l, famRelV 0 l * ((6080 : ℕ) : ℝ)
      = (((![9728, 0, 0] : Fin 3 → ℤ) l : ℤ) : ℝ) := by
    intro l
    fin_cases l <;> norm_num [famRelV, isoDir]
  obtain ⟨NE, hNE, hNEb⟩ := torus_family_moving_law_count (τ := 6080) (D := 3300) (W := 24000)
    hk hQ hL 0 e₁ e₂ (![9728, 0, 0] : Fin 3 → ℤ) (by norm_num) (by norm_num) hE
    (fun l => by fin_cases l <;> norm_num)
    0 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by have := htE1; push_cast at this ⊢; exact this)
    (by have := htE2; push_cast at this ⊢; exact this)
  have hr : ∀ (j : Fin 4) (c₀ : ℝ),
      |movReading ((Q : ℝ) * k) ((N j : ℝ) * (2 * Real.pi / (16 / (Q : ℝ)))) c₀
        - (16 / 5 * (((4800 : ℕ) : ℝ) * Q * k) - 3 / 4 * c₀ * (1024 * ((Q : ℝ) * k)))|
        ≤ 52 * Q := fun j c₀ =>
    family_mov_reading_le hQ0 c₀ (by
      have := famMovB_later_reception
      push_cast
      exact this) (hN j).2
  have hrE : |movReading ((Q : ℝ) * k) ((NE : ℝ) * (2 * Real.pi / (16 / (Q : ℝ)))) 8
      - (16 / 5 * (((6080 : ℕ) : ℝ) * Q * k) - 3 / 4 * 8 * (1024 * ((Q : ℝ) * k)))| ≤ 52 * Q :=
    family_mov_reading_le hQ0 8 (by
      have := famMovB_later_fifth
      push_cast
      exact this) hNEb
  have hnear : FiveReadingsNear
      ![movReading ((Q : ℝ) * k) ((N 0 : ℝ) * (2 * Real.pi / (16 / (Q : ℝ)))) 6,
        movReading ((Q : ℝ) * k) ((N 1 : ℝ) * (2 * Real.pi / (16 / (Q : ℝ)))) (-9),
        movReading ((Q : ℝ) * k) ((N 2 : ℝ) * (2 * Real.pi / (16 / (Q : ℝ)))) (-9),
        movReading ((Q : ℝ) * k) ((N 3 : ℝ) * (2 * Real.pi / (16 / (Q : ℝ)))) 1,
        movReading ((Q : ℝ) * k) ((NE : ℝ) * (2 * Real.pi / (16 / (Q : ℝ)))) 8]
      (movDists ((Q : ℝ) * k)) (3072 * ((Q : ℝ) * k)) (52 * Q) := by
    intro i
    fin_cases i
    · exact (show |movReading ((Q : ℝ) * k) ((N 0 : ℝ) * (2 * Real.pi / (16 / (Q : ℝ)))) 6
          - 3072 * ((Q : ℝ) * k) - 1024 * ((Q : ℝ) * k) * (15 / 2)| ≤ 52 * Q by
        convert hr 0 6 using 2
        push_cast
        ring)
    · exact (show |movReading ((Q : ℝ) * k) ((N 1 : ℝ) * (2 * Real.pi / (16 / (Q : ℝ)))) (-9)
          - 3072 * ((Q : ℝ) * k) - 1024 * ((Q : ℝ) * k) * (75 / 4)| ≤ 52 * Q by
        convert hr 1 (-9) using 2
        push_cast
        ring)
    · exact (show |movReading ((Q : ℝ) * k) ((N 2 : ℝ) * (2 * Real.pi / (16 / (Q : ℝ)))) (-9)
          - 3072 * ((Q : ℝ) * k) - 1024 * ((Q : ℝ) * k) * (75 / 4)| ≤ 52 * Q by
        convert hr 2 (-9) using 2
        push_cast
        ring)
    · exact (show |movReading ((Q : ℝ) * k) ((N 3 : ℝ) * (2 * Real.pi / (16 / (Q : ℝ)))) 1
          - 3072 * ((Q : ℝ) * k) - 1024 * ((Q : ℝ) * k) * (45 / 4)| ≤ 52 * Q by
        convert hr 3 1 using 2
        push_cast
        ring)
    · exact (show |movReading ((Q : ℝ) * k) ((NE : ℝ) * (2 * Real.pi / (16 / (Q : ℝ)))) 8
          - 3072 * ((Q : ℝ) * k) - 1024 * ((Q : ℝ) * k) * 10| ≤ 52 * Q by
        convert hrE using 2
        push_cast
        ring)
  refine ⟨N, NE, fun j => ?_, ?_, hnear, fun T y hf => ?_⟩
  · rw [gateOp_translate _ _ (show famMovSite L Q k (fun l => 1024 * recC j l)
        = famMovSite L Q k (fun l => 1280 * recC j l) + famLaterStart L Q k j by
      simp [famLaterStart])]
    exact (hN j).1
  · rw [gateOp_translate _ _ (show famMovSite L Q k (![8192, 0, 0] : Fin 3 → ℤ)
        = famMovSite L Q k (![9728, 0, 0] : Fin 3 → ℤ) + famMovLaterStart L Q k by
      simp [famMovLaterStart])]
    exact hNE
  · have he : 52 * (Q : ℝ) ≤ 52 * ((Q : ℝ) * k) := by nlinarith
    have := moving_chart_linear hQk he hnear hf
    exact ⟨this.1.trans (by linarith), this.2.trans (by linarith)⟩

set_option maxHeartbeats 3200000 in
/-- ★★★ **The two groups compared along the family, the moving group's clocks read through the
squares law.** The statement of `torus_two_groups_family` (UD-346) with the ten moving clocks'
pointers coupled through `halfSqLaw` from the start `127/1000`; the resting group's tick clocks
are unchanged. Every conclusion of `two_groups_charts_linear` holds with the same bounds: both
charts of both events, the boost between them within `34 e` and `53 e`, the Galilean image
later by at least `768 Q k − 15 e`, the velocity `3/5` read from the resting charts, and the
interval between the events the same in both groups within `504000 Q k e`, `e = 52 Q`. -/
theorem torus_two_groups_family_law {Q k : ℕ} (hk : 3 ≤ k) (hQ : 10 ^ 40 * k ^ 8 ≤ Q)
    (hL : L = 65536 * Q * k)
    (e₁ : (Fin 3 → ZMod L) × (Fin 2 × Fin 2) ≃ Fin (a + 1))
    (e₂ : ((Fin 3 → ZMod L) × (Fin 2 × Fin 2)) × Fin 2 ≃ Fin (b + 1))
    (t₁ t₂ s₁ s₂ : Fin 4 → ℝ) {tE₁ tE₂ sF₁ sF₂ : ℝ}
    (ht₁ : ∀ j, (3840 : ℕ) * (Q : ℝ) * k - (3840 : ℕ) * (Q : ℝ) * k / (32000 * k) ≤ t₁ j
      ∧ t₁ j ≤ (3840 : ℕ) * (Q : ℝ) * k + (3840 : ℕ) * (Q : ℝ) * k / (32000 * k))
    (htE₁ : (5120 : ℕ) * (Q : ℝ) * k - (5120 : ℕ) * (Q : ℝ) * k / (32000 * k) ≤ tE₁
      ∧ tE₁ ≤ (5120 : ℕ) * (Q : ℝ) * k + (5120 : ℕ) * (Q : ℝ) * k / (32000 * k))
    (ht₂ : ∀ j, (4800 : ℕ) * (Q : ℝ) * k - (4800 : ℕ) * (Q : ℝ) * k / (48000 * k) ≤ t₂ j
      ∧ t₂ j ≤ (4800 : ℕ) * (Q : ℝ) * k + (4800 : ℕ) * (Q : ℝ) * k / (48000 * k))
    (htE₂ : (6080 : ℕ) * (Q : ℝ) * k - (6080 : ℕ) * (Q : ℝ) * k / (24000 * k) ≤ tE₂
      ∧ tE₂ ≤ (6080 : ℕ) * (Q : ℝ) * k + (6080 : ℕ) * (Q : ℝ) * k / (24000 * k))
    (hs₁ : ∀ j, (6144 : ℕ) * (Q : ℝ) * k - (6144 : ℕ) * (Q : ℝ) * k / (46000 * k) ≤ s₁ j
      ∧ s₁ j ≤ (6144 : ℕ) * (Q : ℝ) * k + (6144 : ℕ) * (Q : ℝ) * k / (46000 * k))
    (hsF₁ : (5120 : ℕ) * (Q : ℝ) * k - (5120 : ℕ) * (Q : ℝ) * k / (46000 * k) ≤ sF₁
      ∧ sF₁ ≤ (5120 : ℕ) * (Q : ℝ) * k + (5120 : ℕ) * (Q : ℝ) * k / (46000 * k))
    (hs₂ : ∀ j, (6144 : ℕ) * (Q : ℝ) * k - (6144 : ℕ) * (Q : ℝ) * k / (46000 * k) ≤ s₂ j
      ∧ s₂ j ≤ (6144 : ℕ) * (Q : ℝ) * k + (6144 : ℕ) * (Q : ℝ) * k / (46000 * k))
    (hsF₂ : (5120 : ℕ) * (Q : ℝ) * k - (5120 : ℕ) * (Q : ℝ) * k / (46000 * k) ≤ sF₂
      ∧ sF₂ ≤ (5120 : ℕ) * (Q : ℝ) * k + (5120 : ℕ) * (Q : ℝ) * k / (46000 * k)) :
    ∃ (N₁ N₂ M₁ M₂ : Fin 4 → ℕ) (NE₁ NE₂ MF₁ MF₂ : ℕ),
      -- the moving group, first event
      (∀ j, IsTickCount {x : EchoSigma (a * (b + 1) + b) | x.2 ∈ readyArc 2}
        {x : EchoSigma (a * (b + 1) + b) | x.2 ∈ displayArc}
        (fun s => coincLawFlow e₁ e₂
          (latticeDiracHam (L := L) (fun i : Fin 3 => pauli 0 ⊗ₖ pauli i)
            (pauli 2 ⊗ₖ (1 : Matrix (Fin 2) (Fin 2) ℂ)) 2 (famMu k))
          (deviceHamD (L := L) (fun i : Fin 3 => pauli 0 ⊗ₖ pauli i)
            (pauli 2 ⊗ₖ (1 : Matrix (Fin 2) (Fin 2) ℂ)) 2 (famMovMu k)
            (famMovMu k + 16 / (Q : ℝ))) 0
          (gateOp (Prod.fst : (Fin 3 → ZMod L) × (Fin 2 × Fin 2) → Fin 3 → ZMod L)
            (shiftedDeviceSiteD (S := Fin 2 × Fin 2) (famMovSite L Q k (fun l => 1024 * recC j l)))
            (fun k' k'' => ¬ torusNear L (fun _ => Real.pi / (20000 * k)) k' k'')
            (levelSwap ((Fin 3 → ZMod L) × (Fin 2 × Fin 2))))
          contDiff_halfSqLaw
          trainF_periodic (scaledTrainF_periodic (16 / (10 * (Q : ℝ)))) contDiff_trainF
          (contDiff_scaledTrainF (16 / (10 * (Q : ℝ)))) s
          ((idxArenaEquiv (prodIdx e₁ e₂)
            (prodRay (Projectivization.mk ℂ _ (famPacket_ne_zero (by omega) hQ hL j))
              (Projectivization.mk ℂ _ (famMovDevice_ne_zero (by omega) hQ hL))), arrivalFibre),
            ((((127 / 1000 : ℝ) : CircleFibre)), (0 : AddCircle (1 : ℝ))))) (t₁ j) (N₁ j))
      ∧ IsTickCount {x : EchoSigma (a * (b + 1) + b) | x.2 ∈ readyArc 2}
        {x : EchoSigma (a * (b + 1) + b) | x.2 ∈ displayArc}
        (fun s => coincLawFlow e₁ e₂
          (latticeDiracHam (L := L) (fun i : Fin 3 => pauli 0 ⊗ₖ pauli i)
            (pauli 2 ⊗ₖ (1 : Matrix (Fin 2) (Fin 2) ℂ)) 2 (famMu k))
          (deviceHamD (L := L) (fun i : Fin 3 => pauli 0 ⊗ₖ pauli i)
            (pauli 2 ⊗ₖ (1 : Matrix (Fin 2) (Fin 2) ℂ)) 2 (famMovMu k)
            (famMovMu k + 16 / (Q : ℝ))) 0
          (gateOp (Prod.fst : (Fin 3 → ZMod L) × (Fin 2 × Fin 2) → Fin 3 → ZMod L)
            (shiftedDeviceSiteD (S := Fin 2 × Fin 2)
              (famMovSite L Q k (![8192, 0, 0] : Fin 3 → ℤ)))
            (fun k' k'' => ¬ torusNear L (fun _ => Real.pi / (20000 * k)) k' k'')
            (levelSwap ((Fin 3 → ZMod L) × (Fin 2 × Fin 2))))
          contDiff_halfSqLaw
          trainF_periodic (scaledTrainF_periodic (16 / (10 * (Q : ℝ)))) contDiff_trainF
          (contDiff_scaledTrainF (16 / (10 * (Q : ℝ)))) s
          ((idxArenaEquiv (prodIdx e₁ e₂)
            (prodRay (Projectivization.mk ℂ _ (famPacket_ne_zero (by omega) hQ hL 0))
              (Projectivization.mk ℂ _ (famMovDevice_ne_zero (by omega) hQ hL))), arrivalFibre),
            ((((127 / 1000 : ℝ) : CircleFibre)), (0 : AddCircle (1 : ℝ))))) tE₁ NE₁
      -- the moving group, second event
      ∧ (∀ j, IsTickCount {x : EchoSigma (a * (b + 1) + b) | x.2 ∈ readyArc 2}
        {x : EchoSigma (a * (b + 1) + b) | x.2 ∈ displayArc}
        (fun s => coincLawFlow e₁ e₂
          (latticeDiracHam (L := L) (fun i : Fin 3 => pauli 0 ⊗ₖ pauli i)
            (pauli 2 ⊗ₖ (1 : Matrix (Fin 2) (Fin 2) ℂ)) 2 (famMu k))
          (deviceHamD (L := L) (fun i : Fin 3 => pauli 0 ⊗ₖ pauli i)
            (pauli 2 ⊗ₖ (1 : Matrix (Fin 2) (Fin 2) ℂ)) 2 (famMovMu k)
            (famMovMu k + 16 / (Q : ℝ))) 0
          (gateOp (fun p : (Fin 3 → ZMod L) × (Fin 2 × Fin 2) => p.1 + famLaterStart L Q k j)
            (shiftedDeviceSiteD (S := Fin 2 × Fin 2) (famMovSite L Q k (fun l => 1024 * recC j l)))
            (fun k' k'' => ¬ torusNear L (fun _ => Real.pi / (20000 * k)) k' k'')
            (levelSwap ((Fin 3 → ZMod L) × (Fin 2 × Fin 2))))
          contDiff_halfSqLaw
          trainF_periodic (scaledTrainF_periodic (16 / (10 * (Q : ℝ)))) contDiff_trainF
          (contDiff_scaledTrainF (16 / (10 * (Q : ℝ)))) s
          ((idxArenaEquiv (prodIdx e₁ e₂)
            (prodRay (Projectivization.mk ℂ _ (famPacket_ne_zero (by omega) hQ hL j))
              (Projectivization.mk ℂ _ (famMovDevice_ne_zero (by omega) hQ hL))), arrivalFibre),
            ((((127 / 1000 : ℝ) : CircleFibre)), (0 : AddCircle (1 : ℝ))))) (t₂ j) (N₂ j))
      ∧ IsTickCount {x : EchoSigma (a * (b + 1) + b) | x.2 ∈ readyArc 2}
        {x : EchoSigma (a * (b + 1) + b) | x.2 ∈ displayArc}
        (fun s => coincLawFlow e₁ e₂
          (latticeDiracHam (L := L) (fun i : Fin 3 => pauli 0 ⊗ₖ pauli i)
            (pauli 2 ⊗ₖ (1 : Matrix (Fin 2) (Fin 2) ℂ)) 2 (famMu k))
          (deviceHamD (L := L) (fun i : Fin 3 => pauli 0 ⊗ₖ pauli i)
            (pauli 2 ⊗ₖ (1 : Matrix (Fin 2) (Fin 2) ℂ)) 2 (famMovMu k)
            (famMovMu k + 16 / (Q : ℝ))) 0
          (gateOp (fun p : (Fin 3 → ZMod L) × (Fin 2 × Fin 2) => p.1 + famMovLaterStart L Q k)
            (shiftedDeviceSiteD (S := Fin 2 × Fin 2)
              (famMovSite L Q k (![8192, 0, 0] : Fin 3 → ℤ)))
            (fun k' k'' => ¬ torusNear L (fun _ => Real.pi / (20000 * k)) k' k'')
            (levelSwap ((Fin 3 → ZMod L) × (Fin 2 × Fin 2))))
          contDiff_halfSqLaw
          trainF_periodic (scaledTrainF_periodic (16 / (10 * (Q : ℝ)))) contDiff_trainF
          (contDiff_scaledTrainF (16 / (10 * (Q : ℝ)))) s
          ((idxArenaEquiv (prodIdx e₁ e₂)
            (prodRay (Projectivization.mk ℂ _ (famPacket_ne_zero (by omega) hQ hL 0))
              (Projectivization.mk ℂ _ (famMovDevice_ne_zero (by omega) hQ hL))), arrivalFibre),
            ((((127 / 1000 : ℝ) : CircleFibre)), (0 : AddCircle (1 : ℝ))))) tE₂ NE₂
      -- the resting group, first event
      ∧ (∀ j, IsTickCount {x : EchoSigma (a * (1 + 1) + 1) | x.2 ∈ readyArc 2}
          {x : EchoSigma (a * (1 + 1) + 1) | x.2 ∈ displayArc}
          (fun s => coincFlow e₁ (Equiv.refl (Fin 2))
            (latticeDiracHam (L := L) (fun i : Fin 3 => pauli 0 ⊗ₖ pauli i)
              (pauli 2 ⊗ₖ (1 : Matrix (Fin 2) (Fin 2) ℂ)) 2 (famMu k))
            (tickClockH (50 / (Q : ℝ))) 0
            (gateOp (Prod.fst : (Fin 3 → ZMod L) × (Fin 2 × Fin 2) → Fin 3 → ZMod L)
              (fun _ : Fin 2 => famSite L Q k (fun l => 8192 * isoDir j l))
              (fun k' k'' => ¬ torusNear L (fun _ => Real.pi / (20000 * k)) k' k'') tickClockY)
            trainF_periodic (scaledTrainF_periodic (50 / (8 * (Q : ℝ)))) contDiff_trainF
            (contDiff_scaledTrainF (50 / (8 * (Q : ℝ)))) s
            ((idxArenaEquiv (prodIdx e₁ (Equiv.refl (Fin 2)))
              (prodRay (Projectivization.mk ℂ _ (famPacket_ne_zero (by omega) hQ hL j))
                (Projectivization.mk ℂ tickClockVec tickClockVec_ne_zero)), arrivalFibre),
              ((((1 / 12 : ℝ) : CircleFibre)), (0 : AddCircle (1 : ℝ)))))
          (s₁ j) (M₁ j))
      ∧ IsTickCount {x : EchoSigma (a * (1 + 1) + 1) | x.2 ∈ readyArc 2}
          {x : EchoSigma (a * (1 + 1) + 1) | x.2 ∈ displayArc}
          (fun s => coincFlow e₁ (Equiv.refl (Fin 2))
            (latticeDiracHam (L := L) (fun i : Fin 3 => pauli 0 ⊗ₖ pauli i)
              (pauli 2 ⊗ₖ (1 : Matrix (Fin 2) (Fin 2) ℂ)) 2 (famMu k))
            (tickClockH (50 / (Q : ℝ))) 0
            (gateOp (Prod.fst : (Fin 3 → ZMod L) × (Fin 2 × Fin 2) → Fin 3 → ZMod L)
              (fun _ : Fin 2 => famSite L Q k (![20480, 0, 0] : Fin 3 → ℕ))
              (fun k' k'' => ¬ torusNear L (fun _ => Real.pi / (20000 * k)) k' k'') tickClockY)
            trainF_periodic (scaledTrainF_periodic (50 / (8 * (Q : ℝ)))) contDiff_trainF
            (contDiff_scaledTrainF (50 / (8 * (Q : ℝ)))) s
            ((idxArenaEquiv (prodIdx e₁ (Equiv.refl (Fin 2)))
              (prodRay (Projectivization.mk ℂ _ (famPacket_ne_zero (by omega) hQ hL 0))
                (Projectivization.mk ℂ tickClockVec tickClockVec_ne_zero)), arrivalFibre),
              ((((1 / 12 : ℝ) : CircleFibre)), (0 : AddCircle (1 : ℝ)))))
          sF₁ MF₁
      -- the resting group, second event
      ∧ (∀ j, IsTickCount {x : EchoSigma (a * (1 + 1) + 1) | x.2 ∈ readyArc 2}
          {x : EchoSigma (a * (1 + 1) + 1) | x.2 ∈ displayArc}
          (fun s => coincFlow e₁ (Equiv.refl (Fin 2))
            (latticeDiracHam (L := L) (fun i : Fin 3 => pauli 0 ⊗ₖ pauli i)
              (pauli 2 ⊗ₖ (1 : Matrix (Fin 2) (Fin 2) ℂ)) 2 (famMu k))
            (tickClockH (50 / (Q : ℝ))) 0
            (gateOp (fun p : (Fin 3 → ZMod L) × (Fin 2 × Fin 2) => p.1 + famLaterStart L Q k j)
              (fun _ : Fin 2 => famRestLaterSite L Q k j)
              (fun k' k'' => ¬ torusNear L (fun _ => Real.pi / (20000 * k)) k' k'') tickClockY)
            trainF_periodic (scaledTrainF_periodic (50 / (8 * (Q : ℝ)))) contDiff_trainF
            (contDiff_scaledTrainF (50 / (8 * (Q : ℝ)))) s
            ((idxArenaEquiv (prodIdx e₁ (Equiv.refl (Fin 2)))
              (prodRay (Projectivization.mk ℂ _ (famPacket_ne_zero (by omega) hQ hL j))
                (Projectivization.mk ℂ tickClockVec tickClockVec_ne_zero)), arrivalFibre),
              ((((1 / 12 : ℝ) : CircleFibre)), (0 : AddCircle (1 : ℝ)))))
          (s₂ j) (M₂ j))
      ∧ IsTickCount {x : EchoSigma (a * (1 + 1) + 1) | x.2 ∈ readyArc 2}
          {x : EchoSigma (a * (1 + 1) + 1) | x.2 ∈ displayArc}
          (fun s => coincFlow e₁ (Equiv.refl (Fin 2))
            (latticeDiracHam (L := L) (fun i : Fin 3 => pauli 0 ⊗ₖ pauli i)
              (pauli 2 ⊗ₖ (1 : Matrix (Fin 2) (Fin 2) ℂ)) 2 (famMu k))
            (tickClockH (50 / (Q : ℝ))) 0
            (gateOp (fun p : (Fin 3 → ZMod L) × (Fin 2 × Fin 2) => p.1 + famLaterStart L Q k 0)
              (fun _ : Fin 2 => famMeetLaterSite L Q k)
              (fun k' k'' => ¬ torusNear L (fun _ => Real.pi / (20000 * k)) k' k'') tickClockY)
            trainF_periodic (scaledTrainF_periodic (50 / (8 * (Q : ℝ)))) contDiff_trainF
            (contDiff_scaledTrainF (50 / (8 * (Q : ℝ)))) s
            ((idxArenaEquiv (prodIdx e₁ (Equiv.refl (Fin 2)))
              (prodRay (Projectivization.mk ℂ _ (famPacket_ne_zero (by omega) hQ hL 0))
                (Projectivization.mk ℂ tickClockVec tickClockVec_ne_zero)), arrivalFibre),
              ((((1 / 12 : ℝ) : CircleFibre)), (0 : AddCircle (1 : ℝ)))))
          sF₂ MF₂
      -- the comparison, in the unit `Q k`, with `e = 52 Q`
      ∧ ((∀ T y, FitsFive (movPlaces ((Q : ℝ) * k)) (famMovReadings Q k N₁ NE₁) (52 * Q) T y →
            ‖y‖ ≤ 18 * (52 * Q) ∧ |T| ≤ 6 * (52 * Q))
        ∧ (∀ T y, FitsFive (movPlaces ((Q : ℝ) * k)) (famMovReadings Q k N₂ NE₂) (52 * Q) T y →
            ‖y‖ ≤ 18 * (52 * Q) ∧ |T - 3072 * ((Q : ℝ) * k)| ≤ 6 * (52 * Q))
        ∧ (∀ T y, FitsFive (restPlacesFirst ((Q : ℝ) * k)) (famRestReadings Q M₁ MF₁) (52 * Q)
              T y → ‖y‖ ≤ 22 * (52 * Q) ∧ |T| ≤ 9 * (52 * Q))
        ∧ (∀ T z, FitsFive (restPlacesSecond ((Q : ℝ) * k)) (famRestReadings Q M₂ MF₂) (52 * Q)
              T z → ‖z‖ ≤ 22 * (52 * Q) ∧ |T - 3840 * ((Q : ℝ) * k)| ≤ 9 * (52 * Q))
        ∧ (∀ T y T' y', FitsFive (restPlacesFirst ((Q : ℝ) * k)) (famRestReadings Q M₁ MF₁)
              (52 * Q) T y →
            FitsFive (movPlaces ((Q : ℝ) * k)) (famMovReadings Q k N₁ NE₁) (52 * Q) T' y' →
            |(boostD fiveDir (3 / 5) (T, y)).1 - T'| ≤ 34 * (52 * Q)
              ∧ ‖(boostD fiveDir (3 / 5) (T, y)).2 - y'‖ ≤ 53 * (52 * Q))
        ∧ (∀ T z T' y', FitsFive (restPlacesSecond ((Q : ℝ) * k)) (famRestReadings Q M₂ MF₂)
              (52 * Q) T z →
            FitsFive (movPlaces ((Q : ℝ) * k)) (famMovReadings Q k N₂ NE₂) (52 * Q) T' y' →
            |(boostD fiveDir (3 / 5) (T, fivePlace ((Q : ℝ) * k) (9 / 4) 0 0 + z)).1 - T'|
                ≤ 34 * (52 * Q)
              ∧ ‖(boostD fiveDir (3 / 5) (T, fivePlace ((Q : ℝ) * k) (9 / 4) 0 0 + z)).2 - y'‖
                ≤ 53 * (52 * Q)
              ∧ T' + (768 * ((Q : ℝ) * k) - 15 * (52 * Q))
                ≤ (galileoD fiveDir (3 / 5) (T, fivePlace ((Q : ℝ) * k) (9 / 4) 0 0 + z)).1)
        ∧ (∀ T₁ y₁ T₂ z₂, FitsFive (restPlacesFirst ((Q : ℝ) * k)) (famRestReadings Q M₁ MF₁)
              (52 * Q) T₁ y₁ →
            FitsFive (restPlacesSecond ((Q : ℝ) * k)) (famRestReadings Q M₂ MF₂) (52 * Q) T₂ z₂ →
            ‖(T₂ - T₁)⁻¹ • (fivePlace ((Q : ℝ) * k) (9 / 4) 0 0 + z₂ - y₁)
                - (3 / 5 : ℝ) • fiveDir‖ ≤ 52 * Q / (62 * ((Q : ℝ) * k)))
        ∧ ∀ T₁ y₁ T₂ z₂ T₁' y₁' T₂' y₂',
            FitsFive (restPlacesFirst ((Q : ℝ) * k)) (famRestReadings Q M₁ MF₁) (52 * Q) T₁ y₁ →
            FitsFive (restPlacesSecond ((Q : ℝ) * k)) (famRestReadings Q M₂ MF₂) (52 * Q)
              T₂ z₂ →
            FitsFive (movPlaces ((Q : ℝ) * k)) (famMovReadings Q k N₁ NE₁) (52 * Q) T₁' y₁' →
            FitsFive (movPlaces ((Q : ℝ) * k)) (famMovReadings Q k N₂ NE₂) (52 * Q) T₂' y₂' →
            |((T₂ - T₁) ^ 2 - ‖fivePlace ((Q : ℝ) * k) (9 / 4) 0 0 + z₂ - y₁‖ ^ 2)
              - ((T₂' - T₁') ^ 2 - ‖y₂' - y₁'‖ ^ 2)| ≤ 504000 * ((Q : ℝ) * k) * (52 * Q)) := by
  have hk1 : 1 ≤ k := by omega
  have hk3 : (3 : ℝ) ≤ k := by exact_mod_cast hk
  have hQr : (10 : ℝ) ^ 40 * (k : ℝ) ^ 8 ≤ Q := by exact_mod_cast hQ
  have hQ0 : (0 : ℝ) < Q := lt_of_lt_of_le (by positivity) hQr
  have hQk : (0 : ℝ) < Q * k := by positivity
  obtain ⟨N₁, NE₁, hN₁, hNE₁, hm₁, -⟩ := torus_moving_family_law_chart (a := a) (b := b) hk1 hQ hL
    e₁ e₂ t₁ (fun j => (ht₁ j).1) (fun j => (ht₁ j).2) htE₁.1 htE₁.2
  obtain ⟨N₂, NE₂, hN₂, hNE₂, hm₂, -⟩ := torus_moving_family_law_second_event (a := a) (b := b) hk1
    hQ hL e₁ e₂ t₂ (fun j => (ht₂ j).1) (fun j => (ht₂ j).2) htE₂.1 htE₂.2
  obtain ⟨M₁, MF₁, hM₁, hMF₁, hr₁, -⟩ := torus_rest_family_chart (a := a) hk1 hQ hL e₁ s₁
    (fun j => (hs₁ j).1) (fun j => (hs₁ j).2) hsF₁.1 hsF₁.2
  obtain ⟨M₂, MF₂, hM₂, hMF₂, hr₂, -⟩ := torus_rest_family_second_event (a := a) hk1 hQ hL e₁
    s₂ (fun j => (hs₂ j).1) (fun j => (hs₂ j).2) hsF₂.1 hsF₂.2
  have he : 52 * (Q : ℝ) ≤ 24 * ((Q : ℝ) * k) := by nlinarith
  have w₁ : FiveReadingsNear (famRestReadings Q M₁ MF₁) (restDistsFirst ((Q : ℝ) * k)) 0
      (52 * Q) := fun i => (hr₁ i).trans (by linarith)
  have w₂ : FiveReadingsNear (famRestReadings Q M₂ MF₂) (restDistsSecond ((Q : ℝ) * k))
      (3840 * ((Q : ℝ) * k)) (52 * Q) := fun i => (hr₂ i).trans (by linarith)
  have hm₁' : FiveReadingsNear (famMovReadings Q k N₁ NE₁) (movDists ((Q : ℝ) * k)) 0 (52 * Q) :=
    hm₁
  have hm₂' : FiveReadingsNear (famMovReadings Q k N₂ NE₂) (movDists ((Q : ℝ) * k))
      (3072 * ((Q : ℝ) * k)) (52 * Q) := hm₂
  exact ⟨N₁, N₂, M₁, M₂, NE₁, NE₂, MF₁, MF₂, hN₁, hNE₁, hN₂, hNE₂, hM₁, hMF₁, hM₂, hMF₂,
    two_groups_charts_linear hQk he hm₁' hm₂' w₁ w₂⟩

end Law

end CSD.RecordLayer

end
