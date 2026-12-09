/-
Copyright (c) 2026 Zayn Blore. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zayn Blore
-/
module

public import CsdLean4.RecordLayer.UnifiedTorusMovingFamily

/-!
# Both groups chart the second event along the family

**Category:** 7-SigmaLayer (the record layer). BACKLOG #444, thirty-fourth brick: the third
part of the dynamical half of obligation UO-31. No new assumption: the arena, the clocks and the
coupling are those of UD-321 and UD-329, with the family of UD-343 and UD-344.

The second event of UD-337 is where five messengers prepared away from the origin cross, at the
resting time `3840 Q` (as a length) and the place `1024 Q · (9/4, 0, 0)`. Along the family every
length grows by `k`: the messengers are prepared at `famLaterStart`, `k` times UD-337's starts;
the moving clocks stand where they stood for the first event; the resting clocks stand beyond
the messengers' starts as for the first event. Since the gate depends only on the difference
of the sites (`gateOp_translate`, `gateOp_translate_sites`), each run is a run of the family
with the messenger at the origin.

* `famLaterStart`, `famMovLaterStart`, `famRestLaterSite`, `famMeetLaterSite`;
* `famMovB_later_reception`, `famMovB_later_fifth` — the moving counts' bounds for this event;
* ★★★ `torus_moving_family_second_event` — **the moving group's chart of the second event along
  the family: readings within `52 Q` of `3072 Q k` plus the distances, and every point that fits
  them within `936 Q` of the boost `(3072 Q k, 0)` of the event in place and `312 Q` in time**;
* ★★★ `torus_rest_family_second_event` — **the resting group's: readings within `24 Q` of
  `3840 Q k` plus the distances, and every point that fits them within `528 Q` of the event in
  place and `216 Q` in time.**

## Exact scope

* **Both groups, both events, along one family**: with UD-343 and UD-344 all four charts of
  the two events now come from counts along the family with errors fixed while the distances
  grow as `k`. The two groups are not compared here.
* **The event is where prepared packets cross**; its place and time are those of the
  preparation. The places of all clocks, the velocity `3/5` and the moving group's offsets
  are supplied (the places are the fabric's, the author's decision under UO-28).
* **Twenty flows, not one arena**; `Q ≥ 10⁴⁰ k⁸`; flow times (UA-7). UO-31 is not met.

References: `specs/future-work.md` (records to spacetime); `specs/BACKLOG.md` #444;
`specs/unified-record-spacetime-plan.md` (UO-31, UD-337, UD-339, UD-343, UD-344);
`RecordLayer/UnifiedTorusTwoEvents.lean` (`torus_second_event_chart`, `gateOp_translate`);
`RecordLayer/UnifiedTorusRestCharts.lean` (`torus_rest_second_event_chart`,
`gateOp_translate_sites`); `RecordLayer/UnifiedTorusMovingFamily.lean`
(`torus_family_moving_count`); `RecordLayer/UnifiedTorusRestFamily.lean`
(`torus_family_count`); `RecordLayer/ReceptionChartLinear.lean` (`moving_chart_linear`,
`rest_chart_linear_second`).
-/

@[expose] public section

noncomputable section

open CSD.CV CSD.LF4 Projectivization Matrix.UnitaryGroup MeasureTheory NormedSpace Set
open scoped Manifold ContDiff Matrix Matrix.Norms.L2Operator LinearAlgebra.Projectivization
open scoped Topology Kronecker RealInnerProductSpace

namespace CSD.RecordLayer

/-- The moving counts' bound for the four clocks of the second event. -/
theorem famMovB_later_reception : famMovB 4800 2000 48000 ≤ 13 := by
  have hπ := Real.pi_lt_d2
  unfold famMovB
  norm_num
  linarith

/-- The moving counts' bound for the fifth clock of the second event. -/
theorem famMovB_later_fifth : famMovB 6080 3300 24000 ≤ 13 := by
  have hπ := Real.pi_lt_d2
  unfold famMovB
  norm_num
  linarith

section Runs

variable {L : ℕ} [NeZero L] {a b : ℕ}

/-- Where the messenger `j` of the second event is prepared along the family:
`Q k · (1024 − 1280) recC j`, so that relative to it the moving clock `j` starts at
`1280 Q k · recC j`. -/
def famLaterStart (L Q k : ℕ) (j : Fin 4) : Fin 3 → ZMod L :=
  famMovSite L Q k (fun l => 1024 * recC j l) - famMovSite L Q k (fun l => 1280 * recC j l)

/-- Where the fifth messenger of the moving group's second event is prepared. -/
def famMovLaterStart (L Q k : ℕ) : Fin 3 → ZMod L :=
  famMovSite L Q k (![8192, 0, 0] : Fin 3 → ℤ) - famMovSite L Q k (![9728, 0, 0] : Fin 3 → ℤ)

/-- Where the resting clock `j` of the second event stands: `8192 Q k n̂_j` beyond its
messenger's start. -/
def famRestLaterSite (L Q k : ℕ) (j : Fin 4) : Fin 3 → ZMod L :=
  famSite L Q k (fun l => 8192 * isoDir j l) + famLaterStart L Q k j

/-- Where the fifth resting clock of the second event stands. -/
def famMeetLaterSite (L Q k : ℕ) : Fin 3 → ZMod L :=
  famSite L Q k (![20480, 0, 0] : Fin 3 → ℕ) + famLaterStart L Q k 0

set_option maxHeartbeats 3200000 in
/-- ★★★ **The moving group's chart of the second event along the family.** For `k ≥ 1`,
`Q ≥ 10⁴⁰ k⁸`, `L = 65536 Q k`: the five moving clocks of `torus_moving_family_chart` at their
places, with the family's messengers prepared at `famLaterStart` and `famMovLaterStart` so that
they cross at the second event. At reading times within `1/(48000 k)` of `4800 Q k` and
`1/(24000 k)` of `6080 Q k` there are tick counts `N j`, `NE`, each of its own flow, whose
corrected readings are within `52 Q` of `3072 Q k` plus the distances of UD-334's places, `k`
times as large; and every point `(T, y)` that fits them within `52 Q` has `‖y‖ ≤ 936 Q` and
`|T − 3072 Q k| ≤ 312 Q`. -/
theorem torus_moving_family_second_event {Q k : ℕ} (hk : 1 ≤ k) (hQ : 10 ^ 40 * k ^ 8 ≤ Q)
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
        (fun s => coincFlow e₁ e₂
          (latticeDiracHam (L := L) (fun i : Fin 3 => pauli 0 ⊗ₖ pauli i)
            (pauli 2 ⊗ₖ (1 : Matrix (Fin 2) (Fin 2) ℂ)) 2 (famMu k))
          (deviceHamD (L := L) (fun i : Fin 3 => pauli 0 ⊗ₖ pauli i)
            (pauli 2 ⊗ₖ (1 : Matrix (Fin 2) (Fin 2) ℂ)) 2 (famMovMu k)
            (famMovMu k + 16 / (Q : ℝ))) 0
          (gateOp (fun p : (Fin 3 → ZMod L) × (Fin 2 × Fin 2) => p.1 + famLaterStart L Q k j)
            (shiftedDeviceSiteD (S := Fin 2 × Fin 2) (famMovSite L Q k (fun l => 1024 * recC j l)))
            (fun k' k'' => ¬ torusNear L (fun _ => Real.pi / (20000 * k)) k' k'')
            (levelSwap ((Fin 3 → ZMod L) × (Fin 2 × Fin 2))))
          trainF_periodic (scaledTrainF_periodic (16 / (10 * (Q : ℝ)))) contDiff_trainF
          (contDiff_scaledTrainF (16 / (10 * (Q : ℝ)))) s
          ((idxArenaEquiv (prodIdx e₁ e₂)
            (prodRay (Projectivization.mk ℂ _ (famPacket_ne_zero hk hQ hL j))
              (Projectivization.mk ℂ _ (famMovDevice_ne_zero hk hQ hL))), arrivalFibre),
            ((((1 / 12 : ℝ) : CircleFibre)), (0 : AddCircle (1 : ℝ))))) (t j) (N j))
      ∧ IsTickCount {x : EchoSigma (a * (b + 1) + b) | x.2 ∈ readyArc 2}
        {x : EchoSigma (a * (b + 1) + b) | x.2 ∈ displayArc}
        (fun s => coincFlow e₁ e₂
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
          trainF_periodic (scaledTrainF_periodic (16 / (10 * (Q : ℝ)))) contDiff_trainF
          (contDiff_scaledTrainF (16 / (10 * (Q : ℝ)))) s
          ((idxArenaEquiv (prodIdx e₁ e₂)
            (prodRay (Projectivization.mk ℂ _ (famPacket_ne_zero hk hQ hL 0))
              (Projectivization.mk ℂ _ (famMovDevice_ne_zero hk hQ hL))), arrivalFibre),
            ((((1 / 12 : ℝ) : CircleFibre)), (0 : AddCircle (1 : ℝ))))) tE NE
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
  have hcount := fun j => torus_family_moving_count (τ := 4800) (D := 2000) (W := 48000)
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
  obtain ⟨NE, hNE, hNEb⟩ := torus_family_moving_count (τ := 6080) (D := 3300) (W := 24000)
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
/-- ★★★ **The resting group's chart of the second event along the family.** For `k ≥ 1`,
`Q ≥ 10⁴⁰ k⁸`, `L = 65536 Q k`: the family's messengers prepared at `famLaterStart`, and five
resting clocks beyond their starts, four at `famRestLaterSite` and one at `famMeetLaterSite`. At
reading times within `1/(46000 k)` of `6144 Q k` and `5120 Q k` there are tick counts `M j`,
`MF`, each of its own flow, whose readings are within `24 Q` of `3840 Q k` plus the distances
from the event, `k` times UD-339's; and every `(T, z)`, `z` the place relative to the event, that
fits them within `24 Q` has `‖z‖ ≤ 528 Q` and `|T − 3840 Q k| ≤ 216 Q`. -/
theorem torus_rest_family_second_event {Q k : ℕ} (hk : 1 ≤ k) (hQ : 10 ^ 40 * k ^ 8 ≤ Q)
    (hL : L = 65536 * Q * k)
    (e₁ : (Fin 3 → ZMod L) × (Fin 2 × Fin 2) ≃ Fin (a + 1)) (t : Fin 4 → ℝ)
    (ht1 : ∀ j, (6144 : ℕ) * (Q : ℝ) * k - (6144 : ℕ) * (Q : ℝ) * k / (46000 * k) ≤ t j)
    (ht2 : ∀ j, t j ≤ (6144 : ℕ) * (Q : ℝ) * k + (6144 : ℕ) * (Q : ℝ) * k / (46000 * k))
    {tF : ℝ}
    (htF1 : (5120 : ℕ) * (Q : ℝ) * k - (5120 : ℕ) * (Q : ℝ) * k / (46000 * k) ≤ tF)
    (htF2 : tF ≤ (5120 : ℕ) * (Q : ℝ) * k + (5120 : ℕ) * (Q : ℝ) * k / (46000 * k)) :
    ∃ (M : Fin 4 → ℕ) (MF : ℕ),
      (∀ j, IsTickCount {x : EchoSigma (a * (1 + 1) + 1) | x.2 ∈ readyArc 2}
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
              (prodRay (Projectivization.mk ℂ _ (famPacket_ne_zero hk hQ hL j))
                (Projectivization.mk ℂ tickClockVec tickClockVec_ne_zero)), arrivalFibre),
              ((((1 / 12 : ℝ) : CircleFibre)), (0 : AddCircle (1 : ℝ)))))
          (t j) (M j))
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
              (prodRay (Projectivization.mk ℂ _ (famPacket_ne_zero hk hQ hL 0))
                (Projectivization.mk ℂ tickClockVec tickClockVec_ne_zero)), arrivalFibre),
              ((((1 / 12 : ℝ) : CircleFibre)), (0 : AddCircle (1 : ℝ)))))
          tF MF
      ∧ FiveReadingsNear ![restReading Q (M 0), restReading Q (M 1), restReading Q (M 2),
          restReading Q (M 3), restReading Q MF] (restDistsSecond ((Q : ℝ) * k))
          (3840 * ((Q : ℝ) * k)) (24 * Q)
      ∧ ∀ T z, FitsFive (restPlacesSecond ((Q : ℝ) * k))
          ![restReading Q (M 0), restReading Q (M 1), restReading Q (M 2),
            restReading Q (M 3), restReading Q MF] (24 * Q) T z →
          ‖z‖ ≤ 528 * Q ∧ |T - 3840 * ((Q : ℝ) * k)| ≤ 216 * Q := by
  have hk1 : (1 : ℝ) ≤ k := by exact_mod_cast hk
  have hQr : (10 : ℝ) ^ 40 * (k : ℝ) ^ 8 ≤ Q := by exact_mod_cast hQ
  have hk8 : (1 : ℝ) ≤ (k : ℝ) ^ 8 := one_le_pow₀ hk1
  have hQ0 : (0 : ℝ) < Q := lt_of_lt_of_le (by positivity) hQr
  have hQk : (0 : ℝ) < Q * k := by positivity
  have hcount := fun j => torus_family_count (τ := 6144) hk hQ hL e₁ j
    (fun l => 8192 * isoDir j l) (fun l => by ring) le_rfl
    ((![0, 1, 2, 0] : Fin 4 → Fin 3) j) (by fin_cases j <;> decide) (ht1 j) (ht2 j)
  choose M hM using hcount
  obtain ⟨MF, hMF, hMFb⟩ := torus_family_count (τ := 5120) hk hQ hL e₁ 0
    (![20480, 0, 0] : Fin 3 → ℕ) (fun l => by fin_cases l <;> decide) (by norm_num) 0
    (by decide) htF1 htF2
  have hr : ∀ j, |restReading Q (M j) - 4 * (((6144 : ℕ) : ℝ) * Q * k)| ≤ 24 * Q :=
    fun j => family_reading_le hk hQ0 (by norm_num) (hM j).2
  have hrF : |restReading Q MF - 4 * (((5120 : ℕ) : ℝ) * Q * k)| ≤ 24 * Q :=
    family_reading_le hk hQ0 (by norm_num) hMFb
  have hnear : FiveReadingsNear ![restReading Q (M 0), restReading Q (M 1),
      restReading Q (M 2), restReading Q (M 3), restReading Q MF]
      (restDistsSecond ((Q : ℝ) * k)) (3840 * ((Q : ℝ) * k)) (24 * Q) := by
    intro i
    fin_cases i
    · exact (show |restReading Q (M 0) - 3840 * ((Q : ℝ) * k)
          - 1024 * ((Q : ℝ) * k) * (81 / 4)| ≤ 24 * Q by
        convert hr 0 using 2
        push_cast
        ring)
    · exact (show |restReading Q (M 1) - 3840 * ((Q : ℝ) * k)
          - 1024 * ((Q : ℝ) * k) * (81 / 4)| ≤ 24 * Q by
        convert hr 1 using 2
        push_cast
        ring)
    · exact (show |restReading Q (M 2) - 3840 * ((Q : ℝ) * k)
          - 1024 * ((Q : ℝ) * k) * (81 / 4)| ≤ 24 * Q by
        convert hr 2 using 2
        push_cast
        ring)
    · exact (show |restReading Q (M 3) - 3840 * ((Q : ℝ) * k)
          - 1024 * ((Q : ℝ) * k) * (81 / 4)| ≤ 24 * Q by
        convert hr 3 using 2
        push_cast
        ring)
    · exact (show |restReading Q MF - 3840 * ((Q : ℝ) * k)
          - 1024 * ((Q : ℝ) * k) * (65 / 4)| ≤ 24 * Q by
        convert hrF using 2
        push_cast
        ring)
  refine ⟨M, MF, fun j => ?_, ?_, hnear, fun T z hf => ?_⟩
  · rw [gateOp_translate_sites (S := Fin 2 × Fin 2) _ _
      (τ := fun _ : Fin 2 => famSite L Q k (fun l => 8192 * isoDir j l))
      (τ' := fun _ : Fin 2 => famRestLaterSite L Q k j)
      (s := famLaterStart L Q k j) (fun _ => rfl)]
    exact (hM j).1
  · rw [gateOp_translate_sites (S := Fin 2 × Fin 2) _ _
      (τ := fun _ : Fin 2 => famSite L Q k (![20480, 0, 0] : Fin 3 → ℕ))
      (τ' := fun _ : Fin 2 => famMeetLaterSite L Q k)
      (s := famLaterStart L Q k 0) (fun _ => rfl)]
    exact hMF
  · have he : 24 * (Q : ℝ) ≤ 24 * ((Q : ℝ) * k) := by nlinarith
    have := rest_chart_linear_second hQk he hnear hf
    exact ⟨this.1.trans (by linarith), this.2.trans (by linarith)⟩

end Runs

end CSD.RecordLayer

end
