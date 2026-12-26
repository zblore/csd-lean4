/-
Copyright (c) 2026 Zayn Blore. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zayn Blore
-/
module

public import CsdLean4.RecordLayer.SwiftGroupFamily
public import CsdLean4.RecordLayer.MovingRadarOneRun

/-!
# One event read by two groups in one run

**Category:** 7-SigmaLayer (the record layer). BACKLOG #447, RS10, tasks 9, 11 and 13, owed
item (f) of block (27): the groups' runs in one arena. No new assumption: the arena is the
six-pointer arena of UA-18 and each coupling has the form of UA-18.

`torus_swift_family_charts` (UD-465) gives each reading of the swift group from its own flow.
Here the five clocks of the swift group that read the first event, and the first clock of the
group at `3/5` that reads the same event, are six pairs of carriers with six pointers in one
flow: twelve carriers under one energy, the six messengers leaving the origin together.

* `originGate` — the gate of a two-level clock started at `Q k · cv` and a messenger from the
  origin;
* `swiftOneRun` — the one run;
* ★★★ `torus_swift_group_one_run` — **in one flow line the six pointers have tick counts: five
  whose corrected readings are within `52 Q` of the swift group's distances from the event,
  and one, of the group at `3/5`, whose corrected reading is within `52 Q` of that clock's
  distance `1024 Q k · 15/2`; and every point that fits the five swift readings within `52 Q`
  is within `26 · 52 Q` in place and `11 · 52 Q` in time of the event.**

## Exact scope

* **One event, one arena, two groups; the second group is represented by one clock.** The
  arena has six pointers (UA-18), so a second group's five clocks do not fit beside the
  first's. The second event is not in this arena.
* **Twelve carriers, each on its own copy of the lattice index**; pairs do not interact. The
  same counts as the separate flows, by an identity of pointer angles on the fibre where the
  six profiles vanish; that fibre and product starts are a null set. Each count is read in its
  own window.
* `k ≥ 2`; the velocities, places and offsets are supplied; flow times (UA-7).

References: `specs/future-work.md` (records to spacetime); `specs/BACKLOG.md` #447, #444;
`specs/unified-record-spacetime-plan.md` (UA-18, UD-345, UD-444, UD-449, UD-456, UD-464,
UD-465, UD-468); `RecordLayer/SwiftGroupFamily.lean` (`torus_swift_family_charts`,
`swiftGroupRun`); `RecordLayer/SwiftGroupChart.lean` (`swift_chart_linear`);
`RecordLayer/UnifiedTorusMovingFamily.lean` (`torus_family_moving_count`);
`RecordLayer/RadarReceptionOneRun.lean` (`sixPairRun`, `sixPair_tickCounts`);
`RecordLayer/MovingRadarOneRun.lean` (`devGate_isHermitian`, `torus_moving_radar_one_run`).
-/

@[expose] public section

noncomputable section

open CSD.CV CSD.LF4 Projectivization Matrix.UnitaryGroup MeasureTheory NormedSpace Set
open scoped Manifold ContDiff Matrix Matrix.Norms.L2Operator LinearAlgebra.Projectivization
open scoped Topology Kronecker RealInnerProductSpace

namespace CSD.RecordLayer

section Run

variable {L : ℕ} [NeZero L]

/-- The gate of a two-level clock started at `Q k · cv` and a messenger from the origin. -/
def originGate (L : ℕ) [NeZero L] (Q k : ℕ) (cv : Fin 3 → ℤ) :
    Matrix (MovIdx L) (MovIdx L) ℂ :=
  gateOp (Prod.fst : (Fin 3 → ZMod L) × (Fin 2 × Fin 2) → Fin 3 → ZMod L)
    (shiftedDeviceSiteD (S := Fin 2 × Fin 2) (famMovSite L Q k cv))
    (fun k' k'' => ¬ torusNear L (fun _ => Real.pi / (20000 * k)) k' k'')
    (levelSwap ((Fin 3 → ZMod L) × (Fin 2 × Fin 2)))

/-- **The one run**: the swift group's five clocks of the first event with their messengers
and the first clock of the group at `3/5` with its messenger, twelve carriers in one composite
with six gated pointers. -/
def swiftOneRun {Q k : ℕ} (hk : 1 ≤ k) (hQ : 10 ^ 40 * k ^ 8 ≤ Q)
    (hL : L = 65536 * Q * k) {n : ℕ}
    (e : ((MovIdx L × MovIdx L) × (MovIdx L × MovIdx L)) × (MovIdx L × MovIdx L)
      ≃ Fin (n + 1)) (s : ℝ) : HexaSigma n :=
  sixPairRun e
    (latticeDiracHam (L := L) (fun i : Fin 3 => pauli 0 ⊗ₖ pauli i)
      (pauli 2 ⊗ₖ (1 : Matrix (Fin 2) (Fin 2) ℂ)) 2 (famMu k))
    (latticeDiracHam (L := L) (fun i : Fin 3 => pauli 0 ⊗ₖ pauli i)
      (pauli 2 ⊗ₖ (1 : Matrix (Fin 2) (Fin 2) ℂ)) 2 (famMu k))
    (latticeDiracHam (L := L) (fun i : Fin 3 => pauli 0 ⊗ₖ pauli i)
      (pauli 2 ⊗ₖ (1 : Matrix (Fin 2) (Fin 2) ℂ)) 2 (famMu k))
    (latticeDiracHam (L := L) (fun i : Fin 3 => pauli 0 ⊗ₖ pauli i)
      (pauli 2 ⊗ₖ (1 : Matrix (Fin 2) (Fin 2) ℂ)) 2 (famMu k))
    (latticeDiracHam (L := L) (fun i : Fin 3 => pauli 0 ⊗ₖ pauli i)
      (pauli 2 ⊗ₖ (1 : Matrix (Fin 2) (Fin 2) ℂ)) 2 (famMu k))
    (latticeDiracHam (L := L) (fun i : Fin 3 => pauli 0 ⊗ₖ pauli i)
      (pauli 2 ⊗ₖ (1 : Matrix (Fin 2) (Fin 2) ℂ)) 2 (famMu k))
    (deviceHamD (L := L) (fun i : Fin 3 => pauli 0 ⊗ₖ pauli i)
      (pauli 2 ⊗ₖ (1 : Matrix (Fin 2) (Fin 2) ℂ)) 2 (swiftMu k) (swiftMu k + 16 / (Q : ℝ)))
    (deviceHamD (L := L) (fun i : Fin 3 => pauli 0 ⊗ₖ pauli i)
      (pauli 2 ⊗ₖ (1 : Matrix (Fin 2) (Fin 2) ℂ)) 2 (swiftMu k) (swiftMu k + 16 / (Q : ℝ)))
    (deviceHamD (L := L) (fun i : Fin 3 => pauli 0 ⊗ₖ pauli i)
      (pauli 2 ⊗ₖ (1 : Matrix (Fin 2) (Fin 2) ℂ)) 2 (swiftMu k) (swiftMu k + 16 / (Q : ℝ)))
    (deviceHamD (L := L) (fun i : Fin 3 => pauli 0 ⊗ₖ pauli i)
      (pauli 2 ⊗ₖ (1 : Matrix (Fin 2) (Fin 2) ℂ)) 2 (swiftMu k) (swiftMu k + 16 / (Q : ℝ)))
    (deviceHamD (L := L) (fun i : Fin 3 => pauli 0 ⊗ₖ pauli i)
      (pauli 2 ⊗ₖ (1 : Matrix (Fin 2) (Fin 2) ℂ)) 2 (swiftMu k) (swiftMu k + 16 / (Q : ℝ)))
    (deviceHamD (L := L) (fun i : Fin 3 => pauli 0 ⊗ₖ pauli i)
      (pauli 2 ⊗ₖ (1 : Matrix (Fin 2) (Fin 2) ℂ)) 2 (famMovMu k) (famMovMu k + 16 / (Q : ℝ)))
    (originGate L Q k (fun l => 1024 * swC 0 l)) (originGate L Q k (fun l => 1024 * swC 1 l))
    (originGate L Q k (fun l => 1024 * swC 2 l)) (originGate L Q k (fun l => 1024 * swC 3 l))
    (originGate L Q k (![4608, 0, 0] : Fin 3 → ℤ)) (originGate L Q k (![6144, 0, 0] : Fin 3 → ℤ))
    (2 * (3 / 5) / (Q : ℝ)) (2 * (3 / 5) / (Q : ℝ)) (2 * (3 / 5) / (Q : ℝ))
    (2 * (3 / 5) / (Q : ℝ)) (2 * (3 / 5) / (Q : ℝ)) (16 / (10 * (Q : ℝ)))
    (Projectivization.mk ℂ _ (famPacket_ne_zero hk hQ hL 0))
    (Projectivization.mk ℂ _ (famPacket_ne_zero hk hQ hL 1))
    (Projectivization.mk ℂ _ (famPacket_ne_zero hk hQ hL 2))
    (Projectivization.mk ℂ _ (famPacket_ne_zero hk hQ hL 3))
    (Projectivization.mk ℂ _ (famPacket_ne_zero hk hQ hL 0))
    (Projectivization.mk ℂ _ (famPacket_ne_zero hk hQ hL 0))
    (Projectivization.mk ℂ _
      (famDevice_ne_zero hk hQ hL (swiftMu_pos hk) (heavyLo Q)))
    (Projectivization.mk ℂ _
      (famDevice_ne_zero hk hQ hL (swiftMu_pos hk) (heavyLo Q)))
    (Projectivization.mk ℂ _
      (famDevice_ne_zero hk hQ hL (swiftMu_pos hk) (heavyLo Q)))
    (Projectivization.mk ℂ _
      (famDevice_ne_zero hk hQ hL (swiftMu_pos hk) (heavyLo Q)))
    (Projectivization.mk ℂ _
      (famDevice_ne_zero hk hQ hL (swiftMu_pos hk) (heavyLo Q)))
    (Projectivization.mk ℂ _ (famMovDevice_ne_zero hk hQ hL)) s

set_option maxHeartbeats 3200000 in
/-- ★★★ **One event read by the swift group and by a clock of the group at `3/5`, in one
run.** The lattice `L = 65536 Q k`, `Q ≥ 10⁴⁰ k⁸`, `k ≥ 2`. In the one flow `swiftOneRun` the
six pointers have tick counts at reading times in their windows; the five swift readings are
within `52 Q` of the swift group's distances; the sixth clock's corrected reading is within
`52 Q` of `1024 Q k · 15/2`; and every `(T, y)` that fits the five swift readings within
`52 Q` has `‖y‖ ≤ 26 · 52 Q` and `|T| ≤ 11 · 52 Q`. -/
theorem torus_swift_group_one_run {Q k : ℕ} (hk : 1 ≤ k) (hk2 : 2 ≤ k)
    (hQ : 10 ^ 40 * k ^ 8 ≤ Q) (hL : L = 65536 * Q * k) {n : ℕ}
    (e : ((MovIdx L × MovIdx L) × (MovIdx L × MovIdx L)) × (MovIdx L × MovIdx L)
      ≃ Fin (n + 1)) {u : Fin 4 → ℝ} {uE uM : ℝ}
    (hu : ∀ j, ((3840 : ℕ) : ℝ) * Q * k - ((3840 : ℕ) : ℝ) * Q * k / (((swW₁ j : ℕ) : ℝ) * k) ≤ u j
      ∧ u j ≤ ((3840 : ℕ) : ℝ) * Q * k + ((3840 : ℕ) : ℝ) * Q * k / (((swW₁ j : ℕ) : ℝ) * k))
    (huE1 : ((5760 : ℕ) : ℝ) * Q * k - ((5760 : ℕ) : ℝ) * Q * k / (((10100 : ℕ) : ℝ) * k) ≤ uE)
    (huE2 : uE ≤ ((5760 : ℕ) : ℝ) * Q * k + ((5760 : ℕ) : ℝ) * Q * k / (((10100 : ℕ) : ℝ) * k))
    (huM1 : ((3840 : ℕ) : ℝ) * Q * k - ((3840 : ℕ) : ℝ) * Q * k / (((32000 : ℕ) : ℝ) * k) ≤ uM)
    (huM2 : uM ≤ ((3840 : ℕ) : ℝ) * Q * k + ((3840 : ℕ) : ℝ) * Q * k / (((32000 : ℕ) : ℝ) * k)) :
    ∃ (C : Fin 4 → ℕ) (CE CM : ℕ),
      IsTickCount {x : HexaSigma n | x.1.1.1.1.1.2 ∈ readyArc 2}
          {x : HexaSigma n | x.1.1.1.1.1.2 ∈ displayArc} (swiftOneRun hk hQ hL e) (u 0) (C 0)
      ∧ IsTickCount {x : HexaSigma n | x.1.1.1.1.2 ∈ readyArc 2}
          {x : HexaSigma n | x.1.1.1.1.2 ∈ displayArc} (swiftOneRun hk hQ hL e) (u 1) (C 1)
      ∧ IsTickCount {x : HexaSigma n | x.1.1.1.2 ∈ readyArc 2}
          {x : HexaSigma n | x.1.1.1.2 ∈ displayArc} (swiftOneRun hk hQ hL e) (u 2) (C 2)
      ∧ IsTickCount {x : HexaSigma n | x.1.1.2 ∈ readyArc 2}
          {x : HexaSigma n | x.1.1.2 ∈ displayArc} (swiftOneRun hk hQ hL e) (u 3) (C 3)
      ∧ IsTickCount {x : HexaSigma n | x.1.2 ∈ readyArc 2}
          {x : HexaSigma n | x.1.2 ∈ displayArc} (swiftOneRun hk hQ hL e) uE CE
      ∧ IsTickCount {x : HexaSigma n | x.2 ∈ readyArc 2}
          {x : HexaSigma n | x.2 ∈ displayArc} (swiftOneRun hk hQ hL e) uM CM
      ∧ FiveReadingsNear (swiftReadingsFirst Q k C CE) (swiftDists ((Q : ℝ) * k)) 0 (52 * Q)
      ∧ |movReading ((Q : ℝ) * k) ((CM : ℝ) * (2 * Real.pi / (16 / (Q : ℝ)))) 6
          - 1024 * ((Q : ℝ) * k) * (15 / 2)| ≤ 52 * Q
      ∧ ∀ T y, FitsFive (swiftPlaces ((Q : ℝ) * k)) (swiftReadingsFirst Q k C CE) (52 * Q) T y →
          ‖y‖ ≤ 26 * (52 * Q) ∧ |T| ≤ 11 * (52 * Q) := by
  have hk1 : (1 : ℝ) ≤ k := by exact_mod_cast hk
  have hQr : (10 : ℝ) ^ 40 * (k : ℝ) ^ 8 ≤ Q := by exact_mod_cast hQ
  have hk8 : (1 : ℝ) ≤ (k : ℝ) ^ 8 := one_le_pow₀ hk1
  have hQ0 : (0 : ℝ) < Q := lt_of_lt_of_le (by positivity) hQr
  have hu0 : (0 : ℝ) < (Q : ℝ) * k := by positivity
  obtain ⟨a, ha⟩ := Nat.exists_eq_succ_of_ne_zero
    (Fintype.card_ne_zero (α := (Fin 3 → ZMod L) × (Fin 2 × Fin 2)))
  obtain ⟨b, hb⟩ := Nat.exists_eq_succ_of_ne_zero
    (Fintype.card_ne_zero (α := ((Fin 3 → ZMod L) × (Fin 2 × Fin 2)) × Fin 2))
  have hw : SwiftWindows Q k u (fun _ => ((4800 : ℕ) : ℝ) * Q * k) uE (((6080 : ℕ) : ℝ) * Q * k)
      := by
    refine ⟨hu, ⟨huE1, huE2⟩, fun j => ?_, ?_⟩
    · have : (0 : ℝ) ≤ ((4800 : ℕ) : ℝ) * Q * k / (((swW₂ j : ℕ) : ℝ) * k) := by positivity
      constructor <;> linarith
    · have : (0 : ℝ) ≤ ((6080 : ℕ) : ℝ) * Q * k / (((10800 : ℕ) : ℝ) * k) := by positivity
      constructor <;> linarith
  obtain ⟨C, C₂, CE, CE₂, ⟨hC, hCE, -, -⟩, hnear, -⟩ := torus_swift_family_charts (a := a)
    (b := b) hk hk2 hQ hL (Fintype.equivFinOfCardEq ha) (Fintype.equivFinOfCardEq hb) hw
  obtain ⟨CM, hCM, hCMb⟩ := torus_family_moving_count (a := a) (b := b) (τ := 3840)
    (D := 1500) (W := 32000) hk hQ hL 0 (Fintype.equivFinOfCardEq ha)
    (Fintype.equivFinOfCardEq hb) (![6144, 0, 0] : Fin 3 → ℤ) (by norm_num) (by norm_num)
    (fun l => by fin_cases l <;> norm_num [famRelV, isoDir])
    (fun l => by fin_cases l <;> norm_num)
    0 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) huM1 huM2
  have hD := latticeDiracHam_isHermitian (L := L) cliffordThree 2 (famMu k)
  have hS := deviceHamD_isHermitian (L := L) cliffordThree 2 (swiftMu k)
    (swiftMu k + 16 / (Q : ℝ))
  have hM := deviceHamD_isHermitian (L := L) cliffordThree 2 (famMovMu k)
    (famMovMu k + 16 / (Q : ℝ))
  obtain ⟨k₁, k₂, k₃, k₄, k₅, k₆⟩ := sixPair_tickCounts (Fintype.equivFinOfCardEq ha)
    (Fintype.equivFinOfCardEq hb) e hD hD hD hD hD hD hS hS hS hS hS hM
    (G₁ := originGate L Q k (fun l => 1024 * swC 0 l))
    (G₂ := originGate L Q k (fun l => 1024 * swC 1 l))
    (G₃ := originGate L Q k (fun l => 1024 * swC 2 l))
    (G₄ := originGate L Q k (fun l => 1024 * swC 3 l))
    (G₅ := originGate L Q k (![4608, 0, 0] : Fin 3 → ℤ))
    (G₆ := originGate L Q k (![6144, 0, 0] : Fin 3 → ℤ))
    (devGate_isHermitian _ _ _) (devGate_isHermitian _ _ _) (devGate_isHermitian _ _ _)
    (devGate_isHermitian _ _ _) (devGate_isHermitian _ _ _) (devGate_isHermitian _ _ _)
    (2 * (3 / 5) / (Q : ℝ)) (2 * (3 / 5) / (Q : ℝ)) (2 * (3 / 5) / (Q : ℝ))
    (2 * (3 / 5) / (Q : ℝ)) (2 * (3 / 5) / (Q : ℝ)) (16 / (10 * (Q : ℝ)))
    (Projectivization.mk ℂ _ (famPacket_ne_zero hk hQ hL 0))
    (Projectivization.mk ℂ _ (famPacket_ne_zero hk hQ hL 1))
    (Projectivization.mk ℂ _ (famPacket_ne_zero hk hQ hL 2))
    (Projectivization.mk ℂ _ (famPacket_ne_zero hk hQ hL 3))
    (Projectivization.mk ℂ _ (famPacket_ne_zero hk hQ hL 0))
    (Projectivization.mk ℂ _ (famPacket_ne_zero hk hQ hL 0))
    (Projectivization.mk ℂ _
      (famDevice_ne_zero hk hQ hL (swiftMu_pos hk) (heavyLo Q)))
    (Projectivization.mk ℂ _
      (famDevice_ne_zero hk hQ hL (swiftMu_pos hk) (heavyLo Q)))
    (Projectivization.mk ℂ _
      (famDevice_ne_zero hk hQ hL (swiftMu_pos hk) (heavyLo Q)))
    (Projectivization.mk ℂ _
      (famDevice_ne_zero hk hQ hL (swiftMu_pos hk) (heavyLo Q)))
    (Projectivization.mk ℂ _
      (famDevice_ne_zero hk hQ hL (swiftMu_pos hk) (heavyLo Q)))
    (Projectivization.mk ℂ _ (famMovDevice_ne_zero hk hQ hL))
    (hC 0) (hC 1) (hC 2) (hC 3) hCE hCM
  have hB := mul_le_mul_of_nonneg_left famMovB_reception hQ0.le
  have hR : |movReading ((Q : ℝ) * k) ((CM : ℝ) * (2 * Real.pi / (16 / (Q : ℝ)))) 6
      - 1024 * ((Q : ℝ) * k) * (15 / 2)| ≤ 52 * Q := by
    have e' : movReading ((Q : ℝ) * k) ((CM : ℝ) * (2 * Real.pi / (16 / (Q : ℝ)))) 6
        - 1024 * ((Q : ℝ) * k) * (15 / 2)
        = 4 * ((CM : ℝ) * (2 * Real.pi / (16 / (Q : ℝ))) - 4 / 5 * (((3840 : ℕ) : ℝ) * Q * k)) := by
      unfold movReading
      push_cast
      ring
    rw [e', abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 4)]
    push_cast at hCMb hB
    linarith
  refine ⟨C, CE, CM, k₁, k₂, k₃, k₄, k₅, k₆, hnear, hR, fun T y hf => ?_⟩
  have he : 52 * (Q : ℝ) ≤ 52 * ((Q : ℝ) * k) := by nlinarith
  have := swift_chart_linear hu0 he hnear hf
  rwa [sub_zero] at this

end Run

end CSD.RecordLayer

end
