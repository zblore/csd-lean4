/-
Copyright (c) 2026 Zayn Blore. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zayn Blore
-/
module

public import CsdLean4.RecordLayer.UnifiedTorusTwoEvents
public import CsdLean4.RecordLayer.UnifiedTorusPassedClock
public import CsdLean4.RecordLayer.ReceptionChartRest

/-!
# Both groups chart the second event: the resting group's tick counts

**Category:** 7-SigmaLayer (the record layer). BACKLOG #444, twenty-eighth brick:
obligations UO-17, UO-29 and UO-30 in `3 + 1`; link L4 of
`specs/unified-record-spacetime-plan.md` §9.1. No new assumption.

The second event of UD-337 is where five messengers prepared at `laterStart` cross. Here the
resting group charts it too: five clocks at rest beyond the event on the messengers' paths,
four `20736 Q` past it and one `16640 Q` past it. Relative to its messenger's start each clock
stands where UD-321's (or UD-331's) does relative to the origin, so the gate depends only on
the difference of the sites and the counts are those runs' counts.

* ★★ `gateOp_translate_sites` — the gate depends only on the difference of the sites, for any
  placement of the device's levels;
* `restLaterSite`, `meetLaterSite`, `restReading`, `fast_reading_le`, `meet_reading_le`;
* ★★★ `torus_rest_first_event_chart` — **the resting group's chart of the first event from
  tick counts, with its time not supplied: within `286 Q` and `197 Q`**;
* ★★★ `torus_rest_second_event_chart` — **the resting group's chart of the second event from
  tick counts: within `289 Q` of its place and `200 Q` of its time `3840 Q`**;
* ★★★ `torus_two_groups_second_event` — **both groups chart the second event from tick counts;
  each group's readings are fitted by its own image of the event; for every point that fits
  the resting readings and every point that fits the moving readings, the boost of the first
  is within `829 Q` in time and `1227 Q` in place of the second, while its Galilean image is
  at least `206 Q` later than the second.**

## Exact scope

* **Ten runs, five for each group, not one arena.** Each clock has its own flow; the moving and the resting
  clocks of one event read copies of one preparation of its messenger.
* **The resting counts of the two events are the same numbers**: relative to its messenger's
  start each resting clock of the second event is where the clock of the first is relative to
  the origin. What differs is where the clocks stand, so the charts differ.
* **The event is where prepared packets cross**; both groups now read its coordinates, but its
  preparation still places it. The places of all clocks, the velocity `3/5`, the moving
  group's offsets (the boost's) and the common starts are supplied.
* **The comparison bounds are wide**: `829 Q` in time is more than the gap `768 Q` between the
  boost's and the Galilean time. The separation is the last conjunct: every Galilean image of
  a resting-chart point is later than every moving-chart point.
* **One instance, not an improving family (UO-31).** Flow times (UA-7).

References: `specs/BACKLOG.md` #444; `specs/unified-record-spacetime-plan.md` (UO-17, UO-29,
UO-30, UD-321, UD-331, UD-337, UD-338, UD-339); `RecordLayer/UnifiedTorusChartFast.lean`
(`torus_fast_counts`, `fastSite`); `RecordLayer/UnifiedTorusPassedClock.lean`
(`torus_meet_count`, `meetSite`); `RecordLayer/UnifiedTorusTwoEvents.lean`
(`torus_second_event_chart`, `laterStart`, `galileoD`); `RecordLayer/ReceptionChartRest.lean`;
`specs/future-work.md`.
-/

@[expose] public section

noncomputable section

open CSD.CV CSD.LF4 Projectivization Matrix.UnitaryGroup MeasureTheory NormedSpace Set
open scoped Manifold ContDiff Matrix Matrix.Norms.L2Operator LinearAlgebra.Projectivization
open scoped Topology Kronecker RealInnerProductSpace

namespace CSD.RecordLayer

/-- ★★ **The gate depends only on the difference of the sites**, for any placement of the
device's levels: a messenger at `p.1 + s` and a device whose levels sit at `τ' q = τ q + s`
give the gate of a messenger at `p.1` and the device at `τ`. -/
theorem gateOp_translate_sites {ι S κ : Type*} [Fintype ι] [DecidableEq ι] [Fintype S]
    [DecidableEq S] [Fintype κ] [DecidableEq κ] {L : ℕ} [NeZero L] (w : ι → ℝ)
    (Y : Matrix κ κ ℂ) {τ τ' : κ → ι → ZMod L} {s : ι → ZMod L} (h : ∀ q, τ' q = τ q + s) :
    gateOp (fun p : (ι → ZMod L) × S => p.1 + s) τ' (fun k k' => ¬ torusNear L w k k') Y
      = gateOp (Prod.fst : (ι → ZMod L) × S → ι → ZMod L) τ
        (fun k k' => ¬ torusNear L w k k') Y := by
  have hc : ∀ (p : (ι → ZMod L) × S) (q : κ),
      torusNear L w (p.1 + s) (τ' q) ↔ torusNear L w p.1 (τ q) := fun p q => by
    rw [h, torusNear_add_add]
  unfold gateOp coincProj
  congr 2
  funext pq
  simp only [hc]

section Runs

variable {L : ℕ} [NeZero L] {a b : ℕ}

/-- Where the resting clock `j` of the second event stands: `fastSite` beyond the start
`laterStart` of the messenger `j`. -/
def restLaterSite (L Q : ℕ) (j : Fin 4) : Fin 3 → ZMod L := fastSite L Q j + laterStart L Q j

/-- Where the fifth resting clock of the second event stands. -/
def meetLaterSite (L Q : ℕ) : Fin 3 → ZMod L := meetSite L Q + laterStart L Q 0

/-- **The reading of a resting clock, as a length**: `4` times its count times its rest tick
`2π/(50/Q)`. The clocks were started at the flow time `0`, which is the resting frame's time,
so no offset is subtracted. -/
def restReading (Q : ℝ) (N : ℕ) : ℝ := 4 * ((N : ℝ) * (2 * Real.pi / (50 / Q)))

/-- The readings of UD-321's clocks, as lengths. -/
theorem fast_reading_le {Q : ℕ} (hQ : 10 ^ 40 ≤ Q) {N : ℕ}
    (h : |(N : ℝ) * (2 * Real.pi / (50 / (Q : ℝ))) - (fastT Q - fastT Q / 5900)|
      ≤ 3 * Real.pi / 2 * (fastT Q - fastT Q / 46000 - (fastT Q - fastT Q / 5900))
        + 7 * Real.pi / (50 / (Q : ℝ))) :
    |restReading Q N - 1024 * Q * 24| ≤ 24 * Q := by
  have hQr : (10 ^ 40 : ℝ) ≤ Q := by exact_mod_cast hQ
  have hQ0 : (0 : ℝ) < Q := by linarith [show (0 : ℝ) < 10 ^ 40 by positivity]
  have hπ2 := Real.pi_lt_d4
  have hTe : fastT (Q : ℝ) = 6144 * Q := rfl
  have h7 : 7 * Real.pi / (50 / (Q : ℝ)) = 7 * Real.pi * Q / 50 := by
    field_simp
  have hπQu : Real.pi * (Q : ℝ) ≤ 3.1416 * Q := mul_le_mul_of_nonneg_right hπ2.le hQ0.le
  rw [h7, hTe] at h
  have h' := abs_le.1 h
  rw [restReading, abs_le]
  constructor <;> nlinarith [h'.1, h'.2]

/-- The reading of UD-331's resting clock, as a length. -/
theorem meet_reading_le {Q N : ℕ}
    (h : |(N : ℝ) * (2 * Real.pi / (50 / (Q : ℝ))) - 5119 * Q| ≤ 5 * Q) :
    |restReading Q N - 1024 * Q * 20| ≤ 24 * Q := by
  have h' := abs_le.1 h
  rw [restReading, abs_le]
  constructor <;> linarith [h'.1, h'.2]

set_option maxHeartbeats 1600000 in
/-- ★★★ **The resting group's chart of the first event, from tick counts.** UD-321's four
clocks at `fastSite`, `24576 Q` from the origin along the four messengers, and UD-331's
clock at `meetSite`, `20480 Q` along the first. For reading times in their windows there are
tick counts `M j`, `MF`, each of its own flow, whose readings `4 · M · 2π/(50/Q)` are fitted
by the origin at the time `0` within `24 Q`; and every `(T, y)` that fits them has
`‖y‖ ≤ 286 Q` and `|T| ≤ 197 Q`. The event's time is not supplied. -/
theorem torus_rest_first_event_chart {Q : ℕ} (hL : L = 65536 * Q) (hQ : 10 ^ 40 ≤ Q)
    (e₁ : (Fin 3 → ZMod L) × (Fin 2 × Fin 2) ≃ Fin (a + 1)) (s : Fin 4 → ℝ)
    (hs1 : ∀ j, fastT Q - fastT Q / 46000 ≤ s j) (hs2 : ∀ j, s j ≤ fastT Q + fastT Q / 46000)
    {sF : ℝ} (hsF1 : 5120 * (Q : ℝ) - 6144 * Q / 46000 ≤ sF)
    (hsF2 : sF ≤ 5120 * (Q : ℝ) + 6144 * Q / 46000) :
    ∃ (M : Fin 4 → ℕ) (MF : ℕ),
      (∀ j, IsTickCount {x : EchoSigma (a * (1 + 1) + 1) | x.2 ∈ readyArc 2}
          {x : EchoSigma (a * (1 + 1) + 1) | x.2 ∈ displayArc}
          (fun s => coincFlow e₁ (Equiv.refl (Fin 2))
            (latticeDiracHam (L := L) (fun i : Fin 3 => pauli 0 ⊗ₖ pauli i)
              (pauli 2 ⊗ₖ (1 : Matrix (Fin 2) (Fin 2) ℂ)) 2 fastMu)
            (tickClockH (50 / (Q : ℝ))) 0
            (gateOp (Prod.fst : (Fin 3 → ZMod L) × (Fin 2 × Fin 2) → Fin 3 → ZMod L)
              (fun _ : Fin 2 => fastSite L Q j)
              (fun k k' => ¬ torusNear L (fun _ => Real.pi / 20000) k k') tickClockY)
            trainF_periodic (scaledTrainF_periodic (50 / (8 * (Q : ℝ)))) contDiff_trainF
            (contDiff_scaledTrainF (50 / (8 * (Q : ℝ)))) s
            ((idxArenaEquiv (prodIdx e₁ (Equiv.refl (Fin 2)))
              (prodRay (Projectivization.mk ℂ _ (fastPacket_ne_zero hQ hL j))
                (Projectivization.mk ℂ tickClockVec tickClockVec_ne_zero)), arrivalFibre),
              ((((1 / 12 : ℝ) : CircleFibre)), (0 : AddCircle (1 : ℝ)))))
          (s j) (M j))
      ∧ IsTickCount {x : EchoSigma (a * (1 + 1) + 1) | x.2 ∈ readyArc 2}
          {x : EchoSigma (a * (1 + 1) + 1) | x.2 ∈ displayArc}
          (fun s => coincFlow e₁ (Equiv.refl (Fin 2))
            (latticeDiracHam (L := L) (fun i : Fin 3 => pauli 0 ⊗ₖ pauli i)
              (pauli 2 ⊗ₖ (1 : Matrix (Fin 2) (Fin 2) ℂ)) 2 fastMu)
            (tickClockH (50 / (Q : ℝ))) 0
            (gateOp (Prod.fst : (Fin 3 → ZMod L) × (Fin 2 × Fin 2) → Fin 3 → ZMod L)
              (fun _ : Fin 2 => meetSite L Q)
              (fun k k' => ¬ torusNear L (fun _ => Real.pi / 20000) k k') tickClockY)
            trainF_periodic (scaledTrainF_periodic (50 / (8 * (Q : ℝ)))) contDiff_trainF
            (contDiff_scaledTrainF (50 / (8 * (Q : ℝ)))) s
            ((idxArenaEquiv (prodIdx e₁ (Equiv.refl (Fin 2)))
              (prodRay (Projectivization.mk ℂ _ (fastPacket_ne_zero hQ hL 0))
                (Projectivization.mk ℂ tickClockVec tickClockVec_ne_zero)), arrivalFibre),
              ((((1 / 12 : ℝ) : CircleFibre)), (0 : AddCircle (1 : ℝ)))))
          sF MF
      ∧ (|‖(0 : EuclideanSpace ℝ (Fin 3)) - fivePlace Q 24 0 0‖
          - (restReading Q (M 0) - 0)| ≤ 24 * Q
        ∧ |‖(0 : EuclideanSpace ℝ (Fin 3)) - fivePlace Q 0 24 0‖
            - (restReading Q (M 1) - 0)| ≤ 24 * Q
        ∧ |‖(0 : EuclideanSpace ℝ (Fin 3)) - fivePlace Q 0 0 24‖
            - (restReading Q (M 2) - 0)| ≤ 24 * Q
        ∧ |‖(0 : EuclideanSpace ℝ (Fin 3)) - fivePlace Q 16 16 8‖
            - (restReading Q (M 3) - 0)| ≤ 24 * Q
        ∧ |‖(0 : EuclideanSpace ℝ (Fin 3)) - fivePlace Q 20 0 0‖ - (restReading Q MF - 0)| ≤ 24 * Q)
      ∧ ∀ (T : ℝ) (y : EuclideanSpace ℝ (Fin 3)),
        |‖y - fivePlace Q 24 0 0‖ - (restReading Q (M 0) - T)| ≤ 24 * Q →
        |‖y - fivePlace Q 0 24 0‖ - (restReading Q (M 1) - T)| ≤ 24 * Q →
        |‖y - fivePlace Q 0 0 24‖ - (restReading Q (M 2) - T)| ≤ 24 * Q →
        |‖y - fivePlace Q 16 16 8‖ - (restReading Q (M 3) - T)| ≤ 24 * Q →
        |‖y - fivePlace Q 20 0 0‖ - (restReading Q MF - T)| ≤ 24 * Q →
        ‖y‖ ≤ 286 * Q ∧ |T| ≤ 197 * Q := by
  have hQr : (10 ^ 40 : ℝ) ≤ Q := by exact_mod_cast hQ
  have hQ0 : (0 : ℝ) < Q := by linarith [show (0 : ℝ) < 10 ^ 40 by positivity]
  obtain ⟨M, hM⟩ := torus_fast_counts hL hQ e₁ s hs1 hs2
  obtain ⟨MF, hMF, hMFb⟩ := torus_meet_count hL hQ e₁ hsF1 hsF2
  obtain ⟨hfit, hchart⟩ := rest_receptions_chart hQ0 (fast_reading_le hQ (hM 0).2)
    (fast_reading_le hQ (hM 1).2) (fast_reading_le hQ (hM 2).2) (fast_reading_le hQ (hM 3).2)
    (meet_reading_le hMFb)
  exact ⟨M, MF, fun j => (hM j).1, hMF, hfit, hchart⟩

set_option maxHeartbeats 1600000 in
/-- ★★★ **The resting group's chart of the second event, from tick counts.** The messengers
of the second event, prepared at `laterStart` (UD-337), and five resting clocks beyond them:
at `restLaterSite`, `20736 Q` past the event along each messenger, and at `meetLaterSite`,
`16640 Q` past it along the first. For reading times in the windows of UD-321 and UD-331
there are tick counts `M j`, `MF`, each of its own flow, whose readings `4 · M · 2π/(50/Q)` are
fitted by the event `(3840 Q, 1024 Q · (9/4, 0, 0))` within `24 Q`; and every `(T, y)` that
fits them is within `289 Q` of its place and `200 Q` of its time. -/
theorem torus_rest_second_event_chart {Q : ℕ} (hL : L = 65536 * Q) (hQ : 10 ^ 40 ≤ Q)
    (e₁ : (Fin 3 → ZMod L) × (Fin 2 × Fin 2) ≃ Fin (a + 1)) (s : Fin 4 → ℝ)
    (hs1 : ∀ j, fastT Q - fastT Q / 46000 ≤ s j) (hs2 : ∀ j, s j ≤ fastT Q + fastT Q / 46000)
    {sF : ℝ} (hsF1 : 5120 * (Q : ℝ) - 6144 * Q / 46000 ≤ sF)
    (hsF2 : sF ≤ 5120 * (Q : ℝ) + 6144 * Q / 46000) :
    ∃ (M : Fin 4 → ℕ) (MF : ℕ),
      (∀ j, IsTickCount {x : EchoSigma (a * (1 + 1) + 1) | x.2 ∈ readyArc 2}
          {x : EchoSigma (a * (1 + 1) + 1) | x.2 ∈ displayArc}
          (fun s => coincFlow e₁ (Equiv.refl (Fin 2))
            (latticeDiracHam (L := L) (fun i : Fin 3 => pauli 0 ⊗ₖ pauli i)
              (pauli 2 ⊗ₖ (1 : Matrix (Fin 2) (Fin 2) ℂ)) 2 fastMu)
            (tickClockH (50 / (Q : ℝ))) 0
            (gateOp (fun p : (Fin 3 → ZMod L) × (Fin 2 × Fin 2) => p.1 + laterStart L Q j)
              (fun _ : Fin 2 => restLaterSite L Q j)
              (fun k k' => ¬ torusNear L (fun _ => Real.pi / 20000) k k') tickClockY)
            trainF_periodic (scaledTrainF_periodic (50 / (8 * (Q : ℝ)))) contDiff_trainF
            (contDiff_scaledTrainF (50 / (8 * (Q : ℝ)))) s
            ((idxArenaEquiv (prodIdx e₁ (Equiv.refl (Fin 2)))
              (prodRay (Projectivization.mk ℂ _ (fastPacket_ne_zero hQ hL j))
                (Projectivization.mk ℂ tickClockVec tickClockVec_ne_zero)), arrivalFibre),
              ((((1 / 12 : ℝ) : CircleFibre)), (0 : AddCircle (1 : ℝ)))))
          (s j) (M j))
      ∧ IsTickCount {x : EchoSigma (a * (1 + 1) + 1) | x.2 ∈ readyArc 2}
          {x : EchoSigma (a * (1 + 1) + 1) | x.2 ∈ displayArc}
          (fun s => coincFlow e₁ (Equiv.refl (Fin 2))
            (latticeDiracHam (L := L) (fun i : Fin 3 => pauli 0 ⊗ₖ pauli i)
              (pauli 2 ⊗ₖ (1 : Matrix (Fin 2) (Fin 2) ℂ)) 2 fastMu)
            (tickClockH (50 / (Q : ℝ))) 0
            (gateOp (fun p : (Fin 3 → ZMod L) × (Fin 2 × Fin 2) => p.1 + laterStart L Q 0)
              (fun _ : Fin 2 => meetLaterSite L Q)
              (fun k k' => ¬ torusNear L (fun _ => Real.pi / 20000) k k') tickClockY)
            trainF_periodic (scaledTrainF_periodic (50 / (8 * (Q : ℝ)))) contDiff_trainF
            (contDiff_scaledTrainF (50 / (8 * (Q : ℝ)))) s
            ((idxArenaEquiv (prodIdx e₁ (Equiv.refl (Fin 2)))
              (prodRay (Projectivization.mk ℂ _ (fastPacket_ne_zero hQ hL 0))
                (Projectivization.mk ℂ tickClockVec tickClockVec_ne_zero)), arrivalFibre),
              ((((1 / 12 : ℝ) : CircleFibre)), (0 : AddCircle (1 : ℝ)))))
          sF MF
      ∧ (|‖fivePlace Q (9 / 4) 0 0 - fivePlace Q (45 / 2) 0 0‖
          - (restReading Q (M 0) - 3840 * Q)| ≤ 24 * Q
        ∧ |‖fivePlace Q (9 / 4) 0 0 - fivePlace Q (9 / 4) (81 / 4) 0‖
            - (restReading Q (M 1) - 3840 * Q)| ≤ 24 * Q
        ∧ |‖fivePlace Q (9 / 4) 0 0 - fivePlace Q (9 / 4) 0 (81 / 4)‖
            - (restReading Q (M 2) - 3840 * Q)| ≤ 24 * Q
        ∧ |‖fivePlace Q (9 / 4) 0 0 - fivePlace Q (63 / 4) (27 / 2) (27 / 4)‖
            - (restReading Q (M 3) - 3840 * Q)| ≤ 24 * Q
        ∧ |‖fivePlace Q (9 / 4) 0 0 - fivePlace Q (37 / 2) 0 0‖
            - (restReading Q MF - 3840 * Q)| ≤ 24 * Q)
      ∧ ∀ (T : ℝ) (y : EuclideanSpace ℝ (Fin 3)),
        |‖y - fivePlace Q (45 / 2) 0 0‖ - (restReading Q (M 0) - T)| ≤ 24 * Q →
        |‖y - fivePlace Q (9 / 4) (81 / 4) 0‖ - (restReading Q (M 1) - T)| ≤ 24 * Q →
        |‖y - fivePlace Q (9 / 4) 0 (81 / 4)‖ - (restReading Q (M 2) - T)| ≤ 24 * Q →
        |‖y - fivePlace Q (63 / 4) (27 / 2) (27 / 4)‖ - (restReading Q (M 3) - T)| ≤ 24 * Q →
        |‖y - fivePlace Q (37 / 2) 0 0‖ - (restReading Q MF - T)| ≤ 24 * Q →
        ‖y - fivePlace Q (9 / 4) 0 0‖ ≤ 289 * Q ∧ |T - 3840 * Q| ≤ 200 * Q := by
  have hQr : (10 ^ 40 : ℝ) ≤ Q := by exact_mod_cast hQ
  have hQ0 : (0 : ℝ) < Q := by linarith [show (0 : ℝ) < 10 ^ 40 by positivity]
  obtain ⟨M, hM⟩ := torus_fast_counts hL hQ e₁ s hs1 hs2
  obtain ⟨MF, hMF, hMFb⟩ := torus_meet_count hL hQ e₁ hsF1 hsF2
  have rl : ∀ {N : ℕ} {c c' : ℝ}, c' = c - 15 / 4 →
      |restReading Q N - 1024 * Q * c| ≤ 24 * Q →
      |restReading Q N - 3840 * Q - 1024 * Q * c'| ≤ 24 * Q :=
    fun {N c c'} hc h => by
      rw [hc, show ∀ x : ℝ, x - 3840 * Q - 1024 * Q * (c - 15 / 4) = x - 1024 * Q * c from
        fun x => by ring]
      exact h
  obtain ⟨hfit, hchart⟩ := rest_receptions_chart_later hQ0
    (rl (by norm_num) (fast_reading_le hQ (hM 0).2))
    (rl (by norm_num) (fast_reading_le hQ (hM 1).2))
    (rl (by norm_num) (fast_reading_le hQ (hM 2).2))
    (rl (by norm_num) (fast_reading_le hQ (hM 3).2))
    (rl (by norm_num) (meet_reading_le hMFb))
  refine ⟨M, MF, fun j => ?_, ?_, hfit, hchart⟩
  · rw [gateOp_translate_sites (S := Fin 2 × Fin 2) _ _
      (τ := fun _ : Fin 2 => fastSite L Q j) (τ' := fun _ : Fin 2 => restLaterSite L Q j)
      (s := laterStart L Q j) (fun _ => rfl)]
    exact (hM j).1
  · rw [gateOp_translate_sites (S := Fin 2 × Fin 2) _ _
      (τ := fun _ : Fin 2 => meetSite L Q) (τ' := fun _ : Fin 2 => meetLaterSite L Q)
      (s := laterStart L Q 0) (fun _ => rfl)]
    exact hMF

set_option maxHeartbeats 1600000 in
/-- ★★★ **Both groups chart the second event, and the boost relates the charts.** The second
event of UD-337, `(3840 Q, 1024 Q · (9/4, 0, 0))` in the resting frame, is carried by the
boost by `3/5` to `(3072 Q, 0)` and by the Galilean change of frame to `(3840 Q, 0)`. With the
messengers prepared at `laterStart`: the moving group's five clocks (UD-337) and the resting
group's five clocks (`torus_rest_second_event_chart`) have tick counts; each group's readings
are fitted by its own image of the event, and every point that fits them is near it; and for
every `(T, y)` that fits the resting readings and every `(T', y')` that fits the moving
readings, the boost of `(T, y)` is within `829 Q` of `T'` and `1227 Q` of `y'`, while the
Galilean image of `(T, y)` is at least `206 Q` later than `T'`. -/
theorem torus_two_groups_second_event {Q : ℕ} (hL : L = 65536 * Q) (hQ : 10 ^ 40 ≤ Q)
    (e₁ : (Fin 3 → ZMod L) × (Fin 2 × Fin 2) ≃ Fin (a + 1))
    (e₂ : ((Fin 3 → ZMod L) × (Fin 2 × Fin 2)) × Fin 2 ≃ Fin (b + 1)) (t' : Fin 4 → ℝ)
    (ht1 : ∀ j, 4800 * (Q : ℝ) - 4800 * Q / 48000 ≤ t' j)
    (ht2 : ∀ j, t' j ≤ 4800 * (Q : ℝ) + 4800 * Q / 48000) {tE' : ℝ}
    (htE1 : 6080 * (Q : ℝ) - 6080 * Q / 24000 ≤ tE')
    (htE2 : tE' ≤ 6080 * (Q : ℝ) + 6080 * Q / 24000) (s : Fin 4 → ℝ)
    (hs1 : ∀ j, fastT Q - fastT Q / 46000 ≤ s j) (hs2 : ∀ j, s j ≤ fastT Q + fastT Q / 46000)
    {sF : ℝ} (hsF1 : 5120 * (Q : ℝ) - 6144 * Q / 46000 ≤ sF)
    (hsF2 : sF ≤ 5120 * (Q : ℝ) + 6144 * Q / 46000) :
    boostD fiveDir (3 / 5) (3840 * (Q : ℝ), fivePlace (Q : ℝ) (9 / 4) 0 0) = (3072 * (Q : ℝ), 0)
      ∧ galileoD fiveDir (3 / 5) (3840 * (Q : ℝ), fivePlace (Q : ℝ) (9 / 4) 0 0)
        = (3840 * (Q : ℝ), 0)
      ∧ ∃ (N : Fin 4 → ℕ) (NE : ℕ) (M : Fin 4 → ℕ) (MF : ℕ),
      (∀ j, IsTickCount {x : EchoSigma (a * (b + 1) + b) | x.2 ∈ readyArc 2}
        {x : EchoSigma (a * (b + 1) + b) | x.2 ∈ displayArc}
        (fun s => coincFlow e₁ e₂
          (latticeDiracHam (L := L) (fun i : Fin 3 => pauli 0 ⊗ₖ pauli i)
            (pauli 2 ⊗ₖ (1 : Matrix (Fin 2) (Fin 2) ℂ)) 2 fastMu)
          (deviceHamD (L := L) (fun i : Fin 3 => pauli 0 ⊗ₖ pauli i)
            (pauli 2 ⊗ₖ (1 : Matrix (Fin 2) (Fin 2) ℂ)) 2 movMu (movMu + 16 / (Q : ℝ))) 0
          (gateOp (fun p : (Fin 3 → ZMod L) × (Fin 2 × Fin 2) => p.1 + laterStart L Q j)
            (shiftedDeviceSiteD (S := Fin 2 × Fin 2) (recSite L Q j))
            (fun k k' => ¬ torusNear L (fun _ => Real.pi / 20000) k k')
            (levelSwap ((Fin 3 → ZMod L) × (Fin 2 × Fin 2))))
          trainF_periodic (scaledTrainF_periodic (16 / (10 * (Q : ℝ)))) contDiff_trainF
          (contDiff_scaledTrainF (16 / (10 * (Q : ℝ)))) s
          ((idxArenaEquiv (prodIdx e₁ e₂)
            (prodRay (Projectivization.mk ℂ _ (fastPacket_ne_zero hQ hL j))
              (Projectivization.mk ℂ _ (movDevice_ne_zero hQ hL))), arrivalFibre),
            ((((1 / 12 : ℝ) : CircleFibre)), (0 : AddCircle (1 : ℝ))))) (t' j) (N j))
      ∧ IsTickCount {x : EchoSigma (a * (b + 1) + b) | x.2 ∈ readyArc 2}
        {x : EchoSigma (a * (b + 1) + b) | x.2 ∈ displayArc}
        (fun s => coincFlow e₁ e₂
          (latticeDiracHam (L := L) (fun i : Fin 3 => pauli 0 ⊗ₖ pauli i)
            (pauli 2 ⊗ₖ (1 : Matrix (Fin 2) (Fin 2) ℂ)) 2 fastMu)
          (deviceHamD (L := L) (fun i : Fin 3 => pauli 0 ⊗ₖ pauli i)
            (pauli 2 ⊗ₖ (1 : Matrix (Fin 2) (Fin 2) ℂ)) 2 movMu (movMu + 16 / (Q : ℝ))) 0
          (gateOp (fun p : (Fin 3 → ZMod L) × (Fin 2 × Fin 2) => p.1 + movLaterStart L Q)
            (shiftedDeviceSiteD (S := Fin 2 × Fin 2) (movSite L Q))
            (fun k k' => ¬ torusNear L (fun _ => Real.pi / 20000) k k')
            (levelSwap ((Fin 3 → ZMod L) × (Fin 2 × Fin 2))))
          trainF_periodic (scaledTrainF_periodic (16 / (10 * (Q : ℝ)))) contDiff_trainF
          (contDiff_scaledTrainF (16 / (10 * (Q : ℝ)))) s
          ((idxArenaEquiv (prodIdx e₁ e₂)
            (prodRay (Projectivization.mk ℂ _ (fastPacket_ne_zero hQ hL 0))
              (Projectivization.mk ℂ _ (movDevice_ne_zero hQ hL))), arrivalFibre),
            ((((1 / 12 : ℝ) : CircleFibre)), (0 : AddCircle (1 : ℝ))))) tE' NE
      ∧ (|‖(0 : EuclideanSpace ℝ (Fin 3)) - fivePlace Q (15 / 2) 0 0‖
            - (movReading Q ((N 0 : ℝ) * (2 * Real.pi / (16 / (Q : ℝ)))) 6 - 3072 * Q)| ≤ 64 * Q
        ∧ |‖(0 : EuclideanSpace ℝ (Fin 3)) - fivePlace Q (-45 / 4) 15 0‖
            - (movReading Q ((N 1 : ℝ) * (2 * Real.pi / (16 / (Q : ℝ)))) (-9) - 3072 * Q)| ≤ 64 * Q
        ∧ |‖(0 : EuclideanSpace ℝ (Fin 3)) - fivePlace Q (-45 / 4) 0 15‖
            - (movReading Q ((N 2 : ℝ) * (2 * Real.pi / (16 / (Q : ℝ)))) (-9) - 3072 * Q)| ≤ 64 * Q
        ∧ |‖(0 : EuclideanSpace ℝ (Fin 3)) - fivePlace Q (5 / 4) 10 5‖
            - (movReading Q ((N 3 : ℝ) * (2 * Real.pi / (16 / (Q : ℝ)))) 1 - 3072 * Q)| ≤ 64 * Q
        ∧ |‖(0 : EuclideanSpace ℝ (Fin 3)) - fivePlace Q 10 0 0‖
            - (movReading Q ((NE : ℝ) * (2 * Real.pi / (16 / (Q : ℝ)))) 8 - 3072 * Q)| ≤ 76 * Q)
      ∧ (∀ (T : ℝ) (y : EuclideanSpace ℝ (Fin 3)),
        |‖y - fivePlace Q (15 / 2) 0 0‖
          - (movReading Q ((N 0 : ℝ) * (2 * Real.pi / (16 / (Q : ℝ)))) 6 - T)| ≤ 64 * Q →
        |‖y - fivePlace Q (-45 / 4) 15 0‖
          - (movReading Q ((N 1 : ℝ) * (2 * Real.pi / (16 / (Q : ℝ)))) (-9) - T)| ≤ 64 * Q →
        |‖y - fivePlace Q (-45 / 4) 0 15‖
          - (movReading Q ((N 2 : ℝ) * (2 * Real.pi / (16 / (Q : ℝ)))) (-9) - T)| ≤ 64 * Q →
        |‖y - fivePlace Q (5 / 4) 10 5‖
          - (movReading Q ((N 3 : ℝ) * (2 * Real.pi / (16 / (Q : ℝ)))) 1 - T)| ≤ 64 * Q →
        |‖y - fivePlace Q 10 0 0‖
          - (movReading Q ((NE : ℝ) * (2 * Real.pi / (16 / (Q : ℝ)))) 8 - T)| ≤ 76 * Q →
        ‖y‖ ≤ 715 * Q ∧ |T - 3072 * Q| ≤ 362 * Q)
      ∧ ¬ (|‖(0 : EuclideanSpace ℝ (Fin 3)) - fivePlace Q (15 / 2) 0 0‖
            - (movReading Q ((N 0 : ℝ) * (2 * Real.pi / (16 / (Q : ℝ)))) 6 - 3840 * Q)| ≤ 64 * Q
        ∧ |‖(0 : EuclideanSpace ℝ (Fin 3)) - fivePlace Q (-45 / 4) 15 0‖
            - (movReading Q ((N 1 : ℝ) * (2 * Real.pi / (16 / (Q : ℝ)))) (-9) - 3840 * Q)| ≤ 64 * Q
        ∧ |‖(0 : EuclideanSpace ℝ (Fin 3)) - fivePlace Q (-45 / 4) 0 15‖
            - (movReading Q ((N 2 : ℝ) * (2 * Real.pi / (16 / (Q : ℝ)))) (-9) - 3840 * Q)| ≤ 64 * Q
        ∧ |‖(0 : EuclideanSpace ℝ (Fin 3)) - fivePlace Q (5 / 4) 10 5‖
            - (movReading Q ((N 3 : ℝ) * (2 * Real.pi / (16 / (Q : ℝ)))) 1 - 3840 * Q)| ≤ 64 * Q
        ∧ |‖(0 : EuclideanSpace ℝ (Fin 3)) - fivePlace Q 10 0 0‖
            - (movReading Q ((NE : ℝ) * (2 * Real.pi / (16 / (Q : ℝ)))) 8 - 3840 * Q)| ≤ 76 * Q)
      ∧ (∀ j, IsTickCount {x : EchoSigma (a * (1 + 1) + 1) | x.2 ∈ readyArc 2}
          {x : EchoSigma (a * (1 + 1) + 1) | x.2 ∈ displayArc}
          (fun s => coincFlow e₁ (Equiv.refl (Fin 2))
            (latticeDiracHam (L := L) (fun i : Fin 3 => pauli 0 ⊗ₖ pauli i)
              (pauli 2 ⊗ₖ (1 : Matrix (Fin 2) (Fin 2) ℂ)) 2 fastMu)
            (tickClockH (50 / (Q : ℝ))) 0
            (gateOp (fun p : (Fin 3 → ZMod L) × (Fin 2 × Fin 2) => p.1 + laterStart L Q j)
              (fun _ : Fin 2 => restLaterSite L Q j)
              (fun k k' => ¬ torusNear L (fun _ => Real.pi / 20000) k k') tickClockY)
            trainF_periodic (scaledTrainF_periodic (50 / (8 * (Q : ℝ)))) contDiff_trainF
            (contDiff_scaledTrainF (50 / (8 * (Q : ℝ)))) s
            ((idxArenaEquiv (prodIdx e₁ (Equiv.refl (Fin 2)))
              (prodRay (Projectivization.mk ℂ _ (fastPacket_ne_zero hQ hL j))
                (Projectivization.mk ℂ tickClockVec tickClockVec_ne_zero)), arrivalFibre),
              ((((1 / 12 : ℝ) : CircleFibre)), (0 : AddCircle (1 : ℝ)))))
          (s j) (M j))
      ∧ IsTickCount {x : EchoSigma (a * (1 + 1) + 1) | x.2 ∈ readyArc 2}
          {x : EchoSigma (a * (1 + 1) + 1) | x.2 ∈ displayArc}
          (fun s => coincFlow e₁ (Equiv.refl (Fin 2))
            (latticeDiracHam (L := L) (fun i : Fin 3 => pauli 0 ⊗ₖ pauli i)
              (pauli 2 ⊗ₖ (1 : Matrix (Fin 2) (Fin 2) ℂ)) 2 fastMu)
            (tickClockH (50 / (Q : ℝ))) 0
            (gateOp (fun p : (Fin 3 → ZMod L) × (Fin 2 × Fin 2) => p.1 + laterStart L Q 0)
              (fun _ : Fin 2 => meetLaterSite L Q)
              (fun k k' => ¬ torusNear L (fun _ => Real.pi / 20000) k k') tickClockY)
            trainF_periodic (scaledTrainF_periodic (50 / (8 * (Q : ℝ)))) contDiff_trainF
            (contDiff_scaledTrainF (50 / (8 * (Q : ℝ)))) s
            ((idxArenaEquiv (prodIdx e₁ (Equiv.refl (Fin 2)))
              (prodRay (Projectivization.mk ℂ _ (fastPacket_ne_zero hQ hL 0))
                (Projectivization.mk ℂ tickClockVec tickClockVec_ne_zero)), arrivalFibre),
              ((((1 / 12 : ℝ) : CircleFibre)), (0 : AddCircle (1 : ℝ)))))
          sF MF
      ∧ (|‖fivePlace Q (9 / 4) 0 0 - fivePlace Q (45 / 2) 0 0‖
          - (restReading Q (M 0) - 3840 * Q)| ≤ 24 * Q
        ∧ |‖fivePlace Q (9 / 4) 0 0 - fivePlace Q (9 / 4) (81 / 4) 0‖
            - (restReading Q (M 1) - 3840 * Q)| ≤ 24 * Q
        ∧ |‖fivePlace Q (9 / 4) 0 0 - fivePlace Q (9 / 4) 0 (81 / 4)‖
            - (restReading Q (M 2) - 3840 * Q)| ≤ 24 * Q
        ∧ |‖fivePlace Q (9 / 4) 0 0 - fivePlace Q (63 / 4) (27 / 2) (27 / 4)‖
            - (restReading Q (M 3) - 3840 * Q)| ≤ 24 * Q
        ∧ |‖fivePlace Q (9 / 4) 0 0 - fivePlace Q (37 / 2) 0 0‖
            - (restReading Q MF - 3840 * Q)| ≤ 24 * Q)
      ∧ (∀ (T : ℝ) (y : EuclideanSpace ℝ (Fin 3)),
        |‖y - fivePlace Q (45 / 2) 0 0‖ - (restReading Q (M 0) - T)| ≤ 24 * Q →
        |‖y - fivePlace Q (9 / 4) (81 / 4) 0‖ - (restReading Q (M 1) - T)| ≤ 24 * Q →
        |‖y - fivePlace Q (9 / 4) 0 (81 / 4)‖ - (restReading Q (M 2) - T)| ≤ 24 * Q →
        |‖y - fivePlace Q (63 / 4) (27 / 2) (27 / 4)‖ - (restReading Q (M 3) - T)| ≤ 24 * Q →
        |‖y - fivePlace Q (37 / 2) 0 0‖ - (restReading Q MF - T)| ≤ 24 * Q →
        ‖y - fivePlace Q (9 / 4) 0 0‖ ≤ 289 * Q ∧ |T - 3840 * Q| ≤ 200 * Q)
      ∧ ∀ (T : ℝ) (y : EuclideanSpace ℝ (Fin 3)) (T' : ℝ) (y' : EuclideanSpace ℝ (Fin 3)),
        |‖y - fivePlace Q (45 / 2) 0 0‖ - (restReading Q (M 0) - T)| ≤ 24 * Q →
        |‖y - fivePlace Q (9 / 4) (81 / 4) 0‖ - (restReading Q (M 1) - T)| ≤ 24 * Q →
        |‖y - fivePlace Q (9 / 4) 0 (81 / 4)‖ - (restReading Q (M 2) - T)| ≤ 24 * Q →
        |‖y - fivePlace Q (63 / 4) (27 / 2) (27 / 4)‖ - (restReading Q (M 3) - T)| ≤ 24 * Q →
        |‖y - fivePlace Q (37 / 2) 0 0‖ - (restReading Q MF - T)| ≤ 24 * Q →
        |‖y' - fivePlace Q (15 / 2) 0 0‖
          - (movReading Q ((N 0 : ℝ) * (2 * Real.pi / (16 / (Q : ℝ)))) 6 - T')| ≤ 64 * Q →
        |‖y' - fivePlace Q (-45 / 4) 15 0‖
          - (movReading Q ((N 1 : ℝ) * (2 * Real.pi / (16 / (Q : ℝ)))) (-9) - T')| ≤ 64 * Q →
        |‖y' - fivePlace Q (-45 / 4) 0 15‖
          - (movReading Q ((N 2 : ℝ) * (2 * Real.pi / (16 / (Q : ℝ)))) (-9) - T')| ≤ 64 * Q →
        |‖y' - fivePlace Q (5 / 4) 10 5‖
          - (movReading Q ((N 3 : ℝ) * (2 * Real.pi / (16 / (Q : ℝ)))) 1 - T')| ≤ 64 * Q →
        |‖y' - fivePlace Q 10 0 0‖
          - (movReading Q ((NE : ℝ) * (2 * Real.pi / (16 / (Q : ℝ)))) 8 - T')| ≤ 76 * Q →
        |(boostD fiveDir (3 / 5) (T, y)).1 - T'| ≤ 829 * Q
          ∧ ‖(boostD fiveDir (3 / 5) (T, y)).2 - y'‖ ≤ 1227 * Q
          ∧ T' + 206 * Q ≤ (galileoD fiveDir (3 / 5) (T, y)).1 := by
  have hQr : (10 ^ 40 : ℝ) ≤ Q := by exact_mod_cast hQ
  have hQ0 : (0 : ℝ) < Q := by linarith [show (0 : ℝ) < 10 ^ 40 by positivity]
  have h38 : (3840 * (Q : ℝ)) = 1024 * Q * (15 / 4) := by ring
  have hb : boostD fiveDir (3 / 5) (3840 * (Q : ℝ), fivePlace (Q : ℝ) (9 / 4) 0 0)
      = (3072 * (Q : ℝ), 0) := by
    rw [h38]
    exact boostD_second_event _
  have hg : galileoD fiveDir (3 / 5) (3840 * (Q : ℝ), fivePlace (Q : ℝ) (9 / 4) 0 0)
      = (3840 * (Q : ℝ), 0) := by
    rw [h38]
    exact (galileoD_second_event _).trans (by rw [h38])
  obtain ⟨N, NE, hN, hNE, hmfit, hmchart, hgal⟩ :=
    torus_second_event_chart hL hQ e₁ e₂ t' ht1 ht2 htE1 htE2
  obtain ⟨M, MF, hM, hMF, hrfit, hrchart⟩ :=
    torus_rest_second_event_chart hL hQ e₁ s hs1 hs2 hsF1 hsF2
  refine ⟨hb, hg, N, NE, M, MF, hN, hNE, hmfit, hmchart, hgal, hM, hMF, hrfit, hrchart,
    fun T y T' y' rA rB rC rD rF mA mB mC mD mE => ?_⟩
  obtain ⟨hy, hT⟩ := hrchart T y rA rB rC rD rF
  obtain ⟨hy', hT'⟩ := hmchart T' y' mA mB mC mD mE
  obtain ⟨c1, c2⟩ := boostD_fiveDir_chart_near hb hy hT (by rwa [sub_zero]) hT'
  have aT := abs_le.1 hT
  have aT' := abs_le.1 hT'
  refine ⟨c1.trans (by linarith), c2.trans (by linarith), ?_⟩
  show T' + 206 * Q ≤ T
  linarith

end Runs

end CSD.RecordLayer
