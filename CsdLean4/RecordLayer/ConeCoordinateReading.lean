/-
Copyright (c) 2026 Zayn Blore. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zayn Blore
-/
module

public import CsdLean4.RecordLayer.ConeStoppedReading

/-!
# An event's coordinate along an axis of a chart, read by a stopped clock

**Category:** 7-SigmaLayer (the record layer). BACKLOG #448 (SP1, tasks 5 and 6), #447.
Assumptions UA-18 (c′), UA-20, UA-22 (d), UA-25; no new assumption.

`cone_stopped_reading` (UD-527) is stated for two box sites. Here they are found from the
chart's coordinates: an event at the chart's point `(X, Y)` and a clock `sv Q k` beyond it
along an axis, both inside the family's box. The stopped clock's reading is the distance
`8192 Q k` within `22 Q`, so the clock's coordinate less the reading is the event's coordinate
within `22 Q`.

* ★★★ `cone_coordinate_reading` — **for a chart `i`, an event at `(X, Y)` with
  `|X| ≤ 13000 Q k`, `11000 Q k < Y ≤ 13000 Q k`, and a clock at `(X, Y) + Q k (sv 0, sv 1)`
  with `|X + sv 0 · Q k| ≤ 21000 Q k`: there are box sites with those coordinates, and an open
  set of starts from each of which the three facts are recorded and the reading is within
  `22 Q` of `8192 Q k`.**

## Exact scope

* The ranges are those in which the box of UD-519 holds the whole run with room for the
  transfer; they are sufficient, not sharp.
* The event's place and the clock's place are the fabric's (UA-25): chart coordinates of
  lattice sites. What is read is the distance between them.

References: `specs/BACKLOG.md` #448, #447; `specs/operational-spacetime-architecture.md`
(§8.11); `specs/unified-record-spacetime-plan.md` (UA-25, UD-519, UD-527, UD-528);
`RecordLayer/ConeStoppedReading.lean` (`cone_stopped_reading`);
`RecordLayer/ChartBoxTransfer.lean` (`chart_point_exists`); `specs/future-work.md`.
-/

@[expose] public section

noncomputable section

open CSD.SigmaLayer
open CSD.CV CSD.LF4 CSD.LF2 Projectivization Matrix.UnitaryGroup MeasureTheory NormedSpace Set
open scoped Manifold ContDiff Matrix Matrix.Norms.L2Operator LinearAlgebra.Projectivization
open scoped Topology Kronecker RealInnerProductSpace

namespace CSD.RecordLayer

section Run

variable {L : ℕ} [NeZero L] {n : ℕ} [NeZero n] [Fact (2 < n)]

set_option maxHeartbeats 3200000 in
/-- ★★★ **An event's coordinate along an axis of a chart, read by a stopped clock.** -/
theorem cone_coordinate_reading (hn : n ≤ 4) {Q k : ℕ} (hk : 2 ≤ k) (hQ : 10 ^ 40 * k ^ 8 ≤ Q)
    (hL : L = 65536 * Q * k) (i : ZMod n) (j : Fin 4) (sv : Fin 3 → ℕ)
    (hsv : ∀ l, 3 * sv l = 4 * 2048 * isoDir j l) (i₀ : Fin 3)
    (hi₀ : 6144 ≤ 2048 * isoDir j i₀) (hsv2 : sv 2 = 0) (hsv1 : sv 1 ≤ 8192) {X Y : ℤ}
    (hXl : -(13000 * ((Q : ℤ) * k)) ≤ X) (hXu : X ≤ 13000 * ((Q : ℤ) * k))
    (hXcl : -(21000 * ((Q : ℤ) * k)) ≤ X + (sv 0 : ℤ) * ((Q : ℤ) * k))
    (hXcu : X + (sv 0 : ℤ) * ((Q : ℤ) * k) ≤ 21000 * ((Q : ℤ) * k))
    (hYl : 11000 * ((Q : ℤ) * k) + 1 ≤ Y) (hYu : Y ≤ 13000 * ((Q : ℤ) * k)) {N : ℕ}
    (e : ConeMsgIdx n L × Fin 2 ≃ Fin (N + 1)) :
    ∃ bc be : BoxSite L L (famRho Q k) (famRho Q k + 1),
      flatCoord be.1.1 = (X, Y)
        ∧ flatCoord bc.1.1 = (X + (sv 0 : ℤ) * ((Q : ℤ) * k), Y + (sv 1 : ℤ) * ((Q : ℤ) * k))
        ∧ ∃ U : Set (TriSigma N), IsOpen U
          ∧ stopStart e (prodRay (rayOf (conePrep famα i L L (famRho Q k) (famRho Q k + 1)
              (movedVec Q k j be))) tickRay) ∈ U
          ∧ ∀ z ∈ U, ∀ t, 2048 * (Q : ℝ) * k + 2048 * (Q : ℝ) * k / (15100 * k) ≤ t →
              t ≤ 2048 * (Q : ℝ) * k + 11 / 10 * (2048 * (Q : ℝ) * k / (15100 * k)) →
              ∃ m : ℕ, ConeStopFacts n L Q k i bc e z t m
                ∧ |restReading Q m - 8192 * (Q : ℝ) * k| ≤ 22 * Q := by
  have hk1 : 1 ≤ k := by omega
  have hQ1 : 1 ≤ Q := by
    have : 1 ≤ 10 ^ 40 * k ^ 8 := Nat.one_le_iff_ne_zero.2 (by positivity)
    omega
  obtain ⟨-, -, hc3, hc4, hc5, -⟩ := famBox_conds hk1 hQ hL
  have hρ : famRho Q k = 32000 * ((Q : ℤ) * k) := by
    unfold famRho
    push_cast
    ring
  have hNpos : (1 : ℤ) ≤ (Q : ℤ) * k := by
    have : 1 ≤ Q * k := Nat.one_le_iff_ne_zero.2 (by positivity)
    exact_mod_cast this
  have hQN : (Q : ℤ) ≤ (Q : ℤ) * k := by
    have : Q ≤ Q * k := Nat.le_mul_of_pos_right Q (by omega)
    exact_mod_cast this
  have hsv1' : (sv 1 : ℤ) * ((Q : ℤ) * k) ≤ 8192 * ((Q : ℤ) * k) := by
    have : (sv 1 : ℤ) ≤ 8192 := by exact_mod_cast hsv1
    nlinarith
  have hsv1n : (0 : ℤ) ≤ (sv 1 : ℤ) * ((Q : ℤ) * k) := by positivity
  -- the event's site
  have heX : |X| ≤ famRho Q k := by
    rw [hρ, abs_le]
    constructor <;> linarith
  have heY : |Y - (famRho Q k + 1)| ≤ famRho Q k := by
    rw [hρ, abs_le]
    constructor <;> linarith
  obtain ⟨ue, hue⟩ := chart_point_exists (R := L) hc3 hc4 hc5 heX heY
  have hine : inBox (famRho Q k) (famRho Q k + 1) ue := by
    unfold inBox
    rw [hue]
    exact ⟨heX, heY⟩
  -- the clock's site
  have hcX : |X + (sv 0 : ℤ) * ((Q : ℤ) * k)| ≤ famRho Q k := by
    rw [hρ, abs_le]
    constructor <;> linarith
  have hcY : |Y + (sv 1 : ℤ) * ((Q : ℤ) * k) - (famRho Q k + 1)| ≤ famRho Q k := by
    rw [hρ, abs_le]
    constructor <;> linarith
  obtain ⟨uc, huc⟩ := chart_point_exists (R := L) hc3 hc4 hc5 hcX hcY
  have hinc : inBox (famRho Q k) (famRho Q k + 1) uc := by
    unfold inBox
    rw [huc]
    exact ⟨hcX, hcY⟩
  refine ⟨⟨(uc, 0), hinc⟩, ⟨(ue, 0), hine⟩, hue, huc, ?_⟩
  have hsite : boxTorusSite (⟨(uc, 0), hinc⟩ : BoxSite L L (famRho Q k) (famRho Q k + 1))
      = famSite L Q k sv
        + boxTorusSite (⟨(ue, 0), hine⟩ : BoxSite L L (famRho Q k) (famRho Q k + 1)) := by
    funext l
    fin_cases l
    · show boxTorusSite (⟨(uc, 0), hinc⟩ : BoxSite L L (famRho Q k) (famRho Q k + 1)) 0
        = famSite L Q k sv 0
          + boxTorusSite (⟨(ue, 0), hine⟩ : BoxSite L L (famRho Q k) (famRho Q k + 1)) 0
      rw [boxTorusSite_zero, boxTorusSite_zero]
      show (((flatCoord uc).1 : ℤ) : ZMod L)
        = famSite L Q k sv 0 + (((flatCoord ue).1 : ℤ) : ZMod L)
      rw [huc, hue]
      unfold famSite
      push_cast
      ring
    · show boxTorusSite (⟨(uc, 0), hinc⟩ : BoxSite L L (famRho Q k) (famRho Q k + 1)) 1
        = famSite L Q k sv 1
          + boxTorusSite (⟨(ue, 0), hine⟩ : BoxSite L L (famRho Q k) (famRho Q k + 1)) 1
      rw [boxTorusSite_one, boxTorusSite_one]
      show ((((flatCoord uc).2 - (famRho Q k + 1) : ℤ)) : ZMod L)
        = famSite L Q k sv 1 + ((((flatCoord ue).2 - (famRho Q k + 1) : ℤ)) : ZMod L)
      rw [huc, hue]
      unfold famSite
      push_cast
      ring
    · show boxTorusSite (⟨(uc, 0), hinc⟩ : BoxSite L L (famRho Q k) (famRho Q k + 1)) 2
        = famSite L Q k sv 2
          + boxTorusSite (⟨(ue, 0), hine⟩ : BoxSite L L (famRho Q k) (famRho Q k + 1)) 2
      rw [boxTorusSite_two, boxTorusSite_two]
      unfold famSite
      rw [hsv2]
      simp
  have e21 : ((21000 * Q * k : ℕ) : ℤ) = 21000 * ((Q : ℤ) * k) := by
    push_cast
    ring
  have e4 : ((4 * Q : ℕ) : ℤ) = 4 * (Q : ℤ) := by push_cast; ring
  exact cone_stopped_reading (n := n) hn hk hQ hL i j sv hsv i₀ hi₀
    (⟨(uc, 0), hinc⟩ : BoxSite L L (famRho Q k) (famRho Q k + 1))
    (⟨(ue, 0), hine⟩ : BoxSite L L (famRho Q k) (famRho Q k + 1)) hsite
    (by
      show |(flatCoord uc).1| ≤ _
      rw [huc, e21, abs_le]
      constructor <;> linarith)
    (by
      show |(flatCoord uc).2 - (famRho Q k + 1)| ≤ _
      rw [huc, e21, hρ, abs_le]
      constructor <;> linarith)
    (by
      show |(flatCoord ue).1| + _ ≤ _
      rw [hue, e4, hρ]
      have : |X| ≤ 13000 * ((Q : ℤ) * k) := by
        rw [abs_le]
        constructor <;> linarith
      linarith)
    (by
      show |(flatCoord ue).2 - (famRho Q k + 1)| + _ ≤ _
      rw [hue, e4, hρ]
      have : |Y - (32000 * ((Q : ℤ) * k) + 1)| ≤ 21000 * ((Q : ℤ) * k) := by
        rw [abs_le]
        constructor <;> linarith
      linarith) e

end Run

end CSD.RecordLayer

end
