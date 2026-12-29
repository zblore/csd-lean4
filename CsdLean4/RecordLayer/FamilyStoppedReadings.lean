/-
Copyright (c) 2026 Zayn Blore. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zayn Blore
-/
module

public import CsdLean4.RecordLayer.FamilyMovingStoppedReading
public import CsdLean4.RecordLayer.UnifiedTorusFamilyLimit

/-!
# The charts' twenty readings, each stopped by a record

**Category:** 7-SigmaLayer (the record layer). BACKLOG #448 (SP2, item (b): a reading
triggered by a record, for the charts' twenty readings), #447. Assumptions UA-18 (c′),
UA-20, UA-22 (d), UA-25; no new assumption.

`torus_family_counts_readings` (UD-346) takes the family's twenty tick counts at flow times
chosen in eight windows. Here each of the twenty clocks is read by a pointer that a detector
pointer switches off when the messenger arrives, and the counts so recorded give the same
four groups of readings within `52 Q`. So every theorem of the family that starts from
`FamilyReadingsNear` (the charts, the fitting points, the velocity read, the interval, the
limits) holds for readings that a record has stopped.

* `famStopLead1`, `famStopWin1`, `famStopLead2`, `famStopWin2` — each moving clock's lead and
  window;
* `famStopB_le` — the bound on a stopped moving count is at most `13` for these;
* `MovStopWindow`, `RestStopWindow`, `FamilyStopWindows` — the stretches of flow time on which
  the stopped counts are stated;
* `famMovStart`, `famRestStart` — the prepared starts;
* `FamilyStopFacts` — the twenty triples of recorded facts;
* ★★★ `torus_family_stopped_readings` — **for every member of the family there are twenty
  open sets of starts, each around its prepared start, such that from any starts in them and
  at any flow times in the twenty stretches there are counts with: in each run "the detector
  pointer counted `0`", "it counted `1`" and "the reading pointer counted `n`" recorded facts;
  and the four groups of readings within `52 Q` of the configuration's distances
  (`FamilyReadingsNear`).**

## Exact scope

* **Twenty arenas, twenty runs**, as in UD-346; each now has three pointers and a term between
  two of them. They are not joined into one arena.
* **The stretches are short** (`T/(10 W k)` after the arrival's window) and are stated in the
  flow time: what a record adds is that the count read there no longer changes and that the
  arrival is itself a recorded fact of the run. After the stretch the detector pointer is not
  bounded here.
* **The second event's messengers** are prepared at the family's later starts, read through
  the translated place map, as in UD-345.
* **Supplied:** the detectors' strengths, each moving clock's lead and window, the places and
  offsets (the fabric's, UA-25).
* **Open sets with no radius**; the sets for the resting group's two events are the same.

References: `specs/BACKLOG.md` #448, #447; `specs/operational-spacetime-architecture.md`
(§10, SP2 task 3); `specs/unified-record-spacetime-plan.md` (UA-18, UA-20, UA-22, UA-25,
UD-343 to UD-346, UD-390, UD-520 to UD-522); `RecordLayer/FamilyRestStoppedReading.lean`
(`torus_family_rest_stopped_reading`); `RecordLayer/FamilyMovingStoppedReading.lean`
(`torus_family_moving_stopped_reading`); `RecordLayer/UnifiedTorusFamilyLimit.lean`
(`FamilyReadingsNear`, `torus_family_counts_readings`); `specs/future-work.md`.
-/

@[expose] public section

noncomputable section

open CSD.SigmaLayer
open CSD.CV CSD.LF4 CSD.LF2 Projectivization Matrix.UnitaryGroup MeasureTheory NormedSpace Set
open scoped Manifold ContDiff Matrix Matrix.Norms.L2Operator LinearAlgebra.Projectivization
open scoped Topology Kronecker RealInnerProductSpace

namespace CSD.RecordLayer

/-! ### Each moving clock's lead and window -/

/-- The leads of the four moving clocks at the first event. -/
def famStopLead1 : Fin 4 → ℕ := ![2200, 5500, 5500, 3650]

/-- The windows of the four moving clocks at the first event. -/
def famStopWin1 : Fin 4 → ℕ := ![12600, 31500, 31500, 21000]

/-- The leads of the four moving clocks at the second event. -/
def famStopLead2 : Fin 4 → ℕ := ![2700, 6800, 6800, 4550]

/-- The windows of the four moving clocks at the second event. -/
def famStopWin2 : Fin 4 → ℕ := ![16250, 40600, 40600, 27100]

/-- **The bound on a stopped moving count** is at most `13` when the lead is at most `9/5` and
the window at most `8/25`, in units of `Q`. -/
theorem famStopB_le {τ D W : ℝ} (hτ0 : 0 ≤ τ) (hτ : τ ≤ 6144) (hD : 0 < D) (hW : 0 < W)
    (h1 : τ / D ≤ 9 / 5) (h2 : τ / W ≤ 8 / 25) : famStopB τ D W ≤ 13 := by
  have hπ := Real.pi_lt_d2
  have e1 : famStopB τ D W
      = 2 * Real.pi * (99 / 10 * (τ / D + τ / W) + 7 / 2) / 16 + 4 / 5 * (τ / D) + τ / 10 ^ 6 := by
    unfold famStopB
    ring
  have a0 : 0 ≤ τ / D := div_nonneg hτ0 hD.le
  have b0 : 0 ≤ τ / W := div_nonneg hτ0 hW.le
  have hX : 99 / 10 * (τ / D + τ / W) + 7 / 2 ≤ 99 / 10 * (9 / 5 + 8 / 25) + 7 / 2 := by linarith
  have hX0 : 0 ≤ 99 / 10 * (τ / D + τ / W) + 7 / 2 := by linarith
  have hp := mul_le_mul hπ.le hX hX0 (by norm_num : (0 : ℝ) ≤ 3.15)
  rw [e1]
  linarith

/-! ### The stretches of flow time, the starts, the facts -/

/-- The stretch on which a stopped moving count is stated: from the end of the arrival's
window, for a tenth of it. -/
def MovStopWindow (Q k τ W : ℕ) (t : ℝ) : Prop :=
  (τ : ℝ) * Q * k + (τ : ℝ) * Q * k / (W * k) ≤ t
    ∧ t ≤ (τ : ℝ) * Q * k + 11 / 10 * ((τ : ℝ) * Q * k / (W * k))

/-- The stretch on which a stopped resting count is stated. -/
def RestStopWindow (Q k τ : ℕ) (t : ℝ) : Prop :=
  (τ : ℝ) * Q * k + (τ : ℝ) * Q * k / (46000 * k) ≤ t
    ∧ t ≤ (τ : ℝ) * Q * k + 11 / 10 * ((τ : ℝ) * Q * k / (46000 * k))

/-- **The twenty stretches** of one member of the family. -/
def FamilyStopWindows (Q k : ℕ) (t₁ t₂ s₁ s₂ : Fin 4 → ℝ) (tE₁ tE₂ sF₁ sF₂ : ℝ) : Prop :=
  (∀ j, MovStopWindow Q k 3840 (famStopWin1 j) (t₁ j)) ∧ MovStopWindow Q k 5120 17500 tE₁
    ∧ (∀ j, MovStopWindow Q k 4800 (famStopWin2 j) (t₂ j)) ∧ MovStopWindow Q k 6080 21500 tE₂
    ∧ (∀ j, RestStopWindow Q k 6144 (s₁ j)) ∧ RestStopWindow Q k 5120 sF₁
    ∧ (∀ j, RestStopWindow Q k 6144 (s₂ j)) ∧ RestStopWindow Q k 5120 sF₂

section Family

variable {L : ℕ} [NeZero L] {Q k : ℕ} (hk : 1 ≤ k) (hQ : 10 ^ 40 * k ^ 8 ≤ Q)
  (hL : L = 65536 * Q * k)

/-- The prepared start of a moving clock's run with the messenger `j`. -/
def famMovStart {b : ℕ} (e₂ : MsgIdx L × ChartIdx L ≃ Fin (b + 1)) (j : Fin 4) : TriSigma b :=
  stopStart e₂ (prodRay (Projectivization.mk ℂ (famVec L Q k j) (famVec_ne_zero hk hQ hL j))
    (famDevRay hk hQ hL))

/-- The prepared start of a resting clock's run with the messenger `j`. -/
def famRestStart {a : ℕ} (e₁ : ClkIdx L ≃ Fin (a + 1)) (j : Fin 4) : TriSigma a :=
  stopStart e₁ (prodRay (Projectivization.mk ℂ (famVec L Q k j) (famVec_ne_zero hk hQ hL j))
    tickRay)

end Family

set_option synthInstance.maxSize 4096 in
/-- **The twenty triples of recorded facts** of one member of the family: for each clock, in
its own run, "the detector pointer counted `0`", "it counted `1`" and "the reading pointer
counted `n`" (`MovStopFacts`, `RestStopFacts`); the second event's messengers prepared at the
later starts. -/
def FamilyStopFacts (L Q k : ℕ) {a b : ℕ} (e₁ : ClkIdx L ≃ Fin (a + 1))
    (e₂ : MsgIdx L × ChartIdx L ≃ Fin (b + 1)) (z₁ z₂ : Fin 4 → TriSigma b)
    (zE₁ zE₂ : TriSigma b) (y₁ y₂ : Fin 4 → TriSigma a) (yF₁ yF₂ : TriSigma a)
    (t₁ t₂ s₁ s₂ : Fin 4 → ℝ) (tE₁ tE₂ sF₁ sF₂ : ℝ) (N₁ N₂ M₁ M₂ : Fin 4 → ℕ)
    (NE₁ NE₂ MF₁ MF₂ : ℕ) : Prop :=
  (∀ j, MovStopFacts L Q k 3840 (famStopLead1 j) (famStopWin1 j) Prod.fst
      (famMovSite L Q k (fun l => 1024 * recC j l)) e₂ (z₁ j) (t₁ j) (N₁ j))
    ∧ MovStopFacts L Q k 5120 2900 17500 Prod.fst
      (famMovSite L Q k (![8192, 0, 0] : Fin 3 → ℤ)) e₂ zE₁ tE₁ NE₁
    ∧ (∀ j, MovStopFacts L Q k 4800 (famStopLead2 j) (famStopWin2 j)
      (fun p : MsgIdx L => p.1 + famLaterStart L Q k j)
      (famMovSite L Q k (fun l => 1024 * recC j l)) e₂ (z₂ j) (t₂ j) (N₂ j))
    ∧ MovStopFacts L Q k 6080 3400 21500 (fun p : MsgIdx L => p.1 + famMovLaterStart L Q k)
      (famMovSite L Q k (![8192, 0, 0] : Fin 3 → ℤ)) e₂ zE₂ tE₂ NE₂
    ∧ (∀ j, RestStopFacts L Q k 6144 Prod.fst (famSite L Q k (fun l => 8192 * isoDir j l)) e₁
      (y₁ j) (s₁ j) (M₁ j))
    ∧ RestStopFacts L Q k 5120 Prod.fst (famSite L Q k (![20480, 0, 0] : Fin 3 → ℕ)) e₁ yF₁
      sF₁ MF₁
    ∧ (∀ j, RestStopFacts L Q k 6144 (fun p : MsgIdx L => p.1 + famLaterStart L Q k j)
      (famRestLaterSite L Q k j) e₁ (y₂ j) (s₂ j) (M₂ j))
    ∧ RestStopFacts L Q k 5120 (fun p : MsgIdx L => p.1 + famLaterStart L Q k 0)
      (famMeetLaterSite L Q k) e₁ yF₂ sF₂ MF₂

section Main

variable {L : ℕ} [NeZero L]

set_option maxHeartbeats 6400000 in
set_option synthInstance.maxSize 4096 in
/-- ★★★ **The charts' twenty readings, each stopped by a record.** For `k ≥ 1`,
`Q ≥ 10⁴⁰ k⁸`, `L = 65536 Q k`: the family's two groups of five clocks at the two events, each
clock with its messenger in an arena of its own with a detector pointer and a reading pointer.
There are twenty open sets of starts, each around its prepared start, such that from any
starts in them and at any flow times in the twenty stretches (`FamilyStopWindows`) there are
counts for which every clock's three facts are recorded in its run (`FamilyStopFacts`) and
the four groups of readings are within `52 Q` of the configuration's distances
(`FamilyReadingsNear`). -/
theorem torus_family_stopped_readings {Q k : ℕ} (hk : 1 ≤ k) (hQ : 10 ^ 40 * k ^ 8 ≤ Q)
    (hL : L = 65536 * Q * k) {a b : ℕ} (e₁ : ClkIdx L ≃ Fin (a + 1))
    (e₂ : MsgIdx L × ChartIdx L ≃ Fin (b + 1)) :
    ∃ (U₁ U₂ : Fin 4 → Set (TriSigma b)) (UE₁ UE₂ : Set (TriSigma b))
      (V₁ V₂ : Fin 4 → Set (TriSigma a)) (VF₁ VF₂ : Set (TriSigma a)),
      (∀ j, IsOpen (U₁ j) ∧ famMovStart hk hQ hL e₂ j ∈ U₁ j)
      ∧ (IsOpen UE₁ ∧ famMovStart hk hQ hL e₂ 0 ∈ UE₁)
      ∧ (∀ j, IsOpen (U₂ j) ∧ famMovStart hk hQ hL e₂ j ∈ U₂ j)
      ∧ (IsOpen UE₂ ∧ famMovStart hk hQ hL e₂ 0 ∈ UE₂)
      ∧ (∀ j, IsOpen (V₁ j) ∧ famRestStart hk hQ hL e₁ j ∈ V₁ j)
      ∧ (IsOpen VF₁ ∧ famRestStart hk hQ hL e₁ 0 ∈ VF₁)
      ∧ (∀ j, IsOpen (V₂ j) ∧ famRestStart hk hQ hL e₁ j ∈ V₂ j)
      ∧ (IsOpen VF₂ ∧ famRestStart hk hQ hL e₁ 0 ∈ VF₂)
      ∧ ∀ (z₁ z₂ : Fin 4 → TriSigma b) (zE₁ zE₂ : TriSigma b) (y₁ y₂ : Fin 4 → TriSigma a)
          (yF₁ yF₂ : TriSigma a) (t₁ t₂ s₁ s₂ : Fin 4 → ℝ) (tE₁ tE₂ sF₁ sF₂ : ℝ),
          (∀ j, z₁ j ∈ U₁ j) → zE₁ ∈ UE₁ → (∀ j, z₂ j ∈ U₂ j) → zE₂ ∈ UE₂ →
          (∀ j, y₁ j ∈ V₁ j) → yF₁ ∈ VF₁ → (∀ j, y₂ j ∈ V₂ j) → yF₂ ∈ VF₂ →
          FamilyStopWindows Q k t₁ t₂ s₁ s₂ tE₁ tE₂ sF₁ sF₂ →
          ∃ (N₁ N₂ M₁ M₂ : Fin 4 → ℕ) (NE₁ NE₂ MF₁ MF₂ : ℕ),
            FamilyStopFacts L Q k e₁ e₂ z₁ z₂ zE₁ zE₂ y₁ y₂ yF₁ yF₂ t₁ t₂ s₁ s₂ tE₁ tE₂ sF₁ sF₂
                N₁ N₂ M₁ M₂ NE₁ NE₂ MF₁ MF₂
              ∧ FamilyReadingsNear Q k N₁ N₂ M₁ M₂ NE₁ NE₂ MF₁ MF₂ := by
  have hQ0 : (0 : ℝ) < Q := one_Q_pos hk hQ
  -- the moving group, first event
  have hrec1 : ∀ j l, famRelV j l * ((3840 : ℕ) : ℝ) = (((1024 * recC j l : ℤ)) : ℝ) := by
    intro j l
    fin_cases j <;> fin_cases l <;> norm_num [famRelV, recC, isoDir]
  have A1 := fun j : Fin 4 => torus_family_moving_stopped_reading (L := L) (τ := 3840)
    (D := famStopLead1 j) (W := famStopWin1 j) hk hQ hL j (fun l => 1024 * recC j l)
    (by norm_num) (by norm_num) (hrec1 j)
    (fun l => by fin_cases j <;> fin_cases l <;> norm_num [recC, isoDir, famStopWin1])
    (recAx j) (by fin_cases j <;> norm_num [recC, recAx, isoDir])
    (by fin_cases j <;> decide) (by fin_cases j <;> decide) (by fin_cases j <;> decide)
    (by fin_cases j <;> decide) (by fin_cases j <;> decide)
    (by fin_cases j <;> norm_num [recC, recAx, isoDir, famStopLead1]) e₂
  choose U₁ hU₁o hU₁m hU₁ using A1
  have hB1 : ∀ j : Fin 4, famStopB ((3840 : ℕ) : ℝ) ((famStopLead1 j : ℕ) : ℝ)
      ((famStopWin1 j : ℕ) : ℝ) ≤ 13 := fun j =>
    famStopB_le (by norm_num) (by norm_num) (by fin_cases j <;> norm_num [famStopLead1])
      (by fin_cases j <;> norm_num [famStopWin1])
      (by fin_cases j <;> norm_num [famStopLead1])
      (by fin_cases j <;> norm_num [famStopWin1])
  have hE8 : ∀ l, famRelV 0 l * ((5120 : ℕ) : ℝ)
      = (((![8192, 0, 0] : Fin 3 → ℤ) l : ℤ) : ℝ) := by
    intro l
    fin_cases l <;> norm_num [famRelV, isoDir]
  obtain ⟨UE₁, hUE₁o, hUE₁m, hUE₁⟩ := torus_family_moving_stopped_reading (L := L) (τ := 5120)
    (D := 2900) (W := 17500) hk hQ hL 0 (![8192, 0, 0] : Fin 3 → ℤ) (by norm_num)
    (by norm_num) hE8 (fun l => by fin_cases l <;> norm_num) 0 (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) e₂
  have hBE1 : famStopB ((5120 : ℕ) : ℝ) ((2900 : ℕ) : ℝ) ((17500 : ℕ) : ℝ) ≤ 13 :=
    famStopB_le (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num)
  -- the moving group, second event
  have hrec2 : ∀ j l, famRelV j l * ((4800 : ℕ) : ℝ) = (((1280 * recC j l : ℤ)) : ℝ) := by
    intro j l
    fin_cases j <;> fin_cases l <;> norm_num [famRelV, recC, isoDir]
  have A2 := fun j : Fin 4 => torus_family_moving_stopped_reading (L := L) (τ := 4800)
    (D := famStopLead2 j) (W := famStopWin2 j) hk hQ hL j (fun l => 1280 * recC j l)
    (by norm_num) (by norm_num) (hrec2 j)
    (fun l => by fin_cases j <;> fin_cases l <;> norm_num [recC, isoDir, famStopWin2])
    (recAx j) (by fin_cases j <;> norm_num [recC, recAx, isoDir])
    (by fin_cases j <;> decide) (by fin_cases j <;> decide) (by fin_cases j <;> decide)
    (by fin_cases j <;> decide) (by fin_cases j <;> decide)
    (by fin_cases j <;> norm_num [recC, recAx, isoDir, famStopLead2]) e₂
  choose U₂ hU₂o hU₂m hU₂ using A2
  have hB2 : ∀ j : Fin 4, famStopB ((4800 : ℕ) : ℝ) ((famStopLead2 j : ℕ) : ℝ)
      ((famStopWin2 j : ℕ) : ℝ) ≤ 13 := fun j =>
    famStopB_le (by norm_num) (by norm_num) (by fin_cases j <;> norm_num [famStopLead2])
      (by fin_cases j <;> norm_num [famStopWin2])
      (by fin_cases j <;> norm_num [famStopLead2])
      (by fin_cases j <;> norm_num [famStopWin2])
  have hE9 : ∀ l, famRelV 0 l * ((6080 : ℕ) : ℝ)
      = (((![9728, 0, 0] : Fin 3 → ℤ) l : ℤ) : ℝ) := by
    intro l
    fin_cases l <;> norm_num [famRelV, isoDir]
  obtain ⟨UE₂, hUE₂o, hUE₂m, hUE₂⟩ := torus_family_moving_stopped_reading (L := L) (τ := 6080)
    (D := 3400) (W := 21500) hk hQ hL 0 (![9728, 0, 0] : Fin 3 → ℤ) (by norm_num)
    (by norm_num) hE9 (fun l => by fin_cases l <;> norm_num) 0 (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) e₂
  have hBE2 : famStopB ((6080 : ℕ) : ℝ) ((3400 : ℕ) : ℝ) ((21500 : ℕ) : ℝ) ≤ 13 :=
    famStopB_le (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num)
  -- the resting group
  have B1 := fun j : Fin 4 => torus_family_rest_stopped_reading (L := L) (τ := 6144) hk hQ hL j
    (fun l => 8192 * isoDir j l) (fun l => by ring) le_rfl
    ((![0, 1, 2, 0] : Fin 4 → Fin 3) j) (by fin_cases j <;> decide) e₁
  choose V₁ hV₁o hV₁m hV₁ using B1
  obtain ⟨VF₁, hVF₁o, hVF₁m, hVF₁⟩ := torus_family_rest_stopped_reading (L := L) (τ := 5120)
    hk hQ hL 0 (![20480, 0, 0] : Fin 3 → ℕ) (fun l => by fin_cases l <;> decide) (by norm_num)
    0 (by decide) e₁
  refine ⟨U₁, U₂, UE₁, UE₂, V₁, V₁, VF₁, VF₁, fun j => ⟨hU₁o j, hU₁m j⟩, ⟨hUE₁o, hUE₁m⟩,
    fun j => ⟨hU₂o j, hU₂m j⟩, ⟨hUE₂o, hUE₂m⟩, fun j => ⟨hV₁o j, hV₁m j⟩, ⟨hVF₁o, hVF₁m⟩,
    fun j => ⟨hV₁o j, hV₁m j⟩, ⟨hVF₁o, hVF₁m⟩, ?_⟩
  intro z₁ z₂ zE₁ zE₂ y₁ y₂ yF₁ yF₂ t₁ t₂ s₁ s₂ tE₁ tE₂ sF₁ sF₂ hz₁ hzE₁ hz₂ hzE₂ hy₁ hyF₁ hy₂
    hyF₂ hw
  obtain ⟨hw1, hwE1, hw2, hwE2, hw3, hwF3, hw4, hwF4⟩ := hw
  choose N₁ hN₁ using fun j => hU₁ j (z₁ j) (hz₁ j) (t₁ j) (hw1 j).1 (hw1 j).2
  obtain ⟨NE₁, hNE₁⟩ := hUE₁ zE₁ hzE₁ tE₁ hwE1.1 hwE1.2
  choose N₂ hN₂ using fun j => hU₂ j (z₂ j) (hz₂ j) (t₂ j) (hw2 j).1 (hw2 j).2
  obtain ⟨NE₂, hNE₂⟩ := hUE₂ zE₂ hzE₂ tE₂ hwE2.1 hwE2.2
  choose M₁ hM₁ using fun j => hV₁ j (y₁ j) (hy₁ j) (s₁ j) (hw3 j).1 (hw3 j).2
  obtain ⟨MF₁, hMF₁⟩ := hVF₁ yF₁ hyF₁ sF₁ hwF3.1 hwF3.2
  choose M₂ hM₂ using fun j => hV₁ j (y₂ j) (hy₂ j) (s₂ j) (hw4 j).1 (hw4 j).2
  obtain ⟨MF₂, hMF₂⟩ := hVF₁ yF₂ hyF₂ sF₂ hwF4.1 hwF4.2
  -- the readings
  have hr1 : ∀ (j : Fin 4) (c₀ : ℝ),
      |movReading ((Q : ℝ) * k) ((N₁ j : ℝ) * (2 * Real.pi / (16 / (Q : ℝ)))) c₀
        - (16 / 5 * (((3840 : ℕ) : ℝ) * Q * k) - 3 / 4 * c₀ * (1024 * ((Q : ℝ) * k)))|
        ≤ 52 * Q := fun j c₀ => family_stop_reading_le hQ0 c₀ (hB1 j) (hN₁ j).2
  have hrE1 : |movReading ((Q : ℝ) * k) ((NE₁ : ℝ) * (2 * Real.pi / (16 / (Q : ℝ)))) 8
      - (16 / 5 * (((5120 : ℕ) : ℝ) * Q * k) - 3 / 4 * 8 * (1024 * ((Q : ℝ) * k)))| ≤ 52 * Q :=
    family_stop_reading_le hQ0 8 hBE1 hNE₁.2
  have hr2 : ∀ (j : Fin 4) (c₀ : ℝ),
      |movReading ((Q : ℝ) * k) ((N₂ j : ℝ) * (2 * Real.pi / (16 / (Q : ℝ)))) c₀
        - (16 / 5 * (((4800 : ℕ) : ℝ) * Q * k) - 3 / 4 * c₀ * (1024 * ((Q : ℝ) * k)))|
        ≤ 52 * Q := fun j c₀ => family_stop_reading_le hQ0 c₀ (hB2 j) (hN₂ j).2
  have hrE2 : |movReading ((Q : ℝ) * k) ((NE₂ : ℝ) * (2 * Real.pi / (16 / (Q : ℝ)))) 8
      - (16 / 5 * (((6080 : ℕ) : ℝ) * Q * k) - 3 / 4 * 8 * (1024 * ((Q : ℝ) * k)))| ≤ 52 * Q :=
    family_stop_reading_le hQ0 8 hBE2 hNE₂.2
  have hs1 : ∀ j, |restReading Q (M₁ j) - 4 * (((6144 : ℕ) : ℝ) * Q * k)| ≤ 52 * Q :=
    fun j => (hM₁ j).2.trans (by linarith)
  have hsF1 : |restReading Q MF₁ - 4 * (((5120 : ℕ) : ℝ) * Q * k)| ≤ 52 * Q :=
    hMF₁.2.trans (by linarith)
  have hs2 : ∀ j, |restReading Q (M₂ j) - 4 * (((6144 : ℕ) : ℝ) * Q * k)| ≤ 52 * Q :=
    fun j => (hM₂ j).2.trans (by linarith)
  have hsF2 : |restReading Q MF₂ - 4 * (((5120 : ℕ) : ℝ) * Q * k)| ≤ 52 * Q :=
    hMF₂.2.trans (by linarith)
  have hn1 : FiveReadingsNear
      ![movReading ((Q : ℝ) * k) ((N₁ 0 : ℝ) * (2 * Real.pi / (16 / (Q : ℝ)))) 6,
        movReading ((Q : ℝ) * k) ((N₁ 1 : ℝ) * (2 * Real.pi / (16 / (Q : ℝ)))) (-9),
        movReading ((Q : ℝ) * k) ((N₁ 2 : ℝ) * (2 * Real.pi / (16 / (Q : ℝ)))) (-9),
        movReading ((Q : ℝ) * k) ((N₁ 3 : ℝ) * (2 * Real.pi / (16 / (Q : ℝ)))) 1,
        movReading ((Q : ℝ) * k) ((NE₁ : ℝ) * (2 * Real.pi / (16 / (Q : ℝ)))) 8]
      (movDists ((Q : ℝ) * k)) (0) (52 * Q) := by
    intro i
    fin_cases i
    · exact (show |movReading ((Q : ℝ) * k) ((N₁ 0 : ℝ) * (2 * Real.pi / (16 / (Q : ℝ)))) 6
          - 0 - 1024 * ((Q : ℝ) * k) * (15 / 2)| ≤ 52 * Q by
        convert hr1 0 6 using 2
        push_cast
        ring)
    · exact (show |movReading ((Q : ℝ) * k) ((N₁ 1 : ℝ) * (2 * Real.pi / (16 / (Q : ℝ)))) (-9)
          - 0 - 1024 * ((Q : ℝ) * k) * (75 / 4)| ≤ 52 * Q by
        convert hr1 1 (-9) using 2
        push_cast
        ring)
    · exact (show |movReading ((Q : ℝ) * k) ((N₁ 2 : ℝ) * (2 * Real.pi / (16 / (Q : ℝ)))) (-9)
          - 0 - 1024 * ((Q : ℝ) * k) * (75 / 4)| ≤ 52 * Q by
        convert hr1 2 (-9) using 2
        push_cast
        ring)
    · exact (show |movReading ((Q : ℝ) * k) ((N₁ 3 : ℝ) * (2 * Real.pi / (16 / (Q : ℝ)))) 1
          - 0 - 1024 * ((Q : ℝ) * k) * (45 / 4)| ≤ 52 * Q by
        convert hr1 3 1 using 2
        push_cast
        ring)
    · exact (show |movReading ((Q : ℝ) * k) ((NE₁ : ℝ) * (2 * Real.pi / (16 / (Q : ℝ)))) 8
          - 0 - 1024 * ((Q : ℝ) * k) * 10| ≤ 52 * Q by
        convert hrE1 using 2
        push_cast
        ring)
  have hn2 : FiveReadingsNear
      ![movReading ((Q : ℝ) * k) ((N₂ 0 : ℝ) * (2 * Real.pi / (16 / (Q : ℝ)))) 6,
        movReading ((Q : ℝ) * k) ((N₂ 1 : ℝ) * (2 * Real.pi / (16 / (Q : ℝ)))) (-9),
        movReading ((Q : ℝ) * k) ((N₂ 2 : ℝ) * (2 * Real.pi / (16 / (Q : ℝ)))) (-9),
        movReading ((Q : ℝ) * k) ((N₂ 3 : ℝ) * (2 * Real.pi / (16 / (Q : ℝ)))) 1,
        movReading ((Q : ℝ) * k) ((NE₂ : ℝ) * (2 * Real.pi / (16 / (Q : ℝ)))) 8]
      (movDists ((Q : ℝ) * k)) (3072 * ((Q : ℝ) * k)) (52 * Q) := by
    intro i
    fin_cases i
    · exact (show |movReading ((Q : ℝ) * k) ((N₂ 0 : ℝ) * (2 * Real.pi / (16 / (Q : ℝ)))) 6
          - 3072 * ((Q : ℝ) * k) - 1024 * ((Q : ℝ) * k) * (15 / 2)| ≤ 52 * Q by
        convert hr2 0 6 using 2
        push_cast
        ring)
    · exact (show |movReading ((Q : ℝ) * k) ((N₂ 1 : ℝ) * (2 * Real.pi / (16 / (Q : ℝ)))) (-9)
          - 3072 * ((Q : ℝ) * k) - 1024 * ((Q : ℝ) * k) * (75 / 4)| ≤ 52 * Q by
        convert hr2 1 (-9) using 2
        push_cast
        ring)
    · exact (show |movReading ((Q : ℝ) * k) ((N₂ 2 : ℝ) * (2 * Real.pi / (16 / (Q : ℝ)))) (-9)
          - 3072 * ((Q : ℝ) * k) - 1024 * ((Q : ℝ) * k) * (75 / 4)| ≤ 52 * Q by
        convert hr2 2 (-9) using 2
        push_cast
        ring)
    · exact (show |movReading ((Q : ℝ) * k) ((N₂ 3 : ℝ) * (2 * Real.pi / (16 / (Q : ℝ)))) 1
          - 3072 * ((Q : ℝ) * k) - 1024 * ((Q : ℝ) * k) * (45 / 4)| ≤ 52 * Q by
        convert hr2 3 1 using 2
        push_cast
        ring)
    · exact (show |movReading ((Q : ℝ) * k) ((NE₂ : ℝ) * (2 * Real.pi / (16 / (Q : ℝ)))) 8
          - 3072 * ((Q : ℝ) * k) - 1024 * ((Q : ℝ) * k) * 10| ≤ 52 * Q by
        convert hrE2 using 2
        push_cast
        ring)
  have hn3 : FiveReadingsNear ![restReading Q (M₁ 0), restReading Q (M₁ 1),
      restReading Q (M₁ 2), restReading Q (M₁ 3), restReading Q MF₁]
      (restDistsFirst ((Q : ℝ) * k)) (0) (52 * Q) := by
    intro i
    fin_cases i
    · exact (show |restReading Q (M₁ 0) - 0
          - 1024 * ((Q : ℝ) * k) * 24| ≤ 52 * Q by
        convert hs1 0 using 2
        push_cast
        ring)
    · exact (show |restReading Q (M₁ 1) - 0
          - 1024 * ((Q : ℝ) * k) * 24| ≤ 52 * Q by
        convert hs1 1 using 2
        push_cast
        ring)
    · exact (show |restReading Q (M₁ 2) - 0
          - 1024 * ((Q : ℝ) * k) * 24| ≤ 52 * Q by
        convert hs1 2 using 2
        push_cast
        ring)
    · exact (show |restReading Q (M₁ 3) - 0
          - 1024 * ((Q : ℝ) * k) * 24| ≤ 52 * Q by
        convert hs1 3 using 2
        push_cast
        ring)
    · exact (show |restReading Q MF₁ - 0
          - 1024 * ((Q : ℝ) * k) * 20| ≤ 52 * Q by
        convert hsF1 using 2
        push_cast
        ring)
  have hn4 : FiveReadingsNear ![restReading Q (M₂ 0), restReading Q (M₂ 1),
      restReading Q (M₂ 2), restReading Q (M₂ 3), restReading Q MF₂]
      (restDistsSecond ((Q : ℝ) * k)) (3840 * ((Q : ℝ) * k)) (52 * Q) := by
    intro i
    fin_cases i
    · exact (show |restReading Q (M₂ 0) - 3840 * ((Q : ℝ) * k)
          - 1024 * ((Q : ℝ) * k) * (81 / 4)| ≤ 52 * Q by
        convert hs2 0 using 2
        push_cast
        ring)
    · exact (show |restReading Q (M₂ 1) - 3840 * ((Q : ℝ) * k)
          - 1024 * ((Q : ℝ) * k) * (81 / 4)| ≤ 52 * Q by
        convert hs2 1 using 2
        push_cast
        ring)
    · exact (show |restReading Q (M₂ 2) - 3840 * ((Q : ℝ) * k)
          - 1024 * ((Q : ℝ) * k) * (81 / 4)| ≤ 52 * Q by
        convert hs2 2 using 2
        push_cast
        ring)
    · exact (show |restReading Q (M₂ 3) - 3840 * ((Q : ℝ) * k)
          - 1024 * ((Q : ℝ) * k) * (81 / 4)| ≤ 52 * Q by
        convert hs2 3 using 2
        push_cast
        ring)
    · exact (show |restReading Q MF₂ - 3840 * ((Q : ℝ) * k)
          - 1024 * ((Q : ℝ) * k) * (65 / 4)| ≤ 52 * Q by
        convert hsF2 using 2
        push_cast
        ring)
  refine ⟨N₁, N₂, M₁, M₂, NE₁, NE₂, MF₁, MF₂, ?_, ?_⟩
  · unfold FamilyStopFacts
    exact ⟨fun j => (hN₁ j).1, hNE₁.1,
      fun j => (movStopFacts_translate Q k 4800 (famStopLead2 j) (famStopWin2 j)
        (c := famMovSite L Q k (fun l => 1280 * recC j l))
        (c' := famMovSite L Q k (fun l => 1024 * recC j l)) (s := famLaterStart L Q k j)
        (by simp [famLaterStart]) e₂ (z₂ j) (t₂ j) (N₂ j)).2 (hN₂ j).1,
      (movStopFacts_translate Q k 6080 3400 21500
        (c := famMovSite L Q k (![9728, 0, 0] : Fin 3 → ℤ))
        (c' := famMovSite L Q k (![8192, 0, 0] : Fin 3 → ℤ)) (s := famMovLaterStart L Q k)
        (by simp [famMovLaterStart]) e₂ zE₂ tE₂ NE₂).2 hNE₂.1,
      fun j => (hM₁ j).1, hMF₁.1,
      fun j => (restStopFacts_translate Q k 6144 (famSite L Q k (fun l => 8192 * isoDir j l))
        (famLaterStart L Q k j) e₁ (y₂ j) (s₂ j) (M₂ j)).2 (hM₂ j).1,
      (restStopFacts_translate Q k 5120 (famSite L Q k (![20480, 0, 0] : Fin 3 → ℕ))
        (famLaterStart L Q k 0) e₁ yF₂ sF₂ MF₂).2 hMF₂.1⟩
  · unfold FamilyReadingsNear
    exact ⟨hn1, hn2, hn3, hn4⟩

end Main

end CSD.RecordLayer

end
