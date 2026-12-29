/-
Copyright (c) 2026 Zayn Blore. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zayn Blore
-/
module

public import CsdLean4.RecordLayer.ConeCoordinateReading
public import CsdLean4.RecordLayer.ConeRecordedHolonomy

/-!
# A holonomy other than the identity, from clock and pointer histories

**Category:** 7-SigmaLayer (the record layer). BACKLOG #448 (SP1, tasks 5 to 8; the primary
theorem `nonzero_holonomy_from_records`), #447 (RS11, node C7 of
`specs/operational-spacetime-architecture.md` §8.11). Assumptions UA-18 (c′), UA-20,
UA-22 (d), UA-25; no new assumption.

The lattice with a disclination of three quadrants, times a ring, with the family's carrier.
Each pair of neighbouring charts shares a quadrant. In each shared quadrant two events; each
event's two coordinates are read in each of the two charts, by a messenger sent along the
axis to a resting clock whose reading a detector's record stops. That is twenty-four runs,
each in its own arena of three pointers, each with the disclinated lattice's matrix as the
carrier's energy. Any three linear maps that fit the earlier chart's readings to the later
chart's, one for each shared quadrant, have a composite that is not the identity.

* `holoEvent`, `holoEventIn`, `holoSv`, `holoMsg`, `holoAxis`, `holoChart`, `coordReading`,
  `ConeStopWindow` — the configuration and the position read from two counts;
* `holoEventIn_bounds`, `holoFrame_isFrame` — the events lie where `cone_coordinate_reading`
  applies, and are a frame;
* `transition_near_quarterTurn`, `quarterTurnCLM_four`, `cone_three_holonomy_far`,
  `flat_four_holonomy_near` — a transition fitted to the readings is within `1/10` of the
  quarter turn; three such have a composite more than `1/2` from the identity, four have one
  within `1/2` of it;
* ★★★ `cone_chart_positions` — for three or four quadrants: every run's facts are recorded and
  each position is within `22 Q` of the event in the later chart, of its quarter turn in the
  earlier; `holo_sizes`;
* ★★★ `flat_control_from_records` — **the flat control (task 9)**: with four quadrants, the
  same runs, every four fitted transitions have a composite within `1/2` of the identity;
* ★★★ `nonzero_holonomy_from_records` — **for every member with `k ≥ 5`: there are box sites
  with the configuration's chart coordinates and twenty-four open sets of starts, such that
  from any starts in them, at any flow times in the stretches, there are counts for which
  every run's three facts are recorded, and every three linear maps `T₁, T₂, T₃` that fit the
  positions read in the earlier charts to those read in the later charts within `Q k` have
  `T₁ ∘ T₂ ∘ T₃ ≠ id`, and more than `1/2` from it.**

## Exact scope

* **What is derived:** the twenty-four readings, from the flow on the disclinated lattice
  (through the transfer of UD-519 from the torus's estimates), with the detectors' records;
  the positions' errors (`22 Q` on each coordinate); the conclusion about every fitted triple
  of transitions.
* **What is supplied** (register [A]/[C]): the disclinated lattice itself (a constructed
  geometry: the defect is put in by hand, as the programme says it must be called), its
  size, the clocks' and events' places in each chart's coordinates (the fabric's, UA-25),
  that each messenger travels along a chart axis, the emission at the flow time `0` (UA-7),
  the strengths and the preparations.
* **A position is the clock's coordinate less the stopped reading**, one clock for each
  coordinate. It is not a fit of several clocks' readings as on the torus family.
* **Three quadrants**; resting clocks only; twenty-four arenas, not joined; the stopped
  counts are stated on short stretches of flow time, as in UD-527.
* The holonomy is of the plane's two coordinates. The third axis and the time are not turned.

References: `specs/future-work.md` (records to spacetime); `specs/BACKLOG.md` #448, #447;
`specs/operational-spacetime-architecture.md` (§8.11, C7);
`specs/unified-record-spacetime-plan.md` (UA-18, UA-20, UA-22, UA-25, UD-483, UD-492,
UD-519, UD-527, UD-528, UD-529); `RecordLayer/ConeCoordinateReading.lean`
(`cone_coordinate_reading`); `RecordLayer/ConeRecordedHolonomy.lean`
(`cone_three_recorded_holonomy_ne_one`, `quarterTurnCLM`, `flatCoord_overlap`);
`RecordLayer/RecordedHolonomy.lean` (`IsFrame`, `transition_determined`).
-/

@[expose] public section

noncomputable section

open CSD.SigmaLayer
open CSD.CV CSD.LF4 CSD.LF2 Projectivization Matrix.UnitaryGroup MeasureTheory NormedSpace Set
open scoped Manifold ContDiff Matrix Matrix.Norms.L2Operator LinearAlgebra.Projectivization
open scoped Topology Kronecker RealInnerProductSpace

namespace CSD.RecordLayer

/-! ### The configuration -/

/-- The two events of a shared quadrant, in the later chart's coordinates:
`(12000, 12000) Q k` and `(12000, 13000) Q k`. -/
def holoEvent (Q k : ℕ) (kk : Fin 2) : ℤ × ℤ :=
  (12000 * ((Q : ℤ) * k), if kk = 0 then 12000 * ((Q : ℤ) * k) else 13000 * ((Q : ℤ) * k))

/-- An event's coordinates in the later chart (`s = false`) or the earlier (`s = true`,
the quarter turn). -/
def holoEventIn (Q k : ℕ) (s : Bool) (kk : Fin 2) : ℤ × ℤ :=
  if s then latticeTurn (holoEvent Q k kk) else holoEvent Q k kk

/-- The clock's displacement from the event, in units of `Q k`, for the axis `a`. -/
def holoSv (a : Fin 2) : Fin 3 → ℕ := if a = 0 then ![8192, 0, 0] else ![0, 8192, 0]

/-- The family's messenger for the axis `a`. -/
def holoMsg (a : Fin 2) : Fin 4 := if a = 0 then 0 else 1

/-- The axis of the torus for the axis `a` of the chart. -/
def holoAxis (a : Fin 2) : Fin 3 := if a = 0 then 0 else 1

/-- The chart of the shared quadrant `i + 1`: the later (`s = false`) is `i + 1`, the earlier
(`s = true`) is `i`. -/
def holoChart {n : ℕ} (i : ZMod n) (s : Bool) : ZMod n := if s then i else i + 1

/-- **The position read from two counts**: on each axis, the clock's coordinate less the
stopped reading. -/
def coordReading (Q k : ℕ) (p : ℤ × ℤ) (m0 m1 : ℕ) : ℝ × ℝ :=
  ((p.1 : ℝ) + 8192 * (Q : ℝ) * k - restReading Q m0,
    (p.2 : ℝ) + 8192 * (Q : ℝ) * k - restReading Q m1)

/-- The stretch of flow time on which a stopped count is stated. -/
def ConeStopWindow (Q k : ℕ) (t : ℝ) : Prop :=
  2048 * (Q : ℝ) * k + 2048 * (Q : ℝ) * k / (15100 * k) ≤ t
    ∧ t ≤ 2048 * (Q : ℝ) * k + 11 / 10 * (2048 * (Q : ℝ) * k / (15100 * k))

/-- The events lie where `cone_coordinate_reading` applies. -/
theorem holoEventIn_bounds (Q k : ℕ) (hN : (1 : ℤ) ≤ (Q : ℤ) * k) (s : Bool) (kk : Fin 2) :
    -(13000 * ((Q : ℤ) * k)) ≤ (holoEventIn Q k s kk).1
      ∧ (holoEventIn Q k s kk).1 ≤ 12000 * ((Q : ℤ) * k)
      ∧ 12000 * ((Q : ℤ) * k) ≤ (holoEventIn Q k s kk).2
      ∧ (holoEventIn Q k s kk).2 ≤ 13000 * ((Q : ℤ) * k) := by
  have key : ∃ x y : ℤ, holoEventIn Q k s kk = (x, y) ∧ -(13000 * ((Q : ℤ) * k)) ≤ x
      ∧ x ≤ 12000 * ((Q : ℤ) * k) ∧ 12000 * ((Q : ℤ) * k) ≤ y
      ∧ y ≤ 13000 * ((Q : ℤ) * k) := by
    rcases s with _ | _ <;> fin_cases kk
    · exact ⟨12000 * ((Q : ℤ) * k), 12000 * ((Q : ℤ) * k), rfl, by linarith, by linarith,
        by linarith, by linarith⟩
    · exact ⟨12000 * ((Q : ℤ) * k), 13000 * ((Q : ℤ) * k), rfl, by linarith, by linarith,
        by linarith, by linarith⟩
    · exact ⟨-(12000 * ((Q : ℤ) * k)), 12000 * ((Q : ℤ) * k), rfl, by linarith, by linarith,
        by linarith, by linarith⟩
    · exact ⟨-(13000 * ((Q : ℤ) * k)), 12000 * ((Q : ℤ) * k), rfl, by linarith, by linarith,
        by linarith, by linarith⟩
  obtain ⟨x, y, e, h1, h2, h3, h4⟩ := key
  rw [e]
  exact ⟨h1, h2, h3, h4⟩

/-- The events of a shared quadrant, as vectors of the plane. -/
def holoFrame (Q k : ℕ) (kk : Fin 2) : ℝ × ℝ :=
  (((holoEvent Q k kk).1 : ℝ), ((holoEvent Q k kk).2 : ℝ))

/-- **The two events are a frame**, with conditioning `1/(200 Q k)`. -/
theorem holoFrame_isFrame {Q k : ℕ} (hQ0 : (0 : ℝ) < Q) (hk0 : (0 : ℝ) < k) :
    IsFrame (holoFrame Q k) (1 / (200 * ((Q : ℝ) * k))) := by
  intro v
  have h0 : holoFrame Q k 0 = (12000 * ((Q : ℝ) * k), 12000 * ((Q : ℝ) * k)) := by
    unfold holoFrame holoEvent
    simp
  have h1 : holoFrame Q k 1 = (12000 * ((Q : ℝ) * k), 13000 * ((Q : ℝ) * k)) := by
    unfold holoFrame holoEvent
    simp
  refine ⟨![v.1 / (12000 * ((Q : ℝ) * k)) - (v.2 - v.1) / (1000 * ((Q : ℝ) * k)),
    (v.2 - v.1) / (1000 * ((Q : ℝ) * k))], ?_, ?_⟩
  · rw [Fin.sum_univ_two, h0, h1]
    refine Prod.ext ?_ ?_
    · simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Prod.smul_mk, smul_eq_mul,
        Prod.mk_add_mk]
      field_simp
      ring
    · simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Prod.smul_mk, smul_eq_mul,
        Prod.mk_add_mk]
      field_simp
      ring
  · rw [Fin.sum_univ_two]
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one]
    have a1 : |v.1| ≤ ‖v‖ := norm_fst_le v
    have a2 : |v.2| ≤ ‖v‖ := norm_snd_le v
    have hn : 0 ≤ ‖v‖ := norm_nonneg v
    have b1 : |v.1 / (12000 * ((Q : ℝ) * k))| ≤ ‖v‖ / (12000 * ((Q : ℝ) * k)) := by
      rw [abs_div, abs_of_pos (by positivity : (0 : ℝ) < 12000 * ((Q : ℝ) * k))]
      exact div_le_div_of_nonneg_right a1 (by positivity)
    have b2 : |(v.2 - v.1) / (1000 * ((Q : ℝ) * k))| ≤ 2 * ‖v‖ / (1000 * ((Q : ℝ) * k)) := by
      rw [abs_div, abs_of_pos (by positivity : (0 : ℝ) < 1000 * ((Q : ℝ) * k))]
      exact div_le_div_of_nonneg_right ((abs_sub _ _).trans (by linarith)) (by positivity)
    have b3 := abs_sub (v.1 / (12000 * ((Q : ℝ) * k))) ((v.2 - v.1) / (1000 * ((Q : ℝ) * k)))
    have e : ‖v‖ / (12000 * ((Q : ℝ) * k)) + 2 * ‖v‖ / (1000 * ((Q : ℝ) * k))
          + 2 * ‖v‖ / (1000 * ((Q : ℝ) * k))
        = (1 / 12000 + 4 / 1000) * (‖v‖ / ((Q : ℝ) * k)) := by
      field_simp
      ring
    have e2 : 1 / (200 * ((Q : ℝ) * k)) * ‖v‖ = 1 / 200 * (‖v‖ / ((Q : ℝ) * k)) := by
      field_simp
    have hq : 0 ≤ ‖v‖ / ((Q : ℝ) * k) := by positivity
    rw [e2]
    nlinarith

/-! ### Fitted transitions near the quarter turn -/

/-- A transition fitted to readings of a frame is near the quarter turn. -/
theorem transition_near_quarterTurn {f u w : Fin 2 → ℝ × ℝ} {κ α β η : ℝ} (hf : IsFrame f κ)
    (hκ : 0 ≤ κ) {T : ℝ × ℝ →L[ℝ] ℝ × ℝ} (hu : ∀ k, ‖u k - f k‖ ≤ α)
    (hw : ∀ k, ‖w k - quarterTurnCLM (f k)‖ ≤ β) (hfit : ∀ k, ‖w k - T (u k)‖ ≤ η)
    (hsmall : κ * α ≤ 1 / 2) (hα : 0 ≤ α) (herr : 2 * κ * (η + β + α) ≤ 1 / 10) :
    ‖T - quarterTurnCLM‖ ≤ 1 / 10 := by
  have hN1 := norm_quarterTurnCLM_le
  have hb : 2 * κ * (η + β + α * ‖quarterTurnCLM‖) ≤ 2 * κ * (η + β + α) := by
    have : α * ‖quarterTurnCLM‖ ≤ α := by
      simpa using mul_le_mul_of_nonneg_left hN1 hα
    exact mul_le_mul_of_nonneg_left (by linarith) (by linarith)
  exact ((transition_determined hf hκ hu hw hfit hsmall).trans hb).trans herr

theorem quarterTurnCLM_four :
    quarterTurnCLM.comp (quarterTurnCLM.comp (quarterTurnCLM.comp quarterTurnCLM))
      = ContinuousLinearMap.id ℝ (ℝ × ℝ) := by
  ext <;> simp [quarterTurnCLM_apply]

/-- **Three transitions near the quarter turn: the composite is more than `1/2` from the
identity.** -/
theorem cone_three_holonomy_far {T₁ T₂ T₃ : ℝ × ℝ →L[ℝ] ℝ × ℝ}
    (h1 : ‖T₁ - quarterTurnCLM‖ ≤ 1 / 10) (h2 : ‖T₂ - quarterTurnCLM‖ ≤ 1 / 10)
    (h3 : ‖T₃ - quarterTurnCLM‖ ≤ 1 / 10) :
    1 / 2 < ‖T₁.comp (T₂.comp T₃) - ContinuousLinearMap.id ℝ (ℝ × ℝ)‖ := by
  have hN0 : 0 ≤ ‖quarterTurnCLM‖ := norm_nonneg _
  have hN1 := norm_quarterTurnCLM_le
  have h := norm_comp₃_sub_le h1 h2 h3
  set Nq := ‖quarterTurnCLM‖ with hNq
  have a1 : (1 : ℝ) / 10 * (Nq + 1 / 10) * (Nq + 1 / 10) ≤ 1 / 10 * (11 / 10) * (11 / 10) :=
    mul_le_mul (mul_le_mul_of_nonneg_left (by linarith) (by norm_num)) (by linarith)
      (by linarith) (by norm_num)
  have a2 : Nq * (1 / 10) * (Nq + 1 / 10) ≤ 1 * (1 / 10) * (11 / 10) :=
    mul_le_mul (mul_le_mul_of_nonneg_right hN1 (by norm_num)) (by linarith) (by linarith)
      (by norm_num)
  have a3 : Nq * Nq * (1 / 10) ≤ 1 * 1 * (1 / 10) :=
    mul_le_mul_of_nonneg_right (mul_le_mul hN1 hN1 hN0 zero_le_one) (by norm_num)
  have hv := (ContinuousLinearMap.id ℝ (ℝ × ℝ)
    - quarterTurnCLM.comp (quarterTurnCLM.comp quarterTurnCLM)).le_opNorm ((1 : ℝ), (0 : ℝ))
  have e : (ContinuousLinearMap.id ℝ (ℝ × ℝ)
      - quarterTurnCLM.comp (quarterTurnCLM.comp quarterTurnCLM)) ((1 : ℝ), (0 : ℝ))
      = ((1 : ℝ), (1 : ℝ)) := by
    simp [quarterTurnCLM_apply]
  have n1 : ‖((1 : ℝ), (1 : ℝ))‖ = 1 := by simp [Prod.norm_def]
  have n2 : ‖((1 : ℝ), (0 : ℝ))‖ = 1 := by simp [Prod.norm_def]
  rw [e, n1, n2, mul_one] at hv
  have htri := norm_sub_le_norm_sub_add_norm_sub (ContinuousLinearMap.id ℝ (ℝ × ℝ))
    (T₁.comp (T₂.comp T₃)) (quarterTurnCLM.comp (quarterTurnCLM.comp quarterTurnCLM))
  rw [norm_sub_rev (ContinuousLinearMap.id ℝ (ℝ × ℝ)) (T₁.comp (T₂.comp T₃))] at htri
  linarith

/-- **Four transitions near the quarter turn: the composite is within `1/2` of the
identity.** -/
theorem flat_four_holonomy_near {T₁ T₂ T₃ T₄ : ℝ × ℝ →L[ℝ] ℝ × ℝ}
    (h1 : ‖T₁ - quarterTurnCLM‖ ≤ 1 / 10) (h2 : ‖T₂ - quarterTurnCLM‖ ≤ 1 / 10)
    (h3 : ‖T₃ - quarterTurnCLM‖ ≤ 1 / 10) (h4 : ‖T₄ - quarterTurnCLM‖ ≤ 1 / 10) :
    ‖T₁.comp (T₂.comp (T₃.comp T₄)) - ContinuousLinearMap.id ℝ (ℝ × ℝ)‖ ≤ 1 / 2 := by
  have hN0 : 0 ≤ ‖quarterTurnCLM‖ := norm_nonneg _
  have hN1 := norm_quarterTurnCLM_le
  set Nq := ‖quarterTurnCLM‖ with hNq
  have hT4 : ‖T₄‖ ≤ Nq + 1 / 10 := by
    have := norm_add_le quarterTurnCLM (T₄ - quarterTurnCLM)
    rw [add_sub_cancel] at this
    linarith
  have h34 : ‖T₃.comp T₄ - quarterTurnCLM.comp quarterTurnCLM‖ ≤ 21 / 100 := by
    have e : T₃.comp T₄ - quarterTurnCLM.comp quarterTurnCLM
        = (T₃ - quarterTurnCLM).comp T₄ + quarterTurnCLM.comp (T₄ - quarterTurnCLM) := by
      ext <;> simp
    rw [e]
    refine (norm_add_le _ _).trans ?_
    have b1 := (T₃ - quarterTurnCLM).opNorm_comp_le T₄
    have b2 := quarterTurnCLM.opNorm_comp_le (T₄ - quarterTurnCLM)
    have c1 : ‖T₃ - quarterTurnCLM‖ * ‖T₄‖ ≤ 1 / 10 * (11 / 10) :=
      mul_le_mul h3 (by linarith) (norm_nonneg _) (by norm_num)
    have c2 : Nq * ‖T₄ - quarterTurnCLM‖ ≤ 1 * (1 / 10) :=
      mul_le_mul hN1 h4 (norm_nonneg _) zero_le_one
    linarith
  have hqq : ‖quarterTurnCLM.comp quarterTurnCLM‖ ≤ 1 := by
    refine (quarterTurnCLM.opNorm_comp_le quarterTurnCLM).trans ?_
    calc Nq * Nq ≤ 1 * 1 := mul_le_mul hN1 hN1 hN0 zero_le_one
      _ = 1 := one_mul 1
  have hqq0 : 0 ≤ ‖quarterTurnCLM.comp quarterTurnCLM‖ := norm_nonneg _
  have h := norm_comp₃_sub_le h1 h2 h34
  rw [quarterTurnCLM_four] at h
  have a1 : (1 : ℝ) / 10 * (Nq + 1 / 10) * (‖quarterTurnCLM.comp quarterTurnCLM‖ + 21 / 100)
      ≤ 1 / 10 * (11 / 10) * (121 / 100) :=
    mul_le_mul (mul_le_mul_of_nonneg_left (by linarith) (by norm_num)) (by linarith)
      (by linarith) (by norm_num)
  have a2 : Nq * (1 / 10) * (‖quarterTurnCLM.comp quarterTurnCLM‖ + 21 / 100)
      ≤ 1 * (1 / 10) * (121 / 100) :=
    mul_le_mul (mul_le_mul_of_nonneg_right hN1 (by norm_num)) (by linarith) (by linarith)
      (by norm_num)
  have a3 : Nq * Nq * (21 / 100) ≤ 1 * 1 * (21 / 100) :=
    mul_le_mul_of_nonneg_right (mul_le_mul hN1 hN1 hN0 zero_le_one) (by norm_num)
  linarith

/-! ### The positions read in the charts -/

section Main

variable {L : ℕ} [NeZero L]

set_option maxHeartbeats 6400000 in
set_option synthInstance.maxSize 4096 in
/-- ★★★ **The positions of the events, read in every chart from stopped clocks.** A lattice
of `n ≤ 4` quadrants of side `L = 65536 Q k`, times a ring; `k ≥ 2`. For each shared quadrant,
each of its two events, each of the two charts and each axis, a run as in
`cone_coordinate_reading`. From any starts in the open sets and at any flow times in the
stretches there are counts for which every run's three facts are recorded, the position read
in the later chart is within `22 Q` of the event, and the position read in the earlier chart
is within `22 Q` of the event's quarter turn. -/
theorem cone_chart_positions {n : ℕ} [NeZero n] [Fact (2 < n)] (hn : n ≤ 4) {Q k : ℕ}
    (hk : 2 ≤ k) (hQ : 10 ^ 40 * k ^ 8 ≤ Q) (hL : L = 65536 * Q * k) {N : ℕ}
    (e : ConeMsgIdx n L × Fin 2 ≃ Fin (N + 1)) :
    ∃ bc be : ZMod n → Fin 2 → Bool → Fin 2 → BoxSite L L (famRho Q k) (famRho Q k + 1),
      (∀ i kk s a, flatCoord (be i kk s a).1.1 = holoEventIn Q k s kk
        ∧ flatCoord (bc i kk s a).1.1
          = ((holoEventIn Q k s kk).1 + (holoSv a 0 : ℤ) * ((Q : ℤ) * k),
            (holoEventIn Q k s kk).2 + (holoSv a 1 : ℤ) * ((Q : ℤ) * k)))
      ∧ ∃ U : ZMod n → Fin 2 → Bool → Fin 2 → Set (TriSigma N),
        (∀ i kk s a, IsOpen (U i kk s a)
          ∧ stopStart e (prodRay (rayOf (conePrep famα (holoChart i s) L L (famRho Q k)
              (famRho Q k + 1) (movedVec Q k (holoMsg a) (be i kk s a)))) tickRay) ∈ U i kk s a)
        ∧ ∀ (z : ZMod n → Fin 2 → Bool → Fin 2 → TriSigma N)
            (t : ZMod n → Fin 2 → Bool → Fin 2 → ℝ),
            (∀ i kk s a, z i kk s a ∈ U i kk s a) →
            (∀ i kk s a, ConeStopWindow Q k (t i kk s a)) →
            ∃ m : ZMod n → Fin 2 → Bool → Fin 2 → ℕ,
              (∀ i kk s a, ConeStopFacts n L Q k (holoChart i s) (bc i kk s a) e (z i kk s a)
                (t i kk s a) (m i kk s a))
              ∧ ∀ i kk,
                ‖coordReading Q k (holoEventIn Q k false kk) (m i kk false 0) (m i kk false 1)
                    - holoFrame Q k kk‖ ≤ 22 * Q
                  ∧ ‖coordReading Q k (holoEventIn Q k true kk) (m i kk true 0) (m i kk true 1)
                    - quarterTurnCLM (holoFrame Q k kk)‖ ≤ 22 * Q := by
  have hk1 : 1 ≤ k := by omega
  have hNpos : (1 : ℤ) ≤ (Q : ℤ) * k := by
    have hQ1 : 1 ≤ Q := by
      have : 1 ≤ 10 ^ 40 * k ^ 8 := Nat.one_le_iff_ne_zero.2 (by positivity)
      omega
    have : 1 ≤ Q * k := Nat.one_le_iff_ne_zero.2 (by positivity)
    exact_mod_cast this
  have hsv : ∀ a : Fin 2, (∀ l, 3 * holoSv a l = 4 * 2048 * isoDir (holoMsg a) l)
      ∧ 6144 ≤ 2048 * isoDir (holoMsg a) (holoAxis a) ∧ holoSv a 2 = 0 ∧ holoSv a 1 ≤ 8192
      ∧ holoSv a 0 ≤ 8192 := by
    intro a
    fin_cases a
    · exact ⟨fun l => by fin_cases l <;> decide, by decide, by decide, by decide, by decide⟩
    · exact ⟨fun l => by fin_cases l <;> decide, by decide, by decide, by decide, by decide⟩
  have hs0 : ∀ a : Fin 2, (0 : ℤ) ≤ (holoSv a 0 : ℤ) * ((Q : ℤ) * k)
      ∧ (holoSv a 0 : ℤ) * ((Q : ℤ) * k) ≤ 8192 * ((Q : ℤ) * k) := fun a => by
    have h8 : (holoSv a 0 : ℤ) ≤ 8192 := by exact_mod_cast (hsv a).2.2.2.2
    exact ⟨by positivity, by nlinarith⟩
  have A := fun (i : ZMod n) (kk : Fin 2) (s : Bool) (a : Fin 2) =>
    cone_coordinate_reading (n := n) (L := L) hn hk hQ hL (holoChart i s)
      (holoMsg a) (holoSv a) (hsv a).1 (holoAxis a) (hsv a).2.1 (hsv a).2.2.1 (hsv a).2.2.2.1
      (X := (holoEventIn Q k s kk).1) (Y := (holoEventIn Q k s kk).2)
      (holoEventIn_bounds Q k hNpos s kk).1
      (by linarith [(holoEventIn_bounds Q k hNpos s kk).2.1])
      (by linarith [(holoEventIn_bounds Q k hNpos s kk).1, (hs0 a).1])
      (by linarith [(holoEventIn_bounds Q k hNpos s kk).2.1, (hs0 a).2])
      (by linarith [(holoEventIn_bounds Q k hNpos s kk).2.2.1])
      (holoEventIn_bounds Q k hNpos s kk).2.2.2 e
  choose bc be hbe hbc U hUo hUm hU using A
  refine ⟨bc, be, fun i kk s a => ⟨hbe i kk s a, hbc i kk s a⟩, U,
    fun i kk s a => ⟨hUo i kk s a, hUm i kk s a⟩, ?_⟩
  intro z t hz ht
  choose m hm using fun i kk s a => hU i kk s a (z i kk s a) (hz i kk s a) (t i kk s a)
    (ht i kk s a).1 (ht i kk s a).2
  have hpos : ∀ (i : ZMod n) (kk : Fin 2) (s : Bool),
      ‖coordReading Q k (holoEventIn Q k s kk) (m i kk s 0) (m i kk s 1)
        - (((holoEventIn Q k s kk).1 : ℝ), ((holoEventIn Q k s kk).2 : ℝ))‖ ≤ 22 * Q := by
    intro i kk s
    have r0 := (hm i kk s 0).2
    have r1 := (hm i kk s 1).2
    unfold coordReading
    rw [Prod.mk_sub_mk, Prod.norm_mk]
    refine max_le ?_ ?_
    · rw [Real.norm_eq_abs, show ((holoEventIn Q k s kk).1 : ℝ) + 8192 * (Q : ℝ) * k
          - restReading Q (m i kk s 0) - ((holoEventIn Q k s kk).1 : ℝ)
        = -(restReading Q (m i kk s 0) - 8192 * (Q : ℝ) * k) by ring, abs_neg]
      exact r0
    · rw [Real.norm_eq_abs, show ((holoEventIn Q k s kk).2 : ℝ) + 8192 * (Q : ℝ) * k
          - restReading Q (m i kk s 1) - ((holoEventIn Q k s kk).2 : ℝ)
        = -(restReading Q (m i kk s 1) - 8192 * (Q : ℝ) * k) by ring, abs_neg]
      exact r1
  have hlater : ∀ kk : Fin 2, (((holoEventIn Q k false kk).1 : ℝ),
      ((holoEventIn Q k false kk).2 : ℝ)) = holoFrame Q k kk := fun kk => rfl
  have hearlier : ∀ kk : Fin 2, (((holoEventIn Q k true kk).1 : ℝ),
      ((holoEventIn Q k true kk).2 : ℝ)) = quarterTurnCLM (holoFrame Q k kk) := fun kk => by
    rw [quarterTurnCLM_apply]
    show ((((latticeTurn (holoEvent Q k kk)).1 : ℤ) : ℝ),
      (((latticeTurn (holoEvent Q k kk)).2 : ℤ) : ℝ)) = _
    unfold latticeTurn holoFrame
    push_cast
    rfl
  refine ⟨m, fun i kk s a => (hm i kk s a).1, fun i kk => ⟨?_, ?_⟩⟩
  · rw [← hlater kk]
    exact hpos i kk false
  · rw [← hearlier kk]
    exact hpos i kk true

/-- The sizes for which a fitted transition is within `1/10` of the quarter turn. -/
theorem holo_sizes {Q k : ℕ} (hk : 5 ≤ k) (hQ0 : (0 : ℝ) < Q) {η : ℝ} (hη : η ≤ (Q : ℝ) * k) :
    1 / (200 * ((Q : ℝ) * k)) * (22 * Q) ≤ 1 / 2
      ∧ 2 * (1 / (200 * ((Q : ℝ) * k))) * (η + 22 * Q + 22 * Q) ≤ 1 / 10 := by
  have hkr : (5 : ℝ) ≤ k := by exact_mod_cast hk
  have hk0 : (0 : ℝ) < k := by linarith
  constructor
  · rw [div_mul_eq_mul_div, div_le_iff₀ (by positivity)]
    nlinarith
  · have e2 : 2 * (1 / (200 * ((Q : ℝ) * k))) * (η + 22 * Q + 22 * Q)
        = (η + 44 * Q) / (100 * ((Q : ℝ) * k)) := by
      field_simp
      ring
    rw [e2, div_le_iff₀ (by positivity)]
    nlinarith

set_option maxHeartbeats 3200000 in
set_option synthInstance.maxSize 4096 in
/-- ★★★ **A holonomy other than the identity, from clock and pointer histories.** The
lattice with a disclination of three quadrants of side `L = 65536 Q k`, times a ring of length
`L`, with the family's carrier; `k ≥ 5`, `Q ≥ 10⁴⁰ k⁸`. For each shared quadrant `i + 1`
(`i : ZMod 3`), each of two events `kk`, each of the two charts that hold it (`s`) and each
axis `a`: a clock at the box site `bc i kk s a`, the family's messenger started at the event's
box site `be i kk s a`, in an arena with a detector pointer and a reading pointer. There are
open sets of starts, each around its prepared start, such that from any starts in them and at
any flow times in the stretches there are counts `m` for which every run's three facts are
recorded (`ConeStopFacts`), and for every three linear maps `T₁, T₂, T₃` that fit the positions
read in the earlier charts to those read in the later charts within `η ≤ Q k`, the composite
`T₁ ∘ T₂ ∘ T₃` is not the identity, and is more than `1/2` from it. -/
theorem nonzero_holonomy_from_records {Q k : ℕ} (hk : 5 ≤ k) (hQ : 10 ^ 40 * k ^ 8 ≤ Q)
    (hL : L = 65536 * Q * k) {N : ℕ} (e : ConeMsgIdx 3 L × Fin 2 ≃ Fin (N + 1)) :
    ∃ bc be : ZMod 3 → Fin 2 → Bool → Fin 2 → BoxSite L L (famRho Q k) (famRho Q k + 1),
      (∀ i kk s a, flatCoord (be i kk s a).1.1 = holoEventIn Q k s kk
        ∧ flatCoord (bc i kk s a).1.1
          = ((holoEventIn Q k s kk).1 + (holoSv a 0 : ℤ) * ((Q : ℤ) * k),
            (holoEventIn Q k s kk).2 + (holoSv a 1 : ℤ) * ((Q : ℤ) * k)))
      ∧ ∃ U : ZMod 3 → Fin 2 → Bool → Fin 2 → Set (TriSigma N),
        (∀ i kk s a, IsOpen (U i kk s a)
          ∧ stopStart e (prodRay (rayOf (conePrep famα (holoChart i s) L L (famRho Q k)
              (famRho Q k + 1) (movedVec Q k (holoMsg a) (be i kk s a)))) tickRay) ∈ U i kk s a)
        ∧ ∀ (z : ZMod 3 → Fin 2 → Bool → Fin 2 → TriSigma N)
            (t : ZMod 3 → Fin 2 → Bool → Fin 2 → ℝ),
            (∀ i kk s a, z i kk s a ∈ U i kk s a) →
            (∀ i kk s a, ConeStopWindow Q k (t i kk s a)) →
            ∃ m : ZMod 3 → Fin 2 → Bool → Fin 2 → ℕ,
              (∀ i kk s a, ConeStopFacts 3 L Q k (holoChart i s) (bc i kk s a) e (z i kk s a)
                (t i kk s a) (m i kk s a))
              ∧ ∀ (T₁ T₂ T₃ : ℝ × ℝ →L[ℝ] ℝ × ℝ) (η : ℝ), η ≤ (Q : ℝ) * k →
                (∀ kk, ‖coordReading Q k (holoEventIn Q k true kk) (m 0 kk true 0) (m 0 kk true 1)
                    - T₁ (coordReading Q k (holoEventIn Q k false kk) (m 0 kk false 0)
                      (m 0 kk false 1))‖ ≤ η) →
                (∀ kk, ‖coordReading Q k (holoEventIn Q k true kk) (m 1 kk true 0) (m 1 kk true 1)
                    - T₂ (coordReading Q k (holoEventIn Q k false kk) (m 1 kk false 0)
                      (m 1 kk false 1))‖ ≤ η) →
                (∀ kk, ‖coordReading Q k (holoEventIn Q k true kk) (m 2 kk true 0) (m 2 kk true 1)
                    - T₃ (coordReading Q k (holoEventIn Q k false kk) (m 2 kk false 0)
                      (m 2 kk false 1))‖ ≤ η) →
                T₁.comp (T₂.comp T₃) ≠ ContinuousLinearMap.id ℝ (ℝ × ℝ)
                  ∧ 1 / 2 < ‖T₁.comp (T₂.comp T₃) - ContinuousLinearMap.id ℝ (ℝ × ℝ)‖ := by
  have : Fact (2 < 3) := ⟨by norm_num⟩
  have hk1 : 1 ≤ k := by omega
  have hQ0 : (0 : ℝ) < Q := one_Q_pos hk1 hQ
  have hk0 : (0 : ℝ) < k := by
    have : (1 : ℝ) ≤ k := by exact_mod_cast hk1
    linarith
  obtain ⟨bc, be, hc, U, hU, hall⟩ := cone_chart_positions (n := 3) (L := L) (by norm_num)
    (by omega) hQ hL e
  refine ⟨bc, be, hc, U, hU, fun z t hz ht => ?_⟩
  obtain ⟨m, hm, hp⟩ := hall z t hz ht
  refine ⟨m, hm, fun T₁ T₂ T₃ η hη h1 h2 h3 => ?_⟩
  obtain ⟨hsmall, herr⟩ := holo_sizes hk hQ0 hη
  have hf := holoFrame_isFrame hQ0 hk0
  have hκ : (0 : ℝ) ≤ 1 / (200 * ((Q : ℝ) * k)) := by positivity
  have hα : (0 : ℝ) ≤ 22 * Q := by positivity
  have d1 := transition_near_quarterTurn hf hκ (fun kk => (hp 0 kk).1) (fun kk => (hp 0 kk).2)
    h1 hsmall hα herr
  have d2 := transition_near_quarterTurn hf hκ (fun kk => (hp 1 kk).1) (fun kk => (hp 1 kk).2)
    h2 hsmall hα herr
  have d3 := transition_near_quarterTurn hf hκ (fun kk => (hp 2 kk).1) (fun kk => (hp 2 kk).2)
    h3 hsmall hα herr
  exact ⟨cone_three_holonomy_ne_one le_rfl d1 d2 d3, cone_three_holonomy_far d1 d2 d3⟩

set_option maxHeartbeats 3200000 in
set_option synthInstance.maxSize 4096 in
/-- ★★★ **The flat control.** The same lattice with four quadrants, which has no defect, and
the same runs, now for the four shared quadrants. From any starts in the open sets and at any
flow times in the stretches there are counts for which every run's three facts are recorded,
and for every four linear maps that fit the positions read in the earlier charts to those
read in the later charts within `η ≤ Q k`, the composite is within `1/2` of the identity. -/
theorem flat_control_from_records {Q k : ℕ} (hk : 5 ≤ k) (hQ : 10 ^ 40 * k ^ 8 ≤ Q)
    (hL : L = 65536 * Q * k) {N : ℕ} (e : ConeMsgIdx 4 L × Fin 2 ≃ Fin (N + 1)) :
    ∃ bc be : ZMod 4 → Fin 2 → Bool → Fin 2 → BoxSite L L (famRho Q k) (famRho Q k + 1),
      (∀ i kk s a, flatCoord (be i kk s a).1.1 = holoEventIn Q k s kk
        ∧ flatCoord (bc i kk s a).1.1
          = ((holoEventIn Q k s kk).1 + (holoSv a 0 : ℤ) * ((Q : ℤ) * k),
            (holoEventIn Q k s kk).2 + (holoSv a 1 : ℤ) * ((Q : ℤ) * k)))
      ∧ ∃ U : ZMod 4 → Fin 2 → Bool → Fin 2 → Set (TriSigma N),
        (∀ i kk s a, IsOpen (U i kk s a)
          ∧ stopStart e (prodRay (rayOf (conePrep famα (holoChart i s) L L (famRho Q k)
              (famRho Q k + 1) (movedVec Q k (holoMsg a) (be i kk s a)))) tickRay) ∈ U i kk s a)
        ∧ ∀ (z : ZMod 4 → Fin 2 → Bool → Fin 2 → TriSigma N)
            (t : ZMod 4 → Fin 2 → Bool → Fin 2 → ℝ),
            (∀ i kk s a, z i kk s a ∈ U i kk s a) →
            (∀ i kk s a, ConeStopWindow Q k (t i kk s a)) →
            ∃ m : ZMod 4 → Fin 2 → Bool → Fin 2 → ℕ,
              (∀ i kk s a, ConeStopFacts 4 L Q k (holoChart i s) (bc i kk s a) e (z i kk s a)
                (t i kk s a) (m i kk s a))
              ∧ ∀ (T₁ T₂ T₃ T₄ : ℝ × ℝ →L[ℝ] ℝ × ℝ) (η : ℝ), η ≤ (Q : ℝ) * k →
                (∀ kk, ‖coordReading Q k (holoEventIn Q k true kk) (m 0 kk true 0) (m 0 kk true 1)
                    - T₁ (coordReading Q k (holoEventIn Q k false kk) (m 0 kk false 0)
                      (m 0 kk false 1))‖ ≤ η) →
                (∀ kk, ‖coordReading Q k (holoEventIn Q k true kk) (m 1 kk true 0) (m 1 kk true 1)
                    - T₂ (coordReading Q k (holoEventIn Q k false kk) (m 1 kk false 0)
                      (m 1 kk false 1))‖ ≤ η) →
                (∀ kk, ‖coordReading Q k (holoEventIn Q k true kk) (m 2 kk true 0) (m 2 kk true 1)
                    - T₃ (coordReading Q k (holoEventIn Q k false kk) (m 2 kk false 0)
                      (m 2 kk false 1))‖ ≤ η) →
                (∀ kk, ‖coordReading Q k (holoEventIn Q k true kk) (m 3 kk true 0) (m 3 kk true 1)
                    - T₄ (coordReading Q k (holoEventIn Q k false kk) (m 3 kk false 0)
                      (m 3 kk false 1))‖ ≤ η) →
                ‖T₁.comp (T₂.comp (T₃.comp T₄)) - ContinuousLinearMap.id ℝ (ℝ × ℝ)‖ ≤ 1 / 2 := by
  have : Fact (2 < 4) := ⟨by norm_num⟩
  have hk1 : 1 ≤ k := by omega
  have hQ0 : (0 : ℝ) < Q := one_Q_pos hk1 hQ
  have hk0 : (0 : ℝ) < k := by
    have : (1 : ℝ) ≤ k := by exact_mod_cast hk1
    linarith
  obtain ⟨bc, be, hc, U, hU, hall⟩ := cone_chart_positions (n := 4) (L := L) le_rfl
    (by omega) hQ hL e
  refine ⟨bc, be, hc, U, hU, fun z t hz ht => ?_⟩
  obtain ⟨m, hm, hp⟩ := hall z t hz ht
  refine ⟨m, hm, fun T₁ T₂ T₃ T₄ η hη h1 h2 h3 h4 => ?_⟩
  obtain ⟨hsmall, herr⟩ := holo_sizes hk hQ0 hη
  have hf := holoFrame_isFrame hQ0 hk0
  have hκ : (0 : ℝ) ≤ 1 / (200 * ((Q : ℝ) * k)) := by positivity
  have hα : (0 : ℝ) ≤ 22 * Q := by positivity
  exact flat_four_holonomy_near
    (transition_near_quarterTurn hf hκ (fun kk => (hp 0 kk).1) (fun kk => (hp 0 kk).2) h1
      hsmall hα herr)
    (transition_near_quarterTurn hf hκ (fun kk => (hp 1 kk).1) (fun kk => (hp 1 kk).2) h2
      hsmall hα herr)
    (transition_near_quarterTurn hf hκ (fun kk => (hp 2 kk).1) (fun kk => (hp 2 kk).2) h3
      hsmall hα herr)
    (transition_near_quarterTurn hf hκ (fun kk => (hp 3 kk).1) (fun kk => (hp 3 kk).2) h4
      hsmall hα herr)

end Main

end CSD.RecordLayer

end
