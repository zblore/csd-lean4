/-
Copyright (c) 2026 Zayn Blore. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zayn Blore
-/
module

public import CsdLean4.RecordLayer.ConeSpinorLattice
public import CsdLean4.RecordLayer.RecordedHolonomy

/-!
# The disclinated lattice's charts: their transitions, and a holonomy that is not the identity

**Category:** 7-SigmaLayer (the record layer). BACKLOG #447, RS11, task 7, block (34) owed
items (c) and (d): the third step of `specs/operational-spacetime-architecture.md` §8.11
(node C7), as far as it can be proved. No new assumption.

* `coneChartSite_overlap`, ★★ `flatCoord_overlap` — **the transition between neighbouring
  charts is the quarter turn, exactly**: a site of the quadrant two charts share has, in the
  earlier chart, the later chart's coordinates turned by a quarter turn;
* `latticeTurn_four`, `latticeTurn_three_ne` — four quarter turns are the identity, three
  are not;
* `quarterTurnCLM`, `norm_quarterTurnCLM_le`;
* ★★★ `cone_three_holonomy_ne_one` — **three quadrants: a holonomy other than the identity
  from fitted transitions.** If each of three fitted transitions is within `1/10` of the
  quarter turn, their composite is not the identity;
* ★★★ `cone_three_recorded_holonomy_ne_one` — **the same from chart readings**, through
  `transition_determined` (UD-483): readings of a frame's events in the three overlaps, near
  the charts' coordinates and fitted by linear maps, give a composite that is not the
  identity;
* ★★ `one_le_pow_div_factorial` — **where the transfer's bound says nothing**: the factor
  `x^d / d!` is at least `1` once `x ≥ d`. With `x = 2 ‖B‖ t`, the bound of UD-489 is of use
  only while `2 ‖B‖ t` is below the distance `d` to where the systems differ.

## Exact scope

* **The chart readings are supplied.** The theorem turns readings near the charts'
  coordinates into a holonomy that is not the identity; it does not produce those readings
  from a flow on the disclinated lattice. Producing them is the open link: the family's
  readings (UD-484) are proved on a torus by exact plane-wave estimates, and carrying them
  into a chart needs (i) the family's four-component kernel shown covariant under the turn,
  (ii) the chart's flat piece compared with the torus, (iii) the transfer applied to arena
  points and pointer displacements, and (iv) a distance to the chart's edge and to the torus's
  seam larger than `2 ‖H‖ t` for the whole run (`one_le_pow_div_factorial`). Whether the
  family's sizes leave that room has not been checked; the disclinated lattice's size `R` is
  free, the family's torus side is not.
* **Three quadrants**, because the corpus's composition bound (`norm_comp₃_sub_le`) is for
  three maps; `n` quadrants need its `n`-fold form.
* The plane is `ℝ × ℝ` with the maximum norm.

References: `specs/future-work.md` (records to spacetime); `specs/BACKLOG.md` #447;
`specs/operational-spacetime-architecture.md` (§8.11, C7);
`specs/unified-record-spacetime-plan.md` (UD-477, UD-483, UD-484, UD-489, UD-490, UD-491,
UD-492); `RecordLayer/RecordedHolonomy.lean` (`IsFrame`, `transition_determined`,
`norm_comp₃_sub_le`); `RecordLayer/ConeSpinorLattice.lean` (`latticeTurn`,
`norm_compress_flow_sub_le`); `RecordLayer/DisclinationTransfer.lean` (`coneChartSite`,
`flatCoord`); `RecordLayer/ConeLattice.lean` (`squareCone_recordHolonomy`).
-/

@[expose] public section

noncomputable section

namespace CSD.RecordLayer

/-! ### The transition between neighbouring charts -/

theorem coneChartSite_overlap {n R : ℕ} (i : ZMod n) (p : Fin R × Fin R) :
    coneChartSite i (true, p) = coneChartSite (i + 1) (false, p) := by
  simp [coneChartSite]

/-- ★★ **The transition between neighbouring charts is the quarter turn.** -/
theorem flatCoord_overlap {R : ℕ} (p : Fin R × Fin R) :
    flatCoord (true, p) = latticeTurn (flatCoord (false, p)) := rfl

theorem latticeTurn_four (d : ℤ × ℤ) :
    latticeTurn (latticeTurn (latticeTurn (latticeTurn d))) = d := by
  simp [latticeTurn]

theorem latticeTurn_three_ne :
    latticeTurn (latticeTurn (latticeTurn (1, 0))) ≠ (1, 0) := by
  simp [latticeTurn]

/-! ### A holonomy that is not the identity -/

/-- The quarter turn of the plane `ℝ × ℝ`. -/
def quarterTurnCLM : ℝ × ℝ →L[ℝ] ℝ × ℝ :=
  (-(ContinuousLinearMap.snd ℝ ℝ ℝ)).prod (ContinuousLinearMap.fst ℝ ℝ ℝ)

theorem quarterTurnCLM_apply (v : ℝ × ℝ) : quarterTurnCLM v = (-v.2, v.1) := rfl

theorem norm_quarterTurnCLM_le : ‖quarterTurnCLM‖ ≤ 1 := by
  refine ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun v => ?_
  rw [quarterTurnCLM_apply, one_mul, Prod.norm_def, Prod.norm_def, norm_neg, max_comm]

/-- ★★★ **Three quadrants: a holonomy other than the identity from fitted transitions.** -/
theorem cone_three_holonomy_ne_one {T₁ T₂ T₃ : ℝ × ℝ →L[ℝ] ℝ × ℝ} {D : ℝ} (hD : D ≤ 1 / 10)
    (h1 : ‖T₁ - quarterTurnCLM‖ ≤ D) (h2 : ‖T₂ - quarterTurnCLM‖ ≤ D)
    (h3 : ‖T₃ - quarterTurnCLM‖ ≤ D) :
    T₁.comp (T₂.comp T₃) ≠ ContinuousLinearMap.id ℝ (ℝ × ℝ) := by
  intro hid
  have hD0 : 0 ≤ D := (norm_nonneg _).trans h1
  have hN0 : 0 ≤ ‖quarterTurnCLM‖ := norm_nonneg _
  have hN1 := norm_quarterTurnCLM_le
  have h := norm_comp₃_sub_le h1 h2 h3
  rw [hid] at h
  set N := ‖quarterTurnCLM‖ with hN
  have hND : N + D ≤ 11 / 10 := by linarith
  have hND0 : 0 ≤ N + D := by linarith
  have a1 : D * (N + D) * (N + D) ≤ 1 / 10 * (11 / 10) * (11 / 10) :=
    mul_le_mul (mul_le_mul hD hND hND0 (by norm_num)) hND hND0 (by norm_num)
  have a2 : N * D * (N + D) ≤ 1 * (1 / 10) * (11 / 10) :=
    mul_le_mul (mul_le_mul hN1 hD hD0 zero_le_one) hND hND0 (by norm_num)
  have a3 : N * N * D ≤ 1 * 1 * (1 / 10) :=
    mul_le_mul (mul_le_mul hN1 hN1 hN0 zero_le_one) hD hD0 (by norm_num)
  have hlt : ‖ContinuousLinearMap.id ℝ (ℝ × ℝ)
      - quarterTurnCLM.comp (quarterTurnCLM.comp quarterTurnCLM)‖ < 1 := by
    refine lt_of_le_of_lt h ?_
    linarith
  have hv := (ContinuousLinearMap.id ℝ (ℝ × ℝ)
    - quarterTurnCLM.comp (quarterTurnCLM.comp quarterTurnCLM)).le_opNorm ((1 : ℝ), (0 : ℝ))
  have e : (ContinuousLinearMap.id ℝ (ℝ × ℝ)
      - quarterTurnCLM.comp (quarterTurnCLM.comp quarterTurnCLM)) ((1 : ℝ), (0 : ℝ))
      = ((1 : ℝ), (1 : ℝ)) := by
    simp [quarterTurnCLM_apply]
  have n1 : ‖((1 : ℝ), (1 : ℝ))‖ = 1 := by simp [Prod.norm_def]
  have n2 : ‖((1 : ℝ), (0 : ℝ))‖ = 1 := by simp [Prod.norm_def]
  rw [e, n1, n2, mul_one] at hv
  linarith

/-- ★★★ **The same from chart readings.** In each of the three overlaps a frame of events
`f k` is read in the later chart as `u k`, within `α` of `f k`, and in the earlier chart as
`w k`, within `β` of the quarter turn of `f k`; a linear map `T` fits the two sets of
readings within `η`. If the errors are small, the composite of the three fitted maps is
not the identity. -/
theorem cone_three_recorded_holonomy_ne_one {m : Type*} [Fintype m] [Nonempty m]
    {f : m → ℝ × ℝ} {κ : ℝ} (hf : IsFrame f κ) (hκ : 0 ≤ κ)
    {T₁ T₂ T₃ : ℝ × ℝ →L[ℝ] ℝ × ℝ} {u₁ u₂ u₃ w₁ w₂ w₃ : m → ℝ × ℝ} {α β η : ℝ}
    (hu₁ : ∀ k, ‖u₁ k - f k‖ ≤ α) (hu₂ : ∀ k, ‖u₂ k - f k‖ ≤ α)
    (hu₃ : ∀ k, ‖u₃ k - f k‖ ≤ α)
    (hw₁ : ∀ k, ‖w₁ k - quarterTurnCLM (f k)‖ ≤ β)
    (hw₂ : ∀ k, ‖w₂ k - quarterTurnCLM (f k)‖ ≤ β)
    (hw₃ : ∀ k, ‖w₃ k - quarterTurnCLM (f k)‖ ≤ β)
    (hfit₁ : ∀ k, ‖w₁ k - T₁ (u₁ k)‖ ≤ η) (hfit₂ : ∀ k, ‖w₂ k - T₂ (u₂ k)‖ ≤ η)
    (hfit₃ : ∀ k, ‖w₃ k - T₃ (u₃ k)‖ ≤ η) (hsmall : κ * α ≤ 1 / 2) (hα : 0 ≤ α)
    (herr : 2 * κ * (η + β + α) ≤ 1 / 10) :
    T₁.comp (T₂.comp T₃) ≠ ContinuousLinearMap.id ℝ (ℝ × ℝ) := by
  have hN1 := norm_quarterTurnCLM_le
  have hb : 2 * κ * (η + β + α * ‖quarterTurnCLM‖) ≤ 2 * κ * (η + β + α) := by
    have : α * ‖quarterTurnCLM‖ ≤ α := by
      simpa using mul_le_mul_of_nonneg_left hN1 hα
    exact mul_le_mul_of_nonneg_left (by linarith) (by linarith)
  exact cone_three_holonomy_ne_one herr
    ((transition_determined hf hκ hu₁ hw₁ hfit₁ hsmall).trans hb)
    ((transition_determined hf hκ hu₂ hw₂ hfit₂ hsmall).trans hb)
    ((transition_determined hf hκ hu₃ hw₃ hfit₃ hsmall).trans hb)

/-! ### Where the transfer's bound says nothing -/

/-- ★★ The factor `x^d / d!` of the propagation bound is at least `1` once `x ≥ d`. -/
theorem one_le_pow_div_factorial {x : ℝ} {d : ℕ} (h : (d : ℝ) ≤ x) :
    1 ≤ x ^ d / (d.factorial : ℝ) := by
  have h1 : (d.factorial : ℝ) ≤ (d : ℝ) ^ d := by exact_mod_cast Nat.factorial_le_pow d
  have h2 : (d : ℝ) ^ d ≤ x ^ d := pow_le_pow_left₀ (Nat.cast_nonneg d) h d
  rw [le_div_iff₀ (by exact_mod_cast Nat.factorial_pos d), one_mul]
  exact h1.trans h2

end CSD.RecordLayer

end
