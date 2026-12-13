/-
Copyright (c) 2026 Zayn Blore. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zayn Blore
-/
module

public import CsdLean4.RecordLayer.BinaryMeasurementTradeoff

/-!
# RecordLayer/BinaryPreparationGap: a gap in the pointer's preparation flattens the `Yes` weight

**TERM-SCOPE(Hamiltonian)** — this module uses the *restricted* sense of "Hamiltonian";
`specs/TERMS.md` records what is backed and what is not.

**Category:** 7-SigmaLayer (dynamical measurement). The author's programme of 2026-12-13
("Physical origin of quantum measurement"), Task 6, the way out by a gap. BACKLOG #445.

`BinaryMeasurementTradeoff.lean` leaves one way to an exact repeat inside its family: prepare the
first pointer with zero weight on the corridor. This module takes **any** measure `μ` on the
pointer pairs as the preparation, however it was produced, and shows what a gap costs.

The detector says `Yes` on the ready pairs with `rep θ₁ > L (1 − p)`, `p = ⟨P⟩(x)`, and leaves
the pointer in the corridor for those with `rep θ₁` within `ε` of `L (1 − p)`. The threshold
moves with the carrier. So:

## Main results

* `binaryYesSet_eq`, `binaryCorridorSet_eq`, `measurableSet_binaryYesSet` — the two sets in
  terms of the pointer's starting angle.
* ★★ `measure_binaryYesSet_eq_of_gap` — **a gap flattens the weight.** If `μ` gives the corridor
  of the carrier `x` zero weight, then every carrier `x'` with `L |p' − p| ≤ ε` has the same
  `Yes` weight as `x`.
* ★★ `expectation_eq_of_gap_of_calibrated` — so a preparation with a gap at `x` cannot give the
  `Yes` fraction `⟨P⟩` at `x` and at a second carrier within `ε / L` of it with a different `⟨P⟩`.
* ★★ `measure_binaryCorridorSet_of_calibrated` — **calibration fills the corridor.** If the `Yes`
  fraction is `⟨P⟩` at the two carriers with `L p± = L p ± ε`, the corridor of `x` carries the
  weight `2ε / L` of the ready pairs, exactly.
* ★★★ `measure_binaryCorridorSet_threeQubit`, `binaryCorridorSet_threeQubit_ne_zero` — for the
  system with two registers: any preparation whose `Yes` fraction is `p` on every carrier of the
  family has corridor weight exactly `2ε / L` of the ready pairs, at every `p` whose corridor
  fits. No such preparation has a gap.

## Exact scope

* `μ` is any measure on the pointer pairs with finite, non-zero weight on the ready set. Nothing
  is assumed about how it was produced; in particular no flow is involved, so this covers a
  preparation produced by any earlier flow, reset or record.
* The statements are about the detector of `HamiltonianBinaryMeasurement.lean` with the ramp of
  slope `1` on the ready set. A different detector, or a pointer preparation that is allowed to
  depend on the carrier, is not covered.
* Nothing here derives the weight. The results say that the weight law for all carriers and a
  gap exclude each other, and that the weight law fixes the corridor's weight. With `μ` the Haar
  volume this weight is `2ε / 32`, so the bound of `volume_binaryCorridor_le` is attained when
  the corridor fits.
* What remains as a way to an exact repeat: a response that is not continuous in the first
  pointer, or a pointer preparation correlated with the carrier. Neither is supplied.

## References

`RecordLayer/BinaryMeasurementTradeoff.lean`; `RecordLayer/HamiltonianBinaryMeasurement.lean`
(`rep_binaryFlow`, `binaryFlow_mem_yes_iff`, `binaryReady`);
`RecordLayer/RepeatableBinaryInstance.lean` (`regRay`);
`specs/unified-record-spacetime-plan.md` (UA-24); `specs/BACKLOG.md` #445; `specs/future-work.md`.
-/

@[expose] public section

noncomputable section

open Projectivization MeasureTheory Set Filter CSD.LF4
open scoped Manifold ContDiff LinearAlgebra.Projectivization Matrix.Norms.L2Operator Topology
open scoped Matrix

namespace CSD.RecordLayer

section Gap

variable {N : ℕ} {P : Matrix (Fin (N + 1)) (Fin (N + 1)) ℂ}

/-- The ready pointer pairs on which the detector says `Yes` for the carrier `x`. -/
def binaryYesSet (P : Matrix (Fin (N + 1)) (Fin (N + 1)) ℂ) (L : ℝ) (x : CPN (N + 1)) :
    Set KTorus :=
  {q | q ∈ binaryReady L
    ∧ rep (binaryFlow P rampF_periodic contDiff_rampF L (x, q)).2.1 ∈ Ioc (3 * L) (4 * L)}

/-- The ready pointer pairs that the detector leaves in the corridor, for the carrier `x`. -/
def binaryCorridorSet (P : Matrix (Fin (N + 1)) (Fin (N + 1)) ℂ) (L ε : ℝ) (x : CPN (N + 1)) :
    Set KTorus :=
  {q | q ∈ binaryReady L
    ∧ rep (binaryFlow P rampF_periodic contDiff_rampF L (x, q)).2.1
      ∈ Ioc (3 * L - ε) (3 * L + ε)}

/-- `Yes` is "the pointer started above `L (1 − p)`". -/
theorem binaryYesSet_eq (hP : P.IsHermitian) (hPP : P * P = P) {L : ℝ} (hL0 : 0 < L)
    (hL : L < 1 / 4) (x : CPN (N + 1)) :
    binaryYesSet P L x = {q | q ∈ binaryReady L ∧ L * (1 - expectation P x) < rep q.1} := by
  ext q
  exact and_congr_right fun hq =>
    binaryFlow_mem_yes_iff hP hPP rampF_periodic contDiff_rampF rampF_hramp hL0 hL x hq

/-- The corridor is "the pointer started within `ε` of `L (1 − p)`". -/
theorem binaryCorridorSet_eq (hP : P.IsHermitian) (hPP : P * P = P) {L : ℝ} (hL0 : 0 < L)
    (hL : L < 1 / 4) (ε : ℝ) (x : CPN (N + 1)) :
    binaryCorridorSet P L ε x = {q | q ∈ binaryReady L
      ∧ rep q.1 ∈ Ioc (L * (1 - expectation P x) - ε) (L * (1 - expectation P x) + ε)} := by
  ext q
  refine and_congr_right fun hq => ?_
  rw [rep_binaryFlow hP hPP rampF_periodic contDiff_rampF rampF_hramp hL0 hL x hq, mem_Ioc,
    mem_Ioc]
  constructor <;> rintro ⟨h1, h2⟩ <;> constructor <;> linarith

theorem measurableSet_binaryReady (L : ℝ) : MeasurableSet (binaryReady L) := by
  have h : binaryReady L = (rep ⁻¹' Ioc (0 : ℝ) L) ×ˢ (rep ⁻¹' Ioc (0 : ℝ) (1 / 32)) := rfl
  rw [h]
  exact (measurable_rep measurableSet_Ioc).prod (measurable_rep measurableSet_Ioc)

theorem measurableSet_binaryYesSet (hP : P.IsHermitian) (hPP : P * P = P) {L : ℝ}
    (hL0 : 0 < L) (hL : L < 1 / 4) (x : CPN (N + 1)) : MeasurableSet (binaryYesSet P L x) := by
  rw [binaryYesSet_eq hP hPP hL0 hL x]
  exact (measurableSet_binaryReady L).inter
    ((measurable_rep.comp measurable_fst) measurableSet_Ioi)

/-- ★★ **A gap flattens the weight.** If the preparation gives the corridor of `x` zero weight,
every carrier whose threshold lies in that corridor has the same `Yes` weight as `x`. -/
theorem measure_binaryYesSet_eq_of_gap (hP : P.IsHermitian) (hPP : P * P = P) {L ε : ℝ}
    (hL0 : 0 < L) (hL : L < 1 / 4) (μ : Measure KTorus) (x x' : CPN (N + 1))
    (hclose : |L * (expectation P x' - expectation P x)| ≤ ε)
    (hgap : μ (binaryCorridorSet P L ε x) = 0) :
    μ (binaryYesSet P L x') = μ (binaryYesSet P L x) := by
  rw [abs_le] at hclose
  have h1 : binaryYesSet P L x' ⊆ binaryYesSet P L x ∪ binaryCorridorSet P L ε x := by
    rw [binaryYesSet_eq hP hPP hL0 hL, binaryYesSet_eq hP hPP hL0 hL,
      binaryCorridorSet_eq hP hPP hL0 hL]
    rintro q ⟨hq, hlt⟩
    by_cases h : L * (1 - expectation P x) < rep q.1
    · exact Or.inl ⟨hq, h⟩
    · exact Or.inr ⟨hq, by nlinarith [hclose.2], by linarith [not_lt.1 h]⟩
  have h2 : binaryYesSet P L x ⊆ binaryYesSet P L x' ∪ binaryCorridorSet P L ε x := by
    rw [binaryYesSet_eq hP hPP hL0 hL, binaryYesSet_eq hP hPP hL0 hL,
      binaryCorridorSet_eq hP hPP hL0 hL]
    rintro q ⟨hq, hlt⟩
    by_cases h : L * (1 - expectation P x') < rep q.1
    · exact Or.inl ⟨hq, h⟩
    · exact Or.inr ⟨hq, by linarith, by nlinarith [hclose.1, not_lt.1 h]⟩
  refine le_antisymm ?_ ?_
  · calc μ (binaryYesSet P L x') ≤ μ (binaryYesSet P L x ∪ binaryCorridorSet P L ε x) :=
        measure_mono h1
      _ ≤ μ (binaryYesSet P L x) + μ (binaryCorridorSet P L ε x) := measure_union_le _ _
      _ = μ (binaryYesSet P L x) := by rw [hgap, add_zero]
  · calc μ (binaryYesSet P L x) ≤ μ (binaryYesSet P L x' ∪ binaryCorridorSet P L ε x) :=
        measure_mono h2
      _ ≤ μ (binaryYesSet P L x') + μ (binaryCorridorSet P L ε x) := measure_union_le _ _
      _ = μ (binaryYesSet P L x') := by rw [hgap, add_zero]

/-- ★★ **A gap and the weight law exclude each other nearby.** If the preparation has a gap at
`x` and gives the `Yes` fraction `⟨P⟩` both at `x` and at a carrier `x'` whose threshold lies in
the gap, then `⟨P⟩(x') = ⟨P⟩(x)`. -/
theorem expectation_eq_of_gap_of_calibrated (hP : P.IsHermitian) (hPP : P * P = P) {L ε : ℝ}
    (hL0 : 0 < L) (hL : L < 1 / 4) (μ : Measure KTorus) (h0 : μ (binaryReady L) ≠ 0)
    (hfin : μ (binaryReady L) ≠ ⊤) (x x' : CPN (N + 1))
    (hclose : |L * (expectation P x' - expectation P x)| ≤ ε)
    (hgap : μ (binaryCorridorSet P L ε x) = 0)
    (hcal : μ (binaryYesSet P L x) = ENNReal.ofReal (expectation P x) * μ (binaryReady L))
    (hcal' : μ (binaryYesSet P L x') = ENNReal.ofReal (expectation P x') * μ (binaryReady L)) :
    expectation P x' = expectation P x := by
  have h := measure_binaryYesSet_eq_of_gap hP hPP hL0 hL μ x x' hclose hgap
  rw [hcal, hcal', ENNReal.mul_left_inj h0 hfin] at h
  exact (ENNReal.ofReal_eq_ofReal_iff (expectation_nonneg_of_idempotent hP hPP x')
    (expectation_nonneg_of_idempotent hP hPP x)).1 h

/-- ★★ **Calibration fills the corridor.** If the preparation gives the `Yes` fraction `⟨P⟩` at
the two carriers with `L p₊ = L p + ε` and `L p₋ = L p − ε`, the corridor of `x` carries the
weight `2ε / L` of the ready pairs. -/
theorem measure_binaryCorridorSet_of_calibrated (hP : P.IsHermitian) (hPP : P * P = P)
    {L ε : ℝ} (hL0 : 0 < L) (hL : L < 1 / 4) (hε0 : 0 ≤ ε) (μ : Measure KTorus)
    (hfin : μ (binaryReady L) ≠ ⊤) (x xp xm : CPN (N + 1))
    (hp : L * expectation P xp = L * expectation P x + ε)
    (hm : L * expectation P xm = L * expectation P x - ε)
    (hcalp : μ (binaryYesSet P L xp) = ENNReal.ofReal (expectation P xp) * μ (binaryReady L))
    (hcalm : μ (binaryYesSet P L xm) = ENNReal.ofReal (expectation P xm) * μ (binaryReady L)) :
    μ (binaryCorridorSet P L ε x) = ENNReal.ofReal (2 * ε / L) * μ (binaryReady L) := by
  have hunion : binaryYesSet P L xp = binaryCorridorSet P L ε x ∪ binaryYesSet P L xm := by
    rw [binaryYesSet_eq hP hPP hL0 hL, binaryYesSet_eq hP hPP hL0 hL,
      binaryCorridorSet_eq hP hPP hL0 hL]
    ext q
    simp only [Set.mem_ofPred_eq, mem_union, mem_Ioc]
    constructor
    · rintro ⟨hq, hlt⟩
      by_cases h : L * (1 - expectation P xm) < rep q.1
      · exact Or.inr ⟨hq, h⟩
      · exact Or.inl ⟨hq, by nlinarith, by nlinarith [not_lt.1 h]⟩
    · rintro (⟨hq, h1, _⟩ | ⟨hq, h⟩)
      · exact ⟨hq, by nlinarith⟩
      · exact ⟨hq, by nlinarith⟩
  have hdisj : Disjoint (binaryCorridorSet P L ε x) (binaryYesSet P L xm) := by
    rw [binaryYesSet_eq hP hPP hL0 hL, binaryCorridorSet_eq hP hPP hL0 hL,
      Set.disjoint_left]
    rintro q ⟨_, _, h2⟩ ⟨_, h⟩
    nlinarith
  have hsum := measure_union (μ := μ) hdisj (measurableSet_binaryYesSet hP hPP hL0 hL xm)
  rw [← hunion, hcalp, hcalm] at hsum
  have hpm : expectation P xp = expectation P xm + 2 * ε / L := by
    field_simp
    linarith
  have hd : (0 : ℝ) ≤ 2 * ε / L := by positivity
  rw [hpm, ENNReal.ofReal_add (expectation_nonneg_of_idempotent hP hPP xm) hd, add_mul,
    add_comm] at hsum
  exact ((ENNReal.add_left_inj (ENNReal.mul_ne_top ENNReal.ofReal_ne_top hfin)).1 hsum).symm

end Gap

/-! ### The system with two registers -/

/-- ★★★ **No calibrated preparation has a gap, with the exact weight.** For the system with two
registers, let `μ` be any preparation of the pointer pairs whose `Yes` fraction is `p` on every
carrier of the family. Then the corridor of the carrier with weight `p` carries the weight
`2ε / L` of the ready pairs, for every `p` whose corridor fits. -/
theorem measure_binaryCorridorSet_threeQubit {L ε : ℝ} (hL0 : 0 < L) (hL : L < 1 / 4)
    (hε0 : 0 ≤ ε) (μ : Measure KTorus) (hfin : μ (binaryReady L) ≠ ⊤)
    (hcal : ∀ (r : ℝ) (hr0 : 0 ≤ r) (hr1 : r ≤ 1),
      μ (binaryYesSet (bitProj sysYes) L (regRay hr0 hr1))
        = ENNReal.ofReal r * μ (binaryReady L))
    {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (hεy : ε ≤ L * p) (hεn : ε ≤ L * (1 - p)) :
    μ (binaryCorridorSet (bitProj sysYes) L ε (regRay hp0 hp1))
      = ENNReal.ofReal (2 * ε / L) * μ (binaryReady L) := by
  have hLne : L ≠ 0 := hL0.ne'
  have hd : ε / L ≤ p := by rw [div_le_iff₀ hL0]; linarith
  have hd' : ε / L ≤ 1 - p := by rw [div_le_iff₀ hL0]; linarith
  have hd0 : 0 ≤ ε / L := by positivity
  have hp0' : (0 : ℝ) ≤ p + ε / L := by linarith
  have hp1' : p + ε / L ≤ 1 := by linarith
  have hm0' : (0 : ℝ) ≤ p - ε / L := by linarith
  have hm1' : p - ε / L ≤ 1 := by linarith
  have hcp := hcal _ hp0' hp1'
  have hcm := hcal _ hm0' hm1'
  refine measure_binaryCorridorSet_of_calibrated (bitProj_isHermitian sysYes)
    (bitProj_mul_self sysYes) hL0 hL hε0 μ hfin (regRay hp0 hp1) (regRay hp0' hp1')
    (regRay hm0' hm1') ?_ ?_ ?_ ?_
  · rw [expectation_sysYes_regRay, expectation_sysYes_regRay]
    field_simp
  · rw [expectation_sysYes_regRay, expectation_sysYes_regRay]
    field_simp
  · rw [expectation_sysYes_regRay]
    exact hcp
  · rw [expectation_sysYes_regRay]
    exact hcm

/-- ★★★ **No calibrated preparation has a gap.** -/
theorem binaryCorridorSet_threeQubit_ne_zero {L ε : ℝ} (hL0 : 0 < L) (hL : L < 1 / 4)
    (hε0 : 0 < ε) (μ : Measure KTorus) (h0 : μ (binaryReady L) ≠ 0)
    (hfin : μ (binaryReady L) ≠ ⊤)
    (hcal : ∀ (r : ℝ) (hr0 : 0 ≤ r) (hr1 : r ≤ 1),
      μ (binaryYesSet (bitProj sysYes) L (regRay hr0 hr1))
        = ENNReal.ofReal r * μ (binaryReady L))
    {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (hεy : ε ≤ L * p) (hεn : ε ≤ L * (1 - p)) :
    μ (binaryCorridorSet (bitProj sysYes) L ε (regRay hp0 hp1)) ≠ 0 := by
  rw [measure_binaryCorridorSet_threeQubit hL0 hL hε0.le μ hfin hcal hp0 hp1 hεy hεn]
  exact mul_ne_zero (ENNReal.ofReal_pos.2 (by positivity)).ne' h0

end CSD.RecordLayer

end
