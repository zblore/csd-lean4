/-
Copyright (c) 2026 Zayn Blore. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zayn Blore
-/
module

public import CsdLean4.RecordLayer.PointerReset

/-!
# RecordLayer/FreshPointer: a reset pointer that is as good as new

**TERM-SCOPE(Hamiltonian)** — this module uses the *restricted* sense of "Hamiltonian";
`specs/TERMS.md` records what is backed and what is not.

**Category:** 7-SigmaLayer (dynamical measurement). The author's programme of 2026-12-13
("Physical origin of quantum measurement"), Task 5, the fresh pointer. BACKLOG #445.

`PointerReset.lean` builds a reset that returns the pointer to the ready pairs, and shows that
this reset pointer still holds the record. This module asks whether another reset can do
better.

Fix the carrier. The pointers that say `Yes` fill a part of the ready pairs of volume
`p · vol(ready)`. A reset pointer is *as good as new given `Yes`* when these pointers, after the
reset, are spread evenly over all the ready pairs: the image of the volume on the `Yes` pointers
is `p` times the volume on the ready pairs.

**No invertible volume-preserving map of the pointer torus does this** when `0 < p < 1`. Such a
map carries the `Yes` pointers onto a set of the same volume `p · vol(ready)`, with density `1`
on it. The even spread has density `p` on a set of volume `vol(ready)`. The two differ.

So a reset that gives a pointer as good as new must act on the pointers of this carrier by a map
that is not invertible or does not preserve the pointer's volume: it must stretch the `Yes`
pointers by the factor `1 / p`.

## Main results

* ★★ `map_restrict_ne_smul_restrict` — the statement for any measure space: a measure-preserving
  equivalence does not carry the volume on a set `Y` to `c` times the volume on a set `R`, for
  `0 < c < 1` and `0 < μ R < ∞`.
* ★★★ `no_fresh_pointer_of_equiv` — the statement for the detector's `Yes` pointers.

## Exact scope

* The hypothesis is on the map of the pointer torus at one fixed carrier: it is a measurable
  equivalence and it preserves the volume. A turn of the pointer by an amount that depends on
  the carrier is such a map. It is not proved here that every composition of the flows of this
  corpus acts on the pointer in this way at a fixed carrier.
* Invertibility is used in the proof. Nothing is claimed for a volume-preserving map that is not
  invertible.
* Nothing is claimed for a reset that stretches the pointer's volume at a fixed carrier. The
  arena's volume is preserved by every flow, so such a reset must compress the carriers in
  exchange. That reset is not built and is not excluded. The carrier volume it must use is
  computed in `RecordLayer/FreshPointerPrice.lean` (`fresh_reset_price`).
* The statement is for the `Yes` pointers. The same general statement applies to the `No`
  pointers with `1 − p`.
* The detector's calibration (UA-24) is assumed. The weight is not derived.

## References

`RecordLayer/PointerReset.lean` (`pointerReset_yes`, `not_yes_after_yes_of_pointerReset`);
`RecordLayer/BinaryPreparationGap.lean` (`binaryYesSet`, `measurableSet_binaryYesSet`);
`RecordLayer/HamiltonianBinaryMeasurement.lean` (`volume_binaryYes`, `volume_binaryReady`);
`specs/unified-record-spacetime-plan.md` (UA-24); `specs/BACKLOG.md` #445; `specs/future-work.md`.
-/

@[expose] public section

noncomputable section

open Projectivization MeasureTheory Set Filter CSD.LF4
open scoped Manifold ContDiff LinearAlgebra.Projectivization Matrix.Norms.L2Operator Topology
open scoped Matrix ENNReal

namespace CSD.RecordLayer

/-- ★★ **A measure-preserving equivalence does not thin a set out.** It does not carry the
measure on `Y` to `c` times the measure on `R`, for `0 < c < 1` and `0 < μ R < ∞`. -/
theorem map_restrict_ne_smul_restrict {α : Type*} [MeasurableSpace α] {μ : Measure α}
    (e : α ≃ᵐ α) (he : MeasurePreserving e μ μ) {Y R : Set α} (hY : MeasurableSet Y)
    {c : ℝ≥0∞} (hc0 : c ≠ 0) (hc1 : c < 1) (hR0 : μ R ≠ 0) (hRfin : μ R ≠ ⊤) :
    Measure.map e (μ.restrict Y) ≠ c • μ.restrict R := fun h => by
  have hZ : MeasurableSet (e '' Y) := e.measurableSet_image.2 hY
  have hpre : e ⁻¹' (e '' Y) = Y := e.injective.preimage_image Y
  have hmass : μ Y = c * μ R := by
    have := congrArg (fun m : Measure α => m univ) h
    simpa [Measure.map_apply e.measurable MeasurableSet.univ] using this
  have hYZ : μ Y ≤ c * μ Y := by
    have h1 := congrArg (fun m : Measure α => m (e '' Y)) h
    simp only [Measure.map_apply e.measurable hZ, hpre, Measure.restrict_apply_self,
      Measure.smul_apply, Measure.restrict_apply hZ, smul_eq_mul] at h1
    have h2 : μ (e '' Y) = μ Y := by
      rw [← he.measure_preimage hZ.nullMeasurableSet, hpre]
    calc μ Y = c * μ (e '' Y ∩ R) := h1
      _ ≤ c * μ (e '' Y) := by gcongr; exact inter_subset_left
      _ = c * μ Y := by rw [h2]
  have hY0 : μ Y ≠ 0 := by
    rw [hmass]
    exact mul_ne_zero hc0 hR0
  have hYfin : μ Y ≠ ⊤ := by
    rw [hmass]
    exact ENNReal.mul_ne_top hc1.ne_top hRfin
  have hle : c * μ Y ≤ 1 * μ Y := by gcongr
  have heq : c * μ Y = 1 * μ Y := le_antisymm hle (by rw [one_mul]; exact hYZ)
  exact hc1.ne ((ENNReal.mul_left_inj hY0 hYfin).1 heq)

/-- ★★★ **No pointer as good as new from an invertible volume-preserving map of the pointer.**
Fix a carrier with `0 < ⟨P⟩ < 1`. No measure-preserving equivalence of the pointer torus spreads
the `Yes` pointers evenly over the ready pairs. -/
theorem no_fresh_pointer_of_equiv {N : ℕ} {P : Matrix (Fin (N + 1)) (Fin (N + 1)) ℂ}
    (hP : P.IsHermitian) (hPP : P * P = P) {L : ℝ} (hL0 : 0 < L) (hL : L < 1 / 4)
    (x : CPN (N + 1)) (hp0 : 0 < expectation P x) (hp1 : expectation P x < 1)
    (e : KTorus ≃ᵐ KTorus) (he : MeasurePreserving e (volume : Measure KTorus) volume) :
    Measure.map e ((volume : Measure KTorus).restrict (binaryYesSet P L x))
      ≠ ENNReal.ofReal (expectation P x) • (volume : Measure KTorus).restrict (binaryReady L) := by
  refine map_restrict_ne_smul_restrict e he (measurableSet_binaryYesSet hP hPP hL0 hL x)
    (by simpa using hp0) (by simpa using hp1) ?_ ?_
  · rw [volume_binaryReady hL0.le (by linarith)]
    simpa using hL0
  · rw [volume_binaryReady hL0.le (by linarith)]
    exact ENNReal.ofReal_ne_top

end CSD.RecordLayer

end
