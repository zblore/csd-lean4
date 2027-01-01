/-
Copyright (c) 2026 Zayn Blore. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zayn Blore
-/
module

public import CsdLean4.RecordLayer.PreparationIndependence
public import CsdLean4.RecordLayer.FirstLink

/-!
# A new pair's fibre point stays independent of an apparatus that a detector's flow has used

**Category:** 7-SigmaLayer (the record layer). The author's programme "Emergence of
Lorentzian Spacetime and Relativistic Causality from Sigma" (2026-12-31), the open item 6 of
`specs/lorentzian-causality-programme.md` §24.4 (M7 (b)); BACKLOG #449. Assumption UA-28 is
examined, not changed; no new assumption.

**What was there.** `RecordLayer/PreparationIndependence.lean` (LC1): a product law of a
history and a fibre point stays a product law when the history moves by a map of the
history alone (`prepared_pair_independent_of_history`), stated for any measurable map and
with no flow of the corpus put in. `RecordLayer/FirstLink.lean` (#445): the detector's flow
preserves the arena's volume (`measurePreserving_binaryFlow`).
`RecordLayer/OutcomeJointLaw.lean` (#445): two runs with a new pointer have a product law,
and with the reset pointer they do not (`joint_law_new_pointer`); that is about the
apparatus's own pointer, not about a coordinate that comes with a new pair.

**What is here.** The detector's flow of the corpus as the history's map.

* ★★ `fibre_independent_after_history` — for any map of the apparatus's arena that
  preserves its volume, the law of (apparatus, new fibre point) after the map is the
  product it was;
* ★★★ `fibre_independent_after_binaryFlow` — **after the smooth binary detector's flow, for
  any projector and any flow time**, the apparatus's state and a coordinate the flow has not
  touched have the product law of the arena's volume and the coordinate's law;
* ★★ `prepIndependent_after_binaryFlow` — so the two are independent in the sense of
  `PrepIndependent`, which is the hypothesis of `no_signalling_of_pairs_fibre_point`.

## What this establishes

UA-28's premise is kept by a flow of the corpus: an apparatus used by the detector of #445
carries no information about a coordinate its flow did not touch.

## Exact scope

* **Kept, not produced.** The product law at the start is assumed. The theorem says the
  detector's flow does not destroy it.
* **"Not touched" is in the statement**: the map acts on the apparatus's arena and leaves
  the other coordinate where it is. That a new pair's coordinate is of that kind is what
  UA-28 assumes; no flow of the corpus prepares a pair.
* **The arena's volume** is the law of the apparatus's state; it is a finite measure, not
  normalised here.

References: `specs/future-work.md` (records to spacetime); `specs/BACKLOG.md` #449, #445;
`specs/lorentzian-causality-programme.md` (§9, §24.4, §25);
`specs/unified-record-spacetime-plan.md` (UA-28, UD-545, UD-564);
`RecordLayer/PreparationIndependence.lean` (`prepared_pair_independent_of_history`,
`PrepIndependent`, `prepIndependent_prod`); `RecordLayer/FirstLink.lean`
(`measurePreserving_binaryFlow`); `RecordLayer/HamiltonianBinaryMeasurement.lean`
(`binaryFlow`); `RecordLayer/FibrePointKnowledge.lean`
(`no_signalling_of_pairs_fibre_point`); `RecordLayer/OutcomeJointLaw.lean`
(`joint_law_new_pointer`).
-/

@[expose] public section

noncomputable section

open MeasureTheory CSD.LF4
open scoped ContDiff

namespace CSD.RecordLayer

section History

variable {Ω Λ : Type*} [MeasurableSpace Ω] [MeasurableSpace Λ]

/-- ★★ **A volume-preserving history keeps the product law.** -/
theorem fibre_independent_after_history (ν : Measure Ω) [SFinite ν] (μ : Measure Λ)
    [SFinite μ] {F : Ω → Ω} (hF : MeasurePreserving F ν ν) :
    (ν.prod μ).map (fun p : Ω × Λ => (F p.1, p.2)) = ν.prod μ := by
  have h := prepared_pair_independent_of_history ν μ μ hF.measurable
    (g := fun _ l => l) measurable_snd (Filter.Eventually.of_forall fun _ => Measure.map_id)
  rwa [hF.map_eq] at h

end History

section Detector

variable {N : ℕ} {Λ : Type*} [MeasurableSpace Λ]

/-- ★★★ **After the detector's flow, a coordinate it has not touched is independent of the
apparatus.** -/
theorem fibre_independent_after_binaryFlow (P : Matrix (Fin (N + 1)) (Fin (N + 1)) ℂ)
    {f : ℝ → ℝ} (hf : Function.Periodic f 1) (hc : ContDiff ℝ ∞ f) (t : ℝ) (μ : Measure Λ)
    [SFinite μ] :
    ((arenaVolume N).prod μ).map (fun p => (binaryFlow P hf hc t p.1, p.2))
      = (arenaVolume N).prod μ :=
  fibre_independent_after_history (arenaVolume N) μ (measurePreserving_binaryFlow P hf hc t)

/-- ★★ The law after the detector's flow has independent sides. -/
theorem prepIndependent_after_binaryFlow (P : Matrix (Fin (N + 1)) (Fin (N + 1)) ℂ)
    {f : ℝ → ℝ} (hf : Function.Periodic f 1) (hc : ContDiff ℝ ∞ f) (t : ℝ) (μ : Measure Λ)
    [SFinite μ] :
    PrepIndependent
      (((arenaVolume N).prod μ).map (fun p => (binaryFlow P hf hc t p.1, p.2))) := by
  rw [fibre_independent_after_binaryFlow]
  exact prepIndependent_prod _ _

end Detector

end CSD.RecordLayer

end
