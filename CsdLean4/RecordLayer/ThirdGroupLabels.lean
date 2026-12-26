/-
Copyright (c) 2026 Zayn Blore. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zayn Blore
-/
module

public import CsdLean4.RecordLayer.ThirdGroupFamily

/-!
# The third group's runs of the second event, with the family's messengers at their places

**Category:** 7-SigmaLayer (the record layer). BACKLOG #447, RS10, owed item (c) of block (24).
No new assumption.

`torus_cross_family_charts` (UD-447) states the third group's five runs of the second event
with each messenger started at the origin of the lattice and its clock at the relative place.
The family's own runs of that event (UD-344) have the messenger `j` prepared at
`famLaterStart L Q k j`, so that the four messengers cross at the event. Here the third group's
runs are stated with those messengers at those places and each clock moved by the same
displacement. The gate reads only the difference of the two sites (`gateOp_translate`), so the
flow is the same flow and the count is the same count.

* `crossClockRunAt` — the run with the messenger's site read as `p.1 + s₀` and the clock at
  `Q k · cv + s₀`;
* ★★ `crossClockRunAt_eq` — **it is the run of `crossClockRun`, for every `s₀`**;
* ★★ `cross_second_event_labelled` — **the third group's five counts of the second event are
  counts of runs whose messengers are the family's second-event messengers, prepared where
  UD-344 prepares them.**

## Exact scope

* **A relabelling of the messenger's sites, as in UD-344.** The messenger's packet is the same
  vector; the gate reads its site index shifted by `s₀`. That a packet prepared at another site
  is this packet with its index shifted is the convention of UD-339 and UD-344 and is not a
  theorem about translated states here.
* **This removes the scope line of UD-447 about translated runs**: the ten runs of the third
  group now carry the family's labels, so its second-event messengers are the ones that cross
  at the family's second event.

References: `specs/future-work.md` (records to spacetime); `specs/BACKLOG.md` #447;
`specs/unified-record-spacetime-plan.md` (UD-339, UD-344, UD-447, UD-450);
`RecordLayer/ThirdGroupFamily.lean` (`crossClockRun`, `CrossTickCounts`);
`RecordLayer/UnifiedTorusTwoEvents.lean` (`gateOp_translate`);
`RecordLayer/UnifiedTorusFamilySecondEvent.lean` (`famLaterStart`).
-/

@[expose] public section

noncomputable section

open CSD.CV CSD.LF4 Projectivization Matrix.UnitaryGroup MeasureTheory NormedSpace Set
open scoped Manifold ContDiff Matrix Matrix.Norms.L2Operator LinearAlgebra.Projectivization
open scoped Topology Kronecker RealInnerProductSpace

namespace CSD.RecordLayer

section Runs

variable {L : ℕ} [NeZero L] {a b : ℕ}

/-- **The run of one clock of the third group with the messenger's sites read from `s₀`**: the
messenger's index `p` sits at `p.1 + s₀` and the clock starts at `Q k · cv + s₀`. -/
def crossClockRunAt {Q k : ℕ} (hk : 1 ≤ k) (hQ : 10 ^ 40 * k ^ 8 ≤ Q) (hL : L = 65536 * Q * k)
    (m : Fin 4) (e₁ : (Fin 3 → ZMod L) × (Fin 2 × Fin 2) ≃ Fin (a + 1))
    (e₂ : ((Fin 3 → ZMod L) × (Fin 2 × Fin 2)) × Fin 2 ≃ Fin (b + 1)) (cv : Fin 3 → ℤ)
    (s₀ : Fin 3 → ZMod L) (s : ℝ) : EchoSigma (a * (b + 1) + b) :=
  coincFlow e₁ e₂
    (latticeDiracHam (L := L) (fun i : Fin 3 => pauli 0 ⊗ₖ pauli i)
      (pauli 2 ⊗ₖ (1 : Matrix (Fin 2) (Fin 2) ℂ)) 2 (famMu k))
    (deviceHamD (L := L) (fun i : Fin 3 => pauli 0 ⊗ₖ pauli i)
      (pauli 2 ⊗ₖ (1 : Matrix (Fin 2) (Fin 2) ℂ)) 2 (famMovMu k)
      (famMovMu k + 16 / (Q : ℝ))) 0
    (gateOp (fun p : (Fin 3 → ZMod L) × (Fin 2 × Fin 2) => p.1 + s₀)
      (shiftedDeviceSiteD (S := Fin 2 × Fin 2) (famMovSite L Q k cv + s₀))
      (fun k' k'' => ¬ torusNear L (fun _ => Real.pi / (20000 * k)) k' k'')
      (levelSwap ((Fin 3 → ZMod L) × (Fin 2 × Fin 2))))
    trainF_periodic (scaledTrainF_periodic (16 / (10 * (Q : ℝ)))) contDiff_trainF
    (contDiff_scaledTrainF (16 / (10 * (Q : ℝ)))) s
    ((idxArenaEquiv (prodIdx e₁ e₂)
      (prodRay (Projectivization.mk ℂ _ (famPacket_ne_zero hk hQ hL m))
        (Projectivization.mk ℂ _
          (famDevice_ne_zero hk hQ hL (famMovMu_pos hk) (dirLo Q crossDir)))), arrivalFibre),
      ((((1 / 12 : ℝ) : CircleFibre)), (0 : AddCircle (1 : ℝ))))

/-- ★★ **The run read from any site is the run read from the origin**: the gate depends only
on the difference of the messenger's site and the clock's. -/
theorem crossClockRunAt_eq {Q k : ℕ} (hk : 1 ≤ k) (hQ : 10 ^ 40 * k ^ 8 ≤ Q)
    (hL : L = 65536 * Q * k) (m : Fin 4)
    (e₁ : (Fin 3 → ZMod L) × (Fin 2 × Fin 2) ≃ Fin (a + 1))
    (e₂ : ((Fin 3 → ZMod L) × (Fin 2 × Fin 2)) × Fin 2 ≃ Fin (b + 1)) (cv : Fin 3 → ℤ)
    (s₀ : Fin 3 → ZMod L) :
    crossClockRunAt hk hQ hL m e₁ e₂ cv s₀ = crossClockRun hk hQ hL m e₁ e₂ cv := by
  funext s
  unfold crossClockRunAt crossClockRun
  rw [gateOp_translate _ _ (rfl : famMovSite L Q k cv + s₀ = famMovSite L Q k cv + s₀)]

/-- ★★ **The third group's counts of the second event, with the family's messengers at their
places.** The five counts of `CrossTickCounts` for the second event are counts of the runs in
which the messenger `m` is prepared at `famLaterStart L Q k m`, as in UD-344, and the clock it
meets starts at `1280 Q k · crossC m` beyond that site; the fifth clock is met by the second
messenger, `9728 Q k` sites along the second axis beyond its site. -/
theorem cross_second_event_labelled {Q k : ℕ} (hk : 1 ≤ k) (hQ : 10 ^ 40 * k ^ 8 ≤ Q)
    (hL : L = 65536 * Q * k) (e₁ : (Fin 3 → ZMod L) × (Fin 2 × Fin 2) ≃ Fin (a + 1))
    (e₂ : ((Fin 3 → ZMod L) × (Fin 2 × Fin 2)) × Fin 2 ≃ Fin (b + 1))
    {u₁ u₂ : Fin 4 → ℝ} {uE₁ uE₂ : ℝ} {C₁ C₂ : Fin 4 → ℕ} {CE₁ CE₂ : ℕ}
    (h : CrossTickCounts hk hQ hL e₁ e₂ u₁ u₂ uE₁ uE₂ C₁ C₂ CE₁ CE₂) :
    (∀ m, IsTickCount {x : EchoSigma (a * (b + 1) + b) | x.2 ∈ readyArc 2}
        {x : EchoSigma (a * (b + 1) + b) | x.2 ∈ displayArc}
        (crossClockRunAt hk hQ hL m e₁ e₂ (fun l => 1280 * crossC m l)
          (famLaterStart L Q k m)) (u₂ m) (C₂ m))
      ∧ IsTickCount {x : EchoSigma (a * (b + 1) + b) | x.2 ∈ readyArc 2}
        {x : EchoSigma (a * (b + 1) + b) | x.2 ∈ displayArc}
        (crossClockRunAt hk hQ hL 1 e₁ e₂ (![0, 9728, 0] : Fin 3 → ℤ)
          (famLaterStart L Q k 1)) uE₂ CE₂ := by
  obtain ⟨-, -, h3, h4⟩ := h
  simp only [crossClockRunAt_eq]
  exact ⟨h3, h4⟩

end Runs

end CSD.RecordLayer

end
