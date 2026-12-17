/-
Copyright (c) 2026 Zayn Blore. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zayn Blore
-/
module

public import CsdLean4.RecordLayer.ReusedPointer

/-!
# RecordLayer/ReusedPointerRecord: what the reused pointer records under one energy

**Category:** 7-SigmaLayer (dynamical measurement). The author's programme of 2026-12-13
("Physical origin of quantum measurement"), Task 5, the reuse of the apparatus. BACKLOG #445.

`ReusedPointer.lean` uses the same pointer again without a reset. The place of the exchange
controls of each run is chosen there from the earlier records. This module asks what one energy
fixed in advance can do. There are two answers.

1. **The pointer's record is made by the detector's own energy.** After `n + 1` runs the
   pointer pair is the one that the detector alone leaves after the time `(n + 1) L`
   (`reusedFinal_eq_binaryFlow`). The detector's energy does not depend on the records, so the
   count of `Yes` is written on the pointer by one flow of one energy fixed in advance. The
   exchanges and their turns act on the carrier only.
2. **The pointer does not hold the single outcomes.** There are two calibrated carriers, with
   measured weights `3/4` and `2/5`, and two ready pointers, such that the first gives
   `No, Yes`, the second gives `Yes, No`, and after the two runs the two pointer pairs are equal
   (`reused_same_pointer_different_records`). So no set of pointer pairs tells, for every
   carrier, whether the second run said `Yes`, or whether the first did
   (`no_pointer_readout_of_outcome`). A control that reads the pointer pair alone and is the
   same for every carrier therefore cannot open the exchange of the second run on `Yes` and
   keep it shut on `No`.

## Main results

* ★★ `reusedFinal_eq_binaryFlow` — answer 1.
* `mem_resetAngles_two`.
* ★★★ `reused_same_pointer_different_records`, ★★ `no_pointer_readout_of_outcome` — answer 2.

## Exact scope

* Answer 1 is about the pointer pair after realised histories, every run outside its corridor,
  on a carrier calibrated at the start. It does not say that the carrier after the detector
  alone is the carrier after the runs: the exchanges move the carrier.
* Answer 2 compares two carriers of different measured weight. Nothing is claimed for a control
  made for one known weight. Nothing is claimed for a control that also reads the carrier; the
  registers of the carrier hold the roles, and an energy that reads them is not built here.
* Answer 2 needs `ε ≤ L / 10`.
* So one energy fixed in advance gives the count on the pointer. The exchange of each run,
  which writes the single outcome on the carrier, is still switched from the earlier records.
* The detector's calibration (UA-24) is assumed throughout. The weight is not derived.
* Three qubits, `N = 7`.

## References

`RecordLayer/ReusedPointer.lean` (`reusedHistory_iff`, `reusedFinal_spec`);
`RecordLayer/ResetChain.lean` (`resetAngles`); `RecordLayer/PointerReset.lean`
(`binaryFlow_snd`); `RecordLayer/RecordControlledChain.lean` (energies fixed in advance for the
chain with a new pointer torus for every run); `specs/unified-record-spacetime-plan.md`
(UA-24); `specs/BACKLOG.md` #445; `specs/future-work.md`.
-/

@[expose] public section

noncomputable section

open Projectivization MeasureTheory Set Filter CSD.LF4
open scoped Manifold ContDiff LinearAlgebra.Projectivization Matrix.Norms.L2Operator Topology
open scoped Matrix ENNReal

namespace CSD.RecordLayer

section Record

variable {p L ε : ℝ}

/-! ### The pointer's record is made by the detector alone -/

/-- ★★ **After `n + 1` runs without a reset the pointer pair is the one that the detector alone
leaves after the time `(n + 1) L`.** -/
theorem reusedFinal_eq_binaryFlow (hL0 : 0 < L) (hL : L < 1 / 8) (hε0 : 0 < ε) (hε : ε < L)
    (n : ℕ) (a : ℝ) (s : ChainState) (q : KTorus) (b : Fin (n + 1) → Bool)
    (h : ChainHolds ![p, 1, 0] s) (hb : reusedHistory L ε (n + 1) a s q b) :
    reusedFinal L ε (n + 1) a s q b
      = (binaryFlow (bitProj (factorYes (s.1 0))) rampF_periodic contDiff_rampF
          (((n + 1 : ℕ) : ℝ) * L) (s.2, q)).2 := by
  have hP := bitProj_isHermitian (N := 7) (factorYes (s.1 0))
  have hw0 : expectation (bitProj (factorYes (s.1 0))) s.2 = p := h.1
  have hready := ((reusedHistory_iff hL0 hL hε0 hε (n + 1) a s q b h).1 hb).2 (Nat.succ_pos n)
  obtain ⟨i2, i1, -⟩ := reusedFinal_spec hL0 hL hε0 hε (n + 1) a s q b h hb
  rw [binaryFlow_snd hP _ s.2 (θ := q) hready, hw0]
  refine Prod.ext ?_ i2
  rw [i1]
  show q.1 + _ = q.1 + _
  congr 2
  ring

/-! ### The pointer does not hold the single outcomes -/

/-- The first angles that realise two outcomes. -/
theorem mem_resetAngles_two (b : Fin 2 → Bool) (θ : ℝ) :
    θ ∈ resetAngles L ε p 2 b
      ↔ θ ∈ cond (b 0) (Ioc (L * (1 - p) + ε) L) (Ioc 0 (L * (1 - p) - ε))
        ∧ θ + L * p - cond (b 0) L 0
          ∈ cond (b 1) (Ioc (L * (1 - p) + ε) L) (Ioc 0 (L * (1 - p) - ε)) := by
  constructor
  · rintro ⟨h1, h2, -⟩
    exact ⟨h1, h2⟩
  · rintro ⟨h1, h2⟩
    exact ⟨h1, h2, trivial⟩

/-- ★★★ **The same pointer after different records.** On a carrier with measured weight `3/4`
the pointer with first angle `L / 10` gives `No, Yes`. On a carrier with measured weight `2/5`
the pointer with first angle `4L / 5` gives `Yes, No`. After the two runs, without a reset, the
two pointer pairs are equal. -/
theorem reused_same_pointer_different_records (hL0 : 0 < L) (hL : L < 1 / 8) (hε0 : 0 < ε)
    (hε : ε ≤ L / 10) (s₁ s₂ : ChainState) (h₁ : ChainHolds ![3 / 4, 1, 0] s₁)
    (h₂ : ChainHolds ![2 / 5, 1, 0] s₂) (φ : AddCircle (1 : ℝ))
    (hφ : rep φ ∈ Ioc (0 : ℝ) (1 / 32)) :
    reusedHistory L ε 2 0 s₁ (((L / 10 : ℝ) : AddCircle (1 : ℝ)), φ) ![false, true]
      ∧ reusedHistory L ε 2 0 s₂ (((4 * L / 5 : ℝ) : AddCircle (1 : ℝ)), φ) ![true, false]
      ∧ reusedFinal L ε 2 0 s₁ (((L / 10 : ℝ) : AddCircle (1 : ℝ)), φ) ![false, true]
        = reusedFinal L ε 2 0 s₂ (((4 * L / 5 : ℝ) : AddCircle (1 : ℝ)), φ) ![true, false] := by
  have hεL : ε < L := by linarith
  have hr1 : rep (((L / 10 : ℝ) : AddCircle (1 : ℝ)) - ((0 : ℝ) : AddCircle (1 : ℝ)))
      = L / 10 := by
    rw [AddCircle.coe_zero, sub_zero]
    exact rep_coe_of_mem_Ioc ⟨by linarith, by linarith⟩
  have hr2 : rep (((4 * L / 5 : ℝ) : AddCircle (1 : ℝ)) - ((0 : ℝ) : AddCircle (1 : ℝ)))
      = 4 * L / 5 := by
    rw [AddCircle.coe_zero, sub_zero]
    exact rep_coe_of_mem_Ioc ⟨by linarith, by linarith⟩
  have hb1 : reusedHistory L ε 2 0 s₁ (((L / 10 : ℝ) : AddCircle (1 : ℝ)), φ)
      ![false, true] := by
    rw [reusedHistory_iff hL0 hL hε0 hεL 2 0 s₁ _ _ h₁]
    refine ⟨?_, fun _ => hφ⟩
    show rep (((L / 10 : ℝ) : AddCircle (1 : ℝ)) - ((0 : ℝ) : AddCircle (1 : ℝ))) ∈ _
    rw [hr1, mem_resetAngles_two]
    refine ⟨?_, ?_⟩
    · show L / 10 ∈ Ioc 0 (L * (1 - 3 / 4) - ε)
      exact ⟨by linarith, by linarith⟩
    · show L / 10 + L * (3 / 4) - 0 ∈ Ioc (L * (1 - 3 / 4) + ε) L
      exact ⟨by linarith, by linarith⟩
  have hb2 : reusedHistory L ε 2 0 s₂ (((4 * L / 5 : ℝ) : AddCircle (1 : ℝ)), φ)
      ![true, false] := by
    rw [reusedHistory_iff hL0 hL hε0 hεL 2 0 s₂ _ _ h₂]
    refine ⟨?_, fun _ => hφ⟩
    show rep (((4 * L / 5 : ℝ) : AddCircle (1 : ℝ)) - ((0 : ℝ) : AddCircle (1 : ℝ))) ∈ _
    rw [hr2, mem_resetAngles_two]
    refine ⟨?_, ?_⟩
    · show 4 * L / 5 ∈ Ioc (L * (1 - 2 / 5) + ε) L
      exact ⟨by linarith, by linarith⟩
    · show 4 * L / 5 + L * (2 / 5) - L ∈ Ioc 0 (L * (1 - 2 / 5) - ε)
      exact ⟨by linarith, by linarith⟩
  refine ⟨hb1, hb2, ?_⟩
  obtain ⟨i2, i1, -⟩ := reusedFinal_spec hL0 hL hε0 hεL 2 0 s₁ _ _ h₁ hb1
  obtain ⟨j2, j1, -⟩ := reusedFinal_spec hL0 hL hε0 hεL 2 0 s₂ _ _ h₂ hb2
  refine Prod.ext ?_ (i2.trans j2.symm)
  rw [i1, j1]
  show ((L / 10 : ℝ) : AddCircle (1 : ℝ)) + _ = ((4 * L / 5 : ℝ) : AddCircle (1 : ℝ)) + _
  rw [← AddCircle.coe_add, ← AddCircle.coe_add]
  congr 1
  push_cast
  ring

/-- ★★ **No reading of the pointer tells a single outcome for every carrier.** For `i = 0` or
`1`, no set of pointer pairs contains the pointer after two runs exactly when run `i` said
`Yes`, for all calibrated carriers. -/
theorem no_pointer_readout_of_outcome (hL0 : 0 < L) (hL : L < 1 / 8) (hε0 : 0 < ε)
    (hε : ε ≤ L / 10) (Y : Set KTorus) (i : Fin 2) :
    ¬ ∀ (p : ℝ) (s : ChainState) (q : KTorus) (b : Fin 2 → Bool), ChainHolds ![p, 1, 0] s →
      reusedHistory L ε 2 0 s q b → (reusedFinal L ε 2 0 s q b ∈ Y ↔ b i = true) := by
  intro hY
  have hφ : rep (((1 / 64 : ℝ) : AddCircle (1 : ℝ))) ∈ Ioc (0 : ℝ) (1 / 32) := by
    rw [rep_coe_of_mem_Ioc ⟨by norm_num, by norm_num⟩]
    exact ⟨by norm_num, by norm_num⟩
  have h₁ := chainCalibrated_regRay (p := 3 / 4) (by norm_num) (by norm_num)
  have h₂ := chainCalibrated_regRay (p := 2 / 5) (by norm_num) (by norm_num)
  obtain ⟨hb1, hb2, he⟩ := reused_same_pointer_different_records hL0 hL hε0 hε _ _ h₁ h₂ _ hφ
  have k1 := hY _ _ _ _ h₁ hb1
  have k2 := hY _ _ _ _ h₂ hb2
  rw [he] at k1
  have hk := k1.symm.trans k2
  fin_cases i
  · exact absurd (hk.2 rfl) (by decide)
  · exact absurd (hk.1 rfl) (by decide)

end Record

end CSD.RecordLayer
