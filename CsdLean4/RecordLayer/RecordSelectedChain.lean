/-
Copyright (c) 2026 Zayn Blore. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zayn Blore
-/
module

public import CsdLean4.RecordLayer.RecordSelectedRegister

/-!
# RecordLayer/RecordSelectedChain: the chain from a register selected by its records

**Category:** 7-SigmaLayer (dynamical measurement). The author's programme of 2026-12-13
("Physical origin of quantum measurement"), Task 5, the first link joined to the chain.
BACKLOG #445.

`RecordSelectedRegister.lean` shows that a register read `Yes` by `n` new pointers is nearly
calibrated, except on a fraction of the selected starts that goes to `0`.
`NearCalibratedChain.lean` shows that from nearly calibrated registers the repeat fails on a
fraction at most `δ` at every link. This module joins the two.

Call a carrier **good for the chain** when, from the roles `s`, `y`, `n`, after every list of
runs each outside its corridor, the repeat of the next measurement on a new pointer contradicts
the first outcome on a fraction at most `δ` of the ready pointers.

## Main results

* `ChainRepeatBound`, `chainGoodCarriers` — the bound at one state, and the carriers that have
  it after every list of runs outside the corridors.
* ★★ `nearSet_subset_chainGoodCarriers` — every nearly calibrated carrier is good for the
  chain.
* ★★ `chain_of_mem_nearSet` — on such a carrier the next measurement has `Yes` fraction equal
  to the weight that the measured factor held at the start.
* ★★★ `tendsto_allYes_not_chainGood` — among the starts with `n` records of `Yes` for "the
  register `y` holds `1` and the register `n` holds `0`", the fraction whose carrier is not good
  for the chain goes to `0` as `n` grows.

## Exact scope

* The selection uses the detector's calibration (UA-24), which is assumed. The weight is not
  derived.
* The `n` selecting runs are `n` independent ready pointers against one carrier. They do not
  act on the carrier: the chain starts from the carrier of the selected start. The selecting
  runs and the chain are composed on one arena in `RecordLayer/SelectThenChain.lean`.
* The bound is `δ`, the same at every link, and never `0`.
* The chain result needs every run outside its corridor; the volume of such lists is not
  computed here.
* The statement is about the fraction among the selected starts. Their volume goes to `0`.
* The weight of the measured factor among the selected starts is treated in
  `RecordLayer/RecordSelectedFactor.lean`.
* Diagonal projectors, the system with two registers on `ℂ⁸`.

## References

`RecordLayer/RecordSelectedRegister.lean` (`tendsto_allYes_not_near_threeQubit`);
`RecordLayer/NearCalibratedChain.lean` (`nearCalibrated_chain`, `nearSet`);
`RecordLayer/RegisterChain.lean` (`registerChain`, `chainOutside`, `factorYes`);
`RecordLayer/FirstLink.lean` (`ChainHolds`);
`specs/unified-record-spacetime-plan.md` (UA-24); `specs/BACKLOG.md` #445; `specs/future-work.md`.
-/

@[expose] public section

noncomputable section

open Projectivization MeasureTheory Set Filter CSD.LF4 Matrix.UnitaryGroup
open scoped Manifold ContDiff LinearAlgebra.Projectivization Matrix.Norms.L2Operator Topology
open scoped Matrix ENNReal

namespace CSD.RecordLayer

/-- At the state `s`: after a first `Yes` outside the corridor the new pointers that say `No`
are a fraction at most `δ` of the ready pointers, and after a first `No` the new pointers that
say `Yes` are. -/
def ChainRepeatBound (L ε δ : ℝ) (s : ChainState) : Prop :=
  ∀ q : KTorus,
    (chainPointer L s q ∈ Ioc (3 * L + ε) (4 * L) →
      volume (binaryNoSet (bitProj (factorYes (s.1 0))) L
        (repeatProtocol (bitProj (factorYes (s.1 0)))
          ((factorSwap (s.1 0) (s.1 1)).permMatrix ℂ)
          ((factorSwap (s.1 0) (s.1 2)).permMatrix ℂ) L ε (s.2, q)).1)
        ≤ ENNReal.ofReal δ * volume (binaryReady L))
    ∧ (chainPointer L s q ∈ Ioc (2 * L) (3 * L - ε) →
      volume (binaryYesSet (bitProj (factorYes (s.1 0))) L
        (repeatProtocol (bitProj (factorYes (s.1 0)))
          ((factorSwap (s.1 0) (s.1 1)).permMatrix ℂ)
          ((factorSwap (s.1 0) (s.1 2)).permMatrix ℂ) L ε (s.2, q)).1)
        ≤ ENNReal.ofReal δ * volume (binaryReady L))

/-- The carriers that are good for the chain: from the roles `s`, `y`, `n`, after every list of
runs each outside its corridor, the repeat bound `δ` holds. -/
def chainGoodCarriers (L ε δ : ℝ) : Set (CPN (7 + 1)) :=
  {x | ∀ qs : List KTorus, chainOutside L ε ((1 : Equiv.Perm (Fin 3)), x) qs →
    ChainRepeatBound L ε δ (registerChain L ε ((1 : Equiv.Perm (Fin 3)), x) qs)}

variable {L ε δ : ℝ}

/-- A carrier holds its own weights for the roles `s`, `y`, `n`. -/
theorem chainHolds_one (x : CPN (7 + 1)) :
    ChainHolds (fun i => expectation (bitProj (factorYes i)) x)
      ((1 : Equiv.Perm (Fin 3)), x) :=
  ⟨rfl, rfl, rfl⟩

/-- ★★ **On a nearly calibrated carrier the chain runs with error at most `δ`.** After any list
of runs, each outside its corridor, the next measurement has `Yes` fraction equal to the weight
that the measured factor held at the start, and the repeat bound `δ` holds. -/
theorem chain_of_mem_nearSet (hL0 : 0 < L) (hL : L < 1 / 8) (hε0 : 0 < ε) (hε : ε < L)
    {x : CPN (7 + 1)} (hx : x ∈ nearSet regYYes regNYes δ) (qs : List KTorus)
    (hout : chainOutside L ε ((1 : Equiv.Perm (Fin 3)), x) qs) :
    volume (binaryYesSet
        (bitProj (factorYes ((registerChain L ε ((1 : Equiv.Perm (Fin 3)), x) qs).1 0))) L
        (registerChain L ε ((1 : Equiv.Perm (Fin 3)), x) qs).2)
      = ENNReal.ofReal (expectation (bitProj sysYes) x) * volume (binaryReady L)
    ∧ ChainRepeatBound L ε δ (registerChain L ε ((1 : Equiv.Perm (Fin 3)), x) qs) := by
  have h := nearCalibrated_chain (δ := δ) hL0 hL hε0 hε qs ((1 : Equiv.Perm (Fin 3)), x)
    (chainHolds_one x) hx.1 hx.2 hout
  exact ⟨h.2.1, h.2.2⟩

/-- ★★ Every nearly calibrated carrier is good for the chain. -/
theorem nearSet_subset_chainGoodCarriers (hL0 : 0 < L) (hL : L < 1 / 8) (hε0 : 0 < ε)
    (hε : ε < L) : nearSet regYYes regNYes δ ⊆ chainGoodCarriers L ε δ :=
  fun _ hx qs hout => (chain_of_mem_nearSet hL0 hL hε0 hε hx qs hout).2

/-- ★★★ **The chain from a register selected by its records.** With `Q` = "the register `y`
holds `1` and the register `n` holds `0`", among the starts with `n` records of `Yes` the
fraction whose carrier is not good for the chain goes to `0` as `n` grows. On the rest, the
repeat fails on a fraction at most `δ` at every link. -/
theorem tendsto_allYes_not_chainGood (hL0 : 0 < L) (hL : L < 1 / 8) (hε0 : 0 < ε) (hε : ε < L)
    (p₀ : CPN (7 + 1)) (hδ0 : 0 < δ) (hδ : δ ≤ 1) :
    Tendsto (fun n : ℕ =>
      ((fsMeasure p₀).prod (volume : Measure (Fin n → KTorus)))
          (allYesStarts (bitProj (regYYes \ regNYes)) L n (chainGoodCarriers L ε δ)ᶜ)
        / ((fsMeasure p₀).prod (volume : Measure (Fin n → KTorus)))
          (allYesStarts (bitProj (regYYes \ regNYes)) L n univ)) atTop (𝓝 0) := by
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
    (tendsto_allYes_not_near_threeQubit hL0 (by linarith : L < 1 / 4) p₀ hδ0 hδ)
    (fun n => zero_le) fun n => ?_
  exact ENNReal.div_le_div_right (measure_mono (allYesStarts_mono n
    (compl_subset_compl.2 (nearSet_subset_chainGoodCarriers hL0 hL hε0 hε)))) _

end CSD.RecordLayer

end
