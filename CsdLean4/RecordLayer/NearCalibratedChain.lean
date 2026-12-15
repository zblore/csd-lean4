/-
Copyright (c) 2026 Zayn Blore. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zayn Blore
-/
module

public import CsdLean4.RecordLayer.FirstLink
public import CsdLean4.LF4.TypicalityForcing

/-!
# RecordLayer/NearCalibratedChain: registers that hold `1 − δ` and `δ`

**Category:** 7-SigmaLayer (dynamical measurement). The author's programme of 2026-12-13
("Physical origin of quantum measurement"), Task 5, the chain on carriers of positive volume.
BACKLOG #445.

`FirstLink.lean` shows that registers holding exactly `1` and `0` are a set of carriers of
volume `0`. This module takes registers that hold at least `1 − δ` and at most `δ`, and proves
three things.

**The repeat fails on a fraction at most `δ`.** On any carrier, after a first `Yes` outside the
corridor, a new pointer through the same detector says `Yes` on the fraction that the register
of `1` held, and after a first `No` on the fraction that the register of `0` held. So the new
pointers that contradict the first outcome are a fraction `1 − b ≤ δ` after `Yes` and `c ≤ δ`
after `No`.

**The error does not grow along the chain.** The weights that the roles name are constant
(`chainHolds_registerChain`), so at every link the next measurement has `Yes` fraction equal to
the starting weight of the measured factor, and the repeat fails on a fraction at most the same
`δ`.

**Such carriers have positive volume, and it goes to `0` with `δ`.** For `δ > 0` the carriers
whose registers hold at least `1 − δ` and at most `δ` contain a nonempty open set. As `δ → 0`
their volume falls below any positive bound.

## Main results

* `volume_repeat_after_yes`, `volume_repeat_after_no` — the new pointer's `Yes` and `No`
  volumes after each first outcome, on any carrier.
* `volume_yes_then_no`, `volume_no_then_yes` — the volume of the pairs (first pointer outside
  the corridor, new pointer) whose two outcomes disagree.
* `chainHolds_next_yes`, `chainHolds_repeat_le` — on a state of the chain holding the weights
  `w`: the `Yes` fraction is `w 0` and the repeat fails on a fraction at most `δ`.
* ★★★ `nearCalibrated_chain` — the same after any list of runs outside their corridors.
* `nearSet`, ★★ `arenaVolume_nearSet_pos`, ★★ `exists_arenaVolume_nearSet_lt` — the volume of
  the nearly calibrated carriers is positive, and below any positive bound for small `δ`.
* `arenaVolume_nearSet_threeQubit_pos`, `exists_arenaVolume_chainNear_lt` — the same for the
  system with two registers.

## Exact scope

* The bound `δ` is on the fraction of new pointers, for a first pointer outside the corridor.
  The first pointers in the corridor (volume at most `2ε / 32`) are not covered.
* The volume of the nearly calibrated carriers is shown positive and shown to tend to `0`. Its
  rate, `δ⁶` for the system with two registers, is in `RecordLayer/NearCalibratedRate.lean`.
* The chain result needs every run outside its corridor; the volume of such lists is not
  computed.
* Positivity needs one exactly calibrated carrier as a witness; it is exhibited for the roles
  `s`, `y`, `n` of the system with two registers.
* Diagonal projectors only.
* The detector's calibration (UA-24) is assumed throughout. The weight is not derived.

## References

`RecordLayer/FirstLink.lean` (`chainHolds_registerChain`, `supportSubmodule`);
`RecordLayer/OutcomeJointLaw.lean` (`jointSet`, `volume_jointSet_yes`, `volume_jointSet_no`);
`RecordLayer/RegisterFromRecord.lean`; `LF4/TypicalityForcing.lean`
(`fsMeasure_pos_of_isOpen`); `Thermo/SectorRestriction.lean` (`kMuL_preimage_fst`);
`specs/unified-record-spacetime-plan.md` (UA-24); `specs/BACKLOG.md` #445; `specs/future-work.md`.
-/

@[expose] public section

noncomputable section

open Projectivization MeasureTheory Set Filter CSD.LF4 Matrix.UnitaryGroup
open scoped Manifold ContDiff LinearAlgebra.Projectivization Matrix.Norms.L2Operator Topology
open scoped Matrix ENNReal

namespace CSD.RecordLayer

/-! ### The repeat on any carrier -/

section General

variable {N : ℕ} {σ : Equiv.Perm (Fin (N + 1))} {A B C : Finset (Fin (N + 1))}

/-- After a first `Yes` outside the corridor, on any carrier, a new pointer through the same
detector says `Yes` on the fraction that the register of `1` held, and `No` on the rest. -/
theorem volume_repeat_after_yes (hσ : ∀ i, σ (σ i) = i) (hAB : ∀ i, σ i ∈ A ↔ i ∈ B)
    {Sn : Matrix (Fin (N + 1)) (Fin (N + 1)) ℂ} (hSn : Sn.IsHermitian) {L ε : ℝ}
    (hL0 : 0 < L) (hL : L < 1 / 8) (hε0 : 0 < ε) (hε : ε < L) (x : CPN (N + 1)) (q : KTorus)
    (hq : rep (binaryFlow (bitProj A) rampF_periodic contDiff_rampF L (x, q)).2.1
      ∈ Ioc (3 * L + ε) (4 * L)) :
    volume (binaryYesSet (bitProj A) L
        (repeatProtocol (bitProj A) (σ.permMatrix ℂ) Sn L ε (x, q)).1)
      = ENNReal.ofReal (expectation (bitProj B) x) * volume (binaryReady L)
    ∧ volume (binaryNoSet (bitProj A) L
        (repeatProtocol (bitProj A) (σ.permMatrix ℂ) Sn L ε (x, q)).1)
      = ENNReal.ofReal (1 - expectation (bitProj B) x) * volume (binaryReady L) := by
  have e := expectation_bitProj_repeatProtocol_yes hσ A hAB hSn hL hε0 hε x q hq
  have hy := volume_binaryYes (bitProj_isHermitian A) (bitProj_mul_self A) rampF_periodic
    contDiff_rampF rampF_hramp hL0 (by linarith : L < 1 / 4)
    (repeatProtocol (bitProj A) (σ.permMatrix ℂ) Sn L ε (x, q)).1
  have hn := volume_binaryNo (bitProj_isHermitian A) (bitProj_mul_self A) rampF_periodic
    contDiff_rampF rampF_hramp hL0 (by linarith : L < 1 / 4)
    (repeatProtocol (bitProj A) (σ.permMatrix ℂ) Sn L ε (x, q)).1
  rw [e] at hy hn
  exact ⟨hy, hn⟩

/-- After a first `No` outside the corridor, on any carrier, a new pointer through the same
detector says `Yes` on the fraction that the register of `0` held, and `No` on the rest. -/
theorem volume_repeat_after_no (hσ : ∀ i, σ (σ i) = i) (hAC : ∀ i, σ i ∈ A ↔ i ∈ C)
    {Sy : Matrix (Fin (N + 1)) (Fin (N + 1)) ℂ} (hSy : Sy.IsHermitian) {L ε : ℝ}
    (hL0 : 0 < L) (hL : L < 1 / 8) (hε0 : 0 < ε) (hε : ε < L) (x : CPN (N + 1)) (q : KTorus)
    (hq : rep (binaryFlow (bitProj A) rampF_periodic contDiff_rampF L (x, q)).2.1
      ∈ Ioc (2 * L) (3 * L - ε)) :
    volume (binaryYesSet (bitProj A) L
        (repeatProtocol (bitProj A) Sy (σ.permMatrix ℂ) L ε (x, q)).1)
      = ENNReal.ofReal (expectation (bitProj C) x) * volume (binaryReady L)
    ∧ volume (binaryNoSet (bitProj A) L
        (repeatProtocol (bitProj A) Sy (σ.permMatrix ℂ) L ε (x, q)).1)
      = ENNReal.ofReal (1 - expectation (bitProj C) x) * volume (binaryReady L) := by
  have e := expectation_bitProj_repeatProtocol_no hσ A hAC hSy hL hε0 hε x q hq
  have hy := volume_binaryYes (bitProj_isHermitian A) (bitProj_mul_self A) rampF_periodic
    contDiff_rampF rampF_hramp hL0 (by linarith : L < 1 / 4)
    (repeatProtocol (bitProj A) Sy (σ.permMatrix ℂ) L ε (x, q)).1
  have hn := volume_binaryNo (bitProj_isHermitian A) (bitProj_mul_self A) rampF_periodic
    contDiff_rampF rampF_hramp hL0 (by linarith : L < 1 / 4)
    (repeatProtocol (bitProj A) Sy (σ.permMatrix ℂ) L ε (x, q)).1
  rw [e] at hy hn
  exact ⟨hy, hn⟩

/-- **First `Yes` outside the corridor, then `No` on a new pointer**: the volume of such pairs
is the first volume times the fraction `1 − b` that the register of `1` lacked. -/
theorem volume_yes_then_no (hσ : ∀ i, σ (σ i) = i) (hAB : ∀ i, σ i ∈ A ↔ i ∈ B)
    {Sn : Matrix (Fin (N + 1)) (Fin (N + 1)) ℂ} (hSn : Sn.IsHermitian) {L ε : ℝ}
    (hL0 : 0 < L) (hL : L < 1 / 8) (hε0 : 0 < ε) (hε : ε < L) (x : CPN (N + 1)) :
    volume (jointSet (binaryYesOutSet (bitProj A) L ε x) fun q => binaryNoSet (bitProj A) L
        (repeatProtocol (bitProj A) (σ.permMatrix ℂ) Sn L ε (x, q)).1)
      = volume (binaryYesOutSet (bitProj A) L ε x)
        * (ENNReal.ofReal (1 - expectation (bitProj B) x) * volume (binaryReady L)) :=
  volume_jointSet_no (bitProj_isHermitian A) (bitProj_mul_self A) hL0 (by linarith : L < 1 / 4)
    (F := fun q => (repeatProtocol (bitProj A) (σ.permMatrix ℂ) Sn L ε (x, q)).1)
    (fun q hq => expectation_bitProj_repeatProtocol_yes hσ A hAB hSn hL hε0 hε x q hq.2)

/-- **First `No` outside the corridor, then `Yes` on a new pointer**: the volume of such pairs
is the first volume times the fraction `c` that the register of `0` held. -/
theorem volume_no_then_yes (hσ : ∀ i, σ (σ i) = i) (hAC : ∀ i, σ i ∈ A ↔ i ∈ C)
    {Sy : Matrix (Fin (N + 1)) (Fin (N + 1)) ℂ} (hSy : Sy.IsHermitian) {L ε : ℝ}
    (hL0 : 0 < L) (hL : L < 1 / 8) (hε0 : 0 < ε) (hε : ε < L) (x : CPN (N + 1)) :
    volume (jointSet (binaryNoOutSet (bitProj A) L ε x) fun q => binaryYesSet (bitProj A) L
        (repeatProtocol (bitProj A) Sy (σ.permMatrix ℂ) L ε (x, q)).1)
      = volume (binaryNoOutSet (bitProj A) L ε x)
        * (ENNReal.ofReal (expectation (bitProj C) x) * volume (binaryReady L)) :=
  volume_jointSet_yes (bitProj_isHermitian A) (bitProj_mul_self A) hL0 (by linarith : L < 1 / 4)
    (F := fun q => (repeatProtocol (bitProj A) Sy (σ.permMatrix ℂ) L ε (x, q)).1)
    (fun q hq => expectation_bitProj_repeatProtocol_no hσ A hAC hSy hL hε0 hε x q hq.2)

end General

/-! ### The chain with nearly calibrated registers -/

section Chain

variable {L ε δ : ℝ} {w : Fin 3 → ℝ}

/-- On a state holding the weights `w`, the next measurement has `Yes` fraction `w 0`. -/
theorem chainHolds_next_yes (hL0 : 0 < L) (hL : L < 1 / 8) (s : ChainState)
    (h : ChainHolds w s) :
    volume (binaryYesSet (bitProj (factorYes (s.1 0))) L s.2)
      = ENNReal.ofReal (w 0) * volume (binaryReady L) := by
  have hv := volume_binaryYes (bitProj_isHermitian (factorYes (s.1 0)))
    (bitProj_mul_self (factorYes (s.1 0))) rampF_periodic contDiff_rampF rampF_hramp hL0
    (by linarith : L < 1 / 4) s.2
  rw [h.1] at hv
  exact hv

/-- On a state whose registers hold at least `1 − δ` and at most `δ`: after a first `Yes`
outside the corridor the new pointers that say `No` are a fraction at most `δ` of the ready
pairs, and after a first `No` the new pointers that say `Yes` are. -/
theorem chainHolds_repeat_le (hL0 : 0 < L) (hL : L < 1 / 8) (hε0 : 0 < ε) (hε : ε < L)
    (s : ChainState) (h : ChainHolds w s) (h1 : 1 - δ ≤ w 1) (h2 : w 2 ≤ δ) (q : KTorus) :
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
        ≤ ENNReal.ofReal δ * volume (binaryReady L)) := by
  obtain ⟨-, w1, w2⟩ := h
  refine ⟨fun hy => ?_, fun hn => ?_⟩
  · have hv := (volume_repeat_after_yes (factorSwap_factorSwap (s.1 0) (s.1 1))
      (factorSwap_mem_factorYes _ _)
      (permMatrix_isHermitian (factorSwap_factorSwap (s.1 0) (s.1 2))) hL0 hL hε0 hε s.2 q hy).2
    rw [hv, w1]
    gcongr
    linarith
  · have hv := (volume_repeat_after_no (factorSwap_factorSwap (s.1 0) (s.1 2))
      (factorSwap_mem_factorYes _ _)
      (permMatrix_isHermitian (factorSwap_factorSwap (s.1 0) (s.1 1))) hL0 hL hε0 hε s.2 q hn).1
    rw [hv, w2]
    gcongr

/-- ★★★ **The chain with nearly calibrated registers.** Start from any carrier whose measured
factor holds `w 0` and whose registers hold `w 1 ≥ 1 − δ` and `w 2 ≤ δ`. After any list of
runs, each outside its corridor, the factors hold the same weights for the roles that the
records give, the next measurement has `Yes` fraction `w 0`, and its repeat on a new pointer
contradicts the first outcome on a fraction at most `δ`. The bound is the same at every link. -/
theorem nearCalibrated_chain (hL0 : 0 < L) (hL : L < 1 / 8) (hε0 : 0 < ε) (hε : ε < L)
    (qs : List KTorus) (s : ChainState) (h : ChainHolds w s) (h1 : 1 - δ ≤ w 1)
    (h2 : w 2 ≤ δ) (hout : chainOutside L ε s qs) :
    ChainHolds w (registerChain L ε s qs)
    ∧ volume (binaryYesSet (bitProj (factorYes ((registerChain L ε s qs).1 0))) L
        (registerChain L ε s qs).2) = ENNReal.ofReal (w 0) * volume (binaryReady L)
    ∧ ∀ q : KTorus,
      (chainPointer L (registerChain L ε s qs) q ∈ Ioc (3 * L + ε) (4 * L) →
        volume (binaryNoSet (bitProj (factorYes ((registerChain L ε s qs).1 0))) L
          (repeatProtocol (bitProj (factorYes ((registerChain L ε s qs).1 0)))
            ((factorSwap ((registerChain L ε s qs).1 0)
              ((registerChain L ε s qs).1 1)).permMatrix ℂ)
            ((factorSwap ((registerChain L ε s qs).1 0)
              ((registerChain L ε s qs).1 2)).permMatrix ℂ) L ε
            ((registerChain L ε s qs).2, q)).1)
          ≤ ENNReal.ofReal δ * volume (binaryReady L))
      ∧ (chainPointer L (registerChain L ε s qs) q ∈ Ioc (2 * L) (3 * L - ε) →
        volume (binaryYesSet (bitProj (factorYes ((registerChain L ε s qs).1 0))) L
          (repeatProtocol (bitProj (factorYes ((registerChain L ε s qs).1 0)))
            ((factorSwap ((registerChain L ε s qs).1 0)
              ((registerChain L ε s qs).1 1)).permMatrix ℂ)
            ((factorSwap ((registerChain L ε s qs).1 0)
              ((registerChain L ε s qs).1 2)).permMatrix ℂ) L ε
            ((registerChain L ε s qs).2, q)).1)
          ≤ ENNReal.ofReal δ * volume (binaryReady L)) := by
  have hc := chainHolds_registerChain hL hε0 hε qs s h hout
  exact ⟨hc, chainHolds_next_yes hL0 hL _ hc,
    fun q => chainHolds_repeat_le hL0 hL hε0 hε _ hc h1 h2 q⟩

end Chain

/-! ### The volume of the nearly calibrated carriers -/

section Volume

variable {N : ℕ} {B C : Finset (Fin (N + 1))}

/-- The carriers whose register of `1` holds at least `1 − δ` and whose register of `0` holds at
most `δ`. -/
def nearSet (B C : Finset (Fin (N + 1))) (δ : ℝ) : Set (CPN (N + 1)) :=
  {x | 1 - δ ≤ expectation (bitProj B) x ∧ expectation (bitProj C) x ≤ δ}

theorem nearSet_mono {δ δ' : ℝ} (h : δ ≤ δ') : nearSet B C δ ⊆ nearSet B C δ' :=
  fun _ hx => ⟨by linarith [hx.1], hx.2.trans h⟩

/-- The carriers in a nonempty open set have positive arena volume, whatever the pointer. -/
theorem arenaVolume_fst_pos {U : Set (CPN (N + 1))} (hU : IsOpen U) (hne : U.Nonempty) :
    0 < arenaVolume N (Prod.fst ⁻¹' U) := by
  obtain ⟨p₀⟩ : Nonempty (CPN (N + 1)) := inferInstance
  rw [arenaVolume_eq_ofReal_smul_kMuL N p₀, Measure.smul_apply,
    CSD.Thermo.kMuL_preimage_fst p₀ hU.measurableSet, smul_eq_mul]
  exact ENNReal.mul_pos (ENNReal.ofReal_pos.2 (by positivity)).ne'
    (fsMeasure_pos_of_isOpen p₀ hU hne)

/-- ★★ **The nearly calibrated carriers have positive volume**, for every `δ > 0`, as soon as
one exactly calibrated carrier exists. -/
theorem arenaVolume_nearSet_pos {δ : ℝ} (hδ : 0 < δ) {x₀ : CPN (N + 1)}
    (hB : expectation (bitProj B) x₀ = 1) (hC : expectation (bitProj C) x₀ = 0) :
    0 < arenaVolume N (Prod.fst ⁻¹' nearSet B C δ) := by
  have hU : IsOpen ({x : CPN (N + 1) | 1 - δ < expectation (bitProj B) x}
      ∩ {x : CPN (N + 1) | expectation (bitProj C) x < δ}) :=
    (isOpen_lt continuous_const (continuous_expectation _)).inter
      (isOpen_lt (continuous_expectation _) continuous_const)
  have hne : (({x : CPN (N + 1) | 1 - δ < expectation (bitProj B) x}
      ∩ {x : CPN (N + 1) | expectation (bitProj C) x < δ})).Nonempty :=
    ⟨x₀, show 1 - δ < expectation (bitProj B) x₀ by rw [hB]; linarith,
      show expectation (bitProj C) x₀ < δ by rw [hC]; exact hδ⟩
  exact (arenaVolume_fst_pos hU hne).trans_le
    (measure_mono (preimage_mono fun _ hx => ⟨le_of_lt hx.1, le_of_lt hx.2⟩))

/-- ★★ **The volume of the nearly calibrated carriers goes to `0` with `δ`**: it is below any
positive bound for some `δ > 0`, and then for every smaller one (`nearSet_mono`). -/
theorem exists_arenaVolume_nearSet_lt (hB : B ≠ Finset.univ) (C : Finset (Fin (N + 1)))
    {η : ℝ≥0∞} (hη : η ≠ 0) :
    ∃ δ : ℝ, 0 < δ ∧ arenaVolume N (Prod.fst ⁻¹' nearSet B C δ) < η := by
  let T : ℕ → Set (KSigma (N + 1)) := fun n =>
    Prod.fst ⁻¹' {x : CPN (N + 1) | 1 - 1 / ((n : ℝ) + 1) ≤ expectation (bitProj B) x}
  have hTm : ∀ n, MeasurableSet (T n) := fun n =>
    measurable_fst (isClosed_le continuous_const (continuous_expectation _)).measurableSet
  have hanti : Antitone T := by
    intro m n hmn z hz
    have hz' : 1 - 1 / ((n : ℝ) + 1) ≤ expectation (bitProj B) z.1 := hz
    have hmn' : (m : ℝ) + 1 ≤ (n : ℝ) + 1 := by exact_mod_cast Nat.succ_le_succ hmn
    have hdiv : 1 / ((n : ℝ) + 1) ≤ 1 / ((m : ℝ) + 1) :=
      one_div_le_one_div_of_le (by positivity) hmn'
    show 1 - 1 / ((m : ℝ) + 1) ≤ expectation (bitProj B) z.1
    linarith
  have hinter : (⋂ n, T n) ⊆ Prod.fst ⁻¹' subspaceRays (supportSubmodule B) := by
    intro z hz
    rw [mem_iInter] at hz
    refine rep_mem_supportSubmodule_of_expectation_eq_one (le_antisymm
      (expectation_le_one_of_idempotent (bitProj_isHermitian B) (bitProj_mul_self B) z.1) ?_)
    by_contra hlt
    obtain ⟨n, hn⟩ := exists_nat_one_div_lt (sub_pos.2 (not_le.1 hlt))
    have hz' : 1 - 1 / ((n : ℝ) + 1) ≤ expectation (bitProj B) z.1 := hz n
    linarith
  have hnull : arenaVolume N (⋂ n, T n) = 0 :=
    measure_mono_null hinter (arenaVolume_fst_subspaceRays (supportSubmodule_ne_top hB))
  have htend := tendsto_measure_iInter_atTop (μ := arenaVolume N)
    (fun n => (hTm n).nullMeasurableSet) hanti ⟨0, measure_ne_top _ _⟩
  rw [hnull] at htend
  obtain ⟨n, hn⟩ := ((tendsto_order.1 htend).2 η (pos_iff_ne_zero.2 hη)).exists
  refine ⟨1 / ((n : ℝ) + 1), by positivity, lt_of_le_of_lt (measure_mono ?_) hn⟩
  exact fun z hz => hz.1

end Volume

/-! ### The system with two registers -/

/-- For the roles `s`, `y`, `n` the nearly calibrated carriers have positive volume. -/
theorem arenaVolume_nearSet_threeQubit_pos {δ : ℝ} (hδ : 0 < δ) :
    0 < arenaVolume 7 (Prod.fst ⁻¹' nearSet regYYes regNYes δ) :=
  arenaVolume_nearSet_pos hδ (expectation_regYYes_regRay (p := 0) le_rfl zero_le_one)
    (expectation_regNYes_regRay (p := 0) le_rfl zero_le_one)

/-- For every role assignment the volume of the nearly calibrated carriers is below any positive
bound for some `δ > 0`. -/
theorem exists_arenaVolume_chainNear_lt (r : Equiv.Perm (Fin 3)) {η : ℝ≥0∞} (hη : η ≠ 0) :
    ∃ δ : ℝ, 0 < δ
      ∧ arenaVolume 7 (Prod.fst ⁻¹' nearSet (factorYes (r 1)) (factorYes (r 2)) δ) < η :=
  exists_arenaVolume_nearSet_lt (factorYes_ne_univ (r 1)) _ hη

end CSD.RecordLayer

end
