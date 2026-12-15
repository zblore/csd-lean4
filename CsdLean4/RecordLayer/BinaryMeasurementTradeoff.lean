/-
Copyright (c) 2026 Zayn Blore. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zayn Blore
-/
module

public import CsdLean4.RecordLayer.RepeatableBinaryInstance

/-!
# RecordLayer/BinaryMeasurementTradeoff: the repeat fails on a set that is small but never null

**TERM-SCOPE(Hamiltonian)** — this module uses the *restricted* sense of "Hamiltonian";
`specs/TERMS.md` records what is backed and what is not.

**Category:** 7-SigmaLayer (dynamical measurement). The author's programme of 2026-12-13
("Physical origin of quantum measurement"), Task 6. BACKLOG #445.

The protocol of `RepeatableBinaryMeasurement.lean` (detector, exchange `S_y`, exchange `S_n`) is
a family indexed by the half-width `ε` of the control's rise. This module states what the family
achieves jointly and what no member of it achieves.

Write `R_ε(q)` (`repeatResponse`) for `⟨P⟩` of the carrier that the protocol leaves when the
first pointer pair starts at `q`. A fresh ready pointer through the same detector says `Yes` on
the fraction `R_ε(q)` of its ready pairs (`volume_freshYes`). The repeat **fails** at a ready `q`
(`repeatFailure`) unless the first outcome is `Yes` and `R_ε(q) = 1`, or it is `No` and
`R_ε(q) = 0`.

## Main results

* `continuous_repeatProtocol`, `continuous_repeatResponse` — the protocol and the response are
  continuous in the starting point.
* ★ `arenaVolume_map_repeatProtocol` — the whole protocol preserves the arena volume.
* ★★ `volume_repeatFailure_le` — the failure set has volume at most `2ε / 32`.
* ★★ `volume_repeatPartial_pos`, `volume_repeatFailure_pos` — **the obstruction**: when the
  first outcome is not certain (`ε < L p` and `ε < L (1 − p)`, `p = ⟨P⟩(x)`), the ready pairs at
  which `1/4 < R_ε < 3/4` have positive volume. There the fresh pointer says `Yes` on between a
  quarter and three quarters of its pairs, so the repeat fails on a set of positive volume, for
  every `ε`.
* ★★ `tendsto_volume_repeatFailure` — the failure volume tends to `0` as `ε → 0⁺`.
* ★★★ `binaryMeasurement_tradeoff` — the joint statement for one `ε`: volume preserved; first
  `Yes` fraction `⟨P⟩(x)`; record kept; fresh `Yes` fraction `R_ε(q)`; failure volume in
  `(0, 2ε/32]`; the control's slope reaches `1/ε`.
* `binaryMeasurement_tradeoff_threeQubit` — the failure bounds for the system with two registers.

## Exact scope

* **Proved.** For this family, on every member: exact first `Yes` fraction, exact record
  persistence, exact volume preservation, repeat failure on a set of volume in `(0, 2ε/32]`,
  control slope `1/ε` somewhere. The failure volume tends to `0` and the slope bound tends to
  `∞` together. No member repeats exactly.
* **Constructed.** The detector, the control, the two exchanges, the carrier with two registers.
  Three flows of three energies in sequence, not one energy.
* **Calibrated.** The first `Yes` fraction equals `⟨P⟩` because the ready pointer pairs are
  uniform on a rectangle and the ramp has slope `1` there (UA-24); the registers hold `1` and `0`
  on entry. Neither calibration is derived. The weight is not derived here: Posit 1 stands.
* **Not proved.** The positive lower bound has no rate here: it is `> 0`, not `≥ c ε`
  (`RepeatFailureRate.lean` supplies it for the system with two registers: the failure volume
  is exactly `ε / 32`, and at most `ε / 32` for the whole family). The obstruction
  is for this family and, through `ContinuousRepeatability.lean`, for any continuous response on
  a connected space; it is not a statement about every conceivable apparatus. The repeat is a
  fresh pointer on a second copy of the arena.
* **The way out that the obstruction leaves.** Exact repetition needs a response that is not
  continuous in the first pointer, or a set of first pointers excluded by the preparation: a gap
  of zero preparation weight around the threshold. Neither is supplied here;
  `BinaryPreparationGap.lean` shows that a gap is excluded by the weight law for all carriers.

## References

`RecordLayer/RepeatableBinaryMeasurement.lean` (`repeatProtocol`, `repeatableBinaryMeasurement`,
`exists_deriv_exchangeCtrl_eq`); `RecordLayer/RepeatableBinaryInstance.lean`;
`RecordLayer/ContinuousRepeatability.lean` (`not_ae_eq_indicator_of_continuous`);
`RecordLayer/HamiltonianBinaryMeasurement.lean` (`volume_binaryYes`);
`Mathlib/Geometry/Manifold/HamiltonianFlowVolume.lean` (`IsSymplectic.continuous_hamiltonianFlow`);
`specs/unified-record-spacetime-plan.md` (UA-24); `specs/BACKLOG.md` #445; `specs/future-work.md`.
-/

@[expose] public section

noncomputable section

open Projectivization MeasureTheory Set Filter CSD.LF4
open scoped Manifold ContDiff LinearAlgebra.Projectivization Matrix.Norms.L2Operator Topology
open scoped Matrix

namespace CSD.RecordLayer

section Tradeoff

variable {N : ℕ} {P Sy Sn : Matrix (Fin (N + 1)) (Fin (N + 1)) ℂ}

/-! ### Continuity and volume -/

theorem continuous_binaryFlow {f : ℝ → ℝ} (hf : Function.Periodic f 1) (hc : ContDiff ℝ ∞ f)
    (t : ℝ) : Continuous (binaryFlow P hf hc t) :=
  (arenaForm_isSymplectic N).continuous_hamiltonianFlow _ t

theorem continuous_exchangeFlow {g : ℝ → ℝ} (S : Matrix (Fin (N + 1)) (Fin (N + 1)) ℂ)
    (hg : Function.Periodic g 1) (hc : ContDiff ℝ ∞ g) (t : ℝ) :
    Continuous (exchangeFlow S hg hc t) :=
  (arenaForm_isSymplectic N).continuous_hamiltonianFlow _ t

theorem arenaVolume_map_exchangeFlow {g : ℝ → ℝ} (S : Matrix (Fin (N + 1)) (Fin (N + 1)) ℂ)
    (hg : Function.Periodic g 1) (hc : ContDiff ℝ ∞ g) (t : ℝ) :
    Measure.map (exchangeFlow S hg hc t) (arenaVolume N) = arenaVolume N :=
  arenaVolume_map_hamiltonianFlow (contMDiff_coupledEnergyFst 0 (exchangeQ S) hg hc) t

/-- The protocol is continuous in the starting point. -/
theorem continuous_repeatProtocol (P Sy Sn : Matrix (Fin (N + 1)) (Fin (N + 1)) ℂ) (L ε : ℝ) :
    Continuous (repeatProtocol P Sy Sn L ε) :=
  (continuous_exchangeFlow Sn _ _ _).comp
    ((continuous_exchangeFlow Sy _ _ _).comp (continuous_binaryFlow _ _ _))

/-- ★ **The whole protocol preserves the arena volume.** -/
theorem arenaVolume_map_repeatProtocol (P Sy Sn : Matrix (Fin (N + 1)) (Fin (N + 1)) ℂ)
    (L ε : ℝ) : Measure.map (repeatProtocol P Sy Sn L ε) (arenaVolume N) = arenaVolume N := by
  have h1 := arenaVolume_map_binaryFlow (P := P) rampF_periodic contDiff_rampF L
  have h2 := arenaVolume_map_exchangeFlow Sy
    (exchangeCtrl_periodic (3 * L - ε / 2) (3 * L + ε / 2)) (contDiff_exchangeCtrl _ _) Real.pi
  have h3 := arenaVolume_map_exchangeFlow Sn
    (exchangeCtrlNeg_periodic (3 * L - ε / 2) (3 * L + ε / 2)) (contDiff_exchangeCtrlNeg _ _)
    Real.pi
  have e : repeatProtocol P Sy Sn L ε
      = exchangeFlow Sn (exchangeCtrlNeg_periodic (3 * L - ε / 2) (3 * L + ε / 2))
          (contDiff_exchangeCtrlNeg _ _) Real.pi
        ∘ (exchangeFlow Sy (exchangeCtrl_periodic (3 * L - ε / 2) (3 * L + ε / 2))
          (contDiff_exchangeCtrl _ _) Real.pi
        ∘ binaryFlow P rampF_periodic contDiff_rampF L) := rfl
  rw [e, ← Measure.map_map (continuous_exchangeFlow Sn _ _ _).measurable
      ((continuous_exchangeFlow Sy _ _ _).comp (continuous_binaryFlow _ _ _)).measurable,
    ← Measure.map_map (continuous_exchangeFlow Sy _ _ _).measurable
      (continuous_binaryFlow _ _ _).measurable, h1, h2, h3]

/-! ### The response and the failure set -/

/-- **The response of the repeat**: `⟨P⟩` of the carrier that the protocol leaves, as a function
of the first pointer pair. -/
def repeatResponse (P Sy Sn : Matrix (Fin (N + 1)) (Fin (N + 1)) ℂ) (L ε : ℝ)
    (x : CPN (N + 1)) (q : KTorus) : ℝ :=
  expectation P (repeatProtocol P Sy Sn L ε (x, q)).1

theorem continuous_repeatResponse (P Sy Sn : Matrix (Fin (N + 1)) (Fin (N + 1)) ℂ) (L ε : ℝ)
    (x : CPN (N + 1)) : Continuous (repeatResponse P Sy Sn L ε x) :=
  (continuous_expectation P).comp (continuous_fst.comp
    ((continuous_repeatProtocol P Sy Sn L ε).comp (continuous_const.prodMk continuous_id)))

/-- **The repeat fails** at a ready pair unless the first outcome is `Yes` with response `1`, or
`No` with response `0`. -/
def repeatFailure (P Sy Sn : Matrix (Fin (N + 1)) (Fin (N + 1)) ℂ) (L ε : ℝ)
    (x : CPN (N + 1)) : Set KTorus :=
  {q | q ∈ binaryReady L
    ∧ ¬ (rep (binaryFlow P rampF_periodic contDiff_rampF L (x, q)).2.1 ∈ Ioc (3 * L) (4 * L)
        ∧ repeatResponse P Sy Sn L ε x q = 1)
    ∧ ¬ (rep (binaryFlow P rampF_periodic contDiff_rampF L (x, q)).2.1 ∈ Ioc (2 * L) (3 * L)
        ∧ repeatResponse P Sy Sn L ε x q = 0)}

theorem rampF_hramp : ∀ φ : AddCircle (1 : ℝ), rep φ ∈ Ioc (0 : ℝ) (1 / 32)
    → rampF_periodic.deriv_periodic.lift φ = 1 := fun _ hφ => rampF_deriv_lift hφ

/-- The fresh pointer says `Yes` on the fraction `R_ε(q)` of its ready pairs. -/
theorem volume_freshYes (hP : P.IsHermitian) (hPP : P * P = P) {L : ℝ} (hL0 : 0 < L)
    (hL : L < 1 / 4) (ε : ℝ) (x : CPN (N + 1)) (q : KTorus) :
    volume {q' : KTorus | q' ∈ binaryReady L
        ∧ rep (binaryFlow P rampF_periodic contDiff_rampF L
          ((repeatProtocol P Sy Sn L ε (x, q)).1, q')).2.1 ∈ Ioc (3 * L) (4 * L)}
      = ENNReal.ofReal (repeatResponse P Sy Sn L ε x q) * volume (binaryReady L) :=
  volume_binaryYes hP hPP rampF_periodic contDiff_rampF rampF_hramp hL0 hL _

/-- ★★ **The failure set is small.** With the registers calibrated, the repeat fails only for
first pointers left in the corridor, a set of volume at most `2ε / 32`. -/
theorem volume_repeatFailure_le (hP : P.IsHermitian) (hPP : P * P = P)
    (hSy : Sy.IsHermitian) (hSyy : Sy * Sy = 1) (hSn : Sn.IsHermitian) (hSnn : Sn * Sn = 1)
    (hcy : Sy * P * Sy * P = P * (Sy * P * Sy)) (hcn : Sn * P * Sn * P = P * (Sn * P * Sn))
    {L ε : ℝ} (hL0 : 0 < L) (hL : L < 1 / 8) (hε0 : 0 < ε) (hε : ε < L) (x : CPN (N + 1))
    (hcaly : expectation (Sy * P * Sy) x = 1) (hcaln : expectation (Sn * P * Sn) x = 0) :
    volume (repeatFailure P Sy Sn L ε x) ≤ ENNReal.ofReal (2 * ε) * ENNReal.ofReal (1 / 32) := by
  have hL4 : L < 1 / 4 := by linarith
  refine (measure_mono ?_).trans
    (volume_binaryCorridor_le hP hPP rampF_periodic contDiff_rampF rampF_hramp hL0 hL4 x ε)
  rintro q ⟨hq, hy, hn⟩
  refine ⟨hq, ?_⟩
  by_contra hc
  rcases binaryFlow_mem_no_or_yes hP hPP rampF_periodic contDiff_rampF rampF_hramp hL0 hL4 x hq
    with h | h
  · refine hn ⟨h, ?_⟩
    have hle : rep (binaryFlow P rampF_periodic contDiff_rampF L (x, q)).2.1 ≤ 3 * L - ε := by
      by_contra hlt
      exact hc ⟨not_le.1 hlt, by linarith [h.2]⟩
    exact (expectation_repeatProtocol_no hP hSy hSn hSnn hcn hL hε0 hε x q ⟨h.1, hle⟩).trans hcaln
  · refine hy ⟨h, ?_⟩
    have hlt : 3 * L + ε < rep (binaryFlow P rampF_periodic contDiff_rampF L (x, q)).2.1 := by
      by_contra hle
      exact hc ⟨by linarith [h.1], not_lt.1 hle⟩
    exact (expectation_repeatProtocol_yes hP hSy hSyy hSn hcy hL hε0 hε x q ⟨hlt, h.2⟩).trans
      hcaly

/-- ★★ **The obstruction.** When the first outcome is not certain, the ready pairs at which the
response is strictly between `1/4` and `3/4` have positive volume. -/
theorem volume_repeatPartial_pos (hP : P.IsHermitian) (hPP : P * P = P)
    (hSy : Sy.IsHermitian) (hSyy : Sy * Sy = 1) (hSn : Sn.IsHermitian) (hSnn : Sn * Sn = 1)
    (hcy : Sy * P * Sy * P = P * (Sy * P * Sy)) (hcn : Sn * P * Sn * P = P * (Sn * P * Sn))
    {L ε : ℝ} (hL0 : 0 < L) (hL : L < 1 / 8) (hε0 : 0 < ε) (hε : ε < L) (x : CPN (N + 1))
    (hcaly : expectation (Sy * P * Sy) x = 1) (hcaln : expectation (Sn * P * Sn) x = 0)
    (hεy : ε < L * expectation P x) (hεn : ε < L * (1 - expectation P x)) :
    0 < volume {q : KTorus | q ∈ binaryReady L
        ∧ repeatResponse P Sy Sn L ε x q ∈ Ioo (1 / 4 : ℝ) (3 / 4)} := by
  have hL4 : L < 1 / 4 := by linarith
  have hp1 := expectation_le_one_of_idempotent hP hPP x
  set p := expectation P x with hp
  set a := L * (1 - p) - ε with ha
  have ha0 : 0 < a := by linarith
  have haL : a ≤ L := by nlinarith
  have hφ : rep ((1 / 64 : ℝ) : AddCircle (1 : ℝ)) = 1 / 64 :=
    rep_coe_of_mem_Ioc ⟨by norm_num, by norm_num⟩
  -- the response along the two-parameter family of pointer pairs
  set G : ℝ × ℝ → ℝ := fun z =>
    repeatResponse P Sy Sn L ε x ((z.1 : AddCircle (1 : ℝ)), (z.2 : AddCircle (1 : ℝ))) with hG
  have hGc : Continuous G :=
    (continuous_repeatResponse P Sy Sn L ε x).comp
      (((AddCircle.continuous_mk' (1 : ℝ)).comp continuous_fst).prodMk
        ((AddCircle.continuous_mk' (1 : ℝ)).comp continuous_snd))
  -- a `No` point and a `Yes` point outside the corridor
  have hready : ∀ s : ℝ, s ∈ Ioc (0 : ℝ) L →
      (((s : ℝ) : AddCircle (1 : ℝ)), ((1 / 64 : ℝ) : AddCircle (1 : ℝ))) ∈ binaryReady L :=
    fun s hs => ⟨by
      show rep ((s : ℝ) : AddCircle (1 : ℝ)) ∈ Ioc (0 : ℝ) L
      rw [rep_coe_of_mem_Ioc ⟨hs.1, by linarith [hs.2]⟩]
      exact hs, by
      show rep ((1 / 64 : ℝ) : AddCircle (1 : ℝ)) ∈ Ioc (0 : ℝ) (1 / 32)
      rw [hφ]
      constructor <;> norm_num⟩
  have hptr : ∀ s : ℝ, s ∈ Ioc (0 : ℝ) L →
      rep (binaryFlow P rampF_periodic contDiff_rampF L
        (x, (((s : ℝ) : AddCircle (1 : ℝ)), ((1 / 64 : ℝ) : AddCircle (1 : ℝ))))).2.1
        = s + L * (2 + p) := fun s hs => by
    rw [rep_binaryFlow hP hPP rampF_periodic contDiff_rampF rampF_hramp hL0 hL4 x (hready s hs)]
    show rep ((s : ℝ) : AddCircle (1 : ℝ)) + _ = _
    rw [rep_coe_of_mem_Ioc ⟨hs.1, by linarith [hs.2]⟩]
  have hGa : G (a, 1 / 64) = 0 := by
    refine (expectation_repeatProtocol_no hP hSy hSn hSnn hcn hL hε0 hε x _ ?_).trans hcaln
    rw [hptr a ⟨ha0, haL⟩]
    constructor <;> nlinarith
  have hGb : G (L, 1 / 64) = 1 := by
    refine (expectation_repeatProtocol_yes hP hSy hSyy hSn hcy hL hε0 hε x _ ?_).trans hcaly
    rw [hptr L ⟨hL0, le_rfl⟩]
    constructor <;> nlinarith
  -- the intermediate value
  obtain ⟨s, hs, hsG⟩ : ∃ s ∈ Icc a L, G (s, 1 / 64) = 1 / 2 := by
    have hcont : ContinuousOn (fun s : ℝ => G (s, 1 / 64)) (Icc a L) :=
      (hGc.comp (continuous_id.prodMk continuous_const)).continuousOn
    have h := intermediate_value_Icc haL hcont
    simp only [hGa, hGb] at h
    exact h ⟨by norm_num, by norm_num⟩
  -- an open neighbourhood on which the response stays partial
  have hO : IsOpen (G ⁻¹' Ioo (1 / 4 : ℝ) (3 / 4)) := isOpen_Ioo.preimage hGc
  have hmem : (s, (1 / 64 : ℝ)) ∈ G ⁻¹' Ioo (1 / 4 : ℝ) (3 / 4) := by
    show G (s, 1 / 64) ∈ Ioo (1 / 4 : ℝ) (3 / 4)
    rw [hsG]
    constructor <;> norm_num
  obtain ⟨δ, hδ, hball⟩ := Metric.isOpen_iff.1 hO _ hmem
  set η := min (δ / 2) (min a (1 / 64)) with hη
  have hη0 : 0 < η := lt_min (by linarith) (lt_min ha0 (by norm_num))
  have hηδ : η < δ := (min_le_left _ _).trans_lt (by linarith)
  have hηa : η ≤ a := (min_le_right _ _).trans (min_le_left _ _)
  have hη64 : η ≤ 1 / 64 := (min_le_right _ _).trans (min_le_right _ _)
  have hsub : (rep ⁻¹' Ioc (s - η) s) ×ˢ (rep ⁻¹' Ioc ((1 / 64 : ℝ) - η) (1 / 64))
      ⊆ {q : KTorus | q ∈ binaryReady L
        ∧ repeatResponse P Sy Sn L ε x q ∈ Ioo (1 / 4 : ℝ) (3 / 4)} := by
    rintro ⟨q1, q2⟩ ⟨h1, h2⟩
    have h1' : rep q1 ∈ Ioc (s - η) s := h1
    have h2' : rep q2 ∈ Ioc ((1 / 64 : ℝ) - η) (1 / 64) := h2
    refine ⟨⟨⟨by linarith [h1'.1, hs.1], by linarith [h1'.2, hs.2]⟩,
      ⟨by linarith [h2'.1], by linarith [h2'.2]⟩⟩, ?_⟩
    have hin : (rep q1, rep q2) ∈ Metric.ball (s, (1 / 64 : ℝ)) δ := by
      rw [Metric.mem_ball, Prod.dist_eq, Real.dist_eq, Real.dist_eq]
      refine max_lt ?_ ?_
      · rw [abs_lt]
        constructor <;> linarith [h1'.1, h1'.2]
      · rw [abs_lt]
        constructor <;> linarith [h2'.1, h2'.2]
    have hGq := hball hin
    have e : G (rep q1, rep q2) = repeatResponse P Sy Sn L ε x (q1, q2) := by
      show repeatResponse P Sy Sn L ε x (((rep q1 : ℝ) : AddCircle (1 : ℝ)),
        ((rep q2 : ℝ) : AddCircle (1 : ℝ))) = _
      rw [coe_rep, coe_rep]
    rw [← e]
    exact hGq
  refine lt_of_lt_of_le ?_ (measure_mono hsub)
  rw [Measure.volume_eq_prod, Measure.prod_prod,
    volume_repPreimage (by linarith [hs.1]) (by linarith) (by linarith [hs.2]),
    volume_repPreimage (by linarith) (by linarith) (by norm_num)]
  have e1 : s - (s - η) = η := by ring
  have e2 : (1 / 64 : ℝ) - (1 / 64 - η) = η := by ring
  rw [e1, e2]
  exact ENNReal.mul_pos (ENNReal.ofReal_pos.2 hη0).ne' (ENNReal.ofReal_pos.2 hη0).ne'

/-- ★★ **No member of the family repeats exactly**: the failure set has positive volume. -/
theorem volume_repeatFailure_pos (hP : P.IsHermitian) (hPP : P * P = P)
    (hSy : Sy.IsHermitian) (hSyy : Sy * Sy = 1) (hSn : Sn.IsHermitian) (hSnn : Sn * Sn = 1)
    (hcy : Sy * P * Sy * P = P * (Sy * P * Sy)) (hcn : Sn * P * Sn * P = P * (Sn * P * Sn))
    {L ε : ℝ} (hL0 : 0 < L) (hL : L < 1 / 8) (hε0 : 0 < ε) (hε : ε < L) (x : CPN (N + 1))
    (hcaly : expectation (Sy * P * Sy) x = 1) (hcaln : expectation (Sn * P * Sn) x = 0)
    (hεy : ε < L * expectation P x) (hεn : ε < L * (1 - expectation P x)) :
    0 < volume (repeatFailure P Sy Sn L ε x) := by
  refine lt_of_lt_of_le (volume_repeatPartial_pos hP hPP hSy hSyy hSn hSnn hcy hcn hL0 hL hε0 hε
    x hcaly hcaln hεy hεn) (measure_mono ?_)
  rintro q ⟨hq, hR⟩
  refine ⟨hq, fun h => ?_, fun h => ?_⟩
  · rw [h.2] at hR
    norm_num at hR
  · rw [h.2] at hR
    norm_num at hR

/-- ★★ **The failure volume tends to `0` with the corridor.** -/
theorem tendsto_volume_repeatFailure (hP : P.IsHermitian) (hPP : P * P = P)
    (hSy : Sy.IsHermitian) (hSyy : Sy * Sy = 1) (hSn : Sn.IsHermitian) (hSnn : Sn * Sn = 1)
    (hcy : Sy * P * Sy * P = P * (Sy * P * Sy)) (hcn : Sn * P * Sn * P = P * (Sn * P * Sn))
    {L : ℝ} (hL0 : 0 < L) (hL : L < 1 / 8) (x : CPN (N + 1))
    (hcaly : expectation (Sy * P * Sy) x = 1) (hcaln : expectation (Sn * P * Sn) x = 0) :
    Tendsto (fun ε : ℝ => volume (repeatFailure P Sy Sn L ε x)) (𝓝[>] 0) (𝓝 0) := by
  have hup : Tendsto (fun ε : ℝ => ENNReal.ofReal (2 * ε * (1 / 32))) (𝓝[>] 0) (𝓝 0) := by
    have h : Tendsto (fun ε : ℝ => ENNReal.ofReal (2 * ε * (1 / 32))) (𝓝 0)
        (𝓝 (ENNReal.ofReal (2 * 0 * (1 / 32)))) :=
      (ENNReal.continuous_ofReal.comp (by fun_prop)).tendsto 0
    rw [mul_zero, zero_mul, ENNReal.ofReal_zero] at h
    exact h.mono_left nhdsWithin_le_nhds
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hup
    (Eventually.of_forall fun _ => zero_le) ?_
  filter_upwards [Ioo_mem_nhdsGT hL0] with ε hε
  rw [ENNReal.ofReal_mul (by linarith [hε.1])]
  exact volume_repeatFailure_le hP hPP hSy hSyy hSn hSnn hcy hcn hL0 hL hε.1 hε.2 x hcaly hcaln

/-- ★★★ **The measurement trade-off.** `P` a Hermitian projector; `S_y`, `S_n` Hermitian
involutions with `S P S` commuting with `P`; a carrier on which the registers are calibrated;
`0 < ε < L < 1/8`, and the first outcome not certain (`ε < L p`, `ε < L (1 − p)`). For the
protocol with corridor half-width `ε`:

* it preserves the arena volume;
* the first `Yes` fraction is `⟨P⟩(x)`;
* the detector's record survives;
* a fresh ready pointer says `Yes` on the fraction `R_ε(q)` of its pairs;
* the repeat fails on a set of first pointers of volume `> 0` and `≤ 2ε / 32`;
* the control's slope is `1/ε` at a point of its rise.

The calibrations of the detector (UA-24) and of the registers are assumed. -/
theorem binaryMeasurement_tradeoff (hP : P.IsHermitian) (hPP : P * P = P)
    (hSy : Sy.IsHermitian) (hSyy : Sy * Sy = 1) (hSn : Sn.IsHermitian) (hSnn : Sn * Sn = 1)
    (hcy : Sy * P * Sy * P = P * (Sy * P * Sy)) (hcn : Sn * P * Sn * P = P * (Sn * P * Sn))
    {L ε : ℝ} (hL0 : 0 < L) (hL : L < 1 / 8) (hε0 : 0 < ε) (hε : ε < L) (x : CPN (N + 1))
    (hcaly : expectation (Sy * P * Sy) x = 1) (hcaln : expectation (Sn * P * Sn) x = 0)
    (hεy : ε < L * expectation P x) (hεn : ε < L * (1 - expectation P x)) :
    Measure.map (repeatProtocol P Sy Sn L ε) (arenaVolume N) = arenaVolume N
    ∧ volume {q : KTorus | q ∈ binaryReady L
        ∧ rep (binaryFlow P rampF_periodic contDiff_rampF L (x, q)).2.1 ∈ Ioc (3 * L) (4 * L)}
      = ENNReal.ofReal (expectation P x) * volume (binaryReady L)
    ∧ (∀ q : KTorus, (repeatProtocol P Sy Sn L ε (x, q)).2.1
        = (binaryFlow P rampF_periodic contDiff_rampF L (x, q)).2.1)
    ∧ (∀ q : KTorus, volume {q' : KTorus | q' ∈ binaryReady L
          ∧ rep (binaryFlow P rampF_periodic contDiff_rampF L
            ((repeatProtocol P Sy Sn L ε (x, q)).1, q')).2.1 ∈ Ioc (3 * L) (4 * L)}
        = ENNReal.ofReal (repeatResponse P Sy Sn L ε x q) * volume (binaryReady L))
    ∧ 0 < volume (repeatFailure P Sy Sn L ε x)
    ∧ volume (repeatFailure P Sy Sn L ε x) ≤ ENNReal.ofReal (2 * ε) * ENNReal.ofReal (1 / 32)
    ∧ ∃ c ∈ Ioo (3 * L - ε / 2) (3 * L + ε / 2),
        deriv (exchangeCtrl (3 * L - ε / 2) (3 * L + ε / 2)) c = 1 / ε :=
  ⟨arenaVolume_map_repeatProtocol P Sy Sn L ε,
    volume_binaryYes hP hPP rampF_periodic contDiff_rampF rampF_hramp hL0 (by linarith) x,
    fun q => repeatProtocol_pointer hSy hSn L ε x q,
    fun q => volume_freshYes hP hPP hL0 (by linarith) ε x q,
    volume_repeatFailure_pos hP hPP hSy hSyy hSn hSnn hcy hcn hL0 hL hε0 hε x hcaly hcaln hεy hεn,
    volume_repeatFailure_le hP hPP hSy hSyy hSn hSnn hcy hcn hL0 hL hε0 hε x hcaly hcaln,
    exists_deriv_exchangeCtrl_eq hL hε0 hε⟩

end Tradeoff

/-- **The trade-off for a system with two registers.** For `0 < p < 1` and a corridor narrower
than both branches, the repeat fails on a set of first pointers of volume `> 0` and
`≤ 2ε / 32`. -/
theorem binaryMeasurement_tradeoff_threeQubit {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) {L ε : ℝ}
    (hL0 : 0 < L) (hL : L < 1 / 8) (hε0 : 0 < ε) (hε : ε < L) (hεy : ε < L * p)
    (hεn : ε < L * (1 - p)) :
    0 < volume (repeatFailure (bitProj sysYes) (swapSY.permMatrix ℂ) (swapSN.permMatrix ℂ)
        L ε (regRay hp0 hp1))
    ∧ volume (repeatFailure (bitProj sysYes) (swapSY.permMatrix ℂ) (swapSN.permMatrix ℂ)
        L ε (regRay hp0 hp1)) ≤ ENNReal.ofReal (2 * ε) * ENNReal.ofReal (1 / 32) := by
  have hy : swapSY.permMatrix ℂ * bitProj sysYes * swapSY.permMatrix ℂ * bitProj sysYes
      = bitProj sysYes * (swapSY.permMatrix ℂ * bitProj sysYes * swapSY.permMatrix ℂ) := by
    rw [swapSY_conj_sysYes]
    exact bitProj_mul_comm _ _
  have hn : swapSN.permMatrix ℂ * bitProj sysYes * swapSN.permMatrix ℂ * bitProj sysYes
      = bitProj sysYes * (swapSN.permMatrix ℂ * bitProj sysYes * swapSN.permMatrix ℂ) := by
    rw [swapSN_conj_sysYes]
    exact bitProj_mul_comm _ _
  exact ⟨volume_repeatFailure_pos (bitProj_isHermitian sysYes) (bitProj_mul_self sysYes)
      (permMatrix_isHermitian swapSY_swapSY) (permMatrix_mul_self swapSY_swapSY)
      (permMatrix_isHermitian swapSN_swapSN) (permMatrix_mul_self swapSN_swapSN) hy hn hL0 hL
      hε0 hε (regRay hp0 hp1) (expectation_swapSY_regRay hp0 hp1)
      (expectation_swapSN_regRay hp0 hp1)
      (by rw [expectation_sysYes_regRay hp0 hp1]; exact hεy)
      (by rw [expectation_sysYes_regRay hp0 hp1]; exact hεn),
    volume_repeatFailure_le (bitProj_isHermitian sysYes) (bitProj_mul_self sysYes)
      (permMatrix_isHermitian swapSY_swapSY) (permMatrix_mul_self swapSY_swapSY)
      (permMatrix_isHermitian swapSN_swapSN) (permMatrix_mul_self swapSN_swapSN) hy hn hL0 hL
      hε0 hε (regRay hp0 hp1) (expectation_swapSY_regRay hp0 hp1)
      (expectation_swapSN_regRay hp0 hp1)⟩

end CSD.RecordLayer

end
