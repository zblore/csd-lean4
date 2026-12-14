/-
Copyright (c) 2026 Zayn Blore. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zayn Blore
-/
module

public import CsdLean4.RecordLayer.RegisterChain

/-!
# RecordLayer/PointerReset: resetting the pointer

**TERM-SCOPE(Hamiltonian)** — this module uses the *restricted* sense of "Hamiltonian";
`specs/TERMS.md` records what is backed and what is not.

**Category:** 7-SigmaLayer (dynamical measurement). The author's programme of 2026-12-13
("Physical origin of quantum measurement"), Task 5, the reset. BACKLOG #445.

`RegisterChain.lean` uses a new pointer fibre for every run. This module asks whether the used
pointer can be brought back to the ready pairs and used again. There are three answers.

1. **A reset that does not read the carrier does not exist.** The detector leaves the pointers
   of a carrier with `⟨P⟩ = 0` in `(2L, 3L]` and those of a carrier with `⟨P⟩ = 1` in
   `(3L, 4L]`. Together they fill a set of volume `2L / 32`. The ready pairs have volume
   `L / 32`. No measure-preserving map of the pointer torus sends the first set into the second.
2. **A reset that reads the record on the carrier exists.** After a run outside its corridor the
   measured factor holds `1` or `0`. The detector's flow run backwards for the time `L`, on that
   carrier, returns the pointer to the ready pairs on both branches. It is a flow of the same
   energy, it preserves the volume, and it does not change any diagonal weight of the carrier.
3. **The reset pointer still holds the record.** After `Yes` the reset pointer has
   `θ₁ ≤ L ⟨P⟩`; after `No` it has `θ₁ > L ⟨P⟩`. So a second measurement with the reset
   pointer is decided by the first: if the two weights add to at most `1`, `Yes` is never
   followed by `Yes`; if they add to at least `1`, `No` is always followed by `Yes`. With a new
   pointer (`measurement_chain`) the second `Yes` fraction is the weight, whatever the first
   outcome was.

## Main results

* ★★ `no_blind_pointerReset` — answer 1.
* `repeatProtocol_snd` — outside the corridor the protocol leaves the pointer pair where the
  detector left it.
* `pointerReset`, ★★ `pointerReset_yes`, `pointerReset_no` — answer 2: the reset pointer pair,
  in closed form, and its membership in the ready pairs.
* `expectation_pointerReset_of_commute` — the reset keeps every weight that commutes with `P`.
* ★★★ `not_yes_after_yes_of_pointerReset`, `yes_after_no_of_pointerReset` — answer 3.
* `threeQubit_not_yes_after_yes`, `threeQubit_yes_after_no` — answer 3 on the chain of
  `RegisterFromRecord.lean`: for `p ≤ 1/2` a `Yes` is never followed by a `Yes`, and for
  `p ≥ 1/2` a `No` is always followed by a `Yes`.

## Exact scope

* Answer 1 is for maps of the pointer torus alone that work for a carrier with `⟨P⟩ = 0` and a
  carrier with `⟨P⟩ = 1`. For one carrier of known weight a fixed turn of the pointer is a reset.
* Answer 2 uses the calibration of the run (`⟨S_y P S_y⟩ = 1`, `⟨S_n P S_n⟩ = 0`) and a first
  pointer outside the corridor. Nothing is claimed in the corridor.
* Answer 3 is what the reset costs. The reset pointer is in the ready pairs, but given the
  record it fills only part of them. The statistics of a run with a new pointer therefore do not
  hold for a run with the reset pointer. The joint law of the two outcomes with the reset
  pointer is not computed here; the two theorems give the cases where it is `0` or `1`. The
  joint law of `n` runs with the reset pointer is in `RecordLayer/ResetChain.lean`.
* A reset whose pointer is as good as new, given the record, is not built and is not excluded
  here.
* The detector's calibration (UA-24) is assumed throughout. The weight is not derived.

## References

`RecordLayer/HamiltonianBinaryMeasurement.lean` (`binaryFlow_apply`, `rep_binaryFlow`,
`binaryFlow_mem_yes_iff`); `RecordLayer/RepeatableBinaryMeasurement.lean` (`repeatProtocol`);
`RecordLayer/PointerControlledExchange.lean` (`exchangeFlow_apply`,
`expectation_binaryOrbit_of_commute`); `RecordLayer/RegisterChain.lean` (`measurement_chain`);
`specs/unified-record-spacetime-plan.md` (UA-24); `specs/BACKLOG.md` #445; `specs/future-work.md`.
-/

@[expose] public section

noncomputable section

open Projectivization MeasureTheory Set Filter CSD.LF4
open scoped Manifold ContDiff LinearAlgebra.Projectivization Matrix.Norms.L2Operator Topology
open scoped Matrix

namespace CSD.RecordLayer

section General

variable {N : ℕ} {P Sy Sn : Matrix (Fin (N + 1)) (Fin (N + 1)) ℂ}

/-! ### A reset that does not read the carrier -/

/-- The pointer pair that the detector leaves, from a pair whose `θ₂` is in the linear part of
the ramp. -/
theorem binaryFlow_snd (hP : P.IsHermitian) (t : ℝ) (x : CPN (N + 1)) {θ : KTorus}
    (hθ : rep θ.2 ∈ Ioc (0 : ℝ) (1 / 32)) :
    (binaryFlow P rampF_periodic contDiff_rampF t (x, θ)).2
      = (θ.1 + ((t * (2 + expectation P x) : ℝ) : AddCircle (1 : ℝ)), θ.2) := by
  rw [binaryFlow_apply hP rampF_periodic contDiff_rampF t x θ, rampF_hramp θ.2 hθ, one_mul]

/-- Every pointer pair with `θ₁` in `(cL, (c+1)L]` is left by the detector on a carrier with
`2 + ⟨P⟩ = c`, from a ready pair. -/
theorem exists_ready_binaryFlow_eq (hP : P.IsHermitian) {L c : ℝ} (hL : L ≤ 1)
    (x : CPN (N + 1)) (hx : 2 + expectation P x = c) {r : KTorus}
    (hr1 : rep r.1 ∈ Ioc (c * L) ((c + 1) * L)) (hr2 : rep r.2 ∈ Ioc (0 : ℝ) (1 / 32)) :
    ∃ q ∈ binaryReady L, (binaryFlow P rampF_periodic contDiff_rampF L (x, q)).2 = r := by
  have hrep : rep (r.1 + ((-(c * L) : ℝ) : AddCircle (1 : ℝ))) = rep r.1 + -(c * L) :=
    rep_add_coe ⟨by linarith [hr1.1], by linarith [hr1.2]⟩
  refine ⟨(r.1 + ((-(c * L) : ℝ) : AddCircle (1 : ℝ)), r.2), ⟨?_, hr2⟩, ?_⟩
  · show rep (r.1 + ((-(c * L) : ℝ) : AddCircle (1 : ℝ))) ∈ Ioc (0 : ℝ) L
    rw [hrep]
    exact ⟨by linarith [hr1.1], by linarith [hr1.2]⟩
  · rw [binaryFlow_snd hP L x (θ := (r.1 + ((-(c * L) : ℝ) : AddCircle (1 : ℝ)), r.2)) hr2, hx]
    refine Prod.ext ?_ rfl
    show r.1 + ((-(c * L) : ℝ) : AddCircle (1 : ℝ)) + ((L * c : ℝ) : AddCircle (1 : ℝ)) = r.1
    rw [add_assoc, ← AddCircle.coe_add, show -(c * L) + L * c = 0 by ring]
    simp

/-- ★★ **No reset without reading the carrier.** No measure-preserving map of the pointer torus
returns to the ready pairs both the pointers that the detector leaves on a carrier with
`⟨P⟩ = 0` and those that it leaves on a carrier with `⟨P⟩ = 1`: the first fill a set of volume
`2L / 32`, the ready pairs have volume `L / 32`. -/
theorem no_blind_pointerReset (hP : P.IsHermitian) {L : ℝ} (hL0 : 0 < L) (hL : L < 1 / 8)
    {x₀ x₁ : CPN (N + 1)} (h0 : expectation P x₀ = 0) (h1 : expectation P x₁ = 1)
    (ψ : KTorus → KTorus) (hψ : Measurable ψ)
    (hmp : Measure.map ψ (volume : Measure KTorus) = volume)
    (hr0 : ∀ q ∈ binaryReady L,
      ψ (binaryFlow P rampF_periodic contDiff_rampF L (x₀, q)).2 ∈ binaryReady L)
    (hr1 : ∀ q ∈ binaryReady L,
      ψ (binaryFlow P rampF_periodic contDiff_rampF L (x₁, q)).2 ∈ binaryReady L) : False := by
  have hsub : (rep ⁻¹' Ioc (2 * L) (4 * L)) ×ˢ (rep ⁻¹' Ioc (0 : ℝ) (1 / 32))
      ⊆ ψ ⁻¹' binaryReady L := by
    rintro r ⟨hra, hrb⟩
    rcases le_or_gt (rep r.1) (3 * L) with h | h
    · obtain ⟨q, hq, rfl⟩ := exists_ready_binaryFlow_eq hP (c := 2) (by linarith) x₀
        (by rw [h0]; norm_num) ⟨hra.1, by linarith⟩ hrb
      exact hr0 q hq
    · obtain ⟨q, hq, rfl⟩ := exists_ready_binaryFlow_eq hP (c := 3) (by linarith) x₁
        (by rw [h1]; norm_num) ⟨h, by linarith [hra.2]⟩ hrb
      exact hr1 q hq
  have hvol := measure_mono (μ := (volume : Measure KTorus)) hsub
  have hpre : (volume : Measure KTorus) (ψ ⁻¹' binaryReady L) = volume (binaryReady L) := by
    conv_rhs => rw [← hmp]
    rw [Measure.map_apply hψ (measurableSet_binaryReady L)]
  rw [hpre, volume_binaryReady hL0.le (by linarith), Measure.volume_eq_prod, Measure.prod_prod,
    volume_repPreimage (by linarith) (by linarith) (by linarith),
    volume_repPreimage le_rfl (by norm_num) (by norm_num),
    ← ENNReal.ofReal_mul (by linarith),
    ENNReal.ofReal_le_ofReal_iff (by linarith)] at hvol
  linarith

/-! ### The pointer pair after the protocol -/

/-- Where the control is flat the exchange flow does not move the pointer pair. -/
theorem exchangeFlow_snd_of_flat {g : ℝ → ℝ} {S : Matrix (Fin (N + 1)) (Fin (N + 1)) ℂ}
    (hS : S.IsHermitian) (hg : Function.Periodic g 1) (hc : ContDiff ℝ ∞ g) (t : ℝ)
    (x : CPN (N + 1)) {θ : KTorus} (hd : hg.deriv_periodic.lift θ.1 = 0) :
    (exchangeFlow S hg hc t (x, θ)).2 = θ := by
  rw [exchangeFlow_apply hS hg hc t x θ, hd, zero_mul]
  simp

/-- **Outside the corridor the protocol leaves the pointer pair where the detector left it.** -/
theorem repeatProtocol_snd (hSy : Sy.IsHermitian) (hSn : Sn.IsHermitian) {L ε : ℝ}
    (hL : L < 1 / 8) (hε0 : 0 < ε) (hε : ε < L) (x : CPN (N + 1)) (q : KTorus)
    (hq : rep (binaryFlow P rampF_periodic contDiff_rampF L (x, q)).2.1
        ∈ Ioc (3 * L + ε) (4 * L)
      ∨ rep (binaryFlow P rampF_periodic contDiff_rampF L (x, q)).2.1
        ∈ Ioc (2 * L) (3 * L - ε)) :
    (repeatProtocol P Sy Sn L ε (x, q)).2
      = (binaryFlow P rampF_periodic contDiff_rampF L (x, q)).2 := by
  set y := binaryFlow P rampF_periodic contDiff_rampF L (x, q) with hy
  have huw : 3 * L - ε / 2 < 3 * L + ε / 2 := by linarith
  have hd : (exchangeCtrl_periodic (3 * L - ε / 2) (3 * L + ε / 2)).deriv_periodic.lift y.2.1
      = 0 := by
    rw [lift_eq_rep]
    rcases hq with hq | hq
    · exact deriv_exchangeCtrl_of_gt (by linarith) huw (by linarith [hq.1]) (by linarith [hq.2])
    · exact deriv_exchangeCtrl_of_lt huw (by linarith) (by linarith [hq.1]) (by linarith [hq.2])
  have hd' : (exchangeCtrlNeg_periodic (3 * L - ε / 2) (3 * L + ε / 2)).deriv_periodic.lift y.2.1
      = 0 := by
    rw [lift_eq_rep, deriv_exchangeCtrlNeg,
      ← lift_eq_rep (exchangeCtrl_periodic _ _).deriv_periodic, hd, neg_zero]
  obtain ⟨z, hz⟩ : ∃ z, z = exchangeFlow Sy (exchangeCtrl_periodic (3 * L - ε / 2)
      (3 * L + ε / 2)) (contDiff_exchangeCtrl _ _) Real.pi y := ⟨_, rfl⟩
  have h1 : z.2 = y.2 := by
    rw [hz]
    exact exchangeFlow_snd_of_flat hSy _ _ _ y.1 hd
  have h2 : (exchangeFlow Sn (exchangeCtrlNeg_periodic (3 * L - ε / 2) (3 * L + ε / 2))
      (contDiff_exchangeCtrlNeg _ _) Real.pi z).2 = z.2 :=
    exchangeFlow_snd_of_flat hSn _ _ _ z.1 (θ := z.2) (by rw [h1]; exact hd')
  have hgoal : repeatProtocol P Sy Sn L ε (x, q)
      = exchangeFlow Sn (exchangeCtrlNeg_periodic (3 * L - ε / 2) (3 * L + ε / 2))
        (contDiff_exchangeCtrlNeg _ _) Real.pi z := by
    rw [hz, hy]
    rfl
  rw [hgoal, h2, h1]

/-! ### A reset that reads the record -/

/-- **The reset**: the detector's flow, run backwards for the time `L`. -/
def pointerReset (P : Matrix (Fin (N + 1)) (Fin (N + 1)) ℂ) (L : ℝ) :
    KSigma (N + 1) → KSigma (N + 1) :=
  binaryFlow P rampF_periodic contDiff_rampF (-L)

/-- The reset preserves the arena's Liouville volume. -/
theorem arenaVolume_map_pointerReset (L : ℝ) :
    Measure.map (pointerReset P L) (arenaVolume N) = arenaVolume N :=
  arenaVolume_map_binaryFlow rampF_periodic contDiff_rampF (-L)

/-- The reset keeps every weight that commutes with `P`. -/
theorem expectation_pointerReset_of_commute {M : Matrix (Fin (N + 1)) (Fin (N + 1)) ℂ}
    (hM : M.IsHermitian) (hMP : M * P = P * M) (hP : P.IsHermitian) (L : ℝ)
    (z : KSigma (N + 1)) : expectation M (pointerReset P L z).1 = expectation M z.1 := by
  unfold pointerReset
  rw [show z = (z.1, z.2) from rfl, binaryFlow_apply hP rampF_periodic contDiff_rampF (-L)]
  exact expectation_binaryOrbit_of_commute hM hMP hP rampF_periodic z.2.2 z.1 (-L)

/-- The reset pointer pair, when the carrier's measured factor holds the value `e` and the
detector had left the pointer with `θ₁` in `((2 + e) L, (3 + e) L]`. -/
theorem pointerReset_snd (hP : P.IsHermitian) (hPP : P * P = P) {L : ℝ} (hL0 : 0 < L)
    (hL : L < 1 / 4) (x : CPN (N + 1)) {q : KTorus} (hq : q ∈ binaryReady L)
    {z : KSigma (N + 1)}
    (hz : z.2 = (binaryFlow P rampF_periodic contDiff_rampF L (x, q)).2) {e : ℝ}
    (he : expectation P z.1 = e)
    (hlo : (2 + e) * L < rep (binaryFlow P rampF_periodic contDiff_rampF L (x, q)).2.1)
    (hhi : rep (binaryFlow P rampF_periodic contDiff_rampF L (x, q)).2.1 ≤ (3 + e) * L) :
    rep (pointerReset P L z).2.1 = rep q.1 + L * (expectation P x - e)
      ∧ (pointerReset P L z).2.2 = q.2 := by
  have hpt := rep_binaryFlow hP hPP rampF_periodic contDiff_rampF rampF_hramp hL0 hL x hq
  have hy2 : (binaryFlow P rampF_periodic contDiff_rampF L (x, q)).2.2 = q.2 := by
    rw [binaryFlow_snd hP L x hq.2]
  have hz2 : rep z.2.2 ∈ Ioc (0 : ℝ) (1 / 32) := by
    rw [hz, hy2]
    exact hq.2
  have hsnd : (pointerReset P L z).2
      = (z.2.1 + ((-L * (2 + e) : ℝ) : AddCircle (1 : ℝ)), z.2.2) := by
    unfold pointerReset
    rw [show z = (z.1, z.2) from rfl, binaryFlow_snd hP (-L) z.1 hz2, he]
  rw [hsnd]
  refine ⟨?_, by rw [hz, hy2]⟩
  show rep (z.2.1 + ((-L * (2 + e) : ℝ) : AddCircle (1 : ℝ))) = _
  rw [hz, rep_add_coe ⟨by nlinarith, by nlinarith⟩, hpt]
  ring

/-- ★★ **The reset after `Yes`.** The reset pointer pair is ready, and its `θ₁` is the old one
moved down by `L (1 − ⟨P⟩)`, so it is at most `L ⟨P⟩`. -/
theorem pointerReset_yes (hP : P.IsHermitian) (hPP : P * P = P) (hSy : Sy.IsHermitian)
    (hSyy : Sy * Sy = 1) (hSn : Sn.IsHermitian) (hcy : Sy * P * Sy * P = P * (Sy * P * Sy))
    {L ε : ℝ} (hL0 : 0 < L) (hL : L < 1 / 8) (hε0 : 0 < ε) (hε : ε < L) (x : CPN (N + 1))
    {q : KTorus} (hq : q ∈ binaryReady L) (h1 : expectation (Sy * P * Sy) x = 1)
    (hyes : rep (binaryFlow P rampF_periodic contDiff_rampF L (x, q)).2.1
      ∈ Ioc (3 * L + ε) (4 * L)) :
    (pointerReset P L (repeatProtocol P Sy Sn L ε (x, q))).2 ∈ binaryReady L
    ∧ rep (pointerReset P L (repeatProtocol P Sy Sn L ε (x, q))).2.1
      = rep q.1 - L * (1 - expectation P x)
    ∧ rep (pointerReset P L (repeatProtocol P Sy Sn L ε (x, q))).2.1 ≤ L * expectation P x := by
  have he : expectation P (repeatProtocol P Sy Sn L ε (x, q)).1 = 1 := by
    rw [expectation_repeatProtocol_yes_of_commute hP hP hSy hSyy hSn hcy hL hε0 hε x q hyes, h1]
  obtain ⟨hrep, h2⟩ := pointerReset_snd hP hPP hL0 (by linarith : L < 1 / 4) x hq
    (repeatProtocol_snd hSy hSn hL hε0 hε x q (Or.inl hyes)) he
    (by linarith [hyes.1]) (by linarith [hyes.2])
  have hpt := rep_binaryFlow hP hPP rampF_periodic contDiff_rampF rampF_hramp hL0
    (by linarith : L < 1 / 4) x hq
  rw [hpt] at hyes
  have hx1 := expectation_le_one_of_idempotent hP hPP x
  refine ⟨⟨?_, by rw [h2]; exact hq.2⟩, by rw [hrep]; ring, ?_⟩
  · rw [hrep]
    exact ⟨by nlinarith [hyes.1], by nlinarith [hq.1.2, mul_nonneg hL0.le (sub_nonneg.2 hx1)]⟩
  · rw [hrep]
    nlinarith [hq.1.2]

/-- ★★ **The reset after `No`.** The reset pointer pair is ready, and its `θ₁` is the old one
moved up by `L ⟨P⟩`, so it is above `L ⟨P⟩`. -/
theorem pointerReset_no (hP : P.IsHermitian) (hPP : P * P = P) (hSy : Sy.IsHermitian)
    (hSn : Sn.IsHermitian) (hSnn : Sn * Sn = 1) (hcn : Sn * P * Sn * P = P * (Sn * P * Sn))
    {L ε : ℝ} (hL0 : 0 < L) (hL : L < 1 / 8) (hε0 : 0 < ε) (hε : ε < L) (x : CPN (N + 1))
    {q : KTorus} (hq : q ∈ binaryReady L) (h0 : expectation (Sn * P * Sn) x = 0)
    (hno : rep (binaryFlow P rampF_periodic contDiff_rampF L (x, q)).2.1
      ∈ Ioc (2 * L) (3 * L - ε)) :
    (pointerReset P L (repeatProtocol P Sy Sn L ε (x, q))).2 ∈ binaryReady L
    ∧ rep (pointerReset P L (repeatProtocol P Sy Sn L ε (x, q))).2.1
      = rep q.1 + L * expectation P x
    ∧ L * expectation P x < rep (pointerReset P L (repeatProtocol P Sy Sn L ε (x, q))).2.1 := by
  have he : expectation P (repeatProtocol P Sy Sn L ε (x, q)).1 = 0 := by
    rw [expectation_repeatProtocol_no_of_commute hP hP hSy hSn hSnn hcn hL hε0 hε x q hno, h0]
  obtain ⟨hrep, h2⟩ := pointerReset_snd hP hPP hL0 (by linarith : L < 1 / 4) x hq
    (repeatProtocol_snd hSy hSn hL hε0 hε x q (Or.inr hno)) he
    (by linarith [hno.1]) (by linarith [hno.2])
  have hpt := rep_binaryFlow hP hPP rampF_periodic contDiff_rampF rampF_hramp hL0
    (by linarith : L < 1 / 4) x hq
  rw [hpt] at hno
  have hx0 := expectation_nonneg_of_idempotent hP hPP x
  refine ⟨⟨?_, by rw [h2]; exact hq.2⟩, by rw [hrep]; ring, ?_⟩
  · rw [hrep]
    exact ⟨by nlinarith [hq.1.1, mul_nonneg hL0.le hx0], by nlinarith [hno.2]⟩
  · rw [hrep]
    nlinarith [hq.1.1]

/-! ### The reset pointer still holds the record -/

/-- ★★★ **With the reset pointer, `Yes` is never followed by `Yes`** when the two weights add to
at most `1`. Here `P₂` is any projector and its weight is taken on the carrier after the
reset. -/
theorem not_yes_after_yes_of_pointerReset (hP : P.IsHermitian) (hPP : P * P = P)
    (hSy : Sy.IsHermitian) (hSyy : Sy * Sy = 1) (hSn : Sn.IsHermitian)
    (hcy : Sy * P * Sy * P = P * (Sy * P * Sy))
    {P₂ : Matrix (Fin (N + 1)) (Fin (N + 1)) ℂ} (hP₂ : P₂.IsHermitian) (hPP₂ : P₂ * P₂ = P₂)
    {L ε : ℝ} (hL0 : 0 < L) (hL : L < 1 / 8) (hε0 : 0 < ε) (hε : ε < L) (x : CPN (N + 1))
    {q : KTorus} (hq : q ∈ binaryReady L) (h1 : expectation (Sy * P * Sy) x = 1)
    (hyes : rep (binaryFlow P rampF_periodic contDiff_rampF L (x, q)).2.1
      ∈ Ioc (3 * L + ε) (4 * L))
    (hsum : expectation P₂ (pointerReset P L (repeatProtocol P Sy Sn L ε (x, q))).1
      + expectation P x ≤ 1) :
    rep (binaryFlow P₂ rampF_periodic contDiff_rampF L
        (pointerReset P L (repeatProtocol P Sy Sn L ε (x, q)))).2.1 ∉ Ioc (3 * L) (4 * L) := by
  obtain ⟨hr, -, hle⟩ := pointerReset_yes hP hPP hSy hSyy hSn hcy hL0 hL hε0 hε x hq h1 hyes
  rw [show pointerReset P L (repeatProtocol P Sy Sn L ε (x, q))
      = ((pointerReset P L (repeatProtocol P Sy Sn L ε (x, q))).1,
        (pointerReset P L (repeatProtocol P Sy Sn L ε (x, q))).2) from rfl,
    binaryFlow_mem_yes_iff hP₂ hPP₂ rampF_periodic contDiff_rampF rampF_hramp hL0
      (by linarith : L < 1 / 4) _ hr, not_lt]
  nlinarith

/-- ★★★ **With the reset pointer, `No` is always followed by `Yes`** when the two weights add to
at least `1`. -/
theorem yes_after_no_of_pointerReset (hP : P.IsHermitian) (hPP : P * P = P)
    (hSy : Sy.IsHermitian) (hSn : Sn.IsHermitian) (hSnn : Sn * Sn = 1)
    (hcn : Sn * P * Sn * P = P * (Sn * P * Sn))
    {P₂ : Matrix (Fin (N + 1)) (Fin (N + 1)) ℂ} (hP₂ : P₂.IsHermitian) (hPP₂ : P₂ * P₂ = P₂)
    {L ε : ℝ} (hL0 : 0 < L) (hL : L < 1 / 8) (hε0 : 0 < ε) (hε : ε < L) (x : CPN (N + 1))
    {q : KTorus} (hq : q ∈ binaryReady L) (h0 : expectation (Sn * P * Sn) x = 0)
    (hno : rep (binaryFlow P rampF_periodic contDiff_rampF L (x, q)).2.1
      ∈ Ioc (2 * L) (3 * L - ε))
    (hsum : 1 ≤ expectation P₂ (pointerReset P L (repeatProtocol P Sy Sn L ε (x, q))).1
      + expectation P x) :
    rep (binaryFlow P₂ rampF_periodic contDiff_rampF L
        (pointerReset P L (repeatProtocol P Sy Sn L ε (x, q)))).2.1 ∈ Ioc (3 * L) (4 * L) := by
  obtain ⟨hr, -, hlt⟩ := pointerReset_no hP hPP hSy hSn hSnn hcn hL0 hL hε0 hε x hq h0 hno
  rw [show pointerReset P L (repeatProtocol P Sy Sn L ε (x, q))
      = ((pointerReset P L (repeatProtocol P Sy Sn L ε (x, q))).1,
        (pointerReset P L (repeatProtocol P Sy Sn L ε (x, q))).2) from rfl,
    binaryFlow_mem_yes_iff hP₂ hPP₂ rampF_periodic contDiff_rampF rampF_hramp hL0
      (by linarith : L < 1 / 4) _ hr]
  nlinarith

end General

/-! ### The chain with the reset pointer -/

section ThreeQubit

variable {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) {L ε : ℝ}

/-- **On the chain, for `p ≤ 1/2`, a `Yes` is never followed by a `Yes`** when the second
measurement (of the factor `y`, which carries the weight `p`) uses the reset pointer. -/
theorem threeQubit_not_yes_after_yes (hp : p ≤ 1 / 2) (hL0 : 0 < L) (hL : L < 1 / 8)
    (hε0 : 0 < ε) (hε : ε < L) {q : KTorus} (hq : q ∈ binaryReady L)
    (hyes : rep (binaryFlow (bitProj sysYes) rampF_periodic contDiff_rampF L
      (regRay hp0 hp1, q)).2.1 ∈ Ioc (3 * L + ε) (4 * L)) :
    rep (binaryFlow (bitProj regYYes) rampF_periodic contDiff_rampF L
        (pointerReset (bitProj sysYes) L (repeatProtocol (bitProj sysYes) (swapSY.permMatrix ℂ)
          (swapSN.permMatrix ℂ) L ε (regRay hp0 hp1, q)))).2.1 ∉ Ioc (3 * L) (4 * L) := by
  refine not_yes_after_yes_of_pointerReset (bitProj_isHermitian _) (bitProj_mul_self _)
    (permMatrix_isHermitian swapSY_swapSY) (permMatrix_mul_self swapSY_swapSY)
    (permMatrix_isHermitian swapSN_swapSN)
    (by rw [permMatrix_mul_bitProj_mul swapSY_swapSY swapSY_mem_sysYes]
        exact bitProj_mul_comm _ _)
    (bitProj_isHermitian _) (bitProj_mul_self _) hL0 hL hε0 hε _ hq
    (expectation_swapSY_regRay hp0 hp1) hyes ?_
  rw [expectation_pointerReset_of_commute (bitProj_isHermitian _) (bitProj_mul_comm _ _)
    (bitProj_isHermitian _), (register_from_record_yes hp0 hp1 hL hε0 hε q hyes).1,
    expectation_sysYes_regRay hp0 hp1]
  linarith

/-- **On the chain, for `p ≥ 1/2`, a `No` is always followed by a `Yes`** when the second
measurement (of the factor `n`, which carries the weight `p`) uses the reset pointer. -/
theorem threeQubit_yes_after_no (hp : 1 / 2 ≤ p) (hL0 : 0 < L) (hL : L < 1 / 8)
    (hε0 : 0 < ε) (hε : ε < L) {q : KTorus} (hq : q ∈ binaryReady L)
    (hno : rep (binaryFlow (bitProj sysYes) rampF_periodic contDiff_rampF L
      (regRay hp0 hp1, q)).2.1 ∈ Ioc (2 * L) (3 * L - ε)) :
    rep (binaryFlow (bitProj regNYes) rampF_periodic contDiff_rampF L
        (pointerReset (bitProj sysYes) L (repeatProtocol (bitProj sysYes) (swapSY.permMatrix ℂ)
          (swapSN.permMatrix ℂ) L ε (regRay hp0 hp1, q)))).2.1 ∈ Ioc (3 * L) (4 * L) := by
  refine yes_after_no_of_pointerReset (bitProj_isHermitian _) (bitProj_mul_self _)
    (permMatrix_isHermitian swapSY_swapSY) (permMatrix_isHermitian swapSN_swapSN)
    (permMatrix_mul_self swapSN_swapSN)
    (by rw [permMatrix_mul_bitProj_mul swapSN_swapSN swapSN_mem_sysYes]
        exact bitProj_mul_comm _ _)
    (bitProj_isHermitian _) (bitProj_mul_self _) hL0 hL hε0 hε _ hq
    (expectation_swapSN_regRay hp0 hp1) hno ?_
  rw [expectation_pointerReset_of_commute (bitProj_isHermitian _) (bitProj_mul_comm _ _)
    (bitProj_isHermitian _), (register_from_record_no hp0 hp1 hL hε0 hε q hno).1,
    expectation_sysYes_regRay hp0 hp1]
  linarith

end ThreeQubit

end CSD.RecordLayer

end
