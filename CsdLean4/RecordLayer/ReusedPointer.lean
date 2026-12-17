/-
Copyright (c) 2026 Zayn Blore. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zayn Blore
-/
module

public import CsdLean4.RecordLayer.ResetChain

/-!
# RecordLayer/ReusedPointer: the same apparatus used again, without a reset

**Category:** 7-SigmaLayer (dynamical measurement). The author's programme of 2026-12-13
("Physical origin of quantum measurement"), Task 5, the reuse of the apparatus. BACKLOG #445.

`PointerReset.lean` and `ResetChain.lean` bring the used pointer back to the ready pairs before
every run, by running the detector backwards on the carrier that holds the record.
`FreshPointerPrice.lean` and `FreshResetReadsPointer.lean` ask for more: a pointer as good as
new. This module uses the author's direction of 2026-12-17: a repeated measurement with the
same apparatus is a different measurement, with slightly different records. So the pointer is
not reset at all. It stays where the last run left it, and the next run is the same detector
with the two exchange controls turned to that place.

**The turned protocol.** `reusedProtocol P S_y S_n L ε a` is the detector for the time `L`
followed by the two exchanges, with the controls of `repeatProtocol` read at `θ₁ − a` instead
of `θ₁`. It is the composition of the same three flows, with the threshold at `a + 3L` instead
of `3L`. It is the ordinary protocol carried along by the turn of the first angle by `a`
(`reusedProtocol_turnPointer`), and for `a = 0` it is the ordinary protocol
(`reusedProtocol_zero`).

**One run.** On a calibrated carrier whose measured factor holds `p`, from a pointer that is
ready after the turn `a` and outside the corridor, the run leaves the carrier calibrated, leaves
the second angle where it was, and moves the first angle by exactly `L (2 + p)`
(`reusedRun_spec`). The next run is turned by `a + 2L` after `No` and by `a + 3L` after `Yes`:
the turn is read from the record.

**The joint law is that of the reset pointer.** The outcomes `b` are realised from the pointer
`q` at the turn `a` exactly when `θ₁ − a` lies in `resetAngles n b` (`reusedHistory_iff`), which
is the condition of `ResetChain.lean` for the pointer `(θ₁ − a, θ₂)`
(`reusedHistory_iff_resetHistory`). So the volume of a history is the same
(`volume_reusedHistory`), and the count of `Yes` is within `1` of `n p` for every realised
history (`reusedHistory_yesCount`).

**The pointer holds the count.** After `n` runs the first angle has advanced by `n L (2 + p)`,
and it lies in the cell of length `L` that starts at `a + 2 n L + L · #Yes`
(`reusedFinal_spec`, `reusedFinal_mem`).

## Main results

* `turnPointer`, `binaryFlow_turnPointer`, `exchangeFlow_turnPointer`.
* `reusedProtocol`, ★★ `reusedProtocol_turnPointer`, `reusedProtocol_eq`,
  `reusedProtocol_zero`.
* `reusedStep`, `reusedPointer`, `reusedStep_eq`, ★★ `reusedRun_spec`.
* `reusedHistory`, ★★★ `reusedHistory_iff`, ★★ `reusedHistory_iff_resetHistory`,
  ★★ `reusedHistory_yesCount`, ★★ `volume_reusedHistory`.
* `reusedFinal`, ★★★ `reusedFinal_spec`, `reusedFinal_mem`.

## Exact scope

* **No reset is applied.** Between two runs the pointer is not moved. What changes is the place
  of the exchange controls of the next run, which is `a + 3L ± ε/2` for the turn `a`.
* **The turn of each run is chosen from the earlier records.** It is `2L` or `3L` more than the
  turn before, according to the outcome. The roles of the registers are chosen from the earlier
  records in the same way, as in `RegisterChain.lean`. A single energy fixed in advance that
  does this is not built here; `RecordLayer/ReusedPointerRecord.lean` shows what one energy
  does give and that the pointer alone cannot switch the exchanges.
* **The runs are not independent.** The joint law is that of `ResetChain.lean`: the outcomes
  are fixed by the first angle, and two `Yes` in a row have volume `0` for `p ≤ 1/2`. The reuse
  gives the weight as a frequency, to within `1/n`, and not a sequence of independent readings.
* **Every run outside its corridor**, on a carrier calibrated at the start, as in
  `ResetChain.lean`. The histories with a run in its corridor are not described.
* **The cells are read on the circle.** The cell that starts at `a + 2 n L + L · #Yes` is a set
  of first angles modulo `1`. For `(3 n + 1) L ≤ 1` and `a = 0` the cells of different counts
  are different sets; for larger `n` they repeat, and the count is read modulo `1 / L` only.
  This is not used in the theorems.
* Whether a pointer as good as new can be had by a flow is not answered here. The reuse above
  does not need it.
* The detector's calibration (UA-24) is assumed throughout. The weight is not derived.
* Three qubits, `N = 7`, for the chain. The turned protocol is for any `N`.

## References

`RecordLayer/ResetChain.lean` (`resetRun_spec`, `resetHistory_iff`, `resetAngles`,
`resetAngles_final`, `resetHistory_yesCount`, `volume_resetHistory`);
`RecordLayer/PointerReset.lean` (`binaryFlow_snd`, `repeatProtocol_snd`);
`RecordLayer/RepeatableBinaryMeasurement.lean` (`repeatProtocol`, `exchangeCtrl`);
`RecordLayer/PointerControlledExchange.lean` (`exchangeFlow_apply`);
`RecordLayer/HamiltonianBinaryMeasurement.lean` (`binaryFlow_apply`);
`RecordLayer/FreshPointerPrice.lean`, `RecordLayer/FreshResetReadsPointer.lean` (the pointer as
good as new); `specs/unified-record-spacetime-plan.md` (UA-24); `specs/BACKLOG.md` #445;
`specs/future-work.md`.
-/

@[expose] public section

noncomputable section

open Projectivization MeasureTheory Set Filter CSD.LF4
open scoped Manifold ContDiff LinearAlgebra.Projectivization Matrix.Norms.L2Operator Topology
open scoped Matrix ENNReal

namespace CSD.RecordLayer

/-! ### The turn of the first angle -/

section Turn

variable {N : ℕ} {P Sy Sn S : Matrix (Fin (N + 1)) (Fin (N + 1)) ℂ}

/-- **The turn of the pointer's first angle** by `a`. -/
def turnPointer (a : ℝ) (z : KSigma (N + 1)) : KSigma (N + 1) :=
  (z.1, (z.2.1 + ((a : ℝ) : AddCircle (1 : ℝ)), z.2.2))

theorem turnPointer_sub (a : ℝ) (x : CPN (N + 1)) (q : KTorus) :
    turnPointer a (x, (q.1 - ((a : ℝ) : AddCircle (1 : ℝ)), q.2)) = (x, q) := by
  unfold turnPointer
  exact Prod.ext rfl (Prod.ext (sub_add_cancel _ _) rfl)

/-- The detector's flow does not read the first angle: it commutes with the turn. -/
theorem binaryFlow_turnPointer {f : ℝ → ℝ} (hP : P.IsHermitian) (hf : Function.Periodic f 1)
    (hc : ContDiff ℝ ∞ f) (t a : ℝ) (z : KSigma (N + 1)) :
    binaryFlow P hf hc t (turnPointer a z) = turnPointer a (binaryFlow P hf hc t z) := by
  obtain ⟨x, θ⟩ := z
  unfold turnPointer
  rw [binaryFlow_apply hP hf hc t x θ,
    binaryFlow_apply hP hf hc t x (θ.1 + ((a : ℝ) : AddCircle (1 : ℝ)), θ.2)]
  exact Prod.ext rfl (Prod.ext (add_right_comm _ _ _) rfl)

/-- The lift of a control read at `x − a`, at the turned angle, is the lift of the control. -/
theorem lift_sub_const_add {g : ℝ → ℝ} (hg : Function.Periodic g 1) (a : ℝ)
    (φ : AddCircle (1 : ℝ)) :
    (hg.sub_const a).lift (φ + ((a : ℝ) : AddCircle (1 : ℝ))) = hg.lift φ := by
  rw [lift_eq_rep hg φ]
  conv_lhs => rw [← coe_rep φ, ← AddCircle.coe_add]
  rw [Function.Periodic.lift_coe]
  simp

/-- The same for the derivative of the control. -/
theorem deriv_lift_sub_const_add {g : ℝ → ℝ} (hg : Function.Periodic g 1) (a : ℝ)
    (φ : AddCircle (1 : ℝ)) :
    (hg.sub_const a).deriv_periodic.lift (φ + ((a : ℝ) : AddCircle (1 : ℝ)))
      = hg.deriv_periodic.lift φ := by
  rw [lift_eq_rep hg.deriv_periodic φ]
  conv_lhs => rw [← coe_rep φ, ← AddCircle.coe_add]
  rw [Function.Periodic.lift_coe, deriv_comp_sub_const]
  simp

theorem schrodingerUnitary_congr {n : ℕ} {H H' : Matrix (Fin n) (Fin n) ℂ} (h : H = H')
    (hH : H.IsHermitian) (hH' : H'.IsHermitian) (t : ℝ) :
    Matrix.schrodingerUnitary hH t = Matrix.schrodingerUnitary hH' t := by
  subst h
  rfl

/-- **The exchange flow with its control read at `θ₁ − a`** is the exchange flow carried along
by the turn. -/
theorem exchangeFlow_turnPointer {g : ℝ → ℝ} (hS : S.IsHermitian) (hg : Function.Periodic g 1)
    (hc : ContDiff ℝ ∞ g) (a : ℝ) (hc' : ContDiff ℝ ∞ fun x => g (x - a)) (t : ℝ)
    (z : KSigma (N + 1)) :
    exchangeFlow S (hg.sub_const a) hc' t (turnPointer a z)
      = turnPointer a (exchangeFlow S hg hc t z) := by
  obtain ⟨x, θ⟩ := z
  have hM : coupledMatrix 0 (exchangeQ S) (hg.sub_const a)
        (θ.1 + ((a : ℝ) : AddCircle (1 : ℝ)))
      = coupledMatrix 0 (exchangeQ S) hg θ.1 := by
    unfold coupledMatrix
    rw [lift_sub_const_add]
  have hU : ∀ s : ℝ, Matrix.schrodingerUnitary (coupledMatrix_isHermitian
        Matrix.isHermitian_zero (exchangeQ_isHermitian hS) (hg.sub_const a)
          (θ.1 + ((a : ℝ) : AddCircle (1 : ℝ)))) s
      = Matrix.schrodingerUnitary (coupledMatrix_isHermitian
        Matrix.isHermitian_zero (exchangeQ_isHermitian hS) hg θ.1) s :=
    fun s => schrodingerUnitary_congr hM _ _ s
  have hA : coupledAccum Matrix.isHermitian_zero (exchangeQ_isHermitian hS) (hg.sub_const a)
        (θ.1 + ((a : ℝ) : AddCircle (1 : ℝ))) x t
      = coupledAccum Matrix.isHermitian_zero (exchangeQ_isHermitian hS) hg θ.1 x t := by
    unfold coupledAccum
    simp_rw [hU]
  unfold turnPointer
  rw [exchangeFlow_apply hS (hg.sub_const a) hc' t x (θ.1 + ((a : ℝ) : AddCircle (1 : ℝ)), θ.2),
    exchangeFlow_apply hS hg hc t x θ]
  dsimp only
  rw [hU, hA, deriv_lift_sub_const_add hg]

/-! ### The turned protocol -/

/-- **The protocol with its controls turned by `a`**: the detector for the time `L`, then the
two exchanges, with the controls of `repeatProtocol` read at `θ₁ − a`. -/
def reusedProtocol (P Sy Sn : Matrix (Fin (N + 1)) (Fin (N + 1)) ℂ) (L ε a : ℝ)
    (z : KSigma (N + 1)) : KSigma (N + 1) :=
  exchangeFlow Sn ((exchangeCtrlNeg_periodic (3 * L - ε / 2) (3 * L + ε / 2)).sub_const a)
    ((contDiff_exchangeCtrlNeg _ _).comp (contDiff_id.sub contDiff_const)) Real.pi
    (exchangeFlow Sy ((exchangeCtrl_periodic (3 * L - ε / 2) (3 * L + ε / 2)).sub_const a)
      ((contDiff_exchangeCtrl _ _).comp (contDiff_id.sub contDiff_const)) Real.pi
      (binaryFlow P rampF_periodic contDiff_rampF L z))

/-- ★★ **The turned protocol is the protocol carried along by the turn.** -/
theorem reusedProtocol_turnPointer (hP : P.IsHermitian) (hSy : Sy.IsHermitian)
    (hSn : Sn.IsHermitian) (L ε a : ℝ) (z : KSigma (N + 1)) :
    reusedProtocol P Sy Sn L ε a (turnPointer a z)
      = turnPointer a (repeatProtocol P Sy Sn L ε z) := by
  unfold reusedProtocol repeatProtocol
  rw [binaryFlow_turnPointer hP,
    exchangeFlow_turnPointer hSy (exchangeCtrl_periodic _ _) (contDiff_exchangeCtrl _ _),
    exchangeFlow_turnPointer hSn (exchangeCtrlNeg_periodic _ _) (contDiff_exchangeCtrlNeg _ _)]

/-- The turned protocol on a pointer, through the ordinary protocol on the pointer turned
back. -/
theorem reusedProtocol_eq (hP : P.IsHermitian) (hSy : Sy.IsHermitian) (hSn : Sn.IsHermitian)
    (L ε a : ℝ) (x : CPN (N + 1)) (q : KTorus) :
    reusedProtocol P Sy Sn L ε a (x, q)
      = turnPointer a (repeatProtocol P Sy Sn L ε
          (x, (q.1 - ((a : ℝ) : AddCircle (1 : ℝ)), q.2))) := by
  rw [← reusedProtocol_turnPointer hP hSy hSn, turnPointer_sub]

/-- With no turn the turned protocol is the protocol. -/
theorem reusedProtocol_zero (hP : P.IsHermitian) (hSy : Sy.IsHermitian) (hSn : Sn.IsHermitian)
    (L ε : ℝ) (z : KSigma (N + 1)) :
    reusedProtocol P Sy Sn L ε 0 z = repeatProtocol P Sy Sn L ε z := by
  have h0 : ∀ w : KSigma (N + 1), turnPointer 0 w = w := fun w => by
    unfold turnPointer
    exact Prod.ext rfl (Prod.ext (by rw [AddCircle.coe_zero, add_zero]) rfl)
  have h := reusedProtocol_turnPointer hP hSy hSn L ε 0 z
  rwa [h0, h0] at h

end Turn

/-! ### One run with the pointer where the last run left it -/

section Reused

variable {p L ε : ℝ}

open Classical in
/-- **One run at the turn `a`**: the turned protocol with the roles of `s`, and the roles
updated from the first pointer read at `θ₁ − a`. -/
def reusedStep (L ε a : ℝ) (s : ChainState) (q : KTorus) : ChainState :=
  (if rep ((binaryFlow (bitProj (factorYes (s.1 0))) rampF_periodic contDiff_rampF L
        (s.2, q)).2.1 - ((a : ℝ) : AddCircle (1 : ℝ))) ∈ Ioc (3 * L + ε) (4 * L)
      then s.1 * Equiv.swap 0 1 else s.1 * Equiv.swap 0 2,
   (reusedProtocol (bitProj (factorYes (s.1 0))) ((factorSwap (s.1 0) (s.1 1)).permMatrix ℂ)
      ((factorSwap (s.1 0) (s.1 2)).permMatrix ℂ) L ε a (s.2, q)).1)

/-- **The pointer after one run at the turn `a`.** It is not reset. -/
def reusedPointer (L ε a : ℝ) (s : ChainState) (q : KTorus) : KTorus :=
  (reusedProtocol (bitProj (factorYes (s.1 0))) ((factorSwap (s.1 0) (s.1 1)).permMatrix ℂ)
    ((factorSwap (s.1 0) (s.1 2)).permMatrix ℂ) L ε a (s.2, q)).2

/-- The run at the turn `a` is the run of the chain on the pointer turned back. -/
theorem reusedStep_eq (L ε a : ℝ) (s : ChainState) (q : KTorus) :
    reusedStep L ε a s q
      = chainStep L ε s (q.1 - ((a : ℝ) : AddCircle (1 : ℝ)), q.2) := by
  have hP := bitProj_isHermitian (N := 7) (factorYes (s.1 0))
  have hSy := permMatrix_isHermitian (factorSwap_factorSwap (s.1 0) (s.1 1))
  have hSn := permMatrix_isHermitian (factorSwap_factorSwap (s.1 0) (s.1 2))
  have hb : (binaryFlow (bitProj (factorYes (s.1 0))) rampF_periodic contDiff_rampF L
        (s.2, q)).2.1 - ((a : ℝ) : AddCircle (1 : ℝ))
      = (binaryFlow (bitProj (factorYes (s.1 0))) rampF_periodic contDiff_rampF L
        (s.2, (q.1 - ((a : ℝ) : AddCircle (1 : ℝ)), q.2))).2.1 := by
    have h := binaryFlow_turnPointer hP rampF_periodic contDiff_rampF L a
      (s.2, (q.1 - ((a : ℝ) : AddCircle (1 : ℝ)), q.2))
    rw [turnPointer_sub] at h
    rw [h]
    exact add_sub_cancel_right _ _
  unfold reusedStep chainStep chainPointer
  rw [hb, reusedProtocol_eq hP hSy hSn]
  rfl

/-- The pointer after the run at the turn `a`, through the ordinary protocol. -/
theorem reusedPointer_eq (L ε a : ℝ) (s : ChainState) (q : KTorus) :
    reusedPointer L ε a s q
      = ((repeatProtocol (bitProj (factorYes (s.1 0)))
            ((factorSwap (s.1 0) (s.1 1)).permMatrix ℂ)
            ((factorSwap (s.1 0) (s.1 2)).permMatrix ℂ) L ε
            (s.2, (q.1 - ((a : ℝ) : AddCircle (1 : ℝ)), q.2))).2.1
          + ((a : ℝ) : AddCircle (1 : ℝ)),
        (repeatProtocol (bitProj (factorYes (s.1 0)))
            ((factorSwap (s.1 0) (s.1 1)).permMatrix ℂ)
            ((factorSwap (s.1 0) (s.1 2)).permMatrix ℂ) L ε
            (s.2, (q.1 - ((a : ℝ) : AddCircle (1 : ℝ)), q.2))).2.2) := by
  have hP := bitProj_isHermitian (N := 7) (factorYes (s.1 0))
  have hSy := permMatrix_isHermitian (factorSwap_factorSwap (s.1 0) (s.1 1))
  have hSn := permMatrix_isHermitian (factorSwap_factorSwap (s.1 0) (s.1 2))
  unfold reusedPointer
  rw [reusedProtocol_eq hP hSy hSn]
  rfl

/-- ★★ **One run without a reset advances the pointer by `L (2 + p)`.** On a calibrated carrier,
from a pointer that after the turn back by `a` is in the branch set of the outcome `b`: the next
state is calibrated, the second angle is unchanged, the first angle has advanced by
`L (2 + p)`, and read from the next turn `a + 2L` (after `No`) or `a + 3L` (after `Yes`) it is
`θ₁ − a + L p`, less `L` after `Yes`. -/
theorem reusedRun_spec (hL0 : 0 < L) (hL : L < 1 / 8) (hε0 : 0 < ε) (hε : ε < L) (a : ℝ)
    (s : ChainState) (h : ChainHolds ![p, 1, 0] s) {q : KTorus} {b : Bool}
    (hq : (q.1 - ((a : ℝ) : AddCircle (1 : ℝ)), q.2) ∈ chainBranch L ε s b) :
    ChainHolds ![p, 1, 0] (reusedStep L ε a s q)
      ∧ (reusedPointer L ε a s q).2 = q.2
      ∧ (reusedPointer L ε a s q).1 = q.1 + ((L * (2 + p) : ℝ) : AddCircle (1 : ℝ))
      ∧ rep ((reusedPointer L ε a s q).1
            - ((a + 2 * L + cond b L 0 : ℝ) : AddCircle (1 : ℝ)))
          = rep (q.1 - ((a : ℝ) : AddCircle (1 : ℝ))) + L * p - cond b L 0 := by
  have hP := bitProj_isHermitian (N := 7) (factorYes (s.1 0))
  have hSy := permMatrix_isHermitian (factorSwap_factorSwap (s.1 0) (s.1 1))
  have hSn := permMatrix_isHermitian (factorSwap_factorSwap (s.1 0) (s.1 2))
  have hw0 : expectation (bitProj (factorYes (s.1 0))) s.2 = p := h.1
  have hout := chainPointer_of_mem_chainBranch hq
  have hready : rep q.2 ∈ Ioc (0 : ℝ) (1 / 32) := by
    cases b
    · exact (show (q.1 - ((a : ℝ) : AddCircle (1 : ℝ)), q.2)
        ∈ binaryNoOutSet (bitProj (factorYes (s.1 0))) L ε s.2 from hq).1.2
    · exact (show (q.1 - ((a : ℝ) : AddCircle (1 : ℝ)), q.2)
        ∈ binaryYesOutSet (bitProj (factorYes (s.1 0))) L ε s.2 from hq).1.2
  have hsnd := repeatProtocol_snd (P := bitProj (factorYes (s.1 0))) hSy hSn hL hε0 hε s.2
    (q.1 - ((a : ℝ) : AddCircle (1 : ℝ)), q.2) hout
  have hbf := binaryFlow_snd hP L s.2 (θ := (q.1 - ((a : ℝ) : AddCircle (1 : ℝ)), q.2)) hready
  rw [hw0] at hbf
  have hptr : reusedPointer L ε a s q
      = (q.1 + ((L * (2 + p) : ℝ) : AddCircle (1 : ℝ)), q.2) := by
    rw [reusedPointer_eq, hsnd, hbf]
    exact Prod.ext (by show q.1 - _ + _ + _ = q.1 + _; abel) rfl
  have hreset := (resetRun_spec hL0 hL hε0 hε s h hq).2.2
  have hmem : rep (q.1 - ((a : ℝ) : AddCircle (1 : ℝ))) + (L * p - cond b L 0)
      ∈ Ioc (0 : ℝ) 1 := by
    have h1 : rep (q.1 - ((a : ℝ) : AddCircle (1 : ℝ))) + (L * p - cond b L 0)
        = rep (resetRun L ε s (q.1 - ((a : ℝ) : AddCircle (1 : ℝ)), q.2)).2.1 := by
      rw [hreset]
      ring
    rw [h1]
    exact rep_mem_Ioc _
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [reusedStep_eq]
    exact chainHolds_chainStep hL hε0 hε s _ h hout
  · rw [hptr]
  · rw [hptr]
  · rw [hptr]
    have he : q.1 + ((L * (2 + p) : ℝ) : AddCircle (1 : ℝ))
          - ((a + 2 * L + cond b L 0 : ℝ) : AddCircle (1 : ℝ))
        = q.1 - ((a : ℝ) : AddCircle (1 : ℝ))
          + ((L * p - cond b L 0 : ℝ) : AddCircle (1 : ℝ)) := by
      have e : ((L * (2 + p) : ℝ) : AddCircle (1 : ℝ))
          = ((L * p - cond b L 0 : ℝ) : AddCircle (1 : ℝ))
            + ((a + 2 * L + cond b L 0 : ℝ) : AddCircle (1 : ℝ))
            - ((a : ℝ) : AddCircle (1 : ℝ)) := by
        rw [← AddCircle.coe_add, ← AddCircle.coe_sub]
        congr 1
        ring
      rw [e]
      abel
    show rep (q.1 + ((L * (2 + p) : ℝ) : AddCircle (1 : ℝ))
        - ((a + 2 * L + cond b L 0 : ℝ) : AddCircle (1 : ℝ))) = _
    rw [he, rep_add_coe hmem]
    ring

/-! ### The histories without a reset -/

/-- **A realised history with the pointer used again**: from the turn `a`, the state `s` and
the pointer `q`, the outcomes are `b`, each run outside its corridor. The pointer is not reset;
the next run is turned by `2L` more after `No` and by `3L` more after `Yes`. -/
def reusedHistory (L ε : ℝ) : (n : ℕ) → ℝ → ChainState → KTorus → (Fin n → Bool) → Prop
  | 0, _, _, _, _ => True
  | n + 1, a, s, q, b =>
      (q.1 - ((a : ℝ) : AddCircle (1 : ℝ)), q.2) ∈ chainBranch L ε s (b 0)
      ∧ reusedHistory L ε n (a + 2 * L + cond (b 0) L 0) (reusedStep L ε a s q)
          (reusedPointer L ε a s q) (Fin.tail b)

/-- ★★★ **Without a reset the outcomes are fixed by the first angle, as with the reset.** On a
calibrated carrier with measured weight `p`, the pointer `q` at the turn `a` realises the
outcomes `b` exactly when `θ₁ − a` is in `resetAngles n b` and, if there is a run, its second
angle is ready. -/
theorem reusedHistory_iff (hL0 : 0 < L) (hL : L < 1 / 8) (hε0 : 0 < ε) (hε : ε < L) :
    ∀ (n : ℕ) (a : ℝ) (s : ChainState) (q : KTorus) (b : Fin n → Bool),
      ChainHolds ![p, 1, 0] s →
      (reusedHistory L ε n a s q b
        ↔ rep (q.1 - ((a : ℝ) : AddCircle (1 : ℝ))) ∈ resetAngles L ε p n b
          ∧ (0 < n → rep q.2 ∈ Ioc (0 : ℝ) (1 / 32)))
  | 0, _, _, _, _, _ => ⟨fun _ => ⟨trivial, fun h => absurd h (lt_irrefl 0)⟩, fun _ => trivial⟩
  | n + 1, a, s, q, b, h => by
    have hbr : (q.1 - ((a : ℝ) : AddCircle (1 : ℝ)), q.2) ∈ chainBranch L ε s (b 0)
        ↔ rep (q.1 - ((a : ℝ) : AddCircle (1 : ℝ)))
            ∈ cond (b 0) (Ioc (L * (1 - p) + ε) L) (Ioc 0 (L * (1 - p) - ε))
          ∧ rep q.2 ∈ Ioc (0 : ℝ) (1 / 32) := by
      rw [chainBranch_eq hL0 (by linarith) hε0.le s h (b 0)]
      show (q.1 - ((a : ℝ) : AddCircle (1 : ℝ)), q.2) ∈ branchSet L ε p (b 0) ↔ _
      cases b 0 <;> exact Iff.rfl
    show ((q.1 - ((a : ℝ) : AddCircle (1 : ℝ)), q.2) ∈ chainBranch L ε s (b 0)
        ∧ reusedHistory L ε n (a + 2 * L + cond (b 0) L 0) (reusedStep L ε a s q)
          (reusedPointer L ε a s q) (Fin.tail b))
      ↔ (rep (q.1 - ((a : ℝ) : AddCircle (1 : ℝ)))
            ∈ cond (b 0) (Ioc (L * (1 - p) + ε) L) (Ioc 0 (L * (1 - p) - ε))
          ∧ rep (q.1 - ((a : ℝ) : AddCircle (1 : ℝ))) + L * p - cond (b 0) L 0
            ∈ resetAngles L ε p n (Fin.tail b))
        ∧ (0 < n + 1 → rep q.2 ∈ Ioc (0 : ℝ) (1 / 32))
    constructor
    · rintro ⟨hq, hrest⟩
      obtain ⟨hcal, h2, -, h1⟩ := reusedRun_spec hL0 hL hε0 hε a s h hq
      have ih := (reusedHistory_iff hL0 hL hε0 hε n _ _ _ (Fin.tail b) hcal).1 hrest
      rw [h1] at ih
      exact ⟨⟨(hbr.1 hq).1, ih.1⟩, fun _ => (hbr.1 hq).2⟩
    · rintro ⟨⟨hθ, hrest⟩, hθ2⟩
      have hq : (q.1 - ((a : ℝ) : AddCircle (1 : ℝ)), q.2) ∈ chainBranch L ε s (b 0) :=
        hbr.2 ⟨hθ, hθ2 (Nat.succ_pos n)⟩
      obtain ⟨hcal, h2, -, h1⟩ := reusedRun_spec hL0 hL hε0 hε a s h hq
      refine ⟨hq, (reusedHistory_iff hL0 hL hε0 hε n _ _ _ (Fin.tail b) hcal).2
        ⟨?_, fun _ => ?_⟩⟩
      · rw [h1]
        exact hrest
      · rw [h2]
        exact hθ2 (Nat.succ_pos n)

/-- ★★ **The histories without a reset are those with the reset**, for the pointer turned
back. -/
theorem reusedHistory_iff_resetHistory (hL0 : 0 < L) (hL : L < 1 / 8) (hε0 : 0 < ε)
    (hε : ε < L) (n : ℕ) (a : ℝ) (s : ChainState) (q : KTorus) (b : Fin n → Bool)
    (h : ChainHolds ![p, 1, 0] s) :
    reusedHistory L ε n a s q b
      ↔ resetHistory L ε n s (q.1 - ((a : ℝ) : AddCircle (1 : ℝ)), q.2) b := by
  rw [reusedHistory_iff hL0 hL hε0 hε n a s q b h,
    resetHistory_iff hL0 hL hε0 hε n s _ b h]

/-- ★★ **Without a reset the count of `Yes` is within `1` of `n p`, for every realised
history.** -/
theorem reusedHistory_yesCount (hL0 : 0 < L) (hL : L < 1 / 8) (hε0 : 0 < ε) (hε : ε < L)
    (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (n : ℕ) (a : ℝ) (s : ChainState) (q : KTorus)
    (b : Fin n → Bool) (h : ChainHolds ![p, 1, 0] s) (hb : reusedHistory L ε n a s q b) :
    |yesCount b - n * p| < 1 :=
  resetHistory_yesCount hL0 hL hε0 hε hp0 hp1 n s _ b h
    ((reusedHistory_iff_resetHistory hL0 hL hε0 hε n a s q b h).1 hb)

/-- ★★ **The joint law of `n + 1` runs without a reset** is that of the reset pointer: the
pointers that realise the outcomes `b` at the turn `a` have volume the length of
`resetAngles (n + 1) b` times `1/32`. -/
theorem volume_reusedHistory (hL0 : 0 < L) (hL : L < 1 / 8) (hε0 : 0 < ε) (hε : ε < L)
    (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (n : ℕ) (a : ℝ) (s : ChainState)
    (h : ChainHolds ![p, 1, 0] s) (b : Fin (n + 1) → Bool) :
    volume {q : KTorus | reusedHistory L ε (n + 1) a s q b}
      = volume (resetAngles L ε p (n + 1) b) * ENNReal.ofReal (1 / 32) := by
  have hset : {q : KTorus | reusedHistory L ε (n + 1) a s q b}
      = (fun q : KTorus => q + ((-((a : ℝ) : AddCircle (1 : ℝ)), 0) : KTorus))
        ⁻¹' {q : KTorus | resetHistory L ε (n + 1) s q b} := by
    ext q
    have e : q + ((-((a : ℝ) : AddCircle (1 : ℝ)), 0) : KTorus)
        = (q.1 - ((a : ℝ) : AddCircle (1 : ℝ)), q.2) :=
      Prod.ext (sub_eq_add_neg _ _).symm (add_zero _)
    show reusedHistory L ε (n + 1) a s q b ↔ resetHistory L ε (n + 1) s (q + _) b
    rw [e]
    exact reusedHistory_iff_resetHistory hL0 hL hε0 hε (n + 1) a s q b h
  rw [hset, measure_preimage_add_right, volume_resetHistory hL0 hL hε0 hε hp0 hp1 n s h b]

/-! ### The pointer holds the count -/

/-- **The pointer after `n` runs without a reset**, for the outcomes `b`. -/
def reusedFinal (L ε : ℝ) : (n : ℕ) → ℝ → ChainState → KTorus → (Fin n → Bool) → KTorus
  | 0, _, _, q, _ => q
  | n + 1, a, s, q, b =>
      reusedFinal L ε n (a + 2 * L + cond (b 0) L 0) (reusedStep L ε a s q)
        (reusedPointer L ε a s q) (Fin.tail b)

/-- ★★★ **After `n` runs without a reset the pointer has advanced by `n L (2 + p)`**, its
second angle is where it was, and read from the turn `a + 2 n L + L · #Yes` its first angle is
`θ₁ − a + n L p − L · #Yes`. -/
theorem reusedFinal_spec (hL0 : 0 < L) (hL : L < 1 / 8) (hε0 : 0 < ε) (hε : ε < L) :
    ∀ (n : ℕ) (a : ℝ) (s : ChainState) (q : KTorus) (b : Fin n → Bool),
      ChainHolds ![p, 1, 0] s → reusedHistory L ε n a s q b →
      (reusedFinal L ε n a s q b).2 = q.2
        ∧ (reusedFinal L ε n a s q b).1
            = q.1 + ((n * (L * (2 + p)) : ℝ) : AddCircle (1 : ℝ))
        ∧ rep ((reusedFinal L ε n a s q b).1
              - ((a + 2 * n * L + L * yesCount b : ℝ) : AddCircle (1 : ℝ)))
            = rep (q.1 - ((a : ℝ) : AddCircle (1 : ℝ))) + n * (L * p) - L * yesCount b
  | 0, a, _, q, _, _, _ => by
    refine ⟨rfl, ?_, ?_⟩
    · show q.1 = q.1 + (((0 : ℕ) * (L * (2 + p)) : ℝ) : AddCircle (1 : ℝ))
      rw [Nat.cast_zero, zero_mul, AddCircle.coe_zero, add_zero]
    · show rep (q.1 - ((a + 2 * ((0 : ℕ) : ℝ) * L + L * yesCount _ : ℝ) : AddCircle (1 : ℝ)))
        = rep (q.1 - ((a : ℝ) : AddCircle (1 : ℝ))) + ((0 : ℕ) : ℝ) * (L * p) - L * yesCount _
      simp [yesCount]
  | n + 1, a, s, q, b, h, ⟨hq, hrest⟩ => by
    obtain ⟨hcal, h2, h1, h3⟩ := reusedRun_spec hL0 hL hε0 hε a s h hq
    obtain ⟨i2, i1, i3⟩ := reusedFinal_spec hL0 hL hε0 hε n _ _ _ (Fin.tail b) hcal hrest
    have hc : L * cond (b 0) (1 : ℝ) 0 = cond (b 0) L 0 := by cases b 0 <;> simp
    refine ⟨i2.trans h2, ?_, ?_⟩
    · show (reusedFinal L ε n (a + 2 * L + cond (b 0) L 0) (reusedStep L ε a s q)
        (reusedPointer L ε a s q) (Fin.tail b)).1 = _
      rw [i1, h1, add_assoc, ← AddCircle.coe_add]
      congr 2
      push_cast
      ring
    · show rep ((reusedFinal L ε n (a + 2 * L + cond (b 0) L 0) (reusedStep L ε a s q)
        (reusedPointer L ε a s q) (Fin.tail b)).1 - _) = _
      have ea : (a + 2 * ((n + 1 : ℕ) : ℝ) * L + L * yesCount b : ℝ)
          = a + 2 * L + cond (b 0) L 0 + 2 * n * L + L * yesCount (Fin.tail b) := by
        rw [yesCount_succ, mul_add, hc]
        push_cast
        ring
      rw [ea, i3, h3, yesCount_succ, mul_add, hc]
      push_cast
      ring

/-- **The pointer holds the count.** After `n + 1` runs without a reset, read from the turn
`a + 2 (n + 1) L + L · #Yes` the first angle is in `(0, L]`. -/
theorem reusedFinal_mem (hL0 : 0 < L) (hL : L < 1 / 8) (hε0 : 0 < ε) (hε : ε < L)
    (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (n : ℕ) (a : ℝ) (s : ChainState) (q : KTorus)
    (b : Fin (n + 1) → Bool) (h : ChainHolds ![p, 1, 0] s)
    (hb : reusedHistory L ε (n + 1) a s q b) :
    rep ((reusedFinal L ε (n + 1) a s q b).1
        - ((a + 2 * ((n + 1 : ℕ) : ℝ) * L + L * yesCount b : ℝ) : AddCircle (1 : ℝ)))
      ∈ Ioc (0 : ℝ) L := by
  rw [(reusedFinal_spec hL0 hL hε0 hε (n + 1) a s q b h hb).2.2]
  have hθ := ((reusedHistory_iff hL0 hL hε0 hε (n + 1) a s q b h).1 hb).1
  exact resetAngles_final hL0 hε0 hp0 hp1 (n + 1) b _
    (resetAngles_subset hL0 hε0 hp0 hp1 n b hθ) hθ

end Reused

end CSD.RecordLayer
