/-
Copyright (c) 2026 Zayn Blore. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zayn Blore
-/
module

public import CsdLean4.RecordLayer.PointerControlledExchange
public import Mathlib.Analysis.SpecialFunctions.SmoothTransition

/-!
# RecordLayer/RepeatableBinaryMeasurement: detector, two exchanges, and a repeat outside a corridor

**TERM-SCOPE(Hamiltonian)** — this module uses the *restricted* sense of "Hamiltonian";
`specs/TERMS.md` records what is backed and what is not.

**Category:** 7-SigmaLayer (dynamical measurement). The author's programme of 2026-12-13
("Physical origin of quantum measurement"), Task 4. BACKLOG #445.

`PointerControlledExchange.lean` takes the control of the exchange as a hypothesis. This module
exhibits one, and runs the protocol with both branches updated.

* **The control.** `exchangeCtrl u w x` is
  `smoothTransition ((cos 2πu − cos 2πx) / (cos 2πu − cos 2πw))`. It is `C^∞` of period `1`;
  for `0 < u < w < 1/2` it is `0` on `(0, u)` and `1` on `(w, 1/2)`, with
  slope `0` on both. `exchangeCtrlNeg = 1 − exchangeCtrl` is the control of the other branch.
* **The protocol.** The detector of `HamiltonianBinaryMeasurement.lean` for the time `L`; then the
  exchange `S_y` switched by `exchangeCtrl`, for the time `π`; then the exchange `S_n` switched by
  `exchangeCtrlNeg`, for the time `π`. The controls use `u = 3L − ε/2`, `w = 3L + ε/2`.

## Main results

* `contDiff_exchangeCtrl`, `exchangeCtrl_periodic`, `exchangeCtrl_eq_zero`, `exchangeCtrl_eq_one`,
  `deriv_exchangeCtrl_of_lt`, `deriv_exchangeCtrl_of_gt` — the control.
* ★ `exists_deriv_eq_inv_of_step`, `exists_deriv_eq_of_corridor`,
  `exists_deriv_exchangeCtrl_eq` — the slope cost of the control.
* ★ `repeatProtocol_pointer` — the detector's record `θ₁` survives both exchanges.
* ★★ `expectation_repeatProtocol_yes`, `expectation_repeatProtocol_no` — for a ready pointer that
  the detector leaves in `(3L + ε, 4L]` the final carrier has `⟨P⟩ = ⟨S_y P S_y⟩` of the carrier on
  entry, and for one left in `(2L, 3L − ε]` it has `⟨P⟩ = ⟨S_n P S_n⟩` on entry.
* ★★★ `repeatableBinaryMeasurement` — the package, with the registers calibrated
  (`⟨S_y P S_y⟩ = 1`, `⟨S_n P S_n⟩ = 0` on entry): outside the corridor a fresh ready pointer
  through the same detector repeats the first outcome on all of its ready pairs; the ready pairs
  left in the corridor have volume at most `2ε / 32`, a fraction `2ε / L` of the ready pairs.

## Exact scope

* Three flows of three energies in sequence. It is not the flow of one energy.
* `S_y`, `S_n` are Hermitian involutions with `S P S` commuting with `P`, and the calibrations are
  hypotheses on the entering carrier. A carrier, projector and pair of exchanges meeting them
  together (a system with two registers) is in `RepeatableBinaryInstance.lean`.
* The repeat is a fresh pointer pair, uniform on the ready rectangle, on a second copy of the
  detector's arena. Nothing is said about the fresh outcome when the first pointer is in the
  corridor, so the statement is "agreement outside a set of volume `≤ 2ε/32`", and the limit
  `ε → 0` of that bound is `0`.
* The price of a narrow corridor is the control's slope. Any differentiable control that is `0`
  at `a` and `1` at `b` has slope exactly `1/(b − a)` at some point between
  (`exists_deriv_eq_inv_of_step`, the mean value theorem); `exchangeCtrl` here has slope `1/ε`
  at a point of `(3L − ε/2, 3L + ε/2)` (`exists_deriv_exchangeCtrl_eq`), and any control closed
  at `3L − ε` and open at `3L + ε` has slope `1/(2ε)` inside the corridor
  (`exists_deriv_eq_of_corridor`). These are statements about the control's slope only; what
  the slope does to the pointer `θ₂` and the carrier inside the corridor is not computed.
  Inside the corridor `ContinuousRepeatability.lean` forbids exact repetition for any
  continuous response.
* `0 < L < 1/8` here, where the detector alone needs `L < 1/4`: the control is monotone in `x`
  only on `(0, 1/2)`.

## References

`RecordLayer/PointerControlledExchange.lean`; `RecordLayer/HamiltonianBinaryMeasurement.lean`
(`rampF`, `binaryFlow`, `volume_binaryYes`); `RecordLayer/ContinuousRepeatability.lean`;
`specs/unified-record-spacetime-plan.md` (UA-24); `specs/BACKLOG.md` #445; `specs/future-work.md`.
-/

@[expose] public section

noncomputable section

open Projectivization MeasureTheory Set CSD.LF4
open scoped Manifold ContDiff LinearAlgebra.Projectivization Matrix.Norms.L2Operator Topology

namespace CSD.RecordLayer

/-! ### The control -/

/-- **The control of the exchange**: a smooth step from `0` to `1` between the angles `u` and
`w`, read through `cos 2πx` so that it has period `1`. -/
def exchangeCtrl (u w x : ℝ) : ℝ :=
  Real.smoothTransition ((Real.cos (2 * Real.pi * u) - Real.cos (2 * Real.pi * x))
    / (Real.cos (2 * Real.pi * u) - Real.cos (2 * Real.pi * w)))

/-- The control of the other branch: `1 − exchangeCtrl`. -/
def exchangeCtrlNeg (u w x : ℝ) : ℝ := 1 - exchangeCtrl u w x

theorem contDiff_exchangeCtrl (u w : ℝ) : ContDiff ℝ ∞ (exchangeCtrl u w) :=
  Real.smoothTransition.contDiff.comp
    ((contDiff_const.sub (Real.contDiff_cos.comp (contDiff_const.mul contDiff_id))).div_const _)

theorem contDiff_exchangeCtrlNeg (u w : ℝ) : ContDiff ℝ ∞ (exchangeCtrlNeg u w) :=
  contDiff_const.sub (contDiff_exchangeCtrl u w)

theorem exchangeCtrl_periodic (u w : ℝ) : Function.Periodic (exchangeCtrl u w) 1 := fun x => by
  unfold exchangeCtrl
  rw [show 2 * Real.pi * (x + 1) = 2 * Real.pi * x + 2 * Real.pi by ring, Real.cos_add_two_pi]

theorem exchangeCtrlNeg_periodic (u w : ℝ) : Function.Periodic (exchangeCtrlNeg u w) 1 :=
  fun x => by
    unfold exchangeCtrlNeg
    rw [exchangeCtrl_periodic u w x]

/-- `cos 2πx` is strictly decreasing in `x` on `[0, 1/2]`. -/
theorem cos_two_pi_lt {a b : ℝ} (ha : 0 ≤ a) (hab : a < b) (hb : b ≤ 1 / 2) :
    Real.cos (2 * Real.pi * b) < Real.cos (2 * Real.pi * a) := by
  have hπ := Real.pi_pos
  exact Real.cos_lt_cos_of_nonneg_of_le_pi (by positivity) (by nlinarith) (by nlinarith)

/-- The control is `0` up to `u`. -/
theorem exchangeCtrl_eq_zero {u w x : ℝ} (hw : u < w) (hw2 : w ≤ 1 / 2) (hx0 : 0 ≤ x)
    (hx : x ≤ u) : exchangeCtrl u w x = 0 := by
  have hden := cos_two_pi_lt (hx0.trans hx) hw hw2
  have hnum : Real.cos (2 * Real.pi * u) ≤ Real.cos (2 * Real.pi * x) := by
    rcases hx.eq_or_lt with h | h
    · rw [h]
    · exact (cos_two_pi_lt hx0 h (hw.le.trans hw2)).le
  exact Real.smoothTransition.zero_of_nonpos
    (div_nonpos_of_nonpos_of_nonneg (by linarith) (by linarith))

/-- The control is `1` from `w` to `1/2`. -/
theorem exchangeCtrl_eq_one {u w x : ℝ} (hu : 0 ≤ u) (hw : u < w) (hx : w ≤ x)
    (hx2 : x ≤ 1 / 2) : exchangeCtrl u w x = 1 := by
  have hden := cos_two_pi_lt hu hw (hx.trans hx2)
  have hnum : Real.cos (2 * Real.pi * x) ≤ Real.cos (2 * Real.pi * w) := by
    rcases hx.eq_or_lt with h | h
    · rw [h]
    · exact (cos_two_pi_lt (hu.trans hw.le) h hx2).le
  refine Real.smoothTransition.one_of_one_le ?_
  rw [le_div_iff₀ (by linarith)]
  linarith

/-- The control is flat below `u`. -/
theorem deriv_exchangeCtrl_of_lt {u w x : ℝ} (hw : u < w) (hw2 : w ≤ 1 / 2) (hx0 : 0 < x)
    (hx : x < u) : deriv (exchangeCtrl u w) x = 0 := by
  have hev : exchangeCtrl u w =ᶠ[𝓝 x] fun _ => (0 : ℝ) := by
    filter_upwards [isOpen_Ioo.mem_nhds (show x ∈ Ioo (0 : ℝ) u from ⟨hx0, hx⟩)] with z hz
    exact exchangeCtrl_eq_zero hw hw2 hz.1.le hz.2.le
  rw [hev.deriv_eq, deriv_const]

/-- The control is flat between `w` and `1/2`. -/
theorem deriv_exchangeCtrl_of_gt {u w x : ℝ} (hu : 0 ≤ u) (hw : u < w) (hx : w < x)
    (hx2 : x < 1 / 2) : deriv (exchangeCtrl u w) x = 0 := by
  have hev : exchangeCtrl u w =ᶠ[𝓝 x] fun _ => (1 : ℝ) := by
    filter_upwards [isOpen_Ioo.mem_nhds (show x ∈ Ioo w (1 / 2 : ℝ) from ⟨hx, hx2⟩)] with z hz
    exact exchangeCtrl_eq_one hu hw hz.1.le hz.2.le
  rw [hev.deriv_eq, deriv_const]

/-- The other branch's control has the opposite slope. -/
theorem deriv_exchangeCtrlNeg (u w x : ℝ) :
    deriv (exchangeCtrlNeg u w) x = -deriv (exchangeCtrl u w) x := by
  have hd : DifferentiableAt ℝ (exchangeCtrl u w) x :=
    ((contDiff_exchangeCtrl u w).differentiable (by simp)).differentiableAt
  show deriv (fun y => 1 - exchangeCtrl u w y) x = _
  rw [deriv_const_sub]

/-- ★ **The slope cost of a step.** A differentiable control that is `0` at `a` and `1` at `b`
has slope exactly `1/(b − a)` at some point strictly between. -/
theorem exists_deriv_eq_inv_of_step {g : ℝ → ℝ} (hg : Differentiable ℝ g) {a b : ℝ}
    (hab : a < b) (h0 : g a = 0) (h1 : g b = 1) : ∃ c ∈ Ioo a b, deriv g c = 1 / (b - a) := by
  obtain ⟨c, hc, hd⟩ := exists_deriv_eq_slope g hab hg.continuous.continuousOn
    hg.differentiableOn
  exact ⟨c, hc, by rw [hd, h1, h0, sub_zero]⟩

/-- ★ **The slope cost of a corridor.** Any differentiable control that is closed at `3L − ε`
and open at `3L + ε` has slope `1/(2ε)` at some point inside the corridor. -/
theorem exists_deriv_eq_of_corridor {g : ℝ → ℝ} (hg : Differentiable ℝ g) {L ε : ℝ}
    (hε0 : 0 < ε) (h0 : g (3 * L - ε) = 0) (h1 : g (3 * L + ε) = 1) :
    ∃ c ∈ Ioo (3 * L - ε) (3 * L + ε), deriv g c = 1 / (2 * ε) := by
  obtain ⟨c, hc, hd⟩ := exists_deriv_eq_inv_of_step hg (by linarith) h0 h1
  exact ⟨c, hc, by rw [hd]; congr 1; ring⟩

/-- ★ **The control of the protocol has slope `1/ε` somewhere in its rise.** -/
theorem exists_deriv_exchangeCtrl_eq {L ε : ℝ} (hL : L < 1 / 8) (hε0 : 0 < ε) (hε : ε < L) :
    ∃ c ∈ Ioo (3 * L - ε / 2) (3 * L + ε / 2),
      deriv (exchangeCtrl (3 * L - ε / 2) (3 * L + ε / 2)) c = 1 / ε := by
  have hu : (0 : ℝ) ≤ 3 * L - ε / 2 := by linarith
  have huw : 3 * L - ε / 2 < 3 * L + ε / 2 := by linarith
  have hw2 : 3 * L + ε / 2 ≤ 1 / 2 := by linarith
  obtain ⟨c, hc, hd⟩ := exists_deriv_eq_inv_of_step
    ((contDiff_exchangeCtrl (3 * L - ε / 2) (3 * L + ε / 2)).differentiable (by simp)) huw
    (exchangeCtrl_eq_zero huw hw2 hu le_rfl) (exchangeCtrl_eq_one hu huw le_rfl hw2)
  exact ⟨c, hc, by rw [hd]; congr 1; ring⟩

/-- A periodic function's lift at an angle is its value at the representative. -/
theorem lift_eq_rep {g : ℝ → ℝ} (hg : Function.Periodic g 1) (θ : AddCircle (1 : ℝ)) :
    hg.lift θ = g (rep θ) := by
  conv_lhs => rw [← coe_rep θ]
  exact hg.lift_coe _

/-! ### The protocol -/

section Protocol

variable {N : ℕ} {P Sy Sn : Matrix (Fin (N + 1)) (Fin (N + 1)) ℂ}

/-- **The protocol**: the detector for the time `L`, the exchange `S_y` switched by the control,
the exchange `S_n` switched by the other control. -/
def repeatProtocol (P Sy Sn : Matrix (Fin (N + 1)) (Fin (N + 1)) ℂ) (L ε : ℝ)
    (p : KSigma (N + 1)) : KSigma (N + 1) :=
  exchangeFlow Sn (exchangeCtrlNeg_periodic (3 * L - ε / 2) (3 * L + ε / 2))
    (contDiff_exchangeCtrlNeg _ _) Real.pi
    (exchangeFlow Sy (exchangeCtrl_periodic (3 * L - ε / 2) (3 * L + ε / 2))
      (contDiff_exchangeCtrl _ _) Real.pi
      (binaryFlow P rampF_periodic contDiff_rampF L p))

/-- ★ **The detector's record survives both exchanges.** -/
theorem repeatProtocol_pointer (hSy : Sy.IsHermitian) (hSn : Sn.IsHermitian) (L ε : ℝ)
    (x : CPN (N + 1)) (q : KTorus) :
    (repeatProtocol P Sy Sn L ε (x, q)).2.1
      = (binaryFlow P rampF_periodic contDiff_rampF L (x, q)).2.1 := by
  unfold repeatProtocol
  rw [exchangeFlow_pointer hSn, exchangeFlow_pointer hSy]

/-- **The `Yes` branch, any observable.** For a pointer that the detector leaves in
`(3L + ε, 4L]`, the final carrier has `⟨M⟩ = ⟨S_y M S_y⟩` of the carrier on entry, for every
Hermitian `M` with `S_y M S_y` commuting with `P`. -/
theorem expectation_repeatProtocol_yes_of_commute {M : Matrix (Fin (N + 1)) (Fin (N + 1)) ℂ}
    (hP : P.IsHermitian) (hM : M.IsHermitian) (hSy : Sy.IsHermitian)
    (hSyy : Sy * Sy = 1) (hSn : Sn.IsHermitian)
    (hcomm : Sy * M * Sy * P = P * (Sy * M * Sy)) {L ε : ℝ} (hL : L < 1 / 8)
    (hε0 : 0 < ε) (hε : ε < L) (x : CPN (N + 1)) (q : KTorus)
    (hq : rep (binaryFlow P rampF_periodic contDiff_rampF L (x, q)).2.1
      ∈ Ioc (3 * L + ε) (4 * L)) :
    expectation M (repeatProtocol P Sy Sn L ε (x, q)).1 = expectation (Sy * M * Sy) x := by
  set y := binaryFlow P rampF_periodic contDiff_rampF L (x, q) with hy
  have hu : (0 : ℝ) ≤ 3 * L - ε / 2 := by linarith
  have huw : 3 * L - ε / 2 < 3 * L + ε / 2 := by linarith
  have h1 : (exchangeCtrl_periodic (3 * L - ε / 2) (3 * L + ε / 2)).lift y.2.1 = 1 := by
    rw [lift_eq_rep]
    exact exchangeCtrl_eq_one hu huw (by linarith [hq.1]) (by linarith [hq.2])
  have hd : (exchangeCtrl_periodic (3 * L - ε / 2) (3 * L + ε / 2)).deriv_periodic.lift y.2.1
      = 0 := by
    rw [lift_eq_rep]
    exact deriv_exchangeCtrl_of_gt hu huw (by linarith [hq.1]) (by linarith [hq.2])
  have h0' : (exchangeCtrlNeg_periodic (3 * L - ε / 2) (3 * L + ε / 2)).lift y.2.1 = 0 := by
    rw [lift_eq_rep, exchangeCtrlNeg, ← lift_eq_rep (exchangeCtrl_periodic _ _), h1, sub_self]
  have hd' : (exchangeCtrlNeg_periodic (3 * L - ε / 2) (3 * L + ε / 2)).deriv_periodic.lift y.2.1
      = 0 := by
    rw [lift_eq_rep, deriv_exchangeCtrlNeg,
      ← lift_eq_rep (exchangeCtrl_periodic _ _).deriv_periodic, hd, neg_zero]
  have hyy : y = (y.1, y.2) := rfl
  have hstage2 : exchangeFlow Sy (exchangeCtrl_periodic (3 * L - ε / 2) (3 * L + ε / 2))
      (contDiff_exchangeCtrl _ _) Real.pi y = (exchangeU hSy hSyy • y.1, y.2) := by
    rw [hyy]
    exact exchangeFlow_of_open hSy hSyy _ _ _ h1 hd
  unfold repeatProtocol
  rw [← hy, hstage2, exchangeFlow_of_closed hSn _ _ _ _ h0' hd', expectation_exchange hSy hSyy,
    hy, binaryFlow_apply hP rampF_periodic contDiff_rampF L x q]
  exact expectation_binaryOrbit_of_commute (isHermitian_exchange_conj hSy hM) hcomm hP
    rampF_periodic q.2 x L

/-- ★★ **The `Yes` branch.** For a pointer that the detector leaves in `(3L + ε, 4L]`, the final
carrier has `⟨P⟩ = ⟨S_y P S_y⟩` of the carrier on entry. -/
theorem expectation_repeatProtocol_yes (hP : P.IsHermitian) (hSy : Sy.IsHermitian)
    (hSyy : Sy * Sy = 1) (hSn : Sn.IsHermitian)
    (hcomm : Sy * P * Sy * P = P * (Sy * P * Sy)) {L ε : ℝ} (hL : L < 1 / 8)
    (hε0 : 0 < ε) (hε : ε < L) (x : CPN (N + 1)) (q : KTorus)
    (hq : rep (binaryFlow P rampF_periodic contDiff_rampF L (x, q)).2.1
      ∈ Ioc (3 * L + ε) (4 * L)) :
    expectation P (repeatProtocol P Sy Sn L ε (x, q)).1 = expectation (Sy * P * Sy) x :=
  expectation_repeatProtocol_yes_of_commute hP hP hSy hSyy hSn hcomm hL hε0 hε x q hq

/-- **The `No` branch, any observable.** For a pointer that the detector leaves in
`(2L, 3L − ε]`, the final carrier has `⟨M⟩ = ⟨S_n M S_n⟩` of the carrier on entry, for every
Hermitian `M` with `S_n M S_n` commuting with `P`. -/
theorem expectation_repeatProtocol_no_of_commute {M : Matrix (Fin (N + 1)) (Fin (N + 1)) ℂ}
    (hP : P.IsHermitian) (hM : M.IsHermitian) (hSy : Sy.IsHermitian)
    (hSn : Sn.IsHermitian) (hSnn : Sn * Sn = 1)
    (hcomm : Sn * M * Sn * P = P * (Sn * M * Sn)) {L ε : ℝ} (hL : L < 1 / 8)
    (hε0 : 0 < ε) (hε : ε < L) (x : CPN (N + 1)) (q : KTorus)
    (hq : rep (binaryFlow P rampF_periodic contDiff_rampF L (x, q)).2.1
      ∈ Ioc (2 * L) (3 * L - ε)) :
    expectation M (repeatProtocol P Sy Sn L ε (x, q)).1 = expectation (Sn * M * Sn) x := by
  set y := binaryFlow P rampF_periodic contDiff_rampF L (x, q) with hy
  have huw : 3 * L - ε / 2 < 3 * L + ε / 2 := by linarith
  have hw2 : 3 * L + ε / 2 ≤ 1 / 2 := by linarith
  have h0 : (exchangeCtrl_periodic (3 * L - ε / 2) (3 * L + ε / 2)).lift y.2.1 = 0 := by
    rw [lift_eq_rep]
    exact exchangeCtrl_eq_zero huw hw2 (by linarith [hq.1]) (by linarith [hq.2])
  have hd : (exchangeCtrl_periodic (3 * L - ε / 2) (3 * L + ε / 2)).deriv_periodic.lift y.2.1
      = 0 := by
    rw [lift_eq_rep]
    exact deriv_exchangeCtrl_of_lt huw hw2 (by linarith [hq.1]) (by linarith [hq.2])
  have h1' : (exchangeCtrlNeg_periodic (3 * L - ε / 2) (3 * L + ε / 2)).lift y.2.1 = 1 := by
    rw [lift_eq_rep, exchangeCtrlNeg, ← lift_eq_rep (exchangeCtrl_periodic _ _), h0, sub_zero]
  have hd' : (exchangeCtrlNeg_periodic (3 * L - ε / 2) (3 * L + ε / 2)).deriv_periodic.lift y.2.1
      = 0 := by
    rw [lift_eq_rep, deriv_exchangeCtrlNeg,
      ← lift_eq_rep (exchangeCtrl_periodic _ _).deriv_periodic, hd, neg_zero]
  have hyy : y = (y.1, y.2) := rfl
  have hstage2 : exchangeFlow Sy (exchangeCtrl_periodic (3 * L - ε / 2) (3 * L + ε / 2))
      (contDiff_exchangeCtrl _ _) Real.pi y = y := by
    rw [hyy]
    exact exchangeFlow_of_closed hSy _ _ _ _ h0 hd
  unfold repeatProtocol
  rw [← hy, hstage2, hyy, exchangeFlow_of_open hSn hSnn _ _ _ h1' hd',
    expectation_exchange hSn hSnn, hy, binaryFlow_apply hP rampF_periodic contDiff_rampF L x q]
  exact expectation_binaryOrbit_of_commute (isHermitian_exchange_conj hSn hM) hcomm hP
    rampF_periodic q.2 x L

/-- ★★ **The `No` branch.** For a pointer that the detector leaves in `(2L, 3L − ε]`, the final
carrier has `⟨P⟩ = ⟨S_n P S_n⟩` of the carrier on entry. -/
theorem expectation_repeatProtocol_no (hP : P.IsHermitian) (hSy : Sy.IsHermitian)
    (hSn : Sn.IsHermitian) (hSnn : Sn * Sn = 1)
    (hcomm : Sn * P * Sn * P = P * (Sn * P * Sn)) {L ε : ℝ} (hL : L < 1 / 8)
    (hε0 : 0 < ε) (hε : ε < L) (x : CPN (N + 1)) (q : KTorus)
    (hq : rep (binaryFlow P rampF_periodic contDiff_rampF L (x, q)).2.1
      ∈ Ioc (2 * L) (3 * L - ε)) :
    expectation P (repeatProtocol P Sy Sn L ε (x, q)).1 = expectation (Sn * P * Sn) x :=
  expectation_repeatProtocol_no_of_commute hP hP hSy hSn hSnn hcomm hL hε0 hε x q hq

/-- ★★★ **A binary measurement that repeats outside a corridor, the package.** `P` a Hermitian
projector; `S_y`, `S_n` Hermitian involutions with `S P S` commuting with `P`; a carrier `x` on
which the registers are calibrated, `⟨S_y P S_y⟩ = 1` and `⟨S_n P S_n⟩ = 0`; `0 < ε < L < 1/8`.
Run the detector, then the two exchanges. Then:

* the first `Yes` fraction is `⟨P⟩(x)`, as for the detector alone;
* the detector's record survives the exchanges;
* for a ready pointer left in `(3L + ε, 4L]`, a fresh ready pointer through the same detector on
  the final carrier ends in `Yes` on all of its ready pairs;
* for a ready pointer left in `(2L, 3L − ε]`, a fresh one ends in `Yes` on none;
* the ready pairs left in the corridor `(3L − ε, 3L + ε]` have volume at most `2ε / 32`.

The calibrations of the detector (UA-24) and of the registers are assumed. -/
theorem repeatableBinaryMeasurement (hP : P.IsHermitian) (hPP : P * P = P)
    (hSy : Sy.IsHermitian) (hSyy : Sy * Sy = 1) (hSn : Sn.IsHermitian) (hSnn : Sn * Sn = 1)
    (hcy : Sy * P * Sy * P = P * (Sy * P * Sy)) (hcn : Sn * P * Sn * P = P * (Sn * P * Sn))
    {L ε : ℝ} (hL0 : 0 < L) (hL : L < 1 / 8) (hε0 : 0 < ε) (hε : ε < L) (x : CPN (N + 1))
    (hcaly : expectation (Sy * P * Sy) x = 1) (hcaln : expectation (Sn * P * Sn) x = 0) :
    volume {q : KTorus | q ∈ binaryReady L
        ∧ rep (binaryFlow P rampF_periodic contDiff_rampF L (x, q)).2.1 ∈ Ioc (3 * L) (4 * L)}
      = ENNReal.ofReal (expectation P x) * volume (binaryReady L)
    ∧ (∀ q : KTorus, (repeatProtocol P Sy Sn L ε (x, q)).2.1
        = (binaryFlow P rampF_periodic contDiff_rampF L (x, q)).2.1)
    ∧ (∀ q : KTorus, rep (binaryFlow P rampF_periodic contDiff_rampF L (x, q)).2.1
          ∈ Ioc (3 * L + ε) (4 * L) →
        volume {q' : KTorus | q' ∈ binaryReady L
            ∧ rep (binaryFlow P rampF_periodic contDiff_rampF L
              ((repeatProtocol P Sy Sn L ε (x, q)).1, q')).2.1 ∈ Ioc (3 * L) (4 * L)}
          = volume (binaryReady L))
    ∧ (∀ q : KTorus, rep (binaryFlow P rampF_periodic contDiff_rampF L (x, q)).2.1
          ∈ Ioc (2 * L) (3 * L - ε) →
        volume {q' : KTorus | q' ∈ binaryReady L
            ∧ rep (binaryFlow P rampF_periodic contDiff_rampF L
              ((repeatProtocol P Sy Sn L ε (x, q)).1, q')).2.1 ∈ Ioc (3 * L) (4 * L)}
          = 0)
    ∧ volume {q : KTorus | q ∈ binaryReady L
        ∧ rep (binaryFlow P rampF_periodic contDiff_rampF L (x, q)).2.1
          ∈ Ioc (3 * L - ε) (3 * L + ε)}
      ≤ ENNReal.ofReal (2 * ε) * ENNReal.ofReal (1 / 32) := by
  have hL4 : L < 1 / 4 := by linarith
  have hramp : ∀ φ : AddCircle (1 : ℝ), rep φ ∈ Ioc (0 : ℝ) (1 / 32)
      → rampF_periodic.deriv_periodic.lift φ = 1 := fun _ hφ => rampF_deriv_lift hφ
  refine ⟨volume_binaryYes hP hPP rampF_periodic contDiff_rampF hramp hL0 hL4 x,
    fun q => repeatProtocol_pointer hSy hSn L ε x q, fun q hq => ?_, fun q hq => ?_,
    volume_binaryCorridor_le hP hPP rampF_periodic contDiff_rampF hramp hL0 hL4 x ε⟩
  · rw [volume_binaryYes hP hPP rampF_periodic contDiff_rampF hramp hL0 hL4,
      expectation_repeatProtocol_yes hP hSy hSyy hSn hcy hL hε0 hε x q hq, hcaly,
      ENNReal.ofReal_one, one_mul]
  · rw [volume_binaryYes hP hPP rampF_periodic contDiff_rampF hramp hL0 hL4,
      expectation_repeatProtocol_no hP hSy hSn hSnn hcn hL hε0 hε x q hq, hcaln,
      ENNReal.ofReal_zero, zero_mul]

end Protocol

end CSD.RecordLayer

end
