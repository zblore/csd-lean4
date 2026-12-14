/-
Copyright (c) 2026 Zayn Blore. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zayn Blore
-/
module

public import CsdLean4.RecordLayer.TwoPointerRepeat
public import CsdLean4.LF4.ClockedStage

/-!
# RecordLayer/ClockedDetector: a detector that a clock torus switches on and off

**TERM-SCOPE(Hamiltonian)** — this module uses the *restricted* sense of "Hamiltonian";
`specs/TERMS.md` records what is backed and what is not.

**Category:** 7-SigmaLayer (dynamical measurement). The author's programme of 2026-12-13
("Physical origin of quantum measurement"), Task 4, the protocol as one energy. BACKLOG #445.

Until now the detector's flow was run "for the duration `L`" and stopped from outside. Here the
stop is inside the arena. On `(ℂℙᴺ × T²) × T²`, carrier, pointer and a clock torus `(τ₁, τ₂)`,
take the one energy, which does not depend on time,

  `f(τ₂) + w_L(τ₁) · (2 + ⟨P⟩(x)) f(θ₂)`,

with `f` the corpus's ramp and `w_L` a smooth window of the clock's angle whose integral over
one lap is `L`. `LF4/ClockedStage.lean` solves its flow. From a ready pointer and a clock whose
second angle is near `0`:

* the clock's angle `τ₁` advances at rate `1`;
* the carrier and pointer are at the detector's flow run for the exposure `∫₀ᵗ w_L`;
* after one lap the exposure is exactly `L`, and the clock is back exactly where it started
  (`clockedDetectorFlow_lap`);
* started at `τ₁ = 1/4`, the detector has not acted up to `t = 1/12`
  (`clockedDetectorFlow_idle`), and from `t = 11/12` to `t = 13/12` the carrier and pointer are
  at rest at the finished measurement (`clockedDetectorFlow_done`).

So every earlier statement about the detector run for the duration `L` is a statement about
this one energy at the end of a lap (`clockedDetector_yes_iff`).

## Main results

* `lapShape`, `lapMass`, `lapWindow` — the window; `integral_lapWindow`, `lapWindow_le`,
  `lapWindow_eq_zero`.
* `detectorEnergy_bounds`, `clock_slope` — the budget is met.
* `clockedDetectorFlow`, ★★★ `clockedDetectorFlow_apply` — the flow in closed form.
* ★★★ `clockedDetectorFlow_lap` — one lap is the measurement of duration `L`, and the clock
  returns.
* ★★ `clockedDetectorFlow_idle`, `clockedDetectorFlow_done` — off before, off after.
* ★★ `clockedDetector_yes_iff` — the record after one lap.
* `measurePreserving_clockedDetectorFlow`.

## Exact scope

* **One stage, the detector.** The exchanges and the second detector are not put on the clock.
  The protocol of `TwoPointerRepeat.lean` is still four flows switched from outside.
* **The budget.** The hypothesis is `|b₀| + 3L/2 < 1/16`, so `L < 1/24`. The window acts back on
  the clock's second angle by `−(2 + ⟨P⟩) f(θ₂) w_L(τ₁)`; the clock keeps rate `1` only while
  that angle stays on the stretch `|τ₂| < 1/16` where the ramp is the identity. The detector's
  energy is at most `3/32` on ready pointers and the window's height is at most `16 L`.
* **Why the exchange is not here.** An exchange runs for the time `π` with an energy `−2⟨Q⟩`
  that ranges over an interval of length of order `1` as the carrier varies. Its exposure times
  its energy is above `1`, the area of the clock torus, for most carriers. The closed form of
  `ClockedStage.lean` then does not apply: the clock's second angle leaves the stretch, the
  clock's rate changes with the carrier, and the exchange is not run for exactly `π`. Nothing
  is proved about that case, in either direction. `RecordLayer/ClockedExchange.lean` runs the
  exchange on a clock over many laps instead, each lap inside the budget.
* The window opens twice in a lap (near `τ₁ = 0` and `τ₁ = 1/2`) and is shut for
  `τ₁` within `1/12` of `1/4` (and, by the same proof, of `3/4`, which is not stated).
* The clock's start is given by real lifts of its angles. The starts that meet the budget have
  positive volume; that volume is not computed.
* The detector's calibration (UA-24) is assumed, as before. The weight is not derived.

## References

`LF4/ClockedStage.lean` (`clockEnergy`, `hamiltonianFlow_clockEnergy`);
`RecordLayer/HamiltonianBinaryMeasurement.lean` (`binaryFlow`, `binaryFlow_mem_yes_iff`,
`rampF`, `rampBump`); `RecordLayer/TwoPointerRepeat.lean`
(`measurePreserving_echo_hamiltonianFlow`); `LF4/EchoLiouville.lean` (`echoVolume`);
`specs/unified-record-spacetime-plan.md` (UA-24); `specs/BACKLOG.md` #445;
`specs/future-work.md`.
-/

@[expose] public section

noncomputable section

open Projectivization MeasureTheory Set Filter CSD.LF4 DifferentialForm
open scoped Manifold ContDiff LinearAlgebra.Projectivization Matrix.Norms.L2Operator Topology
open scoped Matrix ENNReal

namespace CSD.RecordLayer

/-! ### The window -/

/-- The window's shape: `1` near `τ₁ = 0` and `1/2`, `0` near `1/4` and `3/4`. -/
def lapShape (x : ℝ) : ℝ := rampBump (Real.sin (2 * Real.pi * x))

theorem contDiff_lapShape : ContDiff ℝ ∞ lapShape :=
  rampBump.contDiff.comp (Real.contDiff_sin.comp (contDiff_const.mul contDiff_id))

theorem lapShape_periodic : Function.Periodic lapShape 1 := fun x => by
  unfold lapShape
  rw [show 2 * Real.pi * (x + 1) = 2 * Real.pi * x + 2 * Real.pi by ring, Real.sin_add_two_pi]

theorem lapShape_nonneg (x : ℝ) : 0 ≤ lapShape x := rampBump.nonneg

theorem lapShape_le_one (x : ℝ) : lapShape x ≤ 1 := rampBump.le_one

/-- The shape is `1` for `|x| ≤ 1/16`. -/
theorem lapShape_eq_one {x : ℝ} (hx : |x| ≤ 1 / 16) : lapShape x = 1 := by
  have hπ := Real.pi_pos
  have hπ4 := Real.pi_le_four
  have hy : |2 * Real.pi * x| ≤ 1 / 2 := by
    rw [abs_mul, abs_of_pos (by positivity : (0 : ℝ) < 2 * Real.pi)]
    nlinarith [abs_nonneg x]
  exact rampBump.one_of_mem_closedBall (by
    rw [Metric.mem_closedBall, Real.dist_eq, sub_zero]
    exact Real.abs_sin_le_abs.trans hy)

/-- The shape is `0` for `|x − 1/4| ≤ 1/12`. -/
theorem lapShape_eq_zero {x : ℝ} (hx : |x - 1 / 4| ≤ 1 / 12) : lapShape x = 0 := by
  have hπ := Real.pi_pos
  have hπ4 := Real.pi_le_four
  have hsin : Real.sin (2 * Real.pi * x) = Real.cos (2 * Real.pi * (x - 1 / 4)) := by
    rw [← Real.sin_add_pi_div_two]
    congr 1
    ring
  have hyb : |2 * Real.pi * (x - 1 / 4)| ≤ 2 / 3 := by
    rw [abs_mul, abs_of_pos (by positivity : (0 : ℝ) < 2 * Real.pi)]
    have := mul_le_mul hπ4 hx (abs_nonneg _) (by norm_num : (0 : ℝ) ≤ 4)
    linarith
  have hcos : (3 / 4 : ℝ) ≤ Real.cos (2 * Real.pi * (x - 1 / 4)) := by
    have h := Real.one_sub_sq_div_two_le_cos (x := 2 * Real.pi * (x - 1 / 4))
    have hb := abs_le.mp hyb
    nlinarith [hb.1, hb.2]
  exact rampBump.zero_of_le_dist (by
    rw [Real.dist_eq, sub_zero, hsin, abs_of_nonneg (by linarith)]
    exact hcos)

/-- The shape's integral over a lap. -/
def lapMass : ℝ := ∫ x in (0 : ℝ)..1, lapShape x

theorem lapMass_ge : 1 / 16 ≤ lapMass := by
  have hc := contDiff_lapShape.continuous
  have h1 : (∫ x in (0 : ℝ)..(1 / 16), lapShape x) = 1 / 16 := by
    have he : ∀ x ∈ Set.uIcc (0 : ℝ) (1 / 16), lapShape x = (fun _ : ℝ => (1 : ℝ)) x := by
      intro x hx
      rw [Set.uIcc_of_le (by norm_num : (0 : ℝ) ≤ 1 / 16)] at hx
      exact lapShape_eq_one (by rw [abs_of_nonneg hx.1]; exact hx.2)
    rw [intervalIntegral.integral_congr (μ := volume) he, intervalIntegral.integral_const]
    norm_num
  have h2 : 0 ≤ ∫ x in (1 / 16 : ℝ)..1, lapShape x :=
    intervalIntegral.integral_nonneg (by norm_num) fun x _ => lapShape_nonneg x
  have h3 := intervalIntegral.integral_add_adjacent_intervals
    (hc.intervalIntegrable (μ := volume) 0 (1 / 16)) (hc.intervalIntegrable (1 / 16) 1)
  unfold lapMass
  linarith

theorem lapMass_pos : 0 < lapMass := by linarith [lapMass_ge]

/-- **The window**: the shape scaled so that its integral over one lap is `L`. -/
def lapWindow (L x : ℝ) : ℝ := L / lapMass * lapShape x

theorem contDiff_lapWindow (L : ℝ) : ContDiff ℝ ∞ (lapWindow L) :=
  contDiff_const.mul contDiff_lapShape

theorem lapWindow_periodic (L : ℝ) : Function.Periodic (lapWindow L) 1 := fun x => by
  unfold lapWindow
  rw [lapShape_periodic x]

theorem lapWindow_nonneg {L : ℝ} (hL : 0 ≤ L) (x : ℝ) : 0 ≤ lapWindow L x :=
  mul_nonneg (div_nonneg hL lapMass_pos.le) (lapShape_nonneg x)

/-- The window's height is at most `16 L`. -/
theorem lapWindow_le {L : ℝ} (hL : 0 ≤ L) (x : ℝ) : lapWindow L x ≤ 16 * L := by
  have h1 : L / lapMass ≤ 16 * L := by
    rw [div_le_iff₀ lapMass_pos]
    nlinarith [lapMass_ge]
  have h2 : lapWindow L x ≤ L / lapMass * 1 :=
    mul_le_mul_of_nonneg_left (lapShape_le_one x) (div_nonneg hL lapMass_pos.le)
  linarith

/-- The window is shut for `|x − 1/4| ≤ 1/12`. -/
theorem lapWindow_eq_zero (L : ℝ) {x : ℝ} (hx : |x - 1 / 4| ≤ 1 / 12) : lapWindow L x = 0 := by
  rw [lapWindow, lapShape_eq_zero hx, mul_zero]

/-- **The exposure over one lap is `L`**, from any starting angle. -/
theorem integral_lapWindow (L a : ℝ) : (∫ u in (0 : ℝ)..1, lapWindow L (a + u)) = L := by
  rw [intervalIntegral.integral_comp_add_left (fun x => lapWindow L x) a]
  have hp := (lapWindow_periodic L).intervalIntegral_add_eq (a + 0) 0
  rw [add_zero, zero_add] at hp
  rw [add_zero, hp]
  unfold lapWindow
  rw [intervalIntegral.integral_const_mul]
  exact div_mul_cancel₀ L lapMass_pos.ne'

/-- Started at `1/4`, the exposure is `0` up to `t = 1/12`. -/
theorem exposure_idle (L : ℝ) {t : ℝ} (ht : t ∈ Icc (0 : ℝ) (1 / 12)) :
    (∫ u in (0 : ℝ)..t, lapWindow L (1 / 4 + u)) = 0 := by
  rw [intervalIntegral.integral_congr (μ := volume) (g := fun _ => (0 : ℝ))]
  · simp
  · intro u hu
    have hu' := Set.uIcc_subset_Icc (by constructor <;> norm_num) ht hu
    exact lapWindow_eq_zero L (by
      rw [add_sub_cancel_left, abs_of_nonneg hu'.1]
      exact hu'.2)

/-- Started at `1/4`, the exposure is `L` from `t = 11/12` to `t = 13/12`. -/
theorem exposure_done (L : ℝ) {t : ℝ} (ht : t ∈ Icc (11 / 12 : ℝ) (13 / 12)) :
    (∫ u in (0 : ℝ)..t, lapWindow L (1 / 4 + u)) = L := by
  have hc : Continuous fun u : ℝ => lapWindow L (1 / 4 + u) :=
    (contDiff_lapWindow L).continuous.comp (continuous_const.add continuous_id)
  have hz : (∫ u in (1 : ℝ)..t, lapWindow L (1 / 4 + u)) = 0 := by
    rw [intervalIntegral.integral_congr (μ := volume) (g := fun _ => (0 : ℝ))]
    · simp
    · intro u hu
      have hu' := Set.uIcc_subset_Icc (by constructor <;> norm_num) ht hu
      have hper : lapWindow L (1 / 4 + u) = lapWindow L (1 / 4 + u - 1) := by
        rw [← lapWindow_periodic L (1 / 4 + u - 1), sub_add_cancel]
      show lapWindow L (1 / 4 + u) = 0
      rw [hper]
      exact lapWindow_eq_zero L (abs_le.mpr ⟨by linarith [hu'.1], by linarith [hu'.2]⟩)
  rw [← intervalIntegral.integral_add_adjacent_intervals (hc.intervalIntegrable 0 1)
    (hc.intervalIntegrable 1 t), hz, add_zero, integral_lapWindow]

/-! ### The detector on the clock -/

section Detector

variable {N : ℕ} {P : Matrix (Fin (N + 1)) (Fin (N + 1)) ℂ}

/-- On a ready pointer the detector's energy `(2 + ⟨P⟩) f(θ₂)` is between `0` and `3/32`. -/
theorem detectorEnergy_bounds (hP : P.IsHermitian) (hPP : P * P = P) (x : CPN (N + 1))
    {θ : KTorus} (hθ : rep θ.2 ∈ Ioc (0 : ℝ) (1 / 32)) :
    0 ≤ coupledEnergy 0 (binaryB P) rampF_periodic (x, θ)
      ∧ coupledEnergy 0 (binaryB P) rampF_periodic (x, θ) ≤ 3 / 32 := by
  have hlift : rampF_periodic.lift θ.2 = rep θ.2 := by
    have h : rampF_periodic.lift θ.2
        = rampF_periodic.lift ((rep θ.2 : ℝ) : AddCircle (1 : ℝ)) := by rw [coe_rep]
    rw [h, Function.Periodic.lift_coe]
    exact rampF_eq_self (by rw [abs_of_pos hθ.1]; linarith [hθ.2])
  have h0 := expectation_nonneg_of_idempotent hP hPP x
  have h1 := expectation_le_one_of_idempotent hP hPP x
  rw [coupledEnergy_binaryB, hlift]
  refine ⟨mul_nonneg (by linarith) hθ.1.le, ?_⟩
  have := mul_le_mul (show 2 + expectation P x ≤ 3 by linarith) hθ.2 hθ.1.le
    (by norm_num : (0 : ℝ) ≤ 3)
  linarith

/-- **The budget is met.** With a ready pointer and `|b₀| + 3L/2 < 1/16`, the clock's second
angle stays where the ramp has slope `1`. -/
theorem clock_slope (hP : P.IsHermitian) (hPP : P * P = P) (x : CPN (N + 1)) {θ : KTorus}
    (hθ : rep θ.2 ∈ Ioc (0 : ℝ) (1 / 32)) {L : ℝ} (hL : 0 ≤ L) {b₀ : ℝ}
    (hb : |b₀| + 3 * L / 2 < 1 / 16) (a₀ r : ℝ) :
    rampF_periodic.deriv_periodic.lift
      ((b₀ - coupledEnergy 0 (binaryB P) rampF_periodic (x, θ)
        * (lapWindow L (a₀ + r) - lapWindow L a₀) : ℝ) : AddCircle (1 : ℝ)) = 1 := by
  obtain ⟨hG0, hG1⟩ := detectorEnergy_bounds hP hPP x hθ
  rw [Function.Periodic.lift_coe]
  apply deriv_rampF
  have hw1 := lapWindow_nonneg hL (a₀ + r)
  have hw2 := lapWindow_le hL (a₀ + r)
  have hw3 := lapWindow_nonneg hL a₀
  have hw4 := lapWindow_le hL a₀
  have hd : |lapWindow L (a₀ + r) - lapWindow L a₀| ≤ 16 * L :=
    abs_le.mpr ⟨by linarith, by linarith⟩
  have hprod : |coupledEnergy 0 (binaryB P) rampF_periodic (x, θ)
      * (lapWindow L (a₀ + r) - lapWindow L a₀)| ≤ 3 / 32 * (16 * L) := by
    rw [abs_mul, abs_of_nonneg hG0]
    exact mul_le_mul hG1 hd (abs_nonneg _) (by norm_num)
  have htri := abs_sub b₀ (coupledEnergy 0 (binaryB P) rampF_periodic (x, θ)
    * (lapWindow L (a₀ + r) - lapWindow L a₀))
  linarith

/-- **The detector on the clock**: the flow, on carrier, pointer and clock, of the one energy
`f(τ₂) + w_L(τ₁) (2 + ⟨P⟩(x)) f(θ₂)`. -/
def clockedDetectorFlow (P : Matrix (Fin (N + 1)) (Fin (N + 1)) ℂ) (L t : ℝ) :
    EchoSigma N → EchoSigma N :=
  (stepForm_isSymplectic (arenaForm_isSymplectic N)).hamiltonianFlow
    (contMDiff_clockEnergy
      (contMDiff_coupledEnergy 0 (binaryB P) rampF_periodic contDiff_rampF)
      (lapWindow_periodic L) (contDiff_lapWindow L) rampF_periodic contDiff_rampF) t

/-- ★★★ **The flow of the detector on the clock, in closed form.** From a ready pointer and a
clock with `|b₀| + 3L/2 < 1/16`: the carrier and pointer are at the detector's flow run for the
exposure `∫₀ᵗ w_L(a₀ + u) du`, the clock's angle is `a₀ + t`, and its second angle is
`b₀ − (2 + ⟨P⟩) f(θ₂) (w_L(a₀ + t) − w_L(a₀))`. -/
theorem clockedDetectorFlow_apply (hP : P.IsHermitian) (hPP : P * P = P) (x : CPN (N + 1))
    {θ : KTorus} (hθ : rep θ.2 ∈ Ioc (0 : ℝ) (1 / 32)) {L : ℝ} (hL : 0 ≤ L) {b₀ : ℝ}
    (hb : |b₀| + 3 * L / 2 < 1 / 16) (a₀ t : ℝ) :
    clockedDetectorFlow P L t ((x, θ), ((a₀ : AddCircle (1 : ℝ)), (b₀ : AddCircle (1 : ℝ))))
      = (binaryFlow P rampF_periodic contDiff_rampF (∫ u in (0 : ℝ)..t, lapWindow L (a₀ + u))
          (x, θ),
        (((a₀ + t : ℝ) : AddCircle (1 : ℝ)),
          ((b₀ - coupledEnergy 0 (binaryB P) rampF_periodic (x, θ)
            * (lapWindow L (a₀ + t) - lapWindow L a₀) : ℝ) : AddCircle (1 : ℝ)))) := by
  have h := hamiltonianFlow_clockEnergy (arenaForm_isSymplectic N)
    (contMDiff_coupledEnergy 0 (binaryB P) rampF_periodic contDiff_rampF)
    (lapWindow_periodic L) (contDiff_lapWindow L) rampF_periodic contDiff_rampF one_ne_zero
    (x, θ) a₀ b₀
    (fun r => by simpa only [one_mul, div_one] using clock_slope hP hPP x hθ hL hb a₀ r) t
  simp only [one_mul, div_one] at h
  exact h

/-- ★★★ **One lap is the measurement of duration `L`, and the clock returns.** The time-`1` map
of the one energy takes carrier and pointer to the detector's flow at `L` and leaves the clock
exactly where it started. -/
theorem clockedDetectorFlow_lap (hP : P.IsHermitian) (hPP : P * P = P) (x : CPN (N + 1))
    {θ : KTorus} (hθ : rep θ.2 ∈ Ioc (0 : ℝ) (1 / 32)) {L : ℝ} (hL : 0 ≤ L) {b₀ : ℝ}
    (hb : |b₀| + 3 * L / 2 < 1 / 16) (a₀ : ℝ) :
    clockedDetectorFlow P L 1 ((x, θ), ((a₀ : AddCircle (1 : ℝ)), (b₀ : AddCircle (1 : ℝ))))
      = (binaryFlow P rampF_periodic contDiff_rampF L (x, θ),
        ((a₀ : AddCircle (1 : ℝ)), (b₀ : AddCircle (1 : ℝ)))) := by
  have hc : ((a₀ + 1 : ℝ) : AddCircle (1 : ℝ)) = a₀ := by
    rw [AddCircle.coe_add, AddCircle.coe_period, add_zero]
  rw [clockedDetectorFlow_apply hP hPP x hθ hL hb a₀ 1, integral_lapWindow,
    lapWindow_periodic L a₀, sub_self, mul_zero, sub_zero, hc]

/-- ★★ **Off before.** Started at `τ₁ = 1/4`, the carrier and pointer have not moved up to
`t = 1/12`. -/
theorem clockedDetectorFlow_idle (hP : P.IsHermitian) (hPP : P * P = P) (x : CPN (N + 1))
    {θ : KTorus} (hθ : rep θ.2 ∈ Ioc (0 : ℝ) (1 / 32)) {L : ℝ} (hL : 0 ≤ L) {b₀ : ℝ}
    (hb : |b₀| + 3 * L / 2 < 1 / 16) {t : ℝ} (ht : t ∈ Icc (0 : ℝ) (1 / 12)) :
    (clockedDetectorFlow P L t
      ((x, θ), (((1 / 4 : ℝ) : AddCircle (1 : ℝ)), (b₀ : AddCircle (1 : ℝ))))).1 = (x, θ) := by
  rw [clockedDetectorFlow_apply hP hPP x hθ hL hb (1 / 4) t, exposure_idle L ht]
  exact integralFlow_zero ((arenaForm_isSymplectic N).contMDiff_hamiltonianVectorField_tangent
    (contMDiff_coupledEnergy 0 (binaryB P) rampF_periodic contDiff_rampF)) (x, θ)

/-- ★★ **Off after.** Started at `τ₁ = 1/4`, from `t = 11/12` to `t = 13/12` the carrier and
pointer are at rest at the detector's flow at `L`: the measurement is finished and nothing
moves them. -/
theorem clockedDetectorFlow_done (hP : P.IsHermitian) (hPP : P * P = P) (x : CPN (N + 1))
    {θ : KTorus} (hθ : rep θ.2 ∈ Ioc (0 : ℝ) (1 / 32)) {L : ℝ} (hL : 0 ≤ L) {b₀ : ℝ}
    (hb : |b₀| + 3 * L / 2 < 1 / 16) {t : ℝ} (ht : t ∈ Icc (11 / 12 : ℝ) (13 / 12)) :
    (clockedDetectorFlow P L t
      ((x, θ), (((1 / 4 : ℝ) : AddCircle (1 : ℝ)), (b₀ : AddCircle (1 : ℝ))))).1
      = binaryFlow P rampF_periodic contDiff_rampF L (x, θ) := by
  rw [clockedDetectorFlow_apply hP hPP x hθ hL hb (1 / 4) t, exposure_done L ht]

/-- ★★ **The record after one lap.** From a ready pointer pair `q`, the pointer of the one
energy displays `Yes` after one lap exactly when `L (1 − ⟨P⟩) < q₁`: the condition of the
detector run for the duration `L` from outside. -/
theorem clockedDetector_yes_iff (hP : P.IsHermitian) (hPP : P * P = P) (x : CPN (N + 1))
    {L : ℝ} (hL0 : 0 < L) {q : KTorus} (hq : q ∈ binaryReady L) {b₀ : ℝ}
    (hb : |b₀| + 3 * L / 2 < 1 / 16) (a₀ : ℝ) :
    rep (clockedDetectorFlow P L 1
        ((x, q), ((a₀ : AddCircle (1 : ℝ)), (b₀ : AddCircle (1 : ℝ))))).1.2.1
        ∈ Ioc (3 * L) (4 * L)
      ↔ L * (1 - expectation P x) < rep q.1 := by
  have hL : L < 1 / 4 := by linarith [abs_nonneg b₀]
  rw [clockedDetectorFlow_lap hP hPP x hq.2 hL0.le hb a₀]
  exact binaryFlow_mem_yes_iff hP hPP rampF_periodic contDiff_rampF
    (fun φ hφ => rampF_deriv_lift hφ) hL0 hL x hq

set_option synthInstance.maxSize 1024 in
/-- The flow of the one energy preserves the symplectic volume of carrier, pointer and clock. -/
theorem measurePreserving_clockedDetectorFlow (P : Matrix (Fin (N + 1)) (Fin (N + 1)) ℂ)
    (L t : ℝ) :
    MeasurePreserving (clockedDetectorFlow P L t) (echoVolume N) (echoVolume N) :=
  measurePreserving_echo_hamiltonianFlow _ t

end Detector

end CSD.RecordLayer
