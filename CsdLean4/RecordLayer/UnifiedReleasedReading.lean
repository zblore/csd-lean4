/-
Copyright (c) 2026 Zayn Blore. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zayn Blore
-/
module

public import CsdLean4.RecordLayer.UnifiedReleasedOpen
public import CsdLean4.RecordLayer.UnifiedGatedReading
public import CsdLean4.RecordLayer.UnifiedCountAtWrite
public import CsdLean4.RecordLayer.GraphConeTail

/-!
# The released return: a clock reads the arrival

**Category:** 7-SigmaLayer (the record layer). BACKLOG #437 (obligation UO-26, the mechanism
of UA-22 (d); link L2 of the skeleton, `specs/unified-record-spacetime-plan.md` §9.4,
condition R7; route (γ8) of the task plans).

In UD-282 to UD-287 the detector's two counts are stated at flow times, and a flow time is
not a reading (UA-7). Here the pointer on the return carrier is a clock's gated pointer, as
UA-18 (e) and UA-22 (d) ask. A clock with the Hamiltonian `H_c` is carried beside the event
carrier, with no term between them (UA-17 (c)): the first carrier's matrix is
`H_a ⊗ 1 + 1 ⊗ H_c`. The added pointer is coupled to the product observable
`(1 ⊗ Y) ⊗ (1 − Q)`: the clock's observable `Y` times "the return carrier is not on the
receiver's region". While the return carrier is away the pointer follows the clock and
swings, one tick record a turn; once the return carrier is on the region the drive stops.
The number of tick records then fixed is the reading.

* `idxCarrierU_kronecker_add`, `arenaKick_idxCarrierU_kronecker_add_prodRay`,
  `idxPointerShift_kronecker_add`, `returnClock_kronecker_add` — a clock beside the event
  carrier runs freely and is not seen by the event's pointer;
* `gatedSineShift`, `abs_gatedSineShift_sub_le`, `abs_gatedSineShift_sub_swing_le` — the
  displacement `ρ ∫₀ᵗ sin(R u)(1 − w(u)) du` against the swing `(ρ/R)(1 − cos R t)`;
* `releasedObsReadout`, `stepShift_released_obs` — the released arena with a pointer coupled
  to any observable of the composite;
* `stepShift_released_gated`, ★★★ `released_obs_gated_count`, ★★★ `released_obs_idle_count`
  — the reading and its control for any gate observable that reads `sin(R u)(1 − w(u))`
  along the released run;
* `clockGateObs`, ★★ `stepShift_released_clock` — the gated pointer's displacement;
* `released_return_occupancy`, `released_return_idle_occupancy` — where the return carrier
  is, as bounds on its occupancy of the receiver's region in flow time;
* ★★★ `released_clock_gated_count` — **the reading**: a count `N_a` while the gate is open
  with `|2π N_a − R t_a| ≤ 2π`, and at every flow time of `[t_b, t_c]` a count between `N_a`
  and `N_a + 3ρ(t_b − t_a) + 5/2`;
* ★★★ `released_clock_idle_count` — **the control**: with the return carrier never on the
  region the count at every `t ≤ T` has `|2π N − R t| ≤ 2π`;
* `tickClockH`, `tickClockY`, `tickClockVec`, ★ `arenaObs_tickClockY` — a two-level clock
  whose reading is `sin(R u)`;
* `releasedReading_times`, `releasedReading_numbers`, `releasedReading_gate` — the numbers;
* ★★ `released_shifted_return_occupancy` — where the return carrier of UD-285 is;
* ★★★ `released_clock_reading_instance` — **the instance**: in the arena of UD-285 with
  that clock, at every flow time of the reading window the pointer's count `c` is a
  recorded fact and `|2π c − R (625π (m² + n²) − θ)| ≤ 32π`: the clock's phase at the
  event's time plus the transit time, within sixteen ticks;
* ★★★ `released_clock_reading_idle_instance` — its control: the count follows the clock
  to the end of the window, `|2π c − R t| ≤ 2π`;
* ★★ `releasedReading_separated` — for `k ≥ 15` and `m ≤ n` the two readings differ.

## Honest scope

⚠️ **The clock has no place.** The instance's clock is a bare two-level system, not the
device of UA-12 on a ring. It is "at the receiver" only in that its pointer's gate is the
receiver's region: the term `(1 ⊗ Y) ⊗ (1 − Q)` joins the clock to the return carrier
wherever the clock is. Whether that is admitted is the author's to say (UA-22 (d)).

⚠️ **The clock is fitted.** Its splitting `R = k/(250 (m² + n²))` gives about `5k/4` ticks
over the transit; the reading's error is sixteen ticks, about `13/k` of the count.

⚠️ **The count is not computed.** `c` is a number that exists; no theorem gives its value.

⚠️ **The clock's pointer replaces the detector of UD-282 to UD-287.** This arena has no
accumulation detector, so the arrival's count `0` and `1` and the clock's reading are
not in one run.

⚠️ **The clock's sine is a hypothesis of the two general theorems.** `⟨Y⟩ = sin(R u)` along
the clock's free run is assumed there; the instance's clock has it.

⚠️ **One fibre of the added pointer** (`h(χ₂) = 0`) and product rays, as UD-275. The open
set of UD-287 is not redone for this instance; UD-290
(`RecordLayer/UnifiedReleasedReadingOpen.lean`) gives one for the placed clock of UD-289.

⚠️ **The window of the reading.** The count is fixed only on `[t_b, t_c]`, while the return
carrier is on the region; nothing is said after `t_c` (UA-18 (e)).

⚠️ **The times `t_a`, `t_b`, `t_c` are flow times in the hypotheses.** What is new is the
conclusion: a number of tick records, which no hypothesis mentions.

References: `specs/BACKLOG.md` #437; `specs/unified-record-spacetime-plan.md` (UA-7, UA-12,
UA-17, UA-18 (c) (e), UA-22 (d), UO-26, UD-147, UD-285, UD-287, UD-288; §9.4, R7);
`specs/unified-records-spacetime-task-plans.md` (§9, route (γ8));
`RecordLayer/UnifiedGatedReading.lean` (`gated_pointer_count`);
`RecordLayer/UnifiedTwoCounts.lean` (`isSwing_snd_of_abs_shift_sub_le`);
`RecordLayer/UnifiedCountAtWrite.lean` (`IsSwing.exists_tickCount_abs_sub_le`);
`RecordLayer/UnifiedReleasedOpen.lean` (`stepShift`, `stepPointer_flow`);
`RecordLayer/UnifiedReleasedReturn.lean` (`hamiltonianFlow_released_return`);
`RecordLayer/UnifiedReleasedCarrier.lean` (`idxCarrierU_kronecker_one`,
`idxFreeU_one_kronecker`); `CV/ProductRay.lean` (`arenaObs_kronecker`, `kronU`);
`specs/future-work.md`.
-/

@[expose] public section

noncomputable section

open CSD.CV CSD.LF4 CSD.SigmaLayer Projectivization Matrix.UnitaryGroup MeasureTheory
open NormedSpace Set
open scoped Manifold ContDiff Matrix Matrix.Norms.L2Operator LinearAlgebra.Projectivization
open scoped Topology Kronecker

namespace CSD.RecordLayer

/-! ### A clock beside the event carrier -/

section Composite

variable {ι κc : Type*} [Fintype ι] [DecidableEq ι] [Fintype κc] [DecidableEq κc]
  {Ha P : Matrix ι ι ℂ} {Hc : Matrix κc κc ℂ} {f b : ℝ → ℝ}

omit [Fintype ι] [Fintype κc] in
/-- `H_a ⊗ 1 + 1 ⊗ H_c` is Hermitian. -/
theorem kronecker_add_isHermitian (hHa : Ha.IsHermitian) (hHc : Hc.IsHermitian) :
    (Ha ⊗ₖ (1 : Matrix κc κc ℂ) + (1 : Matrix ι ι ℂ) ⊗ₖ Hc).IsHermitian :=
  (kronecker_isHermitian hHa Matrix.isHermitian_one).add
    (kronecker_isHermitian Matrix.isHermitian_one hHc)

/-- ★ **A clock beside the event carrier runs freely.** The propagator of
`H_a ⊗ 1 + 1 ⊗ H_c` with the pointer coupled to `P ⊗ 1` is the product of the event
carrier's coupled propagator and the clock's free one. -/
theorem idxCarrierU_kronecker_add (hHa : Ha.IsHermitian) (hP : P.IsHermitian)
    (hHc : Hc.IsHermitian) (hf : Function.Periodic f 1) (φ : AddCircle (1 : ℝ)) (t : ℝ) :
    idxCarrierU (kronecker_add_isHermitian hHa hHc)
        (kronecker_isHermitian hP (Matrix.isHermitian_one : (1 : Matrix κc κc ℂ).IsHermitian))
        hf φ t
      = kronU (idxCarrierU hHa hP hf φ t) (idxFreeU hHc t) := by
  have eH : idxCoupledH (Ha ⊗ₖ (1 : Matrix κc κc ℂ) + (1 : Matrix ι ι ℂ) ⊗ₖ Hc)
      (P ⊗ₖ (1 : Matrix κc κc ℂ)) hf φ
      = idxCoupledH Ha P hf φ ⊗ₖ (1 : Matrix κc κc ℂ) + (1 : Matrix ι ι ℂ) ⊗ₖ Hc := by
    unfold idxCoupledH
    rw [Matrix.add_kronecker, Matrix.smul_kronecker]
    abel
  have hc0 : Commute (idxCoupledH Ha P hf φ ⊗ₖ (1 : Matrix κc κc ℂ))
      ((1 : Matrix ι ι ℂ) ⊗ₖ Hc) := by
    show _ * _ = _ * _
    rw [← Matrix.mul_kronecker_mul, ← Matrix.mul_kronecker_mul, mul_one, one_mul, mul_one,
      one_mul]
  have hcomm : Commute
      (t • ((-Complex.I) • (idxCoupledH Ha P hf φ ⊗ₖ (1 : Matrix κc κc ℂ))))
      (t • ((-Complex.I) • ((1 : Matrix ι ι ℂ) ⊗ₖ Hc))) :=
    (((hc0.smul_right (-Complex.I)).smul_right t).smul_left (-Complex.I)).smul_left t
  apply Subtype.ext
  rw [idxCarrierU_val, eH, smul_add, smul_add, Matrix.exp_add_of_commute _ _ hcomm,
    ← Matrix.smul_kronecker, exp_smul_kronecker_one, ← Matrix.kronecker_smul,
    exp_smul_one_kronecker, kronU_val, idxCarrierU_val, idxFreeU_val,
    ← Matrix.mul_kronecker_mul, mul_one, one_mul]

/-- On a product ray the event carrier and the clock each move by their own propagator. -/
theorem arenaKick_idxCarrierU_kronecker_add_prodRay (hHa : Ha.IsHermitian)
    (hP : P.IsHermitian) (hHc : Hc.IsHermitian) (hf : Function.Periodic f 1)
    (φ : AddCircle (1 : ℝ)) (t : ℝ) (pa : GenArena ι) (qc : GenArena κc) :
    arenaKick (idxCarrierU (kronecker_add_isHermitian hHa hHc)
        (kronecker_isHermitian hP (Matrix.isHermitian_one : (1 : Matrix κc κc ℂ).IsHermitian))
        hf φ t) (prodRay pa qc)
      = prodRay (arenaKick (idxCarrierU hHa hP hf φ t) pa)
        (arenaKick (idxFreeU hHc t) qc) := by
  rw [idxCarrierU_kronecker_add, arenaKick_kronU]

/-- The event's pointer does not see the clock. -/
theorem idxPointerShift_kronecker_add (hHa : Ha.IsHermitian) (hP : P.IsHermitian)
    (hHc : Hc.IsHermitian) (hf : Function.Periodic f 1) (φ : AddCircle (1 : ℝ))
    (pa : GenArena ι) (qc : GenArena κc) (t : ℝ) :
    idxPointerShift (kronecker_add_isHermitian hHa hHc)
        (kronecker_isHermitian hP (Matrix.isHermitian_one : (1 : Matrix κc κc ℂ).IsHermitian))
        hf φ (prodRay pa qc) t
      = idxPointerShift hHa hP hf φ pa t := by
  unfold idxPointerShift
  refine congrArg (fun z : ℝ => -2 * hf.deriv_periodic.lift φ * z)
    (intervalIntegral.integral_congr fun s _ => ?_)
  show arenaObs (P ⊗ₖ (1 : Matrix κc κc ℂ))
      (arenaKick (idxCarrierU _ _ hf φ s) (prodRay pa qc))
    = arenaObs P (arenaKick (idxCarrierU hHa hP hf φ s) pa)
  rw [arenaKick_idxCarrierU_kronecker_add_prodRay hHa hP hHc, arenaObs_kronecker_one]

/-- The released clock of the return carrier does not see the clock beside the event
carrier. -/
theorem returnClock_kronecker_add (hHa : Ha.IsHermitian) (hP : P.IsHermitian)
    (hHc : Hc.IsHermitian) (hf : Function.Periodic f 1) (b : ℝ → ℝ) (c : ℝ)
    (pa : GenArena ι) (qc : GenArena κc) (a₀ : ℝ) (φ : AddCircle (1 : ℝ)) (u : ℝ) :
    returnClock (kronecker_add_isHermitian hHa hHc)
        (kronecker_isHermitian hP (Matrix.isHermitian_one : (1 : Matrix κc κc ℂ).IsHermitian))
        hf b c (prodRay pa qc) a₀ φ u
      = returnClock hHa hP hf b c pa a₀ φ u := by
  unfold returnClock
  refine congrArg (fun z : ℝ => c * z) (intervalIntegral.integral_congr fun v _ => ?_)
  show b (a₀ + _) = b (a₀ + _)
  rw [idxPointerShift_kronecker_add hHa hP hHc]

end Composite

/-! ### A sine gated by an occupancy -/

section GatedSine

/-- **The displacement of a pointer driven by a sine through a gate**:
`ρ ∫₀ᵗ sin(R u)(1 − w(u)) du`, with `w` the occupancy that shuts the gate. -/
def gatedSineShift (ρ R : ℝ) (w : ℝ → ℝ) (t : ℝ) : ℝ :=
  ρ * ∫ u in (0 : ℝ)..t, Real.sin (R * u) * (1 - w u)

variable {ρ R : ℝ} {w : ℝ → ℝ}

theorem continuous_gatedSine_integrand (hw : Continuous w) :
    Continuous fun u : ℝ => Real.sin (R * u) * (1 - w u) :=
  (Real.continuous_sin.comp (continuous_const.mul continuous_id)).mul
    (continuous_const.sub hw)

/-- Between two flow times on which `|1 − w| ≤ C`, the displacement changes by at most
`ρ C (t − s)`. -/
theorem abs_gatedSineShift_sub_le (hw : Continuous w) (hρ : 0 ≤ ρ) {s t C : ℝ} (hst : s ≤ t)
    (hC : ∀ u, s ≤ u → u ≤ t → |1 - w u| ≤ C) :
    |gatedSineShift ρ R w t - gatedSineShift ρ R w s| ≤ ρ * (C * (t - s)) := by
  have hc := continuous_gatedSine_integrand (R := R) hw
  have hsub := intervalIntegral.integral_interval_sub_left (μ := volume)
    (hc.intervalIntegrable 0 t) (hc.intervalIntegrable 0 s)
  have hb : ‖∫ u in s..t, Real.sin (R * u) * (1 - w u)‖ ≤ C * |t - s| :=
    intervalIntegral.norm_integral_le_of_norm_le_const fun u hu => by
      rw [Set.uIoc_of_le hst] at hu
      rw [Real.norm_eq_abs, abs_mul]
      calc |Real.sin (R * u)| * |1 - w u| ≤ 1 * C :=
            mul_le_mul (Real.abs_sin_le_one _) (hC u hu.1.le hu.2) (abs_nonneg _) zero_le_one
        _ = C := one_mul C
  rw [Real.norm_eq_abs, abs_of_nonneg (sub_nonneg.2 hst)] at hb
  unfold gatedSineShift
  rw [← mul_sub, hsub, abs_mul, abs_of_nonneg hρ]
  exact mul_le_mul_of_nonneg_left hb hρ

/-- While the occupancy is in `[0, ε]` the displacement is within `ρ ε t` of the swing
`(ρ/R)(1 − cos R t)`. -/
theorem abs_gatedSineShift_sub_swing_le (hw : Continuous w) (hR : R ≠ 0) (hρ : 0 ≤ ρ)
    {t ε : ℝ} (ht : 0 ≤ t) (hε : ∀ u, 0 ≤ u → u ≤ t → 0 ≤ w u ∧ w u ≤ ε) :
    |gatedSineShift ρ R w t - ρ / R * (1 - Real.cos (R * t))| ≤ ρ * (ε * t) := by
  have hs : Continuous fun u : ℝ => Real.sin (R * u) :=
    Real.continuous_sin.comp (continuous_const.mul continuous_id)
  have hsw : Continuous fun u : ℝ => Real.sin (R * u) * w u := hs.mul hw
  have e1 : (∫ u in (0 : ℝ)..t, Real.sin (R * u) * (1 - w u))
      = (∫ u in (0 : ℝ)..t, Real.sin (R * u))
        - ∫ u in (0 : ℝ)..t, Real.sin (R * u) * w u := by
    rw [← intervalIntegral.integral_sub (hs.intervalIntegrable 0 t)
      (hsw.intervalIntegrable 0 t)]
    exact intervalIntegral.integral_congr fun u _ => by ring
  have e2 : (∫ u in (0 : ℝ)..t, Real.sin (R * u)) = (1 - Real.cos (R * t)) / R := by
    rw [intervalIntegral.integral_comp_mul_left (fun x => Real.sin x) hR, integral_sin,
      mul_zero, Real.cos_zero, smul_eq_mul]
    field_simp
  have hb : ‖∫ u in (0 : ℝ)..t, Real.sin (R * u) * w u‖ ≤ ε * |t - 0| :=
    intervalIntegral.norm_integral_le_of_norm_le_const fun u hu => by
      rw [Set.uIoc_of_le ht] at hu
      obtain ⟨h0, h1⟩ := hε u hu.1.le hu.2
      rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg h0]
      calc |Real.sin (R * u)| * w u ≤ 1 * ε :=
            mul_le_mul (Real.abs_sin_le_one _) h1 h0 zero_le_one
        _ = ε := one_mul ε
  rw [Real.norm_eq_abs, sub_zero, abs_of_nonneg ht] at hb
  unfold gatedSineShift
  rw [e1, e2]
  have e3 : ρ * ((1 - Real.cos (R * t)) / R - ∫ u in (0 : ℝ)..t, Real.sin (R * u) * w u)
      - ρ / R * (1 - Real.cos (R * t))
      = -(ρ * ∫ u in (0 : ℝ)..t, Real.sin (R * u) * w u) := by
    field_simp
    ring
  rw [e3, abs_neg, abs_mul, abs_of_nonneg hρ]
  exact mul_le_mul_of_nonneg_left hb hρ

end GatedSine

/-! ### The released arena with a pointer on any observable of the composite -/

section Obs

variable {ι κ : Type*} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]
  {Ha P : Matrix ι ι ℂ} {HR : Matrix κ κ ℂ} {f b h : ℝ → ℝ} {N : ℕ}
  (e : ι × κ ≃ Fin (N + 1))

/-- **The tick readout of the released arena with the added pointer coupled to an observable
`M` of the composite.** With `M = 1 ⊗ Q` it is `releasedDetectorReadout`. -/
def releasedObsReadout (Ha P : Matrix ι ι ℂ) (HR : Matrix κ κ ℂ)
    (hf : Function.Periodic f 1) (hb : Function.Periodic b 1) (hh : Function.Periodic h 1)
    (hc : ContDiff ℝ ∞ f) (hcb : ContDiff ℝ ∞ b) (hch : ContDiff ℝ ∞ h) (c : ℝ)
    (M : Matrix (ι × κ) (ι × κ) ℂ) (r : GenArena κ) (p₀ : CPN (N + 1)) :
    TickReadout (stepArenaDynamics
      (contMDiff_add_const_smul
        (contMDiff_coupledEnergy (Matrix.reindex e e (Ha ⊗ₖ (1 : Matrix κ κ ℂ)))
          (Matrix.reindex e e (P ⊗ₖ (1 : Matrix κ κ ℂ))) hf hc)
        (contMDiff_controlObs (Matrix.reindex e e ((1 : Matrix ι ι ℂ)
          ⊗ₖ (HR - ((arenaObs HR r : ℝ) : ℂ) • (1 : Matrix κ κ ℂ)))) hb hcb) c)
      (contMDiff_sectorEnergy (contMDiff_schrodingerHamiltonian (m := ∞)
        (Matrix.reindex e e M))) hh hch p₀) Bool :=
  stepArenaReadout _ _ hh hch p₀

/-- On a fibre where the added pointer's profile vanishes, from a product ray, its
displacement is `h'(χ₂)` times the accumulated `−2⟨M⟩` along the released run. -/
theorem stepShift_released_obs (hHa : Ha.IsHermitian) (hP : P.IsHermitian)
    (hHR : HR.IsHermitian) (hf : Function.Periodic f 1) (hb : Function.Periodic b 1)
    (hh : Function.Periodic h 1) (hc : ContDiff ℝ ∞ f) (hcb : ContDiff ℝ ∞ b)
    (hch : ContDiff ℝ ∞ h) (c : ℝ) (M : Matrix (ι × κ) (ι × κ) ℂ) (pa : GenArena ι)
    (r : GenArena κ) (a₀ : ℝ) (φ : AddCircle (1 : ℝ)) (χ : KTorus) (h0 : hh.lift χ.2 = 0)
    (t : ℝ) :
    stepShift
        (contMDiff_add_const_smul
          (contMDiff_coupledEnergy (Matrix.reindex e e (Ha ⊗ₖ (1 : Matrix κ κ ℂ)))
            (Matrix.reindex e e (P ⊗ₖ (1 : Matrix κ κ ℂ))) hf hc)
          (contMDiff_controlObs (Matrix.reindex e e ((1 : Matrix ι ι ℂ)
            ⊗ₖ (HR - ((arenaObs HR r : ℝ) : ℂ) • (1 : Matrix κ κ ℂ)))) hb hcb) c)
        (contMDiff_sectorEnergy (contMDiff_schrodingerHamiltonian (m := ∞)
          (Matrix.reindex e e M))) hh hch
        ((idxArenaEquiv e (prodRay pa r), ((a₀ : AddCircle (1 : ℝ)), φ)), χ) t
      = hh.deriv_periodic.lift χ.2 * ∫ u in (0 : ℝ)..t,
          -2 * arenaObs M (prodRay (arenaKick (idxCarrierU hHa hP hf φ u) pa)
            (arenaKick (idxFreeU hHR (returnClock hHa hP hf b c pa a₀ φ u)) r)) := by
  unfold stepShift
  refine congrArg (fun z : ℝ => hh.deriv_periodic.lift χ.2 * z)
    (intervalIntegral.integral_congr fun u _ => ?_)
  show sectorEnergy (schrodingerHamiltonian (Matrix.reindex e e M)) _ = _
  rw [hamiltonianFlow_stepEnergy_arena_of_lift_eq_zero
    (contMDiff_add_const_smul (contMDiff_coupledEnergy _ _ hf hc)
      (contMDiff_controlObs _ hb hcb) c)
    (contMDiff_sectorEnergy (contMDiff_schrodingerHamiltonian (m := ∞)
      (Matrix.reindex e e M))) hh hch u _ χ h0]
  show schrodingerHamiltonian (Matrix.reindex e e M)
      ((arenaForm_isSymplectic N).hamiltonianFlow
        (contMDiff_add_const_smul
          (contMDiff_coupledEnergy (Matrix.reindex e e (Ha ⊗ₖ (1 : Matrix κ κ ℂ)))
            (Matrix.reindex e e (P ⊗ₖ (1 : Matrix κ κ ℂ))) hf hc)
          (contMDiff_controlObs (Matrix.reindex e e ((1 : Matrix ι ι ℂ)
            ⊗ₖ (HR - ((arenaObs HR r : ℝ) : ℂ) • (1 : Matrix κ κ ℂ)))) hb hcb) c) u
        (idxArenaEquiv e (prodRay pa r), ((a₀ : AddCircle (1 : ℝ)), φ))).1 = _
  rw [hamiltonianFlow_released_return e hHa hP hHR hf hb hc hcb c pa r a₀ φ u]
  exact schrodingerHamiltonian_reindex e M _

/-- ★★ **A gated sine as the added pointer's displacement.** If along the released run the
observable `M` reads `sin(R u)(1 − w(u))`, `w` the return carrier's occupancy of `Q` at the
released clock, the added pointer's displacement is `gatedSineShift` with `ρ = −2 h'(χ₂)`. -/
theorem stepShift_released_gated (hHa : Ha.IsHermitian) (hP : P.IsHermitian)
    (hHR : HR.IsHermitian) (hf : Function.Periodic f 1) (hb : Function.Periodic b 1)
    (hh : Function.Periodic h 1) (hc : ContDiff ℝ ∞ f) (hcb : ContDiff ℝ ∞ b)
    (hch : ContDiff ℝ ∞ h) (c : ℝ) (M : Matrix (ι × κ) (ι × κ) ℂ) (Q : Matrix κ κ ℂ)
    (pa : GenArena ι) (r : GenArena κ)
    (a₀ : ℝ) (φ : AddCircle (1 : ℝ)) (χ : KTorus) (h0 : hh.lift χ.2 = 0) {R : ℝ}
    (hM : ∀ u, arenaObs M (prodRay (arenaKick (idxCarrierU hHa hP hf φ u) pa)
        (arenaKick (idxFreeU hHR (returnClock hHa hP hf b c pa a₀ φ u)) r))
      = Real.sin (R * u) * (1 - arenaObs Q
          (arenaKick (idxFreeU hHR (returnClock hHa hP hf b c pa a₀ φ u)) r))) (t : ℝ) :
    stepShift
        (contMDiff_add_const_smul
          (contMDiff_coupledEnergy (Matrix.reindex e e (Ha ⊗ₖ (1 : Matrix κ κ ℂ)))
            (Matrix.reindex e e (P ⊗ₖ (1 : Matrix κ κ ℂ))) hf hc)
          (contMDiff_controlObs (Matrix.reindex e e ((1 : Matrix ι ι ℂ)
            ⊗ₖ (HR - ((arenaObs HR r : ℝ) : ℂ) • (1 : Matrix κ κ ℂ)))) hb hcb) c)
        (contMDiff_sectorEnergy (contMDiff_schrodingerHamiltonian (m := ∞)
          (Matrix.reindex e e M))) hh hch
        ((idxArenaEquiv e (prodRay pa r), ((a₀ : AddCircle (1 : ℝ)), φ)), χ) t
      = gatedSineShift (-2 * hh.deriv_periodic.lift χ.2) R
        (fun u => arenaObs Q
          (arenaKick (idxFreeU hHR (returnClock hHa hP hf b c pa a₀ φ u)) r)) t := by
  rw [stepShift_released_obs e hHa hP hHR hf hb hh hc hcb hch c M pa r a₀ φ χ h0 t]
  unfold gatedSineShift
  simp only [hM]
  rw [intervalIntegral.integral_const_mul]
  ring

set_option synthInstance.maxSize 1024 in
/-- ★★★ **The reading of a gated pointer on the released arena, for any gate.** The added
pointer is coupled to an observable `M` that reads `sin(R u)(1 − w(u))` along the released
run, on a fibre where its profile vanishes, with rate `ρ = −2 h'(χ₂) > 0`, from a product
ray; `0 ≤ ⟨Q⟩ ≤ 1` at every ray. If `w ≤ ε'` up to `t_a` and `w ≥ q'` on `[t_b, t_c]`, with
`ρ ε' t_a ≤ δ`, the four conditions of a swing of amplitude `ρ/R` from the pointer's angle,
and `ρ (1 − q')(t_c − t_b) ≤ 1/6`: at every flow time of `[t_b, t_c]` the pointer has a
count `N`, and `|2π N − R t_a| ≤ 2π (3ρ (t_b − t_a) + 7/2)`. -/
theorem released_obs_gated_count (hHa : Ha.IsHermitian) (hP : P.IsHermitian)
    (hHR : HR.IsHermitian) (hf : Function.Periodic f 1) (hb : Function.Periodic b 1)
    (hh : Function.Periodic h 1) (hc : ContDiff ℝ ∞ f) (hcb : ContDiff ℝ ∞ b)
    (hch : ContDiff ℝ ∞ h) (c : ℝ) (M : Matrix (ι × κ) (ι × κ) ℂ) (Q : Matrix κ κ ℂ)
    (hQ0 : ∀ p : GenArena κ, 0 ≤ arenaObs Q p) (hQ1 : ∀ p : GenArena κ, arenaObs Q p ≤ 1)
    (pa : GenArena ι) (r : GenArena κ)
    (a₀ : ℝ) (φ : AddCircle (1 : ℝ)) {χ : KTorus} (h0 : hh.lift χ.2 = 0) {R : ℝ}
    (hR : 0 < R) (hρ : 0 < -2 * hh.deriv_periodic.lift χ.2)
    (hM : ∀ u, arenaObs M (prodRay (arenaKick (idxCarrierU hHa hP hf φ u) pa)
        (arenaKick (idxFreeU hHR (returnClock hHa hP hf b c pa a₀ φ u)) r))
      = Real.sin (R * u) * (1 - arenaObs Q
          (arenaKick (idxFreeU hHR (returnClock hHa hP hf b c pa a₀ φ u)) r)))
    {ta tb tc ε' q' δ : ℝ} (hta : 0 ≤ ta) (hab : ta ≤ tb) (hbt : tb ≤ tc)
    (hwε : ∀ u, 0 ≤ u → u ≤ ta → arenaObs Q
      (arenaKick (idxFreeU hHR (returnClock hHa hP hf b c pa a₀ φ u)) r) ≤ ε')
    (hwq : ∀ u, tb ≤ u → u ≤ tc → q' ≤ arenaObs Q
      (arenaKick (idxFreeU hHR (returnClock hHa hP hf b c pa a₀ φ u)) r))
    (hδ : -2 * hh.deriv_periodic.lift χ.2 * (ε' * ta) ≤ δ)
    (h₁ : δ < rep χ.1) (h₂ : rep χ.1 + δ ≤ 1 / 6)
    (h₃ : 1 / 3 < rep χ.1 + 2 * (-2 * hh.deriv_periodic.lift χ.2 / R) - δ)
    (h₄ : rep χ.1 + 2 * (-2 * hh.deriv_periodic.lift χ.2 / R) + δ ≤ 5 / 6)
    (hcl : -2 * hh.deriv_periodic.lift χ.2 * ((1 - q') * (tc - tb)) ≤ 1 / 6) :
    ∀ t, tb ≤ t → t ≤ tc → ∃ n : ℕ,
      IsTickCount {y : KSigma (N + 1) × KTorus | y.2 ∈ readyArc 2}
          {y : KSigma (N + 1) × KTorus | y.2 ∈ displayArc}
          (fun s => (stepForm_isSymplectic (arenaForm_isSymplectic N)).hamiltonianFlow
        (contMDiff_stepEnergy
          (contMDiff_add_const_smul
          (contMDiff_coupledEnergy (Matrix.reindex e e (Ha ⊗ₖ (1 : Matrix κ κ ℂ)))
            (Matrix.reindex e e (P ⊗ₖ (1 : Matrix κ κ ℂ))) hf hc)
          (contMDiff_controlObs (Matrix.reindex e e ((1 : Matrix ι ι ℂ)
            ⊗ₖ (HR - ((arenaObs HR r : ℝ) : ℂ) • (1 : Matrix κ κ ℂ)))) hb hcb) c)
        (contMDiff_sectorEnergy (contMDiff_schrodingerHamiltonian (m := ∞)
          (Matrix.reindex e e M))) hh hch) s
        ((idxArenaEquiv e (prodRay pa r), ((a₀ : AddCircle (1 : ℝ)), φ)), χ)) t n
        ∧ |(n : ℝ) * (2 * Real.pi) - R * ta|
          ≤ 2 * Real.pi * (3 * (-2 * hh.deriv_periodic.lift χ.2) * (tb - ta) + 7 / 2) := by
  have hwc := continuous_arenaObs_returnClock hHa hP hHR hf hcb.continuous c Q pa r a₀ φ
  have hε0 : 0 ≤ ε' := (hQ0 _).trans (hwε 0 le_rfl hta)
  have hδ0 : 0 ≤ δ := (mul_nonneg hρ.le (mul_nonneg hε0 hta)).trans hδ
  have hq0 : 0 ≤ 1 - q' := sub_nonneg.2 ((hwq tb le_rfl hbt).trans (hQ1 _))
  obtain ⟨Na, Nb, -, hNa, -, hab', hNb, hall⟩ := gated_pointer_count (Y := KSigma (N + 1))
    (γ := (fun s => (stepForm_isSymplectic (arenaForm_isSymplectic N)).hamiltonianFlow
        (contMDiff_stepEnergy
          (contMDiff_add_const_smul
          (contMDiff_coupledEnergy (Matrix.reindex e e (Ha ⊗ₖ (1 : Matrix κ κ ℂ)))
            (Matrix.reindex e e (P ⊗ₖ (1 : Matrix κ κ ℂ))) hf hc)
          (contMDiff_controlObs (Matrix.reindex e e ((1 : Matrix ι ι ℂ)
            ⊗ₖ (HR - ((arenaObs HR r : ℝ) : ℂ) • (1 : Matrix κ κ ℂ)))) hb hcb) c)
        (contMDiff_sectorEnergy (contMDiff_schrodingerHamiltonian (m := ∞)
          (Matrix.reindex e e M))) hh hch) s
        ((idxArenaEquiv e (prodRay pa r), ((a₀ : AddCircle (1 : ℝ)), φ)), χ)))
    (q := χ)
    (D := fun t => gatedSineShift (-2 * hh.deriv_periodic.lift χ.2) R
      (fun u => arenaObs Q
          (arenaKick (idxFreeU hHR (returnClock hHa hP hf b c pa a₀ φ u)) r)) t)
    (R := R) (A := -2 * hh.deriv_periodic.lift χ.2 / R) (δ := δ)
    (v := -2 * hh.deriv_periodic.lift χ.2) (ta := ta) (tb := tb) (tc := tc) hR
    (div_pos hρ hR) hδ0 hta hab hbt
    (fun t _ _ => by
      have h := stepPointer_flow
        (contMDiff_add_const_smul
          (contMDiff_coupledEnergy (Matrix.reindex e e (Ha ⊗ₖ (1 : Matrix κ κ ℂ)))
            (Matrix.reindex e e (P ⊗ₖ (1 : Matrix κ κ ℂ))) hf hc)
          (contMDiff_controlObs (Matrix.reindex e e ((1 : Matrix ι ι ℂ)
            ⊗ₖ (HR - ((arenaObs HR r : ℝ) : ℂ) • (1 : Matrix κ κ ℂ)))) hb hcb) c)
        (contMDiff_sectorEnergy (contMDiff_schrodingerHamiltonian (m := ∞)
          (Matrix.reindex e e M))) hh hch
        ((idxArenaEquiv e (prodRay pa r), ((a₀ : AddCircle (1 : ℝ)), φ)), χ) t
      rw [stepShift_released_gated e hHa hP hHR hf hb hh hc hcb hch c M Q pa r a₀ φ χ h0 hM
        t] at h
      exact h)
    (fun t ht0 ht1 => (abs_gatedSineShift_sub_swing_le hwc hR.ne' hρ.le ht0
      (fun u hu0 hu1 => ⟨hQ0 _, hwε u hu0 (hu1.trans ht1)⟩)).trans
      ((mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left ht1 hε0) hρ.le).trans hδ))
    h₁ h₂ h₃ h₄
    (fun s t _ hst _ => (abs_gatedSineShift_sub_le hwc hρ.le hst (C := 1)
      (fun u _ _ => by
        rw [abs_le]
        constructor <;> linarith [hQ0 (arenaKick (idxFreeU hHR
          (returnClock hHa hP hf b c pa a₀ φ u)) r), hQ1 (arenaKick (idxFreeU hHR
          (returnClock hHa hP hf b c pa a₀ φ u)) r)])).trans_eq (by ring))
    (fun s t hs hst ht => (abs_gatedSineShift_sub_le hwc hρ.le hst (C := 1 - q')
      (fun u hu1 hu2 => by
        rw [abs_le]
        constructor <;> linarith [hwq u (hs.trans hu1) (hu2.trans ht),
          hQ1 (arenaKick (idxFreeU hHR (returnClock hHa hP hf b c pa a₀ φ u)) r)])).trans
      ((mul_le_mul_of_nonneg_left
        (mul_le_mul_of_nonneg_left (by linarith) hq0) hρ.le).trans hcl))
  intro t hbt' htc
  obtain ⟨Nt, hNt, hlo, hhi⟩ := hall t hbt' htc
  refine ⟨Nt, hNt, ?_⟩
  have hπ := Real.pi_pos
  have c1 : (Na : ℝ) ≤ Nt := by exact_mod_cast hab'.trans hlo
  have c2 : (Nt : ℝ) ≤ Nb + 1 := by exact_mod_cast hhi
  have hA := abs_le.1 hNa
  rw [abs_le]
  constructor
  · nlinarith [mul_le_mul_of_nonneg_right c1 (by positivity : (0 : ℝ) ≤ 2 * Real.pi),
      mul_nonneg hρ.le (sub_nonneg.2 hab)]
  · nlinarith [mul_le_mul_of_nonneg_right (c2.trans (add_le_add_left hNb 1))
      (by positivity : (0 : ℝ) ≤ 2 * Real.pi)]

set_option synthInstance.maxSize 1024 in
/-- ★★★ **A gated pointer in the control, for any gate.** The same arena and start. If
`w ≤ ε'` at every flow time of `[0, T]`, with `ρ ε' T ≤ δ` and the four conditions of a
swing: at every flow time `t` of `[0, T]` the pointer has a count `N` with
`|2π N − R t| ≤ 2π`. -/
theorem released_obs_idle_count (hHa : Ha.IsHermitian) (hP : P.IsHermitian)
    (hHR : HR.IsHermitian) (hf : Function.Periodic f 1) (hb : Function.Periodic b 1)
    (hh : Function.Periodic h 1) (hc : ContDiff ℝ ∞ f) (hcb : ContDiff ℝ ∞ b)
    (hch : ContDiff ℝ ∞ h) (c : ℝ) (M : Matrix (ι × κ) (ι × κ) ℂ) (Q : Matrix κ κ ℂ)
    (hQ0 : ∀ p : GenArena κ, 0 ≤ arenaObs Q p)
    (pa : GenArena ι) (r : GenArena κ)
    (a₀ : ℝ) (φ : AddCircle (1 : ℝ)) {χ : KTorus} (h0 : hh.lift χ.2 = 0) {R : ℝ}
    (hR : 0 < R) (hρ : 0 < -2 * hh.deriv_periodic.lift χ.2)
    (hM : ∀ u, arenaObs M (prodRay (arenaKick (idxCarrierU hHa hP hf φ u) pa)
        (arenaKick (idxFreeU hHR (returnClock hHa hP hf b c pa a₀ φ u)) r))
      = Real.sin (R * u) * (1 - arenaObs Q
          (arenaKick (idxFreeU hHR (returnClock hHa hP hf b c pa a₀ φ u)) r)))
    {T ε' δ : ℝ} (hT : 0 ≤ T)
    (hwε : ∀ u, 0 ≤ u → u ≤ T → arenaObs Q
      (arenaKick (idxFreeU hHR (returnClock hHa hP hf b c pa a₀ φ u)) r) ≤ ε')
    (hδ : -2 * hh.deriv_periodic.lift χ.2 * (ε' * T) ≤ δ)
    (h₁ : δ < rep χ.1) (h₂ : rep χ.1 + δ ≤ 1 / 6)
    (h₃ : 1 / 3 < rep χ.1 + 2 * (-2 * hh.deriv_periodic.lift χ.2 / R) - δ)
    (h₄ : rep χ.1 + 2 * (-2 * hh.deriv_periodic.lift χ.2 / R) + δ ≤ 5 / 6) :
    ∀ t, 0 ≤ t → t ≤ T → ∃ n : ℕ,
      IsTickCount {y : KSigma (N + 1) × KTorus | y.2 ∈ readyArc 2}
          {y : KSigma (N + 1) × KTorus | y.2 ∈ displayArc}
          (fun s => (stepForm_isSymplectic (arenaForm_isSymplectic N)).hamiltonianFlow
        (contMDiff_stepEnergy
          (contMDiff_add_const_smul
          (contMDiff_coupledEnergy (Matrix.reindex e e (Ha ⊗ₖ (1 : Matrix κ κ ℂ)))
            (Matrix.reindex e e (P ⊗ₖ (1 : Matrix κ κ ℂ))) hf hc)
          (contMDiff_controlObs (Matrix.reindex e e ((1 : Matrix ι ι ℂ)
            ⊗ₖ (HR - ((arenaObs HR r : ℝ) : ℂ) • (1 : Matrix κ κ ℂ)))) hb hcb) c)
        (contMDiff_sectorEnergy (contMDiff_schrodingerHamiltonian (m := ∞)
          (Matrix.reindex e e M))) hh hch) s
        ((idxArenaEquiv e (prodRay pa r), ((a₀ : AddCircle (1 : ℝ)), φ)), χ)) t n
        ∧ |(n : ℝ) * (2 * Real.pi) - R * t| ≤ 2 * Real.pi := by
  have hwc := continuous_arenaObs_returnClock hHa hP hHR hf hcb.continuous c Q pa r a₀ φ
  have hε0 : 0 ≤ ε' := (hQ0 _).trans (hwε 0 le_rfl hT)
  have hδ0 : 0 ≤ δ := (mul_nonneg hρ.le (mul_nonneg hε0 hT)).trans hδ
  intro t ht0 htT
  have hsw := isSwing_snd_of_abs_shift_sub_le (Y := KSigma (N + 1))
    (γ := (fun s => (stepForm_isSymplectic (arenaForm_isSymplectic N)).hamiltonianFlow
        (contMDiff_stepEnergy
          (contMDiff_add_const_smul
          (contMDiff_coupledEnergy (Matrix.reindex e e (Ha ⊗ₖ (1 : Matrix κ κ ℂ)))
            (Matrix.reindex e e (P ⊗ₖ (1 : Matrix κ κ ℂ))) hf hc)
          (contMDiff_controlObs (Matrix.reindex e e ((1 : Matrix ι ι ℂ)
            ⊗ₖ (HR - ((arenaObs HR r : ℝ) : ℂ) • (1 : Matrix κ κ ℂ)))) hb hcb) c)
        (contMDiff_sectorEnergy (contMDiff_schrodingerHamiltonian (m := ∞)
          (Matrix.reindex e e M))) hh hch) s
        ((idxArenaEquiv e (prodRay pa r), ((a₀ : AddCircle (1 : ℝ)), φ)), χ)))
    (q := χ)
    (σ := fun t => gatedSineShift (-2 * hh.deriv_periodic.lift χ.2) R
      (fun u => arenaObs Q
          (arenaKick (idxFreeU hHR (returnClock hHa hP hf b c pa a₀ φ u)) r)) t)
    (R := R) (A := -2 * hh.deriv_periodic.lift χ.2 / R) (δ := δ) (T := t) hR
    (div_pos hρ hR) hδ0
    (fun s _ _ => by
      have h := stepPointer_flow
        (contMDiff_add_const_smul
          (contMDiff_coupledEnergy (Matrix.reindex e e (Ha ⊗ₖ (1 : Matrix κ κ ℂ)))
            (Matrix.reindex e e (P ⊗ₖ (1 : Matrix κ κ ℂ))) hf hc)
          (contMDiff_controlObs (Matrix.reindex e e ((1 : Matrix ι ι ℂ)
            ⊗ₖ (HR - ((arenaObs HR r : ℝ) : ℂ) • (1 : Matrix κ κ ℂ)))) hb hcb) c)
        (contMDiff_sectorEnergy (contMDiff_schrodingerHamiltonian (m := ∞)
          (Matrix.reindex e e M))) hh hch
        ((idxArenaEquiv e (prodRay pa r), ((a₀ : AddCircle (1 : ℝ)), φ)), χ) s
      rw [stepShift_released_gated e hHa hP hHR hf hb hh hc hcb hch c M Q pa r a₀ φ χ h0 hM
        s] at h
      exact h)
    (fun s hs0 hs1 => (abs_gatedSineShift_sub_swing_le hwc hR.ne' hρ.le hs0
      (fun u hu0 hu1 => ⟨hQ0 _, hwε u hu0 ((hu1.trans hs1).trans htT)⟩)).trans
      ((mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (hs1.trans htT) hε0)
        hρ.le).trans hδ))
    h₁ h₂ h₃ h₄
  exact hsw.exists_tickCount_abs_sub_le ht0

end Obs

/-! ### Where the return carrier is, in flow time -/

section Occupancy

variable {ι κ : Type*} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]
  {Ha P : Matrix ι ι ℂ} {HR : Matrix κ κ ℂ} {f b : ℝ → ℝ}

/-- ★★ **The return carrier's occupancy of the receiver's region, in flow time.** Under the
hypotheses of `released_detector_late_shift_bounds` on the event carrier, the window and the
clock: the occupancy is at most `ε'` at every flow time of `[0, t₁]` and at least `q'` at
every flow time of `[u₂, t]`. -/
theorem released_return_occupancy (hHa : Ha.IsHermitian) (hP : P.IsHermitian)
    (hHR : HR.IsHermitian) (hf : Function.Periodic f 1) (hbc : Continuous b) {c : ℝ}
    (hc0 : 0 ≤ c) {Q : Matrix κ κ ℂ} (pa : GenArena ι) (r : GenArena κ) {a₀ δ lo hi : ℝ}
    (hb0 : ∀ x, 0 ≤ b x) (hb1 : ∀ x, b x ≤ 1) (hbz : ∀ x, a₀ ≤ x → x ≤ a₀ + δ → b x = 0)
    (hbo : ∀ x, a₀ + lo ≤ x → x ≤ a₀ + hi → b x = 1) {φ : AddCircle (1 : ℝ)}
    (hκ : 0 ≤ -2 * hf.deriv_periodic.lift φ)
    {s₁ s₂ s₃ t₁ u₂ t τ₁ τ₂ τ₃ ε q ε' q' : ℝ} (hs₁ : 0 ≤ s₁) (hs₂ : 0 ≤ s₂)
    (hs₂₃ : s₂ ≤ s₃) (hs₃u : s₃ ≤ u₂) (hs₁u : s₁ ≤ u₂) (hs₁t : s₁ ≤ t₁) (ht₁t : t₁ ≤ t)
    (hP0 : ∀ s, 0 ≤ s → s ≤ t →
      0 ≤ arenaObs P (arenaKick (idxCarrierU hHa hP hf φ s) pa))
    (hP1 : ∀ s, 0 ≤ s → s ≤ t →
      arenaObs P (arenaKick (idxCarrierU hHa hP hf φ s) pa) ≤ 1)
    (hPε : ∀ s, 0 ≤ s → s ≤ s₁ →
      arenaObs P (arenaKick (idxCarrierU hHa hP hf φ s) pa) ≤ ε)
    (hPq : ∀ s, s₂ ≤ s → s ≤ s₃ →
      q ≤ arenaObs P (arenaKick (idxCarrierU hHa hP hf φ s) pa))
    (hδ : -2 * hf.deriv_periodic.lift φ * (ε * s₁) ≤ δ)
    (hlo : lo ≤ -2 * hf.deriv_periodic.lift φ * (q * (s₃ - s₂)))
    (hhi : -2 * hf.deriv_periodic.lift φ * t ≤ hi)
    (hQε : ∀ τ, 0 ≤ τ → τ ≤ τ₁ → arenaObs Q (arenaKick (idxFreeU hHR τ) r) ≤ ε')
    (hQq : ∀ τ, τ₂ ≤ τ → τ ≤ τ₃ → q' ≤ arenaObs Q (arenaKick (idxFreeU hHR τ) r))
    (hτ₁ : c * (t₁ - s₁) ≤ τ₁) (hτ₂ : τ₂ ≤ c * (u₂ - s₃)) (hτ₃ : c * (t - s₁) ≤ τ₃) :
    (∀ u, 0 ≤ u → u ≤ t₁ → arenaObs Q
        (arenaKick (idxFreeU hHR (returnClock hHa hP hf b c pa a₀ φ u)) r) ≤ ε')
      ∧ ∀ u, u₂ ≤ u → u ≤ t → q' ≤ arenaObs Q
        (arenaKick (idxFreeU hHR (returnClock hHa hP hf b c pa a₀ φ u)) r) := by
  have ht₁ : 0 ≤ t₁ := hs₁.trans hs₁t
  have ht : 0 ≤ t := ht₁.trans ht₁t
  have hs₁t' : s₁ ≤ t := hs₁t.trans ht₁t
  have hε0 : 0 ≤ ε := (hP0 0 le_rfl ht).trans (hPε 0 le_rfl hs₁)
  have hτ₁0 : 0 ≤ τ₁ := (mul_nonneg hc0 (sub_nonneg.2 hs₁t)).trans hτ₁
  refine ⟨fun u hu0 hu1 => hQε _ (returnClock_nonneg hHa hP hf hb0 hc0 pa a₀ φ hu0) ?_,
    fun u hu2 hut => hQq _ ?_ ?_⟩
  · rcases le_total u s₁ with hus | hsu
    · have hle := returnClock_le_of_obs_le hHa hP hf hκ hbc hb1 hc0 hbz (pa := pa) hu0
        (le_refl u) (fun s hs hsu => hP0 s hs (hsu.trans (hus.trans hs₁t')))
        (fun s hs hsu => hPε s hs (hsu.trans hus))
        ((mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hus hε0) hκ).trans hδ)
      rw [sub_self, mul_zero] at hle
      exact hle.trans hτ₁0
    · exact (returnClock_le_of_obs_le hHa hP hf hκ hbc hb1 hc0 hbz hs₁ hsu
        (fun s hs hss => hP0 s hs (hss.trans hs₁t')) hPε hδ).trans
        ((mul_le_mul_of_nonneg_left (by linarith) hc0).trans hτ₁)
  · exact hτ₂.trans ((mul_le_mul_of_nonneg_left (by linarith) hc0).trans
      (le_returnClock_of_dwell hHa hP hf hκ hbc hb0 hc0 hbo hs₂ hs₂₃ (hs₃u.trans hu2)
        (fun s hs hsu => hP0 s hs (hsu.trans hut))
        (fun s hs hsu => hP1 s hs (hsu.trans hut)) hPq hlo
        ((mul_le_mul_of_nonneg_left hut hκ).trans hhi)))
  · exact (returnClock_le_of_obs_le hHa hP hf hκ hbc hb1 hc0 hbz hs₁ (hs₁u.trans hu2)
      (fun s hs hss => hP0 s hs (hss.trans hs₁t')) hPε hδ).trans
      ((mul_le_mul_of_nonneg_left (by linarith) hc0).trans hτ₃)

/-- ★★ **The return carrier's occupancy in the control.** With the event's occupancy `0` up to
`t` and the window shut at the event pointer's start, the return carrier's occupancy of the
receiver's region at every flow time of `[0, t]` is what it is at its start. -/
theorem released_return_idle_occupancy (hHa : Ha.IsHermitian) (hP : P.IsHermitian)
    (hHR : HR.IsHermitian) (hf : Function.Periodic f 1) (hbc : Continuous b) {c : ℝ}
    (hc0 : 0 ≤ c) {Q : Matrix κ κ ℂ} (pa : GenArena ι) (r : GenArena κ) {a₀ : ℝ}
    (hb0 : ∀ x, 0 ≤ b x) (hb1 : ∀ x, b x ≤ 1) (hba : b a₀ = 0) {φ : AddCircle (1 : ℝ)}
    (hκ : 0 ≤ -2 * hf.deriv_periodic.lift φ) {t ε' : ℝ}
    (hz : ∀ s, 0 ≤ s → s ≤ t →
      arenaObs P (arenaKick (idxCarrierU hHa hP hf φ s) pa) = 0)
    (hQε : arenaObs Q (arenaKick (idxFreeU hHR 0) r) ≤ ε') :
    ∀ u, 0 ≤ u → u ≤ t → arenaObs Q
      (arenaKick (idxFreeU hHR (returnClock hHa hP hf b c pa a₀ φ u)) r) ≤ ε' := by
  have hbz : ∀ x, a₀ ≤ x → x ≤ a₀ + 0 → b x = 0 := fun x h1 h2 => by
    have hx : x = a₀ := by linarith
    rw [hx]
    exact hba
  intro u hu0 hut
  have hle := returnClock_le_of_obs_le hHa hP hf hκ hbc hb1 hc0 hbz (ε := 0) hu0 le_rfl
    (fun s hs hsu => (hz s hs (hsu.trans hut)).ge)
    (fun s hs hsu => (hz s hs (hsu.trans hut)).le) (by simp)
  rw [sub_self, mul_zero] at hle
  have h0 : returnClock hHa hP hf b c pa a₀ φ u = 0 :=
    le_antisymm hle (returnClock_nonneg hHa hP hf hb0 hc0 pa a₀ φ hu0)
  rw [h0]
  exact hQε

end Occupancy

/-! ### The gated pointer of a clock beside the event carrier -/

section Clock

variable {ι κc κ : Type*} [Fintype ι] [DecidableEq ι] [Fintype κc] [DecidableEq κc]
  [Fintype κ] [DecidableEq κ] {Ha P : Matrix ι ι ℂ} {Hc Yc : Matrix κc κc ℂ}
  {HR : Matrix κ κ ℂ} {f b h : ℝ → ℝ} {N : ℕ}

/-- **The gate of the clock's pointer**: the clock's observable `Y`, times "the return
carrier is not on `Q`", with the identity on the event carrier. -/
def clockGateObs (ι : Type*) [DecidableEq ι] (Yc : Matrix κc κc ℂ)
    (Q : Matrix κ κ ℂ) : Matrix ((ι × κc) × κ) ((ι × κc) × κ) ℂ :=
  ((1 : Matrix ι ι ℂ) ⊗ₖ Yc) ⊗ₖ ((1 : Matrix κ κ ℂ) - Q)

variable (e : (ι × κc) × κ ≃ Fin (N + 1))

/-- ★★ **The gated pointer's displacement.** A clock with `⟨Y⟩ = sin(R u)` along its free run
is carried beside the event carrier. On a fibre where the added pointer's profile vanishes,
from a product ray, the pointer's displacement is `ρ ∫₀ᵗ sin(R u)(1 − w(u)) du`, with
`ρ = −2 h'(χ₂)` and `w` the return carrier's occupancy of `Q` at the released clock. -/
theorem stepShift_released_clock (hHa : Ha.IsHermitian) (hP : P.IsHermitian)
    (hHc : Hc.IsHermitian) (hYc : Yc.IsHermitian) (hHR : HR.IsHermitian)
    (hf : Function.Periodic f 1) (hb : Function.Periodic b 1) (hh : Function.Periodic h 1)
    (hc : ContDiff ℝ ∞ f) (hcb : ContDiff ℝ ∞ b) (hch : ContDiff ℝ ∞ h) (c : ℝ)
    (Q : Matrix κ κ ℂ) (pa : GenArena ι) (qc : GenArena κc) (r : GenArena κ)
    (a₀ : ℝ) (φ : AddCircle (1 : ℝ)) (χ : KTorus) (h0 : hh.lift χ.2 = 0) {R : ℝ}
    (hY : ∀ u, arenaObs Yc (arenaKick (idxFreeU hHc u) qc) = Real.sin (R * u)) (t : ℝ) :
    stepShift
        (contMDiff_add_const_smul
          (contMDiff_coupledEnergy
            (Matrix.reindex e e ((Ha ⊗ₖ (1 : Matrix κc κc ℂ) + (1 : Matrix ι ι ℂ) ⊗ₖ Hc)
              ⊗ₖ (1 : Matrix κ κ ℂ)))
            (Matrix.reindex e e ((P ⊗ₖ (1 : Matrix κc κc ℂ)) ⊗ₖ (1 : Matrix κ κ ℂ))) hf hc)
          (contMDiff_controlObs (Matrix.reindex e e ((1 : Matrix (ι × κc) (ι × κc) ℂ)
            ⊗ₖ (HR - ((arenaObs HR r : ℝ) : ℂ) • (1 : Matrix κ κ ℂ)))) hb hcb) c)
        (contMDiff_sectorEnergy (contMDiff_schrodingerHamiltonian (m := ∞)
          (Matrix.reindex e e (clockGateObs ι Yc Q)))) hh hch
        ((idxArenaEquiv e (prodRay (prodRay pa qc) r), ((a₀ : AddCircle (1 : ℝ)), φ)), χ) t
      = gatedSineShift (-2 * hh.deriv_periodic.lift χ.2) R
        (fun u => arenaObs Q
          (arenaKick (idxFreeU hHR (returnClock hHa hP hf b c pa a₀ φ u)) r)) t := by
  have hi : ∀ u : ℝ, arenaObs (clockGateObs ι Yc Q)
      (prodRay (arenaKick (idxCarrierU (kronecker_add_isHermitian hHa hHc)
          (kronecker_isHermitian hP
            (Matrix.isHermitian_one : (1 : Matrix κc κc ℂ).IsHermitian)) hf φ u)
          (prodRay pa qc))
        (arenaKick (idxFreeU hHR (returnClock (kronecker_add_isHermitian hHa hHc)
          (kronecker_isHermitian hP
            (Matrix.isHermitian_one : (1 : Matrix κc κc ℂ).IsHermitian)) hf b c
          (prodRay pa qc) a₀ φ u)) r))
      = Real.sin (R * u) * (1 - arenaObs Q
          (arenaKick (idxFreeU hHR (returnClock hHa hP hf b c pa a₀ φ u)) r)) := fun u => by
    rw [arenaKick_idxCarrierU_kronecker_add_prodRay hHa hP hHc,
      returnClock_kronecker_add hHa hP hHc, clockGateObs,
      arenaObs_kronecker (kronecker_isHermitian Matrix.isHermitian_one hYc),
      arenaObs_one_kronecker, hY, arenaObs_one_sub]
  rw [stepShift_released_obs e (kronecker_add_isHermitian hHa hHc)
    (kronecker_isHermitian hP (Matrix.isHermitian_one : (1 : Matrix κc κc ℂ).IsHermitian))
    hHR hf hb hh hc hcb hch c (clockGateObs ι Yc Q) (prodRay pa qc) r a₀ φ χ h0 t]
  unfold gatedSineShift
  simp only [hi]
  rw [intervalIntegral.integral_const_mul]
  ring

set_option synthInstance.maxSize 1024 in
/-- ★★★ **The reading of the clock's gated pointer.** A clock with `⟨Y⟩ = sin(R u)` beside the
event carrier; the added pointer coupled to `clockGateObs`, on a fibre where its profile
vanishes, with rate `ρ = −2 h'(χ₂) > 0`, from a product ray; `0 ≤ ⟨Q⟩ ≤ 1` at every ray. If
the return carrier's occupancy of `Q` is at most `ε'` up to `t_a` and at least `q'` on
`[t_b, t_c]`, with `ρ ε' t_a ≤ δ`, the four conditions of a swing of amplitude `ρ/R` from
the pointer's angle, and `ρ (1 − q')(t_c − t_b) ≤ 1/6`: at every flow time of `[t_b, t_c]`
the pointer has a count `N`, and `|2π N − R t_a| ≤ 2π (3ρ (t_b − t_a) + 7/2)`. -/
theorem released_clock_gated_count (hHa : Ha.IsHermitian) (hP : P.IsHermitian)
    (hHc : Hc.IsHermitian) (hYc : Yc.IsHermitian) (hHR : HR.IsHermitian)
    (hf : Function.Periodic f 1) (hb : Function.Periodic b 1) (hh : Function.Periodic h 1)
    (hc : ContDiff ℝ ∞ f) (hcb : ContDiff ℝ ∞ b) (hch : ContDiff ℝ ∞ h) (c : ℝ)
    (Q : Matrix κ κ ℂ)
    (hQ0 : ∀ p : GenArena κ, 0 ≤ arenaObs Q p) (hQ1 : ∀ p : GenArena κ, arenaObs Q p ≤ 1)
    (pa : GenArena ι) (qc : GenArena κc) (r : GenArena κ)
    (a₀ : ℝ) (φ : AddCircle (1 : ℝ)) {χ : KTorus} (h0 : hh.lift χ.2 = 0) {R : ℝ}
    (hR : 0 < R) (hρ : 0 < -2 * hh.deriv_periodic.lift χ.2)
    (hY : ∀ u, arenaObs Yc (arenaKick (idxFreeU hHc u) qc) = Real.sin (R * u))
    {ta tb tc ε' q' δ : ℝ} (hta : 0 ≤ ta) (hab : ta ≤ tb) (hbt : tb ≤ tc)
    (hwε : ∀ u, 0 ≤ u → u ≤ ta → arenaObs Q
      (arenaKick (idxFreeU hHR (returnClock hHa hP hf b c pa a₀ φ u)) r) ≤ ε')
    (hwq : ∀ u, tb ≤ u → u ≤ tc → q' ≤ arenaObs Q
      (arenaKick (idxFreeU hHR (returnClock hHa hP hf b c pa a₀ φ u)) r))
    (hδ : -2 * hh.deriv_periodic.lift χ.2 * (ε' * ta) ≤ δ)
    (h₁ : δ < rep χ.1) (h₂ : rep χ.1 + δ ≤ 1 / 6)
    (h₃ : 1 / 3 < rep χ.1 + 2 * (-2 * hh.deriv_periodic.lift χ.2 / R) - δ)
    (h₄ : rep χ.1 + 2 * (-2 * hh.deriv_periodic.lift χ.2 / R) + δ ≤ 5 / 6)
    (hcl : -2 * hh.deriv_periodic.lift χ.2 * ((1 - q') * (tc - tb)) ≤ 1 / 6) :
    ∀ t, tb ≤ t → t ≤ tc → ∃ n : ℕ,
      IsTickCount {y : KSigma (N + 1) × KTorus | y.2 ∈ readyArc 2}
          {y : KSigma (N + 1) × KTorus | y.2 ∈ displayArc}
          (fun s => (stepForm_isSymplectic (arenaForm_isSymplectic N)).hamiltonianFlow
        (contMDiff_stepEnergy
          (contMDiff_add_const_smul
          (contMDiff_coupledEnergy
            (Matrix.reindex e e ((Ha ⊗ₖ (1 : Matrix κc κc ℂ) + (1 : Matrix ι ι ℂ) ⊗ₖ Hc)
              ⊗ₖ (1 : Matrix κ κ ℂ)))
            (Matrix.reindex e e ((P ⊗ₖ (1 : Matrix κc κc ℂ)) ⊗ₖ (1 : Matrix κ κ ℂ))) hf hc)
          (contMDiff_controlObs (Matrix.reindex e e ((1 : Matrix (ι × κc) (ι × κc) ℂ)
            ⊗ₖ (HR - ((arenaObs HR r : ℝ) : ℂ) • (1 : Matrix κ κ ℂ)))) hb hcb) c)
        (contMDiff_sectorEnergy (contMDiff_schrodingerHamiltonian (m := ∞)
          (Matrix.reindex e e (clockGateObs ι Yc Q)))) hh hch) s
        ((idxArenaEquiv e (prodRay (prodRay pa qc) r), ((a₀ : AddCircle (1 : ℝ)), φ)), χ)) t n
        ∧ |(n : ℝ) * (2 * Real.pi) - R * ta|
          ≤ 2 * Real.pi * (3 * (-2 * hh.deriv_periodic.lift χ.2) * (tb - ta) + 7 / 2) := by
  have hM : ∀ u : ℝ, arenaObs (clockGateObs ι Yc Q)
      (prodRay (arenaKick (idxCarrierU (kronecker_add_isHermitian hHa hHc)
          (kronecker_isHermitian hP
            (Matrix.isHermitian_one : (1 : Matrix κc κc ℂ).IsHermitian)) hf φ u)
          (prodRay pa qc))
        (arenaKick (idxFreeU hHR (returnClock (kronecker_add_isHermitian hHa hHc)
          (kronecker_isHermitian hP
            (Matrix.isHermitian_one : (1 : Matrix κc κc ℂ).IsHermitian)) hf b c
          (prodRay pa qc) a₀ φ u)) r))
      = Real.sin (R * u) * (1 - arenaObs Q
          (arenaKick (idxFreeU hHR (returnClock (kronecker_add_isHermitian hHa hHc)
            (kronecker_isHermitian hP
              (Matrix.isHermitian_one : (1 : Matrix κc κc ℂ).IsHermitian)) hf b c
            (prodRay pa qc) a₀ φ u)) r)) := fun u => by
    rw [arenaKick_idxCarrierU_kronecker_add_prodRay hHa hP hHc, clockGateObs,
      arenaObs_kronecker (kronecker_isHermitian Matrix.isHermitian_one hYc),
      arenaObs_one_kronecker, hY, arenaObs_one_sub]
  exact released_obs_gated_count e (kronecker_add_isHermitian hHa hHc)
    (kronecker_isHermitian hP (Matrix.isHermitian_one : (1 : Matrix κc κc ℂ).IsHermitian))
    hHR hf hb hh hc hcb hch c (clockGateObs ι Yc Q) Q hQ0 hQ1 (prodRay pa qc) r a₀ φ h0 hR hρ
    hM hta hab hbt
    (fun u h1 h2 => by rw [returnClock_kronecker_add hHa hP hHc]; exact hwε u h1 h2)
    (fun u h1 h2 => by rw [returnClock_kronecker_add hHa hP hHc]; exact hwq u h1 h2)
    hδ h₁ h₂ h₃ h₄ hcl

set_option synthInstance.maxSize 1024 in
/-- ★★★ **The clock's pointer in the control.** The same arena and start. If the return
carrier's occupancy of `Q` is at most `ε'` at every flow time of `[0, T]`, with
`ρ ε' T ≤ δ` and the four conditions of a swing: at every flow time `t` of `[0, T]` the
pointer has a count `N` with `|2π N − R t| ≤ 2π`. The gate has not closed and the clock is
still read. -/
theorem released_clock_idle_count (hHa : Ha.IsHermitian) (hP : P.IsHermitian)
    (hHc : Hc.IsHermitian) (hYc : Yc.IsHermitian) (hHR : HR.IsHermitian)
    (hf : Function.Periodic f 1) (hb : Function.Periodic b 1) (hh : Function.Periodic h 1)
    (hc : ContDiff ℝ ∞ f) (hcb : ContDiff ℝ ∞ b) (hch : ContDiff ℝ ∞ h) (c : ℝ)
    (Q : Matrix κ κ ℂ)
    (hQ0 : ∀ p : GenArena κ, 0 ≤ arenaObs Q p)
    (pa : GenArena ι) (qc : GenArena κc) (r : GenArena κ)
    (a₀ : ℝ) (φ : AddCircle (1 : ℝ)) {χ : KTorus} (h0 : hh.lift χ.2 = 0) {R : ℝ}
    (hR : 0 < R) (hρ : 0 < -2 * hh.deriv_periodic.lift χ.2)
    (hY : ∀ u, arenaObs Yc (arenaKick (idxFreeU hHc u) qc) = Real.sin (R * u))
    {T ε' δ : ℝ} (hT : 0 ≤ T)
    (hwε : ∀ u, 0 ≤ u → u ≤ T → arenaObs Q
      (arenaKick (idxFreeU hHR (returnClock hHa hP hf b c pa a₀ φ u)) r) ≤ ε')
    (hδ : -2 * hh.deriv_periodic.lift χ.2 * (ε' * T) ≤ δ)
    (h₁ : δ < rep χ.1) (h₂ : rep χ.1 + δ ≤ 1 / 6)
    (h₃ : 1 / 3 < rep χ.1 + 2 * (-2 * hh.deriv_periodic.lift χ.2 / R) - δ)
    (h₄ : rep χ.1 + 2 * (-2 * hh.deriv_periodic.lift χ.2 / R) + δ ≤ 5 / 6) :
    ∀ t, 0 ≤ t → t ≤ T → ∃ n : ℕ,
      IsTickCount {y : KSigma (N + 1) × KTorus | y.2 ∈ readyArc 2}
          {y : KSigma (N + 1) × KTorus | y.2 ∈ displayArc}
          (fun s => (stepForm_isSymplectic (arenaForm_isSymplectic N)).hamiltonianFlow
        (contMDiff_stepEnergy
          (contMDiff_add_const_smul
          (contMDiff_coupledEnergy
            (Matrix.reindex e e ((Ha ⊗ₖ (1 : Matrix κc κc ℂ) + (1 : Matrix ι ι ℂ) ⊗ₖ Hc)
              ⊗ₖ (1 : Matrix κ κ ℂ)))
            (Matrix.reindex e e ((P ⊗ₖ (1 : Matrix κc κc ℂ)) ⊗ₖ (1 : Matrix κ κ ℂ))) hf hc)
          (contMDiff_controlObs (Matrix.reindex e e ((1 : Matrix (ι × κc) (ι × κc) ℂ)
            ⊗ₖ (HR - ((arenaObs HR r : ℝ) : ℂ) • (1 : Matrix κ κ ℂ)))) hb hcb) c)
        (contMDiff_sectorEnergy (contMDiff_schrodingerHamiltonian (m := ∞)
          (Matrix.reindex e e (clockGateObs ι Yc Q)))) hh hch) s
        ((idxArenaEquiv e (prodRay (prodRay pa qc) r), ((a₀ : AddCircle (1 : ℝ)), φ)), χ)) t n
        ∧ |(n : ℝ) * (2 * Real.pi) - R * t| ≤ 2 * Real.pi := by
  have hM : ∀ u : ℝ, arenaObs (clockGateObs ι Yc Q)
      (prodRay (arenaKick (idxCarrierU (kronecker_add_isHermitian hHa hHc)
          (kronecker_isHermitian hP
            (Matrix.isHermitian_one : (1 : Matrix κc κc ℂ).IsHermitian)) hf φ u)
          (prodRay pa qc))
        (arenaKick (idxFreeU hHR (returnClock (kronecker_add_isHermitian hHa hHc)
          (kronecker_isHermitian hP
            (Matrix.isHermitian_one : (1 : Matrix κc κc ℂ).IsHermitian)) hf b c
          (prodRay pa qc) a₀ φ u)) r))
      = Real.sin (R * u) * (1 - arenaObs Q
          (arenaKick (idxFreeU hHR (returnClock (kronecker_add_isHermitian hHa hHc)
            (kronecker_isHermitian hP
              (Matrix.isHermitian_one : (1 : Matrix κc κc ℂ).IsHermitian)) hf b c
            (prodRay pa qc) a₀ φ u)) r)) := fun u => by
    rw [arenaKick_idxCarrierU_kronecker_add_prodRay hHa hP hHc, clockGateObs,
      arenaObs_kronecker (kronecker_isHermitian Matrix.isHermitian_one hYc),
      arenaObs_one_kronecker, hY, arenaObs_one_sub]
  exact released_obs_idle_count e (kronecker_add_isHermitian hHa hHc)
    (kronecker_isHermitian hP (Matrix.isHermitian_one : (1 : Matrix κc κc ℂ).IsHermitian))
    hHR hf hb hh hc hcb hch c (clockGateObs ι Yc Q) Q hQ0 (prodRay pa qc) r a₀ φ h0 hR hρ
    hM hT
    (fun u h1 h2 => by rw [returnClock_kronecker_add hHa hP hHc]; exact hwε u h1 h2)
    hδ h₁ h₂ h₃ h₄

end Clock

/-! ### A two-level clock -/

section TickClock

/-- **The two-level clock's Hamiltonian**: the levels `0` and `R`. -/
def tickClockH (R : ℝ) : Matrix (Fin 2) (Fin 2) ℂ := Matrix.diagonal ![0, (R : ℂ)]

/-- **The clock's observable**: the quadrature `−σ_y` of the coherence between the levels. -/
def tickClockY : Matrix (Fin 2) (Fin 2) ℂ := !![0, Complex.I; -Complex.I, 0]

/-- **The clock's prepared vector**: the equal superposition of the two levels. -/
def tickClockVec : EuclideanSpace ℂ (Fin 2) := !₂[1, 1]

theorem tickClockH_isHermitian (R : ℝ) : (tickClockH R).IsHermitian := by
  refine Matrix.isHermitian_diagonal_of_self_adjoint _ ?_
  funext i
  fin_cases i <;> simp

theorem tickClockY_isHermitian : tickClockY.IsHermitian := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [tickClockY, Matrix.conjTranspose_apply]

theorem tickClockVec_ne_zero : tickClockVec ≠ 0 := fun h => by
  have := congrArg (fun v : EuclideanSpace ℂ (Fin 2) => v 0) h
  simp [tickClockVec] at this

/-- The clock's free propagator: the upper level turns by `e^{−iRu}`. -/
theorem idxFreeU_tickClockH_val (R u : ℝ) :
    (idxFreeU (tickClockH_isHermitian R) u).val
      = Matrix.diagonal ![1, Complex.exp (-(Complex.I * ((R : ℂ) * (u : ℂ))))] := by
  rw [idxFreeU_val, tickClockH, ← Matrix.diagonal_smul, ← Matrix.diagonal_smul,
    Matrix.exp_diagonal]
  congr 1
  funext i
  fin_cases i
  · simp [Pi.coe_exp]
  · simp [Pi.coe_exp, ← Complex.exp_eq_exp_ℂ]
    congr 1
    ring

/-- ★ **The clock's reading is a sine**: `⟨Y⟩ = sin(R u)` along its free run from the equal
superposition. -/
theorem arenaObs_tickClockY (R u : ℝ) :
    arenaObs tickClockY (arenaKick (idxFreeU (tickClockH_isHermitian R) u)
      (Projectivization.mk ℂ tickClockVec tickClockVec_ne_zero)) = Real.sin (R * u) := by
  have hU : ((idxFreeU (tickClockH_isHermitian R) u).val)ᴴ
      * (idxFreeU (tickClockH_isHermitian R) u).val = 1 := by
    have hmem := (idxFreeU (tickClockH_isHermitian R) u).property
    rwa [Matrix.mem_unitaryGroup_iff', Matrix.star_eq_conjTranspose] at hmem
  rw [arenaKick_mk _ tickClockVec_ne_zero, arenaObs_mk_eq_inner,
    Matrix.norm_toEuclideanLin_of_isom hU tickClockVec]
  have hn : ‖tickClockVec‖ ^ 2 = 2 := by
    rw [EuclideanSpace.norm_sq_eq]
    simp [tickClockVec]
    norm_num
  rw [hn, PiLp.inner_apply, Fin.sum_univ_two]
  simp only [toEuclideanLin_coord, idxFreeU_tickClockH_val]
  simp [tickClockY, tickClockVec, Matrix.mulVec, dotProduct, Fin.sum_univ_two,
    Matrix.diagonal_apply, Complex.exp_re, Complex.exp_im]

end TickClock

/-! ### The numbers of the reading -/

/-- The end of the reading window, for `a = m²`, `b = n²`, the margin `1/κ` and
`7 (a + b) ≤ 3 κ b`. With `t_c = 1250 a (π/2 − 1/κ) + 1250 b (3π/2 − 1/κ)`: it is not before
`t_b = 1250 (a + b)(π/2 + 2/κ)`, at most `1250 (a + b) · 3π/2`, at most `1250 (a + b) π`
after `t_b`, and not before the event's start. -/
theorem releasedReading_times {a b κ : ℝ} (ha : 0 < a) (hb : 0 < b) (hκ : 2 ≤ κ)
    (h : 7 * (a + b) ≤ 3 * κ * b) :
    1250 * (a + b) * (Real.pi / 2 + 2 / κ)
        ≤ 1250 * a * (Real.pi / 2 - 1 / κ) + 1250 * b * (3 * Real.pi / 2 - 1 / κ)
      ∧ 1250 * a * (Real.pi / 2 - 1 / κ) + 1250 * b * (3 * Real.pi / 2 - 1 / κ)
        ≤ 1250 * (a + b) * (3 * Real.pi / 2)
      ∧ 1250 * a * (Real.pi / 2 - 1 / κ) + 1250 * b * (3 * Real.pi / 2 - 1 / κ)
          - 1250 * (a + b) * (Real.pi / 2 + 2 / κ) ≤ 1250 * (a + b) * Real.pi
      ∧ 1250 * a * (Real.pi / 2 - 1 / κ)
        ≤ 1250 * a * (Real.pi / 2 - 1 / κ) + 1250 * b * (3 * Real.pi / 2 - 1 / κ) := by
  have hk0 : 0 < κ := by linarith
  have hπ1 := Real.pi_gt_d2
  have hx0 : 0 < 1 / κ := by positivity
  have hx1 : 1 / κ ≤ 1 / 2 := one_div_le_one_div_of_le (by norm_num) hκ
  have h2x : 2 / κ = 2 * (1 / κ) := by ring
  have hmx : 7 * (a * (1 / κ) + b * (1 / κ)) ≤ 3 * b := by
    have h1 := mul_le_mul_of_nonneg_right h hx0.le
    have e1 : 3 * κ * b * (1 / κ) = 3 * b := by
      field_simp
    rw [e1] at h1
    linarith
  rw [h2x]
  generalize 1 / κ = x at hx0 hx1 hmx ⊢
  have haπ1 : 3.14 * a < a * Real.pi := by nlinarith
  have hbπ1 : 3.14 * b < b * Real.pi := by nlinarith
  have hax0 : 0 < a * x := mul_pos ha hx0
  have hax1 : a * x ≤ a / 2 := by nlinarith
  have hbx0 : 0 < b * x := mul_pos hb hx0
  have hbx1 : b * x ≤ b / 2 := by nlinarith
  refine ⟨?_, ?_, ?_, ?_⟩ <;> nlinarith

/-- The clock's pointer, with the rate `ρ = κ/(1000 S)` and the clock's splitting
`R = κ/(250 S)`, `S = a + b`: the error of the swing up to the first time is at most `1/50`,
the amplitude `ρ/R` is `1/4`, the pointer moves at most `1/6` in the reading window and its
error up to the window's end is at most `3/50`; `3ρ (t_b − t_a) = 45/4`, and `R t_a` is
`R · 625π S − 5`. -/
theorem releasedReading_numbers {a b κ : ℝ} (ha : 0 < a) (hb : 0 < b) (hκ : 2 ≤ κ)
    (h : 7 * (a + b) ≤ 3 * κ * b) :
    κ / (1000 * (a + b)) * (1 / (100 * κ) * (1250 * (a + b) * (Real.pi / 2 - 1 / κ)))
        ≤ 1 / 50
      ∧ κ / (1000 * (a + b)) / (κ / (250 * (a + b))) = 1 / 4
      ∧ κ / (1000 * (a + b)) * ((1 - (1 - 1 / (100 * κ)))
          * (1250 * a * (Real.pi / 2 - 1 / κ) + 1250 * b * (3 * Real.pi / 2 - 1 / κ)
            - 1250 * (a + b) * (Real.pi / 2 + 2 / κ))) ≤ 1 / 6
      ∧ κ / (1000 * (a + b)) * (1 / (100 * κ)
          * (1250 * a * (Real.pi / 2 - 1 / κ) + 1250 * b * (3 * Real.pi / 2 - 1 / κ)))
        ≤ 3 / 50
      ∧ 3 * (κ / (1000 * (a + b))) * (1250 * (a + b) * (Real.pi / 2 + 2 / κ)
          - 1250 * (a + b) * (Real.pi / 2 - 1 / κ)) = 45 / 4
      ∧ κ / (250 * (a + b)) * (1250 * (a + b) * (Real.pi / 2 - 1 / κ))
        = κ / (250 * (a + b)) * (625 * Real.pi * (a + b)) - 5 := by
  have hk0 : 0 < κ := by linarith
  have hS : 0 < a + b := by linarith
  have hπ1 := Real.pi_gt_d2
  have hπ2 := Real.pi_lt_d2
  have hx0 : 0 < 1 / κ := by positivity
  have hy0 : 0 ≤ 1 / (100 * κ) := by positivity
  have hρ0 : 0 ≤ κ / (1000 * (a + b)) := by positivity
  obtain ⟨-, V2, V3, -⟩ := releasedReading_times ha hb hκ h
  have e1 : κ / (1000 * (a + b)) * (1 / (100 * κ) * (1250 * (a + b) * (Real.pi / 2 - 1 / κ)))
      = (Real.pi / 2 - 1 / κ) / 80 := by
    field_simp
    ring
  have e3 : κ / (1000 * (a + b)) * (1 / (100 * κ) * (1250 * (a + b) * Real.pi))
      = Real.pi / 80 := by
    field_simp
    ring
  have e4 : κ / (1000 * (a + b)) * (1 / (100 * κ) * (1250 * (a + b) * (3 * Real.pi / 2)))
      = 3 * Real.pi / 160 := by
    field_simp
    ring
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [e1]
    linarith
  · field_simp
    norm_num
  · rw [sub_sub_cancel]
    refine (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left V3 hy0) hρ0).trans ?_
    rw [e3]
    linarith
  · refine (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left V2 hy0) hρ0).trans ?_
    rw [e4]
    linarith
  · field_simp
    ring
  · field_simp
    ring

/-- The event pointer's rate up to the end of the reading window: at most `4/5`. -/
theorem releasedReading_gate {a b κ : ℝ} (ha : 0 < a) (hb : 0 < b) (hκ : 2 ≤ κ)
    (h : 7 * (a + b) ≤ 3 * κ * b) :
    1 / (7500 * (a + b))
        * (1250 * a * (Real.pi / 2 - 1 / κ) + 1250 * b * (3 * Real.pi / 2 - 1 / κ))
      ≤ 4 / 5 := by
  have hS : 0 < a + b := by linarith
  have hπ2 := Real.pi_lt_d2
  obtain ⟨-, V2, -, -⟩ := releasedReading_times ha hb hκ h
  have e : 1 / (7500 * (a + b)) * (1250 * (a + b) * (3 * Real.pi / 2)) = Real.pi / 4 := by
    field_simp
    ring
  refine (mul_le_mul_of_nonneg_left V2 (by positivity)).trans ?_
  rw [e]
  linarith

/-- ★★ **The clock's reading with and without the event differ.** For `k ≥ 15` and `m ≤ n`:
the clock's phase at the end of the reading window exceeds its phase at the predicted time
`625π (m² + n²) − θ` by more than `34π`, the sum of the two errors. -/
theorem releasedReading_separated {m n k : ℕ} (hk : 15 ≤ k) (hn : 0 < n) (hmn : m ≤ n)
    (θ : ℝ) :
    ((k : ℝ) / (250 * ((m : ℝ) ^ 2 + (n : ℝ) ^ 2)))
      * (625 * Real.pi * ((m : ℝ) ^ 2 + (n : ℝ) ^ 2) - θ) + 34 * Real.pi
      < ((k : ℝ) / (250 * ((m : ℝ) ^ 2 + (n : ℝ) ^ 2)))
        * (1250 * (m : ℝ) ^ 2 * (Real.pi / 2 - 1 / (k : ℝ))
        + 1250 * (n : ℝ) ^ 2 * (3 * Real.pi / 2 - 1 / (k : ℝ)) - θ) := by
  have hkr : (15 : ℝ) ≤ k := by exact_mod_cast hk
  have hk0 : (0 : ℝ) < k := by linarith
  have hnr : (0 : ℝ) < n := by exact_mod_cast hn
  have hmnr : (m : ℝ) ≤ n := by exact_mod_cast hmn
  have hm0 : (0 : ℝ) ≤ m := Nat.cast_nonneg m
  have hb : (0 : ℝ) < (n : ℝ) ^ 2 := by positivity
  have hS : (0 : ℝ) < (m : ℝ) ^ 2 + (n : ℝ) ^ 2 := by positivity
  have hab : (m : ℝ) ^ 2 ≤ (n : ℝ) ^ 2 := pow_le_pow_left₀ hm0 hmnr 2
  have hπ1 := Real.pi_gt_d2
  have hπ0 := Real.pi_pos
  have e : ((k : ℝ) / (250 * ((m : ℝ) ^ 2 + (n : ℝ) ^ 2)))
        * (1250 * (m : ℝ) ^ 2 * (Real.pi / 2 - 1 / (k : ℝ))
        + 1250 * (n : ℝ) ^ 2 * (3 * Real.pi / 2 - 1 / (k : ℝ)) - θ)
      - ((k : ℝ) / (250 * ((m : ℝ) ^ 2 + (n : ℝ) ^ 2)))
        * (625 * Real.pi * ((m : ℝ) ^ 2 + (n : ℝ) ^ 2) - θ)
      = 5 * (k : ℝ) * Real.pi * ((n : ℝ) ^ 2 / ((m : ℝ) ^ 2 + (n : ℝ) ^ 2)) - 5 := by
    field_simp
    ring
  have hb2 : (1 : ℝ) / 2 ≤ (n : ℝ) ^ 2 / ((m : ℝ) ^ 2 + (n : ℝ) ^ 2) := by
    rw [le_div_iff₀ hS]
    linarith
  have h1 := mul_le_mul_of_nonneg_left hb2 (by positivity : (0 : ℝ) ≤ 5 * (k : ℝ) * Real.pi)
  have h2 : 15 * Real.pi ≤ (k : ℝ) * Real.pi := mul_le_mul_of_nonneg_right hkr hπ0.le
  linarith

/-! ### The instance: a two-level clock reads the arrival -/

section Instance

variable {N : ℕ}

/-- ★★ **Where the return carrier of UD-285 is, in flow time.** Its occupancy of the far half
is at most `1/(100k)` up to `1250 (m² + n²)(π/2 − 1/k) − θ` and at least `1 − 1/(100k)` from
`1250 (m² + n²)(π/2 + 2/k) − θ` to `1250 m² (π/2 − 1/k) + 1250 n² (3π/2 − 1/k) − θ`. -/
theorem released_shifted_return_occupancy {J K m n k : ℕ} (hk : 2 ≤ k) (hm : 0 < m) (hn : 0 < n)
    (hmk : 100 * k ^ 3 ≤ m) (hnk : 100 * k ^ 3 ≤ n)
    (hmn : 7 * (m ^ 2 + n ^ 2) ≤ 3 * k * n ^ 2) (hJ : 640000 * m ^ 3 ≤ J + 1)
    (hK : 640000 * n ^ 3 ≤ K + 1) {θ : ℝ} (hθ0 : 0 ≤ θ)
    (hθ1 : θ ≤ 1250 * (m : ℝ) ^ 2 * (Real.pi / 2 - 1 / (k : ℝ))) :
    (∀ u, 0 ≤ u → u ≤ (1250 * ((m : ℝ) ^ 2 + (n : ℝ) ^ 2) * (Real.pi / 2 - 1 / (k : ℝ)) - θ) →
        arenaObs (regionProj (farHalf (K + 1)))
        (arenaKick (idxFreeU (diracHam_isHermitian (L := K + 1) (fineHop n (K + 1)) 3)
          (returnClock (diracHam_isHermitian (L := J + 1) (fineHop m (J + 1)) 3)
            (regionProj_isHermitian (farHalf (J + 1)))
            (scaledTrainF_periodic (1 / (15000 * ((m : ℝ) ^ 2 + (n : ℝ) ^ 2))))
            (gateWindow (1 / 6) ((m : ℝ) ^ 2 / (375 * (k : ℝ) * ((m : ℝ) ^ 2 + (n : ℝ) ^ 2)))
          ((m : ℝ) ^ 2 / (7 * (k : ℝ) * ((m : ℝ) ^ 2 + (n : ℝ) ^ 2))) (4 / 5)) 1
            (chainRay (finePacket (L := J + 1) m θ) (finePacket_ne_zero_at hm hJ θ)) (1 / 6)
            (0 : AddCircle (1 : ℝ)) u))
          (chainRay (finePacket (L := K + 1) n 0) (finePacket_ne_zero hn hK)))
          ≤ 1 / (100 * (k : ℝ)))
      ∧ ∀ u, (1250 * ((m : ℝ) ^ 2 + (n : ℝ) ^ 2) * (Real.pi / 2 + 2 / (k : ℝ)) - θ) ≤ u →
        u ≤ (1250 * (m : ℝ) ^ 2 * (Real.pi / 2 - 1 / (k : ℝ))
        + 1250 * (n : ℝ) ^ 2 * (3 * Real.pi / 2 - 1 / (k : ℝ)) - θ) →
        1 - 1 / (100 * (k : ℝ)) ≤ arenaObs (regionProj (farHalf (K + 1)))
        (arenaKick (idxFreeU (diracHam_isHermitian (L := K + 1) (fineHop n (K + 1)) 3)
          (returnClock (diracHam_isHermitian (L := J + 1) (fineHop m (J + 1)) 3)
            (regionProj_isHermitian (farHalf (J + 1)))
            (scaledTrainF_periodic (1 / (15000 * ((m : ℝ) ^ 2 + (n : ℝ) ^ 2))))
            (gateWindow (1 / 6) ((m : ℝ) ^ 2 / (375 * (k : ℝ) * ((m : ℝ) ^ 2 + (n : ℝ) ^ 2)))
          ((m : ℝ) ^ 2 / (7 * (k : ℝ) * ((m : ℝ) ^ 2 + (n : ℝ) ^ 2))) (4 / 5)) 1
            (chainRay (finePacket (L := J + 1) m θ) (finePacket_ne_zero_at hm hJ θ)) (1 / 6)
            (0 : AddCircle (1 : ℝ)) u))
          (chainRay (finePacket (L := K + 1) n 0) (finePacket_ne_zero hn hK))) := by
  have hkr : (2 : ℝ) ≤ k := by exact_mod_cast hk
  have hk0 : (0 : ℝ) < k := by linarith
  have h2k : (0 : ℝ) < 2 / (k : ℝ) := by positivity
  have hmr : (0 : ℝ) < m := by exact_mod_cast hm
  have hnr : (0 : ℝ) < n := by exact_mod_cast hn
  have ha : (0 : ℝ) < (m : ℝ) ^ 2 := by positivity
  have hb : (0 : ℝ) < (n : ℝ) ^ 2 := by positivity
  have hS : (0 : ℝ) < (m : ℝ) ^ 2 + (n : ℝ) ^ 2 := by positivity
  have hmnr : 7 * ((m : ℝ) ^ 2 + (n : ℝ) ^ 2) ≤ 3 * (k : ℝ) * (n : ℝ) ^ 2 := by
    exact_mod_cast hmn
  have hε0 : (0 : ℝ) ≤ 1 / (100 * (k : ℝ)) := by positivity
  have hκ0 : (0 : ℝ) ≤ 1 / (7500 * ((m : ℝ) ^ 2 + (n : ℝ) ^ 2)) := by positivity
  have hH := diracHam_isHermitian (L := J + 1) (fineHop m (J + 1)) 3
  have hHR := diracHam_isHermitian (L := K + 1) (fineHop n (K + 1)) 3
  have hκe : -2 * (scaledTrainF_periodic
      (1 / (15000 * ((m : ℝ) ^ 2 + (n : ℝ) ^ 2)))).deriv_periodic.lift
      (0 : AddCircle (1 : ℝ)) = 1 / (7500 * ((m : ℝ) ^ 2 + (n : ℝ) ^ 2)) := by
    rw [scaledTrainF_deriv_lift_zero]
    field_simp
    ring
  obtain ⟨w0, w1, w2, w3, g1, g2, -⟩ := releasedLate_gate ha hb hkr
  have g3 := releasedReading_gate ha hb hkr hmnr
  obtain ⟨V1, -, -, V4⟩ := releasedReading_times ha hb hkr hmnr
  obtain ⟨o1, o2, o3, o4, o5, o6, o7, o8, o9, c1, c2, c3, -, -⟩ :=
    releasedLate_times ha hb hkr hmnr
  have h12 : 1250 * (m : ℝ) ^ 2 * (Real.pi / 2 - 1 / (k : ℝ))
      ≤ 1250 * (m : ℝ) ^ 2 * (Real.pi / 2 + 1 / (k : ℝ)) :=
    mul_le_mul_of_nonneg_left (by linarith [one_div_pos.2 hk0]) (by positivity)
  have hPh : (regionProj (farHalf (J + 1))).IsHermitian := regionProj_isHermitian _
  have hfree : ∀ s : ℝ, idxCarrierU hH hPh
      (scaledTrainF_periodic (1 / (15000 * ((m : ℝ) ^ 2 + (n : ℝ) ^ 2))))
      (0 : AddCircle (1 : ℝ)) s = idxFreeU hH s :=
    idxCarrierU_of_lift_eq_zero hH hPh _ (scaledTrainF_lift_zero _)
  exact released_return_occupancy hH hPh hHR
    (scaledTrainF_periodic (1 / (15000 * ((m : ℝ) ^ 2 + (n : ℝ) ^ 2))))
    (contDiff_gateWindow (1 / 6) ((m : ℝ) ^ 2 / (375 * (k : ℝ) * ((m : ℝ) ^ 2 + (n : ℝ) ^ 2)))
      ((m : ℝ) ^ 2 / (7 * (k : ℝ) * ((m : ℝ) ^ 2 + (n : ℝ) ^ 2))) (4 / 5)).continuous
    (c := 1) (by norm_num) (Q := regionProj (farHalf (K + 1)))
    (chainRay (finePacket (L := J + 1) m θ) (finePacket_ne_zero_at hm hJ θ))
    (chainRay (finePacket (L := K + 1) n 0) (finePacket_ne_zero hn hK))
    (a₀ := 1 / 6) (δ := ((m : ℝ) ^ 2 / (375 * (k : ℝ) * ((m : ℝ) ^ 2 + (n : ℝ) ^ 2))))
    (lo := ((m : ℝ) ^ 2 / (7 * (k : ℝ) * ((m : ℝ) ^ 2 + (n : ℝ) ^ 2)))) (hi := 4 / 5)
    (gateWindow_nonneg _ _ _ _) (gateWindow_le_one _ _ _ _)
    (fun x h1 h2 => gateWindow_eq_zero w0 w1 w2 w3 h1 h2)
    (fun x h1 h2 => gateWindow_eq_one w0 w1 w2 w3 h1 h2)
    (φ := 0) (by rw [hκe]; exact hκ0)
    (s₁ := 1250 * (m : ℝ) ^ 2 * (Real.pi / 2 - 1 / (k : ℝ)) - θ)
    (s₂ := 1250 * (m : ℝ) ^ 2 * (Real.pi / 2 + 1 / (k : ℝ)) - θ)
    (s₃ := 1250 * (m : ℝ) ^ 2 * (Real.pi / 2 + 2 / (k : ℝ)) - θ)
    (t₁ := (1250 * ((m : ℝ) ^ 2 + (n : ℝ) ^ 2) * (Real.pi / 2 - 1 / (k : ℝ)) - θ))
    (u₂ := (1250 * ((m : ℝ) ^ 2 + (n : ℝ) ^ 2) * (Real.pi / 2 + 2 / (k : ℝ)) - θ))
    (t := (1250 * (m : ℝ) ^ 2 * (Real.pi / 2 - 1 / (k : ℝ))
        + 1250 * (n : ℝ) ^ 2 * (3 * Real.pi / 2 - 1 / (k : ℝ)) - θ))
    (τ₁ := 1250 * (n : ℝ) ^ 2 * (Real.pi / 2 - 1 / (k : ℝ)))
    (τ₂ := 1250 * (n : ℝ) ^ 2 * (Real.pi / 2 + 1 / (k : ℝ)))
    (τ₃ := 1250 * (n : ℝ) ^ 2 * (3 * Real.pi / 2 - 1 / (k : ℝ)))
    (ε := 1 / (100 * (k : ℝ))) (q := 1 - 1 / (100 * (k : ℝ)))
    (ε' := 1 / (100 * (k : ℝ))) (q' := 1 - 1 / (100 * (k : ℝ)))
    (sub_nonneg.2 hθ1) (sub_nonneg.2 (hθ1.trans h12)) (sub_le_sub_right o3 θ)
    (sub_le_sub_right o4 θ) (sub_le_sub_right o5 θ) (sub_le_sub_right o6 θ)
    (sub_le_sub_right ((mul_le_mul_of_nonneg_left
      (by linarith [one_div_pos.2 hk0, h2k]) (by positivity)).trans V1) θ)
    (fun s _ _ => arenaObs_regionProj_nonneg _ _)
    (fun s _ _ => arenaObs_regionProj_le_one _ _)
    (fun s hs hs1 => by
      rw [hfree]
      exact arenaObs_farHalf_finePacket_at_le hm hJ (by omega) hmk hθ0 hs (by linarith))
    (fun s hs hs1 => by
      rw [hfree]
      exact le_arenaObs_farHalf_finePacket_at hm hJ (by omega) hmk (by linarith)
        (by linarith))
    (by
      rw [hκe]
      exact (mul_le_mul_of_nonneg_left
        (mul_le_mul_of_nonneg_left (sub_le_self _ hθ0) hε0) hκ0).trans g1)
    (by rw [hκe, sub_sub_sub_cancel_right]; exact g2)
    (by rw [hκe]; exact (mul_le_mul_of_nonneg_left (sub_le_self _ hθ0) hκ0).trans g3)
    (fun τ hτ hτ1 => arenaObs_farHalf_finePacket_le hn hK (by omega) hnk hτ hτ1)
    (fun τ hτ hτ1 => le_arenaObs_farHalf_finePacket hn hK (by omega) hnk hτ hτ1)
    (by rw [sub_sub_sub_cancel_right]; exact c1)
    (by rw [sub_sub_sub_cancel_right]; exact c2)
    (by rw [sub_sub_sub_cancel_right, add_sub_cancel_left, one_mul])

set_option synthInstance.maxSize 1024 in
/-- ★★★ **A clock reads the arrival of the released return.** The arena of UD-285 with a
two-level clock of splitting `R = k/(250 (m² + n²))` beside the event carrier, prepared in
the equal superposition; the added pointer is coupled to the clock's quadrature times "the
return carrier is not on the far half", with the profile `(k/(2000 (m² + n²))) · trainF`,
and starts at the angle `1/12` on the fibre `0`. For `k ≥ 2`, `m, n ≥ 100 k³`,
`7 (m² + n²) ≤ 3 k n²` and `0 ≤ θ ≤ 1250 m² (π/2 − 1/k)`: at every flow time `t` of the
window from `1250 (m² + n²)(π/2 + 2/k) − θ` to
`1250 m² (π/2 − 1/k) + 1250 n² (3π/2 − 1/k) − θ` there is a number `c` such that "the
clock's pointer has counted `c` at `t`" is a recorded fact of the run, and
`|2π c − R (625π (m² + n²) − θ)| ≤ 32π`. The count is the clock's phase at the event's time
plus the transit time, within sixteen ticks. -/
theorem released_clock_reading_instance {J K m n k : ℕ} (hk : 2 ≤ k) (hm : 0 < m) (hn : 0 < n)
    (hmk : 100 * k ^ 3 ≤ m) (hnk : 100 * k ^ 3 ≤ n)
    (hmn : 7 * (m ^ 2 + n ^ 2) ≤ 3 * k * n ^ 2) (hJ : 640000 * m ^ 3 ≤ J + 1)
    (hK : 640000 * n ^ 3 ≤ K + 1) {θ : ℝ} (hθ0 : 0 ≤ θ)
    (hθ1 : θ ≤ 1250 * (m : ℝ) ^ 2 * (Real.pi / 2 - 1 / (k : ℝ)))
    (e : ((ZMod (J + 1) × Fin 2) × Fin 2) × (ZMod (K + 1) × Fin 2) ≃ Fin (N + 1))
    (p₀ : CPN (N + 1)) :
    ∀ t, (1250 * ((m : ℝ) ^ 2 + (n : ℝ) ^ 2) * (Real.pi / 2 + 2 / (k : ℝ)) - θ) ≤ t →
      t ≤ (1250 * (m : ℝ) ^ 2 * (Real.pi / 2 - 1 / (k : ℝ))
        + 1250 * (n : ℝ) ^ 2 * (3 * Real.pi / 2 - 1 / (k : ℝ)) - θ) →
      ∃ c : ℕ, (((idxArenaEquiv e (prodRay (prodRay
            (chainRay (finePacket (L := J + 1) m θ) (finePacket_ne_zero_at hm hJ θ))
            (Projectivization.mk ℂ tickClockVec tickClockVec_ne_zero))
          (chainRay (finePacket (L := K + 1) n 0) (finePacket_ne_zero hn hK))),
        ((((1 / 6 : ℝ) : ℝ) : AddCircle (1 : ℝ)), (0 : AddCircle (1 : ℝ)))),
        ((((1 / 12 : ℝ) : ℝ) : AddCircle (1 : ℝ)), (0 : AddCircle (1 : ℝ)))) :
        KSigma (N + 1) × KTorus)
          ∈ compatibleSet (releasedObsReadout e
          (diracHam (L := J + 1) (fineHop m (J + 1)) 3 ⊗ₖ (1 : Matrix (Fin 2) (Fin 2) ℂ)
            + (1 : Matrix (ZMod (J + 1) × Fin 2) (ZMod (J + 1) × Fin 2) ℂ)
              ⊗ₖ tickClockH ((k : ℝ) / (250 * ((m : ℝ) ^ 2 + (n : ℝ) ^ 2))))
          (regionProj (farHalf (J + 1)) ⊗ₖ (1 : Matrix (Fin 2) (Fin 2) ℂ))
          (diracHam (L := K + 1) (fineHop n (K + 1)) 3)
          (scaledTrainF_periodic (1 / (15000 * ((m : ℝ) ^ 2 + (n : ℝ) ^ 2))))
          (gateWindow_periodic (1 / 6) ((m : ℝ) ^ 2 / (375 * (k : ℝ) * ((m : ℝ) ^ 2 + (n : ℝ) ^ 2)))
          ((m : ℝ) ^ 2 / (7 * (k : ℝ) * ((m : ℝ) ^ 2 + (n : ℝ) ^ 2))) (4 / 5))
          (scaledTrainF_periodic ((k : ℝ) / (2000 * ((m : ℝ) ^ 2 + (n : ℝ) ^ 2))))
          (contDiff_scaledTrainF (1 / (15000 * ((m : ℝ) ^ 2 + (n : ℝ) ^ 2))))
          (contDiff_gateWindow (1 / 6) ((m : ℝ) ^ 2 / (375 * (k : ℝ) * ((m : ℝ) ^ 2 + (n : ℝ) ^ 2)))
            ((m : ℝ) ^ 2 / (7 * (k : ℝ) * ((m : ℝ) ^ 2 + (n : ℝ) ^ 2))) (4 / 5))
          (contDiff_scaledTrainF ((k : ℝ) / (2000 * ((m : ℝ) ^ 2 + (n : ℝ) ^ 2)))) 1
          (clockGateObs (ZMod (J + 1) × Fin 2) tickClockY (regionProj (farHalf (K + 1))))
          (chainRay (finePacket (L := K + 1) n 0) (finePacket_ne_zero hn hK)) p₀).semantics
            [TickReadout.startFact true t c]
        ∧ |(c : ℝ) * (2 * Real.pi)
            - ((k : ℝ) / (250 * ((m : ℝ) ^ 2 + (n : ℝ) ^ 2)))
              * (625 * Real.pi * ((m : ℝ) ^ 2 + (n : ℝ) ^ 2) - θ)|
          ≤ 32 * Real.pi := by
  have hkr : (2 : ℝ) ≤ k := by exact_mod_cast hk
  have hk0 : (0 : ℝ) < k := by linarith
  have h2k : (0 : ℝ) < 2 / (k : ℝ) := by positivity
  have hmr : (0 : ℝ) < m := by exact_mod_cast hm
  have hnr : (0 : ℝ) < n := by exact_mod_cast hn
  have ha : (0 : ℝ) < (m : ℝ) ^ 2 := by positivity
  have hb : (0 : ℝ) < (n : ℝ) ^ 2 := by positivity
  have hS : (0 : ℝ) < (m : ℝ) ^ 2 + (n : ℝ) ^ 2 := by positivity
  have hmnr : 7 * ((m : ℝ) ^ 2 + (n : ℝ) ^ 2) ≤ 3 * (k : ℝ) * (n : ℝ) ^ 2 := by
    exact_mod_cast hmn
  have hε0 : (0 : ℝ) ≤ 1 / (100 * (k : ℝ)) := by positivity
  have hR : (0 : ℝ) < (k : ℝ) / (250 * ((m : ℝ) ^ 2 + (n : ℝ) ^ 2)) := by positivity
  have hρ0 : (0 : ℝ) < (k : ℝ) / (1000 * ((m : ℝ) ^ 2 + (n : ℝ) ^ 2)) := by positivity
  have hρe : -2 * (scaledTrainF_periodic
      ((k : ℝ) / (2000 * ((m : ℝ) ^ 2 + (n : ℝ) ^ 2)))).deriv_periodic.lift
      (0 : AddCircle (1 : ℝ)) = (k : ℝ) / (1000 * ((m : ℝ) ^ 2 + (n : ℝ) ^ 2)) := by
    rw [scaledTrainF_deriv_lift_zero]
    field_simp
    ring
  have hrep : rep ((((1 / 12 : ℝ) : ℝ) : AddCircle (1 : ℝ))) = 1 / 12 :=
    rep_coe_of_mem_Ioc ⟨by norm_num, by norm_num⟩
  obtain ⟨n1, n2, n4, n6, n7, n8⟩ := releasedReading_numbers ha hb hkr hmnr
  obtain ⟨V1, -, -, V4⟩ := releasedReading_times ha hb hkr hmnr
  obtain ⟨o1, o2, o3, o4, o5, o6, o7, o8, o9, c1, c2, c3, -, -⟩ :=
    releasedLate_times ha hb hkr hmnr
  obtain ⟨hwε, hwq⟩ := released_shifted_return_occupancy hk hm hn hmk hnk hmn hJ hK hθ0 hθ1
  have hπ0 := Real.pi_pos
  have hπ1 := Real.pi_gt_d2
  have hta : 0 ≤ (1250 * ((m : ℝ) ^ 2 + (n : ℝ) ^ 2) * (Real.pi / 2 - 1 / (k : ℝ)) - θ) :=
      sub_nonneg.2 (hθ1.trans o6)
  have hab : (1250 * ((m : ℝ) ^ 2 + (n : ℝ) ^ 2) * (Real.pi / 2 - 1 / (k : ℝ)) - θ)
      ≤ (1250 * ((m : ℝ) ^ 2 + (n : ℝ) ^ 2) * (Real.pi / 2 + 2 / (k : ℝ)) - θ) :=
    sub_le_sub_right (mul_le_mul_of_nonneg_left
      (by linarith [one_div_pos.2 hk0, h2k]) (by positivity)) θ
  have hbt : (1250 * ((m : ℝ) ^ 2 + (n : ℝ) ^ 2) * (Real.pi / 2 + 2 / (k : ℝ)) - θ)
      ≤ (1250 * (m : ℝ) ^ 2 * (Real.pi / 2 - 1 / (k : ℝ))
        + 1250 * (n : ℝ) ^ 2 * (3 * Real.pi / 2 - 1 / (k : ℝ)) - θ) := sub_le_sub_right V1 θ
  have hcount := released_clock_gated_count e
    (diracHam_isHermitian (L := J + 1) (fineHop m (J + 1)) 3)
    (regionProj_isHermitian (farHalf (J + 1)))
    (tickClockH_isHermitian ((k : ℝ) / (250 * ((m : ℝ) ^ 2 + (n : ℝ) ^ 2))))
    tickClockY_isHermitian
    (diracHam_isHermitian (L := K + 1) (fineHop n (K + 1)) 3)
    (scaledTrainF_periodic (1 / (15000 * ((m : ℝ) ^ 2 + (n : ℝ) ^ 2))))
    (gateWindow_periodic (1 / 6) ((m : ℝ) ^ 2 / (375 * (k : ℝ) * ((m : ℝ) ^ 2 + (n : ℝ) ^ 2)))
          ((m : ℝ) ^ 2 / (7 * (k : ℝ) * ((m : ℝ) ^ 2 + (n : ℝ) ^ 2))) (4 / 5))
    (scaledTrainF_periodic ((k : ℝ) / (2000 * ((m : ℝ) ^ 2 + (n : ℝ) ^ 2))))
    (contDiff_scaledTrainF _) (contDiff_gateWindow _ _ _ _) (contDiff_scaledTrainF _) 1
    (regionProj (farHalf (K + 1))) (arenaObs_regionProj_nonneg _)
    (arenaObs_regionProj_le_one _)
    (chainRay (finePacket (L := J + 1) m θ) (finePacket_ne_zero_at hm hJ θ))
    (Projectivization.mk ℂ tickClockVec tickClockVec_ne_zero)
    (chainRay (finePacket (L := K + 1) n 0) (finePacket_ne_zero hn hK)) (1 / 6)
    (0 : AddCircle (1 : ℝ))
    (χ := ((((1 / 12 : ℝ) : ℝ) : AddCircle (1 : ℝ)), (0 : AddCircle (1 : ℝ))))
    (scaledTrainF_lift_zero _) hR
    (by dsimp only; rw [hρe]; exact hρ0)
    (arenaObs_tickClockY _)
    (ε' := 1 / (100 * (k : ℝ))) (q' := 1 - 1 / (100 * (k : ℝ))) (δ := 1 / 50)
    hta hab hbt hwε hwq
    (by
      dsimp only
      rw [hρe]
      exact (mul_le_mul_of_nonneg_left
        (mul_le_mul_of_nonneg_left (sub_le_self _ hθ0) hε0) hρ0.le).trans n1)
    (by dsimp only; rw [hrep]; norm_num)
    (by dsimp only; rw [hrep]; norm_num)
    (by dsimp only; rw [hrep, hρe, n2]; norm_num)
    (by dsimp only; rw [hrep, hρe, n2]; norm_num)
    (by dsimp only; rw [hρe, sub_sub_sub_cancel_right]; exact n4)
  intro t h1 h2
  obtain ⟨c, hc, hbd⟩ := hcount t h1 h2
  refine ⟨c, ?_, ?_⟩
  · refine (releasedObsReadout e _ _ _ _ _ _ _ _ _ 1 _ _ p₀).mem_compatibleSet_startFacts
      [(true, t, c)] _ fun r' hr' => ?_
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr'
    rcases hr' with rfl
    exact hc
  · dsimp only at hbd
    have eR : ((k : ℝ) / (250 * ((m : ℝ) ^ 2 + (n : ℝ) ^ 2)))
        * (1250 * ((m : ℝ) ^ 2 + (n : ℝ) ^ 2) * (Real.pi / 2 - 1 / (k : ℝ)) - θ)
        = ((k : ℝ) / (250 * ((m : ℝ) ^ 2 + (n : ℝ) ^ 2)))
          * (625 * Real.pi * ((m : ℝ) ^ 2 + (n : ℝ) ^ 2) - θ) - 5 := by
      rw [mul_sub, n8]
      ring
    rw [hρe, sub_sub_sub_cancel_right, n7, eR] at hbd
    have hA := abs_le.1 hbd
    rw [abs_le]
    constructor <;> linarith [hA.1, hA.2]

set_option synthInstance.maxSize 1024 in
/-- ★★★ **The control: with no event the clock is still read.** The same arena, clock and
start, with the event pointer coupled to nothing (`P = 0`). At every flow time `t` up to
`1250 m² (π/2 − 1/k) + 1250 n² (3π/2 − 1/k) − θ` there is a number `c` such that "the
clock's pointer has counted `c` at `t`" is a recorded fact of the run, and
`|2π c − R t| ≤ 2π`: the count follows the clock, and the gate has not closed. -/
theorem released_clock_reading_idle_instance {J K m n k : ℕ} (hk : 2 ≤ k) (hm : 0 < m) (hn : 0 < n)
    (hnk : 100 * k ^ 3 ≤ n)
    (hmn : 7 * (m ^ 2 + n ^ 2) ≤ 3 * k * n ^ 2) (hJ : 640000 * m ^ 3 ≤ J + 1)
    (hK : 640000 * n ^ 3 ≤ K + 1) {θ : ℝ} (hθ0 : 0 ≤ θ)
    (hθ1 : θ ≤ 1250 * (m : ℝ) ^ 2 * (Real.pi / 2 - 1 / (k : ℝ)))
    (e : ((ZMod (J + 1) × Fin 2) × Fin 2) × (ZMod (K + 1) × Fin 2) ≃ Fin (N + 1))
    (p₀ : CPN (N + 1)) :
    ∀ t, 0 ≤ t →
      t ≤ (1250 * (m : ℝ) ^ 2 * (Real.pi / 2 - 1 / (k : ℝ))
        + 1250 * (n : ℝ) ^ 2 * (3 * Real.pi / 2 - 1 / (k : ℝ)) - θ) →
      ∃ c : ℕ, (((idxArenaEquiv e (prodRay (prodRay
            (chainRay (finePacket (L := J + 1) m θ) (finePacket_ne_zero_at hm hJ θ))
            (Projectivization.mk ℂ tickClockVec tickClockVec_ne_zero))
          (chainRay (finePacket (L := K + 1) n 0) (finePacket_ne_zero hn hK))),
        ((((1 / 6 : ℝ) : ℝ) : AddCircle (1 : ℝ)), (0 : AddCircle (1 : ℝ)))),
        ((((1 / 12 : ℝ) : ℝ) : AddCircle (1 : ℝ)), (0 : AddCircle (1 : ℝ)))) :
        KSigma (N + 1) × KTorus)
          ∈ compatibleSet (releasedObsReadout e
          (diracHam (L := J + 1) (fineHop m (J + 1)) 3 ⊗ₖ (1 : Matrix (Fin 2) (Fin 2) ℂ)
            + (1 : Matrix (ZMod (J + 1) × Fin 2) (ZMod (J + 1) × Fin 2) ℂ)
              ⊗ₖ tickClockH ((k : ℝ) / (250 * ((m : ℝ) ^ 2 + (n : ℝ) ^ 2))))
          ((0 : Matrix (ZMod (J + 1) × Fin 2) (ZMod (J + 1) × Fin 2) ℂ)
            ⊗ₖ (1 : Matrix (Fin 2) (Fin 2) ℂ))
          (diracHam (L := K + 1) (fineHop n (K + 1)) 3)
          (scaledTrainF_periodic (1 / (15000 * ((m : ℝ) ^ 2 + (n : ℝ) ^ 2))))
          (gateWindow_periodic (1 / 6) ((m : ℝ) ^ 2 / (375 * (k : ℝ) * ((m : ℝ) ^ 2 + (n : ℝ) ^ 2)))
          ((m : ℝ) ^ 2 / (7 * (k : ℝ) * ((m : ℝ) ^ 2 + (n : ℝ) ^ 2))) (4 / 5))
          (scaledTrainF_periodic ((k : ℝ) / (2000 * ((m : ℝ) ^ 2 + (n : ℝ) ^ 2))))
          (contDiff_scaledTrainF (1 / (15000 * ((m : ℝ) ^ 2 + (n : ℝ) ^ 2))))
          (contDiff_gateWindow (1 / 6) ((m : ℝ) ^ 2 / (375 * (k : ℝ) * ((m : ℝ) ^ 2 + (n : ℝ) ^ 2)))
            ((m : ℝ) ^ 2 / (7 * (k : ℝ) * ((m : ℝ) ^ 2 + (n : ℝ) ^ 2))) (4 / 5))
          (contDiff_scaledTrainF ((k : ℝ) / (2000 * ((m : ℝ) ^ 2 + (n : ℝ) ^ 2)))) 1
          (clockGateObs (ZMod (J + 1) × Fin 2) tickClockY (regionProj (farHalf (K + 1))))
          (chainRay (finePacket (L := K + 1) n 0) (finePacket_ne_zero hn hK)) p₀).semantics
            [TickReadout.startFact true t c]
        ∧ |(c : ℝ) * (2 * Real.pi) - ((k : ℝ) / (250 * ((m : ℝ) ^ 2 + (n : ℝ) ^ 2))) * t|
          ≤ 2 * Real.pi := by
  have hkr : (2 : ℝ) ≤ k := by exact_mod_cast hk
  have hk0 : (0 : ℝ) < k := by linarith
  have h2k : (0 : ℝ) < 2 / (k : ℝ) := by positivity
  have hmr : (0 : ℝ) < m := by exact_mod_cast hm
  have hnr : (0 : ℝ) < n := by exact_mod_cast hn
  have ha : (0 : ℝ) < (m : ℝ) ^ 2 := by positivity
  have hb : (0 : ℝ) < (n : ℝ) ^ 2 := by positivity
  have hS : (0 : ℝ) < (m : ℝ) ^ 2 + (n : ℝ) ^ 2 := by positivity
  have hmnr : 7 * ((m : ℝ) ^ 2 + (n : ℝ) ^ 2) ≤ 3 * (k : ℝ) * (n : ℝ) ^ 2 := by
    exact_mod_cast hmn
  have hε0 : (0 : ℝ) ≤ 1 / (100 * (k : ℝ)) := by positivity
  have hR : (0 : ℝ) < (k : ℝ) / (250 * ((m : ℝ) ^ 2 + (n : ℝ) ^ 2)) := by positivity
  have hρ0 : (0 : ℝ) < (k : ℝ) / (1000 * ((m : ℝ) ^ 2 + (n : ℝ) ^ 2)) := by positivity
  have hρe : -2 * (scaledTrainF_periodic
      ((k : ℝ) / (2000 * ((m : ℝ) ^ 2 + (n : ℝ) ^ 2)))).deriv_periodic.lift
      (0 : AddCircle (1 : ℝ)) = (k : ℝ) / (1000 * ((m : ℝ) ^ 2 + (n : ℝ) ^ 2)) := by
    rw [scaledTrainF_deriv_lift_zero]
    field_simp
    ring
  have hrep : rep ((((1 / 12 : ℝ) : ℝ) : AddCircle (1 : ℝ))) = 1 / 12 :=
    rep_coe_of_mem_Ioc ⟨by norm_num, by norm_num⟩
  obtain ⟨n1, n2, n4, n6, n7, n8⟩ := releasedReading_numbers ha hb hkr hmnr
  obtain ⟨V1, -, -, V4⟩ := releasedReading_times ha hb hkr hmnr
  obtain ⟨o1, o2, o3, o4, o5, o6, o7, o8, o9, c1, c2, c3, -, -⟩ :=
    releasedLate_times ha hb hkr hmnr
  have hκ0 : (0 : ℝ) ≤ 1 / (7500 * ((m : ℝ) ^ 2 + (n : ℝ) ^ 2)) := by positivity
  have hκe : -2 * (scaledTrainF_periodic
      (1 / (15000 * ((m : ℝ) ^ 2 + (n : ℝ) ^ 2)))).deriv_periodic.lift
      (0 : AddCircle (1 : ℝ)) = 1 / (7500 * ((m : ℝ) ^ 2 + (n : ℝ) ^ 2)) := by
    rw [scaledTrainF_deriv_lift_zero]
    field_simp
    ring
  have hπ1 := Real.pi_gt_d2
  have hx1 : (1 : ℝ) / (k : ℝ) ≤ 1 / 2 := one_div_le_one_div_of_le (by norm_num) hkr
  have hτ0 : 0 ≤ 1250 * (n : ℝ) ^ 2 * (Real.pi / 2 - 1 / (k : ℝ)) :=
    mul_nonneg (by positivity) (by linarith)
  obtain ⟨w0, w1, w2, w3, -, -, -⟩ := releasedLate_gate ha hb hkr
  have hT : 0 ≤ (1250 * (m : ℝ) ^ 2 * (Real.pi / 2 - 1 / (k : ℝ))
        + 1250 * (n : ℝ) ^ 2 * (3 * Real.pi / 2 - 1 / (k : ℝ)) - θ) := sub_nonneg.2 (hθ1.trans V4)
  have hwε := released_return_idle_occupancy
    (diracHam_isHermitian (L := J + 1) (fineHop m (J + 1)) 3)
    (Matrix.isHermitian_zero :
      (0 : Matrix (ZMod (J + 1) × Fin 2) (ZMod (J + 1) × Fin 2) ℂ).IsHermitian)
    (diracHam_isHermitian (L := K + 1) (fineHop n (K + 1)) 3)
    (scaledTrainF_periodic (1 / (15000 * ((m : ℝ) ^ 2 + (n : ℝ) ^ 2))))
    (contDiff_gateWindow (1 / 6) ((m : ℝ) ^ 2 / (375 * (k : ℝ) * ((m : ℝ) ^ 2 + (n : ℝ) ^ 2)))
      ((m : ℝ) ^ 2 / (7 * (k : ℝ) * ((m : ℝ) ^ 2 + (n : ℝ) ^ 2))) (4 / 5)).continuous
    (c := 1) (by norm_num) (Q := regionProj (farHalf (K + 1)))
    (chainRay (finePacket (L := J + 1) m θ) (finePacket_ne_zero_at hm hJ θ))
    (chainRay (finePacket (L := K + 1) n 0) (finePacket_ne_zero hn hK))
    (a₀ := 1 / 6) (gateWindow_nonneg _ _ _ _) (gateWindow_le_one _ _ _ _)
    (gateWindow_eq_zero w0 w1 w2 w3 le_rfl (by linarith))
    (φ := 0) (by rw [hκe]; exact hκ0)
    (t := (1250 * (m : ℝ) ^ 2 * (Real.pi / 2 - 1 / (k : ℝ))
        + 1250 * (n : ℝ) ^ 2 * (3 * Real.pi / 2 - 1 / (k : ℝ)) - θ))
    (ε' := 1 / (100 * (k : ℝ)))
    (fun s _ _ => arenaObs_zero' _)
    (arenaObs_farHalf_finePacket_le hn hK (by omega) hnk le_rfl hτ0)
  have hcount := released_clock_idle_count e
    (diracHam_isHermitian (L := J + 1) (fineHop m (J + 1)) 3)
    (Matrix.isHermitian_zero :
      (0 : Matrix (ZMod (J + 1) × Fin 2) (ZMod (J + 1) × Fin 2) ℂ).IsHermitian)
    (tickClockH_isHermitian ((k : ℝ) / (250 * ((m : ℝ) ^ 2 + (n : ℝ) ^ 2))))
    tickClockY_isHermitian
    (diracHam_isHermitian (L := K + 1) (fineHop n (K + 1)) 3)
    (scaledTrainF_periodic (1 / (15000 * ((m : ℝ) ^ 2 + (n : ℝ) ^ 2))))
    (gateWindow_periodic (1 / 6) ((m : ℝ) ^ 2 / (375 * (k : ℝ) * ((m : ℝ) ^ 2 + (n : ℝ) ^ 2)))
          ((m : ℝ) ^ 2 / (7 * (k : ℝ) * ((m : ℝ) ^ 2 + (n : ℝ) ^ 2))) (4 / 5))
    (scaledTrainF_periodic ((k : ℝ) / (2000 * ((m : ℝ) ^ 2 + (n : ℝ) ^ 2))))
    (contDiff_scaledTrainF _) (contDiff_gateWindow _ _ _ _) (contDiff_scaledTrainF _) 1
    (regionProj (farHalf (K + 1))) (arenaObs_regionProj_nonneg _)
    (chainRay (finePacket (L := J + 1) m θ) (finePacket_ne_zero_at hm hJ θ))
    (Projectivization.mk ℂ tickClockVec tickClockVec_ne_zero)
    (chainRay (finePacket (L := K + 1) n 0) (finePacket_ne_zero hn hK)) (1 / 6)
    (0 : AddCircle (1 : ℝ))
    (χ := ((((1 / 12 : ℝ) : ℝ) : AddCircle (1 : ℝ)), (0 : AddCircle (1 : ℝ))))
    (scaledTrainF_lift_zero _) hR
    (by dsimp only; rw [hρe]; exact hρ0)
    (arenaObs_tickClockY _)
    (ε' := 1 / (100 * (k : ℝ))) (δ := 3 / 50) hT hwε
    (by
      dsimp only
      rw [hρe]
      exact (mul_le_mul_of_nonneg_left
        (mul_le_mul_of_nonneg_left (sub_le_self _ hθ0) hε0) hρ0.le).trans n6)
    (by dsimp only; rw [hrep]; norm_num)
    (by dsimp only; rw [hrep]; norm_num)
    (by dsimp only; rw [hrep, hρe, n2]; norm_num)
    (by dsimp only; rw [hrep, hρe, n2]; norm_num)
  intro t h1 h2
  obtain ⟨c, hc, hbd⟩ := hcount t h1 h2
  refine ⟨c, ?_, hbd⟩
  refine (releasedObsReadout e _ _ _ _ _ _ _ _ _ 1 _ _ p₀).mem_compatibleSet_startFacts
    [(true, t, c)] _ fun r' hr' => ?_
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hr'
  rcases hr' with rfl
  exact hc

end Instance

end CSD.RecordLayer

end
