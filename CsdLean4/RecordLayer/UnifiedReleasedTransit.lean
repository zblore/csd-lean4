/-
Copyright (c) 2026 Zayn Blore. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zayn Blore
-/
module

public import CsdLean4.RecordLayer.UnifiedReleasedNotBefore
public import CsdLean4.Mathlib.Geometry.Manifold.Instances.ProjectiveSpacePoissonBracket

/-!
# The released return: not before the event's time plus the return's transit, on every fibre

**Category:** 7-SigmaLayer (the record layer). BACKLOG #437 (obligation UO-26; condition R2 of
the receiver contract, `specs/unified-record-spacetime-plan.md` §9.4; route (γ7c) of the task
plans).

UD-307 proved the first half of R2: the detector has counted `0` up to the last flow time
before the event carrier reaches its region, on every fibre. It stopped there because, once
the event's record has opened the window, the run is not described: on a fibre `χ₂` of the
detector where its profile does not vanish, the detector's term `h(χ₂)(−2⟨1 ⊗ Q⟩)` and the
released term `c b(θ₁)(−2⟨1 ⊗ C⟩)` do not commute, and the event pointer's second angle is no
longer conserved.

Here R2 is proved up to the event's time **plus the return's transit**, and no closed form of
that run is used. The steps:

* **Ehrenfest's equation on the arena.** Along the flow of the energy on a fibre of the
  detector, the expectation of any matrix `O` at the carriers' ray changes at the rate
  `⟨−i[O, A]⟩ + f(θ₂)⟨−i[O, B]⟩ + c b(θ₁)⟨−i[O, C]⟩ + η⟨−i[O, Q]⟩`, read at the current point
  of the arena. The event pointer's two angles enter as they are.
* **A clock for the return carrier.** `τ(s) = ∫₀ˢ c b(θ₁(u)) du` is the released term's
  strength summed along the run. The projector `|r_τ⟩⟨r_τ|` of the return carrier's free run
  at that clock is an observable that changes in time; its derivative in `τ` cancels the
  released term's commutator exactly.
* **The fidelity changes at second order.** So `G = 1 − ⟨1 ⊗ |r_τ⟩⟨r_τ|⟩` has
  `G' = −η⟨−i[1 ⊗ |r_τ⟩⟨r_τ|, 1 ⊗ Q]⟩`, and `|G'| ≤ 2|η| ‖Q |r_τ⟩⟨r_τ|‖ √G`, with
  `‖Q |r_τ⟩⟨r_τ|‖ = √⟨Q⟩` at the free run. Hence `√G(t) ≤ √G(0) + |η| t √ε` while the free run
  has `⟨Q⟩ ≤ ε`, and `⟨1 ⊗ Q⟩(t) ≤ (√G(0) + (1 + |η| t) √ε)²`.
* **The clock is slow.** With a window in `[0, 1]` that is shut up to `T₀` (UD-307's run),
  `0 ≤ τ(s) ≤ c · max (s − T₀) 0`: the return carrier's free run at the clock is no further
  than a carrier released at `T₀` at full strength.

## Declarations

* ★ `sqrt_le_sqrt_add_mul_of_deriv_le` — `G' ≤ 2a√G` gives `√G(t) ≤ √G(0) + a t`;
* ★★ `hasDerivAt_arenaObs_path` — the product rule for an observable that changes in time,
  read along a path of rays;
* `sectorField`, `isHamiltonianVectorField_releasedFibre`,
  ★★ `hasDerivAt_expectation_releasedFibre`, `commObs_reindex`, `expectation_reindex_eq`,
  ★★ `hasDerivAt_arenaObs_releasedFibre` — Ehrenfest's equation on the released arena, on a
  fibre of the detector;
* `idxCommObs`, `idxCommObs_swap`, `idxCommObs_eq_zero`, `arenaDM_isHermitian`,
  `arenaDM_mul_self`, `arenaObs_arenaDM_self`, `arenaObs_conjTranspose`, `one_sub_idem`,
  `arenaObs_idem_nonneg`, ★ `norm_mul_arenaDM`, ★★ `abs_arenaObs_idxCommObs_le`,
  ★★ `arenaObs_le_of_near` — the projector of a ray, and what a projector sees of a ray near
  another;
* ★ `norm_one_kronecker_le`, `kronecker_sub'`, `one_kronecker_mul`,
  `idxCommObs_one_kronecker`, `idxCommObs_one_kronecker_kronecker_one`,
  `one_sub_one_kronecker` — observables of the second carrier alone;
* `releasedFibreFlow`, `releasedFibreClock`, ★★★ `arenaObs_detector_releasedFibre_le` — **the
  detector's region stays empty for as long as the free return carrier keeps out of it, on
  every fibre and whatever the event's pointer does**;
* ★★★ `abs_stepShift_released_le` — the detector's displacement on every fibre;
* ★★ `releasedFibreFlow_snd_of_shut`, ★★ `releasedFibreClock_mem` — the event's pointer
  while the window is shut, and the bounds on the clock;
* `transit_numbers`, ★★★ `released_notBefore_transit` — **the instance**: on UD-285's arena,
  from the prepared carriers, the event pointer at `1/6` on any fibre and the detector's
  pointer anywhere in its ready arc on any fibre, "the detector has counted `0` at
  `1250 m² (π/2 − 1/k) − θ + 1250 n² (π/2 − 1/k)`" is a recorded fact of the run.

## Honest scope

⚠️ **The carriers' ray is the prepared one and the event pointer starts at `1/6`.** The
fibres `φ` and `χ₂` and the detector's start in its ready arc are free. The starts covered
have measure zero in the arena. The general bound `abs_stepShift_released_le` holds from
any start and carries the term `√(1 − F₀)` for a return carrier that does not start at `r`;
the instance does not use it, because the shut window of UD-307 is proved only from the
prepared ray.

⚠️ **The window is used only through `0 ≤ b ≤ 1` after `T₀`.** Nothing is proved about when
the event's pointer opens it, or whether it does. The bound holds for every run of the
event's pointer; it is the bound of a return carrier released at `T₀` at full strength. So
the theorem says the detector has not counted before the earliest arrival, and says nothing
about the count after it.

⚠️ **`t₁` is later than the meeting only when the return's transit exceeds the event
carrier's margin**: `1250 n² (π/2 − 1/k) > 1250 m²/k`, which holds for `n ≥ m`. It is not a
hypothesis and not a conclusion of the theorem.

⚠️ **`n ≥ 100 k⁹`**, against `100 k³` in UD-287. The detector's profile has the amplitude
`k/(27500 (m² + n²))`, so `|h(χ₂)| t` grows with `k`; the free occupancy is taken at the
packet's tail `1/(100 k³)` to pay for it. `m ≥ 800 k³` as in UD-307.

⚠️ **No size for R3.** The count `1` after the arrival, from a stated set of positive
measure, is not proved here. It needs the event pointer's run after its window opens, which
this file bounds nothing about.

⚠️ **The arena is UD-285's**: no clock, no stamp, no meeting. Flow times are in the
statement; they are not readings (UA-7).

No new assumption.

References: `specs/BACKLOG.md` #437; `specs/unified-record-spacetime-plan.md` (UO-26, UA-7,
UA-20, UD-285, UD-287, UD-307; §9.4, R2, R3); `specs/unified-records-spacetime-task-plans.md`
(§9, route (γ7c)); `Mathlib/Geometry/Manifold/Instances/ProjectiveSpacePoissonBracket.lean`
(`mfderiv_expectation_schrodingerField`, `hasDerivAt_comp_of_isMIntegralCurve'`, `commObs`);
`Mathlib/Geometry/Manifold/HamiltonianVectorField.lean`
(`IsHamiltonianVectorField.eq_isSymplectic_hamiltonianVectorField`);
`Mathlib/Geometry/Manifold/IntegralCurve/GlobalFlow.lean` (`isMIntegralCurve_integralFlow`);
`Mathlib/Geometry/Manifold/HamiltonianFlowLocality.lean`
(`IsSymplectic.hamiltonianFlow_eq_of_eqOn_isOpen`); `LF4/ReleasedFlow.lean`
(`isHamiltonianVectorField_released`, `releaseField`); `LF4/ArenaCoupledFlow.lean`
(`coupledField`); `LF4/ArenaSymplectic.lean` (`isHamiltonianVectorField_sectorEnergy`);
`LF4/PointerStep.lean` (`hamiltonianFlow_stepEnergy`); `CV/ArenaBridge.lean` (`arenaDM`,
`arenaDM_kick`); `RecordLayer/GraphConeTail.lean` (`abs_arenaObs_mul_le_sqrt`);
`RecordLayer/TransponderLaunchState.lean` (`l2_opNorm_vecMulVec`);
`RecordLayer/UnifiedReleasedNotBefore.lean` (`released_notBefore`,
`step_record_zero_of_abs_shift`, `releasedEnergy_eq_coupledEnergy_of_shut`,
`re_inner_toEuclideanLin_idem`); `RecordLayer/UnifiedReleasedReturn.lean`
(`idxFreeU_sub_smul_one_val`, `arenaKick_congr_smul`); `RecordLayer/UnifiedReleasedLocated.lean`
(`arenaObs_farHalf_finePacket_le`); `RecordLayer/UnifiedReleasedRecord.lean`
(`releasedDetectorReadout`); `RecordLayer/ArcWindow.lean` (`gateWindow_nonneg`,
`gateWindow_le_one`); `specs/future-work.md`.
-/

@[expose] public section

noncomputable section

open CSD.CV CSD.LF4 CSD.SigmaLayer Projectivization Matrix.UnitaryGroup MeasureTheory
open NormedSpace Set DifferentialForm
open scoped Manifold ContDiff Matrix Matrix.Norms.L2Operator LinearAlgebra.Projectivization
open scoped Topology Kronecker

namespace CSD.RecordLayer

/-! ### A square-root bound from a differential inequality -/

/-- ★ **`G' ≤ 2a√G` gives `√G(t) ≤ √G(0) + a t`.** No lower bound on `G'` and no positivity
of `G` beyond `G ≥ 0` is asked. -/
theorem sqrt_le_sqrt_add_mul_of_deriv_le {G G' : ℝ → ℝ} {a T : ℝ}
    (hG : ∀ s, 0 ≤ G s) (hd : ∀ s, 0 ≤ s → s ≤ T → HasDerivAt G (G' s) s)
    (hb : ∀ s, 0 ≤ s → s ≤ T → G' s ≤ 2 * a * Real.sqrt (G s)) (ha : 0 ≤ a) {t : ℝ}
    (ht0 : 0 ≤ t) (htT : t ≤ T) : Real.sqrt (G t) ≤ Real.sqrt (G 0) + a * t := by
  refine le_of_forall_pos_le_add fun ε hε => ?_
  have hpos : ∀ s, 0 < G s + ε ^ 2 := fun s => by
    have := hG s
    positivity
  have hφd : ∀ s, 0 ≤ s → s ≤ T →
      HasDerivAt (fun y => Real.sqrt (G y + ε ^ 2) - a * y)
        (G' s / (2 * Real.sqrt (G s + ε ^ 2)) - a) s := by
    intro s h0 hT
    have h1 := ((hd s h0 hT).add_const (ε ^ 2)).sqrt (hpos s).ne'
    have h2 := (hasDerivAt_id s).const_mul a
    exact (h1.sub h2).congr_deriv (by rw [mul_one])
  have hanti : AntitoneOn (fun y => Real.sqrt (G y + ε ^ 2) - a * y) (Icc 0 T) := by
    refine antitoneOn_of_deriv_nonpos (convex_Icc 0 T) ?_ ?_ ?_
    · exact fun s hs => (hφd s hs.1 hs.2).continuousAt.continuousWithinAt
    · intro s hs
      rw [interior_Icc] at hs
      exact (hφd s hs.1.le hs.2.le).differentiableAt.differentiableWithinAt
    · intro s hs
      rw [interior_Icc] at hs
      have hsq : 0 < 2 * Real.sqrt (G s + ε ^ 2) :=
        mul_pos two_pos (Real.sqrt_pos.2 (hpos s))
      rw [(hφd s hs.1.le hs.2.le).deriv, sub_nonpos, div_le_iff₀ hsq]
      have h1 := hb s hs.1.le hs.2.le
      have h2 : Real.sqrt (G s) ≤ Real.sqrt (G s + ε ^ 2) :=
        Real.sqrt_le_sqrt (by nlinarith [sq_nonneg ε])
      nlinarith
  have h := hanti ⟨le_rfl, ht0.trans htT⟩ ⟨ht0, htT⟩ ht0
  simp only [mul_zero, sub_zero] at h
  have h3 : Real.sqrt (G 0 + ε ^ 2) ≤ Real.sqrt (G 0) + ε :=
    Real.sqrt_le_iff.2 ⟨by positivity,
      by nlinarith [Real.sq_sqrt (hG 0), Real.sqrt_nonneg (G 0)]⟩
  have h4 : Real.sqrt (G t) ≤ Real.sqrt (G t + ε ^ 2) :=
    Real.sqrt_le_sqrt (by nlinarith [sq_nonneg ε])
  linarith

/-! ### An observable that changes in time, read along a path of rays -/

section Path

variable {ν : Type*} [Fintype ν] [DecidableEq ν] [Nonempty ν]

/-- ★★ **The product rule for an observable that changes in time, along a path of rays.** If
the matrix `M` has the derivative `M'` at `s₀`, the fixed observable `M s₀` read along the
path has the derivative `d`, and `M'` read along the path is continuous at `s₀`, then
`s ↦ ⟨M s⟩` at the ray `g s` has the derivative `⟨M'⟩ + d`. -/
theorem hasDerivAt_arenaObs_path {g : ℝ → GenArena ν} {M : ℝ → Matrix ν ν ℂ}
    {M' : Matrix ν ν ℂ} {s₀ d : ℝ} (hM : HasDerivAt M M' s₀)
    (hg : HasDerivAt (fun s => arenaObs (M s₀) (g s)) d s₀)
    (hc : ContinuousAt (fun s => arenaObs M' (g s)) s₀) :
    HasDerivAt (fun s => arenaObs (M s) (g s)) (arenaObs M' (g s₀) + d) s₀ := by
  rw [hasDerivAt_iff_isLittleO]
  have h1 : (fun s => arenaObs (M s - M s₀ - (s - s₀) • M') (g s))
      =o[𝓝 s₀] fun s => s - s₀ := by
    refine Asymptotics.IsBigO.trans_isLittleO ?_ hM.isLittleO
    exact Asymptotics.IsBigO.of_bound 1 (Filter.Eventually.of_forall fun s => by
      rw [one_mul, Real.norm_eq_abs]
      exact abs_arenaObs_le _ _)
  have h2 : (fun s => (s - s₀) * (arenaObs M' (g s) - arenaObs M' (g s₀)))
      =o[𝓝 s₀] fun s => s - s₀ := by
    have h0 : (fun s => arenaObs M' (g s) - arenaObs M' (g s₀)) =o[𝓝 s₀] fun _ => (1 : ℝ) :=
      (Asymptotics.isLittleO_one_iff ℝ).2 (tendsto_sub_nhds_zero_iff.2 hc.tendsto)
    simpa using (Asymptotics.isBigO_refl (fun s : ℝ => s - s₀) (𝓝 s₀)).mul_isLittleO h0
  have h3 := hasDerivAt_iff_isLittleO.1 hg
  refine ((h1.add h2).add h3).congr_left fun s => ?_
  have e : M s = (M s - M s₀ - (s - s₀) • M') + ((s - s₀) • M' + M s₀) := by abel
  have e' : arenaObs (M s) (g s) = arenaObs (M s - M s₀ - (s - s₀) • M') (g s)
      + ((s - s₀) * arenaObs M' (g s) + arenaObs (M s₀) (g s)) := by
    conv_lhs => rw [e]
    rw [arenaObs_add, arenaObs_add, arenaObs_smul_real]
  simp only [smul_eq_mul]
  rw [e']
  ring

end Path

/-! ### The rate of an expectation along the arena's flow, on a fibre of the detector -/

section Ehrenfest

variable {N : ℕ} {f b : ℝ → ℝ} {A B C Q : Matrix (Fin (N + 1)) (Fin (N + 1)) ℂ}

/-- The field `(X_Q, 0)` of a sector energy `−2⟨Q⟩` on the arena. -/
def sectorField (Q : Matrix (Fin (N + 1)) (Fin (N + 1)) ℂ) (p : KSigma (N + 1)) :
    TangentSpace 𝓘(ℝ, ArenaModel N) p :=
  ((schrodingerField Q p.1, (0 : ℝ × ℝ)) : TangentSpace 𝓘(ℝ, ArenaModel N) p)

/-- The Hamiltonian field of the energy of the released arena on a fibre of the detector:
`−2⟨A⟩ − 2⟨B⟩ f(θ₂) + c b(θ₁)(−2⟨C⟩) + η (−2⟨Q⟩)`. -/
theorem isHamiltonianVectorField_releasedFibre (hA : A.IsHermitian) (hB : B.IsHermitian)
    (hC : C.IsHermitian) (hQ : Q.IsHermitian) (hf : Function.Periodic f 1)
    (hb : Function.Periodic b 1) (hc : ContDiff ℝ ∞ f) (hcb : ContDiff ℝ ∞ b) (c η : ℝ) :
    IsHamiltonianVectorField (fun p => arenaForm N p)
      (fun p : KSigma (N + 1) => (coupledField A B hf p + c • releaseField C hb p)
        + η • sectorField Q p)
      ((coupledEnergy A B hf + c • controlObs C hb)
        + η • sectorEnergy (schrodingerHamiltonian Q)) := by
  have hdH : ∀ p : KSigma (N + 1), MDifferentiableAt 𝓘(ℝ, ArenaModel N) 𝓘(ℝ, ℝ)
      (coupledEnergy A B hf + c • controlObs C hb) p := fun p =>
    (contMDiff_add_const_smul (contMDiff_coupledEnergy A B hf hc)
      (contMDiff_controlObs C hb hcb) c p).mdifferentiableAt (by simp)
  have hdG : ∀ p : KSigma (N + 1), MDifferentiableAt 𝓘(ℝ, ArenaModel N) 𝓘(ℝ, ℝ)
      (sectorEnergy (schrodingerHamiltonian Q)) p := fun p =>
    (contMDiff_sectorEnergy (contMDiff_schrodingerHamiltonian (m := ∞) Q) p).mdifferentiableAt
      (by simp)
  have hS : IsHamiltonianVectorField (fun p => arenaForm N p) (sectorField Q)
      (sectorEnergy (schrodingerHamiltonian Q)) :=
    isHamiltonianVectorField_sectorEnergy (contMDiff_schrodingerHamiltonian Q)
      (schrodingerField_isHamiltonianVectorField hQ)
  exact (isHamiltonianVectorField_released hA hB hC hf hb hc hcb c).add
    (hS.smul η hdG) hdH (fun p => (hdG p).const_smul η)

/-- ★★ **Ehrenfest's equation on the released arena, on a fibre of the detector.** Along the
flow of `−2⟨A⟩ − 2⟨B⟩ f(θ₂) + c b(θ₁)(−2⟨C⟩) + η(−2⟨Q⟩)` on `ℂℙᴺ × T²`, the expectation of
any matrix `O` at the carriers' ray changes at the rate
`⟨−i[O, A]⟩ + f(θ₂)⟨−i[O, B]⟩ + c b(θ₁)⟨−i[O, C]⟩ + η⟨−i[O, Q]⟩`, read at the current point. No
closed form of the run is used: the event pointer's two angles enter as they are. -/
theorem hasDerivAt_expectation_releasedFibre (hA : A.IsHermitian) (hB : B.IsHermitian)
    (hC : C.IsHermitian) (hQ : Q.IsHermitian) (hf : Function.Periodic f 1)
    (hb : Function.Periodic b 1) (hc : ContDiff ℝ ∞ f) (hcb : ContDiff ℝ ∞ b) (c η : ℝ)
    (O : Matrix (Fin (N + 1)) (Fin (N + 1)) ℂ) (x : KSigma (N + 1)) (s : ℝ) :
    HasDerivAt
      (fun u => expectation O ((arenaForm_isSymplectic N).hamiltonianFlow
        (contMDiff_add_const_smul
          (contMDiff_add_const_smul (contMDiff_coupledEnergy A B hf hc)
            (contMDiff_controlObs C hb hcb) c)
          (contMDiff_sectorEnergy (contMDiff_schrodingerHamiltonian (m := ∞) Q)) η) u x).1)
      (expectation (commObs O A) ((arenaForm_isSymplectic N).hamiltonianFlow
          (contMDiff_add_const_smul
            (contMDiff_add_const_smul (contMDiff_coupledEnergy A B hf hc)
              (contMDiff_controlObs C hb hcb) c)
            (contMDiff_sectorEnergy (contMDiff_schrodingerHamiltonian (m := ∞) Q)) η) s x).1
        + torusPotential hf ((arenaForm_isSymplectic N).hamiltonianFlow
          (contMDiff_add_const_smul
            (contMDiff_add_const_smul (contMDiff_coupledEnergy A B hf hc)
              (contMDiff_controlObs C hb hcb) c)
            (contMDiff_sectorEnergy (contMDiff_schrodingerHamiltonian (m := ∞) Q)) η) s x).2
          * expectation (commObs O B) ((arenaForm_isSymplectic N).hamiltonianFlow
            (contMDiff_add_const_smul
              (contMDiff_add_const_smul (contMDiff_coupledEnergy A B hf hc)
                (contMDiff_controlObs C hb hcb) c)
              (contMDiff_sectorEnergy (contMDiff_schrodingerHamiltonian (m := ∞) Q)) η) s x).1
        + c * (torusWindow hb ((arenaForm_isSymplectic N).hamiltonianFlow
          (contMDiff_add_const_smul
            (contMDiff_add_const_smul (contMDiff_coupledEnergy A B hf hc)
              (contMDiff_controlObs C hb hcb) c)
            (contMDiff_sectorEnergy (contMDiff_schrodingerHamiltonian (m := ∞) Q)) η) s x).2
          * expectation (commObs O C) ((arenaForm_isSymplectic N).hamiltonianFlow
            (contMDiff_add_const_smul
              (contMDiff_add_const_smul (contMDiff_coupledEnergy A B hf hc)
                (contMDiff_controlObs C hb hcb) c)
              (contMDiff_sectorEnergy (contMDiff_schrodingerHamiltonian (m := ∞) Q)) η) s x).1)
        + η * expectation (commObs O Q) ((arenaForm_isSymplectic N).hamiltonianFlow
          (contMDiff_add_const_smul
            (contMDiff_add_const_smul (contMDiff_coupledEnergy A B hf hc)
              (contMDiff_controlObs C hb hcb) c)
            (contMDiff_sectorEnergy (contMDiff_schrodingerHamiltonian (m := ∞) Q)) η) s x).1)
      s := by
  have hY := isHamiltonianVectorField_releasedFibre hA hB hC hQ hf hb hc hcb c η
  have hE := contMDiff_add_const_smul
    (contMDiff_add_const_smul (contMDiff_coupledEnergy A B hf hc)
      (contMDiff_controlObs C hb hcb) c)
    (contMDiff_sectorEnergy (contMDiff_schrodingerHamiltonian (m := ∞) Q)) η
  have hγ : IsMIntegralCurve (fun u => (arenaForm_isSymplectic N).hamiltonianFlow hE u x)
      (fun p : KSigma (N + 1) => (coupledField A B hf p + c • releaseField C hb p)
        + η • sectorField Q p) := by
    rw [hY.eq_isSymplectic_hamiltonianVectorField (arenaForm_isSymplectic N)]
    exact isMIntegralCurve_integralFlow _ x
  set p := (arenaForm_isSymplectic N).hamiltonianFlow hE s x with hp
  have hfd : HasMFDerivAt 𝓘(ℝ, ArenaModel N) 𝓘(ℝ, ℝ)
      (fun q : KSigma (N + 1) => expectation O q.1) p
      ((mfderiv 𝓘(ℝ, Fin N → ℂ) 𝓘(ℝ, ℝ) (expectation O) p.1).comp
        (ContinuousLinearMap.fst ℝ (Fin N → ℂ) (ℝ × ℝ))) :=
    (mdifferentiableAt_expectation O p.1).hasMFDerivAt.comp p
      (Prod.hasMFDerivAt_fst_self (E := Fin N → ℂ) (F := ℝ × ℝ) p)
  have h := hasDerivAt_comp_of_isMIntegralCurve' hγ (t := s) hfd.mdifferentiableAt
  refine h.congr_deriv ?_
  rw [hfd.mfderiv]
  show mfderiv 𝓘(ℝ, Fin N → ℂ) 𝓘(ℝ, ℝ) (expectation O) p.1
      ((schrodingerField A p.1 + torusPotential hf p.2 • schrodingerField B p.1)
        + c • (torusWindow hb p.2 • schrodingerField C p.1) + η • schrodingerField Q p.1) = _
  rw [map_add, map_add, map_add, map_smul, map_smul, map_smul, map_smul,
    mfderiv_expectation_schrodingerField hA, mfderiv_expectation_schrodingerField hB,
    mfderiv_expectation_schrodingerField hC, mfderiv_expectation_schrodingerField hQ]
  rfl

end Ehrenfest

/-! ### The projector of a ray, and what a projector sees of a ray near another -/

section Projector

variable {ν : Type*} [Fintype ν] [DecidableEq ν]

/-- The commutator observable `−i[X, Y]`, on any index. -/
def idxCommObs (X Y : Matrix ν ν ℂ) : Matrix ν ν ℂ := (-Complex.I) • (X * Y - Y * X)

omit [DecidableEq ν] in
theorem idxCommObs_swap (X Y : Matrix ν ν ℂ) : idxCommObs X Y = (-1 : ℝ) • idxCommObs Y X := by
  unfold idxCommObs
  module

omit [DecidableEq ν] in
theorem idxCommObs_eq_zero {X Y : Matrix ν ν ℂ} (h : X * Y = Y * X) : idxCommObs X Y = 0 := by
  rw [idxCommObs, h, sub_self, smul_zero]

omit [DecidableEq ν] in
theorem arenaDM_isHermitian (p : GenArena ν) : (arenaDM p).IsHermitian :=
  (arenaDM_posSemidef p).1

omit [DecidableEq ν] in
/-- The density of a ray is a projector. -/
theorem arenaDM_mul_self (p : GenArena ν) : arenaDM p * arenaDM p = arenaDM p := by
  have ht : unitVec p.rep ⬝ᵥ star (unitVec p.rep) = 1 := by
    rw [← Matrix.trace_vecMulVec]
    exact arenaDM_trace p
  unfold arenaDM dmVec
  rw [Matrix.vecMulVec_mul_vecMulVec, dotProduct_comm, ht, one_smul]

omit [DecidableEq ν] in
/-- A ray is in the range of its own projector. -/
theorem arenaObs_arenaDM_self (p : GenArena ν) : arenaObs (arenaDM p) p = 1 := by
  rw [arenaObs, arenaDM_mul_self, arenaDM_trace]
  simp

omit [DecidableEq ν] in
theorem arenaObs_conjTranspose (X : Matrix ν ν ℂ) (p : GenArena ν) :
    arenaObs Xᴴ p = arenaObs X p := by
  unfold arenaObs
  have h : (arenaDM p * Xᴴ).trace = star ((arenaDM p * X).trace) := by
    rw [← Matrix.trace_conjTranspose, Matrix.conjTranspose_mul, (arenaDM_isHermitian p).eq,
      Matrix.trace_mul_comm]
  rw [h]
  simp

theorem one_sub_idem {O : Matrix ν ν ℂ} (hOO : O * O = O) : (1 - O) * (1 - O) = 1 - O := by
  rw [sub_mul, one_mul, mul_sub, mul_one, hOO, sub_self, sub_zero]

/-- A Hermitian idempotent has a nonnegative expectation. -/
theorem arenaObs_idem_nonneg {O : Matrix ν ν ℂ} (hO : O.IsHermitian) (hOO : O * O = O)
    (p : GenArena ν) : 0 ≤ arenaObs O p := by
  induction p using Projectivization.ind with
  | h v hv =>
    rw [arenaObs_mk_eq_inner, re_inner_toEuclideanLin_idem hO hOO]
    positivity

/-- ★ **A projector times the projector of a ray**: its operator norm is the square root of
the projector's expectation at the ray. -/
theorem norm_mul_arenaDM {Q : Matrix ν ν ℂ} (hQ : Q.IsHermitian) (hQQ : Q * Q = Q)
    (p : GenArena ν) : ‖Q * arenaDM p‖ = Real.sqrt (arenaObs Q p) := by
  set v := p.rep with hvdef
  have hv : v ≠ 0 := Projectivization.rep_nonzero p
  have hv0 : 0 < ‖v‖ := norm_pos_iff.2 hv
  have h1 : arenaObs Q p = ‖Matrix.toEuclideanLin Q v‖ ^ 2 / ‖v‖ ^ 2 := by
    have : arenaObs Q p = arenaObs Q (Projectivization.mk ℂ v hv) :=
      congrArg (arenaObs Q) (Projectivization.mk_rep p).symm
    rw [this, arenaObs_mk_eq_inner, re_inner_toEuclideanLin_idem hQ hQQ]
  have hs : ∑ i, ‖star (unitVec v) i‖ ^ 2 = 1 := by
    simp only [Pi.star_apply, norm_star, unitVec, norm_mul, norm_inv, Complex.norm_real,
      Real.norm_eq_abs, abs_norm, mul_pow]
    rw [← Finset.mul_sum, euclid_sum_norm_sq]
    field_simp
  have hq : ∑ i, ‖(Q *ᵥ unitVec v) i‖ ^ 2 = ‖Matrix.toEuclideanLin Q v‖ ^ 2 / ‖v‖ ^ 2 := by
    have e : ∀ i, (Q *ᵥ unitVec v) i
        = ((‖v‖ : ℝ) : ℂ)⁻¹ * (Matrix.toEuclideanLin Q v) i := by
      intro i
      rw [toEuclideanLin_coord]
      have hu : unitVec v = ((‖v‖ : ℝ) : ℂ)⁻¹ • (fun j => v j) := rfl
      rw [hu, Matrix.mulVec_smul]
      rfl
    simp only [e, norm_mul, norm_inv, Complex.norm_real, Real.norm_eq_abs, abs_norm, mul_pow]
    rw [← Finset.mul_sum, euclid_sum_norm_sq]
    field_simp
  rw [h1]
  unfold arenaDM dmVec
  rw [Matrix.mul_vecMulVec, l2_opNorm_vecMulVec, hs, hq, Real.sqrt_one, mul_one]

/-- ★★ **The rate at which a ray leaves a projector's range, under another projector's
kick**: for Hermitian idempotent `O` and Hermitian `Q`,
`|⟨−i[O, Q]⟩| ≤ 2 ‖Q O‖ √⟨1 − O⟩`. It is small when `Q` hardly sees the range of `O`, and it
is of second order in the distance of the ray from that range. -/
theorem abs_arenaObs_idxCommObs_le {O Q : Matrix ν ν ℂ} (hO : O.IsHermitian) (hOO : O * O = O)
    (hQ : Q.IsHermitian) (p : GenArena ν) :
    |arenaObs (idxCommObs O Q) p| ≤ 2 * ‖Q * O‖ * Real.sqrt (arenaObs (1 - O) p) := by
  have hP : ((1 : Matrix ν ν ℂ) - O).IsHermitian := Matrix.isHermitian_one.sub hO
  have hPP := one_sub_idem hOO
  set Z : Matrix ν ν ℂ := (-Complex.I) • (O * Q) with hZ
  have h1 : Z * (1 - O) = (-Complex.I) • (O * Q) - (-Complex.I) • (O * (Q * O)) := by
    rw [hZ, mul_sub, mul_one, Matrix.smul_mul, Matrix.mul_assoc]
  have h2 : (Z * (1 - O))ᴴ = Complex.I • (Q * O) - Complex.I • (O * (Q * O)) := by
    rw [h1]
    simp [Matrix.conjTranspose_mul, hO.eq, hQ.eq, Matrix.mul_assoc]
    abel
  have e : idxCommObs O Q = Z * (1 - O) + (Z * (1 - O))ᴴ := by
    rw [h2, h1, idxCommObs]
    module
  have hZn : ‖Z‖ = ‖Q * O‖ := by
    rw [hZ, norm_smul, norm_neg, Complex.norm_I, one_mul, ← Matrix.l2_opNorm_conjTranspose,
      Matrix.conjTranspose_mul, hO.eq, hQ.eq]
  have h := abs_arenaObs_mul_le_sqrt (Z := Z) hP hPP p
  rw [hZn] at h
  rw [e, arenaObs_add, arenaObs_conjTranspose, ← two_mul, abs_mul, abs_two]
  linarith

/-- ★★ **A projector read at a ray near the range of another**: for Hermitian idempotents
`O`, `Q`, `⟨Q⟩ ≤ (‖Q O‖ + √⟨1 − O⟩)²`. -/
theorem arenaObs_le_of_near {O Q : Matrix ν ν ℂ} (hO : O.IsHermitian) (hOO : O * O = O)
    (hQ : Q.IsHermitian) (hQQ : Q * Q = Q) (p : GenArena ν) :
    arenaObs Q p ≤ (‖Q * O‖ + Real.sqrt (arenaObs (1 - O) p)) ^ 2 := by
  have hP : ((1 : Matrix ν ν ℂ) - O).IsHermitian := Matrix.isHermitian_one.sub hO
  have hPP := one_sub_idem hOO
  induction p using Projectivization.ind with
  | h v hv =>
    have hv0 : 0 < ‖v‖ := norm_pos_iff.2 hv
    rw [arenaObs_mk_eq_inner, arenaObs_mk_eq_inner, re_inner_toEuclideanLin_idem hQ hQQ,
      re_inner_toEuclideanLin_idem hP hPP]
    have key : ‖Matrix.toEuclideanLin Q v‖
        ≤ ‖Q * O‖ * ‖v‖ + ‖Matrix.toEuclideanLin (1 - O) v‖ := by
      have e : Matrix.toEuclideanLin Q v = Matrix.toEuclideanLin (Q * O) v
          + Matrix.toEuclideanLin Q (Matrix.toEuclideanLin (1 - O) v) := by
        rw [← Matrix.toEuclideanLin_mul_apply', ← LinearMap.add_apply, ← map_add]
        congr 2
        rw [mul_sub, mul_one]
        abel
      rw [e]
      exact (norm_add_le _ _).trans (add_le_add (Matrix.norm_toEuclideanLin_apply_le' _ _)
        (norm_toEuclideanLin_idem_le hQ hQQ _))
    have hsq : Real.sqrt (‖Matrix.toEuclideanLin (1 - O) v‖ ^ 2 / ‖v‖ ^ 2)
        = ‖Matrix.toEuclideanLin (1 - O) v‖ / ‖v‖ := by
      rw [← div_pow, Real.sqrt_sq (div_nonneg (norm_nonneg _) hv0.le)]
    rw [hsq, div_le_iff₀ (pow_pos hv0 2)]
    calc ‖Matrix.toEuclideanLin Q v‖ ^ 2
        ≤ (‖Q * O‖ * ‖v‖ + ‖Matrix.toEuclideanLin (1 - O) v‖) ^ 2 :=
          pow_le_pow_left₀ (norm_nonneg _) key 2
      _ = (‖Q * O‖ + ‖Matrix.toEuclideanLin (1 - O) v‖ / ‖v‖) ^ 2 * ‖v‖ ^ 2 := by
          field_simp

end Projector

/-! ### An observable of the second carrier alone -/

section Kron

variable {ι κ : Type*} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]

/-- ★ `‖1 ⊗ W‖ ≤ ‖W‖`. -/
theorem norm_one_kronecker_le (W : Matrix κ κ ℂ) : ‖(1 : Matrix ι ι ℂ) ⊗ₖ W‖ ≤ ‖W‖ := by
  rw [← Matrix.l2_opNorm_toEuclideanCLM]
  refine ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg _) fun x => ?_
  have hx : Matrix.toEuclideanCLM (n := ι × κ) (𝕜 := ℂ) ((1 : Matrix ι ι ℂ) ⊗ₖ W) x
      = (EuclideanSpace.equiv (ι × κ) ℂ).symm (((1 : Matrix ι ι ℂ) ⊗ₖ W) *ᵥ x.ofLp) := rfl
  rw [hx]
  have hrow : ∀ i k, (((1 : Matrix ι ι ℂ) ⊗ₖ W) *ᵥ x.ofLp) (i, k)
      = (W *ᵥ fun l => x.ofLp (i, l)) k := by
    intro i k
    simp only [Matrix.mulVec, dotProduct, Fintype.sum_prod_type, Matrix.kroneckerMap_apply,
      Matrix.one_apply]
    rw [Finset.sum_eq_single i (fun j _ hj => by simp [Ne.symm hj]) (by simp)]
    simp
  have hslice : ∀ i, ∑ k, ‖(W *ᵥ fun l => x.ofLp (i, l)) k‖ ^ 2
      ≤ ‖W‖ ^ 2 * ∑ l, ‖x.ofLp (i, l)‖ ^ 2 := by
    intro i
    have h := Matrix.l2_opNorm_mulVec W
      (WithLp.toLp 2 (fun l => x.ofLp (i, l)) : EuclideanSpace ℂ κ)
    rw [EuclideanSpace.norm_eq, EuclideanSpace.norm_eq] at h
    have h2 := pow_le_pow_left₀ (Real.sqrt_nonneg _) h 2
    rw [Real.sq_sqrt (Finset.sum_nonneg fun _ _ => by positivity), mul_pow,
      Real.sq_sqrt (Finset.sum_nonneg fun _ _ => by positivity)] at h2
    exact h2
  rw [EuclideanSpace.norm_eq, EuclideanSpace.norm_eq, ← Real.sqrt_sq (norm_nonneg W),
    ← Real.sqrt_mul (sq_nonneg _)]
  refine Real.sqrt_le_sqrt ?_
  rw [Fintype.sum_prod_type, Fintype.sum_prod_type, Finset.mul_sum]
  refine Finset.sum_le_sum fun i _ => ?_
  have := hslice i
  simpa [hrow] using this

omit [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ] in
theorem kronecker_sub' (A : Matrix ι ι ℂ) (X Y : Matrix κ κ ℂ) :
    A ⊗ₖ (X - Y) = A ⊗ₖ X - A ⊗ₖ Y := by
  ext ⟨i, k⟩ ⟨j, l⟩
  simp [mul_sub]

omit [DecidableEq κ] in
theorem one_kronecker_mul (X Y : Matrix κ κ ℂ) :
    ((1 : Matrix ι ι ℂ) ⊗ₖ X) * ((1 : Matrix ι ι ℂ) ⊗ₖ Y) = (1 : Matrix ι ι ℂ) ⊗ₖ (X * Y) := by
  rw [← Matrix.mul_kronecker_mul, one_mul]

omit [DecidableEq κ] in
theorem idxCommObs_one_kronecker (X Y : Matrix κ κ ℂ) :
    idxCommObs ((1 : Matrix ι ι ℂ) ⊗ₖ X) ((1 : Matrix ι ι ℂ) ⊗ₖ Y)
      = (1 : Matrix ι ι ℂ) ⊗ₖ idxCommObs X Y := by
  unfold idxCommObs
  rw [one_kronecker_mul, one_kronecker_mul, Matrix.kronecker_smul, kronecker_sub']

theorem idxCommObs_one_kronecker_kronecker_one (X : Matrix κ κ ℂ) (Y : Matrix ι ι ℂ) :
    idxCommObs ((1 : Matrix ι ι ℂ) ⊗ₖ X) (Y ⊗ₖ (1 : Matrix κ κ ℂ)) = 0 := by
  refine idxCommObs_eq_zero ?_
  rw [← Matrix.mul_kronecker_mul, ← Matrix.mul_kronecker_mul, one_mul, mul_one, one_mul, mul_one]

omit [Fintype ι] [Fintype κ] in
theorem one_sub_one_kronecker (X : Matrix κ κ ℂ) :
    (1 : Matrix (ι × κ) (ι × κ) ℂ) - (1 : Matrix ι ι ℂ) ⊗ₖ X
      = (1 : Matrix ι ι ℂ) ⊗ₖ (1 - X) := by
  rw [kronecker_sub', Matrix.one_kronecker_one]

end Kron

/-! ### Ehrenfest's equation on the carriers' own index -/

section EhrenfestIdx

variable {ν : Type*} [Fintype ν] [DecidableEq ν] {N : ℕ} {f b : ℝ → ℝ}
  {A₀ B₀ C₀ Q₀ : Matrix ν ν ℂ} (e : ν ≃ Fin (N + 1))

omit [DecidableEq ν] in
theorem commObs_reindex (X Y : Matrix ν ν ℂ) :
    commObs (Matrix.reindex e e X) (Matrix.reindex e e Y)
      = Matrix.reindex e e (idxCommObs X Y) := by
  simp [commObs, idxCommObs, Matrix.reindex_apply, Matrix.submatrix_mul_equiv]
  rfl

omit [DecidableEq ν] in
theorem expectation_reindex_eq (Y : Matrix ν ν ℂ) (q : CPN (N + 1)) :
    expectation (Matrix.reindex e e Y) q = arenaObs Y ((idxArenaEquiv e).symm q) := by
  rw [expectation_eq_arenaObs]
  conv_lhs => rw [← (idxArenaEquiv e).apply_symm_apply q]
  exact arenaObs_reindex e Y _

omit [DecidableEq ν] in
/-- ★★ **Ehrenfest's equation on the released arena, read on the carriers' index.** -/
theorem hasDerivAt_arenaObs_releasedFibre (hA : A₀.IsHermitian) (hB : B₀.IsHermitian)
    (hC : C₀.IsHermitian) (hQ : Q₀.IsHermitian) (hf : Function.Periodic f 1)
    (hb : Function.Periodic b 1) (hc : ContDiff ℝ ∞ f) (hcb : ContDiff ℝ ∞ b) (c η : ℝ)
    (X : Matrix ν ν ℂ) (x : KSigma (N + 1)) (s : ℝ) :
    HasDerivAt
      (fun u => arenaObs X ((idxArenaEquiv e).symm
          (((arenaForm_isSymplectic N).hamiltonianFlow
          (contMDiff_add_const_smul
            (contMDiff_add_const_smul
              (contMDiff_coupledEnergy (Matrix.reindex e e A₀) (Matrix.reindex e e B₀) hf hc)
              (contMDiff_controlObs (Matrix.reindex e e C₀) hb hcb) c)
            (contMDiff_sectorEnergy (contMDiff_schrodingerHamiltonian (m := ∞)
              (Matrix.reindex e e Q₀))) η)) u x).1))
      (arenaObs (idxCommObs X A₀) ((idxArenaEquiv e).symm
          (((arenaForm_isSymplectic N).hamiltonianFlow
          (contMDiff_add_const_smul
            (contMDiff_add_const_smul
              (contMDiff_coupledEnergy (Matrix.reindex e e A₀) (Matrix.reindex e e B₀) hf hc)
              (contMDiff_controlObs (Matrix.reindex e e C₀) hb hcb) c)
            (contMDiff_sectorEnergy (contMDiff_schrodingerHamiltonian (m := ∞)
              (Matrix.reindex e e Q₀))) η)) s x).1)
        + torusPotential hf (((arenaForm_isSymplectic N).hamiltonianFlow
          (contMDiff_add_const_smul
            (contMDiff_add_const_smul
              (contMDiff_coupledEnergy (Matrix.reindex e e A₀) (Matrix.reindex e e B₀) hf hc)
              (contMDiff_controlObs (Matrix.reindex e e C₀) hb hcb) c)
            (contMDiff_sectorEnergy (contMDiff_schrodingerHamiltonian (m := ∞)
              (Matrix.reindex e e Q₀))) η)) s x).2
          * arenaObs (idxCommObs X B₀) ((idxArenaEquiv e).symm
          (((arenaForm_isSymplectic N).hamiltonianFlow
          (contMDiff_add_const_smul
            (contMDiff_add_const_smul
              (contMDiff_coupledEnergy (Matrix.reindex e e A₀) (Matrix.reindex e e B₀) hf hc)
              (contMDiff_controlObs (Matrix.reindex e e C₀) hb hcb) c)
            (contMDiff_sectorEnergy (contMDiff_schrodingerHamiltonian (m := ∞)
              (Matrix.reindex e e Q₀))) η)) s x).1)
        + c * (torusWindow hb (((arenaForm_isSymplectic N).hamiltonianFlow
          (contMDiff_add_const_smul
            (contMDiff_add_const_smul
              (contMDiff_coupledEnergy (Matrix.reindex e e A₀) (Matrix.reindex e e B₀) hf hc)
              (contMDiff_controlObs (Matrix.reindex e e C₀) hb hcb) c)
            (contMDiff_sectorEnergy (contMDiff_schrodingerHamiltonian (m := ∞)
              (Matrix.reindex e e Q₀))) η)) s x).2
          * arenaObs (idxCommObs X C₀) ((idxArenaEquiv e).symm
          (((arenaForm_isSymplectic N).hamiltonianFlow
          (contMDiff_add_const_smul
            (contMDiff_add_const_smul
              (contMDiff_coupledEnergy (Matrix.reindex e e A₀) (Matrix.reindex e e B₀) hf hc)
              (contMDiff_controlObs (Matrix.reindex e e C₀) hb hcb) c)
            (contMDiff_sectorEnergy (contMDiff_schrodingerHamiltonian (m := ∞)
              (Matrix.reindex e e Q₀))) η)) s x).1))
        + η * arenaObs (idxCommObs X Q₀) ((idxArenaEquiv e).symm
          (((arenaForm_isSymplectic N).hamiltonianFlow
          (contMDiff_add_const_smul
            (contMDiff_add_const_smul
              (contMDiff_coupledEnergy (Matrix.reindex e e A₀) (Matrix.reindex e e B₀) hf hc)
              (contMDiff_controlObs (Matrix.reindex e e C₀) hb hcb) c)
            (contMDiff_sectorEnergy (contMDiff_schrodingerHamiltonian (m := ∞)
              (Matrix.reindex e e Q₀))) η)) s x).1)) s := by
  have h := hasDerivAt_expectation_releasedFibre (hA.reindex e) (hB.reindex e) (hC.reindex e)
    (hQ.reindex e) hf hb hc hcb c η (Matrix.reindex e e X) x s
  simp only [commObs_reindex, expectation_reindex_eq] at h
  exact h

end EhrenfestIdx

/-! ### The return carrier beside its free run -/

section Engine

variable {ι κ : Type*} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]
  {f b : ℝ → ℝ} {N : ℕ}

variable (e : ι × κ ≃ Fin (N + 1))

/-- **The run of the carriers and the event's pointer on a fibre of the detector**: the flow
of `−2⟨Ha ⊗ 1⟩ − 2⟨P ⊗ 1⟩ f(θ₂) + c b(θ₁)(−2⟨1 ⊗ C⟩) + η(−2⟨1 ⊗ Q⟩)` on `ℂℙᴺ × T²`. On the
fibre `χ₂` of the detector, `η = h(χ₂)` (`hamiltonianFlow_stepEnergy`). -/
abbrev releasedFibreFlow (Ha P : Matrix ι ι ℂ) (C Q : Matrix κ κ ℂ)
    (hf : Function.Periodic f 1) (hb : Function.Periodic b 1) (hc : ContDiff ℝ ∞ f)
    (hcb : ContDiff ℝ ∞ b) (c η : ℝ) (u : ℝ) (x : KSigma (N + 1)) : KSigma (N + 1) :=
  (arenaForm_isSymplectic N).hamiltonianFlow
    (contMDiff_add_const_smul
      (contMDiff_add_const_smul
        (contMDiff_coupledEnergy (Matrix.reindex e e (Ha ⊗ₖ (1 : Matrix κ κ ℂ)))
          (Matrix.reindex e e (P ⊗ₖ (1 : Matrix κ κ ℂ))) hf hc)
        (contMDiff_controlObs (Matrix.reindex e e ((1 : Matrix ι ι ℂ) ⊗ₖ C)) hb hcb) c)
      (contMDiff_sectorEnergy (contMDiff_schrodingerHamiltonian (m := ∞)
        (Matrix.reindex e e ((1 : Matrix ι ι ℂ) ⊗ₖ Q)))) η) u x

/-- **The return carrier's clock**: the released term's strength summed along the run,
`∫₀ˢ c b(θ₁(u)) du`. The return carrier's free run is read at this clock. -/
abbrev releasedFibreClock (Ha P : Matrix ι ι ℂ) (C Q : Matrix κ κ ℂ)
    (hf : Function.Periodic f 1) (hb : Function.Periodic b 1) (hc : ContDiff ℝ ∞ f)
    (hcb : ContDiff ℝ ∞ b) (c η : ℝ) (s : ℝ) (x : KSigma (N + 1)) : ℝ :=
  ∫ u in (0 : ℝ)..s, c * torusWindow hb (releasedFibreFlow e Ha P C Q hf hb hc hcb c η u x).2

variable {Ha P : Matrix ι ι ℂ} {C Q : Matrix κ κ ℂ}

set_option maxHeartbeats 1600000 in
/-- ★★★ **The detector's region stays empty for as long as the free return carrier keeps out
of it, on every fibre and whatever the event's pointer does.** The run on the fibre `η` of
the detector, from any start `x`. `Q` a Hermitian idempotent. If the free run of the return
carrier from the ray `r`, read at the clock `∫ c b(θ₁)`, has `⟨Q⟩ ≤ ε` up to the flow time
`T`, then for `t ≤ T`

`⟨1 ⊗ Q⟩(t) ≤ (√(1 − F₀) + (1 + |η| t) √ε)²`,

with `F₀ = ⟨1 ⊗ |r⟩⟨r|⟩` at the start: `1` when the return carrier starts at `r`. No closed
form of the run is used. The released term and the detector's term do not commute, and the
event pointer's second angle is not conserved once the window has opened; neither matters,
because the return carrier's fidelity with its free run at the clock changes only through
`η ⟨−i[|r_τ⟩⟨r_τ|, Q]⟩`, which is of second order. -/
theorem arenaObs_detector_releasedFibre_le [Nonempty ι] [Nonempty κ] (hHa : Ha.IsHermitian)
    (hP : P.IsHermitian) (hC : C.IsHermitian) (hQ : Q.IsHermitian) (hQQ : Q * Q = Q)
    (hf : Function.Periodic f 1) (hb : Function.Periodic b 1) (hc : ContDiff ℝ ∞ f)
    (hcb : ContDiff ℝ ∞ b) (c η : ℝ) (r : GenArena κ) (x : KSigma (N + 1)) {ε T : ℝ}
    (hfree : ∀ s, 0 ≤ s → s ≤ T → arenaObs Q (arenaKick
      (idxFreeU hC (releasedFibreClock e Ha P C Q hf hb hc hcb c η s x)) r) ≤ ε)
    {t : ℝ} (ht0 : 0 ≤ t) (htT : t ≤ T) :
    arenaObs ((1 : Matrix ι ι ℂ) ⊗ₖ Q)
        ((idxArenaEquiv e).symm (releasedFibreFlow e Ha P C Q hf hb hc hcb c η t x).1)
      ≤ (Real.sqrt (1 - arenaObs ((1 : Matrix ι ι ℂ) ⊗ₖ arenaDM r)
            ((idxArenaEquiv e).symm x.1))
          + (1 + |η| * t) * Real.sqrt ε) ^ 2 := by
  have hA' := kronecker_isHermitian hHa (Matrix.isHermitian_one : (1 : Matrix κ κ ℂ).IsHermitian)
  have hB' := kronecker_isHermitian hP (Matrix.isHermitian_one : (1 : Matrix κ κ ℂ).IsHermitian)
  have hC' := kronecker_isHermitian (Matrix.isHermitian_one : (1 : Matrix ι ι ℂ).IsHermitian) hC
  have hQ' := kronecker_isHermitian (Matrix.isHermitian_one : (1 : Matrix ι ι ℂ).IsHermitian) hQ
  set Φ : ℝ → KSigma (N + 1) := fun u => releasedFibreFlow e Ha P C Q hf hb hc hcb c η u x
    with hΦ
  set g : ℝ → GenArena (ι × κ) := fun u => (idxArenaEquiv e).symm (Φ u).1 with hg
  set τ : ℝ → ℝ := fun s => releasedFibreClock e Ha P C Q hf hb hc hcb c η s x with hτdef
  set D : ℝ → Matrix κ κ ℂ := fun σ => arenaDM (arenaKick (idxFreeU hC σ) r) with hD
  -- Ehrenfest for every observable of the carriers
  have hE : ∀ (X : Matrix (ι × κ) (ι × κ) ℂ) (s : ℝ), HasDerivAt (fun u => arenaObs X (g u))
      (arenaObs (idxCommObs X (Ha ⊗ₖ (1 : Matrix κ κ ℂ))) (g s)
        + torusPotential hf (Φ s).2
          * arenaObs (idxCommObs X (P ⊗ₖ (1 : Matrix κ κ ℂ))) (g s)
        + c * (torusWindow hb (Φ s).2
          * arenaObs (idxCommObs X ((1 : Matrix ι ι ℂ) ⊗ₖ C)) (g s))
        + η * arenaObs (idxCommObs X ((1 : Matrix ι ι ℂ) ⊗ₖ Q)) (g s)) s := fun X s =>
    hasDerivAt_arenaObs_releasedFibre e hA' hB' hC' hQ' hf hb hc hcb c η X x s
  -- the clock
  have hΦc : Continuous Φ := continuous_integralFlow_time _ x
  have hwc : Continuous fun u => c * torusWindow hb (Φ u).2 :=
    continuous_const.mul
      ((contMDiff_torusWindow hb hcb).continuous.comp (continuous_snd.comp hΦc))
  have hτ : ∀ s, HasDerivAt τ (c * torusWindow hb (Φ s).2) s := fun s =>
    (hwc.integral_hasStrictDerivAt 0 s).hasDerivAt
  -- the projector of the free run moves by the commutator with `C`
  have hDfun : D = fun σ => exp (σ • ((-Complex.I) • C)) * arenaDM r
      * exp (σ • (Complex.I • C)) := by
    funext σ
    have hstar : ((idxFreeU hC σ).val)ᴴ = exp (σ • (Complex.I • C)) := by
      rw [idxFreeU_val, ← Matrix.exp_conjTranspose]
      congr 1
      rw [Matrix.conjTranspose_smul, Matrix.conjTranspose_smul, hC.eq]
      simp
    show arenaDM (arenaKick (idxFreeU hC σ) r) = _
    rw [arenaDM_kick, hstar, idxFreeU_val]
  have hDd : ∀ σ, HasDerivAt D (idxCommObs C (D σ)) σ := by
    intro σ
    rw [hDfun]
    have h := ((hasDerivAt_exp_smul_const' ((-Complex.I) • C) σ).mul_const (arenaDM r)).mul
      (hasDerivAt_exp_smul_const (Complex.I • C) σ)
    refine h.congr_deriv ?_
    simp only [idxCommObs, Matrix.smul_mul, Matrix.mul_smul, Matrix.mul_assoc]
    module
  have hMd : ∀ σ, HasDerivAt (fun σ' => (1 : Matrix ι ι ℂ) ⊗ₖ D σ')
      (idxCommObs ((1 : Matrix ι ι ℂ) ⊗ₖ C) ((1 : Matrix ι ι ℂ) ⊗ₖ D σ)) σ := by
    intro σ
    let L : Matrix κ κ ℂ →ₗ[ℝ] Matrix (ι × κ) (ι × κ) ℂ :=
      { toFun := fun X => (1 : Matrix ι ι ℂ) ⊗ₖ X
        map_add' := fun X Y => Matrix.kronecker_add _ X Y
        map_smul' := fun a X => Matrix.kronecker_smul a _ X }
    have h := (LinearMap.toContinuousLinearMap L).hasFDerivAt.comp_hasDerivAt σ (hDd σ)
    rw [idxCommObs_one_kronecker]
    exact h
  -- the fidelity with the free run at the clock
  have hF : ∀ s, HasDerivAt (fun u => arenaObs ((1 : Matrix ι ι ℂ) ⊗ₖ D (τ u)) (g u))
      (η * arenaObs (idxCommObs ((1 : Matrix ι ι ℂ) ⊗ₖ D (τ s))
        ((1 : Matrix ι ι ℂ) ⊗ₖ Q)) (g s)) s := by
    intro s
    have hM := (hMd (τ s)).scomp s (hτ s)
    have h := hasDerivAt_arenaObs_path (g := g)
      (M := fun u => (1 : Matrix ι ι ℂ) ⊗ₖ D (τ u)) hM (hE _ s) (hE _ s).continuousAt
    refine h.congr_deriv ?_
    rw [arenaObs_smul_real, idxCommObs_one_kronecker_kronecker_one,
      idxCommObs_one_kronecker_kronecker_one, arenaObs_zero',
      idxCommObs_swap ((1 : Matrix ι ι ℂ) ⊗ₖ C) ((1 : Matrix ι ι ℂ) ⊗ₖ D (τ s)),
      arenaObs_smul_real]
    ring
  have hOh : ∀ σ, ((1 : Matrix ι ι ℂ) ⊗ₖ D σ).IsHermitian := fun σ =>
    kronecker_isHermitian Matrix.isHermitian_one (arenaDM_isHermitian _)
  have hOO : ∀ σ, ((1 : Matrix ι ι ℂ) ⊗ₖ D σ) * ((1 : Matrix ι ι ℂ) ⊗ₖ D σ)
      = (1 : Matrix ι ι ℂ) ⊗ₖ D σ := fun σ => by
    rw [one_kronecker_mul, arenaDM_mul_self]
  have hQQ' : ((1 : Matrix ι ι ℂ) ⊗ₖ Q) * ((1 : Matrix ι ι ℂ) ⊗ₖ Q)
      = (1 : Matrix ι ι ℂ) ⊗ₖ Q := by
    rw [one_kronecker_mul, hQQ]
  have hε : 0 ≤ ε := (arenaObs_idem_nonneg hQ hQQ _).trans (hfree 0 le_rfl (ht0.trans htT))
  have hnorm : ∀ s, 0 ≤ s → s ≤ T →
      ‖((1 : Matrix ι ι ℂ) ⊗ₖ Q) * ((1 : Matrix ι ι ℂ) ⊗ₖ D (τ s))‖ ≤ Real.sqrt ε := by
    intro s h0 hT
    rw [one_kronecker_mul]
    refine (norm_one_kronecker_le _).trans ?_
    rw [norm_mul_arenaDM hQ hQQ]
    exact Real.sqrt_le_sqrt (hfree s h0 hT)
  set G : ℝ → ℝ := fun s => 1 - arenaObs ((1 : Matrix ι ι ℂ) ⊗ₖ D (τ s)) (g s) with hGdef
  have hGeq : ∀ s, G s = arenaObs (1 - (1 : Matrix ι ι ℂ) ⊗ₖ D (τ s)) (g s) := fun s =>
    (arenaObs_one_sub _ _).symm
  have hG0 : ∀ s, 0 ≤ G s := fun s => by
    rw [hGeq]
    exact arenaObs_idem_nonneg (Matrix.isHermitian_one.sub (hOh _)) (one_sub_idem (hOO _)) _
  have hGd : ∀ s, 0 ≤ s → s ≤ T → HasDerivAt G
      (-(η * arenaObs (idxCommObs ((1 : Matrix ι ι ℂ) ⊗ₖ D (τ s))
        ((1 : Matrix ι ι ℂ) ⊗ₖ Q)) (g s))) s := fun s _ _ => (hF s).const_sub 1
  have hGb : ∀ s, 0 ≤ s → s ≤ T →
      -(η * arenaObs (idxCommObs ((1 : Matrix ι ι ℂ) ⊗ₖ D (τ s))
        ((1 : Matrix ι ι ℂ) ⊗ₖ Q)) (g s))
      ≤ 2 * (|η| * Real.sqrt ε) * Real.sqrt (G s) := by
    intro s h0 hT
    have h1 := abs_arenaObs_idxCommObs_le (hOh (τ s)) (hOO (τ s)) hQ' (g s)
    rw [← hGeq] at h1
    have h2 := hnorm s h0 hT
    have h3 : |η * arenaObs (idxCommObs ((1 : Matrix ι ι ℂ) ⊗ₖ D (τ s))
        ((1 : Matrix ι ι ℂ) ⊗ₖ Q)) (g s)|
        ≤ |η| * (2 * Real.sqrt ε * Real.sqrt (G s)) := by
      rw [abs_mul]
      refine mul_le_mul_of_nonneg_left (h1.trans ?_) (abs_nonneg _)
      exact mul_le_mul_of_nonneg_right (by linarith) (Real.sqrt_nonneg _)
    calc -(η * arenaObs (idxCommObs ((1 : Matrix ι ι ℂ) ⊗ₖ D (τ s))
          ((1 : Matrix ι ι ℂ) ⊗ₖ Q)) (g s))
        ≤ |η * arenaObs (idxCommObs ((1 : Matrix ι ι ℂ) ⊗ₖ D (τ s))
          ((1 : Matrix ι ι ℂ) ⊗ₖ Q)) (g s)| := neg_le_abs _
      _ ≤ |η| * (2 * Real.sqrt ε * Real.sqrt (G s)) := h3
      _ = 2 * (|η| * Real.sqrt ε) * Real.sqrt (G s) := by ring
  have hsq := sqrt_le_sqrt_add_mul_of_deriv_le hG0 hGd hGb
    (mul_nonneg (abs_nonneg η) (Real.sqrt_nonneg ε)) ht0 htT
  have hG00 : G 0 = 1 - arenaObs ((1 : Matrix ι ι ℂ) ⊗ₖ arenaDM r)
      ((idxArenaEquiv e).symm x.1) := by
    have hτ0 : τ 0 = 0 := intervalIntegral.integral_same
    have hΦ0 : Φ 0 = x := integralFlow_zero _ x
    show 1 - arenaObs ((1 : Matrix ι ι ℂ) ⊗ₖ arenaDM (arenaKick (idxFreeU hC (τ 0)) r))
      ((idxArenaEquiv e).symm (Φ 0).1) = _
    rw [hτ0, hΦ0, idxFreeU_zero, arenaKick_one]
  have hfin := arenaObs_le_of_near (hOh (τ t)) (hOO (τ t)) hQ' hQQ' (g t)
  rw [← hGeq] at hfin
  refine hfin.trans (pow_le_pow_left₀ (by positivity) ?_ 2)
  have h4 := hnorm t ht0 htT
  rw [hG00] at hsq
  linarith

end Engine

/-! ### The detector's displacement on every fibre -/

section Shift

variable {ι κ : Type*} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]
  {Ha P : Matrix ι ι ℂ} {C Q : Matrix κ κ ℂ} {f b h : ℝ → ℝ} {N : ℕ}

variable (e : ι × κ ≃ Fin (N + 1))

set_option maxHeartbeats 800000 in
/-- ★★★ **The detector's displacement on every fibre, from the free return carrier.** The
arena of `hamiltonianFlow_released_detector` with any released matrix `C`, from any start
`x` of the carriers and the event's pointer and any `χ` of the detector. If the free run of
the return carrier from `r`, read at the clock, has `⟨Q⟩ ≤ ε` up to `T`, then for `t ≤ T` the
detector's displacement is at most `|h'(χ₂)| · 2 (√(1 − F₀) + (1 + |h(χ₂)| t) √ε)² t` in
absolute value. -/
theorem abs_stepShift_released_le [Nonempty ι] [Nonempty κ] (hHa : Ha.IsHermitian)
    (hP : P.IsHermitian) (hC : C.IsHermitian) (hQ : Q.IsHermitian) (hQQ : Q * Q = Q)
    (hf : Function.Periodic f 1) (hb : Function.Periodic b 1) (hh : Function.Periodic h 1)
    (hc : ContDiff ℝ ∞ f) (hcb : ContDiff ℝ ∞ b) (hch : ContDiff ℝ ∞ h) (c : ℝ)
    (r : GenArena κ) (x : KSigma (N + 1)) (χ : KTorus) {ε T : ℝ}
    (hfree : ∀ s, 0 ≤ s → s ≤ T → arenaObs Q (arenaKick
      (idxFreeU hC (releasedFibreClock e Ha P C Q hf hb hc hcb c (hh.lift χ.2) s x)) r) ≤ ε)
    {t : ℝ} (ht0 : 0 ≤ t) (htT : t ≤ T) :
    |stepShift
        (contMDiff_add_const_smul
          (contMDiff_coupledEnergy (Matrix.reindex e e (Ha ⊗ₖ (1 : Matrix κ κ ℂ)))
            (Matrix.reindex e e (P ⊗ₖ (1 : Matrix κ κ ℂ))) hf hc)
          (contMDiff_controlObs (Matrix.reindex e e ((1 : Matrix ι ι ℂ) ⊗ₖ C)) hb hcb) c)
        (contMDiff_sectorEnergy (contMDiff_schrodingerHamiltonian (m := ∞)
          (Matrix.reindex e e ((1 : Matrix ι ι ℂ) ⊗ₖ Q)))) hh hch (x, χ) t|
      ≤ |hh.deriv_periodic.lift χ.2|
        * (2 * (Real.sqrt (1 - arenaObs ((1 : Matrix ι ι ℂ) ⊗ₖ arenaDM r)
              ((idxArenaEquiv e).symm x.1))
            + (1 + |hh.lift χ.2| * t) * Real.sqrt ε) ^ 2 * t) := by
  have hHrel := contMDiff_add_const_smul
    (contMDiff_coupledEnergy (Matrix.reindex e e (Ha ⊗ₖ (1 : Matrix κ κ ℂ)))
      (Matrix.reindex e e (P ⊗ₖ (1 : Matrix κ κ ℂ))) hf hc)
    (contMDiff_controlObs (Matrix.reindex e e ((1 : Matrix ι ι ℂ) ⊗ₖ C)) hb hcb) c
  have hGq : ContMDiff 𝓘(ℝ, ArenaModel N) 𝓘(ℝ, ℝ) ∞ (sectorEnergy (schrodingerHamiltonian
      (Matrix.reindex e e ((1 : Matrix ι ι ℂ) ⊗ₖ Q)))) :=
    contMDiff_sectorEnergy (contMDiff_schrodingerHamiltonian (m := ∞) _)
  have hε : 0 ≤ ε := (arenaObs_idem_nonneg hQ hQQ _).trans (hfree 0 le_rfl (ht0.trans htT))
  have hF0 : 0 ≤ Real.sqrt (1 - arenaObs ((1 : Matrix ι ι ℂ) ⊗ₖ arenaDM r)
      ((idxArenaEquiv e).symm x.1)) := Real.sqrt_nonneg _
  unfold stepShift
  rw [abs_mul]
  refine mul_le_mul_of_nonneg_left ?_ (abs_nonneg _)
  have hint := intervalIntegral.norm_integral_le_of_norm_le_const (a := (0 : ℝ)) (b := t)
    (f := fun u => sectorEnergy (schrodingerHamiltonian
        (Matrix.reindex e e ((1 : Matrix ι ι ℂ) ⊗ₖ Q)))
      ((stepForm_isSymplectic (arenaForm_isSymplectic N)).hamiltonianFlow
        (contMDiff_stepEnergy hHrel hGq hh hch) u (x, χ)).1)
    (C := 2 * (Real.sqrt (1 - arenaObs ((1 : Matrix ι ι ℂ) ⊗ₖ arenaDM r)
          ((idxArenaEquiv e).symm x.1))
        + (1 + |hh.lift χ.2| * t) * Real.sqrt ε) ^ 2)
    (fun u hu => by
      rw [Set.uIoc_of_le ht0] at hu
      rw [hamiltonianFlow_stepEnergy (arenaForm_isSymplectic N) hHrel hGq hh hch u x χ]
      show ‖schrodingerHamiltonian (Matrix.reindex e e ((1 : Matrix ι ι ℂ) ⊗ₖ Q))
        (releasedFibreFlow e Ha P C Q hf hb hc hcb c (hh.lift χ.2) u x).1‖ ≤ _
      have hq := arenaObs_detector_releasedFibre_le e hHa hP hC hQ hQQ hf hb hc hcb c
        (hh.lift χ.2) r x hfree hu.1.le (hu.2.trans htT)
      have hq0 : 0 ≤ arenaObs ((1 : Matrix ι ι ℂ) ⊗ₖ Q) ((idxArenaEquiv e).symm
          (releasedFibreFlow e Ha P C Q hf hb hc hcb c (hh.lift χ.2) u x).1) :=
        arenaObs_idem_nonneg
          (kronecker_isHermitian (Matrix.isHermitian_one : (1 : Matrix ι ι ℂ).IsHermitian) hQ)
          (by rw [one_kronecker_mul, hQQ]) _
      rw [schrodingerHamiltonian, expectation_reindex_eq, Real.norm_eq_abs, abs_mul, abs_neg,
        abs_two, abs_of_nonneg hq0]
      have hmono : (Real.sqrt (1 - arenaObs ((1 : Matrix ι ι ℂ) ⊗ₖ arenaDM r)
            ((idxArenaEquiv e).symm x.1))
          + (1 + |hh.lift χ.2| * u) * Real.sqrt ε) ^ 2
          ≤ (Real.sqrt (1 - arenaObs ((1 : Matrix ι ι ℂ) ⊗ₖ arenaDM r)
            ((idxArenaEquiv e).symm x.1))
          + (1 + |hh.lift χ.2| * t) * Real.sqrt ε) ^ 2 := by
        refine pow_le_pow_left₀ (by have := hu.1.le; positivity) ?_ 2
        have h1 : |hh.lift χ.2| * u ≤ |hh.lift χ.2| * t :=
          mul_le_mul_of_nonneg_left hu.2 (abs_nonneg _)
        have h2 := mul_le_mul_of_nonneg_right (add_le_add_left h1 1) (Real.sqrt_nonneg ε)
        linarith
      linarith)
  rw [sub_zero, abs_of_nonneg ht0, Real.norm_eq_abs] at hint
  exact hint

end Shift

/-! ### The clock while the window is shut -/

section Clock

variable {ι κ : Type*} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]
  {Ha P : Matrix ι ι ℂ} {C Q : Matrix κ κ ℂ} {f b : ℝ → ℝ} {N : ℕ}

variable (e : ι × κ ≃ Fin (N + 1))

/-- ★★ **While the window is shut the event's pointer runs as on the arena without the
released term, on every fibre of the detector.** From a product ray: if the window vanishes
on `(lo, hi)` and the event pointer's angle of the coupled run stays in `(lo, hi)` up to `T`,
then up to `T` the pointer's two angles on the fibre `η` are `a₀ + Δ(u)` and `φ`. -/
theorem releasedFibreFlow_snd_of_shut (hHa : Ha.IsHermitian) (hP : P.IsHermitian)
    (hQ : Q.IsHermitian) (hf : Function.Periodic f 1) (hb : Function.Periodic b 1)
    (hc : ContDiff ℝ ∞ f) (hcb : ContDiff ℝ ∞ b) (c : ℝ) (C : Matrix κ κ ℂ) (η : ℝ)
    (pa : GenArena ι) (r : GenArena κ) (a₀ : ℝ) (φ : AddCircle (1 : ℝ)) {lo hi T : ℝ}
    (hT : 0 ≤ T) (hb0 : ∀ y, lo < y → y < hi → b y = 0)
    (hin : ∀ u, 0 ≤ u → u ≤ T → lo < a₀ + idxPointerShift hHa hP hf φ pa u
      ∧ a₀ + idxPointerShift hHa hP hf φ pa u < hi)
    {u : ℝ} (hu0 : 0 ≤ u) (huT : u ≤ T) :
    (releasedFibreFlow e Ha P C Q hf hb hc hcb c η u
        (idxArenaEquiv e (prodRay pa r), ((a₀ : AddCircle (1 : ℝ)), φ))).2
      = (((a₀ + idxPointerShift hHa hP hf φ pa u : ℝ) : AddCircle (1 : ℝ)), φ) := by
  have hηQ := isHermitian_real_smul hQ η
  have hW : IsOpen {p : KSigma (N + 1) | p.2.1 ∈ ((↑) : ℝ → AddCircle (1 : ℝ)) '' Ioo lo hi} :=
    (QuotientAddGroup.isOpenMap_coe _ isOpen_Ioo).preimage
      (continuous_fst.comp continuous_snd)
  have hWb : ∀ p ∈ {p : KSigma (N + 1) | p.2.1 ∈ ((↑) : ℝ → AddCircle (1 : ℝ)) '' Ioo lo hi},
      torusWindow hb p.2 = 0 := by
    rintro p ⟨y, hy, hyp⟩
    show hb.lift p.2.1 = 0
    rw [← hyp, Function.Periodic.lift_coe]
    exact hb0 y hy.1 hy.2
  have hE₀ : ∀ v, (arenaForm_isSymplectic N).hamiltonianFlow
      (contMDiff_coupledEnergy (Matrix.reindex e e (Ha ⊗ₖ (1 : Matrix κ κ ℂ)
          + (1 : Matrix ι ι ℂ) ⊗ₖ (((η : ℝ) : ℂ) • Q)))
        (Matrix.reindex e e (P ⊗ₖ (1 : Matrix κ κ ℂ))) hf hc) v
      (idxArenaEquiv e (prodRay pa r), ((a₀ : AddCircle (1 : ℝ)), φ))
      = (idxArenaEquiv e (prodRay (arenaKick (idxCarrierU hHa hP hf φ v) pa)
          (arenaKick (idxFreeU hηQ v) r)),
        (((a₀ + idxPointerShift hHa hP hf φ pa v : ℝ) : AddCircle (1 : ℝ)), φ)) := by
    intro v
    rw [hamiltonianFlow_coupledEnergy_reindex e (kronecker_add_isHermitian hHa hηQ)
      (kronecker_isHermitian hP (Matrix.isHermitian_one : (1 : Matrix κ κ ℂ).IsHermitian))
      hf hc v (prodRay pa r) ((a₀ : AddCircle (1 : ℝ)), φ),
      arenaKick_idxCarrierU_kronecker_add_prodRay hHa hP hηQ hf φ v pa r,
      idxPointerShift_kronecker_add hHa hP hηQ hf φ pa r v]
    rfl
  show ((arenaForm_isSymplectic N).hamiltonianFlow _ u _).2 = _
  rw [DifferentialForm.IsSymplectic.hamiltonianFlow_eq_of_eqOn_isOpen
    (arenaForm_isSymplectic N) _
    (contMDiff_coupledEnergy (Matrix.reindex e e (Ha ⊗ₖ (1 : Matrix κ κ ℂ)
        + (1 : Matrix ι ι ℂ) ⊗ₖ (((η : ℝ) : ℂ) • Q)))
      (Matrix.reindex e e (P ⊗ₖ (1 : Matrix κ κ ℂ))) hf hc) hW
    (fun p hp => releasedEnergy_eq_coupledEnergy_of_shut e hf hb c C η (hWb p hp)) hT
    (fun v hv0 hvT => by
      rw [hE₀ v]
      exact ⟨_, hin v hv0 hvT, rfl⟩) hu0 huT, hE₀ u]

omit [Fintype ι] [Fintype κ] in
/-- ★★ **The return carrier's clock**: for a window with values in `[0, 1]` and `c ≥ 0`, if
the window is shut along the run up to `T₀`, the clock at `s ≥ 0` is between `0` and
`c · max (s − T₀) 0`. -/
theorem releasedFibreClock_mem (hf : Function.Periodic f 1) (hb : Function.Periodic b 1)
    (hc : ContDiff ℝ ∞ f) (hcb : ContDiff ℝ ∞ b) {c : ℝ} (hc0 : 0 ≤ c) (η : ℝ)
    (hb0 : ∀ y, 0 ≤ b y) (hb1 : ∀ y, b y ≤ 1) (x : KSigma (N + 1)) {T₀ : ℝ} (hT₀ : 0 ≤ T₀)
    (hshut : ∀ u, 0 ≤ u → u ≤ T₀ →
      torusWindow hb (releasedFibreFlow e Ha P C Q hf hb hc hcb c η u x).2 = 0)
    {s : ℝ} (hs : 0 ≤ s) :
    0 ≤ releasedFibreClock e Ha P C Q hf hb hc hcb c η s x
      ∧ releasedFibreClock e Ha P C Q hf hb hc hcb c η s x ≤ c * max (s - T₀) 0 := by
  have hw0 : ∀ θ : KTorus, 0 ≤ torusWindow hb θ := fun θ => by
    obtain ⟨y, hy⟩ := QuotientAddGroup.mk_surjective θ.1
    show 0 ≤ hb.lift θ.1
    rw [← hy, Function.Periodic.lift_coe]
    exact hb0 y
  have hw1 : ∀ θ : KTorus, torusWindow hb θ ≤ 1 := fun θ => by
    obtain ⟨y, hy⟩ := QuotientAddGroup.mk_surjective θ.1
    show hb.lift θ.1 ≤ 1
    rw [← hy, Function.Periodic.lift_coe]
    exact hb1 y
  have hΦc : Continuous fun u => releasedFibreFlow e Ha P C Q hf hb hc hcb c η u x :=
    continuous_integralFlow_time _ x
  have hwc : Continuous fun u =>
      c * torusWindow hb (releasedFibreFlow e Ha P C Q hf hb hc hcb c η u x).2 :=
    continuous_const.mul
      ((contMDiff_torusWindow hb hcb).continuous.comp (continuous_snd.comp hΦc))
  refine ⟨intervalIntegral.integral_nonneg hs fun u _ => mul_nonneg hc0 (hw0 _), ?_⟩
  have hzero : ∀ s' : ℝ, 0 ≤ s' → s' ≤ T₀ →
      releasedFibreClock e Ha P C Q hf hb hc hcb c η s' x = 0 := by
    intro s' h0 h1
    have : (∫ u in (0 : ℝ)..s',
        c * torusWindow hb (releasedFibreFlow e Ha P C Q hf hb hc hcb c η u x).2)
        = ∫ _u in (0 : ℝ)..s', (0 : ℝ) :=
      intervalIntegral.integral_congr fun u hu => by
        rw [Set.uIcc_of_le h0] at hu
        show c * torusWindow hb (releasedFibreFlow e Ha P C Q hf hb hc hcb c η u x).2 = 0
        rw [hshut u hu.1 (hu.2.trans h1), mul_zero]
    show (∫ u in (0 : ℝ)..s',
      c * torusWindow hb (releasedFibreFlow e Ha P C Q hf hb hc hcb c η u x).2) = 0
    rw [this, intervalIntegral.integral_zero]
  rcases le_total s T₀ with hle | hle
  · rw [hzero s hs hle]
    exact mul_nonneg hc0 (le_max_right _ _)
  · have hsplit := intervalIntegral.integral_add_adjacent_intervals
      (hwc.intervalIntegrable (μ := volume) 0 T₀) (hwc.intervalIntegrable T₀ s)
    have h0 := hzero T₀ hT₀ le_rfl
    have hsecond : (∫ u in T₀..s,
        c * torusWindow hb (releasedFibreFlow e Ha P C Q hf hb hc hcb c η u x).2)
        ≤ ∫ _u in T₀..s, c :=
      intervalIntegral.integral_mono_on hle (hwc.intervalIntegrable T₀ s)
        intervalIntegrable_const fun u _ => by
          have := mul_le_mul_of_nonneg_left (hw1
            (releasedFibreFlow e Ha P C Q hf hb hc hcb c η u x).2) hc0
          linarith
    rw [intervalIntegral.integral_const, smul_eq_mul] at hsecond
    have hmax : max (s - T₀) 0 = s - T₀ := max_eq_left (sub_nonneg.2 hle)
    rw [hmax]
    show (∫ u in (0 : ℝ)..s,
      c * torusWindow hb (releasedFibreFlow e Ha P C Q hf hb hc hcb c η u x).2) ≤ _
    rw [← hsplit]
    have h0' : (∫ u in (0 : ℝ)..T₀,
        c * torusWindow hb (releasedFibreFlow e Ha P C Q hf hb hc hcb c η u x).2) = 0 := h0
    rw [h0', zero_add]
    linarith

end Clock

/-! ### The instance: not before the event's time plus the return's transit, on any fibre -/

section Instance

variable {N : ℕ}

/-- The numbers of the instance: a flow time `t ≤ 2000 S`, a rate `|D| ≤ κ/(27500 S)`, a
profile value `|F| ≤ κ/(165000 S)` and a free occupancy `1/(100 κ³)` give a displacement
below a sixth of a turn. -/
theorem transit_numbers {S κ t D F : ℝ} (hS : 0 < S) (hκ : 2 ≤ κ) (ht0 : 0 ≤ t)
    (ht : t ≤ 2000 * S) (hD : |D| ≤ κ / (27500 * S)) (hF : |F| ≤ κ / (165000 * S)) :
    |D| * (2 * (Real.sqrt (1 - 1) + (1 + |F| * t) * Real.sqrt (1 / (100 * κ ^ 3))) ^ 2 * t)
      < 1 / 6 := by
  have hκ0 : 0 < κ := by linarith
  have hX0 : 0 ≤ |F| * t := mul_nonneg (abs_nonneg F) ht0
  have hY0 : 0 ≤ |D| * t := mul_nonneg (abs_nonneg D) ht0
  have hX : |F| * t ≤ 2 * κ / 165 := by
    have e : κ / (165000 * S) * (2000 * S) = 2 * κ / 165 := by
      field_simp
      ring
    have := mul_le_mul hF ht ht0 (by positivity)
    linarith
  have hY : |D| * t ≤ 4 * κ / 55 := by
    have e : κ / (27500 * S) * (2000 * S) = 4 * κ / 55 := by
      field_simp
      ring
    have := mul_le_mul hD ht ht0 (by positivity)
    linarith
  have h1 : (1 + |F| * t) ^ 2 ≤ κ ^ 2 :=
    pow_le_pow_left₀ (by linarith) (by linarith) 2
  have h2 : |D| * t * (1 + |F| * t) ^ 2 ≤ 4 * κ / 55 * κ ^ 2 :=
    mul_le_mul hY h1 (sq_nonneg _) (by positivity)
  have e : |D| * (2 * (Real.sqrt (1 - 1) + (1 + |F| * t) * Real.sqrt (1 / (100 * κ ^ 3))) ^ 2
      * t) = |D| * t * (1 + |F| * t) ^ 2 * (2 / (100 * κ ^ 3)) := by
    rw [sub_self, Real.sqrt_zero, zero_add, mul_pow, Real.sq_sqrt (by positivity)]
    ring
  rw [e]
  have h3 : |D| * t * (1 + |F| * t) ^ 2 * (2 / (100 * κ ^ 3))
      ≤ 4 * κ / 55 * κ ^ 2 * (2 / (100 * κ ^ 3)) :=
    mul_le_mul_of_nonneg_right h2 (by positivity)
  have e2 : 4 * κ / 55 * κ ^ 2 * (2 / (100 * κ ^ 3)) = 8 / 5500 := by
    field_simp
    ring
  rw [e2] at h3
  linarith

set_option synthInstance.maxSize 1024 in
set_option maxHeartbeats 1600000 in
/-- ★★★ **Not before the event's time plus the return's transit, on every fibre.** The arena
and readout of UD-285 and UD-287. For `k ≥ 2`, `m ≥ 800 k³`, `n ≥ 100 k⁹` and
`0 ≤ θ ≤ 1250 m² (π/2 − 1/k)`: from the prepared carriers, the event pointer at `1/6` on
**any** fibre `φ`, and the detector's pointer **anywhere in its ready arc on any fibre**,
"the detector has counted `0` at `1250 m² (π/2 − 1/k) − θ + 1250 n² (π/2 − 1/k)`" is a
recorded fact of the run. The first term is the last flow time before the event carrier
reaches the far half; the second is the time the released return carrier needs to reach the
detector's half at its own speed, less the same margin. -/
theorem released_notBefore_transit {J K m n k : ℕ} (hk : 2 ≤ k) (hm : 0 < m) (hn : 0 < n)
    (hmk : 800 * k ^ 3 ≤ m) (hnk : 100 * k ^ 9 ≤ n) (hJ : 640000 * m ^ 3 ≤ J + 1)
    (hK : 640000 * n ^ 3 ≤ K + 1) {θ : ℝ} (hθ0 : 0 ≤ θ)
    (hθ1 : θ ≤ 1250 * (m : ℝ) ^ 2 * (Real.pi / 2 - 1 / (k : ℝ)))
    (e : (ZMod (J + 1) × Fin 2) × (ZMod (K + 1) × Fin 2) ≃ Fin (N + 1))
    (p₀ : CPN (N + 1)) (φ : AddCircle (1 : ℝ)) {χ : KTorus} (hχ : χ ∈ readyArc 2) :
    (((idxArenaEquiv e (prodRay
          (chainRay (finePacket (L := J + 1) m θ) (finePacket_ne_zero_at hm hJ θ))
          (chainRay (finePacket (L := K + 1) n 0) (finePacket_ne_zero hn hK))),
        ((((1 / 6 : ℝ) : ℝ) : AddCircle (1 : ℝ)), φ)), χ) :
        KSigma (N + 1) × KTorus)
      ∈ compatibleSet (releasedDetectorReadout e
          (diracHam (L := J + 1) (fineHop m (J + 1)) 3)
          (regionProj (farHalf (J + 1)))
          (diracHam (L := K + 1) (fineHop n (K + 1)) 3)
          (scaledTrainF_periodic (1 / (15000 * ((m : ℝ) ^ 2 + (n : ℝ) ^ 2))))
          (gateWindow_periodic (1 / 6)
            ((m : ℝ) ^ 2 / (375 * (k : ℝ) * ((m : ℝ) ^ 2 + (n : ℝ) ^ 2)))
            ((m : ℝ) ^ 2 / (7 * (k : ℝ) * ((m : ℝ) ^ 2 + (n : ℝ) ^ 2))) (4 / 5))
          (scaledTrainF_periodic ((k : ℝ) / (27500 * ((m : ℝ) ^ 2 + (n : ℝ) ^ 2))))
          (contDiff_scaledTrainF (1 / (15000 * ((m : ℝ) ^ 2 + (n : ℝ) ^ 2))))
          (contDiff_gateWindow (1 / 6)
            ((m : ℝ) ^ 2 / (375 * (k : ℝ) * ((m : ℝ) ^ 2 + (n : ℝ) ^ 2)))
            ((m : ℝ) ^ 2 / (7 * (k : ℝ) * ((m : ℝ) ^ 2 + (n : ℝ) ^ 2))) (4 / 5))
          (contDiff_scaledTrainF ((k : ℝ) / (27500 * ((m : ℝ) ^ 2 + (n : ℝ) ^ 2)))) 1
          (regionProj (farHalf (K + 1)))
          (chainRay (finePacket (L := K + 1) n 0) (finePacket_ne_zero hn hK)) p₀).semantics
        [TickReadout.startFact true
          (1250 * (m : ℝ) ^ 2 * (Real.pi / 2 - 1 / (k : ℝ)) - θ
            + 1250 * (n : ℝ) ^ 2 * (Real.pi / 2 - 1 / (k : ℝ))) 0] := by
  have hkr : (2 : ℝ) ≤ k := by exact_mod_cast hk
  have hk0 : (0 : ℝ) < k := by linarith
  have hmr : (0 : ℝ) < m := by exact_mod_cast hm
  have hnr : (0 : ℝ) < n := by exact_mod_cast hn
  have ha : (0 : ℝ) < (m : ℝ) ^ 2 := by positivity
  have hb : (0 : ℝ) < (n : ℝ) ^ 2 := by positivity
  have hS : (0 : ℝ) < (m : ℝ) ^ 2 + (n : ℝ) ^ 2 := by positivity
  have hπ := Real.pi_pos
  have hπ2 : Real.pi < 16 / 5 := by
    have := Real.pi_lt_d2
    norm_num at this ⊢
    linarith
  have hx0 : (0 : ℝ) < 1 / (k : ℝ) := by positivity
  obtain ⟨w0, w1, w2, w3, -, -, -⟩ := releasedLate_gate ha hb hkr
  have hs0 : 0 ≤ 1250 * (m : ℝ) ^ 2 * (Real.pi / 2 - 1 / (k : ℝ)) - θ := sub_nonneg.2 hθ1
  have hs1 : 1250 * (m : ℝ) ^ 2 * (Real.pi / 2 - 1 / (k : ℝ)) - θ ≤ 2000 * (m : ℝ) ^ 2 := by
    nlinarith
  have hHa := diracHam_isHermitian (L := J + 1) (fineHop m (J + 1)) 3
  have hP := regionProj_isHermitian (farHalf (J + 1))
  have hQ := regionProj_isHermitian (farHalf (K + 1))
  -- the event carrier's occupancy of the far half, on the fibre `φ`
  have hocc : ∀ s, 0 ≤ s → s ≤ 1250 * (m : ℝ) ^ 2 * (Real.pi / 2 - 1 / (k : ℝ)) - θ →
      arenaObs (regionProj (farHalf (J + 1)))
        (arenaKick (idxCarrierU hHa hP
          (scaledTrainF_periodic (1 / (15000 * ((m : ℝ) ^ 2 + (n : ℝ) ^ 2)))) φ s)
          (chainRay (finePacket (L := J + 1) m θ) (finePacket_ne_zero_at hm hJ θ)))
        ≤ (1 + |(scaledTrainF_periodic (1 / (15000 * ((m : ℝ) ^ 2 + (n : ℝ) ^ 2)))).lift φ|
            * (1250 * (m : ℝ) ^ 2 * (Real.pi / 2 - 1 / (k : ℝ)) - θ)) ^ 2 / (200 * (k : ℝ)) := by
    intro s hs hss
    have h1 := arenaObs_idem_idxCarrierU_le hHa hP (regionProj_mul_self _)
      (scaledTrainF_periodic (1 / (15000 * ((m : ℝ) ^ 2 + (n : ℝ) ^ 2)))) φ
      (chainRay (finePacket (L := J + 1) m θ) (finePacket_ne_zero_at hm hJ θ)) hs
      (ε := 1 / (200 * (k : ℝ))) (by positivity) (fun u hu0 hus => by
        have h2 := arenaObs_farHalf_finePacket_at_le (K := J) (k := 2 * k) hm hJ (by omega)
          (by nlinarith) hθ0 hu0 (θ := θ) (τ := u) (by
            push_cast
            have : (1 : ℝ) / (2 * (k : ℝ)) ≤ 1 / (k : ℝ) :=
              one_div_le_one_div_of_le hk0 (by linarith)
            nlinarith)
        have e2 : (1 : ℝ) / (100 * ((2 * k : ℕ) : ℝ)) = 1 / (200 * (k : ℝ)) := by
          push_cast
          ring
        rw [e2] at h2
        exact h2)
    refine h1.trans ?_
    rw [mul_one_div]
    refine div_le_div_of_nonneg_right ?_ (by positivity)
    exact pow_le_pow_left₀ (by positivity)
      (by nlinarith [abs_nonneg ((scaledTrainF_periodic
        (1 / (15000 * ((m : ℝ) ^ 2 + (n : ℝ) ^ 2)))).lift φ)]) 2
  -- the event pointer stays where the gate is shut
  have hshift : ∀ u, 0 ≤ u → u ≤ 1250 * (m : ℝ) ^ 2 * (Real.pi / 2 - 1 / (k : ℝ)) - θ →
      |idxPointerShift hHa hP
        (scaledTrainF_periodic (1 / (15000 * ((m : ℝ) ^ 2 + (n : ℝ) ^ 2)))) φ
        (chainRay (finePacket (L := J + 1) m θ) (finePacket_ne_zero_at hm hJ θ)) u|
        < (m : ℝ) ^ 2 / (375 * (k : ℝ) * ((m : ℝ) ^ 2 + (n : ℝ) ^ 2)) := by
    intro u hu0 hus
    have hF := abs_scaledTrainF_lift_le (1 / (15000 * ((m : ℝ) ^ 2 + (n : ℝ) ^ 2))) φ
    have hD := abs_scaledTrainF_deriv_lift_le (1 / (15000 * ((m : ℝ) ^ 2 + (n : ℝ) ^ 2))) φ
    rw [abs_of_pos (show (0 : ℝ) < 1 / (15000 * ((m : ℝ) ^ 2 + (n : ℝ) ^ 2)) by positivity)]
      at hF hD
    have hF' : |(scaledTrainF_periodic (1 / (15000 * ((m : ℝ) ^ 2 + (n : ℝ) ^ 2)))).lift φ|
        ≤ 1 / (90000 * ((m : ℝ) ^ 2 + (n : ℝ) ^ 2)) := by
      refine hF.trans (le_of_eq ?_)
      field_simp
      ring
    have hnum := notBefore_numbers ha hb hkr hs0 hs1 hF' hD
    have hint := intervalIntegral.norm_integral_le_of_norm_le_const
      (a := (0 : ℝ)) (b := u)
      (f := fun s => arenaObs (regionProj (farHalf (J + 1)))
        (arenaKick (idxCarrierU hHa hP
          (scaledTrainF_periodic (1 / (15000 * ((m : ℝ) ^ 2 + (n : ℝ) ^ 2)))) φ s)
          (chainRay (finePacket (L := J + 1) m θ) (finePacket_ne_zero_at hm hJ θ))))
      (fun s hs => by
        rw [Set.uIoc_of_le hu0] at hs
        rw [Real.norm_eq_abs, abs_of_nonneg (arenaObs_regionProj_nonneg _ _)]
        exact hocc s hs.1.le (hs.2.trans hus))
    rw [sub_zero, abs_of_nonneg hu0, Real.norm_eq_abs] at hint
    unfold idxPointerShift
    rw [abs_mul, abs_mul, abs_neg, abs_two]
    refine lt_of_le_of_lt ?_ hnum
    have hB0 : 0 ≤ (1 + |(scaledTrainF_periodic
        (1 / (15000 * ((m : ℝ) ^ 2 + (n : ℝ) ^ 2)))).lift φ|
          * (1250 * (m : ℝ) ^ 2 * (Real.pi / 2 - 1 / (k : ℝ)) - θ)) ^ 2 / (200 * (k : ℝ)) := by
      positivity
    exact mul_le_mul_of_nonneg_left
      (hint.trans (mul_le_mul_of_nonneg_left hus hB0)) (by positivity)
  -- the gate is shut on the open interval about `1/6`
  have hshut : ∀ y, 1 / 6 - (m : ℝ) ^ 2 / (375 * (k : ℝ) * ((m : ℝ) ^ 2 + (n : ℝ) ^ 2)) < y →
      y < 1 / 6 + (m : ℝ) ^ 2 / (375 * (k : ℝ) * ((m : ℝ) ^ 2 + (n : ℝ) ^ 2)) →
      gateWindow (1 / 6) ((m : ℝ) ^ 2 / (375 * (k : ℝ) * ((m : ℝ) ^ 2 + (n : ℝ) ^ 2)))
        ((m : ℝ) ^ 2 / (7 * (k : ℝ) * ((m : ℝ) ^ 2 + (n : ℝ) ^ 2))) (4 / 5) y = 0 := by
    intro y hy1 hy2
    unfold gateWindow
    refine arcWindow_eq_zero (by linarith) (by linarith) (by linarith) ?_ ?_
    · rw [abs_of_nonpos (by linarith)]
      linarith
    · rw [abs_of_nonpos (by linarith)]
      linarith
  -- the times
  have hHR := diracHam_isHermitian (L := K + 1) (fineHop n (K + 1)) 3
  have hpk : (0 : ℝ) ≤ Real.pi / 2 - 1 / (k : ℝ) := by
    have : (1 : ℝ) / (k : ℝ) ≤ 1 / 2 := one_div_le_one_div_of_le (by norm_num) hkr
    linarith [Real.pi_gt_three]
  have htr0 : 0 ≤ 1250 * (n : ℝ) ^ 2 * (Real.pi / 2 - 1 / (k : ℝ)) :=
    mul_nonneg (by positivity) hpk
  have ht1 : 1250 * (m : ℝ) ^ 2 * (Real.pi / 2 - 1 / (k : ℝ)) - θ
      + 1250 * (n : ℝ) ^ 2 * (Real.pi / 2 - 1 / (k : ℝ))
      ≤ 2000 * ((m : ℝ) ^ 2 + (n : ℝ) ^ 2) := by
    nlinarith
  -- the window along the run, on the detector's fibre
  have hwin : ∀ u, 0 ≤ u → u ≤ 1250 * (m : ℝ) ^ 2 * (Real.pi / 2 - 1 / (k : ℝ)) - θ →
      torusWindow (gateWindow_periodic (1 / 6)
          ((m : ℝ) ^ 2 / (375 * (k : ℝ) * ((m : ℝ) ^ 2 + (n : ℝ) ^ 2)))
          ((m : ℝ) ^ 2 / (7 * (k : ℝ) * ((m : ℝ) ^ 2 + (n : ℝ) ^ 2))) (4 / 5))
        (releasedFibreFlow e (diracHam (L := J + 1) (fineHop m (J + 1)) 3)
          (regionProj (farHalf (J + 1)))
          (diracHam (L := K + 1) (fineHop n (K + 1)) 3
            - ((arenaObs (diracHam (L := K + 1) (fineHop n (K + 1)) 3)
                (chainRay (finePacket (L := K + 1) n 0) (finePacket_ne_zero hn hK)) : ℝ) : ℂ)
              • (1 : Matrix (ZMod (K + 1) × Fin 2) (ZMod (K + 1) × Fin 2) ℂ))
          (regionProj (farHalf (K + 1)))
          (scaledTrainF_periodic (1 / (15000 * ((m : ℝ) ^ 2 + (n : ℝ) ^ 2))))
          (gateWindow_periodic (1 / 6)
            ((m : ℝ) ^ 2 / (375 * (k : ℝ) * ((m : ℝ) ^ 2 + (n : ℝ) ^ 2)))
            ((m : ℝ) ^ 2 / (7 * (k : ℝ) * ((m : ℝ) ^ 2 + (n : ℝ) ^ 2))) (4 / 5))
          (contDiff_scaledTrainF (1 / (15000 * ((m : ℝ) ^ 2 + (n : ℝ) ^ 2))))
          (contDiff_gateWindow (1 / 6)
            ((m : ℝ) ^ 2 / (375 * (k : ℝ) * ((m : ℝ) ^ 2 + (n : ℝ) ^ 2)))
            ((m : ℝ) ^ 2 / (7 * (k : ℝ) * ((m : ℝ) ^ 2 + (n : ℝ) ^ 2))) (4 / 5)) 1
          ((scaledTrainF_periodic ((k : ℝ) / (27500 * ((m : ℝ) ^ 2 + (n : ℝ) ^ 2)))).lift χ.2)
          u (idxArenaEquiv e (prodRay
            (chainRay (finePacket (L := J + 1) m θ) (finePacket_ne_zero_at hm hJ θ))
            (chainRay (finePacket (L := K + 1) n 0) (finePacket_ne_zero hn hK))),
          ((((1 / 6 : ℝ) : ℝ) : AddCircle (1 : ℝ)), φ))).2 = 0 := by
    intro u hu0 hus
    rw [releasedFibreFlow_snd_of_shut e hHa hP hQ _ _ _ _ 1 _ _ _ _ (1 / 6) φ hs0 hshut
      (fun v hv0 hvs => by
        have := abs_lt.1 (hshift v hv0 hvs)
        exact ⟨by linarith [this.1], by linarith [this.2]⟩) hu0 hus]
    show (gateWindow_periodic (1 / 6) _ _ (4 / 5)).lift
      (((1 / 6 + idxPointerShift hHa hP _ φ _ u : ℝ) : AddCircle (1 : ℝ))) = 0
    rw [Function.Periodic.lift_coe]
    have := abs_lt.1 (hshift u hu0 hus)
    exact hshut _ (by linarith [this.1]) (by linarith [this.2])
  -- the free return carrier at the clock keeps out of the detector's half
  have hk3 : (1 : ℕ) ≤ k ^ 3 := Nat.one_le_pow _ _ (by omega)
  have hnk' : 100 * (k ^ 3) ^ 3 ≤ n := by
    rw [← pow_mul]
    exact hnk
  have hfree : ∀ s, 0 ≤ s → s ≤ 1250 * (m : ℝ) ^ 2 * (Real.pi / 2 - 1 / (k : ℝ)) - θ
        + 1250 * (n : ℝ) ^ 2 * (Real.pi / 2 - 1 / (k : ℝ)) →
      arenaObs (regionProj (farHalf (K + 1))) (arenaKick
        (idxFreeU (sub_smul_one_isHermitian hHR
            (arenaObs (diracHam (L := K + 1) (fineHop n (K + 1)) 3)
              (chainRay (finePacket (L := K + 1) n 0) (finePacket_ne_zero hn hK))))
          (releasedFibreClock e (diracHam (L := J + 1) (fineHop m (J + 1)) 3)
            (regionProj (farHalf (J + 1)))
            (diracHam (L := K + 1) (fineHop n (K + 1)) 3
              - ((arenaObs (diracHam (L := K + 1) (fineHop n (K + 1)) 3)
                  (chainRay (finePacket (L := K + 1) n 0) (finePacket_ne_zero hn hK)) : ℝ) : ℂ)
                • (1 : Matrix (ZMod (K + 1) × Fin 2) (ZMod (K + 1) × Fin 2) ℂ))
            (regionProj (farHalf (K + 1)))
            (scaledTrainF_periodic (1 / (15000 * ((m : ℝ) ^ 2 + (n : ℝ) ^ 2))))
            (gateWindow_periodic (1 / 6)
              ((m : ℝ) ^ 2 / (375 * (k : ℝ) * ((m : ℝ) ^ 2 + (n : ℝ) ^ 2)))
              ((m : ℝ) ^ 2 / (7 * (k : ℝ) * ((m : ℝ) ^ 2 + (n : ℝ) ^ 2))) (4 / 5))
            (contDiff_scaledTrainF (1 / (15000 * ((m : ℝ) ^ 2 + (n : ℝ) ^ 2))))
            (contDiff_gateWindow (1 / 6)
              ((m : ℝ) ^ 2 / (375 * (k : ℝ) * ((m : ℝ) ^ 2 + (n : ℝ) ^ 2)))
              ((m : ℝ) ^ 2 / (7 * (k : ℝ) * ((m : ℝ) ^ 2 + (n : ℝ) ^ 2))) (4 / 5)) 1
            ((scaledTrainF_periodic
              ((k : ℝ) / (27500 * ((m : ℝ) ^ 2 + (n : ℝ) ^ 2)))).lift χ.2)
            s (idxArenaEquiv e (prodRay
              (chainRay (finePacket (L := J + 1) m θ) (finePacket_ne_zero_at hm hJ θ))
              (chainRay (finePacket (L := K + 1) n 0) (finePacket_ne_zero hn hK))),
            ((((1 / 6 : ℝ) : ℝ) : AddCircle (1 : ℝ)), φ))))
        (chainRay (finePacket (L := K + 1) n 0) (finePacket_ne_zero hn hK)))
      ≤ 1 / (100 * (k : ℝ) ^ 3) := by
    intro s hs0' hs1'
    obtain ⟨hc0, hc1⟩ := releasedFibreClock_mem e
      (Ha := diracHam (L := J + 1) (fineHop m (J + 1)) 3)
      (P := regionProj (farHalf (J + 1)))
      (C := diracHam (L := K + 1) (fineHop n (K + 1)) 3
        - ((arenaObs (diracHam (L := K + 1) (fineHop n (K + 1)) 3)
            (chainRay (finePacket (L := K + 1) n 0) (finePacket_ne_zero hn hK)) : ℝ) : ℂ)
          • (1 : Matrix (ZMod (K + 1) × Fin 2) (ZMod (K + 1) × Fin 2) ℂ))
      (Q := regionProj (farHalf (K + 1)))
      (scaledTrainF_periodic (1 / (15000 * ((m : ℝ) ^ 2 + (n : ℝ) ^ 2))))
      (gateWindow_periodic (1 / 6)
        ((m : ℝ) ^ 2 / (375 * (k : ℝ) * ((m : ℝ) ^ 2 + (n : ℝ) ^ 2)))
        ((m : ℝ) ^ 2 / (7 * (k : ℝ) * ((m : ℝ) ^ 2 + (n : ℝ) ^ 2))) (4 / 5))
      (contDiff_scaledTrainF (1 / (15000 * ((m : ℝ) ^ 2 + (n : ℝ) ^ 2))))
      (contDiff_gateWindow (1 / 6)
        ((m : ℝ) ^ 2 / (375 * (k : ℝ) * ((m : ℝ) ^ 2 + (n : ℝ) ^ 2)))
        ((m : ℝ) ^ 2 / (7 * (k : ℝ) * ((m : ℝ) ^ 2 + (n : ℝ) ^ 2))) (4 / 5))
      (zero_le_one : (0 : ℝ) ≤ 1)
      ((scaledTrainF_periodic ((k : ℝ) / (27500 * ((m : ℝ) ^ 2 + (n : ℝ) ^ 2)))).lift χ.2)
      (gateWindow_nonneg _ _ _ _) (gateWindow_le_one _ _ _ _) _ hs0 hwin hs0'
    rw [arenaKick_congr_smul (idxFreeU_sub_smul_one_val hHR _ _)]
    have hmax : max (s - (1250 * (m : ℝ) ^ 2 * (Real.pi / 2 - 1 / (k : ℝ)) - θ)) 0
        ≤ 1250 * (n : ℝ) ^ 2 * (Real.pi / 2 - 1 / (k : ℝ)) :=
      max_le (by linarith) htr0
    have hkk : (1 : ℝ) / ((k ^ 3 : ℕ) : ℝ) ≤ 1 / (k : ℝ) := by
      push_cast
      refine one_div_le_one_div_of_le hk0 ?_
      nlinarith [sq_nonneg ((k : ℝ) - 1)]
    have h := arenaObs_farHalf_finePacket_le hn hK hk3 hnk' hc0 (by
      have h5 : 1250 * (n : ℝ) ^ 2 * (Real.pi / 2 - 1 / (k : ℝ))
          ≤ 1250 * (n : ℝ) ^ 2 * (Real.pi / 2 - 1 / ((k ^ 3 : ℕ) : ℝ)) :=
        mul_le_mul_of_nonneg_left (by linarith) (by positivity)
      linarith)
    have e3 : (1 : ℝ) / (100 * ((k ^ 3 : ℕ) : ℝ)) = 1 / (100 * (k : ℝ) ^ 3) := by
      push_cast
      ring
    rw [e3] at h
    exact h
  unfold releasedDetectorReadout
  refine step_record_zero_of_abs_shift _ _ _ _ p₀ _ hχ fun u hu0 hus => ?_
  have hbound := abs_stepShift_released_le e hHa hP
    (sub_smul_one_isHermitian hHR
      (arenaObs (diracHam (L := K + 1) (fineHop n (K + 1)) 3)
        (chainRay (finePacket (L := K + 1) n 0) (finePacket_ne_zero hn hK))))
    hQ (regionProj_mul_self _)
    (scaledTrainF_periodic (1 / (15000 * ((m : ℝ) ^ 2 + (n : ℝ) ^ 2))))
    (gateWindow_periodic (1 / 6)
      ((m : ℝ) ^ 2 / (375 * (k : ℝ) * ((m : ℝ) ^ 2 + (n : ℝ) ^ 2)))
      ((m : ℝ) ^ 2 / (7 * (k : ℝ) * ((m : ℝ) ^ 2 + (n : ℝ) ^ 2))) (4 / 5))
    (scaledTrainF_periodic ((k : ℝ) / (27500 * ((m : ℝ) ^ 2 + (n : ℝ) ^ 2))))
    (contDiff_scaledTrainF (1 / (15000 * ((m : ℝ) ^ 2 + (n : ℝ) ^ 2))))
    (contDiff_gateWindow (1 / 6)
      ((m : ℝ) ^ 2 / (375 * (k : ℝ) * ((m : ℝ) ^ 2 + (n : ℝ) ^ 2)))
      ((m : ℝ) ^ 2 / (7 * (k : ℝ) * ((m : ℝ) ^ 2 + (n : ℝ) ^ 2))) (4 / 5))
    (contDiff_scaledTrainF ((k : ℝ) / (27500 * ((m : ℝ) ^ 2 + (n : ℝ) ^ 2)))) 1
    (chainRay (finePacket (L := K + 1) n 0) (finePacket_ne_zero hn hK))
    (idxArenaEquiv e (prodRay
        (chainRay (finePacket (L := J + 1) m θ) (finePacket_ne_zero_at hm hJ θ))
        (chainRay (finePacket (L := K + 1) n 0) (finePacket_ne_zero hn hK))),
      ((((1 / 6 : ℝ) : ℝ) : AddCircle (1 : ℝ)), φ)) χ hfree hu0 hus
  rw [Equiv.symm_apply_apply, arenaObs_one_kronecker, arenaObs_arenaDM_self] at hbound
  refine lt_of_le_of_lt hbound ?_
  have hD := abs_scaledTrainF_deriv_lift_le ((k : ℝ) / (27500 * ((m : ℝ) ^ 2 + (n : ℝ) ^ 2))) χ.2
  have hF := abs_scaledTrainF_lift_le ((k : ℝ) / (27500 * ((m : ℝ) ^ 2 + (n : ℝ) ^ 2))) χ.2
  rw [abs_of_pos (show (0 : ℝ) < (k : ℝ) / (27500 * ((m : ℝ) ^ 2 + (n : ℝ) ^ 2))
    by positivity)] at hD hF
  have hF' : |(scaledTrainF_periodic
      ((k : ℝ) / (27500 * ((m : ℝ) ^ 2 + (n : ℝ) ^ 2)))).lift χ.2|
      ≤ (k : ℝ) / (165000 * ((m : ℝ) ^ 2 + (n : ℝ) ^ 2)) := by
    refine hF.trans (le_of_eq ?_)
    field_simp
    ring
  exact transit_numbers hS hkr hu0 (hus.trans ht1) hD hF'

end Instance

end CSD.RecordLayer

end
