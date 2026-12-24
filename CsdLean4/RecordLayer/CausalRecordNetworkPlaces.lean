/-
Copyright (c) 2026 Zayn Blore. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zayn Blore
-/
module

public import CsdLean4.RecordLayer.CausalRecordNetworkRun

/-!
# The network with a carrier that has places: a square of four sites

**Category:** 7-SigmaLayer (the record layer). BACKLOG #447, RS7 ("Causally generated event
networks"): a carrier with places. Assumptions UA-20 and UA-22 (c); no new assumption.

In `RecordLayer/CausalRecordNetworkRun.lean` the carrier has levels. Here it hops on the four
corners of a square, with amplitude `1/2` along each edge. The release generator is that
hopping energy (UA-22 (c) with `Ē = 0`): while `A`'s window is open the carrier spreads from
`A`'s corner over the square. Detector `B` sits at a corner next to `A`'s (one edge away) and
detector `C` at the opposite corner (two edges away). The matrices are written in the
eigenbasis of the hopping energy, where every entry is rational.

After the clock `κ` the carrier's weight is `cos⁴(κ/2)` at `A`'s corner, `sin²κ / 4` at each
neighbour and `sin⁴(κ/2)` at the opposite corner. The detectors read four times the weight.

* `sqC`, `sqB`, `sqGB`, `sqGC`, `sqVec`, ★★ `sqGB_released` (`sin²κ`), ★★ `sqGC_released`
  (`(1 − cos κ)²`);
* `squareNet`, `squareRun`, `squareRun_mem_starts`, `sq_flow`, `sq_pointers`;
* ★★ `sqFarRate_le_sqNearRate`, `sqFar_le_sqNear` — **the far corner reads no more than the
  near one** while the clock has not passed a quarter turn;
* ★ `sq_plateau_rates`, `sq_late`;
* ★★★ `square_network` — **both prepared starts are starts of the network (so each detector
  rests while `A` has not displayed); from the carrier at `A`'s corner both detectors have
  displayed by the flow time `3`; at every flow time up to `5/2`, if the detector two edges away
  displays then the detector one edge away displays; with no carrier nothing displays.**

## Exact scope

* **Four places, one distance comparison.** The statement about distance is "not before", for
  two detectors at one and two edges, up to the flow time `5/2`. There is no packet, no speed,
  no transit time as a number, and no lattice larger than the square.
* **The far detector is not held by the near one**: they are not coupled. The order between
  them comes from the carrier's hopping.
* **On the fibres where the profiles vanish.** No open set of starts is proved here.
* **The arenas of #437**, with a packet on a ring and a transit time, are not joined to the
  network: there the link `A` → released carrier → `B` is `narrowMeeting_record_transmission`.

References: `specs/BACKLOG.md` #447 (RS7), #437; `specs/unified-record-spacetime-plan.md`
(UA-20, UA-22, UO-26, UD-396); `RecordLayer/CausalRecordNetwork.lean` (`RecordNet`,
`RecordNet.flow_start`, `RecordNet.heldBy_A_B`, `RecordNet.network_order`);
`RecordLayer/CausalRecordNetworkRun.lean` (`runB`, `runI`, `runI_plateau_bounds`);
`RecordLayer/RecordTransmission.lean` (`narrowMeeting_record_transmission`);
`specs/future-work.md`.
-/

@[expose] public section

noncomputable section

open CSD.SigmaLayer CSD.LF4 Projectivization MeasureTheory Set Matrix.UnitaryGroup
open scoped Manifold ContDiff Matrix LinearAlgebra.Projectivization Topology

namespace CSD.RecordLayer

/-! ### A carrier that hops on a square of four places -/

/-- The hopping energy's levels, in the basis that diagonalises it: `1`, `0`, `0`, `−1` on the
square, `0` on the absent level. -/
def sqD : Fin 5 → ℂ := ![1, 0, 0, -1, 0]

/-- **The hopping energy of the square** (hopping amplitude `1/2` along each of its four
edges), in its own eigenbasis; the fifth level is "no carrier". -/
def sqC : Matrix (Fin 5) (Fin 5) ℂ := Matrix.diagonal sqD

/-- **The source observable**: `−1/8` on the four levels of a present carrier. -/
def sqB : Matrix (Fin 5) (Fin 5) ℂ :=
  Matrix.diagonal ![-(1 / 8), -(1 / 8), -(1 / 8), -(1 / 8), 0]

/-- The place next to the source, in the eigenbasis (up to the factor `1/2`). -/
def sqNearVec : Fin 5 → ℂ := ![1, 1, -1, -1, 0]

/-- The place opposite the source, in the eigenbasis (up to the factor `1/2`). -/
def sqFarVec : Fin 5 → ℂ := ![1, -1, -1, 1, 0]

/-- **The observable of the detector at the near place**: `−2` times the projector on it. -/
def sqGB : Matrix (Fin 5) (Fin 5) ℂ := Matrix.of fun i j => -(1 / 2) * sqNearVec i * sqNearVec j

/-- **The observable of the detector at the far place**: `−2` times the projector on it. -/
def sqGC : Matrix (Fin 5) (Fin 5) ℂ := Matrix.of fun i j => -(1 / 2) * sqFarVec i * sqFarVec j

theorem sqC_isHermitian : sqC.IsHermitian := by
  rw [sqC, Matrix.isHermitian_diagonal_iff]
  intro i
  fin_cases i <;> simp [sqD, isSelfAdjoint_iff]

theorem sqB_isHermitian : sqB.IsHermitian := by
  rw [sqB, Matrix.isHermitian_diagonal_iff]
  intro i
  fin_cases i <;> simp [isSelfAdjoint_iff]

theorem sqC_mul_sqB : sqC * sqB = sqB * sqC := by
  rw [sqC, sqB, Matrix.diagonal_mul_diagonal, Matrix.diagonal_mul_diagonal]
  exact congrArg Matrix.diagonal (funext fun i => mul_comm _ _)

theorem sqU_val (κ : ℝ) :
    (Matrix.schrodingerUnitary sqC_isHermitian κ : Matrix (Fin 5) (Fin 5) ℂ)
      = Matrix.diagonal fun j => Complex.exp (κ * (-Complex.I * sqD j)) := by
  rw [schrodingerUnitary_val, sqC, ← Matrix.diagonal_smul, Matrix.exp_smul_diagonal]
  rfl

/-- **The carrier at the source's place** with amplitude `a`, and `δ` on the absent level. -/
def sqVec (a δ : ℝ) : EuclideanSpace ℂ (Fin 5) := !₂[(a : ℂ), a, a, a, δ]

theorem norm_sqVec_sq (a δ : ℝ) : ‖sqVec a δ‖ ^ 2 = 4 * a ^ 2 + δ ^ 2 := by
  rw [EuclideanSpace.norm_sq_eq]
  simp [sqVec, Fin.sum_univ_five]
  ring

/-- ★★ **The reading at the near place** after the release has run for the clock `κ`. -/
theorem sqGB_released (a δ : ℝ) (hv : sqVec a δ ≠ 0) (κ : ℝ) :
    schrodingerHamiltonian sqGB
        (Matrix.schrodingerUnitary sqC_isHermitian κ • mk ℂ (sqVec a δ) hv)
      = 4 * a ^ 2 * Real.sin κ ^ 2 / (4 * a ^ 2 + δ ^ 2) := by
  have hU : ((Matrix.schrodingerUnitary sqC_isHermitian κ).val)ᴴ
      * (Matrix.schrodingerUnitary sqC_isHermitian κ).val = 1 := by
    have hmem := (Matrix.schrodingerUnitary sqC_isHermitian κ).property
    rwa [Matrix.mem_unitaryGroup_iff', Matrix.star_eq_conjTranspose] at hmem
  rw [smul_mk_eq_mk, schrodingerHamiltonian, expectation_mk,
    Matrix.norm_toEuclideanLin_of_isom hU, norm_sqVec_sq, PiLp.inner_apply, Fin.sum_univ_five]
  simp only [sqU_val]
  simp [sqGB, sqNearVec, sqVec, sqD, Matrix.mulVec, dotProduct, Fin.sum_univ_five,
    Matrix.diagonal_apply, Complex.exp_re, Complex.exp_im]
  ring

/-- ★★ **The reading at the far place** after the release has run for the clock `κ`. -/
theorem sqGC_released (a δ : ℝ) (hv : sqVec a δ ≠ 0) (κ : ℝ) :
    schrodingerHamiltonian sqGC
        (Matrix.schrodingerUnitary sqC_isHermitian κ • mk ℂ (sqVec a δ) hv)
      = 4 * a ^ 2 * (1 - Real.cos κ) ^ 2 / (4 * a ^ 2 + δ ^ 2) := by
  have hU : ((Matrix.schrodingerUnitary sqC_isHermitian κ).val)ᴴ
      * (Matrix.schrodingerUnitary sqC_isHermitian κ).val = 1 := by
    have hmem := (Matrix.schrodingerUnitary sqC_isHermitian κ).property
    rwa [Matrix.mem_unitaryGroup_iff', Matrix.star_eq_conjTranspose] at hmem
  rw [smul_mk_eq_mk, schrodingerHamiltonian, expectation_mk,
    Matrix.norm_toEuclideanLin_of_isom hU, norm_sqVec_sq, PiLp.inner_apply, Fin.sum_univ_five]
  simp only [sqU_val]
  simp [sqGC, sqFarVec, sqVec, sqD, Matrix.mulVec, dotProduct, Fin.sum_univ_five,
    Matrix.diagonal_apply, Complex.exp_re, Complex.exp_im]
  ring

theorem sqGB_start (a δ : ℝ) (hv : sqVec a δ ≠ 0) :
    schrodingerHamiltonian sqGB (mk ℂ (sqVec a δ) hv) = 0 := by
  have h := sqGB_released a δ hv 0
  rw [schrodingerUnitary_zero_smul] at h
  rw [h]
  simp

theorem sqGC_start (a δ : ℝ) (hv : sqVec a δ ≠ 0) :
    schrodingerHamiltonian sqGC (mk ℂ (sqVec a δ) hv) = 0 := by
  have h := sqGC_released a δ hv 0
  rw [schrodingerUnitary_zero_smul] at h
  rw [h]
  simp

theorem sqC_start (a δ : ℝ) (hv : sqVec a δ ≠ 0) :
    schrodingerHamiltonian sqC (mk ℂ (sqVec a δ) hv) = 0 := by
  rw [schrodingerHamiltonian, expectation_mk, PiLp.inner_apply, Fin.sum_univ_five]
  simp [sqC, sqD, sqVec, Matrix.mulVec, dotProduct, Matrix.diagonal_apply]
  refine Or.inl ?_
  rw [← Complex.ofReal_pow, Complex.ofReal_re, sq_abs]
  ring

theorem sqB_start (a δ : ℝ) (hv : sqVec a δ ≠ 0) :
    schrodingerHamiltonian sqB (mk ℂ (sqVec a δ) hv) = a ^ 2 / (4 * a ^ 2 + δ ^ 2) := by
  rw [schrodingerHamiltonian, expectation_mk, norm_sqVec_sq, PiLp.inner_apply,
    Fin.sum_univ_five]
  simp [sqB, sqVec, Matrix.mulVec, dotProduct, Matrix.diagonal_apply]
  ring

theorem sqVec_ne_zero {a δ : ℝ} (h : 4 * a ^ 2 + δ ^ 2 ≠ 0) : sqVec a δ ≠ 0 := fun e => h (by
  rw [← norm_sqVec_sq, e, norm_zero]
  norm_num)

/-! ### The network on the square -/

/-- **The network on the square**: the release generator is the hopping energy, with strength
`π`; detector `B` is at the place next to the source and detector `C` at the place opposite. -/
def squareNet : RecordNet 4 where
  B₀ := sqB
  C₀ := sqC
  GB := sqGB
  GC := sqGC
  f := rampF
  g := rampF
  b := runB
  w := runW
  c := Real.pi
  hf := rampF_periodic
  hcf := contDiff_rampF
  hg := rampF_periodic
  hcg := contDiff_rampF
  hb := arcWindow_periodic _ _ _
  hcb := contDiff_arcWindow _ _ _
  hw := arcWindow_periodic _ _ _
  hcw := contDiff_arcWindow _ _ _
  hB₀ := sqB_isHermitian
  hC₀ := sqC_isHermitian
  hCB := sqC_mul_sqB
  b_supp := fun _ hθ => arcWindow_lift_eq_zero (by norm_num) (by norm_num) (by norm_num) hθ
  w_supp := fun _ hθ => arcWindow_lift_eq_zero (by norm_num) (by norm_num) (by norm_num) hθ

/-- The prepared start on the square. -/
def squareRun (a δ : ℝ) (hv : sqVec a δ ≠ 0) : Tower 4 3 :=
  netStart (mk ℂ (sqVec a δ) hv) netTheta netTheta netTheta netTheta

theorem squareRun_mem_starts (a δ : ℝ) (hv : sqVec a δ ≠ 0) : squareRun a δ hv ∈ squareNet.starts :=
  ⟨mk ℂ (sqVec a δ) hv, 1 / 12, ((0 : ℝ) : AddCircle (1 : ℝ)), netTheta, netTheta, netTheta,
    rfl, rampF_lift_zero, rampF_lift_zero, rampF_lift_zero, rampF_lift_zero,
    sqC_start a δ hv, sqGB_start a δ hv, sqGC_start a δ hv,
    netTheta_mem_readyArc, netTheta_mem_readyArc, netTheta_mem_readyArc⟩

theorem sq_flow (a δ : ℝ) (hv : sqVec a δ ≠ 0) (t : ℝ) :
    squareNet.flow t (squareRun a δ hv)
      = netStart (squareNet.ray (mk ℂ (sqVec a δ) hv) (1 / 12) ((0 : ℝ) : AddCircle (1 : ℝ)) t)
          (((squareNet.angle (mk ℂ (sqVec a δ) hv) (1 / 12) ((0 : ℝ) : AddCircle (1 : ℝ)) t :
            ℝ) : AddCircle (1 : ℝ)), ((0 : ℝ) : AddCircle (1 : ℝ)))
          (pshift (squareNet.shift sqGB 1 (mk ℂ (sqVec a δ) hv) (1 / 12)
            ((0 : ℝ) : AddCircle (1 : ℝ)) t) netTheta)
          (pshift (squareNet.shift sqGC 1 (mk ℂ (sqVec a δ) hv) (1 / 12)
            ((0 : ℝ) : AddCircle (1 : ℝ)) t) netTheta)
          (pshift (squareNet.shiftD (mk ℂ (sqVec a δ) hv) (1 / 12)
            ((0 : ℝ) : AddCircle (1 : ℝ)) netTheta netTheta netTheta t) netTheta) := by
  have h := squareNet.flow_start (x := mk ℂ (sqVec a δ) hv) (1 / 12)
    (φ := ((0 : ℝ) : AddCircle (1 : ℝ))) (θB := netTheta) (θC := netTheta) (θD := netTheta)
    rampF_lift_zero rampF_lift_zero rampF_lift_zero rampF_lift_zero (sqC_start a δ hv) t
  have hζ : squareNet.hg.deriv_periodic.lift netTheta.2 = 1 := rampF_deriv_lift_zero
  rw [hζ] at h
  exact h

theorem sq_angle {x : CPN 5} {σ : ℝ} (hσ : schrodingerHamiltonian sqB x = σ) (u : ℝ) :
    squareNet.angle x (1 / 12) ((0 : ℝ) : AddCircle (1 : ℝ)) u = 1 / 12 + u * σ := by
  show 1 / 12 + rampF_periodic.deriv_periodic.lift ((0 : ℝ) : AddCircle (1 : ℝ))
    * (u * schrodingerHamiltonian sqB x) = _
  rw [rampF_deriv_lift_zero, hσ, one_mul]

/-! ### The timeline on the square -/

theorem runI_nonneg {t : ℝ} (ht : 0 ≤ t) : 0 ≤ runI t := by
  have h := monotone_primitive_zero continuous_runB_angle (fun _ => arcWindow_nonneg _ _ _ _) ht
  have e : runI 0 = 0 := intervalIntegral.integral_same
  have h' : runI 0 ≤ runI t := h
  linarith

theorem runI_le {t : ℝ} (ht : t ≤ 23 / 4) : runI t ≤ 1 / 2 := by
  have h : runI t ≤ runI (23 / 4) :=
    monotone_primitive_zero continuous_runB_angle (fun _ => arcWindow_nonneg _ _ _ _) ht
  rw [runI_plateau (by norm_num) le_rfl] at h
  exact h.trans runI_plateau_bounds.2

/-- **The near detector's rate**: `sin²` of the released clock `π · runI`. -/
def sqNearRate (u : ℝ) : ℝ := Real.sin (Real.pi * runI u) ^ 2

/-- **The far detector's rate**: `(1 − cos)²` of the same clock. -/
def sqFarRate (u : ℝ) : ℝ := (1 - Real.cos (Real.pi * runI u)) ^ 2

theorem continuous_runI : Continuous runI := continuous_primitive_zero continuous_runB_angle

theorem continuous_sqNearRate : Continuous sqNearRate :=
  (Real.continuous_sin.comp (continuous_const.mul continuous_runI)).pow 2

theorem continuous_sqFarRate : Continuous sqFarRate :=
  (continuous_const.sub (Real.continuous_cos.comp (continuous_const.mul continuous_runI))).pow 2

/-- ★★ **The far place reads no more than the near place** while the carrier's clock has not
passed a quarter turn, that is up to the flow time `23/4`. -/
theorem sqFarRate_le_sqNearRate {u : ℝ} (h0 : 0 ≤ u) (h1 : u ≤ 23 / 4) :
    sqFarRate u ≤ sqNearRate u := by
  have hπ := Real.pi_pos
  have hI0 := runI_nonneg h0
  have hI1 := runI_le h1
  have hc : 0 ≤ Real.cos (Real.pi * runI u) :=
    Real.cos_nonneg_of_mem_Icc ⟨by nlinarith, by nlinarith⟩
  have hc1 := Real.cos_le_one (Real.pi * runI u)
  have hs := Real.sin_sq_add_cos_sq (Real.pi * runI u)
  unfold sqFarRate sqNearRate
  nlinarith

/-- The near detector's displacement. -/
def sqNear (t : ℝ) : ℝ := ∫ u in (0 : ℝ)..t, sqNearRate u

/-- The far detector's displacement. -/
def sqFar (t : ℝ) : ℝ := ∫ u in (0 : ℝ)..t, sqFarRate u

theorem sqFar_le_sqNear {t : ℝ} (h0 : 0 ≤ t) (h1 : t ≤ 23 / 4) : sqFar t ≤ sqNear t :=
  intervalIntegral.integral_mono_on h0 (continuous_sqFarRate.intervalIntegrable 0 t)
    (continuous_sqNearRate.intervalIntegrable 0 t)
    fun _ hu => sqFarRate_le_sqNearRate hu.1 (hu.2.trans h1)

theorem sqNearRate_nonneg (u : ℝ) : 0 ≤ sqNearRate u := sq_nonneg _

theorem sqFarRate_nonneg (u : ℝ) : 0 ≤ sqFarRate u := sq_nonneg _

theorem sqNearRate_early {u : ℝ} (h0 : 0 ≤ u) (h1 : u ≤ 7 / 4) : sqNearRate u = 0 := by
  rw [sqNearRate, runI_early h0 h1]
  simp

theorem sqNear_le {t : ℝ} (h0 : 0 ≤ t) : sqNear t ≤ max 0 (t - 7 / 4) := by
  rcases le_total t (7 / 4) with h | h
  · have e : sqNear t = 0 :=
      intervalIntegral_eq_zero_of_Ico h0 fun _ hu0 hu => sqNearRate_early hu0 (hu.le.trans h)
    rw [e]
    exact le_max_left _ _
  · have hb := (primitive_bounds continuous_sqNearRate h (m := 0) (M := 1)
      (fun u _ _ => sqNearRate_nonneg u) (fun u _ _ => Real.sin_sq_le_one _)).2
    have e : sqNear (7 / 4) = 0 :=
      intervalIntegral_eq_zero_of_Ico (by norm_num) fun _ hu0 hu => sqNearRate_early hu0 hu.le
    have hb' : sqNear t - sqNear (7 / 4) ≤ 1 * (t - 7 / 4) := hb
    rw [e] at hb'
    exact le_max_of_le_right (by linarith)

/-- ★ **After the release the carrier is spread over the square**: on the plateau the near rate
is at least `97/100` and the far rate at least `7/10`. -/
theorem sq_plateau_rates {u : ℝ} (h0 : 9 / 4 ≤ u) (h1 : u ≤ 23 / 4) :
    97 / 100 ≤ sqNearRate u ∧ 7 / 10 ≤ sqFarRate u := by
  obtain ⟨hI1, hI2⟩ := runI_plateau_bounds
  have hπ := Real.pi_gt_three
  have hπ' := Real.pi_lt_d2
  have hc0 : 0 ≤ Real.cos (Real.pi * runI (9 / 4)) :=
    Real.cos_nonneg_of_mem_Icc ⟨by nlinarith, by nlinarith⟩
  have hc1 : Real.cos (Real.pi * runI (9 / 4)) ≤ 4 / 25 := by
    have e : Real.cos (Real.pi * runI (9 / 4))
        = Real.sin (Real.pi / 2 - Real.pi * runI (9 / 4)) := (Real.sin_pi_div_two_sub _).symm
    rw [e]
    have h := Real.sin_le (x := Real.pi / 2 - Real.pi * runI (9 / 4)) (by nlinarith)
    nlinarith
  have hs := Real.sin_sq_add_cos_sq (Real.pi * runI (9 / 4))
  rw [sqNearRate, sqFarRate, runI_plateau h0 h1]
  constructor <;> nlinarith

theorem sq_late : 1 / 2 ≤ sqNear 3 ∧ 1 / 2 ≤ sqFar 3 := by
  have a := (primitive_bounds continuous_sqNearRate (a := 9 / 4) (t := 3) (by norm_num)
    (m := 97 / 100) (M := 1) (fun u h0 h1 => (sq_plateau_rates h0 (by linarith)).1)
    (fun u _ _ => Real.sin_sq_le_one _)).1
  have b := (primitive_bounds continuous_sqFarRate (a := 9 / 4) (t := 3) (by norm_num)
    (m := 7 / 10) (M := 4) (fun u h0 h1 => (sq_plateau_rates h0 (by linarith)).2)
    (fun u _ _ => by
      have h1 := Real.neg_one_le_cos (Real.pi * runI u)
      have h2 := Real.cos_le_one (Real.pi * runI u)
      unfold sqFarRate
      nlinarith)).1
  have a0 : 0 ≤ sqNear (9 / 4) :=
    intervalIntegral.integral_nonneg (by norm_num) fun u _ => sqNearRate_nonneg u
  have b0 : 0 ≤ sqFar (9 / 4) :=
    intervalIntegral.integral_nonneg (by norm_num) fun u _ => sqFarRate_nonneg u
  have a' : 97 / 100 * (3 - 9 / 4) ≤ sqNear 3 - sqNear (9 / 4) := a
  have b' : 7 / 10 * (3 - 9 / 4) ≤ sqFar 3 - sqFar (9 / 4) := b
  constructor <;> linarith

/-! ### The run on the square -/

/-- The start with the carrier at the source's place. -/
def sqFull : Tower 4 3 := squareRun 1 0 (sqVec_ne_zero (by norm_num))

/-- The start with no carrier. -/
def sqAbsent : Tower 4 3 := squareRun 0 1 (sqVec_ne_zero (by norm_num))

theorem sq_clock (t : ℝ) :
    squareNet.clock (mk ℂ (sqVec 1 0) (sqVec_ne_zero (by norm_num))) (1 / 12)
      ((0 : ℝ) : AddCircle (1 : ℝ)) t = Real.pi * runI t := by
  have hσ : schrodingerHamiltonian sqB (mk ℂ (sqVec 1 0) (sqVec_ne_zero (by norm_num)))
      = 1 / 4 := by
    rw [sqB_start]
    norm_num
  show Real.pi * ∫ u in (0 : ℝ)..t, runB (squareNet.angle
    (mk ℂ (sqVec 1 0) (sqVec_ne_zero (by norm_num))) (1 / 12) ((0 : ℝ) : AddCircle (1 : ℝ)) u)
      = _
  rw [runI]
  refine congrArg (fun r : ℝ => Real.pi * r)
    (intervalIntegral.integral_congr fun u _ => congrArg runB ?_)
  rw [sq_angle hσ u]
  ring

/-- The near and far pointers of the run from the source's place. -/
theorem sq_pointers (t : ℝ) :
    towerPointers 4 3 (squareNet.flow t sqFull) 1 = pshift (sqNear t) netTheta
      ∧ towerPointers 4 3 (squareNet.flow t sqFull) 2 = pshift (sqFar t) netTheta := by
  have hB : squareNet.shift sqGB 1 (mk ℂ (sqVec 1 0) (sqVec_ne_zero (by norm_num))) (1 / 12)
      ((0 : ℝ) : AddCircle (1 : ℝ)) t = sqNear t := by
    rw [squareNet.shift_eq, one_mul, sqNear]
    refine intervalIntegral.integral_congr fun u _ => ?_
    show schrodingerHamiltonian sqGB (Matrix.schrodingerUnitary sqC_isHermitian
      (squareNet.clock (mk ℂ (sqVec 1 0) (sqVec_ne_zero (by norm_num))) (1 / 12)
        ((0 : ℝ) : AddCircle (1 : ℝ)) u) • mk ℂ (sqVec 1 0) (sqVec_ne_zero (by norm_num)))
      = sqNearRate u
    rw [sq_clock u, sqGB_released, sqNearRate]
    norm_num
  have hC : squareNet.shift sqGC 1 (mk ℂ (sqVec 1 0) (sqVec_ne_zero (by norm_num))) (1 / 12)
      ((0 : ℝ) : AddCircle (1 : ℝ)) t = sqFar t := by
    rw [squareNet.shift_eq, one_mul, sqFar]
    refine intervalIntegral.integral_congr fun u _ => ?_
    show schrodingerHamiltonian sqGC (Matrix.schrodingerUnitary sqC_isHermitian
      (squareNet.clock (mk ℂ (sqVec 1 0) (sqVec_ne_zero (by norm_num))) (1 / 12)
        ((0 : ℝ) : AddCircle (1 : ℝ)) u) • mk ℂ (sqVec 1 0) (sqVec_ne_zero (by norm_num)))
      = sqFarRate u
    rw [sq_clock u, sqGC_released, sqFarRate]
    norm_num
  show towerPointers 4 3 (squareNet.flow t (squareRun 1 0 (sqVec_ne_zero (by norm_num)))) 1 = _
    ∧ towerPointers 4 3 (squareNet.flow t (squareRun 1 0 (sqVec_ne_zero (by norm_num)))) 2 = _
  rw [sq_flow 1 0 _ t, RecordNet.towerPointers_netStart_one,
    RecordNet.towerPointers_netStart_two, hB, hC]
  exact ⟨rfl, rfl⟩

/-- ★★★ **The network on the square.**

* Both prepared starts are starts of the network, so `RecordNet.network_order` holds for them:
  each detector rests while `A` has not displayed.
* From the carrier at the source's place both detectors have displayed by the flow time `3`.
* **The far place is not reached before the near one**: at every flow time up to `5/2`, if the
  detector at the far place displays then the detector at the near place displays.
* From the start with no carrier `A` never displays, so neither detector does. -/
theorem square_network :
    sqFull ∈ squareNet.starts ∧ sqAbsent ∈ squareNet.starts
      ∧ squareNet.readout.Displayed 1 sqFull 3 ∧ squareNet.readout.Displayed 2 sqFull 3
      ∧ (∀ u, 0 ≤ u → u ≤ 5 / 2 → squareNet.dynamics.flow u sqFull ∈ squareNet.readout.disp 2 →
        squareNet.dynamics.flow u sqFull ∈ squareNet.readout.disp 1)
      ∧ ∀ T, ¬ squareNet.readout.Displayed 0 sqAbsent T
        ∧ ¬ squareNet.readout.Displayed 1 sqAbsent T
        ∧ ¬ squareNet.readout.Displayed 2 sqAbsent T := by
  have mF : sqFull ∈ squareNet.starts := squareRun_mem_starts _ _ _
  have m0 : sqAbsent ∈ squareNet.starts := squareRun_mem_starts _ _ _
  obtain ⟨hN, hFa⟩ := sq_late
  have hN0 : sqNear 0 = 0 := intervalIntegral.integral_same
  have hF0 : sqFar 0 = 0 := intervalIntegral.integral_same
  have cN : Continuous sqNear := continuous_primitive_zero continuous_sqNearRate
  have cF : Continuous sqFar := continuous_primitive_zero continuous_sqFarRate
  refine ⟨mF, m0, ?_, ?_, fun u hu0 hu hd => ?_, fun T => ?_⟩
  · obtain ⟨u, hu, hv⟩ : ∃ u ∈ Icc (0 : ℝ) 3, sqNear u = 1 / 2 :=
      intermediate_value_Icc (by norm_num) cN.continuousOn ⟨by rw [hN0]; norm_num, hN⟩
    refine ⟨u, hu.1, hu.2, ?_⟩
    show towerPointers 4 3 (squareNet.flow u sqFull) 1 ∈ displayArc
    rw [(sq_pointers u).1, hv]
    exact netTheta_shift_disp (by norm_num) (by norm_num)
  · obtain ⟨u, hu, hv⟩ : ∃ u ∈ Icc (0 : ℝ) 3, sqFar u = 1 / 2 :=
      intermediate_value_Icc (by norm_num) cF.continuousOn ⟨by rw [hF0]; norm_num, hFa⟩
    refine ⟨u, hu.1, hu.2, ?_⟩
    show towerPointers 4 3 (squareNet.flow u sqFull) 2 ∈ displayArc
    rw [(sq_pointers u).2, hv]
    exact netTheta_shift_disp (by norm_num) (by norm_num)
  · have hd' : towerPointers 4 3 (squareNet.flow u sqFull) 2 ∈ displayArc := hd
    rw [(sq_pointers u).2] at hd'
    have hle := sqFar_le_sqNear hu0 (by linarith)
    have hup := sqNear_le hu0
    have hup' : sqNear u ≤ 3 / 4 := hup.trans (max_le (by norm_num) (by linarith))
    have hF0' : 0 ≤ sqFar u :=
      intervalIntegral.integral_nonneg hu0 fun v _ => sqFarRate_nonneg v
    have hlow : 1 / 4 < sqFar u := by
      by_contra hc
      exact netTheta_shift_not_disp hF0' (not_lt.1 hc) hd'
    show towerPointers 4 3 (squareNet.flow u sqFull) 1 ∈ displayArc
    rw [(sq_pointers u).1]
    exact netTheta_shift_disp (by linarith) hup'
  · have hv : sqVec 0 1 ≠ 0 := sqVec_ne_zero (by norm_num)
    have hσ : schrodingerHamiltonian sqB (mk ℂ (sqVec 0 1) hv) = 0 := by
      rw [sqB_start]
      norm_num
    have hA : ¬ squareNet.readout.Displayed 0 sqAbsent T := by
      rintro ⟨u, -, -, hd⟩
      have hd' : towerPointers 4 3 (squareNet.flow u (squareRun 0 1 hv)) 0 ∈ displayArc := hd
      rw [sq_flow 0 1 hv u, RecordNet.towerPointers_netStart_zero, sq_angle hσ u, mul_zero,
        add_zero] at hd'
      have h := netTheta_shift_not_disp (d := 0) le_rfl (by norm_num)
      rw [pshift_zero] at h
      exact h hd'
    exact ⟨hA, squareNet.heldBy_A_B.removal m0 hA, squareNet.heldBy_A_C.removal m0 hA⟩

end CSD.RecordLayer

end
