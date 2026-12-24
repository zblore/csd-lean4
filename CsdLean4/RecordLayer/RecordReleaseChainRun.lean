/-
Copyright (c) 2026 Zayn Blore. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zayn Blore
-/
module

public import CsdLean4.RecordLayer.RecordReleaseChain

/-!
# The chain in one run: the record at `B` releases the carrier that `C` reads

**Category:** 7-SigmaLayer (the record layer). BACKLOG #447, RS7, task 4 in its first
alternative: the instance. Assumptions UA-20 and UA-22 (c); no new assumption.

The carrier of seven levels of `RecordLayer/CausalRecordNetworkRun.lean`, now with two release
generators: `chC1` on the first channel, released by `A`'s record through `runB` with strength
`20π/19`, and `chC2` on the second channel, released by `B`'s record through `runW` with
strength `π/3`. `B` reads the first channel's arrived state, `C` the second's.

* `chC1`, `chC2`, `chGC`, ★★ `netGB_chain`, ★★ `chGC_chain` — the readings;
* `runI2`, `chRate`, `chS`, ★★ `chS_late` — the second release's timeline: `B`'s window is open
  for a time between `1` and `50/33`, so the second clock stops between `π/3` and `50π/99`,
  and by the flow time `29/4` detector `C`'s displacement has passed `3/4`;
* `chainNet`, `chainRun`, `chain_flow`, `chain_pointers`;
* ★★★ `chainFull_displayed` — **from the start with both carriers loaded, each of `A`, `B`,
  `C` has displayed by the flow time `29/4`**;
* ★★★ `chainNoFirst_not_B` — without the first carrier `B` never displays;
* ★★★ `chainNoSecond_facts` — without the second carrier `A` and `B` display and `C` never
  does: `B`'s record is needed for `C`, and is not enough;
* ★★★ `chainAbsent_not_A` — with no carrier `A` never displays;
* ★★★ `release_chain_dependence` — **`B` depends on `A`, `C` depends on `B` and so on `A`, on
  all the starts of `chainNet.starts`; no chain of feeds returns to its first pointer.**

## Exact scope

* **On the fibres where the three profiles vanish.** No open set of starts is proved for the
  chain (it is for the network of `RecordLayer/CausalRecordNetworkOpen.lean`).
* **Displays, not counts.** What is stated is that a pointer has displayed by a time, or never
  displays. No count at a time is stated for `C`: its displacement is bounded below only.
* **Levels, not places**, and the two carriers are two channels of one carrier.
* **The numbers are supplied.**

References: `specs/BACKLOG.md` #447 (RS7); `specs/unified-record-spacetime-plan.md` (UA-20,
UA-22, UD-395); `RecordLayer/RecordReleaseChain.lean` (`ReleaseChain.flow_start`,
`ReleaseChain.heldBy_B_C`); `RecordLayer/CausalRecordNetworkRun.lean` (`runS`, `runW`,
`netVec`); `RecordLayer/RecordEventDependence.lean` (`TickReadout.DependsOn`);
`specs/future-work.md`.
-/

@[expose] public section

noncomputable section

open CSD.SigmaLayer CSD.LF4 Projectivization MeasureTheory Set Matrix.UnitaryGroup
open scoped Manifold ContDiff Matrix LinearAlgebra.Projectivization Topology

namespace CSD.RecordLayer

/-! ### The two release generators and the second detector -/

/-- The first channel's release frequencies. -/
def chD1 : Fin 7 → ℂ := ![1, -1, 0, 0, 0, 0, 0]

/-- The second channel's release frequencies. -/
def chD2 : Fin 7 → ℂ := ![0, 0, 1, -1, 0, 0, 0]

/-- **The generator of the first carrier.** -/
def chC1 : Matrix (Fin 7) (Fin 7) ℂ := Matrix.diagonal chD1

/-- **The generator of the second carrier.** -/
def chC2 : Matrix (Fin 7) (Fin 7) ℂ := Matrix.diagonal chD2

/-- **The observable of detector `C`**: `−1` times the projector on the arrived state of the
second channel. -/
def chGC : Matrix (Fin 7) (Fin 7) ℂ :=
  Matrix.of fun i j => if 2 ≤ i.val ∧ i.val < 4 ∧ 2 ≤ j.val ∧ j.val < 4 then
    (if i = j then -(1 / 2) else 1 / 2) else 0

theorem chC1_isHermitian : chC1.IsHermitian := by
  rw [chC1, Matrix.isHermitian_diagonal_iff]
  intro i
  fin_cases i <;> simp [chD1, isSelfAdjoint_iff]

theorem chC2_isHermitian : chC2.IsHermitian := by
  rw [chC2, Matrix.isHermitian_diagonal_iff]
  intro i
  fin_cases i <;> simp [chD2, isSelfAdjoint_iff]

theorem netGB_isHermitian : netGB.IsHermitian :=
  Matrix.IsHermitian.ext fun i j => by
    fin_cases i <;> fin_cases j <;> simp [netGB]

theorem chGC_isHermitian : chGC.IsHermitian :=
  Matrix.IsHermitian.ext fun i j => by
    fin_cases i <;> fin_cases j <;> simp [chGC]

theorem netB_mul_chC1 : netB * chC1 = chC1 * netB := by
  rw [chC1, netB, Matrix.diagonal_mul_diagonal, Matrix.diagonal_mul_diagonal]
  exact congrArg Matrix.diagonal (funext fun i => mul_comm _ _)

theorem netB_mul_chC2 : netB * chC2 = chC2 * netB := by
  rw [chC2, netB, Matrix.diagonal_mul_diagonal, Matrix.diagonal_mul_diagonal]
  exact congrArg Matrix.diagonal (funext fun i => mul_comm _ _)

theorem chC1_mul_chC2 : chC1 * chC2 = chC2 * chC1 := by
  rw [chC1, chC2, Matrix.diagonal_mul_diagonal, Matrix.diagonal_mul_diagonal]
  exact congrArg Matrix.diagonal (funext fun i => mul_comm _ _)

theorem netGB_mul_chC2 : netGB * chC2 = chC2 * netGB := by
  ext i j
  rw [chC2, Matrix.mul_diagonal, Matrix.diagonal_mul]
  fin_cases i <;> fin_cases j <;> simp [netGB, chD2]

theorem chGC_mul_chC1 : chGC * chC1 = chC1 * chGC := by
  ext i j
  rw [chC1, Matrix.mul_diagonal, Matrix.diagonal_mul]
  fin_cases i <;> fin_cases j <;> simp [chGC, chD1]

theorem chU1_val (κ : ℝ) :
    (Matrix.schrodingerUnitary chC1_isHermitian κ : Matrix (Fin 7) (Fin 7) ℂ)
      = Matrix.diagonal fun j => Complex.exp (κ * (-Complex.I * chD1 j)) := by
  rw [schrodingerUnitary_val, chC1, ← Matrix.diagonal_smul, Matrix.exp_smul_diagonal]
  rfl

theorem chU2_val (κ : ℝ) :
    (Matrix.schrodingerUnitary chC2_isHermitian κ : Matrix (Fin 7) (Fin 7) ℂ)
      = Matrix.diagonal fun j => Complex.exp (κ * (-Complex.I * chD2 j)) := by
  rw [schrodingerUnitary_val, chC2, ← Matrix.diagonal_smul, Matrix.exp_smul_diagonal]
  rfl

/-- ★★ What `B` reads on the first carrier after its release. -/
theorem netGB_chain (α β γ δ : ℝ) (hv : netVec α β γ δ ≠ 0) (κ : ℝ) :
    schrodingerHamiltonian netGB
        (Matrix.schrodingerUnitary chC1_isHermitian κ • mk ℂ (netVec α β γ δ) hv)
      = 4 / 3 * α ^ 2 * Real.sin κ ^ 2 / (2 * α ^ 2 + 2 * β ^ 2 + 2 * γ ^ 2 + δ ^ 2) := by
  have hU : ((Matrix.schrodingerUnitary chC1_isHermitian κ).val)ᴴ
      * (Matrix.schrodingerUnitary chC1_isHermitian κ).val = 1 := by
    have hmem := (Matrix.schrodingerUnitary chC1_isHermitian κ).property
    rwa [Matrix.mem_unitaryGroup_iff', Matrix.star_eq_conjTranspose] at hmem
  rw [smul_mk_eq_mk, schrodingerHamiltonian, expectation_mk,
    Matrix.norm_toEuclideanLin_of_isom hU, norm_netVec_sq, PiLp.inner_apply, Fin.sum_univ_seven]
  simp only [chU1_val]
  simp [netGB, netVec, chD1, Matrix.mulVec, dotProduct, Fin.sum_univ_seven,
    Matrix.diagonal_apply, Complex.exp_re, Complex.exp_im]
  ring

/-- ★★ What `C` reads on the second carrier after its release. -/
theorem chGC_chain (α β γ δ : ℝ) (hv : netVec α β γ δ ≠ 0) (κ : ℝ) :
    schrodingerHamiltonian chGC
        (Matrix.schrodingerUnitary chC2_isHermitian κ • mk ℂ (netVec α β γ δ) hv)
      = 4 * β ^ 2 * Real.sin κ ^ 2 / (2 * α ^ 2 + 2 * β ^ 2 + 2 * γ ^ 2 + δ ^ 2) := by
  have hU : ((Matrix.schrodingerUnitary chC2_isHermitian κ).val)ᴴ
      * (Matrix.schrodingerUnitary chC2_isHermitian κ).val = 1 := by
    have hmem := (Matrix.schrodingerUnitary chC2_isHermitian κ).property
    rwa [Matrix.mem_unitaryGroup_iff', Matrix.star_eq_conjTranspose] at hmem
  rw [smul_mk_eq_mk, schrodingerHamiltonian, expectation_mk,
    Matrix.norm_toEuclideanLin_of_isom hU, norm_netVec_sq, PiLp.inner_apply, Fin.sum_univ_seven]
  simp only [chU2_val]
  simp [chGC, netVec, chD2, Matrix.mulVec, dotProduct, Fin.sum_univ_seven,
    Matrix.diagonal_apply, Complex.exp_re, Complex.exp_im]
  ring

theorem chGC_start (α β γ δ : ℝ) (hv : netVec α β γ δ ≠ 0) :
    schrodingerHamiltonian chGC (mk ℂ (netVec α β γ δ) hv) = 0 := by
  have h := chGC_chain α β γ δ hv 0
  rw [schrodingerUnitary_zero_smul] at h
  rw [h]
  simp

theorem chC1_start (α β γ δ : ℝ) (hv : netVec α β γ δ ≠ 0) :
    schrodingerHamiltonian chC1 (mk ℂ (netVec α β γ δ) hv) = 0 := by
  rw [schrodingerHamiltonian, expectation_mk, PiLp.inner_apply, Fin.sum_univ_seven]
  simp [chC1, chD1, netVec, Matrix.mulVec, dotProduct, Matrix.diagonal_apply]
  refine Or.inl ?_
  rw [← Complex.ofReal_pow, Complex.ofReal_re, sq_abs]
  ring

theorem chC2_start (α β γ δ : ℝ) (hv : netVec α β γ δ ≠ 0) :
    schrodingerHamiltonian chC2 (mk ℂ (netVec α β γ δ) hv) = 0 := by
  rw [schrodingerHamiltonian, expectation_mk, PiLp.inner_apply, Fin.sum_univ_seven]
  simp [chC2, chD2, netVec, Matrix.mulVec, dotProduct, Matrix.diagonal_apply]
  refine Or.inl ?_
  rw [← Complex.ofReal_pow, Complex.ofReal_re, sq_abs]
  ring

/-! ### The timeline of the second release -/

theorem continuous_runW_runS (a : ℝ) : Continuous fun u : ℝ => runW (1 / 12 + runS a u) :=
  (contDiff_arcWindow _ _ _).continuous.comp (continuous_const.add (continuous_runS a))

/-- The time for which `B`'s release window has been open. -/
def runI2 (a t : ℝ) : ℝ := ∫ u in (0 : ℝ)..t, runW (1 / 12 + runS a u)

theorem continuous_runI2 (a : ℝ) : Continuous (runI2 a) :=
  continuous_primitive_zero (continuous_runW_runS a)

theorem monotone_runI2 (a : ℝ) : Monotone (runI2 a) :=
  monotone_primitive_zero (continuous_runW_runS a) fun _ => arcWindow_nonneg _ _ _ _

theorem runI2_zero (a : ℝ) : runI2 a 0 = 0 := intervalIntegral.integral_same

/-- **Detector `C`'s rate**: `b² sin²` of the second carrier's clock `(π/3) runI2`. -/
def chRate (a b u : ℝ) : ℝ := b ^ 2 * Real.sin (Real.pi / 3 * runI2 a u) ^ 2

theorem continuous_chRate (a b : ℝ) : Continuous (chRate a b) :=
  continuous_const.mul ((Real.continuous_sin.comp
    (continuous_const.mul (continuous_runI2 a))).pow 2)

theorem chRate_nonneg (a b u : ℝ) : 0 ≤ chRate a b u := by
  unfold chRate
  positivity

/-- **Detector `C`'s displacement.** -/
def chS (a b t : ℝ) : ℝ := ∫ u in (0 : ℝ)..t, chRate a b u

theorem continuous_chS (a b : ℝ) : Continuous (chS a b) :=
  continuous_primitive_zero (continuous_chRate a b)

theorem monotone_chS (a b : ℝ) : Monotone (chS a b) :=
  monotone_primitive_zero (continuous_chRate a b) (chRate_nonneg a b)

theorem chS_zero (a b : ℝ) : chS a b 0 = 0 := intervalIntegral.integral_same

theorem chS_of_zero (a t : ℝ) : chS a 0 t = 0 := by
  unfold chS chRate
  simp

theorem runW_zero_far {S : ℝ} (h0 : 3 / 4 ≤ S) (h1 : S ≤ 5 / 4) : runW (1 / 12 + S) = 0 :=
  arcWindow_eq_zero (by norm_num) (by norm_num) (by norm_num)
    (by rw [abs_of_nonneg (by linarith)]; linarith)
    (by rw [abs_of_nonneg (by linarith)]; linarith)

/-- ★★ **After `B`'s record the second carrier arrives**: by the flow time `29/4` detector
`C`'s displacement has passed `3/4`. -/
theorem chS_late : ∃ T : ℝ, 0 ≤ T ∧ T ≤ 29 / 4 ∧ 3 / 4 ≤ chS 1 1 T := by
  have hS0 : runS 1 (5 / 2) ≤ 1 / 4 := by
    have := runS_le 1 (t := 5 / 2) (by norm_num)
    linarith
  have hS1 := runS_ge 1 (t := 23 / 4) (by norm_num) le_rfl
  obtain ⟨tq, htq, hq⟩ : ∃ tq ∈ Icc (5 / 2 : ℝ) (23 / 4), runS 1 tq = 1 / 4 :=
    intermediate_value_Icc (by norm_num) (continuous_runS 1).continuousOn ⟨hS0, by linarith⟩
  obtain ⟨ta, hta, ha⟩ : ∃ ta ∈ Icc tq (23 / 4 : ℝ), runS 1 ta = 1 / 3 :=
    intermediate_value_Icc htq.2 (continuous_runS 1).continuousOn
      ⟨by rw [hq]; norm_num, by linarith⟩
  obtain ⟨tb, htb, hb⟩ : ∃ tb ∈ Icc ta (23 / 4 : ℝ), runS 1 tb = 2 / 3 :=
    intermediate_value_Icc hta.2 (continuous_runS 1).continuousOn
      ⟨by rw [ha]; norm_num, by linarith⟩
  obtain ⟨tc, htc, hcv⟩ : ∃ tc ∈ Icc tb (23 / 4 : ℝ), runS 1 tc = 3 / 4 :=
    intermediate_value_Icc htb.2 (continuous_runS 1).continuousOn
      ⟨by rw [hb]; norm_num, by linarith⟩
  have h0q : (0 : ℝ) ≤ tq := by linarith [htq.1]
  -- the window has not opened by `tq`
  have hIq : runI2 1 tq = 0 :=
    intervalIntegral_eq_zero_of_Ico h0q fun u hu0 hu =>
      runW_zero (runS_nonneg 1 hu0) ((monotone_runS 1 hu.le).trans hq.le)
  -- it is open for at most `50/33` up to `tc`
  have hqc : tq ≤ tc := hta.1.trans (htb.1.trans htc.1)
  have hI1 := (primitive_bounds (continuous_runW_runS 1) hqc (m := 0) (M := 1)
    (fun u _ _ => arcWindow_nonneg _ _ _ _) (fun u _ _ => arcWindow_le_one _ _ _ _)).2
  have hR1 := (primitive_bounds (continuous_runRate 1) hqc (m := 33 / 100) (M := 1 / 3)
    (fun u hu0 hu => by
      have := runRate_plateau 1 (u := u) (by linarith [htq.1]) (by linarith [htc.2])
      linarith)
    (fun u _ _ => by
      have := runRate_le 1 u
      linarith)).1
  have hR1' : 33 / 100 * (tc - tq) ≤ runS 1 tc - runS 1 tq := hR1
  rw [hcv, hq] at hR1'
  -- it is open for at least `1` between `ta` and `tb`
  have hI2 := (primitive_bounds (continuous_runW_runS 1) htb.1 (m := 1) (M := 1)
    (fun u hu0 hu => (runW_one (by rw [← ha]; exact monotone_runS 1 hu0)
      (by rw [← hb]; exact monotone_runS 1 hu)).ge)
    (fun u _ _ => arcWindow_le_one _ _ _ _)).1
  have hR2 := (primitive_bounds (continuous_runRate 1) htb.1 (m := 0) (M := 1 / 3)
    (fun u _ _ => runRate_nonneg 1 u)
    (fun u _ _ => by
      have := runRate_le 1 u
      linarith)).2
  have hR2' : runS 1 tb - runS 1 ta ≤ 1 / 3 * (tb - ta) := hR2
  rw [hb, ha] at hR2'
  have hIa : 0 ≤ runI2 1 ta := by
    have := monotone_runI2 1 (h0q.trans hta.1)
    rwa [runI2_zero] at this
  have hIbc := monotone_runI2 1 htc.1
  have hIlow : 1 ≤ runI2 1 tc := by
    have e : (1 : ℝ) * (tb - ta) ≤ runI2 1 tb - runI2 1 ta := hI2
    have e' : runI2 1 tb ≤ runI2 1 tc := hIbc
    linarith
  have hIup : runI2 1 tc ≤ 50 / 33 := by
    have e : runI2 1 tc - runI2 1 tq ≤ 1 * (tc - tq) := hI1
    rw [hIq] at e
    linarith
  -- for a time `3/2` after `tc` the window is shut again
  have hconst : ∀ u, tc ≤ u → u ≤ tc + 3 / 2 → runI2 1 u = runI2 1 tc := fun u h1 h2 => by
    have hb' := primitive_bounds (continuous_runW_runS 1) h1 (m := 0) (M := 0)
      (fun v hv0 hv => by
        have hlo : 3 / 4 ≤ runS 1 v := by rw [← hcv]; exact monotone_runS 1 hv0
        have hup := (primitive_bounds (continuous_runRate 1) hv0 (m := 0) (M := 1 / 3)
          (fun w _ _ => runRate_nonneg 1 w)
          (fun w _ _ => by
            have := runRate_le 1 w
            linarith)).2
        have hup' : runS 1 v - runS 1 tc ≤ 1 / 3 * (v - tc) := hup
        rw [hcv] at hup'
        exact (runW_zero_far hlo (by linarith)).ge)
      (fun v hv0 hv => by
        have hlo : 3 / 4 ≤ runS 1 v := by rw [← hcv]; exact monotone_runS 1 hv0
        have hup := (primitive_bounds (continuous_runRate 1) hv0 (m := 0) (M := 1 / 3)
          (fun w _ _ => runRate_nonneg 1 w)
          (fun w _ _ => by
            have := runRate_le 1 w
            linarith)).2
        have hup' : runS 1 v - runS 1 tc ≤ 1 / 3 * (v - tc) := hup
        rw [hcv] at hup'
        exact (runW_zero_far hlo (by linarith)).le)
    have e1 : (0 : ℝ) * (u - tc) ≤ runI2 1 u - runI2 1 tc := hb'.1
    have e2 : runI2 1 u - runI2 1 tc ≤ 0 * (u - tc) := hb'.2
    linarith
  -- the second carrier's clock is then within a quarter turn of the detector's state
  have hπ := Real.pi_pos
  have hsin : 1 / 2 ≤ Real.sin (Real.pi / 3 * runI2 1 tc) ^ 2 := by
    have hcos : Real.cos (2 * (Real.pi / 3 * runI2 1 tc)) ≤ 0 :=
      Real.cos_nonpos_of_pi_div_two_le_of_le (by nlinarith) (by nlinarith)
    rw [Real.sin_sq_eq_half_sub]
    linarith
  have hC := (primitive_bounds (continuous_chRate 1 1) (a := tc) (t := tc + 3 / 2)
    (by linarith) (m := 1 / 2) (M := 1)
    (fun u hu0 hu => by
      rw [chRate, hconst u hu0 hu]
      linarith)
    (fun u _ _ => by
      rw [chRate]
      have := Real.sin_sq_le_one (Real.pi / 3 * runI2 1 u)
      linarith)).1
  have hC' : 1 / 2 * (tc + 3 / 2 - tc) ≤ chS 1 1 (tc + 3 / 2) - chS 1 1 tc := hC
  have h0c : (0 : ℝ) ≤ tc := h0q.trans hqc
  have hCc : 0 ≤ chS 1 1 tc := by
    have := monotone_chS 1 1 h0c
    rwa [chS_zero] at this
  exact ⟨tc + 3 / 2, by linarith, by linarith [htc.2], by linarith⟩

/-! ### The chain of the run -/

/-- **The chain of the run**: the carrier of seven levels, the first release through `runB`
with strength `20π/19`, the second through `runW` with strength `π/3`. -/
def chainNet : ReleaseChain 6 where
  B₀ := netB
  C₁ := chC1
  C₂ := chC2
  GB := netGB
  GC := chGC
  f := rampF
  g := rampF
  b := runB
  w := runW
  c₁ := 20 * Real.pi / 19
  c₂ := Real.pi / 3
  hf := rampF_periodic
  hcf := contDiff_rampF
  hg := rampF_periodic
  hcg := contDiff_rampF
  hb := arcWindow_periodic _ _ _
  hcb := contDiff_arcWindow _ _ _
  hw := arcWindow_periodic _ _ _
  hcw := contDiff_arcWindow _ _ _
  hB₀ := netB_isHermitian
  hC₁ := chC1_isHermitian
  hC₂ := chC2_isHermitian
  hGB := netGB_isHermitian
  hGC := chGC_isHermitian
  hB₀C₁ := netB_mul_chC1
  hB₀C₂ := netB_mul_chC2
  hC₁C₂ := chC1_mul_chC2
  hGBC₂ := netGB_mul_chC2
  hGCC₁ := chGC_mul_chC1
  b_supp := fun _ hθ => arcWindow_lift_eq_zero (by norm_num) (by norm_num) (by norm_num) hθ
  w_supp := fun _ hθ => arcWindow_lift_eq_zero (by norm_num) (by norm_num) (by norm_num) hθ

/-- **The prepared start of the chain.** -/
def chainRun (α β γ δ : ℝ) (hv : netVec α β γ δ ≠ 0) : Tower 6 2 :=
  ReleaseChain.chainStart (mk ℂ (netVec α β γ δ) hv) netTheta netTheta netTheta

theorem chainRun_mem_starts (α β γ δ : ℝ) (hv : netVec α β γ δ ≠ 0) :
    chainRun α β γ δ hv ∈ chainNet.starts :=
  ⟨mk ℂ (netVec α β γ δ) hv, 1 / 12, ((0 : ℝ) : AddCircle (1 : ℝ)), 1 / 12,
    ((0 : ℝ) : AddCircle (1 : ℝ)), netTheta, rfl, rampF_lift_zero, rampF_lift_zero,
    rampF_lift_zero, chC1_start α β γ δ hv, chC2_start α β γ δ hv, netGB_start α β γ δ hv,
    chGC_start α β γ δ hv, netTheta_mem_readyArc, netTheta_mem_readyArc⟩

/-- The flow from the prepared start, in closed form. -/
theorem chain_flow (α β γ δ : ℝ) (hv : netVec α β γ δ ≠ 0) (t : ℝ) :
    chainNet.flow t (chainRun α β γ δ hv)
      = ReleaseChain.chainStart
          (chainNet.ray (mk ℂ (netVec α β γ δ) hv) (1 / 12) ((0 : ℝ) : AddCircle (1 : ℝ))
            (1 / 12) 1 t)
          (((chainNet.angle (mk ℂ (netVec α β γ δ) hv) (1 / 12) ((0 : ℝ) : AddCircle (1 : ℝ)) t :
            ℝ) : AddCircle (1 : ℝ)), ((0 : ℝ) : AddCircle (1 : ℝ)))
          (((chainNet.turnB (mk ℂ (netVec α β γ δ) hv) (1 / 12) ((0 : ℝ) : AddCircle (1 : ℝ))
            (1 / 12) 1 t : ℝ) : AddCircle (1 : ℝ)), ((0 : ℝ) : AddCircle (1 : ℝ)))
          (pshift (chainNet.shiftC (mk ℂ (netVec α β γ δ) hv) (1 / 12)
            ((0 : ℝ) : AddCircle (1 : ℝ)) (1 / 12) 1 1 t) netTheta) := by
  have h := chainNet.flow_start (x := mk ℂ (netVec α β γ δ) hv) (1 / 12)
    (φ := ((0 : ℝ) : AddCircle (1 : ℝ))) (1 / 12) (β₂ := ((0 : ℝ) : AddCircle (1 : ℝ)))
    (θC := netTheta) rampF_lift_zero rampF_lift_zero rampF_lift_zero (chC1_start α β γ δ hv)
    (chC2_start α β γ δ hv) t
  have hζ2 : chainNet.hg.deriv_periodic.lift netTheta.2 = 1 := rampF_deriv_lift_zero
  have hζ1 : chainNet.hg.deriv_periodic.lift ((0 : ℝ) : AddCircle (1 : ℝ)) = 1 :=
    rampF_deriv_lift_zero
  rw [hζ2, hζ1] at h
  exact h

theorem chain_angle {x : CPN 7} {σ : ℝ} (hσ : schrodingerHamiltonian netB x = σ) (u : ℝ) :
    chainNet.angle x (1 / 12) ((0 : ℝ) : AddCircle (1 : ℝ)) u = 1 / 12 + u * σ := by
  show 1 / 12 + rampF_periodic.deriv_periodic.lift ((0 : ℝ) : AddCircle (1 : ℝ))
    * (u * schrodingerHamiltonian netB x) = _
  rw [rampF_deriv_lift_zero, hσ, one_mul]

section Loaded

variable {α β γ : ℝ} (hn : 2 * α ^ 2 + 2 * β ^ 2 + 2 * γ ^ 2 = 4) (hv : netVec α β γ 0 ≠ 0)

include hn

theorem chain_clock1 (t : ℝ) :
    chainNet.clock1 (mk ℂ (netVec α β γ 0) hv) (1 / 12) ((0 : ℝ) : AddCircle (1 : ℝ)) t
      = runK t := by
  show 20 * Real.pi / 19 * ∫ u in (0 : ℝ)..t,
    runB (chainNet.angle (mk ℂ (netVec α β γ 0) hv) (1 / 12) ((0 : ℝ) : AddCircle (1 : ℝ)) u)
      = _
  rw [runK, runI]
  refine congrArg (fun r : ℝ => 20 * Real.pi / 19 * r)
    (intervalIntegral.integral_congr fun u _ => congrArg runB ?_)
  rw [chain_angle (loaded_source hn hv) u]
  ring

theorem chain_rateB (u : ℝ) :
    chainNet.rateB (mk ℂ (netVec α β γ 0) hv) (1 / 12) ((0 : ℝ) : AddCircle (1 : ℝ)) u
      = runRate α u := by
  show schrodingerHamiltonian netGB (Matrix.schrodingerUnitary chC1_isHermitian
    (chainNet.clock1 (mk ℂ (netVec α β γ 0) hv) (1 / 12) ((0 : ℝ) : AddCircle (1 : ℝ)) u)
      • mk ℂ (netVec α β γ 0) hv) = runRate α u
  rw [chain_clock1 hn hv u, netGB_chain, runRate,
    show 2 * α ^ 2 + 2 * β ^ 2 + 2 * γ ^ 2 + (0 : ℝ) ^ 2 = 4 by rw [← hn]; ring]
  ring

theorem chain_turnB (t : ℝ) :
    chainNet.turnB (mk ℂ (netVec α β γ 0) hv) (1 / 12) ((0 : ℝ) : AddCircle (1 : ℝ)) (1 / 12) 1 t
      = 1 / 12 + runS α t := by
  unfold ReleaseChain.turnB
  rw [one_mul, runS]
  exact congrArg (fun r : ℝ => 1 / 12 + r)
    (intervalIntegral.integral_congr fun u _ => chain_rateB hn hv u)

theorem chain_clock2 (t : ℝ) :
    chainNet.clock2 (mk ℂ (netVec α β γ 0) hv) (1 / 12) ((0 : ℝ) : AddCircle (1 : ℝ)) (1 / 12) 1 t
      = Real.pi / 3 * runI2 α t := by
  show Real.pi / 3 * ∫ u in (0 : ℝ)..t,
    runW (chainNet.turnB (mk ℂ (netVec α β γ 0) hv) (1 / 12) ((0 : ℝ) : AddCircle (1 : ℝ))
      (1 / 12) 1 u) = _
  rw [runI2]
  exact congrArg (fun r : ℝ => Real.pi / 3 * r)
    (intervalIntegral.integral_congr fun u _ => congrArg runW (chain_turnB hn hv u))

theorem chain_shiftC (t : ℝ) :
    chainNet.shiftC (mk ℂ (netVec α β γ 0) hv) (1 / 12) ((0 : ℝ) : AddCircle (1 : ℝ))
        (1 / 12) 1 1 t = chS α β t := by
  rw [chainNet.shiftC_eq, one_mul, chS]
  refine intervalIntegral.integral_congr fun u _ => ?_
  show schrodingerHamiltonian chGC
    ((Matrix.schrodingerUnitary chC1_isHermitian
        (chainNet.clock1 (mk ℂ (netVec α β γ 0) hv) (1 / 12) ((0 : ℝ) : AddCircle (1 : ℝ)) u)
      * Matrix.schrodingerUnitary chC2_isHermitian
        (chainNet.clock2 (mk ℂ (netVec α β γ 0) hv) (1 / 12) ((0 : ℝ) : AddCircle (1 : ℝ))
          (1 / 12) 1 u)) • mk ℂ (netVec α β γ 0) hv) = chRate α β u
  rw [mul_smul, schrodingerHamiltonian_smul_of_commute chGC_isHermitian chC1_isHermitian
    chGC_mul_chC1, chain_clock2 hn hv u, chGC_chain, chRate,
    show 2 * α ^ 2 + 2 * β ^ 2 + 2 * γ ^ 2 + (0 : ℝ) ^ 2 = 4 by rw [← hn]; ring]
  ring

/-- The three pointers of the chain's run from a loaded preparation. -/
theorem chain_pointers (t : ℝ) :
    towerPointers 6 2 (chainNet.flow t (chainRun α β γ 0 hv)) 0 = pshift (t / 4) netTheta
      ∧ towerPointers 6 2 (chainNet.flow t (chainRun α β γ 0 hv)) 1
        = pshift (runS α t) netTheta
      ∧ towerPointers 6 2 (chainNet.flow t (chainRun α β γ 0 hv)) 2
        = pshift (chS α β t) netTheta := by
  rw [chain_flow α β γ 0 hv t, ReleaseChain.towerPointers_chainStart_zero,
    ReleaseChain.towerPointers_chainStart_one, ReleaseChain.towerPointers_chainStart_two,
    chain_shiftC hn hv t, chain_turnB hn hv t, chain_angle (loaded_source hn hv) t]
  refine ⟨?_, ?_, rfl⟩
  · show _ = ((((1 / 12 : ℝ) : AddCircle (1 : ℝ)) + ((t / 4 : ℝ) : AddCircle (1 : ℝ)),
      ((0 : ℝ) : AddCircle (1 : ℝ))) : KTorus)
    rw [← AddCircle.coe_add]
    congr 3
    ring
  · show _ = ((((1 / 12 : ℝ) : AddCircle (1 : ℝ)) + ((runS α t : ℝ) : AddCircle (1 : ℝ)),
      ((0 : ℝ) : AddCircle (1 : ℝ))) : KTorus)
    rw [← AddCircle.coe_add]

end Loaded

/-! ### What displays, and what depends on what -/

/-- A pointer at `netTheta` moved by between a quarter and three quarters of a turn displays. -/
theorem chain_displayed {z : Tower 6 2} (j : Fin 3) {u T d : ℝ} (hu0 : 0 ≤ u) (huT : u ≤ T)
    (hp : towerPointers 6 2 (chainNet.flow u z) j = pshift d netTheta) (h1 : 1 / 4 < d)
    (h2 : d ≤ 3 / 4) : chainNet.readout.Displayed j z T :=
  ⟨u, hu0, huT, by
    show towerPointers 6 2 (chainNet.flow u z) j ∈ displayArc
    rw [hp]
    exact netTheta_shift_disp h1 h2⟩

/-- A pointer that stays at `netTheta` never displays. -/
theorem chain_not_displayed {z : Tower 6 2} (j : Fin 3) (T : ℝ)
    (hp : ∀ u, 0 ≤ u → towerPointers 6 2 (chainNet.flow u z) j = netTheta) :
    ¬ chainNet.readout.Displayed j z T := by
  rintro ⟨u, hu0, -, hd⟩
  have hd' : towerPointers 6 2 (chainNet.flow u z) j ∈ displayArc := hd
  rw [hp u hu0] at hd'
  have h := netTheta_shift_not_disp (d := 0) le_rfl (by norm_num)
  rw [pshift_zero] at h
  exact h hd'

/-- **The four prepared starts of the chain**: both carriers loaded; the first carrier not
loaded; the second not loaded; the carrier absent. -/
def chainFull : Tower 6 2 := chainRun 1 1 0 0 (netVec_ne_zero (by norm_num))

@[inherit_doc chainFull]
def chainNoFirst : Tower 6 2 := chainRun 0 1 1 0 (netVec_ne_zero (by norm_num))

@[inherit_doc chainFull]
def chainNoSecond : Tower 6 2 := chainRun 1 0 1 0 (netVec_ne_zero (by norm_num))

@[inherit_doc chainFull]
def chainAbsent : Tower 6 2 := chainRun 0 0 0 1 (netVec_ne_zero (by norm_num))

/-- ★★★ **The chain runs**: from the start with both carriers loaded, each of `A`, `B`, `C`
has displayed by the flow time `29/4`. -/
theorem chainFull_displayed (j : Fin 3) : chainNet.readout.Displayed j chainFull (29 / 4) := by
  have hn : 2 * (1 : ℝ) ^ 2 + 2 * (1 : ℝ) ^ 2 + 2 * (0 : ℝ) ^ 2 = 4 := by norm_num
  have hp := fun t : ℝ => chain_pointers hn (netVec_ne_zero (by norm_num)) t
  fin_cases j
  · exact chain_displayed (z := chainFull) 0 (u := 2) (by norm_num) (by norm_num) (hp 2).1
      (by norm_num) (by norm_num)
  · have hS1 := runS_ge 1 (t := 18 / 5) (by norm_num) (by norm_num)
    obtain ⟨u, hu, hSu⟩ : ∃ u ∈ Icc (0 : ℝ) (18 / 5), runS 1 u = 3 / 10 :=
      intermediate_value_Icc (by norm_num) (continuous_runS 1).continuousOn
        ⟨by rw [runS_zero]; norm_num, by linarith⟩
    exact chain_displayed (z := chainFull) 1 hu.1 (by linarith [hu.2]) (hp u).2.1
      (by rw [hSu]; norm_num) (by rw [hSu]; norm_num)
  · obtain ⟨T, hT0, hT, hC⟩ := chS_late
    obtain ⟨u, hu, hCu⟩ : ∃ u ∈ Icc (0 : ℝ) T, chS 1 1 u = 1 / 2 :=
      intermediate_value_Icc hT0 (continuous_chS 1 1).continuousOn
        ⟨by rw [chS_zero]; norm_num, by linarith⟩
    exact chain_displayed (z := chainFull) 2 hu.1 (hu.2.trans hT) (hp u).2.2
      (by rw [hCu]; norm_num) (by rw [hCu]; norm_num)

/-- ★★★ **Without the first carrier**: `B` never displays (so, being held, neither does
`C`). -/
theorem chainNoFirst_not_B (T : ℝ) : ¬ chainNet.readout.Displayed 1 chainNoFirst T := by
  have hn : 2 * (0 : ℝ) ^ 2 + 2 * (1 : ℝ) ^ 2 + 2 * (1 : ℝ) ^ 2 = 4 := by norm_num
  refine chain_not_displayed 1 T fun u _ => ?_
  have h := (chain_pointers hn (netVec_ne_zero (by norm_num)) u).2.1
  rw [runS_of_zero, pshift_zero] at h
  exact h

/-- ★★★ **Without the second carrier**: `A` and `B` display and `C` never does. -/
theorem chainNoSecond_facts :
    chainNet.readout.Displayed 0 chainNoSecond (29 / 4)
      ∧ chainNet.readout.Displayed 1 chainNoSecond (29 / 4)
      ∧ ∀ T, ¬ chainNet.readout.Displayed 2 chainNoSecond T := by
  have hn : 2 * (1 : ℝ) ^ 2 + 2 * (0 : ℝ) ^ 2 + 2 * (1 : ℝ) ^ 2 = 4 := by norm_num
  have hp := fun t : ℝ => chain_pointers hn (netVec_ne_zero (by norm_num)) t
  refine ⟨chain_displayed (z := chainNoSecond) 0 (u := 2) (by norm_num) (by norm_num) (hp 2).1
    (by norm_num) (by norm_num), ?_, fun T => chain_not_displayed 2 T fun u _ => ?_⟩
  · have hS1 := runS_ge 1 (t := 18 / 5) (by norm_num) (by norm_num)
    obtain ⟨u, hu, hSu⟩ : ∃ u ∈ Icc (0 : ℝ) (18 / 5), runS 1 u = 3 / 10 :=
      intermediate_value_Icc (by norm_num) (continuous_runS 1).continuousOn
        ⟨by rw [runS_zero]; norm_num, by linarith⟩
    exact chain_displayed (z := chainNoSecond) 1 hu.1 (by linarith [hu.2]) (hp u).2.1
      (by rw [hSu]; norm_num) (by rw [hSu]; norm_num)
  · have h := (hp u).2.2
    rw [chS_of_zero, pshift_zero] at h
    exact h

/-- ★★★ **Without the carrier** (`A` removed by the preparation, the energy unchanged): `A`
never displays. -/
theorem chainAbsent_not_A (T : ℝ) : ¬ chainNet.readout.Displayed 0 chainAbsent T := by
  have hv : netVec 0 0 0 1 ≠ 0 := netVec_ne_zero (by norm_num)
  have hσ : schrodingerHamiltonian netB (mk ℂ (netVec 0 0 0 1) hv) = 0 := by
    rw [netB_start]
    norm_num
  refine chain_not_displayed 0 T fun u _ => ?_
  show towerPointers 6 2 (chainNet.flow u (chainRun 0 0 0 1 hv)) 0 = netTheta
  rw [chain_flow 0 0 0 1 hv u, ReleaseChain.towerPointers_chainStart_zero, chain_angle hσ u,
    mul_zero, add_zero]
  rfl

/-- ★★★ **The chain's dependences**, on the starts `chainNet.starts`, by the flow time `29/4`:
`B` depends on `A`; `C` depends on `B`, and so on `A`; and no chain of feeds returns to its
first pointer. -/
theorem release_chain_dependence :
    chainNet.readout.DependsOn chainNet.starts 0 1 (29 / 4)
      ∧ chainNet.readout.DependsOn chainNet.starts 1 2 (29 / 4)
      ∧ chainNet.readout.DependsOn chainNet.starts 0 2 (29 / 4)
      ∧ (∀ i : Fin 3, ¬ Relation.TransGen (chainNet.readout.Feeds chainNet.starts) i i) := by
  have mF : chainFull ∈ chainNet.starts := chainRun_mem_starts _ _ _ _ _
  have mN : chainNoFirst ∈ chainNet.starts := chainRun_mem_starts _ _ _ _ _
  have m0 : chainAbsent ∈ chainNet.starts := chainRun_mem_starts _ _ _ _ _
  have hAB : chainNet.readout.DependsOn chainNet.starts 0 1 (29 / 4) :=
    ⟨chainNet.heldBy_A_B, ⟨_, mF, chainFull_displayed 1⟩, _, m0, chainAbsent_not_A _⟩
  have hBC : chainNet.readout.DependsOn chainNet.starts 1 2 (29 / 4) :=
    ⟨chainNet.heldBy_B_C, ⟨_, mF, chainFull_displayed 2⟩, _, mN, chainNoFirst_not_B _⟩
  exact ⟨hAB, hBC, hAB.trans hBC,
    fun i => TickReadout.not_transGen_feeds_self chainNet.separated_readout _ i⟩

end CSD.RecordLayer

end
