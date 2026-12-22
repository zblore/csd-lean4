/-
Copyright (c) 2026 Zayn Blore. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zayn Blore
-/
module

public import CsdLean4.RecordLayer.UnifiedRayDrift
public import CsdLean4.RecordLayer.TorusMeetingRecord
public import CsdLean4.LF2.BornWrapper

/-!
# The amplitude inside a projector, off the fibre and from a turned ray

**Category:** 7-SigmaLayer (the record layer). BACKLOG #447 (RS2 task 8: the shrinking of the
region of starts). No new assumption.

For a Hermitian idempotent `P` the expectation at a ray is a squared norm, `‖P v‖² / ‖v‖²`. Its
square root `projAmp P` moves by at most `‖U − W‖` between two unitaries. The expectation itself
therefore moves quadratically where it is small: from `a²` to at most `(a + d)²`. The bound of
`RecordLayer/UnifiedRayDrift.lean` for a general observable is linear, `2 d`.

* `arenaObs_proj_kick_mk`, `arenaObs_proj_nonneg`, `projAmp`, `projAmp_kick_mk`,
  `projAmp_sq`;
* ★★ `abs_projAmp_kick_sub_le` — `|projAmp P (U p) − projAmp P (W p)| ≤ ‖U − W‖`;
* ★★ `abs_projAmp_turned_fibre_sub_le` — along the orbit of `F` from the ray turned by `V`,
  against the orbit of `H` from the ray itself: at most `u ‖F − H‖ + ‖V − 1‖`;
* ★★ `freeShift_proj_turned_le`, ★★ `le_freeShift_proj_turned` — a pointer on `P`: while the
  unperturbed expectation is at most `a²` the displacement grows at a rate at most
  `2|z| (a + d)²`; across an interval where it is at least `a²` the pointer advances by at least
  `2|z| (a − d)² (t_c − t_b)`;
* ★★ `exists_unitary_of_real_inner`, ★★ `exists_unitary_turn_mix` — for unit vectors `x`, `y`
  and `0 ≤ ε ≤ 1/2` there is a unitary within `8 ε` of the identity that carries the ray of `x`
  to the ray of `x + ε y` (two reflections);
* ★★★ `exists_turn_projAmp_ge` — **for any two rays `p`, `q` and `0 ≤ ε ≤ 1/2` there is a
  unitary `V` within `8 ε` of the identity such that, after every unitary `U`, the amplitude
  inside `P` from `V p` is at least `(ε · amp(U q) − amp(U p)) / (1 + ε)`.**

## Exact scope

* **Projectors only.** The identities use `P² = P = Pᴴ`. The reading gates of the triangle are
  a projector times a level swap and are not covered.
* **`exists_turn_projAmp_ge` is a statement about the operator-norm ball of unitaries.** The
  ray `V p` is a superposition of `p` with a weight of order `ε²` on `q`. It says nothing about
  other measures of the distance between starts.
* **Bounds, not values.**

References: `specs/BACKLOG.md` #447; `RecordLayer/UnifiedRayDrift.lean`
(`abs_arenaObs_kick_kick_sub_le`, the linear bound); `RecordLayer/GraphConeTail.lean`
(`abs_arenaObs_mul_le_sqrt`, the same squared-norm identity);
`RecordLayer/MeetingOperationalEvent.lean` (the consumer);
`Mathlib/Analysis/Matrix/DuhamelBound.lean` (`Matrix.norm_exp_smul_neg_I_sub_le`);
`LF2/BornWrapper.lean` (`outerProduct`); `specs/future-work.md`.
-/

@[expose] public section

noncomputable section

open CSD.CV CSD.LF4 CSD.LF2 Projectivization Matrix.UnitaryGroup MeasureTheory NormedSpace Set
open scoped Manifold ContDiff Matrix Matrix.Norms.L2Operator LinearAlgebra.Projectivization
open scoped Topology

namespace CSD.RecordLayer

variable {ν : Type*} [Fintype ν] [DecidableEq ν]

/-! ### Matrices acting on vectors -/

section Action

/-- A matrix moves a vector by at most its operator norm. -/
theorem norm_toEuclideanLin_apply_le (A : Matrix ν ν ℂ) (v : EuclideanSpace ℂ ν) :
    ‖Matrix.toEuclideanLin A v‖ ≤ ‖A‖ * ‖v‖ := by
  have hh : Matrix.toEuclideanLin A v = (EuclideanSpace.equiv ν ℂ).symm (A *ᵥ v.ofLp) := rfl
  rw [hh]
  exact Matrix.l2_opNorm_mulVec A _

/-- A bound on the action is a bound on the operator norm. -/
theorem l2_opNorm_le_of_forall {M : Matrix ν ν ℂ} {C : ℝ} (hC : 0 ≤ C)
    (h : ∀ w : EuclideanSpace ℂ ν, ‖Matrix.toEuclideanLin M w‖ ≤ C * ‖w‖) : ‖M‖ ≤ C := by
  rw [← Matrix.l2_opNorm_toEuclideanCLM]
  exact ContinuousLinearMap.opNorm_le_bound _ hC h

/-- `|u⟩⟨u|` acts as `w ↦ ⟪u, w⟫ u`. -/
theorem toEuclideanLin_outerProduct_apply (u w : EuclideanSpace ℂ ν) :
    Matrix.toEuclideanLin (outerProduct u) w = inner ℂ u w • u := by
  ext i
  simp only [Matrix.toLpLin_apply, PiLp.toLp_apply, Matrix.mulVec, dotProduct, outerProduct,
    Matrix.vecMulVec_apply, PiLp.smul_apply, smul_eq_mul, PiLp.inner_apply, RCLike.inner_apply]
  rw [Finset.sum_mul]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [Complex.star_def]
  ring

end Action

/-! ### The amplitude inside a projector -/

section Amplitude

variable {P : Matrix ν ν ℂ}

/-- ★ **The expectation of a projector is a squared norm.** -/
theorem arenaObs_proj_kick_mk (hP : P.IsHermitian) (hPP : P * P = P)
    (U : Matrix.unitaryGroup ν ℂ) {v : EuclideanSpace ℂ ν} (hv : v ≠ 0) :
    arenaObs P (arenaKick U (Projectivization.mk ℂ v hv))
      = (‖Matrix.toEuclideanLin (P * U.val) v‖ / ‖v‖) ^ 2 := by
  have hmul : Matrix.toEuclideanLin (P * U.val) v
      = Matrix.toEuclideanLin P (Matrix.toEuclideanLin U.val v) :=
    DFunLike.congr_fun (Matrix.toLpLin_mul_same 2 P U.val) v
  have hmulP : ∀ w : EuclideanSpace ℂ ν, Matrix.toEuclideanLin (P * P) w
      = Matrix.toEuclideanLin P (Matrix.toEuclideanLin P w) := fun w =>
    DFunLike.congr_fun (Matrix.toLpLin_mul_same 2 P P) w
  have hadj : LinearMap.adjoint (Matrix.toEuclideanLin P) = Matrix.toEuclideanLin P := by
    rw [← Matrix.toEuclideanLin_conjTranspose_eq_adjoint, hP.eq]
  have hw : ∀ w : EuclideanSpace ℂ ν, (inner ℂ w (Matrix.toEuclideanLin P w)).re
      = ‖Matrix.toEuclideanLin P w‖ ^ 2 := fun w => by
    have h1 : inner ℂ w (Matrix.toEuclideanLin P w)
        = inner ℂ (Matrix.toEuclideanLin P w) (Matrix.toEuclideanLin P w) := by
      calc inner ℂ w (Matrix.toEuclideanLin P w)
          = inner ℂ w (Matrix.toEuclideanLin (P * P) w) := by rw [hPP]
        _ = inner ℂ w (LinearMap.adjoint (Matrix.toEuclideanLin P)
              (Matrix.toEuclideanLin P w)) := by rw [hmulP, hadj]
        _ = inner ℂ (Matrix.toEuclideanLin P w) (Matrix.toEuclideanLin P w) :=
            LinearMap.adjoint_inner_right _ _ _
    rw [h1, inner_self_eq_norm_sq_to_K]
    norm_cast
  rw [arenaKick_mk, arenaObs_mk_eq_inner, hw, norm_toEuclideanLin_unitary, hmul, div_pow]

/-- Two kicks are the kick by the product. -/
theorem arenaKick_arenaKick (U V : Matrix.unitaryGroup ν ℂ) (p : GenArena ν) :
    arenaKick U (arenaKick V p) = arenaKick (U * V) p := by
  rw [arenaKick_eq_smul', arenaKick_eq_smul', arenaKick_eq_smul', mul_smul]

/-- ★ **A projector reads at least `0` at every ray.** -/
theorem arenaObs_proj_nonneg (hP : P.IsHermitian) (hPP : P * P = P) (p : GenArena ν) :
    0 ≤ arenaObs P p := by
  induction p using Projectivization.ind with
  | h v hv =>
    have h := arenaObs_proj_kick_mk hP hPP 1 hv
    rw [arenaKick_one] at h
    rw [h]
    positivity

/-- **The amplitude inside `P` at a ray**: the square root of the expectation. -/
def projAmp (P : Matrix ν ν ℂ) (p : GenArena ν) : ℝ := Real.sqrt (arenaObs P p)

omit [DecidableEq ν] in
theorem projAmp_nonneg (P : Matrix ν ν ℂ) (p : GenArena ν) : 0 ≤ projAmp P p :=
  Real.sqrt_nonneg _

/-- The square of the amplitude is the expectation. -/
theorem projAmp_sq (hP : P.IsHermitian) (hPP : P * P = P) (p : GenArena ν) :
    projAmp P p ^ 2 = arenaObs P p :=
  Real.sq_sqrt (arenaObs_proj_nonneg hP hPP p)

omit [DecidableEq ν] in
/-- The amplitude is at most `a` when the expectation is at most `a²`. -/
theorem projAmp_le_of_le_sq {p : GenArena ν} {a : ℝ} (ha : 0 ≤ a) (h : arenaObs P p ≤ a ^ 2) :
    projAmp P p ≤ a :=
  (Real.sqrt_le_left ha).2 h

omit [DecidableEq ν] in
/-- The amplitude is at least `a` when the expectation is at least `a²`. -/
theorem le_projAmp_of_sq_le {p : GenArena ν} {a : ℝ} (h : a ^ 2 ≤ arenaObs P p) :
    a ≤ projAmp P p :=
  Real.le_sqrt_of_sq_le h

/-- The amplitude after a kick, at the ray of a vector. -/
theorem projAmp_kick_mk (hP : P.IsHermitian) (hPP : P * P = P)
    (U : Matrix.unitaryGroup ν ℂ) {v : EuclideanSpace ℂ ν} (hv : v ≠ 0) :
    projAmp P (arenaKick U (Projectivization.mk ℂ v hv))
      = ‖Matrix.toEuclideanLin (P * U.val) v‖ / ‖v‖ := by
  rw [projAmp, arenaObs_proj_kick_mk hP hPP U hv,
    Real.sqrt_sq (div_nonneg (norm_nonneg _) (norm_nonneg _))]

/-- ★★ **The amplitude inside a projector moves by at most the distance of the unitaries.** -/
theorem abs_projAmp_kick_sub_le (hP : P.IsHermitian) (hPP : P * P = P) (hPn : ‖P‖ ≤ 1)
    (U W : Matrix.unitaryGroup ν ℂ) (p : GenArena ν) :
    |projAmp P (arenaKick U p) - projAmp P (arenaKick W p)| ≤ ‖U.val - W.val‖ := by
  induction p using Projectivization.ind with
  | h v hv =>
    have hv0 : 0 < ‖v‖ := norm_pos_iff.2 hv
    rw [projAmp_kick_mk hP hPP U hv, projAmp_kick_mk hP hPP W hv, ← sub_div, abs_div,
      abs_of_pos hv0, div_le_iff₀ hv0]
    have hsub : Matrix.toEuclideanLin (P * U.val) v - Matrix.toEuclideanLin (P * W.val) v
        = Matrix.toEuclideanLin (P * (U.val - W.val)) v := by
      rw [Matrix.mul_sub, map_sub, LinearMap.sub_apply]
    have h1 := abs_norm_sub_norm_le (Matrix.toEuclideanLin (P * U.val) v)
      (Matrix.toEuclideanLin (P * W.val) v)
    rw [hsub] at h1
    have h2 := norm_toEuclideanLin_apply_le (P * (U.val - W.val)) v
    have h3 : ‖P * (U.val - W.val)‖ ≤ ‖U.val - W.val‖ :=
      (norm_mul_le _ _).trans (mul_le_of_le_one_left (norm_nonneg _) hPn)
    exact h1.trans (h2.trans (mul_le_mul_of_nonneg_right h3 hv0.le))

variable [Nonempty ν] {H F : Matrix ν ν ℂ}

/-- ★★ **The amplitude along the orbit of another matrix from a turned ray.** For `u ≥ 0` it is
within `u ‖F − H‖ + ‖V − 1‖` of the amplitude along the orbit of `H` from the ray itself. -/
theorem abs_projAmp_turned_fibre_sub_le (hP : P.IsHermitian) (hPP : P * P = P)
    (hPn : ‖P‖ ≤ 1) (hH : H.IsHermitian) (hF : F.IsHermitian) (V : Matrix.unitaryGroup ν ℂ)
    (p : GenArena ν) {u : ℝ} (hu : 0 ≤ u) :
    |projAmp P (arenaKick (idxFreeU hF u) (arenaKick V p))
        - projAmp P (arenaKick (idxFreeU hH u) p)|
      ≤ u * ‖F - H‖ + ‖V.val - 1‖ := by
  rw [arenaKick_arenaKick]
  refine (abs_projAmp_kick_sub_le hP hPP hPn _ _ p).trans ?_
  have hU : ‖(idxFreeU hF u).val‖ = 1 := CStarRing.norm_of_mem_unitary (idxFreeU hF u).property
  have e : (idxFreeU hF u * V).val - (idxFreeU hH u).val
      = (idxFreeU hF u).val * (V.val - 1) + ((idxFreeU hF u).val - (idxFreeU hH u).val) := by
    rw [show (idxFreeU hF u * V).val = (idxFreeU hF u).val * V.val from rfl, mul_sub, mul_one]
    abel
  have h1 : ‖(idxFreeU hF u).val * (V.val - 1)‖ ≤ ‖V.val - 1‖ := by
    refine (norm_mul_le _ _).trans ?_
    rw [hU, one_mul]
  have h2 : ‖(idxFreeU hF u).val - (idxFreeU hH u).val‖ ≤ u * ‖F - H‖ := by
    have h := Matrix.norm_exp_smul_neg_I_sub_le F H hF hH u
    rwa [abs_of_nonneg hu] at h
  rw [e]
  refine (norm_add_le _ _).trans ?_
  linarith

/-- ★★ **While the unperturbed expectation of a projector is at most `a²` the pointer hardly
moves.** A pointer with the projector `P` and a profile of derivative `z ≤ 0`, along the orbit
of `F` from the ray turned by `V`, with `T ‖F − H‖ + ‖V − 1‖ ≤ d`: if along the orbit of `H`
from the ray itself the expectation is at most `a²` up to `t_a ≤ T`, the displacement at
`t ≤ t_a` is at most `2|z| (a + d)² t`. -/
theorem freeShift_proj_turned_le (hP : P.IsHermitian) (hPP : P * P = P) (hPn : ‖P‖ ≤ 1)
    (hH : H.IsHermitian) (hF : F.IsHermitian) (V : Matrix.unitaryGroup ν ℂ) (p : GenArena ν)
    {z : ℝ} (hz : z ≤ 0) {a d Th ta : ℝ} (ha : 0 ≤ a)
    (hd : Th * ‖F - H‖ + ‖V.val - 1‖ ≤ d) (hta : ta ≤ Th)
    (hlo : ∀ s, 0 ≤ s → s ≤ ta → arenaObs P (arenaKick (idxFreeU hH s) p) ≤ a ^ 2) {t : ℝ}
    (ht0 : 0 ≤ t) (ht : t ≤ ta) :
    freeShift hF P z (arenaKick V p) t ≤ -2 * z * ((a + d) ^ 2 * t) := by
  have hgc := continuous_arenaObs_idxFreeU hF P (arenaKick V p)
  have hc0 : (0 : ℝ) ≤ -2 * z := by linarith
  have hE0 := norm_nonneg (F - H)
  have h1 : ∫ u in (0 : ℝ)..t, arenaObs P (arenaKick (idxFreeU hF u) (arenaKick V p))
      ≤ ∫ _u in (0 : ℝ)..t, (a + d) ^ 2 :=
    intervalIntegral.integral_mono_on ht0 (hgc.intervalIntegrable 0 t)
      (continuous_const.intervalIntegrable 0 t) (fun u hu => by
        have a1 := (abs_le.1 (abs_projAmp_turned_fibre_sub_le hP hPP hPn hH hF V p hu.1)).2
        have a2 := projAmp_le_of_le_sq ha (hlo u hu.1 (hu.2.trans ht))
        have a3 : u * ‖F - H‖ ≤ Th * ‖F - H‖ :=
          mul_le_mul_of_nonneg_right ((hu.2.trans ht).trans hta) hE0
        rw [← projAmp_sq hP hPP]
        exact pow_le_pow_left₀ (projAmp_nonneg _ _) (by linarith) 2)
  rw [intervalIntegral.integral_const, smul_eq_mul, sub_zero] at h1
  rw [freeShift, mul_comm ((a + d) ^ 2) t]
  exact mul_le_mul_of_nonneg_left h1 hc0

/-- ★★ **Across an interval where the unperturbed expectation of a projector is at least `a²`
the pointer advances.** As in `freeShift_proj_turned_le`, with `d ≤ a`: if along the orbit of
`H` the expectation is at least `a²` on `[t_b, t_c]`, `t_c ≤ T`, the displacement at every
`t ≥ t_c` is at least `2|z| (a − d)² (t_c − t_b)`. -/
theorem le_freeShift_proj_turned (hP : P.IsHermitian) (hPP : P * P = P) (hPn : ‖P‖ ≤ 1)
    (hH : H.IsHermitian) (hF : F.IsHermitian) (V : Matrix.unitaryGroup ν ℂ) (p : GenArena ν)
    {z : ℝ} (hz : z ≤ 0) {a d Th tb tc : ℝ}
    (hd : Th * ‖F - H‖ + ‖V.val - 1‖ ≤ d) (hda : d ≤ a) (htb : 0 ≤ tb) (hbc : tb ≤ tc)
    (htc : tc ≤ Th)
    (hhi : ∀ s, tb ≤ s → s ≤ tc → a ^ 2 ≤ arenaObs P (arenaKick (idxFreeU hH s) p)) {t : ℝ}
    (ht : tc ≤ t) :
    -2 * z * ((a - d) ^ 2 * (tc - tb)) ≤ freeShift hF P z (arenaKick V p) t := by
  have hgc := continuous_arenaObs_idxFreeU hF P (arenaKick V p)
  have hc0 : (0 : ℝ) ≤ -2 * z := by linarith
  have hE0 := norm_nonneg (F - H)
  have hG0 : ∀ x : GenArena ν, 0 ≤ arenaObs P x := arenaObs_proj_nonneg hP hPP
  have hmono : freeShift hF P z (arenaKick V p) tc ≤ freeShift hF P z (arenaKick V p) t :=
    driftShift_mono hgc (fun _ => hG0 _) (by linarith) ht
  have hsplit := intervalIntegral.integral_add_adjacent_intervals (μ := volume)
    (hgc.intervalIntegrable 0 tb) (hgc.intervalIntegrable tb tc)
  have h0b : 0 ≤ ∫ u in (0 : ℝ)..tb, arenaObs P (arenaKick (idxFreeU hF u) (arenaKick V p)) :=
    intervalIntegral.integral_nonneg htb fun u _ => hG0 _
  have hbc' : ∫ _u in tb..tc, (a - d) ^ 2
      ≤ ∫ u in tb..tc, arenaObs P (arenaKick (idxFreeU hF u) (arenaKick V p)) :=
    intervalIntegral.integral_mono_on hbc (continuous_const.intervalIntegrable tb tc)
      (hgc.intervalIntegrable tb tc) (fun u hu => by
        have hu0 : 0 ≤ u := htb.trans hu.1
        have a1 := (abs_le.1 (abs_projAmp_turned_fibre_sub_le hP hPP hPn hH hF V p hu0)).1
        have a2 := le_projAmp_of_sq_le (hhi u hu.1 hu.2)
        have a3 : u * ‖F - H‖ ≤ Th * ‖F - H‖ :=
          mul_le_mul_of_nonneg_right (hu.2.trans htc) hE0
        rw [← projAmp_sq hP hPP]
        exact pow_le_pow_left₀ (by linarith) (by linarith) 2)
  rw [intervalIntegral.integral_const, smul_eq_mul] at hbc'
  have h4 : -2 * z * ((a - d) ^ 2 * (tc - tb))
      ≤ -2 * z * ∫ u in (0 : ℝ)..tc, arenaObs P (arenaKick (idxFreeU hF u) (arenaKick V p)) :=
    mul_le_mul_of_nonneg_left (by rw [mul_comm]; linarith) hc0
  have h5 : freeShift hF P z (arenaKick V p) tc
      = -2 * z * ∫ u in (0 : ℝ)..tc, arenaObs P (arenaKick (idxFreeU hF u) (arenaKick V p)) :=
    rfl
  linarith

end Amplitude

/-! ### A unitary near the identity between two nearby rays -/

section Turn

/-- The reflection `1 − 2|u⟩⟨u|`. -/
def rayReflection (u : EuclideanSpace ℂ ν) : Matrix ν ν ℂ := 1 - (2 : ℂ) • outerProduct u

theorem rayReflection_conjTranspose (u : EuclideanSpace ℂ ν) :
    (rayReflection u)ᴴ = rayReflection u := by
  simp [rayReflection, Matrix.conjTranspose_sub, Matrix.conjTranspose_smul,
    (outerProduct_isHermitian u).eq]

theorem rayReflection_mul_self {u : EuclideanSpace ℂ ν} (hu : ‖u‖ = 1) :
    rayReflection u * rayReflection u = 1 := by
  simp only [rayReflection, sub_mul, mul_sub, Matrix.one_mul, Matrix.mul_one, Matrix.smul_mul,
    Matrix.mul_smul, outerProduct_mul_self_of_unit_norm u hu, smul_smul]
  module

theorem rayReflection_mem {u : EuclideanSpace ℂ ν} (hu : ‖u‖ = 1) :
    rayReflection u ∈ Matrix.unitaryGroup ν ℂ := by
  rw [Matrix.mem_unitaryGroup_iff, Matrix.star_eq_conjTranspose, rayReflection_conjTranspose,
    rayReflection_mul_self hu]

/-- A reflection acts as `w ↦ w − 2⟪u, w⟫ u`. -/
theorem toEuclideanLin_rayReflection (u w : EuclideanSpace ℂ ν) :
    Matrix.toEuclideanLin (rayReflection u) w = w - (2 * inner ℂ u w) • u := by
  rw [rayReflection, map_sub, map_smul, LinearMap.sub_apply, LinearMap.smul_apply,
    toEuclideanLin_outerProduct_apply, smul_smul]
  congr 1
  exact congrFun (congrArg DFunLike.coe (Matrix.toLpLin_one 2)) w

/-- Two rank-one projectors of unit vectors differ by at most twice the vectors' distance. -/
theorem norm_outerProduct_sub_le {x m : EuclideanSpace ℂ ν} (hx : ‖x‖ = 1) (hm : ‖m‖ = 1) :
    ‖outerProduct x - outerProduct m‖ ≤ 2 * ‖x - m‖ := by
  refine l2_opNorm_le_of_forall (by positivity) fun w => ?_
  have e : Matrix.toEuclideanLin (outerProduct x - outerProduct m) w
      = inner ℂ x w • (x - m) + inner ℂ (x - m) w • m := by
    rw [map_sub, LinearMap.sub_apply, toEuclideanLin_outerProduct_apply,
      toEuclideanLin_outerProduct_apply, inner_sub_left]
    module
  rw [e]
  refine (norm_add_le _ _).trans ?_
  rw [norm_smul, norm_smul, hm, mul_one]
  have h1 := norm_inner_le_norm (𝕜 := ℂ) x w
  have h2 := norm_inner_le_norm (𝕜 := ℂ) (x - m) w
  rw [hx, one_mul] at h1
  have h3 : ‖inner ℂ x w‖ * ‖x - m‖ ≤ ‖w‖ * ‖x - m‖ :=
    mul_le_mul_of_nonneg_right h1 (norm_nonneg _)
  linarith

variable [Nonempty ν]

/-- ★★ **A unitary near the identity between two unit vectors with a real inner product.** For
unit `x`, `y` with `⟪x, y⟫ = c ≥ 0` there is a unitary `V` (two reflections) with `V x = y` and
`‖V − 1‖ ≤ 4 ‖x − y‖`. -/
theorem exists_unitary_of_real_inner {x y : EuclideanSpace ℂ ν} (hx : ‖x‖ = 1) (hy : ‖y‖ = 1)
    {c : ℝ} (hc : inner ℂ x y = (c : ℂ)) (hc0 : 0 ≤ c) :
    ∃ V : Matrix.unitaryGroup ν ℂ, Matrix.toEuclideanLin V.val x = y
      ∧ ‖V.val - 1‖ ≤ 4 * ‖x - y‖ := by
  have hxx : inner ℂ x x = 1 := by
    rw [inner_self_eq_norm_sq_to_K, hx]
    norm_num
  have hyx : inner ℂ y x = (c : ℂ) := by
    rw [← inner_conj_symm, hc, Complex.conj_ofReal]
  have hc1 : c ≤ 1 := by
    have h := re_inner_le_norm (𝕜 := ℂ) x y
    rw [hc, hx, hy] at h
    simpa using h
  obtain ⟨n, hn⟩ : ∃ n : ℝ, n = ‖x + y‖ := ⟨_, rfl⟩
  have hn2 : n ^ 2 = 2 + 2 * c := by
    have h := norm_add_sq (𝕜 := ℂ) x y
    rw [hc, hx, hy] at h
    rw [hn, h]
    simp
    ring
  have hn0 : 0 < n := by
    have h0 : 0 ≤ n := by rw [hn]; exact norm_nonneg _
    rcases h0.eq_or_lt with h | h
    · rw [← h] at hn2
      nlinarith
    · exact h
  have hn2' : n ≤ 2 := by nlinarith
  obtain ⟨m, hmdef⟩ : ∃ m : EuclideanSpace ℂ ν, m = ((n⁻¹ : ℝ) : ℂ) • (x + y) := ⟨_, rfl⟩
  have hm : ‖m‖ = 1 := by
    rw [hmdef, norm_smul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (inv_pos.2 hn0), ← hn,
      inv_mul_cancel₀ hn0.ne']
  have hmx : inner ℂ m x = ((n⁻¹ * (1 + c) : ℝ) : ℂ) := by
    rw [hmdef, inner_smul_left, inner_add_left, hxx, hyx, Complex.conj_ofReal]
    push_cast
    ring
  have hxm : inner ℂ x m = ((n⁻¹ * (1 + c) : ℝ) : ℂ) := by
    rw [← inner_conj_symm, hmx, Complex.conj_ofReal]
  have hone : n⁻¹ * (1 + c) * n⁻¹ * 2 = 1 := by
    have : n ^ 2 ≠ 0 := by positivity
    field_simp
    linarith
  refine ⟨⟨rayReflection m, rayReflection_mem hm⟩ * ⟨rayReflection x, rayReflection_mem hx⟩,
    ?_, ?_⟩
  · show Matrix.toEuclideanLin (rayReflection m * rayReflection x) x = y
    have hmul : Matrix.toEuclideanLin (rayReflection m * rayReflection x) x
        = Matrix.toEuclideanLin (rayReflection m) (Matrix.toEuclideanLin (rayReflection x) x) :=
      DFunLike.congr_fun (Matrix.toLpLin_mul_same 2 (rayReflection m) (rayReflection x)) x
    have h1 : Matrix.toEuclideanLin (rayReflection x) x = -x := by
      rw [toEuclideanLin_rayReflection, hxx]
      module
    rw [hmul, h1, toEuclideanLin_rayReflection, inner_neg_right, hmx, hmdef, smul_smul]
    have e : (2 * -((n⁻¹ * (1 + c) : ℝ) : ℂ)) * ((n⁻¹ : ℝ) : ℂ) = -1 := by
      have : ((n⁻¹ * (1 + c) * n⁻¹ * 2 : ℝ) : ℂ) = 1 := by rw [hone]; norm_num
      push_cast at this ⊢
      linear_combination -this
    rw [e]
    module
  · show ‖rayReflection m * rayReflection x - 1‖ ≤ 4 * ‖x - y‖
    have e1 : rayReflection m * rayReflection x - 1
        = (rayReflection m - rayReflection x) * rayReflection x := by
      rw [sub_mul, rayReflection_mul_self hx]
    have e2 : rayReflection m - rayReflection x
        = (2 : ℂ) • (outerProduct x - outerProduct m) := by
      rw [rayReflection, rayReflection]
      module
    have hRx : ‖rayReflection x‖ = 1 := CStarRing.norm_of_mem_unitary (rayReflection_mem hx)
    have hxm' : ‖x - m‖ ≤ ‖x - y‖ := by
      refine (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).1 ?_
      have a1 := norm_sub_sq (𝕜 := ℂ) x m
      have a2 := norm_sub_sq (𝕜 := ℂ) x y
      rw [hxm, hx, hm] at a1
      rw [hc, hx, hy] at a2
      simp only [RCLike.re_to_complex, Complex.ofReal_re] at a1 a2
      have hre : n⁻¹ * (1 + c) = n / 2 := by
        field_simp
        linarith
      rw [a1, a2, hre]
      nlinarith
    rw [e1]
    refine (norm_mul_le _ _).trans ?_
    rw [hRx, mul_one, e2, norm_smul]
    have h2 : ‖(2 : ℂ)‖ = 2 := by norm_num
    rw [h2]
    have := norm_outerProduct_sub_le hx hm
    linarith

/-- ★★ **A unitary near the identity that mixes a second ray in.** For unit vectors `x`, `y`
and `0 ≤ ε ≤ 1/2` there is a unitary within `8 ε` of the identity that carries the ray of `x`
to the ray of `x + ε y`. -/
theorem exists_unitary_turn_mix {x y : EuclideanSpace ℂ ν} (hx : ‖x‖ = 1) (hy : ‖y‖ = 1)
    {ε : ℝ} (hε0 : 0 ≤ ε) (hε : ε ≤ 1 / 2) (hx0 : x ≠ 0) (hw : x + (ε : ℂ) • y ≠ 0) :
    ∃ V : Matrix.unitaryGroup ν ℂ, ‖V.val - 1‖ ≤ 8 * ε
      ∧ arenaKick V (Projectivization.mk ℂ x hx0) = Projectivization.mk ℂ (x + (ε : ℂ) • y) hw := by
  obtain ⟨w, hwdef⟩ : ∃ w : EuclideanSpace ℂ ν, w = x + (ε : ℂ) • y := ⟨_, rfl⟩
  have hεy : ‖(ε : ℂ) • y‖ = ε := by
    rw [norm_smul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hε0, hy, mul_one]
  have hwu : ‖w‖ ≤ 1 + ε := by
    rw [hwdef]
    refine (norm_add_le _ _).trans ?_
    rw [hx, hεy]
  have hwl : 1 - ε ≤ ‖w‖ := by
    have h := norm_sub_norm_le x (-((ε : ℂ) • y))
    rw [norm_neg, hx, hεy, sub_neg_eq_add, ← hwdef] at h
    exact h
  have hw0 : 0 < ‖w‖ := by linarith
  obtain ⟨y₀, hy₀def⟩ : ∃ y₀ : EuclideanSpace ℂ ν, y₀ = ((‖w‖⁻¹ : ℝ) : ℂ) • w := ⟨_, rfl⟩
  have hy₀ : ‖y₀‖ = 1 := by
    rw [hy₀def, norm_smul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (inv_pos.2 hw0),
      inv_mul_cancel₀ hw0.ne']
  -- the distance from `x` to the normalised mixture
  have hd : ‖x - y₀‖ ≤ 2 * ε := by
    have e : x - y₀ = (x - w) + (w - y₀) := by abel
    have h1 : ‖x - w‖ = ε := by
      rw [hwdef, sub_add_cancel_left, norm_neg, hεy]
    have h2 : ‖w - y₀‖ ≤ ε := by
      have e2 : w - y₀ = ((1 - ‖w‖⁻¹ : ℝ) : ℂ) • w := by
        rw [hy₀def]
        push_cast
        module
      rw [e2, norm_smul, Complex.norm_real, Real.norm_eq_abs]
      have e3 : |1 - ‖w‖⁻¹| * ‖w‖ = |‖w‖ - 1| := by
        rw [← abs_of_pos hw0, ← abs_mul, abs_of_pos hw0]
        congr 1
        field_simp
      rw [e3, abs_le]
      constructor <;> linarith
    rw [e]
    refine (norm_add_le _ _).trans ?_
    linarith
  -- a phase that makes the inner product real and not negative
  obtain ⟨c₀, hc₀⟩ : ∃ c₀ : ℂ, c₀ = inner ℂ x y₀ := ⟨_, rfl⟩
  obtain ⟨u, hu1, huc⟩ : ∃ u : ℂ, ‖u‖ = 1 ∧ u * c₀ = ((‖c₀‖ : ℝ) : ℂ) := by
    by_cases h0 : c₀ = 0
    · exact ⟨1, by simp, by simp [h0]⟩
    · have hn0 : (‖c₀‖ : ℂ) ≠ 0 := by
        exact_mod_cast (norm_pos_iff.2 h0).ne'
      refine ⟨(starRingEnd ℂ) c₀ / (‖c₀‖ : ℂ), ?_, ?_⟩
      · rw [norm_div, RCLike.norm_conj, Complex.norm_real, Real.norm_eq_abs, abs_norm,
          div_self (norm_pos_iff.2 h0).ne']
      · rw [div_mul_eq_mul_div, Complex.conj_mul', div_eq_iff hn0]
        ring
  obtain ⟨y₁, hy₁def⟩ : ∃ y₁ : EuclideanSpace ℂ ν, y₁ = u • y₀ := ⟨_, rfl⟩
  have hy₁ : ‖y₁‖ = 1 := by rw [hy₁def, norm_smul, hu1, hy₀, mul_one]
  have hin : inner ℂ x y₁ = ((‖c₀‖ : ℝ) : ℂ) := by
    rw [hy₁def, inner_smul_right, ← hc₀, huc]
  have hd1 : ‖x - y₁‖ ≤ ‖x - y₀‖ := by
    refine (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).1 ?_
    have a1 := norm_sub_sq (𝕜 := ℂ) x y₁
    have a2 := norm_sub_sq (𝕜 := ℂ) x y₀
    rw [hin, hx, hy₁] at a1
    rw [← hc₀, hx, hy₀] at a2
    simp only [RCLike.re_to_complex, Complex.ofReal_re] at a1 a2
    have h3 : c₀.re ≤ ‖c₀‖ := Complex.re_le_norm c₀
    rw [a1, a2]
    linarith
  obtain ⟨V, hV, hVn⟩ := exists_unitary_of_real_inner hx hy₁ hin (norm_nonneg _)
  refine ⟨V, by linarith, ?_⟩
  rw [arenaKick_mk]
  refine (Projectivization.mk_eq_mk_iff' ℂ _ _ _ _).2 ⟨u * ((‖w‖⁻¹ : ℝ) : ℂ), ?_⟩
  rw [hV, hy₁def, hy₀def, hwdef, smul_smul]

variable {P : Matrix ν ν ℂ}

/-- ★★★ **A turn near the identity that brings in the weight of a second ray.** For a projector
`P`, any two rays `p`, `q` and `0 ≤ ε ≤ 1/2` there is a unitary `V` within `8 ε` of the identity
such that, after every unitary `U`, the amplitude inside `P` from `V p` is at least
`(ε · projAmp (U q) − projAmp (U p)) / (1 + ε)`. -/
theorem exists_turn_projAmp_ge (hP : P.IsHermitian) (hPP : P * P = P) (p q : GenArena ν)
    {ε : ℝ} (hε0 : 0 ≤ ε) (hε : ε ≤ 1 / 2) :
    ∃ V : Matrix.unitaryGroup ν ℂ, ‖V.val - 1‖ ≤ 8 * ε
      ∧ ∀ U : Matrix.unitaryGroup ν ℂ,
        (ε * projAmp P (arenaKick U q) - projAmp P (arenaKick U p)) / (1 + ε)
          ≤ projAmp P (arenaKick U (arenaKick V p)) := by
  induction p using Projectivization.ind with
  | h v hv =>
  induction q using Projectivization.ind with
  | h v' hv' =>
    have hv0 : 0 < ‖v‖ := norm_pos_iff.2 hv
    have hv'0 : 0 < ‖v'‖ := norm_pos_iff.2 hv'
    obtain ⟨x, hxdef⟩ : ∃ x : EuclideanSpace ℂ ν, x = ((‖v‖⁻¹ : ℝ) : ℂ) • v := ⟨_, rfl⟩
    obtain ⟨y, hydef⟩ : ∃ y : EuclideanSpace ℂ ν, y = ((‖v'‖⁻¹ : ℝ) : ℂ) • v' := ⟨_, rfl⟩
    have hx : ‖x‖ = 1 := by
      rw [hxdef, norm_smul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (inv_pos.2 hv0),
        inv_mul_cancel₀ hv0.ne']
    have hy : ‖y‖ = 1 := by
      rw [hydef, norm_smul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (inv_pos.2 hv'0),
        inv_mul_cancel₀ hv'0.ne']
    have hx0 : x ≠ 0 := fun h => by rw [h, norm_zero] at hx; exact zero_ne_one hx
    have hy0 : y ≠ 0 := fun h => by rw [h, norm_zero] at hy; exact zero_ne_one hy
    have hεy : ‖(ε : ℂ) • y‖ = ε := by
      rw [norm_smul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hε0, hy, mul_one]
    have hwl : 1 - ε ≤ ‖x + (ε : ℂ) • y‖ := by
      have h := norm_sub_norm_le x (-((ε : ℂ) • y))
      rwa [norm_neg, hx, hεy, sub_neg_eq_add] at h
    have hwu : ‖x + (ε : ℂ) • y‖ ≤ 1 + ε := by
      refine (norm_add_le _ _).trans ?_
      rw [hx, hεy]
    have hw0 : 0 < ‖x + (ε : ℂ) • y‖ := by linarith
    have hw : x + (ε : ℂ) • y ≠ 0 := norm_pos_iff.1 hw0
    have hpx : Projectivization.mk ℂ v hv = Projectivization.mk ℂ x hx0 :=
      (Projectivization.mk_eq_mk_iff' ℂ _ _ _ _).2 ⟨((‖v‖ : ℝ) : ℂ), by
        rw [hxdef, smul_smul]
        have : ((‖v‖ : ℝ) : ℂ) * ((‖v‖⁻¹ : ℝ) : ℂ) = 1 := by
          rw [← Complex.ofReal_mul, mul_inv_cancel₀ hv0.ne', Complex.ofReal_one]
        rw [this, one_smul]⟩
    have hqy : Projectivization.mk ℂ v' hv' = Projectivization.mk ℂ y hy0 :=
      (Projectivization.mk_eq_mk_iff' ℂ _ _ _ _).2 ⟨((‖v'‖ : ℝ) : ℂ), by
        rw [hydef, smul_smul]
        have : ((‖v'‖ : ℝ) : ℂ) * ((‖v'‖⁻¹ : ℝ) : ℂ) = 1 := by
          rw [← Complex.ofReal_mul, mul_inv_cancel₀ hv'0.ne', Complex.ofReal_one]
        rw [this, one_smul]⟩
    obtain ⟨V, hVn, hV⟩ := exists_unitary_turn_mix hx hy hε0 hε hx0 hw
    refine ⟨V, hVn, fun U => ?_⟩
    rw [hpx, hqy, hV, projAmp_kick_mk hP hPP U hy0, projAmp_kick_mk hP hPP U hx0,
      projAmp_kick_mk hP hPP U hw, hx, hy, div_one, div_one]
    have hlin : Matrix.toEuclideanLin (P * U.val) (x + (ε : ℂ) • y)
        = Matrix.toEuclideanLin (P * U.val) x
          + (ε : ℂ) • Matrix.toEuclideanLin (P * U.val) y := by
      rw [map_add, map_smul]
    have h1 := norm_sub_norm_le ((ε : ℂ) • Matrix.toEuclideanLin (P * U.val) y)
      (-(Matrix.toEuclideanLin (P * U.val) x))
    rw [norm_neg, sub_neg_eq_add, norm_smul, Complex.norm_real, Real.norm_eq_abs,
      abs_of_nonneg hε0, add_comm, ← hlin] at h1
    have h1ε : (0 : ℝ) < 1 + ε := by linarith
    calc (ε * ‖Matrix.toEuclideanLin (P * U.val) y‖ - ‖Matrix.toEuclideanLin (P * U.val) x‖)
          / (1 + ε)
        ≤ ‖Matrix.toEuclideanLin (P * U.val) (x + (ε : ℂ) • y)‖ / (1 + ε) :=
          div_le_div_of_nonneg_right h1 h1ε.le
      _ ≤ ‖Matrix.toEuclideanLin (P * U.val) (x + (ε : ℂ) • y)‖ / ‖x + (ε : ℂ) • y‖ :=
          div_le_div_of_nonneg_left (norm_nonneg _) hw0 hwu

end Turn

end CSD.RecordLayer

end
