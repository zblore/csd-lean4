/-
Copyright (c) 2026 Zayn Blore. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zayn Blore
-/
module

public import CsdLean4.RecordLayer.TowerOpenStarts
public import CsdLean4.RecordLayer.RunTranslation
public import CsdLean4.RecordLayer.TorusConeRecord
public import CsdLean4.Mathlib.Analysis.Matrix.DuhamelBound

/-!
# A place reads its local law: a detector where the carrier's matrix is `c` times another's

**Category:** 7-SigmaLayer (the record layer). The author's programme "Completion of emergent
spacetime and resolution of locality" (2026-12-27), SP5, tasks 6, 7 and 11; BACKLOG #448;
`specs/operational-spacetime-architecture.md` §10. Under UA-27 (the fabric's local properties
are supplied); no further assumption.

`RecordLayer/InhomogeneousMember.lean` (UD-482) compares two members through the cone of an
observable, with `‖H‖` in place of the limiting speed; on the family's torus that bound is not
small at the times of the family's records. Here the comparison is made through the state: a
preparation inside a projector `P` evolves alike under two matrices as long as their
difference, applied after the second's propagator, is small on `P`.

* ★★ `norm_exp_sub_exp_mul_le` — **Duhamel on a subspace**: if
  `‖(C − A) exp(s A) P‖ ≤ b` for `0 ≤ s ≤ t` then `‖(exp(t C) − exp(t A)) P‖ ≤ t b`;
* `abs_projAmp_kick_sub_le_of_fixed`, `abs_arenaObs_proj_kick_sub_le_of_fixed` — the
  amplitude and the expectation of a projector, from a vector inside `P`, under two unitaries;
* `unitaryConj_isHermitian`, `unitaryConj_mul_self`, `norm_unitaryConj_le`;
* ★★ `shift_window` — a displacement `2 g ∫ f` from bounds on `f` before and in a window;
* ★★★ `place_shift_window` — **a detector moved by a symmetry `S` of `H`, in a member `K`
  whose propagator at `s/c` is within `1/(4·10⁶ k)` of `H`'s at `s` on `S P`: with the
  strength `c g` its pointer at `u/c` is displaced as the reference pointer is at `u`**, in
  the three ranges from which a count is read;
* ★★ `tower_det_count_slack` — `tower_det_count_open` with thresholds `1/5`, `51/200`, `1`.

## Exact scope

* The three ranges are those of the family's cut messenger at its detector
  (`famCut_arenaObs`); the thresholds are wider than `famDet_shift_aimed`'s by the error.
* **The closeness of the two propagators on `S P` is a hypothesis here.** It is proved for a
  named member in `RecordLayer/FabricProfileRecords.lean`.
* Displacements on the fibre where the profiles vanish, as elsewhere in the corpus.

References: `specs/future-work.md` (records to spacetime); `specs/BACKLOG.md` #448, #447;
`specs/operational-spacetime-architecture.md` (§10);
`specs/unified-record-spacetime-plan.md` (UA-27, UD-482, UD-532, UD-538);
`Mathlib/Analysis/Matrix/DuhamelBound.lean` (`norm_exp_smul_sub_exp_smul_le`);
`RecordLayer/ProjectorAmplitude.lean` (`projAmp_kick_mk`);
`RecordLayer/RunTranslation.lean` (`arenaObs_run_moved`);
`RecordLayer/TorusRecordControlledTimer.lean` (`integral_le_of_small`);
`RecordLayer/TowerOpenStarts.lean` (`tower_det_count_open`).
-/

@[expose] public section

noncomputable section

open CSD.SigmaLayer
open CSD.CV CSD.LF4 CSD.LF2 Projectivization Matrix.UnitaryGroup MeasureTheory NormedSpace Set
open scoped Manifold ContDiff Matrix Matrix.Norms.L2Operator LinearAlgebra.Projectivization
open scoped Topology Kronecker RealInnerProductSpace

namespace CSD.RecordLayer

/-! ### Duhamel on a subspace -/

section Duhamel

variable {m : Type*} [Fintype m] [DecidableEq m] [Nonempty m]

/-- ★★ **Duhamel on a subspace.** For skew-Hermitian `C`: if `‖(C − A) exp(s A) P‖ ≤ b` for
`0 ≤ s ≤ t`, then `‖(exp(t C) − exp(t A)) P‖ ≤ t b`. -/
theorem norm_exp_sub_exp_mul_le (C A P : Matrix m m ℂ) (hC : Cᴴ = -C) {t b : ℝ} (ht : 0 ≤ t)
    (hb : ∀ s, 0 ≤ s → s ≤ t → ‖(C - A) * exp (s • A) * P‖ ≤ b) :
    ‖(exp (t • C) - exp (t • A)) * P‖ ≤ t * b := by
  set φ : ℝ → Matrix m m ℂ := fun s => exp (s • C) * exp ((t - s) • A) * P with hφ
  have hderiv : ∀ s : ℝ,
      HasDerivAt φ (exp (s • C) * ((C - A) * exp ((t - s) • A) * P)) s := by
    intro s
    have h1 : HasDerivAt (fun u : ℝ => exp (u • C)) (exp (s • C) * C) s :=
      hasDerivAt_exp_smul_const C s
    have hg : HasDerivAt (fun u : ℝ => t - u) (-1) s := by
      simpa using (hasDerivAt_id s).const_sub t
    have h2 : HasDerivAt (fun u : ℝ => exp ((t - u) • A))
        ((-1 : ℝ) • (exp ((t - s) • A) * A)) s :=
      (hasDerivAt_exp_smul_const A (t - s)).scomp s hg
    have hmul := (h1.mul h2).mul_const P
    have hcomm : exp ((t - s) • A) * A = A * exp ((t - s) • A) :=
      (((Commute.refl A).smul_left (t - s)).exp_left).eq
    have hD : (exp (s • C) * C * exp ((t - s) • A)
          + exp (s • C) * ((-1 : ℝ) • (exp ((t - s) • A) * A))) * P
        = exp (s • C) * ((C - A) * exp ((t - s) • A) * P) := by
      rw [neg_one_smul, mul_neg, ← sub_eq_add_neg, hcomm]
      noncomm_ring
    exact hD ▸ hmul
  have hbound : ∀ s ∈ Set.Icc (0 : ℝ) t,
      ‖exp (s • C) * ((C - A) * exp ((t - s) • A) * P)‖ ≤ b := fun s hs =>
    calc ‖exp (s • C) * ((C - A) * exp ((t - s) • A) * P)‖
        ≤ ‖exp (s • C)‖ * ‖(C - A) * exp ((t - s) • A) * P‖ := norm_mul_le _ _
      _ = ‖(C - A) * exp ((t - s) • A) * P‖ := by
          rw [Matrix.l2_opNorm_exp_smul_skew C hC s, one_mul]
      _ ≤ b := hb _ (by linarith [hs.2]) (by linarith [hs.1])
  have hmvt := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le
    (f := φ) (f' := fun s => exp (s • C) * ((C - A) * exp ((t - s) • A) * P))
    (s := Set.Icc (0 : ℝ) t) (C := b)
    (fun s _ => (hderiv s).hasDerivWithinAt) hbound
    (convex_Icc 0 t) (Set.left_mem_Icc.2 ht) (Set.right_mem_Icc.2 ht)
  have hφt : φ t = exp (t • C) * P := by
    simp [hφ, sub_self]
  have hφ0 : φ 0 = exp (t • A) * P := by
    simp [hφ]
  rw [hφt, hφ0, ← sub_mul, sub_zero, Real.norm_of_nonneg ht] at hmvt
  linarith

end Duhamel

/-! ### A projector read from a vector inside another, under two unitaries -/

section Fixed

variable {ν : Type*} [Fintype ν] [DecidableEq ν] [Nonempty ν] {D P : Matrix ν ν ℂ}

omit [Nonempty ν] in
/-- **The amplitude inside a projector, from a vector inside `P` moved by `S`, changes by at
most the distance of the unitaries on `S P`.** -/
theorem abs_projAmp_kick_sub_le_of_fixed (hD : D.IsHermitian) (hDD : D * D = D)
    (hDn : ‖D‖ ≤ 1) (U W S : Matrix.unitaryGroup ν ℂ) {v : EuclideanSpace ℂ ν} (hv : v ≠ 0)
    (hPv : Matrix.toEuclideanLin P v = v) :
    |projAmp D (arenaKick (U * S) (Projectivization.mk ℂ v hv))
        - projAmp D (arenaKick (W * S) (Projectivization.mk ℂ v hv))|
      ≤ ‖(U.val - W.val) * (S.val * P)‖ := by
  have hv0 : 0 < ‖v‖ := norm_pos_iff.2 hv
  rw [projAmp_kick_mk hD hDD (U * S) hv, projAmp_kick_mk hD hDD (W * S) hv, ← sub_div, abs_div,
    abs_of_pos hv0, div_le_iff₀ hv0]
  have hP : ∀ X : Matrix ν ν ℂ, Matrix.toEuclideanLin (X * P) v = Matrix.toEuclideanLin X v :=
    fun X => by
      have h := DFunLike.congr_fun (Matrix.toLpLin_mul_same 2 X P) v
      rw [h, LinearMap.comp_apply]
      exact congrArg _ hPv
  have hsub : Matrix.toEuclideanLin (D * (U * S).val) v - Matrix.toEuclideanLin (D * (W * S).val) v
      = Matrix.toEuclideanLin (D * ((U.val - W.val) * (S.val * P))) v := by
    have e : D * ((U.val - W.val) * (S.val * P)) = (D * (U * S).val - D * (W * S).val) * P := by
      show D * ((U.val - W.val) * (S.val * P)) = (D * (U.val * S.val) - D * (W.val * S.val)) * P
      noncomm_ring
    rw [e, hP, map_sub, LinearMap.sub_apply]
  have h1 := abs_norm_sub_norm_le (Matrix.toEuclideanLin (D * (U * S).val) v)
    (Matrix.toEuclideanLin (D * (W * S).val) v)
  rw [hsub] at h1
  have h2 := norm_toEuclideanLin_apply_le (D * ((U.val - W.val) * (S.val * P))) v
  have h3 : ‖D * ((U.val - W.val) * (S.val * P))‖ ≤ ‖(U.val - W.val) * (S.val * P)‖ :=
    (norm_mul_le _ _).trans (mul_le_of_le_one_left (norm_nonneg _) hDn)
  exact h1.trans (h2.trans (mul_le_mul_of_nonneg_right h3 hv0.le))

/-- **The same for the expectation**: at most twice the distance. -/
theorem abs_arenaObs_proj_kick_sub_le_of_fixed (hD : D.IsHermitian) (hDD : D * D = D)
    (hDn : ‖D‖ ≤ 1) (U W S : Matrix.unitaryGroup ν ℂ) {v : EuclideanSpace ℂ ν} (hv : v ≠ 0)
    (hPv : Matrix.toEuclideanLin P v = v) :
    |arenaObs D (arenaKick (U * S) (Projectivization.mk ℂ v hv))
        - arenaObs D (arenaKick (W * S) (Projectivization.mk ℂ v hv))|
      ≤ 2 * ‖(U.val - W.val) * (S.val * P)‖ := by
  have h := abs_le.1 (abs_projAmp_kick_sub_le_of_fixed hD hDD hDn U W S hv hPv)
  have amp1 : ∀ x : GenArena ν, projAmp D x ≤ 1 := fun x => by
    have h1 := (le_abs_self _).trans ((abs_arenaObs_le_norm D x).trans hDn)
    rw [← projAmp_sq hD hDD] at h1
    nlinarith [projAmp_nonneg D x]
  have a0 := projAmp_nonneg D (arenaKick (U * S) (Projectivization.mk ℂ v hv))
  have b0 := projAmp_nonneg D (arenaKick (W * S) (Projectivization.mk ℂ v hv))
  have a1 := amp1 (arenaKick (U * S) (Projectivization.mk ℂ v hv))
  have b1 := amp1 (arenaKick (W * S) (Projectivization.mk ℂ v hv))
  rw [← projAmp_sq hD hDD, ← projAmp_sq hD hDD, abs_le]
  constructor <;> nlinarith [h.1, h.2]

omit [Nonempty ν] in
/-- A projector moved by a unitary is Hermitian. -/
theorem unitaryConj_isHermitian (hD : D.IsHermitian) (S : Matrix.unitaryGroup ν ℂ) :
    (S.val * D * star S.val).IsHermitian := by
  rw [Matrix.IsHermitian, Matrix.star_eq_conjTranspose, Matrix.conjTranspose_mul,
    Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose, hD.eq, Matrix.mul_assoc]

omit [Nonempty ν] in
/-- A projector moved by a unitary is idempotent. -/
theorem unitaryConj_mul_self (hDD : D * D = D) (S : Matrix.unitaryGroup ν ℂ) :
    S.val * D * star S.val * (S.val * D * star S.val) = S.val * D * star S.val := by
  have hS : star S.val * S.val = 1 := Matrix.mem_unitaryGroup_iff'.1 S.2
  calc S.val * D * star S.val * (S.val * D * star S.val)
      = S.val * D * (star S.val * S.val) * D * star S.val := by simp only [Matrix.mul_assoc]
    _ = S.val * D * star S.val := by rw [hS, Matrix.mul_one, Matrix.mul_assoc S.val D D, hDD]

/-- A matrix of norm at most `1` moved by a unitary has norm at most `1`. -/
theorem norm_unitaryConj_le (hDn : ‖D‖ ≤ 1) (S : Matrix.unitaryGroup ν ℂ) :
    ‖S.val * D * star S.val‖ ≤ 1 := by
  have h1 : ‖S.val‖ = 1 := CStarRing.norm_of_mem_unitary S.2
  have h2 : ‖star S.val‖ = 1 := by rw [norm_star, h1]
  calc ‖S.val * D * star S.val‖ ≤ ‖S.val‖ * ‖D‖ * ‖star S.val‖ :=
        (norm_mul_le _ _).trans (mul_le_mul_of_nonneg_right (norm_mul_le _ _) (norm_nonneg _))
    _ ≤ 1 := by rw [h1, h2, one_mul, mul_one]; exact hDn

end Fixed

/-! ### A displacement from bounds before and in a window -/

section Window

/-- ★★ **A displacement from bounds before and in a window.** For continuous `f` with values in
`[0, 1]`, at most `6/(10⁶ k)` up to `6144 Q k − (1536/2225) Q` and at least `98/100` on
`[6144 Q k − (384/2875) Q, 6144 Q k + (384/2875) Q]`: the displacement
`2 · 575/(1152 Q) · ∫₀ᵘ f` is at most `1/5` up to `6144 Q k − (1536/2225) Q`, at least
`51/200` from `6144 Q k + (384/2875) Q`, and at most `1` up to
`6144 Q k + (384/2875) Q + (192/14375) Q`. -/
theorem shift_window {Q k : ℕ} (hk : 1 ≤ k) (hQ0 : (0 : ℝ) < Q) {f : ℝ → ℝ}
    (cF : Continuous f) (F0 : ∀ s, 0 ≤ f s) (F1 : ∀ s, f s ≤ 1)
    (hlo : ∀ s, 0 ≤ s → s ≤ 6144 * (Q : ℝ) * k - 1536 / 2225 * Q →
      f s ≤ 6 / (10 ^ 6 * (k : ℝ)))
    (hhi : ∀ s, 6144 * (Q : ℝ) * k - 384 / 2875 * Q ≤ s →
      s ≤ 6144 * (Q : ℝ) * k + 384 / 2875 * Q → 98 / 100 ≤ f s) :
    (∀ u, 0 ≤ u → u ≤ 6144 * (Q : ℝ) * k - 1536 / 2225 * Q →
        2 * (575 / (1152 * (Q : ℝ))) * ∫ s in (0 : ℝ)..u, f s ≤ 1 / 5)
      ∧ (∀ u, 6144 * (Q : ℝ) * k + 384 / 2875 * Q ≤ u →
        51 / 200 ≤ 2 * (575 / (1152 * (Q : ℝ))) * ∫ s in (0 : ℝ)..u, f s)
      ∧ ∀ u, 6144 * (Q : ℝ) * k - 1536 / 2225 * Q ≤ u →
        u ≤ 6144 * (Q : ℝ) * k + 384 / 2875 * Q + 192 / 14375 * Q →
        2 * (575 / (1152 * (Q : ℝ))) * ∫ s in (0 : ℝ)..u, f s ≤ 1 := by
  have hk1 : (1 : ℝ) ≤ k := by exact_mod_cast hk
  have hk0 : (0 : ℝ) < k := by linarith
  have hQle : (Q : ℝ) ≤ Q * k := by nlinarith
  have hTP0 : 0 ≤ (6144 * (Q : ℝ) * k - 1536 / 2225 * Q) := by nlinarith
  have hTPB : (6144 * (Q : ℝ) * k - 1536 / 2225 * Q) ≤ (6144 * (Q : ℝ) * k - 384 / 2875 * Q) := by
    nlinarith
  have hTBC : (6144 * (Q : ℝ) * k - 384 / 2875 * Q) ≤ (6144 * (Q : ℝ) * k + 384 / 2875 * Q) := by
    nlinarith
  refine ⟨fun u h0 h1 => ?_, fun u h1 => ?_, fun u h0 h1 => ?_⟩
  · have h := integral_le_of_small cF h0 fun s hs0 hs1 => hlo s hs0 (hs1.trans h1)
    have e2 : 2 * (575 / (1152 * (Q : ℝ))) * (6 / (10 ^ 6 * (k : ℝ)) * (7000 * (Q : ℝ) * k))
        = 2 * 575 * 6 * 7000 / (1152 * 10 ^ 6) := by
      field_simp
    have h2 : 6 / (10 ^ 6 * (k : ℝ)) * u ≤ 6 / (10 ^ 6 * (k : ℝ)) * (7000 * (Q : ℝ) * k) :=
      mul_le_mul_of_nonneg_left (by nlinarith) (by positivity)
    have h3 := mul_le_mul_of_nonneg_left (h.trans h2)
      (by positivity : (0 : ℝ) ≤ 2 * (575 / (1152 * (Q : ℝ))))
    rw [e2] at h3
    have e3 : (2 * 575 * 6 * 7000 / (1152 * 10 ^ 6) : ℝ) ≤ 1 / 5 := by norm_num
    linarith
  · have h := le_integral_of_large cF F0 (hTP0.trans hTPB) hTBC h1 hhi
    have e : 2 * (575 / (1152 * (Q : ℝ))) * (98 / 100 * ((6144 * (Q : ℝ) * k + 384 / 2875 * Q)
        - (6144 * (Q : ℝ) * k - 384 / 2875 * Q))) = 4 / 15 * (98 / 100) := by
      field_simp
      ring
    have h4 := mul_le_mul_of_nonneg_left h
      (by positivity : (0 : ℝ) ≤ 2 * (575 / (1152 * (Q : ℝ))))
    rw [e] at h4
    linarith
  · have h := integral_le_of_small_then_one cF F1 hTP0 h0 hlo
    have e2 : 2 * (575 / (1152 * (Q : ℝ))) * (6 / (10 ^ 6 * (k : ℝ)) * (6144 * (Q : ℝ) * k))
        = 2 * 575 * 6 * 6144 / (1152 * 10 ^ 6) := by
      field_simp
    have h2 : 6 / (10 ^ 6 * (k : ℝ)) * (6144 * (Q : ℝ) * k - 1536 / 2225 * Q)
        ≤ 6 / (10 ^ 6 * (k : ℝ)) * (6144 * (Q : ℝ) * k) :=
      mul_le_mul_of_nonneg_left (by nlinarith) (by positivity)
    have e : 2 * (575 / (1152 * (Q : ℝ))) * ((6144 * (Q : ℝ) * k + 384 / 2875 * Q
        + 192 / 14375 * Q) - (6144 * (Q : ℝ) * k - 1536 / 2225 * Q))
        = 1150 / 1152 * (1071168 / 1279375) := by
      field_simp
      ring
    have h5 : 2 * (575 / (1152 * (Q : ℝ))) * (u - (6144 * (Q : ℝ) * k - 1536 / 2225 * Q))
        ≤ 2 * (575 / (1152 * (Q : ℝ))) * ((6144 * (Q : ℝ) * k + 384 / 2875 * Q
          + 192 / 14375 * Q) - (6144 * (Q : ℝ) * k - 1536 / 2225 * Q)) :=
      mul_le_mul_of_nonneg_left (by linarith) (by positivity)
    have h6 := mul_le_mul_of_nonneg_left h
      (by positivity : (0 : ℝ) ≤ 2 * (575 / (1152 * (Q : ℝ))))
    have h7 := mul_le_mul_of_nonneg_left h2
      (by positivity : (0 : ℝ) ≤ 2 * (575 / (1152 * (Q : ℝ))))
    rw [e] at h5
    rw [e2] at h7
    nlinarith

end Window

/-! ### A detector at a place where the member is `c` times the reference -/

section Place

variable {ν : Type*} [Fintype ν] [DecidableEq ν] [Nonempty ν] {H K D P : Matrix ν ν ℂ}

set_option maxHeartbeats 1600000 in
/-- ★★★ **A place reads its local law.** `H`, `K` Hermitian; `S` a unitary commuting with `H`;
`D` a projector; `v` a vector inside `P` with the reference expectations of `D` along `H`'s
orbit at most `5/(10⁶ k)` up to `6144 Q k − (1536/2225) Q` and at least `99/100` on
`[6144 Q k − (384/2875) Q, 6144 Q k + (384/2875) Q]`; and `K`'s propagator at `s/c` within
`1/(4·10⁶ k)` of `H`'s at `s` on `S P`, for `0 ≤ s ≤ 6200 Q k`. Then the pointer on the moved
projector `S D S†` with the strength `c · 575/(1152 Q)`, in the member `K` from the moved ray,
is displaced at the flow time `u/c` by at most `1/5` for `u ≤ 6144 Q k − (1536/2225) Q`, at
least `51/200` for `u ≥ 6144 Q k + (384/2875) Q`, and at most `1` for
`u ≤ 6144 Q k + (384/2875) Q + (192/14375) Q`. -/
theorem place_shift_window (hH : H.IsHermitian) (hK : K.IsHermitian) (hD : D.IsHermitian)
    (hDD : D * D = D) (hDn : ‖D‖ ≤ 1) (S : Matrix.unitaryGroup ν ℂ)
    (hS : S.val * H = H * S.val) {c : ℝ} (hc : 0 < c) {v : EuclideanSpace ℂ ν} (hv : v ≠ 0)
    (hPv : Matrix.toEuclideanLin P v = v) {Q k : ℕ} (hk : 1 ≤ k) (hQ0 : (0 : ℝ) < Q)
    (hε : ∀ s, 0 ≤ s → s ≤ 6200 * (Q : ℝ) * k →
      ‖((idxFreeU hK (s / c)).val - (idxFreeU hH s).val) * (S.val * P)‖
        ≤ 1 / (4 * 10 ^ 6 * (k : ℝ)))
    (hlo : ∀ s, 0 ≤ s → s ≤ 6144 * (Q : ℝ) * k - 1536 / 2225 * Q →
      arenaObs D (arenaKick (idxFreeU hH s) (Projectivization.mk ℂ v hv))
        ≤ 5 / (10 ^ 6 * (k : ℝ)))
    (hhi : ∀ s, 6144 * (Q : ℝ) * k - 384 / 2875 * Q ≤ s →
      s ≤ 6144 * (Q : ℝ) * k + 384 / 2875 * Q →
      99 / 100 ≤ arenaObs D (arenaKick (idxFreeU hH s) (Projectivization.mk ℂ v hv))) :
    (∀ u, 0 ≤ u → u ≤ 6144 * (Q : ℝ) * k - 1536 / 2225 * Q →
        freeShift hK (S.val * D * star S.val) (-(c * (575 / (1152 * (Q : ℝ)))))
          (arenaKick S (Projectivization.mk ℂ v hv)) (u / c) ≤ 1 / 5)
      ∧ (∀ u, 6144 * (Q : ℝ) * k + 384 / 2875 * Q ≤ u →
        51 / 200 ≤ freeShift hK (S.val * D * star S.val) (-(c * (575 / (1152 * (Q : ℝ)))))
          (arenaKick S (Projectivization.mk ℂ v hv)) (u / c))
      ∧ ∀ u, 6144 * (Q : ℝ) * k - 1536 / 2225 * Q ≤ u →
        u ≤ 6144 * (Q : ℝ) * k + 384 / 2875 * Q + 192 / 14375 * Q →
        freeShift hK (S.val * D * star S.val) (-(c * (575 / (1152 * (Q : ℝ)))))
          (arenaKick S (Projectivization.mk ℂ v hv)) (u / c) ≤ 1 := by
  have hk1 : (1 : ℝ) ≤ k := by exact_mod_cast hk
  have hk0 : (0 : ℝ) < k := by linarith
  have hQle : (Q : ℝ) ≤ Q * k := by nlinarith
  have hD2 := unitaryConj_isHermitian hD S
  have hDD2 := unitaryConj_mul_self hDD S
  have hDn2 := norm_unitaryConj_le hDn S
  have hSS : star S.val * S.val = 1 := Matrix.mem_unitaryGroup_iff'.1 S.2
  set f : ℝ → ℝ := fun τ => arenaObs (S.val * D * star S.val)
    (arenaKick (idxFreeU hK (τ / c)) (arenaKick S (Projectivization.mk ℂ v hv))) with hf
  have cF : Continuous f :=
    (continuous_arenaObs_idxFreeU hK (S.val * D * star S.val)
      (arenaKick S (Projectivization.mk ℂ v hv))).comp (continuous_id.div_const c)
  have F0 : ∀ s, 0 ≤ f s := fun s => arenaObs_proj_nonneg hD2 hDD2 _
  have F1 : ∀ s, f s ≤ 1 := fun s =>
    (le_abs_self _).trans ((abs_arenaObs_le_norm _ _).trans hDn2)
  have href : ∀ s, arenaObs D (arenaKick (idxFreeU hH s) (Projectivization.mk ℂ v hv))
      = arenaObs (S.val * D * star S.val)
        (arenaKick (idxFreeU hH s * S) (Projectivization.mk ℂ v hv)) := fun s => by
    rw [← arenaKick_arenaKick, arenaObs_run_moved hH hS]
    congr 1
    calc D = (star S.val * S.val) * D * (star S.val * S.val) := by
          rw [hSS, Matrix.one_mul, Matrix.mul_one]
      _ = star S.val * (S.val * D * star S.val) * S.val := by simp only [Matrix.mul_assoc]
  have hnear : ∀ s, 0 ≤ s → s ≤ 6200 * (Q : ℝ) * k →
      |f s - arenaObs D (arenaKick (idxFreeU hH s) (Projectivization.mk ℂ v hv))|
        ≤ 1 / (2 * 10 ^ 6 * (k : ℝ)) := fun s h0 h1 => by
    rw [href, hf]
    simp only [arenaKick_arenaKick]
    refine (abs_arenaObs_proj_kick_sub_le_of_fixed hD2 hDD2 hDn2 (idxFreeU hK (s / c))
      (idxFreeU hH s) S hv hPv).trans ?_
    have h := hε s h0 h1
    have e : 2 * (1 / (4 * 10 ^ 6 * (k : ℝ))) = 1 / (2 * 10 ^ 6 * (k : ℝ)) := by
      field_simp
      ring
    linarith
  have hsmall : (1 : ℝ) / (2 * 10 ^ 6 * (k : ℝ)) ≤ 1 / 100 := by
    rw [div_le_div_iff₀ (by positivity) (by norm_num)]
    nlinarith
  have e56 : 5 / (10 ^ 6 * (k : ℝ)) + 1 / (2 * 10 ^ 6 * (k : ℝ)) ≤ 6 / (10 ^ 6 * (k : ℝ)) := by
    have e : 5 / (10 ^ 6 * (k : ℝ)) + 1 / (2 * 10 ^ 6 * (k : ℝ))
        = 11 / 2 / (10 ^ 6 * (k : ℝ)) := by
      field_simp
      ring
    rw [e]
    exact div_le_div_of_nonneg_right (by norm_num) (by positivity)
  have hlo' : ∀ s, 0 ≤ s → s ≤ 6144 * (Q : ℝ) * k - 1536 / 2225 * Q →
      f s ≤ 6 / (10 ^ 6 * (k : ℝ)) := fun s h0 h1 => by
    have a := abs_le.1 (hnear s h0 (by nlinarith))
    linarith [hlo s h0 h1, a.2]
  have hhi' : ∀ s, 6144 * (Q : ℝ) * k - 384 / 2875 * Q ≤ s →
      s ≤ 6144 * (Q : ℝ) * k + 384 / 2875 * Q → 98 / 100 ≤ f s := fun s h0 h1 => by
    have a := abs_le.1 (hnear s (by nlinarith) (by nlinarith))
    linarith [hhi s h0 h1, a.1]
  have hΦ : ∀ u, freeShift hK (S.val * D * star S.val) (-(c * (575 / (1152 * (Q : ℝ)))))
        (arenaKick S (Projectivization.mk ℂ v hv)) (u / c)
      = 2 * (575 / (1152 * (Q : ℝ))) * ∫ s in (0 : ℝ)..u, f s := fun u => by
    have h := intervalIntegral.integral_comp_div (a := (0 : ℝ)) (b := u)
      (fun s => arenaObs (S.val * D * star S.val)
        (arenaKick (idxFreeU hK s) (arenaKick S (Projectivization.mk ℂ v hv)))) hc.ne'
    rw [zero_div, smul_eq_mul] at h
    rw [freeShift, hf]
    simp only []
    rw [h]
    ring
  obtain ⟨w1, w2, w3⟩ := shift_window hk hQ0 cF F0 F1 hlo' hhi'
  refine ⟨fun u h0 h1 => ?_, fun u h1 => ?_, fun u h0 h1 => ?_⟩
  · rw [hΦ]
    exact w1 u h0 h1
  · rw [hΦ]
    exact w2 u h1
  · rw [hΦ]
    exact w3 u h0 h1

end Place

/-! ### The count, with wider thresholds -/

section Gen

variable {ν : Type*} [Fintype ν] [DecidableEq ν] [Nonempty ν] {H : Matrix ν ν ℂ}
  {G : ℕ → Matrix ν ν ℂ} {cs : ℕ → ℝ} {Q k : ℕ}

variable (hGn : ∀ j, ‖G j‖ ≤ 1) (hcs0 : ∀ j, 0 ≤ cs j)
  (hcsle : ∀ j, cs j ≤ 50 / (8 * (Q : ℝ))) {np : ℕ} (hn : np + 1 ≤ 50)

include hGn hcs0 hcsle hn

variable (hH : H.IsHermitian) (hG : ∀ j, (G j).IsHermitian)

include hH hG

variable (hk : 1 ≤ k) (hQ : 10 ^ 40 * k ^ 8 ≤ Q) {N : ℕ} (e : ν ≃ Fin (N + 1))

include hk hQ

set_option maxHeartbeats 1600000 in
/-- ★★ **A pointer on an observable with expectations `≥ 0`, from a start off the fibre.** For
`T ≤ 6200 Q k`: if the displacement on the fibre is at most `1/5` at `T` the pointer has
counted `0` at `T`, and if it is between `51/200` and `1` it has counted `1`. -/
theorem tower_det_count_slack (j : Fin (np + 1))
    (hpos : ∀ x : GenArena ν, 0 ≤ arenaObs (G j) x) (P : GenArena ν)
    (V : Matrix.unitaryGroup ν ℂ)
    (hV : ‖V.val - 1‖ ≤ 1 / (10 ^ 9 * (k : ℝ))) (θ : ℕ → KTorus)
    (hθ : ∀ i, NearStart (1 / (10 ^ 15 * (k : ℝ) ^ 2)) (θ i)) {T : ℝ} (hT0 : 0 ≤ T)
    (hT : T ≤ 6200 * (Q : ℝ) * k) :
    (freeShift hH (G j) (-(cs j)) P T ≤ 1 / 5 →
      IsTowerCount (towerRunC H G cs e np (arenaKick V P) θ) j T 0)
    ∧ (51 / 200 ≤ freeShift hH (G j) (-(cs j)) P T →
        freeShift hH (G j) (-(cs j)) P T ≤ 1 →
      IsTowerCount (towerRunC H G cs e np (arenaKick V P) θ) j T 1) := by
  have hk1 : (1 : ℝ) ≤ k := by exact_mod_cast hk
  have hQ0 := one_Q_pos hk hQ
  have hk2 : (1 : ℝ) ≤ (k : ℝ) ^ 2 := one_le_pow₀ hk1
  have hρs : 1 / (10 ^ 15 * (k : ℝ) ^ 2) ≤ 1 / 1000 := by
    rw [div_le_div_iff₀ (by positivity) (by norm_num)]
    nlinarith
  obtain ⟨η, x, hη, hx, hθ1, hθ2⟩ := hθ j
  have hη' : |η| ≤ 1 / 1000 := hη.le.trans hρs
  have hg0 : (0 : ℝ) ≤ cs j := hcs0 j
  have hzn := (scaledTrainF_near (g := cs j) hθ2
    (abs_of_nonneg hg0).le (hx.le.trans hρs)).2.2
  have hz : (scaledTrainF_periodic (cs j)).deriv_periodic.lift (θ j).2
      ≤ 0 := by
    have a := abs_le.1 hzn
    nlinarith [a.2]
  have hd := abs_le.1 (abs_tower_shift_sub_le hGn hcs0 hcsle hn hH hG V hV θ (fun i => hθ i) j
    P hT0 hT)
  have hlT : towerLam Q k * T ≤ 1 / 1000 :=
    (mul_le_mul_of_nonneg_left hT (towerLam_nonneg Q k)).trans (towerLam_mul_le hk hQ0)
  have hDc : Continuous fun u : ℝ => freeShift (towerFibreH_isHermitian hH hG cs np θ) (G j)
      ((scaledTrainF_periodic (cs j)).deriv_periodic.lift (θ j).2)
      (arenaKick V P) u := continuous_freeShift _ _ _ _
  have hDm : Monotone fun u : ℝ => freeShift (towerFibreH_isHermitian hH hG cs np θ) (G j)
      ((scaledTrainF_periodic (cs j)).deriv_periodic.lift (θ j).2)
      (arenaKick V P) u := fun a b hab =>
    freeShift_mono_of_nonneg _ _ hpos hz _ hab
  have hγ : ∀ u, towerPointers N np
        (towerRunC H G cs e np (arenaKick V P) θ u) j
      = pshift (freeShift (towerFibreH_isHermitian hH hG cs np θ) (G j)
          ((scaledTrainF_periodic (cs j)).deriv_periodic.lift (θ j).2)
          (arenaKick V P) u)
        ((((1 / 12 + η : ℝ) : AddCircle (1 : ℝ))), (θ j).2) := fun u => by
    rw [towerGatedRun_pointer e hH hG _ _ np (arenaKick V P) θ
      (towerFibreH_isHermitian hH hG cs np θ) u j]
    exact congrArg (pshift _) (Prod.ext hθ1 rfl)
  refine ⟨fun h => ?_, fun h1 h2 => ?_⟩
  · exact pointer_count_zero_near
      (π := fun z : Tower N np => towerPointers N np z j) hT0 hDc hDm
      (freeShift_zero _ _ _ _) hγ hη' (by
        have a := abs_le.1 hη'
        linarith [hd.2])
  · exact pointer_count_one_near
      (π := fun z : Tower N np => towerPointers N np z j) hT0 hDc hDm
      (freeShift_zero _ _ _ _) hγ hη' (by
        have a := abs_le.1 hη'
        linarith [hd.1]) (by
        have a := abs_le.1 hη'
        linarith [hd.2])

end Gen

end CSD.RecordLayer

end
