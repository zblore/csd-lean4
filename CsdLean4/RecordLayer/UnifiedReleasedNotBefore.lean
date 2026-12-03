/-
Copyright (c) 2026 Zayn Blore. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zayn Blore
-/
module

public import CsdLean4.RecordLayer.UnifiedReleasedReading
public import CsdLean4.Mathlib.Analysis.Matrix.DuhamelVector
public import CsdLean4.Mathlib.Geometry.Manifold.HamiltonianFlowLocality

/-!
# The released return: not before the event, on every fibre

**Category:** 7-SigmaLayer (the record layer). BACKLOG #437 (obligation UO-26, the mechanism
of UA-22; link L2 of the skeleton, `specs/unified-record-spacetime-plan.md` §9.4, condition
R2, first half; route (γ7b) of the task plans, first part; contract UD-307).

UD-287 gave R3 from an open set of starts that is not exhibited, and said of R2: "count `0`
at `t₁` from every ready start and on every fibre is a statement about all starts, and
continuity gives nothing for it". Off the fibre where the detector's profile vanishes the run
has no closed form, because once the event's record opens the window the detector's term
and the released term do not commute. Here **the first half of R2**: up to the flow time at
which the event carrier reaches its region, the detector has counted `0`, on every fibre of
the event's pointer and from every angle of the detector's ready arc on every fibre of the
detector.

**How.** Three steps, none of which solves the run after the window opens.

1. *A flow is decided by its field where the orbit goes*
   (`IsSymplectic.hamiltonianFlow_eq_of_eqOn_isOpen`). Where the window is shut the released
   term is absent from the energy, and the detector's term `η (−2⟨1 ⊗ Q⟩)` goes into the
   carriers' energy as `1 ⊗ η Q` (`releasedEnergy_eq_coupledEnergy_of_shut`). So while the
   event pointer's angle stays where the window vanishes, the run on any fibre of the
   detector is a coupled run that is known, and `η Q` commutes with `Q`: the detector reads
   the return carrier where it was prepared (`stepShift_released_of_shut`).
2. *A perturbation acts only where the unperturbed run is*
   (`Matrix.norm_exp_smul_apply_sub_le`). On a fibre `φ` of the event's pointer the event
   carrier runs by `H + f(φ) P`. The operator bound `|f(φ)| ‖P‖ t` is of order one over the
   run. But `P` is a projector that the free packet does not occupy before the event, so the
   state moves by at most `|f(φ)| t √ε`, and the occupancy on the fibre `φ` is at most
   `(1 + |f(φ)| t)² ε` (`arenaObs_idem_idxCarrierU_le`).
3. *A pointer that has moved less than a sixth of a turn, either way, has not displayed*
   (`step_record_zero_of_abs_shift`). On half of the fibres the pointer's rate has the other
   sign, and the monotone count of UD-287 does not apply.

* `re_inner_toEuclideanLin_idem`, `norm_toEuclideanLin_idem_le`,
  ★★★ `arenaObs_idem_idxCarrierU_le` — a projector read along a perturbed run;
* ★ `releasedEnergy_eq_coupledEnergy_of_shut`, ★★★ `stepShift_released_of_shut` — the run
  while the window is shut, on any fibre of the detector;
* ★★ `step_record_zero_of_abs_shift` — the count `0` from a small displacement of either
  sign;
* `regionProj_mul_self`, `abs_scaledTrainF_lift_le`, `notBefore_numbers`;
* ★★★ `released_notBefore` — **the instance**: on the arena of UD-285 and UD-287, with
  `m ≥ 800 k³`, "the detector has counted `0` at `1250 m² (π/2 − 1/k) − θ`" is a recorded
  fact from the prepared carriers, the event pointer at `1/6` on any fibre, and the detector
  anywhere in its ready arc on any fibre.

## Honest scope

⚠️ **Before the event, not before the return.** The flow time is the last before the event
carrier reaches the far half of its ring. R2 asks the count `0` up to the event's time plus
the return's transit, `1250 (m² + n²)(π/2 − 1/k) − θ`. Between the two the window is open,
the detector's term changes the released observable's expectation, the event pointer's
conserved angle then moves, and that run is not described on any fibre but `χ₂ = 0`. So
this says the detector does not count before the event; it does not yet say that the
evidence does not outrun the return.

⚠️ **The carriers are the prepared packets and the event pointer starts at `1/6`.** Every
fibre of both pointers and every ready angle of the detector are covered; other rays of the
carriers and other angles of the event pointer are not. The set of starts covered has
measure zero in the arena (the carriers' ray and one angle are fixed).

⚠️ **No size for the open set of R3.** That needs the same run after the window opens.

⚠️ **`m ≥ 800 k³`**, where UD-287 has `m ≥ 100 k³`: the margin between the gate's shut
width and the event pointer's travel at `φ = 0` is two parts in a hundred, and the packet's
tail at `1/(2k)` in place of `1/k` buys the rest.

⚠️ **The arena of UD-285**: the event is one carrier reaching a region, the detector reads a
region; no clock, no stamp, no meeting. The later arenas add pointers whose terms would have
to be carried through the same three steps.

⚠️ **Flow times.** `1250 m² (π/2 − 1/k) − θ` is a flow time of the statement (UA-7).

No new assumption.

References: `specs/BACKLOG.md` #437; `specs/unified-record-spacetime-plan.md` (UA-4, UA-5,
UA-7, UA-20, UA-22, UO-26, UD-285, UD-286, UD-287, UD-307; §9.4, R2, R3);
`specs/unified-records-spacetime-task-plans.md` (§9, route (γ7b));
`Mathlib/Analysis/Matrix/DuhamelVector.lean` (`Matrix.norm_exp_smul_apply_sub_le`);
`Mathlib/Geometry/Manifold/HamiltonianFlowLocality.lean`
(`DifferentialForm.IsSymplectic.hamiltonianFlow_eq_of_eqOn_isOpen`);
`LF4/PointerStep.lean` (`hamiltonianFlow_stepEnergy`); `LF4/ControlledStep.lean`
(`controlObs`, `torusWindow`); `LF4/ArenaCoupledFlow.lean` (`coupledEnergy`);
`RecordLayer/UnifiedDiracClock.lean` (`hamiltonianFlow_coupledEnergy_reindex`,
`idxCarrierU`, `idxPointerShift`, `norm_idxCarrierU_sub_le`);
`RecordLayer/UnifiedReleasedReading.lean` (`arenaKick_idxCarrierU_kronecker_add_prodRay`,
`idxPointerShift_kronecker_add`); `RecordLayer/UnifiedReleasedOpen.lean` (`stepShift`,
`stepPointer_flow`, `released_open_starts`); `RecordLayer/UnifiedReleasedFibres.lean`
(`released_fibre_instance`, the event pointer's fibres by the operator bound);
`RecordLayer/UnifiedReleasedShifted.lean` (`arenaObs_farHalf_finePacket_at_le`);
`RecordLayer/DiracPointerThreshold.lean` (`pshift_notMem_displayArc`);
`RecordLayer/ArcWindow.lean` (`gateWindow`, `arcWindow_eq_zero`); `specs/future-work.md`.
-/

@[expose] public section

noncomputable section

open CSD.CV CSD.LF4 CSD.SigmaLayer Projectivization Matrix.UnitaryGroup MeasureTheory
open NormedSpace Set
open scoped Manifold ContDiff Matrix Matrix.Norms.L2Operator LinearAlgebra.Projectivization
open scoped Topology Kronecker

namespace CSD.RecordLayer

/-! ### A projector read along a perturbed run -/

section Idem

variable {ι : Type*} [Fintype ι] [DecidableEq ι] {A₀ B₀ : Matrix ι ι ℂ} {f : ℝ → ℝ}

/-- For a Hermitian idempotent `B`, `re ⟨x, B x⟩ = ‖B x‖²`. -/
theorem re_inner_toEuclideanLin_idem (hB : B₀.IsHermitian) (hBB : B₀ * B₀ = B₀)
    (x : EuclideanSpace ℂ ι) :
    (inner ℂ x (Matrix.toEuclideanLin B₀ x)).re = ‖Matrix.toEuclideanLin B₀ x‖ ^ 2 := by
  have h1 : Matrix.toEuclideanLin B₀ x
      = Matrix.toEuclideanLin B₀ (Matrix.toEuclideanLin B₀ x) := by
    rw [← Matrix.toEuclideanLin_mul_apply', hBB]
  have h2 : inner ℂ x (Matrix.toEuclideanLin B₀ (Matrix.toEuclideanLin B₀ x))
      = inner ℂ (Matrix.toEuclideanLin B₀ x) (Matrix.toEuclideanLin B₀ x) := by
    rw [← LinearMap.adjoint_inner_left, ← Matrix.toEuclideanLin_conjTranspose_eq_adjoint, hB.eq]
  calc (inner ℂ x (Matrix.toEuclideanLin B₀ x)).re
      = (inner ℂ x (Matrix.toEuclideanLin B₀ (Matrix.toEuclideanLin B₀ x))).re := by rw [← h1]
    _ = (inner ℂ (Matrix.toEuclideanLin B₀ x) (Matrix.toEuclideanLin B₀ x)).re := by rw [h2]
    _ = ‖Matrix.toEuclideanLin B₀ x‖ ^ 2 := by
        rw [inner_self_eq_norm_sq_to_K]
        norm_cast

/-- A Hermitian idempotent does not lengthen a vector. -/
theorem norm_toEuclideanLin_idem_le (hB : B₀.IsHermitian) (hBB : B₀ * B₀ = B₀)
    (x : EuclideanSpace ℂ ι) : ‖Matrix.toEuclideanLin B₀ x‖ ≤ ‖x‖ := by
  have h1 := re_inner_toEuclideanLin_idem hB hBB x
  have h2 := re_inner_le_norm (𝕜 := ℂ) x (Matrix.toEuclideanLin B₀ x)
  rcases (norm_nonneg (Matrix.toEuclideanLin B₀ x)).eq_or_lt with h0 | h0
  · rw [← h0]
    exact norm_nonneg x
  · refine le_of_mul_le_mul_right ?_ h0
    have h3 : (inner ℂ x (Matrix.toEuclideanLin B₀ x)).re ≤ ‖x‖ * ‖Matrix.toEuclideanLin B₀ x‖ :=
      h2
    nlinarith

variable [Nonempty ι]

/-- ★★★ **A projector that the free run does not see is not seen by the coupled run
either**, on any fibre. `B₀` a Hermitian idempotent. If its expectation along the free run of
`A₀` from the ray `p` is at most `ε` up to the flow time `t`, then along the run of
`A₀ + f(φ) B₀` it is at most `(1 + |f(φ)| t)² ε` at `t`. The perturbation acts only where the
free run is, so its strength enters multiplied by `ε`. -/
theorem arenaObs_idem_idxCarrierU_le (hA : A₀.IsHermitian) (hB : B₀.IsHermitian)
    (hBB : B₀ * B₀ = B₀) (hf : Function.Periodic f 1) (φ : AddCircle (1 : ℝ))
    (p : GenArena ι) {t ε : ℝ} (ht : 0 ≤ t) (hε : 0 ≤ ε)
    (h : ∀ s, 0 ≤ s → s ≤ t → arenaObs B₀ (arenaKick (idxFreeU hA s) p) ≤ ε) :
    arenaObs B₀ (arenaKick (idxCarrierU hA hB hf φ t) p) ≤ (1 + |hf.lift φ| * t) ^ 2 * ε := by
  induction p using Projectivization.ind with
  | h v hv =>
  have hn : 0 < ‖v‖ := norm_pos_iff.2 hv
  have obs : ∀ U : Matrix.unitaryGroup ι ℂ,
      arenaObs B₀ (arenaKick U (Projectivization.mk ℂ v hv))
        = ‖Matrix.toEuclideanLin B₀ (Matrix.toEuclideanLin U.val v)‖ ^ 2 / ‖v‖ ^ 2 := by
    intro U
    rw [arenaKick_mk U hv, arenaObs_mk_eq_inner, re_inner_toEuclideanLin_idem hB hBB,
      norm_toEuclideanLin_unitary]
  have hfree : ∀ s, 0 ≤ s → s ≤ t →
      ‖Matrix.toEuclideanLin B₀ (Matrix.toEuclideanLin (idxFreeU hA s).val v)‖
        ≤ Real.sqrt ε * ‖v‖ := by
    intro s hs0 hst
    have h1 := h s hs0 hst
    rw [obs, div_le_iff₀ (by positivity)] at h1
    have h2 : ‖Matrix.toEuclideanLin B₀ (Matrix.toEuclideanLin (idxFreeU hA s).val v)‖ ^ 2
        ≤ (Real.sqrt ε * ‖v‖) ^ 2 := by
      rw [mul_pow, Real.sq_sqrt hε]
      exact h1
    exact (sq_le_sq₀ (norm_nonneg _) (by positivity)).1 h2
  have hd := Matrix.norm_exp_smul_apply_sub_le ((-Complex.I) • idxCoupledH A₀ B₀ hf φ)
    ((-Complex.I) • A₀) (idxCoupledGen_skew hA hB hf φ) v ht
    (K := |hf.lift φ| * (Real.sqrt ε * ‖v‖)) (fun s hs0 hst => by
      have e : ((-Complex.I) • idxCoupledH A₀ B₀ hf φ - (-Complex.I) • A₀)
            * exp (s • ((-Complex.I) • A₀))
          = ((-Complex.I) * ((hf.lift φ : ℝ) : ℂ)) • (B₀ * (idxFreeU hA s).val) := by
        rw [idxFreeU_val, idxCoupledH, ← smul_sub, add_sub_cancel_left, smul_smul,
          Matrix.smul_mul]
      rw [e, map_smul, LinearMap.smul_apply, norm_smul, Matrix.toEuclideanLin_mul_apply',
        norm_mul, norm_neg, Complex.norm_I, one_mul, Complex.norm_real, Real.norm_eq_abs]
      exact mul_le_mul_of_nonneg_left (hfree s hs0 hst) (abs_nonneg _))
  rw [← idxCarrierU_val hA hB hf φ t, ← idxFreeU_val hA t] at hd
  rw [obs, div_le_iff₀ (by positivity)]
  set w := Matrix.toEuclideanLin (idxCarrierU hA hB hf φ t).val v with hw
  set w₀ := Matrix.toEuclideanLin (idxFreeU hA t).val v with hw₀
  have hb : ‖Matrix.toEuclideanLin B₀ w‖
      ≤ (1 + |hf.lift φ| * t) * (Real.sqrt ε * ‖v‖) := by
    calc ‖Matrix.toEuclideanLin B₀ w‖
        = ‖Matrix.toEuclideanLin B₀ w₀ + Matrix.toEuclideanLin B₀ (w - w₀)‖ := by
          rw [← map_add, add_sub_cancel]
      _ ≤ ‖Matrix.toEuclideanLin B₀ w₀‖ + ‖Matrix.toEuclideanLin B₀ (w - w₀)‖ :=
          norm_add_le _ _
      _ ≤ Real.sqrt ε * ‖v‖ + ‖w - w₀‖ :=
          add_le_add (hfree t ht le_rfl) (norm_toEuclideanLin_idem_le hB hBB _)
      _ ≤ Real.sqrt ε * ‖v‖ + |hf.lift φ| * (Real.sqrt ε * ‖v‖) * t := by linarith
      _ = (1 + |hf.lift φ| * t) * (Real.sqrt ε * ‖v‖) := by ring
  calc ‖Matrix.toEuclideanLin B₀ w‖ ^ 2
      ≤ ((1 + |hf.lift φ| * t) * (Real.sqrt ε * ‖v‖)) ^ 2 :=
        pow_le_pow_left₀ (norm_nonneg _) hb 2
    _ = (1 + |hf.lift φ| * t) ^ 2 * ε * ‖v‖ ^ 2 := by
        rw [mul_pow, mul_pow, Real.sq_sqrt hε]
        ring

end Idem

/-! ### The run while the window is shut, on any fibre of the detector -/

section Shut

variable {ι κ : Type*} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]
  {Ha P : Matrix ι ι ℂ} {HR Q : Matrix κ κ ℂ} {f b h : ℝ → ℝ} {N : ℕ}

variable (e : ι × κ ≃ Fin (N + 1))

/-- ★ **Where the window is shut, the energy of the released arena on a fibre of the
detector is a coupled energy**: the detector's term `η (−2⟨1 ⊗ Q⟩)` goes into the carriers'
energy as `1 ⊗ η Q`, and the released term is absent. -/
theorem releasedEnergy_eq_coupledEnergy_of_shut (hf : Function.Periodic f 1)
    (hb : Function.Periodic b 1) (c : ℝ) (C : Matrix κ κ ℂ) (η : ℝ) {p : KSigma (N + 1)}
    (hp : torusWindow hb p.2 = 0) :
    ((coupledEnergy (Matrix.reindex e e (Ha ⊗ₖ (1 : Matrix κ κ ℂ)))
          (Matrix.reindex e e (P ⊗ₖ (1 : Matrix κ κ ℂ))) hf
        + c • controlObs (Matrix.reindex e e ((1 : Matrix ι ι ℂ) ⊗ₖ C)) hb)
      + η • sectorEnergy (schrodingerHamiltonian
        (Matrix.reindex e e ((1 : Matrix ι ι ℂ) ⊗ₖ Q)))) p
      = coupledEnergy (Matrix.reindex e e (Ha ⊗ₖ (1 : Matrix κ κ ℂ)
          + (1 : Matrix ι ι ℂ) ⊗ₖ (((η : ℝ) : ℂ) • Q)))
        (Matrix.reindex e e (P ⊗ₖ (1 : Matrix κ κ ℂ))) hf p := by
  obtain ⟨q, hq⟩ := (idxArenaEquiv e).surjective p.1
  simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, coupledEnergy, controlObs,
    sectorEnergy_apply, hp, zero_mul, mul_zero, add_zero]
  rw [← hq]
  simp only [schrodingerHamiltonian_reindex]
  rw [arenaObs_add, Matrix.kronecker_smul, Complex.coe_smul, arenaObs_smul_real]
  ring

/-- ★★★ **While the window is shut the detector reads the return carrier where it was
prepared, on every fibre.** The arena of `hamiltonianFlow_released_detector`, from a product
ray, on any fibre `φ` of the event's pointer and any fibre `χ₂` of the detector. If the window
`b` vanishes on `(lo, hi)` and the event pointer's angle `a₀ + Δ(u)` stays in `(lo, hi)` up to
the flow time `T`, then for `t ≤ T` the detector's displacement is
`h'(χ₂) · t · (−2⟨Q⟩)`, with `⟨Q⟩` taken at the prepared ray of the return carrier. No
closed form of the run off the fibre `χ₂ = 0` is used after the window opens: before it
opens the released term is absent, and the detector's own term commutes with `Q`. -/
theorem stepShift_released_of_shut (hHa : Ha.IsHermitian) (hP : P.IsHermitian)
    (hQ : Q.IsHermitian) (hf : Function.Periodic f 1) (hb : Function.Periodic b 1)
    (hh : Function.Periodic h 1) (hc : ContDiff ℝ ∞ f) (hcb : ContDiff ℝ ∞ b)
    (hch : ContDiff ℝ ∞ h) (c : ℝ) (C : Matrix κ κ ℂ) (pa : GenArena ι) (r : GenArena κ)
    (a₀ : ℝ) (φ : AddCircle (1 : ℝ)) (χ : KTorus) {lo hi T : ℝ} (hT : 0 ≤ T)
    (hb0 : ∀ y, lo < y → y < hi → b y = 0)
    (hin : ∀ u, 0 ≤ u → u ≤ T → lo < a₀ + idxPointerShift hHa hP hf φ pa u
      ∧ a₀ + idxPointerShift hHa hP hf φ pa u < hi)
    {t : ℝ} (ht0 : 0 ≤ t) (htT : t ≤ T) :
    stepShift
        (contMDiff_add_const_smul
          (contMDiff_coupledEnergy (Matrix.reindex e e (Ha ⊗ₖ (1 : Matrix κ κ ℂ)))
            (Matrix.reindex e e (P ⊗ₖ (1 : Matrix κ κ ℂ))) hf hc)
          (contMDiff_controlObs (Matrix.reindex e e ((1 : Matrix ι ι ℂ) ⊗ₖ C)) hb hcb) c)
        (contMDiff_sectorEnergy (contMDiff_schrodingerHamiltonian (m := ∞)
          (Matrix.reindex e e ((1 : Matrix ι ι ℂ) ⊗ₖ Q)))) hh hch
        ((idxArenaEquiv e (prodRay pa r), ((a₀ : AddCircle (1 : ℝ)), φ)), χ) t
      = hh.deriv_periodic.lift χ.2 * (t * (-2 * arenaObs Q r)) := by
  have hηQ := isHermitian_real_smul hQ (hh.lift χ.2)
  have hW : IsOpen {p : KSigma (N + 1) | p.2.1 ∈ ((↑) : ℝ → AddCircle (1 : ℝ)) '' Ioo lo hi} :=
    (QuotientAddGroup.isOpenMap_coe _ isOpen_Ioo).preimage
      (continuous_fst.comp continuous_snd)
  have hWb : ∀ p ∈ {p : KSigma (N + 1) | p.2.1 ∈ ((↑) : ℝ → AddCircle (1 : ℝ)) '' Ioo lo hi},
      torusWindow hb p.2 = 0 := by
    rintro p ⟨y, hy, hyp⟩
    show hb.lift p.2.1 = 0
    rw [← hyp, Function.Periodic.lift_coe]
    exact hb0 y hy.1 hy.2
  have hE₀ : ∀ u, (arenaForm_isSymplectic N).hamiltonianFlow
      (contMDiff_coupledEnergy (Matrix.reindex e e (Ha ⊗ₖ (1 : Matrix κ κ ℂ)
          + (1 : Matrix ι ι ℂ) ⊗ₖ (((hh.lift χ.2 : ℝ) : ℂ) • Q)))
        (Matrix.reindex e e (P ⊗ₖ (1 : Matrix κ κ ℂ))) hf hc) u
      (idxArenaEquiv e (prodRay pa r), ((a₀ : AddCircle (1 : ℝ)), φ))
      = (idxArenaEquiv e (prodRay (arenaKick (idxCarrierU hHa hP hf φ u) pa)
          (arenaKick (idxFreeU hηQ u) r)),
        (((a₀ + idxPointerShift hHa hP hf φ pa u : ℝ) : AddCircle (1 : ℝ)), φ)) := by
    intro u
    rw [hamiltonianFlow_coupledEnergy_reindex e (kronecker_add_isHermitian hHa hηQ)
      (kronecker_isHermitian hP (Matrix.isHermitian_one : (1 : Matrix κ κ ℂ).IsHermitian))
      hf hc u (prodRay pa r) ((a₀ : AddCircle (1 : ℝ)), φ),
      arenaKick_idxCarrierU_kronecker_add_prodRay hHa hP hηQ hf φ u pa r,
      idxPointerShift_kronecker_add hHa hP hηQ hf φ pa r u]
    rfl
  have hcomm : ∀ u : ℝ, Q * (idxFreeU hηQ u).val = (idxFreeU hηQ u).val * Q := fun u => by
    rw [idxFreeU_val]
    exact ((((Commute.refl Q).smul_right ((hh.lift χ.2 : ℝ) : ℂ)).smul_right
      (-Complex.I)).smul_right u).exp_right.eq
  have hHrel := contMDiff_add_const_smul
    (contMDiff_coupledEnergy (Matrix.reindex e e (Ha ⊗ₖ (1 : Matrix κ κ ℂ)))
      (Matrix.reindex e e (P ⊗ₖ (1 : Matrix κ κ ℂ))) hf hc)
    (contMDiff_controlObs (Matrix.reindex e e ((1 : Matrix ι ι ℂ) ⊗ₖ C)) hb hcb) c
  have hGq : ContMDiff 𝓘(ℝ, ArenaModel N) 𝓘(ℝ, ℝ) ∞ (sectorEnergy (schrodingerHamiltonian
      (Matrix.reindex e e ((1 : Matrix ι ι ℂ) ⊗ₖ Q)))) :=
    contMDiff_sectorEnergy (contMDiff_schrodingerHamiltonian (m := ∞) _)
  unfold stepShift
  have hint : (∫ u in (0 : ℝ)..t, sectorEnergy (schrodingerHamiltonian
        (Matrix.reindex e e ((1 : Matrix ι ι ℂ) ⊗ₖ Q)))
      ((stepForm_isSymplectic (arenaForm_isSymplectic N)).hamiltonianFlow
        (contMDiff_stepEnergy
          (contMDiff_add_const_smul
            (contMDiff_coupledEnergy (Matrix.reindex e e (Ha ⊗ₖ (1 : Matrix κ κ ℂ)))
              (Matrix.reindex e e (P ⊗ₖ (1 : Matrix κ κ ℂ))) hf hc)
            (contMDiff_controlObs (Matrix.reindex e e ((1 : Matrix ι ι ℂ) ⊗ₖ C)) hb hcb) c)
          (contMDiff_sectorEnergy (contMDiff_schrodingerHamiltonian (m := ∞)
            (Matrix.reindex e e ((1 : Matrix ι ι ℂ) ⊗ₖ Q)))) hh hch) u
        ((idxArenaEquiv e (prodRay pa r), ((a₀ : AddCircle (1 : ℝ)), φ)), χ)).1)
      = ∫ _u in (0 : ℝ)..t, -2 * arenaObs Q r :=
    intervalIntegral.integral_congr fun u hu => by
      rw [Set.uIcc_of_le ht0] at hu
      show schrodingerHamiltonian (Matrix.reindex e e ((1 : Matrix ι ι ℂ) ⊗ₖ Q)) _ = _
      rw [hamiltonianFlow_stepEnergy (arenaForm_isSymplectic N) hHrel hGq hh hch u _ χ]
      show schrodingerHamiltonian (Matrix.reindex e e ((1 : Matrix ι ι ℂ) ⊗ₖ Q))
        ((arenaForm_isSymplectic N).hamiltonianFlow
          (contMDiff_add_const_smul hHrel hGq (hh.lift χ.2)) u _).1 = _
      rw [DifferentialForm.IsSymplectic.hamiltonianFlow_eq_of_eqOn_isOpen
        (arenaForm_isSymplectic N) (contMDiff_add_const_smul hHrel hGq (hh.lift χ.2))
        (contMDiff_coupledEnergy (Matrix.reindex e e (Ha ⊗ₖ (1 : Matrix κ κ ℂ)
            + (1 : Matrix ι ι ℂ) ⊗ₖ (((hh.lift χ.2 : ℝ) : ℂ) • Q)))
          (Matrix.reindex e e (P ⊗ₖ (1 : Matrix κ κ ℂ))) hf hc) hW
        (fun p hp => releasedEnergy_eq_coupledEnergy_of_shut e hf hb c C (hh.lift χ.2)
          (hWb p hp)) hT
        (fun v hv0 hvT => by
          rw [hE₀ v]
          exact ⟨_, hin v hv0 hvT, rfl⟩) hu.1 (hu.2.trans htT), hE₀ u]
      show schrodingerHamiltonian (Matrix.reindex e e ((1 : Matrix ι ι ℂ) ⊗ₖ Q))
        (idxArenaEquiv e (prodRay (arenaKick (idxCarrierU hHa hP hf φ u) pa)
          (arenaKick (idxFreeU hηQ u) r))) = _
      rw [schrodingerHamiltonian_reindex, arenaObs_one_kronecker,
        arenaObs_kick_of_commute (hcomm u)]
  rw [hint, intervalIntegral.integral_const, sub_zero, smul_eq_mul]

end Shut

/-! ### The count `0` from a small displacement, whatever its sign -/

section Count

variable {N : ℕ} {h : ℝ → ℝ} {H G : KSigma (N + 1) → ℝ}
  (hH : ContMDiff 𝓘(ℝ, ArenaModel N) 𝓘(ℝ, ℝ) ∞ H)
  (hG : ContMDiff 𝓘(ℝ, ArenaModel N) 𝓘(ℝ, ℝ) ∞ G) (hh : Function.Periodic h 1)
  (hch : ContDiff ℝ ∞ h)

set_option synthInstance.maxSize 1024 in
/-- ★★ **The count `0` of the added pointer from a displacement below a sixth of a turn, on
any fibre.** The pointer starts in its ready arc. If its displacement stays below `1/6` in
absolute value up to `t`, forward or backward, it has not displayed, and the start is in the
compatible region of "it has counted `0` at `t`". Nothing is asked of the sign of its rate. -/
theorem step_record_zero_of_abs_shift (p₀ : CPN (N + 1)) (x : KSigma (N + 1) × KTorus)
    (hq : x.2 ∈ readyArc 2) {t : ℝ}
    (hs : ∀ u, 0 ≤ u → u ≤ t → |stepShift hH hG hh hch x u| < 1 / 6) :
    x ∈ compatibleSet (stepArenaReadout hH hG hh hch p₀).semantics
      [TickReadout.startFact true t 0] := by
  refine (stepArenaReadout hH hG hh hch p₀).mem_compatibleSet_startFacts
    [(true, t, 0)] _ fun r' hr' => ?_
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hr'
  rcases hr' with rfl
  refine ⟨hasTicks_zero _ _ _ _, ?_⟩
  rintro ⟨a, b, hab, -⟩
  obtain ⟨ha0, hab', hbt, -, hbd⟩ := hab 0 zero_lt_one
  have hd : stepPointer true ((stepForm_isSymplectic (arenaForm_isSymplectic N)).hamiltonianFlow
      (contMDiff_stepEnergy hH hG hh hch) (b 0) x) ∈ displayArc := hbd
  rw [stepPointer_flow hH hG hh hch x (b 0)] at hd
  exact pshift_notMem_displayArc hq (hs (b 0) (ha0.trans hab'.le) hbt) hd

end Count

/-! ### The instance: the detector has not counted before the event, on any fibre -/

section Instance

variable {N : ℕ}

/-- A region projector is idempotent. -/
theorem regionProj_mul_self {M : ℕ} (A : Finset (ZMod (M + 1))) :
    regionProj A * regionProj A = regionProj A := by
  unfold regionProj
  rw [Matrix.diagonal_mul_diagonal]
  congr 1
  funext p
  split_ifs <;> simp

/-- The profile `g · trainF` is at most `|g|/6` on every fibre. -/
theorem abs_scaledTrainF_lift_le (g : ℝ) (φ : AddCircle (1 : ℝ)) :
    |(scaledTrainF_periodic g).lift φ| ≤ |g| / 6 := by
  obtain ⟨x, rfl⟩ := QuotientAddGroup.mk_surjective φ
  show |(scaledTrainF_periodic g).lift ((x : ℝ) : AddCircle (1 : ℝ))| ≤ |g| / 6
  have h := abs_trainF_lift_le ((x : ℝ) : AddCircle (1 : ℝ))
  rw [Function.Periodic.lift_coe] at h ⊢
  rw [show scaledTrainF g x = g * trainF x from rfl, abs_mul]
  have := mul_le_mul_of_nonneg_left h (abs_nonneg g)
  linarith

/-- The numbers of the instance: with `S = a + b`, `Y = a/S`, a time `s₁ ≤ 2000 a`, a profile
value `|F| ≤ 1/(90000 S)` and a rate `|D| ≤ 1/(15000 S)`: twice the rate times the accumulated
occupancy `(1 + |F| s₁)²/(200κ)` is below the gate's shut width `a/(375 κ S)`. -/
theorem notBefore_numbers {a b κ s₁ F D : ℝ} (ha : 0 < a) (hb : 0 < b) (hκ : 2 ≤ κ)
    (hs0 : 0 ≤ s₁) (hs : s₁ ≤ 2000 * a) (hF : |F| ≤ 1 / (90000 * (a + b)))
    (hD : |D| ≤ 1 / (15000 * (a + b))) :
    2 * |D| * ((1 + |F| * s₁) ^ 2 / (200 * κ) * s₁) < a / (375 * κ * (a + b)) := by
  have hS : 0 < a + b := by linarith
  have hκ0 : 0 < κ := by linarith
  have hY0 : 0 < a / (a + b) := div_pos ha hS
  have hY1 : a / (a + b) ≤ 1 := (div_le_one hS).2 (by linarith)
  have h1 : |F| * s₁ ≤ 1 / 45 := by
    have e : 1 / (90000 * (a + b)) * (2000 * a) = 1 / 45 * (a / (a + b)) := by
      field_simp
      ring
    have := mul_le_mul hF hs hs0 (by positivity)
    nlinarith
  have h2 : |D| * s₁ ≤ 2 / 15 * (a / (a + b)) := by
    have e : 1 / (15000 * (a + b)) * (2000 * a) = 2 / 15 * (a / (a + b)) := by
      field_simp
      ring
    have := mul_le_mul hD hs hs0 (by positivity)
    linarith
  have h3 : (1 + |F| * s₁) ^ 2 ≤ 21 / 20 := by
    have h0 : 0 ≤ |F| * s₁ := mul_nonneg (abs_nonneg F) hs0
    nlinarith
  have h30 : 0 ≤ (1 + |F| * s₁) ^ 2 := sq_nonneg _
  have hDs0 : 0 ≤ |D| * s₁ := mul_nonneg (abs_nonneg D) hs0
  have e1 : 2 * |D| * ((1 + |F| * s₁) ^ 2 / (200 * κ) * s₁)
      = (|D| * s₁) * (1 + |F| * s₁) ^ 2 / (100 * κ) := by
    field_simp
    ring
  have e2 : a / (375 * κ * (a + b)) = a / (a + b) * (4 / 15) / (100 * κ) := by
    field_simp
    ring
  rw [e1, e2, div_lt_div_iff_of_pos_right (by positivity)]
  have h4 := mul_le_mul h2 h3 h30 (by positivity)
  nlinarith

set_option synthInstance.maxSize 1024 in
/-- ★★★ **Not before the event, on every fibre.** The arena and readout of UD-285 and UD-287:
the event carrier's packet advanced by `θ`, the event pointer on the far half of its ring, the
return carrier released by its record, the detector on the far half of the return carrier's
ring. For `k ≥ 2`, `m ≥ 800 k³`, `n ≥ 100 k³` and `0 ≤ θ ≤ 1250 m² (π/2 − 1/k)`: from the
prepared carriers, the event pointer at `1/6` on **any** fibre `φ`, and the detector's pointer
**anywhere in its ready arc on any fibre**, "the detector has counted `0` at
`1250 m² (π/2 − 1/k) − θ`" is a recorded fact of the run. That flow time is the last before
the event carrier reaches the far half. -/
theorem released_notBefore {J K m n k : ℕ} (hk : 2 ≤ k) (hm : 0 < m) (hn : 0 < n)
    (hmk : 800 * k ^ 3 ≤ m) (hnk : 100 * k ^ 3 ≤ n) (hJ : 640000 * m ^ 3 ≤ J + 1)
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
          (1250 * (m : ℝ) ^ 2 * (Real.pi / 2 - 1 / (k : ℝ)) - θ) 0] := by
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
  -- the detector's displacement
  have hQr : arenaObs (regionProj (farHalf (K + 1)))
      (chainRay (finePacket (L := K + 1) n 0) (finePacket_ne_zero hn hK))
      ≤ 1 / (100 * (k : ℝ)) := by
    have h := arenaObs_farHalf_finePacket_le hn hK (by omega : 1 ≤ k) hnk (τ := 0) le_rfl
      (by
        have : (1 : ℝ) / (k : ℝ) ≤ 1 / 2 := one_div_le_one_div_of_le (by norm_num) hkr
        have h3 := Real.pi_gt_three
        exact mul_nonneg (by positivity) (by linarith))
    rwa [idxFreeU_zero, arenaKick_one] at h
  unfold releasedDetectorReadout
  refine step_record_zero_of_abs_shift _ _ _ _ p₀ _ hχ fun u hu0 hus => ?_
  rw [stepShift_released_of_shut e hHa hP hQ
    (scaledTrainF_periodic (1 / (15000 * ((m : ℝ) ^ 2 + (n : ℝ) ^ 2))))
    (gateWindow_periodic (1 / 6)
      ((m : ℝ) ^ 2 / (375 * (k : ℝ) * ((m : ℝ) ^ 2 + (n : ℝ) ^ 2)))
      ((m : ℝ) ^ 2 / (7 * (k : ℝ) * ((m : ℝ) ^ 2 + (n : ℝ) ^ 2))) (4 / 5))
    (scaledTrainF_periodic ((k : ℝ) / (27500 * ((m : ℝ) ^ 2 + (n : ℝ) ^ 2))))
    (contDiff_scaledTrainF (1 / (15000 * ((m : ℝ) ^ 2 + (n : ℝ) ^ 2))))
    (contDiff_gateWindow (1 / 6)
      ((m : ℝ) ^ 2 / (375 * (k : ℝ) * ((m : ℝ) ^ 2 + (n : ℝ) ^ 2)))
      ((m : ℝ) ^ 2 / (7 * (k : ℝ) * ((m : ℝ) ^ 2 + (n : ℝ) ^ 2))) (4 / 5))
    (contDiff_scaledTrainF ((k : ℝ) / (27500 * ((m : ℝ) ^ 2 + (n : ℝ) ^ 2))))
    1 _ _ _ (1 / 6) φ χ hs0 hshut
    (fun v hv0 hvs => by
      have := abs_lt.1 (hshift v hv0 hvs)
      exact ⟨by linarith [this.1], by linarith [this.2]⟩) hu0 hus]
  have hD := abs_scaledTrainF_deriv_lift_le ((k : ℝ) / (27500 * ((m : ℝ) ^ 2 + (n : ℝ) ^ 2))) χ.2
  rw [abs_of_pos (show (0 : ℝ) < (k : ℝ) / (27500 * ((m : ℝ) ^ 2 + (n : ℝ) ^ 2))
    by positivity)] at hD
  have hQ0 := arenaObs_regionProj_nonneg (farHalf (K + 1))
    (chainRay (finePacket (L := K + 1) n 0) (finePacket_ne_zero hn hK))
  rw [abs_mul, abs_mul, abs_of_nonneg hu0, abs_mul, abs_neg, abs_two, abs_of_nonneg hQ0]
  have h1 : u * (2 * arenaObs (regionProj (farHalf (K + 1)))
      (chainRay (finePacket (L := K + 1) n 0) (finePacket_ne_zero hn hK)))
      ≤ 2000 * (m : ℝ) ^ 2 * (2 * (1 / (100 * (k : ℝ)))) :=
    mul_le_mul (hus.trans hs1) (by linarith) (by positivity) (by positivity)
  have h2 := mul_le_mul hD h1 (by positivity) (by positivity)
  refine lt_of_le_of_lt h2 ?_
  have e : (k : ℝ) / (27500 * ((m : ℝ) ^ 2 + (n : ℝ) ^ 2))
      * (2000 * (m : ℝ) ^ 2 * (2 * (1 / (100 * (k : ℝ)))))
      = 4 / 2750 * ((m : ℝ) ^ 2 / ((m : ℝ) ^ 2 + (n : ℝ) ^ 2)) := by
    field_simp
    ring
  rw [e]
  have hY : (m : ℝ) ^ 2 / ((m : ℝ) ^ 2 + (n : ℝ) ^ 2) ≤ 1 := (div_le_one hS).2 (by linarith)
  linarith

end Instance

end CSD.RecordLayer

end
