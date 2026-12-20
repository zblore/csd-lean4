/-
Copyright (c) 2026 Zayn Blore. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zayn Blore
-/
module

public import CsdLean4.RecordLayer.UnifiedHexaRun
public import CsdLean4.RecordLayer.UnifiedFibreRun
public import CsdLean4.RecordLayer.UnifiedFibreDrift

/-!
# The six-pointer run on any fibre, and the drift of its pointers

**Category:** 7-SigmaLayer (the record layer). BACKLOG #447 (RS2, tasks 1 to 3; work package 4;
node N1 and item F7 of `specs/operational-spacetime-architecture.md`). No new assumption beyond
UA-18.

`hexaRun_eq` describes the six-pointer flow on the fibre where the six profiles vanish, a null
set. Off it each pointer's second angle is still conserved, so the carrier moves by the free
flow of another constant matrix, the uncoupled one plus the six observables with the six
conserved profile values: that is the action of the six pointers back on the carriers.

* `fibreH6` — the carrier's matrix on a fibre;
* ★★★ `hexaRun_fibre` — **the six-pointer run of a carrier, on any fibre: the carrier moves by
  the free propagator of `fibreH6`, and pointer `i` is at `pshift (freeShift G_i z_i p t)` of
  its start along that orbit**;
* ★★ `norm_fibreH6_sub_le` — **the back-reaction in the operator norm**: `fibreH6` is within
  `Σ_i |c_i| ‖G_i‖` of the uncoupled matrix, `c_i` the six conserved profile values;
* ★★ `abs_freeShift_fibreH6_sub_le` — **a pointer's displacement on a fibre against the one on
  the fibre where the profiles vanish**: up to `T` they differ by at most
  `(4 |z'| ‖G‖ T · Σ_i |c_i| ‖G_i‖ + 2 |z' − z| ‖G‖) t`.

## Exact scope

* **Exact, then a bound in the operator norm.** `hexaRun_fibre` is an identity on every fibre.
  The drift bound has the factor `T`: over a run of length `T` the displacement's error is of
  order `|z| ‖G‖ T² Σ_i |c_i| ‖G_i‖`. It is a worst case. It does not use that a small term
  `c G X` beside a clock's energy changes the clock's rate by a small relative amount.
* **No count and no region here.** The counts of the triangle off the fibre need the six
  histories with their slack; they are in the modules that follow.

References: `specs/BACKLOG.md` #447, #446, ~~#428~~; `specs/operational-spacetime-architecture.md`
(N1, F7); `specs/unified-record-spacetime-plan.md` (UA-18, UD-197, UD-198);
`RecordLayer/UnifiedFibreRun.lean` (`pentaRun_fibre`, `fibreH`);
`RecordLayer/UnifiedFibreDrift.lean` (`freeShift_drift`, `freeShift_zero`);
`RecordLayer/UnifiedHexaRun.lean` (`hexaRun_eq`); `LF4/HexaCoupledFlow.lean`
(`sixCoupledFlow_apply`); `specs/future-work.md`.
-/

@[expose] public section

noncomputable section

open CSD.CV CSD.LF4 Projectivization Matrix.UnitaryGroup MeasureTheory NormedSpace Set
open scoped Manifold ContDiff Matrix Matrix.Norms.L2Operator LinearAlgebra.Projectivization
open scoped Topology Kronecker RealInnerProductSpace

namespace CSD.RecordLayer

section HexaFibre

variable {ν : Type*} [Fintype ν] [DecidableEq ν] {N : ℕ} (e : ν ≃ Fin (N + 1))
  {H G₁ G₂ G₃ G₄ G₅ G₆ : Matrix ν ν ℂ} {f g k l r w : ℝ → ℝ}

/-- **The carrier's matrix on a fibre of the six-pointer arena**: the uncoupled matrix plus the
six observables with the six conserved profile values. -/
def fibreH6 (H G₁ G₂ G₃ G₄ G₅ G₆ : Matrix ν ν ℂ) (a b c d u v : ℝ) : Matrix ν ν ℂ :=
  fibreH (H + (v : ℂ) • G₆) G₁ G₂ G₃ G₄ G₅ a b c d u

omit [Fintype ν] [DecidableEq ν] in
theorem fibreH6_zero (H G₁ G₂ G₃ G₄ G₅ G₆ : Matrix ν ν ℂ) :
    fibreH6 H G₁ G₂ G₃ G₄ G₅ G₆ 0 0 0 0 0 0 = H := by
  simp [fibreH6, fibreH]

/-- ★★★ **The six-pointer run of a carrier, on any fibre.** The flow of the six-pointer arena
for a carrier with any index type and six Hermitian observables, from any ray and any pointer
angles: the carrier moves by the free propagator of the constant matrix `fibreH6` of the six
conserved profile values, and pointer `i` is at `pshift (freeShift G_i z_i p t)` of its start
along that orbit. -/
theorem hexaRun_fibre (hH : H.IsHermitian) (hG₁ : G₁.IsHermitian) (hG₂ : G₂.IsHermitian)
    (hG₃ : G₃.IsHermitian) (hG₄ : G₄.IsHermitian) (hG₅ : G₅.IsHermitian)
    (hG₆ : G₆.IsHermitian)
    (hf : Function.Periodic f 1) (hg : Function.Periodic g 1) (hk : Function.Periodic k 1)
    (hl : Function.Periodic l 1) (hr : Function.Periodic r 1) (hw : Function.Periodic w 1)
    (hc : ContDiff ℝ ∞ f) (hcg : ContDiff ℝ ∞ g) (hck : ContDiff ℝ ∞ k)
    (hcl : ContDiff ℝ ∞ l) (hcr : ContDiff ℝ ∞ r) (hcw : ContDiff ℝ ∞ w) (p : GenArena ν)
    (θ ψ χ ξ ζ η : KTorus)
    (hF : (fibreH6 H G₁ G₂ G₃ G₄ G₅ G₆ (hf.lift θ.2) (hg.lift ψ.2) (hk.lift χ.2) (hl.lift ξ.2)
      (hr.lift ζ.2) (hw.lift η.2)).IsHermitian) (t : ℝ) :
    sixCoupledFlow (Matrix.reindex e e H) (Matrix.reindex e e G₁) (Matrix.reindex e e G₂)
        (Matrix.reindex e e G₃) (Matrix.reindex e e G₄) (Matrix.reindex e e G₅)
        (Matrix.reindex e e G₆) hf hg hk hl hr hw hc hcg hck hcl hcr hcw t
        ((((((idxArenaEquiv e p, θ), ψ), χ), ξ), ζ), η)
      = ((((((idxArenaEquiv e (arenaKick (idxFreeU hF t) p),
                  pshift (freeShift hF G₁ (hf.deriv_periodic.lift θ.2) p t) θ),
                pshift (freeShift hF G₂ (hg.deriv_periodic.lift ψ.2) p t) ψ),
               pshift (freeShift hF G₃ (hk.deriv_periodic.lift χ.2) p t) χ),
              pshift (freeShift hF G₄ (hl.deriv_periodic.lift ξ.2) p t) ξ),
            pshift (freeShift hF G₅ (hr.deriv_periodic.lift ζ.2) p t) ζ),
         pshift (freeShift hF G₆ (hw.deriv_periodic.lift η.2) p t) η) := by
  have hH' : (H + ((hw.lift η.2 : ℝ) : ℂ) • G₆).IsHermitian :=
    hH.add (hG₆.smul (isSelfAdjoint_iff.2 (by rw [Complex.star_def, Complex.conj_ofReal])))
  have eA : Matrix.reindex e e H + ((hw.lift η.2 : ℝ) : ℂ) • Matrix.reindex e e G₆
      = Matrix.reindex e e (H + ((hw.lift η.2 : ℝ) : ℂ) • G₆) := by
    simp [Matrix.submatrix_add, Matrix.submatrix_smul]
  have h5 := fun u => pentaRun_fibre e hH' hG₁ hG₂ hG₃ hG₄ hG₅ hf hg hk hl hr hc hcg hck hcl
    hcr p θ ψ χ ξ ζ hF u
  rw [sixCoupledFlow_apply, eA]
  refine Prod.ext (h5 t) ?_
  simp only [pentaRayEnergy, quadRayEnergy, triRayEnergy, echoRayEnergy, h5,
    schrodingerHamiltonian_reindex]
  rw [freeShift, intervalIntegral.integral_const_mul]
  refine Prod.ext ?_ rfl
  show η.1 + _ = η.1 + _
  congr 2
  rw [mul_left_comm, mul_assoc]
  rfl

/-- ★★ **The back-reaction in the operator norm.** On a fibre the carrier's matrix is within
`Σ_i |c_i| ‖G_i‖` of the uncoupled one, `c_i` the six conserved profile values. -/
theorem norm_fibreH6_sub_le (H G₁ G₂ G₃ G₄ G₅ G₆ : Matrix ν ν ℂ) (a b c d u v : ℝ) :
    ‖fibreH6 H G₁ G₂ G₃ G₄ G₅ G₆ a b c d u v - H‖
      ≤ |a| * ‖G₁‖ + |b| * ‖G₂‖ + |c| * ‖G₃‖ + |d| * ‖G₄‖ + |u| * ‖G₅‖ + |v| * ‖G₆‖ := by
  have hs : ∀ (x : ℝ) (G : Matrix ν ν ℂ), ‖(x : ℂ) • G‖ = |x| * ‖G‖ := fun x G => by
    rw [norm_smul, Complex.norm_real, Real.norm_eq_abs]
  have e : fibreH6 H G₁ G₂ G₃ G₄ G₅ G₆ a b c d u v - H
      = (v : ℂ) • G₆ + (u : ℂ) • G₅ + (d : ℂ) • G₄ + (c : ℂ) • G₃ + (a : ℂ) • G₁
        + (b : ℂ) • G₂ := by
    simp only [fibreH6, fibreH]
    abel
  rw [e]
  have h1 := norm_add_le ((v : ℂ) • G₆ + (u : ℂ) • G₅ + (d : ℂ) • G₄ + (c : ℂ) • G₃
    + (a : ℂ) • G₁) ((b : ℂ) • G₂)
  have h2 := norm_add_le ((v : ℂ) • G₆ + (u : ℂ) • G₅ + (d : ℂ) • G₄ + (c : ℂ) • G₃)
    ((a : ℂ) • G₁)
  have h3 := norm_add_le ((v : ℂ) • G₆ + (u : ℂ) • G₅ + (d : ℂ) • G₄) ((c : ℂ) • G₃)
  have h4 := norm_add_le ((v : ℂ) • G₆ + (u : ℂ) • G₅) ((d : ℂ) • G₄)
  have h5 := norm_add_le ((v : ℂ) • G₆) ((u : ℂ) • G₅)
  rw [hs] at h1 h2 h3 h4 h5
  rw [hs] at h5
  linarith

/-- ★★ **A pointer's displacement on a fibre against the fibre where the profiles vanish.**
For a pointer with observable `G`, strength `z'` on the fibre and `z` on the fibre where the
profiles vanish: up to the flow time `T` the two displacements differ by at most
`(4 |z'| ‖G‖ T · Σ_i |c_i| ‖G_i‖ + 2 |z' − z| ‖G‖) t`. -/
theorem abs_freeShift_fibreH6_sub_le [Nonempty ν] (hH : H.IsHermitian) {a b c d u v : ℝ}
    (hF : (fibreH6 H G₁ G₂ G₃ G₄ G₅ G₆ a b c d u v).IsHermitian) (G : Matrix ν ν ℂ)
    (z z' : ℝ) (p : GenArena ν) {T t : ℝ} (ht0 : 0 ≤ t) (ht : t ≤ T) :
    |freeShift hF G z' p t - freeShift hH G z p t|
      ≤ (4 * |z'| * ‖G‖ * T
            * (|a| * ‖G₁‖ + |b| * ‖G₂‖ + |c| * ‖G₃‖ + |d| * ‖G₄‖ + |u| * ‖G₅‖ + |v| * ‖G₆‖)
          + 2 * |z' - z| * ‖G‖) * t := by
  have h := freeShift_drift hH hF G z z' p le_rfl ht0 ht
  rw [freeShift_zero, freeShift_zero, sub_self, sub_zero, sub_zero] at h
  refine h.trans (mul_le_mul_of_nonneg_right ?_ ht0)
  have hT : 0 ≤ T := ht0.trans ht
  have hn := norm_fibreH6_sub_le H G₁ G₂ G₃ G₄ G₅ G₆ a b c d u v
  have hc : 0 ≤ 4 * |z'| * ‖G‖ * T :=
    mul_nonneg (mul_nonneg (mul_nonneg (by norm_num) (abs_nonneg _)) (norm_nonneg _)) hT
  linarith [mul_le_mul_of_nonneg_left hn hc]

end HexaFibre

end CSD.RecordLayer
