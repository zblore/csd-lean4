/-
Copyright (c) 2026 Zayn Blore. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zayn Blore
-/
module

public import CsdLean4.RecordLayer.DiracPointerClick

/-!
# RecordLayer/DiracPointerClickEnsemble: two ensembles the detector of `Σ_*` tells apart

**Category:** 7-SigmaLayer (dynamical measurement). The author's programme of 2026-12-13
("Physical origin of quantum measurement"), Task 1. It strengthens `diracPointer_clickLaw` of
`DiracPointerClick.lean`.

Write `a = (k, 0)` for a site other than the detector's and `b = (j, 0)` for the detector's site.
The two carriers `ψ± = (√7 e_a ± e_b) / √8` are the rays of `e_a ± s e_b` with `s² = 1/7`; each
occupies the detector's site with weight `1/8`.

## Main results

* ★ `arenaObs_pairRay_mixture` — for every matrix `A`, the equal mixture of `ψ+` and `ψ-` has the
  same expectation of `A` as the mixture `7/8` of `e_a` and `1/8` of `e_b`. (The programme's
  `two_ensemble_test`.)
* ★★ `diracClickProb_mixture_gap` — a detector with the cut-off at occupancy `1/8` gives the
  first mixture click rate `0` and the second click rate `q_b / 8`, `q_b` the click probability
  of the carrier on the site. (The programme's `ensemble_gap`.)
* ★ `exists_div_sixteen_le_abs_diracClickProb_sub_arenaObs` — with the same cut-off, for every
  matrix `E` there is a carrier where the click probability and the expectation of `E` differ by
  at least `q_b / 16`. (The programme's `strengthened_click_bound`.)
* ★★★ `diracPointer_clickLaw_ensemble` — the package for the profile `trainF`: a coupling and a
  readout time at which `q_b > 0`, the bound `q_b / 16` holds, and the two mixtures agree on every
  matrix and differ in click rate by `q_b / 8`.

## Exact scope

The detector is the one of `diracPointer_clickLaw`: the UA-5 drift coupling, profile `trainF`,
one coupling and one readout time chosen for each ring. The results say that this detector's
click rate is not a function of the density matrix of the ensemble. They say nothing about other
couplings or about laboratory detectors. `q_b / 16` is the largest constant the three-zeros lemma
`exists_mul_le_abs_sub_arenaObs` gives with a cut-off at occupancy `1/8`; it is not claimed to be
the largest possible discrepancy. The mixtures are finite convex combinations of the values at
rays; no measure on the arena is formed.

## References

`RecordLayer/DiracPointerClick.lean` (`diracPointer_clickLaw`,
`exists_mul_le_abs_sub_arenaObs`); `specs/unified-record-spacetime-plan.md` (gate A, UA-5);
`specs/POSITS.md` (Posit 1); `specs/future-work.md`.
-/

@[expose] public section

open CSD.CV CSD.LF4 Projectivization Matrix.UnitaryGroup MeasureTheory NormedSpace Set
open scoped Manifold ContDiff Matrix Matrix.Norms.L2Operator LinearAlgebra.Projectivization
open scoped Topology ENNReal

namespace CSD.RecordLayer

section Generic

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- ★ **Two ensembles with one density matrix.** With `s² = 1/7`, the equal mixture of the rays
of `e_a + s e_b` and `e_a - s e_b` has, for every matrix `A`, the expectation of the mixture
`7/8` of `e_a` and `1/8` of `e_b`. -/
theorem arenaObs_pairRay_mixture (A : Matrix ι ι ℂ) {a b : ι} (hab : a ≠ b)
    (hb : EuclideanSpace.single b (1 : ℂ) ≠ 0) {s : ℝ} (hs : s ^ 2 = 1 / 7) :
    (arenaObs A (pairRay hab s) + arenaObs A (pairRay hab (-s))) / 2
      = 7 / 8 * arenaObs A (pairRay hab 0)
        + 1 / 8 * arenaObs A (Projectivization.mk ℂ (EuclideanSpace.single b (1 : ℂ)) hb) := by
  rw [arenaObs_pairRay A hab s, arenaObs_pairRay A hab (-s), arenaObs_pairRay A hab 0,
    arenaObs_mk_eq_inner, PiLp.norm_single, norm_one, one_pow, div_one, neg_sq, hs]
  ring

end Generic

section Arena

variable {M : ℕ} {f : ℝ → ℝ} (J μ g : ℝ) (j : ZMod (M + 1)) (hf : Function.Periodic f 1)

/-- ★★ **The detector tells the two ensembles apart.** Suppose every carrier whose occupancy of
the detector's site is at most `1/8` has click probability `0`. With `s² = 1/7`, the equal
mixture of the rays of `e_a ± s e_b` clicks at rate `0`, and the mixture `7/8` of `e_a` and `1/8`
of the carrier on the site clicks at an eighth of that carrier's click probability. -/
theorem diracClickProb_mixture_gap (hc : ContDiff ℝ ∞ f) {T : ℝ} {k : ZMod (M + 1)}
    (hkj : ((k, 0) : ZMod (M + 1) × Fin 2) ≠ (j, 0))
    (hzero : ∀ p : GenArena (ZMod (M + 1) × Fin 2),
      arenaObs (siteProj j) p ≤ 1 / 8 → diracClickProb J μ g j hf hc T p = 0)
    {s : ℝ} (hs : s ^ 2 = 1 / 7) :
    ((diracClickProb J μ g j hf hc T (pairRay hkj s)).toReal
        + (diracClickProb J μ g j hf hc T (pairRay hkj (-s))).toReal) / 2 = 0
      ∧ 7 / 8 * (diracClickProb J μ g j hf hc T (pairRay hkj 0)).toReal
          + 1 / 8 * (diracClickProb J μ g j hf hc T (siteRay j)).toReal
        = (diracClickProb J μ g j hf hc T (siteRay j)).toReal / 8 := by
  have z : ∀ t : ℝ, t ^ 2 ≤ 1 / 7
      → (diracClickProb J μ g j hf hc T (pairRay hkj t)).toReal = 0 := by
    intro t ht
    have hocc : arenaObs (siteProj j) (pairRay hkj t) ≤ 1 / 8 := by
      rw [arenaObs_siteProj_pairRay, div_le_iff₀ (by positivity)]
      linarith
    rw [hzero _ hocc, ENNReal.toReal_zero]
  rw [z s hs.le, z (-s) (by rw [neg_sq]; exact hs.le), z 0 (by norm_num)]
  constructor <;> ring

/-- ★ **The bound `q_b / 16`.** With the cut-off at occupancy `1/8`, for every matrix `E` there
is a carrier at which the click probability and the expectation of `E` differ by at least a
sixteenth of the click probability of the carrier on the site. -/
theorem exists_div_sixteen_le_abs_diracClickProb_sub_arenaObs (hc : ContDiff ℝ ∞ f) {T : ℝ}
    {k : ZMod (M + 1)} (hk : k ≠ j)
    (hzero : ∀ p : GenArena (ZMod (M + 1) × Fin 2),
      arenaObs (siteProj j) p ≤ 1 / 8 → diracClickProb J μ g j hf hc T p = 0)
    (E : Matrix (ZMod (M + 1) × Fin 2) (ZMod (M + 1) × Fin 2) ℂ) :
    ∃ p, (diracClickProb J μ g j hf hc T (siteRay j)).toReal / 16
      ≤ |(diracClickProb J μ g j hf hc T p).toReal - arenaObs E p| := by
  have h7 : Real.sqrt (1 / 7) ^ 2 = 1 / 7 := Real.sq_sqrt (by norm_num)
  obtain ⟨p, hp⟩ := exists_mul_le_abs_diracClickProb_sub_arenaObs J μ g j hf hc (T := T) hk
    (s := Real.sqrt (1 / 7)) (fun p hp => hzero p (hp.trans (by rw [h7]; norm_num))) E
  rw [h7, show (1 / 7 : ℝ) / (2 * (1 + 1 / 7)) = 1 / 16 by norm_num, mul_one_div] at hp
  exact ⟨p, hp⟩

end Arena

section Check

variable (M : ℕ) (J μ : ℝ)

/-- ★★★ **The detector of `Σ_*` does not respect preparation equivalence, the package.** For
every ring, every `J`, `μ` and every site there are a coupling and a readout time at which, for
the profile `trainF`:

* the carrier on the detector's site clicks with positive probability `q_b`;
* on a ring with a second site, for every matrix `E` there is a carrier at which the click
  probability and the expectation of `E` differ by at least `q_b / 16`;
* for a second site `k`, the equal mixture of the rays of `e_(k,0) ± √(1/7) e_(j,0)` and the
  mixture `7/8` of `e_(k,0)`, `1/8` of `e_(j,0)` have the same expectation of every matrix, and
  click at rates `0` and `q_b / 8`.

It uses the assumptions of `diracPointer_clickLaw` and no others. -/
theorem diracPointer_clickLaw_ensemble (j : ZMod (M + 1)) :
    ∃ g T : ℝ, 0 < T
      ∧ 0 < diracClickProb J μ g j trainF_periodic contDiff_trainF T (siteRay j)
      ∧ (∀ k, k ≠ j → ∀ E : Matrix (ZMod (M + 1) × Fin 2) (ZMod (M + 1) × Fin 2) ℂ,
          ∃ p, (diracClickProb J μ g j trainF_periodic contDiff_trainF T (siteRay j)).toReal / 16
            ≤ |(diracClickProb J μ g j trainF_periodic contDiff_trainF T p).toReal
                - arenaObs E p|)
      ∧ ∀ (k : ZMod (M + 1)) (hkj : ((k, 0) : ZMod (M + 1) × Fin 2) ≠ (j, 0)),
          (∀ A : Matrix (ZMod (M + 1) × Fin 2) (ZMod (M + 1) × Fin 2) ℂ,
            (arenaObs A (pairRay hkj (Real.sqrt (1 / 7)))
                + arenaObs A (pairRay hkj (-Real.sqrt (1 / 7)))) / 2
              = 7 / 8 * arenaObs A (pairRay hkj 0) + 1 / 8 * arenaObs A (siteRay j))
          ∧ ((diracClickProb J μ g j trainF_periodic contDiff_trainF T
                  (pairRay hkj (Real.sqrt (1 / 7)))).toReal
              + (diracClickProb J μ g j trainF_periodic contDiff_trainF T
                  (pairRay hkj (-Real.sqrt (1 / 7)))).toReal) / 2 = 0
          ∧ 7 / 8 * (diracClickProb J μ g j trainF_periodic contDiff_trainF T
                (pairRay hkj 0)).toReal
              + 1 / 8 * (diracClickProb J μ g j trainF_periodic contDiff_trainF T
                (siteRay j)).toReal
            = (diracClickProb J μ g j trainF_periodic contDiff_trainF T (siteRay j)).toReal
                / 8 := by
  have hn : 0 ≤ ‖diracHam (L := M + 1) J μ‖ := norm_nonneg _
  set h := ‖diracHam (L := M + 1) J μ‖ with hh
  have hT : (0 : ℝ) < 1 / (8 * (h + 1)) := by positivity
  have hJT : h * (1 / (8 * (h + 1))) ≤ 1 / 8 := by
    rw [mul_one_div, div_le_iff₀ (by positivity)]
    linarith
  have hzero : ∀ p : GenArena (ZMod (M + 1) × Fin 2), arenaObs (siteProj j) p ≤ 1 / 8
      → diracClickProb J μ (1 / (4 * (1 / (8 * (h + 1))))) j trainF_periodic contDiff_trainF
          (1 / (8 * (h + 1))) p = 0 := fun p hp =>
    diracClickProb_eq_zero_of_weight_le J μ _ j trainF_periodic contDiff_trainF hT.le
      (trainF_weight_cutoff M J μ hT hJT) hp
  have h7 : Real.sqrt (1 / 7) ^ 2 = 1 / 7 := Real.sq_sqrt (by norm_num)
  refine ⟨1 / (4 * (1 / (8 * (h + 1)))), 1 / (8 * (h + 1)), hT,
    lt_of_lt_of_le (ENNReal.mul_pos (ENNReal.ofReal_pos.mpr (by norm_num)).ne'
        (volume_writeFibres_trainF_pos M J μ hT (hJT.trans (by norm_num))).ne')
      (ofReal_mul_volume_writeFibres_le_diracClickProb J μ _ j trainF_periodic contDiff_trainF
        hT.le),
    fun k hk E => exists_div_sixteen_le_abs_diracClickProb_sub_arenaObs J μ _ j trainF_periodic
      contDiff_trainF hk hzero E,
    fun k hkj => ⟨fun A => arenaObs_pairRay_mixture A hkj _ h7, ?_⟩⟩
  exact diracClickProb_mixture_gap J μ _ j trainF_periodic contDiff_trainF hkj hzero h7

end Check

end CSD.RecordLayer

end
