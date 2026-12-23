/-
Copyright (c) 2026 Zayn Blore. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zayn Blore
-/
module

public import CsdLean4.RecordLayer.SharpDiracCone
public import CsdLean4.RecordLayer.OperationalInfluence
public import CsdLean4.RecordLayer.UnifiedFibreDrift
public import CsdLean4.RecordLayer.UnifiedCompositeCarrier

/-!
# The speed bound for a record at a fixed resolution

**Category:** 7-SigmaLayer (the record layer). BACKLOG #447, RS6 ("The limiting speed of
physical information"), Task E, and Task A's "bound on operational record
distinguishability"; obligation UO-32, the upper half. No new assumption.

`RecordLayer/SharpDiracCone.lean` bounds the change of a remote expectation. A record is not
an expectation: it is a pointer's displacement reaching a resolution. Here the bound is
carried to a pointer coupled to the occupancy of a set `Y` of sites of the lattice Dirac
chain, with the pointer acting back on the carrier, and to the earliest time at which its
displacement tells a kicked start from an unkicked one.

* ★★ `abs_freeShift_dirac_signKick_sub_le` — **the pointer's displacement.** The pointer of
  strength `z` coupled to the occupancy of `Y`, on the fibre where its conserved profile value
  is `c`, so that the carrier's matrix is `diracHam J μ + c · P_Y`. Between the start kicked
  by a sign at the site `0` and the start that is not, the displacements differ at `t ≥ 0`
  by at most `8 |z| t exp(−λ d + 2|J| sinh(λ) t)`, `d` the least ring distance of `Y`
  from `0`;
* `dirReadResponse` — that difference as a function of the flow time;
* ★★★ `le_detectTime_dirac_pointer` — **not before.** If
  `8 |z| t₀ exp(−λ d + 2|J| sinh(λ) t₀) < r`, the earliest time at which the difference
  reaches the resolution `r` is at least `t₀`;
* ★★★ `le_of_detectTime_lt` — **what an early record costs.** If the resolution `r` is
  reached before `t₀`, then `r ≤ 8 |z| t₀ exp(−λ d + 2|J| sinh(λ) t₀)`;
* ★★★ `resolution_le_of_fast_record` — **a record faster than `2|J| + ε` needs a resolution
  exponentially fine in the time.** If the resolution is reached before `t₀` and
  `d ≥ (2|J| + ε) t₀`, then `r ≤ 8 |z| t₀ exp(−κ t₀)`, `κ = coneRate J ε · ε/2`.

## What this says about Task E

* **Finite record formation time.** The record's time enters the bound as the factor `t₀`
  before the exponential: the displacement is an accumulated expectation, so a longer
  formation time allows a larger displacement, linearly.
* **Distinguishability.** The resolution `r` and the strength `z` enter only through
  `8 |z| t₀ / r`, and that ratio is compared with an exponential. In the form of a time:
  a record at distance `d` needs `2|J| sinh(λ) t₀ ≥ λ d − log(8 |z| t₀ / r)`. Sensitivity
  buys time logarithmically.
* **An infinitely sensitive apparatus does evade the bound at a fixed distance.** As
  `r → 0` or `|z| → ∞` at fixed `d` the bound allows any time, and
  `tendsto_detectTime_arrival_zero` of `RecordLayer/DistinguishableArrival.lean` shows that
  the earliest time does tend to `0` with `r` at distance one. So the limiting speed is a
  statement about a scaling limit: along a family in which `log(|z| t₀ / r)` grows more
  slowly than the distance, no record is faster than `2|J|`. With a fixed apparatus that
  holds for every `ε`.
* **Persistent memory** is not treated: the bound is on the first time the displacement
  reaches the resolution, not on how long the record is kept.

## Exact scope

* **One pointer, coupled to an occupancy**, a site-local observable: its action back on the
  carrier is a site-local term, which drops out of the cone. A pointer coupled to an
  observable that hops is not covered.
* **A sign kick at one site.** Any kick that is the identity off a set would do
  (`abs_arenaObs_dirac_kick_sub_le`); the statement here is for this one.
* **Upper bounds.** Nothing arrives by these theorems.
* **Flow time, sites.**

References: `specs/BACKLOG.md` #447 (RS6), #445 (RS5); `specs/unified-record-spacetime-plan.md`
(§9.7, UO-32, UD-367, UD-372, UD-373); `RecordLayer/SharpDiracCone.lean`
(`abs_arenaObs_dirac_signKick_sub_le`, `coneRate`, `two_mul_sinh_coneRate_le`);
`RecordLayer/OperationalInfluence.lean` (`detectTime`, `le_detectTime`);
`RecordLayer/DistinguishableArrival.lean` (`tendsto_detectTime_arrival_zero`);
`RecordLayer/UnifiedPentaRun.lean` (`freeShift`); `specs/future-work.md`.
-/

@[expose] public section

noncomputable section

open CSD.CV CSD.LF4 Projectivization Matrix.UnitaryGroup MeasureTheory NormedSpace Set
open scoped Manifold ContDiff Matrix Matrix.Norms.L2Operator LinearAlgebra.Projectivization
open scoped Topology Kronecker

namespace CSD.RecordLayer

section Pointer

variable {L : ℕ} [NeZero L]

omit [NeZero L] in
/-- A real multiple of the projector on a set of sites is site-local. -/
theorem siteLocal_smul_sitePr (c : ℝ) (Y : Set (ZMod L)) [DecidablePred (· ∈ Y)] :
    SiteLocal ((c : ℂ) • sitePr Y) := fun p q h => by
  have hne : p ≠ q := fun e => h (congrArg Prod.fst e)
  rw [Matrix.smul_apply, sitePr, Matrix.diagonal_apply_ne _ hne, smul_zero]

omit [NeZero L] in
theorem sitePr_isHermitian (Y : Set (ZMod L)) [DecidablePred (· ∈ Y)] :
    (sitePr Y).IsHermitian := sitePr_conjTranspose Y

omit [NeZero L] in
/-- The carrier's matrix with the pointer's term is Hermitian. -/
theorem diracHam_add_sitePr_isHermitian (J μ c : ℝ) (Y : Set (ZMod L))
    [DecidablePred (· ∈ Y)] : (diracHam J μ + (c : ℂ) • sitePr Y).IsHermitian :=
  (diracHam_isHermitian J μ).add (isHermitian_real_smul (sitePr_isHermitian Y) c)

/-- ★★ **The pointer's displacement, kicked against not kicked.** -/
theorem abs_freeShift_dirac_signKick_sub_le (J μ c z : ℝ) {Y : Set (ZMod L)}
    [DecidablePred (· ∈ Y)] {d : ℝ} (hY : ∀ y ∈ Y, d ≤ ringDist0 L y) {lam : ℝ}
    (hlam : 0 ≤ lam) (p : GenArena (ZMod L × Fin 2)) {t : ℝ} (ht : 0 ≤ t) :
    |freeShift (diracHam_add_sitePr_isHermitian J μ c Y) (sitePr Y) z
          (arenaKick (siteSignKick Prod.fst (0 : ZMod L)) p) t
        - freeShift (diracHam_add_sitePr_isHermitian J μ c Y) (sitePr Y) z p t|
      ≤ 8 * |z| * t * Real.exp (-lam * d + 2 * |J| * Real.sinh lam * t) := by
  have hH := diracHam_add_sitePr_isHermitian J μ c Y
  have hc1 := continuous_arenaObs_idxFreeU hH (sitePr Y)
    (arenaKick (siteSignKick Prod.fst (0 : ZMod L)) p)
  have hc2 := continuous_arenaObs_idxFreeU hH (sitePr Y) p
  have hpt : ∀ u ∈ Set.uIoc (0 : ℝ) t,
      ‖arenaObs (sitePr Y) (arenaKick (idxFreeU hH u)
            (arenaKick (siteSignKick Prod.fst (0 : ZMod L)) p))
          - arenaObs (sitePr Y) (arenaKick (idxFreeU hH u) p)‖
        ≤ 4 * Real.exp (-lam * d + 2 * |J| * Real.sinh lam * t) := fun u hu => by
    rw [Set.uIoc_of_le ht] at hu
    have h := abs_arenaObs_dirac_signKick_sub_le J μ
      (isHermitian_real_smul (sitePr_isHermitian Y) c) (siteLocal_smul_sitePr c Y) hlam
      hu.1.le hY (U := idxFreeU hH u) (idxFreeU_val hH u) p
    rw [Real.norm_eq_abs]
    refine h.trans (mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 ?_) (by norm_num))
    have hs : 0 ≤ 2 * |J| * Real.sinh lam :=
      mul_nonneg (mul_nonneg (by norm_num) (abs_nonneg _)) (Real.sinh_nonneg_iff.2 hlam)
    nlinarith [hu.2]
  have hint := intervalIntegral.norm_integral_le_of_norm_le_const hpt
  rw [intervalIntegral.integral_sub (hc1.intervalIntegrable 0 t)
    (hc2.intervalIntegrable 0 t), Real.norm_eq_abs, sub_zero, abs_of_nonneg ht] at hint
  rw [freeShift, freeShift, ← mul_sub, abs_mul, abs_mul, abs_neg, abs_two]
  have hz := abs_nonneg z
  nlinarith [mul_le_mul_of_nonneg_left hint (by positivity : (0 : ℝ) ≤ 2 * |z|)]

/-- **The response of the pointer to the kick**, as a function of the flow time: its
displacement from the start kicked by a sign at the site `0` less its displacement from the
start that is not kicked. -/
def dirReadResponse (J μ c z : ℝ) (Y : Set (ZMod L)) [DecidablePred (· ∈ Y)]
    (p : GenArena (ZMod L × Fin 2)) (t : ℝ) : ℝ :=
  freeShift (diracHam_add_sitePr_isHermitian J μ c Y) (sitePr Y) z
      (arenaKick (siteSignKick Prod.fst (0 : ZMod L)) p) t
    - freeShift (diracHam_add_sitePr_isHermitian J μ c Y) (sitePr Y) z p t

/-- ★★★ **Not before.** If `8 |z| t₀ exp(−λ d + 2|J| sinh(λ) t₀) < r` and the resolution `r`
is reached at some time, the earliest such time is at least `t₀`. -/
theorem le_detectTime_dirac_pointer (J μ c z : ℝ) {Y : Set (ZMod L)}
    [DecidablePred (· ∈ Y)] {d : ℝ} (hY : ∀ y ∈ Y, d ≤ ringDist0 L y) {lam : ℝ}
    (hlam : 0 ≤ lam) (p : GenArena (ZMod L × Fin 2)) {r t₀ : ℝ}
    (hne : (detectSet (dirReadResponse J μ c z Y p) r).Nonempty)
    (hsmall : 8 * |z| * t₀ * Real.exp (-lam * d + 2 * |J| * Real.sinh lam * t₀) < r) :
    t₀ ≤ detectTime (dirReadResponse J μ c z Y p) r := by
  refine le_detectTime hne fun s hs hlt => ?_
  refine (abs_freeShift_dirac_signKick_sub_le J μ c z hY hlam p hs).trans_lt
    (lt_of_le_of_lt ?_ hsmall)
  have hs0 : 0 ≤ 2 * |J| * Real.sinh lam :=
    mul_nonneg (mul_nonneg (by norm_num) (abs_nonneg _)) (Real.sinh_nonneg_iff.2 hlam)
  have he : Real.exp (-lam * d + 2 * |J| * Real.sinh lam * s)
      ≤ Real.exp (-lam * d + 2 * |J| * Real.sinh lam * t₀) :=
    Real.exp_le_exp.2 (by nlinarith)
  exact mul_le_mul (mul_le_mul_of_nonneg_left hlt.le (by positivity)) he
    (Real.exp_pos _).le (by have := hs.trans hlt.le; positivity)

/-- ★★★ **What an early record costs.** If the resolution `r` is reached before `t₀`, then
`r ≤ 8 |z| t₀ exp(−λ d + 2|J| sinh(λ) t₀)`. -/
theorem le_of_detectTime_lt (J μ c z : ℝ) {Y : Set (ZMod L)}
    [DecidablePred (· ∈ Y)] {d : ℝ} (hY : ∀ y ∈ Y, d ≤ ringDist0 L y) {lam : ℝ}
    (hlam : 0 ≤ lam) (p : GenArena (ZMod L × Fin 2)) {r t₀ : ℝ}
    (hne : (detectSet (dirReadResponse J μ c z Y p) r).Nonempty)
    (hlt : detectTime (dirReadResponse J μ c z Y p) r < t₀) :
    r ≤ 8 * |z| * t₀ * Real.exp (-lam * d + 2 * |J| * Real.sinh lam * t₀) := by
  by_contra hcon
  exact absurd (le_detectTime_dirac_pointer J μ c z hY hlam p hne (not_le.1 hcon))
    (not_le.2 hlt)

/-- ★★★ **A record faster than `2|J| + ε` needs a resolution exponentially fine in the
time.** If the resolution `r` is reached before `t₀ ≥ 0` and every site of `Y` is at ring
distance at least `(2|J| + ε) t₀` from the kicked site, then
`r ≤ 8 |z| t₀ exp(−κ t₀)`, `κ = coneRate J ε · ε/2`. -/
theorem resolution_le_of_fast_record (J μ c z : ℝ) {Y : Set (ZMod L)}
    [DecidablePred (· ∈ Y)] {ε : ℝ} (hε : 0 < ε) {r t₀ : ℝ} (ht₀ : 0 ≤ t₀)
    (hY : ∀ y ∈ Y, (2 * |J| + ε) * t₀ ≤ ringDist0 L y) (p : GenArena (ZMod L × Fin 2))
    (hne : (detectSet (dirReadResponse J μ c z Y p) r).Nonempty)
    (hlt : detectTime (dirReadResponse J μ c z Y p) r < t₀) :
    r ≤ 8 * |z| * t₀ * Real.exp (-(coneRate J ε * ε / 2) * t₀) := by
  have hl := coneRate_pos J hε
  refine (le_of_detectTime_lt J μ c z hY hl.le p hne hlt).trans
    (mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 ?_) (by positivity))
  have h1 := mul_le_mul_of_nonneg_right (two_mul_sinh_coneRate_le J hε) ht₀
  nlinarith

end Pointer

end CSD.RecordLayer

end
