/-
Copyright (c) 2026 Zayn Blore. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zayn Blore
-/
module

public import CsdLean4.RecordLayer.TorusRemoteRecordSpeed
public import CsdLean4.RecordLayer.TorusRecordControlledTimer
public import CsdLean4.RecordLayer.TorusRoundCone
public import CsdLean4.RecordLayer.ProjectorAmplitude
public import CsdLean4.RecordLayer.GraphConeTail

/-!
# The record of a confined messenger: not before the cone, and then it is there

**Category:** 7-SigmaLayer (the record layer). BACKLOG #447, RS6 ("The limiting speed of
physical information"), Tasks A, B and C on the common family; obligation UO-32, both halves
in one statement on the torus family. No new assumption.

`RecordLayer/TorusRemoteRecordSpeed.lean` has a record at the cone's rate whose lower time
bound is the messenger packet's, and whose record is the first time at which two runs'
displacements differ. Here both are replaced. The lower bound is the cone's and holds for
every preparation confined to a box around the origin, whatever it is; and the record is a
recorded fact of an open set of starts.

The carrier is the family's, `latticeDiracHam … 2 (famMu k)` on `(ZMod L)³`, `L = 65536 Q k`.
The source box `famSourceBox` is the sites within the angle `π/(60000 k)` of the origin on
every axis, so within `Q` sites of it. A one-level detector is at `Q k (24576, 0, 0)`; its
pointer is coupled to the projector "the messenger is within `π/(20000 k)` of the detector on
every axis", so on sites at least `24576 Q k − 2 Q` from the origin on the first axis.

## What is proved

* `sinh_le_div_one_sub`, `exp_neg_le_one_div`;
* `arenaObs_coincProj_const_prodRay` — a gate at a fixed site is a projector of the first
  carrier;
* `norm_toEuclideanLin_proj_unitary_le`, ★★ `projAmp_cut_bounds`, ★★ `projAmp_le_norm_of_fixed`
  — the amplitude of a vector and of its cut by a projector; a vector inside `P` reaches `D`
  with amplitude at most `‖D U P‖`;
* ★★★ `norm_siteSetProj_torus_propagator_le` — **region to region on the torus**: if the
  weight `Σ_i n_i dist(x_i)` is at most `a` on `X` and at least `a + d` on `Y`, the propagator
  from `X` to `Y` has norm at most `exp(−λ d + 2|J| sinh(λ) t)`;
* `ringDist0_le_of_mem_ringArc_zero`, `le_ringDist0_of_ringNear`, `coordWeight_single_zero`;
* `famSourceBox`, `famDetectorSites`, `famSrcProj`, `famDetProj`, `arenaObs_famGate_prodRay`,
  `famVec`, `famCutVec`, `norm_famVec_sub_famCutVec_le`, `famCutVec_ne_zero`;
* `torus_family_aimed_obs_far` — the aimed messenger with the first window ending at
  `T − T/(8900 k)`;
* ★★★ `famCone_arenaObs_le` — **nothing confined to the source box reaches the detector
  before the cone does**: for every vector inside the box and every
  `s ≤ t₀ = (6144 Q k − Q)(1 − 1/(1000 k))` the detector's projector has expectation at most
  `1000 k/Q`;
* ★★ `famCut_arenaObs` — the family's messenger cut down to the box: at most `5/(10⁶ k)` up to
  `6144 Q k − (1536/2225) Q`, at least `99/100` on `6144 Q k ∓ (384/2875) Q`;
* `freeShift_famGate_prodRay`, `coneReadout`, `coneStart`, `famConeWindow_rate`;
* ★★★ `torus_confined_messenger_record` — with `t₁ = 6144 Q k + (384/2875) Q + (192/14375) Q`:
  1. for every vector inside the box, "the detector pointer has counted `0` at `t₀`" is a
     recorded fact of the run from its prepared start;
  2. the detector's distance `24576 Q k` over `t₀`, and over `t₁`, is within `1/(200 k)` of
     `2 · 2`, the rate `2 J` of the cone;
  3. there are open sets of starts of the whole arena around the cut messenger's preparation
     and around the preparation with the messenger sent along the second axis such that a
     record arrives at the detector pointer in the first run and not in the second, in the
     window `[t₀, t₁]`, and at `t₁` a timer driven through a window of the detector pointer's
     angle has counted less in the first run.

## Exact scope

* **Part 1 is for every vector inside the box and is the cone's.** It uses
  `norm_siteSetProj_torus_propagator_le` along the first axis with `λ = 1/(1000 k)` and nothing
  about the vector. It is a fact of the run from one prepared start for each vector, on the
  fibre where the pointer's profile vanishes (UA-18 (c′)), not of an open set of starts.
* **Part 3's upper end is the messenger's, not the cone's.** That the cut messenger is at the
  detector by `t₁` comes from the family's packet estimate and the cut losing at most
  `1/(10⁶ k)` of the weight. The cone gives no arrival.
* **The cut messenger is the family's messenger `0` projected on the box**, not a new packet.
  The other preparation is the family's messenger `1`, not cut.
* **One distance.** The detector is at `24576 Q k`, the family's `τ = 6144`; the far window
  needs `τ n̂ = 18432` on the axis.
* **The window's width is `t₁ − t₀ ≤ 8 Q`**, a fraction of order `1/k` of the time.
* **The detector has one level and no energy of its own**; the timer reads the detector
  pointer's angle only.

All times are flow times (UA-7).

References: `specs/future-work.md` (records to spacetime); `specs/BACKLOG.md` #447;
`specs/unified-record-spacetime-plan.md` (UO-32, UA-7, UA-18, UA-20, UD-343, UD-379, UD-380,
UD-382, UD-384); `specs/operational-spacetime-architecture.md` (N3, N4, S6);
`RecordLayer/TorusRoundCone.lean` (`norm_weighted_torus_propagator_le_sqrt`, `coordWeight`);
`RecordLayer/TorusRemoteRecordSpeed.lean` (`torus_aimed_gate_obs`, `torus_family_missed_obs`);
`RecordLayer/TorusRecordControlledTimer.lean` (`stepShift_sector_eq_freeShift`,
`exists_mem_stampArrivalStarts_of_level`); `RecordLayer/ProjectorAmplitude.lean` (`projAmp`,
`projAmp_kick_mk`); `RecordLayer/SharpDiracCone.lean` (`norm_sitePr_propagator_sitePr_le`, the
chain's form).
-/

@[expose] public section

noncomputable section

open CSD.CV CSD.LF4 CSD.LF2 Projectivization Matrix.UnitaryGroup MeasureTheory NormedSpace Set
open scoped Manifold ContDiff Matrix Matrix.Norms.L2Operator LinearAlgebra.Projectivization
open scoped Topology Kronecker RealInnerProductSpace

namespace CSD.RecordLayer

/-! ### Two elementary bounds -/

/-- `sinh x ≤ x/(1 − x)` on `[0, 1)`. -/
theorem sinh_le_div_one_sub {x : ℝ} (h0 : 0 ≤ x) (h1 : x < 1) : Real.sinh x ≤ x / (1 - x) := by
  have hpos : 0 < 1 - x := by linarith
  have e1 : 1 - x ≤ Real.exp (-x) := by
    have := Real.add_one_le_exp (-x)
    linarith
  have e2 : Real.exp x ≤ 1 / (1 - x) := by
    rw [le_div_iff₀ hpos]
    have h3 : Real.exp x * Real.exp (-x) = 1 := by
      rw [← Real.exp_add]
      simp
    nlinarith [Real.exp_pos x]
  have e3 : 1 / (1 - x) - (1 - x) ≤ 2 * (x / (1 - x)) := by
    have e : 2 * (x / (1 - x)) - (1 / (1 - x) - (1 - x)) = x ^ 2 / (1 - x) := by
      field_simp
      ring
    have : 0 ≤ x ^ 2 / (1 - x) := div_nonneg (sq_nonneg x) hpos.le
    linarith
  rw [Real.sinh_eq]
  linarith

/-- `exp(−y) ≤ 1/y` for `y > 0`. -/
theorem exp_neg_le_one_div {y : ℝ} (hy : 0 < y) : Real.exp (-y) ≤ 1 / y := by
  rw [Real.exp_neg, one_div]
  exact inv_anti₀ hy (by linarith [Real.add_one_le_exp y])

/-! ### A gate at a fixed site is a projector of the first carrier -/

section Gate

variable {ι κ S : Type*} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ] [Fintype S]
  [DecidableEq S]

/-- **The gate "related to the fixed site `y₀`" on a product ray** is the projector of the
first carrier on the sites related to `y₀`. -/
theorem arenaObs_coincProj_const_prodRay (σ : ι → S) (y₀ : S) (r : S → S → Prop)
    [DecidableRel r] (A : Finset S) (hA : ∀ s, s ∈ A ↔ r s y₀)
    [DecidablePred (· ∈ (A : Set S))] (p : GenArena ι) (q : GenArena κ) :
    arenaObs (coincProj σ (fun _ : κ => y₀) r) (prodRay p q)
      = arenaObs (siteSetProj σ (A : Set S)) p := by
  have hq : ∀ s', arenaObs (siteSel (fun _ : κ => y₀) s') q = if s' = y₀ then 1 else 0 := by
    intro s'
    split_ifs with h
    · have h1 := one_sub_sum_arenaObs_siteSel_const y₀ (A := {y₀})
        (Finset.mem_singleton_self _) q
      rw [Finset.sum_singleton] at h1
      rw [h]
      linarith
    · rw [arenaObs_siteSel]
      exact Finset.sum_eq_zero fun i _ => by simp [Ne.symm h]
  rw [arenaObs_coincProj_prodRay, ← sum_arenaObs_siteSel_eq_siteSetProj σ A p]
  have h1 : ∀ s, (∑ s', if r s s' then arenaObs (siteSel σ s) p
        * arenaObs (siteSel (fun _ : κ => y₀) s') q else 0)
      = if r s y₀ then arenaObs (siteSel σ s) p else 0 := by
    intro s
    rw [Finset.sum_eq_single y₀]
    · rw [hq]
      simp
    · intro s' _ hs'
      rw [hq]
      simp [hs']
    · intro hy
      exact absurd (Finset.mem_univ y₀) hy
  rw [Finset.sum_congr rfl fun s _ => h1 s, ← Finset.sum_filter]
  refine Finset.sum_congr ?_ fun _ _ => rfl
  ext s
  simp [hA]

end Gate

/-! ### A vector cut down by a projector -/

section Cut

variable {ν : Type*} [Fintype ν] [DecidableEq ν] {P D : Matrix ν ν ℂ}

/-- The projector `D` after a unitary moves no vector by more than its norm. -/
theorem norm_toEuclideanLin_proj_unitary_le (hDn : ‖D‖ ≤ 1) (U : Matrix.unitaryGroup ν ℂ)
    (w : EuclideanSpace ℂ ν) : ‖Matrix.toEuclideanLin (D * U.val) w‖ ≤ ‖w‖ := by
  have hmul : Matrix.toEuclideanLin (D * U.val) w
      = Matrix.toEuclideanLin D (Matrix.toEuclideanLin U.val w) :=
    DFunLike.congr_fun (Matrix.toLpLin_mul_same 2 D U.val) w
  rw [hmul]
  have h := norm_toEuclideanLin_apply_le D (Matrix.toEuclideanLin U.val w)
  rw [norm_toEuclideanLin_unitary] at h
  nlinarith [norm_nonneg w]

/-- ★★ **The amplitude of a vector and of its cut.** If `‖v − P v‖ ≤ σ ‖v‖` with `σ < 1` and
`‖P‖ ≤ 1`, the amplitude inside a projector `D` after any unitary, from the ray of `P v`, is
at least the amplitude from the ray of `v` less `σ`, and `(1 − σ)` times it is at most that
amplitude plus `σ`. -/
theorem projAmp_cut_bounds (hD : D.IsHermitian) (hDD : D * D = D) (hDn : ‖D‖ ≤ 1)
    (hPn : ‖P‖ ≤ 1) (U : Matrix.unitaryGroup ν ℂ) {v : EuclideanSpace ℂ ν} (hv : v ≠ 0)
    (hv' : Matrix.toEuclideanLin P v ≠ 0) {σ : ℝ}
    (hσ : ‖v - Matrix.toEuclideanLin P v‖ ≤ σ * ‖v‖) :
    projAmp D (arenaKick U (Projectivization.mk ℂ v hv)) - σ
        ≤ projAmp D (arenaKick U (Projectivization.mk ℂ _ hv'))
      ∧ projAmp D (arenaKick U (Projectivization.mk ℂ _ hv')) * (1 - σ)
        ≤ projAmp D (arenaKick U (Projectivization.mk ℂ v hv)) + σ := by
  have hN : 0 < ‖v‖ := norm_pos_iff.2 hv
  have hN' : 0 < ‖Matrix.toEuclideanLin P v‖ := norm_pos_iff.2 hv'
  rw [projAmp_kick_mk hD hDD U hv, projAmp_kick_mk hD hDD U hv']
  have hsub : Matrix.toEuclideanLin (D * U.val) v
      - Matrix.toEuclideanLin (D * U.val) (Matrix.toEuclideanLin P v)
      = Matrix.toEuclideanLin (D * U.val) (v - Matrix.toEuclideanLin P v) := by
    rw [map_sub]
  have h1 := abs_norm_sub_norm_le (Matrix.toEuclideanLin (D * U.val) v)
    (Matrix.toEuclideanLin (D * U.val) (Matrix.toEuclideanLin P v))
  rw [hsub] at h1
  have h2 := (norm_toEuclideanLin_proj_unitary_le hDn U (v - Matrix.toEuclideanLin P v)).trans hσ
  have h3 := abs_le.1 (h1.trans h2)
  have hP1 : ‖Matrix.toEuclideanLin P v‖ ≤ ‖v‖ := by
    have := norm_toEuclideanLin_apply_le P v
    nlinarith
  have hP2 : (1 - σ) * ‖v‖ ≤ ‖Matrix.toEuclideanLin P v‖ := by
    have := norm_sub_norm_le v (Matrix.toEuclideanLin P v)
    linarith
  set a := ‖Matrix.toEuclideanLin (D * U.val) v‖ with ha
  set b := ‖Matrix.toEuclideanLin (D * U.val) (Matrix.toEuclideanLin P v)‖ with hb
  have hb0 : 0 ≤ b := norm_nonneg _
  refine ⟨?_, ?_⟩
  · have e : a / ‖v‖ - σ = (a - σ * ‖v‖) / ‖v‖ := by
      field_simp
    rw [e]
    calc (a - σ * ‖v‖) / ‖v‖ ≤ b / ‖v‖ := div_le_div_of_nonneg_right (by linarith) hN.le
      _ ≤ b / ‖Matrix.toEuclideanLin P v‖ := div_le_div_of_nonneg_left hb0 hN' hP1
  · have e : a / ‖v‖ + σ = (a + σ * ‖v‖) / ‖v‖ := by
      field_simp
    rw [e, div_mul_eq_mul_div, div_le_div_iff₀ hN' hN]
    have h4 : b * (1 - σ) * ‖v‖ ≤ b * ‖Matrix.toEuclideanLin P v‖ := by
      have := mul_le_mul_of_nonneg_left hP2 hb0
      linarith
    have h5 : b * ‖Matrix.toEuclideanLin P v‖
        ≤ (a + σ * ‖v‖) * ‖Matrix.toEuclideanLin P v‖ :=
      mul_le_mul_of_nonneg_right (by linarith) hN'.le
    linarith

/-- ★★ **A vector inside `P` reaches `D` with amplitude at most `‖D U P‖`.** -/
theorem projAmp_le_norm_of_fixed (hD : D.IsHermitian) (hDD : D * D = D)
    (U : Matrix.unitaryGroup ν ℂ) {v : EuclideanSpace ℂ ν} (hv : v ≠ 0)
    (hPv : Matrix.toEuclideanLin P v = v) :
    projAmp D (arenaKick U (Projectivization.mk ℂ v hv)) ≤ ‖D * U.val * P‖ := by
  have hN : 0 < ‖v‖ := norm_pos_iff.2 hv
  rw [projAmp_kick_mk hD hDD U hv, div_le_iff₀ hN]
  have e : Matrix.toEuclideanLin (D * U.val) v = Matrix.toEuclideanLin (D * U.val * P) v := by
    conv_lhs => rw [← hPv]
    exact (DFunLike.congr_fun (Matrix.toLpLin_mul_same 2 (D * U.val) P) v).symm
  rw [e]
  exact norm_toEuclideanLin_apply_le _ _

end Cut

/-! ### The cone between two regions of the torus -/

section Region

variable {ι S : Type*} [Fintype ι] [DecidableEq ι] [Fintype S] [DecidableEq S] {L : ℕ}
  [NeZero L] {α : ι → Matrix S S ℂ} {β : Matrix S S ℂ} [Nonempty S]

/-- ★★★ **Region to region on the torus.** For the lattice Dirac Hamiltonian, any Clifford
family and a direction `n` with `n_i ≥ 0`, `Σ_i n_i² ≤ 1`: if the weight `Σ_i n_i dist(x_i)` is
at most `a` on `X` and at least `a + d` on `Y`, the propagator from `X` to `Y` has norm at most
`exp(−λ d + 2|J| sinh(λ) t)` for every `λ ≥ 0`. -/
theorem norm_siteSetProj_torus_propagator_le (h : IsCliffordFamily α β) (J μ : ℝ)
    {n : ι → ℝ} (hn : ∀ i, 0 ≤ n i) (hn1 : ∑ i, n i ^ 2 ≤ 1) {lam : ℝ} (hlam : 0 ≤ lam)
    {t : ℝ} (ht : 0 ≤ t) {X Y : Set (ι → ZMod L)} [DecidablePred (· ∈ X)]
    [DecidablePred (· ∈ Y)] {a d : ℝ} (hX : ∀ x ∈ X, coordWeight L n x ≤ a)
    (hY : ∀ y ∈ Y, a + d ≤ coordWeight L n y) :
    ‖siteSetProj (Prod.fst : (ι → ZMod L) × S → ι → ZMod L) Y
        * exp (t • ((-Complex.I) • latticeDiracHam (L := L) α β J μ))
        * siteSetProj (Prod.fst : (ι → ZMod L) × S → ι → ZMod L) X‖
      ≤ Real.exp (-lam * d + 2 * |J| * Real.sinh lam * t) := by
  have hs0 : 0 ≤ Real.sinh lam := Real.sinh_nonneg_iff.2 hlam
  have hn1' : ∀ i, n i ≤ 1 := fun i => by
    have h1 : n i ^ 2 ≤ ∑ j, n j ^ 2 :=
      Finset.single_le_sum (fun j _ => sq_nonneg (n j)) (Finset.mem_univ i)
    nlinarith [hn i]
  have hsq : Real.sqrt (∑ i, Real.sinh (lam * n i) ^ 2) ≤ Real.sinh lam := by
    refine Real.sqrt_le_iff.2 ⟨hs0, ?_⟩
    calc ∑ i, Real.sinh (lam * n i) ^ 2 ≤ ∑ i, (n i * Real.sinh lam) ^ 2 :=
          Finset.sum_le_sum fun i _ => by
            have h1 := sinh_mul_le (hn i) (hn1' i) hlam
            rw [mul_comm] at h1
            exact pow_le_pow_left₀
              (Real.sinh_nonneg_iff.2 (mul_nonneg hlam (hn i))) h1 2
      _ = Real.sinh lam ^ 2 * ∑ i, n i ^ 2 := by
          rw [Finset.mul_sum]
          exact Finset.sum_congr rfl fun i _ => by ring
      _ ≤ Real.sinh lam ^ 2 := by nlinarith [sq_nonneg (Real.sinh lam)]
  have hB := norm_weighted_torus_propagator_le_sqrt (L := L) h J μ (axisLip_coordWeight hn)
    (axisSep_coordWeight n) hlam ht
  have hm : ‖expW Prod.fst (coordWeight L n) lam
        * exp (t • ((-Complex.I) • latticeDiracHam (L := L) α β J μ))
        * expW Prod.fst (coordWeight L n) (-lam)‖
      ≤ Real.exp (2 * |J| * Real.sinh lam * t) := by
    refine hB.trans (Real.exp_le_exp.2 ?_)
    have hJ := abs_nonneg J
    have := mul_le_mul_of_nonneg_left hsq (by positivity : (0 : ℝ) ≤ 2 * |J|)
    exact mul_le_mul_of_nonneg_right this ht
  have h2 : expW (Prod.fst : (ι → ZMod L) × S → ι → ZMod L) (coordWeight L n) (-lam)
      * expW Prod.fst (coordWeight L n) lam = 1 := by
    have := expW_mul_neg (Prod.fst : (ι → ZMod L) × S → ι → ZMod L) (coordWeight L n) (-lam)
    rwa [neg_neg] at this
  have e : siteSetProj (Prod.fst : (ι → ZMod L) × S → ι → ZMod L) Y
        * exp (t • ((-Complex.I) • latticeDiracHam (L := L) α β J μ))
        * siteSetProj (Prod.fst : (ι → ZMod L) × S → ι → ZMod L) X
      = (siteSetProj Prod.fst Y * expW Prod.fst (coordWeight L n) (-lam))
        * (expW Prod.fst (coordWeight L n) lam
          * exp (t • ((-Complex.I) • latticeDiracHam (L := L) α β J μ))
          * expW Prod.fst (coordWeight L n) (-lam))
        * (expW Prod.fst (coordWeight L n) lam * siteSetProj Prod.fst X) := by
    calc siteSetProj (Prod.fst : (ι → ZMod L) × S → ι → ZMod L) Y
          * exp (t • ((-Complex.I) • latticeDiracHam (L := L) α β J μ))
          * siteSetProj (Prod.fst : (ι → ZMod L) × S → ι → ZMod L) X
        = siteSetProj Prod.fst Y
          * (expW Prod.fst (coordWeight L n) (-lam) * expW Prod.fst (coordWeight L n) lam)
          * exp (t • ((-Complex.I) • latticeDiracHam (L := L) α β J μ))
          * (expW Prod.fst (coordWeight L n) (-lam) * expW Prod.fst (coordWeight L n) lam)
          * siteSetProj Prod.fst X := by
          rw [h2, mul_one, mul_one]
      _ = _ := by simp only [Matrix.mul_assoc]
  have hY' : ‖siteSetProj (Prod.fst : (ι → ZMod L) × S → ι → ZMod L) Y
      * expW Prod.fst (coordWeight L n) (-lam)‖ ≤ Real.exp (-lam * (a + d)) := by
    rw [siteSetProj, expW, Matrix.diagonal_mul_diagonal]
    refine Matrix.l2_opNorm_diagonal_le _ (Real.exp_pos _).le fun p => ?_
    split_ifs with hp
    · rw [one_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]
      refine Real.exp_le_exp.2 ?_
      nlinarith [hY p.1 hp]
    · rw [zero_mul, norm_zero]
      exact (Real.exp_pos _).le
  have hX' : ‖expW (Prod.fst : (ι → ZMod L) × S → ι → ZMod L) (coordWeight L n) lam
      * siteSetProj Prod.fst X‖ ≤ Real.exp (lam * a) := by
    rw [siteSetProj, expW, Matrix.diagonal_mul_diagonal]
    refine Matrix.l2_opNorm_diagonal_le _ (Real.exp_pos _).le fun p => ?_
    split_ifs with hp
    · rw [mul_one, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]
      refine Real.exp_le_exp.2 ?_
      nlinarith [hX p.1 hp]
    · rw [mul_zero, norm_zero]
      exact (Real.exp_pos _).le
  rw [e]
  calc _ ≤ ‖siteSetProj (Prod.fst : (ι → ZMod L) × S → ι → ZMod L) Y
          * expW Prod.fst (coordWeight L n) (-lam)‖
        * ‖expW Prod.fst (coordWeight L n) lam
          * exp (t • ((-Complex.I) • latticeDiracHam (L := L) α β J μ))
          * expW Prod.fst (coordWeight L n) (-lam)‖
        * ‖expW (Prod.fst : (ι → ZMod L) × S → ι → ZMod L) (coordWeight L n) lam
          * siteSetProj Prod.fst X‖ :=
        (norm_mul_le _ _).trans (mul_le_mul_of_nonneg_right (norm_mul_le _ _) (norm_nonneg _))
    _ ≤ Real.exp (-lam * (a + d)) * Real.exp (2 * |J| * Real.sinh lam * t)
        * Real.exp (lam * a) := by gcongr
    _ = Real.exp (-lam * d + 2 * |J| * Real.sinh lam * t) := by
        rw [← Real.exp_add, ← Real.exp_add]
        congr 1
        ring

end Region

/-! ### Ring distances from arcs -/

section Ring

variable {L : ℕ} [NeZero L]

/-- A site within the angle `δ` of `0` is within ring distance `L δ/(2π)` of `0`. -/
theorem ringDist0_le_of_mem_ringArc_zero {δ : ℝ} (hδ0 : 0 ≤ δ) {k : ZMod L}
    (hk : k ∈ ringArc L 0 δ) : ringDist0 L k ≤ L * δ / (2 * Real.pi) := by
  by_contra h
  have hL : (0 : ℝ) < L := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne L)
  have hn : k ∉ srcSites L (L * δ / (2 * Real.pi)) := fun hm => h (mem_srcSites.1 hm)
  have h1 := cos_le_of_not_mem_srcSites (by positivity) hn
  rw [mem_ringArc, sub_zero] at hk
  have e : 2 * Real.pi * (L * δ / (2 * Real.pi)) / L = δ := by
    field_simp
  rw [e] at h1
  linarith

/-- A site near a site at the angle `φ` is at ring distance at least `L (φ − w)/(2π)`. -/
theorem le_ringDist0_of_ringNear {φ w : ℝ} (hw0 : 0 ≤ w) (hwφ : w ≤ φ)
    (hφ : φ + w ≤ Real.pi) {k k₀ : ZMod L} (hk₀ : 2 * Real.pi * (k₀.val : ℝ) / L = φ)
    (hk : ringNear L w k k₀) : (L : ℝ) * (φ - w) / (2 * Real.pi) ≤ ringDist0 L k := by
  unfold ringNear at hk
  rw [hk₀] at hk
  have hx0 := siteAngle_nonneg k
  have hx1 := siteAngle_lt k
  have habs : |2 * Real.pi * (k.val : ℝ) / L - φ| ≤ w := by
    by_contra h
    rw [not_le] at h
    rcases le_or_gt (2 * Real.pi * (k.val : ℝ) / L - φ) Real.pi with h1 | h1
    · have h2 : |2 * Real.pi * (k.val : ℝ) / L - φ| ≤ Real.pi :=
        abs_le.2 ⟨by linarith, h1⟩
      have := Real.cos_lt_cos_of_nonneg_of_le_pi hw0 h2 h
      rw [Real.cos_abs] at this
      linarith
    · have e := Real.cos_two_pi_sub (2 * Real.pi * (k.val : ℝ) / L - φ)
      have h3 := Real.cos_lt_cos_of_nonneg_of_le_pi (x := φ)
        (y := 2 * Real.pi - (2 * Real.pi * (k.val : ℝ) / L - φ)) (by linarith) (by linarith)
        (by linarith)
      have h4 := Real.cos_le_cos_of_nonneg_of_le_pi hw0 (by linarith : φ ≤ Real.pi) hwφ
      linarith
  exact le_ringDist0_of_mem_arcSites hφ (mem_arcSites.2 habs)

omit [NeZero L] in
/-- The weight along the first axis is the ring distance of the first coordinate. -/
theorem coordWeight_single_zero (x : Fin 3 → ZMod L) :
    coordWeight L (Pi.single (0 : Fin 3) (1 : ℝ)) x = ringDist0 L (x 0) := by
  unfold coordWeight
  rw [Finset.sum_eq_single 0]
  · simp
  · intro l _ hl
    simp [hl]
  · intro h
    exact absurd (Finset.mem_univ _) h

end Ring

/-! ### The family's source box and detector -/

section Family

variable {L : ℕ} [NeZero L]

/-- **The source box**: the sites within the angle `π/(60000 k)` of the origin on every axis. -/
def famSourceBox (L k : ℕ) [NeZero L] : Finset (Fin 3 → ZMod L) :=
  torusArcBox L (fun _ => 0) (fun _ => Real.pi / (60000 * k))

/-- **The detector's sites**: within `π/(20000 k)` on every axis of the site
`Q k (24576, 0, 0)`. -/
def famDetectorSites (L Q k : ℕ) [NeZero L] : Finset (Fin 3 → ZMod L) :=
  Finset.univ.filter fun s =>
    torusNear L (fun _ => Real.pi / (20000 * k)) s (famSite L Q k (![24576, 0, 0] : Fin 3 → ℕ))

open Classical in
/-- **The projector on the source box.** -/
def famSrcProj (L k : ℕ) [NeZero L] :
    Matrix ((Fin 3 → ZMod L) × (Fin 2 × Fin 2)) ((Fin 3 → ZMod L) × (Fin 2 × Fin 2)) ℂ :=
  siteSetProj Prod.fst (↑(famSourceBox L k) : Set (Fin 3 → ZMod L))

open Classical in
/-- **The projector on the detector's sites.** -/
def famDetProj (L Q k : ℕ) [NeZero L] :
    Matrix ((Fin 3 → ZMod L) × (Fin 2 × Fin 2)) ((Fin 3 → ZMod L) × (Fin 2 × Fin 2)) ℂ :=
  siteSetProj Prod.fst (↑(famDetectorSites L Q k) : Set (Fin 3 → ZMod L))

theorem famSrcProj_isHermitian (k : ℕ) : (famSrcProj L k).IsHermitian :=
  siteSetProj_isHermitian _ _

theorem famSrcProj_mul_self (k : ℕ) : famSrcProj L k * famSrcProj L k = famSrcProj L k :=
  siteSetProj_mul_self _ _

theorem norm_famSrcProj_le (k : ℕ) : ‖famSrcProj L k‖ ≤ 1 := norm_siteSetProj_le _ _

theorem famDetProj_isHermitian (Q k : ℕ) : (famDetProj L Q k).IsHermitian :=
  siteSetProj_isHermitian _ _

theorem famDetProj_mul_self (Q k : ℕ) : famDetProj L Q k * famDetProj L Q k = famDetProj L Q k :=
  siteSetProj_mul_self _ _

theorem norm_famDetProj_le (Q k : ℕ) : ‖famDetProj L Q k‖ ≤ 1 := norm_siteSetProj_le _ _

open Classical in
/-- **The detector's gate on a product ray is the detector's projector of the messenger.** -/
theorem arenaObs_famGate_prodRay {κ : Type*} [Fintype κ] [DecidableEq κ] (Q k : ℕ)
    (p : GenArena ((Fin 3 → ZMod L) × (Fin 2 × Fin 2))) (q : GenArena κ) :
    arenaObs (coincProj (Prod.fst : (Fin 3 → ZMod L) × (Fin 2 × Fin 2) → Fin 3 → ZMod L)
        (fun _ : κ => famSite L Q k (![24576, 0, 0] : Fin 3 → ℕ))
        (torusNear L (fun _ => Real.pi / (20000 * k)))) (prodRay p q)
      = arenaObs (famDetProj L Q k) p := by
  unfold famDetProj
  exact arenaObs_coincProj_const_prodRay _ _ _ (famDetectorSites L Q k)
    (fun s => by simp [famDetectorSites]) p q

/-- **The family's messenger `j`, as a vector.** -/
def famVec (L Q k : ℕ) [NeZero L] (j : Fin 4) :
    EuclideanSpace ℂ ((Fin 3 → ZMod L) × (Fin 2 × Fin 2)) :=
  WithLp.toLp 2 (packetD (L := L) (fun i : Fin 3 => pauli 0 ⊗ₖ pauli i)
    (pauli 2 ⊗ₖ (1 : Matrix (Fin 2) (Fin 2) ℂ)) 2 (famMu k) chartSpinor
    (boxWindowD (fastLo Q j) (fun _ : Fin 3 => famN k))
    (unitAmpD L 2 (famMu k) (flatAmpD (fastLo Q j) (fun _ : Fin 3 => famN k))) 0)

theorem famVec_ne_zero {Q k : ℕ} (hk : 1 ≤ k) (hQ : 10 ^ 40 * k ^ 8 ≤ Q)
    (hL : L = 65536 * Q * k) (j : Fin 4) : famVec L Q k j ≠ 0 :=
  famPacket_ne_zero hk hQ hL j

/-- **The family's messenger `j` cut down to the source box.** -/
def famCutVec (L Q k : ℕ) [NeZero L] (j : Fin 4) :
    EuclideanSpace ℂ ((Fin 3 → ZMod L) × (Fin 2 × Fin 2)) :=
  Matrix.toEuclideanLin (famSrcProj L k) (famVec L Q k j)

/-- The cut messenger is inside the source box. -/
theorem famSrcProj_famCutVec (Q k : ℕ) (j : Fin 4) :
    Matrix.toEuclideanLin (famSrcProj L k) (famCutVec L Q k j) = famCutVec L Q k j := by
  unfold famCutVec
  have hmul : Matrix.toEuclideanLin (famSrcProj L k * famSrcProj L k) (famVec L Q k j)
      = Matrix.toEuclideanLin (famSrcProj L k)
        (Matrix.toEuclideanLin (famSrcProj L k) (famVec L Q k j)) :=
    DFunLike.congr_fun (Matrix.toLpLin_mul_same 2 (famSrcProj L k) (famSrcProj L k)) _
  rw [famSrcProj_mul_self] at hmul
  exact hmul.symm

set_option maxHeartbeats 800000 in
/-- **The cut loses little.** The family's messenger keeps all but `1/(10⁶ k)` of its weight
in the source box at the start, so the cut differs from it by at most `√(1/(10⁶ k))` of its
norm. -/
theorem norm_famVec_sub_famCutVec_le {Q k : ℕ} (hk : 1 ≤ k) (hQ : 10 ^ 40 * k ^ 8 ≤ Q)
    (hL : L = 65536 * Q * k) (j : Fin 4) :
    ‖famVec L Q k j - famCutVec L Q k j‖
      ≤ Real.sqrt (1 / (10 ^ 6 * (k : ℝ))) * ‖famVec L Q k j‖ := by
  have hk1 : (1 : ℝ) ≤ k := by exact_mod_cast hk
  have hQ1 : 1 ≤ Q := by
    have : 1 ≤ 10 ^ 40 * k ^ 8 := Nat.one_le_iff_ne_zero.2 (by positivity)
    omega
  have hδ1 : Real.pi / (60000 * k) ≤ 1 := by
    rw [div_le_iff₀ (by positivity)]
    nlinarith [Real.pi_lt_d2]
  have hγ : Real.cos (Real.pi / (60000 * k)) < 1 := by
    have h1 := sq_div_four_le_one_sub_cos (δ := Real.pi / (60000 * k))
      (by rw [abs_of_pos (by positivity)]; exact hδ1)
    have h2 : 0 < (Real.pi / (60000 * k)) ^ 2 / 4 := by positivity
    linarith
  have hv := famVec_ne_zero hk hQ hL j
  have hN : 0 < ‖famVec L Q k j‖ := norm_pos_iff.2 hv
  have h3 := one_sub_sum_arenaObs_torusArcBox_flatPacket_le cliffordThree chartSpinor_fixed
    star_chartSpinor_dotProduct (famMu_pos hk) (fastLo Q j)
    (Nw := fun _ => famN k) (fun _ => by unfold famN; positivity)
    (fun _ => famN_lt hk hQ hL) (famMom k j)
    (wk := fun _ => (famN k : ℕ) * (2 * Real.pi / L)) (fun _ => by positivity)
    (abs_angleZD_window_le (fastLo Q j) (famMom k j)
      (fun l => famMom_eq_angle hk hQ1 hL j l) (famN k))
    (δ := fun _ => Real.pi / (60000 * k)) (fun _ => hγ)
    (famPacket_ne_zero hk hQ hL j) (s := 0) le_rfl
  have h4 := flatTailD_fam_le hk hQ hL (τ := 0) le_rfl (by positivity)
  have h5 := h3.trans h4
  simp only [mul_zero] at h5
  have hP1 : ((1 : Matrix _ _ ℂ) - famSrcProj L k).IsHermitian :=
    Matrix.isHermitian_one.sub (famSrcProj_isHermitian k)
  have hP2 : (1 - famSrcProj L k) * (1 - famSrcProj L k) = 1 - famSrcProj L k := by
    rw [Matrix.sub_mul, Matrix.mul_sub, Matrix.mul_sub, famSrcProj_mul_self]
    simp
  have h6 : arenaObs (1 - famSrcProj L k)
      (arenaKick (idxFreeU (latticeDiracHam_isHermitian (L := L) cliffordThree 2 (famMu k)) 0)
        (Projectivization.mk ℂ (famVec L Q k j) hv)) ≤ 1 / (10 ^ 6 * (k : ℝ)) := by
    rw [arenaObs_one_sub]
    unfold famSrcProj famSourceBox
    rw [← sum_arenaObs_siteSel_eq_siteSetProj]
    exact h5
  rw [arenaObs_proj_kick_mk hP1 hP2 _ hv, idxFreeU_val, zero_smul, NormedSpace.exp_zero,
    mul_one] at h6
  have h7 : Matrix.toEuclideanLin (1 - famSrcProj L k) (famVec L Q k j)
      = famVec L Q k j - famCutVec L Q k j := by
    unfold famCutVec
    rw [map_sub, LinearMap.sub_apply]
    congr 1
    ext i
    simp
  rw [h7] at h6
  have h8 := Real.le_sqrt_of_sq_le h6
  rwa [div_le_iff₀ hN] at h8

/-- The cut messenger is not zero. -/
theorem famCutVec_ne_zero {Q k : ℕ} (hk : 1 ≤ k) (hQ : 10 ^ 40 * k ^ 8 ≤ Q)
    (hL : L = 65536 * Q * k) (j : Fin 4) : famCutVec L Q k j ≠ 0 := by
  intro h0
  have hk1 : (1 : ℝ) ≤ k := by exact_mod_cast hk
  have h := norm_famVec_sub_famCutVec_le hk hQ hL j
  rw [h0, sub_zero] at h
  have hN : 0 < ‖famVec L Q k j‖ := norm_pos_iff.2 (famVec_ne_zero hk hQ hL j)
  have hσ : Real.sqrt (1 / (10 ^ 6 * (k : ℝ))) < 1 := by
    rw [Real.sqrt_lt' one_pos]
    rw [div_lt_iff₀ (by positivity)]
    nlinarith
  nlinarith

set_option maxHeartbeats 1600000 in
/-- **The family's messenger at a detector it is aimed at, the far window.** As
`torus_family_aimed_obs` with `τ n̂_{j,i₀} = 18432`: the first window ends at
`T − T/(8900 k)`. -/
theorem torus_family_aimed_obs_far {κ : Type*} [Fintype κ] [DecidableEq κ]
    {C₀ : Matrix κ κ ℂ} {Q k τ : ℕ} (hk : 1 ≤ k) (hQ : 10 ^ 40 * k ^ 8 ≤ Q)
    (hL : L = 65536 * Q * k) (j : Fin 4) (sv : Fin 3 → ℕ)
    (hsv : ∀ l, 3 * sv l = 4 * τ * isoDir j l) (hτ : τ ≤ 6144) (i₀ : Fin 3)
    (hfull : τ * isoDir j i₀ = 18432) (hC : C₀.IsHermitian) (q : GenArena κ) :
    (∀ s, 0 ≤ s → s ≤ (τ : ℝ) * Q * k - (τ : ℝ) * Q * k / (8900 * k) →
        arenaObs (coincProj (Prod.fst : (Fin 3 → ZMod L) × (Fin 2 × Fin 2) → Fin 3 → ZMod L)
            (fun _ : κ => famSite L Q k sv) (torusNear L (fun _ => Real.pi / (20000 * k))))
          (prodRay (arenaKick (idxFreeU (latticeDiracHam_isHermitian (L := L) cliffordThree 2
            (famMu k)) s) (Projectivization.mk ℂ _ (famPacket_ne_zero hk hQ hL j)))
            (arenaKick (idxFreeU hC s) q)) ≤ 1 / (10 ^ 6 * k))
      ∧ ∀ s, (τ : ℝ) * Q * k - (τ : ℝ) * Q * k / (46000 * k) ≤ s →
        s ≤ (τ : ℝ) * Q * k + (τ : ℝ) * Q * k / (46000 * k) →
        1 - 1 / (10 ^ 6 * k) ≤
          arenaObs (coincProj (Prod.fst : (Fin 3 → ZMod L) × (Fin 2 × Fin 2) → Fin 3 → ZMod L)
            (fun _ : κ => famSite L Q k sv) (torusNear L (fun _ => Real.pi / (20000 * k))))
          (prodRay (arenaKick (idxFreeU (latticeDiracHam_isHermitian (L := L) cliffordThree 2
            (famMu k)) s) (Projectivization.mk ℂ _ (famPacket_ne_zero hk hQ hL j)))
            (arenaKick (idxFreeU hC s) q)) := by
  have hi₀ : 12288 ≤ τ * isoDir j i₀ := by omega
  have hk1 : (1 : ℝ) ≤ k := by exact_mod_cast hk
  have hk0 : (0 : ℝ) < k := by linarith
  have hQr : (10 : ℝ) ^ 40 * (k : ℝ) ^ 8 ≤ Q := by exact_mod_cast hQ
  have hk8 : (1 : ℝ) ≤ (k : ℝ) ^ 8 := one_le_pow₀ hk1
  have hQ0 : (0 : ℝ) < Q := lt_of_lt_of_le (by positivity) hQr
  have hQ1 : 1 ≤ Q := by
    have : 1 ≤ 10 ^ 40 * k ^ 8 := Nat.one_le_iff_ne_zero.2 (by positivity)
    omega
  have hLr : (L : ℝ) = 65536 * Q * k := by rw [hL]; push_cast; ring
  have hπ := Real.pi_lt_d2
  have hπ1 := Real.pi_gt_d2
  have hπ0 := Real.pi_pos
  have hτr : (τ : ℝ) ≤ 6144 := by exact_mod_cast hτ
  have hτ0 : (0 : ℝ) ≤ τ := Nat.cast_nonneg _
  have hi₀r : (12288 : ℝ) ≤ (τ : ℝ) * (isoDir j i₀ : ℝ) := by exact_mod_cast hi₀
  have hn3 := isoDir_cast_le j
  have hn0 : ∀ l, (0 : ℝ) ≤ isoDir j l := fun l => Nat.cast_nonneg _
  set T : ℝ := (τ : ℝ) * Q * k with hT
  have hT0 : 0 ≤ T := by positivity
  have hTpos : 0 < T := by
    have : (0 : ℝ) < τ := by
      by_contra h
      rw [not_lt] at h
      have : (τ : ℝ) = 0 := le_antisymm h hτ0
      rw [this] at hi₀r
      linarith
    positivity
  set εa : ℝ := Real.pi / (200000 * (k : ℝ) ^ 2) with hεa
  have hεa0 : 0 ≤ εa := by positivity
  have hεak : εa * k ≤ Real.pi / 200000 := by
    have e : εa * k = Real.pi / 200000 / k := by
      rw [hεa]
      field_simp
    rw [e]
    exact div_le_self (by positivity) hk1
  -- the box's angles at `T`, in absolute value
  have hA : ∀ l, Real.pi * τ * (isoDir j l : ℝ) / 24576 - εa
        ≤ |2 * Real.pi / L * groupVelD 2 (famMu k) (famMom k j) l| * T
      ∧ |2 * Real.pi / L * groupVelD 2 (famMu k) (famMom k j) l| * T
        ≤ Real.pi * τ * (isoDir j l : ℝ) / 24576 + εa := fun l => by
    have h := fam_angle_le hk hQ1 hL hτ j l
    have e : |2 * Real.pi / L * groupVelD 2 (famMu k) (famMom k j) l| * T
        = |2 * Real.pi / L * groupVelD 2 (famMu k) (famMom k j) l * T| := by
      rw [abs_mul (2 * Real.pi / L * groupVelD 2 (famMu k) (famMom k j) l) T,
        abs_of_nonneg hT0]
    rw [e]
    have hθ : 0 ≤ Real.pi * τ * (isoDir j l : ℝ) / 24576 := by positivity
    have h1 := (abs_le.1 h).1
    have h2 := abs_sub_abs_le_abs_sub
      (2 * Real.pi / L * groupVelD 2 (famMu k) (famMom k j) l * T)
      (Real.pi * τ * (isoDir j l : ℝ) / 24576)
    rw [abs_of_nonneg hθ] at h2
    exact ⟨by
      linarith [le_abs_self (2 * Real.pi / L * groupVelD 2 (famMu k) (famMom k j) l * T)],
      by linarith⟩
  have hθhi : ∀ l, Real.pi * τ * (isoDir j l : ℝ) / 24576 ≤ 3 * Real.pi / 4 := fun l => by
    have h1 : (τ : ℝ) * (isoDir j l : ℝ) ≤ 6144 * 3 :=
      mul_le_mul hτr (hn3 l) (hn0 l) (by norm_num)
    have := mul_le_mul_of_nonneg_left h1 hπ0.le
    linarith
  have hθlo : Real.pi / 2 ≤ Real.pi * τ * (isoDir j i₀ : ℝ) / 24576 := by
    have := mul_le_mul_of_nonneg_left hi₀r hπ0.le
    linarith
  -- the site
  have hsvr : ∀ l, (sv l : ℝ) = 4 * τ * (isoDir j l : ℝ) / 3 := fun l => by
    have h := hsv l
    have h' : (3 : ℝ) * sv l = 4 * τ * isoDir j l := by exact_mod_cast h
    linarith
  have hsite : ∀ l, (famSite L Q k sv l).val = sv l * Q * k := fun l => by
    refine ZMod.val_natCast_of_lt ?_
    have h1 : sv l ≤ 24576 := by
      have := hsv l
      have h2 : τ * isoDir j l ≤ 6144 * 3 := Nat.mul_le_mul hτ (isoDir_le j l)
      have h3 : 4 * τ * isoDir j l = 4 * (τ * isoDir j l) := by ring
      omega
    rw [hL]
    calc sv l * Q * k ≤ 24576 * Q * k := Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ h1)
      _ < 65536 * Q * k := by
        have : 0 < Q * k := Nat.mul_pos (by omega) (by omega)
        nlinarith
  have harg : ∀ l, 2 * Real.pi * ((famSite L Q k sv l).val : ℝ) / L
      = Real.pi * τ * (isoDir j l : ℝ) / 24576 := fun l => by
    rw [hsite, hLr]
    push_cast
    rw [hsvr]
    field_simp
    ring
  -- the widths
  have hδ0 : (0 : ℝ) ≤ Real.pi / (60000 * k) := by positivity
  have hδπ : Real.pi / (60000 * k) ≤ Real.pi := by
    rw [div_le_iff₀ (by positivity)]
    nlinarith
  have hδ1 : Real.pi / (60000 * k) ≤ 1 := by
    rw [div_le_iff₀ (by positivity)]
    nlinarith
  have hγ : Real.cos (Real.pi / (60000 * k)) < 1 := by
    have h1 := sq_div_four_le_one_sub_cos (δ := Real.pi / (60000 * k))
      (by rw [abs_of_pos (by positivity)]; exact hδ1)
    have h2 : 0 < (Real.pi / (60000 * k)) ^ 2 / 4 := by positivity
    linarith
  have hw2 : 2 * (Real.pi / (60000 * k)) ≤ Real.pi / (20000 * k) := by
    have e : 2 * (Real.pi / (60000 * k)) = Real.pi / (20000 * k) * (2 / 3) := by
      field_simp
      ring
    rw [e]
    have : 0 < Real.pi / (20000 * k) := by positivity
    linarith
  have hwπ : Real.pi / (20000 * k) + 2 * (Real.pi / (60000 * k)) ≤ Real.pi := by
    have a1 : Real.pi / (20000 * k) ≤ Real.pi / 20000 :=
      div_le_div_of_nonneg_left hπ0.le (by norm_num) (by linarith)
    have a2 : Real.pi / (60000 * k) ≤ Real.pi / 60000 :=
      div_le_div_of_nonneg_left hπ0.le (by norm_num) (by linarith)
    linarith
  have hεaδ : εa < Real.pi / (60000 * k) := by
    rw [hεa, div_lt_div_iff₀ (by positivity) (by positivity)]
    nlinarith
  have hwT : ∀ (D : ℝ), 0 < D → (T - (T - T / (D * k))) = T / (D * k) := fun D _ => by ring
  have hTk : ∀ (c D : ℝ), 0 < D → c * (T / (D * k)) = c * T / D / k := fun c D hD => by
    field_simp
  -- the tail
  have htc : T + T / (46000 * k) ≤ 7000 * Q * k := by
    have h1 : T / (46000 * k) ≤ T := div_le_self hT0 (by nlinarith)
    have h2 : T ≤ 6144 * Q * k := by
      rw [hT]
      have := mul_le_mul_of_nonneg_right hτr (by positivity : (0 : ℝ) ≤ Q * k)
      linarith [show (τ : ℝ) * Q * k = τ * (Q * k) by ring,
        show (6144 : ℝ) * Q * k = 6144 * (Q * k) by ring]
    have h3 : T / (46000 * k) ≤ 6144 * Q * k / 46000 := by
      rw [div_le_div_iff₀ (by positivity) (by norm_num)]
      nlinarith [mul_le_mul_of_nonneg_right h2 (by norm_num : (0 : ℝ) ≤ 46000)]
    nlinarith
  have hθ3 : Real.pi * τ * (isoDir j i₀ : ℝ) / 24576 = 3 * Real.pi / 4 := by
    have h3 : (τ : ℝ) * (isoDir j i₀ : ℝ) = 18432 := by exact_mod_cast hfull
    rw [mul_assoc, h3]
    ring
  exact torus_aimed_gate_obs cliffordThree chartSpinor_fixed
    star_chartSpinor_dotProduct (famMu_pos hk) hC (fastLo Q j)
    (Nw := fun _ => famN k) (fun _ => by unfold famN; positivity)
    (fun _ => famN_lt hk hQ hL) (famMom k j)
    (wk := fun _ => (famN k : ℕ) * (2 * Real.pi / L)) (fun _ => by positivity)
    (abs_angleZD_window_le (fastLo Q j) (famMom k j)
      (fun l => famMom_eq_angle hk hQ1 hL j l) (famN k))
    (famPacket_ne_zero hk hQ hL j) q
    (famSite L Q k sv)
    (w := fun _ => Real.pi / (20000 * k)) (δ := fun _ => Real.pi / (60000 * k))
    (fun _ => hδ0) (fun _ => hγ)
    (fun _ => hw2)
    (fun _ => hwπ)
    (ε := 1 / (10 ^ 6 * k)) (ta := T - T / (8900 * k)) (tb := T - T / (46000 * k))
    (tc := T + T / (46000 * k)) (T := T)
    (fun l => by
      have h := (hA l)
      rw [harg l]
      have hd : |Real.pi * τ * (isoDir j l : ℝ) / 24576
          - 2 * Real.pi / L * groupVelD 2 (famMu k) (famMom k j) l * T| ≤ εa := by
        have := fam_angle_le hk hQ1 hL hτ j l
        rw [abs_sub_comm]
        exact this
      rw [← Real.cos_abs (Real.pi * τ * (isoDir j l : ℝ) / 24576 - _)]
      exact Real.cos_lt_cos_of_nonneg_of_le_pi (abs_nonneg _) hδπ (lt_of_le_of_lt hd hεaδ))
    (flatTailD_fam_le hk hQ hL (by positivity) htc)
    (by
      have : T / (8900 * k) ≤ T := div_le_self hT0 (by nlinarith)
      linarith)
    (by
      have : T / (46000 * k) ≤ T / (8900 * k) :=
        div_le_div_of_nonneg_left hT0 (by positivity) (by nlinarith)
      linarith)
    (by
      have : 0 ≤ T / (46000 * k) := by positivity
      linarith)
    (by
      have : 0 ≤ T / (46000 * k) := by positivity
      linarith)
    (i₀ := i₀)
    (by
      rw [hwT 8900 (by norm_num)]
      have h := (hA i₀).1
      have e : |2 * Real.pi / L * groupVelD 2 (famMu k) (famMom k j) i₀| * (T / (8900 * k))
          = |2 * Real.pi / L * groupVelD 2 (famMu k) (famMom k j) i₀| * T / 8900 / k := by
        field_simp
      have e2 : Real.pi / (20000 * k) + 2 * (Real.pi / (60000 * k))
          = Real.pi / 12000 / k := by
        field_simp
        ring
      rw [e, e2, div_lt_div_iff_of_pos_right hk0]
      have h3 : εa ≤ Real.pi / 200000 := by
        have := hεak
        nlinarith
      linarith)
    (by
      have h := (hA i₀).2
      have h2 := hθhi i₀
      have e2 : Real.pi / (20000 * k) + 2 * (Real.pi / (60000 * k)) ≤ Real.pi / 12000 := by
        have : Real.pi / (20000 * k) + 2 * (Real.pi / (60000 * k))
            = Real.pi / 12000 / k := by
          field_simp
          ring
        rw [this]
        exact div_le_self (by positivity) hk1
      have h3 : εa ≤ Real.pi / 200000 := by
        have := hεak
        nlinarith
      linarith)
    (fun l => by
      rw [hwT 46000 (by norm_num)]
      have h := (hA l).2
      have h2 := hθhi l
      have e : |2 * Real.pi / L * groupVelD 2 (famMu k) (famMom k j) l| * (T / (46000 * k))
          = |2 * Real.pi / L * groupVelD 2 (famMu k) (famMom k j) l| * T / 46000 / k := by
        field_simp
      have e2 : Real.pi / (20000 * k) - 2 * (Real.pi / (60000 * k))
          = Real.pi / 60000 / k := by
        field_simp
        ring
      rw [e, e2, div_le_div_iff_of_pos_right hk0]
      have h3 : εa ≤ Real.pi / 200000 := by
        have := hεak
        nlinarith
      linarith)
    (fun l => by
      have e0 : T + T / (46000 * k) - T = T / (46000 * k) := by ring
      rw [e0]
      have h := (hA l).2
      have h2 := hθhi l
      have e : |2 * Real.pi / L * groupVelD 2 (famMu k) (famMom k j) l| * (T / (46000 * k))
          = |2 * Real.pi / L * groupVelD 2 (famMu k) (famMom k j) l| * T / 46000 / k := by
        field_simp
      have e2 : Real.pi / (20000 * k) - 2 * (Real.pi / (60000 * k))
          = Real.pi / 60000 / k := by
        field_simp
        ring
      rw [e, e2, div_le_div_iff_of_pos_right hk0]
      have h3 : εa ≤ Real.pi / 200000 := by
        have := hεak
        nlinarith
      linarith)

end Family

/-! ### What reaches the detector -/

section Reach

variable {L : ℕ} [NeZero L]

open Classical in
set_option maxHeartbeats 800000 in
/-- ★★★ **Nothing confined to the source box reaches the detector before the cone does.** For
every vector inside the source box, whatever it is, and every flow time
`s ≤ (6144 Q k − Q)(1 − 1/(1000 k))`, the detector's projector has expectation at most
`1000 k/Q` along the orbit of the family's carrier. The bound is the cone's
(`norm_siteSetProj_torus_propagator_le` along the first axis with `λ = 1/(1000 k)`): the box
is within `Q` sites of the origin on the first axis, the detector at least `24576 Q k − 2 Q`
sites from it. -/
theorem famCone_arenaObs_le {Q k : ℕ} (hk : 1 ≤ k) (hQ : 10 ^ 40 * k ^ 8 ≤ Q)
    (hL : L = 65536 * Q * k) {s : ℝ} (hs0 : 0 ≤ s)
    (hs : s ≤ (6144 * (Q : ℝ) * k - Q) * (1 - 1 / (1000 * k)))
    {v : EuclideanSpace ℂ ((Fin 3 → ZMod L) × (Fin 2 × Fin 2))} (hv : v ≠ 0)
    (hPv : Matrix.toEuclideanLin (famSrcProj L k) v = v) :
    arenaObs (famDetProj L Q k)
        (arenaKick (idxFreeU (latticeDiracHam_isHermitian (L := L) cliffordThree 2 (famMu k)) s)
          (Projectivization.mk ℂ v hv)) ≤ 1000 * k / Q := by
  have hk1 : (1 : ℝ) ≤ k := by exact_mod_cast hk
  have hk0 : (0 : ℝ) < k := by linarith
  have hQr : (10 : ℝ) ^ 40 * (k : ℝ) ^ 8 ≤ Q := by exact_mod_cast hQ
  have hk8 : (1 : ℝ) ≤ (k : ℝ) ^ 8 := one_le_pow₀ hk1
  have hk18 : (k : ℝ) ≤ (k : ℝ) ^ 8 := by
    have := pow_le_pow_right₀ hk1 (show 1 ≤ 8 by norm_num)
    simpa using this
  have hQ0 : (0 : ℝ) < Q := lt_of_lt_of_le (by positivity) hQr
  have hQ1 : 1 ≤ Q := by
    have : 1 ≤ 10 ^ 40 * k ^ 8 := Nat.one_le_iff_ne_zero.2 (by positivity)
    omega
  have hLr : (L : ℝ) = 65536 * Q * k := by rw [hL]; push_cast; ring
  have hπ0 := Real.pi_pos
  set lam : ℝ := 1 / (1000 * (k : ℝ)) with hlamdef
  have hlam0 : 0 ≤ lam := by positivity
  have hlam1 : lam ≤ 1 / 1000 := by
    rw [hlamdef]
    exact div_le_div_of_nonneg_left (by norm_num) (by norm_num) (by nlinarith)
  have hn : ∀ i, 0 ≤ (Pi.single (0 : Fin 3) (1 : ℝ) : Fin 3 → ℝ) i := fun i => by
    rw [Pi.single_apply]
    split_ifs <;> norm_num
  have hn1 : ∑ i, (Pi.single (0 : Fin 3) (1 : ℝ) : Fin 3 → ℝ) i ^ 2 ≤ 1 := by
    simp [Pi.single_apply]
  have hX : ∀ x ∈ (↑(famSourceBox L k) : Set (Fin 3 → ZMod L)),
      coordWeight L (Pi.single (0 : Fin 3) (1 : ℝ)) x ≤ Q := fun x hx => by
    rw [coordWeight_single_zero]
    have hx' : x ∈ torusArcBox L (fun _ => (0 : ℝ)) (fun _ => Real.pi / (60000 * k)) := hx
    have h0 := ringDist0_le_of_mem_ringArc_zero (by positivity) ((mem_torusArcBox.1 hx') 0)
    have e : (L : ℝ) * (Real.pi / (60000 * k)) / (2 * Real.pi) = 65536 / 120000 * Q := by
      rw [hLr]
      field_simp
      ring
    rw [e] at h0
    linarith
  have hval : (famSite L Q k (![24576, 0, 0] : Fin 3 → ℕ) 0).val = 24576 * Q * k := by
    show ((((![24576, 0, 0] : Fin 3 → ℕ) 0 * Q * k : ℕ)) : ZMod L).val = _
    rw [Matrix.cons_val_zero]
    refine ZMod.val_natCast_of_lt ?_
    rw [hL]
    have : 0 < Q * k := Nat.mul_pos (by omega) (by omega)
    nlinarith
  have hY : ∀ y ∈ (↑(famDetectorSites L Q k) : Set (Fin 3 → ZMod L)),
      (Q : ℝ) + (24576 * Q * k - 3 * Q)
        ≤ coordWeight L (Pi.single (0 : Fin 3) (1 : ℝ)) y := fun y hy => by
    rw [coordWeight_single_zero]
    have hy' : y ∈ Finset.univ.filter fun s =>
        torusNear L (fun _ => Real.pi / (20000 * k)) s
          (famSite L Q k (![24576, 0, 0] : Fin 3 → ℕ)) := hy
    have hnear := (Finset.mem_filter.1 hy').2 0
    have hw1 : Real.pi / (20000 * k) ≤ Real.pi / 20000 :=
      div_le_div_of_nonneg_left hπ0.le (by norm_num) (by nlinarith)
    have h0 := le_ringDist0_of_ringNear (L := L) (φ := 3 * Real.pi / 4)
      (w := Real.pi / (20000 * k)) (by positivity) (by linarith) (by linarith)
      (by
        rw [hval, hLr]
        push_cast
        field_simp
        ring) hnear
    have e : (L : ℝ) * (3 * Real.pi / 4 - Real.pi / (20000 * k)) / (2 * Real.pi)
        = 24576 * Q * k - 65536 / 40000 * Q := by
      rw [hLr]
      field_simp
      ring
    rw [e] at h0
    linarith
  have hamp := projAmp_le_norm_of_fixed (famDetProj_isHermitian Q k) (famDetProj_mul_self Q k)
    (idxFreeU (latticeDiracHam_isHermitian (L := L) cliffordThree 2 (famMu k)) s) hv hPv
  rw [idxFreeU_val] at hamp
  have hcone := norm_siteSetProj_torus_propagator_le (L := L) cliffordThree 2 (famMu k)
    hn hn1 hlam0 hs0 hX hY
  have hsinh := sinh_le_div_one_sub hlam0 (by linarith)
  have h1 : Real.sinh lam * s
      ≤ lam / (1 - lam) * ((6144 * (Q : ℝ) * k - Q) * (1 - lam)) :=
    mul_le_mul hsinh hs hs0 (div_nonneg hlam0 (by linarith))
  have e1 : lam / (1 - lam) * ((6144 * (Q : ℝ) * k - Q) * (1 - lam))
      = lam * (6144 * (Q : ℝ) * k - Q) := by
    have : (1 : ℝ) - lam ≠ 0 := by linarith
    field_simp
  rw [e1] at h1
  have hexp : -lam * (24576 * (Q : ℝ) * k - 3 * Q) + 2 * |(2 : ℝ)| * Real.sinh lam * s
      ≤ -((Q : ℝ) / (1000 * k)) := by
    rw [abs_of_pos (by norm_num : (0 : ℝ) < 2)]
    have e2 : lam * Q = (Q : ℝ) / (1000 * k) := by
      rw [hlamdef]
      ring
    nlinarith
  have hc : ‖famDetProj L Q k
      * exp (s • ((-Complex.I) • latticeDiracHam (L := L) (fun i : Fin 3 => pauli 0 ⊗ₖ pauli i)
        (pauli 2 ⊗ₖ (1 : Matrix (Fin 2) (Fin 2) ℂ)) 2 (famMu k)))
      * famSrcProj L k‖ ≤ 1000 * k / Q := by
    unfold famDetProj famSrcProj
    refine hcone.trans ((Real.exp_le_exp.2 hexp).trans ?_)
    refine (exp_neg_le_one_div (by positivity)).trans (le_of_eq ?_)
    field_simp
  have hc1 : 1000 * (k : ℝ) / Q ≤ 1 := by
    rw [div_le_one hQ0]
    nlinarith
  have hc0 : (0 : ℝ) ≤ 1000 * k / Q := by positivity
  have ha0 := projAmp_nonneg (famDetProj L Q k)
    (arenaKick (idxFreeU (latticeDiracHam_isHermitian (L := L) cliffordThree 2 (famMu k)) s)
      (Projectivization.mk ℂ v hv))
  rw [← projAmp_sq (famDetProj_isHermitian Q k) (famDetProj_mul_self Q k)]
  have := hamp.trans hc
  nlinarith

set_option maxHeartbeats 1600000 in
/-- ★★ **The cut messenger at the detector.** The family's messenger `0` cut down to the
source box: the detector's projector has expectation at most `5/(10⁶ k)` up to
`6144 Q k − (1536/2225) Q` and at least `99/100` on
`[6144 Q k − (384/2875) Q, 6144 Q k + (384/2875) Q]`. -/
theorem famCut_arenaObs {Q k : ℕ} (hk : 1 ≤ k) (hQ : 10 ^ 40 * k ^ 8 ≤ Q)
    (hL : L = 65536 * Q * k) :
    (∀ s, 0 ≤ s → s ≤ 6144 * (Q : ℝ) * k - 1536 / 2225 * Q →
        arenaObs (famDetProj L Q k)
          (arenaKick (idxFreeU (latticeDiracHam_isHermitian (L := L) cliffordThree 2 (famMu k))
            s) (Projectivization.mk ℂ (famCutVec L Q k 0) (famCutVec_ne_zero hk hQ hL 0)))
          ≤ 5 / (10 ^ 6 * (k : ℝ)))
      ∧ ∀ s, 6144 * (Q : ℝ) * k - 384 / 2875 * Q ≤ s → s ≤ 6144 * (Q : ℝ) * k + 384 / 2875 * Q →
        99 / 100 ≤ arenaObs (famDetProj L Q k)
          (arenaKick (idxFreeU (latticeDiracHam_isHermitian (L := L) cliffordThree 2 (famMu k))
            s) (Projectivization.mk ℂ (famCutVec L Q k 0) (famCutVec_ne_zero hk hQ hL 0))) := by
  have hk1 : (1 : ℝ) ≤ k := by exact_mod_cast hk
  have hk0 : (0 : ℝ) < k := by linarith
  have hQr : (10 : ℝ) ^ 40 * (k : ℝ) ^ 8 ≤ Q := by exact_mod_cast hQ
  have hQ0 : (0 : ℝ) < Q := lt_of_lt_of_le (by positivity) hQr
  obtain ⟨hlo, hhi⟩ := torus_family_aimed_obs_far (τ := 6144) hk hQ hL 0
    (![24576, 0, 0] : Fin 3 → ℕ) (fun l => by fin_cases l <;> decide) le_rfl 0 (by decide)
    (Matrix.isHermitian_zero : (0 : Matrix (Fin 2) (Fin 2) ℂ).IsHermitian)
    (Projectivization.mk ℂ tickClockVec tickClockVec_ne_zero)
  simp only [Nat.cast_ofNat, arenaObs_famGate_prodRay] at hlo hhi
  have eD : 6144 * (Q : ℝ) * k / (8900 * k) = 1536 / 2225 * Q := by
    field_simp
    ring
  have eW : 6144 * (Q : ℝ) * k / (46000 * k) = 384 / 2875 * Q := by
    field_simp
    ring
  rw [eD] at hlo
  rw [eW] at hhi
  set σ : ℝ := Real.sqrt (1 / (10 ^ 6 * (k : ℝ))) with hσdef
  have hσ0 : 0 ≤ σ := Real.sqrt_nonneg _
  have hσsq : σ ^ 2 = 1 / (10 ^ 6 * (k : ℝ)) := Real.sq_sqrt (by positivity)
  have hε1 : 1 / (10 ^ 6 * (k : ℝ)) ≤ 1 / 10 ^ 6 :=
    div_le_div_of_nonneg_left (by norm_num) (by norm_num) (by nlinarith)
  have hσ1 : σ ≤ 1 / 1000 := Real.sqrt_le_iff.2 ⟨by norm_num, by linarith⟩
  have key : ∀ s : ℝ,
      projAmp (famDetProj L Q k)
          (arenaKick (idxFreeU (latticeDiracHam_isHermitian (L := L) cliffordThree 2
            (famMu k)) s) (Projectivization.mk ℂ (famVec L Q k 0) (famVec_ne_zero hk hQ hL 0)))
          - σ
        ≤ projAmp (famDetProj L Q k)
          (arenaKick (idxFreeU (latticeDiracHam_isHermitian (L := L) cliffordThree 2
            (famMu k)) s)
            (Projectivization.mk ℂ (famCutVec L Q k 0) (famCutVec_ne_zero hk hQ hL 0)))
      ∧ projAmp (famDetProj L Q k)
          (arenaKick (idxFreeU (latticeDiracHam_isHermitian (L := L) cliffordThree 2
            (famMu k)) s)
            (Projectivization.mk ℂ (famCutVec L Q k 0) (famCutVec_ne_zero hk hQ hL 0)))
          * (1 - σ)
        ≤ projAmp (famDetProj L Q k)
          (arenaKick (idxFreeU (latticeDiracHam_isHermitian (L := L) cliffordThree 2
            (famMu k)) s) (Projectivization.mk ℂ (famVec L Q k 0) (famVec_ne_zero hk hQ hL 0)))
          + σ := fun s =>
    projAmp_cut_bounds (famDetProj_isHermitian Q k) (famDetProj_mul_self Q k)
      (norm_famDetProj_le Q k) (norm_famSrcProj_le k) _ (famVec_ne_zero hk hQ hL 0)
      (famCutVec_ne_zero hk hQ hL 0) (norm_famVec_sub_famCutVec_le hk hQ hL 0)
  refine ⟨fun s h0 h1 => ?_, fun s h0 h1 => ?_⟩
  · have hfull := hlo s h0 h1
    have ha : projAmp (famDetProj L Q k)
        (arenaKick (idxFreeU (latticeDiracHam_isHermitian (L := L) cliffordThree 2
          (famMu k)) s) (Projectivization.mk ℂ (famVec L Q k 0) (famVec_ne_zero hk hQ hL 0)))
        ≤ σ := projAmp_le_of_le_sq hσ0 (by rw [hσsq]; exact hfull)
    have hb := (key s).2
    have hb0 := projAmp_nonneg (famDetProj L Q k)
      (arenaKick (idxFreeU (latticeDiracHam_isHermitian (L := L) cliffordThree 2
        (famMu k)) s)
        (Projectivization.mk ℂ (famCutVec L Q k 0) (famCutVec_ne_zero hk hQ hL 0)))
    rw [← projAmp_sq (famDetProj_isHermitian Q k) (famDetProj_mul_self Q k)]
    set b := projAmp (famDetProj L Q k)
      (arenaKick (idxFreeU (latticeDiracHam_isHermitian (L := L) cliffordThree 2
        (famMu k)) s)
        (Projectivization.mk ℂ (famCutVec L Q k 0) (famCutVec_ne_zero hk hQ hL 0))) with hbdef
    have h9 : b * 999 ≤ 2000 * σ := by nlinarith [mul_nonneg hb0 (sub_nonneg.2 hσ1)]
    have h10 := mul_self_le_mul_self (by positivity) h9
    have e5 : (5 : ℝ) / (10 ^ 6 * (k : ℝ)) = 5 * σ ^ 2 := by
      rw [hσsq]
      ring
    rw [e5]
    nlinarith [sq_nonneg σ]
  · have hfull := hhi s h0 h1
    have ha : (999 / 1000 : ℝ) ≤ projAmp (famDetProj L Q k)
        (arenaKick (idxFreeU (latticeDiracHam_isHermitian (L := L) cliffordThree 2
          (famMu k)) s) (Projectivization.mk ℂ (famVec L Q k 0) (famVec_ne_zero hk hQ hL 0))) :=
      le_projAmp_of_sq_le (by
        have h2 : (999 / 1000 : ℝ) ^ 2 ≤ 1 - 1 / 10 ^ 6 := by norm_num
        exact le_trans (by linarith) hfull)
    have hb := (key s).1
    rw [← projAmp_sq (famDetProj_isHermitian Q k) (famDetProj_mul_self Q k)]
    nlinarith

end Reach

/-! ### The record -/

section Record

variable {L : ℕ} [NeZero L]

/-- The messenger with a one-level detector. -/
abbrev DetIdx (L : ℕ) : Type := ((Fin 3 → ZMod L) × (Fin 2 × Fin 2)) × Fin 1

/-- **The pointer's displacement is the accumulated expectation of the detector's projector
along the messenger's own orbit.** -/
theorem freeShift_famGate_prodRay (Q k : ℕ) (g : ℝ)
    (p : GenArena ((Fin 3 → ZMod L) × (Fin 2 × Fin 2))) (q : GenArena (Fin 1)) (u : ℝ) :
    freeShift (compositeH_isHermitian
        (latticeDiracHam_isHermitian (L := L) cliffordThree 2 (famMu k))
        (Matrix.isHermitian_zero : (0 : Matrix (Fin 1) (Fin 1) ℂ).IsHermitian))
      (coincProj (Prod.fst : (Fin 3 → ZMod L) × (Fin 2 × Fin 2) → Fin 3 → ZMod L)
        (fun _ : Fin 1 => famSite L Q k (![24576, 0, 0] : Fin 3 → ℕ))
        (torusNear L (fun _ => Real.pi / (20000 * k)))) (-g) (prodRay p q) u
      = 2 * g * ∫ s in (0 : ℝ)..u, arenaObs (famDetProj L Q k)
          (arenaKick (idxFreeU (latticeDiracHam_isHermitian (L := L) cliffordThree 2 (famMu k))
            s) p) := by
  rw [freeShift_prodRay (latticeDiracHam_isHermitian (L := L) cliffordThree 2 (famMu k))
    (Matrix.isHermitian_zero : (0 : Matrix (Fin 1) (Fin 1) ℂ).IsHermitian), coincShift]
  simp only [arenaObs_famGate_prodRay]
  ring

set_option synthInstance.maxSize 4096 in
/-- **The tick readout of the messenger and its detector, with a detector pointer and a
timer.** Pointer `0` is the arena's own and is coupled to nothing; pointer `1` is the
detector's, on the projector "the messenger is within `π/(20000 k)` of the detector on every
axis" with the strength `575/(1152 Q)`; pointer `2` is the timer, driven by the constant `1`
through the window `arcWindow (1/12) (1/10) (1/24)` of the detector pointer's angle at the
rate `200/Q`. -/
def coneReadout (L : ℕ) (Q k : ℕ) {N : ℕ} (e : DetIdx L ≃ Fin (N + 1)) :=
  stampReadout
    (contMDiff_sectorEnergy (contMDiff_schrodingerHamiltonian (m := ∞)
      (Matrix.reindex e e (compositeH (latticeDiracHam (L := L) (fun i : Fin 3 => pauli 0 ⊗ₖ pauli
          i)
        (pauli 2 ⊗ₖ (1 : Matrix (Fin 2) (Fin 2) ℂ)) 2 (famMu k))
        (0 : Matrix (Fin 1) (Fin 1) ℂ)))))
    (contMDiff_sectorEnergy (contMDiff_schrodingerHamiltonian (m := ∞)
      (Matrix.reindex e e (coincProj (Prod.fst : (Fin 3 → ZMod L) × (Fin 2 × Fin 2) → Fin 3 → ZMod
          L)
        (fun _ : Fin 1 => famSite L Q k (![24576, 0, 0] : Fin 3 → ℕ))
        (torusNear L (fun _ => Real.pi / (20000 * k)))))))
    (contMDiff_const :
      ContMDiff 𝓘(ℝ, ArenaModel N) 𝓘(ℝ, ℝ) ∞ fun _ : KSigma (N + 1) => (1 : ℝ))
    (scaledTrainF_periodic (575 / (1152 * (Q : ℝ)))) (contDiff_scaledTrainF (575 / (1152 * (Q :
        ℝ))))
    (scaledTrainF_periodic (-(200 / (Q : ℝ)))) (contDiff_scaledTrainF (-(200 / (Q : ℝ))))
    (arcWindow_periodic (1 / 12) (1 / 10) (1 / 24)) (contDiff_arcWindow (1 / 12) (1 / 10) (1 / 24))

/-- **A prepared start**: the ray `P` of the messenger and the detector, the three pointers at
`1/12` on the fibre `0`. -/
def coneStart {N : ℕ} (e : DetIdx L ≃ Fin (N + 1)) (P : GenArena (DetIdx L)) : TriSigma N :=
  (((idxArenaEquiv e P, ((((1 / 12 : ℝ) : ℝ) : AddCircle (1 : ℝ)), (0 : AddCircle (1 : ℝ)))),
    ((((1 / 12 : ℝ) : ℝ) : AddCircle (1 : ℝ)), (0 : AddCircle (1 : ℝ)))),
    ((((1 / 12 : ℝ) : ℝ) : AddCircle (1 : ℝ)), (0 : AddCircle (1 : ℝ))))

/-- **Both ends of the record's window are at the cone's rate.** The detector is
`24576 Q k` sites from the origin; over either end of the window
`[(6144 Q k − Q)(1 − 1/(1000 k)), 6144 Q k + (384/2875) Q + (192/14375) Q]` that distance is
within `1/(200 k)` of `2 · 2`. -/
theorem famConeWindow_rate {Q k : ℕ} (hk : 1 ≤ k) (hQ : 1 ≤ Q) :
    |24576 * (Q : ℝ) * k / ((6144 * (Q : ℝ) * k - Q) * (1 - 1 / (1000 * k))) - 2 * 2| ≤ 1 / (200 *
        (k : ℝ))
      ∧ |24576 * (Q : ℝ) * k / (6144 * (Q : ℝ) * k + 384 / 2875 * Q + 192 / 14375 * Q) - 2 * 2| ≤ 1
          / (200 * (k : ℝ)) := by
  have hk1 : (1 : ℝ) ≤ k := by exact_mod_cast hk
  have hk0 : (0 : ℝ) < k := by linarith
  have hQ1 : (1 : ℝ) ≤ Q := by exact_mod_cast hQ
  have hQ0 : (0 : ℝ) < Q := by linarith
  have hQk : (Q : ℝ) ≤ Q * k := by nlinarith
  have hlam : 1 / (1000 * (k : ℝ)) ≤ 1 / 1000 :=
    div_le_div_of_nonneg_left (by norm_num) (by norm_num) (by nlinarith)
  have hl0 : (0 : ℝ) < 1 / (1000 * (k : ℝ)) := by positivity
  refine ⟨?_, ?_⟩
  · set T0 : ℝ := ((6144 * (Q : ℝ) * k - Q) * (1 - 1 / (1000 * k))) with hT0
    have e6 : 6144 * (Q : ℝ) * k * (1 / (1000 * (k : ℝ))) = 6144 / 1000 * Q := by
      field_simp
    have ex : T0 = 6144 * (Q : ℝ) * k - Q - 6144 / 1000 * Q + Q * (1 / (1000 * (k : ℝ))) := by
      rw [hT0]
      linear_combination (-1 : ℝ) * e6
    have hq0 : 0 ≤ (Q : ℝ) * (1 / (1000 * (k : ℝ))) := mul_nonneg hQ0.le hl0.le
    have hq1 : (Q : ℝ) * (1 / (1000 * (k : ℝ))) ≤ Q * (1 / 1000) :=
      mul_le_mul_of_nonneg_left hlam hQ0.le
    have hlo : 6136 * (Q : ℝ) * k ≤ T0 := by
      rw [ex]
      nlinarith
    have hdiff : 6144 * (Q : ℝ) * k - T0 ≤ 72 / 10 * Q := by
      rw [ex]
      linarith
    have hdiff0 : 0 ≤ 6144 * (Q : ℝ) * k - T0 := by
      rw [ex]
      linarith
    have hT0pos : 0 < T0 := lt_of_lt_of_le (by positivity) hlo
    have e : 24576 * (Q : ℝ) * k / T0 - 2 * 2 = 4 * (6144 * (Q : ℝ) * k - T0) / T0 := by
      field_simp
      ring
    rw [e, abs_of_nonneg (div_nonneg (by linarith) hT0pos.le), div_le_iff₀ hT0pos]
    have h5 : 1 / (200 * (k : ℝ)) * (6136 * (Q : ℝ) * k) ≤ 1 / (200 * (k : ℝ)) * T0 :=
      mul_le_mul_of_nonneg_left hlo (by positivity)
    have e5 : 1 / (200 * (k : ℝ)) * (6136 * (Q : ℝ) * k) = 6136 / 200 * Q := by
      field_simp
    rw [e5] at h5
    linarith
  · set TD : ℝ := (6144 * (Q : ℝ) * k + 384 / 2875 * Q + 192 / 14375 * Q) with hTD
    have hlo : 6144 * (Q : ℝ) * k ≤ TD := by
      rw [hTD]
      nlinarith
    have hdiff : TD - 6144 * (Q : ℝ) * k ≤ Q := by
      rw [hTD]
      nlinarith
    have hTDpos : 0 < TD := lt_of_lt_of_le (by positivity) hlo
    have e : 24576 * (Q : ℝ) * k / TD - 2 * 2 = -(4 * (TD - 6144 * (Q : ℝ) * k) / TD) := by
      field_simp
      ring
    rw [e, abs_neg, abs_of_nonneg (div_nonneg (by linarith) hTDpos.le), div_le_iff₀ hTDpos]
    have h5 : 1 / (200 * (k : ℝ)) * (6144 * (Q : ℝ) * k) ≤ 1 / (200 * (k : ℝ)) * TD :=
      mul_le_mul_of_nonneg_left hlo (by positivity)
    have e5 : 1 / (200 * (k : ℝ)) * (6144 * (Q : ℝ) * k) = 6144 / 200 * Q := by
      field_simp
    rw [e5] at h5
    linarith

set_option maxHeartbeats 3200000 in
set_option synthInstance.maxSize 4096 in
/-- ★★★ **The record of a confined messenger: not before the cone, and then it is there.**
The family's carrier with a one-level detector `24576 Q k` sites from the origin, a detector
pointer and a timer, one energy. Write `t₀ = (6144 Q k − Q)(1 − 1/(1000 k))` and
`t₁ = 6144 Q k + (384/2875) Q + (192/14375) Q`.

1. *No preparation confined to the source box is recorded before `t₀`.* For every vector `v`
   inside the box, whatever it is: in the run from the prepared start with the ray of `v`,
   "the detector pointer has counted `0` at `t₀`" is a recorded fact.
2. *Both ends of the window are at the cone's rate.* The detector's distance `24576 Q k` over
   `t₀`, and over `t₁`, is within `1/(200 k)` of `2 · 2`, the rate `2 J` of
   `torus_family_round_cone`.
3. *The cut messenger is recorded by `t₁`.* There are open sets `U`, `V` of starts of the whole
   arena, around the preparation with the family's messenger cut down to the box and around
   the preparation with the family's messenger sent along the second axis, such that for every
   `z ∈ U` and `z' ∈ V`: a record arrives at the detector pointer in the run from `z` and not
   in the run from `z'`, in the window `[t₀, t₁]`; and at `t₁` the timer has counted `c` in the
   run from `z` and `c'` in the run from `z'`, both recorded facts, with `c < c'`.
 -/
theorem torus_confined_messenger_record {Q k : ℕ} (hk : 1 ≤ k) (hQ : 10 ^ 40 * k ^ 8 ≤ Q)
    (hL : L = 65536 * Q * k) {N : ℕ} (e : DetIdx L ≃ Fin (N + 1)) (q : GenArena (Fin 1)) :
    (∀ (v : EuclideanSpace ℂ ((Fin 3 → ZMod L) × (Fin 2 × Fin 2))) (hv : v ≠ 0),
        Matrix.toEuclideanLin (famSrcProj L k) v = v →
        coneStart e (prodRay (Projectivization.mk ℂ v hv) q)
          ∈ (coneReadout L Q k e).semantics.event
            (TickReadout.startFact (1 : Fin 3)
              ((6144 * (Q : ℝ) * k - Q) * (1 - 1 / (1000 * k))) 0))
      ∧ |24576 * (Q : ℝ) * k / ((6144 * (Q : ℝ) * k - Q) * (1 - 1 / (1000 * k))) - 2 * 2| ≤ 1 /
          (200 * (k : ℝ))
      ∧ |24576 * (Q : ℝ) * k / (6144 * (Q : ℝ) * k + 384 / 2875 * Q + 192 / 14375 * Q) - 2 * 2| ≤ 1
          / (200 * (k : ℝ))
      ∧ ∃ U V : Set (TriSigma N), IsOpen U ∧ IsOpen V
        ∧ (coneStart e (prodRay (Projectivization.mk ℂ (famCutVec L Q k 0) (famCutVec_ne_zero hk hQ
            hL 0)) q)) ∈ U
        ∧ (coneStart e (prodRay (Projectivization.mk ℂ (famVec L Q k 1) (famVec_ne_zero hk hQ hL
            1)) q)) ∈ V
        ∧ ∀ z ∈ U, ∀ z' ∈ V,
          (coneReadout L Q k e).RecordArrives (1 : Fin 3) z z'
            ((6144 * (Q : ℝ) * k - Q) * (1 - 1 / (1000 * k)))
            (6144 * (Q : ℝ) * k + 384 / 2875 * Q + 192 / 14375 * Q)
          ∧ ∃ c c' : ℕ,
            z ∈ (coneReadout L Q k e).semantics.event
                (TickReadout.startFact (2 : Fin 3)
                  (6144 * (Q : ℝ) * k + 384 / 2875 * Q + 192 / 14375 * Q) c)
            ∧ z' ∈ (coneReadout L Q k e).semantics.event
                (TickReadout.startFact (2 : Fin 3)
                  (6144 * (Q : ℝ) * k + 384 / 2875 * Q + 192 / 14375 * Q) c')
            ∧ c < c' := by
  have hk1 : (1 : ℝ) ≤ k := by exact_mod_cast hk
  have hk0 : (0 : ℝ) < k := by linarith
  have hQr : (10 : ℝ) ^ 40 * (k : ℝ) ^ 8 ≤ Q := by exact_mod_cast hQ
  have hk28 : (k : ℝ) ^ 2 ≤ (k : ℝ) ^ 8 := pow_le_pow_right₀ hk1 (by norm_num)
  have hk2 : (1 : ℝ) ≤ (k : ℝ) ^ 2 := one_le_pow₀ hk1
  have hQ0 : (0 : ℝ) < Q := lt_of_lt_of_le (by positivity) hQr
  have hQk : (0 : ℝ) < Q * k := by positivity
  have hQle : (Q : ℝ) ≤ Q * k := by nlinarith
  have hQ1 : 1 ≤ Q := by
    have : 1 ≤ 10 ^ 40 * k ^ 8 := Nat.one_le_iff_ne_zero.2 (by positivity)
    omega
  have hrate := famConeWindow_rate hk hQ1
  have hQ0' := hQ0.ne'
  have hk0' := hk0.ne'
  have hl1 : 1 / (1000 * (k : ℝ)) ≤ 1 / 1000 :=
    div_le_div_of_nonneg_left (by norm_num) (by norm_num) (by nlinarith)
  have hl0 : (0 : ℝ) < 1 / (1000 * (k : ℝ)) := by positivity
  have hAm := latticeDiracHam_isHermitian (L := L) cliffordThree 2 (famMu k)
  have hC0 : (0 : Matrix (Fin 1) (Fin 1) ℂ).IsHermitian := Matrix.isHermitian_zero
  have hHc := compositeH_isHermitian hAm hC0
  have hD := famDetProj_isHermitian (L := L) Q k
  have hDD := famDetProj_mul_self (L := L) Q k
  have hg0 : (0 : ℝ) < (575 / (1152 * (Q : ℝ))) := by positivity
  -- the times
  have hTA0 : 0 ≤ ((6144 * (Q : ℝ) * k - Q) * (1 - 1 / (1000 * k))) :=
    mul_nonneg (by nlinarith) (by linarith)
  have hTAle : ((6144 * (Q : ℝ) * k - Q) * (1 - 1 / (1000 * k))) ≤ 6144 * (Q : ℝ) * k - Q := by
    have h6 : (0 : ℝ) ≤ 6144 * (Q : ℝ) * k - Q := by nlinarith
    nlinarith [mul_nonneg h6 hl0.le]
  have hTAP : ((6144 * (Q : ℝ) * k - Q) * (1 - 1 / (1000 * k))) ≤ (6144 * (Q : ℝ) * k - 1536 / 2225
      * Q) := by linarith
  have hTP0 : 0 ≤ (6144 * (Q : ℝ) * k - 1536 / 2225 * Q) := hTA0.trans hTAP
  have hTPB : (6144 * (Q : ℝ) * k - 1536 / 2225 * Q) ≤ (6144 * (Q : ℝ) * k - 384 / 2875 * Q) := by
      nlinarith
  have hTBC : (6144 * (Q : ℝ) * k - 384 / 2875 * Q) ≤ (6144 * (Q : ℝ) * k + 384 / 2875 * Q) := by
      nlinarith
  have hTCD : (6144 * (Q : ℝ) * k + 384 / 2875 * Q) ≤ (6144 * (Q : ℝ) * k + 384 / 2875 * Q + 192 /
      14375 * Q) := by nlinarith
  have hTD7 : (6144 * (Q : ℝ) * k + 384 / 2875 * Q + 192 / 14375 * Q) ≤ 7000 * (Q : ℝ) * k := by
      nlinarith
  have hTD0 : 0 ≤ (6144 * (Q : ℝ) * k + 384 / 2875 * Q + 192 / 14375 * Q) := by nlinarith
  have hTAD : ((6144 * (Q : ℝ) * k - Q) * (1 - 1 / (1000 * k))) ≤ (6144 * (Q : ℝ) * k + 384 / 2875
      * Q + 192 / 14375 * Q) := by linarith
  -- the detector's projector along a messenger's orbit
  have cF : ∀ p : GenArena ((Fin 3 → ZMod L) × (Fin 2 × Fin 2)), Continuous fun s : ℝ =>
      arenaObs (famDetProj L Q k) (arenaKick (idxFreeU hAm s) p) := fun p =>
    continuous_arenaObs_idxFreeU hAm (famDetProj L Q k) p
  have F0 : ∀ x : GenArena ((Fin 3 → ZMod L) × (Fin 2 × Fin 2)),
      0 ≤ arenaObs (famDetProj L Q k) x := fun x => arenaObs_proj_nonneg hD hDD x
  have F1 : ∀ x : GenArena ((Fin 3 → ZMod L) × (Fin 2 × Fin 2)),
      arenaObs (famDetProj L Q k) x ≤ 1 := fun x =>
    (le_abs_self _).trans ((abs_arenaObs_le_norm _ x).trans (norm_famDetProj_le Q k))
  have sh : ∀ (p : GenArena ((Fin 3 → ZMod L) × (Fin 2 × Fin 2))) (u : ℝ),
      freeShift hHc (coincProj (Prod.fst : (Fin 3 → ZMod L) × (Fin 2 × Fin 2) → Fin 3 → ZMod L)
        (fun _ : Fin 1 => famSite L Q k (![24576, 0, 0] : Fin 3 → ℕ))
        (torusNear L (fun _ => Real.pi / (20000 * k)))) (-(575 / (1152 * (Q : ℝ)))) (prodRay p q) u
      = 2 * (575 / (1152 * (Q : ℝ))) * ∫ s in (0 : ℝ)..u, arenaObs (famDetProj L Q k)
          (arenaKick (idxFreeU hAm s) p) := fun p u =>
    freeShift_famGate_prodRay Q k _ p q u
  have hG0 : ∀ x : GenArena (DetIdx L), 0 ≤ arenaObs (coincProj (Prod.fst : (Fin 3 → ZMod L) × (Fin
      2 × Fin 2) → Fin 3 → ZMod L)
    (fun _ : Fin 1 => famSite L Q k (![24576, 0, 0] : Fin 3 → ℕ))
    (torusNear L (fun _ => Real.pi / (20000 * k)))) x := fun x =>
    arenaObs_coincProj_nonneg _ _ _ x
  have mono : ∀ (P : GenArena (DetIdx L)) {a b : ℝ}, a ≤ b →
      freeShift hHc (coincProj (Prod.fst : (Fin 3 → ZMod L) × (Fin 2 × Fin 2) → Fin 3 → ZMod L)
        (fun _ : Fin 1 => famSite L Q k (![24576, 0, 0] : Fin 3 → ℕ))
        (torusNear L (fun _ => Real.pi / (20000 * k)))) (-(575 / (1152 * (Q : ℝ)))) P a ≤ freeShift
            hHc (coincProj (Prod.fst : (Fin 3 → ZMod L) × (Fin 2 × Fin 2) → Fin 3 → ZMod L)
          (fun _ : Fin 1 => famSite L Q k (![24576, 0, 0] : Fin 3 → ℕ))
          (torusNear L (fun _ => Real.pi / (20000 * k)))) (-(575 / (1152 * (Q : ℝ)))) P b := fun P
              _ _ hab =>
    freeShift_mono_of_nonneg hHc _ hG0 (by linarith) _ hab
  -- any confined preparation, up to the cone's time
  have ec : 2 * (575 / (1152 * (Q : ℝ))) * (1000 * (k : ℝ) / Q * (6144 * (Q : ℝ) * k))
      = 18400000 / 3 * (k : ℝ) ^ 2 / Q := by
    field_simp
    ring
  have ec1 : 18400000 / 3 * (k : ℝ) ^ 2 / Q ≤ 1 / 100 := by
    rw [div_le_iff₀ hQ0]
    nlinarith
  have dV_small : ∀ (v : EuclideanSpace ℂ ((Fin 3 → ZMod L) × (Fin 2 × Fin 2))) (hv : v ≠ 0),
      Matrix.toEuclideanLin (famSrcProj L k) v = v → ∀ u, 0 ≤ u → u ≤ ((6144 * (Q : ℝ) * k - Q) *
          (1 - 1 / (1000 * k))) →
      freeShift hHc (coincProj (Prod.fst : (Fin 3 → ZMod L) × (Fin 2 × Fin 2) → Fin 3 → ZMod L)
        (fun _ : Fin 1 => famSite L Q k (![24576, 0, 0] : Fin 3 → ℕ))
        (torusNear L (fun _ => Real.pi / (20000 * k)))) (-(575 / (1152 * (Q : ℝ)))) (prodRay
            (Projectivization.mk ℂ v hv) q) u ≤ 1 / 100 :=
    fun v hv hPv u h0 h1 => by
      rw [sh]
      have h := integral_le_of_small (cF _) h0 fun s hs0 hs1 =>
        famCone_arenaObs_le hk hQ hL hs0 (hs1.trans h1) hv hPv
      have hm0 : (0 : ℝ) ≤ 1000 * (k : ℝ) / Q := by positivity
      have h2 : 1000 * (k : ℝ) / Q * u ≤ 1000 * (k : ℝ) / Q * (6144 * (Q : ℝ) * k) :=
        mul_le_mul_of_nonneg_left (by linarith) hm0
      have h3 := mul_le_mul_of_nonneg_left (h.trans h2) (by positivity : (0 : ℝ) ≤ 2 * (575 / (1152
          * (Q : ℝ))))
      rw [ec] at h3
      linarith
  -- the cut messenger
  obtain ⟨hcutlo, hcuthi⟩ := famCut_arenaObs (L := L) hk hQ hL
  have dA_small : ∀ u, 0 ≤ u → u ≤ ((6144 * (Q : ℝ) * k - Q) * (1 - 1 / (1000 * k))) →
      freeShift hHc (coincProj (Prod.fst : (Fin 3 → ZMod L) × (Fin 2 × Fin 2) → Fin 3 → ZMod L)
        (fun _ : Fin 1 => famSite L Q k (![24576, 0, 0] : Fin 3 → ℕ))
        (torusNear L (fun _ => Real.pi / (20000 * k)))) (-(575 / (1152 * (Q : ℝ)))) (prodRay
            (Projectivization.mk ℂ (famCutVec L Q k 0) (famCutVec_ne_zero hk hQ hL 0)) q) u ≤ 1 /
            100 := fun u h0 h1 =>
    dV_small _ (famCutVec_ne_zero hk hQ hL 0) (famSrcProj_famCutVec Q k 0) u h0 h1
  have dA_big : ∀ u, (6144 * (Q : ℝ) * k + 384 / 2875 * Q) ≤ u →
      13 / 50 ≤ freeShift hHc (coincProj (Prod.fst : (Fin 3 → ZMod L) × (Fin 2 × Fin 2) → Fin 3 →
          ZMod L)
        (fun _ : Fin 1 => famSite L Q k (![24576, 0, 0] : Fin 3 → ℕ))
        (torusNear L (fun _ => Real.pi / (20000 * k)))) (-(575 / (1152 * (Q : ℝ)))) (prodRay
            (Projectivization.mk ℂ (famCutVec L Q k 0) (famCutVec_ne_zero hk hQ hL 0)) q) u := fun
            u h1 => by
    rw [sh]
    have h := le_integral_of_large (cF _) (fun s => F0 _) (hTP0.trans hTPB)
      hTBC h1 hcuthi
    have e : 2 * (575 / (1152 * (Q : ℝ))) * (99 / 100 * ((6144 * (Q : ℝ) * k + 384 / 2875 * Q) -
        (6144 * (Q : ℝ) * k - 384 / 2875 * Q))) = 4 / 15 * (99 / 100) := by
      field_simp
      ring
    have h4 := mul_le_mul_of_nonneg_left h (by positivity : (0 : ℝ) ≤ 2 * (575 / (1152 * (Q : ℝ))))
    rw [e] at h4
    linarith
  have dA_le : ∀ u, (6144 * (Q : ℝ) * k - 1536 / 2225 * Q) ≤ u → u ≤ (6144 * (Q : ℝ) * k + 384 /
      2875 * Q + 192 / 14375 * Q) →
      freeShift hHc (coincProj (Prod.fst : (Fin 3 → ZMod L) × (Fin 2 × Fin 2) → Fin 3 → ZMod L)
        (fun _ : Fin 1 => famSite L Q k (![24576, 0, 0] : Fin 3 → ℕ))
        (torusNear L (fun _ => Real.pi / (20000 * k)))) (-(575 / (1152 * (Q : ℝ)))) (prodRay
            (Projectivization.mk ℂ (famCutVec L Q k 0) (famCutVec_ne_zero hk hQ hL 0)) q) u ≤ 9 /
            10 := fun u h0 h1 => by
    rw [sh]
    have h := integral_le_of_small_then_one (cF _) (fun s => F1 _) hTP0 h0 hcutlo
    have e2 : 2 * (575 / (1152 * (Q : ℝ))) * (5 / (10 ^ 6 * (k : ℝ)) * (6144 * (Q : ℝ) * k))
        = 2 * 575 * 5 * 6144 / (1152 * 10 ^ 6) := by
      field_simp
    have h2 : 5 / (10 ^ 6 * (k : ℝ)) * (6144 * (Q : ℝ) * k - 1536 / 2225 * Q)
        ≤ 5 / (10 ^ 6 * (k : ℝ)) * (6144 * (Q : ℝ) * k) :=
      mul_le_mul_of_nonneg_left (by nlinarith) (by positivity)
    have e : 2 * (575 / (1152 * (Q : ℝ))) * ((6144 * (Q : ℝ) * k + 384 / 2875 * Q + 192 / 14375 *
        Q) - (6144 * (Q : ℝ) * k - 1536 / 2225 * Q)) = 1150 / 1152 * (1071168 / 1279375) := by
      field_simp
      ring
    have h5 : 2 * (575 / (1152 * (Q : ℝ))) * (u - (6144 * (Q : ℝ) * k - 1536 / 2225 * Q)) ≤ 2 *
        (575 / (1152 * (Q : ℝ))) * ((6144 * (Q : ℝ) * k + 384 / 2875 * Q + 192 / 14375 * Q) - (6144
        * (Q : ℝ) * k - 1536 / 2225 * Q)) :=
      mul_le_mul_of_nonneg_left (by linarith) (by positivity)
    have h6 := mul_le_mul_of_nonneg_left h (by positivity : (0 : ℝ) ≤ 2 * (575 / (1152 * (Q : ℝ))))
    have h7 := mul_le_mul_of_nonneg_left h2 (by positivity : (0 : ℝ) ≤ 2 * (575 / (1152 * (Q : ℝ))))
    rw [e] at h5
    rw [e2] at h7
    nlinarith
  -- the messenger sent along the second axis
  have hmiss := torus_family_missed_obs (τ := 6144) hk hQ hL 0 1
    (![24576, 0, 0] : Fin 3 → ℕ) (fun l => by fin_cases l <;> decide) le_rfl 0 (by decide)
    (by decide) hC0 q
  simp only [arenaObs_famGate_prodRay] at hmiss
  have dB_small : ∀ u, 0 ≤ u → u ≤ (6144 * (Q : ℝ) * k + 384 / 2875 * Q + 192 / 14375 * Q) →
      freeShift hHc (coincProj (Prod.fst : (Fin 3 → ZMod L) × (Fin 2 × Fin 2) → Fin 3 → ZMod L)
        (fun _ : Fin 1 => famSite L Q k (![24576, 0, 0] : Fin 3 → ℕ))
        (torusNear L (fun _ => Real.pi / (20000 * k)))) (-(575 / (1152 * (Q : ℝ)))) (prodRay
            (Projectivization.mk ℂ (famVec L Q k 1) (famVec_ne_zero hk hQ hL 1)) q) u ≤ 1 / 100 :=
            fun u h0 h1 => by
    rw [sh]
    have h : ∫ s in (0 : ℝ)..u, arenaObs (famDetProj L Q k)
          (arenaKick (idxFreeU hAm s)
            (Projectivization.mk ℂ (famVec L Q k 1) (famVec_ne_zero hk hQ hL 1)))
        ≤ 1 / (10 ^ 6 * (k : ℝ)) * u :=
      integral_le_of_small (cF _) h0 fun s hs0 hs1 =>
        hmiss s hs0 ((hs1.trans h1).trans hTD7)
    have e2 : 2 * (575 / (1152 * (Q : ℝ))) * (1 / (10 ^ 6 * (k : ℝ)) * (7000 * (Q : ℝ) * k))
        = 2 * 575 * 7000 / (1152 * 10 ^ 6) := by
      field_simp
    have h2 : 1 / (10 ^ 6 * (k : ℝ)) * u ≤ 1 / (10 ^ 6 * (k : ℝ)) * (7000 * (Q : ℝ) * k) :=
      mul_le_mul_of_nonneg_left (by linarith) (by positivity)
    have h3 := mul_le_mul_of_nonneg_left (h.trans h2) (by positivity : (0 : ℝ) ≤ 2 * (575 / (1152 *
        (Q : ℝ))))
    rw [e2] at h3
    have e3 : (2 * 575 * 7000 / (1152 * 10 ^ 6) : ℝ) ≤ 1 / 100 := by norm_num
    linarith
  have monoA : ∀ {a b : ℝ}, a ≤ b → freeShift hHc (coincProj (Prod.fst : (Fin 3 → ZMod L) × (Fin 2
      × Fin 2) → Fin 3 → ZMod L)
    (fun _ : Fin 1 => famSite L Q k (![24576, 0, 0] : Fin 3 → ℕ))
    (torusNear L (fun _ => Real.pi / (20000 * k)))) (-(575 / (1152 * (Q : ℝ)))) (prodRay
        (Projectivization.mk ℂ (famCutVec L Q k 0) (famCutVec_ne_zero hk hQ hL 0)) q) a
      ≤ freeShift hHc (coincProj (Prod.fst : (Fin 3 → ZMod L) × (Fin 2 × Fin 2) → Fin 3 → ZMod L)
        (fun _ : Fin 1 => famSite L Q k (![24576, 0, 0] : Fin 3 → ℕ))
        (torusNear L (fun _ => Real.pi / (20000 * k)))) (-(575 / (1152 * (Q : ℝ)))) (prodRay
            (Projectivization.mk ℂ (famCutVec L Q k 0) (famCutVec_ne_zero hk hQ hL 0)) q) b := fun
            hab => mono _ hab
  have monoB : ∀ {a b : ℝ}, a ≤ b → freeShift hHc (coincProj (Prod.fst : (Fin 3 → ZMod L) × (Fin 2
      × Fin 2) → Fin 3 → ZMod L)
    (fun _ : Fin 1 => famSite L Q k (![24576, 0, 0] : Fin 3 → ℕ))
    (torusNear L (fun _ => Real.pi / (20000 * k)))) (-(575 / (1152 * (Q : ℝ)))) (prodRay
        (Projectivization.mk ℂ (famVec L Q k 1) (famVec_ne_zero hk hQ hL 1)) q) a
      ≤ freeShift hHc (coincProj (Prod.fst : (Fin 3 → ZMod L) × (Fin 2 × Fin 2) → Fin 3 → ZMod L)
        (fun _ : Fin 1 => famSite L Q k (![24576, 0, 0] : Fin 3 → ℕ))
        (torusNear L (fun _ => Real.pi / (20000 * k)))) (-(575 / (1152 * (Q : ℝ)))) (prodRay
            (Projectivization.mk ℂ (famVec L Q k 1) (famVec_ne_zero hk hQ hL 1)) q) b := fun hab =>
            mono _ hab
  have zB : freeShift hHc (coincProj (Prod.fst : (Fin 3 → ZMod L) × (Fin 2 × Fin 2) → Fin 3 → ZMod
      L)
    (fun _ : Fin 1 => famSite L Q k (![24576, 0, 0] : Fin 3 → ℕ))
    (torusNear L (fun _ => Real.pi / (20000 * k)))) (-(575 / (1152 * (Q : ℝ)))) (prodRay
        (Projectivization.mk ℂ (famVec L Q k 1) (famVec_ne_zero hk hQ hL 1)) q) 0 = 0 :=
        freeShift_zero _ _ _ _
  -- the arena
  have hHs := (contMDiff_sectorEnergy (contMDiff_schrodingerHamiltonian (m := ∞)
    (Matrix.reindex e e (compositeH (latticeDiracHam (L := L) (fun i : Fin 3 => pauli 0 ⊗ₖ pauli i)
      (pauli 2 ⊗ₖ (1 : Matrix (Fin 2) (Fin 2) ℂ)) 2 (famMu k))
      (0 : Matrix (Fin 1) (Fin 1) ℂ)))))
  have hGd := (contMDiff_sectorEnergy (contMDiff_schrodingerHamiltonian (m := ∞)
    (Matrix.reindex e e (coincProj (Prod.fst : (Fin 3 → ZMod L) × (Fin 2 × Fin 2) → Fin 3 → ZMod L)
      (fun _ : Fin 1 => famSite L Q k (![24576, 0, 0] : Fin 3 → ℕ))
      (torusNear L (fun _ => Real.pi / (20000 * k)))))))
  have hKc : ContMDiff 𝓘(ℝ, ArenaModel N) 𝓘(ℝ, ℝ) ∞ fun _ : KSigma (N + 1) => (1 : ℝ) :=
    contMDiff_const
  have hhd := scaledTrainF_periodic (575 / (1152 * (Q : ℝ)))
  have hcd := contDiff_scaledTrainF (575 / (1152 * (Q : ℝ)))
  have hhc := scaledTrainF_periodic (-(200 / (Q : ℝ)))
  have hcc := contDiff_scaledTrainF (-(200 / (Q : ℝ)))
  have hw := arcWindow_periodic (1 / 12) (1 / 10) (1 / 24)
  have hcw := contDiff_arcWindow (1 / 12) (1 / 10) (1 / 24)
  have hw0 : ∀ x, 0 ≤ arcWindow (1 / 12) (1 / 10) (1 / 24) x := fun x => arcWindow_nonneg _ _ _ _
  have hK0 : ∀ _s : KSigma (N + 1), (0 : ℝ) ≤ 1 := fun _ => zero_le_one
  have hlam : hhc.deriv_periodic.lift (0 : AddCircle (1 : ℝ)) = (200 / (Q : ℝ)) := by
    rw [scaledTrainF_deriv_lift_zero, neg_neg]
  have hlam0 : (0 : ℝ) < (200 / (Q : ℝ)) := by positivity
  have EA : ∀ u : ℝ, stepShift hHs hGd hhd hcd
        ((idxArenaEquiv e (prodRay (Projectivization.mk ℂ (famCutVec L Q k 0) (famCutVec_ne_zero hk
            hQ hL 0)) q), ((((1 / 12 : ℝ) : ℝ) : AddCircle (1 : ℝ)), (0 : AddCircle (1 : ℝ)))),
          ((((1 / 12 : ℝ) : ℝ) : AddCircle (1 : ℝ)), (0 : AddCircle (1 : ℝ)))) u
      = freeShift hHc (coincProj (Prod.fst : (Fin 3 → ZMod L) × (Fin 2 × Fin 2) → Fin 3 → ZMod L)
        (fun _ : Fin 1 => famSite L Q k (![24576, 0, 0] : Fin 3 → ℕ))
        (torusNear L (fun _ => Real.pi / (20000 * k)))) (-(575 / (1152 * (Q : ℝ)))) (prodRay
            (Projectivization.mk ℂ (famCutVec L Q k 0) (famCutVec_ne_zero hk hQ hL 0)) q) u := fun
            u => by
    rw [stepShift_sector_eq_freeShift e hHc hhd hcd _ _ (scaledTrainF_lift_zero _) u,
      scaledTrainF_deriv_lift_zero]
  have EB : ∀ u : ℝ, stepShift hHs hGd hhd hcd
        ((idxArenaEquiv e (prodRay (Projectivization.mk ℂ (famVec L Q k 1) (famVec_ne_zero hk hQ hL
            1)) q), ((((1 / 12 : ℝ) : ℝ) : AddCircle (1 : ℝ)), (0 : AddCircle (1 : ℝ)))),
          ((((1 / 12 : ℝ) : ℝ) : AddCircle (1 : ℝ)), (0 : AddCircle (1 : ℝ)))) u
      = freeShift hHc (coincProj (Prod.fst : (Fin 3 → ZMod L) × (Fin 2 × Fin 2) → Fin 3 → ZMod L)
        (fun _ : Fin 1 => famSite L Q k (![24576, 0, 0] : Fin 3 → ℕ))
        (torusNear L (fun _ => Real.pi / (20000 * k)))) (-(575 / (1152 * (Q : ℝ)))) (prodRay
            (Projectivization.mk ℂ (famVec L Q k 1) (famVec_ne_zero hk hQ hL 1)) q) u := fun u => by
    rw [stepShift_sector_eq_freeShift e hHc hhd hcd _ _ (scaledTrainF_lift_zero _) u,
      scaledTrainF_deriv_lift_zero]
  -- the window along the two runs
  have gZ : ∀ u, (6144 * (Q : ℝ) * k + 384 / 2875 * Q + 192 / 14375 * Q) - 192 / 14375 * Q ≤ u → u
      ≤ (6144 * (Q : ℝ) * k + 384 / 2875 * Q + 192 / 14375 * Q) →
      arcWindow (1 / 12) (1 / 10) (1 / 24) (1 / 12 + stepShift hHs hGd hhd hcd
        ((idxArenaEquiv e (prodRay (Projectivization.mk ℂ (famCutVec L Q k 0) (famCutVec_ne_zero hk
            hQ hL 0)) q), ((((1 / 12 : ℝ) : ℝ) : AddCircle (1 : ℝ)), (0 : AddCircle (1 : ℝ)))),
          ((((1 / 12 : ℝ) : ℝ) : AddCircle (1 : ℝ)), (0 : AddCircle (1 : ℝ)))) u) = 0 := fun u h1
              h2 => by
    rw [EA]
    have a1 := dA_big u (by linarith)
    have a2 := dA_le u (by nlinarith) h2
    have hnn : 0 ≤ 1 / 12 + freeShift hHc (coincProj (Prod.fst : (Fin 3 → ZMod L) × (Fin 2 × Fin 2)
        → Fin 3 → ZMod L)
      (fun _ : Fin 1 => famSite L Q k (![24576, 0, 0] : Fin 3 → ℕ))
      (torusNear L (fun _ => Real.pi / (20000 * k)))) (-(575 / (1152 * (Q : ℝ)))) (prodRay
          (Projectivization.mk ℂ (famCutVec L Q k 0) (famCutVec_ne_zero hk hQ hL 0)) q) u - 1 / 12
          := by
      linarith
    exact arcWindow_eq_zero (by norm_num) (by norm_num) (by norm_num)
      (by rw [abs_of_nonneg hnn]; linarith) (by rw [abs_of_nonneg hnn]; linarith)
  have gB : ∀ u, 0 ≤ u → u ≤ (6144 * (Q : ℝ) * k + 384 / 2875 * Q + 192 / 14375 * Q) →
      arcWindow (1 / 12) (1 / 10) (1 / 24) (1 / 12 + stepShift hHs hGd hhd hcd
        ((idxArenaEquiv e (prodRay (Projectivization.mk ℂ (famVec L Q k 1) (famVec_ne_zero hk hQ hL
            1)) q), ((((1 / 12 : ℝ) : ℝ) : AddCircle (1 : ℝ)), (0 : AddCircle (1 : ℝ)))),
          ((((1 / 12 : ℝ) : ℝ) : AddCircle (1 : ℝ)), (0 : AddCircle (1 : ℝ)))) u) = 1 := fun u h1
              h2 => by
    rw [EB]
    have a1 := dB_small u h1 h2
    have a2 := monoB h1
    rw [zB] at a2
    exact arcWindow_eq_one (by norm_num) (by norm_num) (by norm_num)
      (by rw [abs_le]; constructor <;> linarith)
  have hcA : Continuous fun u : ℝ => arcWindow (1 / 12) (1 / 10) (1 / 24)
      (1 / 12 + stepShift hHs hGd hhd hcd
        ((idxArenaEquiv e (prodRay (Projectivization.mk ℂ (famCutVec L Q k 0) (famCutVec_ne_zero hk
            hQ hL 0)) q), ((((1 / 12 : ℝ) : ℝ) : AddCircle (1 : ℝ)), (0 : AddCircle (1 : ℝ)))),
          ((((1 / 12 : ℝ) : ℝ) : AddCircle (1 : ℝ)), (0 : AddCircle (1 : ℝ)))) u) :=
    hcw.continuous.comp (continuous_const.add (continuous_stepShift_time hHs hGd hhd hcd _))
  -- the timer's displacements
  have TAe : ∀ t : ℝ, stampShift hHs hGd hKc hhd hcd hhc hcc hw hcw (coneStart e (prodRay
      (Projectivization.mk ℂ (famCutVec L Q k 0) (famCutVec_ne_zero hk hQ hL 0)) q)) t
      = hhc.deriv_periodic.lift (0 : AddCircle (1 : ℝ))
        * ∫ u in (0 : ℝ)..t, arcWindow (1 / 12) (1 / 10) (1 / 24)
            (1 / 12 + stepShift hHs hGd hhd hcd
              ((idxArenaEquiv e (prodRay (Projectivization.mk ℂ (famCutVec L Q k 0)
                  (famCutVec_ne_zero hk hQ hL 0)) q), ((((1 / 12 : ℝ) : ℝ) : AddCircle (1 : ℝ)), (0
                  : AddCircle (1 : ℝ)))),
                ((((1 / 12 : ℝ) : ℝ) : AddCircle (1 : ℝ)), (0 : AddCircle (1 : ℝ)))) u) :=
    fun t => timerShift_of_lift_eq_zero hHs hGd hKc hhd hcd hhc hcc hw hcw (fun _ => rfl)
      (idxArenaEquiv e (prodRay (Projectivization.mk ℂ (famCutVec L Q k 0) (famCutVec_ne_zero hk hQ
          hL 0)) q), ((((1 / 12 : ℝ) : ℝ) : AddCircle (1 : ℝ)), (0 : AddCircle (1 : ℝ))))
      (χ := ((((1 / 12 : ℝ) : ℝ) : AddCircle (1 : ℝ)), (0 : AddCircle (1 : ℝ))))
      (ψ := ((((1 / 12 : ℝ) : ℝ) : AddCircle (1 : ℝ)), (0 : AddCircle (1 : ℝ))))
      (scaledTrainF_lift_zero _) (scaledTrainF_lift_zero _) (r₀ := 1 / 12) rfl t
  have TBe : ∀ t : ℝ, stampShift hHs hGd hKc hhd hcd hhc hcc hw hcw (coneStart e (prodRay
      (Projectivization.mk ℂ (famVec L Q k 1) (famVec_ne_zero hk hQ hL 1)) q)) t
      = hhc.deriv_periodic.lift (0 : AddCircle (1 : ℝ))
        * ∫ u in (0 : ℝ)..t, arcWindow (1 / 12) (1 / 10) (1 / 24)
            (1 / 12 + stepShift hHs hGd hhd hcd
              ((idxArenaEquiv e (prodRay (Projectivization.mk ℂ (famVec L Q k 1) (famVec_ne_zero hk
                  hQ hL 1)) q), ((((1 / 12 : ℝ) : ℝ) : AddCircle (1 : ℝ)), (0 : AddCircle (1 :
                  ℝ)))),
                ((((1 / 12 : ℝ) : ℝ) : AddCircle (1 : ℝ)), (0 : AddCircle (1 : ℝ)))) u) :=
    fun t => timerShift_of_lift_eq_zero hHs hGd hKc hhd hcd hhc hcc hw hcw (fun _ => rfl)
      (idxArenaEquiv e (prodRay (Projectivization.mk ℂ (famVec L Q k 1) (famVec_ne_zero hk hQ hL
          1)) q), ((((1 / 12 : ℝ) : ℝ) : AddCircle (1 : ℝ)), (0 : AddCircle (1 : ℝ))))
      (χ := ((((1 / 12 : ℝ) : ℝ) : AddCircle (1 : ℝ)), (0 : AddCircle (1 : ℝ))))
      (ψ := ((((1 / 12 : ℝ) : ℝ) : AddCircle (1 : ℝ)), (0 : AddCircle (1 : ℝ))))
      (scaledTrainF_lift_zero _) (scaledTrainF_lift_zero _) (r₀ := 1 / 12) rfl t
  have hΔ0 : (0 : ℝ) ≤ 192 / 14375 * Q := by positivity
  have hA : stampShift hHs hGd hKc hhd hcd hhc hcc hw hcw (coneStart e (prodRay
      (Projectivization.mk ℂ (famCutVec L Q k 0) (famCutVec_ne_zero hk hQ hL 0)) q)) (6144 * (Q :
      ℝ) * k + 384 / 2875 * Q + 192 / 14375 * Q)
      ≤ (200 / (Q : ℝ)) * ((6144 * (Q : ℝ) * k + 384 / 2875 * Q + 192 / 14375 * Q) - 192 / 14375 *
          Q) := by
    rw [TAe, hlam]
    exact mul_le_mul_of_nonneg_left (integral_le_sub_of_tail_zero hcA hΔ0 (by nlinarith)
      (fun u => arcWindow_le_one _ _ _ _) gZ) hlam0.le
  have hB : stampShift hHs hGd hKc hhd hcd hhc hcc hw hcw (coneStart e (prodRay
      (Projectivization.mk ℂ (famVec L Q k 1) (famVec_ne_zero hk hQ hL 1)) q)) (6144 * (Q : ℝ) * k
      + 384 / 2875 * Q + 192 / 14375 * Q)
      = (200 / (Q : ℝ)) * (6144 * (Q : ℝ) * k + 384 / 2875 * Q + 192 / 14375 * Q) := by
    rw [TBe, hlam, integral_eq_of_eq_one hTD0 gB]
  have hAB : stampShift hHs hGd hKc hhd hcd hhc hcc hw hcw (coneStart e (prodRay
      (Projectivization.mk ℂ (famCutVec L Q k 0) (famCutVec_ne_zero hk hQ hL 0)) q)) (6144 * (Q :
      ℝ) * k + 384 / 2875 * Q + 192 / 14375 * Q) + 7 / 6 + 2 * (1 / 200)
      ≤ stampShift hHs hGd hKc hhd hcd hhc hcc hw hcw (coneStart e (prodRay (Projectivization.mk ℂ
          (famVec L Q k 1) (famVec_ne_zero hk hQ hL 1)) q)) (6144 * (Q : ℝ) * k + 384 / 2875 * Q +
          192 / 14375 * Q) := by
    have e1 : (200 / (Q : ℝ)) * ((6144 * (Q : ℝ) * k + 384 / 2875 * Q + 192 / 14375 * Q) - 192 /
        14375 * Q) = (200 / (Q : ℝ)) * (6144 * (Q : ℝ) * k + 384 / 2875 * Q + 192 / 14375 * Q) -
        38400 / 14375 := by
      field_simp
      ring
    rw [hB]
    linarith
  -- the meeting pointer's two counts, and none
  have hmonoA : MonotoneOn (fun u : ℝ => stepShift hHs hGd hhd hcd
      ((idxArenaEquiv e (prodRay (Projectivization.mk ℂ (famCutVec L Q k 0) (famCutVec_ne_zero hk
          hQ hL 0)) q), ((((1 / 12 : ℝ) : ℝ) : AddCircle (1 : ℝ)), (0 : AddCircle (1 : ℝ)))),
        ((((1 / 12 : ℝ) : ℝ) : AddCircle (1 : ℝ)), (0 : AddCircle (1 : ℝ)))) u) (Icc 0 (6144 * (Q :
            ℝ) * k + 384 / 2875 * Q + 192 / 14375 * Q)) := fun a _ b _ hab => by
    show stepShift hHs hGd hhd hcd _ a ≤ stepShift hHs hGd hhd hcd _ b
    rw [EA, EA]
    exact monoA hab
  have hmonoB : MonotoneOn (fun u : ℝ => stepShift hHs hGd hhd hcd
      ((idxArenaEquiv e (prodRay (Projectivization.mk ℂ (famVec L Q k 1) (famVec_ne_zero hk hQ hL
          1)) q), ((((1 / 12 : ℝ) : ℝ) : AddCircle (1 : ℝ)), (0 : AddCircle (1 : ℝ)))),
        ((((1 / 12 : ℝ) : ℝ) : AddCircle (1 : ℝ)), (0 : AddCircle (1 : ℝ)))) u) (Icc 0 (6144 * (Q :
            ℝ) * k + 384 / 2875 * Q + 192 / 14375 * Q)) := fun a _ b _ hab => by
    show stepShift hHs hGd hhd hcd _ a ≤ stepShift hHs hGd hhd hcd _ b
    rw [EB, EB]
    exact monoB hab
  obtain ⟨τ, bd, hτ1, hbd0, hbd2, hz1⟩ := exists_mem_stampArrivalStarts_of_level
    hHs hGd hKc hhd hcd hhc hcc hw hcw
    ((idxArenaEquiv e (prodRay (Projectivization.mk ℂ (famCutVec L Q k 0) (famCutVec_ne_zero hk hQ
        hL 0)) q), ((((1 / 12 : ℝ) : ℝ) : AddCircle (1 : ℝ)), (0 : AddCircle (1 : ℝ)))),
      ((((1 / 12 : ℝ) : ℝ) : AddCircle (1 : ℝ)), (0 : AddCircle (1 : ℝ))))
    (ψ := ((((1 / 12 : ℝ) : ℝ) : AddCircle (1 : ℝ)), (0 : AddCircle (1 : ℝ))))
    (scaledTrainF_lift_zero _) (r₀ := 1 / 12) (sb := 13 / 50) ⟨by norm_num, by norm_num⟩ rfl
    hTA0 (by linarith) hmonoA
    (by rw [EA]; linarith [dA_small _ hTA0 le_rfl]) (by norm_num) (by norm_num)
    (by rw [EA]; exact dA_big _ hTCD)
    (by rw [EA]; linarith [dA_le _ (by linarith) le_rfl])
  have hz1B : (coneStart e (prodRay (Projectivization.mk ℂ (famVec L Q k 1) (famVec_ne_zero hk hQ
      hL 1)) q)) ∈ stampZeroStarts hHs hGd hKc hhd hcd hhc hcc hw hcw (6144 * (Q : ℝ) * k + 384 /
      2875 * Q + 192 / 14375 * Q) :=
    mem_stampZeroStarts_of_lift_eq_zero hHs hGd hKc hhd hcd hhc hcc hw hcw
      ((idxArenaEquiv e (prodRay (Projectivization.mk ℂ (famVec L Q k 1) (famVec_ne_zero hk hQ hL
          1)) q), ((((1 / 12 : ℝ) : ℝ) : AddCircle (1 : ℝ)), (0 : AddCircle (1 : ℝ)))),
        ((((1 / 12 : ℝ) : ℝ) : AddCircle (1 : ℝ)), (0 : AddCircle (1 : ℝ))))
      (ψ := ((((1 / 12 : ℝ) : ℝ) : AddCircle (1 : ℝ)), (0 : AddCircle (1 : ℝ))))
      (scaledTrainF_lift_zero _) (r₀ := 1 / 12) ⟨by norm_num, by norm_num⟩ rfl hmonoB
      (by rw [EB]; linarith [dB_small _ hTD0 le_rfl])
  have hzA : (coneStart e (prodRay (Projectivization.mk ℂ (famCutVec L Q k 0) (famCutVec_ne_zero hk
      hQ hL 0)) q)) ∈ timerStarts hHs hGd hKc hhd hcd hhc hcc hw hcw (coneStart e (prodRay
      (Projectivization.mk ℂ (famCutVec L Q k 0) (famCutVec_ne_zero hk hQ hL 0)) q)) (6144 * (Q :
      ℝ) * k + 384 / 2875 * Q + 192 / 14375 * Q) (1 / 200) :=
    ⟨by rw [sub_self, abs_zero]; norm_num,
      by
        show 0 < hhc.deriv_periodic.lift (0 : AddCircle (1 : ℝ))
        rw [hlam]
        exact hlam0,
      ⟨1 / 12, ⟨by norm_num, by norm_num⟩, rfl⟩⟩
  have hzB : (coneStart e (prodRay (Projectivization.mk ℂ (famVec L Q k 1) (famVec_ne_zero hk hQ hL
      1)) q)) ∈ timerStarts hHs hGd hKc hhd hcd hhc hcc hw hcw (coneStart e (prodRay
      (Projectivization.mk ℂ (famVec L Q k 1) (famVec_ne_zero hk hQ hL 1)) q)) (6144 * (Q : ℝ) * k
      + 384 / 2875 * Q + 192 / 14375 * Q) (1 / 200) :=
    ⟨by rw [sub_self, abs_zero]; norm_num,
      by
        show 0 < hhc.deriv_periodic.lift (0 : AddCircle (1 : ℝ))
        rw [hlam]
        exact hlam0,
      ⟨1 / 12, ⟨by norm_num, by norm_num⟩, rfl⟩⟩
  have huniv : ∀ (v : EuclideanSpace ℂ ((Fin 3 → ZMod L) × (Fin 2 × Fin 2))) (hv : v ≠ 0),
      Matrix.toEuclideanLin (famSrcProj L k) v = v →
      coneStart e (prodRay (Projectivization.mk ℂ v hv) q) ∈ (coneReadout L Q k e).semantics.event
        (TickReadout.startFact (1 : Fin 3) ((6144 * (Q : ℝ) * k - Q) * (1 - 1 / (1000 * k))) 0) :=
            fun v hv hPv => by
    have EV : ∀ u : ℝ, stepShift hHs hGd hhd hcd
          ((idxArenaEquiv e (prodRay (Projectivization.mk ℂ v hv) q), ((((1 / 12 : ℝ) : ℝ) :
              AddCircle (1 : ℝ)), (0 : AddCircle (1 : ℝ)))),
            ((((1 / 12 : ℝ) : ℝ) : AddCircle (1 : ℝ)), (0 : AddCircle (1 : ℝ)))) u
        = freeShift hHc (coincProj (Prod.fst : (Fin 3 → ZMod L) × (Fin 2 × Fin 2) → Fin 3 → ZMod L)
          (fun _ : Fin 1 => famSite L Q k (![24576, 0, 0] : Fin 3 → ℕ))
          (torusNear L (fun _ => Real.pi / (20000 * k)))) (-(575 / (1152 * (Q : ℝ)))) (prodRay
              (Projectivization.mk ℂ v hv) q) u := fun u => by
      rw [stepShift_sector_eq_freeShift e hHc hhd hcd _ _ (scaledTrainF_lift_zero _) u,
        scaledTrainF_deriv_lift_zero]
    have hmonoV : MonotoneOn (fun u : ℝ => stepShift hHs hGd hhd hcd
        ((idxArenaEquiv e (prodRay (Projectivization.mk ℂ v hv) q), ((((1 / 12 : ℝ) : ℝ) :
            AddCircle (1 : ℝ)), (0 : AddCircle (1 : ℝ)))),
          ((((1 / 12 : ℝ) : ℝ) : AddCircle (1 : ℝ)), (0 : AddCircle (1 : ℝ)))) u) (Icc 0 ((6144 *
              (Q : ℝ) * k - Q) * (1 - 1 / (1000 * k)))) := fun a _ b _ hab => by
      show stepShift hHs hGd hhd hcd _ a ≤ stepShift hHs hGd hhd hcd _ b
      rw [EV, EV]
      exact mono _ hab
    have hzV : coneStart e (prodRay (Projectivization.mk ℂ v hv) q) ∈ stampZeroStarts hHs hGd hKc
        hhd hcd hhc hcc hw hcw ((6144 * (Q : ℝ) * k - Q) * (1 - 1 / (1000 * k))) :=
      mem_stampZeroStarts_of_lift_eq_zero hHs hGd hKc hhd hcd hhc hcc hw hcw
        ((idxArenaEquiv e (prodRay (Projectivization.mk ℂ v hv) q), ((((1 / 12 : ℝ) : ℝ) :
            AddCircle (1 : ℝ)), (0 : AddCircle (1 : ℝ)))),
          ((((1 / 12 : ℝ) : ℝ) : AddCircle (1 : ℝ)), (0 : AddCircle (1 : ℝ))))
        (ψ := ((((1 / 12 : ℝ) : ℝ) : AddCircle (1 : ℝ)), (0 : AddCircle (1 : ℝ))))
        (scaledTrainF_lift_zero _) (r₀ := 1 / 12) ⟨by norm_num, by norm_num⟩ rfl hmonoV
        (by rw [EV]; linarith [dV_small v hv hPv _ hTA0 le_rfl])
    exact (TickReadout.mem_event_startFact _ _ _ _ _).2 (stampZeroStarts_count hHs hGd hKc hhd hcd
        hhc hcc hw hcw hzV)
  refine ⟨huniv, hrate.1, hrate.2, _, _, (isOpen_stampArrivalStarts hHs hGd hKc hhd hcd hhc hcc hw
      hcw τ bd _).inter
      (isOpen_timerStarts hHs hGd hKc hhd hcd hhc hcc hw hcw _ _ _),
    (isOpen_stampZeroStarts hHs hGd hKc hhd hcd hhc hcc hw hcw _).inter
      (isOpen_timerStarts hHs hGd hKc hhd hcd hhc hcc hw hcw _ _ _),
    ⟨hz1, hzA⟩, ⟨hz1B, hzB⟩, fun z hz z' hz' => ?_⟩
  obtain ⟨c0, c1⟩ := stampArrivalStarts_counts hHs hGd hKc hhd hcd hhc hcc hw hcw hτ1 hbd0 hbd2 hz.1
  have c0' := stampZeroStarts_count hHs hGd hKc hhd hcd hhc hcc hw hcw hz'.1
  obtain ⟨c, c', hc, hc', hlt⟩ := timer_counts_lt hHs hGd hKc hhd hcd hhc hcc hw hcw hw0 hK0
    hTD0 hz.2 hz'.2 hAB
  refine ⟨TickReadout.recordArrives_of_facts _ (1 : Fin 3) hTD0 ?_ ?_ ?_, c, c', ?_, ?_, hlt⟩
  · exact (TickReadout.mem_event_startFact _ _ _ _ _).2 c0
  · exact (TickReadout.mem_event_startFact _ _ _ _ _).2 c1
  · exact (TickReadout.mem_event_startFact _ _ _ _ _).2 c0'
  · exact (TickReadout.mem_event_startFact _ _ _ _ _).2 hc
  · exact (TickReadout.mem_event_startFact _ _ _ _ _).2 hc'

end Record

end CSD.RecordLayer

end
