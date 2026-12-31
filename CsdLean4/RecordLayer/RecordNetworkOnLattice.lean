/-
Copyright (c) 2026 Zayn Blore. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zayn Blore
-/
module

public import CsdLean4.RecordLayer.RecordToRecordCone
public import CsdLean4.RecordLayer.CausalRecordNetworkRun
public import CsdLean4.RecordLayer.TorusConeRecord
public import CsdLean4.RecordLayer.UnifiedReleasedTransit

/-!
# The record network with its carrier on the lattice: one record in the cone of another

**Category:** 7-SigmaLayer (the record layer). The author's programme "Emergence of
Lorentzian Spacetime and Relativistic Causality from Sigma" (2026-12-31), the item owed by
M2 and the first step of M1 (`specs/lorentzian-causality-programme.md` §7, §10, §11);
BACKLOG #449. No new assumption.

`RecordLayer/RecordToRecordCone.lean` (UD-546) proved that in the record network pointer
`B` has no record before the cone of pointer `A`'s record reaches it, **given** that the
released carrier had not reached `B`'s detector. That hypothesis was not derived for the
torus, because the network's carrier is indexed by `Fin (N + 1)` and the cone's bound is on
the lattice's own index. Here the network's carrier **is** the lattice Dirac field, through
any relabelling `e` of the lattice's index, and the hypothesis is a theorem.

* ★★ `norm_siteSetProj_propagator_round_le` — the propagator from the sites within `ρ` of
  `c` to the site `x` has norm at most `exp(−λ (siteDist c x − ρ) + 2|J| sinh(λ) t)`: the
  bound of `TorusConeRecord.lean`, round and from any site;
* ★★ `arenaObs_detector_confined_le` — a carrier confined within `ρ` of `c` reads at most
  the square of that at a detector on `x`;
* ★★ `released_reading_reindex` — **the identification**: the reading of the
  relabelled observable on the relabelled ray, moved by the relabelled energy for the time
  `τ`, is `−2` times the lattice's reading after the lattice's own flow;
* `latticeNet`, `diracNet` — the record network whose released carrier moves by a given
  energy on the lattice's index (`diracNet`: the lattice Dirac energy), whose pointer `B` is
  driven by a given observable there (`diracNet`: the projector on a set of sites), with the
  profiles and windows of `CausalRecordNetworkRun.lean`'s network and a release of strength
  `κ`;
* ★★★ `diracNet_not_display_B_outside_cone` — **`B` has no record outside the cone of `A`'s
  record.** From a start on the network's fibres with the carrier confined within `ρ` of
  `c`, `B`'s detector on the site `x` and `B` at rest: if `A` had not displayed before `s`
  and `v_λ κ (t − s) + ρ + m ≤ siteDist c x`, with `|ζ_B| · 2 e^{−2λm} · t < 1/6`, then `B`
  is not displaying at `t`;
* ★★★ `diracNet_record_B_in_cone_of_A` — **if `B` displays at `t`, its event is in the cone
  of `A`'s**: the displacement `(v_λ κ (t − s) + ρ + m, dispVec c x)` is in the future cone,
  for every `s ≤ t` before which `A` had not displayed.

* ★★★ `abs_stepShift_released_torus_le` — **the earlier theorem with the torus as its return
  carrier.** `abs_stepShift_released_le` (BACKLOG #437) holds on every fibre and from any
  start, for any released matrix. With the lattice Dirac field as the return carrier and the
  bound above as its hypothesis: while the released clock is at most `τ₀` and
  `v_λ τ₀ + ρ + m ≤ siteDist c x`, the detector's displacement is at most
  `|g'(χ₂)| · 2 (√(1 − F₀) + (1 + |g(χ₂)| t) e^{−λm})² t`.

Here `v_λ = 2|J| sinh λ / λ` and `κ` is the release's strength; the window's height is `1`.

## This was done before, on rings, and more strongly

`RecordLayer/UnifiedReleasedNotBefore.lean` (UD-307) and
`RecordLayer/UnifiedReleasedTransit.lean` (BACKLOG #437) prove that a detector driven by a
released carrier has counted `0` up to the event's time plus the return's transit: on rings,
**on every fibre and from any start**, with an event pointer that measures an event
carrier, and with a prepared packet as the instance (`released_notBefore_transit`). The
`diracNet` theorems of this module are the same argument on the fibres only, with pointer
`A` driven by the identity and no instance. What this module adds to the earlier work is
the carrier: the torus in every direction and from any site, and the conclusion stated as
membership of the future cone. `abs_stepShift_released_torus_le` joins the two: it is the
earlier theorem, unweakened, on the torus.

## Exact scope

* **The cone's speed is `v_λ κ`.** The released carrier's clock runs at most `κ` times as
  fast as the flow time, so in flow time the cone has the lattice's speed times `κ`. `κ` is
  supplied. With `κ = 1` it is the lattice's cone.
* **A bound with a tail and a margin**, as in `RecordConeOrder.lean`: the smallness
  condition `|ζ_B| · 2 e^{−2λm} · t < 1/6` is what makes the tail too small to move `B`'s
  pointer to its displaying arc.
* **On the network's fibres**, where the four profiles vanish, with a start whose reading of
  the lattice energy is `0` (`schrodingerHamiltonian C₀ x = 0`, a hypothesis of the closed
  form of `CausalRecordNetwork.lean`). No start with all the hypotheses is exhibited here:
  a confined vector with zero reading of the lattice Dirac energy is not constructed.
* **Pointer `A` is driven by the identity** (`B₀ = 1`), which the release must conserve; so
  `A` is a pointer that turns at a fixed rate and displays at a fixed time. It is a record
  of the arena, not a measurement of the carrier.
* **One direction, one detector.** `B` displays only inside the cone; that it does display
  there is not shown for this carrier. The pointers `C` and `D` of the network are present
  and are not used (`G_C = 0`).
* **The order of flow times is supplied** (UA-7).

References: `specs/future-work.md` (records to spacetime); `specs/BACKLOG.md` #449;
`specs/lorentzian-causality-programme.md` (§7 M1, M2, §10, §11);
`specs/unified-record-spacetime-plan.md` (UA-7, UA-8, UA-20, UA-22, UD-546, UD-547);
`RecordLayer/RecordToRecordCone.lean` (`RecordNet.not_display_B_before_cone`);
`RecordLayer/RecordConeOrder.lean` (`siteDist`, `dispVec`, `coordWeightAt`);
`RecordLayer/TorusConeRecord.lean` (`projAmp_le_norm_of_fixed`,
`norm_siteSetProj_torus_propagator_le`); `RecordLayer/UnifiedReleasedTransit.lean`
(`expectation_reindex_eq`); `RecordLayer/DiracPointerHamiltonian.lean`
(`reindex_exp_smul`); `CV/ArenaIndexBridge.lean` (`arenaKick_reindex`);
`RecordLayer/CausalRecordNetworkRun.lean` (`runB`, `runW`, `runNet`).
-/

@[expose] public section

noncomputable section

open CSD.CV CSD.LF4 CSD.SigmaLayer Matrix NormedSpace MeasureTheory Projectivization
open scoped Matrix.Norms.L2Operator Kronecker ContDiff Manifold

namespace CSD.RecordLayer

/-! ### A confined carrier and a detector on the torus -/

section Torus

variable {ι S : Type*} [Fintype ι] [DecidableEq ι] [Fintype S] [DecidableEq S] [Nonempty S]
  {L : ℕ} [NeZero L] {α : ι → Matrix S S ℂ} {β : Matrix S S ℂ}

/-- ★★ **From the sites near `c` to the site `x`, round.** -/
theorem norm_siteSetProj_propagator_round_le (h : IsCliffordFamily α β) (J μ : ℝ)
    (c x : ι → ZMod L) {X Y : Set (ι → ZMod L)} [DecidablePred (· ∈ X)]
    [DecidablePred (· ∈ Y)] (hX : ∀ z ∈ X, z = x) {lam ρ : ℝ} (hlam : 0 ≤ lam)
    (hY : ∀ y ∈ Y, siteDist L c y ≤ ρ) {t : ℝ} (ht : 0 ≤ t) :
    ‖siteSetProj (Prod.fst : (ι → ZMod L) × S → ι → ZMod L) X
        * exp (t • ((-Complex.I) • latticeDiracHam (L := L) α β J μ))
        * siteSetProj (Prod.fst : (ι → ZMod L) × S → ι → ZMod L) Y‖
      ≤ Real.exp (-lam * (siteDist L c x - ρ) + 2 * |J| * Real.sinh lam * t) := by
  obtain ⟨n, hn, hn1, hnx⟩ := exists_dir_coordWeightAt_eq c x
  have hmp : expW (Prod.fst : (ι → ZMod L) × S → ι → ZMod L) (coordWeightAt L n c) (-lam)
      * expW Prod.fst (coordWeightAt L n c) lam = 1 := by
    have := expW_mul_neg (Prod.fst : (ι → ZMod L) × S → ι → ZMod L) (coordWeightAt L n c)
      (-lam)
    rwa [neg_neg] at this
  have e : siteSetProj (Prod.fst : (ι → ZMod L) × S → ι → ZMod L) X
        * exp (t • ((-Complex.I) • latticeDiracHam (L := L) α β J μ))
        * siteSetProj (Prod.fst : (ι → ZMod L) × S → ι → ZMod L) Y
      = (siteSetProj (Prod.fst : (ι → ZMod L) × S → ι → ZMod L) X
          * expW Prod.fst (coordWeightAt L n c) (-lam))
        * (expW Prod.fst (coordWeightAt L n c) lam
          * exp (t • ((-Complex.I) • latticeDiracHam (L := L) α β J μ))
          * expW Prod.fst (coordWeightAt L n c) (-lam))
        * (expW Prod.fst (coordWeightAt L n c) lam
          * siteSetProj (Prod.fst : (ι → ZMod L) × S → ι → ZMod L) Y) := by
    have h1 : (siteSetProj (Prod.fst : (ι → ZMod L) × S → ι → ZMod L) X
          * expW Prod.fst (coordWeightAt L n c) (-lam))
        * (expW Prod.fst (coordWeightAt L n c) lam
          * exp (t • ((-Complex.I) • latticeDiracHam (L := L) α β J μ))
          * expW Prod.fst (coordWeightAt L n c) (-lam))
        * (expW Prod.fst (coordWeightAt L n c) lam
          * siteSetProj (Prod.fst : (ι → ZMod L) × S → ι → ZMod L) Y)
        = siteSetProj (Prod.fst : (ι → ZMod L) × S → ι → ZMod L) X
          * ((expW Prod.fst (coordWeightAt L n c) (-lam)
            * expW Prod.fst (coordWeightAt L n c) lam)
          * (exp (t • ((-Complex.I) • latticeDiracHam (L := L) α β J μ))
          * ((expW Prod.fst (coordWeightAt L n c) (-lam)
            * expW Prod.fst (coordWeightAt L n c) lam)
          * siteSetProj (Prod.fst : (ι → ZMod L) × S → ι → ZMod L) Y))) := by
      simp only [Matrix.mul_assoc]
    rw [h1, hmp, Matrix.one_mul, Matrix.one_mul, Matrix.mul_assoc]
  have hA : ‖siteSetProj (Prod.fst : (ι → ZMod L) × S → ι → ZMod L) X
      * expW Prod.fst (coordWeightAt L n c) (-lam)‖ ≤ Real.exp (-lam * siteDist L c x) :=
    (norm_mul_expW_le (siteSuppG_siteSetProj _ X) (coordWeightAt L n c)
      (c := -lam) (m := -lam * siteDist L c x) fun p hp => by
        rw [hX _ hp, hnx]).trans
      (mul_le_of_le_one_left (Real.exp_pos _).le (norm_siteSetProj_le _ X))
  have hC : ‖expW Prod.fst (coordWeightAt L n c) lam
      * siteSetProj (Prod.fst : (ι → ZMod L) × S → ι → ZMod L) Y‖ ≤ Real.exp (lam * ρ) :=
    (norm_expW_mul_le (siteSuppG_siteSetProj _ Y) (coordWeightAt L n c)
      (c := lam) (m := lam * ρ) fun p hp =>
        mul_le_mul_of_nonneg_left
          ((coordWeightAt_le_siteDist hn1 c _).trans (hY _ hp)) hlam).trans
      (mul_le_of_le_one_left (Real.exp_pos _).le (norm_siteSetProj_le _ Y))
  have hB := (norm_weighted_torus_propagator_le_sqrt (L := L) h J μ
    (axisLip_coordWeightAt hn c) (axisSep_coordWeightAt n c) hlam ht).trans
    (Real.exp_le_exp.2 (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left (sqrt_sum_sinh_sq_le hn hn1 hlam) (by positivity)) ht))
  rw [e]
  calc ‖(siteSetProj (Prod.fst : (ι → ZMod L) × S → ι → ZMod L) X
          * expW Prod.fst (coordWeightAt L n c) (-lam))
        * (expW Prod.fst (coordWeightAt L n c) lam
          * exp (t • ((-Complex.I) • latticeDiracHam (L := L) α β J μ))
          * expW Prod.fst (coordWeightAt L n c) (-lam))
        * (expW Prod.fst (coordWeightAt L n c) lam
          * siteSetProj (Prod.fst : (ι → ZMod L) × S → ι → ZMod L) Y)‖
      ≤ ‖siteSetProj (Prod.fst : (ι → ZMod L) × S → ι → ZMod L) X
          * expW Prod.fst (coordWeightAt L n c) (-lam)‖
        * ‖expW Prod.fst (coordWeightAt L n c) lam
          * exp (t • ((-Complex.I) • latticeDiracHam (L := L) α β J μ))
          * expW Prod.fst (coordWeightAt L n c) (-lam)‖
        * ‖expW Prod.fst (coordWeightAt L n c) lam
          * siteSetProj (Prod.fst : (ι → ZMod L) × S → ι → ZMod L) Y‖ :=
        (norm_mul_le _ _).trans
          (mul_le_mul_of_nonneg_right (norm_mul_le _ _) (norm_nonneg _))
    _ ≤ Real.exp (-lam * siteDist L c x) * Real.exp (2 * |J| * Real.sinh lam * t)
        * Real.exp (lam * ρ) := by gcongr
    _ = Real.exp (-lam * (siteDist L c x - ρ) + 2 * |J| * Real.sinh lam * t) := by
        rw [← Real.exp_add, ← Real.exp_add]
        congr 1
        ring

/-- ★★ **A carrier confined near `c` reads at most the cone's tail, squared, at a detector
on `x`.** -/
theorem arenaObs_detector_confined_le (h : IsCliffordFamily α β) (J μ : ℝ)
    (c x : ι → ZMod L) {X Y : Set (ι → ZMod L)} [DecidablePred (· ∈ X)]
    [DecidablePred (· ∈ Y)] (hX : ∀ z ∈ X, z = x) {lam ρ : ℝ} (hlam : 0 ≤ lam)
    (hY : ∀ y ∈ Y, siteDist L c y ≤ ρ) {t : ℝ} (ht : 0 ≤ t)
    {v : EuclideanSpace ℂ ((ι → ZMod L) × S)} (hv : v ≠ 0)
    (hPv : Matrix.toEuclideanLin
      (siteSetProj (Prod.fst : (ι → ZMod L) × S → ι → ZMod L) Y) v = v) :
    arenaObs (siteSetProj (Prod.fst : (ι → ZMod L) × S → ι → ZMod L) X)
        (arenaKick (idxFreeU (latticeDiracHam_isHermitian (L := L) h J μ) t)
          (Projectivization.mk ℂ v hv))
      ≤ Real.exp (-lam * (siteDist L c x - ρ) + 2 * |J| * Real.sinh lam * t) ^ 2 := by
  have hD := siteSetProj_isHermitian (Prod.fst : (ι → ZMod L) × S → ι → ZMod L) X
  have hDD := siteSetProj_mul_self (Prod.fst : (ι → ZMod L) × S → ι → ZMod L) X
  have ha := projAmp_le_norm_of_fixed hD hDD
    (idxFreeU (latticeDiracHam_isHermitian (L := L) h J μ) t) hv hPv
  rw [idxFreeU_val] at ha
  rw [← projAmp_sq hD hDD]
  exact pow_le_pow_left₀ (projAmp_nonneg _ _)
    (ha.trans (norm_siteSetProj_propagator_round_le h J μ c x hX hlam hY ht)) 2

end Torus

/-! ### The network's carrier is the lattice's -/

section Bridge

variable {ν : Type*} [Fintype ν] [DecidableEq ν] {N : ℕ}

/-- ★★ **The identification.** `e` relabels the lattice's index as `Fin (N + 1)`. The
relabelled observable, read on the relabelled ray after the relabelled energy has moved it
for the time `τ`, is `−2` times the lattice's observable read after the lattice's own flow. -/
theorem released_reading_reindex (e : ν ≃ Fin (N + 1)) {H : Matrix ν ν ℂ}
    (hH : H.IsHermitian) (hH' : (Matrix.reindex e e H).IsHermitian) (D : Matrix ν ν ℂ)
    (τ : ℝ) (p : GenArena ν) :
    schrodingerHamiltonian (Matrix.reindex e e D)
        (Matrix.schrodingerUnitary hH' τ • idxArenaEquiv e p)
      = -2 * arenaObs D (arenaKick (idxFreeU hH τ) p) := by
  have hU : Matrix.schrodingerUnitary hH' τ = idxUnitary e (idxFreeU hH τ) := by
    refine Subtype.ext ?_
    rw [schrodingerUnitary_val, idxUnitary_val, idxFreeU_val, reindex_exp_smul]
    rfl
  unfold schrodingerHamiltonian
  rw [expectation_reindex_eq, hU, ← arenaKick_eq_smul', arenaKick_reindex,
    Equiv.symm_apply_apply]

/-- **The record network on a given carrier.** The released carrier moves by the energy
`H` of the index `ν`, pointer `B` is driven by the observable `D` there, pointer `A` by the
identity, and the release has the strength `κ`. Profiles and windows are those of
`CausalRecordNetworkRun.lean`'s network. -/
def latticeNet (e : ν ≃ Fin (N + 1)) {H : Matrix ν ν ℂ} (hH : H.IsHermitian)
    (D : Matrix ν ν ℂ) (κ : ℝ) : RecordNet N where
  B₀ := 1
  C₀ := Matrix.reindex e e H
  GB := Matrix.reindex e e D
  GC := 0
  f := rampF
  g := rampF
  b := runB
  w := runW
  c := κ
  hf := rampF_periodic
  hcf := contDiff_rampF
  hg := rampF_periodic
  hcg := contDiff_rampF
  hb := arcWindow_periodic _ _ _
  hcb := contDiff_arcWindow _ _ _
  hw := arcWindow_periodic _ _ _
  hcw := contDiff_arcWindow _ _ _
  hB₀ := Matrix.isHermitian_one
  hC₀ := hH.submatrix e.symm
  hCB := by rw [Matrix.mul_one, Matrix.one_mul]
  b_supp := fun _ hθ => arcWindow_lift_eq_zero (by norm_num) (by norm_num) (by norm_num) hθ
  w_supp := fun _ hθ => arcWindow_lift_eq_zero (by norm_num) (by norm_num) (by norm_num) hθ

end Bridge

/-! ### One record in the cone of another -/

section Cone

variable {ι S : Type*} [Fintype ι] [DecidableEq ι] [Fintype S] [DecidableEq S] [Nonempty S]
  {L : ℕ} [NeZero L] {α : ι → Matrix S S ℂ} {β : Matrix S S ℂ} {N : ℕ}

/-- **The record network on the lattice Dirac field**, with pointer `B`'s detector on the
set `X` of sites and a release of strength `κ`. -/
def diracNet (h : IsCliffordFamily α β) (J μ : ℝ) (X : Set (ι → ZMod L))
    [DecidablePred (· ∈ X)] (e : (ι → ZMod L) × S ≃ Fin (N + 1)) (κ : ℝ) : RecordNet N :=
  latticeNet e (latticeDiracHam_isHermitian (L := L) h J μ)
    (siteSetProj (Prod.fst : (ι → ZMod L) × S → ι → ZMod L) X) κ

/-- ★★★ **`B` has no record outside the cone of `A`'s record.** The network on the lattice
Dirac field, the carrier confined within `ρ` of `c` at the start, `B`'s detector on the
site `x`. If `A` had not displayed before `s` and
`v_λ κ (t − s) + ρ + m ≤ siteDist c x`, with `|ζ_B| · 2 e^{−2λm} · t < 1/6`, then `B` is not
displaying at `t`. -/
theorem diracNet_not_display_B_outside_cone (h : IsCliffordFamily α β) (J μ : ℝ)
    (c x : ι → ZMod L) {X Y : Set (ι → ZMod L)} [DecidablePred (· ∈ X)]
    [DecidablePred (· ∈ Y)] (hX : ∀ z ∈ X, z = x)
    (e : (ι → ZMod L) × S ≃ Fin (N + 1)) {κ lam ρ m : ℝ} (hκ : 0 ≤ κ) (hlam : 0 < lam)
    (hY : ∀ y ∈ Y, siteDist L c y ≤ ρ)
    {v : EuclideanSpace ℂ ((ι → ZMod L) × S)} (hv : v ≠ 0)
    (hPv : Matrix.toEuclideanLin
      (siteSetProj (Prod.fst : (ι → ZMod L) × S → ι → ZMod L) Y) v = v)
    (a₀ : ℝ) {φ : AddCircle (1 : ℝ)} {θB θC θD : KTorus}
    (hφ : (diracNet h J μ X e κ).hf.lift φ = 0)
    (hB : (diracNet h J μ X e κ).hg.lift θB.2 = 0)
    (hC : (diracNet h J μ X e κ).hg.lift θC.2 = 0)
    (hD : (diracNet h J μ X e κ).hg.lift θD.2 = 0)
    (hx : schrodingerHamiltonian (diracNet h J μ X e κ).C₀
      (idxArenaEquiv e (Projectivization.mk ℂ v hv)) = 0)
    (rB : θB ∈ readyArc 2) {s t : ℝ} (hs : 0 ≤ s) (hst : s ≤ t)
    (hpre : ∀ u, 0 ≤ u → u < s →
      (diracNet h J μ X e κ).dynamics.flow u
          (netStart (idxArenaEquiv e (Projectivization.mk ℂ v hv))
            ((a₀ : AddCircle (1 : ℝ)), φ) θB θC θD)
        ∉ (diracNet h J μ X e κ).readout.disp 0)
    (hout : 2 * |J| * Real.sinh lam / lam * (κ * (t - s)) + ρ + m ≤ siteDist L c x)
    (hsmall : |(diracNet h J μ X e κ).hg.deriv_periodic.lift θB.2|
      * (2 * Real.exp (-lam * m) ^ 2) * t < 1 / 6) :
    (diracNet h J μ X e κ).dynamics.flow t
        (netStart (idxArenaEquiv e (Projectivization.mk ℂ v hv))
          ((a₀ : AddCircle (1 : ℝ)), φ) θB θC θD)
      ∉ (diracNet h J μ X e κ).readout.disp 1 := by
  have hv0 : 0 ≤ 2 * |J| * Real.sinh lam / lam := by
    have := Real.sinh_nonneg_iff.2 hlam.le
    positivity
  refine (diracNet h J μ X e κ).not_display_B_before_cone a₀ hφ hB hC hD hx rB
    (bmax := 1) (τ₀ := κ * 1 * (t - s)) (η := 2 * Real.exp (-lam * m) ^ 2) hκ
    (fun y => arcWindow_nonneg _ _ _ y) (fun y => arcWindow_le_one _ _ _ y) hs hst hpre
    (fun τ hτ0 hτ => ?_) le_rfl hsmall
  have hbr := released_reading_reindex e
    (latticeDiracHam_isHermitian (L := L) h J μ) (diracNet h J μ X e κ).hC₀
    (siteSetProj (Prod.fst : (ι → ZMod L) × S → ι → ZMod L) X) τ
    (Projectivization.mk ℂ v hv)
  have hnn := arenaObs_proj_nonneg
    (siteSetProj_isHermitian (Prod.fst : (ι → ZMod L) × S → ι → ZMod L) X)
    (siteSetProj_mul_self (Prod.fst : (ι → ZMod L) × S → ι → ZMod L) X)
    (arenaKick (idxFreeU (latticeDiracHam_isHermitian (L := L) h J μ) τ)
      (Projectivization.mk ℂ v hv))
  have hle := arenaObs_detector_confined_le h J μ c x hX hlam.le hY hτ0 hv hPv
  have hexp : Real.exp (-lam * (siteDist L c x - ρ) + 2 * |J| * Real.sinh lam * τ)
      ≤ Real.exp (-lam * m) := by
    refine Real.exp_le_exp.2 ?_
    have e1 : lam * (2 * |J| * Real.sinh lam / lam * (κ * (t - s)))
        = 2 * |J| * Real.sinh lam * (κ * (t - s)) := by
      field_simp
    have h1 := mul_le_mul_of_nonneg_left hout hlam.le
    rw [mul_add, mul_add, e1] at h1
    have h2 : 2 * |J| * Real.sinh lam * τ ≤ 2 * |J| * Real.sinh lam * (κ * (t - s)) := by
      refine mul_le_mul_of_nonneg_left (by linarith) ?_
      have := Real.sinh_nonneg_iff.2 hlam.le
      positivity
    linarith
  have hsq : Real.exp (-lam * (siteDist L c x - ρ) + 2 * |J| * Real.sinh lam * τ) ^ 2
      ≤ Real.exp (-lam * m) ^ 2 := pow_le_pow_left₀ (Real.exp_pos _).le hexp 2
  show |schrodingerHamiltonian (diracNet h J μ X e κ).GB
      (Matrix.schrodingerUnitary (diracNet h J μ X e κ).hC₀ τ
        • idxArenaEquiv e (Projectivization.mk ℂ v hv))| ≤ 2 * Real.exp (-lam * m) ^ 2
  refine (le_of_eq (congrArg abs hbr)).trans ?_
  rw [abs_mul, abs_neg, abs_two, abs_of_nonneg hnn]
  linarith [hle.trans hsq]

/-- ★★★ **If `B` displays, its event is in the cone of `A`'s.** With the hypotheses of
`diracNet_not_display_B_outside_cone` and `B` displaying at `t`: the displacement with time
part `v_λ κ (t − s) + ρ + m` and space part the shortest vector from `c` to `x` is in the
future cone, for every `s ≤ t` before which `A` had not displayed. -/
theorem diracNet_record_B_in_cone_of_A (h : IsCliffordFamily α β) (J μ : ℝ)
    (c x : ι → ZMod L) {X Y : Set (ι → ZMod L)} [DecidablePred (· ∈ X)]
    [DecidablePred (· ∈ Y)] (hX : ∀ z ∈ X, z = x)
    (e : (ι → ZMod L) × S ≃ Fin (N + 1)) {κ lam ρ m : ℝ} (hκ : 0 ≤ κ) (hlam : 0 < lam)
    (hY : ∀ y ∈ Y, siteDist L c y ≤ ρ)
    {v : EuclideanSpace ℂ ((ι → ZMod L) × S)} (hv : v ≠ 0)
    (hPv : Matrix.toEuclideanLin
      (siteSetProj (Prod.fst : (ι → ZMod L) × S → ι → ZMod L) Y) v = v)
    (a₀ : ℝ) {φ : AddCircle (1 : ℝ)} {θB θC θD : KTorus}
    (hφ : (diracNet h J μ X e κ).hf.lift φ = 0)
    (hB : (diracNet h J μ X e κ).hg.lift θB.2 = 0)
    (hC : (diracNet h J μ X e κ).hg.lift θC.2 = 0)
    (hD : (diracNet h J μ X e κ).hg.lift θD.2 = 0)
    (hx : schrodingerHamiltonian (diracNet h J μ X e κ).C₀
      (idxArenaEquiv e (Projectivization.mk ℂ v hv)) = 0)
    (rB : θB ∈ readyArc 2) {s t : ℝ} (hs : 0 ≤ s) (hst : s ≤ t)
    (hpre : ∀ u, 0 ≤ u → u < s →
      (diracNet h J μ X e κ).dynamics.flow u
          (netStart (idxArenaEquiv e (Projectivization.mk ℂ v hv))
            ((a₀ : AddCircle (1 : ℝ)), φ) θB θC θD)
        ∉ (diracNet h J μ X e κ).readout.disp 0)
    (hsmall : |(diracNet h J μ X e κ).hg.deriv_periodic.lift θB.2|
      * (2 * Real.exp (-lam * m) ^ 2) * t < 1 / 6)
    (hdisp : (diracNet h J μ X e κ).dynamics.flow t
        (netStart (idxArenaEquiv e (Projectivization.mk ℂ v hv))
          ((a₀ : AddCircle (1 : ℝ)), φ) θB θC θD)
      ∈ (diracNet h J μ X e κ).readout.disp 1) :
    ((2 * |J| * Real.sinh lam / lam * (κ * (t - s)) + ρ + m, dispVec L c x) :
        ℝ × EuclideanSpace ℝ ι) ∈ futureCone := by
  refine mem_futureCone.2 ?_
  show ‖dispVec L c x‖ ≤ 2 * |J| * Real.sinh lam / lam * (κ * (t - s)) + ρ + m
  rw [norm_dispVec]
  by_contra hc
  exact diracNet_not_display_B_outside_cone h J μ c x hX e hκ hlam hY hv hPv a₀ hφ hB hC hD
    hx rB hs hst hpre (not_le.1 hc).le hsmall hdisp

end Cone

/-! ### The earlier, stronger theorem with the torus as the return carrier -/

section EveryFibre

variable {ι S : Type*} [Fintype ι] [DecidableEq ι] [Fintype S] [DecidableEq S] [Nonempty S]
  {L : ℕ} [NeZero L] {α : ι → Matrix S S ℂ} {β : Matrix S S ℂ} {N : ℕ}
  {ιe : Type*} [Fintype ιe] [DecidableEq ιe] [Nonempty ιe]

/-- ★★★ **Every fibre and any start: the detector's displacement while the released lattice
carrier is outside its cone.** `abs_stepShift_released_le` of
`RecordLayer/UnifiedReleasedTransit.lean` (BACKLOG #437) with the lattice Dirac field as the
return carrier and the projector on the site `x` as the detector's observable. The event's
carrier (`Ha`, with the event pointer's observable `P`) is any. `v` is a reference vector
confined within `ρ` of `c`. If the released clock stays in `[0, τ₀]` up to `T` and
`v_λ τ₀ + ρ + m ≤ siteDist c x`, then for `t ≤ T`, from any start `z` and any `χ` of the
detector, the detector's displacement is at most
`|g'(χ₂)| · 2 (√(1 − F₀) + (1 + |g(χ₂)| t) e^{−λm})² t`, `F₀` the start's overlap with `v`. -/
theorem abs_stepShift_released_torus_le (h : IsCliffordFamily α β) (J μ : ℝ)
    (c x : ι → ZMod L) {X Y : Set (ι → ZMod L)} [DecidablePred (· ∈ X)]
    [DecidablePred (· ∈ Y)] (hX : ∀ z ∈ X, z = x) {lam ρ m : ℝ} (hlam : 0 < lam)
    (hY : ∀ y ∈ Y, siteDist L c y ≤ ρ) {Ha P : Matrix ιe ιe ℂ} (hHa : Ha.IsHermitian)
    (hP : P.IsHermitian) {f b g : ℝ → ℝ} (hf : Function.Periodic f 1)
    (hb : Function.Periodic b 1) (hg : Function.Periodic g 1) (hcf : ContDiff ℝ ∞ f)
    (hcb : ContDiff ℝ ∞ b) (hcg : ContDiff ℝ ∞ g) (κ : ℝ)
    (e : ιe × ((ι → ZMod L) × S) ≃ Fin (N + 1))
    {v : EuclideanSpace ℂ ((ι → ZMod L) × S)} (hv : v ≠ 0)
    (hPv : Matrix.toEuclideanLin
      (siteSetProj (Prod.fst : (ι → ZMod L) × S → ι → ZMod L) Y) v = v)
    (z : KSigma (N + 1)) (χ : KTorus) {T τ₀ : ℝ}
    (hclk : ∀ s, 0 ≤ s → s ≤ T →
      0 ≤ releasedFibreClock e Ha P (latticeDiracHam (L := L) α β J μ)
          (siteSetProj (Prod.fst : (ι → ZMod L) × S → ι → ZMod L) X) hf hb hcf hcb κ
          (hg.lift χ.2) s z
        ∧ releasedFibreClock e Ha P (latticeDiracHam (L := L) α β J μ)
          (siteSetProj (Prod.fst : (ι → ZMod L) × S → ι → ZMod L) X) hf hb hcf hcb κ
          (hg.lift χ.2) s z ≤ τ₀)
    (hout : 2 * |J| * Real.sinh lam / lam * τ₀ + ρ + m ≤ siteDist L c x) {t : ℝ}
    (ht0 : 0 ≤ t) (htT : t ≤ T) :
    |stepShift
        (contMDiff_add_const_smul
          (contMDiff_coupledEnergy
            (Matrix.reindex e e (Ha ⊗ₖ (1 : Matrix ((ι → ZMod L) × S) ((ι → ZMod L) × S) ℂ)))
            (Matrix.reindex e e (P ⊗ₖ (1 : Matrix ((ι → ZMod L) × S) ((ι → ZMod L) × S) ℂ)))
            hf hcf)
          (contMDiff_controlObs (Matrix.reindex e e ((1 : Matrix ιe ιe ℂ)
            ⊗ₖ latticeDiracHam (L := L) α β J μ)) hb hcb) κ)
        (contMDiff_sectorEnergy (contMDiff_schrodingerHamiltonian (m := ∞)
          (Matrix.reindex e e ((1 : Matrix ιe ιe ℂ)
            ⊗ₖ siteSetProj (Prod.fst : (ι → ZMod L) × S → ι → ZMod L) X)))) hg hcg (z, χ) t|
      ≤ |hg.deriv_periodic.lift χ.2|
        * (2 * (Real.sqrt (1 - arenaObs ((1 : Matrix ιe ιe ℂ)
                ⊗ₖ arenaDM (Projectivization.mk ℂ v hv)) ((idxArenaEquiv e).symm z.1))
            + (1 + |hg.lift χ.2| * t) * Real.sqrt (Real.exp (-lam * m) ^ 2)) ^ 2 * t) := by
  refine abs_stepShift_released_le e hHa hP (latticeDiracHam_isHermitian (L := L) h J μ)
    (siteSetProj_isHermitian _ X) (siteSetProj_mul_self _ X) hf hb hg hcf hcb hcg κ
    (Projectivization.mk ℂ v hv) z χ (fun s hs0 hsT => ?_) ht0 htT
  obtain ⟨c0, c1⟩ := hclk s hs0 hsT
  refine (arenaObs_detector_confined_le h J μ c x hX hlam.le hY c0 hv hPv).trans ?_
  refine pow_le_pow_left₀ (Real.exp_pos _).le (Real.exp_le_exp.2 ?_) 2
  have e1 : lam * (2 * |J| * Real.sinh lam / lam * τ₀) = 2 * |J| * Real.sinh lam * τ₀ := by
    field_simp
  have h1 := mul_le_mul_of_nonneg_left hout hlam.le
  rw [mul_add, mul_add, e1] at h1
  have h2 : 2 * |J| * Real.sinh lam
        * releasedFibreClock e Ha P (latticeDiracHam (L := L) α β J μ)
          (siteSetProj (Prod.fst : (ι → ZMod L) × S → ι → ZMod L) X) hf hb hcf hcb κ
          (hg.lift χ.2) s z
      ≤ 2 * |J| * Real.sinh lam * τ₀ := by
    refine mul_le_mul_of_nonneg_left c1 ?_
    have := Real.sinh_nonneg_iff.2 hlam.le
    positivity
  linarith

end EveryFibre

end CSD.RecordLayer

end
