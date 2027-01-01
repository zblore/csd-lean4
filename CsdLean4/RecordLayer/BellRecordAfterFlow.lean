/-
Copyright (c) 2026 Zayn Blore. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zayn Blore
-/
module

public import CsdLean4.RecordLayer.BellRecordAtTwoSites
public import CsdLean4.RecordLayer.RecordNetworkOnLattice
public import CsdLean4.RecordLayer.UnifiedTriFibre

/-!
# The Bell record after the flow: readings confined to two regions

**Category:** 7-SigmaLayer (the record layer). The author's programme "Emergence of
Lorentzian Spacetime and Relativistic Causality from Sigma" (2026-12-31), item M1 of
`specs/lorentzian-causality-programme.md` §7, third statement; BACKLOG #449. No new
assumption.

**What was there.** `RecordLayer/BellRecordAtTwoSites.lean` reads the singlet's four weights
at two sites of the lattice before any flow, and says that after the flow nothing is proved.

**What is here.** The pair flows for a time `t` with the lattice Dirac energy on each
particle and no term between them. The Dirac energy mixes the internal index with the
place, so the readings that carry the weights at `t` are not the spin projectors on two
sites: they are those projectors carried by the flow, `W A Wᴴ` with `W` the one-particle
propagator. Cut to a region `R` around the starting site they are supported in `R`, and the
cut costs the cone's tail.

* `exp_smul_twoBody` — the pair's propagator is `W ⊗ W`;
* ★★ `arenaObs_flowed_coincidence` — **carried readings give the weights exactly**: after
  the pair's flow, `(W A Wᴴ) ⊗ (W B Wᴴ)` reads what `A ⊗ B` read before it, on every ray;
* `norm_sub_compress_le` — cutting a carried reading to a region costs twice the
  propagator's norm from the site to the region's complement;
* ★★ `abs_arenaObs_compressed_coincidence_sub_le` — the coincidence of the two cut readings
  is within `2 (ε_A + ε_B) ‖A‖ ‖B‖` of the weight before the flow;
* `norm_far_propagator_site_le` — on the torus, from one site to any set at distance at
  least `r` from it: at most `N exp(−λ r + 2|J| sinh(λ) t)`, `N` the number of sites;
* ★★★ `abs_arenaObs_flowed_coincidence_torus_le` — on the torus, with regions `R_A`, `R_B`
  containing every site within `r` of `xA`, `xB`: the coincidence of the two readings cut to
  the regions, after the flow, is within `4 N exp(−λ r + 2|J| sinh(λ) t) ‖A‖ ‖B‖` of the
  weight before the flow, for every ray of the pair;
* `siteSuppG_compress` — the cut readings are supported in their regions;
* ★★★ `bell_weights_after_flow` — **the singlet's four weights after the flow**: for the
  singlet placed at `xA`, `xB`, the readings confined to `R_A`, `R_B` have coincidence
  weight within `4 N exp(−λ r + 2|J| sinh(λ) t)` of `P_st a b s t`.

## Exact scope

* **The readings at `t` are the carried ones**, cut to the regions. That the spin
  projectors themselves, on two sites or on two regions, give the singlet's weights at `t`
  is neither proved nor refuted here.
* **The regions need not be disjoint.** They are when `2 r` is less than the distance of
  the two sites and the regions are the two balls; nothing here uses it.
* **The tail carries the number of sites `N`**: the bound sums over the sites outside the
  region. For `r` beyond `v_λ t` by a margin `m` it is `N e^{−λ m}`; it is not uniform in
  the size of the torus.
* **No CHSH value at `t` is stated.** Sixteen weights each within the tail give it within
  sixteen tails; it is not written.
* **The flow is the free one**: the lattice Dirac energy on each particle, no apparatus
  term, no term between the particles. The hop is supplied (UA-8), the flow time's order
  is supplied (UA-7).
* **Expectations of a ray.** No record of an outcome is formed by a flow here; that is
  `RecordLayer/BellOutcomeRecordOnLattice.lean` (UD-561). Distinguishable factors.

References: `specs/future-work.md` (records to spacetime); `specs/BACKLOG.md` #449, #131;
`specs/lorentzian-causality-programme.md` (§7 M1, §13, §14);
`specs/unified-record-spacetime-plan.md` (UA-7, UA-8, UD-549, UD-550);
`RecordLayer/BellRecordAtTwoSites.lean` (`bell_weights_at_two_sites`, `latticeSinglet`,
`atSite`); `RecordLayer/RecordNetworkOnLattice.lean`
(`norm_siteSetProj_propagator_round_le`); `RecordLayer/TwoParticleLatticeWings.lean`
(`twoBody`); `CV/ProductRay.lean` (`kronU`, `exp_smul_kronecker_one`,
`exp_smul_one_kronecker`); `RecordLayer/UnifiedDiracClock.lean` (`idxFreeU`);
`RecordLayer/UnifiedTriFibre.lean` (`norm_le_one_of_isHermitian_idem`);
`CV/ArenaBridge.lean` (`arenaObs_kick_conj`, `arenaObs_sub_le`).
-/

@[expose] public section

noncomputable section

open CSD.CV CSD.LF3 CSD.LF4 Matrix NormedSpace
open scoped Matrix.Norms.L2Operator Kronecker

namespace CSD.RecordLayer

/-! ### Carried readings and their cut to a region -/

section General

variable {ν κ : Type*} [Fintype ν] [DecidableEq ν] [Fintype κ] [DecidableEq κ]

/-- **The pair's propagator is the product of the two particles'.** -/
theorem exp_smul_twoBody (X : Matrix ν ν ℂ) (t : ℝ) :
    exp (t • twoBody X) = exp (t • X) ⊗ₖ exp (t • X) := by
  have hc : Commute (X ⊗ₖ (1 : Matrix ν ν ℂ)) ((1 : Matrix ν ν ℂ) ⊗ₖ X) :=
    kronecker_one_mul_one_kronecker_comm X X
  unfold twoBody
  rw [smul_add, Matrix.exp_add_of_commute _ _ ((hc.smul_left t).smul_right t),
    exp_smul_kronecker_one, exp_smul_one_kronecker, ← Matrix.mul_kronecker_mul,
    Matrix.mul_one, Matrix.one_mul]

theorem norm_kronecker_le (X : Matrix ν ν ℂ) (Y : Matrix κ κ ℂ) : ‖X ⊗ₖ Y‖ ≤ ‖X‖ * ‖Y‖ := by
  have e : X ⊗ₖ Y = (X ⊗ₖ (1 : Matrix κ κ ℂ)) * ((1 : Matrix ν ν ℂ) ⊗ₖ Y) := by
    rw [← Matrix.mul_kronecker_mul, Matrix.mul_one, Matrix.one_mul]
  rw [e]
  exact (norm_mul_le _ _).trans (mul_le_mul (norm_kronecker_one_le X) (norm_one_kronecker_le Y)
    (norm_nonneg _) (norm_nonneg _))

omit [Fintype ν] [Fintype κ] [DecidableEq ν] [DecidableEq κ] in
theorem kronecker_sub_kronecker (T C : Matrix ν ν ℂ) (T' C' : Matrix κ κ ℂ) :
    T ⊗ₖ T' - C ⊗ₖ C' = (T - C) ⊗ₖ T' + C ⊗ₖ (T' - C') := by
  ext ⟨a, b⟩ ⟨c, d⟩
  simp only [Matrix.add_apply, Matrix.sub_apply, Matrix.kroneckerMap_apply]
  ring

/-- ★★ **Carried readings give the weights exactly.** With the pair's propagator `W ⊗ W`,
the coincidence of `W A Wᴴ` and `W B Wᴴ` after the flow reads what `A ⊗ B` read before it. -/
theorem arenaObs_flowed_coincidence (W : Matrix.unitaryGroup ν ℂ) (A B : Matrix ν ν ℂ)
    (p : GenArena (ν × ν)) :
    arenaObs ((W.val * A * (W.val)ᴴ) ⊗ₖ (W.val * B * (W.val)ᴴ)) (arenaKick (kronU W W) p)
      = arenaObs (A ⊗ₖ B) p := by
  have hW : (W.val)ᴴ * W.val = 1 := by
    have hmem := W.property
    rwa [Matrix.mem_unitaryGroup_iff', Matrix.star_eq_conjTranspose] at hmem
  have e : ∀ A : Matrix ν ν ℂ, (W.val)ᴴ * (W.val * A * (W.val)ᴴ) * W.val = A := fun A => by
    rw [show (W.val)ᴴ * (W.val * A * (W.val)ᴴ) * W.val
        = ((W.val)ᴴ * W.val) * A * ((W.val)ᴴ * W.val) by simp only [Matrix.mul_assoc], hW,
      Matrix.one_mul, Matrix.mul_one]
  rw [arenaObs_kick_conj]
  congr 1
  show star (W.val ⊗ₖ W.val) * _ * (W.val ⊗ₖ W.val) = _
  rw [Matrix.star_eq_conjTranspose, Matrix.conjTranspose_kronecker,
    ← Matrix.mul_kronecker_mul, ← Matrix.mul_kronecker_mul, e, e]

/-- **Cutting a carried reading to a region.** `P` the region's projector, `Px` the
starting site's, `A` on the starting site: the cut costs twice the propagator's norm from
the site to the region's complement. -/
theorem norm_sub_compress_le {W P Px A : Matrix ν ν ℂ} (hW : ‖W‖ ≤ 1) (hP : ‖P‖ ≤ 1)
    (hPh : Pᴴ = P) (hPxh : Pxᴴ = Px) (hA1 : Px * A = A) (hA2 : A * Px = A) {ε : ℝ}
    (hε : ‖(1 - P) * W * Px‖ ≤ ε) :
    ‖W * A * Wᴴ - P * (W * A * Wᴴ) * P‖ ≤ 2 * ε * ‖A‖ := by
  have hε0 : 0 ≤ ε := (norm_nonneg _).trans hε
  have hWh : ‖Wᴴ‖ ≤ 1 := by rwa [Matrix.l2_opNorm_conjTranspose]
  have hadj : Px * Wᴴ * (1 - P) = ((1 - P) * W * Px)ᴴ := by
    rw [Matrix.conjTranspose_mul, Matrix.conjTranspose_mul, Matrix.conjTranspose_sub,
      Matrix.conjTranspose_one, hPh, hPxh, Matrix.mul_assoc]
  have hε' : ‖Px * Wᴴ * (1 - P)‖ ≤ ε := by
    rw [hadj, Matrix.l2_opNorm_conjTranspose]
    exact hε
  have e : W * A * Wᴴ - P * (W * A * Wᴴ) * P
      = ((1 - P) * W * Px) * (A * Wᴴ) + (P * W * A) * (Px * Wᴴ * (1 - P)) := by
    have h1 : ((1 - P) * W * Px) * (A * Wᴴ) = (1 - P) * (W * (Px * A) * Wᴴ) := by
      simp only [Matrix.mul_assoc]
    have h2 : (P * W * A) * (Px * Wᴴ * (1 - P)) = P * (W * (A * Px) * Wᴴ) * (1 - P) := by
      simp only [Matrix.mul_assoc]
    rw [h1, h2, hA1, hA2]
    simp only [Matrix.sub_mul, Matrix.mul_sub, Matrix.one_mul, Matrix.mul_one]
    abel
  rw [e]
  have b1 : ‖((1 - P) * W * Px) * (A * Wᴴ)‖ ≤ ε * ‖A‖ := by
    refine (norm_mul_le _ _).trans (mul_le_mul hε ?_ (norm_nonneg _) hε0)
    exact (norm_mul_le _ _).trans (by nlinarith [norm_nonneg A, norm_nonneg Wᴴ])
  have b2 : ‖(P * W * A) * (Px * Wᴴ * (1 - P))‖ ≤ ‖A‖ * ε := by
    refine (norm_mul_le _ _).trans (mul_le_mul ?_ hε' (norm_nonneg _) (norm_nonneg _))
    have h1 : ‖P * W‖ ≤ 1 :=
      (norm_mul_le _ _).trans (by nlinarith [norm_nonneg P, norm_nonneg W])
    exact (norm_mul_le _ _).trans (by nlinarith [norm_nonneg A, norm_nonneg (P * W)])
  linarith [norm_add_le (((1 - P) * W * Px) * (A * Wᴴ)) ((P * W * A) * (Px * Wᴴ * (1 - P)))]

variable [Nonempty ν]

/-- ★★ **The coincidence of two cut readings after the flow**, against the weight before
it: within `2 (ε_A + ε_B) ‖A‖ ‖B‖`, for every ray of the pair. -/
theorem abs_arenaObs_compressed_coincidence_sub_le (W : Matrix.unitaryGroup ν ℂ)
    {PA PB PxA PxB A B : Matrix ν ν ℂ} (hPA : ‖PA‖ ≤ 1) (hPAh : PAᴴ = PA) (hPB : ‖PB‖ ≤ 1)
    (hPBh : PBᴴ = PB) (hxA : PxAᴴ = PxA) (hxB : PxBᴴ = PxB) (hA1 : PxA * A = A)
    (hA2 : A * PxA = A) (hB1 : PxB * B = B) (hB2 : B * PxB = B) {εA εB : ℝ}
    (hεA : ‖(1 - PA) * W.val * PxA‖ ≤ εA) (hεB : ‖(1 - PB) * W.val * PxB‖ ≤ εB)
    (p : GenArena (ν × ν)) :
    |arenaObs ((PA * (W.val * A * (W.val)ᴴ) * PA) ⊗ₖ (PB * (W.val * B * (W.val)ᴴ) * PB))
          (arenaKick (kronU W W) p)
        - arenaObs (A ⊗ₖ B) p| ≤ 2 * (εA + εB) * ‖A‖ * ‖B‖ := by
  have hWn : ‖W.val‖ ≤ 1 := (CStarRing.norm_of_mem_unitary W.property).le
  have hWh : ‖(W.val)ᴴ‖ ≤ 1 := by rwa [Matrix.l2_opNorm_conjTranspose]
  have hεA0 : 0 ≤ εA := (norm_nonneg _).trans hεA
  have hεB0 : 0 ≤ εB := (norm_nonneg _).trans hεB
  have hT : ∀ X : Matrix ν ν ℂ, ‖W.val * X * (W.val)ᴴ‖ ≤ ‖X‖ := fun X => by
    have h1 : ‖W.val * X‖ ≤ ‖X‖ :=
      (norm_mul_le _ _).trans (by nlinarith [norm_nonneg X, norm_nonneg W.val])
    have h2 := norm_nonneg (W.val * X)
    have h3 := norm_nonneg ((W.val)ᴴ)
    exact (norm_mul_le _ _).trans (by nlinarith)
  have hC : ‖PA * (W.val * A * (W.val)ᴴ) * PA‖ ≤ ‖A‖ := by
    have h0 := hT A
    have h2 := norm_nonneg PA
    have h3 := norm_nonneg (W.val * A * (W.val)ᴴ)
    have h1 : ‖PA * (W.val * A * (W.val)ᴴ)‖ ≤ ‖A‖ :=
      (norm_mul_le _ _).trans (by nlinarith)
    have h4 := norm_nonneg (PA * (W.val * A * (W.val)ᴴ))
    exact (norm_mul_le _ _).trans (by nlinarith)
  have dA := norm_sub_compress_le hWn hPA hPAh hxA hA1 hA2 hεA
  have dB := norm_sub_compress_le hWn hPB hPBh hxB hB1 hB2 hεB
  rw [← arenaObs_flowed_coincidence W A B p]
  refine (arenaObs_sub_le _ _ _).trans ?_
  rw [← norm_neg, neg_sub, kronecker_sub_kronecker]
  refine (norm_add_le _ _).trans ?_
  have k1 := norm_kronecker_le (W.val * A * (W.val)ᴴ - PA * (W.val * A * (W.val)ᴴ) * PA)
    (W.val * B * (W.val)ᴴ)
  have k2 := norm_kronecker_le (PA * (W.val * A * (W.val)ᴴ) * PA)
    (W.val * B * (W.val)ᴴ - PB * (W.val * B * (W.val)ᴴ) * PB)
  have m1 : ‖W.val * A * (W.val)ᴴ - PA * (W.val * A * (W.val)ᴴ) * PA‖
      * ‖W.val * B * (W.val)ᴴ‖ ≤ 2 * εA * ‖A‖ * ‖B‖ :=
    mul_le_mul dA (hT B) (norm_nonneg _) (by positivity)
  have m2 : ‖PA * (W.val * A * (W.val)ᴴ) * PA‖
      * ‖W.val * B * (W.val)ᴴ - PB * (W.val * B * (W.val)ᴴ) * PB‖
        ≤ ‖A‖ * (2 * εB * ‖B‖) :=
    mul_le_mul hC dB (norm_nonneg _) (norm_nonneg _)
  linarith

end General

/-! ### Projectors on sets of sites -/

section SiteSets

variable {V n : Type*} [DecidableEq n]

/-- A matrix supported on `X` is fixed by the projector on `X`, on the left. -/
theorem siteSetProj_mul_of_siteSuppG [Fintype n] {σ : n → V} {X : Set V}
    [DecidablePred (· ∈ X)] {A : Matrix n n ℂ} (hA : SiteSuppG σ X A) :
    siteSetProj σ X * A = A := by
  ext p q
  rw [siteSetProj, Matrix.diagonal_mul]
  by_cases h0 : A p q = 0
  · rw [h0, mul_zero]
  · simp [(hA p q h0).1]

/-- And on the right. -/
theorem mul_siteSetProj_of_siteSuppG [Fintype n] {σ : n → V} {X : Set V}
    [DecidablePred (· ∈ X)] {A : Matrix n n ℂ} (hA : SiteSuppG σ X A) :
    A * siteSetProj σ X = A := by
  ext p q
  rw [siteSetProj, Matrix.mul_diagonal]
  by_cases h0 : A p q = 0
  · rw [h0, zero_mul]
  · simp [(hA p q h0).2]

/-- **A reading cut to a region is supported in the region.** -/
theorem siteSuppG_compress [Fintype n] (σ : n → V) (X : Set V) [DecidablePred (· ∈ X)]
    (T : Matrix n n ℂ) : SiteSuppG σ X (siteSetProj σ X * T * siteSetProj σ X) := by
  intro p q h
  rw [siteSetProj, Matrix.mul_diagonal, Matrix.diagonal_mul] at h
  constructor
  · by_contra hp
    exact h (by simp [hp])
  · by_contra hq
    exact h (by simp [hq])

/-- The complement's projector. -/
theorem one_sub_siteSetProj (σ : n → V) (X : Set V) [DecidablePred (· ∈ X)]
    [DecidablePred (· ∈ Xᶜ)] : 1 - siteSetProj σ X = siteSetProj σ Xᶜ := by
  ext p q
  by_cases hpq : p = q
  · subst hpq
    by_cases hp : σ p ∈ X
    · simp [siteSetProj, hp]
    · simp [siteSetProj, hp]
  · simp [siteSetProj, Matrix.diagonal_apply_ne _ hpq, Matrix.one_apply_ne hpq]

/-- The projector on a set is the sum of the projectors on its sites. -/
theorem siteSetProj_eq_sum [Fintype V] [DecidableEq V] (σ : n → V) (Y : Set V)
    [DecidablePred (· ∈ Y)] :
    siteSetProj σ Y
      = ∑ y ∈ Finset.univ.filter (· ∈ Y), siteSetProj σ ({y} : Set V) := by
  ext p q
  rw [Matrix.sum_apply]
  by_cases hpq : p = q
  · subst hpq
    simp only [siteSetProj, Matrix.diagonal_apply_eq, Set.mem_singleton_iff]
    rw [Finset.sum_ite_eq]
    simp
  · simp only [siteSetProj, Matrix.diagonal_apply_ne _ hpq]
    simp

end SiteSets

/-! ### The torus -/

section Torus

variable {ι S : Type*} [Fintype ι] [DecidableEq ι] [Fintype S] [DecidableEq S] [Nonempty S]
  {L : ℕ} [NeZero L] {α : ι → Matrix S S ℂ} {β : Matrix S S ℂ}

/-- **From one site to any set at distance at least `r` from it**: the propagator's norm
is at most `N exp(−λ r + 2|J| sinh(λ) t)`, `N` the number of sites. -/
theorem norm_far_propagator_site_le (h : IsCliffordFamily α β) (J μ : ℝ)
    (x₀ : ι → ZMod L) {Y : Set (ι → ZMod L)} [DecidablePred (· ∈ Y)] {lam r : ℝ}
    (hlam : 0 ≤ lam) (hY : ∀ y ∈ Y, r ≤ siteDist L x₀ y) {t : ℝ} (ht : 0 ≤ t) :
    ‖siteSetProj (Prod.fst : (ι → ZMod L) × S → ι → ZMod L) Y
        * exp (t • ((-Complex.I) • latticeDiracHam (L := L) α β J μ))
        * siteSetProj (Prod.fst : (ι → ZMod L) × S → ι → ZMod L) {x₀}‖
      ≤ (Fintype.card (ι → ZMod L) : ℝ)
        * Real.exp (-lam * r + 2 * |J| * Real.sinh lam * t) := by
  rw [siteSetProj_eq_sum Prod.fst Y, Finset.sum_mul, Finset.sum_mul]
  refine (norm_sum_le _ _).trans ?_
  have hterm : ∀ y ∈ Finset.univ.filter (· ∈ Y),
      ‖siteSetProj (Prod.fst : (ι → ZMod L) × S → ι → ZMod L) {y}
          * exp (t • ((-Complex.I) • latticeDiracHam (L := L) α β J μ))
          * siteSetProj (Prod.fst : (ι → ZMod L) × S → ι → ZMod L) {x₀}‖
        ≤ Real.exp (-lam * r + 2 * |J| * Real.sinh lam * t) := by
    intro y hy
    have hyY : y ∈ Y := (Finset.mem_filter.1 hy).2
    have hb := norm_siteSetProj_propagator_round_le (S := S) h J μ x₀ y (X := {y})
      (Y := {x₀}) (fun z hz => hz) (ρ := 0) hlam
      (fun z hz => by
        rw [Set.mem_singleton_iff.1 hz]
        simp [siteDist, ringDist0_zero]) ht
    refine hb.trans (Real.exp_le_exp.2 ?_)
    have := mul_le_mul_of_nonneg_left (hY y hyY) hlam
    linarith
  refine (Finset.sum_le_card_nsmul _ _ _ hterm).trans ?_
  rw [nsmul_eq_mul]
  refine mul_le_mul_of_nonneg_right ?_ (Real.exp_pos _).le
  exact_mod_cast Finset.card_le_univ _

/-- ★★★ **The coincidence of two confined readings after the flow, on the torus.** `A` on
the site `xA`, `B` on the site `xB`; the regions `R_A`, `R_B` contain every site within `r`
of `xA`, `xB`. After the pair's free flow for the time `t ≥ 0`, the carried readings cut to
the regions have coincidence within `4 N exp(−λ r + 2|J| sinh(λ) t) ‖A‖ ‖B‖` of the weight
of `A ⊗ B` before the flow, for every ray `p` of the pair. -/
theorem abs_arenaObs_flowed_coincidence_torus_le (h : IsCliffordFamily α β) (J μ : ℝ)
    (xA xB : ι → ZMod L) {RA RB : Set (ι → ZMod L)} [DecidablePred (· ∈ RA)]
    [DecidablePred (· ∈ RB)] {A B : Matrix ((ι → ZMod L) × S) ((ι → ZMod L) × S) ℂ}
    (hA : SiteSuppG Prod.fst {xA} A) (hB : SiteSuppG Prod.fst {xB} B) {lam r : ℝ}
    (hlam : 0 ≤ lam) (hRA : ∀ y, y ∉ RA → r ≤ siteDist L xA y)
    (hRB : ∀ y, y ∉ RB → r ≤ siteDist L xB y) {t : ℝ} (ht : 0 ≤ t)
    (p : GenArena (((ι → ZMod L) × S) × ((ι → ZMod L) × S))) :
    |arenaObs
          ((siteSetProj Prod.fst RA
              * ((idxFreeU (latticeDiracHam_isHermitian (L := L) h J μ) t).val * A
                * ((idxFreeU (latticeDiracHam_isHermitian (L := L) h J μ) t).val)ᴴ)
              * siteSetProj Prod.fst RA)
            ⊗ₖ (siteSetProj Prod.fst RB
              * ((idxFreeU (latticeDiracHam_isHermitian (L := L) h J μ) t).val * B
                * ((idxFreeU (latticeDiracHam_isHermitian (L := L) h J μ) t).val)ᴴ)
              * siteSetProj Prod.fst RB))
          (arenaKick (kronU (idxFreeU (latticeDiracHam_isHermitian (L := L) h J μ) t)
            (idxFreeU (latticeDiracHam_isHermitian (L := L) h J μ) t)) p)
        - arenaObs (A ⊗ₖ B) p|
      ≤ 4 * ((Fintype.card (ι → ZMod L) : ℝ)
          * Real.exp (-lam * r + 2 * |J| * Real.sinh lam * t)) * ‖A‖ * ‖B‖ := by
  have far : ∀ (x : ι → ZMod L) (R : Set (ι → ZMod L)) [DecidablePred (· ∈ R)],
      (∀ y, y ∉ R → r ≤ siteDist L x y) →
      ‖(1 - siteSetProj (Prod.fst : (ι → ZMod L) × S → ι → ZMod L) R)
          * (idxFreeU (latticeDiracHam_isHermitian (L := L) h J μ) t).val
          * siteSetProj (Prod.fst : (ι → ZMod L) × S → ι → ZMod L) {x}‖
        ≤ (Fintype.card (ι → ZMod L) : ℝ)
          * Real.exp (-lam * r + 2 * |J| * Real.sinh lam * t) := by
    intro x R _ hR
    have : DecidablePred (· ∈ Rᶜ) := Classical.decPred _
    rw [one_sub_siteSetProj, idxFreeU_val]
    exact norm_far_propagator_site_le (Y := Rᶜ) h J μ x hlam (fun y hy => hR y hy) ht
  have hb := abs_arenaObs_compressed_coincidence_sub_le
    (idxFreeU (latticeDiracHam_isHermitian (L := L) h J μ) t)
    (norm_siteSetProj_le Prod.fst RA) (siteSetProj_isHermitian Prod.fst RA).eq
    (norm_siteSetProj_le Prod.fst RB) (siteSetProj_isHermitian Prod.fst RB).eq
    (siteSetProj_isHermitian Prod.fst {xA}).eq (siteSetProj_isHermitian Prod.fst {xB}).eq
    (siteSetProj_mul_of_siteSuppG hA) (mul_siteSetProj_of_siteSuppG hA)
    (siteSetProj_mul_of_siteSuppG hB) (mul_siteSetProj_of_siteSuppG hB)
    (far xA RA hRA) (far xB RB hRB) p
  refine hb.trans (le_of_eq ?_)
  ring

end Torus

/-! ### The singlet's weights after the flow -/

section Singlet

variable {ι : Type*} [Fintype ι] [DecidableEq ι] {L : ℕ} [NeZero L]
  {α : ι → Matrix (Fin 2) (Fin 2) ℂ} {β : Matrix (Fin 2) (Fin 2) ℂ}

theorem atSite_isHermitian {Q S : Type*} [DecidableEq Q] (x : Q) {A : Matrix S S ℂ}
    (hA : A.IsHermitian) : (atSite x A).IsHermitian := by
  ext i j
  rw [Matrix.conjTranspose_apply, atSite_apply, atSite_apply]
  by_cases hi : i.1 = x
  · by_cases hj : j.1 = x
    · simp only [hi, hj, and_self, ite_true]
      have h1 := congrFun (congrFun hA.eq i.2) j.2
      rwa [Matrix.conjTranspose_apply] at h1
    · simp [hj]
  · simp [hi]

theorem atSite_mul_atSite {Q S : Type*} [DecidableEq Q] [Fintype Q] [Fintype S] (x : Q)
    (A B : Matrix S S ℂ) : atSite x A * atSite x B = atSite x (A * B) := by
  ext i j
  simp only [Matrix.mul_apply, atSite_apply, Fintype.sum_prod_type]
  by_cases hi : i.1 = x
  · by_cases hj : j.1 = x
    · simp [hi, hj]
    · simp [hj]
  · simp [hi]

theorem norm_atSite_spinProj_le {Q : Type*} [DecidableEq Q] [Fintype Q] (x : Q) (s : Sign)
    (a : DetectorSetting) : ‖atSite x (spinProj s a)‖ ≤ 1 :=
  norm_le_one_of_isHermitian_idem (atSite_isHermitian x (spinProj_isHermitian s a))
    (by rw [atSite_mul_atSite, spinProj_idem])

/-- ★★★ **The singlet's four weights after the flow, read in two regions.** The singlet
placed at `xA`, `xB`; the regions `R_A`, `R_B` contain every site within `r` of `xA`, `xB`.
After the pair's free flow for the time `t ≥ 0`, the carried spin projectors cut to the two
regions have coincidence weight within `4 N exp(−λ r + 2|J| sinh(λ) t)` of
`P_st a b s t`. -/
theorem bell_weights_after_flow (h : IsCliffordFamily α β) (J μ : ℝ) (xA xB : ι → ZMod L)
    {RA RB : Set (ι → ZMod L)} [DecidablePred (· ∈ RA)] [DecidablePred (· ∈ RB)]
    {lam r : ℝ} (hlam : 0 ≤ lam) (hRA : ∀ y, y ∉ RA → r ≤ siteDist L xA y)
    (hRB : ∀ y, y ∉ RB → r ≤ siteDist L xB y) {t : ℝ} (ht : 0 ≤ t) (s s' : Sign)
    (a b : DetectorSetting) :
    |arenaObs
          ((siteSetProj Prod.fst RA
              * ((idxFreeU (latticeDiracHam_isHermitian (L := L) h J μ) t).val
                * atSite xA (spinProj s a)
                * ((idxFreeU (latticeDiracHam_isHermitian (L := L) h J μ) t).val)ᴴ)
              * siteSetProj Prod.fst RA)
            ⊗ₖ (siteSetProj Prod.fst RB
              * ((idxFreeU (latticeDiracHam_isHermitian (L := L) h J μ) t).val
                * atSite xB (spinProj s' b)
                * ((idxFreeU (latticeDiracHam_isHermitian (L := L) h J μ) t).val)ᴴ)
              * siteSetProj Prod.fst RB))
          (arenaKick (kronU (idxFreeU (latticeDiracHam_isHermitian (L := L) h J μ) t)
            (idxFreeU (latticeDiracHam_isHermitian (L := L) h J μ) t))
            (latticeSinglet xA xB))
        - P_st a b s s'|
      ≤ 4 * ((Fintype.card (ι → ZMod L) : ℝ)
          * Real.exp (-lam * r + 2 * |J| * Real.sinh lam * t)) := by
  have hb := abs_arenaObs_flowed_coincidence_torus_le h J μ xA xB
    (siteSuppG_atSite xA (spinProj s a)) (siteSuppG_atSite xB (spinProj s' b)) hlam hRA hRB
    ht (latticeSinglet xA xB)
  rw [bell_weights_at_two_sites] at hb
  refine hb.trans ?_
  have hN : (0 : ℝ) ≤ 4 * ((Fintype.card (ι → ZMod L) : ℝ)
      * Real.exp (-lam * r + 2 * |J| * Real.sinh lam * t)) := by positivity
  have h1 := norm_atSite_spinProj_le xA s a
  have h2 := norm_atSite_spinProj_le xB s' b
  calc 4 * ((Fintype.card (ι → ZMod L) : ℝ)
          * Real.exp (-lam * r + 2 * |J| * Real.sinh lam * t))
        * ‖atSite xA (spinProj s a)‖ * ‖atSite xB (spinProj s' b)‖
      ≤ 4 * ((Fintype.card (ι → ZMod L) : ℝ)
          * Real.exp (-lam * r + 2 * |J| * Real.sinh lam * t)) * 1 * 1 :=
        mul_le_mul (mul_le_mul_of_nonneg_left h1 hN) h2 (norm_nonneg _) (by positivity)
    _ = _ := by ring

/-- The pair's propagator used above is the flow of the pair's energy of
`RecordLayer/TwoParticleLatticeWings.lean`, with no apparatus term. -/
theorem kronU_idxFreeU_val (h : IsCliffordFamily α β) (J μ t : ℝ) :
    (kronU (idxFreeU (latticeDiracHam_isHermitian (L := L) h J μ) t)
        (idxFreeU (latticeDiracHam_isHermitian (L := L) h J μ) t)).val
      = exp (t • twoBody ((-Complex.I) • latticeDiracHam (L := L) α β J μ)) := by
  rw [exp_smul_twoBody]
  rfl

end Singlet

end CSD.RecordLayer

end
