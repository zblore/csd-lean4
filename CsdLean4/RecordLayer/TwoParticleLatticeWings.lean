/-
Copyright (c) 2026 Zayn Blore. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zayn Blore
-/
module

public import CsdLean4.RecordLayer.RecordToRecordCone
public import CsdLean4.RecordLayer.BellApparatusInArena
public import CsdLean4.RecordLayer.SharedClockOpenStarts
public import CsdLean4.RecordLayer.UnifiedReleasedTransit

/-!
# Two particles on the torus: one wing's reading against the other wing's setting

**Category:** 7-SigmaLayer (the record layer). The author's programme "Emergence of
Lorentzian Spacetime and Relativistic Causality from Sigma" (2026-12-31), item M1 of
`specs/lorentzian-causality-programme.md` §7, first statement; BACKLOG #449. No new
assumption.

**What was there.** The corpus's Bell record is on a sixteen-dimensional arena whose two
wings are joined by a graph put in by hand, with no edge between them (`CV/TwoWingCone.lean`):
there no-signalling is exact and there are no places. `RecordLayer/RecordToRecordCone.lean`
bounds, on the torus, what an apparatus near one site does to a reading at another, for one
carrier.

**What is here.** Two carriers on one torus: the index is a pair of the lattice's indices,
and the energy of a matrix `X` of one carrier is `X ⊗ 1 + 1 ⊗ X` (`twoBody X`): both
particles have the same law, and an apparatus at a place couples to whichever particle is
there. No term joins the two particles. A joint ray of the pair may be entangled in any
way; the singlet in the internal space with the two particles at two places is one such.

* `twoBody`, `twoBody_sub`, `twoBody_conjTranspose_neg`, `norm_twoBody_le`;
* ★ `heisenbergFlow_add_of_commute` — with two commuting generators, an observable that
  commutes with the second evolves by the first alone;
* ★★ `heisenbergFlow_twoBody` — **the pair's flow of a one-particle observable is the
  one-particle flow of it**: `τ_t^{X ⊗ 1 + 1 ⊗ X}(D ⊗ 1 + 1 ⊗ D) = τ_t^X(D) ⊗ 1 + 1 ⊗ τ_t^X(D)`;
* ★★★ `abs_arenaObs_pair_two_settings_torus_le` — **two settings of the other wing's
  apparatus, any joint ray.** The apparatus near the site `c` is a Hermitian term `V` or `V'`
  of one carrier's energy, supported within `ρ` of `c`. Wing A reads "a particle is on the
  site `x`, in the state `D` picks": the observable `D ⊗ 1 + 1 ⊗ D`. After the flow time
  `t`, for **every** ray of the pair, the reading differs between the two settings by at
  most `4 ‖D‖ (‖V‖ + ‖V'‖) exp(−λ (siteDist c x − ρ) + 2|J| sinh(λ) t) · t`;
* ★★★ `abs_arenaObs_pair_two_settings_outside_cone` — outside the cone by `m`: at most
  `4 ‖D‖ (‖V‖ + ‖V'‖) e^{−λ m} t`.

## What this establishes

An entangled pair on the lattice cannot be used to signal faster than the cone, up to the
tail: wing A's statistics of any one-particle reading at its place are the same for every
setting of wing B's apparatus, whatever the pair's joint ray. The bound does not look at
the ray, so the pair's nonseparability gives nothing more than a single carrier would.

## Exact scope

* **A bound with a tail**, linear in the flow time, as in `RecordToRecordCone.lean`.
* **Not exact, and it should not be.** With the two particles as two tensor factors and an
  apparatus that acted on one particle only, wing A's reading of the other particle would
  not depend on the setting at all (`heisenbergFlow_local_sum`). Here the apparatus acts on
  whichever particle is at its place, so particle one is affected if it is there; the cone
  bounds that.
* **The apparatus at B is a constant term of the energy**: the fibre where its pointer does
  not act back. Wing A's own apparatus is not in the energy; its reading is an observable.
* **No Bell record is formed in this module.** That the singlet's four joint weights are
  read at two separated sites, and that their correlations violate the local bound there, is
  not proved here. The theorem holds for every joint ray and so for that one. The
  weights of the placed singlet are `RecordLayer/BellRecordAtTwoSites.lean` (UD-549).
* **Distinguishable factors.** The two particles are two factors of the index; no symmetry
  or antisymmetry of the ray is imposed, and none is needed for the bound.
* **One-particle readings.** A coincidence reading (`D ⊗ D'`) is not treated.
* **The flow times' order is supplied** (UA-7); the hop is supplied (UA-8).

References: `specs/future-work.md` (records to spacetime); `specs/BACKLOG.md` #449, #131;
`specs/lorentzian-causality-programme.md` (§7 M1, §12);
`specs/unified-record-spacetime-plan.md` (UA-7, UA-8, UA-26, UD-546, UD-548);
`RecordLayer/RecordToRecordCone.lean` (`norm_heisenbergFlow_remote_term_torus_le`);
`RecordLayer/AdaptiveNoSignalling.lean` (`heisenbergFlow_local_sum`,
`kronecker_one_mul_one_kronecker_comm`); `RecordLayer/BellApparatusInArena.lean`
(`heisenbergFlow_kronecker_one`); `CV/ProductRay.lean` (`exp_smul_one_kronecker`);
`CV/TwoWingCone.lean` (`spacelike_twoWing`, the graph put in by hand);
`LF6/TwoWingBell.lean` (the Bell record on the sixteen-dimensional arena).
-/

@[expose] public section

noncomputable section

open CSD.CV CSD.LF4 Matrix NormedSpace
open scoped Matrix.Norms.L2Operator Kronecker

namespace CSD.RecordLayer

/-! ### One-particle matrices on the pair -/

section TwoBody

variable {ν : Type*} [Fintype ν] [DecidableEq ν]

/-- **A one-particle matrix on the pair**: `X ⊗ 1 + 1 ⊗ X`. For an energy it is two
particles with the same law and no term between them; for an observable it reads either
particle. -/
def twoBody (X : Matrix ν ν ℂ) : Matrix (ν × ν) (ν × ν) ℂ :=
  X ⊗ₖ (1 : Matrix ν ν ℂ) + (1 : Matrix ν ν ℂ) ⊗ₖ X

omit [Fintype ν] in
theorem twoBody_sub (X Y : Matrix ν ν ℂ) : twoBody (X - Y) = twoBody X - twoBody Y := by
  ext ⟨a, b⟩ ⟨c, d⟩
  simp only [twoBody, Matrix.add_apply, Matrix.sub_apply, Matrix.kroneckerMap_apply]
  ring

omit [Fintype ν] in
theorem twoBody_conjTranspose_neg {X : Matrix ν ν ℂ} (h : Xᴴ = -X) :
    (twoBody X)ᴴ = -twoBody X := by
  unfold twoBody
  rw [Matrix.conjTranspose_add, Matrix.conjTranspose_kronecker, Matrix.conjTranspose_kronecker,
    Matrix.conjTranspose_one, h]
  ext ⟨a, b⟩ ⟨c, d⟩
  simp only [Matrix.add_apply, Matrix.neg_apply, Matrix.kroneckerMap_apply]
  ring

theorem norm_twoBody_le (X : Matrix ν ν ℂ) : ‖twoBody X‖ ≤ 2 * ‖X‖ := by
  unfold twoBody
  have h1 := norm_kronecker_one_le (κ := ν) X
  have h2 := norm_one_kronecker_le (ι := ν) X
  linarith [norm_add_le (X ⊗ₖ (1 : Matrix ν ν ℂ)) ((1 : Matrix ν ν ℂ) ⊗ₖ X)]

end TwoBody

section Flow

variable {m : Type*} [Fintype m] [DecidableEq m]

/-- ★ **With two commuting generators, an observable that commutes with the second evolves
by the first alone.** -/
theorem heisenbergFlow_add_of_commute {X Y A : Matrix m m ℂ} (hc : Commute X Y)
    (hA : Commute A Y) (t : ℝ) :
    heisenbergFlow (X + Y) t A = heisenbergFlow X t A := by
  have hpos : NormedSpace.exp (t • (X + Y))
      = NormedSpace.exp (t • X) * NormedSpace.exp (t • Y) := by
    rw [smul_add]
    exact Matrix.exp_add_of_commute _ _ ((hc.smul_left t).smul_right t)
  have hneg : NormedSpace.exp ((-t) • (X + Y))
      = NormedSpace.exp ((-t) • Y) * NormedSpace.exp ((-t) • X) := by
    rw [smul_add, add_comm]
    exact Matrix.exp_add_of_commute _ _ ((hc.symm.smul_left (-t)).smul_right (-t))
  have e : heisenbergFlow (X + Y) t A = heisenbergFlow Y t (heisenbergFlow X t A) := by
    simp only [heisenbergFlow]
    rw [hpos, hneg]
    simp only [Matrix.mul_assoc]
  rw [e]
  refine heisenbergFlow_eq_self_of_commute ?_ t
  have c1 : Commute (NormedSpace.exp ((-t) • X)) Y := (hc.smul_left (-t)).exp_left
  have c2 : Commute (NormedSpace.exp (t • X)) Y := (hc.smul_left t).exp_left
  exact ((c1.mul_left hA).mul_left c2).eq

end Flow

section PairFlow

variable {ν : Type*} [Fintype ν] [DecidableEq ν]

/-- The flow of a generator of the second particle, on an observable of the second
particle. -/
theorem heisenbergFlow_one_kronecker (X A : Matrix ν ν ℂ) (t : ℝ) :
    heisenbergFlow ((1 : Matrix ν ν ℂ) ⊗ₖ X) t ((1 : Matrix ν ν ℂ) ⊗ₖ A)
      = (1 : Matrix ν ν ℂ) ⊗ₖ heisenbergFlow X t A := by
  unfold heisenbergFlow
  rw [exp_smul_one_kronecker, exp_smul_one_kronecker, ← Matrix.mul_kronecker_mul,
    ← Matrix.mul_kronecker_mul, one_mul, one_mul]

/-- ★★ **The pair's flow of a one-particle observable is the one-particle flow of it.** -/
theorem heisenbergFlow_twoBody (X D : Matrix ν ν ℂ) (t : ℝ) :
    heisenbergFlow (twoBody X) t (twoBody D) = twoBody (heisenbergFlow X t D) := by
  have hc : Commute (X ⊗ₖ (1 : Matrix ν ν ℂ)) ((1 : Matrix ν ν ℂ) ⊗ₖ X) :=
    kronecker_one_mul_one_kronecker_comm X X
  have h1 : heisenbergFlow (twoBody X) t (D ⊗ₖ (1 : Matrix ν ν ℂ))
      = heisenbergFlow X t D ⊗ₖ (1 : Matrix ν ν ℂ) := by
    unfold twoBody
    rw [heisenbergFlow_add_of_commute hc (kronecker_one_mul_one_kronecker_comm D X),
      heisenbergFlow_kronecker_one]
  have h2 : heisenbergFlow (twoBody X) t ((1 : Matrix ν ν ℂ) ⊗ₖ D)
      = (1 : Matrix ν ν ℂ) ⊗ₖ heisenbergFlow X t D := by
    unfold twoBody
    rw [add_comm, heisenbergFlow_add_of_commute hc.symm
      (kronecker_one_mul_one_kronecker_comm X D).symm, heisenbergFlow_one_kronecker]
  have hadd : heisenbergFlow (twoBody X) t (twoBody D)
      = heisenbergFlow (twoBody X) t (D ⊗ₖ (1 : Matrix ν ν ℂ))
        + heisenbergFlow (twoBody X) t ((1 : Matrix ν ν ℂ) ⊗ₖ D) := by
    simp only [heisenbergFlow, twoBody, Matrix.mul_add, Matrix.add_mul]
  rw [hadd, h1, h2]
  rfl

end PairFlow

/-! ### One wing's reading against the other wing's setting -/

section Torus

variable {ι S : Type*} [Fintype ι] [DecidableEq ι] [Fintype S] [DecidableEq S] [Nonempty S]
  {L : ℕ} [NeZero L] {α : ι → Matrix S S ℂ} {β : Matrix S S ℂ}

/-- ★★★ **Two settings of the other wing's apparatus, any joint ray of the pair.** Two
carriers on the torus with the lattice Dirac energy plus a term near the site `c`: `V` or
`V'`, the same for both particles. The reading `D ⊗ 1 + 1 ⊗ D`, `D` on the site `x`, after
the flow time `t ≥ 0`, differs between the two settings by at most
`4 ‖D‖ (‖V‖ + ‖V'‖) exp(−λ (siteDist c x − ρ) + 2|J| sinh(λ) t) · t`, for every ray `p` of
the pair. -/
theorem abs_arenaObs_pair_two_settings_torus_le (h : IsCliffordFamily α β) (J μ : ℝ)
    (c x : ι → ZMod L) {Y : Set (ι → ZMod L)}
    {D V V' : Matrix ((ι → ZMod L) × S) ((ι → ZMod L) × S) ℂ}
    (hD : SiteSuppG Prod.fst {x} D) (hVh : V.IsHermitian) (hV : SiteSuppG Prod.fst Y V)
    (hVh' : V'.IsHermitian) (hV' : SiteSuppG Prod.fst Y V') {lam ρ : ℝ} (hlam : 0 ≤ lam)
    (hY : ∀ y ∈ Y, siteDist L c y ≤ ρ) {t : ℝ} (ht : 0 ≤ t)
    {U U' : Matrix.unitaryGroup (((ι → ZMod L) × S) × ((ι → ZMod L) × S)) ℂ}
    (hU : U.val
      = exp (t • twoBody ((-Complex.I) • (latticeDiracHam (L := L) α β J μ + V))))
    (hU' : U'.val
      = exp (t • twoBody ((-Complex.I) • (latticeDiracHam (L := L) α β J μ + V'))))
    (p : GenArena (((ι → ZMod L) × S) × ((ι → ZMod L) × S))) :
    |arenaObs (twoBody D) (arenaKick U p) - arenaObs (twoBody D) (arenaKick U' p)|
      ≤ 4 * ‖D‖ * (‖V‖ + ‖V'‖)
        * Real.exp (-lam * (siteDist L c x - ρ) + 2 * |J| * Real.sinh lam * t) * t := by
  have hH := latticeDiracHam_isHermitian (L := L) h J μ
  have hS : ((-Complex.I) • (latticeDiracHam (L := L) α β J μ + V))ᴴ
      = -((-Complex.I) • (latticeDiracHam (L := L) α β J μ + V)) := by
    rw [Matrix.conjTranspose_smul, (hH.add hVh).eq]
    simp
    exact add_comm _ _
  have hS' : ((-Complex.I) • (latticeDiracHam (L := L) α β J μ + V'))ᴴ
      = -((-Complex.I) • (latticeDiracHam (L := L) α β J μ + V')) := by
    rw [Matrix.conjTranspose_smul, (hH.add hVh').eq]
    simp
    exact add_comm _ _
  rw [arenaObs_kick_conj U (twoBody D) p, arenaObs_kick_conj U' (twoBody D) p, hU, hU',
    star_exp_smul_mul_exp_smul (twoBody_conjTranspose_neg hS) t (twoBody D),
    star_exp_smul_mul_exp_smul (twoBody_conjTranspose_neg hS') t (twoBody D),
    heisenbergFlow_twoBody, heisenbergFlow_twoBody]
  refine (arenaObs_sub_le _ _ p).trans ?_
  rw [← twoBody_sub]
  refine (norm_twoBody_le _).trans ?_
  have h1 := norm_heisenbergFlow_remote_term_torus_le h J μ c x hD hVh hV hlam hY ht
  have h2 := norm_heisenbergFlow_remote_term_torus_le h J μ c x hD hVh' hV' hlam hY ht
  have h3 := norm_sub_le_norm_sub_add_norm_sub
    (heisenbergFlow ((-Complex.I) • (latticeDiracHam (L := L) α β J μ + V)) t D)
    (heisenbergFlow ((-Complex.I) • latticeDiracHam (L := L) α β J μ) t D)
    (heisenbergFlow ((-Complex.I) • (latticeDiracHam (L := L) α β J μ + V')) t D)
  rw [norm_sub_rev (heisenbergFlow ((-Complex.I) • latticeDiracHam (L := L) α β J μ) t D)] at h3
  nlinarith [h1, h2, h3]

/-- ★★★ **Outside the cone by a margin, the pair's reading at one wing is the same for every
setting of the other wing's apparatus, up to the tail**, for every joint ray. -/
theorem abs_arenaObs_pair_two_settings_outside_cone (h : IsCliffordFamily α β) (J μ : ℝ)
    (c x : ι → ZMod L) {Y : Set (ι → ZMod L)}
    {D V V' : Matrix ((ι → ZMod L) × S) ((ι → ZMod L) × S) ℂ}
    (hD : SiteSuppG Prod.fst {x} D) (hVh : V.IsHermitian) (hV : SiteSuppG Prod.fst Y V)
    (hVh' : V'.IsHermitian) (hV' : SiteSuppG Prod.fst Y V') {lam ρ m : ℝ} (hlam : 0 < lam)
    (hY : ∀ y ∈ Y, siteDist L c y ≤ ρ) {t : ℝ} (ht : 0 ≤ t)
    (hout : 2 * |J| * Real.sinh lam / lam * t + ρ + m ≤ siteDist L c x)
    {U U' : Matrix.unitaryGroup (((ι → ZMod L) × S) × ((ι → ZMod L) × S)) ℂ}
    (hU : U.val
      = exp (t • twoBody ((-Complex.I) • (latticeDiracHam (L := L) α β J μ + V))))
    (hU' : U'.val
      = exp (t • twoBody ((-Complex.I) • (latticeDiracHam (L := L) α β J μ + V'))))
    (p : GenArena (((ι → ZMod L) × S) × ((ι → ZMod L) × S))) :
    |arenaObs (twoBody D) (arenaKick U p) - arenaObs (twoBody D) (arenaKick U' p)|
      ≤ 4 * ‖D‖ * (‖V‖ + ‖V'‖) * Real.exp (-lam * m) * t := by
  refine (abs_arenaObs_pair_two_settings_torus_le h J μ c x hD hVh hV hVh' hV' hlam.le hY ht
    hU hU' p).trans ?_
  refine mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 ?_)
    (by positivity)) ht
  have e : lam * (2 * |J| * Real.sinh lam / lam * t) = 2 * |J| * Real.sinh lam * t := by
    field_simp
  have h1 := mul_le_mul_of_nonneg_left hout hlam.le
  rw [mul_add, mul_add, e] at h1
  linarith

end Torus

end CSD.RecordLayer

end
