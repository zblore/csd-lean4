/-
Copyright (c) 2026 Zayn Blore. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zayn Blore
-/
module

public import CsdLean4.RecordLayer.GraphCone
public import CsdLean4.RecordLayer.UnifiedCausalArrival
public import CsdLean4.RecordLayer.UnifiedReleasedReadingOpen
public import CsdLean4.CV.DiracClockChain
public import CsdLean4.Mathlib.Analysis.Matrix.L2OpNormDiagonal
public import CsdLean4.Mathlib.Analysis.Matrix.L2OpNormEntry
public import Mathlib.Analysis.ODE.Gronwall

/-!
# The sharp cone of the lattice Dirac chain

**Category:** 7-SigmaLayer (the record layer). BACKLOG #447, RS6 ("The limiting speed of
physical information"), Task A; obligation UO-32, the upper half; node N4 and item F1 of
`specs/operational-spacetime-architecture.md`. No new assumption.

The propagation bounds of the corpus have the rate `2 ‖H‖` (`RecordLayer/GraphCone.lean`),
which is not the speed of anything. Here the bound has the rate of the generator's hop: for
the lattice Dirac Hamiltonian `diracHam J μ` on a ring, with any term added that acts on one
site at a time, and for every weight `w` on the sites that changes by at most `1` along an
edge and every `λ ≥ 0`,

  `‖e^{λ w} e^{−itH} e^{−λ w}‖ ≤ exp(2 |J| sinh(λ) t)`.

So the amplitude from a site `p` to a site `q` is at most `exp(−λ (w q − w p) + 2|J| sinh(λ) t)`:
the estimate proposed in RS6 is correct as it stands, with `d` the difference of the weight.
The rate `2|J| sinh(λ)/λ` tends to `2|J|` as `λ → 0`, so the bound decays exponentially outside
every cone of speed above `2|J|`.

## What is proved

* ★★ `norm_exp_smul_sq_le` — for any matrix `X` and `t ≥ 0`,
  `‖exp (t X)‖² ≤ exp(‖Xᴴ + X‖ t)`: the growth of a group is set by the Hermitian part of its
  generator, not by its norm;
* `expWeight`, `expWeight_mul_neg`, `exp_smul_expWeight_conj` — the diagonal weight
  `e^{c w}` on the sites and its conjugation of a group;
* `hopS`, `hopS_conjTranspose_mul_self`, `norm_hopS_le_one` — the hop by `s` sites with the
  spinor swap;
* `SiteLocal` — a matrix that acts on one site at a time;
* ★★ `weighted_dirac_symm_eq` — the Hermitian part of the weighted generator: two hops with
  diagonal factors `∓2J sinh(λ (w j − w (j ± 1)))`. The rest energy and every site-local term
  drop out;
* ★★★ `norm_weighted_dirac_propagator_le` — **the weighted propagator**, as displayed above;
* ★★ `norm_dirac_propagator_apply_le` — the amplitude between two indices;
* `sitePr`, ★★★ `norm_sitePr_propagator_sitePr_le` — **region to region**: if `w ≤ 0` on `X` and
  `w ≥ d` on `Y`, then `‖P_Y e^{−itH} P_X‖ ≤ exp(−λ d + 2|J| sinh(λ) t)`;
* ★★★ `abs_arenaObs_dirac_kick_sub_le` — **the response of a remote observable to a local
  kick**: an observable `D` on `Y` and a kick `W` that is the identity off `X`,
  `|⟨D⟩ after the kick − ⟨D⟩ without it| ≤ 2 ‖D‖ ‖W − 1‖ exp(−λ d + 2|J| sinh(λ) t)`;
* `sinh_le_mul_exp`, `coneRate`, `coneRate_pos`, ★★ `two_mul_sinh_coneRate_le`,
  ★★★ `abs_arenaObs_dirac_kick_sub_le_of_outside` — **outside every faster cone.** For every
  `ε > 0`, with `κ = coneRate J ε · ε/2 > 0`, which depends on `J` and `ε` only, the response
  at weight-distance `d ≥ (2|J| + ε) t` is at most `2 ‖D‖ ‖W − 1‖ exp(−κ t)`;
* `EdgeLip`, `norm_weighted_dirac_symm_le`, `sitePr_conjTranspose`, `sitePr_mul_self`,
  `norm_sitePr_le_one`, `siteSignKick_sub_one` — the steps;
* `ringDist0`, `ringDist0_zero`, `edgeLip_ringDist0`,
  ★★★ `abs_arenaObs_dirac_signKick_sub_le` — **an instance**: the ring distance from the site
  `0` as the weight, a sign kick at `0`, the occupancy of any set of sites at ring distance at
  least `d`: it moves by at most `4 exp(−λ d + 2|J| sinh(λ) t)`.

## Exact scope

* **On-site terms.** `μ σ_z` and every added site-local Hermitian term commute with the
  weight. The bound does not depend on them. A detector coupled to an observable of one site
  adds such a term on every fibre of its pointer, so the bound holds with the detector acting
  back on the carrier.
* **Periodic boundaries.** The weight is a function on the ring, so it cannot grow all the
  way round: the difference `w q − w p` is at most the ring distance. The bound says nothing
  beyond half the ring.
* **Source support.** The source enters through a set `X` on which `w ≤ 0`; a source of
  several sites costs nothing beyond that.
* **An upper bound.** Nothing here says that anything arrives. The lower half of UO-32 is
  owed (BACKLOG #447, RS6 Task B).
* **One space dimension, nearest-neighbour hop.** For the torus in `d` dimensions the same
  argument gives the rate `2|J| Σ_i sinh(λ |n_i|)` for a weight along `n`, which depends on
  the direction; it is not proved here.
* **Flow time and lattice units.** `t` is the flow parameter and distances are in sites. With
  the spacing `a` and `J = c/(2a)` (`scaledHop`) the speed `2|J|` sites per unit time is `c`.

References: `specs/BACKLOG.md` #447 (RS6), ~~#361~~, #297; `specs/unified-record-spacetime-plan.md`
(§9.7, UO-32, UA-8, UA-14, UD-230, UD-231, UD-247, UD-372);
`specs/operational-spacetime-architecture.md` (N4, F1, S6); `CV/DiracClockChain.lean`
(`diracHam`); `RecordLayer/GraphCone.lean` (`norm_commutator_graph_le`);
`CV/LocalLiebRobinson.lean`; `Mathlib/Analysis/Matrix/DuhamelBound.lean`
(`l2_opNorm_exp_smul_skew`); Bravyi, Hastings and Verstraete, *Phys. Rev. Lett.* **97**, 050401
(2006); `specs/future-work.md`.
-/

@[expose] public section

noncomputable section

open CSD.CV CSD.LF4 Projectivization Matrix.UnitaryGroup MeasureTheory NormedSpace Set
open scoped Manifold ContDiff Matrix Matrix.Norms.L2Operator LinearAlgebra.Projectivization
open scoped Topology Kronecker

namespace CSD.RecordLayer

/-! ### The growth of a group is set by the Hermitian part of its generator -/

section LogNorm

variable {m : Type*} [Fintype m] [DecidableEq m] [Nonempty m]

/-- ★★ **The growth of a group.** For any matrix `X` and `t ≥ 0`,
`‖exp (t X)‖² ≤ exp(‖Xᴴ + X‖ t)`. -/
theorem norm_exp_smul_sq_le (X : Matrix m m ℂ) {t : ℝ} (ht : 0 ≤ t) :
    ‖exp (t • X)‖ ^ 2 ≤ Real.exp (‖Xᴴ + X‖ * t) := by
  have hct : ∀ s : ℝ, (exp (s • X))ᴴ = exp (s • Xᴴ) := fun s => by
    rw [← Matrix.exp_conjTranspose, Matrix.conjTranspose_smul]
    simp
  have hderiv : ∀ s : ℝ, HasDerivAt (fun u : ℝ => exp (u • Xᴴ) * exp (u • X))
      (exp (s • Xᴴ) * (Xᴴ + X) * exp (s • X)) s := fun s => by
    have h1 : HasDerivAt (fun u : ℝ => exp (u • Xᴴ)) (exp (s • Xᴴ) * Xᴴ) s :=
      hasDerivAt_exp_smul_const Xᴴ s
    have h2 : HasDerivAt (fun u : ℝ => exp (u • X)) (X * exp (s • X)) s :=
      hasDerivAt_exp_smul_const' X s
    have hmul := h1.mul h2
    have hD : exp (s • Xᴴ) * Xᴴ * exp (s • X) + exp (s • Xᴴ) * (X * exp (s • X))
        = exp (s • Xᴴ) * (Xᴴ + X) * exp (s • X) := by noncomm_ring
    exact hD ▸ hmul
  have hnorm : ∀ s : ℝ, ‖exp (s • Xᴴ) * exp (s • X)‖ = ‖exp (s • X)‖ * ‖exp (s • X)‖ :=
    fun s => by rw [← hct s, Matrix.l2_opNorm_conjTranspose_mul_self]
  have hb : ∀ s : ℝ, ‖exp (s • Xᴴ) * (Xᴴ + X) * exp (s • X)‖
      ≤ ‖Xᴴ + X‖ * ‖exp (s • Xᴴ) * exp (s • X)‖ + 0 := fun s => by
    rw [hnorm s, add_zero]
    have e : ‖exp (s • Xᴴ)‖ = ‖exp (s • X)‖ := by
      rw [← hct s, Matrix.l2_opNorm_conjTranspose]
    calc ‖exp (s • Xᴴ) * (Xᴴ + X) * exp (s • X)‖
        ≤ ‖exp (s • Xᴴ) * (Xᴴ + X)‖ * ‖exp (s • X)‖ := norm_mul_le _ _
      _ ≤ ‖exp (s • Xᴴ)‖ * ‖Xᴴ + X‖ * ‖exp (s • X)‖ :=
          mul_le_mul_of_nonneg_right (norm_mul_le _ _) (norm_nonneg _)
      _ = ‖Xᴴ + X‖ * (‖exp (s • X)‖ * ‖exp (s • X)‖) := by rw [e]; ring
  have h0 : ‖exp ((0 : ℝ) • Xᴴ) * exp ((0 : ℝ) • X)‖ ≤ 1 := by
    rw [zero_smul, zero_smul, exp_zero, mul_one, norm_one]
  have hg := norm_le_gronwallBound_of_norm_deriv_right_le
    (f := fun u : ℝ => exp (u • Xᴴ) * exp (u • X))
    (f' := fun s : ℝ => exp (s • Xᴴ) * (Xᴴ + X) * exp (s • X)) (δ := 1) (K := ‖Xᴴ + X‖)
    (ε := 0) (a := 0) (b := t)
    (fun s _ => (hderiv s).continuousAt.continuousWithinAt)
    (fun s _ => (hderiv s).hasDerivWithinAt) h0 (fun s _ => hb s) t ⟨ht, le_rfl⟩
  rw [gronwallBound_ε0, one_mul, sub_zero, hnorm t] at hg
  rw [pow_two]
  exact hg

end LogNorm

/-! ### The weight on the sites, and the hops -/

section Weight

variable {L : ℕ} [NeZero L]

/-- **The weight `e^{c w}` on the sites**, a diagonal matrix. -/
def expWeight (w : ZMod L → ℝ) (c : ℝ) : Matrix (ZMod L × Fin 2) (ZMod L × Fin 2) ℂ :=
  Matrix.diagonal fun p => ((Real.exp (c * w p.1) : ℝ) : ℂ)

theorem expWeight_mul_neg (w : ZMod L → ℝ) (c : ℝ) :
    expWeight w c * expWeight w (-c) = 1 := by
  rw [expWeight, expWeight, Matrix.diagonal_mul_diagonal, ← Matrix.diagonal_one]
  congr 1
  funext p
  rw [← Complex.ofReal_mul, ← Real.exp_add]
  simp

/-- The weight conjugates a group to the group of the conjugated generator. -/
theorem exp_smul_expWeight_conj (w : ZMod L → ℝ) (c : ℝ)
    (X : Matrix (ZMod L × Fin 2) (ZMod L × Fin 2) ℂ) (t : ℝ) :
    exp (t • (expWeight w c * X * expWeight w (-c)))
      = expWeight w c * exp (t • X) * expWeight w (-c) := by
  have h1 := expWeight_mul_neg w c
  have h2 : expWeight w (-c) * expWeight w c = 1 := by
    have := expWeight_mul_neg w (-c)
    rwa [neg_neg] at this
  have e : t • (expWeight w c * X * expWeight w (-c))
      = expWeight w c * (t • X) * expWeight w (-c) := by
    rw [Matrix.mul_smul, Matrix.smul_mul]
  rw [e]
  exact Matrix.exp_units_conj
    (⟨expWeight w c, expWeight w (-c), h1, h2⟩ :
      (Matrix (ZMod L × Fin 2) (ZMod L × Fin 2) ℂ)ˣ) (t • X)

/-- **The hop by `s` sites with the spinor swap.** -/
def hopS (s : ZMod L) : Matrix (ZMod L × Fin 2) (ZMod L × Fin 2) ℂ := Matrix.of fun p q =>
  if q.1 = p.1 + s then diracSx p.2 q.2 else 0

theorem hopS_conjTranspose_mul_self (s : ZMod L) : (hopS s)ᴴ * hopS s = 1 := by
  ext ⟨j, a⟩ ⟨j', b⟩
  rw [Matrix.mul_apply, Fintype.sum_prod_type]
  simp only [Matrix.conjTranspose_apply, hopS, Matrix.of_apply]
  rw [Finset.sum_eq_single (j - s)]
  · have e : j - s + s = j := by ring
    by_cases h : j = j'
    · subst h
      fin_cases a <;> fin_cases b <;> simp [diracSx, Fin.sum_univ_two, e]
    · have h' : ¬ j' = j := fun e' => h e'.symm
      have hne : (⟨j, a⟩ : ZMod L × Fin 2) ≠ ⟨j', b⟩ := fun e' => h (congrArg Prod.fst e')
      simp [e, h', hne]
  · intro i _ hi
    have : ¬ j = i + s := fun e => hi (by rw [e]; ring)
    simp [this]
  · simp

theorem norm_hopS_le_one (s : ZMod L) : ‖hopS s‖ ≤ 1 :=
  l2_opNorm_le_one_of_conjTranspose_mul_self (hopS_conjTranspose_mul_self s)

/-- **A matrix that acts on one site at a time**: no entry between two different sites. -/
def SiteLocal (V : Matrix (ZMod L × Fin 2) (ZMod L × Fin 2) ℂ) : Prop :=
  ∀ p q, p.1 ≠ q.1 → V p q = 0

/-- ★★ **The Hermitian part of the weighted generator.** For the lattice Dirac Hamiltonian with
a site-local Hermitian term `V` added, the generator `−i H` conjugated by the weight `e^{λ w}`,
plus its adjoint, is two hops with diagonal factors. The rest energy and `V` drop out. -/
theorem weighted_dirac_symm_eq (J μ : ℝ) {V : Matrix (ZMod L × Fin 2) (ZMod L × Fin 2) ℂ}
    (hV : V.IsHermitian) (hVl : SiteLocal V) (w : ZMod L → ℝ) (lam : ℝ) :
    (expWeight w lam * ((-Complex.I) • (diracHam (L := L) J μ + V)) * expWeight w (-lam))ᴴ
        + expWeight w lam * ((-Complex.I) • (diracHam (L := L) J μ + V)) * expWeight w (-lam)
      = Matrix.diagonal (fun p : ZMod L × Fin 2 =>
            ((-2 * J * Real.sinh (lam * (w p.1 - w (p.1 + 1))) : ℝ) : ℂ)) * hopS 1
        + Matrix.diagonal (fun p : ZMod L × Fin 2 =>
            ((2 * J * Real.sinh (lam * (w p.1 - w (p.1 + -1))) : ℝ) : ℂ)) * hopS (-1) := by
  have hH : (diracHam (L := L) J μ + V).IsHermitian := (diracHam_isHermitian J μ).add hV
  ext p q
  have hherm : (starRingEnd ℂ) ((diracHam (L := L) J μ + V) q p)
      = (diracHam (L := L) J μ + V) p q := by
    have h := congrFun (congrFun hH.eq p) q
    rwa [Matrix.conjTranspose_apply] at h
  have eA : ∀ a b : ZMod L × Fin 2,
      (expWeight w lam * ((-Complex.I) • (diracHam (L := L) J μ + V)) * expWeight w (-lam)) a b
        = ((Real.exp (lam * w a.1) : ℝ) : ℂ) * (-Complex.I * (diracHam (L := L) J μ + V) a b)
          * ((Real.exp (-lam * w b.1) : ℝ) : ℂ) := fun a b => by
    simp only [expWeight, Matrix.mul_diagonal, Matrix.diagonal_mul, Matrix.smul_apply,
      smul_eq_mul]
  have hs1 : ((Real.exp (lam * w p.1) : ℝ) : ℂ) * ((Real.exp (-lam * w q.1) : ℝ) : ℂ)
      - ((Real.exp (lam * w q.1) : ℝ) : ℂ) * ((Real.exp (-lam * w p.1) : ℝ) : ℂ)
      = ((2 * Real.sinh (lam * (w p.1 - w q.1)) : ℝ) : ℂ) := by
    rw [← Complex.ofReal_mul, ← Complex.ofReal_mul, ← Complex.ofReal_sub, ← Real.exp_add,
      ← Real.exp_add, Real.sinh_eq]
    congr 1
    rw [show lam * w p.1 + -lam * w q.1 = lam * (w p.1 - w q.1) by ring,
      show lam * w q.1 + -lam * w p.1 = -(lam * (w p.1 - w q.1)) by ring]
    ring
  have hL : ((expWeight w lam * ((-Complex.I) • (diracHam (L := L) J μ + V)) * expWeight w (-lam))ᴴ
        + expWeight w lam * ((-Complex.I) • (diracHam (L := L) J μ + V)) * expWeight w (-lam)) p q
      = ((2 * Real.sinh (lam * (w p.1 - w q.1)) : ℝ) : ℂ)
        * (-Complex.I * (diracHam (L := L) J μ + V) p q) := by
    rw [Matrix.add_apply, Matrix.conjTranspose_apply, eA, eA, ← hs1]
    simp only [star_mul', RCLike.star_def, Complex.conj_ofReal, map_neg, Complex.conj_I, hherm]
    ring
  rw [hL, Matrix.add_apply, Matrix.add_apply, Matrix.diagonal_mul, Matrix.diagonal_mul]
  simp only [hopS, Matrix.of_apply, diracHam]
  have hp1 : (if q.1 = p.1 + 1 then
        ((-2 * J * Real.sinh (lam * (w p.1 - w (p.1 + 1))) : ℝ) : ℂ) * diracSx p.2 q.2 else 0)
      = if q.1 = p.1 + 1 then
        ((-2 * J * Real.sinh (lam * (w p.1 - w q.1)) : ℝ) : ℂ) * diracSx p.2 q.2 else 0 := by
    split_ifs with h
    · rw [h]
    · rfl
  have hm1 : (if q.1 = p.1 + -1 then
        ((2 * J * Real.sinh (lam * (w p.1 - w (p.1 + -1))) : ℝ) : ℂ) * diracSx p.2 q.2 else 0)
      = if q.1 = p.1 + -1 then
        ((2 * J * Real.sinh (lam * (w p.1 - w q.1)) : ℝ) : ℂ) * diracSx p.2 q.2 else 0 := by
    split_ifs with h
    · rw [h]
    · rfl
  simp only [mul_ite, mul_zero]
  rw [hp1, hm1]
  by_cases h0 : q.1 = p.1
  · rw [h0, sub_self, mul_zero, Real.sinh_zero]
    simp
  · have hV0 : V p q = 0 := hVl p q fun e => h0 e.symm
    rw [hV0, add_zero, sub_eq_add_neg p.1 1]
    simp only [h0, ↓reduceIte]
    push_cast
    split_ifs <;>
    first
      | ring1
      | (ring_nf; rw [Complex.I_sq]; ring1)

/-- **A weight that changes by at most `1` along an edge of the ring.** -/
def EdgeLip (w : ZMod L → ℝ) : Prop := ∀ j, |w (j + 1) - w j| ≤ 1

/-- The Hermitian part of the weighted generator has norm at most `4 |J| sinh λ`. -/
theorem norm_weighted_dirac_symm_le (J μ : ℝ) {V : Matrix (ZMod L × Fin 2) (ZMod L × Fin 2) ℂ}
    (hV : V.IsHermitian) (hVl : SiteLocal V) {w : ZMod L → ℝ} (hw : EdgeLip w) {lam : ℝ}
    (hlam : 0 ≤ lam) :
    ‖(expWeight w lam * ((-Complex.I) • (diracHam J μ + V)) * expWeight w (-lam))ᴴ
        + expWeight w lam * ((-Complex.I) • (diracHam J μ + V)) * expWeight w (-lam)‖
      ≤ 4 * |J| * Real.sinh lam := by
  rw [weighted_dirac_symm_eq J μ hV hVl w lam]
  have hs0 : 0 ≤ Real.sinh lam := Real.sinh_nonneg_iff.2 hlam
  have hsinh : ∀ x : ℝ, |x| ≤ 1 → |Real.sinh (lam * x)| ≤ Real.sinh lam := fun x hx => by
    rw [Real.abs_sinh]
    refine Real.sinh_le_sinh.2 ?_
    rw [abs_mul, abs_of_nonneg hlam]
    nlinarith [abs_nonneg x]
  have hd : ∀ c : ZMod L × Fin 2 → ℝ, (∀ p, |c p| ≤ 1) → ∀ (σ : ℝ) (s : ZMod L), |σ| = 2 →
      ‖Matrix.diagonal (fun p : ZMod L × Fin 2 =>
          ((σ * J * Real.sinh (lam * c p) : ℝ) : ℂ)) * hopS s‖ ≤ 2 * |J| * Real.sinh lam :=
    fun c hc σ s hσ => by
      refine (norm_mul_le _ _).trans ?_
      have h1 : ‖Matrix.diagonal (fun p : ZMod L × Fin 2 =>
          ((σ * J * Real.sinh (lam * c p) : ℝ) : ℂ))‖ ≤ 2 * |J| * Real.sinh lam :=
        Matrix.l2_opNorm_diagonal_le _ (by positivity) fun p => by
          rw [Complex.norm_real, Real.norm_eq_abs, abs_mul, abs_mul, hσ]
          exact mul_le_mul_of_nonneg_left (hsinh _ (hc p)) (by positivity)
      calc ‖Matrix.diagonal (fun p : ZMod L × Fin 2 =>
              ((σ * J * Real.sinh (lam * c p) : ℝ) : ℂ))‖ * ‖hopS s‖
          ≤ 2 * |J| * Real.sinh lam * 1 :=
            mul_le_mul h1 (norm_hopS_le_one s) (norm_nonneg _) (by positivity)
        _ = 2 * |J| * Real.sinh lam := mul_one _
  have a1 := hd (fun p => w p.1 - w (p.1 + 1)) (fun p => by
    rw [abs_sub_comm]
    exact hw p.1) (-2) 1 (by norm_num)
  have a2 := hd (fun p => w p.1 - w (p.1 + -1)) (fun p => by
    have h := hw (p.1 + -1)
    rwa [neg_add_cancel_right] at h) 2 (-1) (by norm_num)
  refine (norm_add_le _ _).trans ?_
  linarith

/-- ★★★ **The weighted propagator of the lattice Dirac chain.** For the lattice Dirac
Hamiltonian with any site-local Hermitian term `V` added, every weight `w` that changes by at
most `1` along an edge, every `λ ≥ 0` and `t ≥ 0`:
`‖e^{λ w} e^{−itH} e^{−λ w}‖ ≤ exp(2 |J| sinh(λ) t)`. -/
theorem norm_weighted_dirac_propagator_le (J μ : ℝ)
    {V : Matrix (ZMod L × Fin 2) (ZMod L × Fin 2) ℂ} (hV : V.IsHermitian) (hVl : SiteLocal V)
    {w : ZMod L → ℝ} (hw : EdgeLip w) {lam : ℝ} (hlam : 0 ≤ lam) {t : ℝ} (ht : 0 ≤ t) :
    ‖expWeight w lam * exp (t • ((-Complex.I) • (diracHam J μ + V))) * expWeight w (-lam)‖
      ≤ Real.exp (2 * |J| * Real.sinh lam * t) := by
  rw [← exp_smul_expWeight_conj]
  have h1 := norm_exp_smul_sq_le
    (expWeight w lam * ((-Complex.I) • (diracHam J μ + V)) * expWeight w (-lam)) ht
  have h2 := norm_weighted_dirac_symm_le J μ hV hVl hw hlam
  have h3 : Real.exp (‖(expWeight w lam * ((-Complex.I) • (diracHam J μ + V))
        * expWeight w (-lam))ᴴ
      + expWeight w lam * ((-Complex.I) • (diracHam J μ + V)) * expWeight w (-lam)‖ * t)
      ≤ Real.exp (2 * |J| * Real.sinh lam * t) ^ 2 := by
    rw [← Real.exp_nat_mul]
    refine Real.exp_le_exp.2 ?_
    have := mul_le_mul_of_nonneg_right h2 ht
    push_cast
    linarith
  exact (pow_le_pow_iff_left₀ (norm_nonneg _) (Real.exp_pos _).le two_ne_zero).1 (h1.trans h3)

/-- ★★ **The amplitude between two indices**: at most
`exp(−λ (w q − w p) + 2|J| sinh(λ) t)`. -/
theorem norm_dirac_propagator_apply_le (J μ : ℝ)
    {V : Matrix (ZMod L × Fin 2) (ZMod L × Fin 2) ℂ} (hV : V.IsHermitian) (hVl : SiteLocal V)
    {w : ZMod L → ℝ} (hw : EdgeLip w) {lam : ℝ} (hlam : 0 ≤ lam) {t : ℝ} (ht : 0 ≤ t)
    (q p : ZMod L × Fin 2) :
    ‖(exp (t • ((-Complex.I) • (diracHam J μ + V))) :
        Matrix (ZMod L × Fin 2) (ZMod L × Fin 2) ℂ) q p‖
      ≤ Real.exp (-lam * (w q.1 - w p.1) + 2 * |J| * Real.sinh lam * t) := by
  have h := (Matrix.norm_entry_le_l2_opNorm
    (expWeight w lam * exp (t • ((-Complex.I) • (diracHam J μ + V))) * expWeight w (-lam))
    q p).trans (norm_weighted_dirac_propagator_le J μ hV hVl hw hlam ht)
  simp only [expWeight, Matrix.mul_diagonal, Matrix.diagonal_mul] at h
  rw [norm_mul, norm_mul, Complex.norm_real, Complex.norm_real, Real.norm_eq_abs,
    Real.norm_eq_abs, abs_of_pos (Real.exp_pos _), abs_of_pos (Real.exp_pos _)] at h
  have e : Real.exp (-lam * (w q.1 - w p.1) + 2 * |J| * Real.sinh lam * t)
      = Real.exp (2 * |J| * Real.sinh lam * t)
        / (Real.exp (lam * w q.1) * Real.exp (-lam * w p.1)) := by
    rw [← Real.exp_add, ← Real.exp_sub]
    congr 1
    ring
  rw [e, le_div_iff₀ (by positivity)]
  nlinarith [h]

/-! ### Region to region -/

/-- **The projector on the indices whose site is in `A`.** -/
def sitePr (A : Set (ZMod L)) [DecidablePred (· ∈ A)] :
    Matrix (ZMod L × Fin 2) (ZMod L × Fin 2) ℂ :=
  Matrix.diagonal fun p => if p.1 ∈ A then 1 else 0

omit [NeZero L] in
theorem sitePr_conjTranspose (A : Set (ZMod L)) [DecidablePred (· ∈ A)] :
    (sitePr A)ᴴ = sitePr A := by
  rw [sitePr, Matrix.diagonal_conjTranspose]
  congr 1
  funext p
  simp only [Pi.star_apply]
  split_ifs <;> simp

/-- ★★★ **Region to region.** If the weight is at most `0` on `X` and at least `d` on `Y`, the
propagator from `X` to `Y` has norm at most `exp(−λ d + 2|J| sinh(λ) t)`. -/
theorem norm_sitePr_propagator_sitePr_le (J μ : ℝ)
    {V : Matrix (ZMod L × Fin 2) (ZMod L × Fin 2) ℂ} (hV : V.IsHermitian) (hVl : SiteLocal V)
    {w : ZMod L → ℝ} (hw : EdgeLip w) {lam : ℝ} (hlam : 0 ≤ lam) {t : ℝ} (ht : 0 ≤ t)
    {X Y : Set (ZMod L)} [DecidablePred (· ∈ X)] [DecidablePred (· ∈ Y)] {d : ℝ}
    (hX : ∀ x ∈ X, w x ≤ 0) (hY : ∀ y ∈ Y, d ≤ w y) :
    ‖sitePr Y * exp (t • ((-Complex.I) • (diracHam J μ + V))) * sitePr X‖
      ≤ Real.exp (-lam * d + 2 * |J| * Real.sinh lam * t) := by
  have h1 := expWeight_mul_neg w lam
  have h2 : expWeight w (-lam) * expWeight w lam = 1 := by
    have := expWeight_mul_neg w (-lam)
    rwa [neg_neg] at this
  have e : sitePr Y * exp (t • ((-Complex.I) • (diracHam J μ + V))) * sitePr X
      = (sitePr Y * expWeight w (-lam))
        * (expWeight w lam * exp (t • ((-Complex.I) • (diracHam J μ + V)))
          * expWeight w (-lam)) * (expWeight w lam * sitePr X) := by
    calc sitePr Y * exp (t • ((-Complex.I) • (diracHam J μ + V))) * sitePr X
        = sitePr Y * (expWeight w (-lam) * expWeight w lam)
          * exp (t • ((-Complex.I) • (diracHam J μ + V)))
          * (expWeight w (-lam) * expWeight w lam) * sitePr X := by
          rw [h2, mul_one, mul_one]
      _ = _ := by simp only [Matrix.mul_assoc]
  have hY' : ‖sitePr Y * expWeight w (-lam)‖ ≤ Real.exp (-lam * d) := by
    rw [sitePr, expWeight, Matrix.diagonal_mul_diagonal]
    refine Matrix.l2_opNorm_diagonal_le _ (Real.exp_pos _).le fun p => ?_
    split_ifs with h
    · rw [one_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]
      refine Real.exp_le_exp.2 ?_
      nlinarith [hY p.1 h]
    · rw [zero_mul, norm_zero]
      exact (Real.exp_pos _).le
  have hX' : ‖expWeight w lam * sitePr X‖ ≤ 1 := by
    rw [sitePr, expWeight, Matrix.diagonal_mul_diagonal]
    refine Matrix.l2_opNorm_diagonal_le _ zero_le_one fun p => ?_
    split_ifs with h
    · rw [mul_one, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]
      rw [← Real.exp_zero]
      refine Real.exp_le_exp.2 ?_
      nlinarith [hX p.1 h]
    · rw [mul_zero, norm_zero]
      exact zero_le_one
  have hm := norm_weighted_dirac_propagator_le J μ hV hVl hw hlam ht
  rw [e, Real.exp_add]
  calc ‖sitePr Y * expWeight w (-lam)
          * (expWeight w lam * exp (t • ((-Complex.I) • (diracHam J μ + V)))
            * expWeight w (-lam)) * (expWeight w lam * sitePr X)‖
      ≤ ‖sitePr Y * expWeight w (-lam)‖
          * ‖expWeight w lam * exp (t • ((-Complex.I) • (diracHam J μ + V)))
            * expWeight w (-lam)‖ * ‖expWeight w lam * sitePr X‖ :=
        (norm_mul_le _ _).trans (mul_le_mul_of_nonneg_right (norm_mul_le _ _) (norm_nonneg _))
    _ ≤ Real.exp (-lam * d) * Real.exp (2 * |J| * Real.sinh lam * t) * 1 :=
        mul_le_mul (mul_le_mul hY' hm (norm_nonneg _) (Real.exp_pos _).le) hX' (norm_nonneg _)
          (by positivity)
    _ = Real.exp (-lam * d) * Real.exp (2 * |J| * Real.sinh lam * t) := mul_one _

/-! ### The response of a remote observable to a local kick -/

/-- ★★★ **The response of a remote observable to a local kick, at the sharp rate.** The
carrier moves by `e^{−itH}`, `H` the lattice Dirac Hamiltonian with a site-local Hermitian term
added. A kick `W` that is the identity off `X` is applied to the initial ray. An observable `D`
on `Y`, read at `t ≥ 0`, moves by at most `2 ‖D‖ ‖W − 1‖ exp(−λ d + 2|J| sinh(λ) t)`, for every
weight that changes by at most `1` along an edge, is at most `0` on `X` and at least `d` on
`Y`, and every `λ ≥ 0`. -/
theorem abs_arenaObs_dirac_kick_sub_le (J μ : ℝ)
    {V : Matrix (ZMod L × Fin 2) (ZMod L × Fin 2) ℂ} (hV : V.IsHermitian) (hVl : SiteLocal V)
    {w : ZMod L → ℝ} (hw : EdgeLip w) {lam : ℝ} (hlam : 0 ≤ lam) {t : ℝ} (ht : 0 ≤ t)
    {X Y : Set (ZMod L)} [DecidablePred (· ∈ X)] [DecidablePred (· ∈ Y)] {d : ℝ}
    (hX : ∀ x ∈ X, w x ≤ 0) (hY : ∀ y ∈ Y, d ≤ w y)
    {D : Matrix (ZMod L × Fin 2) (ZMod L × Fin 2) ℂ} (hD1 : sitePr Y * D = D)
    (hD2 : D * sitePr Y = D) {W : Matrix.unitaryGroup (ZMod L × Fin 2) ℂ}
    (hW1 : sitePr X * (W.val - 1) = W.val - 1) (hW2 : (W.val - 1) * sitePr X = W.val - 1)
    {U : Matrix.unitaryGroup (ZMod L × Fin 2) ℂ}
    (hU : U.val = exp (t • ((-Complex.I) • (diracHam J μ + V))))
    (p : GenArena (ZMod L × Fin 2)) :
    |arenaObs D (arenaKick U (arenaKick W p)) - arenaObs D (arenaKick U p)|
      ≤ 2 * ‖D‖ * ‖W.val - 1‖ * Real.exp (-lam * d + 2 * |J| * Real.sinh lam * t) := by
  rw [arenaObs_kick_conj U D (arenaKick W p), arenaObs_kick_conj W _ p,
    arenaObs_kick_conj U D p]
  refine (arenaObs_sub_le _ _ p).trans ?_
  have hB : ‖sitePr Y * U.val * sitePr X‖
      ≤ Real.exp (-lam * d + 2 * |J| * Real.sinh lam * t) := by
    rw [hU]
    exact norm_sitePr_propagator_sitePr_le J μ hV hVl hw hlam ht hX hY
  have hBs : ‖sitePr X * star U.val * sitePr Y‖
      ≤ Real.exp (-lam * d + 2 * |J| * Real.sinh lam * t) := by
    have e : sitePr X * star U.val * sitePr Y = (sitePr Y * U.val * sitePr X)ᴴ := by
      rw [Matrix.conjTranspose_mul, Matrix.conjTranspose_mul, sitePr_conjTranspose,
        sitePr_conjTranspose, Matrix.star_eq_conjTranspose, Matrix.mul_assoc]
    rw [e, Matrix.l2_opNorm_conjTranspose]
    exact hB
  have hWW : star W.val * W.val = 1 := by
    have hmem := W.property
    rwa [Matrix.mem_unitaryGroup_iff'] at hmem
  have hWs : ‖star W.val‖ = 1 := by
    rw [norm_star]
    exact CStarRing.norm_of_mem_unitary W.property
  have hUn : ‖U.val‖ = 1 := CStarRing.norm_of_mem_unitary U.property
  have hUs : ‖star U.val‖ = 1 := by rw [norm_star, hUn]
  have hdefect : star W.val * (star U.val * D * U.val) * W.val - star U.val * D * U.val
      = star W.val * ((star U.val * D * U.val) * (W.val - 1)
        - (W.val - 1) * (star U.val * D * U.val)) := by
    have e : (star U.val * D * U.val) * (W.val - 1) - (W.val - 1) * (star U.val * D * U.val)
        = (star U.val * D * U.val) * W.val - W.val * (star U.val * D * U.val) := by
      noncomm_ring
    rw [e, Matrix.mul_sub]
    simp only [← Matrix.mul_assoc]
    rw [hWW, Matrix.one_mul]
  have e1 : (star U.val * D * U.val) * (W.val - 1)
      = star U.val * D * (sitePr Y * U.val * sitePr X) * (W.val - 1) := by
    conv_lhs => rw [← hD2, ← hW1]
    simp only [Matrix.mul_assoc]
  have e2 : (W.val - 1) * (star U.val * D * U.val)
      = (W.val - 1) * (sitePr X * star U.val * sitePr Y) * D * U.val := by
    conv_lhs => rw [← hD1, ← hW2]
    simp only [Matrix.mul_assoc]
  have n1 : ‖star U.val * D * (sitePr Y * U.val * sitePr X) * (W.val - 1)‖
      ≤ ‖D‖ * ‖W.val - 1‖ * Real.exp (-lam * d + 2 * |J| * Real.sinh lam * t) := by
    calc ‖star U.val * D * (sitePr Y * U.val * sitePr X) * (W.val - 1)‖
        ≤ ‖star U.val‖ * ‖D‖ * ‖sitePr Y * U.val * sitePr X‖ * ‖W.val - 1‖ :=
          (norm_mul_le _ _).trans (mul_le_mul_of_nonneg_right
            ((norm_mul_le _ _).trans (mul_le_mul_of_nonneg_right (norm_mul_le _ _)
              (norm_nonneg _))) (norm_nonneg _))
      _ ≤ 1 * ‖D‖ * Real.exp (-lam * d + 2 * |J| * Real.sinh lam * t) * ‖W.val - 1‖ := by
          rw [hUs]
          exact mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_left hB (by positivity)) (norm_nonneg _)
      _ = _ := by ring
  have n2 : ‖(W.val - 1) * (sitePr X * star U.val * sitePr Y) * D * U.val‖
      ≤ ‖D‖ * ‖W.val - 1‖ * Real.exp (-lam * d + 2 * |J| * Real.sinh lam * t) := by
    calc ‖(W.val - 1) * (sitePr X * star U.val * sitePr Y) * D * U.val‖
        ≤ ‖W.val - 1‖ * ‖sitePr X * star U.val * sitePr Y‖ * ‖D‖ * ‖U.val‖ :=
          (norm_mul_le _ _).trans (mul_le_mul_of_nonneg_right
            ((norm_mul_le _ _).trans (mul_le_mul_of_nonneg_right (norm_mul_le _ _)
              (norm_nonneg _))) (norm_nonneg _))
      _ ≤ ‖W.val - 1‖ * Real.exp (-lam * d + 2 * |J| * Real.sinh lam * t) * ‖D‖ * 1 := by
          rw [hUn]
          exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_left hBs (norm_nonneg _)) (norm_nonneg _)) zero_le_one
      _ = _ := by ring
  rw [hdefect, e1, e2]
  calc ‖star W.val * (star U.val * D * (sitePr Y * U.val * sitePr X) * (W.val - 1)
          - (W.val - 1) * (sitePr X * star U.val * sitePr Y) * D * U.val)‖
      ≤ ‖star W.val‖ * ‖star U.val * D * (sitePr Y * U.val * sitePr X) * (W.val - 1)
          - (W.val - 1) * (sitePr X * star U.val * sitePr Y) * D * U.val‖ := norm_mul_le _ _
    _ ≤ 1 * (‖star U.val * D * (sitePr Y * U.val * sitePr X) * (W.val - 1)‖
          + ‖(W.val - 1) * (sitePr X * star U.val * sitePr Y) * D * U.val‖) := by
        rw [hWs]
        exact mul_le_mul_of_nonneg_left (norm_sub_le _ _) zero_le_one
    _ ≤ 2 * ‖D‖ * ‖W.val - 1‖ * Real.exp (-lam * d + 2 * |J| * Real.sinh lam * t) := by
        linarith

/-! ### Outside every faster cone -/

/-- `sinh x ≤ x e^x`. -/
theorem sinh_le_mul_exp (x : ℝ) : Real.sinh x ≤ x * Real.exp x := by
  have h1 : Real.exp x * Real.exp (-x) = 1 := by rw [← Real.exp_add, add_neg_cancel, Real.exp_zero]
  have h2 := Real.add_one_le_exp (-2 * x)
  have h3 : Real.exp (-2 * x) = Real.exp (-x) * Real.exp (-x) := by
    rw [← Real.exp_add]
    congr 1
    ring
  have hp := Real.exp_pos x
  have hn := Real.exp_pos (-x)
  rw [Real.sinh_eq]
  have h4 : Real.exp x * (-2 * x + 1) ≤ Real.exp x * (Real.exp (-x) * Real.exp (-x)) := by
    rw [← h3]
    exact mul_le_mul_of_nonneg_left h2 hp.le
  have h5 : Real.exp x * (Real.exp (-x) * Real.exp (-x)) = Real.exp (-x) := by
    rw [← mul_assoc, h1, one_mul]
  linarith

/-- **The exponent for the cone of speed `2|J| + ε`**: `log(1 + ε/(4|J| + 4))`. -/
def coneRate (J ε : ℝ) : ℝ := Real.log (1 + ε / (4 * |J| + 4))

theorem coneRate_pos (J : ℝ) {ε : ℝ} (hε : 0 < ε) : 0 < coneRate J ε :=
  Real.log_pos (by
    have : 0 < ε / (4 * |J| + 4) := by positivity
    linarith)

/-- ★★ **The rate at that exponent is below the cone's.**
`2|J| sinh(λ) ≤ (2|J| + ε/2) λ` for `λ = coneRate J ε`. -/
theorem two_mul_sinh_coneRate_le (J : ℝ) {ε : ℝ} (hε : 0 < ε) :
    2 * |J| * Real.sinh (coneRate J ε) ≤ (2 * |J| + ε / 2) * coneRate J ε := by
  have hl := coneRate_pos J hε
  have hJ := abs_nonneg J
  have hη : 0 < ε / (4 * |J| + 4) := by positivity
  have h1 := sinh_le_mul_exp (coneRate J ε)
  have h2 : Real.exp (coneRate J ε) = 1 + ε / (4 * |J| + 4) :=
    Real.exp_log (by linarith)
  rw [h2] at h1
  have h3 : 2 * |J| * (ε / (4 * |J| + 4)) ≤ ε / 2 := by
    rw [mul_div_assoc', div_le_div_iff₀ (by positivity) (by norm_num)]
    nlinarith
  have h4 : 2 * |J| * Real.sinh (coneRate J ε)
      ≤ 2 * |J| * (coneRate J ε * (1 + ε / (4 * |J| + 4))) :=
    mul_le_mul_of_nonneg_left h1 (by positivity)
  nlinarith

/-- ★★★ **Outside every faster cone the response is exponentially small.** With the
hypotheses of `abs_arenaObs_dirac_kick_sub_le` and `ε > 0`: if the observable's region is at
weight-distance `d ≥ (2|J| + ε) t` from the kick's, the response is at most
`2 ‖D‖ ‖W − 1‖ exp(−κ t)`, `κ = coneRate J ε · ε/2`, which depends on `J` and `ε` only. -/
theorem abs_arenaObs_dirac_kick_sub_le_of_outside (J μ : ℝ)
    {V : Matrix (ZMod L × Fin 2) (ZMod L × Fin 2) ℂ} (hV : V.IsHermitian) (hVl : SiteLocal V)
    {w : ZMod L → ℝ} (hw : EdgeLip w) {ε : ℝ} (hε : 0 < ε) {t : ℝ} (ht : 0 ≤ t)
    {X Y : Set (ZMod L)} [DecidablePred (· ∈ X)] [DecidablePred (· ∈ Y)] {d : ℝ}
    (hX : ∀ x ∈ X, w x ≤ 0) (hY : ∀ y ∈ Y, d ≤ w y) (hd : (2 * |J| + ε) * t ≤ d)
    {D : Matrix (ZMod L × Fin 2) (ZMod L × Fin 2) ℂ} (hD1 : sitePr Y * D = D)
    (hD2 : D * sitePr Y = D) {W : Matrix.unitaryGroup (ZMod L × Fin 2) ℂ}
    (hW1 : sitePr X * (W.val - 1) = W.val - 1) (hW2 : (W.val - 1) * sitePr X = W.val - 1)
    {U : Matrix.unitaryGroup (ZMod L × Fin 2) ℂ}
    (hU : U.val = exp (t • ((-Complex.I) • (diracHam J μ + V))))
    (p : GenArena (ZMod L × Fin 2)) :
    |arenaObs D (arenaKick U (arenaKick W p)) - arenaObs D (arenaKick U p)|
      ≤ 2 * ‖D‖ * ‖W.val - 1‖ * Real.exp (-(coneRate J ε * ε / 2) * t) := by
  have hl := coneRate_pos J hε
  refine (abs_arenaObs_dirac_kick_sub_le J μ hV hVl hw hl.le ht hX hY hD1 hD2 hW1 hW2 hU
    p).trans (mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 ?_) (by positivity))
  have h1 := mul_le_mul_of_nonneg_right (two_mul_sinh_coneRate_le J hε) ht
  have h2 := mul_le_mul_of_nonneg_left hd hl.le
  nlinarith

/-! ### An instance: the ring distance, a sign kick at one site -/

/-- **The ring distance from the site `0`**: `min (j, L − j)`. -/
def ringDist0 (L : ℕ) (j : ZMod L) : ℝ := min (j.val : ℝ) ((L : ℝ) - j.val)

omit [NeZero L] in
theorem ringDist0_zero : ringDist0 L 0 = 0 := by
  rw [ringDist0, ZMod.val_zero]
  simp

/-- The ring distance changes by at most `1` along an edge. -/
theorem edgeLip_ringDist0 : EdgeLip (ringDist0 L) := by
  intro j
  have hv : (j + 1).val = (j.val + 1) % L := by
    rw [ZMod.val_add, ZMod.val_one_eq_one_mod, Nat.add_mod_mod]
  have hjL : j.val < L := ZMod.val_lt j
  have hL1 : (1 : ℝ) ≤ L := by exact_mod_cast Nat.one_le_iff_ne_zero.2 (NeZero.ne L)
  have hjr : (j.val : ℝ) < L := by exact_mod_cast hjL
  have hj0 : (0 : ℝ) ≤ j.val := Nat.cast_nonneg _
  rcases Nat.lt_or_ge (j.val + 1) L with h | h
  · rw [ringDist0, ringDist0, hv, Nat.mod_eq_of_lt h]
    push_cast
    rw [abs_le]
    constructor <;> (simp only [min_def]; split_ifs <;> linarith)
  · have e : j.val + 1 = L := by omega
    have er : (j.val : ℝ) = L - 1 := by
      have : ((j.val + 1 : ℕ) : ℝ) = L := by rw [e]
      push_cast at this
      linarith
    rw [ringDist0, ringDist0, hv, e, Nat.mod_self]
    push_cast
    rw [abs_le]
    constructor <;> (simp only [min_def]; split_ifs <;> linarith)

theorem sitePr_mul_self (A : Set (ZMod L)) [DecidablePred (· ∈ A)] :
    sitePr A * sitePr A = sitePr A := by
  rw [sitePr, Matrix.diagonal_mul_diagonal]
  congr 1
  funext p
  split_ifs <;> simp

theorem norm_sitePr_le_one (A : Set (ZMod L)) [DecidablePred (· ∈ A)] : ‖sitePr A‖ ≤ 1 :=
  Matrix.l2_opNorm_diagonal_le _ zero_le_one fun p => by split_ifs <;> simp

/-- The sign kick at `y`, less the identity, is `−2` times the projector on `y`. -/
theorem siteSignKick_sub_one (y : ZMod L) :
    (siteSignKick (Prod.fst : ZMod L × Fin 2 → ZMod L) y).val - 1
      = (-2 : ℂ) • sitePr {x : ZMod L | x = y} := by
  rw [siteSignKick_val, sitePr]
  ext p q
  by_cases h : p = q
  · subst h
    by_cases hy : p.1 = y <;> simp [hy]
    norm_num
  · simp [h]

/-- ★★★ **The instance.** The lattice Dirac chain with a site-local Hermitian term added, the
carrier kicked by a sign at the site `0`, and the occupancy of a set `Y` of sites all at ring
distance at least `d` from `0`: for every `λ ≥ 0` and `t ≥ 0` the occupancy moves by at most
`4 exp(−λ d + 2|J| sinh(λ) t)`. -/
theorem abs_arenaObs_dirac_signKick_sub_le (J μ : ℝ)
    {V : Matrix (ZMod L × Fin 2) (ZMod L × Fin 2) ℂ} (hV : V.IsHermitian) (hVl : SiteLocal V)
    {lam : ℝ} (hlam : 0 ≤ lam) {t : ℝ} (ht : 0 ≤ t) {Y : Set (ZMod L)}
    [DecidablePred (· ∈ Y)] {d : ℝ} (hY : ∀ y ∈ Y, d ≤ ringDist0 L y)
    {U : Matrix.unitaryGroup (ZMod L × Fin 2) ℂ}
    (hU : U.val = exp (t • ((-Complex.I) • (diracHam J μ + V))))
    (p : GenArena (ZMod L × Fin 2)) :
    |arenaObs (sitePr Y) (arenaKick U (arenaKick (siteSignKick Prod.fst (0 : ZMod L)) p))
        - arenaObs (sitePr Y) (arenaKick U p)|
      ≤ 4 * Real.exp (-lam * d + 2 * |J| * Real.sinh lam * t) := by
  have hW := siteSignKick_sub_one (0 : ZMod L)
  have hP := sitePr_mul_self {x : ZMod L | x = 0}
  have h := abs_arenaObs_dirac_kick_sub_le J μ hV hVl edgeLip_ringDist0 hlam ht
    (X := {x : ZMod L | x = 0}) (Y := Y) (d := d)
    (fun x hx => by
      have hx' : x = 0 := hx
      rw [hx', ringDist0_zero]) hY
    (sitePr_mul_self Y) (sitePr_mul_self Y)
    (W := siteSignKick Prod.fst (0 : ZMod L))
    (by rw [hW, Matrix.mul_smul, hP]) (by rw [hW, Matrix.smul_mul, hP]) hU p
  have hn : ‖(siteSignKick (Prod.fst : ZMod L × Fin 2 → ZMod L) 0).val - 1‖ ≤ 2 := by
    rw [hW, norm_smul]
    have := norm_sitePr_le_one {x : ZMod L | x = 0}
    norm_num
    linarith
  have hD := norm_sitePr_le_one Y
  have hE := Real.exp_pos (-lam * d + 2 * |J| * Real.sinh lam * t)
  have hD0 := norm_nonneg (sitePr Y)
  have hW0 := norm_nonneg ((siteSignKick (Prod.fst : ZMod L × Fin 2 → ZMod L) 0).val - 1)
  refine h.trans ?_
  have h1 : ‖sitePr Y‖ * ‖(siteSignKick (Prod.fst : ZMod L × Fin 2 → ZMod L) 0).val - 1‖
      ≤ 1 * 2 := mul_le_mul hD hn hW0 zero_le_one
  nlinarith

end Weight

end CSD.RecordLayer

end
