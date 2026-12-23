/-
Copyright (c) 2026 Zayn Blore. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zayn Blore
-/
module

public import CsdLean4.RecordLayer.SharpDiracCone
public import CsdLean4.CV.DiracLatticeD

/-!
# The cone on the torus: one rate per axis

**Category:** 7-SigmaLayer (the record layer). BACKLOG #447, RS6 ("The limiting speed of
physical information"), Task D (multiple spatial directions, massive carriers, other spinor
structures); obligation UO-32, the upper half on the torus family's lattice; node N4 and item
F1 of `specs/operational-spacetime-architecture.md`. No new assumption.

`RecordLayer/SharpDiracCone.lean` is the chain. Here the same argument is run for the lattice
Dirac Hamiltonian `latticeDiracHam α β J μ` on the torus `(ZMod L)^ι` with any Clifford family,
the carrier of the torus family of the architecture note.

* `expW`, `expW_mul_neg`, `exp_smul_expW_conj`, ★ `weighted_symm_apply` — for any index type
  with a site map and any Hermitian `H`: the generator `−i H` conjugated by the weight
  `e^{λ w}`, plus its adjoint, has the entries `2 sinh(λ (w p − w q)) · (−i H p q)`;
* ★★ `norm_weighted_exp_le` — if that matrix has norm at most `2 b`, the weighted propagator
  has norm at most `exp(b t)`;
* `hopV`, `hopV_conjTranspose_mul_self`, `norm_hopV_le_one` — the hop by a lattice vector with
  a unitary on the spinor;
* `AxisLip` — a weight that changes by at most `a i` along the axis `i`;
* ★★ `torus_weighted_symm_eq`, `norm_torus_weighted_symm_le` — on the torus the Hermitian part
  is, for each axis, two hops with diagonal factors, of norm at most `4|J| sinh(λ a i)`;
* ★★★ `norm_weighted_torus_propagator_le` — **the weighted propagator on the torus**:
  `‖e^{λ w} e^{−itH} e^{−λ w}‖ ≤ exp(2|J| Σ_i sinh(λ a_i) t)`;
* ★★ `norm_torus_propagator_apply_le` — the amplitude between two indices:
  `exp(−λ (w q − w p) + 2|J| Σ_i sinh(λ a_i) t)`;
* `axisLip_axis`, ★★★ `norm_torus_propagator_apply_le_axis` — **along one axis the rate is the
  chain's**: with the weight "ring distance of the coordinate `i₀` from `0`", the amplitude is
  at most `exp(−λ (dist(q_{i₀}) − dist(p_{i₀})) + 2|J| sinh(λ) t)`, whatever the dimension.

## What this says about directions

* **Each coordinate obeys the chain's cone.** By the axis statement, for every axis the
  amplitude to move the coordinate by `d` sites is at most `exp(−λ d + 2|J| sinh(λ) t)`. So the
  amplitudes are small outside the cube `max_i |x_i| ≤ 2|J| t`.
* **The bound depends on the direction.** In the Euclidean length the cube allows the speed
  `2|J|` along an axis and `√d · 2|J|` along the diagonal. With a weight that grows along all
  axes at once the rate is `2|J| d sinh(λ)`: nothing better than the cube comes out of this
  argument.
* **Whether the cube is attained off the axes is not settled here.** The band's group
  velocity has every component at most `2|J|` in size; that it stays below `√d · 2|J|` along
  the diagonal is the anisotropy of `CV/DiracAnisotropy.lean`, and no propagation bound with a
  round cone is proved. So "one limiting speed in all directions" is **not** established on the
  torus: the upper bound is `2|J|` along the axes only.

## Exact scope

* **Any Clifford family, any rest energy.** The term `μ β` is on one site and drops out, as on
  the chain: massive and massless carriers have the same bound. The two-level clocks
  `deviceHamD` of the torus family are not `latticeDiracHam` and are not covered.
* **Upper bounds.** Nothing arrives by these theorems.
* **Periodic boundaries** enter through the weight, as on the chain.

References: `specs/BACKLOG.md` #447 (RS6), #297; `specs/unified-record-spacetime-plan.md`
(§9.7, UO-32, UA-8, UD-207, UD-230, UD-372, UD-375);
`specs/operational-spacetime-architecture.md` (N4, F1); `RecordLayer/SharpDiracCone.lean`
(`norm_exp_smul_sq_le`, `ringDist0`, `edgeLip_ringDist0`); `CV/DiracLatticeD.lean`
(`latticeDiracHam`, `IsCliffordFamily`); `RecordLayer/GraphCone.lean`
(`norm_commutator_latticeDirac_le`); `CV/DiracAnisotropy.lean`; `specs/future-work.md`.
-/

@[expose] public section

noncomputable section

open CSD.CV CSD.LF4 Matrix.UnitaryGroup MeasureTheory NormedSpace Set
open scoped Matrix Matrix.Norms.L2Operator
open scoped Topology Kronecker

namespace CSD.RecordLayer

/-! ### Any index type with a site map -/

section General

variable {n V : Type*} [Fintype n] [DecidableEq n]

/-- **The weight `e^{c w}` on the sites**, for any index type with a site map. -/
def expW (σ : n → V) (w : V → ℝ) (c : ℝ) : Matrix n n ℂ :=
  Matrix.diagonal fun p => ((Real.exp (c * w (σ p)) : ℝ) : ℂ)

theorem expW_mul_neg (σ : n → V) (w : V → ℝ) (c : ℝ) : expW σ w c * expW σ w (-c) = 1 := by
  rw [expW, expW, Matrix.diagonal_mul_diagonal, ← Matrix.diagonal_one]
  congr 1
  funext p
  rw [← Complex.ofReal_mul, ← Real.exp_add]
  simp

theorem exp_smul_expW_conj (σ : n → V) (w : V → ℝ) (c : ℝ) (X : Matrix n n ℂ) (t : ℝ) :
    exp (t • (expW σ w c * X * expW σ w (-c))) = expW σ w c * exp (t • X) * expW σ w (-c) := by
  have h1 := expW_mul_neg σ w c
  have h2 : expW σ w (-c) * expW σ w c = 1 := by
    have := expW_mul_neg σ w (-c)
    rwa [neg_neg] at this
  have e : t • (expW σ w c * X * expW σ w (-c)) = expW σ w c * (t • X) * expW σ w (-c) := by
    rw [Matrix.mul_smul, Matrix.smul_mul]
  rw [e]
  exact Matrix.exp_units_conj
    (⟨expW σ w c, expW σ w (-c), h1, h2⟩ : (Matrix n n ℂ)ˣ) (t • X)

/-- ★ **The Hermitian part of a weighted generator, entry by entry.** For a Hermitian `H`, the
generator `−i H` conjugated by `e^{λ w}`, plus its adjoint, has the entry
`2 sinh(λ (w p − w q)) · (−i H p q)`. -/
theorem weighted_symm_apply (σ : n → V) (w : V → ℝ) {H : Matrix n n ℂ} (hH : H.IsHermitian)
    (lam : ℝ) (p q : n) :
    ((expW σ w lam * ((-Complex.I) • H) * expW σ w (-lam))ᴴ
        + expW σ w lam * ((-Complex.I) • H) * expW σ w (-lam)) p q
      = ((2 * Real.sinh (lam * (w (σ p) - w (σ q))) : ℝ) : ℂ) * (-Complex.I * H p q) := by
  have hherm : (starRingEnd ℂ) (H q p) = H p q := by
    have h := congrFun (congrFun hH.eq p) q
    rwa [Matrix.conjTranspose_apply] at h
  have eA : ∀ a b : n, (expW σ w lam * ((-Complex.I) • H) * expW σ w (-lam)) a b
      = ((Real.exp (lam * w (σ a)) : ℝ) : ℂ) * (-Complex.I * H a b)
        * ((Real.exp (-lam * w (σ b)) : ℝ) : ℂ) := fun a b => by
    simp only [expW, Matrix.mul_diagonal, Matrix.diagonal_mul, Matrix.smul_apply, smul_eq_mul]
  have hs1 : ((Real.exp (lam * w (σ p)) : ℝ) : ℂ) * ((Real.exp (-lam * w (σ q)) : ℝ) : ℂ)
      - ((Real.exp (lam * w (σ q)) : ℝ) : ℂ) * ((Real.exp (-lam * w (σ p)) : ℝ) : ℂ)
      = ((2 * Real.sinh (lam * (w (σ p) - w (σ q))) : ℝ) : ℂ) := by
    rw [← Complex.ofReal_mul, ← Complex.ofReal_mul, ← Complex.ofReal_sub, ← Real.exp_add,
      ← Real.exp_add, Real.sinh_eq]
    congr 1
    rw [show lam * w (σ p) + -lam * w (σ q) = lam * (w (σ p) - w (σ q)) by ring,
      show lam * w (σ q) + -lam * w (σ p) = -(lam * (w (σ p) - w (σ q))) by ring]
    ring
  rw [Matrix.add_apply, Matrix.conjTranspose_apply, eA, eA, ← hs1]
  simp only [star_mul', RCLike.star_def, Complex.conj_ofReal, map_neg, Complex.conj_I, hherm]
  ring

variable [Nonempty n]

/-- ★★ **The weighted propagator, from a bound on the Hermitian part.** -/
theorem norm_weighted_exp_le (σ : n → V) (w : V → ℝ) (H : Matrix n n ℂ) {lam b : ℝ}
    (hb : ‖(expW σ w lam * ((-Complex.I) • H) * expW σ w (-lam))ᴴ
      + expW σ w lam * ((-Complex.I) • H) * expW σ w (-lam)‖ ≤ 2 * b) {t : ℝ} (ht : 0 ≤ t) :
    ‖expW σ w lam * exp (t • ((-Complex.I) • H)) * expW σ w (-lam)‖ ≤ Real.exp (b * t) := by
  rw [← exp_smul_expW_conj]
  have h1 := norm_exp_smul_sq_le (expW σ w lam * ((-Complex.I) • H) * expW σ w (-lam)) ht
  have h3 : Real.exp (‖(expW σ w lam * ((-Complex.I) • H) * expW σ w (-lam))ᴴ
      + expW σ w lam * ((-Complex.I) • H) * expW σ w (-lam)‖ * t) ≤ Real.exp (b * t) ^ 2 := by
    rw [← Real.exp_nat_mul]
    refine Real.exp_le_exp.2 ?_
    have := mul_le_mul_of_nonneg_right hb ht
    push_cast
    linarith
  exact (pow_le_pow_iff_left₀ (norm_nonneg _) (Real.exp_pos _).le two_ne_zero).1 (h1.trans h3)

end General

/-! ### The torus -/

section Torus

variable {ι S : Type*} [Fintype ι] [DecidableEq ι] [Fintype S] [DecidableEq S] {L : ℕ}
  [NeZero L]

/-- **The hop by the lattice vector `v` with the matrix `A` on the spinor.** -/
def hopV (v : ι → ZMod L) (A : Matrix S S ℂ) :
    Matrix ((ι → ZMod L) × S) ((ι → ZMod L) × S) ℂ := Matrix.of fun p q =>
  if q.1 = p.1 + v then A p.2 q.2 else 0

theorem hopV_conjTranspose_mul_self (v : ι → ZMod L) {A : Matrix S S ℂ} (hA : Aᴴ * A = 1) :
    (hopV v A)ᴴ * hopV v A = 1 := by
  ext ⟨x, a⟩ ⟨x', b⟩
  rw [Matrix.mul_apply, Fintype.sum_prod_type]
  simp only [Matrix.conjTranspose_apply, hopV, Matrix.of_apply]
  rw [Finset.sum_eq_single (x - v)]
  · have e : x - v + v = x := by abel
    have hAab : ∑ c, star (A c a) * A c b = (1 : Matrix S S ℂ) a b := by
      rw [← hA, Matrix.mul_apply]
      simp only [Matrix.conjTranspose_apply]
    by_cases h : x = x'
    · subst h
      simp only [e, ↓reduceIte]
      rw [hAab]
      by_cases hab : a = b
      · subst hab
        simp
      · have hne : (⟨x, a⟩ : (ι → ZMod L) × S) ≠ ⟨x, b⟩ := fun e' => hab (congrArg Prod.snd e')
        simp [hab, hne]
    · have h' : ¬ x' = x := fun e' => h e'.symm
      have hne : (⟨x, a⟩ : (ι → ZMod L) × S) ≠ ⟨x', b⟩ := fun e' => h (congrArg Prod.fst e')
      simp [e, h', hne]
  · intro y _ hy
    have : ¬ x = y + v := fun e => hy (by rw [e]; abel)
    simp [this]
  · simp

theorem norm_hopV_le_one (v : ι → ZMod L) {A : Matrix S S ℂ} (hA : Aᴴ * A = 1) :
    ‖hopV v A‖ ≤ 1 :=
  l2_opNorm_le_one_of_conjTranspose_mul_self (hopV_conjTranspose_mul_self v hA)

/-- **A weight on the torus that changes by at most `a i` along the axis `i`.** -/
def AxisLip (w : (ι → ZMod L) → ℝ) (a : ι → ℝ) : Prop :=
  ∀ i x, |w (x + Pi.single i 1) - w x| ≤ a i

variable {α : ι → Matrix S S ℂ} {β : Matrix S S ℂ}

/-- ★★ **The Hermitian part of the weighted generator on the torus**: for each axis, two hops
with diagonal factors. The term `μ β` drops out. -/
theorem torus_weighted_symm_eq (h : IsCliffordFamily α β) (J μ : ℝ)
    (w : (ι → ZMod L) → ℝ) (lam : ℝ) :
    (expW Prod.fst w lam * ((-Complex.I) • latticeDiracHam (L := L) α β J μ)
          * expW Prod.fst w (-lam))ᴴ
        + expW Prod.fst w lam * ((-Complex.I) • latticeDiracHam (L := L) α β J μ)
          * expW Prod.fst w (-lam)
      = ∑ i, (Matrix.diagonal (fun p : (ι → ZMod L) × S =>
              ((-2 * J * Real.sinh (lam * (w p.1 - w (p.1 + Pi.single i 1))) : ℝ) : ℂ))
            * hopV (Pi.single i 1) (α i)
          + Matrix.diagonal (fun p : (ι → ZMod L) × S =>
              ((2 * J * Real.sinh (lam * (w p.1 - w (p.1 + -Pi.single i 1))) : ℝ) : ℂ))
            * hopV (-Pi.single i 1) (α i)) := by
  ext p q
  rw [weighted_symm_apply Prod.fst w (latticeDiracHam_isHermitian h J μ), Matrix.sum_apply]
  simp only [Matrix.add_apply, Matrix.diagonal_mul, hopV, Matrix.of_apply, latticeDiracHam]
  have hμ : ((2 * Real.sinh (lam * (w p.1 - w q.1)) : ℝ) : ℂ)
      * (-Complex.I * ((μ : ℂ) * (if q.1 = p.1 then 1 else 0) * β p.2 q.2)) = 0 := by
    by_cases h0 : q.1 = p.1
    · rw [h0, sub_self, mul_zero, Real.sinh_zero]
      simp
    · simp [h0]
  rw [mul_add (-Complex.I), mul_add, hμ, add_zero, Finset.mul_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [sub_eq_add_neg p.1 (Pi.single i 1)]
  have hp1 : ((-2 * J * Real.sinh (lam * (w p.1 - w (p.1 + Pi.single i 1))) : ℝ) : ℂ)
        * (if q.1 = p.1 + Pi.single i 1 then α i p.2 q.2 else 0)
      = ((-2 * J * Real.sinh (lam * (w p.1 - w q.1)) : ℝ) : ℂ)
        * (if q.1 = p.1 + Pi.single i 1 then α i p.2 q.2 else 0) := by
    split_ifs with hh
    · rw [hh]
    · rw [mul_zero, mul_zero]
  have hm1 : ((2 * J * Real.sinh (lam * (w p.1 - w (p.1 + -Pi.single i 1))) : ℝ) : ℂ)
        * (if q.1 = p.1 + -Pi.single i 1 then α i p.2 q.2 else 0)
      = ((2 * J * Real.sinh (lam * (w p.1 - w q.1)) : ℝ) : ℂ)
        * (if q.1 = p.1 + -Pi.single i 1 then α i p.2 q.2 else 0) := by
    split_ifs with hh
    · rw [hh]
    · rw [mul_zero, mul_zero]
  rw [hp1, hm1]
  push_cast
  split_ifs <;>
  first
    | ring1
    | (ring_nf; rw [Complex.I_sq]; ring1)

variable [Nonempty S]

omit [Nonempty S] in
/-- The Hermitian part of the weighted generator on the torus has norm at most
`4|J| Σ_i sinh(λ a_i)`. -/
theorem norm_torus_weighted_symm_le (h : IsCliffordFamily α β) (J μ : ℝ)
    {w : (ι → ZMod L) → ℝ} {a : ι → ℝ} (hw : AxisLip w a) {lam : ℝ} (hlam : 0 ≤ lam) :
    ‖(expW Prod.fst w lam * ((-Complex.I) • latticeDiracHam (L := L) α β J μ)
          * expW Prod.fst w (-lam))ᴴ
        + expW Prod.fst w lam * ((-Complex.I) • latticeDiracHam (L := L) α β J μ)
          * expW Prod.fst w (-lam)‖
      ≤ 2 * (2 * |J| * ∑ i, Real.sinh (lam * a i)) := by
  rw [torus_weighted_symm_eq h J μ w lam]
  have ha0 : ∀ i, 0 ≤ a i := fun i => (abs_nonneg _).trans (hw i (fun _ => 0))
  have hsinh : ∀ (x b : ℝ), |x| ≤ b → |Real.sinh (lam * x)| ≤ Real.sinh (lam * b) :=
    fun x b hx => by
      rw [Real.abs_sinh]
      refine Real.sinh_le_sinh.2 ?_
      rw [abs_mul, abs_of_nonneg hlam]
      exact mul_le_mul_of_nonneg_left hx hlam
  have hU : ∀ i, (α i)ᴴ * α i = 1 := fun i => by
    rw [(h.isHermitian_α i).eq, h.α_mul_self i]
  have hd : ∀ (i : ι) (c : (ι → ZMod L) × S → ℝ), (∀ p, |c p| ≤ a i) → ∀ (σ : ℝ)
      (v : ι → ZMod L), |σ| = 2 →
      ‖Matrix.diagonal (fun p : (ι → ZMod L) × S =>
          ((σ * J * Real.sinh (lam * c p) : ℝ) : ℂ)) * hopV v (α i)‖
        ≤ 2 * |J| * Real.sinh (lam * a i) := fun i c hc σ v hσ => by
    have hs0 : 0 ≤ Real.sinh (lam * a i) :=
      Real.sinh_nonneg_iff.2 (mul_nonneg hlam (ha0 i))
    refine (norm_mul_le _ _).trans ?_
    have h1 : ‖Matrix.diagonal (fun p : (ι → ZMod L) × S =>
        ((σ * J * Real.sinh (lam * c p) : ℝ) : ℂ))‖ ≤ 2 * |J| * Real.sinh (lam * a i) :=
      Matrix.l2_opNorm_diagonal_le _ (by positivity) fun p => by
        rw [Complex.norm_real, Real.norm_eq_abs, abs_mul, abs_mul, hσ]
        exact mul_le_mul_of_nonneg_left (hsinh _ _ (hc p)) (by positivity)
    calc ‖Matrix.diagonal (fun p : (ι → ZMod L) × S =>
            ((σ * J * Real.sinh (lam * c p) : ℝ) : ℂ))‖ * ‖hopV v (α i)‖
        ≤ 2 * |J| * Real.sinh (lam * a i) * 1 :=
          mul_le_mul h1 (norm_hopV_le_one v (hU i)) (norm_nonneg _) (by positivity)
      _ = 2 * |J| * Real.sinh (lam * a i) := mul_one _
  refine (norm_sum_le _ _).trans ?_
  rw [Finset.mul_sum, Finset.mul_sum]
  refine Finset.sum_le_sum fun i _ => ?_
  have a1 := hd i (fun p => w p.1 - w (p.1 + Pi.single i 1)) (fun p => by
    rw [abs_sub_comm]
    exact hw i p.1) (-2) (Pi.single i 1) (by norm_num)
  have a2 := hd i (fun p => w p.1 - w (p.1 + -Pi.single i 1)) (fun p => by
    have hh := hw i (p.1 + -Pi.single i 1)
    rwa [neg_add_cancel_right] at hh) 2 (-Pi.single i 1) (by norm_num)
  refine (norm_add_le _ _).trans ?_
  linarith

/-- ★★★ **The weighted propagator on the torus.** For the lattice Dirac Hamiltonian of any
Clifford family, a weight `w` that changes by at most `a i` along the axis `i`, `λ ≥ 0`,
`t ≥ 0`: `‖e^{λ w} e^{−itH} e^{−λ w}‖ ≤ exp(2|J| Σ_i sinh(λ a_i) t)`. -/
theorem norm_weighted_torus_propagator_le (h : IsCliffordFamily α β) (J μ : ℝ)
    {w : (ι → ZMod L) → ℝ} {a : ι → ℝ} (hw : AxisLip w a) {lam : ℝ} (hlam : 0 ≤ lam) {t : ℝ}
    (ht : 0 ≤ t) :
    ‖expW Prod.fst w lam * exp (t • ((-Complex.I) • latticeDiracHam (L := L) α β J μ))
        * expW Prod.fst w (-lam)‖
      ≤ Real.exp (2 * |J| * (∑ i, Real.sinh (lam * a i)) * t) :=
  norm_weighted_exp_le Prod.fst w _ (norm_torus_weighted_symm_le h J μ hw hlam) ht

/-- ★★ **The amplitude between two indices of the torus**: at most
`exp(−λ (w q − w p) + 2|J| Σ_i sinh(λ a_i) t)`. -/
theorem norm_torus_propagator_apply_le (h : IsCliffordFamily α β) (J μ : ℝ)
    {w : (ι → ZMod L) → ℝ} {a : ι → ℝ} (hw : AxisLip w a) {lam : ℝ} (hlam : 0 ≤ lam) {t : ℝ}
    (ht : 0 ≤ t) (q p : (ι → ZMod L) × S) :
    ‖(exp (t • ((-Complex.I) • latticeDiracHam (L := L) α β J μ)) :
        Matrix ((ι → ZMod L) × S) ((ι → ZMod L) × S) ℂ) q p‖
      ≤ Real.exp (-lam * (w q.1 - w p.1) + 2 * |J| * (∑ i, Real.sinh (lam * a i)) * t) := by
  have hh := (Matrix.norm_entry_le_l2_opNorm
    (expW Prod.fst w lam * exp (t • ((-Complex.I) • latticeDiracHam (L := L) α β J μ))
      * expW Prod.fst w (-lam)) q p).trans (norm_weighted_torus_propagator_le h J μ hw hlam ht)
  simp only [expW, Matrix.mul_diagonal, Matrix.diagonal_mul] at hh
  rw [norm_mul, norm_mul, Complex.norm_real, Complex.norm_real, Real.norm_eq_abs,
    Real.norm_eq_abs, abs_of_pos (Real.exp_pos _), abs_of_pos (Real.exp_pos _)] at hh
  have e : Real.exp (-lam * (w q.1 - w p.1) + 2 * |J| * (∑ i, Real.sinh (lam * a i)) * t)
      = Real.exp (2 * |J| * (∑ i, Real.sinh (lam * a i)) * t)
        / (Real.exp (lam * w q.1) * Real.exp (-lam * w p.1)) := by
    rw [← Real.exp_add, ← Real.exp_sub]
    congr 1
    ring
  rw [e, le_div_iff₀ (by positivity)]
  nlinarith [hh]

omit [Fintype ι] in
/-- The ring distance of one coordinate changes by at most `1` along its own axis and not at
all along the others. -/
theorem axisLip_axis (i₀ : ι) :
    AxisLip (fun x : ι → ZMod L => ringDist0 L (x i₀)) (fun i => if i = i₀ then 1 else 0) := by
  intro i x
  by_cases hi : i = i₀
  · subst hi
    simp only [Pi.add_apply, Pi.single_eq_same, ↓reduceIte]
    exact edgeLip_ringDist0 (x i)
  · simp only [Pi.add_apply, Pi.single_eq_of_ne (Ne.symm hi), add_zero, sub_self, abs_zero, hi,
      ↓reduceIte, le_refl]

/-- ★★★ **Along one axis the rate is the chain's, in any dimension.** With the weight "ring
distance of the coordinate `i₀` from `0`": the amplitude between two indices is at most
`exp(−λ (dist(q_{i₀}) − dist(p_{i₀})) + 2|J| sinh(λ) t)`. -/
theorem norm_torus_propagator_apply_le_axis (h : IsCliffordFamily α β) (J μ : ℝ) (i₀ : ι)
    {lam : ℝ} (hlam : 0 ≤ lam) {t : ℝ} (ht : 0 ≤ t) (q p : (ι → ZMod L) × S) :
    ‖(exp (t • ((-Complex.I) • latticeDiracHam (L := L) α β J μ)) :
        Matrix ((ι → ZMod L) × S) ((ι → ZMod L) × S) ℂ) q p‖
      ≤ Real.exp (-lam * (ringDist0 L (q.1 i₀) - ringDist0 L (p.1 i₀))
          + 2 * |J| * Real.sinh lam * t) := by
  have hh := norm_torus_propagator_apply_le h J μ (axisLip_axis (L := L) i₀) hlam ht q p
  have e : ∑ i, Real.sinh (lam * (if i = i₀ then (1 : ℝ) else 0)) = Real.sinh lam := by
    rw [Finset.sum_eq_single i₀]
    · simp
    · intro i _ hi
      simp [hi]
    · simp
  rwa [e] at hh

end Torus

end CSD.RecordLayer

end
