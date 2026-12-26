/-
Copyright (c) 2026 Zayn Blore. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zayn Blore
-/
module

public import CsdLean4.CV.LiebRobinson

/-!
# Local energy and its balance

**Category:** 7-SigmaLayer (the record layer). BACKLOG #447, RS11, task
13, owed item (f) of block (29); the architecture is
`specs/operational-spacetime-architecture.md` §8 (node C13). No assumption: matrix algebra
and the Heisenberg flow of `CV/LiebRobinson.lean`.

A dynamical geometry theorem would relate curvature to energy and momentum, and can only be
consistent if those are conserved locally. The corpus conserves the total energy. Here the
energy is a sum of local terms `h x`, one for each site, and the local law is proved: the
rate of change of each term is a sum of currents from the other sites, the currents are
antisymmetric, and the energy of a region changes only by the currents across its boundary.

* `energyCurrent` — the current into `x` from `y`: `i [h y, h x]`;
* `energyCurrent_antisymm`, `energyCurrent_self`, `energyCurrent_eq_zero_of_commute` — it is
  antisymmetric, and vanishes between sites whose terms commute;
* ★★ `sum_energyCurrent` — the currents into `x` sum to `i [H, h x]`, `H = ∑ h`;
* ★★★ `sum_region_energyCurrent` — **the balance for a region**: the currents into the sites
  of `A` from all sites sum to the currents into `A` from outside `A`; the currents inside
  cancel;
* ★★★ `sum_energyCurrent_eq_zero` — **the total energy is conserved**, as the case `A` = all;
* `heisenbergFlow_sum`, `heisenbergFlow_commutator`;
* ★★★ `hasDerivAt_localEnergy` — **the continuity equation**: along the Heisenberg flow of
  `H`, the derivative of the local energy `h x` at time `t` is the sum over `y` of the
  current into `x` from `y` at time `t`.

## Exact scope

* **Energy only.** A local momentum needs the translations of the lattice and their
  generator split into local terms; it is not built, and neither is a stress tensor.
* **Operators, in the Heisenberg picture.** The statement for expectations along a carrier's
  orbit follows by linearity of the expectation and is not written out.
* **Any splitting into local terms.** The currents depend on the splitting; the balance
  holds for each. Locality enters through `energyCurrent_eq_zero_of_commute`: with terms
  that commute unless their sites are neighbours, the energy of a region changes only
  through its neighbours.
* **Nothing about geometry.** This is a conservation law of the carriers on a fixed fabric.
  That it constrains a relation between curvature and energy is the role it would play in a
  field equation; no such relation is stated.

References: `specs/future-work.md` (records to spacetime); `specs/BACKLOG.md` #447;
`specs/operational-spacetime-architecture.md` (§8, C13);
`specs/unified-record-spacetime-plan.md` (UD-478); `CV/LiebRobinson.lean`
(`heisenbergFlow`, `hasDerivAt_heisenbergFlow`).
-/

@[expose] public section

open Matrix NormedSpace
open scoped Matrix.Norms.L2Operator

noncomputable section

namespace CSD.RecordLayer

open CSD.CV

variable {V m : Type*} [Fintype V] [DecidableEq V] [Fintype m] [DecidableEq m]

/-- **The energy current into `x` from `y`**: `i [h y, h x]`. -/
def energyCurrent (h : V → Matrix m m ℂ) (x y : V) : Matrix m m ℂ :=
  Complex.I • (h y * h x - h x * h y)

omit [Fintype V] [DecidableEq V] [DecidableEq m] in
theorem energyCurrent_antisymm (h : V → Matrix m m ℂ) (x y : V) :
    energyCurrent h x y = -energyCurrent h y x := by
  simp only [energyCurrent, ← smul_neg, neg_sub]

omit [Fintype V] [DecidableEq V] [DecidableEq m] in
theorem energyCurrent_self (h : V → Matrix m m ℂ) (x : V) : energyCurrent h x x = 0 := by
  simp [energyCurrent]

omit [Fintype V] [DecidableEq V] [DecidableEq m] in
/-- No current between sites whose terms commute. -/
theorem energyCurrent_eq_zero_of_commute {h : V → Matrix m m ℂ} {x y : V}
    (hc : h y * h x = h x * h y) : energyCurrent h x y = 0 := by
  simp [energyCurrent, hc]

omit [DecidableEq V] [DecidableEq m] in
/-- ★★ **The currents into a site sum to the commutator with the whole energy.** -/
theorem sum_energyCurrent (h : V → Matrix m m ℂ) (x : V) :
    ∑ y, energyCurrent h x y = Complex.I • ((∑ y, h y) * h x - h x * ∑ y, h y) := by
  simp only [energyCurrent, ← Finset.smul_sum, Finset.sum_sub_distrib, Finset.sum_mul,
    Finset.mul_sum]

omit [DecidableEq m] in
/-- ★★★ **The balance for a region.** The currents into the sites of `A` sum to the currents
into `A` from outside `A`. -/
theorem sum_region_energyCurrent (h : V → Matrix m m ℂ) (A : Finset V) :
    ∑ x ∈ A, ∑ y, energyCurrent h x y = ∑ x ∈ A, ∑ y ∈ Aᶜ, energyCurrent h x y := by
  have hin : ∑ x ∈ A, ∑ y ∈ A, energyCurrent h x y = 0 := by
    have h1 : ∑ x ∈ A, ∑ y ∈ A, energyCurrent h x y
        = -∑ x ∈ A, ∑ y ∈ A, energyCurrent h x y := by
      conv_lhs => rw [Finset.sum_comm]
      rw [← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl fun x _ => ?_
      rw [← Finset.sum_neg_distrib]
      exact Finset.sum_congr rfl fun y _ => energyCurrent_antisymm h y x
    have h2 : (2 : ℂ) • ∑ x ∈ A, ∑ y ∈ A, energyCurrent h x y = 0 := by
      rw [two_smul]
      exact add_eq_zero_iff_eq_neg.2 h1
    exact (smul_eq_zero.1 h2).resolve_left two_ne_zero
  have hsplit : ∀ x, ∑ y, energyCurrent h x y
      = ∑ y ∈ A, energyCurrent h x y + ∑ y ∈ Aᶜ, energyCurrent h x y := fun x =>
    (Finset.sum_add_sum_compl A _).symm
  simp only [hsplit, Finset.sum_add_distrib, hin, zero_add]

omit [DecidableEq m] in
/-- ★★★ **The total energy is conserved**: the currents into all sites sum to zero. -/
theorem sum_energyCurrent_eq_zero (h : V → Matrix m m ℂ) :
    ∑ x, ∑ y, energyCurrent h x y = 0 := by
  have := sum_region_energyCurrent h (Finset.univ : Finset V)
  rw [this]
  simp

omit [DecidableEq V] in
theorem heisenbergFlow_sum (S : Matrix m m ℂ) (t : ℝ) (f : V → Matrix m m ℂ) :
    heisenbergFlow S t (∑ y, f y) = ∑ y, heisenbergFlow S t (f y) := by
  simp only [heisenbergFlow, Finset.mul_sum, Finset.sum_mul]

omit [Fintype V] [DecidableEq V] in
/-- The flow of a commutator with the generator is the commutator of the flow. -/
theorem heisenbergFlow_commutator (S A : Matrix m m ℂ) (t : ℝ) :
    heisenbergFlow S t (A * S - S * A)
      = heisenbergFlow S t A * S - S * heisenbergFlow S t A := by
  have h1 : exp (t • S) * S = S * exp (t • S) :=
    (((Commute.refl S).smul_left t).exp_left).eq
  have h2 : exp ((-t) • S) * S = S * exp ((-t) • S) :=
    (((Commute.refl S).smul_left (-t)).exp_left).eq
  simp only [heisenbergFlow, Matrix.mul_sub, Matrix.sub_mul]
  rw [show exp ((-t) • S) * (A * S) * exp (t • S)
      = exp ((-t) • S) * A * (S * exp (t • S)) by simp only [Matrix.mul_assoc],
    ← h1, show exp ((-t) • S) * (S * A) * exp (t • S)
      = exp ((-t) • S) * S * A * exp (t • S) by simp only [Matrix.mul_assoc], h2]
  simp only [Matrix.mul_assoc]

omit [DecidableEq V] in
/-- ★★★ **The continuity equation for the local energy.** Along the Heisenberg flow of
`H = ∑ h`, the derivative of the term `h x` is the sum of the currents into `x`. -/
theorem hasDerivAt_localEnergy (h : V → Matrix m m ℂ) (x : V) (t : ℝ) :
    HasDerivAt (fun u => heisenbergFlow ((-Complex.I) • ∑ y, h y) u (h x))
      (∑ y, heisenbergFlow ((-Complex.I) • ∑ y, h y) t (energyCurrent h x y)) t := by
  have hd := hasDerivAt_heisenbergFlow ((-Complex.I) • ∑ y, h y) (h x) t
  have e : ∀ H A : Matrix m m ℂ, A * ((-Complex.I) • H) - ((-Complex.I) • H) * A
      = Complex.I • (H * A - A * H) := by
    intro H A
    rw [Matrix.mul_smul, Matrix.smul_mul, neg_smul, neg_smul, smul_sub]
    abel
  refine hd.congr_deriv ?_
  rw [← heisenbergFlow_commutator, ← heisenbergFlow_sum, sum_energyCurrent, e]

end CSD.RecordLayer

end
