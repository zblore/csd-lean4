/-
Copyright (c) 2026 Zayn Blore. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zayn Blore
-/
module

public import CsdLean4.RecordLayer.LocalEnergyBalance
public import CsdLean4.CV.DiracLatticeD

/-!
# Momentum on the lattice: the shift is conserved

**Category:** 7-SigmaLayer (the record layer). BACKLOG #447, RS11, task 13, owed item (f) of
block (30); the architecture is `specs/operational-spacetime-architecture.md` §8 (node C13).
No assumption.

`RecordLayer/LocalEnergyBalance.lean` (UD-478) has the local balance of energy. Momentum on a
lattice is not a sum of local terms: the lattice is carried to itself by steps of one site,
not by arbitrarily small displacements, and what is conserved is the shift by a site (whose
eigenvalues are the phases `e^{ik}` of the momenta). Here that conservation is proved for
the family's lattice matrix, and the general statement behind it.

* ★★ `heisenbergFlow_eq_self_of_commute` — **an operator that commutes with the generator
  is constant along the Heisenberg flow**;
* `siteShiftOp`, `siteShiftOp_mul_apply`, `mul_siteShiftOp_apply`;
* ★★ `latticeDiracHam_shift` — the lattice matrix is the same at every site;
* ★★★ `siteShiftOp_commute`, ★★★ `siteShiftOp_conserved` — **the shift by any lattice
  vector commutes with the lattice matrix and is conserved by its flow**: momentum
  conservation on the homogeneous lattice.

## Exact scope

* **No momentum density and no stress tensor.** A local momentum needs a splitting of a
  generator of translations into local terms, and the lattice has no such generator. The
  shift is a global conserved operator; its local balance is not stated.
* **Homogeneous members only.** With a site-dependent rest energy
  (`RecordLayer/SiteDependentMass.lean`, UD-479) the matrix is not the same at every site and
  the shift is not conserved: momentum is exchanged with the configuration. That exchange
  is where a dynamical geometry would have to carry momentum, and nothing is proved about
  it.
* Operators, in the Heisenberg picture.

References: `specs/future-work.md` (records to spacetime); `specs/BACKLOG.md` #447;
`specs/operational-spacetime-architecture.md` (§8, C13);
`specs/unified-record-spacetime-plan.md` (UD-478, UD-479, UD-482);
`RecordLayer/LocalEnergyBalance.lean` (`heisenbergFlow_commutator`,
`hasDerivAt_localEnergy`); `CV/LiebRobinson.lean` (`heisenbergFlow`,
`hasDerivAt_heisenbergFlow`); `CV/DiracLatticeD.lean` (`latticeDiracHam`).
-/

@[expose] public section

open Matrix NormedSpace
open scoped Matrix.Norms.L2Operator

noncomputable section

namespace CSD.RecordLayer

open CSD.CV

section Commute

variable {m : Type*} [Fintype m] [DecidableEq m]

/-- ★★ **An operator that commutes with the generator is constant along the flow.** -/
theorem heisenbergFlow_eq_self_of_commute {S P : Matrix m m ℂ} (h : P * S = S * P) (t : ℝ) :
    heisenbergFlow S t P = P := by
  have hd : ∀ u, HasDerivAt (fun u => heisenbergFlow S u P) 0 u := fun u => by
    have h1 := hasDerivAt_heisenbergFlow S P u
    rw [← heisenbergFlow_commutator, h, sub_self] at h1
    have h0 : heisenbergFlow S u (0 : Matrix m m ℂ) = 0 := by simp [heisenbergFlow]
    rwa [h0] at h1
  have hc := is_const_of_deriv_eq_zero (fun u => (hd u).differentiableAt)
    (fun u => (hd u).deriv) t 0
  rw [hc, heisenbergFlow_zero]

end Commute

section Shift

variable {ι S : Type*} [Fintype ι] [DecidableEq ι] [Fintype S] [DecidableEq S] {L : ℕ}
  [NeZero L] {α : ι → Matrix S S ℂ} {β : Matrix S S ℂ}

/-- **The shift of the lattice by the vector `a`.** -/
def siteShiftOp (a : ι → ZMod L) : Matrix ((ι → ZMod L) × S) ((ι → ZMod L) × S) ℂ :=
  Matrix.of fun p q => if q = (p.1 + a, p.2) then 1 else 0

theorem siteShiftOp_mul_apply (a : ι → ZMod L)
    (H : Matrix ((ι → ZMod L) × S) ((ι → ZMod L) × S) ℂ) (p q : (ι → ZMod L) × S) :
    (siteShiftOp a * H : Matrix ((ι → ZMod L) × S) ((ι → ZMod L) × S) ℂ) p q
      = H (p.1 + a, p.2) q := by
  simp [Matrix.mul_apply, siteShiftOp]

theorem mul_siteShiftOp_apply (a : ι → ZMod L)
    (H : Matrix ((ι → ZMod L) × S) ((ι → ZMod L) × S) ℂ) (p q : (ι → ZMod L) × S) :
    (H * siteShiftOp a : Matrix ((ι → ZMod L) × S) ((ι → ZMod L) × S) ℂ) p q
      = H p (q.1 - a, q.2) := by
  have e : ∀ r : (ι → ZMod L) × S, (q = (r.1 + a, r.2)) = (r = (q.1 - a, q.2)) := fun r =>
    propext ⟨fun h => by rw [h]; simp, fun h => by rw [h]; simp⟩
  simp only [Matrix.mul_apply, siteShiftOp, Matrix.of_apply, e]
  simp

omit [Fintype S] [DecidableEq S] [NeZero L] in
/-- ★★ **The lattice matrix is the same at every site.** -/
theorem latticeDiracHam_shift (J μ : ℝ) (a : ι → ZMod L) (p q : (ι → ZMod L) × S) :
    latticeDiracHam (L := L) α β J μ (p.1 + a, p.2) q
      = latticeDiracHam (L := L) α β J μ p (q.1 - a, q.2) := by
  have e1 : ∀ i : ι, (q.1 = p.1 + a + Pi.single i 1) = (q.1 - a = p.1 + Pi.single i 1) :=
    fun i => propext ⟨fun h => by rw [h]; abel, fun h => by rw [← sub_add_cancel q.1 a, h]; abel⟩
  have e2 : ∀ i : ι, (q.1 = p.1 + a - Pi.single i 1) = (q.1 - a = p.1 - Pi.single i 1) :=
    fun i => propext ⟨fun h => by rw [h]; abel, fun h => by rw [← sub_add_cancel q.1 a, h]; abel⟩
  have e3 : (q.1 = p.1 + a) = (q.1 - a = p.1) :=
    propext ⟨fun h => by rw [h]; abel, fun h => by rw [← sub_add_cancel q.1 a, h]⟩
  simp only [latticeDiracHam, Matrix.of_apply, e1, e2, e3]

/-- ★★★ **The shift commutes with the lattice matrix.** -/
theorem siteShiftOp_commute (J μ : ℝ) (a : ι → ZMod L) :
    siteShiftOp a * latticeDiracHam (L := L) α β J μ
      = latticeDiracHam (L := L) α β J μ * siteShiftOp a := by
  ext p q
  rw [siteShiftOp_mul_apply, mul_siteShiftOp_apply, latticeDiracHam_shift]

/-- ★★★ **Momentum conservation on the homogeneous lattice**: the shift by any lattice vector
is constant along the flow of the lattice matrix. -/
theorem siteShiftOp_conserved (J μ : ℝ) (a : ι → ZMod L) (t : ℝ) :
    heisenbergFlow ((-Complex.I) • latticeDiracHam (L := L) α β J μ) t (siteShiftOp a)
      = siteShiftOp a :=
  heisenbergFlow_eq_self_of_commute (by
    rw [Matrix.mul_smul, Matrix.smul_mul, siteShiftOp_commute]) t

end Shift

end CSD.RecordLayer

end
