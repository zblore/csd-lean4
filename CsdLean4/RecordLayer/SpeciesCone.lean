/-
Copyright (c) 2026 Zayn Blore. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zayn Blore
-/
module

public import CsdLean4.CV.DiracLatticeD
public import CsdLean4.CV.LiebRobinson

/-!
# Two species: the cone of a carrier with scaled strengths is the cone scaled

**Category:** 7-SigmaLayer (the record layer). The author's programme "Completion of emergent
spacetime and resolution of locality" (2026-12-27), SP4, tasks 3, 4 and 14; BACKLOG #448
block (6), item (i); `specs/operational-spacetime-architecture.md` §10. No new assumption.

Does the common lattice make two carriers share a limiting speed? No. A carrier whose hop
and rest energy are those of another multiplied by `c` has, at the time `t`, exactly the
propagator and the evolved observables that the other has at the time `c t`. Every record
it forms is formed `c` times sooner; its cone is the other's with the speed multiplied by
`c`. So on one lattice two species share a cone only if their hops are equal, and that is
an assumption about the species, not a consequence of the lattice.

* `latticeDiracHam_real_smul` — `H(cJ, cμ) = c H(J, μ)`;
* ★★★ `exp_scaled_species` — **the propagator of the scaled species at `t` is the
  propagator of the other at `c t`**;
* ★★★ `heisenbergFlow_scaled_species` — the same for every evolved observable.

## Exact scope

* **Exact, for the lattice carrier of any Clifford-type data** (no property of `α`, `β` is
  used), any dimension, any `c`.
* Two species with one hop and different rest energies are not covered by this identity;
  their common rate `2|J|` is the bound of UD-408.
* It is a statement about each species alone. Two species in one arena with a coupling
  between them are not treated.

References: `specs/future-work.md` (records to spacetime); `specs/BACKLOG.md` #448;
`specs/operational-spacetime-architecture.md` (§10);
`specs/unified-record-spacetime-plan.md` (UD-408, UD-475, UD-510, UD-512);
`CV/DiracLatticeD.lean` (`latticeDiracHam`); `CV/LiebRobinson.lean` (`heisenbergFlow`);
`RecordLayer/UniformStrengthScaling.lean` (`idxFreeU_real_smul`);
`RecordLayer/UniversalRecordSpeed.lean` (`norm_weighted_torus_propagator_le`).
-/

@[expose] public section

noncomputable section

open CSD.CV Matrix NormedSpace

namespace CSD.RecordLayer

variable {ι S : Type*} [Fintype ι] [DecidableEq ι] [Fintype S] [DecidableEq S] {L : ℕ}
  [NeZero L]

omit [Fintype S] [DecidableEq S] [NeZero L] in
theorem latticeDiracHam_real_smul (α : ι → Matrix S S ℂ) (β : Matrix S S ℂ) (J μ c : ℝ) :
    latticeDiracHam (L := L) α β (c * J) (c * μ)
      = ((c : ℝ) : ℂ) • latticeDiracHam (L := L) α β J μ := by
  ext p q
  simp only [latticeDiracHam, Matrix.of_apply, Matrix.smul_apply, smul_eq_mul, mul_add,
    Finset.mul_sum]
  push_cast
  congr 1
  · exact Finset.sum_congr rfl fun i _ => by ring
  · ring

omit [Fintype S] [DecidableEq S] [NeZero L] in
/-- The generator of the scaled species, at any real time. -/
theorem smul_scaled_species (α : ι → Matrix S S ℂ) (β : Matrix S S ℂ) (J μ c s : ℝ) :
    s • ((-Complex.I) • latticeDiracHam (L := L) α β (c * J) (c * μ))
      = (c * s) • ((-Complex.I) • latticeDiracHam (L := L) α β J μ) := by
  rw [latticeDiracHam_real_smul]
  ext p q
  simp only [Matrix.smul_apply, Complex.real_smul, smul_eq_mul]
  push_cast
  ring

/-- ★★★ **The propagator of the scaled species at `t` is the other's at `c t`.** -/
theorem exp_scaled_species (α : ι → Matrix S S ℂ) (β : Matrix S S ℂ) (J μ c t : ℝ) :
    exp (t • ((-Complex.I) • latticeDiracHam (L := L) α β (c * J) (c * μ)))
      = exp ((c * t) • ((-Complex.I) • latticeDiracHam (L := L) α β J μ)) := by
  rw [smul_scaled_species]

/-- ★★★ **Every evolved observable of the scaled species at `t` is the other's at `c t`.** -/
theorem heisenbergFlow_scaled_species (α : ι → Matrix S S ℂ) (β : Matrix S S ℂ) (J μ c t : ℝ)
    (A : Matrix ((ι → ZMod L) × S) ((ι → ZMod L) × S) ℂ) :
    heisenbergFlow ((-Complex.I) • latticeDiracHam (L := L) α β (c * J) (c * μ)) t A
      = heisenbergFlow ((-Complex.I) • latticeDiracHam (L := L) α β J μ) (c * t) A := by
  rw [heisenbergFlow, heisenbergFlow, smul_scaled_species, smul_scaled_species, mul_neg]

end CSD.RecordLayer

end
