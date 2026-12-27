/-
Copyright (c) 2026 Zayn Blore. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zayn Blore
-/
module

public import CsdLean4.RecordLayer.DisclinationLattice
public import CsdLean4.RecordLayer.UnifiedReleasedTwoStamps
public import Mathlib.Analysis.SpecialFunctions.Complex.Circle

/-!
# A clock carried on the disclinated lattice, and the holonomy of a region against its area

**Category:** 7-SigmaLayer (the record layer). BACKLOG #447, RS11, tasks 7 and 9, owed items
(a) and (d) of block (31); the architecture is `specs/operational-spacetime-architecture.md`
§8 (nodes C7, C9). No new assumption.

Two short statements that the earlier bricks left open.

**A clock on the lattice with a disclination.** A carrier on the disclinated lattice
(UD-480) with an internal system beside it (any Hermitian matrix on any finite index: a
two-level clock is the case of two levels), no term between them. From a product ray:

* ★★ `cone_clock_reading` — **the internal system's readings are those of its own free run,
  wherever the carrier is and whatever the seams do**: a clock carried on the disclinated
  lattice keeps its own rate;
* ★★ `cone_carrier_with_clock` — the carrier's readings are those of the carrier alone, so
  the limiting speed of `cone_kick_response_le` holds with a clock aboard.

**Holonomy against area.** For a region made of cells of area `a`, each with the holonomy
`e^{iκa}` (a curvature `κ` for each unit of area):

* ★★ `holonomy_cells` — `N` cells give `e^{iκ(Na)}`: the holonomy depends on the region's
  area `N a` only, not on how fine the cells are;
* ★★★ `hasDerivAt_holonomy_area` — **the curvature is the rate of the holonomy with respect
  to the area, at zero area**: the derivative of `A ↦ e^{iκA}` at `0` is `iκ`.

## Exact scope

* **The clock is internal and is not read by a messenger.** It has no gate, no pointer and
  no dilation: the carrier here is scalar, and a scalar carrier's internal levels do not
  slow with its motion. A clock of the corpus's kind (a two-level device of a spinor
  carrier, whose rate depends on its momentum) on this lattice is not built. So there is
  still no chart read from records on the disclinated lattice.
* **What it does show**: on the disclinated lattice a clock's rate has no holonomy. The
  lattice's holonomy `iⁿ` (UD-477) is a turn of directions, as it should be for a
  disclination; it is not a change of clock rates.
* **The area statement is for a uniform curvature and commuting holonomies** (plane
  rotations). With `fanProd_const` (UD-481) it is the area law for equal cells and its
  limit. A curvature that varies, or holonomies that do not commute, are not treated.

References: `specs/future-work.md` (records to spacetime); `specs/BACKLOG.md` #447;
`specs/operational-spacetime-architecture.md` (§8, C7, C9);
`specs/unified-record-spacetime-plan.md` (UD-477, UD-480, UD-481, UD-486);
`RecordLayer/DisclinationLattice.lean` (`coneHop`, `cone_kick_response_le`);
`RecordLayer/UnifiedReleasedTwoStamps.lean` (`arenaObs_one_kronecker_composite_run`,
`arenaObs_kronecker_one_composite_run`); `RecordLayer/MetricConditions.lean`
(`fanProd_const`).
-/

@[expose] public section

noncomputable section

open CSD.CV CSD.LF4 Matrix
open scoped Kronecker

namespace CSD.RecordLayer

section Clock

variable {n R : ℕ} [NeZero n] {CB : Type*} [Fintype CB] [DecidableEq CB]
  {HB : Matrix CB CB ℂ}

/-- ★★ **A clock carried on the disclinated lattice keeps its own rate.** -/
theorem cone_clock_reading (J : ℝ) (hHB : HB.IsHermitian) (YB : Matrix CB CB ℂ) (u : ℝ)
    (qA : GenArena (ConeSite n R)) (qB : GenArena CB) :
    arenaObs ((1 : Matrix (ConeSite n R) (ConeSite n R) ℂ) ⊗ₖ YB)
        (arenaKick (idxFreeU (compositeH_isHermitian (coneHop_isHermitian (n := n) (R := R) J)
          hHB) u) (prodRay qA qB))
      = arenaObs YB (arenaKick (idxFreeU hHB u) qB) :=
  arenaObs_one_kronecker_composite_run (coneHop_isHermitian (n := n) (R := R) J) hHB YB u
    qA qB

/-- ★★ **The carrier's readings are the carrier's alone, with a clock aboard.** -/
theorem cone_carrier_with_clock (J : ℝ) (hHB : HB.IsHermitian)
    (D : Matrix (ConeSite n R) (ConeSite n R) ℂ) (u : ℝ) (qA : GenArena (ConeSite n R))
    (qB : GenArena CB) :
    arenaObs (D ⊗ₖ (1 : Matrix CB CB ℂ))
        (arenaKick (idxFreeU (compositeH_isHermitian (coneHop_isHermitian (n := n) (R := R) J)
          hHB) u) (prodRay qA qB))
      = arenaObs D (arenaKick (idxFreeU (coneHop_isHermitian (n := n) (R := R) J) u) qA) :=
  arenaObs_kronecker_one_composite_run (coneHop_isHermitian (n := n) (R := R) J) hHB D u
    qA qB

end Clock

/-! ### Holonomy against area -/

/-- ★★ **`N` cells of area `a` and curvature `κ` have the holonomy of the area `N a`.** -/
theorem holonomy_cells (κ a : ℝ) (N : ℕ) :
    Complex.exp (Complex.I * κ * a) ^ N = Complex.exp (Complex.I * κ * ((N : ℝ) * a)) := by
  rw [← Complex.exp_nat_mul]
  congr 1
  push_cast
  ring

/-- ★★★ **The curvature is the rate of the holonomy with respect to the area, at zero
area.** -/
theorem hasDerivAt_holonomy_area (κ : ℝ) :
    HasDerivAt (fun A : ℝ => Complex.exp (Complex.I * κ * A)) (Complex.I * κ) 0 := by
  have h := (((hasDerivAt_id (0 : ℝ)).ofReal_comp).const_mul (Complex.I * κ)).cexp
  refine h.congr_deriv ?_
  simp

end CSD.RecordLayer

end
