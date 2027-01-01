/-
Copyright (c) 2026 Zayn Blore. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zayn Blore
-/
module

public import CsdLean4.RecordLayer.RecordCausalOrder
public import CsdLean4.RecordLayer.UnifiedTorusChartIsotropic
public import CsdLean4.CV.SchrodingerLatticeD

/-!
# "First order is defined by what was first": the law's first term, and the first record

**Category:** 7-SigmaLayer (the record layer). The author's programme "Emergence of
Lorentzian Spacetime and Relativistic Causality from Sigma" (2026-12-31); BACKLOG #449. The
author's sentence of 2027-01-01, "First order is defined by what was first", in both the
readings put to the author, who answered "Both". No new assumption: the two readings are
definitions.

**What was there.**

* For the first reading: the lattice law's symbol at the angles `k` is
  `cliffordSymbol α β (sinS J k) μ` (`latticeDiracHam_mulVec_spinorWave`,
  `CV/DiracLatticeD.lean`), and `|sin x − x| ≤ |x|³/4` for `|x| ≤ 1`
  (`abs_sin_sub_le_cube`). The one-component carrier's band is `2J (1 − cos θ)`
  (`schrBand`, `CV/SchrodingerLatticeD.lean`). No statement says what the law's first term
  is.
* For the second: the order of the first displays of two pointers is derived from the
  relation "held by", with no time order put in (`HeldBy.firstDisplay_lt`,
  `isStrictOrder_feeds`, `RecordLayer/RecordCausalOrder.lean`); a tick count does not see a
  relabelling of the flow parameter (`isTickCount_comp_orderIso`). That the order of two
  first displays does not see it either was not stated.

**What is here.**

*The first reading: first order is the law's first term, written out in the hop.*

* `firstTermD α β J k μ` — the lattice law's first term in the angles: `Σ_i 2J k_i α_i + μ β`;
* ★★★ `norm_latticeSymbol_sub_firstTermD_le` — **the lattice law is its first term up to the
  third order**: for `|k_i| ≤ 1` the symbol differs from it by at most
  `Σ_i (|J|/2) |k_i|³ ‖α_i‖`;
* ★★ `firstTermD_mul_self` — for a Clifford family the first term has the mass shell
  `μ² + Σ_i (2J k_i)²` exactly, at every `k`;
* ★★ `abs_schrBand_le` — **the one-component hop has no first term**: its band is at most
  `|J| θ²`, of the second order.

*The second reading: order in time is fixed by which record was first.*

* `firstTime γ D` — the first time a run `γ` is in the set `D`; `RecordFirst γ D₁ D₂`;
* ★★ `firstTime_comp_orderIso` — under an increasing relabelling `σ` of the flow parameter
  the first time is relabelled with it;
* ★★★ `recordFirst_comp_orderIso` — **which of two records was first does not depend on the
  flow parameter**: it is the same for every increasing relabelling;
* `TickReadout.firstDisplay_eq_firstTime`, ★★★ `TickReadout.HeldBy.recordFirst` — a record
  held by another comes after it, in every relabelling of the flow parameter.

## What this establishes

*First reading.* "First order in the hop" is not a further assumption about the law. Any
law written out in the hop has a first term; for the corpus's law it is `2J k_i α_i`, and
the law is that term up to the third order. What can still fail is that the first term
vanishes, as it does for a one-component hop.

*Second reading.* The order of two records in a run is a fact of the run and the readout.
The flow parameter labels the run; changing the labels by any increasing map changes no
order. So "earlier" can be taken to mean "recorded first", as the author has it.

## Exact scope

* **The first term is in the angles of the lattice**, for the lattice Dirac law of any
  family `α`, `β`; a general hop to nearest neighbours is not written out here. The bound
  is for `|k_i| ≤ 1`.
* **The order of records is for events that occur**: the statement needs each pointer to
  display at some time. The relabelling fixes `0`.
* **Nothing here replaces the flow parameter** in the reading windows of the corpus
  (UA-7): those are still stated in it. What is shown is that the order of records does
  not use its values.

References: `specs/future-work.md` (records to spacetime); `specs/BACKLOG.md` #449;
`specs/lorentzian-causality-programme.md` (§26, §28);
`specs/unified-record-spacetime-plan.md` (UA-7, UA-8, UD-567);
`CV/DiracLatticeD.lean` (`cliffordSymbol`, `cliffordSymbol_mul_self`,
`latticeDiracHam_mulVec_spinorWave`); `CV/DiracAnisotropy.lean` (`sinS`);
`RecordLayer/UnifiedTorusChartIsotropic.lean` (`abs_sin_sub_le_cube`);
`CV/SchrodingerLatticeD.lean` (`schrBand`, `hasDerivAt_schrBand`);
`RecordLayer/RecordCausalOrder.lean` (`TickReadout.firstDisplay`,
`TickReadout.HeldBy.firstDisplay_lt`, `TickReadout.Separated`);
`RecordLayer/UnifiedDiracClockTicks.lean` (`isTickCount_comp_orderIso`).
-/

@[expose] public section

noncomputable section

open CSD.CV CSD.SigmaLayer Set
open scoped Topology Matrix.Norms.L2Operator

namespace CSD.RecordLayer

/-! ### The first reading: the law's first term -/

section FirstTerm

variable {ι S : Type*} [Fintype ι] [DecidableEq ι] [Fintype S] [DecidableEq S]

/-- **The lattice law's first term in the angles**: `Σ_i 2J k_i α_i + μ β`. -/
def firstTermD (α : ι → Matrix S S ℂ) (β : Matrix S S ℂ) (J : ℝ) (k : ι → ℝ) (μ : ℝ) :
    Matrix S S ℂ :=
  cliffordSymbol α β (fun i => 2 * J * k i) μ

omit [DecidableEq ι] in
/-- ★★★ **The lattice law is its first term up to the third order.** -/
theorem norm_latticeSymbol_sub_firstTermD_le (α : ι → Matrix S S ℂ) (β : Matrix S S ℂ)
    (J μ : ℝ) {k : ι → ℝ} (hk : ∀ i, |k i| ≤ 1) :
    ‖cliffordSymbol α β (sinS J k) μ - firstTermD α β J k μ‖
      ≤ ∑ i, |J| / 2 * |k i| ^ 3 * ‖α i‖ := by
  have e : cliffordSymbol α β (sinS J k) μ - firstTermD α β J k μ
      = ∑ i, ((2 * J * (Real.sin (k i) - k i) : ℝ) : ℂ) • α i := by
    simp only [firstTermD, cliffordSymbol, sinS, add_sub_add_right_eq_sub,
      ← Finset.sum_sub_distrib, ← sub_smul]
    refine Finset.sum_congr rfl fun i _ => ?_
    congr 1
    push_cast
    ring
  rw [e]
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun i _ => ?_)
  rw [norm_smul, Complex.norm_real, Real.norm_eq_abs, abs_mul, abs_mul, abs_two]
  refine mul_le_mul_of_nonneg_right ?_ (norm_nonneg _)
  have h := abs_sin_sub_le_cube (hk i)
  nlinarith [abs_nonneg J, abs_nonneg (Real.sin (k i) - k i), pow_nonneg (abs_nonneg (k i)) 3]

/-- ★★ **For a Clifford family the first term has the mass shell exactly.** -/
theorem firstTermD_mul_self {α : ι → Matrix S S ℂ} {β : Matrix S S ℂ}
    (h : IsCliffordFamily α β) (J : ℝ) (k : ι → ℝ) (μ : ℝ) :
    firstTermD α β J k μ * firstTermD α β J k μ
      = ((μ ^ 2 + ∑ i, (2 * J * k i) ^ 2 : ℝ) : ℂ) • (1 : Matrix S S ℂ) :=
  cliffordSymbol_mul_self h _ μ

end FirstTerm

/-- ★★ **The one-component hop has no first term**: its band is of the second order. -/
theorem abs_schrBand_le (J θ : ℝ) : |schrBand J θ| ≤ |J| * θ ^ 2 := by
  have h1 := Real.one_sub_sq_div_two_le_cos (x := θ)
  have h2 := Real.cos_le_one θ
  rw [schrBand, abs_mul, abs_mul, abs_two, abs_of_nonneg (by linarith : 0 ≤ 1 - Real.cos θ)]
  nlinarith [abs_nonneg J]

/-! ### The second reading: which record was first -/

section FirstRecord

variable {X : Type*}

/-- **The first time a run is in a set.** -/
def firstTime (γ : ℝ → X) (D : Set X) : ℝ := sInf {u | 0 ≤ u ∧ γ u ∈ D}

/-- **The record `D₁` is first**: its first time is before that of `D₂`. -/
def RecordFirst (γ : ℝ → X) (D₁ D₂ : Set X) : Prop := firstTime γ D₁ < firstTime γ D₂

/-- ★★ **Under an increasing relabelling of the flow parameter the first time is relabelled
with it.** -/
theorem firstTime_comp_orderIso (γ : ℝ → X) (D : Set X) (σ : ℝ ≃o ℝ) (h0 : σ 0 = 0)
    (hne : ∃ u, 0 ≤ u ∧ γ u ∈ D) :
    firstTime (γ ∘ σ) D = σ.symm (firstTime γ D) := by
  have hs0 : σ.symm 0 = 0 := by
    have := σ.symm_apply_apply 0
    rwa [h0] at this
  have himg : {u | 0 ≤ u ∧ (γ ∘ σ) u ∈ D} = σ.symm '' {u | 0 ≤ u ∧ γ u ∈ D} := by
    ext u
    constructor
    · rintro ⟨hu, hd⟩
      refine ⟨σ u, ⟨?_, hd⟩, σ.symm_apply_apply u⟩
      rw [← h0]
      exact σ.monotone hu
    · rintro ⟨w, ⟨hw, hd⟩, rfl⟩
      refine ⟨?_, ?_⟩
      · rw [← hs0]
        exact σ.symm.monotone hw
      · simpa using hd
  rw [firstTime, firstTime, himg]
  exact (σ.symm.map_csInf' hne ⟨0, fun _ hu => hu.1⟩).symm

/-- ★★★ **Which of two records was first does not depend on the flow parameter.** -/
theorem recordFirst_comp_orderIso (γ : ℝ → X) (D₁ D₂ : Set X) (σ : ℝ ≃o ℝ) (h0 : σ 0 = 0)
    (h₁ : ∃ u, 0 ≤ u ∧ γ u ∈ D₁) (h₂ : ∃ u, 0 ≤ u ∧ γ u ∈ D₂) :
    RecordFirst (γ ∘ σ) D₁ D₂ ↔ RecordFirst γ D₁ D₂ := by
  rw [RecordFirst, RecordFirst, firstTime_comp_orderIso γ D₁ σ h0 h₁,
    firstTime_comp_orderIso γ D₂ σ h0 h₂]
  exact σ.symm.lt_iff_lt

end FirstRecord

namespace TickReadout

variable {X : Type*} [TopologicalSpace X] [MeasurableSpace X]
  {D : ConstraintDynamics X} {ι : Type*} {A : TickReadout D ι}

/-- The first display of a pointer is the first time of its displaying set. -/
theorem firstDisplay_eq_firstTime (i : ι) (z : X) :
    A.firstDisplay i z = firstTime (fun u => D.flow u z) (A.disp i) := rfl

/-- ★★★ **A record held by another comes after it, in every relabelling of the flow
parameter.** -/
theorem HeldBy.recordFirst {S : Set X} {i j : ι} (h : A.HeldBy S i j) (hsep : A.Separated)
    {z : X} (hz : z ∈ S) (hj : ∃ t, 0 ≤ t ∧ D.flow t z ∈ A.disp j) (σ : ℝ ≃o ℝ)
    (h0 : σ 0 = 0) :
    RecordFirst ((fun u => D.flow u z) ∘ σ) (A.disp i) (A.disp j) := by
  obtain ⟨u, hu0, hui, -⟩ := h.exists_lt_firstDisplay hsep hz hj
  rw [recordFirst_comp_orderIso _ _ _ σ h0 ⟨u, hu0, hui⟩ hj]
  exact h.firstDisplay_lt hsep hz hj

end TickReadout

end CSD.RecordLayer

end
