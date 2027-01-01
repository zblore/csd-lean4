/-
Copyright (c) 2026 Zayn Blore. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zayn Blore
-/
module

public import CsdLean4.RecordLayer.RecordConeOrder
public import CsdLean4.RecordLayer.BoostComposition

/-!
# The cone's order is the same for every observer in relative motion

**Category:** 7-SigmaLayer (the record layer). The author's programme "Emergence of
Lorentzian Spacetime and Relativistic Causality from Sigma" (2026-12-31), the open item 4 of
`specs/lorentzian-causality-programme.md` §24.4; BACKLOG #449. No new assumption;
kinematics.

**What was there.** `RecordLayer/LorentzKinematics.lean`: every boost keeps the Minkowski
square (`minkowskiSqD_boostD`); an event later than another by at least their distance is
later after every boost (`timelike_order_boostD`); two spacelike events are reversed in time
by some boost (`exists_boostD_reverses_spacelike`). `RecordLayer/BoostComposition.lean`: a
boost is undone by the opposite one (`boostD_neg_boostD`). `RecordLayer/RecordConeOrder.lean`:
the cone's order `ConeBefore` is a partial order, and a reading's response to a kick above
the tail puts the displacement in the future cone (`mem_futureCone_of_response`). That the
cone's order, as a relation, is the same after a boost was not stated.

**What is here.**

* ★★ `boostD_mem_futureCone`, `boostD_mem_futureCone_iff` — **a boost carries the future
  cone onto itself**;
* ★★★ `coneBefore_boostD_iff` — **the cone's order is the same in every boosted frame**;
* ★★ `spacelike_boostD_iff` — two events neither of which is in the other's cone stay so
  after every boost: the region in which no order holds is the same for every observer;
* ★★★ `response_in_cone_every_frame` — **a reading's response to a kick above the tail puts
  the displacement in the future cone in every boosted frame** (the conclusion of
  `mem_futureCone_of_response`, boosted).

## What this establishes

The statement "outside the cone" in the no-signalling and record theorems of the lattice
is about a set of pairs of events that does not depend on the observer's motion: an
observer in relative motion, using the boosted times and places, finds the same pairs
inside and the same pairs outside. So the order that records obey is not the lattice's
frame's alone.

## Exact scope

* **Kinematics of the latent coordinates.** The events are pairs (time as a length, place)
  in the lattice's frame, in the unit in which the cone's speed is `1`; the boosts are the
  maps `boostD` of those coordinates. No moving observer's apparatus or record is in this
  module.
* **The bounds keep the lattice's frame.** The tail and the margin of the response are
  stated in the lattice's frame; nothing here restates them in a moving frame.
* **Not L12.** Locality stated with distances read from records is not proved; the
  distances here are the lattice's.

References: `specs/future-work.md` (records to spacetime); `specs/BACKLOG.md` #449;
`specs/lorentzian-causality-programme.md` (§24.4, §25);
`specs/operational-spacetime-architecture.md` (§9, L11, L12);
`specs/unified-record-spacetime-plan.md` (UD-544, UD-563);
`RecordLayer/LorentzKinematics.lean` (`boostD`, `minkowskiSqD_boostD`,
`timelike_order_boostD`, `exists_boostD_reverses_spacelike`);
`RecordLayer/BoostComposition.lean` (`boostD_neg_boostD`);
`RecordLayer/RecordConeOrder.lean` (`ConeBefore`, `coneBefore_iff`,
`mem_futureCone_of_response`); `RecordLayer/ProperTimeSeparation.lean` (`futureCone`).
-/

@[expose] public section

noncomputable section

open CSD.CV CSD.LF4 Matrix NormedSpace
open scoped RealInnerProductSpace Matrix.Norms.L2Operator

namespace CSD.RecordLayer

section Cone

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- ★★ **A boost carries the future cone into itself.** -/
theorem boostD_mem_futureCone {n : E} (hn : ‖n‖ = 1) {v : ℝ} (hv : |v| < 1) {Δ : ℝ × E}
    (h : Δ ∈ futureCone) : boostD n v Δ ∈ futureCone := by
  rw [mem_futureCone] at h ⊢
  have h0 : 0 ≤ Δ.1 := (norm_nonneg _).trans h
  have hle : v * ⟪n, Δ.2⟫ ≤ Δ.1 := by
    calc v * ⟪n, Δ.2⟫ ≤ |v * ⟪n, Δ.2⟫| := le_abs_self _
      _ = |v| * |⟪n, Δ.2⟫| := abs_mul _ _
      _ ≤ 1 * (‖n‖ * ‖Δ.2‖) :=
          mul_le_mul hv.le (abs_real_inner_le_norm _ _) (abs_nonneg _) zero_le_one
      _ = ‖Δ.2‖ := by rw [hn, one_mul, one_mul]
      _ ≤ Δ.1 := h
  have hb : (boostD n v Δ).1 = boostGamma v * (Δ.1 - v * ⟪n, Δ.2⟫) := rfl
  have ht : 0 ≤ (boostD n v Δ).1 := by
    rw [hb]
    exact mul_nonneg (boostGamma_pos hv).le (by linarith)
  have hsq := minkowskiSqD_boostD hn hv Δ
  rw [minkowskiSqD_eq, minkowskiSqD_eq] at hsq
  have hsq0 : 0 ≤ Δ.1 ^ 2 - ‖Δ.2‖ ^ 2 := by
    nlinarith [norm_nonneg Δ.2]
  exact abs_le_of_sq_le_sq' (by nlinarith [norm_nonneg (boostD n v Δ).2]) ht |>.2

theorem boostD_mem_futureCone_iff {n : E} (hn : ‖n‖ = 1) {v : ℝ} (hv : |v| < 1)
    {Δ : ℝ × E} : boostD n v Δ ∈ futureCone ↔ Δ ∈ futureCone := by
  refine ⟨fun h => ?_, boostD_mem_futureCone hn hv⟩
  have h' := boostD_mem_futureCone hn (v := -v) (by rwa [abs_neg]) h
  rwa [boostD_neg_boostD hn hv] at h'

/-- ★★★ **The cone's order is the same in every boosted frame.** -/
theorem coneBefore_boostD_iff {n : E} (hn : ‖n‖ = 1) {v : ℝ} (hv : |v| < 1)
    (e₁ e₂ : ℝ × E) : ConeBefore (boostD n v e₁) (boostD n v e₂) ↔ ConeBefore e₁ e₂ := by
  rw [ConeBefore, ConeBefore, ← boostD_sub, boostD_mem_futureCone_iff hn hv]

/-- ★★ **Two events with no order between them have none after every boost.** -/
theorem spacelike_boostD_iff {n : E} (hn : ‖n‖ = 1) {v : ℝ} (hv : |v| < 1)
    (e₁ e₂ : ℝ × E) :
    (¬ ConeBefore (boostD n v e₁) (boostD n v e₂) ∧ ¬ ConeBefore (boostD n v e₂) (boostD n v e₁))
      ↔ (¬ ConeBefore e₁ e₂ ∧ ¬ ConeBefore e₂ e₁) := by
  rw [coneBefore_boostD_iff hn hv, coneBefore_boostD_iff hn hv]

end Cone

section Response

variable {ι S : Type*} [Fintype ι] [DecidableEq ι] [Fintype S] [DecidableEq S] [Nonempty S]
  {L : ℕ} [NeZero L] {α : ι → Matrix S S ℂ} {β : Matrix S S ℂ}

/-- ★★★ **A response above the tail puts the displacement in the future cone, in every
boosted frame.** -/
theorem response_in_cone_every_frame (h : IsCliffordFamily α β) (J μ : ℝ)
    (c x : ι → ZMod L) {Y : Set (ι → ZMod L)}
    {D : Matrix ((ι → ZMod L) × S) ((ι → ZMod L) × S) ℂ} (hD : SiteSuppG Prod.fst {x} D)
    {W : Matrix.unitaryGroup ((ι → ZMod L) × S) ℂ} (hW : IdOffG Prod.fst Y W.val)
    {lam ρ m : ℝ} (hlam : 0 < lam) (hY : ∀ y ∈ Y, siteDist L c y ≤ ρ) {u : ℝ} (hu : 0 ≤ u)
    {U : Matrix.unitaryGroup ((ι → ZMod L) × S) ℂ}
    (hU : U.val = exp (u • ((-Complex.I) • latticeDiracHam (L := L) α β J μ)))
    (p : GenArena ((ι → ZMod L) × S))
    (hresp : 4 * ‖D‖ * Real.exp (-lam * m)
      < |arenaObs D (arenaKick U (arenaKick W p)) - arenaObs D (arenaKick U p)|)
    {n : EuclideanSpace ℝ ι} (hn : ‖n‖ = 1) {v : ℝ} (hv : |v| < 1) :
    boostD n v
        ((2 * |J| * Real.sinh lam / lam * u + ρ + m, dispVec L c x) : ℝ × EuclideanSpace ℝ ι)
      ∈ futureCone :=
  boostD_mem_futureCone hn hv
    (mem_futureCone_of_response h J μ c x hD hW hlam hY hu hU p hresp)

end Response

end CSD.RecordLayer

end
