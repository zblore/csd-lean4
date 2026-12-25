/-
Copyright (c) 2026 Zayn Blore. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zayn Blore
-/
module

public import CsdLean4.RecordLayer.ApproximateNullBoundary

/-!
# The geometry read by clocks that count the flow time

**Category:** 7-SigmaLayer (the record layer; the geometry half of records→spacetime).
BACKLOG #447, RS10, tasks 6 and 8; #446. No new assumption; kinematics on `ℝ × E`.

A pointer coupled through a response law of positive mean counts the flow time
(`coincLawFlow_gated_drift`, UD-429), at a rate that does not depend on the clock's momentum.
Calibrated at rest, such a clock reads the duration `t` of its displacement `(t, x)`, whatever
`x` is. This file says what geometry that separation gives.

* `flowTime`, `isHyperbolicNorm_flowTime`, ★ `posPolarizable_flowTime` — it is a hyperbolic norm
  on the future cone and positively polarizable, so the first condition of the cone theorem
  (BACKLOG #446, L0) does not exclude it;
* ★★ `hypPairing_flowTime` — **its pairing is `t t'`**: a form of rank one, which does not see
  the places;
* ★★ `not_strictlyHyperbolic_flowTime`, ★★ `not_nullBoundary_flowTime` — **it fails strict
  hyperbolicity and it does not vanish on the boundary of the cone**;
* ★★★ `flowTime_reading_sub_properTime_ge` — **a reading within `δ` of the flow time exceeds the
  proper time of `(t, t u)` by at least `t (1 − √(1 − ‖u‖²)) − δ`**;
* ★★ `flowTime_readings_agree` — two such clocks at any two velocities agree: no dilation.

## Exact scope

* **Kinematics.** That a pointer counts the flow time is UD-429 and UD-365; here the reading is
  a hypothesis `|ρ − t| ≤ δ`.
* **The counterexample is exact and it names the missing condition**: of the cone theorem's
  hypotheses, positive polarizability holds; strict hyperbolicity and the null boundary fail.
* **One alternative geometry.** Nothing is inferred about separations other than `flowTime`.

References: `specs/BACKLOG.md` #447, #446; `specs/unified-record-spacetime-plan.md` (UD-365,
UD-429, UD-430); `RecordLayer/HyperbolicNorm.lean` (`IsHyperbolicNorm`, `PosPolarizable`,
`StrictlyHyperbolic`, `hypPairing`, `hyperbolicNorm_lorentzian`);
`RecordLayer/GeneralConeRigidity.lean` (`NullBoundary`, `coneCore`);
`RecordLayer/ProperTimeSeparation.lean` (`futureCone`, `isHyperbolicNorm_properTime`);
`RecordLayer/ResponseLawDrift.lean` (`coincLawFlow_gated_drift`); `specs/future-work.md`.
-/

@[expose] public section

open scoped RealInnerProductSpace

noncomputable section

namespace CSD.RecordLayer

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- The separation read by clocks that count the flow time: the duration of the displacement,
whatever its place. -/
def flowTime (p : ℝ × E) : ℝ := p.1

/-- The flow time is a hyperbolic norm on the future cone. -/
theorem isHyperbolicNorm_flowTime : IsHyperbolicNorm (futureCone (E := E)) flowTime where
  zero_mem := isHyperbolicNorm_properTime.zero_mem
  add_mem := isHyperbolicNorm_properTime.add_mem
  smul_mem := isHyperbolicNorm_properTime.smul_mem
  nonneg := fun hv => (norm_nonneg _).trans (mem_futureCone.1 hv)
  add_le := fun _ _ => le_rfl
  map_smul := fun _ _ => rfl

omit [InnerProductSpace ℝ E] in
/-- ★ **The flow time is positively polarizable**: the cone theorem's first condition does not
exclude it. -/
theorem posPolarizable_flowTime : PosPolarizable (futureCone (E := E)) flowTime :=
  fun v w _ _ => by
    simp only [flowTime, Prod.fst_add]
    ring

omit [InnerProductSpace ℝ E] in
/-- ★★ **The pairing read off the flow time is `t t'`**: it does not see the places. -/
theorem hypPairing_flowTime (v w : ℝ × E) : hypPairing flowTime v w = v.1 * w.1 := by
  simp only [hypPairing, flowTime, Prod.fst_add]
  ring

/-- ★★ **The flow time is not strictly hyperbolic**: it is additive on the independent
displacements `(1, 0)` and `(1, n)`. -/
theorem not_strictlyHyperbolic_flowTime {n : E} (hn : ‖n‖ = 1) :
    ¬ StrictlyHyperbolic (futureCone (E := E)) flowTime := fun h => by
  have h0 : (((1 : ℝ), (0 : E)) : ℝ × E) ∈ futureCone := mem_futureCone.2 (by simp)
  have h1 : (((1 : ℝ), n) : ℝ × E) ∈ futureCone := mem_futureCone.2 (by simp [hn])
  have hn0 : n ≠ 0 := fun h => by simp [h] at hn
  obtain ⟨c, -, hc | hc⟩ := h h0 h1 rfl
  · have a : (1 : ℝ) = c * 1 := congrArg Prod.fst hc
    have b : (0 : E) = c • n := congrArg Prod.snd hc
    rw [mul_one] at a
    rw [← a, one_smul] at b
    exact hn0 b.symm
  · have a : (1 : ℝ) = c * 1 := congrArg Prod.fst hc
    have b : n = c • (0 : E) := congrArg Prod.snd hc
    rw [smul_zero] at b
    exact hn0 b

/-- ★★ **The flow time does not vanish on the boundary of the cone**: it is `1` at `(1, n)`,
which has no room around it. -/
theorem not_nullBoundary_flowTime {n : E} (hn : ‖n‖ = 1) :
    ¬ NullBoundary (futureCone (E := E)) flowTime := fun h => by
  have h1 : (((1 : ℝ), n) : ℝ × E) ∈ futureCone := mem_futureCone.2 (by simp [hn])
  have h2 : (((1 : ℝ), n) : ℝ × E) ∉ coneCore (futureCone (E := E)) := fun hc => by
    obtain ⟨ε, hε, hmem⟩ := hc ((0 : ℝ), n)
    have h3 := mem_futureCone.1 hmem
    simp only [Prod.snd_add, Prod.fst_add, Prod.smul_snd, Prod.smul_fst, smul_zero,
      add_zero] at h3
    rw [show n + ε • n = (1 + ε) • n by rw [add_smul, one_smul], norm_smul, hn, mul_one,
      Real.norm_of_nonneg (by linarith)] at h3
    linarith
  have h3 := h _ h1 h2
  simp [flowTime] at h3

/-- ★★★ **A reading within `δ` of the flow time exceeds the proper time of the displacement by
at least `t (1 − √(1 − ‖u‖²)) − δ`.** -/
theorem flowTime_reading_sub_properTime_ge (u : E) {t ρ δ : ℝ} (ht : 0 ≤ t)
    (h : |ρ - t| ≤ δ) :
    t * (1 - Real.sqrt (1 - ‖u‖ ^ 2)) - δ ≤ ρ - properTime ((t, t • u) : ℝ × E) := by
  rw [properTime_worldline u ht]
  have a := abs_le.1 h
  linarith [a.1]

/-- ★★ **Two clocks that count the flow time agree on every displacement, at any two
velocities**: their readings differ by at most the sum of their errors. So such clocks give
no dilation between observer groups. -/
theorem flowTime_readings_agree {t ρ ρ' δ δ' : ℝ} (h : |ρ - t| ≤ δ) (h' : |ρ' - t| ≤ δ') :
    |ρ - ρ'| ≤ δ + δ' := by
  have a := abs_le.1 h
  have b := abs_le.1 h'
  rw [abs_le]
  constructor <;> linarith [a.1, a.2, b.1, b.2]

end CSD.RecordLayer

end
