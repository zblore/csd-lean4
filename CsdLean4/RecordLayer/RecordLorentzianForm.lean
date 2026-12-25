/-
Copyright (c) 2026 Zayn Blore. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zayn Blore
-/
module

public import CsdLean4.RecordLayer.ClockReadingTrianglePlacedClocks
public import CsdLean4.RecordLayer.OperationalEventSeparation
public import CsdLean4.RecordLayer.GalileanTransformation

/-!
# A Lorentzian form from the records of three clocks

**Category:** 7-SigmaLayer (the record layer; the geometry half of records→spacetime).
BACKLOG #447 (RS9, tasks 10 and 11, and the acceptance criterion) and #446;
`specs/unified-record-spacetime-plan.md`, UD-419.

Three clock readings on a triangle of events fix a symmetric form on the plane of the triangle's
two legs. This file shows that the form made from the tick counts of
`torus_family_triangle_placed_clocks` is Lorentzian and near the Minkowski form, and states the
cone theorem for the operational separation and the step from observer equivalence to boosts.

## What is proved

**The form of three readings** (`x` along the first leg, `y` along the second, `z` across both):

* `readPairing x y z = (z² − x² − y²)/2`, `gramForm x y z` on coefficient pairs;
  `gramForm_symm`, `gramForm_add_left`, `gramForm_smul_left`, `gramForm_readings`;
* ★★★ `gramForm_lorentzian` — for `x, y ≥ 0` and `x + y < z` the determinant
  `x² y² − readPairing²` is negative, the form is positive on `(1, 1)` and negative somewhere;
* `abs_sq_sub_sq_le_of_le`, `abs_readPairing_sub_le`;
* ★★ `gramForm_properTime` — for exact proper-time readings the form is the Minkowski form on
  the plane of the legs; `properTime_le_fst`, `properTime_three_fifths`.

**From the records.**

* ★★★ `record_gram_lorentzian` — **in the family `k ≥ 1`, `Q ≥ 10⁴⁰ k⁸` of three clocks placed
  apart in one flow, the form made from the six tick counts has negative determinant, is
  positive on the sum of the legs and negative on a combination, and its entries are within
  `41060 Q² k`, `45177 Q² k` and `114897 Q² k` of the Minkowski form's on `q − p`, `s − q`**
  (entries of size `4194304 Q² k²` and `8912896 Q² k²`: relative error of order `1/k`).

**The operational separation.**

* ★★★ `opSep_lorentzian` — `eventSeparation_lorentzian` applied to `opSep`: the reverse
  triangle inequality is not among the hypotheses.

**Boosts.**

* `rule_invariant_of_observer_equivalence` — if two observers compute a separation by the same
  rule from their own coordinates, the results agree, and their coordinates of displacements
  are related by `Λ`, the rule is unchanged by `Λ`;
* ★★★ `boostInvariant_eq_interval` — on `|x| ≤ t`, a rule that scales linearly and is unchanged
  by `lorentzBoost 1 (−β)` for every `|β| < 1` is `τ (1, 0) √(t² − x²)`.

## Which hypotheses follow from the dynamics and which are assumed

* **By construction:** the reverse triangle inequality of the operational separation
  (`opSep_add_le`); that one route's reading is at most the separation
  (`HistoryReading.le_opSep`).
* **Derived from the flow:** three readings near proper time on the triangle's legs and the
  strict inequality with a margin (`torus_family_triangle_placed_clocks`); from those, the
  Lorentzian signature of the form on the triangle's plane and its closeness to the Minkowski
  form (`record_gram_lorentzian`); that two observers' coordinates of three events are related
  by the boost, within errors (`released_radar_open`).
* **Assumed:** nonnegativity, translation invariance and homogeneity of the clocks' readings for
  all displacements (`isEventSeparation_opSep`; derived within errors only on the legs
  treated); positive polarizability and strict hyperbolicity for all displacements
  (`opSep_lorentzian`; a uniform bound on the defect gives a nearby form,
  `exists_form_near_of_polDefect`); the null boundary and the line-closed cone, from which the
  round cone follows (`cone_eq_formCone`); that both observers use one rule, the equivalence of
  observer systems (`rule_invariant_of_observer_equivalence`).
* **Not used:** a random field of records (the author's decision on L3 and L5 of #446).

## What this says and does not say

* The record form lives on the plane of one triangle, legs at speed `3/5`. A form on all of
  `ℝ × E` from records needs readings on legs in enough directions; that is not done.
* The boost invariance of a rule is not derived from the dynamics. It is reduced to the
  equivalence of the two observer systems, which is assumed, and to the boost relation between
  their records, which the released radar run gives within errors.

References: `specs/BACKLOG.md` #447, #446, #298; arXiv:2508.17052;
`RecordLayer/ClockReadingTrianglePlacedClocks.lean`, `RecordLayer/OperationalEventSeparation.lean`
(`isEventSeparation_opSep`), `RecordLayer/GeneralConeRigidity.lean` (`cone_eq_formCone`),
`RecordLayer/ApproximatePolarisation.lean`, `RecordLayer/HyperbolicNormModels.lean`
(`boostInvariant_eq_sqrt`), `RecordLayer/ReleasedRadarOpen.lean` (`released_radar_open`),
`RecordLayer/ProperTimeSeparation.lean` (`eventSeparation_lorentzian`); `specs/future-work.md`.
-/

@[expose] public section

open CSD.CV CSD.LF4 Projectivization Matrix.UnitaryGroup MeasureTheory NormedSpace Set
open scoped Manifold ContDiff Matrix Matrix.Norms.L2Operator LinearAlgebra.Projectivization
open scoped Topology Kronecker RealInnerProductSpace

noncomputable section

namespace CSD.RecordLayer

/-! ### The form fixed by three readings -/

/-- **The pairing of two displacements read from three clocks**: half of the square of the
reading across both, less the squares of the readings along each. -/
def readPairing (x y z : ℝ) : ℝ := (z ^ 2 - x ^ 2 - y ^ 2) / 2

/-- **The form on the plane of two displacements fixed by three readings** `x` (along the
first), `y` (along the second) and `z` (across both), in the coefficients of the two
displacements. -/
def gramForm (x y z : ℝ) (c c' : ℝ × ℝ) : ℝ :=
  c.1 * c'.1 * x ^ 2 + (c.1 * c'.2 + c.2 * c'.1) * readPairing x y z + c.2 * c'.2 * y ^ 2

theorem gramForm_symm (x y z : ℝ) (c c' : ℝ × ℝ) :
    gramForm x y z c c' = gramForm x y z c' c := by
  unfold gramForm
  ring

theorem gramForm_add_left (x y z : ℝ) (c d c' : ℝ × ℝ) :
    gramForm x y z (c + d) c' = gramForm x y z c c' + gramForm x y z d c' := by
  unfold gramForm
  simp only [Prod.fst_add, Prod.snd_add]
  ring

theorem gramForm_smul_left (x y z a : ℝ) (c c' : ℝ × ℝ) :
    gramForm x y z (a • c) c' = a * gramForm x y z c c' := by
  unfold gramForm
  simp only [Prod.smul_fst, Prod.smul_snd, smul_eq_mul]
  ring

/-- The form returns the three readings it was made from. -/
theorem gramForm_readings (x y z : ℝ) :
    gramForm x y z (1, 0) (1, 0) = x ^ 2 ∧ gramForm x y z (0, 1) (0, 1) = y ^ 2
      ∧ gramForm x y z (1, 1) (1, 1) = z ^ 2 := by
  unfold gramForm readPairing
  refine ⟨by ring, by ring, by ring⟩

/-- **A strict three-clock inequality puts the pairing above the product.** -/
theorem mul_lt_readPairing {x y z : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y) (hz : x + y < z) :
    x * y < readPairing x y z := by
  unfold readPairing
  nlinarith only [hx, hy, hz, mul_pos (sub_pos.2 hz) (by linarith only [hx, hy, hz] : 0 < z + x +
      y)]

/-- ★★★ **Three readings with a strict three-clock inequality fix a Lorentzian form on their
plane.** For readings `x, y ≥ 0` and `x + y < z`: the determinant of the form is negative, the
form is positive on the sum of the two displacements and negative on some combination. -/
theorem gramForm_lorentzian {x y z : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y) (hz : x + y < z) :
    x ^ 2 * y ^ 2 - readPairing x y z ^ 2 < 0 ∧ 0 < gramForm x y z (1, 1) (1, 1)
      ∧ ∃ w : ℝ × ℝ, gramForm x y z w w < 0 := by
  have hP := mul_lt_readPairing hx hy hz
  have hxy : 0 ≤ x * y := mul_nonneg hx hy
  have hdet : x ^ 2 * y ^ 2 - readPairing x y z ^ 2 < 0 := by
    nlinarith only [hP, hxy]
  refine ⟨hdet, ?_, ?_⟩
  · rw [(gramForm_readings x y z).2.2]
    have : 0 < z := by linarith only [hx, hy, hz]
    positivity
  · rcases hx.eq_or_lt with h0 | h0
    · subst h0
      refine ⟨(y ^ 2 + 1, -readPairing 0 y z), ?_⟩
      rw [zero_mul] at hP
      have e : gramForm 0 y z (y ^ 2 + 1, -readPairing 0 y z) (y ^ 2 + 1, -readPairing 0 y z)
          = -(readPairing 0 y z ^ 2 * (y ^ 2 + 2)) := by
        unfold gramForm
        ring
      rw [e]
      have : 0 < readPairing 0 y z ^ 2 * (y ^ 2 + 2) := by positivity
      linarith only [this]
    · refine ⟨(readPairing x y z, -x ^ 2), ?_⟩
      have e : gramForm x y z (readPairing x y z, -x ^ 2) (readPairing x y z, -x ^ 2)
          = x ^ 2 * (x ^ 2 * y ^ 2 - readPairing x y z ^ 2) := by
        unfold gramForm
        ring
      rw [e]
      exact mul_neg_of_pos_of_neg (by positivity) hdet

/-- A reading within `δ` of a value in `[0, M]` has its square within `δ (2M + δ)`. -/
theorem abs_sq_sub_sq_le_of_le {x a δ M : ℝ} (h : |x - a| ≤ δ) (ha : 0 ≤ a) (haM : a ≤ M) :
    |x ^ 2 - a ^ 2| ≤ δ * (2 * M + δ) := by
  have e : x ^ 2 - a ^ 2 = (x - a) * (x + a) := by ring
  have h2 : |x + a| ≤ 2 * M + δ := by
    have := abs_le.1 h
    rw [abs_le]
    constructor <;> linarith only [this.1, this.2, ha, haM]
  rw [e, abs_mul]
  exact mul_le_mul h h2 (abs_nonneg _) ((abs_nonneg _).trans h)

/-- The pairing read from three clocks is within half the sum of the three errors of squares. -/
theorem abs_readPairing_sub_le {x y z a b c ex ey ez : ℝ} (hx : |x ^ 2 - a ^ 2| ≤ ex)
    (hy : |y ^ 2 - b ^ 2| ≤ ey) (hz : |z ^ 2 - c ^ 2| ≤ ez) :
    |readPairing x y z - readPairing a b c| ≤ (ex + ey + ez) / 2 := by
  unfold readPairing
  have h1 := abs_le.1 hx
  have h2 := abs_le.1 hy
  have h3 := abs_le.1 hz
  rw [abs_le]
  constructor <;> linarith only [h1.1, h1.2, h2.1, h2.2, h3.1, h3.2]

/-! ### The form of exact carried clocks is the Minkowski form -/

section Minkowski

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- The pairing read from exact carried clocks is the Minkowski form of the two legs. -/
theorem readPairing_properTime {u v : ℝ × E} (hu : u ∈ futureCone) (hv : v ∈ futureCone) :
    readPairing (properTime u) (properTime v) (properTime (u + v)) = minkowskiForm u v := by
  rw [minkowskiForm_eq_hypPairing hu hv]
  rfl

/-- ★★ **With exact carried clocks the form of three readings is the Minkowski form on the plane
of the two legs.** -/
theorem gramForm_properTime {u v : ℝ × E} (hu : u ∈ futureCone) (hv : v ∈ futureCone)
    (c c' : ℝ × ℝ) :
    gramForm (properTime u) (properTime v) (properTime (u + v)) c c'
      = minkowskiForm (c.1 • u + c.2 • v) (c'.1 • u + c'.2 • v) := by
  unfold gramForm
  rw [readPairing_properTime hu hv, properTime_sq hu, properTime_sq hv, minkowskiSqD_eq_form,
    minkowskiSqD_eq_form]
  simp only [map_add, map_smul, LinearMap.add_apply, LinearMap.smul_apply, smul_eq_mul]
  rw [minkowskiForm_apply v u, minkowskiInner_swap v u, ← minkowskiForm_apply u v]
  ring

/-- Proper time is at most the elapsed time. -/
theorem properTime_le_fst {p : ℝ × E} (hp : p ∈ futureCone) : properTime p ≤ p.1 := by
  have h0 : 0 ≤ p.1 := (norm_nonneg _).trans (mem_futureCone.1 hp)
  unfold properTime
  rw [Real.sqrt_le_iff]
  refine ⟨h0, ?_⟩
  rw [minkowskiSqD_eq]
  nlinarith only [sq_nonneg ‖p.2‖]

/-- The proper time of a leg at speed `3/5`. -/
theorem properTime_three_fifths {T : ℝ} (hT : 0 ≤ T) {n : E} (hn : ‖n‖ = 1) (σ : ℝ)
    (hσ : |σ| = 1) :
    ((T, T • (σ • ((3 / 5 : ℝ) • n))) : ℝ × E) ∈ futureCone
      ∧ properTime ((T, T • (σ • ((3 / 5 : ℝ) • n))) : ℝ × E) = 4 / 5 * T := by
  have hnorm : ‖T • (σ • ((3 / 5 : ℝ) • n))‖ = 3 / 5 * T := by
    rw [norm_smul, norm_smul, norm_smul, hn, Real.norm_of_nonneg hT, Real.norm_eq_abs, hσ,
      Real.norm_of_nonneg (by norm_num : (0 : ℝ) ≤ 3 / 5)]
    ring
  refine ⟨mem_futureCone.2 (by rw [hnorm]; linarith only [hT]), ?_⟩
  unfold properTime
  rw [minkowskiSqD_eq]
  show Real.sqrt (T ^ 2 - ‖T • (σ • ((3 / 5 : ℝ) • n))‖ ^ 2) = 4 / 5 * T
  rw [hnorm, show T ^ 2 - (3 / 5 * T) ^ 2 = (4 / 5 * T) ^ 2 by ring]
  exact Real.sqrt_sq (by linarith only [hT])

end Minkowski

/-! ### The form read from the records of three placed clocks -/

section Records

variable {L : ℕ} [NeZero L]

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

set_option maxHeartbeats 1600000 in
set_option synthInstance.maxSize 4096 in
/-- ★★★ **A Lorentzian form from the records of three placed clocks.** In the family of
`torus_family_triangle_placed_clocks` (`k ≥ 1`, `Q ≥ 10⁴⁰ k⁸`, three clocks placed apart in one
flow, legs `q − p` and `s − q` at speed `3/5` out and back), let `x`, `y`, `z` be the three
readings made from the six tick counts: the out clock's, the returning clock's and the resting
clock's. The form `gramForm x y z` on the plane of the two legs is made from those three numbers
alone. Its determinant is negative, it is positive on the sum of the legs and negative on some
combination; and its three entries are within `41060 Q² k`, `45177 Q² k` and `114897 Q² k` of
the Minkowski form's entries on `q − p` and `s − q`, which are of size `Q² k²` times `4194304`
and `8912896`. -/
theorem record_gram_lorentzian {Q k : ℕ} (hk : 1 ≤ k) (hQ : 10 ^ 40 * k ^ 8 ≤ Q)
    (hL : L = 65536 * Q * k) {m : ℕ} (e : ThreeIdx L ≃ Fin (m + 1))
    {tAp tCp tAq tBq tBs tCs : ℝ}
    (hAp : |tAp - 1000 * (Q : ℝ) * k| ≤ 1000 * Q * k / (4600 * k))
    (hCp : |tCp - 1000 * (Q : ℝ) * k| ≤ 1000 * Q * k / (4600 * k))
    (hAq : |tAq - 3560 * (Q : ℝ) * k| ≤ 3560 * Q * k / (35000 * k))
    (hBq : |tBq - 3560 * (Q : ℝ) * k| ≤ 3560 * Q * k / (35000 * k))
    (hBs : |tBs - 6120 * (Q : ℝ) * k| ≤ 6120 * Q * k / (32500 * k))
    (hCs : |tCs - 6120 * (Q : ℝ) * k| ≤ 6120 * Q * k / (32500 * k)) {n : E} (hn : ‖n‖ = 1)
    {p q s : ℝ × E}
    (hpq : q - p = (2560 * (Q : ℝ) * k, (2560 * (Q : ℝ) * k) • ((3 / 5 : ℝ) • n)))
    (hqs : s - q = (2560 * (Q : ℝ) * k, (2560 * (Q : ℝ) * k) • (-((3 / 5 : ℝ) • n)))) :
    ∃ NAp NCp NAq NBq NBs NCs : ℕ,
      IsTickCount {x : HexaSigma m | x.1.1.1.1.1.2 ∈ readyArc 2}
          {x : HexaSigma m | x.1.1.1.1.1.2 ∈ displayArc} (placedClocksRun hk hQ hL e) tAp NAp
      ∧ IsTickCount {x : HexaSigma m | x.1.1.1.1.2 ∈ readyArc 2}
          {x : HexaSigma m | x.1.1.1.1.2 ∈ displayArc} (placedClocksRun hk hQ hL e) tCp NCp
      ∧ IsTickCount {x : HexaSigma m | x.1.1.1.2 ∈ readyArc 2}
          {x : HexaSigma m | x.1.1.1.2 ∈ displayArc} (placedClocksRun hk hQ hL e) tAq NAq
      ∧ IsTickCount {x : HexaSigma m | x.1.1.2 ∈ readyArc 2}
          {x : HexaSigma m | x.1.1.2 ∈ displayArc} (placedClocksRun hk hQ hL e) tBq NBq
      ∧ IsTickCount {x : HexaSigma m | x.1.2 ∈ readyArc 2}
          {x : HexaSigma m | x.1.2 ∈ displayArc} (placedClocksRun hk hQ hL e) tBs NBs
      ∧ IsTickCount {x : HexaSigma m | x.2 ∈ readyArc 2}
          {x : HexaSigma m | x.2 ∈ displayArc} (placedClocksRun hk hQ hL e) tCs NCs
      ∧ (((NAq : ℝ) * (2 * Real.pi / (16 / (Q : ℝ))) - (NAp : ℝ) * (2 * Real.pi / (16 / (Q :
          ℝ)))) ^ 2 * ((NBs : ℝ) * (2 * Real.pi / (16 / (Q : ℝ))) - (NBq : ℝ) * (2 * Real.pi /
              (16 / (Q : ℝ)))) ^ 2
            - readPairing ((NAq : ℝ) * (2 * Real.pi / (16 / (Q : ℝ))) - (NAp : ℝ) * (2 * Real.pi
                / (16 / (Q : ℝ)))) ((NBs : ℝ) * (2 * Real.pi / (16 / (Q : ℝ))) - (NBq : ℝ) * (2 *
                    Real.pi / (16 / (Q : ℝ)))) ((NCs : ℝ) * (2 * Real.pi / (16 / (Q : ℝ))) - (NCp
                        : ℝ) * (2 * Real.pi / (16 / (Q : ℝ)))) ^ 2 < 0)
      ∧ (0 < gramForm ((NAq : ℝ) * (2 * Real.pi / (16 / (Q : ℝ))) - (NAp : ℝ) * (2 * Real.pi /
          (16 / (Q : ℝ)))) ((NBs : ℝ) * (2 * Real.pi / (16 / (Q : ℝ))) - (NBq : ℝ) * (2 * Real.pi
              / (16 / (Q : ℝ)))) ((NCs : ℝ) * (2 * Real.pi / (16 / (Q : ℝ))) - (NCp : ℝ) * (2 *
                  Real.pi / (16 / (Q : ℝ)))) (1, 1) (1, 1))
      ∧ (∃ w : ℝ × ℝ, gramForm ((NAq : ℝ) * (2 * Real.pi / (16 / (Q : ℝ))) - (NAp : ℝ) * (2 *
          Real.pi / (16 / (Q : ℝ)))) ((NBs : ℝ) * (2 * Real.pi / (16 / (Q : ℝ))) - (NBq : ℝ) * (2
              * Real.pi / (16 / (Q : ℝ)))) ((NCs : ℝ) * (2 * Real.pi / (16 / (Q : ℝ))) - (NCp :
                  ℝ) * (2 * Real.pi / (16 / (Q : ℝ)))) w w < 0)
      ∧ (|gramForm ((NAq : ℝ) * (2 * Real.pi / (16 / (Q : ℝ))) - (NAp : ℝ) * (2 * Real.pi / (16 /
          (Q : ℝ)))) ((NBs : ℝ) * (2 * Real.pi / (16 / (Q : ℝ))) - (NBq : ℝ) * (2 * Real.pi / (16
              / (Q : ℝ)))) ((NCs : ℝ) * (2 * Real.pi / (16 / (Q : ℝ))) - (NCp : ℝ) * (2 * Real.pi
                  / (16 / (Q : ℝ)))) (1, 0) (1, 0) - minkowskiForm (q - p) (q - p)|
          ≤ 41060 * (Q : ℝ) ^ 2 * k)
      ∧ (|gramForm ((NAq : ℝ) * (2 * Real.pi / (16 / (Q : ℝ))) - (NAp : ℝ) * (2 * Real.pi / (16 /
          (Q : ℝ)))) ((NBs : ℝ) * (2 * Real.pi / (16 / (Q : ℝ))) - (NBq : ℝ) * (2 * Real.pi / (16
              / (Q : ℝ)))) ((NCs : ℝ) * (2 * Real.pi / (16 / (Q : ℝ))) - (NCp : ℝ) * (2 * Real.pi
                  / (16 / (Q : ℝ)))) (0, 1) (0, 1) - minkowskiForm (s - q) (s - q)|
          ≤ 45177 * (Q : ℝ) ^ 2 * k)
      ∧ (|gramForm ((NAq : ℝ) * (2 * Real.pi / (16 / (Q : ℝ))) - (NAp : ℝ) * (2 * Real.pi / (16 /
          (Q : ℝ)))) ((NBs : ℝ) * (2 * Real.pi / (16 / (Q : ℝ))) - (NBq : ℝ) * (2 * Real.pi / (16
              / (Q : ℝ)))) ((NCs : ℝ) * (2 * Real.pi / (16 / (Q : ℝ))) - (NCp : ℝ) * (2 * Real.pi
                  / (16 / (Q : ℝ)))) (1, 0) (0, 1) - minkowskiForm (q - p) (s - q)|
          ≤ 114897 * (Q : ℝ) ^ 2 * k) := by
  obtain ⟨NAp, NCp, NAq, NBq, NBs, NCs, c1, c2, c3, c4, c5, c6, b1, b2, b3, b4⟩ :=
    torus_family_triangle_placed_clocks hk hQ hL e hAp hCp hAq hBq hBs hCs hn hpq hqs
  refine ⟨NAp, NCp, NAq, NBq, NBs, NCs, c1, c2, c3, c4, c5, c6, ?_⟩
  obtain ⟨x, hx⟩ : ∃ x : ℝ, x = ((NAq : ℝ) * (2 * Real.pi / (16 / (Q : ℝ))) - (NAp : ℝ) * (2 *
      Real.pi / (16 / (Q : ℝ)))) := ⟨_, rfl⟩
  obtain ⟨y, hy⟩ : ∃ y : ℝ, y = ((NBs : ℝ) * (2 * Real.pi / (16 / (Q : ℝ))) - (NBq : ℝ) * (2 *
      Real.pi / (16 / (Q : ℝ)))) := ⟨_, rfl⟩
  obtain ⟨z, hz⟩ : ∃ z : ℝ, z = ((NCs : ℝ) * (2 * Real.pi / (16 / (Q : ℝ))) - (NCp : ℝ) * (2 *
      Real.pi / (16 / (Q : ℝ)))) := ⟨_, rfl⟩
  rw [← hx] at b1
  rw [← hy] at b2
  rw [← hz] at b3
  rw [← hx, ← hy, ← hz] at b4 ⊢
  have hQ0 : (0 : ℝ) < Q := by
    have : 0 < Q := lt_of_lt_of_le (by positivity) hQ
    exact_mod_cast this
  have hk1 : (1 : ℝ) ≤ k := by exact_mod_cast hk
  have hT : (0 : ℝ) ≤ 2560 * (Q : ℝ) * k := by positivity
  have hu := properTime_three_fifths hT hn 1 (by norm_num)
  have hv := properTime_three_fifths hT hn (-1) (by norm_num)
  rw [one_smul, ← hpq] at hu
  rw [neg_one_smul, ← hqs] at hv
  obtain ⟨hum, hut⟩ := hu
  obtain ⟨hvm, hvt⟩ := hv
  have hsp : s - p = (q - p) + (s - q) := by abel
  have hwm : s - p ∈ futureCone := by
    rw [hsp]
    exact add_mem_futureCone hum hvm
  have hw1 : (s - p).1 = 2 * (2560 * (Q : ℝ) * k) := by
    rw [hsp, Prod.fst_add, hpq, hqs]
    ring
  have hwt : properTime (s - p) ≤ 2 * (2560 * (Q : ℝ) * k) := hw1 ▸ properTime_le_fst hwm
  have hQQ : (Q : ℝ) ^ 2 ≤ (Q : ℝ) ^ 2 * k := by nlinarith only [hk1, sq_nonneg (Q : ℝ)]
  have hQk : (0 : ℝ) ≤ (Q : ℝ) * k := by positivity
  -- the readings are nonnegative and obey the strict inequality
  have hx0 : 0 ≤ x := by
    have := (abs_le.1 b1).1
    rw [hut] at this
    nlinarith only [this, hk1, hQ0]
  have hy0 : 0 ≤ y := by
    have := (abs_le.1 b2).1
    rw [hvt] at this
    nlinarith only [this, hk1, hQ0]
  have hlt : x + y < z := by nlinarith only [b4, hk1, hQ0]
  obtain ⟨g1, g2, g3⟩ := gramForm_lorentzian hx0 hy0 hlt
  -- the entries
  have ex := abs_sq_sub_sq_le_of_le b1 (properTime_nonneg _) hut.le
  have ey := abs_sq_sub_sq_le_of_le b2 (properTime_nonneg _) hvt.le
  have ez := abs_sq_sub_sq_le_of_le b3 (properTime_nonneg _) hwt
  have eP := abs_readPairing_sub_le ex ey ez
  rw [hsp, readPairing_properTime hum hvm] at eP
  rw [properTime_sq hum, minkowskiSqD_eq_form] at ex
  rw [properTime_sq hvm, minkowskiSqD_eq_form] at ey
  have f1 : gramForm x y z (1, 0) (1, 0) = x ^ 2 := (gramForm_readings x y z).1
  have f2 : gramForm x y z (0, 1) (0, 1) = y ^ 2 := (gramForm_readings x y z).2.1
  have f3 : gramForm x y z (1, 0) (0, 1) = readPairing x y z := by
    unfold gramForm
    ring
  rw [f1, f2, f3]
  refine ⟨g1, g2, g3, ex.trans ?_, ey.trans ?_, eP.trans ?_⟩
  · nlinarith only [hQQ]
  · nlinarith only [hQQ]
  · nlinarith only [hQQ]

end Records

/-! ### The operational separation and the cone theorem -/

section Operational

variable {V : Type*} [AddCommGroup V] [Module ℝ V] {F : Set V} {r : V → V → ℝ}

/-- ★★★ **The cone theorem applied to the operational separation.** For clocks on a generating
cone whose readings are nonnegative, bounded between events, unchanged by translation and
scaling with the events, if the operational separation of displacements is positively
polarizable and has no flat pieces, its square is a symmetric nondegenerate bilinear form of
signature `(1, n)`. The reverse triangle inequality is not a hypothesis: it holds for the
largest reading by construction. -/
theorem opSep_lorentzian (hF0 : (0 : V) ∈ F) (hadd : ∀ {v w : V}, v ∈ F → w ∈ F → v + w ∈ F)
    (hsm : ∀ {c : ℝ} {v : V}, 0 ≤ c → v ∈ F → c • v ∈ F) (hbd : ReadingsBounded F r)
    (hr0 : ∀ a b, b - a ∈ F → 0 ≤ r a b) (ht : ∀ w a b, r (a + w) (b + w) = r a b)
    (hs : ∀ c : ℝ, 0 ≤ c → ∀ a b, r (c • a) (c • b) = c * r a b)
    (hp : PosPolarizable F (dispSep (opSep F r))) (hgen : Generating F)
    (hst : StrictlyHyperbolic F (dispSep (opSep F r))) {t : V} (htF : t ∈ F)
    (ht1 : opSep F r 0 t = 1) (hcore : ∀ v : V, ∃ ε : ℝ, 0 < ε ∧ t + ε • v ∈ F) :
    ∃ B : V →ₗ[ℝ] V →ₗ[ℝ] ℝ,
      (∀ e₁ e₂ : V, e₂ - e₁ ∈ F → opSep F r e₁ e₂ ^ 2 = B (e₂ - e₁) (e₂ - e₁)) ∧
      (∀ x y, B x y = B y x) ∧ B t t = 1 ∧
      (∀ w, w ≠ 0 → B w t = 0 → B w w < 0) ∧ (∀ v, (∀ u, B v u = 0) → v = 0) :=
  eventSeparation_lorentzian (isEventSeparation_opSep hF0 hadd hsm hbd hr0 ht hs) hp hgen hst htF
    ht1 hcore

end Operational

/-! ### Boost symmetry from the equivalence of observer systems -/

/-- The closed future cone of `1+1` in the coordinates `(t, x)`. -/
def planeCone : Set (ℝ × ℝ) := {p | |p.2| ≤ p.1}

/-- **One rule, one fact.** Two observers give the events coordinates `cA`, `cB`, related on
displacements by a map `Λ`. If both compute the separation of two events by the same rule `τ`
from their own coordinates, and the two results agree (the separation is a carried clock's
record, one fact), then `τ` is unchanged by `Λ` on every displacement that occurs. -/
theorem rule_invariant_of_observer_equivalence {Ev : Type*} {cA cB : Ev → ℝ × ℝ}
    {Λ : ℝ × ℝ → ℝ × ℝ} {τ : ℝ × ℝ → ℝ} (hΛ : ∀ e e', cB e' - cB e = Λ (cA e' - cA e))
    (hfact : ∀ e e', τ (cB e' - cB e) = τ (cA e' - cA e)) {w : ℝ × ℝ}
    (hw : ∃ e e', cA e' - cA e = w) : τ (Λ w) = τ w := by
  obtain ⟨e, e', rfl⟩ := hw
  rw [← hΛ]
  exact hfact e e'

/-- ★★★ **A rule unchanged by the boosts that scales linearly is the interval.** On the cone
`|x| ≤ t` of `1+1`, a separation with `τ (s p) = s τ p` for `s > 0` and
`τ (lorentzBoost 1 (−β) p) = τ p` for every `|β| < 1` is `τ (1, 0) · √(t² − x²)`. -/
theorem boostInvariant_eq_interval {τ : ℝ × ℝ → ℝ}
    (hhom : ∀ s : ℝ, 0 < s → ∀ p ∈ planeCone, τ (s • p) = s * τ p)
    (hboost : ∀ β : ℝ, |β| < 1 → ∀ p ∈ planeCone, τ (lorentzBoost 1 (-β) p) = τ p)
    {p : ℝ × ℝ} (hp : p ∈ planeCone) : τ p = τ (1, 0) * √(p.1 ^ 2 - p.2 ^ 2) := by
  have hmem : ∀ q ∈ nullQuadrant, (((q.1 + q.2) / 2, (q.1 - q.2) / 2) : ℝ × ℝ) ∈ planeCone :=
    fun q hq => by
      show |(q.1 - q.2) / 2| ≤ (q.1 + q.2) / 2
      rw [abs_le]
      constructor <;> linarith only [hq.1, hq.2]
  have key := boostInvariant_eq_sqrt (τ := fun q => τ ((q.1 + q.2) / 2, (q.1 - q.2) / 2))
    (fun s hs q hq => by
      have e : (((s • q).1 + (s • q).2) / 2, ((s • q).1 - (s • q).2) / 2)
          = s • (((q.1 + q.2) / 2, (q.1 - q.2) / 2) : ℝ × ℝ) := by
        refine Prod.ext ?_ ?_ <;> simp only [Prod.smul_fst, Prod.smul_snd, smul_eq_mul] <;> ring
      show τ (((s • q).1 + (s • q).2) / 2, ((s • q).1 - (s • q).2) / 2) = _
      rw [e]
      exact hhom s hs _ (hmem q hq))
    (fun l hl q hq => by
      have hl2 : (0 : ℝ) < l ^ 2 + 1 := by positivity
      have hβ : |(l ^ 2 - 1) / (l ^ 2 + 1)| < 1 := by
        rw [abs_lt]
        constructor
        · rw [lt_div_iff₀ hl2]
          nlinarith only [sq_pos_of_pos hl]
        · rw [div_lt_one hl2]
          linarith only
      have hsq : Real.sqrt (1 - (-((l ^ 2 - 1) / (l ^ 2 + 1))) ^ 2 / 1 ^ 2)
          = 2 * l / (l ^ 2 + 1) := by
        have e : 1 - (-((l ^ 2 - 1) / (l ^ 2 + 1))) ^ 2 / 1 ^ 2 = (2 * l / (l ^ 2 + 1)) ^ 2 := by
          field_simp
          ring
        rw [e]
        exact Real.sqrt_sq (by positivity)
      have e : lorentzBoost 1 (-((l ^ 2 - 1) / (l ^ 2 + 1))) ((q.1 + q.2) / 2, (q.1 - q.2) / 2)
          = ((l * q.1 + q.2 / l) / 2, (l * q.1 - q.2 / l) / 2) := by
        unfold lorentzBoost
        rw [hsq]
        refine Prod.ext ?_ ?_
        · show ((q.1 + q.2) / 2 - -((l ^ 2 - 1) / (l ^ 2 + 1)) * ((q.1 - q.2) / 2) / 1 ^ 2)
              / (2 * l / (l ^ 2 + 1)) = (l * q.1 + q.2 / l) / 2
          field_simp
          ring
        · show ((q.1 - q.2) / 2 - -((l ^ 2 - 1) / (l ^ 2 + 1)) * ((q.1 + q.2) / 2))
              / (2 * l / (l ^ 2 + 1)) = (l * q.1 - q.2 / l) / 2
          field_simp
          ring
      show τ ((l * q.1 + q.2 / l) / 2, (l * q.1 - q.2 / l) / 2) = _
      rw [← e]
      exact hboost _ hβ _ (hmem q hq))
    (p := (p.1 + p.2, p.1 - p.2))
    (by
      have := abs_le.1 (show |p.2| ≤ p.1 from hp)
      exact ⟨by linarith only [this.1], by linarith only [this.2]⟩)
  have e1 : (((p.1 + p.2 + (p.1 - p.2)) / 2, (p.1 + p.2 - (p.1 - p.2)) / 2) : ℝ × ℝ) = p :=
    Prod.ext (by show (p.1 + p.2 + (p.1 - p.2)) / 2 = p.1; ring)
      (by show (p.1 + p.2 - (p.1 - p.2)) / 2 = p.2; ring)
  have e2 : ((((1 : ℝ) + 1) / 2, ((1 : ℝ) - 1) / 2) : ℝ × ℝ) = (1, 0) := by norm_num
  have e3 : (p.1 + p.2) * (p.1 - p.2) = p.1 ^ 2 - p.2 ^ 2 := by ring
  simp only [] at key
  rw [e1, e2, e3] at key
  exact key

end CSD.RecordLayer

end
