/-
Copyright (c) 2026 Zayn Blore. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zayn Blore
-/
module

public import CsdLean4.RecordLayer.TriangleBackReaction
public import CsdLean4.RecordLayer.TorusFamilyMeetingHistory
public import CsdLean4.RecordLayer.ClockReadingTrianglePlacedClocks
public import CsdLean4.RecordLayer.UnifiedRadarGeometry
public import CsdLean4.RecordLayer.TriangleRecordHistory
public import CsdLean4.RecordLayer.UnifiedTorusRestMeeting
public import CsdLean4.RecordLayer.UnifiedRadarPreparation

/-!
# The triangle of three clocks on an open set of pointer starts

**Category:** 7-SigmaLayer (the record layer; the geometry half of records→spacetime).
BACKLOG #447 (RS2; work package 4; node N1 and item F7 of
`specs/operational-spacetime-architecture.md`), towards #298 and #446. No new assumption beyond
UA-18.

`torus_family_triangle_placed_clocks` holds from one start of the six pointers, on the fibre
where the six profiles vanish, where the pointers do not act on the clocks. Here the six
pointers start anywhere in an open set of their angles. Off that fibre the pointers act back on
the three clocks: the carriers move by the free flow of the uncoupled matrix plus the six gates
with the six conserved profile values (`hexaRun_fibre`). The six counts survive, and so does the
differential ageing.

* `fibreH6_isHermitian`;
* ★★★ `family_pointer_robust_reading` — one pointer of the family off the fibre: from its
  history on the fibre (`torus_family_meeting_history`), a drift rate `lam` with
  `lam · (T + T/(W k)) ≤ 1/50` and a start within `1/1000` of `1/12`, a count whose reading is
  within `(c_B + 1) Q` of `ρ T`;
* `placedTriple`, `placedClocksRunFrom` — the three placed clocks as one ray, and the run
  from any ray and any six pointer angles;
* ★★★ `torus_family_triangle_robust` — **from the three clocks' ray turned by any unitary
  within `1/(5 · 10⁶ k)` of the identity and every six pointer angles within
  `1/(2 · 10¹¹ k²)` of `(1/12, 0)`, the six pointers of the one flow have tick counts; the three
  readings are within `12 Q`, `13 Q`, `16 Q` of the proper times of the three sides, and the
  resting clock's reading exceeds the sum of the other two by at least `1024 Q k − 41 Q`**;
* `nearStartSix`, ★ `isOpen_nearStartSix`, ★ `volume_nearStartSix_pos` — the set of those six
  angles is open and of non-zero volume;
* `placedStartSet`, ★★ `hexaMuL_placedStartSet_pos` — **the set of those starts has non-zero
  measure in the arena**, for `μ_FS ⊗ vol⁶`.

## Exact scope

* **The region shrinks along the family.** Its radius in the pointers' angles is
  `1/(2 · 10¹¹ k²)`: it does not depend
  on `Q`, and it falls as `k⁻²`. So this is a result at each member of the family and **not a
  uniform one**: the volume of the admissible pointer starts tends to zero as `k → ∞`. The
  radius in the moving angle could be `1/1000` at every `k` (the step lemma asks no more);
  the statement uses one radius for both angles, as `NearStart` does.
* **Why it shrinks.** The drift of a displacement is bounded in the operator norm by
  `ρ (24 γ² T + 14 γ) t` (`fibre6_rate_le`): `ρ` the width of the preparation in the conserved
  angles, `γ = 16/(10 Q)` the strength, `T` the duration, and `24 = 4 · 6` for six pointers.
  Over the run that is about `2.4 · 10⁹ k² ρ`, against a slack of `1/50` in the count's
  conditions. A bound that used the perturbed clock's rate, not the worst case, is not in the
  corpus.
* **The errors.** Each reading is `Q` wider than on the fibre, whatever the start in the
  region; the carriers' localisation enters through the history's `41/1000`, the lattice
  through `k`.
* **The rays too vary, in the operator norm.** The start's ray is the product ray of the three
  placed clocks turned by a unitary within `1/(5 · 10⁶ k)` of the identity; it need not be a
  product. Those rays with those pointer angles are a set of non-zero measure of the arena.
  The ray's radius falls as `1/k`: the drift from a turned ray is `4 γ ‖V − 1‖ t`, with no
  factor `T` in the rate.
* **One speed along one axis and its reverse**; each count read at its own flow time (UA-7);
  the events are the supplied ones.

References: `specs/BACKLOG.md` #447, #446, #298; `specs/operational-spacetime-architecture.md`
(N1, F7); `RecordLayer/TriangleFibreDrift.lean` (`hexaRun_fibre`);
`RecordLayer/TriangleBackReaction.lean` (`fibre_pointer_robust_count`, `fibre6_rate_le`,
`reading_of_count`, `gate_triangle_bounds_wide`); `RecordLayer/TorusFamilyMeetingHistory.lean`
(`torus_family_meeting_history`); `RecordLayer/ClockReadingTrianglePlacedClocks.lean`
(`torus_family_triangle_placed_clocks`, `placedRay`, `clocksNearGate`);
`RecordLayer/UnifiedTriFibre.lean` (`NearStart`, `scaledTrainF_near`);
`RecordLayer/UnifiedRadarGeometry.lean` (`isOpen_nearStart`); `specs/future-work.md`.
-/

@[expose] public section

noncomputable section

open CSD.CV CSD.LF4 Projectivization Matrix.UnitaryGroup MeasureTheory NormedSpace Set
open scoped Manifold ContDiff Matrix Matrix.Norms.L2Operator LinearAlgebra.Projectivization
open scoped Topology Kronecker RealInnerProductSpace

namespace CSD.RecordLayer

section Step

variable {ν : Type*} [Fintype ν] [DecidableEq ν] {H H' : Matrix ν ν ℂ}

omit [Fintype ν] [DecidableEq ν] in
/-- The matrix of a fibre of the six-pointer arena is Hermitian. -/
theorem fibreH6_isHermitian {G₁ G₂ G₃ G₄ G₅ G₆ : Matrix ν ν ℂ} (hH : H.IsHermitian)
    (hG₁ : G₁.IsHermitian) (hG₂ : G₂.IsHermitian) (hG₃ : G₃.IsHermitian)
    (hG₄ : G₄.IsHermitian) (hG₅ : G₅.IsHermitian) (hG₆ : G₆.IsHermitian) (a b c d u v : ℝ) :
    (fibreH6 H G₁ G₂ G₃ G₄ G₅ G₆ a b c d u v).IsHermitian :=
  fibreH_isHermitian (hH.add (isHermitian_real_smul hG₆ v)) hG₁ hG₂ hG₃ hG₄ hG₅ a b c d u

variable [Nonempty ν]

/-- ★★★ **One pointer of the family off the fibre where the profiles vanish.** A pointer whose
angle is `pshift (freeShift G z′ (V P) t)` along the free orbit of `H′` from the ray `P` turned
by `V`, started at `1/12 + η`. If along the free orbit of `H` from `P`, with the strength
`16/(10 Q)`, its displacement has the history of `torus_family_meeting_history` for a meeting
at `T = τ Q k` (rate `R`, amplitude `A`), the drift rate (the fibre's term and the ray's term
`4 (16/(10 Q)) ‖G‖ ‖V − 1‖`) is at most `lam` with `lam (T + T/(W k)) ≤ 1/50`, and
`|η| ≤ 1/1000`: then at every reading time within `T/(W k)` of `T` the pointer has a count whose
product with the rest tick is within `(c_B + 1) Q` of `ρ T`, `c_B` a bound for the family's
`famMovB τ D W + (ρ − 4/5) τ/D`. -/
theorem family_pointer_robust_reading (hH : H.IsHermitian) (hH' : H'.IsHermitian)
    (G : Matrix ν ν ℂ) (P : GenArena ν) (V : Matrix.unitaryGroup ν ℂ) {X : Type*}
    {π : X → KTorus} {γ : ℝ → X} {θ : KTorus} {Q k τ D W z' η ρ R A lam cB : ℝ}
    (hQ : 0 < Q) (hk : 1 ≤ k) (hτ : 0 < τ) (hD : 1 ≤ D)
    (hDW : D ≤ W)
    (hπ : ∀ t, π (γ t) = pshift (freeShift hH' G z' (arenaKick V P) t) θ)
    (hθ1 : θ.1 = ((1 / 12 + η : ℝ) : AddCircle (1 : ℝ))) (hG : ‖G‖ ≤ 1)
    (hR : 0 < R) (hr1 : ρ * (16 / Q) ≤ R) (hr2 : R ≤ (ρ + 1 / (10 ^ 6 * k)) * (16 / Q))
    (hρ : 4 / 5 ≤ ρ) (hAl : 19 / 100 ≤ A) (hAu : A ≤ 1 / 4)
    (hS : ∀ t, 0 ≤ t → t ≤ τ * Q * k - τ * Q * k / (D * k) →
      |freeShift hH G (-(16 / (10 * Q))) P t - A * (1 - Real.cos (R * t))| ≤ 41 / 1000)
    (hC : ∀ s t, τ * Q * k - τ * Q * k / (W * k) ≤ s → s ≤ t →
      t ≤ τ * Q * k + τ * Q * k / (W * k) →
      |freeShift hH G (-(16 / (10 * Q))) P t - freeShift hH G (-(16 / (10 * Q))) P s|
        ≤ 1 / 1000)
    (hlam : 4 * |z'| * ‖G‖ * (τ * Q * k + τ * Q * k / (W * k)) * ‖H' - H‖
      + 2 * |z' - -(16 / (10 * Q))| * ‖G‖ + 4 * (16 / (10 * Q)) * ‖G‖ * ‖V.val - 1‖ ≤ lam)
    (hη : |η| ≤ 1 / 1000) (hlamT : lam * (τ * Q * k + τ * Q * k / (W * k)) ≤ 1 / 50)
    (hB : famMovB τ D W + (ρ - 4 / 5) * (τ / D) ≤ cB) {t : ℝ}
    (ht : |t - τ * Q * k| ≤ τ * Q * k / (W * k)) :
    ∃ N : ℕ, IsTickCount {x : X | π x ∈ readyArc 2} {x : X | π x ∈ displayArc} γ t N
      ∧ |(N : ℝ) * (2 * Real.pi / (16 / Q)) - ρ * (τ * Q * k)| ≤ (cB + 1) * Q := by
  have hk0 : 0 < k := by linarith
  have hD0 : 0 < D := by linarith
  have hW0 : 0 < W := by linarith
  have hπ0 := Real.pi_pos
  have hπ4 := Real.pi_lt_d2
  set T : ℝ := τ * Q * k with hT
  have hT0 : 0 < T := by positivity
  have hWk : 0 ≤ T / (W * k) := by positivity
  have hDk : 0 ≤ T / (D * k) := by positivity
  have hTD0 : T / (W * k) ≤ T / (D * k) :=
    div_le_div_of_nonneg_left hT0.le (by positivity) (by nlinarith)
  have hTDT : T / (D * k) ≤ T := div_le_self hT0.le (by nlinarith)
  have htc0 : 0 < T + T / (W * k) := by linarith
  have hlam0 : 0 ≤ lam := le_trans (by positivity) hlam
  have hlamc : lam * (T + T / (W * k) - (T - T / (W * k))) ≤ 1 / 50 := by
    have : lam * (T + T / (W * k) - (T - T / (W * k))) ≤ lam * (T + T / (W * k)) :=
      mul_le_mul_of_nonneg_left (by linarith) hlam0
    linarith
  have hlamab : lam * (T - T / (W * k) - (T - T / (D * k))) ≤ 1 / 50 := by
    have : lam * (T - T / (W * k) - (T - T / (D * k))) ≤ lam * (T + T / (W * k)) :=
      mul_le_mul_of_nonneg_left (by linarith) hlam0
    linarith
  have wt := abs_le.1 ht
  obtain ⟨N, hN, hb⟩ := fibre_pointer_robust_count hH hH' G P V (π := π) (γ := γ) (θ := θ)
    (g := 16 / (10 * Q)) (z' := z') (η := η) (R := R) (A := A) (δ := 41 / 1000)
    (c₀ := 1 / 1000) (lam := lam) (ta := T - T / (D * k)) (tb := T - T / (W * k))
    (tc := T + T / (W * k)) hπ hθ1 hR (by linarith) (by norm_num) (by positivity) hG
    (by linarith) (by linarith) (by linarith) hS hC hlam
    (by have := abs_nonneg η; linarith) (by have := abs_nonneg η; linarith)
    (by have := abs_nonneg η; linarith) (by linarith) t (by linarith [wt.1])
    (by linarith [wt.2])
  refine ⟨N, hN, ?_⟩
  have hb' : |(N : ℝ) * (2 * Real.pi) - R * (T - T / (D * k))|
      ≤ 2 * Real.pi * (6 * (16 / (10 * Q)) * (T - T / (W * k) - (T - T / (D * k))) + 7 / 2)
        + 2 * Real.pi * (3 * (lam * (T - T / (W * k) - (T - T / (D * k))))) := by
    refine hb.trans (le_of_eq ?_)
    ring
  have h1 := reading_of_count hQ hk hτ hD hDW hρ hr1 hr2 hb'
  have hx : 2 * Real.pi * (3 * (lam * (T - T / (W * k) - (T - T / (D * k))))) / (16 / Q)
      ≤ Q := by
    rw [div_le_iff₀ (by positivity)]
    have e : Q * (16 / Q) = 16 := by field_simp
    rw [e]
    have h3 : 0 ≤ lam * (T - T / (W * k) - (T - T / (D * k))) :=
      mul_nonneg hlam0 (by linarith)
    nlinarith
  have hBQ : Q * (famMovB τ D W + (ρ - 4 / 5) * (τ / D)) ≤ Q * cB :=
    mul_le_mul_of_nonneg_left hB hQ.le
  linarith

end Step

section Run

variable {L : ℕ} [NeZero L]

/-- **The three placed clocks as one ray**: the out clock at `Q k · (−2400, 0, 0)`, the returning
clock at `Q k · (14688, 0, 0)`, the resting clock at the origin. -/
def placedTriple {Q k : ℕ} (hk : 1 ≤ k) (hQ : 10 ^ 40 * k ^ 8 ≤ Q) (hL : L = 65536 * Q * k) :
    GenArena (ThreeIdx L) :=
  prodRay
    (prodRay
      (placedRay L Q k ![-2400, 0, 0]
        (Projectivization.mk ℂ _ (famLoDevice_ne_zero hk hQ hL (fastLo Q 0))))
      (placedRay L Q k ![14688, 0, 0]
        (Projectivization.mk ℂ _ (famLoDevice_ne_zero hk hQ hL (backLo Q)))))
    (Projectivization.mk ℂ _ (famLoDevice_ne_zero hk hQ hL 0))

set_option synthInstance.maxSize 4096 in
/-- **The run of the three clocks' carrier from any ray and any six pointer angles.** -/
def placedClocksRunFrom (L : ℕ) [NeZero L] (Q k : ℕ) {n : ℕ} (e : ThreeIdx L ≃ Fin (n + 1))
    (p : GenArena (ThreeIdx L)) (θ ψ χ ξ ζ η : KTorus) (s : ℝ) : HexaSigma n :=
  sixCoupledFlow
    (Matrix.reindex e e (compositeH (compositeH
      (deviceHamD (L := L) (fun i : Fin 3 => pauli 0 ⊗ₖ pauli i)
        (pauli 2 ⊗ₖ (1 : Matrix (Fin 2) (Fin 2) ℂ)) 2 (famMovMu k) (famMovMu k + 16 / (Q : ℝ)))
      (deviceHamD (L := L) (fun i : Fin 3 => pauli 0 ⊗ₖ pauli i)
        (pauli 2 ⊗ₖ (1 : Matrix (Fin 2) (Fin 2) ℂ)) 2 (famMovMu k) (famMovMu k + 16 / (Q : ℝ))))
      (deviceHamD (L := L) (fun i : Fin 3 => pauli 0 ⊗ₖ pauli i)
        (pauli 2 ⊗ₖ (1 : Matrix (Fin 2) (Fin 2) ℂ)) 2 (famMovMu k) (famMovMu k + 16 / (Q : ℝ)))))
    (Matrix.reindex e e
      (pairObs (pairEquiv31 (ChartIdx L) (ChartIdx L) (ChartIdx L))
        (clocksNearGate L k)))
    (Matrix.reindex e e
      (pairObs (pairEquiv13 (ChartIdx L) (ChartIdx L) (ChartIdx L))
        (clocksNearGate L k)))
    (Matrix.reindex e e
      (pairObs (pairEquiv21 (ChartIdx L) (ChartIdx L) (ChartIdx L))
        (clocksNearGate L k)))
    (Matrix.reindex e e
      (pairObs (pairEquiv12 (ChartIdx L) (ChartIdx L) (ChartIdx L))
        (clocksNearGate L k)))
    (Matrix.reindex e e
      (pairObs (pairEquiv32 (ChartIdx L) (ChartIdx L) (ChartIdx L))
        (clocksNearGate L k)))
    (Matrix.reindex e e
      (pairObs (pairEquiv23 (ChartIdx L) (ChartIdx L) (ChartIdx L))
        (clocksNearGate L k)))
    (scaledTrainF_periodic (16 / (10 * (Q : ℝ))))
    (scaledTrainF_periodic (16 / (10 * (Q : ℝ))))
    (scaledTrainF_periodic (16 / (10 * (Q : ℝ))))
    (scaledTrainF_periodic (16 / (10 * (Q : ℝ))))
    (scaledTrainF_periodic (16 / (10 * (Q : ℝ))))
    (scaledTrainF_periodic (16 / (10 * (Q : ℝ))))
    (contDiff_scaledTrainF (16 / (10 * (Q : ℝ))))
    (contDiff_scaledTrainF (16 / (10 * (Q : ℝ))))
    (contDiff_scaledTrainF (16 / (10 * (Q : ℝ))))
    (contDiff_scaledTrainF (16 / (10 * (Q : ℝ))))
    (contDiff_scaledTrainF (16 / (10 * (Q : ℝ))))
    (contDiff_scaledTrainF (16 / (10 * (Q : ℝ)))) s
    ((((((idxArenaEquiv e
        p,
              θ),
            ψ),
          χ),
        ξ),
      ζ),
     η)

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

set_option maxHeartbeats 6400000 in
set_option synthInstance.maxSize 4096 in
/-- ★★★ **The triangle of three clocks on an open set of pointer starts.** The family `k ≥ 1`,
`L = 65536 Q k`, `Q ≥ 10⁴⁰ k⁸`, `T = 2560 Q k`, `n` a unit vector, events with
`q − p = (T, T • (3/5) n)` and `s − q = (T, −T • (3/5) n)`. From the three placed clocks' ray
turned by any unitary within `1/(5 · 10⁶ k)` of the identity and every six pointer angles within
`1/(2 · 10¹¹ k²)` of `(1/12, 0)`, in the one flow of the three clocks' carrier with its six
gated pointers, the six pointers have tick counts at the reading times; with the rest tick
`2π/(16/Q)` the out clock's reading, the returning clock's and the resting clock's are within
`12 Q`, `13 Q` and `16 Q` of the proper times of `q − p`, `s − q` and `s − p`, and the third
exceeds the sum of the first two by at least `1024 Q k − 41 Q`. -/
theorem torus_family_triangle_robust {Q k : ℕ} (hk : 1 ≤ k) (hQ : 10 ^ 40 * k ^ 8 ≤ Q)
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
    (hqs : s - q = (2560 * (Q : ℝ) * k, (2560 * (Q : ℝ) * k) • (-((3 / 5 : ℝ) • n)))) 
    {θ ψ χ ξ ζ η : KTorus}
    (hθ : NearStart (1 / (2 * 10 ^ 11 * (k : ℝ) ^ 2)) θ)
    (hψ : NearStart (1 / (2 * 10 ^ 11 * (k : ℝ) ^ 2)) ψ)
    (hχ : NearStart (1 / (2 * 10 ^ 11 * (k : ℝ) ^ 2)) χ)
    (hξ : NearStart (1 / (2 * 10 ^ 11 * (k : ℝ) ^ 2)) ξ)
    (hζ : NearStart (1 / (2 * 10 ^ 11 * (k : ℝ) ^ 2)) ζ)
    (hη : NearStart (1 / (2 * 10 ^ 11 * (k : ℝ) ^ 2)) η)
    (V : Matrix.unitaryGroup (ThreeIdx L) ℂ) (hV : ‖V.val - 1‖ ≤ 1 / (5 * 10 ^ 6 * (k : ℝ))) :
    ∃ NAp NCp NAq NBq NBs NCs : ℕ,
      IsTickCount {x : HexaSigma m | x.1.1.1.1.1.2 ∈ readyArc 2}
          {x : HexaSigma m | x.1.1.1.1.1.2 ∈ displayArc}
              (placedClocksRunFrom L Q k e (arenaKick V (placedTriple hk hQ hL)) θ ψ χ ξ ζ η)
                tAp NAp
      ∧ IsTickCount {x : HexaSigma m | x.1.1.1.1.2 ∈ readyArc 2}
          {x : HexaSigma m | x.1.1.1.1.2 ∈ displayArc}
              (placedClocksRunFrom L Q k e (arenaKick V (placedTriple hk hQ hL)) θ ψ χ ξ ζ η)
                tCp NCp
      ∧ IsTickCount {x : HexaSigma m | x.1.1.1.2 ∈ readyArc 2}
          {x : HexaSigma m | x.1.1.1.2 ∈ displayArc}
              (placedClocksRunFrom L Q k e (arenaKick V (placedTriple hk hQ hL)) θ ψ χ ξ ζ η)
                tAq NAq
      ∧ IsTickCount {x : HexaSigma m | x.1.1.2 ∈ readyArc 2}
          {x : HexaSigma m | x.1.1.2 ∈ displayArc}
              (placedClocksRunFrom L Q k e (arenaKick V (placedTriple hk hQ hL)) θ ψ χ ξ ζ η)
                tBq NBq
      ∧ IsTickCount {x : HexaSigma m | x.1.2 ∈ readyArc 2}
          {x : HexaSigma m | x.1.2 ∈ displayArc}
            (placedClocksRunFrom L Q k e (arenaKick V (placedTriple hk hQ hL)) θ ψ χ ξ ζ η)
            tBs NBs
      ∧ IsTickCount {x : HexaSigma m | x.2 ∈ readyArc 2}
          {x : HexaSigma m | x.2 ∈ displayArc}
            (placedClocksRunFrom L Q k e (arenaKick V (placedTriple hk hQ hL)) θ ψ χ ξ ζ η)
            tCs NCs
      ∧ (|((NAq : ℝ) * (2 * Real.pi / (16 / (Q : ℝ))) - (NAp : ℝ) * (2 * Real.pi / (16 / (Q : ℝ))))
            - properTime (q - p)| ≤ (12 : ℝ) * Q)
      ∧ (|((NBs : ℝ) * (2 * Real.pi / (16 / (Q : ℝ))) - (NBq : ℝ) * (2 * Real.pi / (16 / (Q : ℝ))))
            - properTime (s - q)| ≤ (13 : ℝ) * Q)
      ∧ (|((NCs : ℝ) * (2 * Real.pi / (16 / (Q : ℝ))) - (NCp : ℝ) * (2 * Real.pi / (16 / (Q : ℝ))))
            - properTime (s - p)| ≤ (16 : ℝ) * Q)
      ∧ (1024 * (Q : ℝ) * k - 41 * Q
          ≤ ((NCs : ℝ) * (2 * Real.pi / (16 / (Q : ℝ)))
              - (NCp : ℝ) * (2 * Real.pi / (16 / (Q : ℝ))))
            - ((NAq : ℝ) * (2 * Real.pi / (16 / (Q : ℝ)))
              - (NAp : ℝ) * (2 * Real.pi / (16 / (Q : ℝ))))
            - ((NBs : ℝ) * (2 * Real.pi / (16 / (Q : ℝ)))
              - (NBq : ℝ) * (2 * Real.pi / (16 / (Q : ℝ))))) := by
  obtain ⟨η₁, x₁, hη₁, hx₁, hθ1, hθ2⟩ := hθ
  obtain ⟨η₂, x₂, hη₂, hx₂, hψ1, hψ2⟩ := hψ
  obtain ⟨η₃, x₃, hη₃, hx₃, hχ1, hχ2⟩ := hχ
  obtain ⟨η₄, x₄, hη₄, hx₄, hξ1, hξ2⟩ := hξ
  obtain ⟨η₅, x₅, hη₅, hx₅, hζ1, hζ2⟩ := hζ
  obtain ⟨η₆, x₆, hη₆, hx₆, hη1, hη2⟩ := hη
  have hk1 : (1 : ℝ) ≤ k := by exact_mod_cast hk
  have hk0 : (0 : ℝ) < k := by linarith
  have hQr : (10 : ℝ) ^ 40 * (k : ℝ) ^ 8 ≤ Q := by exact_mod_cast hQ
  have hQ0 : (0 : ℝ) < Q := lt_of_lt_of_le (by positivity) hQr
  have hQ1 : 1 ≤ Q := by
    have : 1 ≤ 10 ^ 40 * k ^ 8 := Nat.one_le_iff_ne_zero.2 (by positivity)
    omega
  set g : ℝ := 16 / (10 * (Q : ℝ)) with hg
  have hg0 : 0 < g := by rw [hg]; positivity
  obtain ⟨ρ, hρ⟩ : ∃ ρ : ℝ, ρ = 1 / (2 * 10 ^ 11 * (k : ℝ) ^ 2) := ⟨_, rfl⟩
  have hρ0 : 0 < ρ := by rw [hρ]; positivity
  have hk2 : (1 : ℝ) ≤ (k : ℝ) ^ 2 := one_le_pow₀ hk1
  have hρ1000 : ρ ≤ 1 / 1000 := by
    rw [hρ, div_le_div_iff₀ (by positivity) (by norm_num)]
    nlinarith
  rw [← hρ] at hη₁ hx₁ hη₂ hx₂ hη₃ hx₃ hη₄ hx₄ hη₅ hx₅ hη₆ hx₆
  have hgabs : |g| ≤ g := (abs_of_pos hg0).le
  have aθ := scaledTrainF_near (g := g) hθ2 hgabs hx₁.le
  have aψ := scaledTrainF_near (g := g) hψ2 hgabs hx₂.le
  have aχ := scaledTrainF_near (g := g) hχ2 hgabs hx₃.le
  have aξ := scaledTrainF_near (g := g) hξ2 hgabs hx₄.le
  have aζ := scaledTrainF_near (g := g) hζ2 hgabs hx₅.le
  have aη := scaledTrainF_near (g := g) hη2 hgabs hx₆.le
  -- the carriers and the gates
  have hDev := deviceHamD_isHermitian (L := L) cliffordThree 2 (famMovMu k)
    (famMovMu k + 16 / (Q : ℝ))
  have hPmm := compositeH_isHermitian hDev hDev
  have h3 := compositeH_three_isHermitian hDev hDev hDev
  have hGn := clocksNearGate_isHermitian (L := L) k
  have hnorm : ∀ σ : (ChartIdx L × ChartIdx L) × ChartIdx L ≃ ThreeIdx L,
      ‖pairObs (μ := ChartIdx L) σ (clocksNearGate L k)‖ ≤ 1 := fun σ =>
    norm_pairObs_idem_invol_le_one σ (coincProj_isHermitian _ _ _) (coincProj_mul_self _ _ _)
      (kronecker_isHermitian Matrix.isHermitian_one (levelSwap_isHermitian _))
      (by rw [← Matrix.mul_kronecker_mul, one_mul, levelSwap_mul_self,
        Matrix.one_kronecker_one])
  have hN31 := hnorm (pairEquiv31 (ChartIdx L) (ChartIdx L) (ChartIdx L))
  have hN13 := hnorm (pairEquiv13 (ChartIdx L) (ChartIdx L) (ChartIdx L))
  have hN21 := hnorm (pairEquiv21 (ChartIdx L) (ChartIdx L) (ChartIdx L))
  have hN12 := hnorm (pairEquiv12 (ChartIdx L) (ChartIdx L) (ChartIdx L))
  have hN32 := hnorm (pairEquiv32 (ChartIdx L) (ChartIdx L) (ChartIdx L))
  have hN23 := hnorm (pairEquiv23 (ChartIdx L) (ChartIdx L) (ChartIdx L))
  have hG31 := pairObs_isHermitian (μ := ChartIdx L)
    (pairEquiv31 (ChartIdx L) (ChartIdx L) (ChartIdx L)) hGn
  have hG13 := pairObs_isHermitian (μ := ChartIdx L)
    (pairEquiv13 (ChartIdx L) (ChartIdx L) (ChartIdx L)) hGn
  have hG21 := pairObs_isHermitian (μ := ChartIdx L)
    (pairEquiv21 (ChartIdx L) (ChartIdx L) (ChartIdx L)) hGn
  have hG12 := pairObs_isHermitian (μ := ChartIdx L)
    (pairEquiv12 (ChartIdx L) (ChartIdx L) (ChartIdx L)) hGn
  have hG32 := pairObs_isHermitian (μ := ChartIdx L)
    (pairEquiv32 (ChartIdx L) (ChartIdx L) (ChartIdx L)) hGn
  have hG23 := pairObs_isHermitian (μ := ChartIdx L)
    (pairEquiv23 (ChartIdx L) (ChartIdx L) (ChartIdx L)) hGn
  set P : GenArena (ThreeIdx L) := placedTriple hk hQ hL with hP
  have hF := fibreH6_isHermitian h3 hG31 hG13 hG21 hG12 hG32 hG23
    ((scaledTrainF_periodic g).lift θ.2) ((scaledTrainF_periodic g).lift ψ.2)
    ((scaledTrainF_periodic g).lift χ.2) ((scaledTrainF_periodic g).lift ξ.2)
    ((scaledTrainF_periodic g).lift ζ.2) ((scaledTrainF_periodic g).lift η.2)
  have hrun := fun t => hexaRun_fibre e h3 hG31 hG13 hG21 hG12 hG32 hG23
    (scaledTrainF_periodic g) (scaledTrainF_periodic g) (scaledTrainF_periodic g)
    (scaledTrainF_periodic g) (scaledTrainF_periodic g) (scaledTrainF_periodic g)
    (contDiff_scaledTrainF g) (contDiff_scaledTrainF g) (contDiff_scaledTrainF g)
    (contDiff_scaledTrainF g) (contDiff_scaledTrainF g) (contDiff_scaledTrainF g)
    (arenaKick V P) θ ψ χ ξ ζ η hF t
  -- the placed starts
  have hpl : ∀ (c₁ c₂ cv : Fin 3 → ℤ) (_ : cv = c₂ - c₁) (p₁ p₂ : GenArena (ChartIdx L))
      (s : ℝ),
      freeShift hPmm (clocksNearGate L k) (-g)
          (prodRay (placedRay L Q k c₁ p₁) (placedRay L Q k c₂ p₂)) s
        = freeShift hPmm (clocksGate L Q k cv) (-g) (prodRay p₁ p₂) s :=
    fun c₁ c₂ cv hcv p₁ p₂ s => hcv ▸ freeShift_clocksNearGate_placed hDev c₁ c₂ _ p₁ p₂ s
  have hplR : ∀ (c₁ cv : Fin 3 → ℤ) (_ : cv = 0 - c₁) (p₁ p₂ : GenArena (ChartIdx L)) (s : ℝ),
      freeShift hPmm (clocksNearGate L k) (-g) (prodRay (placedRay L Q k c₁ p₁) p₂) s
        = freeShift hPmm (clocksGate L Q k cv) (-g) (prodRay p₁ p₂) s :=
    fun c₁ cv hcv p₁ p₂ s => by
      have h := hpl c₁ 0 cv hcv p₁ p₂ s
      rwa [placedRay_zero] at h
  have hplL : ∀ (c₂ cv : Fin 3 → ℤ) (_ : cv = c₂ - 0) (p₁ p₂ : GenArena (ChartIdx L)) (s : ℝ),
      freeShift hPmm (clocksNearGate L k) (-g) (prodRay p₁ (placedRay L Q k c₂ p₂)) s
        = freeShift hPmm (clocksGate L Q k cv) (-g) (prodRay p₁ p₂) s :=
    fun c₂ cv hcv p₁ p₂ s => by
      have h := hpl 0 c₂ cv hcv p₁ p₂ s
      rwa [placedRay_zero] at h
  -- the drift rate
  obtain ⟨T, hT⟩ : ∃ T : ℝ, T = 6200 * (Q : ℝ) * k := ⟨_, rfl⟩
  obtain ⟨lam, hlam⟩ : ∃ lam : ℝ, lam = ρ * (24 * g ^ 2 * T + 14 * g) := ⟨_, rfl⟩
  have hT0 : 0 < T := by rw [hT]; positivity
  have hlam0 : 0 ≤ lam := by rw [hlam]; positivity
  have hgT : g * T = 9920 * k := by
    rw [hg, hT]
    field_simp
    ring
  have hlamT0 : lam * T ≤ 12 / 1000 := by
    have e : lam * T = ρ * (24 * (g * T) ^ 2 + 14 * (g * T)) := by rw [hlam]; ring
    rw [e, hgT, hρ, one_div, inv_mul_le_iff₀ (by positivity)]
    nlinarith
  have hV0 : 0 ≤ ‖V.val - 1‖ := norm_nonneg _
  have hray : ∀ {G : Matrix (ThreeIdx L) (ThreeIdx L) ℂ}, ‖G‖ ≤ 1 →
      4 * g * ‖G‖ * ‖V.val - 1‖ ≤ 4 * g * (1 / (5 * 10 ^ 6 * (k : ℝ))) := fun {G} hG => by
    have h1 : ‖G‖ * ‖V.val - 1‖ ≤ 1 * (1 / (5 * 10 ^ 6 * (k : ℝ))) :=
      mul_le_mul hG hV hV0 zero_le_one
    nlinarith
  obtain ⟨lam', hlam'⟩ : ∃ lam' : ℝ, lam' = lam + 4 * g * (1 / (5 * 10 ^ 6 * (k : ℝ))) :=
    ⟨_, rfl⟩
  have hlam0' : 0 ≤ lam' := by rw [hlam']; positivity
  have hlamT : lam' * T ≤ 1 / 50 := by
    have e : 4 * g * (1 / (5 * 10 ^ 6 * (k : ℝ))) * T = 4 * (g * T) / (5 * 10 ^ 6 * k) := by
      ring
    have e2 : 4 * (g * T) / (5 * 10 ^ 6 * (k : ℝ)) ≤ 8 / 1000 := by
      rw [hgT, div_le_iff₀ (by positivity)]
      nlinarith
    rw [hlam', add_mul, e]
    linarith
  have htcT : ∀ {τ W : ℝ}, 0 < τ → τ ≤ 6120 → 1000 ≤ W →
      τ * Q * k + τ * Q * k / (W * k) ≤ T := fun {τ W} hτ0 hτ hW => by
    have hQk : 0 < (Q : ℝ) * k := by positivity
    have h1 : τ * Q * k / (W * k) ≤ τ * Q * k / 1000 :=
      div_le_div_of_nonneg_left (by positivity) (by norm_num) (by nlinarith)
    have h2 : τ * Q * k = τ * (Q * k) := by ring
    rw [hT]
    nlinarith
  -- pointer 1: Ap
  obtain ⟨R1, A1, hR1, r11, r21, hAl1, hAu1, hS1, hC1⟩ :=
    torus_family_meeting_history (τ := 1000) (D := 870) (W := 4600)
      hk hQ hL 0 (fastLo Q 0) 0 (famMom k 0)
      (fun l => by simp) (fun l => famMom_eq_angle hk hQ1 hL 0 l)
      (4 / 5) le_rfl (by norm_num)
      (fun h1 h2 => famMovRate_mem hk h1 h2) (fun i => if i = 0 then -(12 / 5) else 0)
      (rest_out_rel_le hk) (![-2400, 0, 0] : Fin 3 → ℤ) (by norm_num) (by norm_num)
      (fun l => by fin_cases l <;> norm_num)
      (fun l => by fin_cases l <;> norm_num)
      0 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have hD1 : ∀ t, coincShift hDev hDev (clocksGate L Q k ![-2400, 0, 0]) (-g)
        (Projectivization.mk ℂ _ (famLoDevice_ne_zero hk hQ hL 0))
        (Projectivization.mk ℂ _ (famLoDevice_ne_zero hk hQ hL (fastLo Q 0))) t
      = freeShift h3 (pairObs (pairEquiv31 (ChartIdx L) (ChartIdx L) (ChartIdx L))
          (clocksNearGate L k)) (-g) P t := fun t => by
    rw [coincShift_eq_freeShift]
    exact ((hplL ![-2400, 0, 0] ![-2400, 0, 0] (by decide)
      (Projectivization.mk ℂ _ (famLoDevice_ne_zero hk hQ hL 0))
      (Projectivization.mk ℂ _ (famLoDevice_ne_zero hk hQ hL (fastLo Q 0))) t).symm.trans
      (freeShift_pair31 hDev hDev hDev (-g)
        (placedRay L Q k ![-2400, 0, 0]
            (Projectivization.mk ℂ _ (famLoDevice_ne_zero hk hQ hL (fastLo Q 0))))
        (placedRay L Q k ![14688, 0, 0]
            (Projectivization.mk ℂ _ (famLoDevice_ne_zero hk hQ hL (backLo Q))))
        (Projectivization.mk ℂ _ (famLoDevice_ne_zero hk hQ hL 0)) t (clocksNearGate L k)).symm)
  simp only [Nat.cast_ofNat] at hS1 hC1
  obtain ⟨NAp, hNAp, rd1⟩ := family_pointer_robust_reading h3 hF
    (pairObs (pairEquiv31 (ChartIdx L) (ChartIdx L) (ChartIdx L)) (clocksNearGate L k)) P V
    (π := fun x : HexaSigma m => x.1.1.1.1.1.2)
    (γ := placedClocksRunFrom L Q k e (arenaKick V (placedTriple hk hQ hL)) θ ψ χ ξ ζ η)
    (θ := θ) (Q := Q) (k := k) (τ := 1000) (D := 870) (W := 4600) (ρ := 4 / 5)
    (lam := lam') (cB := 6) hQ0 hk1 (by norm_num) (by norm_num) (by norm_num)
    (fun t => congrArg (fun x : HexaSigma m => x.1.1.1.1.1.2) (hrun t)) hθ1 hN31
    hR1 r11 r21 (by norm_num) hAl1 hAu1
    (fun t h0 h1 => by rw [← hD1]; exact hS1 t h0 h1)
    (fun s t h0 h1 h2 => by rw [← hD1, ← hD1]; exact hC1 s t h0 h1 h2)
    ((add_le_add ((fibre6_rate_le aθ.1 aψ.1 aχ.1 aξ.1 aζ.1 aη.1 hN31 hN13 hN21 hN12 hN32 hN23 hN31
      aθ.2.1 aθ.2.2 hρ0.le (by positivity) (htcT (τ := 1000) (W := 4600)
        (by norm_num) (by norm_num) (by norm_num))).trans hlam.ge)
      (hray hN31)).trans hlam'.ge)
    (hη₁.le.trans hρ1000)
    ((mul_le_mul_of_nonneg_left (htcT (τ := 1000) (W := 4600) (by norm_num) (by norm_num)
      (by norm_num)) hlam0').trans hlamT)
    (by have := famMovB_pass; norm_num at this ⊢; linarith) hAp
  -- pointer 2: Cp
  obtain ⟨R2, A2, hR2, r12, r22, hAl2, hAu2, hS2, hC2⟩ :=
    torus_family_meeting_history (τ := 1000) (D := 870) (W := 4600)
      hk hQ hL (fastLo Q 0) 0 (famMom k 0) 0
      (fun l => famMom_eq_angle hk hQ1 hL 0 l) (fun l => by simp)
      1 (by norm_num) le_rfl
      (fun h1 _ => restRate_mem hk h1) (fun i => if i = 0 then 12 / 5 else 0)
      (out_rest_rel_le hk) (![2400, 0, 0] : Fin 3 → ℤ) (by norm_num) (by norm_num)
      (fun l => by fin_cases l <;> norm_num)
      (fun l => by fin_cases l <;> norm_num)
      0 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have hD2 : ∀ t, coincShift hDev hDev (clocksGate L Q k ![2400, 0, 0]) (-g)
        (Projectivization.mk ℂ _ (famLoDevice_ne_zero hk hQ hL (fastLo Q 0)))
        (Projectivization.mk ℂ _ (famLoDevice_ne_zero hk hQ hL 0)) t
      = freeShift h3 (pairObs (pairEquiv13 (ChartIdx L) (ChartIdx L) (ChartIdx L))
          (clocksNearGate L k)) (-g) P t := fun t => by
    rw [coincShift_eq_freeShift]
    exact ((hplR ![-2400, 0, 0] ![2400, 0, 0] (by decide)
      (Projectivization.mk ℂ _ (famLoDevice_ne_zero hk hQ hL (fastLo Q 0)))
      (Projectivization.mk ℂ _ (famLoDevice_ne_zero hk hQ hL 0)) t).symm.trans
      (freeShift_pair13 hDev hDev hDev (-g)
        (placedRay L Q k ![-2400, 0, 0]
            (Projectivization.mk ℂ _ (famLoDevice_ne_zero hk hQ hL (fastLo Q 0))))
        (placedRay L Q k ![14688, 0, 0]
            (Projectivization.mk ℂ _ (famLoDevice_ne_zero hk hQ hL (backLo Q))))
        (Projectivization.mk ℂ _ (famLoDevice_ne_zero hk hQ hL 0)) t (clocksNearGate L k)).symm)
  simp only [Nat.cast_ofNat] at hS2 hC2
  obtain ⟨NCp, hNCp, rd2⟩ := family_pointer_robust_reading h3 hF
    (pairObs (pairEquiv13 (ChartIdx L) (ChartIdx L) (ChartIdx L)) (clocksNearGate L k)) P V
    (π := fun x : HexaSigma m => x.1.1.1.1.2)
    (γ := placedClocksRunFrom L Q k e (arenaKick V (placedTriple hk hQ hL)) θ ψ χ ξ ζ η)
    (θ := ψ) (Q := Q) (k := k) (τ := 1000) (D := 870) (W := 4600) (ρ := 1)
    (lam := lam') (cB := 7) hQ0 hk1 (by norm_num) (by norm_num) (by norm_num)
    (fun t => congrArg (fun x : HexaSigma m => x.1.1.1.1.2) (hrun t)) hψ1 hN13
    hR2 r12 r22 (by norm_num) hAl2 hAu2
    (fun t h0 h1 => by rw [← hD2]; exact hS2 t h0 h1)
    (fun s t h0 h1 h2 => by rw [← hD2, ← hD2]; exact hC2 s t h0 h1 h2)
    ((add_le_add ((fibre6_rate_le aθ.1 aψ.1 aχ.1 aξ.1 aζ.1 aη.1 hN31 hN13 hN21 hN12 hN32 hN23 hN13
      aψ.2.1 aψ.2.2 hρ0.le (by positivity) (htcT (τ := 1000) (W := 4600)
        (by norm_num) (by norm_num) (by norm_num))).trans hlam.ge)
      (hray hN13)).trans hlam'.ge)
    (hη₂.le.trans hρ1000)
    ((mul_le_mul_of_nonneg_left (htcT (τ := 1000) (W := 4600) (by norm_num) (by norm_num)
      (by norm_num)) hlam0').trans hlamT)
    famMovB_pass_rest hCp
  -- pointer 3: Aq
  obtain ⟨R3, A3, hR3, r13, r23, hAl3, hAu3, hS3, hC3⟩ :=
    torus_family_meeting_history (τ := 3560) (D := 6100) (W := 35000)
      hk hQ hL (backLo Q) (fastLo Q 0) (backMom k) (famMom k 0)
      (fun l => backMom_eq_angle hk hQ1 hL l) (fun l => famMom_eq_angle hk hQ1 hL 0 l)
      (4 / 5) le_rfl (by norm_num)
      (fun h1 h2 => famMovRate_mem hk h1 h2) (fun i => if i = 0 then -(24 / 5) else 0)
      (back_fwd_rel_le hk) (![-17088, 0, 0] : Fin 3 → ℤ) (by norm_num) (by norm_num)
      (fun l => by fin_cases l <;> norm_num)
      (fun l => by fin_cases l <;> norm_num)
      0 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have hD3 : ∀ t, coincShift hDev hDev (clocksGate L Q k ![-17088, 0, 0]) (-g)
        (Projectivization.mk ℂ _ (famLoDevice_ne_zero hk hQ hL (backLo Q)))
        (Projectivization.mk ℂ _ (famLoDevice_ne_zero hk hQ hL (fastLo Q 0))) t
      = freeShift h3 (pairObs (pairEquiv21 (ChartIdx L) (ChartIdx L) (ChartIdx L))
          (clocksNearGate L k)) (-g) P t := fun t => by
    rw [coincShift_eq_freeShift]
    exact ((hpl ![14688, 0, 0] ![-2400, 0, 0] ![-17088, 0, 0] (by decide)
      (Projectivization.mk ℂ _ (famLoDevice_ne_zero hk hQ hL (backLo Q)))
      (Projectivization.mk ℂ _ (famLoDevice_ne_zero hk hQ hL (fastLo Q 0))) t).symm.trans
      (freeShift_pair21 hDev hDev hDev (-g)
        (placedRay L Q k ![-2400, 0, 0]
            (Projectivization.mk ℂ _ (famLoDevice_ne_zero hk hQ hL (fastLo Q 0))))
        (placedRay L Q k ![14688, 0, 0]
            (Projectivization.mk ℂ _ (famLoDevice_ne_zero hk hQ hL (backLo Q))))
        (Projectivization.mk ℂ _ (famLoDevice_ne_zero hk hQ hL 0)) t (clocksNearGate L k)).symm)
  simp only [Nat.cast_ofNat] at hS3 hC3
  obtain ⟨NAq, hNAq, rd3⟩ := family_pointer_robust_reading h3 hF
    (pairObs (pairEquiv21 (ChartIdx L) (ChartIdx L) (ChartIdx L)) (clocksNearGate L k)) P V
    (π := fun x : HexaSigma m => x.1.1.1.2)
    (γ := placedClocksRunFrom L Q k e (arenaKick V (placedTriple hk hQ hL)) θ ψ χ ξ ζ η)
    (θ := χ) (Q := Q) (k := k) (τ := 3560) (D := 6100) (W := 35000) (ρ := 4 / 5)
    (lam := lam') (cB := 4) hQ0 hk1 (by norm_num) (by norm_num) (by norm_num)
    (fun t => congrArg (fun x : HexaSigma m => x.1.1.1.2) (hrun t)) hχ1 hN21
    hR3 r13 r23 (by norm_num) hAl3 hAu3
    (fun t h0 h1 => by rw [← hD3]; exact hS3 t h0 h1)
    (fun s t h0 h1 h2 => by rw [← hD3, ← hD3]; exact hC3 s t h0 h1 h2)
    ((add_le_add ((fibre6_rate_le aθ.1 aψ.1 aχ.1 aξ.1 aζ.1 aη.1 hN31 hN13 hN21 hN12 hN32 hN23 hN21
      aχ.2.1 aχ.2.2 hρ0.le (by positivity) (htcT (τ := 3560) (W := 35000)
        (by norm_num) (by norm_num) (by norm_num))).trans hlam.ge)
      (hray hN21)).trans hlam'.ge)
    (hη₃.le.trans hρ1000)
    ((mul_le_mul_of_nonneg_left (htcT (τ := 3560) (W := 35000) (by norm_num) (by norm_num)
      (by norm_num)) hlam0').trans hlamT)
    (by have := famMovB_meet_late; norm_num at this ⊢; linarith) hAq
  -- pointer 4: Bq
  obtain ⟨R4, A4, hR4, r14, r24, hAl4, hAu4, hS4, hC4⟩ :=
    torus_family_meeting_history (τ := 3560) (D := 6100) (W := 35000)
      hk hQ hL (fastLo Q 0) (backLo Q) (famMom k 0) (backMom k)
      (fun l => famMom_eq_angle hk hQ1 hL 0 l) (fun l => backMom_eq_angle hk hQ1 hL l)
      (4 / 5) le_rfl (by norm_num)
      (fun h1 h2 => backRate_mem hk h1 h2) (fun i => if i = 0 then 24 / 5 else 0)
      (fwd_back_rel_le hk) (![17088, 0, 0] : Fin 3 → ℤ) (by norm_num) (by norm_num)
      (fun l => by fin_cases l <;> norm_num)
      (fun l => by fin_cases l <;> norm_num)
      0 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have hD4 : ∀ t, coincShift hDev hDev (clocksGate L Q k ![17088, 0, 0]) (-g)
        (Projectivization.mk ℂ _ (famLoDevice_ne_zero hk hQ hL (fastLo Q 0)))
        (Projectivization.mk ℂ _ (famLoDevice_ne_zero hk hQ hL (backLo Q))) t
      = freeShift h3 (pairObs (pairEquiv12 (ChartIdx L) (ChartIdx L) (ChartIdx L))
          (clocksNearGate L k)) (-g) P t := fun t => by
    rw [coincShift_eq_freeShift]
    exact ((hpl ![-2400, 0, 0] ![14688, 0, 0] ![17088, 0, 0] (by decide)
      (Projectivization.mk ℂ _ (famLoDevice_ne_zero hk hQ hL (fastLo Q 0)))
      (Projectivization.mk ℂ _ (famLoDevice_ne_zero hk hQ hL (backLo Q))) t).symm.trans
      (freeShift_pair12 hDev hDev hDev (-g)
        (placedRay L Q k ![-2400, 0, 0]
            (Projectivization.mk ℂ _ (famLoDevice_ne_zero hk hQ hL (fastLo Q 0))))
        (placedRay L Q k ![14688, 0, 0]
            (Projectivization.mk ℂ _ (famLoDevice_ne_zero hk hQ hL (backLo Q))))
        (Projectivization.mk ℂ _ (famLoDevice_ne_zero hk hQ hL 0)) t (clocksNearGate L k)).symm)
  simp only [Nat.cast_ofNat] at hS4 hC4
  obtain ⟨NBq, hNBq, rd4⟩ := family_pointer_robust_reading h3 hF
    (pairObs (pairEquiv12 (ChartIdx L) (ChartIdx L) (ChartIdx L)) (clocksNearGate L k)) P V
    (π := fun x : HexaSigma m => x.1.1.2)
    (γ := placedClocksRunFrom L Q k e (arenaKick V (placedTriple hk hQ hL)) θ ψ χ ξ ζ η)
    (θ := ξ) (Q := Q) (k := k) (τ := 3560) (D := 6100) (W := 35000) (ρ := 4 / 5)
    (lam := lam') (cB := 4) hQ0 hk1 (by norm_num) (by norm_num) (by norm_num)
    (fun t => congrArg (fun x : HexaSigma m => x.1.1.2) (hrun t)) hξ1 hN12
    hR4 r14 r24 (by norm_num) hAl4 hAu4
    (fun t h0 h1 => by rw [← hD4]; exact hS4 t h0 h1)
    (fun s t h0 h1 h2 => by rw [← hD4, ← hD4]; exact hC4 s t h0 h1 h2)
    ((add_le_add ((fibre6_rate_le aθ.1 aψ.1 aχ.1 aξ.1 aζ.1 aη.1 hN31 hN13 hN21 hN12 hN32 hN23 hN12
      aξ.2.1 aξ.2.2 hρ0.le (by positivity) (htcT (τ := 3560) (W := 35000)
        (by norm_num) (by norm_num) (by norm_num))).trans hlam.ge)
      (hray hN12)).trans hlam'.ge)
    (hη₄.le.trans hρ1000)
    ((mul_le_mul_of_nonneg_left (htcT (τ := 3560) (W := 35000) (by norm_num) (by norm_num)
      (by norm_num)) hlam0').trans hlamT)
    (by have := famMovB_meet_late; norm_num at this ⊢; linarith) hBq
  -- pointer 5: Bs
  obtain ⟨R5, A5, hR5, r15, r25, hAl5, hAu5, hS5, hC5⟩ :=
    torus_family_meeting_history (τ := 6120) (D := 5200) (W := 32500)
      hk hQ hL 0 (backLo Q) 0 (backMom k)
      (fun l => by simp) (fun l => backMom_eq_angle hk hQ1 hL l)
      (4 / 5) le_rfl (by norm_num)
      (fun h1 h2 => backRate_mem hk h1 h2) (fun i => if i = 0 then 12 / 5 else 0)
      (rest_back_rel_le hk) (![14688, 0, 0] : Fin 3 → ℤ) (by norm_num) (by norm_num)
      (fun l => by fin_cases l <;> norm_num)
      (fun l => by fin_cases l <;> norm_num)
      0 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have hD5 : ∀ t, coincShift hDev hDev (clocksGate L Q k ![14688, 0, 0]) (-g)
        (Projectivization.mk ℂ _ (famLoDevice_ne_zero hk hQ hL 0))
        (Projectivization.mk ℂ _ (famLoDevice_ne_zero hk hQ hL (backLo Q))) t
      = freeShift h3 (pairObs (pairEquiv32 (ChartIdx L) (ChartIdx L) (ChartIdx L))
          (clocksNearGate L k)) (-g) P t := fun t => by
    rw [coincShift_eq_freeShift]
    exact ((hplL ![14688, 0, 0] ![14688, 0, 0] (by decide)
      (Projectivization.mk ℂ _ (famLoDevice_ne_zero hk hQ hL 0))
      (Projectivization.mk ℂ _ (famLoDevice_ne_zero hk hQ hL (backLo Q))) t).symm.trans
      (freeShift_pair32 hDev hDev hDev (-g)
        (placedRay L Q k ![-2400, 0, 0]
            (Projectivization.mk ℂ _ (famLoDevice_ne_zero hk hQ hL (fastLo Q 0))))
        (placedRay L Q k ![14688, 0, 0]
            (Projectivization.mk ℂ _ (famLoDevice_ne_zero hk hQ hL (backLo Q))))
        (Projectivization.mk ℂ _ (famLoDevice_ne_zero hk hQ hL 0)) t (clocksNearGate L k)).symm)
  simp only [Nat.cast_ofNat] at hS5 hC5
  obtain ⟨NBs, hNBs, rd5⟩ := family_pointer_robust_reading h3 hF
    (pairObs (pairEquiv32 (ChartIdx L) (ChartIdx L) (ChartIdx L)) (clocksNearGate L k)) P V
    (π := fun x : HexaSigma m => x.1.2)
    (γ := placedClocksRunFrom L Q k e (arenaKick V (placedTriple hk hQ hL)) θ ψ χ ξ ζ η)
    (θ := ζ) (Q := Q) (k := k) (τ := 6120) (D := 5200) (W := 32500) (ρ := 4 / 5)
    (lam := lam') (cB := 7) hQ0 hk1 (by norm_num) (by norm_num) (by norm_num)
    (fun t => congrArg (fun x : HexaSigma m => x.1.2) (hrun t)) hζ1 hN32
    hR5 r15 r25 (by norm_num) hAl5 hAu5
    (fun t h0 h1 => by rw [← hD5]; exact hS5 t h0 h1)
    (fun s t h0 h1 h2 => by rw [← hD5, ← hD5]; exact hC5 s t h0 h1 h2)
    ((add_le_add ((fibre6_rate_le aθ.1 aψ.1 aχ.1 aξ.1 aζ.1 aη.1 hN31 hN13 hN21 hN12 hN32 hN23 hN32
      aζ.2.1 aζ.2.2 hρ0.le (by positivity) (htcT (τ := 6120) (W := 32500)
        (by norm_num) (by norm_num) (by norm_num))).trans hlam.ge)
      (hray hN32)).trans hlam'.ge)
    (hη₅.le.trans hρ1000)
    ((mul_le_mul_of_nonneg_left (htcT (τ := 6120) (W := 32500) (by norm_num) (by norm_num)
      (by norm_num)) hlam0').trans hlamT)
    (by have := famMovB_return; norm_num at this ⊢; linarith) hBs
  -- pointer 6: Cs
  obtain ⟨R6, A6, hR6, r16, r26, hAl6, hAu6, hS6, hC6⟩ :=
    torus_family_meeting_history (τ := 6120) (D := 5200) (W := 32500)
      hk hQ hL (backLo Q) 0 (backMom k) 0
      (fun l => backMom_eq_angle hk hQ1 hL l) (fun l => by simp)
      1 (by norm_num) le_rfl
      (fun h1 _ => restRate_mem hk h1) (fun i => if i = 0 then -(12 / 5) else 0)
      (back_rest_rel_le hk) (![-14688, 0, 0] : Fin 3 → ℤ) (by norm_num) (by norm_num)
      (fun l => by fin_cases l <;> norm_num)
      (fun l => by fin_cases l <;> norm_num)
      0 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have hD6 : ∀ t, coincShift hDev hDev (clocksGate L Q k ![-14688, 0, 0]) (-g)
        (Projectivization.mk ℂ _ (famLoDevice_ne_zero hk hQ hL (backLo Q)))
        (Projectivization.mk ℂ _ (famLoDevice_ne_zero hk hQ hL 0)) t
      = freeShift h3 (pairObs (pairEquiv23 (ChartIdx L) (ChartIdx L) (ChartIdx L))
          (clocksNearGate L k)) (-g) P t := fun t => by
    rw [coincShift_eq_freeShift]
    exact ((hplR ![14688, 0, 0] ![-14688, 0, 0] (by decide)
      (Projectivization.mk ℂ _ (famLoDevice_ne_zero hk hQ hL (backLo Q)))
      (Projectivization.mk ℂ _ (famLoDevice_ne_zero hk hQ hL 0)) t).symm.trans
      (freeShift_pair23 hDev hDev hDev (-g)
        (placedRay L Q k ![-2400, 0, 0]
            (Projectivization.mk ℂ _ (famLoDevice_ne_zero hk hQ hL (fastLo Q 0))))
        (placedRay L Q k ![14688, 0, 0]
            (Projectivization.mk ℂ _ (famLoDevice_ne_zero hk hQ hL (backLo Q))))
        (Projectivization.mk ℂ _ (famLoDevice_ne_zero hk hQ hL 0)) t (clocksNearGate L k)).symm)
  simp only [Nat.cast_ofNat] at hS6 hC6
  obtain ⟨NCs, hNCs, rd6⟩ := family_pointer_robust_reading h3 hF
    (pairObs (pairEquiv23 (ChartIdx L) (ChartIdx L) (ChartIdx L)) (clocksNearGate L k)) P V
    (π := fun x : HexaSigma m => x.2)
    (γ := placedClocksRunFrom L Q k e (arenaKick V (placedTriple hk hQ hL)) θ ψ χ ξ ζ η)
    (θ := η) (Q := Q) (k := k) (τ := 6120) (D := 5200) (W := 32500) (ρ := 1)
    (lam := lam') (cB := 7) hQ0 hk1 (by norm_num) (by norm_num) (by norm_num)
    (fun t => congrArg (fun x : HexaSigma m => x.2) (hrun t)) hη1 hN23
    hR6 r16 r26 (by norm_num) hAl6 hAu6
    (fun t h0 h1 => by rw [← hD6]; exact hS6 t h0 h1)
    (fun s t h0 h1 h2 => by rw [← hD6, ← hD6]; exact hC6 s t h0 h1 h2)
    ((add_le_add ((fibre6_rate_le aθ.1 aψ.1 aχ.1 aξ.1 aζ.1 aη.1 hN31 hN13 hN21 hN12 hN32 hN23 hN23
      aη.2.1 aη.2.2 hρ0.le (by positivity) (htcT (τ := 6120) (W := 32500)
        (by norm_num) (by norm_num) (by norm_num))).trans hlam.ge)
      (hray hN23)).trans hlam'.ge)
    (hη₆.le.trans hρ1000)
    ((mul_le_mul_of_nonneg_left (htcT (τ := 6120) (W := 32500) (by norm_num) (by norm_num)
      (by norm_num)) hlam0').trans hlamT)
    famMovB_return_rest hCs
  obtain ⟨b1, b2, b3, b4⟩ := gate_triangle_bounds_wide hQ0 hk0 hn hpq hqs
    (rd1.trans (le_of_eq (by ring))) (rd3.trans (le_of_eq (by ring)))
    (rd4.trans (le_of_eq (by ring))) (rd5.trans (le_of_eq (by ring)))
    (by rw [one_mul] at rd2; exact rd2.trans (le_of_eq (by ring)))
    (by rw [one_mul] at rd6; exact rd6.trans (le_of_eq (by ring)))
  exact ⟨NAp, NCp, NAq, NBq, NBs, NCs, hNAp, hNCp, hNAq, hNBq, hNBs, hNCs, b1, b2, b3, b4⟩

end Run

/-! ### The region of pointer starts -/

/-- **The six pointer angles within `ρ` of `(1/12, 0)`.** -/
def nearStartSix (ρ : ℝ) : Set (KTorus × KTorus × KTorus × KTorus × KTorus × KTorus) :=
  {θ | NearStart ρ θ} ×ˢ {θ | NearStart ρ θ} ×ˢ {θ | NearStart ρ θ} ×ˢ {θ | NearStart ρ θ}
    ×ˢ {θ | NearStart ρ θ} ×ˢ {θ | NearStart ρ θ}

/-- ★ The region is open. -/
theorem isOpen_nearStartSix (ρ : ℝ) : IsOpen (nearStartSix ρ) :=
  (isOpen_nearStart ρ).prod ((isOpen_nearStart ρ).prod ((isOpen_nearStart ρ).prod
    ((isOpen_nearStart ρ).prod ((isOpen_nearStart ρ).prod (isOpen_nearStart ρ)))))

/-- ★ The region has non-zero volume. -/
theorem volume_nearStartSix_pos {ρ : ℝ} (hρ : 0 < ρ) : 0 < volume (nearStartSix ρ) := by
  have hpos : (volume : Measure KTorus).IsOpenPosMeasure := isOpenPosMeasure_volume_prod
  have hB : (volume : Measure KTorus) {θ : KTorus | NearStart ρ θ} ≠ 0 :=
    ((isOpen_nearStart ρ).measure_pos volume ⟨_, nearStart_start hρ⟩).ne'
  have step : ∀ {β : Type} [MeasureSpace β] [SFinite (volume : Measure β)] (B : Set β),
      (volume : Measure (KTorus × β)) ({θ : KTorus | NearStart ρ θ} ×ˢ B)
        = volume {θ : KTorus | NearStart ρ θ} * volume B := fun B => Measure.prod_prod _ _
  unfold nearStartSix
  rw [step, step, step, step, step]
  exact ENNReal.mul_pos hB (ENNReal.mul_pos hB (ENNReal.mul_pos hB (ENNReal.mul_pos hB
    (ENNReal.mul_pos hB hB).ne').ne').ne').ne'

/-! ### The starts of the arena -/

section Starts

variable {L : ℕ} [NeZero L]

set_option synthInstance.maxSize 4096 in
/-- **The starts near the three placed clocks**: their ray turned by a unitary within `r` of
the identity, with six pointer angles within `ρ` of `(1/12, 0)`. -/
def placedStartSet {Q k : ℕ} (hk : 1 ≤ k) (hQ : 10 ^ 40 * k ^ 8 ≤ Q) (hL : L = 65536 * Q * k)
    {n : ℕ} (e : ThreeIdx L ≃ Fin (n + 1)) (r ρ : ℝ) : Set (HexaSigma n) :=
  {x | ∃ V : Matrix.unitaryGroup (ThreeIdx L) ℂ, ‖V.val - 1‖ < r ∧ ∃ θ ψ χ ξ ζ η : KTorus,
    NearStart ρ θ ∧ NearStart ρ ψ ∧ NearStart ρ χ ∧ NearStart ρ ξ ∧ NearStart ρ ζ
      ∧ NearStart ρ η
      ∧ x = ((((((idxArenaEquiv e (arenaKick V (placedTriple hk hQ hL)), θ), ψ), χ), ξ), ζ), η)}

set_option synthInstance.maxSize 4096 in
/-- ★★ **The starts near the three placed clocks have non-zero measure in the arena**, for
`μ_FS ⊗ vol⁶` with any reference point. -/
theorem hexaMuL_placedStartSet_pos {Q k : ℕ} (hk : 1 ≤ k) (hQ : 10 ^ 40 * k ^ 8 ≤ Q)
    (hL : L = 65536 * Q * k) {n : ℕ} (e : ThreeIdx L ≃ Fin (n + 1)) (p₀ : CPN (n + 1))
    {r ρ : ℝ} (hr : 0 < r) (hρ : 0 < ρ) :
    0 < hexaMuL p₀ (placedStartSet hk hQ hL e r ρ) := by
  have hsub : ((((((idxArenaEquiv e '' turnedRays (placedTriple hk hQ hL) r)
      ×ˢ {θ : KTorus | NearStart ρ θ}) ×ˢ {θ : KTorus | NearStart ρ θ})
      ×ˢ {θ : KTorus | NearStart ρ θ}) ×ˢ {θ : KTorus | NearStart ρ θ})
      ×ˢ {θ : KTorus | NearStart ρ θ}) ×ˢ {θ : KTorus | NearStart ρ θ}
      ⊆ placedStartSet hk hQ hL e r ρ := by
    rintro ⟨⟨⟨⟨⟨⟨a, θ⟩, ψ⟩, χ⟩, ξ⟩, ζ⟩, η⟩
      ⟨⟨⟨⟨⟨⟨⟨y, ⟨V, hV, rfl⟩, rfl⟩, hθ⟩, hψ⟩, hχ⟩, hξ⟩, hζ⟩, hη⟩
    exact ⟨V, hV, θ, ψ, χ, ξ, ζ, η, hθ, hψ, hχ, hξ, hζ, hη, rfl⟩
  have hpos : (volume : Measure KTorus).IsOpenPosMeasure := isOpenPosMeasure_volume_prod
  have hB : (volume : Measure KTorus) {θ : KTorus | NearStart ρ θ} ≠ 0 :=
    ((isOpen_nearStart ρ).measure_pos volume ⟨_, nearStart_start hρ⟩).ne'
  have hA : fsMeasure p₀ (idxArenaEquiv e '' turnedRays (placedTriple hk hQ hL) r) ≠ 0 :=
    (fsMeasure_image_turnedRays_pos e p₀ _ hr).ne'
  refine lt_of_lt_of_le ?_ (measure_mono hsub)
  rw [hexaMuL, Measure.prod_prod, pentaMuL, Measure.prod_prod, quadMuL, Measure.prod_prod,
    triMuL, Measure.prod_prod, echoMuL, Measure.prod_prod, kMuL, Measure.prod_prod]
  exact ENNReal.mul_pos (ENNReal.mul_pos (ENNReal.mul_pos (ENNReal.mul_pos (ENNReal.mul_pos
    (ENNReal.mul_pos hA hB).ne' hB).ne' hB).ne' hB).ne' hB).ne' hB

end Starts

end CSD.RecordLayer
