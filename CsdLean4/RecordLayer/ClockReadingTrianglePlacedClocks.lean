/-
Copyright (c) 2026 Zayn Blore. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zayn Blore
-/
module

public import CsdLean4.RecordLayer.ClockReadingTriangleThreeClocks
public import CsdLean4.RecordLayer.UnifiedPlacedStart

/-!
# The triangle of events with three clocks placed apart on the lattice

**Category:** 7-SigmaLayer (the record layer; the geometry half of records→spacetime).
BACKLOG #446 (towards #298; the cone route, the offsets in the clocks' starts). No new
assumption: the arena is the six-pointer arena of `LF4/HexaCoupledFlow.lean` and each coupling
has the form of UA-18.

In `torus_family_triangle_three_clocks` the three clocks start with their boxes at one site and
each of the six gates carries the offset of its pair. Here the three clocks start apart: the
resting clock at the origin, the out clock translated `2400 Q k` sites back along the first axis
and the returning clock `14688 Q k` sites forward (`placedRay`). All six gates are one operator,
`clocksNearGate`: "the two clocks' sites are not within `π/(20000 k)` on every axis", times the
read clock's level swap. It carries no offset.

* `placedRay`, `placedRay_zero`, `clocksNearGate`, `famMovSite_sub` — a clock translated by
  `Q k · c` sites, and the gate with no offset;
* ★★ `freeShift_clocksNearGate_placed` — the pointer of the gate with no offset, from two
  clocks placed at `Q k · c₁` and `Q k · c₂`, has the displacement of the pointer of
  `clocksGate` with the offset `c₂ − c₁` from the two clocks at one site;
* `placedClocksRun` — the one run;
* ★★★ `torus_family_triangle_placed_clocks` — **the six pointers of that one flow line have
  tick counts; the out clock's two counts, the returning clock's two and the resting clock's
  two give readings within `10 Q`, `11 Q`, `14 Q` of the proper times of the three sides, and
  the resting clock's reading exceeds the sum of the other two by at least `1024 Q k − 35 Q`.**

## Exact scope

* **The offsets are in the starts.** A gate is given no place; it compares the sites of the two
  clocks as they are. The three places are supplied, where the lattice's speeds put the meetings
  at the flow times `1000 Q k`, `3560 Q k`, `6120 Q k`; they are not read from records.
* **The counts are those of `torus_family_triangle_three_clocks`**, by the translation identity
  `freeShift_gateOp_placed` (`RecordLayer/UnifiedPlacedStart.lean`): the device's energy matrix
  is invariant under translations of the lattice and the gate's relation depends only on the
  difference of the sites. Nothing new is estimated.
* **Only the fibre where the six profiles vanish, and a product start.** There the gates turn
  the pointers and do not act back on the clocks. Off that fibre nothing is proved.
* **Each count is read at its own flow time** within its window; flow times (UA-7); one speed
  along one axis and its reverse.

References: `specs/BACKLOG.md` #446, #444, #298; `specs/unified-record-spacetime-plan.md`
(UD-317, UD-329, UD-344); `RecordLayer/ClockReadingTriangleThreeClocks.lean`
(`torus_family_triangle_three_clocks`, `ThreeIdx`); `RecordLayer/ClockReadingTriangleGates.lean`
(`torus_family_triangle_gates`); `RecordLayer/UnifiedPlacedStart.lean` (`siteShiftEquiv`,
`freeShift_gateOp_placed`); `RecordLayer/ClockReadingTriangleMeeting.lean` (`MeetIdx`,
`clocksGate`); `RecordLayer/UnifiedTripleCarrier.lean` (`pairObs`, `freeShift_pair12`);
`RecordLayer/UnifiedHexaRun.lean` (`hexaRun_eq`); `RecordLayer/UnifiedTorusOneArena.lean`
(`coincFlow_snd`, `isTickCount_pointer_congr`); `specs/future-work.md`.
-/

@[expose] public section

noncomputable section

open CSD.CV CSD.LF4 Projectivization Matrix.UnitaryGroup MeasureTheory NormedSpace Set
open scoped Manifold ContDiff Matrix Matrix.Norms.L2Operator LinearAlgebra.Projectivization
open scoped Topology Kronecker RealInnerProductSpace

namespace CSD.RecordLayer

section Run

variable {L : ℕ} [NeZero L]

/-- **A clock placed at `Q k · c`**: its ray translated by that many sites. -/
def placedRay (L : ℕ) [NeZero L] (Q k : ℕ) (c : Fin 3 → ℤ) (p : GenArena (ChartIdx L)) :
    GenArena (ChartIdx L) :=
  idxArenaEquiv (siteShiftEquiv (famMovSite L Q k c)) p

/-- A clock placed at the origin is the clock. -/
theorem placedRay_zero (Q k : ℕ) (p : GenArena (ChartIdx L)) : placedRay L Q k 0 p = p := by
  have h0 : famMovSite L Q k 0 = 0 := by
    funext l
    simp [famMovSite]
  rw [placedRay, h0, siteShiftEquiv_zero, idxArenaEquiv_refl]

omit [NeZero L] in
/-- The sites `Q k · c` are additive in `c`. -/
theorem famMovSite_sub (Q k : ℕ) (c₁ c₂ : Fin 3 → ℤ) :
    famMovSite L Q k (c₂ - c₁) = famMovSite L Q k c₂ - famMovSite L Q k c₁ := by
  funext l
  simp only [famMovSite, Pi.sub_apply]
  push_cast
  ring

/-- **The gate between two clocks, with no offset**: "the two clocks' sites are not within
`π/(20000 k)` on every axis", times the second clock's level swap. -/
def clocksNearGate (L : ℕ) [NeZero L] (k : ℕ) : Matrix (MeetIdx L) (MeetIdx L) ℂ :=
  gateOp (deviceSiteD (ι := Fin 3) (S := Fin 2 × Fin 2) (L := L))
    (deviceSiteD (ι := Fin 3) (S := Fin 2 × Fin 2) (L := L))
    (fun k' k'' => ¬ torusNear L (fun _ => Real.pi / (20000 * k)) k' k'')
    (levelSwap ((Fin 3 → ZMod L) × (Fin 2 × Fin 2)))

/-- ★★ **Two clocks placed at `Q k · c₁` and `Q k · c₂`.** The pointer of the gate with no
offset has, from the two placed clocks, the displacement of the pointer of the gate with the
offset `c₂ − c₁` from the two clocks at one site. -/
theorem freeShift_clocksNearGate_placed {Q k : ℕ} {J μ₀ μ₁ : ℝ}
    {α : Fin 3 → Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ}
    {β : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ}
    (hD : (deviceHamD (L := L) α β J μ₀ μ₁).IsHermitian) (c₁ c₂ : Fin 3 → ℤ) (z : ℝ)
    (p q : GenArena (ChartIdx L)) (t : ℝ) :
    freeShift (compositeH_isHermitian hD hD) (clocksNearGate L k) z
        (prodRay (placedRay L Q k c₁ p) (placedRay L Q k c₂ q)) t
      = freeShift (compositeH_isHermitian hD hD) (clocksGate L Q k (c₂ - c₁)) z
          (prodRay p q) t := by
  unfold clocksGate
  rw [famMovSite_sub]
  exact freeShift_gateOp_placed hD _ _ _ z p q t

set_option synthInstance.maxSize 4096 in
/-- **The one run**: the out clock placed at `Q k · (−2400, 0, 0)`, the returning clock at
`Q k · (14688, 0, 0)` and the resting clock at the origin, three carriers in one composite, with
six pointers gated by the one gate `clocksNearGate`: at `p` the out clock read near the resting
clock and the resting clock read near the out clock; at `q` the out clock read near the
returning clock and the returning clock read near the out clock; at `s` the returning clock read
near the resting clock and the resting clock read near the returning clock. Every pointer starts
at `(1/12, 0)`. -/
def placedClocksRun {Q k : ℕ} (hk : 1 ≤ k) (hQ : 10 ^ 40 * k ^ 8 ≤ Q) (hL : L = 65536 * Q * k)
    {n : ℕ} (e : ThreeIdx L ≃ Fin (n + 1)) (s : ℝ) : HexaSigma n :=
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
        (prodRay (prodRay (placedRay L Q k ![-2400, 0, 0]
          (Projectivization.mk ℂ _ (famLoDevice_ne_zero hk hQ hL (fastLo Q 0))))
            (placedRay L Q k ![14688, 0, 0]
          (Projectivization.mk ℂ _ (famLoDevice_ne_zero hk hQ hL (backLo Q)))))
          (Projectivization.mk ℂ _ (famLoDevice_ne_zero hk hQ hL 0))),
              ((((1 / 12 : ℝ) : CircleFibre)), (0 : AddCircle (1 : ℝ)))),
            ((((1 / 12 : ℝ) : CircleFibre)), (0 : AddCircle (1 : ℝ)))),
          ((((1 / 12 : ℝ) : CircleFibre)), (0 : AddCircle (1 : ℝ)))),
        ((((1 / 12 : ℝ) : CircleFibre)), (0 : AddCircle (1 : ℝ)))),
      ((((1 / 12 : ℝ) : CircleFibre)), (0 : AddCircle (1 : ℝ)))),
     ((((1 / 12 : ℝ) : CircleFibre)), (0 : AddCircle (1 : ℝ))))

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

set_option maxHeartbeats 3200000 in
set_option synthInstance.maxSize 4096 in
/-- ★★★ **The triangle with three clocks placed apart.** The family `k ≥ 1`,
`L = 65536 Q k`, `Q ≥ 10⁴⁰ k⁸`, `T = 2560 Q k`, `n` a unit vector, events with
`q − p = (T, T • (3/5) n)` and `s − q = (T, −T • (3/5) n)`. In the one flow `placedClocksRun`
of three clocks (out, returning, resting) started at three places of the lattice, the six
pointers of the gate with no offset, read about `1000 Q k` (the out clock and the resting clock
at `p`), `3560 Q k` (the out clock and the returning clock at `q`) and `6120 Q k` (the returning
clock and the resting clock at `s`), have tick counts; with the rest tick `2π/(16/Q)`, the out
clock's reading `N_A(q) − N_A(p)`, the returning clock's `N_B(s) − N_B(q)` and the resting
clock's `N_C(s) − N_C(p)` are within `10 Q`, `11 Q` and `14 Q` of the proper times of `q − p`,
`s − q` and `s − p`, and the third exceeds the sum of the first two by at least
`1024 Q k − 35 Q`. -/
theorem torus_family_triangle_placed_clocks {Q k : ℕ} (hk : 1 ≤ k) (hQ : 10 ^ 40 * k ^ 8 ≤ Q)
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
      ∧ (|((NAq : ℝ) * (2 * Real.pi / (16 / (Q : ℝ))) - (NAp : ℝ) * (2 * Real.pi / (16 / (Q : ℝ))))
            - properTime (q - p)| ≤ (10 : ℝ) * Q)
      ∧ (|((NBs : ℝ) * (2 * Real.pi / (16 / (Q : ℝ))) - (NBq : ℝ) * (2 * Real.pi / (16 / (Q : ℝ))))
            - properTime (s - q)| ≤ (11 : ℝ) * Q)
      ∧ (|((NCs : ℝ) * (2 * Real.pi / (16 / (Q : ℝ))) - (NCp : ℝ) * (2 * Real.pi / (16 / (Q : ℝ))))
            - properTime (s - p)| ≤ (14 : ℝ) * Q)
      ∧ (1024 * (Q : ℝ) * k - 35 * Q
          ≤ ((NCs : ℝ) * (2 * Real.pi / (16 / (Q : ℝ)))
              - (NCp : ℝ) * (2 * Real.pi / (16 / (Q : ℝ))))
            - ((NAq : ℝ) * (2 * Real.pi / (16 / (Q : ℝ)))
              - (NAp : ℝ) * (2 * Real.pi / (16 / (Q : ℝ))))
            - ((NBs : ℝ) * (2 * Real.pi / (16 / (Q : ℝ)))
              - (NBq : ℝ) * (2 * Real.pi / (16 / (Q : ℝ))))) := by
  obtain ⟨b, hb⟩ := Nat.exists_eq_succ_of_ne_zero
    (Fintype.card_ne_zero (α := ((Fin 3 → ZMod L) × (Fin 2 × Fin 2)) × Fin 2))
  -- the six separate counts and the triangle's bounds
  obtain ⟨NAp, NCp, NAq, NBq, NBs, NCs, hNAp, hNCp, hNAq, hNBq, hNBs, hNCs, b1, b2, b3, b4⟩ :=
    torus_family_triangle_gates (a := b) (b := b) hk hQ hL (Fintype.equivFinOfCardEq hb)
      (Fintype.equivFinOfCardEq hb) hAp hCp hAq hBq hBs hCs hn hpq hqs
  unfold IsMeetCount at hNAp hNCp hNAq hNBq hNBs hNCs
  have hDev := deviceHamD_isHermitian (L := L) cliffordThree 2 (famMovMu k)
    (famMovMu k + 16 / (Q : ℝ))
  have hPmm := compositeH_isHermitian hDev hDev
  have h3 := compositeH_three_isHermitian hDev hDev hDev
  have hGmm : ∀ cv, (clocksGate L Q k cv).IsHermitian := fun cv =>
    gateOp_isHermitian _ _ _ (levelSwap_isHermitian _) (fun i j hij => by
      have h1 : i.1 ≠ j.1 := fun h => hij (by simp only [shiftedDeviceSiteD, h])
      simp [levelSwap, h1])
  have hψm := scaledTrainF_lift_zero (16 / (10 * (Q : ℝ)))
  -- each pointer in its own flow
  have keymm : ∀ (cv lo₁ lo₂ : Fin 3 → ℤ) (s : ℝ),
      (coincFlow (Fintype.equivFinOfCardEq hb) (Fintype.equivFinOfCardEq hb)
          (deviceHamD (L := L) (fun i : Fin 3 => pauli 0 ⊗ₖ pauli i)
            (pauli 2 ⊗ₖ (1 : Matrix (Fin 2) (Fin 2) ℂ)) 2 (famMovMu k)
            (famMovMu k + 16 / (Q : ℝ)))
          (deviceHamD (L := L) (fun i : Fin 3 => pauli 0 ⊗ₖ pauli i)
            (pauli 2 ⊗ₖ (1 : Matrix (Fin 2) (Fin 2) ℂ)) 2 (famMovMu k)
            (famMovMu k + 16 / (Q : ℝ))) 0
          (clocksGate L Q k cv) trainF_periodic (scaledTrainF_periodic (16 / (10 * (Q : ℝ))))
          contDiff_trainF (contDiff_scaledTrainF (16 / (10 * (Q : ℝ)))) s
          ((idxArenaEquiv (prodIdx (Fintype.equivFinOfCardEq hb) (Fintype.equivFinOfCardEq hb))
            (prodRay (Projectivization.mk ℂ _ (famLoDevice_ne_zero hk hQ hL lo₁))
              (Projectivization.mk ℂ _ (famLoDevice_ne_zero hk hQ hL lo₂))), arrivalFibre),
            ((((1 / 12 : ℝ) : CircleFibre)), (0 : AddCircle (1 : ℝ))))).2
        = pshift (freeShift hPmm (clocksGate L Q k cv)
            ((scaledTrainF_periodic (16 / (10 * (Q : ℝ)))).deriv_periodic.lift 0)
            (prodRay (Projectivization.mk ℂ _ (famLoDevice_ne_zero hk hQ hL lo₁))
              (Projectivization.mk ℂ _ (famLoDevice_ne_zero hk hQ hL lo₂))) s)
            ((((1 / 12 : ℝ) : CircleFibre)), (0 : AddCircle (1 : ℝ))) := fun cv lo₁ lo₂ s =>
    coincFlow_snd _ _ hDev hDev Matrix.isHermitian_zero (hGmm cv) trainF_periodic
      (scaledTrainF_periodic (16 / (10 * (Q : ℝ)))) contDiff_trainF
      (contDiff_scaledTrainF (16 / (10 * (Q : ℝ)))) s _ _ trainF_lift_zero hψm
  have hGn : (clocksNearGate L k).IsHermitian :=
    gateOp_isHermitian _ _ _ (levelSwap_isHermitian _) (fun i j hij => by
      have h1 : i.1 ≠ j.1 := fun h => hij (by simp only [deviceSiteD, h])
      simp [levelSwap, h1])
  have hpl : ∀ (c₁ c₂ cv : Fin 3 → ℤ) (_ : cv = c₂ - c₁) (p₁ p₂ : GenArena (ChartIdx L))
      (s : ℝ),
      freeShift hPmm (clocksNearGate L k)
          ((scaledTrainF_periodic (16 / (10 * (Q : ℝ)))).deriv_periodic.lift 0)
          (prodRay (placedRay L Q k c₁ p₁) (placedRay L Q k c₂ p₂)) s
        = freeShift hPmm (clocksGate L Q k cv)
            ((scaledTrainF_periodic (16 / (10 * (Q : ℝ)))).deriv_periodic.lift 0)
            (prodRay p₁ p₂) s := fun c₁ c₂ cv hcv p₁ p₂ s =>
    hcv ▸ freeShift_clocksNearGate_placed hDev c₁ c₂ _ p₁ p₂ s
  have hplR : ∀ (c₁ cv : Fin 3 → ℤ) (_ : cv = 0 - c₁) (p₁ p₂ : GenArena (ChartIdx L)) (s : ℝ),
      freeShift hPmm (clocksNearGate L k)
          ((scaledTrainF_periodic (16 / (10 * (Q : ℝ)))).deriv_periodic.lift 0)
          (prodRay (placedRay L Q k c₁ p₁) p₂) s
        = freeShift hPmm (clocksGate L Q k cv)
            ((scaledTrainF_periodic (16 / (10 * (Q : ℝ)))).deriv_periodic.lift 0)
            (prodRay p₁ p₂) s := fun c₁ cv hcv p₁ p₂ s => by
    have h := hpl c₁ 0 cv hcv p₁ p₂ s
    rwa [placedRay_zero] at h
  have hplL : ∀ (c₂ cv : Fin 3 → ℤ) (_ : cv = c₂ - 0) (p₁ p₂ : GenArena (ChartIdx L)) (s : ℝ),
      freeShift hPmm (clocksNearGate L k)
          ((scaledTrainF_periodic (16 / (10 * (Q : ℝ)))).deriv_periodic.lift 0)
          (prodRay p₁ (placedRay L Q k c₂ p₂)) s
        = freeShift hPmm (clocksGate L Q k cv)
            ((scaledTrainF_periodic (16 / (10 * (Q : ℝ)))).deriv_periodic.lift 0)
            (prodRay p₁ p₂) s := fun c₂ cv hcv p₁ p₂ s => by
    have h := hpl 0 c₂ cv hcv p₁ p₂ s
    rwa [placedRay_zero] at h
  -- the six pointers of the one run
  have hrun := fun s => hexaRun_eq e h3
    (pairObs_isHermitian (μ := ChartIdx L) (pairEquiv31 (ChartIdx L) (ChartIdx L) (ChartIdx L))
      hGn)
    (pairObs_isHermitian (μ := ChartIdx L) (pairEquiv13 (ChartIdx L) (ChartIdx L) (ChartIdx L))
      hGn)
    (G₃ := pairObs (pairEquiv21 (ChartIdx L) (ChartIdx L) (ChartIdx L))
        (clocksNearGate L k))
    (G₄ := pairObs (pairEquiv12 (ChartIdx L) (ChartIdx L) (ChartIdx L))
        (clocksNearGate L k))
    (G₅ := pairObs (pairEquiv32 (ChartIdx L) (ChartIdx L) (ChartIdx L))
        (clocksNearGate L k))
    (G₆ := pairObs (pairEquiv23 (ChartIdx L) (ChartIdx L) (ChartIdx L))
        (clocksNearGate L k))
    (scaledTrainF_periodic (16 / (10 * (Q : ℝ)))) (scaledTrainF_periodic (16 / (10 * (Q : ℝ))))
    (scaledTrainF_periodic (16 / (10 * (Q : ℝ)))) (scaledTrainF_periodic (16 / (10 * (Q : ℝ))))
    (scaledTrainF_periodic (16 / (10 * (Q : ℝ)))) (scaledTrainF_periodic (16 / (10 * (Q : ℝ))))
    (contDiff_scaledTrainF (16 / (10 * (Q : ℝ)))) (contDiff_scaledTrainF (16 / (10 * (Q : ℝ))))
    (contDiff_scaledTrainF (16 / (10 * (Q : ℝ)))) (contDiff_scaledTrainF (16 / (10 * (Q : ℝ))))
    (contDiff_scaledTrainF (16 / (10 * (Q : ℝ)))) (contDiff_scaledTrainF (16 / (10 * (Q : ℝ))))
    (prodRay (prodRay (placedRay L Q k ![-2400, 0, 0]
          (Projectivization.mk ℂ _ (famLoDevice_ne_zero hk hQ hL (fastLo Q 0))))
        (placedRay L Q k ![14688, 0, 0]
          (Projectivization.mk ℂ _ (famLoDevice_ne_zero hk hQ hL (backLo Q)))))
      (Projectivization.mk ℂ _ (famLoDevice_ne_zero hk hQ hL 0)))
    (θ := ((((1 / 12 : ℝ) : CircleFibre)), (0 : AddCircle (1 : ℝ))))
    (ψ := ((((1 / 12 : ℝ) : CircleFibre)), (0 : AddCircle (1 : ℝ))))
    (χ := ((((1 / 12 : ℝ) : CircleFibre)), (0 : AddCircle (1 : ℝ))))
    (ξ := ((((1 / 12 : ℝ) : CircleFibre)), (0 : AddCircle (1 : ℝ))))
    (ζ := ((((1 / 12 : ℝ) : CircleFibre)), (0 : AddCircle (1 : ℝ))))
    (η := ((((1 / 12 : ℝ) : CircleFibre)), (0 : AddCircle (1 : ℝ))))
    hψm hψm hψm hψm hψm hψm s
  refine ⟨NAp, NCp, NAq, NBq, NBs, NCs, ?_, ?_, ?_, ?_, ?_, ?_, b1, b2, b3, b4⟩
  · exact (isTickCount_pointer_congr (π := fun x : EchoSigma (b * (b + 1) + b) => x.2)
      (π' := fun x : HexaSigma m => x.1.1.1.1.1.2) (γ' := placedClocksRun hk hQ hL e)
      (fun s _ _ => (keymm ![-2400, 0, 0] 0 (fastLo Q 0) s).trans
        ((congrArg (fun y => pshift y ((((1 / 12 : ℝ) : CircleFibre)), (0 : AddCircle (1 : ℝ))))
          ((hplL ![-2400, 0, 0] ![-2400, 0, 0] (by decide)
            (Projectivization.mk ℂ _ (famLoDevice_ne_zero hk hQ hL 0))
            (Projectivization.mk ℂ _ (famLoDevice_ne_zero hk hQ hL (fastLo Q 0))) s).symm.trans
          (freeShift_pair31 hDev hDev hDev
            ((scaledTrainF_periodic (16 / (10 * (Q : ℝ)))).deriv_periodic.lift 0)
            (placedRay L Q k ![-2400, 0, 0]
              (Projectivization.mk ℂ _ (famLoDevice_ne_zero hk hQ hL (fastLo Q 0))))
            (placedRay L Q k ![14688, 0, 0]
              (Projectivization.mk ℂ _ (famLoDevice_ne_zero hk hQ hL (backLo Q))))
            (Projectivization.mk ℂ _ (famLoDevice_ne_zero hk hQ hL 0)) s
            (clocksNearGate L k)).symm)).trans
        (congrArg (fun x : HexaSigma m => x.1.1.1.1.1.2) (hrun s)).symm)) NAp).1 hNAp
  · exact (isTickCount_pointer_congr (π := fun x : EchoSigma (b * (b + 1) + b) => x.2)
      (π' := fun x : HexaSigma m => x.1.1.1.1.2) (γ' := placedClocksRun hk hQ hL e)
      (fun s _ _ => (keymm ![2400, 0, 0] (fastLo Q 0) 0 s).trans
        ((congrArg (fun y => pshift y ((((1 / 12 : ℝ) : CircleFibre)), (0 : AddCircle (1 : ℝ))))
          ((hplR ![-2400, 0, 0] ![2400, 0, 0] (by decide)
            (Projectivization.mk ℂ _ (famLoDevice_ne_zero hk hQ hL (fastLo Q 0)))
            (Projectivization.mk ℂ _ (famLoDevice_ne_zero hk hQ hL 0)) s).symm.trans
          (freeShift_pair13 hDev hDev hDev
            ((scaledTrainF_periodic (16 / (10 * (Q : ℝ)))).deriv_periodic.lift 0)
            (placedRay L Q k ![-2400, 0, 0]
              (Projectivization.mk ℂ _ (famLoDevice_ne_zero hk hQ hL (fastLo Q 0))))
            (placedRay L Q k ![14688, 0, 0]
              (Projectivization.mk ℂ _ (famLoDevice_ne_zero hk hQ hL (backLo Q))))
            (Projectivization.mk ℂ _ (famLoDevice_ne_zero hk hQ hL 0)) s
            (clocksNearGate L k)).symm)).trans
        (congrArg (fun x : HexaSigma m => x.1.1.1.1.2) (hrun s)).symm)) NCp).1 hNCp
  · exact (isTickCount_pointer_congr (π := fun x : EchoSigma (b * (b + 1) + b) => x.2)
      (π' := fun x : HexaSigma m => x.1.1.1.2) (γ' := placedClocksRun hk hQ hL e)
      (fun s _ _ => (keymm ![-17088, 0, 0] (backLo Q) (fastLo Q 0) s).trans
        ((congrArg (fun y => pshift y ((((1 / 12 : ℝ) : CircleFibre)), (0 : AddCircle (1 : ℝ))))
          ((hpl ![14688, 0, 0] ![-2400, 0, 0] ![-17088, 0, 0] (by decide)
            (Projectivization.mk ℂ _ (famLoDevice_ne_zero hk hQ hL (backLo Q)))
            (Projectivization.mk ℂ _ (famLoDevice_ne_zero hk hQ hL (fastLo Q 0))) s).symm.trans
          (freeShift_pair21 hDev hDev hDev
            ((scaledTrainF_periodic (16 / (10 * (Q : ℝ)))).deriv_periodic.lift 0)
            (placedRay L Q k ![-2400, 0, 0]
              (Projectivization.mk ℂ _ (famLoDevice_ne_zero hk hQ hL (fastLo Q 0))))
            (placedRay L Q k ![14688, 0, 0]
              (Projectivization.mk ℂ _ (famLoDevice_ne_zero hk hQ hL (backLo Q))))
            (Projectivization.mk ℂ _ (famLoDevice_ne_zero hk hQ hL 0)) s
            (clocksNearGate L k)).symm)).trans
        (congrArg (fun x : HexaSigma m => x.1.1.1.2) (hrun s)).symm)) NAq).1 hNAq
  · exact (isTickCount_pointer_congr (π := fun x : EchoSigma (b * (b + 1) + b) => x.2)
      (π' := fun x : HexaSigma m => x.1.1.2) (γ' := placedClocksRun hk hQ hL e)
      (fun s _ _ => (keymm ![17088, 0, 0] (fastLo Q 0) (backLo Q) s).trans
        ((congrArg (fun y => pshift y ((((1 / 12 : ℝ) : CircleFibre)), (0 : AddCircle (1 : ℝ))))
          ((hpl ![-2400, 0, 0] ![14688, 0, 0] ![17088, 0, 0] (by decide)
            (Projectivization.mk ℂ _ (famLoDevice_ne_zero hk hQ hL (fastLo Q 0)))
            (Projectivization.mk ℂ _ (famLoDevice_ne_zero hk hQ hL (backLo Q))) s).symm.trans
          (freeShift_pair12 hDev hDev hDev
            ((scaledTrainF_periodic (16 / (10 * (Q : ℝ)))).deriv_periodic.lift 0)
            (placedRay L Q k ![-2400, 0, 0]
              (Projectivization.mk ℂ _ (famLoDevice_ne_zero hk hQ hL (fastLo Q 0))))
            (placedRay L Q k ![14688, 0, 0]
              (Projectivization.mk ℂ _ (famLoDevice_ne_zero hk hQ hL (backLo Q))))
            (Projectivization.mk ℂ _ (famLoDevice_ne_zero hk hQ hL 0)) s
            (clocksNearGate L k)).symm)).trans
        (congrArg (fun x : HexaSigma m => x.1.1.2) (hrun s)).symm)) NBq).1 hNBq
  · exact (isTickCount_pointer_congr (π := fun x : EchoSigma (b * (b + 1) + b) => x.2)
      (π' := fun x : HexaSigma m => x.1.2) (γ' := placedClocksRun hk hQ hL e)
      (fun s _ _ => (keymm ![14688, 0, 0] 0 (backLo Q) s).trans
        ((congrArg (fun y => pshift y ((((1 / 12 : ℝ) : CircleFibre)), (0 : AddCircle (1 : ℝ))))
          ((hplL ![14688, 0, 0] ![14688, 0, 0] (by decide)
            (Projectivization.mk ℂ _ (famLoDevice_ne_zero hk hQ hL 0))
            (Projectivization.mk ℂ _ (famLoDevice_ne_zero hk hQ hL (backLo Q))) s).symm.trans
          (freeShift_pair32 hDev hDev hDev
            ((scaledTrainF_periodic (16 / (10 * (Q : ℝ)))).deriv_periodic.lift 0)
            (placedRay L Q k ![-2400, 0, 0]
              (Projectivization.mk ℂ _ (famLoDevice_ne_zero hk hQ hL (fastLo Q 0))))
            (placedRay L Q k ![14688, 0, 0]
              (Projectivization.mk ℂ _ (famLoDevice_ne_zero hk hQ hL (backLo Q))))
            (Projectivization.mk ℂ _ (famLoDevice_ne_zero hk hQ hL 0)) s
            (clocksNearGate L k)).symm)).trans
        (congrArg (fun x : HexaSigma m => x.1.2) (hrun s)).symm)) NBs).1 hNBs
  · exact (isTickCount_pointer_congr (π := fun x : EchoSigma (b * (b + 1) + b) => x.2)
      (π' := fun x : HexaSigma m => x.2) (γ' := placedClocksRun hk hQ hL e)
      (fun s _ _ => (keymm ![-14688, 0, 0] (backLo Q) 0 s).trans
        ((congrArg (fun y => pshift y ((((1 / 12 : ℝ) : CircleFibre)), (0 : AddCircle (1 : ℝ))))
          ((hplR ![14688, 0, 0] ![-14688, 0, 0] (by decide)
            (Projectivization.mk ℂ _ (famLoDevice_ne_zero hk hQ hL (backLo Q)))
            (Projectivization.mk ℂ _ (famLoDevice_ne_zero hk hQ hL 0)) s).symm.trans
          (freeShift_pair23 hDev hDev hDev
            ((scaledTrainF_periodic (16 / (10 * (Q : ℝ)))).deriv_periodic.lift 0)
            (placedRay L Q k ![-2400, 0, 0]
              (Projectivization.mk ℂ _ (famLoDevice_ne_zero hk hQ hL (fastLo Q 0))))
            (placedRay L Q k ![14688, 0, 0]
              (Projectivization.mk ℂ _ (famLoDevice_ne_zero hk hQ hL (backLo Q))))
            (Projectivization.mk ℂ _ (famLoDevice_ne_zero hk hQ hL 0)) s
            (clocksNearGate L k)).symm)).trans
        (congrArg (fun x : HexaSigma m => x.2) (hrun s)).symm)) NCs).1 hNCs

end Run

end CSD.RecordLayer
