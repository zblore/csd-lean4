/-
Copyright (c) 2026 Zayn Blore. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zayn Blore
-/
module

public import CsdLean4.RecordLayer.ClockReadingTriangle
public import CsdLean4.RecordLayer.UnifiedTorusTwoClocks

/-!
# The triangle of events in one run: four pointers of one flow line

**Category:** 7-SigmaLayer (the record layer; the geometry half of records→spacetime).
BACKLOG #446 (towards #298; the cone route, the three clocks in one arena). No new assumption:
the arena is the four-pointer arena of #381 and each coupling has the form of UA-18.

`torus_family_triangle` (`RecordLayer/ClockReadingTriangle.lean`) has four runs. Here the four
pairs of carriers (the out clock, the returning clock twice, the resting clock, each with its
messenger) are one composite of eight carriers with four pointers, by the method of UD-317 and
UD-330 (`fourCarrier_run`): on the fibre where the four profiles vanish each pointer's angle is
that of its separate flow.

* `triGate`, `stayGate`, `outPairRay`, `backPairRay`, `stayPairRay`, `triangleRun` — the one run;
* `triangle_bounds_of_readings` — the triangle's four inequalities from the four counts' bounds;
* ★★★ `torus_family_triangle_one_run` — **the four pointers of that one flow line have tick
  counts, the three readings are within `5 Q`, `10 Q`, `5 Q` of the proper times of the three
  sides of the triangle, and the resting clock's reading exceeds the sum of the other two by at
  least `1024 Q k − 20 Q`.**

## Exact scope

* **The same counts, by an identity of pointer angles**, as in UD-317 and UD-330. Nothing new is
  estimated.
* **Eight carriers, each on its own copy of the lattice index. Nothing couples one pair to
  another.** The returning clock is two carriers, one for each reading. That the out clock and
  the returning clock meet at `q` is not a fact of the flow: no gate compares them.
* **Each count is read at its own flow time**; the fibre where the four profiles vanish; product
  starts; the events are supplied from the lattice's speeds; one speed along one axis and its
  reverse. No new assumption.

References: `specs/BACKLOG.md` #446, #444, #298; `specs/unified-record-spacetime-plan.md`
(UD-317, UD-330, UD-344); `RecordLayer/ClockReadingTriangle.lean` (`torus_out_reading`,
`torus_back_reading_near`, `torus_back_reading_far`, `torus_stay_reading`);
`RecordLayer/UnifiedTorusOneArena.lean` (`fourCarrierFlow`, `fourCarrier_run`, `coincFlow_snd`,
`isTickCount_pointer_congr`, `ChartIdx`); `RecordLayer/UnifiedTorusTwoClocks.lean` (`MovIdx`,
`torus_moving_and_resting_counts`); `specs/future-work.md`.
-/

@[expose] public section

noncomputable section

open CSD.CV CSD.LF4 Projectivization Matrix.UnitaryGroup MeasureTheory NormedSpace Set
open scoped Manifold ContDiff Matrix Matrix.Norms.L2Operator LinearAlgebra.Projectivization
open scoped Topology Kronecker RealInnerProductSpace

namespace CSD.RecordLayer

section Bounds

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- The triangle's inequalities from the bounds on the four counts' readings: `rA`, `rB`, `rB'`
within `5 Q` of `(4/5) T`, `(4/5) T`, `(4/5) 2T` and `rC` within `5 Q` of `2T`, `T = 2560 Q k`. -/
theorem triangle_bounds_of_readings {Q k : ℝ} (hQ : 0 < Q) (hk : 0 < k) {n : E} (hn : ‖n‖ = 1)
    {p q s : ℝ × E} (hpq : q - p = (2560 * Q * k, (2560 * Q * k) • ((3 / 5 : ℝ) • n)))
    (hqs : s - q = (2560 * Q * k, (2560 * Q * k) • (-((3 / 5 : ℝ) • n)))) {rA rB rB' rC : ℝ}
    (hA : |rA - 4 / 5 * (2560 * Q * k)| ≤ 5 * Q) (hB : |rB - 4 / 5 * (2560 * Q * k)| ≤ 5 * Q)
    (hB' : |rB' - 4 / 5 * (5120 * Q * k)| ≤ 5 * Q) (hC : |rC - 5120 * Q * k| ≤ 5 * Q) :
    |rA - properTime (q - p)| ≤ 5 * Q ∧ |(rB' - rB) - properTime (s - q)| ≤ 10 * Q
      ∧ |rC - properTime (s - p)| ≤ 5 * Q
      ∧ 1024 * Q * k - 20 * Q ≤ rC - rA - (rB' - rB) := by
  have hT : (0 : ℝ) < 2560 * Q * k := by positivity
  have h1 := (slowed_reading_interval hn hT hpq hA).2.1
  have hbd : |(rB' - rB) - 4 / 5 * (2560 * Q * k)| ≤ 10 * Q := by
    have a1 := abs_le.1 hB
    have a2 := abs_le.1 hB'
    rw [abs_le]
    constructor <;> linarith
  have hqs' : s - q = (2560 * Q * k, (2560 * Q * k) • ((3 / 5 : ℝ) • (-n))) := by
    rw [hqs, smul_neg (3 / 5 : ℝ) n]
  have h2 := (slowed_reading_interval (by rwa [norm_neg]) hT hqs' hbd).2.1
  have hps := properTime_out_back hT.le hpq hqs
  have h3 : |rC - properTime (s - p)| ≤ 5 * Q := by
    rw [hps, show 2 * (2560 * Q * k) = 5120 * Q * k by ring]
    exact hC
  have hgap := twin_readings_gap hT.le hpq hqs h1 h2 h3
  have hu : ‖(3 / 5 : ℝ) • n‖ = 3 / 5 := by
    rw [norm_smul, hn, mul_one, Real.norm_eq_abs, abs_of_pos (by norm_num)]
  rw [hu, sqrt_one_sub_three_fifths_sq] at hgap
  exact ⟨h1, h2, h3, by linarith⟩

end Bounds

section Run

variable {L : ℕ} [NeZero L]

/-- The gate of a moving clock of the family started at `Q k · cv`: "the messenger is not within
`π/(20000 k)` of the device's site on every axis", times the level swap. -/
def triGate (L : ℕ) [NeZero L] (Q k : ℕ) (cv : Fin 3 → ℤ) : Matrix (MovIdx L) (MovIdx L) ℂ :=
  gateOp (Prod.fst : (Fin 3 → ZMod L) × (Fin 2 × Fin 2) → Fin 3 → ZMod L)
    (shiftedDeviceSiteD (S := Fin 2 × Fin 2) (famMovSite L Q k cv))
    (fun k' k'' => ¬ torusNear L (fun _ => Real.pi / (20000 * k)) k' k'')
    (levelSwap ((Fin 3 → ZMod L) × (Fin 2 × Fin 2)))

/-- The gate of the resting clock at the site `20480 Q k` of the first axis. -/
def stayGate (L : ℕ) [NeZero L] (Q k : ℕ) : Matrix (ChartIdx L) (ChartIdx L) ℂ :=
  gateOp (Prod.fst : (Fin 3 → ZMod L) × (Fin 2 × Fin 2) → Fin 3 → ZMod L)
    (fun _ : Fin 2 => famSite L Q k ![20480, 0, 0])
    (fun k' k'' => ¬ torusNear L (fun _ => Real.pi / (20000 * k)) k' k'') tickClockY

/-- The start of the out clock's two carriers. -/
def outPairRay {Q k : ℕ} (hk : 1 ≤ k) (hQ : 10 ^ 40 * k ^ 8 ≤ Q) (hL : L = 65536 * Q * k) :
    GenArena (MovIdx L) :=
  prodRay (Projectivization.mk ℂ _ (famPacket_ne_zero hk hQ hL 1))
    (Projectivization.mk ℂ _ (famMovDevice_ne_zero hk hQ hL))

/-- The start of the returning clock's two carriers. -/
def backPairRay {Q k : ℕ} (hk : 1 ≤ k) (hQ : 10 ^ 40 * k ^ 8 ≤ Q) (hL : L = 65536 * Q * k) :
    GenArena (MovIdx L) :=
  prodRay (Projectivization.mk ℂ _ (famPacket_ne_zero hk hQ hL 1))
    (Projectivization.mk ℂ _ (backDevice_ne_zero hk hQ hL))

/-- The start of the resting clock's two carriers. -/
def stayPairRay {Q k : ℕ} (hk : 1 ≤ k) (hQ : 10 ^ 40 * k ^ 8 ≤ Q) (hL : L = 65536 * Q * k) :
    GenArena (ChartIdx L) :=
  prodRay (Projectivization.mk ℂ _ (famPacket_ne_zero hk hQ hL 0))
    (Projectivization.mk ℂ tickClockVec tickClockVec_ne_zero)

/-- **The one run**: the out clock's pair, the returning clock's pair twice (one for each
reading) and the resting clock's pair, eight carriers in one composite, with their four gated
pointers on the four-pointer arena, every pointer started at `(1/12, 0)`. -/
def triangleRun {Q k : ℕ} (hk : 1 ≤ k) (hQ : 10 ^ 40 * k ^ 8 ≤ Q) (hL : L = 65536 * Q * k)
    {n : ℕ} (e : (MovIdx L × MovIdx L) × (MovIdx L × ChartIdx L) ≃ Fin (n + 1)) (s : ℝ) :
    QuadSigma n :=
  fourCarrierFlow e
    (compositeH (latticeDiracHam (L := L) (fun i : Fin 3 => pauli 0 ⊗ₖ pauli i)
        (pauli 2 ⊗ₖ (1 : Matrix (Fin 2) (Fin 2) ℂ)) 2 (famMu k))
      (deviceHamD (L := L) (fun i : Fin 3 => pauli 0 ⊗ₖ pauli i)
        (pauli 2 ⊗ₖ (1 : Matrix (Fin 2) (Fin 2) ℂ)) 2 (famMovMu k) (famMovMu k + 16 / (Q : ℝ))))
    (compositeH (latticeDiracHam (L := L) (fun i : Fin 3 => pauli 0 ⊗ₖ pauli i)
        (pauli 2 ⊗ₖ (1 : Matrix (Fin 2) (Fin 2) ℂ)) 2 (famMu k))
      (deviceHamD (L := L) (fun i : Fin 3 => pauli 0 ⊗ₖ pauli i)
        (pauli 2 ⊗ₖ (1 : Matrix (Fin 2) (Fin 2) ℂ)) 2 (famMovMu k) (famMovMu k + 16 / (Q : ℝ))))
    (compositeH (latticeDiracHam (L := L) (fun i : Fin 3 => pauli 0 ⊗ₖ pauli i)
        (pauli 2 ⊗ₖ (1 : Matrix (Fin 2) (Fin 2) ℂ)) 2 (famMu k))
      (deviceHamD (L := L) (fun i : Fin 3 => pauli 0 ⊗ₖ pauli i)
        (pauli 2 ⊗ₖ (1 : Matrix (Fin 2) (Fin 2) ℂ)) 2 (famMovMu k) (famMovMu k + 16 / (Q : ℝ))))
    (compositeH (latticeDiracHam (L := L) (fun i : Fin 3 => pauli 0 ⊗ₖ pauli i)
      (pauli 2 ⊗ₖ (1 : Matrix (Fin 2) (Fin 2) ℂ)) 2 (famMu k)) (tickClockH (50 / (Q : ℝ))))
    (triGate L Q k ![-6144, 10240, 0]) (triGate L Q k ![6144, 10240, 0])
    (triGate L Q k ![12288, 20480, 0]) (stayGate L Q k)
    (scaledTrainF_periodic (16 / (10 * (Q : ℝ))))
    (scaledTrainF_periodic (16 / (10 * (Q : ℝ))))
    (scaledTrainF_periodic (16 / (10 * (Q : ℝ))))
    (scaledTrainF_periodic (50 / (8 * (Q : ℝ))))
    (contDiff_scaledTrainF (16 / (10 * (Q : ℝ))))
    (contDiff_scaledTrainF (16 / (10 * (Q : ℝ))))
    (contDiff_scaledTrainF (16 / (10 * (Q : ℝ))))
    (contDiff_scaledTrainF (50 / (8 * (Q : ℝ)))) s
    ((((idxArenaEquiv e (prodRay (prodRay (outPairRay hk hQ hL) (backPairRay hk hQ hL))
            (prodRay (backPairRay hk hQ hL) (stayPairRay hk hQ hL))),
          ((((1 / 12 : ℝ) : CircleFibre)), (0 : AddCircle (1 : ℝ)))),
        ((((1 / 12 : ℝ) : CircleFibre)), (0 : AddCircle (1 : ℝ)))),
      ((((1 / 12 : ℝ) : CircleFibre)), (0 : AddCircle (1 : ℝ)))),
     ((((1 / 12 : ℝ) : CircleFibre)), (0 : AddCircle (1 : ℝ))))

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

set_option maxHeartbeats 1600000 in
/-- ★★★ **The triangle in one run.** The family `k ≥ 1`, `L = 65536 Q k`, `Q ≥ 10⁴⁰ k⁸`,
`T = 2560 Q k`, `n` a unit vector, events with `q − p = (T, T • (3/5) n)` and
`s − q = (T, −T • (3/5) n)`. In the one flow `triangleRun`, with the first pointer read about `T`
(the out clock), the second about `T` and the third about `2T` (the returning clock) and the
fourth about `2T` (the resting clock), the four pointers have tick counts `N_A`, `N_B`, `N_B'`,
`N_C`; the readings `N_A · 2π/(16/Q)`, `(N_B' − N_B) · 2π/(16/Q)` and `N_C · 2π/(50/Q)` are
within `5 Q`, `10 Q` and `5 Q` of the proper times of `q − p`, `s − q` and `s − p`, and the third
exceeds the sum of the first two by at least `1024 Q k − 20 Q`. -/
theorem torus_family_triangle_one_run {Q k : ℕ} (hk : 1 ≤ k) (hQ : 10 ^ 40 * k ^ 8 ≤ Q)
    (hL : L = 65536 * Q * k) {m : ℕ}
    (e : (MovIdx L × MovIdx L) × (MovIdx L × ChartIdx L) ≃ Fin (m + 1)) {tA tB tB' tC : ℝ}
    (hA1 : 2560 * (Q : ℝ) * k - 2560 * Q * k / (64000 * k) ≤ tA)
    (hA2 : tA ≤ 2560 * (Q : ℝ) * k + 2560 * Q * k / (64000 * k))
    (hB1 : 2560 * (Q : ℝ) * k - 2560 * Q * k / (64000 * k) ≤ tB)
    (hB2 : tB ≤ 2560 * (Q : ℝ) * k + 2560 * Q * k / (64000 * k))
    (hB1' : 5120 * (Q : ℝ) * k - 5120 * Q * k / (64000 * k) ≤ tB')
    (hB2' : tB' ≤ 5120 * (Q : ℝ) * k + 5120 * Q * k / (64000 * k))
    (hC1 : 5120 * (Q : ℝ) * k - 5120 * Q * k / (46000 * k) ≤ tC)
    (hC2 : tC ≤ 5120 * (Q : ℝ) * k + 5120 * Q * k / (46000 * k)) {n : E} (hn : ‖n‖ = 1)
    {p q s : ℝ × E}
    (hpq : q - p = (2560 * (Q : ℝ) * k, (2560 * (Q : ℝ) * k) • ((3 / 5 : ℝ) • n)))
    (hqs : s - q = (2560 * (Q : ℝ) * k, (2560 * (Q : ℝ) * k) • (-((3 / 5 : ℝ) • n)))) :
    ∃ NA NB NB' NC : ℕ,
      IsTickCount {x : QuadSigma m | x.1.1.1.2 ∈ readyArc 2}
          {x : QuadSigma m | x.1.1.1.2 ∈ displayArc} (triangleRun hk hQ hL e) tA NA
      ∧ IsTickCount {x : QuadSigma m | x.1.1.2 ∈ readyArc 2}
          {x : QuadSigma m | x.1.1.2 ∈ displayArc} (triangleRun hk hQ hL e) tB NB
      ∧ IsTickCount {x : QuadSigma m | x.1.2 ∈ readyArc 2}
          {x : QuadSigma m | x.1.2 ∈ displayArc} (triangleRun hk hQ hL e) tB' NB'
      ∧ IsTickCount {x : QuadSigma m | x.2 ∈ readyArc 2}
          {x : QuadSigma m | x.2 ∈ displayArc} (triangleRun hk hQ hL e) tC NC
      ∧ (|(NA : ℝ) * (2 * Real.pi / (16 / (Q : ℝ))) - properTime (q - p)| ≤ (5 : ℝ) * Q)
      ∧ (|((NB' : ℝ) * (2 * Real.pi / (16 / (Q : ℝ))) - (NB : ℝ) * (2 * Real.pi / (16 / (Q : ℝ))))
            - properTime (s - q)| ≤ (10 : ℝ) * Q)
      ∧ (|(NC : ℝ) * (2 * Real.pi / (50 / (Q : ℝ))) - properTime (s - p)| ≤ (5 : ℝ) * Q)
      ∧ (1024 * (Q : ℝ) * k - 20 * Q
          ≤ (NC : ℝ) * (2 * Real.pi / (50 / (Q : ℝ)))
            - (NA : ℝ) * (2 * Real.pi / (16 / (Q : ℝ)))
            - ((NB' : ℝ) * (2 * Real.pi / (16 / (Q : ℝ)))
              - (NB : ℝ) * (2 * Real.pi / (16 / (Q : ℝ))))) := by
  have hk1 : (1 : ℝ) ≤ k := by exact_mod_cast hk
  have hk0 : (0 : ℝ) < k := by linarith
  have hQr : (10 : ℝ) ^ 40 * (k : ℝ) ^ 8 ≤ Q := by exact_mod_cast hQ
  have hQ0 : (0 : ℝ) < Q := lt_of_lt_of_le (by positivity) hQr
  obtain ⟨a, ha⟩ := Nat.exists_eq_succ_of_ne_zero
    (Fintype.card_ne_zero (α := (Fin 3 → ZMod L) × (Fin 2 × Fin 2)))
  obtain ⟨b, hb⟩ := Nat.exists_eq_succ_of_ne_zero
    (Fintype.card_ne_zero (α := ((Fin 3 → ZMod L) × (Fin 2 × Fin 2)) × Fin 2))
  -- the four separate results
  obtain ⟨NA, hNA, hbA⟩ := torus_out_reading (a := a) (b := b) hk hQ hL
    (Fintype.equivFinOfCardEq ha) (Fintype.equivFinOfCardEq hb) hA1 hA2
  obtain ⟨NB, hNB, hbB⟩ := torus_back_reading_near (a := a) (b := b) hk hQ hL
    (Fintype.equivFinOfCardEq ha) (Fintype.equivFinOfCardEq hb) hB1 hB2
  obtain ⟨NB', hNB', hbB'⟩ := torus_back_reading_far (a := a) (b := b) hk hQ hL
    (Fintype.equivFinOfCardEq ha) (Fintype.equivFinOfCardEq hb) hB1' hB2'
  obtain ⟨NC, hNC, hbC⟩ := torus_stay_reading (a := a) hk hQ hL
    (Fintype.equivFinOfCardEq ha) hC1 hC2
  unfold IsMovCount at hNA
  unfold IsBackCount at hNB hNB'
  unfold IsStayCount at hNC
  have hD := latticeDiracHam_isHermitian (L := L) cliffordThree 2 (famMu k)
  have hC := tickClockH_isHermitian (50 / (Q : ℝ))
  have hDev := deviceHamD_isHermitian (L := L) cliffordThree 2 (famMovMu k)
    (famMovMu k + 16 / (Q : ℝ))
  have hPm := compositeH_isHermitian hD hDev
  have hP := compositeH_isHermitian hD hC
  have hGm : ∀ cv, (triGate L Q k cv).IsHermitian := fun cv =>
    gateOp_isHermitian _ _ _ (levelSwap_isHermitian _) (fun i j hij => by
      have h1 : i.1 ≠ j.1 := fun h => hij (by simp only [shiftedDeviceSiteD, h])
      simp [levelSwap, h1])
  have hG : (stayGate L Q k).IsHermitian :=
    gateOp_isHermitian _ _ _ tickClockY_isHermitian (fun i j hij => absurd rfl hij)
  have hψm := scaledTrainF_lift_zero (16 / (10 * (Q : ℝ)))
  have hψ := scaledTrainF_lift_zero (50 / (8 * (Q : ℝ)))
  -- each pointer in its own flow
  have keym : ∀ (cv : Fin 3 → ℤ)
      (d : GenArena (((Fin 3 → ZMod L) × (Fin 2 × Fin 2)) × Fin 2)) (s : ℝ),
      (coincFlow (Fintype.equivFinOfCardEq ha) (Fintype.equivFinOfCardEq hb)
          (latticeDiracHam (L := L) (fun i : Fin 3 => pauli 0 ⊗ₖ pauli i)
            (pauli 2 ⊗ₖ (1 : Matrix (Fin 2) (Fin 2) ℂ)) 2 (famMu k))
          (deviceHamD (L := L) (fun i : Fin 3 => pauli 0 ⊗ₖ pauli i)
            (pauli 2 ⊗ₖ (1 : Matrix (Fin 2) (Fin 2) ℂ)) 2 (famMovMu k)
            (famMovMu k + 16 / (Q : ℝ))) 0
          (triGate L Q k cv) trainF_periodic (scaledTrainF_periodic (16 / (10 * (Q : ℝ))))
          contDiff_trainF (contDiff_scaledTrainF (16 / (10 * (Q : ℝ)))) s
          ((idxArenaEquiv (prodIdx (Fintype.equivFinOfCardEq ha) (Fintype.equivFinOfCardEq hb))
            (prodRay (Projectivization.mk ℂ _ (famPacket_ne_zero hk hQ hL 1)) d), arrivalFibre),
            ((((1 / 12 : ℝ) : CircleFibre)), (0 : AddCircle (1 : ℝ))))).2
        = pshift (freeShift hPm (triGate L Q k cv)
            ((scaledTrainF_periodic (16 / (10 * (Q : ℝ)))).deriv_periodic.lift 0)
            (prodRay (Projectivization.mk ℂ _ (famPacket_ne_zero hk hQ hL 1)) d) s)
            ((((1 / 12 : ℝ) : CircleFibre)), (0 : AddCircle (1 : ℝ))) := fun cv d s =>
    coincFlow_snd _ _ hD hDev Matrix.isHermitian_zero (hGm cv) trainF_periodic
      (scaledTrainF_periodic (16 / (10 * (Q : ℝ)))) contDiff_trainF
      (contDiff_scaledTrainF (16 / (10 * (Q : ℝ)))) s _ _ trainF_lift_zero hψm
  have key : ∀ s,
      (coincFlow (Fintype.equivFinOfCardEq ha) (Equiv.refl (Fin 2))
          (latticeDiracHam (L := L) (fun i : Fin 3 => pauli 0 ⊗ₖ pauli i)
            (pauli 2 ⊗ₖ (1 : Matrix (Fin 2) (Fin 2) ℂ)) 2 (famMu k))
          (tickClockH (50 / (Q : ℝ))) 0 (stayGate L Q k)
          trainF_periodic (scaledTrainF_periodic (50 / (8 * (Q : ℝ)))) contDiff_trainF
          (contDiff_scaledTrainF (50 / (8 * (Q : ℝ)))) s
          ((idxArenaEquiv (prodIdx (Fintype.equivFinOfCardEq ha) (Equiv.refl (Fin 2)))
            (stayPairRay hk hQ hL), arrivalFibre),
            ((((1 / 12 : ℝ) : CircleFibre)), (0 : AddCircle (1 : ℝ))))).2
        = pshift (freeShift hP (stayGate L Q k)
            ((scaledTrainF_periodic (50 / (8 * (Q : ℝ)))).deriv_periodic.lift 0)
            (stayPairRay hk hQ hL) s)
            ((((1 / 12 : ℝ) : CircleFibre)), (0 : AddCircle (1 : ℝ))) := fun s =>
    coincFlow_snd _ _ hD hC Matrix.isHermitian_zero hG trainF_periodic
      (scaledTrainF_periodic (50 / (8 * (Q : ℝ)))) contDiff_trainF
      (contDiff_scaledTrainF (50 / (8 * (Q : ℝ)))) s _ _ trainF_lift_zero hψ
  -- the four pointers of the one run
  have hrun := fun s => fourCarrier_run e hPm hPm hPm hP (hGm ![-6144, 10240, 0])
    (hGm ![6144, 10240, 0]) (G₃ := triGate L Q k ![12288, 20480, 0]) (G₄ := stayGate L Q k)
    (scaledTrainF_periodic (16 / (10 * (Q : ℝ)))) (scaledTrainF_periodic (16 / (10 * (Q : ℝ))))
    (scaledTrainF_periodic (16 / (10 * (Q : ℝ)))) (scaledTrainF_periodic (50 / (8 * (Q : ℝ))))
    (contDiff_scaledTrainF (16 / (10 * (Q : ℝ)))) (contDiff_scaledTrainF (16 / (10 * (Q : ℝ))))
    (contDiff_scaledTrainF (16 / (10 * (Q : ℝ)))) (contDiff_scaledTrainF (50 / (8 * (Q : ℝ))))
    (outPairRay hk hQ hL) (backPairRay hk hQ hL) (backPairRay hk hQ hL) (stayPairRay hk hQ hL)
    (θ := ((((1 / 12 : ℝ) : CircleFibre)), (0 : AddCircle (1 : ℝ))))
    (ψ := ((((1 / 12 : ℝ) : CircleFibre)), (0 : AddCircle (1 : ℝ))))
    (χ := ((((1 / 12 : ℝ) : CircleFibre)), (0 : AddCircle (1 : ℝ))))
    (ξ := ((((1 / 12 : ℝ) : CircleFibre)), (0 : AddCircle (1 : ℝ)))) hψm hψm hψm hψ s
  obtain ⟨b1, b2, b3, b4⟩ := triangle_bounds_of_readings hQ0 hk0 hn hpq hqs hbA hbB hbB' hbC
  refine ⟨NA, NB, NB', NC, ?_, ?_, ?_, ?_, b1, b2, b3, b4⟩
  · exact (isTickCount_pointer_congr (π := fun x : EchoSigma (a * (b + 1) + b) => x.2)
      (π' := fun x : QuadSigma m => x.1.1.1.2) (γ' := triangleRun hk hQ hL e)
      (fun s _ _ => (keym ![-6144, 10240, 0]
          (Projectivization.mk ℂ _ (famMovDevice_ne_zero hk hQ hL)) s).trans
        (congrArg (fun x : QuadSigma m => x.1.1.1.2) (hrun s)).symm) NA).1 hNA
  · exact (isTickCount_pointer_congr (π := fun x : EchoSigma (a * (b + 1) + b) => x.2)
      (π' := fun x : QuadSigma m => x.1.1.2) (γ' := triangleRun hk hQ hL e)
      (fun s _ _ => (keym ![6144, 10240, 0]
          (Projectivization.mk ℂ _ (backDevice_ne_zero hk hQ hL)) s).trans
        (congrArg (fun x : QuadSigma m => x.1.1.2) (hrun s)).symm) NB).1 hNB
  · exact (isTickCount_pointer_congr (π := fun x : EchoSigma (a * (b + 1) + b) => x.2)
      (π' := fun x : QuadSigma m => x.1.2) (γ' := triangleRun hk hQ hL e)
      (fun s _ _ => (keym ![12288, 20480, 0]
          (Projectivization.mk ℂ _ (backDevice_ne_zero hk hQ hL)) s).trans
        (congrArg (fun x : QuadSigma m => x.1.2) (hrun s)).symm) NB').1 hNB'
  · exact (isTickCount_pointer_congr (π := fun x : EchoSigma (a * (1 + 1) + 1) => x.2)
      (π' := fun x : QuadSigma m => x.2) (γ' := triangleRun hk hQ hL e)
      (fun s _ _ => (key s).trans
        (congrArg (fun x : QuadSigma m => x.2) (hrun s)).symm) NC).1 hNC

end Run

end CSD.RecordLayer
