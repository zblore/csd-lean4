/-
Copyright (c) 2026 Zayn Blore. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zayn Blore
-/
module

public import CsdLean4.RecordLayer.SwiftClock
public import CsdLean4.RecordLayer.UnifiedTorusTwoClocks

/-!
# Four clocks of four rest energies as carriers of one run

**Category:** 7-SigmaLayer (the record layer). BACKLOG #447, RS10, tasks 2, 3 and 8, owed item
(c). No new assumption: the arena is the four-pointer arena of #381 and each coupling has the
form of UA-18.

`torus_two_rest_energies_agree` (UD-436) reads two clocks of rest energies in the ratio `2`,
each in its own run. Here four clocks are carriers of one flow: the family's moving clock (rest
energy `16κ/(3k)`), the heavy clock (`32κ/(3k)`), the swift clock (`6κ/k`, UD-443) and the
diagonal clock (`7κ/k`, UD-427), each with its messenger, eight carriers in one composite with
four gated pointers. On the fibre where the four profiles vanish, from a product ray, each
pointer turns as it does in its own flow (the method of UD-317 and UD-330).

* `fourPairRun`, ★★ `fourPair_tickCounts` — **four pairs of carriers and four pointers in one
  flow: the four tick counts of the separate flows are tick counts of the one flow line**;
* `famDevGate`, `famClockRay`, `fourClocksRun`;
* ★★★ `torus_four_clocks_one_run` — **in one flow line the four pointers have tick counts
  whose products with the rest tick are within `13 Q`, `13 Q`, `10 Q`, `18 Q` of `3072 Q k`,
  `3072 Q k`, `2304 Q k`, `2800 Q k`: the proper times of the four displacements. The two
  clocks on one displacement, of rest energies in the ratio `2`, agree within `26 Q`.**

## Exact scope

* **The same counts, by an identity of pointer angles.** Nothing new is estimated: on the
  fibre where the four profiles vanish no pointer acts on the carriers, the composite moves by
  the product of the eight uncoupled propagators, and each pointer's angle is that of its
  separate flow.
* **Eight carriers, each on its own copy of the lattice index.** The four messengers are four
  packets of one preparation (the family's fourth), not one packet; nothing couples one
  clock's pair to another's. What the clocks share is the labelling of the sites and the flow
  parameter.
* **Only the fibre where all four profiles vanish, and only product starts**: a null set, as
  in UD-317. Each count is read in its own window: within `3840 Q k/(32000 k)` of `3840 Q k`
  for the first three, within `3600 Q k/(40000 k)` of `3600 Q k` for the diagonal clock.
* **The swift clock's pointer has its own profile** `6/(5 Q)`; the other three have the
  family's `16/(10 Q)`. Flow times (UA-7).

References: `specs/future-work.md` (records to spacetime); `specs/BACKLOG.md` #447, #444;
`specs/unified-record-spacetime-plan.md` (UA-18, UD-317, UD-330, UD-345, UD-427, UD-436,
UD-443, UD-444); `RecordLayer/UnifiedTorusOneArena.lean` (`fourCarrierFlow`,
`fourCarrier_run`, `coincFlow_snd`, `isTickCount_pointer_congr`);
`RecordLayer/UnifiedTorusTwoClocks.lean` (`MovIdx`, `torus_moving_and_resting_counts`);
`RecordLayer/HeavyClock.lean` (`torus_two_rest_energies_agree`);
`RecordLayer/SwiftClock.lean` (`torus_swift_clock_reading`);
`RecordLayer/DiagonalClock.lean` (`torus_diagonal_clock_reading`).
-/

@[expose] public section

noncomputable section

open CSD.CV CSD.LF4 Projectivization Matrix.UnitaryGroup MeasureTheory NormedSpace Set
open scoped Manifold ContDiff Matrix Matrix.Norms.L2Operator LinearAlgebra.Projectivization
open scoped Topology Kronecker RealInnerProductSpace

namespace CSD.RecordLayer

/-! ### Four pairs of carriers in one flow -/

section FourPairs

variable {ι κ : Type*} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ] {a b n : ℕ}

/-- **The one run of four pairs of carriers**: pair `i` has the carriers `A_i`, `C_i`, the
observable `G_i` of the pair and a pointer of profile `c_i · trainF`, started at `(1/12, 0)`,
from the product ray of `p_i` and `q_i`. -/
def fourPairRun (e : ((ι × κ) × (ι × κ)) × ((ι × κ) × (ι × κ)) ≃ Fin (n + 1))
    (A₁ A₂ A₃ A₄ : Matrix ι ι ℂ) (C₁ C₂ C₃ C₄ : Matrix κ κ ℂ)
    (G₁ G₂ G₃ G₄ : Matrix (ι × κ) (ι × κ) ℂ) (c₁ c₂ c₃ c₄ : ℝ)
    (p₁ p₂ p₃ p₄ : GenArena ι) (q₁ q₂ q₃ q₄ : GenArena κ) (s : ℝ) : QuadSigma n :=
  fourCarrierFlow e (compositeH A₁ C₁) (compositeH A₂ C₂) (compositeH A₃ C₃) (compositeH A₄ C₄)
    G₁ G₂ G₃ G₄
    (scaledTrainF_periodic c₁) (scaledTrainF_periodic c₂) (scaledTrainF_periodic c₃)
    (scaledTrainF_periodic c₄) (contDiff_scaledTrainF c₁) (contDiff_scaledTrainF c₂)
    (contDiff_scaledTrainF c₃) (contDiff_scaledTrainF c₄) s
    ((((idxArenaEquiv e (prodRay (prodRay (prodRay p₁ q₁) (prodRay p₂ q₂))
            (prodRay (prodRay p₃ q₃) (prodRay p₄ q₄))),
          ((((1 / 12 : ℝ) : CircleFibre)), (0 : AddCircle (1 : ℝ)))),
        ((((1 / 12 : ℝ) : CircleFibre)), (0 : AddCircle (1 : ℝ)))),
      ((((1 / 12 : ℝ) : CircleFibre)), (0 : AddCircle (1 : ℝ)))),
     ((((1 / 12 : ℝ) : CircleFibre)), (0 : AddCircle (1 : ℝ))))

variable (e₁ : ι ≃ Fin (a + 1)) (e₂ : κ ≃ Fin (b + 1))
  (e : ((ι × κ) × (ι × κ)) × ((ι × κ) × (ι × κ)) ≃ Fin (n + 1))
  {A₁ A₂ A₃ A₄ : Matrix ι ι ℂ} {C₁ C₂ C₃ C₄ : Matrix κ κ ℂ}
  {G₁ G₂ G₃ G₄ : Matrix (ι × κ) (ι × κ) ℂ}

/-- The last pointer of one pair's own flow is the start turned by the pair's `freeShift`. -/
theorem coincFlow_scaled_snd {A : Matrix ι ι ℂ} {C : Matrix κ κ ℂ}
    {G : Matrix (ι × κ) (ι × κ) ℂ} (hA : A.IsHermitian) (hC : C.IsHermitian)
    (hG : G.IsHermitian) (c : ℝ) (p : GenArena ι) (q : GenArena κ) (s : ℝ) :
    (coincFlow e₁ e₂ A C 0 G trainF_periodic (scaledTrainF_periodic c) contDiff_trainF
        (contDiff_scaledTrainF c) s
        ((idxArenaEquiv (prodIdx e₁ e₂) (prodRay p q), arrivalFibre),
          ((((1 / 12 : ℝ) : CircleFibre)), (0 : AddCircle (1 : ℝ))))).2
      = pshift (freeShift (compositeH_isHermitian hA hC) G
          ((scaledTrainF_periodic c).deriv_periodic.lift 0) (prodRay p q) s)
          ((((1 / 12 : ℝ) : CircleFibre)), (0 : AddCircle (1 : ℝ))) :=
  coincFlow_snd _ _ hA hC Matrix.isHermitian_zero hG trainF_periodic
    (scaledTrainF_periodic c) contDiff_trainF (contDiff_scaledTrainF c) s _ _
    trainF_lift_zero (scaledTrainF_lift_zero c)

/-- ★★ **Four pairs of carriers and four pointers in one flow.** If each pair's own flow, from
its product ray on the fibre where its profiles vanish, has the tick count `N_i` at `t_i`, then
the four pointers of the one flow of the eight carriers have the tick counts `N_i` at `t_i`. -/
theorem fourPair_tickCounts (hA₁ : A₁.IsHermitian) (hA₂ : A₂.IsHermitian)
    (hA₃ : A₃.IsHermitian) (hA₄ : A₄.IsHermitian) (hC₁ : C₁.IsHermitian)
    (hC₂ : C₂.IsHermitian) (hC₃ : C₃.IsHermitian) (hC₄ : C₄.IsHermitian)
    (hG₁ : G₁.IsHermitian) (hG₂ : G₂.IsHermitian) (hG₃ : G₃.IsHermitian)
    (hG₄ : G₄.IsHermitian) (c₁ c₂ c₃ c₄ : ℝ) (p₁ p₂ p₃ p₄ : GenArena ι)
    (q₁ q₂ q₃ q₄ : GenArena κ) {t₁ t₂ t₃ t₄ : ℝ} {N₁ N₂ N₃ N₄ : ℕ}
    (h₁ : IsTickCount {x : EchoSigma (a * (b + 1) + b) | x.2 ∈ readyArc 2}
      {x : EchoSigma (a * (b + 1) + b) | x.2 ∈ displayArc}
      (fun s => coincFlow e₁ e₂ A₁ C₁ 0 G₁ trainF_periodic (scaledTrainF_periodic c₁)
        contDiff_trainF (contDiff_scaledTrainF c₁) s
        ((idxArenaEquiv (prodIdx e₁ e₂) (prodRay p₁ q₁), arrivalFibre),
          ((((1 / 12 : ℝ) : CircleFibre)), (0 : AddCircle (1 : ℝ))))) t₁ N₁)
    (h₂ : IsTickCount {x : EchoSigma (a * (b + 1) + b) | x.2 ∈ readyArc 2}
      {x : EchoSigma (a * (b + 1) + b) | x.2 ∈ displayArc}
      (fun s => coincFlow e₁ e₂ A₂ C₂ 0 G₂ trainF_periodic (scaledTrainF_periodic c₂)
        contDiff_trainF (contDiff_scaledTrainF c₂) s
        ((idxArenaEquiv (prodIdx e₁ e₂) (prodRay p₂ q₂), arrivalFibre),
          ((((1 / 12 : ℝ) : CircleFibre)), (0 : AddCircle (1 : ℝ))))) t₂ N₂)
    (h₃ : IsTickCount {x : EchoSigma (a * (b + 1) + b) | x.2 ∈ readyArc 2}
      {x : EchoSigma (a * (b + 1) + b) | x.2 ∈ displayArc}
      (fun s => coincFlow e₁ e₂ A₃ C₃ 0 G₃ trainF_periodic (scaledTrainF_periodic c₃)
        contDiff_trainF (contDiff_scaledTrainF c₃) s
        ((idxArenaEquiv (prodIdx e₁ e₂) (prodRay p₃ q₃), arrivalFibre),
          ((((1 / 12 : ℝ) : CircleFibre)), (0 : AddCircle (1 : ℝ))))) t₃ N₃)
    (h₄ : IsTickCount {x : EchoSigma (a * (b + 1) + b) | x.2 ∈ readyArc 2}
      {x : EchoSigma (a * (b + 1) + b) | x.2 ∈ displayArc}
      (fun s => coincFlow e₁ e₂ A₄ C₄ 0 G₄ trainF_periodic (scaledTrainF_periodic c₄)
        contDiff_trainF (contDiff_scaledTrainF c₄) s
        ((idxArenaEquiv (prodIdx e₁ e₂) (prodRay p₄ q₄), arrivalFibre),
          ((((1 / 12 : ℝ) : CircleFibre)), (0 : AddCircle (1 : ℝ))))) t₄ N₄) :
    IsTickCount {x : QuadSigma n | x.1.1.1.2 ∈ readyArc 2}
        {x : QuadSigma n | x.1.1.1.2 ∈ displayArc}
        (fourPairRun e A₁ A₂ A₃ A₄ C₁ C₂ C₃ C₄ G₁ G₂ G₃ G₄ c₁ c₂ c₃ c₄ p₁ p₂ p₃ p₄
          q₁ q₂ q₃ q₄) t₁ N₁
      ∧ IsTickCount {x : QuadSigma n | x.1.1.2 ∈ readyArc 2}
        {x : QuadSigma n | x.1.1.2 ∈ displayArc}
        (fourPairRun e A₁ A₂ A₃ A₄ C₁ C₂ C₃ C₄ G₁ G₂ G₃ G₄ c₁ c₂ c₃ c₄ p₁ p₂ p₃ p₄
          q₁ q₂ q₃ q₄) t₂ N₂
      ∧ IsTickCount {x : QuadSigma n | x.1.2 ∈ readyArc 2}
        {x : QuadSigma n | x.1.2 ∈ displayArc}
        (fourPairRun e A₁ A₂ A₃ A₄ C₁ C₂ C₃ C₄ G₁ G₂ G₃ G₄ c₁ c₂ c₃ c₄ p₁ p₂ p₃ p₄
          q₁ q₂ q₃ q₄) t₃ N₃
      ∧ IsTickCount {x : QuadSigma n | x.2 ∈ readyArc 2}
        {x : QuadSigma n | x.2 ∈ displayArc}
        (fourPairRun e A₁ A₂ A₃ A₄ C₁ C₂ C₃ C₄ G₁ G₂ G₃ G₄ c₁ c₂ c₃ c₄ p₁ p₂ p₃ p₄
          q₁ q₂ q₃ q₄) t₄ N₄ := by
  have hrun := fun s => fourCarrier_run e (compositeH_isHermitian hA₁ hC₁)
    (compositeH_isHermitian hA₂ hC₂) (compositeH_isHermitian hA₃ hC₃)
    (compositeH_isHermitian hA₄ hC₄) hG₁ hG₂ (G₃ := G₃) (G₄ := G₄)
    (scaledTrainF_periodic c₁) (scaledTrainF_periodic c₂) (scaledTrainF_periodic c₃)
    (scaledTrainF_periodic c₄) (contDiff_scaledTrainF c₁) (contDiff_scaledTrainF c₂)
    (contDiff_scaledTrainF c₃) (contDiff_scaledTrainF c₄)
    (prodRay p₁ q₁) (prodRay p₂ q₂) (prodRay p₃ q₃) (prodRay p₄ q₄)
    (θ := ((((1 / 12 : ℝ) : CircleFibre)), (0 : AddCircle (1 : ℝ))))
    (ψ := ((((1 / 12 : ℝ) : CircleFibre)), (0 : AddCircle (1 : ℝ))))
    (χ := ((((1 / 12 : ℝ) : CircleFibre)), (0 : AddCircle (1 : ℝ))))
    (ξ := ((((1 / 12 : ℝ) : CircleFibre)), (0 : AddCircle (1 : ℝ))))
    (scaledTrainF_lift_zero c₁) (scaledTrainF_lift_zero c₂) (scaledTrainF_lift_zero c₃)
    (scaledTrainF_lift_zero c₄) s
  refine ⟨?_, ?_, ?_, ?_⟩
  · exact (isTickCount_pointer_congr (π := fun x : EchoSigma (a * (b + 1) + b) => x.2)
      (π' := fun x : QuadSigma n => x.1.1.1.2)
      (γ' := fourPairRun e A₁ A₂ A₃ A₄ C₁ C₂ C₃ C₄ G₁ G₂ G₃ G₄ c₁ c₂ c₃ c₄ p₁ p₂ p₃ p₄
        q₁ q₂ q₃ q₄)
      (fun s _ _ => (coincFlow_scaled_snd e₁ e₂ hA₁ hC₁ hG₁ c₁ p₁ q₁ s).trans
        (congrArg (fun x : QuadSigma n => x.1.1.1.2) (hrun s)).symm) N₁).1 h₁
  · exact (isTickCount_pointer_congr (π := fun x : EchoSigma (a * (b + 1) + b) => x.2)
      (π' := fun x : QuadSigma n => x.1.1.2)
      (γ' := fourPairRun e A₁ A₂ A₃ A₄ C₁ C₂ C₃ C₄ G₁ G₂ G₃ G₄ c₁ c₂ c₃ c₄ p₁ p₂ p₃ p₄
        q₁ q₂ q₃ q₄)
      (fun s _ _ => (coincFlow_scaled_snd e₁ e₂ hA₂ hC₂ hG₂ c₂ p₂ q₂ s).trans
        (congrArg (fun x : QuadSigma n => x.1.1.2) (hrun s)).symm) N₂).1 h₂
  · exact (isTickCount_pointer_congr (π := fun x : EchoSigma (a * (b + 1) + b) => x.2)
      (π' := fun x : QuadSigma n => x.1.2)
      (γ' := fourPairRun e A₁ A₂ A₃ A₄ C₁ C₂ C₃ C₄ G₁ G₂ G₃ G₄ c₁ c₂ c₃ c₄ p₁ p₂ p₃ p₄
        q₁ q₂ q₃ q₄)
      (fun s _ _ => (coincFlow_scaled_snd e₁ e₂ hA₃ hC₃ hG₃ c₃ p₃ q₃ s).trans
        (congrArg (fun x : QuadSigma n => x.1.2) (hrun s)).symm) N₃).1 h₃
  · exact (isTickCount_pointer_congr (π := fun x : EchoSigma (a * (b + 1) + b) => x.2)
      (π' := fun x : QuadSigma n => x.2)
      (γ' := fourPairRun e A₁ A₂ A₃ A₄ C₁ C₂ C₃ C₄ G₁ G₂ G₃ G₄ c₁ c₂ c₃ c₄ p₁ p₂ p₃ p₄
        q₁ q₂ q₃ q₄)
      (fun s _ _ => (coincFlow_scaled_snd e₁ e₂ hA₄ hC₄ hG₄ c₄ p₄ q₄ s).trans
        (congrArg (fun x : QuadSigma n => x.2) (hrun s)).symm) N₄).1 h₄

end FourPairs

/-! ### Four clocks of the family in one run -/

section Run

variable {L : ℕ} [NeZero L]

/-- The gate of a clock of the family started at `Q k · cv`: "the messenger is not within
`π/(20000 k)` of the device's site on every axis", times the level swap. -/
def famDevGate (L : ℕ) [NeZero L] (Q k : ℕ) (cv : Fin 3 → ℤ) :
    Matrix (MovIdx L) (MovIdx L) ℂ :=
  gateOp (Prod.fst : (Fin 3 → ZMod L) × (Fin 2 × Fin 2) → Fin 3 → ZMod L)
    (shiftedDeviceSiteD (S := Fin 2 × Fin 2) (famMovSite L Q k cv))
    (fun k' k'' => ¬ torusNear L (fun _ => Real.pi / (20000 * k)) k' k'')
    (levelSwap ((Fin 3 → ZMod L) × (Fin 2 × Fin 2)))

theorem famDevGate_isHermitian (Q k : ℕ) (cv : Fin 3 → ℤ) :
    (famDevGate L Q k cv).IsHermitian :=
  gateOp_isHermitian _ _ _ (levelSwap_isHermitian _) (fun i j hij => by
    have h1 : i.1 ≠ j.1 := fun h => hij (by simp only [shiftedDeviceSiteD, h])
    simp [levelSwap, h1])

/-- The start of a family clock of lower rest energy `μd` and window `lod`. -/
def famClockRay {Q k : ℕ} (hk : 1 ≤ k) (hQ : 10 ^ 40 * k ^ 8 ≤ Q) (hL : L = 65536 * Q * k)
    {μd : ℝ} (hμ : 0 < μd) (lod : Fin 3 → ℤ) :
    GenArena (((Fin 3 → ZMod L) × (Fin 2 × Fin 2)) × Fin 2) :=
  Projectivization.mk ℂ _ (famDevice_ne_zero hk hQ hL hμ lod)

/-- **The one run of four clocks**: the family's moving clock, the heavy clock, the swift clock
and the clock along the face diagonal `dg`, each with a packet of the family's fourth
messenger, eight carriers in one composite with four gated pointers. -/
def fourClocksRun {Q k : ℕ} (hk : 1 ≤ k) (hQ : 10 ^ 40 * k ^ 8 ≤ Q) (hL : L = 65536 * Q * k)
    (dg : Fin 3 → ℤ) {n : ℕ}
    (e : (MovIdx L × MovIdx L) × (MovIdx L × MovIdx L) ≃ Fin (n + 1)) (s : ℝ) : QuadSigma n :=
  fourPairRun e
    (latticeDiracHam (L := L) (fun i : Fin 3 => pauli 0 ⊗ₖ pauli i)
      (pauli 2 ⊗ₖ (1 : Matrix (Fin 2) (Fin 2) ℂ)) 2 (famMu k))
    (latticeDiracHam (L := L) (fun i : Fin 3 => pauli 0 ⊗ₖ pauli i)
      (pauli 2 ⊗ₖ (1 : Matrix (Fin 2) (Fin 2) ℂ)) 2 (famMu k))
    (latticeDiracHam (L := L) (fun i : Fin 3 => pauli 0 ⊗ₖ pauli i)
      (pauli 2 ⊗ₖ (1 : Matrix (Fin 2) (Fin 2) ℂ)) 2 (famMu k))
    (latticeDiracHam (L := L) (fun i : Fin 3 => pauli 0 ⊗ₖ pauli i)
      (pauli 2 ⊗ₖ (1 : Matrix (Fin 2) (Fin 2) ℂ)) 2 (famMu k))
    (deviceHamD (L := L) (fun i : Fin 3 => pauli 0 ⊗ₖ pauli i)
      (pauli 2 ⊗ₖ (1 : Matrix (Fin 2) (Fin 2) ℂ)) 2 (famMovMu k) (famMovMu k + 16 / (Q : ℝ)))
    (deviceHamD (L := L) (fun i : Fin 3 => pauli 0 ⊗ₖ pauli i)
      (pauli 2 ⊗ₖ (1 : Matrix (Fin 2) (Fin 2) ℂ)) 2 (heavyMu k) (heavyMu k + 16 / (Q : ℝ)))
    (deviceHamD (L := L) (fun i : Fin 3 => pauli 0 ⊗ₖ pauli i)
      (pauli 2 ⊗ₖ (1 : Matrix (Fin 2) (Fin 2) ℂ)) 2 (swiftMu k) (swiftMu k + 16 / (Q : ℝ)))
    (deviceHamD (L := L) (fun i : Fin 3 => pauli 0 ⊗ₖ pauli i)
      (pauli 2 ⊗ₖ (1 : Matrix (Fin 2) (Fin 2) ℂ)) 2 (diagMu k) (diagMu k + 16 / (Q : ℝ)))
    (famDevGate L Q k heavyStart) (famDevGate L Q k heavyStart) (famDevGate L Q k swiftStart)
    (famDevGate L Q k (diagStart dg))
    (16 / (10 * (Q : ℝ))) (16 / (10 * (Q : ℝ))) (2 * (3 / 5) / (Q : ℝ)) (16 / (10 * (Q : ℝ)))
    (Projectivization.mk ℂ _ (famPacket_ne_zero hk hQ hL 3))
    (Projectivization.mk ℂ _ (famPacket_ne_zero hk hQ hL 3))
    (Projectivization.mk ℂ _ (famPacket_ne_zero hk hQ hL 3))
    (Projectivization.mk ℂ _ (famPacket_ne_zero hk hQ hL 3))
    (Projectivization.mk ℂ _ (famMovDevice_ne_zero hk hQ hL))
    (famClockRay hk hQ hL (heavyMu_pos hk) (heavyLo Q))
    (famClockRay hk hQ hL (swiftMu_pos hk) (heavyLo Q))
    (famClockRay hk hQ hL (diagMu_pos hk) (diagLo Q dg)) s

set_option maxHeartbeats 1600000 in
/-- ★★★ **Four clocks of four rest energies in one run.** The lattice `L = 65536 Q k`,
`Q ≥ 10⁴⁰ k⁸`. In the one flow `fourClocksRun` the family's moving clock, the heavy clock and
the swift clock are read at times within `3840 Q k/(32000 k)` of `3840 Q k`, and the clock
along a face diagonal within `3600 Q k/(40000 k)` of `3600 Q k`. The four pointers of that one
flow line have tick counts whose products with the rest tick `2π/(16/Q)` are within `13 Q`,
`13 Q`, `10 Q`, `18 Q` of `3072 Q k`, `3072 Q k`, `2304 Q k`, `2800 Q k`; the first two, of
rest energies in the ratio `2` on one displacement, differ by at most `26 Q`. -/
theorem torus_four_clocks_one_run {Q k : ℕ} (hk : 1 ≤ k) (hQ : 10 ^ 40 * k ^ 8 ≤ Q)
    (hL : L = 65536 * Q * k) {dg : Fin 3 → ℤ} (hdg : IsFaceDiagonal dg) {n : ℕ}
    (e : (MovIdx L × MovIdx L) × (MovIdx L × MovIdx L) ≃ Fin (n + 1)) {t t₃ t₄ : ℝ}
    (ht1 : (3840 : ℝ) * Q * k - 3840 * Q * k / (32000 * k) ≤ t)
    (ht2 : t ≤ (3840 : ℝ) * Q * k + 3840 * Q * k / (32000 * k))
    (ht31 : (3840 : ℝ) * Q * k - 3840 * Q * k / (32000 * k) ≤ t₃)
    (ht32 : t₃ ≤ (3840 : ℝ) * Q * k + 3840 * Q * k / (32000 * k))
    (ht41 : (3600 : ℝ) * Q * k - 3600 * Q * k / (40000 * k) ≤ t₄)
    (ht42 : t₄ ≤ (3600 : ℝ) * Q * k + 3600 * Q * k / (40000 * k)) :
    ∃ N₁ N₂ N₃ N₄ : ℕ,
      IsTickCount {x : QuadSigma n | x.1.1.1.2 ∈ readyArc 2}
          {x : QuadSigma n | x.1.1.1.2 ∈ displayArc} (fourClocksRun hk hQ hL dg e) t N₁
        ∧ IsTickCount {x : QuadSigma n | x.1.1.2 ∈ readyArc 2}
          {x : QuadSigma n | x.1.1.2 ∈ displayArc} (fourClocksRun hk hQ hL dg e) t N₂
        ∧ IsTickCount {x : QuadSigma n | x.1.2 ∈ readyArc 2}
          {x : QuadSigma n | x.1.2 ∈ displayArc} (fourClocksRun hk hQ hL dg e) t₃ N₃
        ∧ IsTickCount {x : QuadSigma n | x.2 ∈ readyArc 2}
          {x : QuadSigma n | x.2 ∈ displayArc} (fourClocksRun hk hQ hL dg e) t₄ N₄
        ∧ |(N₁ : ℝ) * (2 * Real.pi / (16 / (Q : ℝ))) - 3072 * Q * k| ≤ 13 * Q
        ∧ |(N₂ : ℝ) * (2 * Real.pi / (16 / (Q : ℝ))) - 3072 * Q * k| ≤ 13 * Q
        ∧ |(N₃ : ℝ) * (2 * Real.pi / (16 / (Q : ℝ))) - 2304 * Q * k| ≤ 10 * Q
        ∧ |(N₄ : ℝ) * (2 * Real.pi / (16 / (Q : ℝ))) - 2800 * Q * k| ≤ 18 * Q
        ∧ |(N₁ : ℝ) * (2 * Real.pi / (16 / (Q : ℝ)))
            - (N₂ : ℝ) * (2 * Real.pi / (16 / (Q : ℝ)))| ≤ 26 * Q := by
  obtain ⟨a, ha⟩ := Nat.exists_eq_succ_of_ne_zero
    (Fintype.card_ne_zero (α := (Fin 3 → ZMod L) × (Fin 2 × Fin 2)))
  obtain ⟨b, hb⟩ := Nat.exists_eq_succ_of_ne_zero
    (Fintype.card_ne_zero (α := ((Fin 3 → ZMod L) × (Fin 2 × Fin 2)) × Fin 2))
  obtain ⟨N₁, N₂, hN₁, hN₂, c₁, c₂, c₁₂⟩ := torus_two_rest_energies_agree (a := a) (b := b)
    hk hQ hL (Fintype.equivFinOfCardEq ha) (Fintype.equivFinOfCardEq hb) ht1 ht2
  obtain ⟨N₃, hN₃, c₃⟩ := torus_swift_clock_reading (a := a) (b := b) hk hQ hL
    (Fintype.equivFinOfCardEq ha) (Fintype.equivFinOfCardEq hb) ht31 ht32
  obtain ⟨N₄, hN₄, c₄, -⟩ := torus_diagonal_clock_reading (a := a) (b := b) hk hQ hL hdg
    (Fintype.equivFinOfCardEq ha) (Fintype.equivFinOfCardEq hb) ht41 ht42
  have hD := latticeDiracHam_isHermitian (L := L) cliffordThree 2 (famMu k)
  have hDev : ∀ μ : ℝ, (deviceHamD (L := L) (fun i : Fin 3 => pauli 0 ⊗ₖ pauli i)
      (pauli 2 ⊗ₖ (1 : Matrix (Fin 2) (Fin 2) ℂ)) 2 μ (μ + 16 / (Q : ℝ))).IsHermitian :=
    fun μ => deviceHamD_isHermitian (L := L) cliffordThree 2 μ (μ + 16 / (Q : ℝ))
  obtain ⟨k₁, k₂, k₃, k₄⟩ := fourPair_tickCounts (Fintype.equivFinOfCardEq ha)
    (Fintype.equivFinOfCardEq hb) e hD hD hD hD (hDev _) (hDev _) (hDev _) (hDev _)
    (famDevGate_isHermitian Q k heavyStart) (famDevGate_isHermitian Q k heavyStart)
    (famDevGate_isHermitian Q k swiftStart) (famDevGate_isHermitian Q k (diagStart dg))
    (16 / (10 * (Q : ℝ))) (16 / (10 * (Q : ℝ))) (2 * (3 / 5) / (Q : ℝ)) (16 / (10 * (Q : ℝ)))
    (Projectivization.mk ℂ _ (famPacket_ne_zero hk hQ hL 3))
    (Projectivization.mk ℂ _ (famPacket_ne_zero hk hQ hL 3))
    (Projectivization.mk ℂ _ (famPacket_ne_zero hk hQ hL 3))
    (Projectivization.mk ℂ _ (famPacket_ne_zero hk hQ hL 3))
    (Projectivization.mk ℂ _ (famMovDevice_ne_zero hk hQ hL))
    (famClockRay hk hQ hL (heavyMu_pos hk) (heavyLo Q))
    (famClockRay hk hQ hL (swiftMu_pos hk) (heavyLo Q))
    (famClockRay hk hQ hL (diagMu_pos hk) (diagLo Q dg)) hN₁ hN₂ hN₃ hN₄
  exact ⟨N₁, N₂, N₃, N₄, k₁, k₂, k₃, k₄, c₁, c₂, c₃, c₄, c₁₂⟩

end Run

end CSD.RecordLayer

end
