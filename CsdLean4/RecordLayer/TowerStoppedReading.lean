/-
Copyright (c) 2026 Zayn Blore. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zayn Blore
-/
module

public import CsdLean4.RecordLayer.RecordStoppedReading
public import CsdLean4.RecordLayer.TowerRecordDynamics
public import CsdLean4.RecordLayer.StarCarrier

/-!
# A record-stopped reading on a carrier with many gated pointers

**Category:** 7-SigmaLayer (the record layer). The author's programme "Completion of emergent
spacetime and resolution of locality" (2026-12-27), SP3, task 7; BACKLOG #448 block (6),
item (f); `specs/operational-spacetime-architecture.md` §10. No new assumption.

The energy of a carrier with gated pointers (`LF4/TowerAllCoupled.lean`) has no term between
pointers. The arenas in which a record controls a later reading
(`RecordLayer/RecordStoppedReading.lean`) have one: the reading pointer's observable is
multiplied by a window of the detector pointer's moving angle. Here that term is added to a
carrier with any number of gated pointers. The last gated pointer is the detector's; one more
torus is the reading pointer's, with the energy term `w(χ₁) · (−2⟨M⟩) · h₃(ψ₂)`, `χ₁` the
detector pointer's moving angle and `w = arcWindow (4/25) (1/10) (1/24)`.

* `stopWindowObs`, `contMDiff_stopWindowObs`, `stopTowerEnergy`, `contMDiff_stopTowerEnergy`,
  `stopTowerRun` — the energy and its Hamiltonian flow on `Tower N (n + 1) × T²`, which is
  `Tower N (n + 2)`;
* `stopTowerRun_fst`, `stopTowerRun_snd` — on a fibre where the reading pointer's profile
  vanishes the gated pointers run as without it;
* ★★ `stopTowerRun_pointer`, `stopTowerRun_reading` — **on the fibre where every profile
  vanishes: each gated pointer is displaced by `freeShift` of its observable, and the reading
  pointer by `−c₃ ∫ w(r₀ + d(u)) (−2⟨M⟩(u)) du`, `d` the detector pointer's displacement**;
* `stopStart_detector`, `stopStart_reading` — the same two formulas for the arena of two
  carriers of `record_stops_reading`, from its prepared start;
* `StopTowerFacts`;
* ★★★ `stopTower_facts_of_stopFacts` — **if the detector's and the reading's observables have,
  along the carrier's uncoupled orbit, the expectations they have for two carriers alone, the
  three recorded facts of the two carriers' stopped reading are tick counts of the run with
  all the gated pointers.**

## Exact scope

* **One energy**, `stopTowerEnergy`: the all-coupled energy of the gated pointers plus the
  windowed term. The run is its Hamiltonian flow for the tower's symplectic form.
* **The fibre where every profile vanishes**, a null set: there no pointer acts back on the
  carrier and the detector pointer's conserved angle does not move. Off it nothing is proved
  here; `record_stops_reading` has an open set of starts for the two carriers alone, by
  continuity.
* **The reading pointer is gated by the last gated pointer only.** No pointer reads a count.

References: `specs/future-work.md` (records to spacetime); `specs/BACKLOG.md` #448, #447;
`specs/operational-spacetime-architecture.md` (§10);
`specs/unified-record-spacetime-plan.md` (UA-20, UA-22, UD-520, UD-534);
`LF4/PointerStep.lean` (`hamiltonianFlow_stepEnergy`, `hamiltonianFlow_congr`);
`LF4/TowerAllCoupled.lean` (`allCoupledEnergy`); `RecordLayer/TowerRun.lean`
(`towerGatedRun`, `towerGatedRun_carrier`); `RecordLayer/StarCarrier.lean`
(`towerGatedRun_pointer_of_lift_eq_zero`, `isTickCount_congr_proj`);
`RecordLayer/RecordStoppedReading.lean` (`record_stops_reading`, `stopStart`, `StopFacts`);
`RecordLayer/UnifiedReleasedStamp.lean` (`stampFlow_snd`,
`stampFlow_fst_snd_of_lift_eq_zero`); `RecordLayer/TorusRecordStopsClock.lean`
(`stampShift_sector_of_lift_eq_zero`).
-/

@[expose] public section

noncomputable section

open CSD.SigmaLayer
open CSD.CV CSD.LF4 CSD.LF2 Projectivization Matrix.UnitaryGroup MeasureTheory NormedSpace Set
open scoped Manifold ContDiff Matrix Matrix.Norms.L2Operator LinearAlgebra.Projectivization
open scoped Topology Kronecker RealInnerProductSpace

namespace CSD.RecordLayer

section StopTower

variable {ν : Type*} {N : ℕ} (e : ν ≃ Fin (N + 1))
  (H : Matrix ν ν ℂ) (G : ℕ → Matrix ν ν ℂ) (cs : ℕ → ℝ) (M : Matrix ν ν ℂ) (c₃ : ℝ) (n : ℕ)

/-- **The reading pointer's observable**: the window of the last gated pointer's moving angle
times `−2⟨M⟩` of the carrier. -/
def stopWindowObs (y : Tower N (n + 1)) : ℝ :=
  torusWindow (arcWindow_periodic (4 / 25) (1 / 10) (1 / 24)) (y : Tower N n × KTorus).2
    * carrierEnergy (Matrix.reindex e e M) (n + 1) y

theorem contMDiff_stopWindowObs :
    ContMDiff 𝓘(ℝ, TModel N (n + 1)) 𝓘(ℝ, ℝ) ∞ (stopWindowObs e M n) :=
  ((contMDiff_torusWindow (arcWindow_periodic (4 / 25) (1 / 10) (1 / 24))
      (contDiff_arcWindow (4 / 25) (1 / 10) (1 / 24))).comp
    (Prod.contMDiff_snd_self (E := TModel N n) (F := ℝ × ℝ) (M := Tower N n)
      (N := KTorus))).mul
    (contMDiff_carrierEnergy (Matrix.reindex e e M) (n + 1))

/-- **The energy**: the all-coupled energy of the `n + 2` gated pointers plus the reading
pointer's term. -/
def stopTowerEnergy : Tower N (n + 1) × KTorus → ℝ :=
  stepEnergy
    (allCoupledEnergy (Matrix.reindex e e H) (fun j => Matrix.reindex e e (G j))
      (fun j => scaledTrainF_periodic (cs j)) (n + 1))
    (stopWindowObs e M n) (scaledTrainF_periodic c₃)

theorem contMDiff_stopTowerEnergy :
    ContMDiff 𝓘(ℝ, TModel N (n + 1) × (ℝ × ℝ)) 𝓘(ℝ, ℝ) ∞ (stopTowerEnergy e H G cs M c₃ n) :=
  contMDiff_stepEnergy
    (contMDiff_allCoupledEnergy (Matrix.reindex e e H) (fun j => Matrix.reindex e e (G j))
      (fun j => scaledTrainF_periodic (cs j)) (fun j => contDiff_scaledTrainF (cs j)) (n + 1))
    (contMDiff_stopWindowObs e M n) (scaledTrainF_periodic c₃) (contDiff_scaledTrainF c₃)

variable [Fintype ν]

/-- **The run**: the Hamiltonian flow of `stopTowerEnergy` from the carrier's ray `P`, the
gated pointers at `θ` and the reading pointer at `ψ`. -/
def stopTowerRun (P : GenArena ν) (θ : ℕ → KTorus) (ψ : KTorus) (t : ℝ) :
    Tower N (n + 1) × KTorus :=
  (stepForm_isSymplectic (towerForm_isSymplectic N (n + 1))).hamiltonianFlow
    (contMDiff_stopTowerEnergy e H G cs M c₃ n) t
    (gatedStart N (n + 1) (idxArenaEquiv e P) θ, ψ)

variable {H G M}

/-- On a fibre where the reading pointer's profile vanishes, the base flow is the gated
pointers' own. -/
theorem stopTower_base (P : GenArena ν) (θ : ℕ → KTorus) {ψ : KTorus}
    (hψ : (scaledTrainF_periodic c₃).lift ψ.2 = 0) (u : ℝ) :
    (towerForm_isSymplectic N (n + 1)).hamiltonianFlow
        (contMDiff_add_const_smul
          (contMDiff_allCoupledEnergy (Matrix.reindex e e H)
            (fun j => Matrix.reindex e e (G j)) (fun j => scaledTrainF_periodic (cs j))
            (fun j => contDiff_scaledTrainF (cs j)) (n + 1))
          (contMDiff_stopWindowObs e M n) ((scaledTrainF_periodic c₃).lift ψ.2)) u
        (gatedStart N (n + 1) (idxArenaEquiv e P) θ)
      = towerGatedRun e H G (fun j => scaledTrainF_periodic (cs j))
          (fun j => contDiff_scaledTrainF (cs j)) (n + 1) P θ u :=
  congrFun (congrFun (hamiltonianFlow_congr (towerForm_isSymplectic N (n + 1))
    (by rw [hψ, zero_smul, add_zero]) _
    (contMDiff_allCoupledEnergy (Matrix.reindex e e H) (fun j => Matrix.reindex e e (G j))
      (fun j => scaledTrainF_periodic (cs j)) (fun j => contDiff_scaledTrainF (cs j))
      (n + 1))) u) _

/-- **The gated pointers run as without the reading pointer**, on a fibre where its profile
vanishes. -/
theorem stopTowerRun_fst (P : GenArena ν) (θ : ℕ → KTorus) {ψ : KTorus}
    (hψ : (scaledTrainF_periodic c₃).lift ψ.2 = 0) (t : ℝ) :
    (stopTowerRun e H G cs M c₃ n P θ ψ t).1
      = towerGatedRun e H G (fun j => scaledTrainF_periodic (cs j))
          (fun j => contDiff_scaledTrainF (cs j)) (n + 1) P θ t := by
  unfold stopTowerRun
  rw [show (stepForm_isSymplectic (towerForm_isSymplectic N (n + 1))).hamiltonianFlow
      (contMDiff_stopTowerEnergy e H G cs M c₃ n) t
      (gatedStart N (n + 1) (idxArenaEquiv e P) θ, ψ) = _ from
    hamiltonianFlow_stepEnergy (towerForm_isSymplectic N (n + 1))
      (contMDiff_allCoupledEnergy (Matrix.reindex e e H) (fun j => Matrix.reindex e e (G j))
        (fun j => scaledTrainF_periodic (cs j)) (fun j => contDiff_scaledTrainF (cs j)) (n + 1))
      (contMDiff_stopWindowObs e M n) (scaledTrainF_periodic c₃) (contDiff_scaledTrainF c₃) t
      _ ψ]
  exact stopTower_base e cs c₃ n P θ hψ t

/-- **The reading pointer**, on a fibre where its profile vanishes: its start moved by
`h₃'(ψ₂)` times the accumulated windowed observable along the gated pointers' own run. -/
theorem stopTowerRun_snd (P : GenArena ν) (θ : ℕ → KTorus) {ψ : KTorus}
    (hψ : (scaledTrainF_periodic c₃).lift ψ.2 = 0) (t : ℝ) :
    (stopTowerRun e H G cs M c₃ n P θ ψ t).2
      = pshift ((scaledTrainF_periodic c₃).deriv_periodic.lift ψ.2 * ∫ u in (0 : ℝ)..t,
          stopWindowObs e M n (towerGatedRun e H G (fun j => scaledTrainF_periodic (cs j))
            (fun j => contDiff_scaledTrainF (cs j)) (n + 1) P θ u)) ψ := by
  unfold stopTowerRun
  rw [show (stepForm_isSymplectic (towerForm_isSymplectic N (n + 1))).hamiltonianFlow
      (contMDiff_stopTowerEnergy e H G cs M c₃ n) t
      (gatedStart N (n + 1) (idxArenaEquiv e P) θ, ψ) = _ from
    hamiltonianFlow_stepEnergy (towerForm_isSymplectic N (n + 1))
      (contMDiff_allCoupledEnergy (Matrix.reindex e e H) (fun j => Matrix.reindex e e (G j))
        (fun j => scaledTrainF_periodic (cs j)) (fun j => contDiff_scaledTrainF (cs j)) (n + 1))
      (contMDiff_stopWindowObs e M n) (scaledTrainF_periodic c₃) (contDiff_scaledTrainF c₃) t
      _ ψ]
  simp only [stopTower_base e cs c₃ n P θ hψ]
  rfl

variable [DecidableEq ν]

/-- The expectation along the uncoupled orbit depends on the matrix, not on the proof that it
is Hermitian. -/
theorem arenaObs_kick_congr_matrix {H' : Matrix ν ν ℂ} (h : H = H') (hH : H.IsHermitian)
    (hH' : H'.IsHermitian) (X : Matrix ν ν ℂ) (P : GenArena ν) (u : ℝ) :
    arenaObs X (arenaKick (idxFreeU hH u) P) = arenaObs X (arenaKick (idxFreeU hH' u) P) := by
  subst h
  rfl

variable (hH : H.IsHermitian) (hG : ∀ j, (G j).IsHermitian) (P : GenArena ν)
  (θ : ℕ → KTorus) (hθ : ∀ j, (θ j).2 = 0)

include hH hG hθ

/-- ★★ **Each gated pointer, on the fibre where every profile vanishes**: its start moved by
`freeShift` of its observable along the carrier's uncoupled orbit. -/
theorem stopTowerRun_pointer {ψ : KTorus} (hψ : (scaledTrainF_periodic c₃).lift ψ.2 = 0)
    (t : ℝ) (j : Fin (n + 1 + 1)) :
    towerPointers N (n + 1) (stopTowerRun e H G cs M c₃ n P θ ψ t).1 j
      = pshift (freeShift hH (G j) (-(cs j)) P t) (θ j) := by
  rw [stopTowerRun_fst e cs c₃ n P θ hψ t,
    towerGatedRun_pointer_of_lift_eq_zero e hH hG (fun j => scaledTrainF_periodic (cs j))
      (fun j => contDiff_scaledTrainF (cs j)) (n + 1) P θ
      (fun j => by rw [hθ j]; exact scaledTrainF_lift_zero (cs j)) t j, hθ j,
    scaledTrainF_deriv_lift_zero]

/-- The reading pointer's observable along the run, on the fibre where every profile
vanishes. -/
theorem stopWindowObs_run {r₀ : ℝ} (hr : (θ (n + 1)).1 = (r₀ : AddCircle (1 : ℝ))) (u : ℝ) :
    stopWindowObs e M n (towerGatedRun e H G (fun j => scaledTrainF_periodic (cs j))
        (fun j => contDiff_scaledTrainF (cs j)) (n + 1) P θ u)
      = arcWindow (4 / 25) (1 / 10) (1 / 24)
          (r₀ + freeShift hH (G (n + 1)) (-(cs (n + 1))) P u)
        * (-2 * arenaObs M (arenaKick (idxFreeU hH u) P)) := by
  have h0 : ∀ j, (scaledTrainF_periodic (cs j)).lift (θ j).2 = 0 := fun j => by
    rw [hθ j]
    exact scaledTrainF_lift_zero (cs j)
  have eH : fibreHn H G (fun j => (scaledTrainF_periodic (cs j)).lift (θ j).2) (n + 1) = H := by
    rw [funext h0]
    simp [fibreHn]
  have hF : (fibreHn H G (fun j => (scaledTrainF_periodic (cs j)).lift (θ j).2)
      (n + 1)).IsHermitian := by
    rw [eH]
    exact hH
  have hp := towerGatedRun_pointer_of_lift_eq_zero e hH hG
    (fun j => scaledTrainF_periodic (cs j)) (fun j => contDiff_scaledTrainF (cs j)) (n + 1) P θ
    h0 u (Fin.last (n + 1))
  rw [towerPointers_last, Fin.val_last, hθ (n + 1), scaledTrainF_deriv_lift_zero] at hp
  have hcar := towerGatedRun_carrier e hH hG (fun j => scaledTrainF_periodic (cs j))
    (fun j => contDiff_scaledTrainF (cs j)) (n + 1) P θ hF u
  unfold stopWindowObs carrierEnergy
  rw [hp, hcar, schrodingerHamiltonian_reindex, arenaObs_kick_congr_matrix eH hF hH]
  show (arcWindow_periodic (4 / 25) (1 / 10) (1 / 24)).lift
      ((θ (n + 1)).1 + ((freeShift hH (G (n + 1)) (-(cs (n + 1))) P u : ℝ)
        : AddCircle (1 : ℝ))) * _ = _
  rw [hr, ← AddCircle.coe_add, Function.Periodic.lift_coe]

/-- ★★ **The reading pointer, on the fibre where every profile vanishes**: its start moved by
`−c₃ ∫₀ᵗ w(r₀ + d(u)) (−2⟨M⟩(u)) du`, `d` the detector pointer's displacement and `⟨M⟩` read
along the carrier's uncoupled orbit. -/
theorem stopTowerRun_reading {ψ : KTorus} (hψ : ψ.2 = 0) {r₀ : ℝ}
    (hr : (θ (n + 1)).1 = (r₀ : AddCircle (1 : ℝ))) (t : ℝ) :
    (stopTowerRun e H G cs M c₃ n P θ ψ t).2
      = pshift (-c₃ * ∫ u in (0 : ℝ)..t,
          arcWindow (4 / 25) (1 / 10) (1 / 24)
              (r₀ + freeShift hH (G (n + 1)) (-(cs (n + 1))) P u)
            * (-2 * arenaObs M (arenaKick (idxFreeU hH u) P))) ψ := by
  rw [stopTowerRun_snd e cs c₃ n P θ (by rw [hψ]; exact scaledTrainF_lift_zero c₃) t, hψ,
    scaledTrainF_deriv_lift_zero]
  simp only [stopWindowObs_run e cs n hH hG P θ hθ hr]

end StopTower

/-! ### The two carriers' arena, from its prepared start -/

section StopStart

variable {ι κ : Type*} {N₀ : ℕ}
  (e₀ : ι × κ ≃ Fin (N₀ + 1)) (A G₀ M₀ : Matrix (ι × κ) (ι × κ) ℂ) (g c₃ : ℝ)

/-- **The flow of the two carriers' arena** of `stopReadout`: two carriers with the energy
`A`, a detector pointer on `G₀` and a reading pointer on `M₀` through the window. -/
abbrev stopFlow (t : ℝ) : TriSigma N₀ → TriSigma N₀ :=
  stampFlow
    (contMDiff_sectorEnergy (contMDiff_schrodingerHamiltonian (m := ∞)
      (Matrix.reindex e₀ e₀ A)))
    (contMDiff_sectorEnergy (contMDiff_schrodingerHamiltonian (m := ∞)
      (Matrix.reindex e₀ e₀ G₀)))
    (contMDiff_sectorEnergy (contMDiff_schrodingerHamiltonian (m := ∞)
      (Matrix.reindex e₀ e₀ M₀)))
    (scaledTrainF_periodic g) (contDiff_scaledTrainF g)
    (scaledTrainF_periodic c₃) (contDiff_scaledTrainF c₃)
    (arcWindow_periodic (4 / 25) (1 / 10) (1 / 24)) (contDiff_arcWindow (4 / 25) (1 / 10) (1 / 24))
    t

variable [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]

variable {A} (hA : A.IsHermitian) (P₀ : GenArena (ι × κ))

/-- The detector pointer's displacement in the two carriers' arena, from the prepared
start. -/
theorem stopStart_stepShift (u : ℝ) :
    stepShift
        (contMDiff_sectorEnergy (contMDiff_schrodingerHamiltonian (m := ∞)
          (Matrix.reindex e₀ e₀ A)))
        (contMDiff_sectorEnergy (contMDiff_schrodingerHamiltonian (m := ∞)
          (Matrix.reindex e₀ e₀ G₀)))
        (scaledTrainF_periodic g) (contDiff_scaledTrainF g)
        ((idxArenaEquiv e₀ P₀,
          ((((1 / 12 : ℝ) : ℝ) : AddCircle (1 : ℝ)), (0 : AddCircle (1 : ℝ)))),
          ((((4 / 25 : ℝ) : ℝ) : AddCircle (1 : ℝ)), (0 : AddCircle (1 : ℝ)))) u
      = freeShift hA G₀ (-g) P₀ u := by
  rw [stepShift_sector_eq_freeShift e₀ hA (scaledTrainF_periodic g) (contDiff_scaledTrainF g) _
    _ (scaledTrainF_lift_zero _) u, scaledTrainF_deriv_lift_zero]

/-- **The detector pointer of the two carriers' arena**, from the prepared start. -/
theorem stopStart_detector (t : ℝ) :
    (stopFlow e₀ A G₀ M₀ g c₃ t (stopStart e₀ P₀)).1.2
      = pshift (freeShift hA G₀ (-g) P₀ t)
          ((((4 / 25 : ℝ) : ℝ) : AddCircle (1 : ℝ)), (0 : AddCircle (1 : ℝ))) := by
  have h := stampFlow_fst_snd_of_lift_eq_zero
    (contMDiff_sectorEnergy (contMDiff_schrodingerHamiltonian (m := ∞)
      (Matrix.reindex e₀ e₀ A)))
    (contMDiff_sectorEnergy (contMDiff_schrodingerHamiltonian (m := ∞)
      (Matrix.reindex e₀ e₀ G₀)))
    (contMDiff_sectorEnergy (contMDiff_schrodingerHamiltonian (m := ∞)
      (Matrix.reindex e₀ e₀ M₀)))
    (scaledTrainF_periodic g) (contDiff_scaledTrainF g)
    (scaledTrainF_periodic c₃) (contDiff_scaledTrainF c₃)
    (arcWindow_periodic (4 / 25) (1 / 10) (1 / 24)) (contDiff_arcWindow (4 / 25) (1 / 10) (1 / 24))
    ((idxArenaEquiv e₀ P₀,
      ((((1 / 12 : ℝ) : ℝ) : AddCircle (1 : ℝ)), (0 : AddCircle (1 : ℝ)))),
      ((((4 / 25 : ℝ) : ℝ) : AddCircle (1 : ℝ)), (0 : AddCircle (1 : ℝ))))
    (ψ := ((((1 / 12 : ℝ) : ℝ) : AddCircle (1 : ℝ)), (0 : AddCircle (1 : ℝ))))
    (scaledTrainF_lift_zero c₃) t
  rw [stopStart_stepShift e₀ G₀ g hA P₀ t] at h
  exact h

/-- **The reading pointer of the two carriers' arena**, from the prepared start. -/
theorem stopStart_reading (t : ℝ) :
    (stopFlow e₀ A G₀ M₀ g c₃ t (stopStart e₀ P₀)).2
      = pshift (-c₃ * ∫ u in (0 : ℝ)..t,
          arcWindow (4 / 25) (1 / 10) (1 / 24) (4 / 25 + freeShift hA G₀ (-g) P₀ u)
            * (-2 * arenaObs M₀ (arenaKick (idxFreeU hA u) P₀)))
          ((((1 / 12 : ℝ) : ℝ) : AddCircle (1 : ℝ)), (0 : AddCircle (1 : ℝ))) := by
  have h := stampShift_sector_of_lift_eq_zero e₀ (G := G₀) (M := M₀) hA
    (scaledTrainF_periodic g) (contDiff_scaledTrainF g)
    (scaledTrainF_periodic c₃) (contDiff_scaledTrainF c₃)
    (arcWindow_periodic (4 / 25) (1 / 10) (1 / 24)) (contDiff_arcWindow (4 / 25) (1 / 10) (1 / 24))
    P₀ ((((1 / 12 : ℝ) : ℝ) : AddCircle (1 : ℝ)), (0 : AddCircle (1 : ℝ)))
    (χ := ((((4 / 25 : ℝ) : ℝ) : AddCircle (1 : ℝ)), (0 : AddCircle (1 : ℝ))))
    (ψ := ((((1 / 12 : ℝ) : ℝ) : AddCircle (1 : ℝ)), (0 : AddCircle (1 : ℝ))))
    (scaledTrainF_lift_zero _) (scaledTrainF_lift_zero _) (r₀ := 4 / 25) rfl t
  simp only [stopStart_stepShift e₀ G₀ g hA P₀, scaledTrainF_deriv_lift_zero] at h
  show (stampFlow _ _ _ _ _ _ _ _ _ t (stopStart e₀ P₀)).2 = _
  rw [stampFlow_snd]
  exact congrArg (fun r : ℝ => pshift r
    ((((1 / 12 : ℝ) : ℝ) : AddCircle (1 : ℝ)), (0 : AddCircle (1 : ℝ)))) h

end StopStart

/-! ### The two carriers' facts in the run with all the gated pointers -/

section Join

variable {ν : Type*} [Fintype ν] [DecidableEq ν] {N : ℕ} (e : ν ≃ Fin (N + 1))
  {H : Matrix ν ν ℂ} {G : ℕ → Matrix ν ν ℂ} (cs : ℕ → ℝ) {M : Matrix ν ν ℂ} (c₃ : ℝ) (n : ℕ)

/-- **The three facts of a stopped reading, as tick counts of a run with gated pointers**:
the last gated pointer counted `0` at `t₀` and `1` at `t₁`, the reading pointer counted `m`
at `t`. -/
def StopTowerFacts {N n : ℕ} (run : ℝ → Tower N (n + 1) × KTorus) (t₀ t₁ t : ℝ) (m : ℕ) :
    Prop :=
  IsTickCount
      {x : Tower N (n + 1) × KTorus |
        towerPointers N (n + 1) x.1 (Fin.last (n + 1)) ∈ readyArc 2}
      {x : Tower N (n + 1) × KTorus |
        towerPointers N (n + 1) x.1 (Fin.last (n + 1)) ∈ displayArc} run t₀ 0
    ∧ IsTickCount
      {x : Tower N (n + 1) × KTorus |
        towerPointers N (n + 1) x.1 (Fin.last (n + 1)) ∈ readyArc 2}
      {x : Tower N (n + 1) × KTorus |
        towerPointers N (n + 1) x.1 (Fin.last (n + 1)) ∈ displayArc} run t₁ 1
    ∧ IsTickCount {x : Tower N (n + 1) × KTorus | x.2 ∈ readyArc 2}
      {x : Tower N (n + 1) × KTorus | x.2 ∈ displayArc} run t m

variable {ι κ : Type*} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ] {N₀ : ℕ}
  (e₀ : ι × κ ≃ Fin (N₀ + 1)) {A G₀ M₀ : Matrix (ι × κ) (ι × κ) ℂ}

set_option maxHeartbeats 800000 in
set_option synthInstance.maxSize 4096 in
/-- ★★★ **The stopped reading of two carriers, in the run with all the gated pointers.** A
carrier with `n + 2` gated pointers, the last on `G (n + 1)` with the strength `g` and
started at `(4/25, 0)`, and a reading pointer on `M` with the strength `c₃` through the window
of that pointer's angle, started at `(1/12, 0)`; every pointer on the fibre where its profile
vanishes. If along the carrier's uncoupled orbit the expectations of `G (n + 1)` and of `M`
are those of `G₀` and `M₀` along the uncoupled orbit of two carriers with the energy `A` from
`P₀`, then the three recorded facts of the two carriers' arena from its prepared start are
tick counts of this run. -/
theorem stopTower_facts_of_stopFacts (hH : H.IsHermitian) (hG : ∀ j, (G j).IsHermitian)
    (P : GenArena ν) (θ : ℕ → KTorus) (hθ : ∀ j, (θ j).2 = 0) (hA : A.IsHermitian)
    (P₀ : GenArena (ι × κ)) (g : ℝ)
    (hθd : θ (n + 1) = ((((4 / 25 : ℝ) : ℝ) : AddCircle (1 : ℝ)), (0 : AddCircle (1 : ℝ))))
    (hg : cs (n + 1) = g)
    (hGd : ∀ u, arenaObs (G (n + 1)) (arenaKick (idxFreeU hH u) P)
      = arenaObs G₀ (arenaKick (idxFreeU hA u) P₀))
    (hMd : ∀ u, arenaObs M (arenaKick (idxFreeU hH u) P)
      = arenaObs M₀ (arenaKick (idxFreeU hA u) P₀))
    {t₀ t₁ t : ℝ} {m : ℕ}
    (h : StopFacts e₀ A G₀ M₀ g c₃ (stopStart e₀ P₀) t₀ t₁ t m) :
    StopTowerFacts (stopTowerRun e H G cs M c₃ n P θ
      ((((1 / 12 : ℝ) : ℝ) : AddCircle (1 : ℝ)), (0 : AddCircle (1 : ℝ)))) t₀ t₁ t m := by
  have hfs : ∀ u, freeShift hH (G (n + 1)) (-g) P u = freeShift hA G₀ (-g) P₀ u := fun u => by
    unfold freeShift
    simp only [hGd]
  have hψ : (scaledTrainF_periodic c₃).lift
      ((((1 / 12 : ℝ) : ℝ) : AddCircle (1 : ℝ)), (0 : AddCircle (1 : ℝ))).2 = 0 :=
    scaledTrainF_lift_zero c₃
  have hdet : ∀ s, twoStepPointer 1 (stopFlow e₀ A G₀ M₀ g c₃ s (stopStart e₀ P₀))
      = towerPointers N (n + 1) (stopTowerRun e H G cs M c₃ n P θ
          ((((1 / 12 : ℝ) : ℝ) : AddCircle (1 : ℝ)), (0 : AddCircle (1 : ℝ))) s).1
          (Fin.last (n + 1)) := fun s => by
    rw [stopTowerRun_pointer e cs c₃ n hH hG P θ hθ hψ s (Fin.last (n + 1)), Fin.val_last, hθd,
      hg, hfs]
    exact stopStart_detector e₀ G₀ M₀ g c₃ hA P₀ s
  have hread : ∀ s, twoStepPointer 2 (stopFlow e₀ A G₀ M₀ g c₃ s (stopStart e₀ P₀))
      = (stopTowerRun e H G cs M c₃ n P θ
          ((((1 / 12 : ℝ) : ℝ) : AddCircle (1 : ℝ)), (0 : AddCircle (1 : ℝ))) s).2 := fun s => by
    rw [stopTowerRun_reading e cs c₃ n hH hG P θ hθ rfl (r₀ := 4 / 25) (by rw [hθd]) s]
    simp only [hg, hfs, hMd]
    exact stopStart_reading e₀ G₀ M₀ g c₃ hA P₀ s
  rw [StopFacts, mem_compatibleSet] at h
  have h1 := (TickReadout.mem_event_startFact _ _ _ _ _).1
    (h (TickReadout.startFact (1 : Fin 3) t₀ 0) (by simp))
  have h2 := (TickReadout.mem_event_startFact _ _ _ _ _).1
    (h (TickReadout.startFact (1 : Fin 3) t₁ 1) (by simp))
  have h3 := (TickReadout.mem_event_startFact _ _ _ _ _).1
    (h (TickReadout.startFact (2 : Fin 3) t m) (by simp))
  exact ⟨(isTickCount_congr_proj (π₁ := twoStepPointer (N := N₀) 1)
      (π₂ := fun x : Tower N (n + 1) × KTorus =>
        towerPointers N (n + 1) x.1 (Fin.last (n + 1))) hdet t₀ 0).1 h1,
    (isTickCount_congr_proj (π₁ := twoStepPointer (N := N₀) 1)
      (π₂ := fun x : Tower N (n + 1) × KTorus =>
        towerPointers N (n + 1) x.1 (Fin.last (n + 1))) hdet t₁ 1).1 h2,
    (isTickCount_congr_proj (π₁ := twoStepPointer (N := N₀) 2)
      (π₂ := fun x : Tower N (n + 1) × KTorus => x.2) hread t m).1 h3⟩

end Join

end CSD.RecordLayer

end
