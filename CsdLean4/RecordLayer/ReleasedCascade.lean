/-
Copyright (c) 2026 Zayn Blore. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zayn Blore
-/
module

public import CsdLean4.RecordLayer.RotorCascade
public import CsdLean4.RecordLayer.UnifiedReleasedReturn

/-!
# An event pointer, a released carrier and any number of further pointers

**TERM-SCOPE(Hamiltonian)** — this module uses the *restricted* sense of "Hamiltonian";
`specs/TERMS.md` records what is backed and what is not.

**Category:** 7-SigmaLayer (the record layer). BACKLOG #447, RS8, stage 2 of the link owed after
UD-403, first brick: the arena. Assumption UA-22 (the release). Plan row UD-405 of
`specs/unified-record-spacetime-plan.md`; the route is `specs/future-work.md` §9.6, criterion 2.

Stage 2 needs a return carrier that rests where an encounter will happen and starts to move
when the encounter's record is made, and further pointers that read it. The release is
`hamiltonianFlow_released_return`: the return carrier's energy is switched by a window of the
event pointer's moving angle. Here that arena is the base of the cascade of
`RecordLayer/RotorCascade.lean`, and each further pointer is driven by an observable of all the
carriers.

* `relBase`, `contMDiff_relBase`, `relDrive`, `contMDiff_relDrive` — the energy;
* `relClock` — the released clock `c ∫ b(θ₁)`;
* `relRay` — the carriers along the run: the earlier ones on their own orbit, the return
  carrier on its free orbit read at the released clock;
* `relPointer` — the pointers along the run;
* ★★★ `relCascade_flow` — **the flow in closed form, from a product ray, on the fibres where the
  further pointers' profiles vanish**: pointer `j + 1` is its start moved by its profile's
  slope times the accumulated `−2⟨G_j⟩` along `relRay`.

## Exact scope

* **The fibres where the further pointers' profiles vanish**, a set of volume zero. The event
  pointer's own fibre is any.
* **A flow, not yet a history or a count.** That a pointer driven by a gate between the released
  carrier and a clock reads the carrier's arrival is `RecordLayer/PathGateHistory.lean` and
  what is owed after it.
* One profile for all the further pointers; their strengths are in the observables.

References: `specs/BACKLOG.md` #447 (RS8), #437; `specs/unified-record-spacetime-plan.md` (UA-22,
UD-273, UD-401, UD-404); `RecordLayer/UnifiedReleasedReturn.lean`
(`hamiltonianFlow_released_return`); `RecordLayer/RotorCascade.lean` (`cascadeFlow_succ`);
`RecordLayer/TowerRun.lean` (`gatedStart`); `specs/future-work.md`.
-/

@[expose] public section

noncomputable section

open CSD.CV CSD.SigmaLayer CSD.LF4 Projectivization MeasureTheory Set
open scoped Manifold ContDiff Matrix LinearAlgebra.Projectivization Topology Kronecker

namespace CSD.RecordLayer

section ReleasedCascade

variable {ι κ : Type*} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]
  {Ha P : Matrix ι ι ℂ} {HR : Matrix κ κ ℂ} {f b g : ℝ → ℝ} {N : ℕ}
  (e : ι × κ ≃ Fin (N + 1))

/-- **The energy of the event pointer and the released carrier**: the earlier carriers' own
energy, the event pointer coupled to `P`, and the return carrier's energy switched by the
window `b` of the event pointer's moving angle. -/
def relBase (Ha P : Matrix ι ι ℂ) (HR : Matrix κ κ ℂ) (hf : Function.Periodic f 1)
    (hb : Function.Periodic b 1) (c : ℝ) (r : GenArena κ) : Tower N 0 → ℝ :=
  coupledEnergy (Matrix.reindex e e (Ha ⊗ₖ (1 : Matrix κ κ ℂ)))
      (Matrix.reindex e e (P ⊗ₖ (1 : Matrix κ κ ℂ))) hf
    + c • controlObs (Matrix.reindex e e ((1 : Matrix ι ι ℂ)
      ⊗ₖ (HR - ((arenaObs HR r : ℝ) : ℂ) • (1 : Matrix κ κ ℂ)))) hb

omit [Fintype ι] in
theorem contMDiff_relBase (Ha P : Matrix ι ι ℂ) (HR : Matrix κ κ ℂ) (hf : Function.Periodic f 1)
    (hb : Function.Periodic b 1) (hc : ContDiff ℝ ∞ f) (hcb : ContDiff ℝ ∞ b) (c : ℝ)
    (r : GenArena κ) :
    ContMDiff 𝓘(ℝ, TModel N 0) 𝓘(ℝ, ℝ) ∞ (relBase e Ha P HR hf hb c r) :=
  contMDiff_add_const_smul (contMDiff_coupledEnergy _ _ hf hc) (contMDiff_controlObs _ hb hcb) c

/-- The further pointers' drives: pointer `j + 1` is driven by the observable `Gm j` of all the
carriers. -/
def relDrive (Gm : ℕ → Matrix (ι × κ) (ι × κ) ℂ) (j : ℕ) : Tower N j → ℝ :=
  carrierEnergy (Matrix.reindex e e (Gm j)) j

omit [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ] in
theorem contMDiff_relDrive (Gm : ℕ → Matrix (ι × κ) (ι × κ) ℂ) (j : ℕ) :
    ContMDiff 𝓘(ℝ, TModel N j) 𝓘(ℝ, ℝ) ∞ (relDrive e Gm j) :=
  contMDiff_carrierEnergy _ j

variable (hHa : Ha.IsHermitian) (hP : P.IsHermitian) (hHR : HR.IsHermitian)
  (hf : Function.Periodic f 1) (hb : Function.Periodic b 1)

/-- **The released clock**: the time for which the window of the event pointer's angle has been
open, times `c`. -/
def relClock (b : ℝ → ℝ) (c : ℝ) (pa : GenArena ι) (a₀ : ℝ) (φ : AddCircle (1 : ℝ)) (t : ℝ) : ℝ :=
  c * ∫ u in (0 : ℝ)..t, b (a₀ + idxPointerShift hHa hP hf φ pa u)

/-- **The carriers along the run**: the earlier carriers at their own orbit, the return carrier
at its free orbit read at the released clock. -/
def relRay (b : ℝ → ℝ) (c : ℝ) (pa : GenArena ι) (r : GenArena κ) (a₀ : ℝ) (φ : AddCircle (1 : ℝ))
    (t : ℝ) : GenArena (ι × κ) :=
  prodRay (arenaKick (idxCarrierU hHa hP hf φ t) pa)
    (arenaKick (idxFreeU hHR (relClock hHa hP hf b c pa a₀ φ t)) r)

/-- **The pointers along the run.** -/
def relPointer (hg : Function.Periodic g 1) (Gm : ℕ → Matrix (ι × κ) (ι × κ) ℂ) (b : ℝ → ℝ)
    (c : ℝ) (pa : GenArena ι) (r : GenArena κ) (a₀ : ℝ) (φ : AddCircle (1 : ℝ))
    (ψ : ℕ → KTorus) (t : ℝ) : ℕ → KTorus
  | 0 => (((a₀ + idxPointerShift hHa hP hf φ pa t : ℝ) : AddCircle (1 : ℝ)), φ)
  | j + 1 => pshift (hg.deriv_periodic.lift (ψ (j + 1)).2
      * ∫ u in (0 : ℝ)..t, -2 * arenaObs (Gm j) (relRay hHa hP hHR hf b c pa r a₀ φ u))
      (ψ (j + 1))

/-- ★★★ **The flow of an arena with an event pointer, a released carrier and any number of
further pointers.** From a product ray, on the fibres where the further pointers' profiles
vanish: the earlier carriers and the event pointer run as with nothing else; the return
carrier is at its free orbit read at the released clock; and pointer `j + 1` is its start
moved by its profile's slope times the accumulated `−2⟨G_j⟩` along that run. -/
theorem relCascade_flow (hg : Function.Periodic g 1) (hc : ContDiff ℝ ∞ f)
    (hcb : ContDiff ℝ ∞ b) (hcg : ContDiff ℝ ∞ g) (Gm : ℕ → Matrix (ι × κ) (ι × κ) ℂ) (c : ℝ)
    (pa : GenArena ι) (r : GenArena κ) (a₀ : ℝ) (φ : AddCircle (1 : ℝ)) {ψ : ℕ → KTorus}
    (hψ0 : ψ 0 = (((a₀ : ℝ) : AddCircle (1 : ℝ)), φ))
    (hψ : ∀ j, hg.lift (ψ (j + 1)).2 = 0) (n : ℕ) (t : ℝ) :
    cascadeFlow (contMDiff_relBase e Ha P HR hf hb hc hcb c r) (contMDiff_relDrive e Gm) hg hcg
        n t (gatedStart N n (idxArenaEquiv e (prodRay pa r)) ψ)
      = gatedStart N n (idxArenaEquiv e (relRay hHa hP hHR hf b c pa r a₀ φ t))
          (relPointer hHa hP hHR hf hg Gm b c pa r a₀ φ ψ t) := by
  induction n generalizing t with
  | zero =>
    show (towerForm_isSymplectic N 0).hamiltonianFlow _ t
        ((idxArenaEquiv e (prodRay pa r), ψ 0) : KSigma (N + 1)) = _
    rw [hψ0]
    exact hamiltonianFlow_released_return e hHa hP hHR hf hb hc hcb c pa r a₀ φ t
  | succ n ih =>
    have hfl := cascadeFlow_succ (contMDiff_relBase e Ha P HR hf hb hc hcb c r)
      (contMDiff_relDrive e Gm) hg hcg n (gatedStart N n (idxArenaEquiv e (prodRay pa r)) ψ)
      (hψ n) t
    refine hfl.trans (Prod.ext (ih t) ?_)
    show pshift _ (ψ (n + 1)) = pshift _ (ψ (n + 1))
    congr 2
    refine intervalIntegral.integral_congr fun u _ => ?_
    show relDrive e Gm n _ = _
    rw [ih u]
    show schrodingerHamiltonian (Matrix.reindex e e (Gm n)) (towerCarrier N n _) = _
    rw [towerCarrier_gatedStart, schrodingerHamiltonian_reindex]

end ReleasedCascade

end CSD.RecordLayer

end
