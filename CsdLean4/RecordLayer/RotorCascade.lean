/-
Copyright (c) 2026 Zayn Blore. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zayn Blore
-/
module

public import CsdLean4.RecordLayer.TwoClockRun

/-!
# A cascade of pointers under one energy

**Category:** 7-SigmaLayer (the record layer). BACKLOG #447, RS8, tooling for
`RecordLayer/RotorSignalRun.lean`. No new assumption. Plan row UD-401 of
`specs/unified-record-spacetime-plan.md`; the route is `specs/future-work.md` §9.6.

A tower of pointer tori is built one pointer at a time, and the step energy
`E + G · g(ψ₂)` of `hamiltonianFlow_stepEnergy_of_lift_eq_zero` adds a pointer driven by a
function `G` of everything below it. Iterating it gives an arena in which pointer `n + 1` is
driven by a function of the carrier and the pointers `0, …, n`, under one energy that does not
depend on time.

* `cascadeEnergy`, `contMDiff_cascadeEnergy`, `cascadeFlow`;
* ★★ `cascadeFlow_succ` — one level, on a fibre where the new pointer's profile vanishes;
* ★★★ `cascade_level` — **the pointers' angles level by level**: if the pointers `0, …, n` have
  known moving angles along a run, pointer `n + 1` has its start plus the slope times the
  accumulated `G n` along that run;
* `contMDiff_pointerLift` — a periodic smooth function of one pointer's moving angle is smooth
  on the tower;
* `cascadeDynamics`, `cascadeReadout` — the flow with the tower's symplectic volume, and the
  tick readout of every pointer.

## Exact scope

* The closed form is on the fibres where each added pointer's conserved angle is a zero of the
  profile `g`. Off these fibres the added pointers act back on the lower levels and nothing is
  proved here.
* Each pointer is driven by the levels below it. A pointer cannot drive a lower one.
-/

@[expose] public section

noncomputable section

open CSD.SigmaLayer CSD.LF4 Projectivization MeasureTheory Set
open scoped Manifold ContDiff Matrix LinearAlgebra.Projectivization Topology

namespace CSD.RecordLayer

/-! ### A cascade of pointers, each driven by a function of the earlier ones -/

section Cascade

variable {N : ℕ} {g : ℝ → ℝ}

/-- **The energy of a cascade**: the base's energy, and for each further pointer `n + 1` the
term `G n · g(ψ₂)`, where `G n` is a function of the carrier and the pointers `0, …, n`. -/
def cascadeEnergy (E₀ : Tower N 0 → ℝ) (G : ∀ j, Tower N j → ℝ) (hg : Function.Periodic g 1) :
    ∀ n, Tower N n → ℝ
  | 0 => E₀
  | n + 1 => stepEnergy (cascadeEnergy E₀ G hg n) (G n) hg

theorem contMDiff_cascadeEnergy {E₀ : Tower N 0 → ℝ} {G : ∀ j, Tower N j → ℝ}
    (hE₀ : ContMDiff 𝓘(ℝ, TModel N 0) 𝓘(ℝ, ℝ) ∞ E₀)
    (hG : ∀ j, ContMDiff 𝓘(ℝ, TModel N j) 𝓘(ℝ, ℝ) ∞ (G j)) (hg : Function.Periodic g 1)
    (hcg : ContDiff ℝ ∞ g) :
    ∀ n, ContMDiff 𝓘(ℝ, TModel N n) 𝓘(ℝ, ℝ) ∞ (cascadeEnergy E₀ G hg n)
  | 0 => hE₀
  | n + 1 => contMDiff_stepEnergy (contMDiff_cascadeEnergy hE₀ hG hg hcg n) (hG n) hg hcg

variable {E₀ : Tower N 0 → ℝ} {G : ∀ j, Tower N j → ℝ}
  (hE₀ : ContMDiff 𝓘(ℝ, TModel N 0) 𝓘(ℝ, ℝ) ∞ E₀)
  (hG : ∀ j, ContMDiff 𝓘(ℝ, TModel N j) 𝓘(ℝ, ℝ) ∞ (G j)) (hg : Function.Periodic g 1)
  (hcg : ContDiff ℝ ∞ g)

/-- **The flow of a cascade** with `n + 1` pointers. -/
def cascadeFlow (n : ℕ) (t : ℝ) : Tower N n → Tower N n :=
  (towerForm_isSymplectic N n).hamiltonianFlow (contMDiff_cascadeEnergy hE₀ hG hg hcg n) t

/-- ★★ **One level of a cascade**, on a fibre where the new pointer's profile vanishes: the
earlier levels run as without it, and it advances by its profile's slope times the accumulated
`G n`. -/
theorem cascadeFlow_succ (n : ℕ) (s : Tower N n) {ψ : KTorus} (hψ : hg.lift ψ.2 = 0) (t : ℝ) :
    cascadeFlow hE₀ hG hg hcg (n + 1) t ((s, ψ) : Tower N n × KTorus)
      = ((cascadeFlow hE₀ hG hg hcg n t s,
          pshift (hg.deriv_periodic.lift ψ.2
            * ∫ u in (0 : ℝ)..t, G n (cascadeFlow hE₀ hG hg hcg n u s)) ψ) :
          Tower N n × KTorus) :=
  hamiltonianFlow_stepEnergy_of_lift_eq_zero (towerForm_isSymplectic N n)
    (contMDiff_cascadeEnergy hE₀ hG hg hcg n) (hG n) hg hcg t s hψ

/-- ★★★ **The pointers of a cascade, level by level.** Suppose that along the run from the start
`gatedStart N n x ψ` every pointer `i ≤ n` has the moving angle `a i t` and the conserved angle
`φ i`. Let the next pointer start at `(a (n+1) 0, φ (n+1))` on a fibre where the profile
vanishes, and let `a (n+1)` be its start plus the slope times the accumulated `G n` along that
run. Then the same holds for every pointer `i ≤ n + 1` of the run with one more pointer. -/
theorem cascade_level {n : ℕ} {x : CPN (N + 1)} {ψ : ℕ → KTorus} {a : ℕ → ℝ → ℝ}
    {φ : ℕ → AddCircle (1 : ℝ)}
    (ih : ∀ (t : ℝ) (i : Fin (n + 1)),
      towerPointers N n (cascadeFlow hE₀ hG hg hcg n t (gatedStart N n x ψ)) i
        = (((a i t : ℝ) : AddCircle (1 : ℝ)), φ i))
    (hψ : ψ (n + 1) = (((a (n + 1) 0 : ℝ) : AddCircle (1 : ℝ)), φ (n + 1)))
    (hφ : hg.lift (φ (n + 1)) = 0)
    (ha : ∀ t, a (n + 1) t = a (n + 1) 0 + hg.deriv_periodic.lift (φ (n + 1))
      * ∫ u in (0 : ℝ)..t, G n (cascadeFlow hE₀ hG hg hcg n u (gatedStart N n x ψ)))
    (t : ℝ) (i : Fin (n + 2)) :
    towerPointers N (n + 1) (cascadeFlow hE₀ hG hg hcg (n + 1) t (gatedStart N (n + 1) x ψ)) i
      = (((a i t : ℝ) : AddCircle (1 : ℝ)), φ i) := by
  have hψ2 : hg.lift (ψ (n + 1)).2 = 0 := by rw [hψ]; exact hφ
  have hfl : cascadeFlow hE₀ hG hg hcg (n + 1) t (gatedStart N (n + 1) x ψ)
      = ((cascadeFlow hE₀ hG hg hcg n t (gatedStart N n x ψ),
          pshift (hg.deriv_periodic.lift (ψ (n + 1)).2
            * ∫ u in (0 : ℝ)..t, G n (cascadeFlow hE₀ hG hg hcg n u (gatedStart N n x ψ)))
            (ψ (n + 1))) : Tower N n × KTorus) :=
    cascadeFlow_succ hE₀ hG hg hcg n (gatedStart N n x ψ) hψ2 t
  refine Fin.lastCases ?_ (fun k => ?_) i
  · refine (towerPointers_last n _).trans ((congrArg Prod.snd hfl).trans ?_)
    show pshift _ (ψ (n + 1)) = _
    rw [hψ, Fin.val_last, ha t]
    show ((((a (n + 1) 0 : ℝ) : AddCircle (1 : ℝ)) + _, φ (n + 1)) : KTorus) = _
    rw [← AddCircle.coe_add]
  · refine (towerPointers_castSucc n _ k).trans ?_
    rw [Fin.val_castSucc]
    exact (congrArg (fun p : Tower N n × KTorus => towerPointers N n p.1 k) hfl).trans (ih t k)

/-- A window of the moving angle of pointer `i` is a smooth function on the tower. -/
theorem contMDiff_pointerLift {w : ℝ → ℝ} (hw : Function.Periodic w 1) (hcw : ContDiff ℝ ∞ w) :
    ∀ (j : ℕ) (i : Fin (j + 1)), ContMDiff 𝓘(ℝ, TModel N j) 𝓘(ℝ, ℝ) ∞
      (fun z : Tower N j => hw.lift (towerPointers N j z i).1)
  | 0, _ => (contMDiff_torusWindow hw hcw).comp
      (Prod.contMDiff_snd_self (E := Fin N → ℂ) (F := ℝ × ℝ) (M := CPN (N + 1)) (N := KTorus))
  | j + 1, i => by
    refine Fin.lastCases ?_ (fun k => ?_) i
    · have h : ContMDiff 𝓘(ℝ, TModel N j × (ℝ × ℝ)) 𝓘(ℝ, ℝ) ∞
          (fun p : Tower N j × KTorus => torusWindow hw p.2) :=
        (contMDiff_torusWindow hw hcw).comp
          (Prod.contMDiff_snd_self (E := TModel N j) (F := ℝ × ℝ) (M := Tower N j) (N := KTorus))
      exact h.congr fun z =>
        congrArg (fun q : KTorus => hw.lift q.1) (towerPointers_last j z)
    · have h := contMDiff_fstEnergy (contMDiff_pointerLift hw hcw j k)
      exact h.congr fun z =>
        congrArg (fun q : KTorus => hw.lift q.1) (towerPointers_castSucc j z k)

/-- **A cascade as a `ConstraintDynamics`**, with the tower's symplectic volume. -/
def cascadeDynamics (n : ℕ) : ConstraintDynamics (Tower N n) where
  muL := ⟨towerVolume N n, inferInstance⟩
  flow := cascadeFlow hE₀ hG hg hcg n
  measurable_flow t :=
    ((towerForm_isSymplectic N n).continuous_hamiltonianFlow
      (contMDiff_cascadeEnergy hE₀ hG hg hcg n) t).measurable
  flow_zero x :=
    integralFlow_zero ((towerForm_isSymplectic N n).contMDiff_hamiltonianVectorField_tangent
      (contMDiff_cascadeEnergy hE₀ hG hg hcg n)) x
  flow_add s t x :=
    integralFlow_add ((towerForm_isSymplectic N n).contMDiff_hamiltonianVectorField_tangent
      (contMDiff_cascadeEnergy hE₀ hG hg hcg n)) s t x
  flow_preserves t :=
    measurePreserving_tower_hamiltonianFlow (contMDiff_cascadeEnergy hE₀ hG hg hcg n) t

/-- **The tick readout of a cascade's pointers.** -/
def cascadeReadout (n : ℕ) : TickReadout (cascadeDynamics hE₀ hG hg hcg n) (Fin (n + 1)) where
  rest j := {z | towerPointers N n z j ∈ readyArc 2}
  disp j := {z | towerPointers N n z j ∈ displayArc}
  continuous_flow :=
    continuous_integralFlow ((towerForm_isSymplectic N n).contMDiff_hamiltonianVectorField_tangent
      (contMDiff_cascadeEnergy hE₀ hG hg hcg n))
  rest_sigmaClosed j := isSigmaClosed_readyArc.preimage (continuous_towerPointers N n j)
  disp_sigmaClosed j := isSigmaClosed_displayArc.preimage (continuous_towerPointers N n j)
  disjoint _ := readyArc_disjoint_displayArc.preimage _

end Cascade

end CSD.RecordLayer

end
