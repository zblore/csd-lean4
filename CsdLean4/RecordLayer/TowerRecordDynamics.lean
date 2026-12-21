/-
Copyright (c) 2026 Zayn Blore. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zayn Blore
-/
module

public import CsdLean4.RecordLayer.SixTrianglesOneFlow
public import CsdLean4.RecordLayer.PhysicalRecordArchitecture
public import CsdLean4.RecordLayer.TorusMeetingRecord

/-!
# The arena with any number of pointers, in the record interface

**Category:** 7-SigmaLayer (the record layer). BACKLOG #447 (RS1 remainder; RS2; node N1 of
`specs/operational-spacetime-architecture.md`). No new assumption.

The arena of a carrier with `n + 1` gated pointers (`Tower N n`, `LF4/TowerAllCoupled.lean`) as
a `ConstraintDynamics` with a tick readout, so that the counts of its pointers are facts of the
record interface of `RecordLayer/PhysicalRecordArchitecture.lean`; and the counts of a pointer
that only advances, over a window of flow time that need not start at the start of the run.

* `continuous_towerPointers`; `towerDynamics` — the Hamiltonian flow of the all-coupled energy
  with the arena's symplectic volume; `towerReadout` — pointer `j` rests when its angle is in
  `readyArc 2` and displays when it is in `displayArc`;
* ★ `towerReadout_realised_iff` — the fact "pointer `j` counted `m` over the window `W`, at the
  time `t`" is the count of the orbit on `[t − W, t]`;
* ★★ `window_count_zero`, ★★ `window_one_le_count` — a pointer started at `1/12 + η` whose angle
  only advances: over a window `[a, a + W]` the count is `0` if its angle is still at most `1/3`
  at the end, and at least `1` if it is at most `1/6` at the beginning and beyond `1/3` at the
  end;
* `turnedStartSet`, ★★ `towerVolume_turnedStartSet_pos` — the starts with the carrier's ray
  turned by a unitary within `r` of the identity and every pointer within `ρ` of `(1/12, 0)`
  have non-zero symplectic volume, for any ray and any number of pointers.

## Exact scope

* **An interface instance and two counting lemmas.** Nothing is estimated here; the structure
  is inhabited by any energy of this form.
* **A window's count is a fact about the last `W` of flow time.** It is a condition on the
  state at the reading; a count since the start of the run is the case `W = t`.

References: `specs/BACKLOG.md` #447; `specs/operational-spacetime-architecture.md` (N1);
`LF4/TowerAllCoupled.lean` (`allCoupledEnergy`); `LF4/TowerVolume.lean`
(`measurePreserving_tower_hamiltonianFlow`); `RecordLayer/TowerRun.lean` (`gatedStart`);
`RecordLayer/PhysicalRecordArchitecture.lean` (`RecordApparatus`, `TickReadout.toApparatus`);
`RecordLayer/TickCountLaw.lean` (`isTickCount_pointer`, `mem_tickIndices`);
`RecordLayer/SixTrianglesOneFlow.lean` (`nearStartTower`, `towerMu_nearStartTower_pos`);
`specs/future-work.md`.
-/

@[expose] public section

noncomputable section

open CSD.SigmaLayer
open CSD.CV CSD.LF4 Projectivization Matrix.UnitaryGroup MeasureTheory NormedSpace Set
open scoped Manifold ContDiff Matrix Matrix.Norms.L2Operator LinearAlgebra.Projectivization
open scoped Topology Kronecker RealInnerProductSpace

namespace CSD.RecordLayer

/-! ### The arena as a dynamics with a tick readout -/

section Dynamics

/-- Each pointer's angles are continuous on the arena. -/
theorem continuous_towerPointers (N : ℕ) : ∀ (n : ℕ) (j : Fin (n + 1)),
    Continuous fun z : Tower N n => towerPointers N n z j
  | 0, _ => continuous_snd
  | n + 1, j => by
    refine Fin.lastCases ?_ (fun i => ?_) j
    · exact (continuous_snd (X := Tower N n) (Y := KTorus)).congr
        fun z => (towerPointers_last (N := N) n z).symm
    · exact ((continuous_towerPointers N n i).comp
        (continuous_fst (X := Tower N n) (Y := KTorus))).congr
        fun z => (towerPointers_castSucc (N := N) n z i).symm

variable {N : ℕ} (A : Matrix (Fin (N + 1)) (Fin (N + 1)) ℂ)
  (B : ℕ → Matrix (Fin (N + 1)) (Fin (N + 1)) ℂ) {f : ℕ → ℝ → ℝ}
  (hf : ∀ j, Function.Periodic (f j) 1) (hc : ∀ j, ContDiff ℝ ∞ (f j))

/-- **The arena with `n + 1` pointers as a `ConstraintDynamics`**: the Hamiltonian flow of the
all-coupled energy, with the arena's symplectic volume. -/
def towerDynamics (n : ℕ) : ConstraintDynamics (Tower N n) where
  muL := ⟨towerVolume N n, inferInstance⟩
  flow := (towerForm_isSymplectic N n).hamiltonianFlow (contMDiff_allCoupledEnergy A B hf hc n)
  measurable_flow t := ((towerForm_isSymplectic N n).continuous_hamiltonianFlow _ t).measurable
  flow_zero x :=
    integralFlow_zero ((towerForm_isSymplectic N n).contMDiff_hamiltonianVectorField_tangent
      (contMDiff_allCoupledEnergy A B hf hc n)) x
  flow_add s t x :=
    integralFlow_add ((towerForm_isSymplectic N n).contMDiff_hamiltonianVectorField_tangent
      (contMDiff_allCoupledEnergy A B hf hc n)) s t x
  flow_preserves t :=
    measurePreserving_tower_hamiltonianFlow (contMDiff_allCoupledEnergy A B hf hc n) t

/-- **The tick readout of the `n + 1` pointers.** -/
def towerReadout (n : ℕ) : TickReadout (towerDynamics A B hf hc n) (Fin (n + 1)) where
  rest j := {z | towerPointers N n z j ∈ readyArc 2}
  disp j := {z | towerPointers N n z j ∈ displayArc}
  continuous_flow :=
    continuous_integralFlow ((towerForm_isSymplectic N n).contMDiff_hamiltonianVectorField_tangent
      (contMDiff_allCoupledEnergy A B hf hc n))
  rest_sigmaClosed j := isSigmaClosed_readyArc.preimage (continuous_towerPointers N n j)
  disp_sigmaClosed j := isSigmaClosed_displayArc.preimage (continuous_towerPointers N n j)
  disjoint _ := readyArc_disjoint_displayArc.preimage _

/-- ★ **A fact of the arena's readout is a count over a window of the orbit.** "Pointer `j`
counted `m` over the window `W`, at the time `t`" holds from the start `x` exactly when the
orbit of `x` has the count `m` on `[t − W, t]`. -/
theorem towerReadout_realised_iff (n : ℕ) (x : Tower N n) (j : Fin (n + 1)) (W : ℝ) (m : ℕ)
    (t : ℝ) :
    (towerReadout A B hf hc n).toApparatus.Realised x ⟨(j, W), m, t⟩
      ↔ IsTickCount {z : Tower N n | towerPointers N n z j ∈ readyArc 2}
          {z : Tower N n | towerPointers N n z j ∈ displayArc}
          (fun s => (towerDynamics A B hf hc n).flow (t - W + s) x) W m := by
  have h : ∀ s, (towerDynamics A B hf hc n).flow (s - W) ((towerDynamics A B hf hc n).flow t x)
      = (towerDynamics A B hf hc n).flow (t - W + s) x := fun s => by
    rw [← (towerDynamics A B hf hc n).flow_add]
    congr 1
    ring
  show IsTickCount _ _
    (fun s => (towerDynamics A B hf hc n).flow (s - W) ((towerDynamics A B hf hc n).flow t x))
    W m ↔ _
  simp only [h]
  exact Iff.rfl

end Dynamics

/-! ### The count over a window of a pointer that only advances -/

section Window

variable {X : Type*} {π : X → KTorus} {γ : ℝ → X} {Dsp : ℝ → ℝ} {η : ℝ}
  {φ : AddCircle (1 : ℝ)}

/-- The pointer along the orbit from the time `a`: started at `1/12 + η + Dsp a`, displaced by
`Dsp (a + s) − Dsp a`. -/
theorem window_pointer
    (hγ : ∀ u, π (γ u) = pshift (Dsp u) ((((1 / 12 + η : ℝ) : AddCircle (1 : ℝ))), φ))
    (a s : ℝ) :
    π (γ (a + s)) = pshift (Dsp (a + s) - Dsp a)
      ((((1 / 12 + η + Dsp a : ℝ) : AddCircle (1 : ℝ))), φ) := by
  rw [hγ]
  refine Prod.ext ?_ rfl
  show ((1 / 12 + η : ℝ) : AddCircle (1 : ℝ)) + ((Dsp (a + s) : ℝ) : AddCircle (1 : ℝ))
    = ((1 / 12 + η + Dsp a : ℝ) : AddCircle (1 : ℝ))
      + ((Dsp (a + s) - Dsp a : ℝ) : AddCircle (1 : ℝ))
  rw [← AddCircle.coe_add, ← AddCircle.coe_add]
  congr 1
  ring

/-- The count over the window `[a, a + W]`, as a number of turns. -/
theorem window_count (hDc : Continuous Dsp) (hDm : Monotone Dsp)
    (hγ : ∀ u, π (γ u) = pshift (Dsp u) ((((1 / 12 + η : ℝ) : AddCircle (1 : ℝ))), φ))
    {a W : ℝ} (hW : 0 ≤ W) (h0 : 0 < 1 / 12 + η + Dsp a) (h1 : 1 / 12 + η + Dsp a ≤ 1) :
    IsTickCount {x : X | π x ∈ readyArc 2} {x : X | π x ∈ displayArc} (fun s => γ (a + s)) W
      (tickIndices (1 / 6) (1 / 3) (1 / 12 + η + Dsp a) (Dsp (a + W) - Dsp a)).card := by
  have hrep : rep ((((1 / 12 + η + Dsp a : ℝ) : AddCircle (1 : ℝ))), φ).1
      = 1 / 12 + η + Dsp a := rep_coe_of_mem_Ioc ⟨h0, h1⟩
  have h := isTickCount_pointer (π := π) (γ := fun s => γ (a + s))
    (q := ((((1 / 12 + η + Dsp a : ℝ) : AddCircle (1 : ℝ))), φ))
    (D := fun s => Dsp (a + s) - Dsp a) hW
    ((hDc.comp (continuous_const.add continuous_id)).sub continuous_const).continuousOn
    (fun s _ t _ hst => by
      show Dsp (a + s) - Dsp a ≤ Dsp (a + t) - Dsp a
      linarith [hDm (by linarith : a + s ≤ a + t)])
    (by simp) (fun s _ _ => window_pointer hγ a s)
  rw [← hrep]
  exact h

/-- ★★ **No tick in a window that ends before the display arc.** A pointer started at
`1/12 + η` whose angle only advances, by `Dsp`: if its angle is positive at `a` and at most
`1/3` at `a + W`, the count over `[a, a + W]` is `0`. -/
theorem window_count_zero (hDc : Continuous Dsp) (hDm : Monotone Dsp)
    (hγ : ∀ u, π (γ u) = pshift (Dsp u) ((((1 / 12 + η : ℝ) : AddCircle (1 : ℝ))), φ))
    {a W : ℝ} (hW : 0 ≤ W) (h0 : 0 < 1 / 12 + η + Dsp a)
    (h1 : 1 / 12 + η + Dsp (a + W) ≤ 1 / 3) :
    IsTickCount {x : X | π x ∈ readyArc 2} {x : X | π x ∈ displayArc} (fun s => γ (a + s)) W
      0 := by
  have hle : Dsp a ≤ Dsp (a + W) := hDm (by linarith)
  have h := window_count hDc hDm hγ hW h0 (by linarith)
  have hz : (tickIndices (1 / 6) (1 / 3) (1 / 12 + η + Dsp a) (Dsp (a + W) - Dsp a)).card
      = 0 := by
    rw [Finset.card_eq_zero, Finset.eq_empty_iff_forall_notMem]
    intro m hm
    obtain ⟨h2, h3⟩ := mem_tickIndices.1 hm
    have h4 : (m : ℝ) < 0 := by linarith
    have h5 : (-1 : ℝ) < m := by linarith
    have h6 : m < 0 := by exact_mod_cast h4
    have h7 : (-1 : ℤ) < m := by exact_mod_cast h5
    omega
  rwa [hz] at h

/-- ★★ **At least one tick in a window that starts before the ready arc ends and ends in the
display arc.** If the angle is positive and at most `1/6` at `a`, and beyond `1/3` at `a + W`,
the count over `[a, a + W]` is at least `1`. -/
theorem window_one_le_count (hDc : Continuous Dsp) (hDm : Monotone Dsp)
    (hγ : ∀ u, π (γ u) = pshift (Dsp u) ((((1 / 12 + η : ℝ) : AddCircle (1 : ℝ))), φ))
    {a W : ℝ} (hW : 0 ≤ W) (h0 : 0 < 1 / 12 + η + Dsp a) (h1 : 1 / 12 + η + Dsp a ≤ 1 / 6)
    (h2 : 1 / 3 < 1 / 12 + η + Dsp (a + W)) :
    ∃ m : ℕ, 1 ≤ m ∧ IsTickCount {x : X | π x ∈ readyArc 2} {x : X | π x ∈ displayArc}
      (fun s => γ (a + s)) W m :=
  ⟨_, Finset.card_pos.2 ⟨0, mem_tickIndices.2 ⟨by push_cast; linarith, by push_cast; linarith⟩⟩,
    window_count hDc hDm hγ hW h0 (by linarith)⟩

end Window

/-! ### Starts of non-zero volume, for any ray and any number of pointers -/

section Starts

variable {ν : Type*} [Fintype ν] [DecidableEq ν] {N : ℕ}

/-- **The starts near a ray**: the ray turned by a unitary within `r` of the identity, with
`n + 1` pointer angles within `ρ` of `(1/12, 0)`. -/
def turnedStartSet (e : ν ≃ Fin (N + 1)) (P : GenArena ν) (n : ℕ) (r ρ : ℝ) : Set (Tower N n) :=
  {z | ∃ V : Matrix.unitaryGroup ν ℂ, ‖V.val - 1‖ < r ∧ ∃ θ : ℕ → KTorus,
    (∀ j, NearStart ρ (θ j)) ∧ z = gatedStart N n (idxArenaEquiv e (arenaKick V P)) θ}

/-- ★★ **The starts near a ray have non-zero symplectic volume.** -/
theorem towerVolume_turnedStartSet_pos (e : ν ≃ Fin (N + 1)) (P : GenArena ν) (n : ℕ)
    {r ρ : ℝ} (hr : 0 < r) (hρ : 0 < ρ) : 0 < towerVolume N n (turnedStartSet e P n r ρ) := by
  obtain ⟨p₀⟩ : Nonempty (CPN (N + 1)) := ⟨towerCarrier N n (towerOrigin N n)⟩
  have hK : fsMeasure p₀ (idxArenaEquiv e '' turnedRays P r) ≠ 0 :=
    (fsMeasure_image_turnedRays_pos e p₀ _ hr).ne'
  have hsub : nearStartTower N n (idxArenaEquiv e '' turnedRays P r) ρ
      ⊆ turnedStartSet e P n r ρ := by
    rintro z ⟨⟨y, ⟨V, hV, rfl⟩, hy⟩, hz⟩
    refine ⟨V, hV, fun j => if h : j < n + 1 then towerPointers N n z ⟨j, h⟩
      else ((((1 / 12 : ℝ) : CircleFibre)), (0 : AddCircle (1 : ℝ))), fun j => ?_, ?_⟩
    · by_cases h : j < n + 1
      · simp only [h, ↓reduceDIte]
        exact hz ⟨j, h⟩
      · simp only [h, ↓reduceDIte]
        exact nearStart_start hρ
    · rw [hy]
      exact (gatedStart_coords N n z _ fun j => by simp [j.isLt]).symm
  rw [towerVolume_apply N p₀]
  exact ENNReal.mul_pos (towerVolume_univ_ne_zero N n)
    (lt_of_lt_of_le (towerMu_nearStartTower_pos p₀ hK hρ n) (measure_mono hsub)).ne'

end Starts

end CSD.RecordLayer
