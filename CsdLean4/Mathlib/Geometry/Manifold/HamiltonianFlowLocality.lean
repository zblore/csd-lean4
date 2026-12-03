/-
Copyright (c) 2026 Zayn Blore. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zayn Blore
-/
module

public import CsdLean4.Mathlib.Geometry.Manifold.HamiltonianFlowVolume

/-!
# A flow is decided by its field where the orbit goes

**Category:** 1-Mathlib (CSD-free; staged as a Mathlib-upstream candidate). BACKLOG #437.

On a compact boundaryless manifold, two `C^1` vector fields that agree on an open set have
the same flow from a point for as long as the orbit of one of them stays in that set. For
Hamiltonian flows of a symplectic form it is enough that the two energies agree on the open
set.

* ★★ `integralFlow_eq_of_eqOn_isOpen` — two fields equal on an open set `W`: if the orbit of
  the second from `x` is in `W` on `[0, T]`, the two flows from `x` agree on `[0, T]`;
* `IsSymplectic.hamiltonianVectorField_eq_of_eqOn_isOpen` — two energies equal on an open set
  have the same Hamiltonian vector there;
* ★★ `IsSymplectic.hamiltonianFlow_eq_of_eqOn_isOpen` — the same for Hamiltonian flows.

## Honest scope

⚠️ **Forward times only**, on a closed interval `[0, T]`. The hypothesis is on the orbit of
one of the two fields, the one that is known.

⚠️ **Compact, without boundary**: the setting of `integralFlow`.

References: `Mathlib/Geometry/Manifold/IntegralCurve/ExistUnique.lean`
(`isMIntegralCurveOn_Ioo_eqOn_of_contMDiff_boundaryless`);
`Mathlib/Geometry/Manifold/IntegralCurve/GlobalFlow.lean` (`integralFlow`,
`isMIntegralCurve_integralFlow`); `Mathlib/Geometry/Manifold/HamiltonianFlowVolume.lean`
(`IsSymplectic.hamiltonianFlow`); `specs/future-work.md`.
-/

@[expose] public section

noncomputable section

open Set Filter Topology Bundle Metric
open scoped ContDiff Manifold Bundle

section Flow

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I 1 M] [CompleteSpace E] [BoundarylessManifold I M]
  {v w : (x : M) → TangentSpace I x} [CompactSpace M] [T2Space M]

/-- ★★ **Two fields that agree on an open set have the same flow while the orbit stays in
it.** If `v = w` on the open set `W` and the orbit of `w` from `x` is in `W` at every time of
`[0, T]`, then the flows of `v` and `w` from `x` agree on `[0, T]`. -/
theorem integralFlow_eq_of_eqOn_isOpen
    (hv : ContMDiff I I.tangent 1 (fun x ↦ (⟨x, v x⟩ : TangentBundle I M)))
    (hw : ContMDiff I I.tangent 1 (fun x ↦ (⟨x, w x⟩ : TangentBundle I M)))
    {W : Set M} (hW : IsOpen W) (hvw : ∀ x ∈ W, v x = w x) {x : M} {T : ℝ} (hT : 0 ≤ T)
    (hx : ∀ u, 0 ≤ u → u ≤ T → integralFlow hw u x ∈ W) {u : ℝ} (hu0 : 0 ≤ u) (huT : u ≤ T) :
    integralFlow hv u x = integralFlow hw u x := by
  have hγ := isMIntegralCurve_integralFlow hw x
  have hS : IsOpen ((fun s => integralFlow hw s x) ⁻¹' W) :=
    hW.preimage (continuous_integralFlow_time hw x)
  obtain ⟨ε₁, hε₁, h1⟩ := Metric.isOpen_iff.1 hS 0 (hx 0 le_rfl hT)
  obtain ⟨ε₂, hε₂, h2⟩ := Metric.isOpen_iff.1 hS T (hx T hT le_rfl)
  have hsub : ∀ s ∈ Ioo (-(min ε₁ ε₂)) (T + min ε₁ ε₂), integralFlow hw s x ∈ W := by
    intro s hs
    rcases lt_or_ge s 0 with h0 | h0
    · refine h1 (Metric.mem_ball.2 ?_)
      rw [Real.dist_eq, sub_zero, abs_lt]
      exact ⟨by linarith [hs.1, min_le_left ε₁ ε₂], by linarith⟩
    rcases le_or_gt s T with hT' | hT'
    · exact hx s h0 hT'
    · refine h2 (Metric.mem_ball.2 ?_)
      rw [Real.dist_eq, abs_lt]
      exact ⟨by linarith, by linarith [hs.2, min_le_right ε₁ ε₂]⟩
  have hε : 0 < min ε₁ ε₂ := lt_min hε₁ hε₂
  have hγv : IsMIntegralCurveOn (fun s => integralFlow hw s x) v
      (Ioo (-(min ε₁ ε₂)) (T + min ε₁ ε₂)) := fun s hs => by
    have h := (hγ s).hasMFDerivWithinAt (s := Ioo (-(min ε₁ ε₂)) (T + min ε₁ ε₂))
    rw [← hvw _ (hsub s hs)] at h
    exact h
  have hγ' : IsMIntegralCurveOn (fun s => integralFlow hv s x) v
      (Ioo (-(min ε₁ ε₂)) (T + min ε₁ ε₂)) :=
    (isMIntegralCurve_integralFlow hv x).isMIntegralCurveOn _
  have heq := isMIntegralCurveOn_Ioo_eqOn_of_contMDiff_boundaryless (t₀ := 0)
    (⟨by linarith, by linarith⟩ : (0 : ℝ) ∈ Ioo (-(min ε₁ ε₂)) (T + min ε₁ ε₂)) hv hγ' hγv
    (by rw [integralFlow_zero, integralFlow_zero])
  exact heq ⟨by linarith, by linarith⟩

end Flow

section Hamiltonian

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {M : Type*} [TopologicalSpace M] [ChartedSpace E M] [IsManifold (modelWithCornersSelf ℝ E) ∞ M]

namespace DifferentialForm

/-- Two energies that agree on an open set have the same Hamiltonian vector at its points. -/
theorem IsSymplectic.hamiltonianVectorField_eq_of_eqOn_isOpen
    {β : DifferentialForm (modelWithCornersSelf ℝ E) M ∞ (Fin 2) ℝ} (hβ : β.IsSymplectic)
    {H H' : M → ℝ} {W : Set M} (hW : IsOpen W) (hHH : ∀ x ∈ W, H x = H' x) {x : M}
    (hx : x ∈ W) : hβ.hamiltonianVectorField H x = hβ.hamiltonianVectorField H' x := by
  have he : H =ᶠ[𝓝 x] H' := Filter.eventuallyEq_of_mem (hW.mem_nhds hx) hHH
  have hd : mfderiv (modelWithCornersSelf ℝ E) (modelWithCornersSelf ℝ ℝ) H x
      = mfderiv (modelWithCornersSelf ℝ E) (modelWithCornersSelf ℝ ℝ) H' x := by
    rw [he.mfderiv_eq]
    rfl
  unfold IsSymplectic.hamiltonianVectorField DifferentialForm.hamiltonianVectorField
  rw [hd]

variable [CompactSpace M] [T2Space M]

/-- ★★ **Two energies that agree on an open set have the same Hamiltonian flow while the
orbit stays in it.** If `H = H'` on the open set `W` and the orbit of `H'` from `x` is in `W`
at every time of `[0, T]`, the Hamiltonian flows of `H` and `H'` from `x` agree on `[0, T]`. -/
theorem IsSymplectic.hamiltonianFlow_eq_of_eqOn_isOpen
    {β : DifferentialForm (modelWithCornersSelf ℝ E) M ∞ (Fin 2) ℝ} (hβ : β.IsSymplectic)
    {H H' : M → ℝ} (hH : ContMDiff (modelWithCornersSelf ℝ E) (modelWithCornersSelf ℝ ℝ) ∞ H)
    (hH' : ContMDiff (modelWithCornersSelf ℝ E) (modelWithCornersSelf ℝ ℝ) ∞ H')
    {W : Set M} (hW : IsOpen W) (hHH : ∀ x ∈ W, H x = H' x) {x : M} {T : ℝ} (hT : 0 ≤ T)
    (hx : ∀ u, 0 ≤ u → u ≤ T → hβ.hamiltonianFlow hH' u x ∈ W) {u : ℝ} (hu0 : 0 ≤ u)
    (huT : u ≤ T) : hβ.hamiltonianFlow hH u x = hβ.hamiltonianFlow hH' u x :=
  integralFlow_eq_of_eqOn_isOpen (hβ.contMDiff_hamiltonianVectorField_tangent hH)
    (hβ.contMDiff_hamiltonianVectorField_tangent hH') hW
    (fun _ hy => hβ.hamiltonianVectorField_eq_of_eqOn_isOpen hW hHH hy) hT hx hu0 huT

end DifferentialForm

end Hamiltonian
