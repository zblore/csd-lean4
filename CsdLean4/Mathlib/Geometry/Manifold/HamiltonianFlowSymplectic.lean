/-
Copyright (c) 2026 Zayn Blore. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zayn Blore
-/
module

public import CsdLean4.Mathlib.Geometry.Manifold.HamiltonianFlowVolume

/-!
# The Hamiltonian flow preserves the symplectic form on tangent vectors

**TERM-SCOPE(Hamiltonian)** — this module uses the *restricted* sense of "Hamiltonian";
`specs/TERMS.md` records what is backed and what is not.

**Category:** 1-Mathlib (CSD-free; staged as a Mathlib-upstream candidate).

`HamiltonianFlowVolume.lean` proves that the flow of a smooth energy on a compact symplectic
manifold preserves the form in charts for small non-negative times, and from that the volume at
every time. This file states the invariance of the form itself on tangent vectors, at every
time.

* `DifferentialForm.PreservesForm β g` — `g` is differentiable at every point and
  `β (g x) (dg u, dg v) = β x (u, v)`;
* `preservesForm_id`, `PreservesForm.comp`, `preservesForm_iterate`;
* `localRep_chartAt_self` — the local representative at the chart's own base point is the form;
* ★ `preservesForm_of_chart` — the chart statement of `FormInvariance.lean` gives the statement
  on tangent vectors;
* `IsSymplectic.hamiltonianVectorField_neg`, `IsSymplectic.hamiltonianFlow_neg` — the flow of
  `-H` at time `t` is the flow of `H` at time `-t`;
* ★★ `IsSymplectic.preservesForm_hamiltonianFlow` — **the flow of every smooth energy, at every
  time, preserves the symplectic form**.

## Exact scope

Self models, a compact Hausdorff manifold, a smooth energy. `PreservesForm` asks for
differentiability at every point, not for continuity of the derivative.

References: `Geometry/Manifold/HamiltonianFlowVolume.lean`
(`exists_nhds_forall_integralFlow_localRep_eq`, `forall_chart_of_forall_exists_chart`);
`Geometry/Manifold/ExteriorDerivative.lean` (`trivializationAt_snd`, `localRep`);
`specs/BACKLOG.md` (#445); `specs/future-work.md`.
-/

@[expose] public section

open Set Filter Topology Bundle
open scoped ContDiff Manifold Bundle

namespace DifferentialForm

section Predicate

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {M : Type*} [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ, E) ∞ M]

/-- **`g` preserves the 2-form `β`**: `g` is differentiable at every point and
`β (g x) (dg u, dg v) = β x (u, v)` for all tangent vectors `u`, `v` at `x`. -/
def PreservesForm (β : DifferentialForm 𝓘(ℝ, E) M ∞ (Fin 2) ℝ) (g : M → M) : Prop :=
  ∀ x : M, MDifferentiableAt 𝓘(ℝ, E) 𝓘(ℝ, E) g x ∧
    ∀ u v : TangentSpace 𝓘(ℝ, E) x,
      (β (g x) ![mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) g x u, mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) g x v] : ℝ)
        = β x ![u, v]

variable {β : DifferentialForm 𝓘(ℝ, E) M ∞ (Fin 2) ℝ}

theorem preservesForm_id (β : DifferentialForm 𝓘(ℝ, E) M ∞ (Fin 2) ℝ) :
    PreservesForm β id := fun x =>
  ⟨mdifferentiableAt_id, fun u v => by rw [mfderiv_id]; rfl⟩

theorem PreservesForm.comp {g f : M → M} (hg : PreservesForm β g) (hf : PreservesForm β f) :
    PreservesForm β (g ∘ f) := fun x => by
  refine ⟨(hg (f x)).1.comp x (hf x).1, fun u v => ?_⟩
  rw [mfderiv_comp x (hg (f x)).1 (hf x).1]
  exact ((hg (f x)).2 _ _).trans ((hf x).2 u v)

theorem preservesForm_iterate {g : M → M} (hg : PreservesForm β g) (n : ℕ) :
    PreservesForm β g^[n] := by
  induction n with
  | zero => exact preservesForm_id β
  | succ n ih =>
    rw [Function.iterate_succ]
    exact ih.comp hg

/-- The local representative at the chart's own base point is the form there. -/
theorem localRep_chartAt_self (β : DifferentialForm 𝓘(ℝ, E) M ∞ (Fin 2) ℝ) (y : M) :
    localRep (fun x => β x) y (chartAt E y y) = toFlat (β y) := by
  have h := trivializationAt_snd (fun x => β x) y y (mem_chart_source E y)
  have hid : fderiv ℝ (chartAt E y ∘ (chartAt E y).symm) (chartAt E y y)
      = ContinuousLinearMap.id ℝ E := by
    have hev : (chartAt E y ∘ (chartAt E y).symm) =ᶠ[𝓝 (chartAt E y y)] id := by
      filter_upwards [(chartAt E y).open_target.mem_nhds (mem_chart_target E y)] with w hw
      exact (chartAt E y).right_inv hw
    rw [hev.fderiv_eq, fderiv_id]
  simp only [localRep]
  rw [(chartAt E y).left_inv (mem_chart_source E y), h, hid]
  ext m
  rfl

/-- ★ **From charts to tangent vectors.** A continuous map that is differentiable in every pair
of charts and pulls the local representative of `β` back to itself preserves `β`. -/
theorem preservesForm_of_chart {g : M → M} (hg : Continuous g)
    (h : ∀ x₀ z : M, ∀ w ∈ (chartAt E x₀).target,
      g ((chartAt E x₀).symm w) ∈ (chartAt E z).source →
      DifferentiableAt ℝ (chartAt E z ∘ g ∘ (chartAt E x₀).symm) w ∧
      (localRep (fun x => β x) z
          ((chartAt E z ∘ g ∘ (chartAt E x₀).symm) w)).compContinuousLinearMap
          (fderiv ℝ (chartAt E z ∘ g ∘ (chartAt E x₀).symm) w)
        = localRep (fun x => β x) x₀ w) :
    PreservesForm β g := by
  intro x
  have hxs : (chartAt E x).symm (chartAt E x x) = x := (chartAt E x).left_inv (mem_chart_source E x)
  have hsrc : g ((chartAt E x).symm (chartAt E x x)) ∈ (chartAt E (g x)).source := by
    rw [hxs]
    exact mem_chart_source E (g x)
  obtain ⟨hd, hpull⟩ := h x (g x) (chartAt E x x) (mem_chart_target E x) hsrc
  have hpt : (chartAt E (g x) ∘ g ∘ (chartAt E x).symm) (chartAt E x x)
      = chartAt E (g x) (g x) := by
    simp only [Function.comp_apply, hxs]
  rw [hpt, localRep_chartAt_self, localRep_chartAt_self] at hpull
  have hwr : writtenInExtChartAt 𝓘(ℝ, E) 𝓘(ℝ, E) x g
      = chartAt E (g x) ∘ g ∘ (chartAt E x).symm := rfl
  have hmd : MDifferentiableAt 𝓘(ℝ, E) 𝓘(ℝ, E) g x := by
    refine (mdifferentiableAt_iff g x).2 ⟨hg.continuousAt, ?_⟩
    rw [hwr]
    exact hd.differentiableWithinAt
  have hmf : ∀ u : TangentSpace 𝓘(ℝ, E) x, (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) g x u : E)
      = fderiv ℝ (chartAt E (g x) ∘ g ∘ (chartAt E x).symm) (chartAt E x x) u := by
    intro u
    have h1 : (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) g x : E →L[ℝ] E)
        = fderiv ℝ (chartAt E (g x) ∘ g ∘ (chartAt E x).symm) (chartAt E x x) := by
      rw [hmd.mfderiv, hwr]
      simp only [modelWithCornersSelf_coe, Set.range_id, fderivWithin_univ]
      rfl
    exact congrArg (fun D : E →L[ℝ] E => D u) h1
  refine ⟨hmd, fun u v => ?_⟩
  have key := congrArg (fun ξ : E [⋀^Fin 2]→L[ℝ] ℝ => ξ ![u, v]) hpull
  simp only [ContinuousAlternatingMap.compContinuousLinearMap_apply] at key
  refine Eq.trans ?_ key
  refine congrArg (fun m : Fin 2 → E => toFlat (β (g x)) m) ?_
  funext i
  fin_cases i
  · exact hmf u
  · exact hmf v

end Predicate

section Flow

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {M : Type*} [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ, E) ∞ M]
  {β : DifferentialForm 𝓘(ℝ, E) M ∞ (Fin 2) ℝ}

/-- The Hamiltonian vector field of `-H` is minus that of `H`. -/
theorem IsSymplectic.hamiltonianVectorField_neg (hβ : β.IsSymplectic) {H : M → ℝ}
    (hH : ∀ x, MDifferentiableAt 𝓘(ℝ, E) 𝓘(ℝ, ℝ) H x) :
    hβ.hamiltonianVectorField (-H) = fun x => -hβ.hamiltonianVectorField H x := by
  symm
  refine IsHamiltonianVectorField.eq_isSymplectic_hamiltonianVectorField hβ fun x v => ?_
  have h1 := hβ.hamiltonianVectorField_isHamiltonianVectorField H x v
  have h2 := apply_smul_left (fun x => β x) x (-1 : ℝ) (hβ.hamiltonianVectorField H x) v
  simp only [neg_one_smul] at h2
  have h3 : mfderiv 𝓘(ℝ, E) 𝓘(ℝ, ℝ) (-H) x v = -(mfderiv 𝓘(ℝ, E) 𝓘(ℝ, ℝ) H x v) := by
    have h4 := (hH x).hasMFDerivAt.neg
    rw [h4.mfderiv]
    rfl
  rw [h3, ← h1]
  exact h2

variable [CompactSpace M] [T2Space M]

/-- The flow of `-H` at time `t` is the flow of `H` at time `-t`. -/
theorem IsSymplectic.hamiltonianFlow_neg (hβ : β.IsSymplectic) {H : M → ℝ}
    (hH : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, ℝ) ∞ H) (t : ℝ) (x : M) :
    hβ.hamiltonianFlow hH.neg t x = hβ.hamiltonianFlow hH (-t) x := by
  have hγ := (isMIntegralCurve_integralFlow
    (hβ.contMDiff_hamiltonianVectorField_tangent hH) x).comp_mul (-1)
  have hfield : ((-1 : ℝ) • hβ.hamiltonianVectorField H) = hβ.hamiltonianVectorField (-H) := by
    rw [hβ.hamiltonianVectorField_neg fun x => (hH x).mdifferentiableAt (by simp)]
    funext y
    exact neg_one_smul ℝ _
  rw [hfield] at hγ
  have h0 : ((fun s => integralFlow (hβ.contMDiff_hamiltonianVectorField_tangent hH) s x)
      ∘ (· * (-1 : ℝ))) 0 = x := by
    simp [integralFlow_zero]
  have h := integralFlow_eq_of_isMIntegralCurve
    (hβ.contMDiff_hamiltonianVectorField_tangent hH.neg) hγ h0
  have ht := congrFun h t
  simp only [Function.comp_apply, mul_neg, mul_one] at ht
  exact ht.symm

/-- There is `ε₀ > 0` such that the flow preserves the form for `t ∈ [0, ε₀]`. -/
theorem IsSymplectic.exists_forall_preservesForm_hamiltonianFlow (hβ : β.IsSymplectic)
    {H : M → ℝ} (hH : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, ℝ) ∞ H) :
    ∃ ε₀ > (0 : ℝ), ∀ t ∈ Icc (0 : ℝ) ε₀, PreservesForm β (hβ.hamiltonianFlow hH t) := by
  have hv := hβ.contMDiff_hamiltonianVectorField_tangent hH
  choose U hU hUo hUs ε hε hloc using exists_nhds_forall_integralFlow_localRep_eq β H hβ hH hv
  obtain ⟨s, hs⟩ := CompactSpace.elim_nhds_subcover U hU
  by_cases hne : s.Nonempty
  · set ε₀ : ℝ := s.inf' hne ε with hε₀
    have hε₀pos : 0 < ε₀ := by
      rw [hε₀, Finset.lt_inf'_iff]
      exact fun y _ => hε y
    refine ⟨ε₀, hε₀pos, fun t ht => ?_⟩
    have hloc' : ∀ p : M, ∃ y : M, p ∈ (chartAt E y).source ∧
        integralFlow hv t p ∈ (chartAt E y).source ∧
        DifferentiableAt ℝ (chartAt E y ∘ integralFlow hv t ∘ (chartAt E y).symm) (chartAt E y p) ∧
        (localRep (fun x => β x) y (chartAt E y (integralFlow hv t p))).compContinuousLinearMap
          (fderiv ℝ (chartAt E y ∘ integralFlow hv t ∘ (chartAt E y).symm) (chartAt E y p))
          = localRep (fun x => β x) y (chartAt E y p) := by
      intro p
      have hp : p ∈ ⋃ y₀ ∈ s, U y₀ := by rw [hs]; trivial
      obtain ⟨y₀, hy₀s, hpU⟩ := Set.mem_iUnion₂.mp hp
      have hle : ε₀ ≤ ε y₀ := Finset.inf'_le _ hy₀s
      obtain ⟨h1, h2, h3⟩ := hloc y₀ p hpU t ⟨ht.1, ht.2.trans hle⟩
      exact ⟨y₀, hUs y₀ hpU, h1, h2, h3⟩
    exact preservesForm_of_chart (continuous_integralFlow_point hv t)
      (forall_chart_of_forall_exists_chart (fun x => β x) (integralFlow hv t)
        (continuous_integralFlow_point hv t) hloc')
  · rw [Finset.not_nonempty_iff_eq_empty] at hne
    subst hne
    have hempty : IsEmpty M := ⟨fun x => by
      have : x ∈ (⋃ y₀ ∈ (∅ : Finset M), U y₀) := by rw [hs]; trivial
      simp at this⟩
    exact ⟨1, one_pos, fun t _ x => (hempty.false x).elim⟩

/-- The flow preserves the form at every non-negative time. -/
theorem IsSymplectic.preservesForm_hamiltonianFlow_of_nonneg (hβ : β.IsSymplectic)
    {H : M → ℝ} (hH : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, ℝ) ∞ H) {t : ℝ} (ht : 0 ≤ t) :
    PreservesForm β (hβ.hamiltonianFlow hH t) := by
  obtain ⟨ε₀, hε₀, h⟩ := hβ.exists_forall_preservesForm_hamiltonianFlow hH
  have hv := hβ.contMDiff_hamiltonianVectorField_tangent hH
  obtain ⟨n, hn⟩ : ∃ n : ℕ, t / ε₀ < n := exists_nat_gt _
  have hnpos : (0 : ℝ) < n := lt_of_le_of_lt (div_nonneg ht hε₀.le) hn
  have hstep : t / n ∈ Icc (0 : ℝ) ε₀ := by
    refine ⟨div_nonneg ht hnpos.le, ?_⟩
    rw [div_le_iff₀ hnpos]
    rw [div_lt_iff₀ hε₀] at hn
    linarith
  have hiter : ∀ k : ℕ, (integralFlow hv (t / n))^[k] = integralFlow hv (k * (t / n)) := by
    intro k
    induction k with
    | zero =>
      funext x
      simp [integralFlow_zero]
    | succ k ih =>
      funext x
      rw [Function.iterate_succ_apply', ih, ← integralFlow_add]
      congr 1
      push_cast
      ring
  have hfun : hβ.hamiltonianFlow hH t = (integralFlow hv (t / n))^[n] := by
    rw [hiter n]
    funext x
    show integralFlow hv t x = _
    congr 1
    field_simp
  rw [hfun]
  exact preservesForm_iterate (h _ hstep) n

/-- ★★ **The Hamiltonian flow preserves the symplectic form.** On a compact symplectic manifold
the flow of every smooth energy, at every time, is differentiable at every point and
`β (φ x) (dφ u, dφ v) = β x (u, v)`. -/
theorem IsSymplectic.preservesForm_hamiltonianFlow (hβ : β.IsSymplectic)
    {H : M → ℝ} (hH : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, ℝ) ∞ H) (t : ℝ) :
    PreservesForm β (hβ.hamiltonianFlow hH t) := by
  rcases le_total 0 t with ht | ht
  · exact hβ.preservesForm_hamiltonianFlow_of_nonneg hH ht
  · have h := hβ.preservesForm_hamiltonianFlow_of_nonneg hH.neg (neg_nonneg.2 ht)
    have hfun : hβ.hamiltonianFlow hH.neg (-t) = hβ.hamiltonianFlow hH t := by
      funext x
      rw [hβ.hamiltonianFlow_neg hH (-t) x, neg_neg]
    rw [hfun] at h
    exact h

end Flow

end DifferentialForm
