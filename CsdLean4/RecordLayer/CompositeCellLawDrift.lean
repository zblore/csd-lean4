/-
Copyright (c) 2026 Zayn Blore. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zayn Blore
-/
module

public import CsdLean4.RecordLayer.CompositeCellLawUniqueness
public import CsdLean4.LF4.LawStepFlow

/-!
# RecordLayer/CompositeCellLawDrift: a party's pointer on the arena, driven by a cell law

**TERM-SCOPE(Hamiltonian)** — this module uses the *restricted* sense of "Hamiltonian";
`specs/TERMS.md` records what is backed and what is not.

**Category:** 7-SigmaLayer (the record layer's own foundations). BACKLOG #19, composite
route, item (i) of its Remainder: the signalling test of
`RecordLayer/CompositeCellLawFreedom.lean`, for a pointer that moves. No new assumption.

The arena is `ℂℙ³ × T² × T²`, the carrier two qubits with the cells of
`CompositeCellLawFreedom.lean`. The carrier is idle (its two matrices are zero). The last
torus is the first party's pointer, coupled by the pointer step of `LF4/PointerStep.lean` to
a function `G` of the ray: the energy is `G(x) g(ψ₂)`. For a cell law, `G` is the first
party's rate for outcome `0`.

## What is proved

* `partyFlow_of_lift_eq_zero`: on a fibre where the profile `g` vanishes the ray stays put
  and the pointer's angle advances by `g'(ψ₂) t G(x)`.
* ★ `partyFlow_pointer_eq_iff`: where `g'(ψ₂) ≠ 0`, two runs started at rays `x` and `y`
  have the same pointer angle at every time exactly when `G x = G y`.
* ★★ `partyFlow_pointer_eq_iff_aliceBasin`: for a context field whose first-party rate is
  smooth, the pointer angles of two runs agree at every time exactly when the first party's
  fibre basin has the same measure at the two rays. So the pointer does not signal exactly
  when the cell law does not.
* ★★ `partyFlow_sq_signals`: with the squares law the pointer signals. From `ψ` its angle
  advances by `(2/3) g'(ψ₂) t` and from `(1 ⊗ H)ψ` by `(1/3) g'(ψ₂) t`
  (`partyFlow_sq_compRay`, `partyFlow_sq_compRay'`).
* ★ `partyFlow_moment_noSignal`: with the moment map the pointer angle is the same from `ψ`
  and from `(1 ⊗ U)ψ`, for every unitary `U` and every normalised `ψ`.

Exact scope: flow times, one fibre condition (`g(ψ₂) = 0`, the fibres on which the pointer
does not act back), an idle carrier, and the local operation applied to the starting ray
and not by a flow. The arena runs both laws. The result moves the no-signalling criterion
from basin measures to pointer angles; it does not derive it. That a cell law is the same
for every way of sharing the cells between two devices is still assumed
(`specs/cell-law-scoping.md`, argument D). Posit 1 and UO-20 stand.

## References

`LF4/PointerStep.lean` (`stepEnergy`, the pointer step); `LF4/LawStepFlow.lean`
(`hamiltonianFlow_stepEnergy_of_lift_eq_zero`); `LF4/ArenaCoupledFlow.lean`
(`hamiltonianFlow_coupledEnergy`); `RecordLayer/CompositeCellLawFreedom.lean` (`compRay`,
`aliceBasin`, `aliceBasin_prob`, `sqContext_signals`);
`RecordLayer/CompositeCellLawUniqueness.lean` (`compositeCellLaw_eq_self_of_factorisations`);
`RecordLayer/UnifiedCellLawGate.lean` (`cellFlow`, the same step with `sqContext`'s law on
three cells); `specs/POSITS.md` (Posit 1); `specs/cell-law-scoping.md` (argument D);
`specs/future-work.md`.
-/

@[expose] public section

open Projectivization MeasureTheory Matrix
open scoped Manifold ContDiff

namespace CSD
namespace RecordLayer

open LF4

/-- The Schrödinger unitary of the zero matrix is the identity at every time. -/
lemma schrodingerUnitary_of_eq_zero {N : ℕ} {H : Matrix (Fin N) (Fin N) ℂ}
    (hH : H.IsHermitian) (h0 : H = 0) (t : ℝ) : Matrix.schrodingerUnitary hH t = 1 := by
  subst h0
  apply Subtype.ext
  simp [Matrix.schrodingerUnitary, Matrix.schrodingerGen]

variable {f g : ℝ → ℝ}

/-! ### The flow -/

/-- **The energy of a party's pointer driven by `G`**, on an idle carrier: `G(x) g(ψ₂)` on
`ℂℙ³ × T² × T²`. -/
noncomputable def partyEnergy (G : CPN (3 + 1) → ℝ) (hf : Function.Periodic f 1)
    (hg : Function.Periodic g 1) : EchoSigma 3 → ℝ :=
  stepEnergy (coupledEnergy (0 : Matrix (Fin (3 + 1)) (Fin (3 + 1)) ℂ) 0 hf) (sectorEnergy G) hg

theorem contMDiff_partyEnergy {G : CPN (3 + 1) → ℝ}
    (hG : ContMDiff 𝓘(ℝ, Fin 3 → ℂ) 𝓘(ℝ, ℝ) ∞ G) (hf : Function.Periodic f 1)
    (hg : Function.Periodic g 1) (hc : ContDiff ℝ ∞ f) (hcg : ContDiff ℝ ∞ g) :
    ContMDiff 𝓘(ℝ, EchoModel 3) 𝓘(ℝ, ℝ) ∞ (partyEnergy G hf hg) :=
  contMDiff_stepEnergy (contMDiff_coupledEnergy 0 0 hf hc) (contMDiff_sectorEnergy hG) hg hcg

/-- **The flow of a party's pointer driven by `G`**, for the form `echoForm`. -/
noncomputable def partyFlow {G : CPN (3 + 1) → ℝ}
    (hG : ContMDiff 𝓘(ℝ, Fin 3 → ℂ) 𝓘(ℝ, ℝ) ∞ G) (hf : Function.Periodic f 1)
    (hg : Function.Periodic g 1) (hc : ContDiff ℝ ∞ f) (hcg : ContDiff ℝ ∞ g) (t : ℝ) :
    EchoSigma 3 → EchoSigma 3 :=
  (echoForm_isSymplectic 3).hamiltonianFlow (contMDiff_partyEnergy hG hf hg hc hcg) t

/-- **The flow on a fibre where the profile vanishes.** The ray stays put and the pointer's
angle advances by `g'(ψ₂) t G(x)`. -/
theorem partyFlow_of_lift_eq_zero {G : CPN (3 + 1) → ℝ}
    (hG : ContMDiff 𝓘(ℝ, Fin 3 → ℂ) 𝓘(ℝ, ℝ) ∞ G) (hf : Function.Periodic f 1)
    (hg : Function.Periodic g 1) (hc : ContDiff ℝ ∞ f) (hcg : ContDiff ℝ ∞ g) (t : ℝ)
    (x : CPN (3 + 1)) (θ : KTorus) {ψ : KTorus} (hψ : hg.lift ψ.2 = 0) :
    (partyFlow hG hf hg hc hcg t ((x, θ), ψ)).1.1 = x ∧
    (partyFlow hG hf hg hc hcg t ((x, θ), ψ)).2
      = (ψ.1 + ((hg.deriv_periodic.lift ψ.2 * (t * G x) : ℝ) : AddCircle (1 : ℝ)), ψ.2) := by
  have h := hamiltonianFlow_stepEnergy_of_lift_eq_zero (arenaForm_isSymplectic 3)
    (contMDiff_coupledEnergy 0 0 hf hc) (contMDiff_sectorEnergy hG) hg hcg t (x, θ) hψ
  simp only [hamiltonianFlow_coupledEnergy Matrix.isHermitian_zero Matrix.isHermitian_zero
    hf hc] at h
  have hU : ∀ u, Matrix.schrodingerUnitary (coupledMatrix_isHermitian
      (Matrix.isHermitian_zero (n := Fin (3 + 1)) (α := ℂ)) Matrix.isHermitian_zero hf θ.2) u
      = 1 := fun u => schrodingerUnitary_of_eq_zero _ (by simp [coupledMatrix]) u
  simp only [hU, one_smul, sectorEnergy_apply, intervalIntegral.integral_const, sub_zero,
    smul_eq_mul] at h
  have h' : partyFlow hG hf hg hc hcg t ((x, θ), ψ) = _ := h
  rw [h']
  exact ⟨rfl, rfl⟩

/-- ★ **Two runs have the same pointer angle at every time exactly when `G` agrees.** On a
fibre with `g(ψ₂) = 0` and `g'(ψ₂) ≠ 0`. -/
theorem partyFlow_pointer_eq_iff {G : CPN (3 + 1) → ℝ}
    (hG : ContMDiff 𝓘(ℝ, Fin 3 → ℂ) 𝓘(ℝ, ℝ) ∞ G) (hf : Function.Periodic f 1)
    (hg : Function.Periodic g 1) (hc : ContDiff ℝ ∞ f) (hcg : ContDiff ℝ ∞ g)
    (x y : CPN (3 + 1)) (θ θ' : KTorus) {ψ : KTorus} (hψ : hg.lift ψ.2 = 0)
    (hd : hg.deriv_periodic.lift ψ.2 ≠ 0) :
    (∀ t : ℝ, (partyFlow hG hf hg hc hcg t ((x, θ), ψ)).2
        = (partyFlow hG hf hg hc hcg t ((y, θ'), ψ)).2) ↔ G x = G y := by
  constructor
  · intro h
    by_contra hne
    have hsub : G x - G y ≠ 0 := sub_ne_zero.mpr hne
    have ht := h (1 / (2 * hg.deriv_periodic.lift ψ.2 * (G x - G y)))
    rw [(partyFlow_of_lift_eq_zero hG hf hg hc hcg _ x θ hψ).2,
      (partyFlow_of_lift_eq_zero hG hf hg hc hcg _ y θ' hψ).2] at ht
    have h1 := add_left_cancel (congrArg Prod.fst ht)
    rw [← sub_eq_zero, ← AddCircle.coe_sub, AddCircle.coe_eq_zero_iff] at h1
    obtain ⟨n, hn⟩ := h1
    have hval : hg.deriv_periodic.lift ψ.2
          * (1 / (2 * hg.deriv_periodic.lift ψ.2 * (G x - G y)) * G x)
        - hg.deriv_periodic.lift ψ.2
          * (1 / (2 * hg.deriv_periodic.lift ψ.2 * (G x - G y)) * G y) = 1 / 2 := by
      field_simp
    rw [hval, zsmul_eq_mul, mul_one] at hn
    have h2 : ((2 * n : ℤ) : ℝ) = 1 := by
      push_cast
      linarith
    have h3 : 2 * n = 1 := by exact_mod_cast h2
    omega
  · intro h t
    rw [(partyFlow_of_lift_eq_zero hG hf hg hc hcg t x θ hψ).2,
      (partyFlow_of_lift_eq_zero hG hf hg hc hcg t y θ' hψ).2, h]

/-- ★★ **The pointer does not signal exactly when the cell law does not.** For a context
field whose first-party rate is smooth, two runs have the same pointer angle at every time
exactly when the first party's fibre basin has the same measure at the two starting rays. -/
theorem partyFlow_pointer_eq_iff_aliceBasin (c : ContextField 4)
    (hG : ContMDiff 𝓘(ℝ, Fin 3 → ℂ) 𝓘(ℝ, ℝ) ∞
      (fun p : CPN (3 + 1) => aliceFirst (c.rate p)))
    (hf : Function.Periodic f 1) (hg : Function.Periodic g 1) (hc : ContDiff ℝ ∞ f)
    (hcg : ContDiff ℝ ∞ g) (x y : CPN (3 + 1)) (θ θ' : KTorus) {ψ : KTorus}
    (hψ : hg.lift ψ.2 = 0) (hd : hg.deriv_periodic.lift ψ.2 ≠ 0) :
    (∀ t : ℝ, (partyFlow hG hf hg hc hcg t ((x, θ), ψ)).2
        = (partyFlow hG hf hg hc hcg t ((y, θ'), ψ)).2)
      ↔ epistemicMeasure x (aliceBasin c) = epistemicMeasure y (aliceBasin c) := by
  have hnn : ∀ q, 0 ≤ aliceFirst (c.rate q) := fun q =>
    add_nonneg (c.nonneg q 0) (c.nonneg q 1)
  rw [partyFlow_pointer_eq_iff hG hf hg hc hcg x y θ θ' hψ hd, aliceBasin_prob,
    aliceBasin_prob, ENNReal.ofReal_eq_ofReal_iff (hnn _) (hnn _)]

/-! ### The two laws -/

/-- A moment coordinate is `C^∞` on `ℂℙ³`. -/
theorem contMDiff_momentMap_coord (i : Fin (3 + 1)) :
    ContMDiff 𝓘(ℝ, Fin 3 → ℂ) 𝓘(ℝ, ℝ) ∞ (fun p : CPN (3 + 1) => momentMap p i) := by
  have h := contMDiff_torusHamiltonian (n := 3) (m := ∞) (Pi.single i 1)
  have e : (fun p : CPN (3 + 1) => momentMap p i)
      = fun p => (1 / 2 : ℝ) * torusHamiltonian (n := 3) (Pi.single i 1) p := by
    funext p
    simp [torusHamiltonian, Pi.single_apply]
  rw [e]
  exact contMDiff_const.mul h

/-- The first party's rate under the moment map. -/
noncomputable def aliceMomentRate (p : CPN 4) : ℝ := momentMap p 0 + momentMap p 1

/-- The first party's rate under the squares law. -/
noncomputable def aliceSqRate (p : CPN 4) : ℝ := sqRate p 0 + sqRate p 1

theorem contMDiff_aliceMomentRate :
    ContMDiff 𝓘(ℝ, Fin 3 → ℂ) 𝓘(ℝ, ℝ) ∞ aliceMomentRate :=
  (contMDiff_momentMap_coord 0).add (contMDiff_momentMap_coord 1)

theorem contMDiff_aliceSqRate : ContMDiff 𝓘(ℝ, Fin 3 → ℂ) 𝓘(ℝ, ℝ) ∞ aliceSqRate := by
  have hden : ContMDiff 𝓘(ℝ, Fin 3 → ℂ) 𝓘(ℝ, ℝ) ∞
      (fun p : CPN 4 => momentMap p 0 ^ 2 + momentMap p 1 ^ 2 + momentMap p 2 ^ 2
        + momentMap p 3 ^ 2) :=
    ((((contMDiff_momentMap_coord 0).pow 2).add ((contMDiff_momentMap_coord 1).pow 2)).add
      ((contMDiff_momentMap_coord 2).pow 2)).add ((contMDiff_momentMap_coord 3).pow 2)
  have hne : ∀ p : CPN 4, momentMap p 0 ^ 2 + momentMap p 1 ^ 2 + momentMap p 2 ^ 2
      + momentMap p 3 ^ 2 ≠ 0 := fun p => by
    have := sq_sum_pos p
    rw [Fin.sum_univ_four] at this
    exact this.ne'
  have e : aliceSqRate = fun p : CPN 4 =>
      (momentMap p 0 ^ 2 + momentMap p 1 ^ 2)
        / (momentMap p 0 ^ 2 + momentMap p 1 ^ 2 + momentMap p 2 ^ 2 + momentMap p 3 ^ 2) := by
    funext p
    simp only [aliceSqRate, sqRate, Fin.sum_univ_four]
    rw [add_div]
  rw [e]
  exact (((contMDiff_momentMap_coord 0).pow 2).add ((contMDiff_momentMap_coord 1).pow 2)).div₀
    hden hne

theorem aliceSqRate_compRay : aliceSqRate compRay = 2 / 3 := by
  simp only [aliceSqRate, sqRate, compRay, momentMap_unitRay, cellWeights_compAmp,
    Fin.sum_univ_four]
  norm_num

theorem aliceSqRate_compRay' : aliceSqRate compRay' = 1 / 3 := by
  simp only [aliceSqRate, sqRate, compRay', momentMap_unitRay, cellWeights_compAmp',
    Fin.sum_univ_four]
  norm_num

/-- With the squares law, from `ψ` the pointer's angle advances by `(2/3) g'(ψ₂) t`. -/
theorem partyFlow_sq_compRay (hf : Function.Periodic f 1) (hg : Function.Periodic g 1)
    (hc : ContDiff ℝ ∞ f) (hcg : ContDiff ℝ ∞ g) (t : ℝ) (θ : KTorus) {ψ : KTorus}
    (hψ : hg.lift ψ.2 = 0) :
    (partyFlow contMDiff_aliceSqRate hf hg hc hcg t ((compRay, θ), ψ)).2
      = (ψ.1 + ((hg.deriv_periodic.lift ψ.2 * (t * (2 / 3)) : ℝ) : AddCircle (1 : ℝ)),
          ψ.2) := by
  rw [(partyFlow_of_lift_eq_zero contMDiff_aliceSqRate hf hg hc hcg t compRay θ hψ).2,
    aliceSqRate_compRay]

/-- From `(1 ⊗ H)ψ` it advances by `(1/3) g'(ψ₂) t`. -/
theorem partyFlow_sq_compRay' (hf : Function.Periodic f 1) (hg : Function.Periodic g 1)
    (hc : ContDiff ℝ ∞ f) (hcg : ContDiff ℝ ∞ g) (t : ℝ) (θ : KTorus) {ψ : KTorus}
    (hψ : hg.lift ψ.2 = 0) :
    (partyFlow contMDiff_aliceSqRate hf hg hc hcg t ((compRay', θ), ψ)).2
      = (ψ.1 + ((hg.deriv_periodic.lift ψ.2 * (t * (1 / 3)) : ℝ) : AddCircle (1 : ℝ)),
          ψ.2) := by
  rw [(partyFlow_of_lift_eq_zero contMDiff_aliceSqRate hf hg hc hcg t compRay' θ hψ).2,
    aliceSqRate_compRay']

/-- ★★ **With the squares law the first party's pointer signals.** The two starting rays
differ by the Hadamard matrix on the second qubit, and at some time the pointer angles of
the two runs differ. -/
theorem partyFlow_sq_signals (hf : Function.Periodic f 1) (hg : Function.Periodic g 1)
    (hc : ContDiff ℝ ∞ f) (hcg : ContDiff ℝ ∞ g) (θ θ' : KTorus) {ψ : KTorus}
    (hψ : hg.lift ψ.2 = 0) (hd : hg.deriv_periodic.lift ψ.2 ≠ 0) :
    bobAct hadamard2 compAmp = compAmp' ∧
    ∃ t : ℝ, (partyFlow contMDiff_aliceSqRate hf hg hc hcg t ((compRay, θ), ψ)).2
      ≠ (partyFlow contMDiff_aliceSqRate hf hg hc hcg t ((compRay', θ'), ψ)).2 := by
  refine ⟨bobAct_hadamard2_compAmp, ?_⟩
  by_contra hno
  push Not at hno
  have := (partyFlow_pointer_eq_iff contMDiff_aliceSqRate hf hg hc hcg compRay compRay'
    θ θ' hψ hd).mp hno
  rw [aliceSqRate_compRay, aliceSqRate_compRay'] at this
  norm_num at this

/-- ★ **With the moment map the pointer does not signal.** For every unitary `U` on the
second qubit and every normalised `ψ`, the runs from `ψ` and from `(1 ⊗ U)ψ` have the same
pointer angle at every time. -/
theorem partyFlow_moment_noSignal {U : Matrix (Fin 2) (Fin 2) ℂ} (hU : Uᴴ * U = 1)
    (φ : Fin 4 → ℂ) (h : ∑ k, cellWeights φ k = 1)
    (h' : ∑ k, cellWeights (bobAct U φ) k = 1) (hf : Function.Periodic f 1)
    (hg : Function.Periodic g 1) (hc : ContDiff ℝ ∞ f) (hcg : ContDiff ℝ ∞ g) (t : ℝ)
    (θ θ' : KTorus) {ψ : KTorus} (hψ : hg.lift ψ.2 = 0) :
    (partyFlow contMDiff_aliceMomentRate hf hg hc hcg t ((unitRay (bobAct U φ) h', θ), ψ)).2
      = (partyFlow contMDiff_aliceMomentRate hf hg hc hcg t ((unitRay φ h, θ'), ψ)).2 := by
  have e : aliceMomentRate (unitRay (bobAct U φ) h') = aliceMomentRate (unitRay φ h) := by
    have := rowWeight_bobAct hU φ
    simp only [aliceMomentRate, momentMap_unitRay]
    exact this
  rw [(partyFlow_of_lift_eq_zero contMDiff_aliceMomentRate hf hg hc hcg t _ θ hψ).2,
    (partyFlow_of_lift_eq_zero contMDiff_aliceMomentRate hf hg hc hcg t _ θ' hψ).2, e]

end RecordLayer
end CSD
