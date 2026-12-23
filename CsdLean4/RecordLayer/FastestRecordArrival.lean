/-
Copyright (c) 2026 Zayn Blore. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zayn Blore
-/
module

public import CsdLean4.RecordLayer.SharpDiracCone
public import CsdLean4.RecordLayer.DiracMasslessTails
public import CsdLean4.RecordLayer.DiracDoppler

/-!
# One packet, one chain: the cone above and the arrival below

**Category:** 7-SigmaLayer (the record layer). BACKLOG #447, RS6 ("The limiting speed of
physical information"), Tasks B and C; obligation UO-32, both halves for the occupancy of a
region; node N4 of `specs/operational-spacetime-architecture.md`. No new assumption.

`RecordLayer/SharpDiracCone.lean` bounds what a local kick can do to a remote observable.
`RecordLayer/DiracMasslessTails.lean` says where a massless packet is. Here both are stated
for **one state under one Hamiltonian**: the massless packet `ringPacket c 0 ℓ W β` of
right-moving modes on the chain `diracHam (c/(2a)) 0`, `a = ℓ/L` the spacing, and the weight it
has on a set `Y` of sites.

* `stateNorm`, `stateNorm_nonneg`, `stateNorm_add_le`, `stateNorm_mulVec_le`,
  `regionWeight_eq_norm_sq`, `sitePr_add_compl`, `chainProp_eq_exp`, `siteLocal_zero`,
  `norm_chainProp_le_one` — the weight of a state on a set of sites as a norm; the chain's
  propagator as the group of `SharpDiracCone.lean`;
* ★★★ `stateNorm_sitePr_chainProp_le`, ★★★ `sqrt_regionWeight_chainProp_le` — **the cone for
  any state.** For any state `φ` of the
  chain `diracHam J μ`, sets `X`, `Y` and a weight `w` that changes by at most `1` along an
  edge, is at most `0` on `X` and at least `d` on `Y`:
  `√(weight of e^{−itH} φ on Y) ≤ exp(−λ d + 2|J| sinh(λ) t) √(weight of φ) + √(weight of φ
  off X)`. The second term is the state's initial tail; no kick is needed;
* `two_mul_abs_scaledHop` — `2 |c/(2a)| = c L/ℓ` sites per unit of time;
* ★★★ `massless_record_two_sided` — **both halves for the massless packet.** With the
  hypotheses of `dirac_massless_limit`:
  1. *not before:* at every `t ≥ 0`, `√(weight on Y) ≤ exp(−λ d + (c L/ℓ) sinh(λ) t)
     + √(initial weight off X)`;
  2. *arrival:* at every `t` at which every site off `Y` is at an angle from the predicted
     position `(2π/ℓ) c cos(a p₀) t` whose cosine is at most `γ < 1`, the weight on `Y` is at
     least `1 − (1 − Re T(0) + |t| · masslessErr)/(1 − γ)`;
  3. *the speed:* `c − c (a p₀)²/2 ≤ c cos(a p₀) ≤ c`.

## What this settles of Tasks B and C, and what it does not

* **One arena, one Hamiltonian, one state, one observable** in both halves: the chain
  `diracHam (c/(2a)) 0`, the packet, the weight on `Y`.
* **The two speeds, with the spacing restored.** The cone's rate is `2|J| = c/a` sites per unit
  time, that is `c` in length, at every `λ` up to the factor `sinh(λ)/λ`. The packet's
  predicted speed is `c cos(a p₀)`, within `c (a p₀)²/2` of `c`. As the spacing `a → 0` at
  fixed physical momentum `p₀`, width `D` and ring length `ℓ`, the deficit and the error rate
  `masslessErr = c (2π/ℓ) a (D + 2π/ℓ)` both tend to `0` (`tendsto_masslessErr`).
* **The tails are in the statement.** The upper half carries `√(initial weight off X)`; the
  lower half carries `1 − Re T(0)`, which is `1/N` for the flat packet of `N` modes
  (`flat_massless_localised`).
* **Not a time window for a named detector.** Conjuncts 1 and 2 are in two geometries: a
  weight on the sites (ring distance) and angles on the ring. An instance in which `Y` is one
  arc, with the two times computed and their ratio to the distance shown to tend to `1/c`
  along a family, is owed. The instance `bMess` of `DiracMasslessTails.lean` satisfies the
  hypotheses (rate within `4 · 10⁻²³` of `10⁻¹³`, weight at least `1 − 10⁻³` on its arc).
* **Occupancy, not yet a pointer's record.** The weight on `Y` is the expectation a pointer
  on `Y` integrates. The upper half for a pointer at a fixed resolution is
  `RecordLayer/RecordSpeedResources.lean`; the lower half for a pointer is owed.
* **Massless, right-moving modes, one dimension.**

References: `specs/BACKLOG.md` #447 (RS6), #278; `specs/unified-record-spacetime-plan.md`
(§9.7, UO-32, UA-8, UD-372, UD-374); `RecordLayer/SharpDiracCone.lean`
(`norm_sitePr_propagator_sitePr_le`); `RecordLayer/DiracMasslessTails.lean`
(`le_regionWeight_massless`, `bMess_near`); `CV/DiracMassless.lean` (`dirac_massless_limit`,
`c_mul_cos_mem`, `masslessErr`, `tendsto_masslessErr`, `flat_massless_localised`);
`RecordLayer/DiracArrival.lean` (`chainProp`, `regionWeight`); `RecordLayer/DiracDoppler.lean`
(`chainProp_ringPacket`); `specs/future-work.md`.
-/

@[expose] public section

noncomputable section

open CSD.CV CSD.LF4 CSD.SigmaLayer Matrix.UnitaryGroup MeasureTheory NormedSpace Set
open scoped Matrix Matrix.Norms.L2Operator
open scoped Topology Kronecker

namespace CSD.RecordLayer

section Cone

variable {L : ℕ} [NeZero L]

/-- The Euclidean norm of a state of the chain. -/
def stateNorm (φ : ZMod L × Fin 2 → ℂ) : ℝ :=
  ‖(EuclideanSpace.equiv (ZMod L × Fin 2) ℂ).symm φ‖

theorem stateNorm_nonneg (φ : ZMod L × Fin 2 → ℂ) : 0 ≤ stateNorm φ := norm_nonneg _

theorem stateNorm_add_le (φ ψ : ZMod L × Fin 2 → ℂ) :
    stateNorm (φ + ψ) ≤ stateNorm φ + stateNorm ψ := by
  unfold stateNorm
  rw [map_add]
  exact norm_add_le _ _

theorem stateNorm_mulVec_le (M : Matrix (ZMod L × Fin 2) (ZMod L × Fin 2) ℂ)
    (φ : ZMod L × Fin 2 → ℂ) : stateNorm (M *ᵥ φ) ≤ ‖M‖ * stateNorm φ :=
  M.l2_opNorm_mulVec ((EuclideanSpace.equiv (ZMod L × Fin 2) ℂ).symm φ)

/-- The weight of a state on a set of sites is the squared norm of its projection. -/
theorem regionWeight_eq_norm_sq (φ : ZMod L × Fin 2 → ℂ) (A : Finset (ZMod L))
    (S : Set (ZMod L)) [DecidablePred (· ∈ S)] (h : ∀ k, k ∈ S ↔ k ∈ A) :
    regionWeight φ A = stateNorm (sitePr S *ᵥ φ) ^ 2 := by
  unfold stateNorm
  rw [EuclideanSpace.norm_sq_eq, Fintype.sum_prod_type, regionWeight,
    ← Finset.sum_subset (Finset.subset_univ A)]
  · refine Finset.sum_congr rfl fun k hk => ?_
    simp [siteWeight, sitePr, Matrix.mulVec_diagonal, (h k).2 hk]
  · intro k _ hk
    simp [sitePr, Matrix.mulVec_diagonal, mt (h k).1 hk]

omit [NeZero L] in
/-- The projectors on a set of sites and on its complement add up to `1`. -/
theorem sitePr_add_compl (A : Finset (ZMod L)) :
    sitePr {k : ZMod L | k ∈ A} + sitePr {k : ZMod L | k ∉ A} = 1 := by
  rw [sitePr, sitePr, Matrix.diagonal_add, ← Matrix.diagonal_one]
  congr 1
  funext p
  by_cases h : p.1 ∈ A <;> simp [h]

/-- The chain's propagator is the group of `SharpDiracCone.lean` with no term added. -/
theorem chainProp_eq_exp (J μ t : ℝ) :
    chainProp (L := L) J μ t = exp (t • ((-Complex.I) • (diracHam J μ + 0))) := by
  rw [chainProp, add_zero, ← smul_assoc, Complex.real_smul]
  congr 2
  ring

omit [NeZero L] in
theorem siteLocal_zero : SiteLocal (0 : Matrix (ZMod L × Fin 2) (ZMod L × Fin 2) ℂ) :=
  fun _ _ _ => rfl

theorem norm_chainProp_le_one (J μ t : ℝ) : ‖chainProp (L := L) J μ t‖ ≤ 1 := by
  rw [chainProp_eq_exp, add_zero]
  exact (Matrix.l2_opNorm_exp_smul_skew _
    (Matrix.conjTranspose_neg_I_smul (diracHam_isHermitian J μ)) t).le

/-- ★★★ **The cone for any state of the chain.** A weight `w` on the sites that changes by at
most `1` along an edge, at most `0` on `X` and at least `d` on `Y`; `λ ≥ 0`, `t ≥ 0`. For any
state `φ`, the norm of `e^{−itH} φ` on `Y` is at most
`exp(−λ d + 2|J| sinh(λ) t) ‖φ‖` plus the norm of `φ` off `X`. -/
theorem stateNorm_sitePr_chainProp_le (J μ : ℝ) {w : ZMod L → ℝ} (hw : EdgeLip w) {lam : ℝ}
    (hlam : 0 ≤ lam) {t : ℝ} (ht : 0 ≤ t) {X Y : Finset (ZMod L)} {d : ℝ}
    (hX : ∀ x ∈ X, w x ≤ 0) (hY : ∀ y ∈ Y, d ≤ w y) (φ : ZMod L × Fin 2 → ℂ) :
    stateNorm (sitePr {k : ZMod L | k ∈ Y} *ᵥ (chainProp J μ t *ᵥ φ))
      ≤ Real.exp (-lam * d + 2 * |J| * Real.sinh lam * t) * stateNorm φ
        + stateNorm (sitePr {k : ZMod L | k ∉ X} *ᵥ φ) := by
  have e : sitePr {k : ZMod L | k ∈ Y} *ᵥ (chainProp J μ t *ᵥ φ)
      = (sitePr {k : ZMod L | k ∈ Y} * chainProp J μ t * sitePr {k : ZMod L | k ∈ X}) *ᵥ φ
        + (sitePr {k : ZMod L | k ∈ Y} * chainProp J μ t)
          *ᵥ (sitePr {k : ZMod L | k ∉ X} *ᵥ φ) := by
    rw [Matrix.mulVec_mulVec, Matrix.mulVec_mulVec, ← Matrix.add_mulVec, ← Matrix.mul_add,
      sitePr_add_compl, Matrix.mul_one]
  have hB : ‖sitePr {k : ZMod L | k ∈ Y} * chainProp J μ t * sitePr {k : ZMod L | k ∈ X}‖
      ≤ Real.exp (-lam * d + 2 * |J| * Real.sinh lam * t) := by
    rw [chainProp_eq_exp]
    exact norm_sitePr_propagator_sitePr_le J μ Matrix.isHermitian_zero siteLocal_zero hw hlam
      ht (fun x hx => hX x hx) (fun y hy => hY y hy)
  have hU : ‖sitePr {k : ZMod L | k ∈ Y} * chainProp J μ t‖ ≤ 1 := by
    refine (norm_mul_le _ _).trans ?_
    have h1 := norm_sitePr_le_one {k : ZMod L | k ∈ Y}
    have h2 := norm_chainProp_le_one (L := L) J μ t
    nlinarith [norm_nonneg (sitePr {k : ZMod L | k ∈ Y}), norm_nonneg (chainProp (L := L) J μ t)]
  rw [e]
  refine (stateNorm_add_le _ _).trans (add_le_add ?_ ?_)
  · exact (stateNorm_mulVec_le _ φ).trans (mul_le_mul_of_nonneg_right hB (stateNorm_nonneg φ))
  · refine (stateNorm_mulVec_le _ _).trans ?_
    nlinarith [stateNorm_nonneg (sitePr {k : ZMod L | k ∉ X} *ᵥ φ)]

/-- ★★★ **The cone for any state, in weights.** The same in the weights of the state on the
two sets: `√(weight of e^{−itH} φ on Y) ≤ exp(−λ d + 2|J| sinh(λ) t) √(weight of φ)
+ √(weight of φ off X)`. -/
theorem sqrt_regionWeight_chainProp_le (J μ : ℝ) {w : ZMod L → ℝ} (hw : EdgeLip w) {lam : ℝ}
    (hlam : 0 ≤ lam) {t : ℝ} (ht : 0 ≤ t) {X Y : Finset (ZMod L)} {d : ℝ}
    (hX : ∀ x ∈ X, w x ≤ 0) (hY : ∀ y ∈ Y, d ≤ w y) (φ : ZMod L × Fin 2 → ℂ) :
    Real.sqrt (regionWeight (chainProp J μ t *ᵥ φ) Y)
      ≤ Real.exp (-lam * d + 2 * |J| * Real.sinh lam * t)
          * Real.sqrt (regionWeight φ Finset.univ)
        + Real.sqrt (regionWeight φ Xᶜ) := by
  have h := stateNorm_sitePr_chainProp_le J μ hw hlam ht hX hY φ
  rw [regionWeight_eq_norm_sq _ Y {k : ZMod L | k ∈ Y} (fun _ => Iff.rfl),
    regionWeight_eq_norm_sq φ Xᶜ {k : ZMod L | k ∉ X} (fun k => by
      rw [Finset.mem_compl]
      exact Iff.rfl),
    regionWeight_eq_norm_sq φ Finset.univ Set.univ (fun k => by simp),
    Real.sqrt_sq (stateNorm_nonneg _), Real.sqrt_sq (stateNorm_nonneg _),
    Real.sqrt_sq (stateNorm_nonneg _)]
  have e1 : sitePr (Set.univ : Set (ZMod L)) = 1 := by
    ext p q
    simp [sitePr, Matrix.diagonal_apply, Matrix.one_apply]
  rw [e1, Matrix.one_mulVec]
  exact h

/-! ### The massless packet: both halves -/

omit [NeZero L] in
/-- The hop `c/(2a)` at the spacing `a = ℓ/L`: `2|J| = c L/ℓ` sites per unit of time. -/
theorem two_mul_abs_scaledHop {c ℓ : ℝ} (hc : 0 < c) (hℓ : 0 < ℓ) (hL : 0 < L) :
    2 * |scaledHop c (ℓ / L)| = c * L / ℓ := by
  have hLr : (0 : ℝ) < L := by exact_mod_cast hL
  rw [scaledHop, abs_of_pos (by positivity)]
  field_simp

/-- ★★★ **One massless packet under one chain: the cone above, the arrival below.** The
packet `ringPacket c 0 ℓ W β` of right-moving modes within `D` of the momentum `p₀`, normalised,
on the chain of spacing `a = ℓ/L` and hop `c/(2a)`. Sets `X`, `Y` of sites and a weight `w`
that changes by at most `1` along an edge, at most `0` on `X` and at least `d` on `Y`.

1. *Not before.* At every `t ≥ 0`, for every `λ ≥ 0`,
   `√(weight on Y) ≤ exp(−λ d + (c L/ℓ) sinh(λ) t) + √(weight at time 0 off X)`.
2. *Arrival.* At every `t` at which every site `k` off `Y` has
   `cos(2π k/L − (2π/ℓ) c cos(a p₀) t) ≤ γ`, `γ < 1`, the weight on `Y` is at least
   `1 − (1 − Re T(0) + |t| · masslessErr c ℓ D a)/(1 − γ)`.
3. *The speed.* `c − c (a p₀)²/2 ≤ c cos(a p₀) ≤ c`. -/
theorem massless_record_two_sided {c ℓ D p₀ : ℝ} (hc : 0 < c) (hℓ : 0 < ℓ) (hD0 : 0 ≤ D)
    {W : Finset ℤ} {lo : ℤ} (hWin : ∀ m ∈ W, lo ≤ m ∧ m + 1 < lo + L) (hR : RightWindow L W)
    (hWD : ∀ m ∈ W, |2 * Real.pi * m / ℓ - p₀| ≤ D) (β : ℤ → ℂ)
    (hβ : ∑ m ∈ W, ‖β m‖ ^ 2 = 1) {w : ZMod L → ℝ} (hw : EdgeLip w) {X Y : Finset (ZMod L)}
    {d : ℝ} (hX : ∀ x ∈ X, w x ≤ 0) (hY : ∀ y ∈ Y, d ≤ w y) :
    (∀ t : ℝ, 0 ≤ t → ∀ lam : ℝ, 0 ≤ lam →
      Real.sqrt (regionWeight (ringPacket (L := L) c 0 ℓ W β t) Y)
        ≤ Real.exp (-lam * d + c * L / ℓ * Real.sinh lam * t)
          + Real.sqrt (regionWeight (ringPacket (L := L) c 0 ℓ W β 0) Xᶜ))
    ∧ (∀ (t : ℝ) {γ : ℝ}, γ < 1 →
        (∀ k ∉ Y, Real.cos (2 * Real.pi * k.val / L
          - 2 * Real.pi / ℓ * (c * Real.cos (ℓ / L * p₀)) * t) ≤ γ) →
        1 - (1 - (transPhase (ringPacket (L := L) c 0 ℓ W β 0)).re
            + |t| * masslessErr c ℓ D (ℓ / L)) / (1 - γ)
          ≤ regionWeight (ringPacket (L := L) c 0 ℓ W β t) Y)
    ∧ (c - c * (ℓ / L * p₀) ^ 2 / 2 ≤ c * Real.cos (ℓ / L * p₀)
        ∧ c * Real.cos (ℓ / L * p₀) ≤ c) := by
  have hLpos : 0 < L := Nat.pos_of_ne_zero (NeZero.ne L)
  obtain ⟨hn, -, hsp, -, -, -⟩ := dirac_massless_limit hc hℓ hD0 hWin hR hWD β hβ
  refine ⟨fun t ht lam hlam => ?_, fun t γ hγ hA =>
    le_regionWeight_massless hc hℓ hD0 hWin hR hWD β hβ hγ t hA, hsp⟩
  have h := sqrt_regionWeight_chainProp_le (scaledHop c (ℓ / L)) 0 hw hlam ht hX hY
    (ringPacket (L := L) c 0 ℓ W β 0)
  rw [chainProp_ringPacket, zero_add] at h
  have hu : regionWeight (ringPacket (L := L) c 0 ℓ W β 0) Finset.univ = 1 := by
    have h1 := regionWeight_add_compl (ringPacket (L := L) c 0 ℓ W β 0) Finset.univ
    rw [Finset.compl_univ, hn 0, Complex.one_re] at h1
    have h2 : regionWeight (ringPacket (L := L) c 0 ℓ W β 0) (∅ : Finset (ZMod L)) = 0 := by
      simp [regionWeight]
    linarith
  rw [hu, Real.sqrt_one, mul_one] at h
  have e : 2 * |scaledHop c (ℓ / L)| * Real.sinh lam * t = c * L / ℓ * Real.sinh lam * t := by
    rw [two_mul_abs_scaledHop hc hℓ hLpos]
  rw [e] at h
  exact h

end Cone

end CSD.RecordLayer

end
