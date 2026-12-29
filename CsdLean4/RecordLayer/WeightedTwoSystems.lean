/-
Copyright (c) 2026 Zayn Blore. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zayn Blore
-/
module

public import CsdLean4.RecordLayer.WeightedRegionTransfer
public import CsdLean4.RecordLayer.ConeSpinorLattice

/-!
# Two systems that share a region's model: the weighted comparison

**Category:** 7-SigmaLayer (the record layer). The author's programme "Completion of emergent
spacetime and resolution of locality" (2026-12-27), SP1, task 4; BACKLOG #448 block (4),
item (ii); `specs/operational-spacetime-architecture.md` §8.11. No new assumption.

`RecordLayer/WeightedRegionTransfer.lean` (UD-505) compares one system with a region's
model, given the model's weighted propagator bound. Two things are added, which together
put the torus and any other lattice that contains the same box on the two sides of one
inequality.

* ★★★ `norm_weighted_exp_of_embed_le` — **the model's weighted propagator is bounded by the
  embedded model's**: `‖e^{λ w_r} e^{u B_r} e^{−λ w_r}‖ ≤ ‖e^{λ w} e^{u J B_r J†} e^{−λ w}‖`;
* `embed_compress_eq_cut` — the block of `H` on a region, embedded back, is `H` cut down by
  the projection on the region;
* ★★★ `norm_weighted_compress_exp_le` — **the block of a system on a region inherits the
  system's weighted bound**: if the weighted Hermitian part of `−iH` is at most `2b`, then
  `‖e^{λ w_r} e^{−iu H_r} e^{−λ w_r}‖ ≤ e^{bu}` for the block `H_r`;
* ★★★ `norm_compress_two_systems_weighted_le` — **two systems, one region's model**: the
  region's observable evolved in each and compressed to the region differ by at most the
  sum of the two systems' bounds, each a sum over that system's far pieces.

## What this gives for SP1

Take the box cut out of the torus as the model. By `norm_weighted_compress_exp_le` with
UD-408 it has the torus's weighted bound at the records' own speed. By
`norm_compress_two_systems_weighted_le` the torus and the disclinated lattice, both
containing that box and differing from it only beyond its faces, evolve the box's
observables alike. What is still to be supplied for the disclinated lattice is its far
pieces: the decomposition of its energy minus the box's, with their supports.

## Exact scope

* **Abstract**: the pieces and their supports are hypotheses; for the disclinated lattice
  they are not constructed here.
* One carrier's operators; times `t ≥ 0`.

References: `specs/future-work.md` (records to spacetime); `specs/BACKLOG.md` #448, #447;
`specs/operational-spacetime-architecture.md` (§8.11);
`specs/unified-record-spacetime-plan.md` (UD-408, UD-504, UD-505, UD-516);
`RecordLayer/WeightedRegionTransfer.lean` (`norm_compress_sub_weighted_le`,
`norm_weighted_cut_exp_le`); `RecordLayer/RegionTransfer.lean` (`exp_conj_isometry`,
`norm_isometry_le_one`); `RecordLayer/ConeSpinorLattice.lean` (`compressMat`);
`RecordLayer/DisclinationTransfer.lean` (`embedMat`); `RecordLayer/TorusBoxTransfer.lean`
(`cutP`).
-/

@[expose] public section

noncomputable section

open CSD.CV Matrix NormedSpace
open scoped Matrix.Norms.L2Operator

namespace CSD.RecordLayer

variable {m r V Vr : Type*} [Fintype m] [DecidableEq m] [Fintype r] [DecidableEq r]

/-- ★★★ **The model's weighted propagator is bounded by the embedded model's.** -/
theorem norm_weighted_exp_of_embed_le [Nonempty r] {J : Matrix m r ℂ} (hJ : Jᴴ * J = 1)
    {σ : m → V} {σr : r → Vr} {w : V → ℝ} {wr : Vr → ℝ}
    (hint : ∀ c, expW σ w c * J = J * expW σr wr c) (Br : Matrix r r ℂ) (lam u : ℝ) :
    ‖expW σr wr lam * exp (u • Br) * expW σr wr (-lam)‖
      ≤ ‖expW σ w lam * exp (u • (J * Br * Jᴴ)) * expW σ w (-lam)‖ := by
  have hJ1 : ‖J‖ ≤ 1 := norm_isometry_le_one hJ
  have hint' : ∀ c, Jᴴ * expW σ w c = expW σr wr c * Jᴴ := fun c => by
    have := congrArg Matrix.conjTranspose (hint c)
    rwa [Matrix.conjTranspose_mul, Matrix.conjTranspose_mul, expW_conjTranspose,
      expW_conjTranspose] at this
  have hmid : Jᴴ * exp (u • (J * Br * Jᴴ)) * J = exp (u • Br) := by
    rw [exp_conj_isometry hJ]
    simp only [Matrix.mul_add, Matrix.add_mul, Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_one,
      Matrix.mul_assoc, mul_isometry_cancel hJ, hJ]
    simp
  have e : expW σr wr lam * exp (u • Br) * expW σr wr (-lam)
      = Jᴴ * (expW σ w lam * exp (u • (J * Br * Jᴴ)) * expW σ w (-lam)) * J := by
    rw [← hmid]
    simp only [Matrix.mul_assoc]
    rw [hint (-lam)]
    simp only [← Matrix.mul_assoc]
    rw [hint' lam]
  rw [e]
  calc ‖Jᴴ * (expW σ w lam * exp (u • (J * Br * Jᴴ)) * expW σ w (-lam)) * J‖
      ≤ ‖Jᴴ‖ * ‖expW σ w lam * exp (u • (J * Br * Jᴴ)) * expW σ w (-lam)‖ * ‖J‖ :=
        (Matrix.l2_opNorm_mul _ _).trans (mul_le_mul_of_nonneg_right
          (Matrix.l2_opNorm_mul _ _) (norm_nonneg _))
    _ ≤ 1 * ‖expW σ w lam * exp (u • (J * Br * Jᴴ)) * expW σ w (-lam)‖ * 1 := by
        rw [Matrix.l2_opNorm_conjTranspose]
        exact mul_le_mul (mul_le_mul_of_nonneg_right hJ1 (norm_nonneg _)) hJ1 (norm_nonneg _)
          (by positivity)
    _ = _ := by ring

/-- The block of `H` on a region, embedded back, is `H` cut down by the projection on the
region. -/
theorem embed_compress_eq_cut {j : r → m} (hj : Function.Injective j) (H : Matrix m m ℂ) :
    embedMat j * compressMat j H * (embedMat j)ᴴ
      = cutP (fun p => p ∈ Set.range j) * H * cutP (fun p => p ∈ Set.range j) := by
  classical
  ext p q
  rw [mul_cutP_apply, cutP_mul_apply]
  by_cases hp : p ∈ Set.range j
  · by_cases hq : q ∈ Set.range j
    · obtain ⟨u, rfl⟩ := hp
      obtain ⟨v, rfl⟩ := hq
      rw [embedMat_conj_apply hj]
      simp [compressMat]
    · rw [embedMat_conj_apply_right _ p hq]
      simp [hq]
  · rw [embedMat_conj_apply_left _ hp q]
    simp [hp]

/-- ★★★ **The block of a system on a region inherits the system's weighted bound.** -/
theorem norm_weighted_compress_exp_le [Nonempty m] [Nonempty r] {j : r → m}
    (hj : Function.Injective j) {σ : m → V} {σr : r → Vr} {w : V → ℝ} {wr : Vr → ℝ}
    (hw : ∀ u, w (σ (j u)) = wr (σr u)) (H : Matrix m m ℂ) {lam b : ℝ}
    (hb : ‖(expW σ w lam * ((-Complex.I) • H) * expW σ w (-lam))ᴴ
      + expW σ w lam * ((-Complex.I) • H) * expW σ w (-lam)‖ ≤ 2 * b) {u : ℝ} (hu : 0 ≤ u) :
    ‖expW σr wr lam * exp (u • ((-Complex.I) • compressMat j H)) * expW σr wr (-lam)‖
      ≤ Real.exp (b * u) := by
  refine (norm_weighted_exp_of_embed_le (embedMat_isometry hj)
    (fun c => expW_mul_embedMat hw c) _ lam u).trans ?_
  rw [show embedMat j * ((-Complex.I) • compressMat j H) * (embedMat j)ᴴ
      = (-Complex.I) • (cutP (fun p => p ∈ Set.range j) * H * cutP (fun p => p ∈ Set.range j))
    by rw [Matrix.mul_smul, Matrix.smul_mul, embed_compress_eq_cut hj]]
  exact norm_weighted_cut_exp_le σ w H _ hb hu

/-- ★★★ **Two systems, one region's model.** -/
theorem norm_compress_two_systems_weighted_le {m' V' κ κ' : Type*} [Fintype m']
    [DecidableEq m'] [Fintype κ] [Fintype κ'] [Nonempty m] [Nonempty m'] [Nonempty r]
    {J : Matrix m r ℂ} {J' : Matrix m' r ℂ} (hJ : Jᴴ * J = 1) (hJ' : J'ᴴ * J' = 1)
    {σ : m → V} {σ' : m' → V'} {σr : r → Vr} {S : Matrix m m ℂ} {S' : Matrix m' m' ℂ}
    {Br : Matrix r r ℂ} (hS : Sᴴ = -S) (hS' : S'ᴴ = -S') (hBr : Brᴴ = -Br) {Xr : Set Vr}
    {D : Matrix r r ℂ} (hD : SiteSuppG σr Xr D)
    -- the first system's far pieces
    (B : κ → Matrix m m ℂ) (hsum : S - J * Br * Jᴴ = ∑ k, B k) (Y : κ → Set V)
    (hB : ∀ k, SiteSuppG σ (Y k) (B k)) (w : κ → V → ℝ) (wr : κ → Vr → ℝ)
    (hint : ∀ k c, expW σ (w k) c * J = J * expW σr (wr k) c) (lam wX wY b : κ → ℝ)
    (hlam : ∀ k, 0 ≤ lam k) (hb : ∀ k, 0 ≤ b k)
    (hX : ∀ k u, σr u ∈ Xr → wX k ≤ wr k (σr u)) (hY : ∀ k p, σ p ∈ Y k → w k (σ p) ≤ wY k)
    -- the second system's far pieces
    (B' : κ' → Matrix m' m' ℂ) (hsum' : S' - J' * Br * J'ᴴ = ∑ k, B' k) (Y' : κ' → Set V')
    (hB' : ∀ k, SiteSuppG σ' (Y' k) (B' k)) (w' : κ' → V' → ℝ) (wr' : κ' → Vr → ℝ)
    (hint' : ∀ k c, expW σ' (w' k) c * J' = J' * expW σr (wr' k) c)
    (lam' wX' wY' b' : κ' → ℝ) (hlam' : ∀ k, 0 ≤ lam' k) (hb' : ∀ k, 0 ≤ b' k)
    (hX' : ∀ k u, σr u ∈ Xr → wX' k ≤ wr' k (σr u))
    (hY' : ∀ k p, σ' p ∈ Y' k → w' k (σ' p) ≤ wY' k) {t : ℝ} (ht : 0 ≤ t)
    (hG : ∀ k u, 0 ≤ u → u ≤ t →
      ‖expW σr (wr k) (lam k) * exp (u • Br) * expW σr (wr k) (-(lam k))‖
        ≤ Real.exp (b k * u))
    (hG' : ∀ k u, 0 ≤ u → u ≤ t →
      ‖expW σr (wr' k) (lam' k) * exp (u • Br) * expW σr (wr' k) (-(lam' k))‖
        ≤ Real.exp (b' k * u)) :
    ‖Jᴴ * heisenbergFlow S t (J * D * Jᴴ) * J
        - J'ᴴ * heisenbergFlow S' t (J' * D * J'ᴴ) * J'‖
      ≤ (∑ k, 2 * ‖D‖ * ‖B k‖ * Real.exp (-(lam k) * (wX k - wY k) + b k * t)) * t
        + (∑ k, 2 * ‖D‖ * ‖B' k‖ * Real.exp (-(lam' k) * (wX' k - wY' k) + b' k * t)) * t := by
  have h1 := norm_compress_sub_weighted_le hJ hS hBr hD B hsum Y hB w wr hint lam wX wY b
    hlam hb hX hY ht hG
  have h2 := norm_compress_sub_weighted_le hJ' hS' hBr hD B' hsum' Y' hB' w' wr' hint' lam'
    wX' wY' b' hlam' hb' hX' hY' ht hG'
  have h3 := norm_sub_le_norm_sub_add_norm_sub
    (Jᴴ * heisenbergFlow S t (J * D * Jᴴ) * J) (heisenbergFlow Br t D)
    (J'ᴴ * heisenbergFlow S' t (J' * D * J'ᴴ) * J')
  rw [norm_sub_rev (heisenbergFlow Br t D)] at h3
  linarith

end CSD.RecordLayer

end
