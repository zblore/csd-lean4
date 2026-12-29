/-
Copyright (c) 2026 Zayn Blore. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zayn Blore
-/
module

public import CsdLean4.RecordLayer.WeightedTransfer
public import CsdLean4.RecordLayer.DisclinationTransfer
public import CsdLean4.RecordLayer.TorusBoxTransfer

/-!
# A system observed inside a region evolves as the region's model: the weighted form

**Category:** 7-SigmaLayer (the record layer). The author's programme "Completion of emergent
spacetime and resolution of locality" (2026-12-27), SP1, task 4; BACKLOG #448 block (4),
item (ii); `specs/operational-spacetime-architecture.md` §8.11. No new assumption.

`RecordLayer/RegionTransfer.lean` (UD-489) compares a system with a region's model through
the propagation factor `x^d / d!`, which has no room for the torus family (UD-503). Here the
comparison is made with the weighted propagator **of the region's model alone**. The system
outside the region may be anything: no bound on its own propagation is used. So a lattice
with a disclination is compared with a box whose model is the flat one, and the only
propagation estimate needed is the flat one.

* `expW_mul_embedMat` — a weight on the system that agrees with a weight on the region
  passes through the embedding;
* ★★★ `norm_commutator_weighted_embed_le` — **the commutator of the embedded, evolved
  observable with a far piece of the system**: for `D` on region sites where `w_r ≥ w_X`,
  `B` on system sites where `w ≤ w_Y`, and `‖e^{λ w_r} e^{u B_r} e^{−λ w_r}‖ ≤ g`:
  `‖[J τ_u^{B_r}(D) J†, B]‖ ≤ 2 ‖D‖ ‖B‖ e^{−λ (w_X − w_Y)} g`;
* ★★★ `norm_compress_sub_weighted_le` — **transfer**: if the system's energy differs from
  the embedded model by a sum of pieces `B k`, each far in its own weight, then
  `‖J† τ_t^S(J D J†) J − τ_t^{B_r}(D)‖ ≤ (Σ_k 2 ‖D‖ ‖B k‖ e^{−λ_k (w_X k − w_Y k) + b_k t}) t`;
* ★★ `norm_weighted_cut_exp_le` — **a model cut out of a system inherits the system's
  weighted bound**: if the weighted Hermitian part of `−iH` is at most `2b`, then
  `‖e^{λw} e^{−it QHQ} e^{−λw}‖ ≤ e^{bt}` for a diagonal projection `Q`.

## What this gives for SP1

The box cut out of the torus inherits the torus's weighted bound
(`norm_weighted_cut_exp_le`, with UD-408). Any other system that contains the same box, and
whose energy differs from the box's only beyond the box's faces, then evolves the box's
observables as the box does, hence (UD-504) as the torus does. For the disclinated lattice
this asks for one thing: its energy restricted to a box inside a chart is the torus's
energy restricted to a box, entry by entry.

## Exact scope

* **Abstract.** The disclinated lattice in three dimensions, its box, and the agreement of
  the two restrictions are not constructed here (UD-491 has the two-dimensional kernel
  form; the family's four-component kernel is not shown covariant).
* One carrier's operators; times `t ≥ 0`.

References: `specs/future-work.md` (records to spacetime); `specs/BACKLOG.md` #448, #447;
`specs/operational-spacetime-architecture.md` (§8.11);
`specs/unified-record-spacetime-plan.md` (UD-408, UD-489, UD-491, UD-503, UD-504, UD-505);
`RecordLayer/WeightedTransfer.lean` (`norm_mul_expW_le`, `norm_expW_mul_le`);
`RecordLayer/RegionTransfer.lean` (`heisenbergFlow_conj_isometry`, `norm_isometry_le_one`);
`RecordLayer/UniversalRecordSpeed.lean` (`expW`, `norm_weighted_exp_le`);
`RecordLayer/TorusBoxTransfer.lean` (`cutP`, `torus_box_transfer`).
-/

@[expose] public section

noncomputable section

open CSD.CV Matrix NormedSpace
open scoped Matrix.Norms.L2Operator

namespace CSD.RecordLayer

variable {m r V Vr : Type*} [Fintype m] [DecidableEq m] [Fintype r] [DecidableEq r]

/-- A weight on the system that agrees with a weight on the region passes through the
embedding. -/
theorem expW_mul_embedMat {j : r → m} {σ : m → V} {σr : r → Vr}
    {w : V → ℝ} {wr : Vr → ℝ} (hw : ∀ u, w (σ (j u)) = wr (σr u)) (c : ℝ) :
    expW σ w c * embedMat j = embedMat j * expW σr wr c := by
  ext p u
  simp only [expW, Matrix.diagonal_mul, Matrix.mul_diagonal, embedMat, Matrix.of_apply]
  by_cases h : p = j u
  · subst h
    simp [hw]
  · simp [h]

variable [Nonempty m] [Nonempty r]

omit [Nonempty m] in
/-- ★★★ **The commutator of the embedded, evolved observable with a far piece of the
system.** -/
theorem norm_commutator_weighted_embed_le {J : Matrix m r ℂ} (hJ : Jᴴ * J = 1) {σ : m → V}
    {σr : r → Vr} {w : V → ℝ} {wr : Vr → ℝ}
    (hint : ∀ c, expW σ w c * J = J * expW σr wr c) {Br : Matrix r r ℂ} (hBr : Brᴴ = -Br)
    {Xr : Set Vr} {Y : Set V} {D : Matrix r r ℂ} {B : Matrix m m ℂ}
    (hD : SiteSuppG σr Xr D) (hB : SiteSuppG σ Y B) {lam wX wY g : ℝ} (hlam : 0 ≤ lam)
    (hX : ∀ u, σr u ∈ Xr → wX ≤ wr (σr u)) (hY : ∀ p, σ p ∈ Y → w (σ p) ≤ wY) (u : ℝ)
    (hG : ‖expW σr wr lam * exp (u • Br) * expW σr wr (-lam)‖ ≤ g) :
    ‖J * heisenbergFlow Br u D * Jᴴ * B - B * (J * heisenbergFlow Br u D * Jᴴ)‖
      ≤ 2 * ‖D‖ * ‖B‖ * Real.exp (-lam * (wX - wY)) * g := by
  have hg0 : 0 ≤ g := (norm_nonneg _).trans hG
  have hJ1 : ‖J‖ ≤ 1 := norm_isometry_le_one hJ
  have hJ1' : ‖Jᴴ‖ ≤ 1 := by rwa [Matrix.l2_opNorm_conjTranspose]
  -- the adjoint form of the intertwining
  have hint' : ∀ c, Jᴴ * expW σ w c = expW σr wr c * Jᴴ := fun c => by
    have := congrArg Matrix.conjTranspose (hint c)
    rwa [Matrix.conjTranspose_mul, Matrix.conjTranspose_mul, expW_conjTranspose,
      expW_conjTranspose] at this
  have hmp : expW σr wr (-lam) * expW σr wr lam = 1 := by
    have := expW_mul_neg σr wr (-lam)
    rwa [neg_neg] at this
  have hpm : expW σr wr lam * expW σr wr (-lam) = 1 := expW_mul_neg σr wr lam
  have hMmp : expW σ w lam * expW σ w (-lam) = 1 := expW_mul_neg σ w lam
  have hDm : ‖D * expW σr wr (-lam)‖ ≤ ‖D‖ * Real.exp (-lam * wX) :=
    norm_mul_expW_le hD wr fun p hp => by nlinarith [hX p hp]
  have hmD : ‖expW σr wr (-lam) * D‖ ≤ ‖D‖ * Real.exp (-lam * wX) :=
    norm_expW_mul_le hD wr fun p hp => by nlinarith [hX p hp]
  have hpB : ‖expW σ w lam * B‖ ≤ ‖B‖ * Real.exp (lam * wY) :=
    norm_expW_mul_le hB w fun p hp => by nlinarith [hY p hp]
  have hBp : ‖B * expW σ w lam‖ ≤ ‖B‖ * Real.exp (lam * wY) :=
    norm_mul_expW_le hB w fun p hp => by nlinarith [hY p hp]
  have hUm : ‖exp ((-u) • Br)‖ = 1 := Matrix.l2_opNorm_exp_smul_skew Br hBr (-u)
  have hUp : ‖exp (u • Br)‖ = 1 := Matrix.l2_opNorm_exp_smul_skew Br hBr u
  have hadj : expW σr wr (-lam) * exp ((-u) • Br) * expW σr wr lam
      = (expW σr wr lam * exp (u • Br) * expW σr wr (-lam))ᴴ := by
    rw [Matrix.conjTranspose_mul, Matrix.conjTranspose_mul, expW_conjTranspose,
      expW_conjTranspose, ← Matrix.exp_conjTranspose, Matrix.conjTranspose_smul, hBr,
      Matrix.mul_assoc]
    simp
  have hG' : ‖expW σr wr (-lam) * exp ((-u) • Br) * expW σr wr lam‖ ≤ g := by
    rw [hadj, Matrix.l2_opNorm_conjTranspose]
    exact hG
  have hexp : Real.exp (-lam * wX) * Real.exp (lam * wY) = Real.exp (-lam * (wX - wY)) := by
    rw [← Real.exp_add]
    congr 1
    ring
  have hE0 : 0 ≤ Real.exp (-lam * wX) := (Real.exp_pos _).le
  have hE1 : 0 ≤ Real.exp (lam * wY) := (Real.exp_pos _).le
  -- first term
  have t1 : ‖J * heisenbergFlow Br u D * Jᴴ * B‖
      ≤ ‖D‖ * ‖B‖ * Real.exp (-lam * (wX - wY)) * g := by
    have e : J * heisenbergFlow Br u D * Jᴴ * B
        = J * (exp ((-u) • Br) * ((D * expW σr wr (-lam))
          * (expW σr wr lam * exp (u • Br) * expW σr wr (-lam))
          * (Jᴴ * (expW σ w lam * B)))) := by
      have hc : ∀ M : Matrix r m ℂ, expW σr wr (-lam) * (expW σr wr lam * M) = M := fun M => by
        rw [← Matrix.mul_assoc, hmp, Matrix.one_mul]
      have h3 : Jᴴ * (expW σ w lam * B) = expW σr wr lam * (Jᴴ * B) := by
        rw [← Matrix.mul_assoc, hint', Matrix.mul_assoc]
      rw [h3]
      simp only [heisenbergFlow, Matrix.mul_assoc]
      simp only [hc]
    rw [e]
    calc ‖J * (exp ((-u) • Br) * ((D * expW σr wr (-lam))
          * (expW σr wr lam * exp (u • Br) * expW σr wr (-lam))
          * (Jᴴ * (expW σ w lam * B))))‖
        ≤ ‖J‖ * (‖exp ((-u) • Br)‖ * (‖D * expW σr wr (-lam)‖
          * ‖expW σr wr lam * exp (u • Br) * expW σr wr (-lam)‖
          * (‖Jᴴ‖ * ‖expW σ w lam * B‖))) := by
          refine (Matrix.l2_opNorm_mul _ _).trans (mul_le_mul_of_nonneg_left ?_ (norm_nonneg _))
          refine (Matrix.l2_opNorm_mul _ _).trans (mul_le_mul_of_nonneg_left ?_ (norm_nonneg _))
          refine (Matrix.l2_opNorm_mul _ _).trans ?_
          refine mul_le_mul (Matrix.l2_opNorm_mul _ _) (Matrix.l2_opNorm_mul _ _)
            (norm_nonneg _) (by positivity)
      _ ≤ 1 * (1 * ((‖D‖ * Real.exp (-lam * wX)) * g * (1 * (‖B‖ * Real.exp (lam * wY))))) := by
          rw [hUm]
          gcongr
      _ = ‖D‖ * ‖B‖ * Real.exp (-lam * (wX - wY)) * g := by
          rw [← hexp]
          ring
  -- second term
  have t2 : ‖B * (J * heisenbergFlow Br u D * Jᴴ)‖
      ≤ ‖D‖ * ‖B‖ * Real.exp (-lam * (wX - wY)) * g := by
    have e : B * (J * heisenbergFlow Br u D * Jᴴ)
        = (B * expW σ w lam) * (J * ((expW σr wr (-lam) * exp ((-u) • Br) * expW σr wr lam)
          * (expW σr wr (-lam) * D) * (exp (u • Br) * Jᴴ))) := by
      have hc : ∀ M : Matrix r m ℂ, expW σr wr lam * (expW σr wr (-lam) * M) = M := fun M => by
        rw [← Matrix.mul_assoc, hpm, Matrix.one_mul]
      have h3 : B * (J * heisenbergFlow Br u D * Jᴴ)
          = (B * expW σ w lam) * ((expW σ w (-lam) * J) * (heisenbergFlow Br u D * Jᴴ)) := by
        have hc' : ∀ M : Matrix m m ℂ, expW σ w lam * (expW σ w (-lam) * M) = M := fun M => by
          rw [← Matrix.mul_assoc, hMmp, Matrix.one_mul]
        simp only [Matrix.mul_assoc]
        rw [hc']
      rw [h3, hint]
      simp only [heisenbergFlow, Matrix.mul_assoc]
      simp only [hc]
    rw [e]
    calc ‖(B * expW σ w lam) * (J * ((expW σr wr (-lam) * exp ((-u) • Br) * expW σr wr lam)
          * (expW σr wr (-lam) * D) * (exp (u • Br) * Jᴴ)))‖
        ≤ ‖B * expW σ w lam‖ * (‖J‖ * (‖expW σr wr (-lam) * exp ((-u) • Br) * expW σr wr lam‖
          * ‖expW σr wr (-lam) * D‖ * (‖exp (u • Br)‖ * ‖Jᴴ‖))) := by
          refine (Matrix.l2_opNorm_mul _ _).trans (mul_le_mul_of_nonneg_left ?_ (norm_nonneg _))
          refine (Matrix.l2_opNorm_mul _ _).trans (mul_le_mul_of_nonneg_left ?_ (norm_nonneg _))
          refine (Matrix.l2_opNorm_mul _ _).trans ?_
          refine mul_le_mul (Matrix.l2_opNorm_mul _ _) (Matrix.l2_opNorm_mul _ _)
            (norm_nonneg _) (by positivity)
      _ ≤ (‖B‖ * Real.exp (lam * wY)) * (1 * (g * (‖D‖ * Real.exp (-lam * wX)) * (1 * 1))) := by
          rw [hUp]
          gcongr
      _ = ‖D‖ * ‖B‖ * Real.exp (-lam * (wX - wY)) * g := by
          rw [← hexp]
          ring
  calc ‖J * heisenbergFlow Br u D * Jᴴ * B - B * (J * heisenbergFlow Br u D * Jᴴ)‖
      ≤ ‖J * heisenbergFlow Br u D * Jᴴ * B‖ + ‖B * (J * heisenbergFlow Br u D * Jᴴ)‖ :=
        norm_sub_le _ _
    _ ≤ 2 * ‖D‖ * ‖B‖ * Real.exp (-lam * (wX - wY)) * g := by linarith

/-- ★★★ **Transfer, weighted.** -/
theorem norm_compress_sub_weighted_le {κ : Type*} [Fintype κ] {J : Matrix m r ℂ}
    (hJ : Jᴴ * J = 1) {σ : m → V} {σr : r → Vr} {S : Matrix m m ℂ} {Br : Matrix r r ℂ}
    (hS : Sᴴ = -S) (hBr : Brᴴ = -Br) {Xr : Set Vr} {D : Matrix r r ℂ}
    (hD : SiteSuppG σr Xr D) (B : κ → Matrix m m ℂ) (hsum : S - J * Br * Jᴴ = ∑ k, B k)
    (Y : κ → Set V) (hB : ∀ k, SiteSuppG σ (Y k) (B k)) (w : κ → V → ℝ) (wr : κ → Vr → ℝ)
    (hint : ∀ k c, expW σ (w k) c * J = J * expW σr (wr k) c) (lam wX wY b : κ → ℝ)
    (hlam : ∀ k, 0 ≤ lam k) (hb : ∀ k, 0 ≤ b k)
    (hX : ∀ k u, σr u ∈ Xr → wX k ≤ wr k (σr u)) (hY : ∀ k p, σ p ∈ Y k → w k (σ p) ≤ wY k)
    {t : ℝ} (ht : 0 ≤ t)
    (hG : ∀ k u, 0 ≤ u → u ≤ t →
      ‖expW σr (wr k) (lam k) * exp (u • Br) * expW σr (wr k) (-(lam k))‖
        ≤ Real.exp (b k * u)) :
    ‖Jᴴ * heisenbergFlow S t (J * D * Jᴴ) * J - heisenbergFlow Br t D‖
      ≤ (∑ k, 2 * ‖D‖ * ‖B k‖ * Real.exp (-(lam k) * (wX k - wY k) + b k * t)) * t := by
  have h1 : ‖heisenbergFlow S t (J * D * Jᴴ) - J * heisenbergFlow Br t D * Jᴴ‖
      ≤ (∑ k, 2 * ‖D‖ * ‖B k‖ * Real.exp (-(lam k) * (wX k - wY k) + b k * t)) * t := by
    rw [← heisenbergFlow_conj_isometry hJ]
    refine norm_heisenbergFlow_sub_le_of_commutator_le hS (J * D * Jᴴ) ht fun u hu hut => ?_
    rw [heisenbergFlow_conj_isometry hJ, hsum, Finset.mul_sum, Finset.sum_mul,
      ← Finset.sum_sub_distrib]
    refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun k _ => ?_)
    refine (norm_commutator_weighted_embed_le hJ (hint k) hBr hD (hB k) (hlam k) (hX k)
      (hY k) u (hG k u hu hut)).trans ?_
    have h2 : Real.exp (b k * u) ≤ Real.exp (b k * t) :=
      Real.exp_le_exp.2 (mul_le_mul_of_nonneg_left hut (hb k))
    rw [Real.exp_add, ← mul_assoc]
    exact mul_le_mul_of_nonneg_left h2 (by positivity)
  have hn := norm_isometry_le_one hJ
  have e : Jᴴ * heisenbergFlow S t (J * D * Jᴴ) * J - heisenbergFlow Br t D
      = Jᴴ * (heisenbergFlow S t (J * D * Jᴴ) - J * heisenbergFlow Br t D * Jᴴ) * J := by
    rw [Matrix.mul_sub, Matrix.sub_mul]
    congr 1
    rw [Matrix.mul_assoc, Matrix.mul_assoc, hJ, Matrix.mul_one, mul_isometry_cancel hJ]
  rw [e]
  calc ‖Jᴴ * (heisenbergFlow S t (J * D * Jᴴ) - J * heisenbergFlow Br t D * Jᴴ) * J‖
      ≤ ‖Jᴴ‖ * ‖heisenbergFlow S t (J * D * Jᴴ) - J * heisenbergFlow Br t D * Jᴴ‖ * ‖J‖ :=
        (Matrix.l2_opNorm_mul _ _).trans (mul_le_mul_of_nonneg_right
          (Matrix.l2_opNorm_mul _ _) (norm_nonneg _))
    _ ≤ 1 * ‖heisenbergFlow S t (J * D * Jᴴ) - J * heisenbergFlow Br t D * Jᴴ‖ * 1 := by
        rw [Matrix.l2_opNorm_conjTranspose]
        exact mul_le_mul (mul_le_mul_of_nonneg_right hn (norm_nonneg _)) hn (norm_nonneg _)
          (by positivity)
    _ ≤ _ := by
        rw [one_mul, mul_one]
        exact h1

omit [Nonempty r] in
/-- ★★ **A model cut out of a system inherits the system's weighted bound.** -/
theorem norm_weighted_cut_exp_le (σ : m → V) (w : V → ℝ) (H : Matrix m m ℂ) (c : m → Prop)
    {lam b : ℝ}
    (hb : ‖(expW σ w lam * ((-Complex.I) • H) * expW σ w (-lam))ᴴ
      + expW σ w lam * ((-Complex.I) • H) * expW σ w (-lam)‖ ≤ 2 * b) {t : ℝ} (ht : 0 ≤ t) :
    ‖expW σ w lam * exp (t • ((-Complex.I) • (cutP c * H * cutP c))) * expW σ w (-lam)‖
      ≤ Real.exp (b * t) := by
  classical
  refine norm_weighted_exp_le σ w (cutP c * H * cutP c) ?_ ht
  have hQW : ∀ c' : ℝ, expW σ w c' * cutP c = cutP c * expW σ w c' := fun c' => by
    rw [expW, cutP, Matrix.diagonal_mul_diagonal, Matrix.diagonal_mul_diagonal]
    congr 1
    funext p
    exact mul_comm _ _
  have hQh : (cutP c)ᴴ = cutP c := by
    rw [cutP, Matrix.diagonal_conjTranspose]
    congr 1
    funext p
    rw [Pi.star_apply]
    split_ifs <;> simp
  have e : expW σ w lam * ((-Complex.I) • (cutP c * H * cutP c)) * expW σ w (-lam)
      = cutP c * (expW σ w lam * ((-Complex.I) • H) * expW σ w (-lam)) * cutP c := by
    simp only [Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_assoc]
    rw [← hQW (-lam), ← Matrix.mul_assoc (expW σ w lam), hQW lam, Matrix.mul_assoc]
  rw [e, Matrix.conjTranspose_mul, Matrix.conjTranspose_mul, hQh, ← Matrix.mul_assoc,
    ← Matrix.add_mul, ← Matrix.mul_add]
  have hQ1 := norm_cutP_le_one c
  calc ‖cutP c * ((expW σ w lam * ((-Complex.I) • H) * expW σ w (-lam))ᴴ
          + expW σ w lam * ((-Complex.I) • H) * expW σ w (-lam)) * cutP c‖
      ≤ ‖cutP c‖ * ‖(expW σ w lam * ((-Complex.I) • H) * expW σ w (-lam))ᴴ
          + expW σ w lam * ((-Complex.I) • H) * expW σ w (-lam)‖ * ‖cutP c‖ :=
        (Matrix.l2_opNorm_mul _ _).trans (mul_le_mul_of_nonneg_right
          (Matrix.l2_opNorm_mul _ _) (norm_nonneg _))
    _ ≤ 1 * (2 * b) * 1 :=
        mul_le_mul (mul_le_mul hQ1 hb (norm_nonneg _) zero_le_one) hQ1 (norm_nonneg _)
          (by linarith [(norm_nonneg _).trans hb])
    _ = 2 * b := by ring

end CSD.RecordLayer

end
