/-
Copyright (c) 2026 Zayn Blore. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zayn Blore
-/
module

public import CsdLean4.RecordLayer.UniversalRecordSpeed
public import CsdLean4.RecordLayer.GraphCone

/-!
# Transfer with the weighted propagator: room at the records' own speed

**Category:** 7-SigmaLayer (the record layer). The author's programme "Completion of emergent
spacetime and resolution of locality" (2026-12-27), SP1, task 4; continues BACKLOG #447
block (35), owed item (d); `specs/operational-spacetime-architecture.md` §8.11. No new
assumption.

The transfer of UD-489 uses the propagation factor `(2 ‖S‖ t)^d / d!`. For the torus
family that factor is of no use: the family's carrier has `J = 2`, so records travel at
`2J = 4` sites per unit of time, its runs last up to `6144 Q k`, and the torus has side
`65536 Q k`. A run crosses `24576 Q k` sites; half the torus is `32768 Q k`; the factor is
small only when the distance exceeds `2 e ‖S‖ t`, several times what the torus has.

The corpus has a sharper tool, the weighted propagator of UD-408
(`RecordLayer/UniversalRecordSpeed.lean`): `‖e^{λw} e^{−itH} e^{−λw}‖ ≤ e^{bt}`, with
`b = 2|J| sinh λ` for a weight along one axis of the torus. Its speed `2|J| sinh λ / λ`
tends to the records' speed `2|J|` as `λ → 0`. Here the transfer is rebuilt on it.

* `expW_conjTranspose`, `norm_mul_expW_le`, `norm_expW_mul_le` — a matrix on the sites `Z`,
  times the weight, is bounded by the weight's largest value on `Z`;
* ★★★ `norm_commutator_weighted_le` — **the commutator through the weighted propagator**: for
  `D` on the sites `X` where `w ≥ w_X`, `B` on the sites `Y` where `w ≤ w_Y`, and
  `‖e^{λw} e^{uS'} e^{−λw}‖ ≤ g`:
  `‖[τ_u^{S'}(D), B]‖ ≤ 2 ‖D‖ ‖B‖ e^{−λ (w_X − w_Y)} g`;
* ★★★ `norm_heisenbergFlow_sub_weighted_le` — **transfer**: if `S − S'` is a sum of pieces
  `B k`, each on sites `Y k` with its own weight, then
  `‖τ_t^S(D) − τ_t^{S'}(D)‖ ≤ (Σ_k 2 ‖D‖ ‖B k‖ e^{−λ_k (w_X k − w_Y k) + b_k t}) t`;
* ★★★ `norm_commutator_torus_axis_le` — **on the torus, along one axis**: with the distance
  along the axis `i₀` from a site `c` as weight,
  `‖[τ_u(D), B]‖ ≤ 2 ‖D‖ ‖B‖ e^{−λ (r_Y − r_X) + 2|J| sinh(λ) u}` when `D` is within `r_X` of
  `c` along the axis and `B` is at least `r_Y` away.

## What this gives for SP1

With `λ` small the exponent is `−λ ((r_Y − r_X) − 2|J| (sinh λ / λ) u)`: negative as soon as
the gap `r_Y − r_X` exceeds the distance records travel in the time `u`, with a factor
`sinh λ / λ` as close to `1` as wanted. For the family: `r_Y` up to `32768 Q k`, the run's
`24576 Q k`, so a gap of up to `8192 Q k` less the extent `r_X` of the apparatus is left,
and the bound is `e^{−λ · (that gap)}`, with `Q ≥ 10⁴⁰`. The transfer has room.

## Exact scope

* **The estimate, not yet its use.** The six faces of a box in the torus are six pieces
  `B k` with six axis weights; assembling them, and the two comparisons (torus against the
  box, disclinated lattice against the box) are not done. The second needs a weighted
  bound for the disclinated lattice's carrier, which `norm_weighted_exp_le` gives once its
  weighted Hermitian part is bounded; that is not done either.
* **Operators of one carrier.** The family's runs are two carriers with devices, gates and
  pointers; the estimate applies to their composite energy when its weighted propagator is
  bounded, which is proved here for the carrier alone.
* The figures for the family in this header are read from
  `RecordLayer/UnifiedTorusFamilyLimit.lean` (`FamilyWindows`, `FamilyTickCounts`); no
  theorem here states them.

References: `specs/future-work.md` (records to spacetime); `specs/BACKLOG.md` #448, #447;
`specs/operational-spacetime-architecture.md` (§8.11);
`specs/unified-record-spacetime-plan.md` (UD-408, UD-489, UD-492, UD-503);
`RecordLayer/UniversalRecordSpeed.lean` (`expW`, `norm_weighted_exp_le`,
`norm_weighted_torus_propagator_le`, `axisLip_axis`);
`RecordLayer/UnifiedCausalOrder.lean` (`norm_heisenbergFlow_sub_le_of_commutator_le`);
`RecordLayer/RegionTransfer.lean` (`norm_compress_sub_le`).
-/

@[expose] public section

noncomputable section

open CSD.CV Matrix NormedSpace
open scoped Matrix.Norms.L2Operator

namespace CSD.RecordLayer

variable {n V : Type*} [Fintype n] [DecidableEq n]

omit [Fintype n] in
theorem expW_conjTranspose (σ : n → V) (w : V → ℝ) (c : ℝ) : (expW σ w c)ᴴ = expW σ w c := by
  rw [expW, Matrix.diagonal_conjTranspose]
  congr 1
  funext p
  rw [Pi.star_apply, RCLike.star_def, Complex.conj_ofReal]

open scoped Classical in
/-- A matrix on the sites `Z`, times the weight on the right. -/
theorem norm_mul_expW_le {σ : n → V} {Z : Set V} {A : Matrix n n ℂ} (hA : SiteSuppG σ Z A)
    (w : V → ℝ) {c m : ℝ} (hm : ∀ p, σ p ∈ Z → c * w (σ p) ≤ m) :
    ‖A * expW σ w c‖ ≤ ‖A‖ * Real.exp m := by
  set E : Matrix n n ℂ := Matrix.diagonal fun p =>
    if σ p ∈ Z then ((Real.exp (c * w (σ p)) : ℝ) : ℂ) else 0 with hE
  have e : A * expW σ w c = A * E := by
    ext p q
    simp only [expW, hE, Matrix.mul_diagonal]
    by_cases h : σ q ∈ Z
    · simp [h]
    · have h0 : A p q = 0 := by
        by_contra hne
        exact h (hA p q hne).2
      simp [h0]
  have hn : ‖E‖ ≤ Real.exp m := by
    rw [hE, Matrix.l2_opNorm_diagonal]
    refine (pi_norm_le_iff_of_nonneg (Real.exp_pos m).le).2 fun p => ?_
    by_cases h : σ p ∈ Z
    · simp only [h, ↓reduceIte, Complex.norm_real, Real.norm_eq_abs,
        abs_of_pos (Real.exp_pos _)]
      exact Real.exp_le_exp.2 (hm p h)
    · simp only [h, ↓reduceIte, norm_zero]
      exact (Real.exp_pos m).le
  rw [e]
  exact (Matrix.l2_opNorm_mul _ _).trans (mul_le_mul_of_nonneg_left hn (norm_nonneg _))

/-- The same on the left. -/
theorem norm_expW_mul_le {σ : n → V} {Z : Set V} {A : Matrix n n ℂ} (hA : SiteSuppG σ Z A)
    (w : V → ℝ) {c m : ℝ} (hm : ∀ p, σ p ∈ Z → c * w (σ p) ≤ m) :
    ‖expW σ w c * A‖ ≤ ‖A‖ * Real.exp m := by
  have hA' : SiteSuppG σ Z Aᴴ := fun p q h => by
    have : A q p ≠ 0 := fun h0 => h (by rw [Matrix.conjTranspose_apply, h0, star_zero])
    exact ⟨(hA q p this).2, (hA q p this).1⟩
  have h := norm_mul_expW_le hA' w hm
  rw [← Matrix.l2_opNorm_conjTranspose, Matrix.conjTranspose_mul, expW_conjTranspose]
  rwa [Matrix.l2_opNorm_conjTranspose] at h

variable [Nonempty n]

/-- ★★★ **The commutator through the weighted propagator.** -/
theorem norm_commutator_weighted_le {σ : n → V} {S' : Matrix n n ℂ} (hS' : S'ᴴ = -S')
    {X Y : Set V} {D B : Matrix n n ℂ} (hD : SiteSuppG σ X D) (hB : SiteSuppG σ Y B)
    (w : V → ℝ) {lam wX wY g : ℝ} (hlam : 0 ≤ lam)
    (hX : ∀ p, σ p ∈ X → wX ≤ w (σ p)) (hY : ∀ p, σ p ∈ Y → w (σ p) ≤ wY) (u : ℝ)
    (hG : ‖expW σ w lam * exp (u • S') * expW σ w (-lam)‖ ≤ g) :
    ‖heisenbergFlow S' u D * B - B * heisenbergFlow S' u D‖
      ≤ 2 * ‖D‖ * ‖B‖ * Real.exp (-lam * (wX - wY)) * g := by
  set Wp := expW σ w lam with hWp
  set Wm := expW σ w (-lam) with hWm
  set U := exp (u • S') with hU
  have hg0 : 0 ≤ g := (norm_nonneg _).trans hG
  have hmp : Wm * Wp = 1 := by
    have := expW_mul_neg σ w (-lam)
    rwa [neg_neg] at this
  have hc : ∀ M : Matrix n n ℂ, Wm * (Wp * M) = M := fun M => by
    rw [← Matrix.mul_assoc, hmp, Matrix.one_mul]
  have hDm : ‖D * Wm‖ ≤ ‖D‖ * Real.exp (-lam * wX) :=
    norm_mul_expW_le hD w fun p hp => by nlinarith [hX p hp]
  have hmD : ‖Wm * D‖ ≤ ‖D‖ * Real.exp (-lam * wX) :=
    norm_expW_mul_le hD w fun p hp => by nlinarith [hX p hp]
  have hpB : ‖Wp * B‖ ≤ ‖B‖ * Real.exp (lam * wY) :=
    norm_expW_mul_le hB w fun p hp => by nlinarith [hY p hp]
  have hBp : ‖B * Wp‖ ≤ ‖B‖ * Real.exp (lam * wY) :=
    norm_mul_expW_le hB w fun p hp => by nlinarith [hY p hp]
  have hUm : ‖exp ((-u) • S')‖ = 1 := Matrix.l2_opNorm_exp_smul_skew S' hS' (-u)
  have hU1 : ‖U‖ = 1 := Matrix.l2_opNorm_exp_smul_skew S' hS' u
  have hadj : Wm * exp ((-u) • S') * Wp = (Wp * U * Wm)ᴴ := by
    rw [Matrix.conjTranspose_mul, Matrix.conjTranspose_mul, hWp, hWm, expW_conjTranspose,
      expW_conjTranspose, hU, ← Matrix.exp_conjTranspose, Matrix.conjTranspose_smul, hS',
      Matrix.mul_assoc]
    simp
  have hG' : ‖Wm * exp ((-u) • S') * Wp‖ ≤ g := by
    rw [hadj, Matrix.l2_opNorm_conjTranspose]
    exact hG
  have hexp : Real.exp (-lam * wX) * Real.exp (lam * wY) = Real.exp (-lam * (wX - wY)) := by
    rw [← Real.exp_add]
    congr 1
    ring
  have t1 : ‖heisenbergFlow S' u D * B‖ ≤ ‖D‖ * ‖B‖ * Real.exp (-lam * (wX - wY)) * g := by
    have e : heisenbergFlow S' u D * B
        = exp ((-u) • S') * ((D * Wm) * (Wp * U * Wm) * (Wp * B)) := by
      simp only [heisenbergFlow, Matrix.mul_assoc, hc]
      rfl
    rw [e]
    calc ‖exp ((-u) • S') * ((D * Wm) * (Wp * U * Wm) * (Wp * B))‖
        ≤ ‖exp ((-u) • S')‖ * (‖D * Wm‖ * ‖Wp * U * Wm‖ * ‖Wp * B‖) :=
          (Matrix.l2_opNorm_mul _ _).trans (mul_le_mul_of_nonneg_left
            ((Matrix.l2_opNorm_mul _ _).trans (mul_le_mul_of_nonneg_right
              (Matrix.l2_opNorm_mul _ _) (norm_nonneg _))) (norm_nonneg _))
      _ ≤ 1 * ((‖D‖ * Real.exp (-lam * wX)) * g * (‖B‖ * Real.exp (lam * wY))) := by
          rw [hUm]
          gcongr
      _ = ‖D‖ * ‖B‖ * Real.exp (-lam * (wX - wY)) * g := by
          rw [← hexp]
          ring
  have t2 : ‖B * heisenbergFlow S' u D‖ ≤ ‖D‖ * ‖B‖ * Real.exp (-lam * (wX - wY)) * g := by
    have e : B * heisenbergFlow S' u D
        = ((B * Wp) * (Wm * exp ((-u) • S') * Wp) * (Wm * D)) * U := by
      have hc' : ∀ M : Matrix n n ℂ, Wp * (Wm * M) = M := fun M => by
        rw [← Matrix.mul_assoc, expW_mul_neg, Matrix.one_mul]
      simp only [heisenbergFlow, Matrix.mul_assoc, hc']
      rfl
    rw [e]
    calc ‖((B * Wp) * (Wm * exp ((-u) • S') * Wp) * (Wm * D)) * U‖
        ≤ (‖B * Wp‖ * ‖Wm * exp ((-u) • S') * Wp‖ * ‖Wm * D‖) * ‖U‖ :=
          (Matrix.l2_opNorm_mul _ _).trans (mul_le_mul_of_nonneg_right
            ((Matrix.l2_opNorm_mul _ _).trans (mul_le_mul_of_nonneg_right
              (Matrix.l2_opNorm_mul _ _) (norm_nonneg _))) (norm_nonneg _))
      _ ≤ ((‖B‖ * Real.exp (lam * wY)) * g * (‖D‖ * Real.exp (-lam * wX))) * 1 := by
          rw [hU1]
          gcongr
      _ = ‖D‖ * ‖B‖ * Real.exp (-lam * (wX - wY)) * g := by
          rw [← hexp]
          ring
  calc ‖heisenbergFlow S' u D * B - B * heisenbergFlow S' u D‖
      ≤ ‖heisenbergFlow S' u D * B‖ + ‖B * heisenbergFlow S' u D‖ := norm_sub_le _ _
    _ ≤ 2 * ‖D‖ * ‖B‖ * Real.exp (-lam * (wX - wY)) * g := by linarith

/-- ★★★ **Transfer through the weighted propagator.** -/
theorem norm_heisenbergFlow_sub_weighted_le {κ : Type*} [Fintype κ] {σ : n → V}
    {S S' : Matrix n n ℂ} (hS : Sᴴ = -S) (hS' : S'ᴴ = -S') {X : Set V} {D : Matrix n n ℂ}
    (hD : SiteSuppG σ X D) (B : κ → Matrix n n ℂ) (hsum : S - S' = ∑ k, B k)
    (Y : κ → Set V) (hB : ∀ k, SiteSuppG σ (Y k) (B k)) (w : κ → V → ℝ)
    (lam wX wY b : κ → ℝ) (hlam : ∀ k, 0 ≤ lam k) (hb : ∀ k, 0 ≤ b k)
    (hX : ∀ k p, σ p ∈ X → wX k ≤ w k (σ p)) (hY : ∀ k p, σ p ∈ Y k → w k (σ p) ≤ wY k)
    {t : ℝ} (ht : 0 ≤ t)
    (hG : ∀ k u, 0 ≤ u → u ≤ t →
      ‖expW σ (w k) (lam k) * exp (u • S') * expW σ (w k) (-(lam k))‖
        ≤ Real.exp (b k * u)) :
    ‖heisenbergFlow S t D - heisenbergFlow S' t D‖
      ≤ (∑ k, 2 * ‖D‖ * ‖B k‖ * Real.exp (-(lam k) * (wX k - wY k) + b k * t)) * t := by
  refine norm_heisenbergFlow_sub_le_of_commutator_le hS D ht fun u hu hut => ?_
  rw [hsum, Finset.mul_sum, Finset.sum_mul, ← Finset.sum_sub_distrib]
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun k _ => ?_)
  refine (norm_commutator_weighted_le hS' hD (hB k) (w k) (hlam k) (hX k) (hY k) u
    (hG k u hu hut)).trans ?_
  have h1 : Real.exp (b k * u) ≤ Real.exp (b k * t) :=
    Real.exp_le_exp.2 (mul_le_mul_of_nonneg_left hut (hb k))
  rw [Real.exp_add, ← mul_assoc]
  exact mul_le_mul_of_nonneg_left h1 (by positivity)

section Torus

variable {ι S : Type*} [Fintype ι] [DecidableEq ι] [Fintype S] [DecidableEq S] [Nonempty S]
  {L : ℕ} [NeZero L] {α : ι → Matrix S S ℂ} {β : Matrix S S ℂ}

/-- ★★★ **On the torus, along one axis**, at the records' own speed. -/
theorem norm_commutator_torus_axis_le (h : IsCliffordFamily α β) (J μ : ℝ) (i₀ : ι)
    {X Y : Set (ι → ZMod L)} {D B : Matrix ((ι → ZMod L) × S) ((ι → ZMod L) × S) ℂ}
    (hD : SiteSuppG Prod.fst X D) (hB : SiteSuppG Prod.fst Y B) {lam rX rY : ℝ}
    (hlam : 0 ≤ lam) (hX : ∀ x ∈ X, ringDist0 L (x i₀) ≤ rX)
    (hY : ∀ x ∈ Y, rY ≤ ringDist0 L (x i₀)) {u : ℝ} (hu : 0 ≤ u) :
    ‖heisenbergFlow ((-Complex.I) • latticeDiracHam (L := L) α β J μ) u D * B
        - B * heisenbergFlow ((-Complex.I) • latticeDiracHam (L := L) α β J μ) u D‖
      ≤ 2 * ‖D‖ * ‖B‖ * Real.exp (-lam * (rY - rX))
        * Real.exp (2 * |J| * Real.sinh lam * u) := by
  have hS' : ((-Complex.I) • latticeDiracHam (L := L) α β J μ)ᴴ
      = -((-Complex.I) • latticeDiracHam (L := L) α β J μ) := by
    rw [Matrix.conjTranspose_smul, (latticeDiracHam_isHermitian h J μ).eq]
    simp
  have hw : AxisLip (fun x : ι → ZMod L => -ringDist0 L (x i₀))
      (fun i => if i = i₀ then 1 else 0) := fun i x => by
    rw [neg_sub_neg, abs_sub_comm]
    exact axisLip_axis (L := L) i₀ i x
  have e : ∑ i, Real.sinh (lam * (if i = i₀ then (1 : ℝ) else 0)) = Real.sinh lam := by
    rw [Finset.sum_eq_single i₀]
    · simp
    · intro i _ hi
      simp [hi]
    · simp
  have hG := norm_weighted_torus_propagator_le h J μ hw hlam hu
  rw [e] at hG
  have key := norm_commutator_weighted_le hS' hD hB
    (fun x : ι → ZMod L => -ringDist0 L (x i₀)) (wX := -rX) (wY := -rY) hlam
    (fun p hp => neg_le_neg (hX _ hp)) (fun p hp => neg_le_neg (hY _ hp)) u hG
  rwa [show -lam * (-rX - -rY) = -lam * (rY - rX) by ring] at key

end Torus

end CSD.RecordLayer

end
