/-
Copyright (c) 2026 Zayn Blore. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zayn Blore
-/
module

public import CsdLean4.RecordLayer.NearCalibratedChain
public import CsdLean4.LF4.MomentBornN
public import CsdLean4.LF4.MomentPushforward

/-!
# RecordLayer/NearCalibratedRate: how fast the nearly calibrated carriers thin out

**Category:** 7-SigmaLayer (dynamical measurement). The author's programme of 2026-12-13
("Physical origin of quantum measurement"), Task 5, the chain on carriers of positive volume.
BACKLOG #445.

`NearCalibratedChain.lean` shows that the carriers whose registers hold at least `1 − δ` and at
most `δ` have positive volume, and that it goes to `0` with `δ`. Here the rate is found: for the
system with two registers the Fubini–Study volume of those carriers is of the order `δ⁶`,

  `7! (δ / 7)⁶ (1 − δ) ≤ μ_FS(nearSet δ) ≤ 7! δ⁶`.

**Why the sixth power.** The carrier has eight basis weights, which add to `1`. The register of
`1` holding at least `1 − δ` and the register of `0` holding at most `δ` force six of the eight
weights to be at most `δ` each, and are implied by those six adding to at most `δ`. The weights
under `μ_FS` are uniform on the simplex (`fs_moment_joint_dirichlet_N`), so the volume is that
of a corner of the simplex in which six coordinates are small.

**The proof.** The uniform law is stated in the first `M` of the `M + 1` weights. A permutation
of the basis, which `μ_FS` does not see (`fsMeasure_perm`), brings the two large weights to one
free coordinate and the dropped one. The volume is then squeezed between two boxes.

## Main results

* `permUnitary`, `momentMap_permUnitary_smul`, `fsMeasure_perm`.
* `fsMeasure_free_eq` — the law of the free weights.
* `fsMeasure_free_small_le`, `le_fsMeasure_free_small` — the two boxes.
* ★★ `fsMeasure_allSmall_le`, `le_fsMeasure_sumSmall` — all weights but two at most `δ`, or
  adding to at most `δ`, for any two indices.
* `expectation_bitProj_eq_sum`, `nearSet_subset_allSmall`, `sumSmall_subset_nearSet`.
* ★★★ `fsMeasure_nearSet_le`, `le_fsMeasure_nearSet` — the rate, for any two registers that
  leave two indices.
* ★★★ `fsMeasure_chainNear_le`, `le_fsMeasure_chainNear` — the rate `δ⁶` for the system with
  two registers.

## Exact scope

* **The order `δ⁶`, not the constant.** The two bounds differ by the factor `7⁶ / (1 − δ)`. The
  exact volume is a polynomial in `δ` and is not computed.
* **The Fubini–Study volume of the carriers.** The arena's symplectic volume of the same set,
  whatever the pointer, is this times the arena's total mass (`arenaVolume_eq_ofReal_smul_kMuL`);
  that product is not restated.
* The general statement is for two diagonal projectors `B`, `C` whose difference `B \\ C` is
  two indices. For the chain it holds for every role assignment.
* Nothing here is about the dynamics. The detector's calibration (UA-24) is not used.

## References

`RecordLayer/NearCalibratedChain.lean` (`nearSet`, `arenaVolume_nearSet_pos`,
`exists_arenaVolume_nearSet_lt`); `LF4/MomentDirichletN.lean` (`fs_moment_joint_dirichlet_N`);
`LF4/MomentBornN.lean` (`measurable_ratio_momentMap`); `LF4/MomentPushforward.lean`
(`momentMap_orbit`); `Mathlib/LinearAlgebra/Projectivization/FubiniStudy.lean`
(`fsMeasure_smul_invariant`); `RecordLayer/FirstLink.lean` (`expectation_bitProj_rep`);
`specs/BACKLOG.md` #445; `specs/future-work.md`.
-/

@[expose] public section

noncomputable section

open Projectivization MeasureTheory Set Filter CSD.LF4 Matrix.UnitaryGroup
open scoped Manifold ContDiff LinearAlgebra.Projectivization Matrix.Norms.L2Operator Topology
open scoped Matrix ENNReal

namespace CSD.RecordLayer

section Rate

variable {M : ℕ}

/-! ### A permutation of the basis -/

/-- The permutation of the basis by `σ`, as a unitary. -/
def permUnitary (σ : Equiv.Perm (Fin (M + 1))) : Matrix.unitaryGroup (Fin (M + 1)) ℂ :=
  ⟨σ.permMatrix ℂ, by
    rw [Matrix.mem_unitaryGroup_iff, Matrix.star_eq_conjTranspose,
      Matrix.conjTranspose_permMatrix, ← Matrix.permMatrix_mul]
    simp [Matrix.permMatrix_one]⟩

/-- The weights of a permuted carrier are the permuted weights. -/
theorem momentMap_permUnitary_smul (σ : Equiv.Perm (Fin (M + 1))) (p : CPN (M + 1))
    (i : Fin (M + 1)) : momentMap (permUnitary σ • p) i = momentMap p (σ i) := by
  have hi : (Matrix.toEuclideanLin (permUnitary σ).val p.rep) i = p.rep (σ i) := by
    show (σ.permMatrix ℂ *ᵥ (WithLp.ofLp p.rep)) i = _
    rw [Matrix.permMatrix_mulVec]
    rfl
  rw [momentMap_orbit, norm_toEuclideanLin_unitary, hi]
  rfl

/-- **The Fubini–Study measure does not see a permutation of the basis**: an event about the
weights has the same volume as the event about the permuted weights. -/
theorem fsMeasure_perm (p₀ : CPN (M + 1)) (σ : Equiv.Perm (Fin (M + 1)))
    {T : Set (Fin (M + 1) → ℝ)} (hT : MeasurableSet T) :
    fsMeasure p₀ {p | (fun i => momentMap p (σ i)) ∈ T}
      = fsMeasure p₀ {p | (fun i => momentMap p i) ∈ T} := by
  have hm : Measurable fun p : CPN (M + 1) => fun i => momentMap p i :=
    measurable_pi_iff.mpr fun i => momentMap_measurable i
  have hA : MeasurableSet {p : CPN (M + 1) | (fun i => momentMap p i) ∈ T} := hm hT
  have hinv := fsMeasure_smul_invariant (permUnitary σ) p₀
  conv_rhs => rw [← hinv]
  rw [Measure.map_apply (continuous_const_smul _).measurable hA]
  congr 1
  ext p
  show (fun i => momentMap p (σ i)) ∈ T ↔ (fun i => momentMap (permUnitary σ • p) i) ∈ T
  rw [show (fun i => momentMap (permUnitary σ • p) i) = fun i => momentMap p (σ i) from
    funext fun i => momentMap_permUnitary_smul σ p i]

/-! ### The law of the free weights, and two boxes -/

/-- **The law of the first `M` weights**: an event about them has Fubini–Study volume `M!` times
the Lebesgue volume of the event inside the open simplex. -/
theorem fsMeasure_free_eq (p₀ : CPN (M + 1)) {R : Set (Fin M → ℝ)} (hR : MeasurableSet R) :
    fsMeasure p₀ {p | (fun k : Fin M => momentMap p (Fin.castSucc k)) ∈ R}
      = (Nat.factorial M : ℝ≥0∞) * volume (R ∩ openSimplexFree) := by
  have h := congrArg (fun μ : Measure (Fin M → ℝ) => μ R) (fs_moment_joint_dirichlet_N p₀)
  simp only [Measure.map_apply measurable_ratio_momentMap hR, Measure.smul_apply,
    Measure.restrict_apply hR, smul_eq_mul] at h
  rw [← h]
  congr 1
  ext p
  have hr : ratioN (fun i => momentMap p i) = fun k : Fin M => momentMap p (Fin.castSucc k) := by
    funext k
    unfold ratioN
    rw [momentMap_sum_eq_one, div_one]
  show (fun k : Fin M => momentMap p (Fin.castSucc k)) ∈ R
    ↔ ratioN (fun i => momentMap p i) ∈ R
  rw [hr]

/-- The product over the free indices of a value at `a` and another elsewhere. -/
theorem prod_ite_eq_mul_pow (a : Fin M) (c d : ℝ≥0∞) :
    ∏ k : Fin M, (if k = a then c else d) = c * d ^ (M - 1) := by
  have h1 : (if a = a then c else d) = c := by simp
  have h2 : ∏ k ∈ Finset.univ.erase a, (if k = a then c else d) = d ^ (M - 1) := by
    have hc : ∀ k ∈ Finset.univ.erase a, (if k = a then c else d) = d := fun k hk => by
      simp [Finset.ne_of_mem_erase hk]
    rw [Finset.prod_congr rfl hc, Finset.prod_const,
      Finset.card_erase_of_mem (Finset.mem_univ a), Finset.card_univ, Fintype.card_fin]
  rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ a), h1, h2]

/-- **The outer box.** The carriers whose free weights other than `a` are all at most `δ` have
volume at most `M! δ^(M − 1)`. -/
theorem fsMeasure_free_small_le (p₀ : CPN (M + 1)) (a : Fin M) (δ : ℝ) :
    fsMeasure p₀ {p | ∀ k : Fin M, k ≠ a → momentMap p (Fin.castSucc k) ≤ δ}
      ≤ (Nat.factorial M : ℝ≥0∞) * ENNReal.ofReal δ ^ (M - 1) := by
  have hR : MeasurableSet {t : Fin M → ℝ | ∀ k : Fin M, k ≠ a → t k ≤ δ} := by
    have h : {t : Fin M → ℝ | ∀ k : Fin M, k ≠ a → t k ≤ δ}
        = ⋂ k : Fin M, {t : Fin M → ℝ | k ≠ a → t k ≤ δ} := by
      ext t
      simp
    rw [h]
    refine MeasurableSet.iInter fun k => ?_
    by_cases hk : k = a
    · simp [hk]
    · simpa [hk] using measurableSet_le (measurable_pi_apply k) measurable_const
  have hset : {p : CPN (M + 1) | ∀ k : Fin M, k ≠ a → momentMap p (Fin.castSucc k) ≤ δ}
      = {p | (fun k : Fin M => momentMap p (Fin.castSucc k))
        ∈ {t : Fin M → ℝ | ∀ k : Fin M, k ≠ a → t k ≤ δ}} := rfl
  rw [hset, fsMeasure_free_eq p₀ hR]
  refine mul_le_mul_right ?_ _
  have hsub : {t : Fin M → ℝ | ∀ k : Fin M, k ≠ a → t k ≤ δ} ∩ openSimplexFree
      ⊆ Set.pi Set.univ fun k : Fin M => if k = a then Ioc (0 : ℝ) 1 else Ioc 0 δ := by
    rintro t ⟨ht, hpos, hsum⟩ k -
    show t k ∈ (if k = a then Ioc (0 : ℝ) 1 else Ioc 0 δ)
    by_cases hk : k = a
    · rw [show (if k = a then Ioc (0 : ℝ) 1 else Ioc 0 δ) = Ioc 0 1 by simp [hk]]
      exact ⟨hpos k, ((Finset.single_le_sum (fun j _ => (hpos j).le)
        (Finset.mem_univ k)).trans_lt hsum).le⟩
    · rw [show (if k = a then Ioc (0 : ℝ) 1 else Ioc 0 δ) = Ioc 0 δ by simp [hk]]
      exact ⟨hpos k, ht k hk⟩
  refine (measure_mono hsub).trans ?_
  rw [volume_pi_pi]
  have hv : ∀ k : Fin M, volume (if k = a then Ioc (0 : ℝ) 1 else Ioc 0 δ)
      = if k = a then (1 : ℝ≥0∞) else ENNReal.ofReal δ := fun k => by
    by_cases hk : k = a
    · simp [hk]
    · simp [hk]
  rw [Finset.prod_congr rfl fun k _ => hv k, prod_ite_eq_mul_pow, one_mul]

/-- **The inner box.** For `δ > 0`, the carriers whose free weights other than `a` add to at
most `δ` have volume at least `M! (δ / M)^(M − 1) (1 − δ)`. -/
theorem le_fsMeasure_free_small (p₀ : CPN (M + 1)) (a : Fin M) {δ : ℝ} (hδ0 : 0 < δ) :
    (Nat.factorial M : ℝ≥0∞) * (ENNReal.ofReal (1 - δ) * ENNReal.ofReal (δ / M) ^ (M - 1))
      ≤ fsMeasure p₀
        {p | ∑ k : Fin M, (if k = a then 0 else momentMap p (Fin.castSucc k)) ≤ δ} := by
  have hM : (0 : ℝ) < M := Nat.cast_pos.mpr (Fin.pos a)
  have hR : MeasurableSet {t : Fin M → ℝ | ∑ k : Fin M, (if k = a then 0 else t k) ≤ δ} :=
    measurableSet_le (Finset.measurable_sum _ fun k _ => by
      by_cases hk : k = a
      · simp [hk]
      · simpa [hk] using measurable_pi_apply k) measurable_const
  have hset : {p : CPN (M + 1) |
        ∑ k : Fin M, (if k = a then 0 else momentMap p (Fin.castSucc k)) ≤ δ}
      = {p | (fun k : Fin M => momentMap p (Fin.castSucc k))
        ∈ {t : Fin M → ℝ | ∑ k : Fin M, (if k = a then 0 else t k) ≤ δ}} := rfl
  rw [hset, fsMeasure_free_eq p₀ hR]
  refine mul_le_mul_right ?_ _
  have hsub : (Set.pi Set.univ fun k : Fin M =>
        if k = a then Ioo (0 : ℝ) (1 - δ) else Ioo 0 (δ / M))
      ⊆ {t : Fin M → ℝ | ∑ k : Fin M, (if k = a then 0 else t k) ≤ δ} ∩ openSimplexFree := by
    intro t ht
    have hk : ∀ k : Fin M, k ≠ a → t k ∈ Ioo (0 : ℝ) (δ / M) := fun k hk => by
      have h : t k ∈ (if k = a then Ioo (0 : ℝ) (1 - δ) else Ioo 0 (δ / M)) :=
        ht k (Set.mem_univ k)
      simpa [hk] using h
    have ha : t a ∈ Ioo (0 : ℝ) (1 - δ) := by
      have h : t a ∈ (if a = a then Ioo (0 : ℝ) (1 - δ) else Ioo 0 (δ / M)) :=
        ht a (Set.mem_univ a)
      simpa using h
    have hterm : ∀ k : Fin M, (if k = a then 0 else t k) ≤ δ / M := fun k => by
      by_cases hka : k = a
      · rw [show (if k = a then (0 : ℝ) else t k) = 0 by simp [hka]]
        positivity
      · rw [show (if k = a then (0 : ℝ) else t k) = t k by simp [hka]]
        exact (hk k hka).2.le
    have hsum : ∑ k : Fin M, (if k = a then 0 else t k) ≤ δ := by
      refine (Finset.sum_le_sum fun k _ => hterm k).trans ?_
      rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
      exact le_of_eq (by field_simp)
    refine ⟨hsum, fun k => ?_, ?_⟩
    · by_cases hka : k = a
      · rw [hka]
        exact ha.1
      · exact (hk k hka).1
    · have hsplit : ∑ k : Fin M, t k
          = t a + ∑ k : Fin M, (if k = a then 0 else t k) := by
        have e1 : (if a = a then (0 : ℝ) else t a) = 0 := by simp
        rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ a),
          ← Finset.add_sum_erase Finset.univ (fun k => if k = a then 0 else t k)
            (Finset.mem_univ a), e1, zero_add]
        congr 1
        exact Finset.sum_congr rfl fun k hk => by simp [Finset.ne_of_mem_erase hk]
      rw [hsplit]
      linarith [ha.2]
  refine le_trans ?_ (measure_mono hsub)
  rw [volume_pi_pi]
  have hv : ∀ k : Fin M, volume (if k = a then Ioo (0 : ℝ) (1 - δ) else Ioo 0 (δ / M))
      = if k = a then ENNReal.ofReal (1 - δ) else ENNReal.ofReal (δ / M) := fun k => by
    by_cases hk : k = a
    · simp [hk]
    · simp [hk]
  rw [Finset.prod_congr rfl fun k _ => hv k, prod_ite_eq_mul_pow]

/-! ### All weights but two -/

/-- A permutation that takes `u` to a free index and `v` to the dropped one. -/
theorem exists_perm_free_last (a : Fin M) {u v : Fin (M + 1)} (huv : u ≠ v) :
    ∃ τ : Equiv.Perm (Fin (M + 1)), τ u = Fin.castSucc a ∧ τ v = Fin.last M := by
  have hc : Fin.castSucc a ≠ Fin.last M := (Fin.castSucc_lt_last a).ne
  have hw : Equiv.swap v (Fin.last M) u ≠ Fin.last M := fun h => by
    have h' : Equiv.swap v (Fin.last M) u = Equiv.swap v (Fin.last M) v := by
      rw [h, Equiv.swap_apply_left]
    exact huv ((Equiv.swap v (Fin.last M)).injective h')
  refine ⟨Equiv.swap (Equiv.swap v (Fin.last M) u) (Fin.castSucc a) * Equiv.swap v (Fin.last M),
    ?_, ?_⟩
  · rw [Equiv.Perm.mul_apply, Equiv.swap_apply_left]
  · rw [Equiv.Perm.mul_apply, Equiv.swap_apply_left,
      Equiv.swap_apply_of_ne_of_ne (Ne.symm hw) (Ne.symm hc)]

/-- ★★ **All weights but two at most `δ`.** For two indices `u ≠ v`, the carriers whose other
weights are all at most `δ` have volume at most `M! δ^(M − 1)`. -/
theorem fsMeasure_allSmall_le (p₀ : CPN (M + 1)) {u v : Fin (M + 1)} (huv : u ≠ v) (δ : ℝ) :
    fsMeasure p₀ {p | ∀ i, i ≠ u → i ≠ v → momentMap p i ≤ δ}
      ≤ (Nat.factorial M : ℝ≥0∞) * ENNReal.ofReal δ ^ (M - 1) := by
  have hMpos : 0 < M := by
    rcases Nat.eq_zero_or_pos M with h | h
    · subst h
      exact absurd (Fin.ext (by have := u.isLt; have := v.isLt; omega)) huv
    · exact h
  obtain ⟨τ, hτu, hτv⟩ := exists_perm_free_last (⟨0, hMpos⟩ : Fin M) huv
  have hT : MeasurableSet {m : Fin (M + 1) → ℝ |
      ∀ i, i ≠ Fin.castSucc (⟨0, hMpos⟩ : Fin M) → i ≠ Fin.last M → m i ≤ δ} := by
    have h : {m : Fin (M + 1) → ℝ |
          ∀ i, i ≠ Fin.castSucc (⟨0, hMpos⟩ : Fin M) → i ≠ Fin.last M → m i ≤ δ}
        = ⋂ i : Fin (M + 1), {m : Fin (M + 1) → ℝ |
          i ≠ Fin.castSucc (⟨0, hMpos⟩ : Fin M) → i ≠ Fin.last M → m i ≤ δ} := by
      ext m
      simp
    rw [h]
    refine MeasurableSet.iInter fun i => ?_
    by_cases h1 : i = Fin.castSucc (⟨0, hMpos⟩ : Fin M)
    · rw [show {m : Fin (M + 1) → ℝ |
          i ≠ Fin.castSucc (⟨0, hMpos⟩ : Fin M) → i ≠ Fin.last M → m i ≤ δ} = Set.univ from
        Set.eq_univ_of_forall fun m hh => absurd h1 hh]
      exact MeasurableSet.univ
    by_cases h2 : i = Fin.last M
    · rw [show {m : Fin (M + 1) → ℝ |
          i ≠ Fin.castSucc (⟨0, hMpos⟩ : Fin M) → i ≠ Fin.last M → m i ≤ δ} = Set.univ from
        Set.eq_univ_of_forall fun m _ hh => absurd h2 hh]
      exact MeasurableSet.univ
    · rw [show {m : Fin (M + 1) → ℝ |
          i ≠ Fin.castSucc (⟨0, hMpos⟩ : Fin M) → i ≠ Fin.last M → m i ≤ δ}
          = {m | m i ≤ δ} from
        Set.ext fun m => ⟨fun h => h h1 h2, fun h _ _ => h⟩]
      exact measurableSet_le (measurable_pi_apply i) measurable_const
  have hperm := fsMeasure_perm p₀ τ hT
  have hL : {p : CPN (M + 1) | ∀ i, i ≠ u → i ≠ v → momentMap p i ≤ δ}
      ⊆ {p | (fun i => momentMap p (τ.symm i)) ∈ {m : Fin (M + 1) → ℝ |
        ∀ i, i ≠ Fin.castSucc (⟨0, hMpos⟩ : Fin M) → i ≠ Fin.last M → m i ≤ δ}} := by
    intro p hp i h1 h2
    refine hp (τ.symm i) (fun h => h1 ?_) (fun h => h2 ?_)
    · rw [← hτu, ← h, Equiv.apply_symm_apply]
    · rw [← hτv, ← h, Equiv.apply_symm_apply]
  have hperm' := fsMeasure_perm p₀ τ.symm hT
  refine (measure_mono hL).trans ?_
  rw [hperm']
  refine le_trans (measure_mono ?_) (fsMeasure_free_small_le p₀ ⟨0, hMpos⟩ δ)
  intro p hp k hk
  exact hp (Fin.castSucc k) (fun h => hk (Fin.castSucc_injective M h))
    (Fin.castSucc_lt_last k).ne

/-- ★★ **All weights but two adding to at most `δ`.** For two indices `u ≠ v` and `δ > 0`,
the carriers whose other weights add to at most `δ` have volume at least
`M! (δ / M)^(M − 1) (1 − δ)`. -/
theorem le_fsMeasure_sumSmall (p₀ : CPN (M + 1)) {u v : Fin (M + 1)} (huv : u ≠ v) {δ : ℝ}
    (hδ0 : 0 < δ) :
    (Nat.factorial M : ℝ≥0∞) * (ENNReal.ofReal (1 - δ) * ENNReal.ofReal (δ / M) ^ (M - 1))
      ≤ fsMeasure p₀ {p | ∑ i, (if i = u ∨ i = v then 0 else momentMap p i) ≤ δ} := by
  have hMpos : 0 < M := by
    rcases Nat.eq_zero_or_pos M with h | h
    · subst h
      exact absurd (Fin.ext (by have := u.isLt; have := v.isLt; omega)) huv
    · exact h
  set a : Fin M := ⟨0, hMpos⟩ with ha
  obtain ⟨τ, hτu, hτv⟩ := exists_perm_free_last a huv
  have hT : MeasurableSet {m : Fin (M + 1) → ℝ |
      ∑ i, (if i = Fin.castSucc a ∨ i = Fin.last M then 0 else m i) ≤ δ} :=
    measurableSet_le (Finset.measurable_sum _ fun i _ => by
      by_cases hi : i = Fin.castSucc a ∨ i = Fin.last M
      · simp [hi]
      · simpa [hi] using measurable_pi_apply i) measurable_const
  have hperm := fsMeasure_perm p₀ τ.symm hT
  have hsum : ∀ p : CPN (M + 1),
      ∑ i, (if i = Fin.castSucc a ∨ i = Fin.last M then 0 else momentMap p (τ.symm i))
        = ∑ i, (if i = u ∨ i = v then 0 else momentMap p i) := fun p => by
    rw [← Equiv.sum_comp τ]
    refine Finset.sum_congr rfl fun i _ => ?_
    have h1 : τ i = Fin.castSucc a ↔ i = u := by
      rw [← hτu]
      exact τ.injective.eq_iff
    have h2 : τ i = Fin.last M ↔ i = v := by
      rw [← hτv]
      exact τ.injective.eq_iff
    simp only [h1, h2, Equiv.symm_apply_apply]
  have hfree : ∀ p : CPN (M + 1),
      ∑ i, (if i = Fin.castSucc a ∨ i = Fin.last M then 0 else momentMap p i)
        = ∑ k : Fin M, (if k = a then 0 else momentMap p (Fin.castSucc k)) := fun p => by
    have e : (if Fin.last M = Fin.castSucc a ∨ Fin.last M = Fin.last M then (0 : ℝ)
        else momentMap p (Fin.last M)) = 0 := by simp
    rw [Fin.sum_univ_castSucc, e, add_zero]
    refine Finset.sum_congr rfl fun k _ => ?_
    have h1 : (Fin.castSucc k = Fin.castSucc a ∨ Fin.castSucc k = Fin.last M) ↔ k = a :=
      ⟨fun h => h.elim (fun h => Fin.castSucc_injective M h)
        (fun h => absurd h (Fin.castSucc_lt_last k).ne), fun h => Or.inl (by rw [h])⟩
    simp only [h1]
  refine (le_fsMeasure_free_small p₀ a hδ0).trans (le_of_eq ?_)
  have hset1 : {p : CPN (M + 1) |
        ∑ k : Fin M, (if k = a then 0 else momentMap p (Fin.castSucc k)) ≤ δ}
      = {p | (fun i => momentMap p i) ∈ {m : Fin (M + 1) → ℝ |
        ∑ i, (if i = Fin.castSucc a ∨ i = Fin.last M then 0 else m i) ≤ δ}} := by
    ext p
    show _ ≤ δ ↔ _ ≤ δ
    rw [hfree p]
  have hset2 : {p : CPN (M + 1) | ∑ i, (if i = u ∨ i = v then 0 else momentMap p i) ≤ δ}
      = {p | (fun i => momentMap p (τ.symm i)) ∈ {m : Fin (M + 1) → ℝ |
        ∑ i, (if i = Fin.castSucc a ∨ i = Fin.last M then 0 else m i) ≤ δ}} := by
    ext p
    show _ ≤ δ ↔ _ ≤ δ
    rw [hsum p]
  rw [hset1, hset2, hperm]

end Rate

/-! ### The nearly calibrated carriers -/

section Near

variable {N : ℕ} {B C : Finset (Fin (N + 1))}

/-- The weight that a carrier holds on a diagonal projector is the sum of its basis weights on
the chosen indices. -/
theorem expectation_bitProj_eq_sum (A : Finset (Fin (N + 1))) (x : CPN (N + 1)) :
    expectation (bitProj A) x = ∑ i, if i ∈ A then momentMap x i else 0 := by
  rw [expectation_bitProj_rep, Finset.sum_div]
  refine Finset.sum_congr rfl fun i _ => ?_
  by_cases hi : i ∈ A
  · simp only [hi, ↓reduceIte]
    rfl
  · simp [hi]

/-- If `B \\ C` is the two indices `u`, `v`, a nearly calibrated carrier has every other weight
at most `δ`. -/
theorem nearSet_subset_allSmall {u v : Fin (N + 1)}
    (h : ∀ i, (i ∈ B ∧ i ∉ C) ↔ (i = u ∨ i = v)) (δ : ℝ) :
    nearSet B C δ ⊆ {x | ∀ i, i ≠ u → i ≠ v → momentMap x i ≤ δ} := by
  rintro x ⟨hB, hC⟩ i hu hv
  rw [expectation_bitProj_eq_sum] at hB hC
  have hnot : ¬ (i ∈ B ∧ i ∉ C) := fun hi => ((h i).1 hi).elim hu hv
  by_cases hiC : i ∈ C
  · have hle := Finset.single_le_sum
      (f := fun j => if j ∈ C then momentMap x j else 0)
      (fun j _ => by
        by_cases hj : j ∈ C
        · simpa [hj] using momentMap_nonneg x j
        · simp [hj]) (Finset.mem_univ i)
    simp only [hiC, ↓reduceIte] at hle
    exact hle.trans hC
  · have hiB : i ∉ B := fun hi => hnot ⟨hi, hiC⟩
    have hsplit : (∑ j, if j ∈ B then momentMap x j else 0)
        + ∑ j, (if j ∈ B then 0 else momentMap x j) = 1 := by
      rw [← Finset.sum_add_distrib, ← momentMap_sum_eq_one x]
      refine Finset.sum_congr rfl fun j _ => ?_
      by_cases hj : j ∈ B
      · simp [hj]
      · simp [hj]
    have hle := Finset.single_le_sum
      (f := fun j => if j ∈ B then 0 else momentMap x j)
      (fun j _ => by
        by_cases hj : j ∈ B
        · simp [hj]
        · simpa [hj] using momentMap_nonneg x j) (Finset.mem_univ i)
    simp only [hiB, ↓reduceIte] at hle
    linarith

/-- If `B \\ C` is the two indices `u`, `v`, a carrier whose other weights add to at most `δ` is
nearly calibrated. -/
theorem sumSmall_subset_nearSet {u v : Fin (N + 1)}
    (h : ∀ i, (i ∈ B ∧ i ∉ C) ↔ (i = u ∨ i = v)) (δ : ℝ) :
    {x : CPN (N + 1) | ∑ i, (if i = u ∨ i = v then 0 else momentMap x i) ≤ δ}
      ⊆ nearSet B C δ := by
  intro x hx
  have hx' : ∑ i, (if i = u ∨ i = v then 0 else momentMap x i) ≤ δ := hx
  have hC : (∑ j, if j ∈ C then momentMap x j else 0)
      ≤ ∑ i, (if i = u ∨ i = v then 0 else momentMap x i) :=
    Finset.sum_le_sum fun j _ => by
      by_cases hj : j ∈ C
      · have hn : ¬ (j = u ∨ j = v) := fun huv => ((h j).2 huv).2 hj
        simp [hj, hn]
      · by_cases huv : j = u ∨ j = v
        · simp [hj, huv]
        · simpa [hj, huv] using momentMap_nonneg x j
  have hBc : (∑ j, if j ∈ B then 0 else momentMap x j)
      ≤ ∑ i, (if i = u ∨ i = v then 0 else momentMap x i) :=
    Finset.sum_le_sum fun j _ => by
      by_cases hj : j ∈ B
      · by_cases huv : j = u ∨ j = v
        · simp [hj, huv]
        · simpa [hj, huv] using momentMap_nonneg x j
      · have hn : ¬ (j = u ∨ j = v) := fun huv => hj ((h j).2 huv).1
        simp [hj, hn]
  have hsplit : (∑ j, if j ∈ B then momentMap x j else 0)
      + ∑ j, (if j ∈ B then 0 else momentMap x j) = 1 := by
    rw [← Finset.sum_add_distrib, ← momentMap_sum_eq_one x]
    refine Finset.sum_congr rfl fun j _ => ?_
    by_cases hj : j ∈ B
    · simp [hj]
    · simp [hj]
  refine ⟨?_, ?_⟩
  · rw [expectation_bitProj_eq_sum]
    linarith
  · rw [expectation_bitProj_eq_sum]
    linarith

/-- ★★★ **The nearly calibrated carriers have volume at most `N! δ^(N − 1)`**, when the two
registers leave two indices. -/
theorem fsMeasure_nearSet_le (p₀ : CPN (N + 1)) {u v : Fin (N + 1)} (huv : u ≠ v)
    (h : ∀ i, (i ∈ B ∧ i ∉ C) ↔ (i = u ∨ i = v)) (δ : ℝ) :
    fsMeasure p₀ (nearSet B C δ)
      ≤ (Nat.factorial N : ℝ≥0∞) * ENNReal.ofReal δ ^ (N - 1) :=
  (measure_mono (nearSet_subset_allSmall h δ)).trans (fsMeasure_allSmall_le p₀ huv δ)

/-- ★★★ **The nearly calibrated carriers have volume at least `N! (δ / N)^(N − 1) (1 − δ)`**,
when the two registers leave two indices and `δ > 0`. -/
theorem le_fsMeasure_nearSet (p₀ : CPN (N + 1)) {u v : Fin (N + 1)} (huv : u ≠ v)
    (h : ∀ i, (i ∈ B ∧ i ∉ C) ↔ (i = u ∨ i = v)) {δ : ℝ} (hδ0 : 0 < δ) :
    (Nat.factorial N : ℝ≥0∞) * (ENNReal.ofReal (1 - δ) * ENNReal.ofReal (δ / N) ^ (N - 1))
      ≤ fsMeasure p₀ (nearSet B C δ) :=
  (le_fsMeasure_sumSmall p₀ huv hδ0).trans (measure_mono (sumSmall_subset_nearSet h δ))

end Near

/-! ### The system with two registers -/

/-- Two different factors leave two basis indices: those where the first holds `1` and the
second holds `0`. -/
theorem exists_factorYes_diff : ∀ b c : Fin 3, b ≠ c →
    ∃ u v : Fin (7 + 1), u ≠ v
      ∧ ∀ i, (i ∈ factorYes b ∧ i ∉ factorYes c) ↔ (i = u ∨ i = v) := by
  decide

/-- ★★★ **For the system with two registers the nearly calibrated carriers have volume at most
`7! δ⁶`**, for every role assignment. -/
theorem fsMeasure_chainNear_le (p₀ : CPN (7 + 1)) (r : Equiv.Perm (Fin 3)) (δ : ℝ) :
    fsMeasure p₀ (nearSet (factorYes (r 1)) (factorYes (r 2)) δ)
      ≤ (Nat.factorial 7 : ℝ≥0∞) * ENNReal.ofReal δ ^ 6 := by
  obtain ⟨u, v, huv, h⟩ := exists_factorYes_diff (r 1) (r 2) (r.injective.ne (by decide))
  exact fsMeasure_nearSet_le p₀ huv h δ

/-- ★★★ **For the system with two registers the nearly calibrated carriers have volume at least
`7! (δ / 7)⁶ (1 − δ)`**, for every role assignment and `δ > 0`. -/
theorem le_fsMeasure_chainNear (p₀ : CPN (7 + 1)) (r : Equiv.Perm (Fin 3)) {δ : ℝ}
    (hδ0 : 0 < δ) :
    (Nat.factorial 7 : ℝ≥0∞) * (ENNReal.ofReal (1 - δ) * ENNReal.ofReal (δ / 7) ^ 6)
      ≤ fsMeasure p₀ (nearSet (factorYes (r 1)) (factorYes (r 2)) δ) := by
  obtain ⟨u, v, huv, h⟩ := exists_factorYes_diff (r 1) (r 2) (r.injective.ne (by decide))
  have hle := le_fsMeasure_nearSet p₀ huv h hδ0
  simpa using hle

end CSD.RecordLayer

end
