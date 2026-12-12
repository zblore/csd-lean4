/-
Copyright (c) 2026 Zayn Blore. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zayn Blore
-/
module

public import CsdLean4.RecordLayer.CompositeCellLawFreedom

/-!
# RecordLayer/ScalarCellLawUniqueness: a scalar cell law that does not signal is Born's

**Category:** 7-SigmaLayer (the record layer's own foundations). BACKLOG #19, composite
route. No new assumption.

A *scalar* cell law takes one function `f` of a weight and normalises:
`qᵢ = f(pᵢ) / ∑ⱼ f(pⱼ)`. The moment map is `f(x) = x` and `sqContext` is `f(x) = x²`. This
module asks which `f` give a joint law on two qubits whose first-party marginal is unchanged
by real rotations of the second qubit, with the composition rule of
`RecordLayer/CompositeCellLawFreedom.lean` (one field on the four joint weights).

## What is proved

* `eq_mul_of_add_of_nonneg`: a function that is additive on `{x, y ≥ 0, x + y < 1}` and
  non-negative on `[0, 1)` is `t ↦ 2 f(1/2) t` there. No continuity is assumed.
* ★ `scalarLaw_add_of_noSignal`: if `f(0) = 0`, `f > 0` on `(0, 1]` and the law does not
  signal under real rotations, then `f(x + y) = f(x) + f(y)` for `x, y ≥ 0`, `x + y < 1`.
  The states are rows `(a, 0)` and `(b, ib)` with `a² + 2b² = 1`.
* ★★ `scalarLaw_eq_self_of_noSignal`: under the same hypotheses the normalised law is the
  identity on the simplex, for every finite number of outcomes. This is the Born law.
* `scalarLaw_eq_mul_of_continuousOn`: with `f` continuous on `[0, 1]`, `f(t) = t f(1)` on
  `[0, 1]`.
* `jumpLaw_eq_self` and `jumpLaw_one_ne`: continuity cannot be derived. The function that is
  `t` below `1` and `5` at `1` meets every hypothesis and has `f(1) ≠ lim f`. It gives the
  same normalised law, because `f(1)` enters only at a vertex of the simplex, where the law
  is `1` whatever `f(1)` is.
* `noSignal_id`: the identity law does not signal under any unitary on the second qubit.
* `sqLaw_signals`: `f(x) = x²` signals under the Hadamard matrix (the law-level form of
  `sqContext_signals`).
* `scalarLaw_snoc_zero`: adding a zero-weight outcome changes no rate, when `f(0) = 0`.

Exact scope: the class is scalar laws, one `f` for every cell. The signalling test uses
only the listed two-qubit states and real rotations of the second qubit. Positivity of `f`
is used and cannot be dropped as stated (it makes the denominators positive and bounds `f`).
The general, non-scalar case is `RecordLayer/CompositeCellLawUniqueness.lean`.

## References

`RecordLayer/CompositeCellLawFreedom.lean` (`cellWeights`, `bobAct`, `aliceFirst`,
`hadamard2`, `rowWeight_bobAct`); `RecordLayer/CellLawFreedom.lean` (`sqContext`);
`RecordLayer/CellLawForced.lean` (`torusGenerated_eq_momentMap`);
`RecordLayer/CompositeCellLawUniqueness.lean`; `specs/POSITS.md` (Posit 1);
`specs/cell-law-scoping.md` (argument D); `specs/future-work.md`.
-/

@[expose] public section

open Matrix Filter Topology Set

namespace CSD
namespace RecordLayer

/-! ### Additive and non-negative on the open triangle -/

/-- **A restricted Cauchy equation.** A function additive on `{x, y ≥ 0, x + y < 1}` and
non-negative on `[0, 1)` is linear there, with slope `2 f(1/2)`. No continuity is assumed:
non-negativity bounds `f`, and doubling the argument halves the error. -/
theorem eq_mul_of_add_of_nonneg {f : ℝ → ℝ}
    (hadd : ∀ x y, 0 ≤ x → 0 ≤ y → x + y < 1 → f (x + y) = f x + f y)
    (hnn : ∀ x, 0 ≤ x → x < 1 → 0 ≤ f x) :
    ∀ t, 0 ≤ t → t < 1 → f t = 2 * f (1 / 2) * t := by
  set c : ℝ := 2 * f (1 / 2) with hc
  have hc0 : 0 ≤ c := by
    have := hnn (1 / 2) (by norm_num) (by norm_num)
    positivity
  have hhalf : f (1 / 2) = c / 2 := by rw [hc]; ring
  -- the error is at most `c / 2 ^ n` on `[0, 1/2)`, for every `n`
  have hbound : ∀ n : ℕ, ∀ t, 0 ≤ t → t < 1 / 2 → |f t - c * t| ≤ c * (1 / 2) ^ n := by
    intro n
    induction n with
    | zero =>
      intro t ht0 ht
      have h1 := hadd t (1 / 2 - t) ht0 (by linarith) (by linarith)
      rw [show t + (1 / 2 - t) = 1 / 2 by ring, hhalf] at h1
      have h2 := hnn t ht0 (by linarith)
      have h3 := hnn (1 / 2 - t) (by linarith) (by linarith)
      rw [abs_le]
      constructor <;> nlinarith
    | succ n ih =>
      intro t ht0 ht
      have hdbl : f (t + t) = f t + f t := hadd t t ht0 ht0 (by linarith)
      have key : |f (t + t) - c * (t + t)| ≤ c * (1 / 2) ^ n := by
        rcases lt_or_ge (t + t) (1 / 2) with hlt | hge
        · exact ih (t + t) (by linarith) hlt
        · have hs := hadd (t + t - 1 / 2) (1 / 2) (by linarith) (by norm_num) (by linarith)
          rw [show t + t - 1 / 2 + 1 / 2 = t + t by ring, hhalf] at hs
          have := ih (t + t - 1 / 2) (by linarith) (by linarith)
          rw [show f (t + t) - c * (t + t) = f (t + t - 1 / 2) - c * (t + t - 1 / 2) by
            rw [hs]; ring]
          exact this
      rw [hdbl, show f t + f t - c * (t + t) = 2 * (f t - c * t) by ring, abs_mul,
        abs_of_pos (by norm_num : (0:ℝ) < 2)] at key
      rw [pow_succ]
      linarith
  have hlow : ∀ t, 0 ≤ t → t < 1 / 2 → f t = c * t := by
    intro t ht0 ht
    by_contra hne
    have hpos : 0 < |f t - c * t| := abs_pos.mpr (sub_ne_zero.mpr hne)
    obtain ⟨n, hn⟩ := exists_pow_lt_of_lt_one (div_pos hpos (by linarith : (0:ℝ) < c + 1))
      (by norm_num : (1 / 2 : ℝ) < 1)
    have h1 := hbound n t ht0 ht
    have hpow : (0:ℝ) < (1 / 2) ^ n := by positivity
    have h2 : (c + 1) * (1 / 2) ^ n < |f t - c * t| := by
      rwa [lt_div_iff₀ (by linarith : (0:ℝ) < c + 1), mul_comm] at hn
    nlinarith
  intro t ht0 ht1
  rcases lt_or_ge t (1 / 2) with hlt | hge
  · exact hlow t ht0 hlt
  · have hs := hadd (t - 1 / 2) (1 / 2) (by linarith) (by norm_num) (by linarith)
    rw [show t - 1 / 2 + 1 / 2 = t by ring, hhalf, hlow (t - 1 / 2) (by linarith)
      (by linarith)] at hs
    rw [hs]
    ring

/-! ### Scalar laws -/

/-- **The scalar cell law of `f`**: `qᵢ = f(pᵢ) / ∑ⱼ f(pⱼ)`. -/
noncomputable def scalarLaw (f : ℝ → ℝ) {ι : Type*} [Fintype ι] (p : ι → ℝ) (i : ι) : ℝ :=
  f (p i) / ∑ j, f (p j)

/-- **No signalling to the first party under the local map `U`**, for a joint law `L` on the
four weights: at every normalised amplitude vector, the first party's marginal for outcome
`0` is the same before and after `U` acts on the second qubit. -/
def NoSignalAlice (L : (Fin 4 → ℝ) → Fin 4 → ℝ) (U : Matrix (Fin 2) (Fin 2) ℂ) : Prop :=
  ∀ ψ : Fin 4 → ℂ, ∑ k, cellWeights ψ k = 1 →
    aliceFirst (L (cellWeights (bobAct U ψ))) = aliceFirst (L (cellWeights ψ))

/-- A real rotation of the second qubit, written by its cosine and sine. -/
noncomputable def realRotation (c s : ℝ) : Matrix (Fin 2) (Fin 2) ℂ :=
  !![(c : ℂ), -(s : ℂ); (s : ℂ), (c : ℂ)]

/-- The weights of rows `(A, 0)` and `(B, iB)` after a real rotation of the second qubit. -/
lemma cellWeights_bobAct_realRotation (c s A B : ℝ) :
    cellWeights (bobAct (realRotation c s) ![(A : ℂ), 0, (B : ℂ), Complex.I * B])
      = ![(c * A) ^ 2, (s * A) ^ 2, (c ^ 2 + s ^ 2) * B ^ 2, (c ^ 2 + s ^ 2) * B ^ 2] := by
  funext k
  fin_cases k <;>
    simp [cellWeights, bobAct, realRotation, Matrix.mulVec, dotProduct, Fin.sum_univ_two,
      Complex.sq_norm, Complex.normSq_apply] <;>
    ring_nf <;> rw [sq_abs, sq_abs]

/-- ★ **No signalling forces additivity.** For a scalar law with `f(0) = 0` and `f > 0` on
`(0, 1]` that does not signal under real rotations of the second qubit,
`f(x + y) = f(x) + f(y)` whenever `x, y ≥ 0` and `x + y < 1`. -/
theorem scalarLaw_add_of_noSignal {f : ℝ → ℝ} (h0 : f 0 = 0)
    (hpos : ∀ x, 0 < x → x ≤ 1 → 0 < f x)
    (hns : ∀ c s : ℝ, c ^ 2 + s ^ 2 = 1 → NoSignalAlice (scalarLaw f) (realRotation c s))
    (x y : ℝ) (hx : 0 ≤ x) (hy : 0 ≤ y) (hxy : x + y < 1) : f (x + y) = f x + f y := by
  rcases eq_or_lt_of_le (add_nonneg hx hy) with hz | hpos'
  · have hx0 : x = 0 := by linarith
    have hy0 : y = 0 := by linarith
    simp [hx0, hy0, h0]
  set a2 : ℝ := x + y with ha2
  set b2 : ℝ := (1 - a2) / 2 with hb2
  have hb2pos : 0 < b2 := by rw [hb2]; linarith
  have hnnf : ∀ t, 0 ≤ t → t ≤ 1 → 0 ≤ f t := fun t ht0 ht1 => by
    rcases eq_or_lt_of_le ht0 with h | h
    · rw [← h, h0]
    · exact (hpos t h ht1).le
  set A : ℝ := Real.sqrt a2 with hA
  set B : ℝ := Real.sqrt b2 with hB
  have hAA : A ^ 2 = a2 := Real.sq_sqrt hpos'.le
  have hBB : B ^ 2 = b2 := Real.sq_sqrt hb2pos.le
  have hApos : 0 < A := Real.sqrt_pos.mpr hpos'
  set c : ℝ := Real.sqrt x / A with hcdef
  set s : ℝ := Real.sqrt y / A with hsdef
  have hcA : (c * A) ^ 2 = x := by
    rw [hcdef, div_mul_cancel₀ _ hApos.ne', Real.sq_sqrt hx]
  have hsA : (s * A) ^ 2 = y := by
    rw [hsdef, div_mul_cancel₀ _ hApos.ne', Real.sq_sqrt hy]
  have hcs : c ^ 2 + s ^ 2 = 1 := by
    rw [hcdef, hsdef, div_pow, div_pow, Real.sq_sqrt hx, Real.sq_sqrt hy, hAA, ← add_div]
    exact div_self hpos'.ne'
  have hw : cellWeights ![(A : ℂ), 0, (B : ℂ), Complex.I * B] = ![a2, 0, b2, b2] := by
    have := cellWeights_bobAct_realRotation 1 0 A B
    have hid : bobAct (realRotation 1 0) ![(A : ℂ), 0, (B : ℂ), Complex.I * B]
        = ![(A : ℂ), 0, (B : ℂ), Complex.I * B] := by
      funext k
      fin_cases k <;>
        simp [bobAct, realRotation, Matrix.mulVec, dotProduct, Fin.sum_univ_two]
    rw [hid] at this
    rw [this]
    funext k
    fin_cases k <;> simp [hAA, hBB]
  have hnorm : ∑ k, cellWeights ![(A : ℂ), 0, (B : ℂ), Complex.I * B] k = 1 := by
    rw [hw]
    simp [Fin.sum_univ_four]
    rw [hb2]
    ring
  have h := hns c s hcs _ hnorm
  rw [cellWeights_bobAct_realRotation, hw, hcA, hsA, hcs, one_mul, hBB] at h
  simp only [aliceFirst, scalarLaw, Fin.sum_univ_four, Matrix.cons_val_zero,
    Matrix.cons_val_one, Matrix.head_cons, Matrix.cons_val_two, Matrix.tail_cons,
    Matrix.cons_val_three, h0] at h
  have hD : 0 < f b2 := hpos b2 hb2pos (by rw [hb2]; linarith)
  have hfx := hnnf x hx (by linarith)
  have hfy := hnnf y hy (by linarith)
  have hfa : 0 < f a2 := hpos a2 hpos' (by linarith)
  rw [← add_div, ← add_div, div_eq_div_iff (by linarith) (by linarith)] at h
  nlinarith

/-- A scalar law whose `f` is linear with positive slope on `[0, 1)` and positive at `1` is
the identity on the simplex. The value `f(1)` enters only at a vertex. -/
theorem scalarLaw_eq_self_of_linear {f : ℝ → ℝ} {c : ℝ} (hc : 0 < c)
    (hlin : ∀ t, 0 ≤ t → t < 1 → f t = c * t) (h1 : 0 < f 1)
    {ι : Type*} [Fintype ι] (p : ι → ℝ) (hp : ∀ i, 0 ≤ p i) (hsum : ∑ i, p i = 1) :
    scalarLaw f p = p := by
  classical
  have hle : ∀ i, p i ≤ 1 := fun i => by
    rw [← hsum]
    exact Finset.single_le_sum (fun j _ => hp j) (Finset.mem_univ i)
  have hf0 : f 0 = 0 := by rw [hlin 0 le_rfl one_pos, mul_zero]
  by_cases hall : ∀ i, p i < 1
  · have hden : ∑ j, f (p j) = c := by
      rw [Finset.sum_congr rfl fun j _ => hlin (p j) (hp j) (hall j), ← Finset.mul_sum, hsum,
        mul_one]
    funext i
    rw [scalarLaw, hden, hlin (p i) (hp i) (hall i), mul_div_cancel_left₀ _ hc.ne']
  · push Not at hall
    obtain ⟨j, hj⟩ := hall
    have hj1 : p j = 1 := le_antisymm (hle j) hj
    have hzero : ∀ k, k ≠ j → p k = 0 := by
      intro k hk
      have h2 : p j + p k ≤ ∑ i, p i := by
        rw [← Finset.sum_pair hk.symm]
        exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) fun i _ _ => hp i
      have := hp k
      linarith
    have hden : ∑ i, f (p i) = f 1 := by
      rw [Finset.sum_eq_single j (fun k _ hk => by rw [hzero k hk, hf0])
        (fun h => absurd (Finset.mem_univ j) h), hj1]
    funext i
    rw [scalarLaw, hden]
    by_cases hij : i = j
    · rw [hij, hj1, div_self h1.ne']
    · rw [hzero i hij, hf0, zero_div]

/-- ★★ **A scalar cell law that does not signal is the Born law.** If `f(0) = 0`, `f > 0` on
`(0, 1]`, and the joint law on two qubits does not signal to the first party under real
rotations of the second qubit, then `f(pᵢ)/∑ⱼ f(pⱼ) = pᵢ` on the simplex, for every finite
number of outcomes. Continuity of `f` is not assumed. -/
theorem scalarLaw_eq_self_of_noSignal {f : ℝ → ℝ} (h0 : f 0 = 0)
    (hpos : ∀ x, 0 < x → x ≤ 1 → 0 < f x)
    (hns : ∀ c s : ℝ, c ^ 2 + s ^ 2 = 1 → NoSignalAlice (scalarLaw f) (realRotation c s))
    {ι : Type*} [Fintype ι] (p : ι → ℝ) (hp : ∀ i, 0 ≤ p i) (hsum : ∑ i, p i = 1) :
    scalarLaw f p = p := by
  have hlin := eq_mul_of_add_of_nonneg (scalarLaw_add_of_noSignal h0 hpos hns)
    (fun x hx hx1 => by
      rcases eq_or_lt_of_le hx with h | h
      · rw [← h, h0]
      · exact (hpos x h hx1.le).le)
  have hc : 0 < 2 * f (1 / 2) := by
    have := hpos (1 / 2) (by norm_num) (by norm_num)
    positivity
  exact scalarLaw_eq_self_of_linear hc hlin (hpos 1 one_pos le_rfl) p hp hsum

/-- With `f` continuous on `[0, 1]`, no signalling gives `f(t) = t f(1)` on `[0, 1]`. -/
theorem scalarLaw_eq_mul_of_continuousOn {f : ℝ → ℝ} (h0 : f 0 = 0)
    (hpos : ∀ x, 0 < x → x ≤ 1 → 0 < f x)
    (hns : ∀ c s : ℝ, c ^ 2 + s ^ 2 = 1 → NoSignalAlice (scalarLaw f) (realRotation c s))
    (hcont : ContinuousOn f (Icc 0 1)) (t : ℝ) (ht0 : 0 ≤ t) (ht1 : t ≤ 1) :
    f t = t * f 1 := by
  have hlin := eq_mul_of_add_of_nonneg (scalarLaw_add_of_noSignal h0 hpos hns)
    (fun x hx hx1 => by
      rcases eq_or_lt_of_le hx with h | h
      · rw [← h, h0]
      · exact (hpos x h hx1.le).le)
  have hf1 : f 1 = 2 * f (1 / 2) * 1 := by
    have : (𝓝[Ico (0:ℝ) 1] 1).NeBot := right_nhdsWithin_Ico_neBot one_pos
    have h1 : Tendsto f (𝓝[Ico (0:ℝ) 1] 1) (𝓝 (f 1)) :=
      (hcont 1 (right_mem_Icc.mpr zero_le_one)).mono_left
        (nhdsWithin_mono _ Ico_subset_Icc_self)
    have h2 : Tendsto f (𝓝[Ico (0:ℝ) 1] 1) (𝓝 (2 * f (1 / 2) * 1)) := by
      have hc : Continuous fun t : ℝ => 2 * f (1 / 2) * t := by fun_prop
      refine ((hc.tendsto 1).mono_left nhdsWithin_le_nhds).congr' ?_
      exact eventually_nhdsWithin_of_forall fun t ht => (hlin t ht.1 ht.2).symm
    exact tendsto_nhds_unique h1 h2
  rcases eq_or_lt_of_le ht1 with h | h
  · rw [h, one_mul]
  · rw [hlin t ht0 h, hf1]
    ring

/-! ### Continuity cannot be derived, and is not needed -/

/-- `t` below `1`, and `5` from `1` on. -/
noncomputable def jumpFn (t : ℝ) : ℝ := if t < 1 then t else 5

/-- The law of `jumpFn` is the identity on the simplex, so it signals under nothing. -/
theorem jumpLaw_eq_self {ι : Type*} [Fintype ι] (p : ι → ℝ) (hp : ∀ i, 0 ≤ p i)
    (hsum : ∑ i, p i = 1) : scalarLaw jumpFn p = p :=
  scalarLaw_eq_self_of_linear (c := 1) one_pos
    (fun t _ ht => by simp [jumpFn, ht]) (by simp [jumpFn]) p hp hsum

/-- `jumpFn` is not `t ↦ t f(1)`: at `t = 1/2` it is `1/2`, and `(1/2) f(1) = 5/2`. So the
conclusion `f(t) = t f(1)` needs continuity; the conclusion about the law does not. -/
theorem jumpLaw_one_ne : jumpFn (1 / 2) ≠ 1 / 2 * jumpFn 1 := by
  simp [jumpFn]
  norm_num

/-! ### The identity law does not signal; the squares law does -/

/-- **The identity law does not signal** under any unitary on the second qubit. -/
theorem noSignal_id {U : Matrix (Fin 2) (Fin 2) ℂ} (hU : Uᴴ * U = 1) :
    NoSignalAlice (fun p => p) U := fun ψ _ => rowWeight_bobAct hU ψ

/-- **The squares law signals** under the Hadamard matrix. -/
theorem sqLaw_signals : ¬ NoSignalAlice (scalarLaw fun x => x ^ 2) hadamard2 := by
  intro h
  have := h compAmp sum_cellWeights_compAmp
  rw [bobAct_hadamard2_compAmp, cellWeights_compAmp, cellWeights_compAmp'] at this
  simp only [aliceFirst, scalarLaw, Fin.sum_univ_four, Matrix.cons_val_zero,
    Matrix.cons_val_one, Matrix.head_cons, Matrix.cons_val_two, Matrix.tail_cons,
    Matrix.cons_val_three] at this
  norm_num at this

/-! ### Zero-weight outcomes -/

/-- **Adding a zero-weight outcome changes no rate**, when `f(0) = 0`. -/
theorem scalarLaw_snoc_zero {f : ℝ → ℝ} (h0 : f 0 = 0) {n : ℕ} (p : Fin n → ℝ) (i : Fin n) :
    scalarLaw f (Fin.snoc p 0 : Fin (n + 1) → ℝ) (Fin.castSucc i) = scalarLaw f p i := by
  simp [scalarLaw, Fin.sum_univ_castSucc, h0]

/-- The added outcome gets rate zero. -/
theorem scalarLaw_snoc_zero_last {f : ℝ → ℝ} (h0 : f 0 = 0) {n : ℕ} (p : Fin n → ℝ) :
    scalarLaw f (Fin.snoc p 0 : Fin (n + 1) → ℝ) (Fin.last n) = 0 := by
  simp [scalarLaw, h0]

end RecordLayer
end CSD
