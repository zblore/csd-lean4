/-
Copyright (c) 2026 Zayn Blore. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zayn Blore
-/
module

public import Mathlib.Analysis.InnerProductSpace.Basic
public import Mathlib.LinearAlgebra.BilinearForm.Basic
public import Mathlib.Tactic.Module

/-!
# From a time separation on a cone to a Lorentzian inner product

**Category:** 7-SigmaLayer (the record layer; the geometry half of records→spacetime).
BACKLOG #446 (towards #298; brick L0 of the cone route).

A time separation on a cone of displacements that is superadditive (the reverse triangle
inequality), scales linearly and obeys one parallelogram-type identity is the square root of a
symmetric bilinear form. If it also has no flat pieces and the cone has a point with room around it,
that form is Lorentzian. This is the Lorentzian twin of the fact that a norm obeying the
parallelogram law comes from a Euclidean inner product.

The statements and the route of proof are those of E. Kharitonov and A. Ohanyan, *Topological cones
and positively polarizable hyperbolic norms*, arXiv:2508.17052 (Definitions 3.1 and 3.3, Proposition
3.4, Lemma 3.5, Theorems 3.6 and 3.22(ii)); Proposition 3.4 is there quoted from Beran, Braun,
Calisti, Gigli, McCann, Ohanyan, Rott and Sämann, and is proved here. The Lean text is written for
this repository; it is not a copy of another formalisation.

## What is proved

For a real vector space `V`, a set `F ⊆ V` and `τ : V → ℝ`:

* `IsHyperbolicNorm F τ` — `F` is a cone (it holds `0`, sums and nonnegative multiples) and `τ` is
  a finite hyperbolic norm on it: `0 ≤ τ`, `τ v + τ w ≤ τ (v + w)`, `τ (c • v) = c * τ v` for
  `0 ≤ c`. `PosPolarizable F τ` — `τ (v + 2w)² + τ v² = 2 τ (v + w)² + 2 τ w²` on `F`.
  `StrictlyHyperbolic F τ` — equality in the reverse triangle inequality only for dependent vectors.
  `Generating F` — every vector is a difference of two members of `F`.
* `hypPairing τ v w` — `(τ (v + w)² − τ v² − τ w²) / 2`; ★★ `hypPairing_add_left` (additive on the
  cone, from the parallelogram-type identity alone), ★ `mul_le_hypPairing` (the reverse
  Cauchy–Schwarz inequality), ★★ `hypPairing_smul_left` (it scales linearly; the proof uses that
  the pairing is nonnegative, through `eq_mul_of_additive_nonneg`).
* `exists_linearMap_of_cone`, `linearMap_ext_of_generating` — a map that is additive and scales
  linearly on a generating cone extends to exactly one linear map.
* ★★★ `exists_inducedForm` — **there is a bilinear form `B` on `V` with `B v w = hypPairing τ v w`
  on the cone**; `inducedForm_symm`, `inducedForm_self` (`B v v = τ v²` on the cone),
  `inducedForm_unique`.
* ★★ `inducedForm_nondegenerate` — if `τ` is strictly hyperbolic and positive somewhere, `B` is
  nondegenerate (Theorem 3.6).
* ★★★ `inducedForm_neg_of_orthogonal` — **if moreover some `t` in the cone has `τ t = 1` and room
  around it in every direction, `B` is negative on every nonzero vector orthogonal to `t`**
  (Theorem 3.22(ii)); with `B t t = 1` this is a Lorentzian form.
* ★★★ `hyperbolicNorm_lorentzian` — the package.

## What this says and does not say

* The cone here is a subset of a vector space that spans it. The paper starts from an abstract cone
  and builds the vector space; that construction is not formalised here.
* `τ` is finite. The paper allows the value `+∞` in its definition and assumes finiteness in its
  theorems.
* "Lorentzian" is stated as: `B t t = 1` and `B` is negative on the nonzero vectors orthogonal to
  `t`. The equivalence with a splitting into a positive line and a negative complement is the
  paper's Proposition 3.8 and is not restated.
* Nothing here says that the records of this library give such a `τ`. The record order has the
  reverse triangle inequality (`CV/CausalDistance.lean`, `causalDist_add_le`;
  `CV/ChronoPrecedes.lean`, `chronoDist_add_le`) on events. A cone of displacements, the scaling,
  the parallelogram-type identity and strict hyperbolicity are what records would have to supply.

References: `specs/BACKLOG.md` #446, #298, #111, #192; arXiv:2508.17052;
`CV/CausalDistance.lean`, `CV/ChronoPrecedes.lean`, `RecordLayer/LorentzKinematics.lean`
(`minkowskiInner`); `specs/future-work.md`.
-/

@[expose] public section

namespace CSD.RecordLayer

/-! ### An additive nonnegative function of a nonnegative real is linear -/

/-- A function that is additive and nonnegative on the nonnegative reals is linear there. -/
theorem eq_mul_of_additive_nonneg {f : ℝ → ℝ}
    (hadd : ∀ a b, 0 ≤ a → 0 ≤ b → f (a + b) = f a + f b)
    (hnn : ∀ a, 0 ≤ a → 0 ≤ f a) {a : ℝ} (ha : 0 ≤ a) : f a = a * f 1 := by
  have hmono : ∀ x y, 0 ≤ x → x ≤ y → f x ≤ f y := by
    intro x y hx hxy
    have h1 := hadd x (y - x) hx (sub_nonneg.2 hxy)
    rw [add_sub_cancel] at h1
    linarith [hnn (y - x) (sub_nonneg.2 hxy)]
  have h0 : f 0 = 0 := by
    have h1 := hadd 0 0 le_rfl le_rfl
    rw [add_zero] at h1
    linarith
  have hnat : ∀ (n : ℕ) (x : ℝ), 0 ≤ x → f (n * x) = n * f x := by
    intro n x hx
    induction n with
    | zero => simp [h0]
    | succ k ih =>
      rw [Nat.cast_succ, add_mul, one_mul, hadd _ _ (mul_nonneg (Nat.cast_nonneg k) hx) hx, ih]
      ring
  have hf1 : 0 ≤ f 1 := hnn 1 zero_le_one
  have key : ∀ n : ℕ, |(n : ℝ) * (f a - a * f 1)| ≤ f 1 := by
    intro n
    have hna : (0 : ℝ) ≤ n * a := mul_nonneg (Nat.cast_nonneg n) ha
    have hk1 : ((⌊(n : ℝ) * a⌋₊ : ℕ) : ℝ) ≤ n * a := Nat.floor_le hna
    have hk2 : (n : ℝ) * a < (⌊(n : ℝ) * a⌋₊ : ℕ) + 1 := Nat.lt_floor_add_one _
    have e1 := hnat ⌊(n : ℝ) * a⌋₊ 1 zero_le_one
    have e2 := hnat (⌊(n : ℝ) * a⌋₊ + 1) 1 zero_le_one
    rw [mul_one] at e1 e2
    rw [Nat.cast_succ] at e2
    have m1 := hmono _ _ (Nat.cast_nonneg ⌊(n : ℝ) * a⌋₊) hk1
    have m2 := hmono _ _ hna hk2.le
    rw [hnat n a ha] at m1 m2
    rw [e1] at m1
    rw [e2] at m2
    rw [abs_le]
    constructor <;> nlinarith
  by_contra hne
  have hd : 0 < |f a - a * f 1| := abs_pos.2 (sub_ne_zero.2 hne)
  obtain ⟨n, hn⟩ := exists_nat_gt (f 1 / |f a - a * f 1|)
  rw [div_lt_iff₀ hd] at hn
  have h1 := key n
  rw [abs_mul, Nat.abs_cast] at h1
  linarith

variable {V : Type*} [AddCommGroup V] [Module ℝ V] {F : Set V} {τ : V → ℝ}

/-! ### Hyperbolic norms on a cone -/

/-- `F` is a cone in `V` and `τ` is a finite hyperbolic norm on it: nonnegative, superadditive (the
reverse triangle inequality) and positively homogeneous. -/
structure IsHyperbolicNorm (F : Set V) (τ : V → ℝ) : Prop where
  zero_mem : (0 : V) ∈ F
  add_mem : ∀ {v w : V}, v ∈ F → w ∈ F → v + w ∈ F
  smul_mem : ∀ {c : ℝ} {v : V}, 0 ≤ c → v ∈ F → c • v ∈ F
  nonneg : ∀ {v : V}, v ∈ F → 0 ≤ τ v
  add_le : ∀ {v w : V}, v ∈ F → w ∈ F → τ v + τ w ≤ τ (v + w)
  map_smul : ∀ {c : ℝ} {v : V}, 0 ≤ c → v ∈ F → τ (c • v) = c * τ v

/-- Positive polarizability: `τ (v + 2w)² + τ v² = 2 τ (v + w)² + 2 τ w²` on the cone. -/
def PosPolarizable (F : Set V) (τ : V → ℝ) : Prop :=
  ∀ ⦃v w : V⦄, v ∈ F → w ∈ F →
    τ (v + (w + w)) ^ 2 + τ v ^ 2 = 2 * τ (v + w) ^ 2 + 2 * τ w ^ 2

/-- Strict hyperbolicity: equality in the reverse triangle inequality only for dependent vectors. -/
def StrictlyHyperbolic (F : Set V) (τ : V → ℝ) : Prop :=
  ∀ ⦃u v : V⦄, u ∈ F → v ∈ F → τ (u + v) = τ u + τ v →
    ∃ c : ℝ, 0 ≤ c ∧ (u = c • v ∨ v = c • u)

/-- Every vector is a difference of two members of `F`. -/
def Generating (F : Set V) : Prop := ∀ x : V, ∃ a ∈ F, ∃ b ∈ F, x = a - b

/-- The pairing read off the hyperbolic norm: `(τ (v + w)² − τ v² − τ w²) / 2`. -/
noncomputable def hypPairing (τ : V → ℝ) (v w : V) : ℝ := (τ (v + w) ^ 2 - τ v ^ 2 - τ w ^ 2) / 2

omit [Module ℝ V] in
theorem hypPairing_comm (τ : V → ℝ) (v w : V) : hypPairing τ v w = hypPairing τ w v := by
  unfold hypPairing
  rw [add_comm v w]
  ring

theorem IsHyperbolicNorm.map_zero (h : IsHyperbolicNorm F τ) : τ 0 = 0 := by
  have h1 := h.map_smul (c := 0) le_rfl h.zero_mem
  rwa [zero_smul, zero_mul] at h1

theorem IsHyperbolicNorm.map_add_self (h : IsHyperbolicNorm F τ) {v : V} (hv : v ∈ F) :
    τ (v + v) = 2 * τ v := by
  rw [← two_smul ℝ v]
  exact h.map_smul zero_le_two hv

/-- **The pairing is additive on the cone.** Only the parallelogram-type identity is used. -/
theorem hypPairing_add_left (h : IsHyperbolicNorm F τ) (hp : PosPolarizable F τ) {v u w : V}
    (hv : v ∈ F) (hu : u ∈ F) (hw : w ∈ F) :
    hypPairing τ (v + u) w = hypPairing τ v w + hypPairing τ u w := by
  have e1 := hp hv (h.add_mem hu hw)
  have e2 := hp (h.add_mem hv (h.add_mem hu hu)) hw
  have e3 := hp hv hu
  have e4 := hp (h.add_mem hv hw) hu
  rw [show v + (u + w + (u + w)) = v + (u + u) + (w + w) by abel] at e1
  rw [show v + (u + u) + w = v + w + (u + u) by abel] at e2
  rw [show v + w + u = v + (u + w) by abel] at e4
  unfold hypPairing
  rw [add_assoc v u w]
  linarith

theorem hypPairing_add_right (h : IsHyperbolicNorm F τ) (hp : PosPolarizable F τ) {v u w : V}
    (hv : v ∈ F) (hu : u ∈ F) (hw : w ∈ F) :
    hypPairing τ w (v + u) = hypPairing τ w v + hypPairing τ w u := by
  rw [hypPairing_comm τ w, hypPairing_comm τ w, hypPairing_comm τ w]
  exact hypPairing_add_left h hp hv hu hw

/-- **The reverse Cauchy–Schwarz inequality** on the cone. -/
theorem mul_le_hypPairing (h : IsHyperbolicNorm F τ) {v w : V} (hv : v ∈ F) (hw : w ∈ F) :
    τ v * τ w ≤ hypPairing τ v w := by
  have h1 := h.add_le hv hw
  have h2 := h.nonneg hv
  have h3 := h.nonneg hw
  have h4 : (τ v + τ w) ^ 2 ≤ τ (v + w) ^ 2 := pow_le_pow_left₀ (add_nonneg h2 h3) h1 2
  unfold hypPairing
  nlinarith

theorem hypPairing_nonneg (h : IsHyperbolicNorm F τ) {v w : V} (hv : v ∈ F) (hw : w ∈ F) :
    0 ≤ hypPairing τ v w :=
  (mul_nonneg (h.nonneg hv) (h.nonneg hw)).trans (mul_le_hypPairing h hv hw)

/-- Equality in the reverse Cauchy–Schwarz inequality is equality in the reverse triangle
inequality. -/
theorem add_eq_of_hypPairing_eq (h : IsHyperbolicNorm F τ) {v w : V} (hv : v ∈ F) (hw : w ∈ F)
    (hpair : hypPairing τ v w = τ v * τ w) : τ (v + w) = τ v + τ w := by
  unfold hypPairing at hpair
  have hsq : τ (v + w) ^ 2 = (τ v + τ w) ^ 2 := by
    rw [add_sq]
    linarith
  exact (pow_left_inj₀ (h.nonneg (h.add_mem hv hw))
    (add_nonneg (h.nonneg hv) (h.nonneg hw)) two_ne_zero).1 hsq

/-- **The pairing scales linearly on the cone.** -/
theorem hypPairing_smul_left (h : IsHyperbolicNorm F τ) (hp : PosPolarizable F τ) {v w : V}
    (hv : v ∈ F) (hw : w ∈ F) {c : ℝ} (hc : 0 ≤ c) :
    hypPairing τ (c • v) w = c * hypPairing τ v w := by
  have h1 := eq_mul_of_additive_nonneg (f := fun c => hypPairing τ (c • v) w)
    (fun a b ha hb => by
      show hypPairing τ ((a + b) • v) w = hypPairing τ (a • v) w + hypPairing τ (b • v) w
      rw [add_smul]
      exact hypPairing_add_left h hp (h.smul_mem ha hv) (h.smul_mem hb hv) hw)
    (fun a ha => hypPairing_nonneg h (h.smul_mem ha hv) hw) hc
  have h2 : hypPairing τ (c • v) w = c * hypPairing τ ((1 : ℝ) • v) w := h1
  rwa [one_smul] at h2

theorem hypPairing_smul_right (h : IsHyperbolicNorm F τ) (hp : PosPolarizable F τ) {v w : V}
    (hv : v ∈ F) (hw : w ∈ F) {c : ℝ} (hc : 0 ≤ c) :
    hypPairing τ w (c • v) = c * hypPairing τ w v := by
  rw [hypPairing_comm τ w, hypPairing_comm τ w]
  exact hypPairing_smul_left h hp hv hw hc

/-! ### Extension from a generating cone -/

/-- Linear maps that agree on a generating set are equal. -/
theorem linearMap_ext_of_generating {W : Type*} [AddCommGroup W] [Module ℝ W]
    (hgen : Generating F) {g g' : V →ₗ[ℝ] W} (hg : ∀ a ∈ F, g a = g' a) : g = g' := by
  ext x
  obtain ⟨a, ha, b, hb, rfl⟩ := hgen x
  rw [map_sub, map_sub, hg a ha, hg b hb]

/-- A map that is additive and scales linearly on a generating cone extends to a linear map. -/
theorem exists_linearMap_of_cone {W : Type*} [AddCommGroup W] [Module ℝ W]
    (h0 : (0 : V) ∈ F) (hF_add : ∀ {a b : V}, a ∈ F → b ∈ F → a + b ∈ F)
    (hF_smul : ∀ {c : ℝ} {a : V}, 0 ≤ c → a ∈ F → c • a ∈ F) (hgen : Generating F)
    (f : V → W) (hf_add : ∀ a ∈ F, ∀ b ∈ F, f (a + b) = f a + f b)
    (hf_smul : ∀ c : ℝ, 0 ≤ c → ∀ a ∈ F, f (c • a) = c • f a) :
    ∃ g : V →ₗ[ℝ] W, ∀ a ∈ F, g a = f a := by
  choose p hp q hq hx using hgen
  have hf0 : f 0 = 0 := by
    have h1 := hf_smul 0 le_rfl 0 h0
    rwa [zero_smul, zero_smul] at h1
  have key : ∀ a ∈ F, ∀ b ∈ F, ∀ x, x = a - b → f (p x) - f (q x) = f a - f b := by
    intro a ha b hb x hxab
    have e : p x - q x = a - b := (hx x).symm.trans hxab
    rw [sub_eq_sub_iff_add_eq_add] at e
    have e' := congrArg f e
    rw [hf_add _ (hp x) _ hb, hf_add _ ha _ (hq x)] at e'
    rw [sub_eq_sub_iff_add_eq_add]
    exact e'
  refine ⟨IsLinearMap.mk' (fun x => f (p x) - f (q x)) ⟨?_, ?_⟩, ?_⟩
  · intro x y
    show f (p (x + y)) - f (q (x + y)) = f (p x) - f (q x) + (f (p y) - f (q y))
    rw [key (p x + p y) (hF_add (hp x) (hp y)) (q x + q y) (hF_add (hq x) (hq y)) (x + y)
      (by conv_lhs => rw [hx x, hx y]
          abel),
      hf_add _ (hp x) _ (hp y), hf_add _ (hq x) _ (hq y)]
    abel
  · intro c x
    show f (p (c • x)) - f (q (c • x)) = c • (f (p x) - f (q x))
    by_cases hc : 0 ≤ c
    · rw [key (c • p x) (hF_smul hc (hp x)) (c • q x) (hF_smul hc (hq x)) (c • x)
        (by conv_lhs => rw [hx x]
            rw [smul_sub]),
        hf_smul c hc _ (hp x), hf_smul c hc _ (hq x), smul_sub]
    · have hc' : 0 ≤ -c := by linarith
      rw [key ((-c) • q x) (hF_smul hc' (hq x)) ((-c) • p x) (hF_smul hc' (hp x)) (c • x)
        (by conv_lhs => rw [hx x]
            module),
        hf_smul (-c) hc' _ (hq x), hf_smul (-c) hc' _ (hp x)]
      module
  · intro a ha
    rw [IsLinearMap.mk'_apply]
    have h1 := key a ha 0 h0 a (sub_zero a).symm
    rwa [hf0, sub_zero] at h1

/-! ### The induced bilinear form -/

/-- **A positively polarizable hyperbolic norm on a generating cone comes from a bilinear form**:
there is a bilinear form on the whole space equal to `hypPairing τ` on the cone. -/
theorem exists_inducedForm (h : IsHyperbolicNorm F τ) (hp : PosPolarizable F τ)
    (hgen : Generating F) :
    ∃ B : V →ₗ[ℝ] V →ₗ[ℝ] ℝ, ∀ v ∈ F, ∀ w ∈ F, B v w = hypPairing τ v w := by
  have hR : ∀ v ∈ F, ∃ L : V →ₗ[ℝ] ℝ, ∀ w ∈ F, L w = hypPairing τ v w := fun v hv =>
    exists_linearMap_of_cone h.zero_mem h.add_mem h.smul_mem hgen (fun w => hypPairing τ v w)
      (fun a ha b hb => hypPairing_add_right h hp ha hb hv)
      (fun c hc a ha => by
        show hypPairing τ v (c • a) = c • hypPairing τ v a
        rw [smul_eq_mul]
        exact hypPairing_smul_right h hp ha hv hc)
  choose! L hL using hR
  obtain ⟨B, hB⟩ := exists_linearMap_of_cone h.zero_mem h.add_mem h.smul_mem hgen L
    (fun a ha b hb => linearMap_ext_of_generating hgen (fun w hw => by
      rw [LinearMap.add_apply, hL _ (h.add_mem ha hb) w hw, hL a ha w hw, hL b hb w hw]
      exact hypPairing_add_left h hp ha hb hw))
    (fun c hc a ha => linearMap_ext_of_generating hgen (fun w hw => by
      rw [LinearMap.smul_apply, hL _ (h.smul_mem hc ha) w hw, hL a ha w hw, smul_eq_mul]
      exact hypPairing_smul_left h hp ha hw hc))
  exact ⟨B, fun v hv w hw => by rw [hB v hv, hL v hv w hw]⟩

section Form

variable {B : V →ₗ[ℝ] V →ₗ[ℝ] ℝ}

/-- The induced form is symmetric. -/
theorem inducedForm_symm (hgen : Generating F)
    (hB : ∀ v ∈ F, ∀ w ∈ F, B v w = hypPairing τ v w) (x y : V) : B x y = B y x := by
  have e : B = B.flip := linearMap_ext_of_generating hgen (fun a ha =>
    linearMap_ext_of_generating hgen (fun b hb => by
      rw [LinearMap.flip_apply, hB a ha b hb, hB b hb a ha, hypPairing_comm]))
  have e' := LinearMap.congr_fun₂ e x y
  rwa [LinearMap.flip_apply] at e'

/-- On the cone the induced form of a vector with itself is the square of the hyperbolic norm. -/
theorem inducedForm_self (h : IsHyperbolicNorm F τ)
    (hB : ∀ v ∈ F, ∀ w ∈ F, B v w = hypPairing τ v w) {v : V} (hv : v ∈ F) :
    B v v = τ v ^ 2 := by
  rw [hB v hv v hv]
  unfold hypPairing
  rw [h.map_add_self hv]
  ring

/-- The induced form is the only bilinear form equal to the pairing on the cone. -/
theorem inducedForm_unique (hgen : Generating F) {B' : V →ₗ[ℝ] V →ₗ[ℝ] ℝ}
    (hB : ∀ v ∈ F, ∀ w ∈ F, B v w = hypPairing τ v w)
    (hB' : ∀ v ∈ F, ∀ w ∈ F, B' v w = hypPairing τ v w) : B = B' :=
  linearMap_ext_of_generating hgen (fun a ha =>
    linearMap_ext_of_generating hgen (fun b hb => by rw [hB a ha b hb, hB' a ha b hb]))

/-- Two members of the cone with positive hyperbolic norm and the same pairing with everything are
equal, when the norm is strictly hyperbolic. -/
theorem eq_of_inducedForm_eq (h : IsHyperbolicNorm F τ) (hgen : Generating F)
    (hB : ∀ v ∈ F, ∀ w ∈ F, B v w = hypPairing τ v w) (hs : StrictlyHyperbolic F τ)
    {x y : V} (hx : x ∈ F) (hy : y ∈ F) (hxpos : 0 < τ x) (hypos : 0 < τ y)
    (hxy : ∀ u, B x u = B y u) : x = y := by
  have h1 : τ x ^ 2 = B y x := by
    rw [← inducedForm_self h hB hx]
    exact hxy x
  have h2 : τ y ^ 2 = B x y := by
    rw [← inducedForm_self h hB hy]
    exact (hxy y).symm
  have h3 : B x y = B y x := inducedForm_symm hgen hB x y
  have heq : τ x = τ y :=
    (pow_left_inj₀ hxpos.le hypos.le two_ne_zero).1 (by rw [h1, h2, h3])
  have hpair : hypPairing τ x y = τ x * τ y := by
    rw [← hB x hx y hy, ← h2, heq]
    ring
  obtain ⟨c, hc, hcase | hcase⟩ := hs hx hy (add_eq_of_hypPairing_eq h hx hy hpair)
  · have h4 := h.map_smul hc hy
    rw [← hcase, heq] at h4
    have h5 : (1 - c) * τ y = 0 := by linarith
    rcases mul_eq_zero.1 h5 with h6 | h6
    · have hc1 : c = 1 := by linarith
      rw [hcase, hc1, one_smul]
    · exact absurd h6 hypos.ne'
  · have h4 := h.map_smul hc hx
    rw [← hcase, heq] at h4
    have h5 : (1 - c) * τ y = 0 := by linarith
    rcases mul_eq_zero.1 h5 with h6 | h6
    · have hc1 : c = 1 := by linarith
      rw [hcase, hc1, one_smul]
    · exact absurd h6 hypos.ne'

/-- **The induced form is nondegenerate** when the hyperbolic norm is strictly hyperbolic and
positive somewhere. -/
theorem inducedForm_nondegenerate (h : IsHyperbolicNorm F τ) (hgen : Generating F)
    (hB : ∀ v ∈ F, ∀ w ∈ F, B v w = hypPairing τ v w) (hs : StrictlyHyperbolic F τ)
    {t : V} (ht : t ∈ F) (htpos : 0 < τ t) {v : V} (hv : ∀ u, B v u = 0) : v = 0 := by
  obtain ⟨a, ha, b, hb, rfl⟩ := hgen v
  have hxpos : 0 < τ (a + t) := by linarith [h.add_le ha ht, h.nonneg ha]
  have hypos : 0 < τ (b + t) := by linarith [h.add_le hb ht, h.nonneg hb]
  have hxy : ∀ u, B (a + t) u = B (b + t) u := by
    intro u
    have h1 := hv u
    rw [map_sub, LinearMap.sub_apply] at h1
    rw [map_add, map_add, LinearMap.add_apply, LinearMap.add_apply]
    linarith
  have h2 := eq_of_inducedForm_eq h hgen hB hs (h.add_mem ha ht) (h.add_mem hb ht) hxpos hypos hxy
  rw [add_right_cancel h2, sub_self]

/-- **The induced form is negative on the nonzero vectors orthogonal to `t`**, when `τ` is strictly
hyperbolic, `τ t = 1`, and from `t` one can move a little in every direction inside the cone. -/
theorem inducedForm_neg_of_orthogonal (h : IsHyperbolicNorm F τ) (hgen : Generating F)
    (hB : ∀ v ∈ F, ∀ w ∈ F, B v w = hypPairing τ v w) (hs : StrictlyHyperbolic F τ)
    {t : V} (ht : t ∈ F) (ht1 : τ t = 1) (hcore : ∀ v : V, ∃ ε : ℝ, 0 < ε ∧ t + ε • v ∈ F)
    {w : V} (hw0 : w ≠ 0) (hwt : B w t = 0) : B w w < 0 := by
  by_contra hneg
  rw [not_lt] at hneg
  obtain ⟨ε, hε, hu⟩ := hcore w
  have hBtt : B t t = 1 := by
    rw [inducedForm_self h hB ht, ht1]
    norm_num
  have hBtw : B t w = 0 := by
    rw [inducedForm_symm hgen hB]
    exact hwt
  have hBuu : B (t + ε • w) (t + ε • w) = 1 + ε ^ 2 * B w w := by
    simp only [map_add, map_smul, LinearMap.add_apply, LinearMap.smul_apply, smul_eq_mul, hBtt,
      hBtw, hwt]
    ring
  have hBut : B (t + ε • w) t = 1 := by
    simp only [map_add, map_smul, LinearMap.add_apply, LinearMap.smul_apply, smul_eq_mul, hBtt,
      hwt]
    ring
  have hτu : τ (t + ε • w) ^ 2 = 1 + ε ^ 2 * B w w := by
    rw [← inducedForm_self h hB hu, hBuu]
  have hcs : τ (t + ε • w) * τ t ≤ B (t + ε • w) t := by
    rw [hB _ hu t ht]
    exact mul_le_hypPairing h hu ht
  rw [ht1, mul_one, hBut] at hcs
  have hu0 := h.nonneg hu
  have hu1 : τ (t + ε • w) = 1 := by
    refine le_antisymm hcs ?_
    nlinarith [mul_nonneg (sq_nonneg ε) hneg]
  have hpair : hypPairing τ (t + ε • w) t = τ (t + ε • w) * τ t := by
    rw [← hB _ hu t ht, hBut, hu1, ht1, mul_one]
  have hzero : ε • w ≠ 0 := smul_ne_zero hε.ne' hw0
  obtain ⟨c, hc, hcase | hcase⟩ := hs hu ht (add_eq_of_hypPairing_eq h hu ht hpair)
  · have e : B (t + ε • w) t = B (c • t) t := by rw [← hcase]
    rw [hBut, map_smul, LinearMap.smul_apply, hBtt, smul_eq_mul, mul_one] at e
    rw [← e, one_smul] at hcase
    exact hzero (add_left_cancel (a := t) (by rw [add_zero]; exact hcase))
  · have e : B t t = B (c • (t + ε • w)) t := by rw [← hcase]
    rw [hBtt, map_smul, LinearMap.smul_apply, hBut, smul_eq_mul, mul_one] at e
    rw [← e, one_smul] at hcase
    exact hzero (add_left_cancel (a := t) (by rw [add_zero]; exact hcase.symm))

end Form

/-- **From a time separation on a cone to a Lorentzian form.** A finite hyperbolic norm on a
generating cone that is positively polarizable and strictly hyperbolic, with a unit vector `t` that
has room around it in every direction, is the square root of a symmetric bilinear form that is `1`
on `t` and negative on every nonzero vector orthogonal to `t`. That form is nondegenerate. -/
theorem hyperbolicNorm_lorentzian (h : IsHyperbolicNorm F τ) (hp : PosPolarizable F τ)
    (hgen : Generating F) (hs : StrictlyHyperbolic F τ) {t : V} (ht : t ∈ F) (ht1 : τ t = 1)
    (hcore : ∀ v : V, ∃ ε : ℝ, 0 < ε ∧ t + ε • v ∈ F) :
    ∃ B : V →ₗ[ℝ] V →ₗ[ℝ] ℝ,
      (∀ v ∈ F, B v v = τ v ^ 2) ∧ (∀ x y, B x y = B y x) ∧ B t t = 1 ∧
      (∀ w, w ≠ 0 → B w t = 0 → B w w < 0) ∧ (∀ v, (∀ u, B v u = 0) → v = 0) := by
  obtain ⟨B, hB⟩ := exists_inducedForm h hp hgen
  refine ⟨B, fun v hv => inducedForm_self h hB hv, inducedForm_symm hgen hB, ?_,
    fun w hw0 hwt => inducedForm_neg_of_orthogonal h hgen hB hs ht ht1 hcore hw0 hwt,
    fun v hv => inducedForm_nondegenerate h hgen hB hs ht (by rw [ht1]; exact one_pos) hv⟩
  rw [inducedForm_self h hB ht, ht1]
  norm_num

end CSD.RecordLayer
