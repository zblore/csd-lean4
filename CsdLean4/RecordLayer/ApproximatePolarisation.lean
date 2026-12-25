/-
Copyright (c) 2026 Zayn Blore. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zayn Blore
-/
module

public import CsdLean4.RecordLayer.ApproximateSeparation

/-!
# A bilinear form near an approximately polarizable separation

**Category:** 7-SigmaLayer (the record layer; the geometry half of records→spacetime).
BACKLOG #446 (remainder (i), a form near an approximately additive pairing) and #447 (RS9,
tasks 5 and 6); `specs/unified-record-spacetime-plan.md`, UD-418.

`ApproximateSeparation` shows that a small defect of the parallelogram-type identity makes the
pairing additive within `5ε/4`, and stops there. This file constructs the form.

## What is proved

* `huSeq f u n = f (2ⁿ u) / 2ⁿ`, `huLim`; `abs_huSeq_succ_sub_le`, `abs_huSeq_sub_le`,
  `tendsto_huSeq`;
* ★★★ `huLim_near_and_additive` — **a function on a set closed under sums with
  `|f (u + v) − f u − f v| ≤ ε` is within `ε` of a function additive on that set** (the
  doubling limit; the stability of the additive equation, on a cone);
* ★★★ `exists_form_near_of_approx_additive` — **a nonnegative pairing on a generating cone,
  additive within `ε` in each argument, is within `ε` of a bilinear form**;
* ★★★ `exists_form_near_of_polDefect` — **a nonnegative superadditive `τ` on a generating cone
  whose defect is at most `ε` in size everywhere on the cone has a bilinear form `B` with
  `|B v w − hypPairing τ v w| ≤ 5ε/4` and `|B v v − τ v²| ≤ 7ε/4`**. No scaling of `τ` is
  assumed;
* ★★ `polDefect_eq_zero_of_bounded` — **if `τ` scales linearly, a uniform bound on the defect
  forces the defect to be zero**;
* `abs_smul_sub_le_of_near` — a reading within `δ` of a separation that scales, scales within
  `(1 + c) δ`.

## What this says and does not say

* The bound `ε` is uniform over the cone and absolute. By `polDefect_eq_zero_of_bounded` this
  is the regime of a fixed resolution `δ` for all displacements, not of an error that grows with
  the displacement: for a separation that scales exactly, a uniform bound is exactness.
* The readings of the torus family have errors that grow with the scale (`10 Q` against
  `2048 Q k`); for them the uniform hypothesis is not established, and the form is obtained on
  the plane of one triangle directly (`record_gram_lorentzian`).
* The form found is not shown to be Lorentzian here; with `ε = 0` it is the form of the cone
  theorem.

References: `specs/BACKLOG.md` #446, #447, #298; arXiv:2508.17052;
`RecordLayer/ApproximateSeparation.lean` (`polDefect`, `abs_hypPairing_add_left_le`),
`RecordLayer/HyperbolicNorm.lean` (`exists_inducedForm`, `exists_linearMap_of_cone`),
`RecordLayer/RecordLorentzianForm.lean` (`record_gram_lorentzian`); `specs/future-work.md`.
-/

@[expose] public section

open Filter Topology

noncomputable section

namespace CSD.RecordLayer

/-! ### An approximately additive function on a cone is near an additive one -/

section HyersUlam

variable {V : Type*} [AddCommGroup V] {F : Set V} {f : V → ℝ} {ε : ℝ}

/-- The doubles of a member of a set closed under sums are in it. -/
theorem two_pow_nsmul_mem (hadd : ∀ {v w : V}, v ∈ F → w ∈ F → v + w ∈ F) {u : V} (hu : u ∈ F) :
    ∀ n : ℕ, (2 ^ n) • u ∈ F
  | 0 => by simpa using hu
  | n + 1 => by
    rw [pow_succ, mul_two, add_nsmul]
    exact hadd (two_pow_nsmul_mem hadd hu n) (two_pow_nsmul_mem hadd hu n)

/-- **The doubling sequence** of `f` at `u`: `f (2ⁿ u) / 2ⁿ`. -/
def huSeq (f : V → ℝ) (u : V) (n : ℕ) : ℝ := f ((2 ^ n) • u) / 2 ^ n

/-- Its limit, when it has one. -/
def huLim (f : V → ℝ) (u : V) : ℝ := limUnder atTop (huSeq f u)

theorem huSeq_zero (f : V → ℝ) (u : V) : huSeq f u 0 = f u := by
  simp [huSeq]

/-- One step of the doubling sequence moves it by at most `ε / 2ⁿ⁺¹`. -/
theorem abs_huSeq_succ_sub_le (hadd : ∀ {v w : V}, v ∈ F → w ∈ F → v + w ∈ F)
    (hε : ∀ u ∈ F, ∀ v ∈ F, |f (u + v) - f u - f v| ≤ ε) {u : V} (hu : u ∈ F) (n : ℕ) :
    |huSeq f u (n + 1) - huSeq f u n| ≤ ε / 2 ^ (n + 1) := by
  have hx := two_pow_nsmul_mem hadd hu n
  have h1 := hε _ hx _ hx
  have e : (2 ^ (n + 1)) • u = (2 ^ n) • u + (2 ^ n) • u := by
    rw [pow_succ, mul_two, add_nsmul]
  have hp : (0 : ℝ) < 2 ^ (n + 1) := by positivity
  have e2 : huSeq f u (n + 1) - huSeq f u n
      = (f ((2 ^ n) • u + (2 ^ n) • u) - f ((2 ^ n) • u) - f ((2 ^ n) • u)) / 2 ^ (n + 1) := by
    unfold huSeq
    rw [e, pow_succ]
    field_simp
    ring
  rw [e2, abs_div, abs_of_pos hp]
  exact div_le_div_of_nonneg_right h1 hp.le

/-- The doubling sequence stays within `ε` of `f`. -/
theorem abs_huSeq_sub_le (hadd : ∀ {v w : V}, v ∈ F → w ∈ F → v + w ∈ F) (hε0 : 0 ≤ ε)
    (hε : ∀ u ∈ F, ∀ v ∈ F, |f (u + v) - f u - f v| ≤ ε) {u : V} (hu : u ∈ F) :
    ∀ n : ℕ, |huSeq f u n - f u| ≤ ε * (1 - (1 / 2) ^ n)
  | 0 => by
    rw [huSeq_zero, sub_self, abs_zero, pow_zero, sub_self, mul_zero]
  | n + 1 => by
    have h1 := abs_huSeq_succ_sub_le hadd hε hu n
    have h2 := abs_huSeq_sub_le hadd hε0 hε hu n
    have e : huSeq f u (n + 1) - f u
        = (huSeq f u (n + 1) - huSeq f u n) + (huSeq f u n - f u) := by ring
    rw [e]
    refine (abs_add_le _ _).trans ?_
    have e2 : ε / 2 ^ (n + 1) + ε * (1 - (1 / 2) ^ n) = ε * (1 - (1 / 2) ^ (n + 1)) := by
      rw [pow_succ, pow_succ, one_div_pow]
      field_simp
      ring
    linarith only [h1, h2, e2]

/-- The doubling sequence converges. -/
theorem tendsto_huSeq (hadd : ∀ {v w : V}, v ∈ F → w ∈ F → v + w ∈ F)
    (hε : ∀ u ∈ F, ∀ v ∈ F, |f (u + v) - f u - f v| ≤ ε) {u : V} (hu : u ∈ F) :
    Tendsto (huSeq f u) atTop (𝓝 (huLim f u)) := by
  have hc : CauchySeq (huSeq f u) :=
    cauchySeq_of_le_geometric (1 / 2) (ε / 2) (by norm_num) fun n => by
      rw [Real.dist_eq, abs_sub_comm]
      refine (abs_huSeq_succ_sub_le hadd hε hu n).trans (le_of_eq ?_)
      rw [pow_succ, one_div_pow]
      field_simp
  exact tendsto_nhds_limUnder (cauchySeq_tendsto_of_complete hc)

/-- ★★★ **An approximately additive function on a set closed under sums is within `ε` of an
additive one** (the stability of the additive equation, on a cone). If
`|f (u + v) − f u − f v| ≤ ε` for all `u`, `v` of `F`, the limit `A u = lim f (2ⁿ u) / 2ⁿ`
exists on `F`, is additive on `F`, and `|A u − f u| ≤ ε`. -/
theorem huLim_near_and_additive (hadd : ∀ {v w : V}, v ∈ F → w ∈ F → v + w ∈ F) (hε0 : 0 ≤ ε)
    (hε : ∀ u ∈ F, ∀ v ∈ F, |f (u + v) - f u - f v| ≤ ε) :
    (∀ u ∈ F, |huLim f u - f u| ≤ ε)
      ∧ ∀ u ∈ F, ∀ v ∈ F, huLim f (u + v) = huLim f u + huLim f v := by
  refine ⟨fun u hu => ?_, fun u hu v hv => ?_⟩
  · have ht := tendsto_huSeq hadd hε hu
    have h2 : Tendsto (fun n => |huSeq f u n - f u|) atTop (𝓝 |huLim f u - f u|) :=
      (ht.sub_const (f u)).abs
    refine le_of_tendsto' h2 fun n => (abs_huSeq_sub_le hadd hε0 hε hu n).trans ?_
    have : (0 : ℝ) ≤ (1 / 2) ^ n := by positivity
    nlinarith only [hε0, this]
  · have h3 : Tendsto (fun n => huSeq f (u + v) n - huSeq f u n - huSeq f v n) atTop
        (𝓝 (huLim f (u + v) - huLim f u - huLim f v)) :=
      ((tendsto_huSeq hadd hε (hadd hu hv)).sub (tendsto_huSeq hadd hε hu)).sub
        (tendsto_huSeq hadd hε hv)
    have h0 : Tendsto (fun n => huSeq f (u + v) n - huSeq f u n - huSeq f v n) atTop (𝓝 0) := by
      refine squeeze_zero_norm (a := fun n : ℕ => ε * (1 / 2) ^ n) (fun n => ?_) ?_
      · rw [Real.norm_eq_abs]
        have hp : (0 : ℝ) < 2 ^ n := by positivity
        have e : huSeq f (u + v) n - huSeq f u n - huSeq f v n
            = (f ((2 ^ n) • u + (2 ^ n) • v) - f ((2 ^ n) • u) - f ((2 ^ n) • v)) / 2 ^ n := by
          unfold huSeq
          rw [nsmul_add]
          ring
        rw [e, abs_div, abs_of_pos hp, one_div_pow, ← div_eq_mul_one_div]
        exact div_le_div_of_nonneg_right
          (hε _ (two_pow_nsmul_mem hadd hu n) _ (two_pow_nsmul_mem hadd hv n)) hp.le
      · have := (tendsto_pow_atTop_nhds_zero_of_lt_one (r := (1 / 2 : ℝ)) (by norm_num)
          (by norm_num)).const_mul ε
        rwa [mul_zero] at this
    have := tendsto_nhds_unique h3 h0
    linarith only [this]

end HyersUlam

/-! ### An approximately biadditive pairing on a cone is near a bilinear form -/

section Pairing

variable {V : Type*} [AddCommGroup V] [Module ℝ V] {F : Set V} {p : V → V → ℝ} {ε : ℝ}

/-- ★★★ **A nonnegative pairing that is additive within `ε` in each argument, on a generating
cone, is within `ε` of a bilinear form.** The form is the doubling limit in the first argument;
it is additive in both arguments, nonnegative on the cone, hence linear in nonnegative scalars,
and it extends to the whole space. -/
theorem exists_form_near_of_approx_additive (hF0 : (0 : V) ∈ F)
    (hadd : ∀ {v w : V}, v ∈ F → w ∈ F → v + w ∈ F)
    (hsm : ∀ {c : ℝ} {v : V}, 0 ≤ c → v ∈ F → c • v ∈ F) (hgen : Generating F) (hε0 : 0 ≤ ε)
    (hnn : ∀ u ∈ F, ∀ w ∈ F, 0 ≤ p u w)
    (h1 : ∀ u ∈ F, ∀ u' ∈ F, ∀ w ∈ F, |p (u + u') w - p u w - p u' w| ≤ ε)
    (h2 : ∀ u ∈ F, ∀ w ∈ F, ∀ w' ∈ F, |p u (w + w') - p u w - p u w'| ≤ ε) :
    ∃ B : V →ₗ[ℝ] V →ₗ[ℝ] ℝ, ∀ u ∈ F, ∀ w ∈ F, |B u w - p u w| ≤ ε := by
  -- the doubling limit in the first argument
  obtain ⟨A, hAd⟩ : ∃ A : V → V → ℝ, ∀ u w, A u w = huLim (fun x => p x w) u := ⟨_, fun _ _ => rfl⟩
  have hw : ∀ w ∈ F, ∀ u ∈ F, ∀ v ∈ F,
      |(fun x => p x w) (u + v) - (fun x => p x w) u - (fun x => p x w) v| ≤ ε :=
    fun w hw u hu v hv => h1 u hu v hv w hw
  have hnear : ∀ u ∈ F, ∀ w ∈ F, |A u w - p u w| ≤ ε := fun u hu w hw' => by
    rw [hAd]
    exact (huLim_near_and_additive hadd hε0 (hw w hw')).1 u hu
  have hA1 : ∀ u ∈ F, ∀ u' ∈ F, ∀ w ∈ F, A (u + u') w = A u w + A u' w := fun u hu u' hu' w hw'
      => by
    rw [hAd, hAd, hAd]
    exact (huLim_near_and_additive hadd hε0 (hw w hw')).2 u hu u' hu'
  have hlim : ∀ u ∈ F, ∀ w ∈ F, Tendsto (huSeq (fun x => p x w) u) atTop (𝓝 (A u w)) :=
    fun u hu w hw' => by
      rw [hAd]
      exact tendsto_huSeq hadd (hw w hw') hu
  have hA0 : ∀ u ∈ F, ∀ w ∈ F, 0 ≤ A u w := fun u hu w hw' =>
    ge_of_tendsto' (hlim u hu w hw') fun n => by
      unfold huSeq
      exact div_nonneg (hnn _ (two_pow_nsmul_mem hadd hu n) w hw') (by positivity)
  have hA2 : ∀ u ∈ F, ∀ w ∈ F, ∀ w' ∈ F, A u (w + w') = A u w + A u w' :=
    fun u hu w hw' w'' hw'' => by
      have h3 := ((hlim u hu _ (hadd hw' hw'')).sub (hlim u hu w hw')).sub (hlim u hu w'' hw'')
      have h0 : Tendsto (fun n => huSeq (fun x => p x (w + w'')) u n
          - huSeq (fun x => p x w) u n - huSeq (fun x => p x w'') u n) atTop (𝓝 0) := by
        refine squeeze_zero_norm (a := fun n : ℕ => ε * (1 / 2) ^ n) (fun n => ?_) ?_
        · rw [Real.norm_eq_abs]
          have hp : (0 : ℝ) < 2 ^ n := by positivity
          have e : huSeq (fun x => p x (w + w'')) u n - huSeq (fun x => p x w) u n
                - huSeq (fun x => p x w'') u n
              = (p ((2 ^ n) • u) (w + w'') - p ((2 ^ n) • u) w - p ((2 ^ n) • u) w'') / 2 ^ n := by
            unfold huSeq
            ring
          rw [e, abs_div, abs_of_pos hp, one_div_pow, ← div_eq_mul_one_div]
          exact div_le_div_of_nonneg_right
            (h2 _ (two_pow_nsmul_mem hadd hu n) w hw' w'' hw'') hp.le
        · have := (tendsto_pow_atTop_nhds_zero_of_lt_one (r := (1 / 2 : ℝ)) (by norm_num)
            (by norm_num)).const_mul ε
          rwa [mul_zero] at this
      have := tendsto_nhds_unique h3 h0
      linarith only [this]
  -- linearity in nonnegative scalars
  have hs1 : ∀ u ∈ F, ∀ w ∈ F, ∀ c : ℝ, 0 ≤ c → A (c • u) w = c * A u w := fun u hu w hw' c hc => by
    have := eq_mul_of_additive_nonneg (f := fun a => A (a • u) w)
      (fun a b ha hb => by
        show A ((a + b) • u) w = A (a • u) w + A (b • u) w
        rw [add_smul]
        exact hA1 _ (hsm ha hu) _ (hsm hb hu) w hw')
      (fun a ha => hA0 _ (hsm ha hu) w hw') hc
    simpa using this
  have hs2 : ∀ u ∈ F, ∀ w ∈ F, ∀ c : ℝ, 0 ≤ c → A u (c • w) = c * A u w := fun u hu w hw' c hc => by
    have := eq_mul_of_additive_nonneg (f := fun a => A u (a • w))
      (fun a b ha hb => by
        show A u ((a + b) • w) = A u (a • w) + A u (b • w)
        rw [add_smul]
        exact hA2 u hu _ (hsm ha hw') _ (hsm hb hw'))
      (fun a ha => hA0 u hu _ (hsm ha hw')) hc
    simpa using this
  -- the extension
  have hR : ∀ v ∈ F, ∃ L : V →ₗ[ℝ] ℝ, ∀ w ∈ F, L w = A v w := fun v hv =>
    exists_linearMap_of_cone hF0 hadd hsm hgen (fun w => A v w)
      (fun a ha b hb => hA2 v hv a ha b hb)
      (fun c hc a ha => by
        show A v (c • a) = c • A v a
        rw [smul_eq_mul]
        exact hs2 v hv a ha c hc)
  choose! L hL using hR
  obtain ⟨B, hB⟩ := exists_linearMap_of_cone hF0 hadd hsm hgen L
    (fun a ha b hb => linearMap_ext_of_generating hgen (fun w hw' => by
      rw [LinearMap.add_apply, hL _ (hadd ha hb) w hw', hL a ha w hw', hL b hb w hw']
      exact hA1 a ha b hb w hw'))
    (fun c hc a ha => linearMap_ext_of_generating hgen (fun w hw' => by
      rw [LinearMap.smul_apply, hL _ (hsm hc ha) w hw', hL a ha w hw', smul_eq_mul]
      exact hs1 a ha w hw' c hc))
  exact ⟨B, fun u hu w hw' => by
    rw [hB u hu, hL u hu w hw']
    exact hnear u hu w hw'⟩

end Pairing

/-! ### From an approximately polarizable separation to a nearby form -/

section Separation

variable {V : Type*} [AddCommGroup V] [Module ℝ V] {F : Set V} {τ : V → ℝ} {ε : ℝ}

/-- ★★★ **Approximate polarisation gives a nearby bilinear form, with explicit bounds.** Let `F`
be a generating cone and `τ` nonnegative and superadditive on it, with the defect of the
parallelogram-type identity at most `ε` in size at every pair of the cone. No scaling of `τ` is
assumed. Then there is a bilinear form `B` with `|B v w − hypPairing τ v w| ≤ 5ε/4` on the cone
and `|B v v − τ v²| ≤ 7ε/4`. -/
theorem exists_form_near_of_polDefect (hF0 : (0 : V) ∈ F)
    (hadd : ∀ {v w : V}, v ∈ F → w ∈ F → v + w ∈ F)
    (hsm : ∀ {c : ℝ} {v : V}, 0 ≤ c → v ∈ F → c • v ∈ F) (hgen : Generating F) (hε0 : 0 ≤ ε)
    (hτ0 : ∀ v ∈ F, 0 ≤ τ v) (hsup : ∀ v ∈ F, ∀ w ∈ F, τ v + τ w ≤ τ (v + w))
    (hD : ∀ v ∈ F, ∀ w ∈ F, |polDefect τ v w| ≤ ε) :
    ∃ B : V →ₗ[ℝ] V →ₗ[ℝ] ℝ,
      (∀ v ∈ F, ∀ w ∈ F, |B v w - hypPairing τ v w| ≤ 5 * ε / 4)
        ∧ ∀ v ∈ F, |B v v - τ v ^ 2| ≤ 7 * ε / 4 := by
  have hpn : ∀ u ∈ F, ∀ w ∈ F, 0 ≤ hypPairing τ u w := fun u hu w hw => by
    have h1 := hsup u hu w hw
    have h2 := hτ0 u hu
    have h3 := hτ0 w hw
    have h4 : (τ u + τ w) ^ 2 ≤ τ (u + w) ^ 2 := pow_le_pow_left₀ (add_nonneg h2 h3) h1 2
    unfold hypPairing
    nlinarith only [h4, mul_nonneg h2 h3]
  have h1 : ∀ u ∈ F, ∀ u' ∈ F, ∀ w ∈ F,
      |hypPairing τ (u + u') w - hypPairing τ u w - hypPairing τ u' w| ≤ 5 * ε / 4 :=
    fun u hu u' hu' w hw => abs_hypPairing_add_left_le (hD u hu _ (hadd hu' hw))
      (hD _ (hadd hu (hadd hu' hu')) w hw) (hD _ (hadd hu hw) u' hu') (hD u hu u' hu')
  obtain ⟨B, hB⟩ := exists_form_near_of_approx_additive hF0 hadd hsm hgen
    (by linarith only [hε0] : (0 : ℝ) ≤ 5 * ε / 4) hpn h1
    (fun u hu w hw w' hw' => by
      rw [hypPairing_comm τ u (w + w'), hypPairing_comm τ u w, hypPairing_comm τ u w']
      exact h1 w hw w' hw' u hu)
  refine ⟨B, hB, fun v hv => ?_⟩
  have hτz : τ 0 = 0 := by
    have h1 := hsup 0 hF0 0 hF0
    rw [add_zero] at h1
    linarith only [h1, hτ0 0 hF0]
  have hd := hD 0 hF0 v hv
  unfold polDefect at hd
  rw [zero_add, zero_add, hτz] at hd
  have hb := hB v hv v hv
  have e : hypPairing τ v v = (τ (v + v) ^ 2 - 2 * τ v ^ 2) / 2 := by
    unfold hypPairing
    ring
  rw [e] at hb
  have a := abs_le.1 hd
  have b := abs_le.1 hb
  rw [abs_le]
  constructor <;> linarith only [a.1, a.2, b.1, b.2]

/-- ★★ **With exact scaling, a uniform bound on the defect forces exactness.** If `τ` scales
linearly on a cone and the defect of the parallelogram-type identity is at most `ε` in size at
every pair of the cone, the defect is zero. So an error at finite resolution cannot be a uniform
absolute bound on a separation that scales: it must grow with the displacements. -/
theorem polDefect_eq_zero_of_bounded (hsm : ∀ {c : ℝ} {v : V}, 0 ≤ c → v ∈ F → c • v ∈ F)
    (hs : ∀ c : ℝ, 0 ≤ c → ∀ v ∈ F, τ (c • v) = c * τ v)
    (hD : ∀ v ∈ F, ∀ w ∈ F, |polDefect τ v w| ≤ ε) {v w : V} (hv : v ∈ F) (hw : w ∈ F)
    (hadd : ∀ {v w : V}, v ∈ F → w ∈ F → v + w ∈ F) : polDefect τ v w = 0 := by
  have hsc : ∀ c : ℝ, 0 ≤ c → polDefect τ (c • v) (c • w) = c ^ 2 * polDefect τ v w :=
    fun c hc => by
      unfold polDefect
      rw [← smul_add, ← smul_add, ← smul_add, hs c hc _ (hadd hv (hadd hw hw)), hs c hc v hv,
        hs c hc _ (hadd hv hw), hs c hc w hw]
      ring
  by_contra hne
  have hd : 0 < |polDefect τ v w| := abs_pos.2 hne
  obtain ⟨n, hn⟩ := exists_nat_gt (ε / |polDefect τ v w| + 1)
  have hn1 : (1 : ℝ) ≤ n := by
    have : 0 ≤ ε / |polDefect τ v w| :=
      div_nonneg ((abs_nonneg _).trans (hD v hv w hw)) hd.le
    linarith only [hn, this]
  have h1 := hD _ (hsm (c := (n : ℝ)) (by positivity) hv) _ (hsm (c := (n : ℝ)) (by positivity) hw)
  rw [hsc _ (by positivity), abs_mul, abs_of_nonneg (sq_nonneg _)] at h1
  have h2 : ε < (n : ℝ) * |polDefect τ v w| := by
    have := (div_lt_iff₀ hd).1 (by linarith only [hn] : ε / |polDefect τ v w| < n)
    exact this
  have h3 : (n : ℝ) * |polDefect τ v w| ≤ (n : ℝ) ^ 2 * |polDefect τ v w| := by
    have h4 : 0 ≤ (n : ℝ) * ((n : ℝ) - 1) * |polDefect τ v w| :=
      mul_nonneg (mul_nonneg (by positivity) (sub_nonneg.2 hn1)) hd.le
    nlinarith only [h4]
  linarith only [h1, h2, h3]

/-- **At finite resolution a reading scales within `(1 + c) δ`.** If `τ'` is within `δ` of a
separation `τ` that scales linearly on the cone, then `|τ' (c v) − c τ' v| ≤ (1 + c) δ`. -/
theorem abs_smul_sub_le_of_near {τ' : V → ℝ} {δ c : ℝ} {v : V}
    (hsm : ∀ {c : ℝ} {v : V}, 0 ≤ c → v ∈ F → c • v ∈ F)
    (hs : ∀ c : ℝ, 0 ≤ c → ∀ v ∈ F, τ (c • v) = c * τ v)
    (hδ : ∀ v ∈ F, |τ' v - τ v| ≤ δ) (hc : 0 ≤ c) (hv : v ∈ F) :
    |τ' (c • v) - c * τ' v| ≤ (1 + c) * δ := by
  have a := abs_le.1 (hδ _ (hsm hc hv))
  have b := abs_le.1 (hδ v hv)
  rw [hs c hc v hv] at a
  rw [abs_le]
  constructor <;> nlinarith only [a.1, a.2, b.1, b.2, hc]

end Separation

end CSD.RecordLayer

end
