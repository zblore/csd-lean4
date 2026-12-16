/-
Copyright (c) 2026 Zayn Blore. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zayn Blore
-/
module

public import CsdLean4.RecordLayer.SelectThenChain
public import CsdLean4.RecordLayer.SelectingTowerVolume

/-!
# RecordLayer/SelectThenChainVolume: the selected starts on the arena of the selection and chain

**Category:** 7-SigmaLayer (dynamical measurement). The author's programme of 2026-12-13
("Physical origin of quantum measurement"), Task 5, the first link joined to the chain on one
arena. BACKLOG #445.

`SelectThenChain.lean` runs the selection and the chain after it on the arena
`Tower 7 (n + m)`. `SelectingTowerVolume.lean` shows that the fraction of the selected starts
that are not nearly calibrated goes to `0`, by symplectic volume of the smaller arena
`Tower 7 n`. Here that fraction is carried to the larger arena.

`towerRestrict` forgets the last `m` tori. A set of starts of the larger arena that is defined
by the carrier and the first `n + 1` tori only is a preimage under it.

* The product measure of such a set is the product measure of the set it comes from
  (`towerMu_towerRestrict_preimage`). No measurability is needed.
* So a ratio of symplectic volumes of two such sets is the ratio on the smaller arena
  (`towerVolume_towerRestrict_div`).
* For the system with two registers, among the starts of `Tower 7 (n + m)` whose first `n + 1`
  tori are selected, the fraction whose carrier has weight below `1 − δ` on "the register `y`
  holds `1` and the register `n` holds `0`" goes to `0` as `n` grows, for any number `m n` of
  chain runs (`tendsto_towerVolume_append_far`).
* Every other selected start is one to which `selectThenChain_repeat` applies
  (`selectThenChain_repeat_of_not_far`).

## Main results

* `towerRestrict`, `towerRestrict_towerAppend`, `towerAppend_congr`,
  `exists_towerAppend_eq`.
* ★★ `towerMu_towerRestrict_preimage`, `towerVolume_towerRestrict_preimage`,
  ★★ `towerVolume_towerRestrict_div`.
* `tendsto_towerVolume_far_threeQubit` — the limit on the smaller arena, for the weight of
  `Q` itself.
* ★★★ `tendsto_towerVolume_append_far`, `tendsto_towerVolume_append_not_near`.
* ★★★ `selectThenChain_repeat_of_not_far`.

## Exact scope

* The limit is over a family of arenas: the arena changes with `n` and with `m n`.
* The statement is about the fraction among the selected starts. Their volume goes to `0`.
* The repeat bound after the chain still needs every chain run outside its corridor. The
  volume of the starts whose chain runs are all outside their corridors is not computed here,
  so no single fraction for "selected, then a chain with repeat bound `δ` at every link" is
  given.
* The chain's energies are chosen from the earlier records, as in `SelectThenChain.lean`.
* The detector's calibration (UA-24) is assumed. The weight is not derived.
* Diagonal projectors, the system with two registers on `ℂ⁸`.

## References

`RecordLayer/SelectThenChain.lean` (`selectThenChain`, `towerAppend`,
`selectThenChain_repeat`); `RecordLayer/SelectingTowerVolume.lean` (`selectedTower`,
`tendsto_towerVolume_not_near_threeQubit`); `RecordLayer/RecordSelectedRegister.lean`
(`le_expectation_bitProj_sdiff`); `LF4/TowerVolume.lean` (`towerMu`, `towerVolume_apply`,
`towerVolume_univ_ne_zero`); `specs/unified-record-spacetime-plan.md` (UA-24);
`specs/BACKLOG.md` #445; `specs/future-work.md`.
-/

@[expose] public section

noncomputable section

open Projectivization MeasureTheory Set Filter CSD.LF4 DifferentialForm
open scoped Manifold ContDiff LinearAlgebra.Projectivization Matrix.Norms.L2Operator Topology
open scoped Matrix ENNReal

namespace CSD.RecordLayer

section General

variable {N n : ℕ}

/-- **Forget the last `m` tori** of the arena with `n + m + 1` tori. -/
def towerRestrict (N n : ℕ) : ∀ m, Tower N (n + m) → Tower N n
  | 0 => id
  | m + 1 => fun z => towerRestrict N n m (z : Tower N (n + m) × KTorus).1

theorem towerRestrict_towerAppend (z : Tower N n) (qs : ℕ → KTorus) :
    ∀ m, towerRestrict N n m (towerAppend z qs m) = z
  | 0 => rfl
  | m + 1 => towerRestrict_towerAppend z qs m

/-- The appended start depends on the first `m` pointers only. -/
theorem towerAppend_congr (z : Tower N n) {qs qs' : ℕ → KTorus} :
    ∀ m, (∀ k < m, qs k = qs' k) → towerAppend z qs m = towerAppend z qs' m
  | 0, _ => rfl
  | m + 1, h => by
    show ((towerAppend z qs m, qs m) : Tower N (n + m) × KTorus)
      = ((towerAppend z qs' m, qs' m) : Tower N (n + m) × KTorus)
    rw [towerAppend_congr z m fun k hk => h k (Nat.lt_succ_of_lt hk), h m (Nat.lt_succ_self m)]

/-- Every start of the larger arena is its first part with some pointers appended. -/
theorem exists_towerAppend_eq : ∀ (m : ℕ) (w : Tower N (n + m)),
    ∃ qs : ℕ → KTorus, towerAppend (towerRestrict N n m w) qs m = w
  | 0, _ => ⟨fun _ => 0, rfl⟩
  | m + 1, w => by
    obtain ⟨s, ψ⟩ : Tower N (n + m) × KTorus := w
    obtain ⟨qs, hqs⟩ := exists_towerAppend_eq m s
    refine ⟨Function.update qs m ψ, ?_⟩
    show ((towerAppend (towerRestrict N n m s) (Function.update qs m ψ) m,
        Function.update qs m ψ m) : Tower N (n + m) × KTorus) = (s, ψ)
    rw [towerAppend_congr (towerRestrict N n m s) (qs' := qs) m
      (fun k hk => Function.update_of_ne (Nat.ne_of_lt hk) ψ qs), hqs, Function.update_self]

/-- ★★ **A set defined by the first part has the product measure of the set it comes from.** -/
theorem towerMu_towerRestrict_preimage (p₀ : CPN (N + 1)) (A : Set (Tower N n)) :
    ∀ m, towerMu N p₀ (n + m) (towerRestrict N n m ⁻¹' A) = towerMu N p₀ n A
  | 0 => rfl
  | m + 1 => by
    have h : (towerRestrict N n (m + 1) ⁻¹' A : Set (Tower N (n + m) × KTorus))
        = (towerRestrict N n m ⁻¹' A) ×ˢ (univ : Set KTorus) := by
      ext ⟨s, ψ⟩
      exact (and_iff_left (mem_univ ψ)).symm
    refine Eq.trans ?_ (towerMu_towerRestrict_preimage p₀ A m)
    show ((towerMu N p₀ (n + m)).prod (volume : Measure KTorus))
      (towerRestrict N n (m + 1) ⁻¹' A : Set (Tower N (n + m) × KTorus)) = _
    rw [h, Measure.prod_prod, measure_univ, mul_one]

/-- The symplectic volume of a set defined by the first part. -/
theorem towerVolume_towerRestrict_preimage (p₀ : CPN (N + 1)) (m : ℕ) (A : Set (Tower N n)) :
    towerVolume N (n + m) (towerRestrict N n m ⁻¹' A)
      = towerVolume N (n + m) Set.univ * towerMu N p₀ n A := by
  rw [towerVolume_apply N p₀, towerMu_towerRestrict_preimage]

/-- ★★ **A ratio of symplectic volumes of two sets defined by the first part is the ratio on
the smaller arena.** -/
theorem towerVolume_towerRestrict_div (m : ℕ) (A B : Set (Tower N n)) :
    towerVolume N (n + m) (towerRestrict N n m ⁻¹' A)
        / towerVolume N (n + m) (towerRestrict N n m ⁻¹' B)
      = towerVolume N n A / towerVolume N n B := by
  obtain ⟨p₀⟩ : Nonempty (CPN (N + 1)) := inferInstance
  rw [towerVolume_towerRestrict_preimage p₀, towerVolume_towerRestrict_preimage p₀,
    towerVolume_apply N p₀ n A, towerVolume_apply N p₀ n B,
    ENNReal.mul_div_mul_left _ _ (towerVolume_univ_ne_zero N (n + m))
      (towerVolume_univ_ne_top N (n + m)),
    ENNReal.mul_div_mul_left _ _ (towerVolume_univ_ne_zero N n) (towerVolume_univ_ne_top N n)]

end General

section ThreeQubit

variable {L ε δ : ℝ}

/-- A carrier with weight below `1 − δ` on "`y` holds `1` and `n` holds `0`" is not within
`δ / 2` of calibrated. -/
theorem far_subset_not_near (δ : ℝ) :
    {x : CPN (7 + 1) | expectation (bitProj (regYYes \ regNYes)) x < 1 - δ}
      ⊆ (nearSet regYYes regNYes (δ / 2))ᶜ := by
  intro x hx hnear
  have hx' : expectation (bitProj (regYYes \ regNYes)) x < 1 - δ := hx
  have h := le_expectation_bitProj_sdiff regYYes regNYes x
  have h1 := hnear.1
  have h2 := hnear.2
  linarith

/-- The selected starts of the arena with `n + 1` tori whose carrier has weight below `1 − δ`
on "`y` holds `1` and `n` holds `0`" are a fraction that goes to `0` as `n` grows. -/
theorem tendsto_towerVolume_far_threeQubit (hL0 : 0 < L) (hL : L < 1 / 4) (hδ0 : 0 < δ)
    (hδ : δ ≤ 1) :
    Tendsto (fun n : ℕ =>
      towerVolume 7 n (selectedTower (bitProj (regYYes \ regNYes)) L n
          {x | expectation (bitProj (regYYes \ regNYes)) x < 1 - δ})
        / towerVolume 7 n (selectedTower (bitProj (regYYes \ regNYes)) L n univ))
      atTop (𝓝 0) := by
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
    (tendsto_towerVolume_not_near_threeQubit hL0 hL (δ := δ / 2) (by linarith) (by linarith))
    (fun n => zero_le) fun n => ?_
  exact ENNReal.div_le_div_right
    (measure_mono (selectedTower_mono n (far_subset_not_near δ))) _

/-- ★★★ **The selected starts of the arena of the selection and the chain.** On
`Tower 7 (n + m n)`, among the starts whose first `n + 1` tori are selected, the fraction, by
symplectic volume, whose carrier has weight below `1 − δ` on "the register `y` holds `1` and
the register `n` holds `0`" goes to `0` as `n` grows, for any numbers `m n` of chain runs. -/
theorem tendsto_towerVolume_append_far (hL0 : 0 < L) (hL : L < 1 / 4) (hδ0 : 0 < δ)
    (hδ : δ ≤ 1) (m : ℕ → ℕ) :
    Tendsto (fun n : ℕ =>
      towerVolume 7 (n + m n) (towerRestrict 7 n (m n) ⁻¹'
          selectedTower (bitProj (regYYes \ regNYes)) L n
            {x | expectation (bitProj (regYYes \ regNYes)) x < 1 - δ})
        / towerVolume 7 (n + m n) (towerRestrict 7 n (m n) ⁻¹'
          selectedTower (bitProj (regYYes \ regNYes)) L n univ))
      atTop (𝓝 0) :=
  (tendsto_towerVolume_far_threeQubit hL0 hL hδ0 hδ).congr fun n =>
    (towerVolume_towerRestrict_div (m n) _ _).symm

/-- The same for the starts whose carrier is not nearly calibrated. -/
theorem tendsto_towerVolume_append_not_near (hL0 : 0 < L) (hL : L < 1 / 4) (hδ0 : 0 < δ)
    (hδ : δ ≤ 1) (m : ℕ → ℕ) :
    Tendsto (fun n : ℕ =>
      towerVolume 7 (n + m n) (towerRestrict 7 n (m n) ⁻¹'
          selectedTower (bitProj (regYYes \ regNYes)) L n (nearSet regYYes regNYes δ)ᶜ)
        / towerVolume 7 (n + m n) (towerRestrict 7 n (m n) ⁻¹'
          selectedTower (bitProj (regYYes \ regNYes)) L n univ))
      atTop (𝓝 0) :=
  (tendsto_towerVolume_not_near_threeQubit hL0 hL hδ0 hδ).congr fun n =>
    (towerVolume_towerRestrict_div (m n) _ _).symm

/-- ★★★ **Every selected start outside the vanishing fraction runs the chain with repeat bound
`δ`.** Take a start `w` of `Tower 7 (n + m)` whose carrier does not have weight below `1 − δ`
on "`y` holds `1` and `n` holds `0`". Then `w` is its first part `z` with some pointers `qs`
appended, and if every one of the `m` chain runs from the carrier that the selecting runs left
is outside its corridor, the repeat of the next measurement contradicts its first outcome on a
fraction at most `δ` of the ready pointers. -/
theorem selectThenChain_repeat_of_not_far (hL0 : 0 < L) (hL : L < 1 / 8) (hε0 : 0 < ε)
    (hε : ε < L) (n m : ℕ) (w : Tower 7 (n + m))
    (hw : w ∉ towerRestrict 7 n m ⁻¹' selectedTower (bitProj (regYYes \ regNYes)) L n
      {x | expectation (bitProj (regYYes \ regNYes)) x < 1 - δ})
    (hsel : w ∈ towerRestrict 7 n m ⁻¹' selectedTower (bitProj (regYYes \ regNYes)) L n univ) :
    ∃ qs : ℕ → KTorus, towerAppend (towerRestrict 7 n m w) qs m = w
      ∧ ((∀ k < m,
          chainPointer L (chainStates L ε ((1 : Equiv.Perm (Fin 3)), towerCarrier 7 n
            (selectTower (bitProj (regYYes \ regNYes)) L n (towerRestrict 7 n m w))) qs k) (qs k)
            ∈ Ioc (3 * L + ε) (4 * L)
          ∨ chainPointer L (chainStates L ε ((1 : Equiv.Perm (Fin 3)), towerCarrier 7 n
            (selectTower (bitProj (regYYes \ regNYes)) L n (towerRestrict 7 n m w))) qs k) (qs k)
            ∈ Ioc (2 * L) (3 * L - ε)) →
        ChainRepeatBound L ε δ (chainStates L ε ((1 : Equiv.Perm (Fin 3)), towerCarrier 7 n
          (selectTower (bitProj (regYYes \ regNYes)) L n (towerRestrict 7 n m w))) qs m)) := by
  obtain ⟨qs, hqs⟩ := exists_towerAppend_eq m w
  have hz : 1 - δ ≤ expectation (bitProj (regYYes \ regNYes))
      (towerCarrier 7 n (towerRestrict 7 n m w)) := by
    by_contra hlt
    exact hw ⟨not_le.1 hlt, hsel.2⟩
  exact ⟨qs, hqs, fun hout =>
    (selectThenChain_repeat hL0 hL hε0 hε n (towerRestrict 7 n m w) hz qs m hout).2.2⟩

end ThreeQubit

end CSD.RecordLayer

end
