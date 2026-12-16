/-
Copyright (c) 2026 Zayn Blore. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zayn Blore
-/
module

public import CsdLean4.RecordLayer.SelectThenChainVolume
public import CsdLean4.RecordLayer.TowerChainVolume

/-!
# RecordLayer/SelectThenChainOutside: selected starts whose chain runs avoid the corridors

**Category:** 7-SigmaLayer (dynamical measurement). The author's programme of 2026-12-13
("Physical origin of quantum measurement"), Task 5, the first link joined to the chain on one
arena. BACKLOG #445.

`SelectThenChain.lean` gives the repeat bound `δ` after the chain for a selected start whose
chain runs are all outside their corridors. Here the symplectic volume of those starts is
computed, on the arena `Tower 7 (n + m)` of the selection and the chain.

`selectedOutside L ε n m D` is the set of starts whose carrier is in `D`, whose first `n + 1`
tori are selected, and whose last `m` tori realise some history of the chain started from the
carrier that the selecting runs left: every one of the `m` pointers is ready and its run is
outside its corridor.

* **The selecting runs keep the weight of the measured factor**
  (`expectation_towerCarrier_selectTower_of_commute`): they keep the weight of every Hermitian
  matrix that commutes with the selecting projector.
* So the set is, in the coordinates carrier, pointers, a set with one condition on each torus
  that depends on the carrier only (`mem_selectedOutside_iff`).
* Its symplectic volume is the total mass times
  `∫_D (⟨Q⟩ · vol(ready))ⁿ⁺¹ · vol(outside at ⟨P_s⟩)ᵐ dμ_FS` (`towerVolume_selectedOutside`).
* Where the corridor fits inside both branches at every carrier of `D`, it is
  `((L − 2ε) / 32)ᵐ` times the volume of the selected starts with the carrier in `D`
  (`towerVolume_selectedOutside_of_fit`).
* Every such start with `D` inside `{⟨Q⟩ ≥ 1 − δ}` has the repeat bound `δ` after its `m`
  chain runs (`selectedOutside_repeat`).

## Main results

* `expectation_binaryFlow_of_commute`, ★★ `expectation_towerCarrier_selectTower_of_commute`.
* `towerCarrier_towerRestrict`, `towerPointers_towerRestrict`, `towerPointers_towerAppend`.
* `selectedOutside`, `mixSet`, `outsideCoords`, ★★ `mem_selectedOutside_iff`.
* ★★★ `towerVolume_selectedOutside`, ★★★ `towerVolume_selectedOutside_of_fit`.
* ★★★ `selectedOutside_repeat`.

## Exact scope

* **The factor `((L − 2ε) / 32)ᵐ` needs the corridor to fit** inside both branches at every
  carrier of `D`: `ε ≤ L ⟨P_s⟩` and `ε ≤ L (1 − ⟨P_s⟩)`. Without that the volume is the
  integral of `towerVolume_selectedOutside` and is not evaluated.
* The chain's pointers are required ready, as in `ChainHistories.lean`. Starts with a pointer
  that is not ready are not counted.
* The fraction, among the selected starts, of the carriers at which the corridor fits is not
  computed.
* The chain's energies are chosen from the earlier records, as in `SelectThenChain.lean`.
* The detector's calibration (UA-24) is assumed. The weight is not derived.
* Diagonal projectors, the system with two registers on `ℂ⁸`.

## References

`RecordLayer/SelectThenChain.lean` (`selectThenChain_repeat`, `towerAppend`);
`RecordLayer/SelectThenChainVolume.lean` (`towerRestrict`,
`towerVolume_towerRestrict_preimage`); `RecordLayer/SelectingTowerVolume.lean`
(`selectedTower`); `RecordLayer/ChainHistories.lean` (`chainHistory`, `chainHistory_iff`,
`branchSet`, `volume_branchSet_union`); `RecordLayer/TowerChainVolume.lean`
(`chainHistory_states`, `measurableSet_branchGraph`);
`RecordLayer/PointerControlledExchange.lean` (`expectation_binaryOrbit_of_commute`);
`LF4/TowerVolume.lean` (`towerVolume_coords_preimage`);
`specs/unified-record-spacetime-plan.md` (UA-24); `specs/BACKLOG.md` #445; `specs/future-work.md`.
-/

@[expose] public section

noncomputable section

open Projectivization MeasureTheory Set Filter CSD.LF4 DifferentialForm
open Matrix.UnitaryGroup
open scoped Manifold ContDiff LinearAlgebra.Projectivization Matrix.Norms.L2Operator Topology
open scoped Matrix ENNReal

namespace CSD.RecordLayer

/-! ### The selecting runs keep every commuting weight -/

section Commute

variable {N : ℕ} {Q M : Matrix (Fin (N + 1)) (Fin (N + 1)) ℂ}

/-- The detector's flow keeps the weight of every Hermitian matrix that commutes with its
projector. -/
theorem expectation_binaryFlow_of_commute (hM : M.IsHermitian) (hMQ : M * Q = Q * M)
    (hQ : Q.IsHermitian) (L : ℝ) (x : CPN (N + 1)) (θ : KTorus) :
    expectation M (binaryFlow Q rampF_periodic contDiff_rampF L (x, θ)).1 = expectation M x := by
  rw [binaryFlow_apply hQ rampF_periodic contDiff_rampF L x θ]
  exact expectation_binaryOrbit_of_commute hM hMQ hQ rampF_periodic θ.2 x L

/-- ★★ **The selecting runs keep the weight of every Hermitian matrix that commutes with the
selecting projector.** -/
theorem expectation_towerCarrier_selectTower_of_commute (hM : M.IsHermitian)
    (hMQ : M * Q = Q * M) (hQ : Q.IsHermitian) (L : ℝ) :
    ∀ (n : ℕ) (z : Tower N n),
      expectation M (towerCarrier N n (selectTower Q L n z))
        = expectation M (towerCarrier N n z)
  | 0, z => expectation_binaryFlow_of_commute hM hMQ hQ L
      (z : KSigma (N + 1)).1 (z : KSigma (N + 1)).2
  | n + 1, z => by
    obtain ⟨s, ψ⟩ : Tower N n × KTorus := z
    rw [selectTower_succ hQ]
    show expectation M (towerCarrier N n (setCarrier N n _ _)) = expectation M (towerCarrier N n s)
    rw [towerCarrier_setCarrier, expectation_binaryFlow_of_commute hM hMQ hQ,
      expectation_towerCarrier_selectTower_of_commute hM hMQ hQ L n s]

end Commute

/-! ### The first part and the appended tori -/

section Restrict

variable {N n : ℕ}

theorem towerCarrier_towerRestrict : ∀ (m : ℕ) (w : Tower N (n + m)),
    towerCarrier N n (towerRestrict N n m w) = towerCarrier N (n + m) w
  | 0, _ => rfl
  | m + 1, w => towerCarrier_towerRestrict m (w : Tower N (n + m) × KTorus).1

theorem towerPointers_towerRestrict : ∀ (m : ℕ) (w : Tower N (n + m)) (i : Fin (n + 1)),
    towerPointers N n (towerRestrict N n m w) i
      = towerPointers N (n + m) w (Fin.castLE (Nat.succ_le_succ (Nat.le_add_right n m)) i)
  | 0, _, _ => rfl
  | m + 1, w, i => by
    obtain ⟨s, ψ⟩ : Tower N (n + m) × KTorus := w
    exact (towerPointers_towerRestrict m s i).trans
      (towerPointers_succ_castSucc (n + m) s ψ _).symm

/-- The torus `n + 1 + k` of an appended start holds the pointer `qs k`. -/
theorem towerPointers_towerAppend (z : Tower N n) (qs : ℕ → KTorus) :
    ∀ (m k : ℕ) (hk : k < m),
    towerPointers N (n + m) (towerAppend z qs m) ⟨n + 1 + k, by omega⟩ = qs k
  | 0, _, hk => absurd hk (Nat.not_lt_zero _)
  | m + 1, k, hk => by
    rcases Nat.lt_succ_iff_lt_or_eq.1 hk with hlt | rfl
    · exact (towerPointers_succ_castSucc (n + m) (towerAppend z qs m) (qs m)
        ⟨n + 1 + k, by omega⟩).trans (towerPointers_towerAppend z qs m k hlt)
    · have hidx : (⟨n + 1 + k, by omega⟩ : Fin (n + (k + 1) + 1)) = Fin.last (n + k + 1) :=
        Fin.ext (by simp only [Fin.val_last]; omega)
      rw [hidx]
      exact towerPointers_succ_last (n + k) (towerAppend z qs k) (qs k)

/-- A condition on every torus of the larger arena is a condition on the first `n + 1` tori and
one on the last `m`. -/
theorem forall_fin_add_iff {m : ℕ} {P : Fin (n + m + 1) → Prop} :
    (∀ i, P i) ↔ (∀ i : Fin (n + 1), P (Fin.castLE (Nat.succ_le_succ (Nat.le_add_right n m)) i))
      ∧ ∀ (k : ℕ) (hk : k < m), P ⟨n + 1 + k, by omega⟩ := by
  refine ⟨fun h => ⟨fun i => h _, fun k hk => h _⟩, fun h i => ?_⟩
  by_cases hi : (i : ℕ) ≤ n
  · exact h.1 ⟨i, Nat.lt_succ_of_le hi⟩
  · have hi' : (i : ℕ) < n + m + 1 := i.2
    have hk : (i : ℕ) - (n + 1) < m := by omega
    have he : (⟨n + 1 + ((i : ℕ) - (n + 1)), by omega⟩ : Fin (n + m + 1)) = i :=
      Fin.ext (show n + 1 + ((i : ℕ) - (n + 1)) = i by omega)
    exact he ▸ h.2 _ hk

/-- A product over the tori of the larger arena of one value on the first `n + 1` and another
on the last `m`. -/
theorem prod_fin_ite (a u : ℝ≥0∞) : ∀ m : ℕ,
    ∏ i : Fin (n + m + 1), (if (i : ℕ) ≤ n then a else u) = a ^ (n + 1) * u ^ m
  | 0 => by
    have h : ∀ i : Fin (n + 1), (if (i : ℕ) ≤ n then a else u) = a := fun i => by
      simp only [Nat.lt_succ_iff.1 i.2, ↓reduceIte]
    show ∏ i : Fin (n + 1), (if (i : ℕ) ≤ n then a else u) = _
    rw [Finset.prod_congr rfl fun i _ => h i, Finset.prod_const, Finset.card_univ,
      Fintype.card_fin, pow_zero, mul_one]
  | m + 1 => by
    show ∏ i : Fin (n + m + 1 + 1), (if (i : ℕ) ≤ n then a else u) = _
    rw [Fin.prod_univ_castSucc]
    simp only [Fin.val_castSucc, Fin.val_last, show ¬ n + m + 1 ≤ n by omega, ↓reduceIte]
    rw [prod_fin_ite a u m]
    ring

end Restrict

/-! ### The selected starts whose chain runs are outside their corridors -/

section Outside

variable {L ε δ : ℝ}

/-- Some history is realised exactly when every pointer is in one of the two branch sets of the
weight that the measured factor holds. -/
theorem exists_chainHistory_iff (hL0 : 0 < L) (hL : L < 1 / 8) (hε0 : 0 < ε) (hε : ε < L)
    {w : Fin 3 → ℝ} (m : ℕ) (s : ChainState) (f : Fin m → KTorus) (h : ChainHolds w s) :
    (∃ b, chainHistory L ε m s f b)
      ↔ ∀ j, f j ∈ branchSet L ε (w 0) true ∪ branchSet L ε (w 0) false := by
  constructor
  · rintro ⟨b, hb⟩ i
    have hi := (chainHistory_iff hL0 hL hε0 hε m s f b h).1 hb i
    cases hbi : b i <;> rw [hbi] at hi
    · exact Or.inr hi
    · exact Or.inl hi
  · intro hf
    have hex : ∀ i, ∃ c : Bool, f i ∈ branchSet L ε (w 0) c := fun i =>
      (hf i).elim (fun hy => ⟨true, hy⟩) fun hn => ⟨false, hn⟩
    choose b hb using hex
    exact ⟨b, (chainHistory_iff hL0 hL hε0 hε m s f b h).2 hb⟩

/-- **The selected starts whose chain runs are outside their corridors.** The starts of
`Tower 7 (n + m)` whose carrier is in `D`, whose first `n + 1` tori are selected, and whose
last `m` tori realise some history of the chain started, with the roles `s`, `y`, `n`, from
the carrier that the selecting runs left. -/
def selectedOutside (L ε : ℝ) (n m : ℕ) (D : Set (CPN (7 + 1))) : Set (Tower 7 (n + m)) :=
  {w | towerRestrict 7 n m w ∈ selectedTower (bitProj (regYYes \ regNYes)) L n D
    ∧ ∃ b : Fin m → Bool, chainHistory L ε m ((1 : Equiv.Perm (Fin 3)),
        towerCarrier 7 n (selectTower (bitProj (regYYes \ regNYes)) L n
          (towerRestrict 7 n m w)))
      (fun j : Fin m => towerPointers 7 (n + m) w ⟨n + 1 + j, by omega⟩) b}

theorem selectedOutside_mono (n m : ℕ) {D D' : Set (CPN (7 + 1))} (h : D ⊆ D') :
    selectedOutside L ε n m D ⊆ selectedOutside L ε n m D' :=
  fun _ hw => ⟨selectedTower_mono n h hw.1, hw.2⟩

/-- The condition on the torus `k` at the carrier `x`: the `Yes` set of the selecting detector
for `k ≤ n`, and ready and outside the corridor of the measured factor for `k > n`. -/
def mixSet (L ε : ℝ) (n : ℕ) (x : CPN (7 + 1)) (k : ℕ) : Set KTorus :=
  if k ≤ n then binaryYesSet (bitProj (regYYes \ regNYes)) L x
  else branchSet L ε (expectation (bitProj sysYes) x) true
    ∪ branchSet L ε (expectation (bitProj sysYes) x) false

/-- The same starts in the coordinates carrier, pointers. -/
def outsideCoords (L ε : ℝ) (n m : ℕ) (D : Set (CPN (7 + 1))) :
    Set (CPN (7 + 1) × (Fin (n + m + 1) → KTorus)) :=
  {q | q.1 ∈ D ∧ ∀ i : Fin (n + m + 1), q.2 i ∈ mixSet L ε n q.1 (i : ℕ)}

theorem mixSet_of_le {n k : ℕ} (h : k ≤ n) (x : CPN (7 + 1)) :
    mixSet L ε n x k = binaryYesSet (bitProj (regYYes \ regNYes)) L x := by
  unfold mixSet
  simp only [h, ↓reduceIte]

theorem mixSet_of_lt {n k : ℕ} (h : n < k) (x : CPN (7 + 1)) :
    mixSet L ε n x k = branchSet L ε (expectation (bitProj sysYes) x) true
      ∪ branchSet L ε (expectation (bitProj sysYes) x) false := by
  unfold mixSet
  simp only [not_le.2 h, ↓reduceIte]

/-- ★★ **The selected starts whose chain runs are outside their corridors are given by one
condition on each torus that depends on the carrier only.** -/
theorem mem_selectedOutside_iff (hL0 : 0 < L) (hL : L < 1 / 8) (hε0 : 0 < ε) (hε : ε < L)
    (n m : ℕ) (D : Set (CPN (7 + 1))) (w : Tower 7 (n + m)) :
    w ∈ selectedOutside L ε n m D ↔ towerCoords 7 (n + m) w ∈ outsideCoords L ε n m D := by
  have hc := towerCarrier_towerRestrict (N := 7) (n := n) m w
  have he : expectation (bitProj sysYes) (towerCarrier 7 n
      (selectTower (bitProj (regYYes \ regNYes)) L n (towerRestrict 7 n m w)))
      = expectation (bitProj sysYes) (towerCarrier 7 (n + m) w) := by
    rw [expectation_towerCarrier_selectTower_of_commute (bitProj_isHermitian _)
      (bitProj_mul_comm _ _) (bitProj_isHermitian _), hc]
  have hH := exists_chainHistory_iff hL0 hL hε0 hε m _
    (fun j : Fin m => towerPointers 7 (n + m) w ⟨n + 1 + j, by omega⟩)
    (chainHolds_one (towerCarrier 7 n
      (selectTower (bitProj (regYYes \ regNYes)) L n (towerRestrict 7 n m w))))
  constructor
  · rintro ⟨⟨hD, hY⟩, hex⟩
    have hU := hH.1 hex
    refine ⟨?_, forall_fin_add_iff.2 ⟨fun i => ?_, fun k hk => ?_⟩⟩
    · show towerCarrier 7 (n + m) w ∈ D
      rw [← hc]
      exact hD
    · show towerPointers 7 (n + m) w (Fin.castLE _ i) ∈ mixSet L ε n (towerCarrier 7 (n + m) w) i
      rw [mixSet_of_le (Nat.lt_succ_iff.1 i.2), ← towerPointers_towerRestrict, ← hc]
      exact hY i
    · show towerPointers 7 (n + m) w ⟨n + 1 + k, _⟩
        ∈ mixSet L ε n (towerCarrier 7 (n + m) w) (n + 1 + k)
      rw [mixSet_of_lt (by omega), ← he]
      exact hU ⟨k, hk⟩
  · rintro ⟨hD, hall⟩
    have hD' : towerCarrier 7 (n + m) w ∈ D := hD
    have hall' : ∀ i : Fin (n + m + 1), towerPointers 7 (n + m) w i
        ∈ mixSet L ε n (towerCarrier 7 (n + m) w) (i : ℕ) := hall
    obtain ⟨hY, hU⟩ := forall_fin_add_iff.1 hall'
    refine ⟨⟨?_, fun i => ?_⟩, hH.2 fun j => ?_⟩
    · show towerCarrier 7 n (towerRestrict 7 n m w) ∈ D
      rw [hc]
      exact hD'
    · have h : towerPointers 7 (n + m) w (Fin.castLE _ i)
          ∈ mixSet L ε n (towerCarrier 7 (n + m) w) (i : ℕ) := hY i
      rw [mixSet_of_le (Nat.lt_succ_iff.1 i.2), ← towerPointers_towerRestrict, ← hc] at h
      exact h
    · have h : towerPointers 7 (n + m) w ⟨n + 1 + j, by omega⟩
          ∈ mixSet L ε n (towerCarrier 7 (n + m) w) (n + 1 + (j : ℕ)) := hU j j.2
      rw [mixSet_of_lt (by omega), ← he] at h
      exact h

theorem measurableSet_outsideCoords (hL0 : 0 < L) (hL : L < 1 / 4) (n m : ℕ)
    {D : Set (CPN (7 + 1))} (hD : MeasurableSet D) :
    MeasurableSet (outsideCoords L ε n m D) := by
  have h : outsideCoords L ε n m D = Prod.fst ⁻¹' D ∩ ⋂ i : Fin (n + m + 1),
      {q : CPN (7 + 1) × (Fin (n + m + 1) → KTorus) | q.2 i ∈ mixSet L ε n q.1 (i : ℕ)} := by
    ext q
    simp only [outsideCoords, mem_ofPred_eq, mem_inter_iff, mem_preimage, mem_iInter]
  rw [h]
  refine (measurable_fst hD).inter (MeasurableSet.iInter fun i => ?_)
  have hi : Measurable fun q : CPN (7 + 1) × (Fin (n + m + 1) → KTorus) => q.2 i :=
    (measurable_pi_apply i).comp measurable_snd
  by_cases hin : (i : ℕ) ≤ n
  · have hs : {q : CPN (7 + 1) × (Fin (n + m + 1) → KTorus) |
        q.2 i ∈ mixSet L ε n q.1 (i : ℕ)}
        = {q | q.2 i ∈ binaryReady L}
          ∩ {q | L * (1 - expectation (bitProj (regYYes \ regNYes)) q.1) < rep (q.2 i).1} := by
      ext q
      simp only [mixSet_of_le hin, binaryYesSet_eq (bitProj_isHermitian _)
        (bitProj_mul_self _) hL0 hL, mem_ofPred_eq, mem_inter_iff]
    rw [hs]
    exact (hi (measurableSet_binaryReady L)).inter
      (measurableSet_lt (measurable_const.mul (measurable_const.sub
          ((continuous_expectation _).measurable.comp measurable_fst)))
        (measurable_rep.comp (measurable_fst.comp hi)))
  · have hs : {q : CPN (7 + 1) × (Fin (n + m + 1) → KTorus) |
        q.2 i ∈ mixSet L ε n q.1 (i : ℕ)}
        = {q | q.2 i ∈ branchSet L ε (expectation (bitProj sysYes) q.1) true}
          ∪ {q | q.2 i ∈ branchSet L ε (expectation (bitProj sysYes) q.1) false} := by
      ext q
      simp only [mixSet_of_lt (not_le.1 hin), mem_ofPred_eq, mem_union]
    rw [hs]
    exact (measurableSet_branchGraph L ε true
        ((continuous_expectation _).measurable.comp measurable_fst) hi).union
      (measurableSet_branchGraph L ε false
        ((continuous_expectation _).measurable.comp measurable_fst) hi)

/-- ★★★ **The symplectic volume of the selected starts whose chain runs are outside their
corridors**, with the carrier in `D`: the total mass of the arena times the integral over `D`
of `(⟨Q⟩ · vol(ready))ⁿ⁺¹` times the `m`-th power of the volume of the ready pointers outside
the corridor at the weight of the measured factor. -/
theorem towerVolume_selectedOutside (hL0 : 0 < L) (hL : L < 1 / 8) (hε0 : 0 < ε) (hε : ε < L)
    (p₀ : CPN (7 + 1)) (n m : ℕ) {D : Set (CPN (7 + 1))} (hD : MeasurableSet D) :
    towerVolume 7 (n + m) (selectedOutside L ε n m D)
      = towerVolume 7 (n + m) Set.univ
        * ∫⁻ x in D, (ENNReal.ofReal (expectation (bitProj (regYYes \ regNYes)) x)
              * (volume : Measure KTorus) (binaryReady L)) ^ (n + 1)
            * volume (branchSet L ε (expectation (bitProj sysYes) x) true
              ∪ branchSet L ε (expectation (bitProj sysYes) x) false) ^ m ∂(fsMeasure p₀) := by
  have hset : selectedOutside L ε n m D
      = towerCoords 7 (n + m) ⁻¹' outsideCoords L ε n m D :=
    Set.ext fun w => mem_selectedOutside_iff hL0 hL hε0 hε n m D w
  rw [hset, towerVolume_coords_preimage 7 p₀ (n + m)
    (measurableSet_outsideCoords hL0 (by linarith) n m hD), ← lintegral_indicator hD]
  congr 1
  refine lintegral_congr fun x => ?_
  by_cases hx : x ∈ D
  · have hs : Prod.mk x ⁻¹' outsideCoords L ε n m D
        = Set.pi univ fun i : Fin (n + m + 1) => mixSet L ε n x (i : ℕ) := by
      ext f
      rw [mem_univ_pi]
      exact ⟨fun h => h.2, fun h => ⟨hx, h⟩⟩
    have hv : ∀ i : Fin (n + m + 1), volume (mixSet L ε n x (i : ℕ))
        = if (i : ℕ) ≤ n
          then ENNReal.ofReal (expectation (bitProj (regYYes \ regNYes)) x)
            * (volume : Measure KTorus) (binaryReady L)
          else volume (branchSet L ε (expectation (bitProj sysYes) x) true
            ∪ branchSet L ε (expectation (bitProj sysYes) x) false) := by
      intro i
      unfold mixSet
      split_ifs
      · exact volume_binaryYes (bitProj_isHermitian _) (bitProj_mul_self _) rampF_periodic
          contDiff_rampF rampF_hramp hL0 (by linarith) x
      · rfl
    rw [indicator_of_mem hx, hs, volume_pi_pi, Finset.prod_congr rfl fun i _ => hv i,
      prod_fin_ite]
  · have hempty : Prod.mk x ⁻¹' outsideCoords L ε n m D = ∅ :=
      Set.eq_empty_of_forall_notMem fun f hf => hx hf.1
    rw [indicator_of_notMem hx, hempty, measure_empty]

/-- The symplectic volume, on the larger arena, of the selected starts with the carrier in
`D`. -/
theorem towerVolume_restrict_selectedTower (hL0 : 0 < L) (hL : L < 1 / 4) (p₀ : CPN (7 + 1))
    (n m : ℕ) {D : Set (CPN (7 + 1))} (hD : MeasurableSet D) :
    towerVolume 7 (n + m) (towerRestrict 7 n m ⁻¹'
        selectedTower (bitProj (regYYes \ regNYes)) L n D)
      = towerVolume 7 (n + m) Set.univ
        * ∫⁻ x in D, (ENNReal.ofReal (expectation (bitProj (regYYes \ regNYes)) x)
            * (volume : Measure KTorus) (binaryReady L)) ^ (n + 1) ∂(fsMeasure p₀) := by
  rw [towerVolume_towerRestrict_preimage p₀, selectedTower_eq_preimage,
    (measurePreserving_towerCoords 7 p₀ n).measure_preimage
      (measurableSet_allYesStarts (bitProj_isHermitian _) (bitProj_mul_self _) hL0 hL (n + 1)
        hD).nullMeasurableSet,
    volume_allYesStarts (bitProj_isHermitian _) (bitProj_mul_self _) hL0 hL p₀ (n + 1) hD]

/-- ★★★ **Where the corridor fits, the chain runs are all outside their corridors on the
fraction `((L − 2ε) / 32)ᵐ` of the selected starts.** If at every carrier of `D` the corridor
fits inside both branches of the measured factor, the selected starts with the carrier in `D`
whose `m` chain pointers are ready and outside their corridors have symplectic volume
`((L − 2ε) / 32)ᵐ` times that of the selected starts with the carrier in `D`. -/
theorem towerVolume_selectedOutside_of_fit (hL0 : 0 < L) (hL : L < 1 / 8) (hε0 : 0 < ε)
    (hε : ε < L) (n m : ℕ) {D : Set (CPN (7 + 1))} (hD : MeasurableSet D)
    (hfit : ∀ x ∈ D, ε ≤ L * expectation (bitProj sysYes) x
      ∧ ε ≤ L * (1 - expectation (bitProj sysYes) x)) :
    towerVolume 7 (n + m) (selectedOutside L ε n m D)
      = ENNReal.ofReal ((L - 2 * ε) / 32) ^ m
        * towerVolume 7 (n + m) (towerRestrict 7 n m ⁻¹'
          selectedTower (bitProj (regYYes \ regNYes)) L n D) := by
  obtain ⟨p₀⟩ : Nonempty (CPN (7 + 1)) := inferInstance
  rw [towerVolume_selectedOutside hL0 hL hε0 hε p₀ n m hD,
    towerVolume_restrict_selectedTower hL0 (by linarith) p₀ n m hD,
    setLIntegral_congr_fun hD (g := fun x =>
      (ENNReal.ofReal (expectation (bitProj (regYYes \ regNYes)) x)
          * (volume : Measure KTorus) (binaryReady L)) ^ (n + 1)
        * ENNReal.ofReal ((L - 2 * ε) / 32) ^ m) fun x hx => by
      show _ * _ = _ * _
      rw [volume_branchSet_union (by linarith) hε0 (hfit x hx).1 (hfit x hx).2],
    lintegral_mul_const _ (measurable_yesWeight_pow _ L (n + 1))]
  ring

/-- ★★★ **Every selected start whose chain runs are outside their corridors has the repeat
bound `δ` after the chain**, when its carrier has weight at least `1 − δ` on "`y` holds `1` and
`n` holds `0`". With the start written as its first part `z` and the pointers `qs`: the carrier
of the arena after the one map is the chain's carrier, and the repeat of the next measurement
contradicts its first outcome on a fraction at most `δ` of the ready pointers. -/
theorem selectedOutside_repeat (hL0 : 0 < L) (hL : L < 1 / 8) (hε0 : 0 < ε) (hε : ε < L)
    (n m : ℕ) (z : Tower 7 n) (qs : ℕ → KTorus)
    (hw : towerAppend z qs m ∈ selectedOutside L ε n m
      {x | 1 - δ ≤ expectation (bitProj (regYYes \ regNYes)) x}) :
    towerCarrier 7 (n + m) (selectThenChain L ε n ((1 : Equiv.Perm (Fin 3)),
          towerCarrier 7 n (selectTower (bitProj (regYYes \ regNYes)) L n z)) qs m
        (towerAppend z qs m))
      = (chainStates L ε ((1 : Equiv.Perm (Fin 3)),
          towerCarrier 7 n (selectTower (bitProj (regYYes \ regNYes)) L n z)) qs m).2
    ∧ ChainRepeatBound L ε δ (chainStates L ε ((1 : Equiv.Perm (Fin 3)),
        towerCarrier 7 n (selectTower (bitProj (regYYes \ regNYes)) L n z)) qs m) := by
  obtain ⟨hsel, b, hb⟩ := hw
  rw [towerRestrict_towerAppend] at hsel hb
  have hf : (fun j : Fin m => towerPointers 7 (n + m) (towerAppend z qs m)
      ⟨n + 1 + j, by omega⟩) = fun j : Fin m => qs j :=
    funext fun j => towerPointers_towerAppend z qs m j j.2
  rw [hf] at hb
  have hst := chainHistory_states m _ qs b hb
  have h := selectThenChain_repeat (δ := δ) hL0 hL hε0 hε n z hsel.1 qs m fun k hk =>
    chainPointer_of_mem_chainBranch (hst ⟨k, hk⟩)
  exact ⟨h.1, h.2.2⟩

end Outside

end CSD.RecordLayer

end
