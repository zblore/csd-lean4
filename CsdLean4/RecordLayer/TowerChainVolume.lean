/-
Copyright (c) 2026 Zayn Blore. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zayn Blore
-/
module

public import CsdLean4.RecordLayer.RecordControlledChain
public import CsdLean4.RecordLayer.ChainHistories
public import CsdLean4.LF4.TowerVolume

/-!
# RecordLayer/TowerChainVolume: the joint law of `n + 1` runs as a volume of the one arena

**TERM-SCOPE(Hamiltonian)** — this module uses the *restricted* sense of "Hamiltonian";
`specs/TERMS.md` records what is backed and what is not.

**Category:** 7-SigmaLayer (dynamical measurement). The author's programme of 2026-12-13
("Physical origin of quantum measurement"), Tasks 4 and 5. BACKLOG #445.

`ChainHistories.lean` counts the lists of pointer pairs that realise a list of outcomes, in the
Haar volume of the lists, at one fixed carrier. `TowerChain.lean` and
`RecordControlledChain.lean` put the chain on the one arena `Tower 7 n`, with fixed energies.
`LF4/TowerVolume.lean` gives that arena its symplectic volume `towerVolume`. This module joins
them.

* **The chains preserve the symplectic volume of the arena**
  (`measurePreserving_towerChain`, `measurePreserving_ctrlChain`,
  `measurePreserving_fixedChain`).
* **The starts that realise the outcomes `b`.** For a measurable set `K` of carriers, the starts
  of the arena with carrier in `K` whose pointer list realises `b` have symplectic volume

    `towerVolume univ · ∫_K ∏ᵢ vol(branchSet L ε e(x) (b i)) dμ_FS(x)`,

  where `e(x)` is the weight that the carrier `x` holds on the measured factor
  (`towerVolume_history`). Where the corridor fits inside both branches the factors are
  `(L e(x) − ε) / 32` for a `Yes` and `(L (1 − e(x)) − ε) / 32` for a `No`
  (`towerVolume_history_eq`).
* **From each such start the chain with fixed energies writes `b`.** Torus `i` ends with its
  record angle in the `Yes` window `(3L + ε, 4L]` if `b i`, in the `No` window `(2L, 3L − ε]`
  if not (`records_of_mem_history`).
* **The converse, for ready starts.** A start realises `b` exactly when every pointer pair is
  ready, the runs before the last are outside their corridors, and the chain with fixed
  energies ends with the records `b` (`chainHistory_iff_records`, `mem_history_iff_records`).
  So the volume of `towerVolume_history` is the volume of the starts, ready and with the
  earlier runs outside, that end with the records `b` (`towerVolume_records`).
* **Readiness cannot be dropped.** A start with one torus whose first angle is above `L` can
  end with the record `Yes` and realises no outcome (`record_yes_of_not_ready`,
  `exists_record_yes_not_ready`).

## Main results

* `measurePreserving_towerChain`, `measurePreserving_ctrlChain`,
  ★★ `measurePreserving_fixedChain`.
* `measuredWeight`, `chainHolds_self`, `historySet`, `mem_historySet_iff`,
  `measurableSet_historySet`.
* ★★★ `towerVolume_history`, `towerVolume_history_eq`, `towerVolume_history_fraction`.
* `chainStates_shift`, `chainHistory_states`, `towerCarrier_towerStart`,
  `towerPointers_towerStart`, `towerStart_eq`.
* ★★★ `records_of_history`, `records_of_mem_history`.
* `recordWindow`, `mem_chainBranch_iff`, `recordWindow_inj`, `OutsideBefore`,
  `chainHistory_of_states`, `fixedChain_eq_chainOnTower_of_before`, ★★ `records_iff_windows`,
  ★★★ `chainHistory_iff_records`, `chainHistory_unique`, `towerSeq`,
  ★★★ `mem_history_iff_records`, ★★★ `towerVolume_records`.
* `chainPointer_eq`, ★★ `record_yes_of_not_ready`, `exists_record_yes_not_ready`.

## Exact scope

* **The volume is an integral over the carriers, not a product.** At one carrier the joint
  volume is a product over the runs (`volume_chainHistory`). Over a set of carriers holding
  different weights it is the `μ_FS`-integral of those products.
* The total mass is `towerVolume 7 n univ = (4π)⁷ (8 + n)! / 7!` (`towerVolume_univ`), so
  `towerVolume_history_fraction` gives the volume with its constant.
* The starts counted have every run outside its corridor. The starts with a run in its corridor
  are not described.
* **The starts that realise `b` are not all the starts that end with the records `b`.** They
  are those that are also ready and have the runs before the last outside their corridors.
  The other starts that end with the records `b` are not counted here: no volume is given for
  the starts that are not ready, and for a start with an earlier run in its corridor nothing is
  proved about the records. `RecordVolume.lean` counts all the starts that end with the
  records `b` together: `towerVolume univ · (L − ε)ⁿ⁺¹`, the same for every `b`.
* `record_yes_of_not_ready` is for one torus and the record `Yes`.
* The detector's calibration (UA-24) is assumed throughout. The weight `e(x)` is not derived.
* Three qubits, `N = 7`.

## References

`LF4/TowerVolume.lean` (`towerVolume`, `towerVolume_coords_preimage`,
`IsFlowComposite.measurePreserving_towerVolume`); `RecordLayer/ChainHistories.lean`
(`branchSet`, `chainHistory`, `chainHistory_iff`, `volume_branchSet`);
`RecordLayer/TowerChain.lean` (`chainOnTower`, `rep_towerPointers_chainOnTower`);
`RecordLayer/RecordControlledChain.lean` (`fixedChain`, `fixedChain_eq_chainOnTower`);
`RecordLayer/FirstLink.lean` (`ChainHolds`, `chainHolds_chainStep`);
`specs/unified-record-spacetime-plan.md` (UA-24); `specs/BACKLOG.md` #445;
`specs/future-work.md`.
-/

@[expose] public section

noncomputable section

open Projectivization MeasureTheory Set Filter CSD.LF4 DifferentialForm
open Matrix.UnitaryGroup
open scoped Manifold ContDiff LinearAlgebra.Projectivization Matrix.Norms.L2Operator Topology
open scoped Matrix ENNReal

namespace CSD.RecordLayer

/-! ### The chains preserve the symplectic volume of the arena -/

section Preserve

variable {N : ℕ}

/-- The chain of runs preserves the symplectic volume of the arena with `n + 1` tori. -/
theorem measurePreserving_towerChain (P Sy Sn : ℕ → Matrix (Fin (N + 1)) (Fin (N + 1)) ℂ)
    (L ε : ℝ) (n : ℕ) :
    MeasurePreserving (towerChain P Sy Sn L ε n) (towerVolume N n) (towerVolume N n) :=
  (isFlowComposite_towerChain P Sy Sn L ε n).measurePreserving_towerVolume

/-- The chain with energies fixed in advance preserves the symplectic volume of the arena. -/
theorem measurePreserving_ctrlChain (r₀ : Equiv.Perm (Fin 3))
    (FP FSy FSn : Equiv.Perm (Fin 3) → Matrix (Fin (N + 1)) (Fin (N + 1)) ℂ) (L ε : ℝ)
    (n : ℕ) :
    MeasurePreserving (ctrlChain r₀ FP FSy FSn L ε n) (towerVolume N n) (towerVolume N n) :=
  (isFlowComposite_ctrlChain r₀ FP FSy FSn L ε n).measurePreserving_towerVolume

/-- ★★ **The chain of three qubits with fixed energies preserves the symplectic volume of the
one arena.** -/
theorem measurePreserving_fixedChain (r₀ : Equiv.Perm (Fin 3)) (L ε : ℝ) (n : ℕ) :
    MeasurePreserving (fixedChain r₀ L ε n) (towerVolume 7 n) (towerVolume 7 n) :=
  measurePreserving_ctrlChain r₀ chainFP chainFSy chainFSn L ε n

end Preserve

/-! ### The histories, as a set of carriers and pointer lists -/

section History

variable {L ε : ℝ}

/-- The weight that the carrier `x` holds on the factor that the roles `r` measure. -/
def measuredWeight (r : Equiv.Perm (Fin 3)) (x : CPN (7 + 1)) : ℝ :=
  expectation (bitProj (factorYes (r 0))) x

/-- Every carrier holds its own weights. -/
theorem chainHolds_self (r : Equiv.Perm (Fin 3)) (x : CPN (7 + 1)) :
    ChainHolds (fun j => expectation (bitProj (factorYes (r j))) x) (r, x) :=
  ⟨rfl, rfl, rfl⟩

/-- The carriers and lists of `n` pointer pairs that realise the outcomes `b`, from the roles
`r`. -/
def historySet (L ε : ℝ) (r : Equiv.Perm (Fin 3)) {n : ℕ} (b : Fin n → Bool) :
    Set (CPN (7 + 1) × (Fin n → KTorus)) :=
  {q | chainHistory L ε n (r, q.1) q.2 b}

/-- A history is realised exactly when each pointer lies in the branch set of its outcome, for
the weight that the carrier holds on the measured factor. -/
theorem mem_historySet_iff (hL0 : 0 < L) (hL : L < 1 / 8) (hε0 : 0 < ε) (hε : ε < L)
    (r : Equiv.Perm (Fin 3)) {n : ℕ} (b : Fin n → Bool) (q : CPN (7 + 1) × (Fin n → KTorus)) :
    q ∈ historySet L ε r b ↔ ∀ i, q.2 i ∈ branchSet L ε (measuredWeight r q.1) (b i) :=
  chainHistory_iff (w := fun j => expectation (bitProj (factorYes (r j))) q.1) hL0 hL hε0 hε n
    (r, q.1) q.2 b (chainHolds_self r q.1)

/-- The points whose pointer lies in the branch set of a weight that depends on the point. -/
theorem measurableSet_branchGraph (L ε : ℝ) (b : Bool) {α : Type*} [MeasurableSpace α]
    {e : α → ℝ} (he : Measurable e) {g : α → KTorus} (hg : Measurable g) :
    MeasurableSet {a | g a ∈ branchSet L ε (e a) b} := by
  have h1 : Measurable fun a => rep (g a).1 := measurable_rep.comp (measurable_fst.comp hg)
  have h2 : Measurable fun a => rep (g a).2 := measurable_rep.comp (measurable_snd.comp hg)
  have hu : Measurable fun a => L * (1 - e a) := measurable_const.mul (measurable_const.sub he)
  cases b
  · show MeasurableSet (({a | 0 < rep (g a).1} ∩ {a | rep (g a).1 ≤ L * (1 - e a) - ε})
      ∩ ((fun a => rep (g a).2) ⁻¹' Ioc (0 : ℝ) (1 / 32)))
    exact ((measurableSet_lt measurable_const h1).inter
      (measurableSet_le h1 (hu.sub measurable_const))).inter (h2 measurableSet_Ioc)
  · show MeasurableSet (({a | L * (1 - e a) + ε < rep (g a).1} ∩ {a | rep (g a).1 ≤ L})
      ∩ ((fun a => rep (g a).2) ⁻¹' Ioc (0 : ℝ) (1 / 32)))
    exact ((measurableSet_lt (hu.add measurable_const) h1).inter
      (measurableSet_le h1 measurable_const)).inter (h2 measurableSet_Ioc)

theorem measurable_measuredWeight (r : Equiv.Perm (Fin 3)) : Measurable (measuredWeight r) :=
  (continuous_expectation _).measurable

theorem measurableSet_historySet (hL0 : 0 < L) (hL : L < 1 / 8) (hε0 : 0 < ε) (hε : ε < L)
    (r : Equiv.Perm (Fin 3)) {n : ℕ} (b : Fin n → Bool) :
    MeasurableSet (historySet L ε r b) := by
  have h : historySet L ε r b
      = ⋂ i, {q : CPN (7 + 1) × (Fin n → KTorus) |
          q.2 i ∈ branchSet L ε (measuredWeight r q.1) (b i)} := by
    ext q
    rw [mem_historySet_iff hL0 hL hε0 hε, Set.mem_iInter]
    rfl
  rw [h]
  exact MeasurableSet.iInter fun i =>
    measurableSet_branchGraph L ε (b i) ((measurable_measuredWeight r).comp measurable_fst)
      ((measurable_pi_apply i).comp measurable_snd)

/-- ★★★ **The joint law of `n + 1` runs as a volume of the one arena.** The starts with carrier
in `K` whose pointer list realises the outcomes `b` have symplectic volume the total mass times
the `μ_FS`-integral over `K` of the product, over the runs, of the volume of the branch set of
the outcome at the weight `e(x)` of the carrier. -/
theorem towerVolume_history (hL0 : 0 < L) (hL : L < 1 / 8) (hε0 : 0 < ε) (hε : ε < L)
    (p₀ : CPN (7 + 1)) (n : ℕ) (r : Equiv.Perm (Fin 3)) {K : Set (CPN (7 + 1))}
    (hK : MeasurableSet K) (b : Fin (n + 1) → Bool) :
    towerVolume 7 n {z | towerCarrier 7 n z ∈ K
        ∧ chainHistory L ε (n + 1) (r, towerCarrier 7 n z) (towerPointers 7 n z) b}
      = towerVolume 7 n Set.univ
        * ∫⁻ x in K, ∏ i, volume (branchSet L ε (measuredWeight r x) (b i)) ∂fsMeasure p₀ := by
  have hE : MeasurableSet ((K ×ˢ (Set.univ : Set (Fin (n + 1) → KTorus)))
      ∩ historySet L ε r b) :=
    (hK.prod MeasurableSet.univ).inter (measurableSet_historySet hL0 hL hε0 hε r b)
  have hset : {z : Tower 7 n | towerCarrier 7 n z ∈ K
        ∧ chainHistory L ε (n + 1) (r, towerCarrier 7 n z) (towerPointers 7 n z) b}
      = towerCoords 7 n ⁻¹' ((K ×ˢ (Set.univ : Set (Fin (n + 1) → KTorus)))
        ∩ historySet L ε r b) := by
    ext z
    exact ⟨fun h => ⟨⟨h.1, Set.mem_univ _⟩, h.2⟩, fun h => ⟨h.1.1, h.2⟩⟩
  have hslice : ∀ x : CPN (7 + 1),
      volume (Prod.mk x ⁻¹' ((K ×ˢ (Set.univ : Set (Fin (n + 1) → KTorus)))
        ∩ historySet L ε r b))
      = K.indicator (fun x => ∏ i, volume (branchSet L ε (measuredWeight r x) (b i))) x := by
    intro x
    by_cases hx : x ∈ K
    · rw [Set.indicator_of_mem hx, ← volume_pi_pi]
      congr 1
      ext f
      rw [Set.mem_univ_pi]
      exact ⟨fun h => (mem_historySet_iff hL0 hL hε0 hε r b (x, f)).1 h.2,
        fun h => ⟨⟨hx, Set.mem_univ _⟩, (mem_historySet_iff hL0 hL hε0 hε r b (x, f)).2 h⟩⟩
    · rw [Set.indicator_of_notMem hx]
      have hempty : Prod.mk x ⁻¹' ((K ×ˢ (Set.univ : Set (Fin (n + 1) → KTorus)))
          ∩ historySet L ε r b) = ∅ :=
        Set.eq_empty_of_forall_notMem fun f hf => hx hf.1.1
      rw [hempty, measure_empty]
  rw [hset, towerVolume_coords_preimage 7 p₀ n hE, lintegral_congr hslice,
    lintegral_indicator hK]

/-- **The same, where the corridor fits inside both branches at every carrier of `K`**: the
factors are `(L e(x) − ε) / 32` for a `Yes` and `(L (1 − e(x)) − ε) / 32` for a `No`. -/
theorem towerVolume_history_eq (hL0 : 0 < L) (hL : L < 1 / 8) (hε0 : 0 < ε) (hε : ε < L)
    (p₀ : CPN (7 + 1)) (n : ℕ) (r : Equiv.Perm (Fin 3)) {K : Set (CPN (7 + 1))}
    (hK : MeasurableSet K)
    (hfit : ∀ x ∈ K, ε ≤ L * measuredWeight r x ∧ ε ≤ L * (1 - measuredWeight r x))
    (b : Fin (n + 1) → Bool) :
    towerVolume 7 n {z | towerCarrier 7 n z ∈ K
        ∧ chainHistory L ε (n + 1) (r, towerCarrier 7 n z) (towerPointers 7 n z) b}
      = towerVolume 7 n Set.univ
        * ∫⁻ x in K, ∏ i, ENNReal.ofReal (cond (b i) ((L * measuredWeight r x - ε) / 32)
            ((L * (1 - measuredWeight r x) - ε) / 32)) ∂fsMeasure p₀ := by
  rw [towerVolume_history hL0 hL hε0 hε p₀ n r hK b]
  congr 1
  exact setLIntegral_congr_fun hK fun x hx => Finset.prod_congr rfl fun i _ =>
    volume_branchSet (by linarith) hε0.le (hfit x hx).1 (hfit x hx).2 (b i)

/-- **The same with the total mass written out**: `(4π)⁷ (8 + n)! / 7!` times the
`μ_FS`-integral. Since `μ_FS` and the Haar volumes are probability measures, the integral is the
fraction of the arena's symplectic volume. -/
theorem towerVolume_history_fraction (hL0 : 0 < L) (hL : L < 1 / 8) (hε0 : 0 < ε) (hε : ε < L)
    (p₀ : CPN (7 + 1)) (n : ℕ) (r : Equiv.Perm (Fin 3)) {K : Set (CPN (7 + 1))}
    (hK : MeasurableSet K) (b : Fin (n + 1) → Bool) :
    towerVolume 7 n {z | towerCarrier 7 n z ∈ K
        ∧ chainHistory L ε (n + 1) (r, towerCarrier 7 n z) (towerPointers 7 n z) b}
      = ENNReal.ofReal ((4 * Real.pi) ^ 7 * (7 + 1 + n).factorial / (7 : ℕ).factorial)
        * ∫⁻ x in K, ∏ i, volume (branchSet L ε (measuredWeight r x) (b i)) ∂fsMeasure p₀ := by
  rw [towerVolume_history hL0 hL hε0 hε p₀ n r hK b, towerVolume_univ]

end History

/-! ### From a start that realises `b`, the chain with fixed energies writes `b` -/

section Records

variable {L ε : ℝ}

/-- The states of the chain after the first run are the states of the chain from the second
state with the later pointers. -/
theorem chainStates_shift (s : ChainState) (qs : ℕ → KTorus) : ∀ k,
    chainStates L ε (chainStep L ε s (qs 0)) (fun m => qs (m + 1)) k
      = chainStates L ε s qs (k + 1)
  | 0 => rfl
  | k + 1 => congrArg (fun t => chainStep L ε t (qs (k + 1))) (chainStates_shift s qs k)

/-- In a realised history, the pointer of run `k` lies in the branch set of its outcome at the
state before run `k`. -/
theorem chainHistory_states : ∀ (n : ℕ) (s : ChainState) (qs : ℕ → KTorus) (b : Fin n → Bool),
    chainHistory L ε n s (fun i : Fin n => qs i) b →
    ∀ k : Fin n, qs k ∈ chainBranch L ε (chainStates L ε s qs k) (b k)
  | 0, _, _, _, _, k => k.elim0
  | n + 1, s, qs, b, h, k => by
    have h' : qs 0 ∈ chainBranch L ε s (b 0)
        ∧ chainHistory L ε n (chainStep L ε s (qs 0)) (fun i : Fin n => qs (i + 1))
          (Fin.tail b) := h
    refine Fin.cases ?_ (fun j => ?_) k
    · exact h'.1
    · have ih := chainHistory_states n (chainStep L ε s (qs 0)) (fun m => qs (m + 1))
        (Fin.tail b) h'.2 j
      rw [chainStates_shift s qs j] at ih
      exact ih

theorem towerCarrier_towerStart (x : CPN (7 + 1)) (qs : ℕ → KTorus) : ∀ n,
    towerCarrier 7 n (towerStart x qs n) = x
  | 0 => rfl
  | n + 1 => towerCarrier_towerStart x qs n

theorem towerPointers_towerStart (x : CPN (7 + 1)) (qs : ℕ → KTorus) :
    ∀ (n : ℕ) (i : Fin (n + 1)), towerPointers 7 n (towerStart x qs n) i = qs i
  | 0, i => by
    obtain rfl : i = 0 := Fin.fin_one_eq_zero (i : Fin 1)
    rfl
  | n + 1, i => by
    refine Fin.lastCases ?_ (fun j => ?_) i
    · show Fin.snoc (α := fun _ => KTorus) (towerPointers 7 n (towerStart x qs n))
        (qs (n + 1)) (Fin.last (n + 1)) = _
      rw [Fin.snoc_last]
      rfl
    · show Fin.snoc (α := fun _ => KTorus) (towerPointers 7 n (towerStart x qs n))
        (qs (n + 1)) (Fin.castSucc j) = _
      rw [Fin.snoc_castSucc]
      exact towerPointers_towerStart x qs n j

/-- A point of the arena is the start with its own carrier and its own pointer pairs. -/
theorem towerStart_eq : ∀ (n : ℕ) (z : Tower 7 n) (qs : ℕ → KTorus),
    (∀ i : Fin (n + 1), qs i = towerPointers 7 n z i) →
    towerStart (towerCarrier 7 n z) qs n = z
  | 0, z, qs, h => Prod.ext rfl (h 0)
  | n + 1, z, qs, h => by
    have h1 : towerStart (towerCarrier 7 n (z : Tower 7 n × KTorus).1) qs n
        = (z : Tower 7 n × KTorus).1 :=
      towerStart_eq n (z : Tower 7 n × KTorus).1 qs fun j => by
        have hj := h (Fin.castSucc j)
        have hs : towerPointers 7 (n + 1) z (Fin.castSucc j)
            = towerPointers 7 n (z : Tower 7 n × KTorus).1 j :=
          Fin.snoc_castSucc (α := fun _ => KTorus) _ _ j
        rw [hs] at hj
        exact hj
    have h2 : qs (n + 1) = (z : Tower 7 n × KTorus).2 := by
      have hl := h (Fin.last (n + 1))
      have hs : towerPointers 7 (n + 1) z (Fin.last (n + 1)) = (z : Tower 7 n × KTorus).2 :=
        Fin.snoc_last (α := fun _ => KTorus) _ _
      rw [hs] at hl
      exact hl
    exact Prod.ext h1 h2

/-- ★★★ **A start that realises `b` ends with the records `b`.** From the carrier and the
pointer pairs of a realised history, after the `n + 1` runs of the chain with fixed energies the
record angle of torus `i` lies in the `Yes` window if `b i`, and in the `No` window if not. -/
theorem records_of_history (hL0 : 0 < L) (hL : L < 1 / 8) (hε0 : 0 < ε) (hε : ε < L)
    (s : ChainState) (qs : ℕ → KTorus) (n : ℕ) (b : Fin (n + 1) → Bool)
    (h : chainHistory L ε (n + 1) s (fun i : Fin (n + 1) => qs i) b) (i : Fin (n + 1)) :
    rep (towerPointers 7 n (fixedChain s.1 L ε n (towerStart s.2 qs n)) i).1
      ∈ cond (b i) (Ioc (3 * L + ε) (4 * L)) (Ioc (2 * L) (3 * L - ε)) := by
  have hst := chainHistory_states (n + 1) s qs b h
  have hout : OutsideUpTo L ε s qs n := fun k hk =>
    chainPointer_of_mem_chainBranch (b := b ⟨k, Nat.lt_succ_of_le hk⟩)
      (hst ⟨k, Nat.lt_succ_of_le hk⟩)
  rw [fixedChain_eq_chainOnTower hL0 hL hε0 hε s qs n hout,
    rep_towerPointers_chainOnTower s qs n i]
  have hi := hst i
  cases hb : b i <;> rw [hb] at hi
  · exact (show qs i ∈ binaryNoOutSet (bitProj (factorYes ((chainStates L ε s qs i).1 0))) L ε
      (chainStates L ε s qs i).2 from hi).2
  · exact (show qs i ∈ binaryYesOutSet (bitProj (factorYes ((chainStates L ε s qs i).1 0))) L ε
      (chainStates L ε s qs i).2 from hi).2

/-- ★★★ **The same for a point of the arena.** If the carrier and the pointer list of `z`
realise `b` from the roles `r`, then the chain with fixed energies, started at `z`, leaves
torus `i` with its record angle in the `Yes` window if `b i`, and in the `No` window if not. -/
theorem records_of_mem_history (hL0 : 0 < L) (hL : L < 1 / 8) (hε0 : 0 < ε) (hε : ε < L)
    (r : Equiv.Perm (Fin 3)) (n : ℕ) (z : Tower 7 n) (b : Fin (n + 1) → Bool)
    (h : chainHistory L ε (n + 1) (r, towerCarrier 7 n z) (towerPointers 7 n z) b)
    (i : Fin (n + 1)) :
    rep (towerPointers 7 n (fixedChain r L ε n z) i).1
      ∈ cond (b i) (Ioc (3 * L + ε) (4 * L)) (Ioc (2 * L) (3 * L - ε)) := by
  set qs : ℕ → KTorus := fun k =>
    if hk : k < n + 1 then towerPointers 7 n z ⟨k, hk⟩ else towerPointers 7 n z 0 with hqs
  have hq : ∀ j : Fin (n + 1), qs j = towerPointers 7 n z j := fun j => by
    rw [hqs]
    simp only [j.isLt, dite_true, Fin.eta]
  have hz := towerStart_eq n z qs hq
  have hf : (fun j : Fin (n + 1) => qs j) = towerPointers 7 n z := funext hq
  have h' : chainHistory L ε (n + 1) (r, towerCarrier 7 n z) (fun j : Fin (n + 1) => qs j) b := by
    rw [hf]
    exact h
  have hrec := records_of_history hL0 hL hε0 hε (r, towerCarrier 7 n z) qs n b h' i
  rw [show ((r, towerCarrier 7 n z) : ChainState).2 = towerCarrier 7 n z from rfl, hz] at hrec
  exact hrec

end Records

/-! ### The converse: which starts end with the records `b` -/

section Converse

variable {L ε : ℝ}

/-- The window of the record angle for the outcome `b`: `(3L + ε, 4L]` for `Yes`,
`(2L, 3L − ε]` for `No`. -/
def recordWindow (L ε : ℝ) (b : Bool) : Set ℝ :=
  cond b (Ioc (3 * L + ε) (4 * L)) (Ioc (2 * L) (3 * L - ε))

/-- A pointer pair is in the branch set of `b` exactly when it is ready and the detector leaves
its first angle in the window of `b`. -/
theorem mem_chainBranch_iff (s : ChainState) (q : KTorus) (b : Bool) :
    q ∈ chainBranch L ε s b ↔ q ∈ binaryReady L ∧ chainPointer L s q ∈ recordWindow L ε b := by
  cases b <;> exact Iff.rfl

theorem outside_of_mem_recordWindow {a : ℝ} {b : Bool} (h : a ∈ recordWindow L ε b) :
    a ∈ Ioc (3 * L + ε) (4 * L) ∨ a ∈ Ioc (2 * L) (3 * L - ε) := by
  cases b
  · exact Or.inr h
  · exact Or.inl h

/-- The two windows are disjoint: an angle names at most one outcome. -/
theorem recordWindow_inj (hε0 : 0 < ε) {a : ℝ} {b c : Bool} (hb : a ∈ recordWindow L ε b)
    (hc : a ∈ recordWindow L ε c) : b = c := by
  cases b <;> cases c
  · rfl
  · have h1 : a ≤ 3 * L - ε := (show a ∈ Ioc (2 * L) (3 * L - ε) from hb).2
    have h2 : 3 * L + ε < a := (show a ∈ Ioc (3 * L + ε) (4 * L) from hc).1
    linarith
  · have h1 : a ≤ 3 * L - ε := (show a ∈ Ioc (2 * L) (3 * L - ε) from hc).2
    have h2 : 3 * L + ε < a := (show a ∈ Ioc (3 * L + ε) (4 * L) from hb).1
    linarith
  · rfl

/-- The runs before run `n` are outside their corridors. -/
def OutsideBefore (L ε : ℝ) (s : ChainState) (qs : ℕ → KTorus) (n : ℕ) : Prop :=
  ∀ k < n, chainPointer L (chainStates L ε s qs k) (qs k) ∈ Ioc (3 * L + ε) (4 * L)
    ∨ chainPointer L (chainStates L ε s qs k) (qs k) ∈ Ioc (2 * L) (3 * L - ε)

/-- The converse of `chainHistory_states`. -/
theorem chainHistory_of_states : ∀ (n : ℕ) (s : ChainState) (qs : ℕ → KTorus)
    (b : Fin n → Bool),
    (∀ k : Fin n, qs k ∈ chainBranch L ε (chainStates L ε s qs k) (b k)) →
    chainHistory L ε n s (fun i : Fin n => qs i) b
  | 0, _, _, _, _ => trivial
  | n + 1, s, qs, b, h => by
    refine (show qs 0 ∈ chainBranch L ε s (b 0)
      ∧ chainHistory L ε n (chainStep L ε s (qs 0)) (fun i : Fin n => qs (i + 1))
        (Fin.tail b) from ⟨h 0, ?_⟩)
    refine chainHistory_of_states n _ (fun m => qs (m + 1)) (Fin.tail b) fun j => ?_
    rw [chainStates_shift s qs j]
    exact h j.succ

/-- **The chain with fixed energies is the chain, when the earlier runs are outside their
corridors.** The last run needs no hypothesis: its energies were chosen by the earlier
records. -/
theorem fixedChain_eq_chainOnTower_of_before (hL0 : 0 < L) (hL : L < 1 / 8) (hε0 : 0 < ε)
    (hε : ε < L) (s : ChainState) (qs : ℕ → KTorus) : ∀ n, OutsideBefore L ε s qs n →
      fixedChain s.1 L ε n (towerStart s.2 qs n)
        = chainOnTower L ε s qs n (towerStart s.2 qs n)
  | 0, _ => rfl
  | n + 1, hout => by
    have hprev : OutsideUpTo L ε s qs n := fun k hk => hout k (by omega)
    have ih := fixedChain_eq_chainOnTower hL0 hL hε0 hε s qs n hprev
    have hmem := mem_roleSet_chainOnTower hL hε0 hε s qs n hprev
    show ctrlRun s.1 chainFP chainFSy chainFSn L ε n
        ((fixedChain s.1 L ε n (towerStart s.2 qs n), qs (n + 1)) : Tower 7 n × KTorus) = _
    rw [ih, ctrlRun_apply chainFP_isHermitian chainFSy_isHermitian chainFSn_isHermitian hL0.le
      n hmem (qs (n + 1))]
    rfl

/-- ★★ **With the earlier runs outside their corridors, the records are `b` exactly when the
detector leaves every first pointer in the window of its outcome.** No pointer is assumed
ready. -/
theorem records_iff_windows (hL0 : 0 < L) (hL : L < 1 / 8) (hε0 : 0 < ε) (hε : ε < L)
    (s : ChainState) (qs : ℕ → KTorus) (n : ℕ) (b : Fin (n + 1) → Bool)
    (hout : OutsideBefore L ε s qs n) :
    (∀ i : Fin (n + 1),
        rep (towerPointers 7 n (fixedChain s.1 L ε n (towerStart s.2 qs n)) i).1
          ∈ recordWindow L ε (b i))
      ↔ ∀ k : Fin (n + 1),
        chainPointer L (chainStates L ε s qs k) (qs k) ∈ recordWindow L ε (b k) := by
  refine forall_congr' fun i => ?_
  rw [fixedChain_eq_chainOnTower_of_before hL0 hL hε0 hε s qs n hout,
    rep_towerPointers_chainOnTower s qs n i]

/-- ★★★ **The starts that realise `b`, in terms of the records.** The carrier and the pointer
pairs realise the outcomes `b` exactly when every pointer pair is ready, the runs before the
last are outside their corridors, and the chain with fixed energies ends with the records
`b`. -/
theorem chainHistory_iff_records (hL0 : 0 < L) (hL : L < 1 / 8) (hε0 : 0 < ε) (hε : ε < L)
    (s : ChainState) (qs : ℕ → KTorus) (n : ℕ) (b : Fin (n + 1) → Bool) :
    chainHistory L ε (n + 1) s (fun i : Fin (n + 1) => qs i) b
      ↔ (∀ k : Fin (n + 1), qs k ∈ binaryReady L) ∧ OutsideBefore L ε s qs n
        ∧ ∀ i : Fin (n + 1),
          rep (towerPointers 7 n (fixedChain s.1 L ε n (towerStart s.2 qs n)) i).1
            ∈ recordWindow L ε (b i) := by
  constructor
  · intro h
    have hst := chainHistory_states (n + 1) s qs b h
    exact ⟨fun k => ((mem_chainBranch_iff _ _ _).1 (hst k)).1,
      fun k hk => chainPointer_of_mem_chainBranch (b := b ⟨k, Nat.lt_succ_of_lt hk⟩)
        (hst ⟨k, Nat.lt_succ_of_lt hk⟩),
      fun i => records_of_history hL0 hL hε0 hε s qs n b h i⟩
  · rintro ⟨hready, hout, hrec⟩
    have hw := (records_iff_windows hL0 hL hε0 hε s qs n b hout).1 hrec
    exact chainHistory_of_states (n + 1) s qs b fun k =>
      (mem_chainBranch_iff _ _ _).2 ⟨hready k, hw k⟩

/-- **A start realises at most one list of outcomes.** -/
theorem chainHistory_unique (hL0 : 0 < L) (hL : L < 1 / 8) (hε0 : 0 < ε) (hε : ε < L)
    (s : ChainState) (qs : ℕ → KTorus) (n : ℕ) (b c : Fin (n + 1) → Bool)
    (hb : chainHistory L ε (n + 1) s (fun i : Fin (n + 1) => qs i) b)
    (hc : chainHistory L ε (n + 1) s (fun i : Fin (n + 1) => qs i) c) : b = c :=
  funext fun i => recordWindow_inj hε0
    (records_of_history hL0 hL hε0 hε s qs n b hb i)
    (records_of_history hL0 hL hε0 hε s qs n c hc i)

/-- The pointer pairs of a point of the arena, as a sequence. -/
def towerSeq (n : ℕ) (z : Tower 7 n) : ℕ → KTorus := fun k =>
  if hk : k < n + 1 then towerPointers 7 n z ⟨k, hk⟩ else towerPointers 7 n z 0

theorem towerSeq_apply (n : ℕ) (z : Tower 7 n) (j : Fin (n + 1)) :
    towerSeq n z j = towerPointers 7 n z j := by
  unfold towerSeq
  simp only [j.isLt, dite_true, Fin.eta]

theorem towerStart_towerSeq (n : ℕ) (z : Tower 7 n) :
    towerStart (towerCarrier 7 n z) (towerSeq n z) n = z :=
  towerStart_eq n z _ (towerSeq_apply n z)

/-- ★★★ **The same for a point of the arena.** The point `z` realises `b` from the roles `r`
exactly when its pointer pairs are all ready, its runs before the last are outside their
corridors, and the chain with fixed energies, started at `z`, ends with the records `b`. -/
theorem mem_history_iff_records (hL0 : 0 < L) (hL : L < 1 / 8) (hε0 : 0 < ε) (hε : ε < L)
    (r : Equiv.Perm (Fin 3)) (n : ℕ) (z : Tower 7 n) (b : Fin (n + 1) → Bool) :
    chainHistory L ε (n + 1) (r, towerCarrier 7 n z) (towerPointers 7 n z) b
      ↔ (∀ i, towerPointers 7 n z i ∈ binaryReady L)
        ∧ OutsideBefore L ε (r, towerCarrier 7 n z) (towerSeq n z) n
        ∧ ∀ i, rep (towerPointers 7 n (fixedChain r L ε n z) i).1 ∈ recordWindow L ε (b i) := by
  have hf : (fun j : Fin (n + 1) => towerSeq n z j) = towerPointers 7 n z :=
    funext (towerSeq_apply n z)
  have key := chainHistory_iff_records hL0 hL hε0 hε (r, towerCarrier 7 n z) (towerSeq n z) n b
  rw [hf, show ((r, towerCarrier 7 n z) : ChainState).2 = towerCarrier 7 n z from rfl,
    towerStart_towerSeq n z] at key
  refine key.trans (and_congr (forall_congr' fun i => ?_) Iff.rfl)
  rw [towerSeq_apply]

/-- ★★★ **The volume of the starts that end with the records `b`**, among the starts with
carrier in `K`, every pointer pair ready and the runs before the last outside their corridors:
the volume of `towerVolume_history`. -/
theorem towerVolume_records (hL0 : 0 < L) (hL : L < 1 / 8) (hε0 : 0 < ε) (hε : ε < L)
    (p₀ : CPN (7 + 1)) (n : ℕ) (r : Equiv.Perm (Fin 3)) {K : Set (CPN (7 + 1))}
    (hK : MeasurableSet K) (b : Fin (n + 1) → Bool) :
    towerVolume 7 n {z | towerCarrier 7 n z ∈ K
        ∧ (∀ i, towerPointers 7 n z i ∈ binaryReady L)
        ∧ OutsideBefore L ε (r, towerCarrier 7 n z) (towerSeq n z) n
        ∧ ∀ i, rep (towerPointers 7 n (fixedChain r L ε n z) i).1 ∈ recordWindow L ε (b i)}
      = towerVolume 7 n Set.univ
        * ∫⁻ x in K, ∏ i, volume (branchSet L ε (measuredWeight r x) (b i)) ∂fsMeasure p₀ := by
  rw [← towerVolume_history hL0 hL hε0 hε p₀ n r hK b]
  congr 1
  ext z
  exact and_congr_right fun _ => (mem_history_iff_records hL0 hL hε0 hε r n z b).symm

/-! ### Readiness cannot be dropped -/

/-- The detector's first pointer from a pair whose second angle is ready, when the first angle
does not wrap. -/
theorem chainPointer_eq (s : ChainState) {q : KTorus} (hθ : rep q.2 ∈ Ioc (0 : ℝ) (1 / 32))
    (h : rep q.1 + L * (2 + expectation (bitProj (factorYes (s.1 0))) s.2) ∈ Ioc (0 : ℝ) 1) :
    chainPointer L s q
      = rep q.1 + L * (2 + expectation (bitProj (factorYes (s.1 0))) s.2) := by
  unfold chainPointer
  rw [binaryFlow_apply (bitProj_isHermitian _) rampF_periodic contDiff_rampF L s.2 q,
    rampF_hramp q.2 hθ, one_mul]
  exact rep_add_coe h

/-- ★★ **A start that is not ready can end with the record `Yes`.** With one torus: if the
second angle is ready and the first angle is above `L`, above `L (1 − e) + ε` and at most
`L (2 − e)`, then the chain with fixed energies ends with the record `Yes`, and the start
realises no outcome. -/
theorem record_yes_of_not_ready (hL0 : 0 < L) (hL : L < 1 / 8) (hε0 : 0 < ε) (hε : ε < L)
    (r : Equiv.Perm (Fin 3)) (x : CPN (7 + 1)) {q : KTorus}
    (hθ : rep q.2 ∈ Ioc (0 : ℝ) (1 / 32)) (h1 : L < rep q.1)
    (h2 : L * (1 - measuredWeight r x) + ε < rep q.1)
    (h3 : rep q.1 ≤ L * (2 - measuredWeight r x)) :
    rep (towerPointers 7 0 (fixedChain r L ε 0 ((x, q) : KSigma (7 + 1))) 0).1
        ∈ recordWindow L ε true
      ∧ ∀ b : Fin 1 → Bool, ¬ chainHistory L ε 1 (r, x) (fun _ => q) b := by
  have he0 : 0 ≤ measuredWeight r x :=
    expectation_nonneg_of_idempotent (bitProj_isHermitian _) (bitProj_mul_self _) x
  have hLe := mul_nonneg hL0.le he0
  have hcp : chainPointer L (r, x) q = rep q.1 + L * (2 + measuredWeight r x) :=
    chainPointer_eq (r, x) hθ
      (show rep q.1 + L * (2 + measuredWeight r x) ∈ Ioc (0 : ℝ) 1 from
        ⟨by nlinarith, by nlinarith⟩)
  constructor
  · refine ((records_iff_windows hL0 hL hε0 hε (r, x) (fun _ => q) 0 (fun _ => true)
      (fun k hk => absurd hk (Nat.not_lt_zero k))).2 fun k => ?_) 0
    obtain rfl : k = 0 := Fin.fin_one_eq_zero (k : Fin 1)
    show chainPointer L (r, x) q ∈ Ioc (3 * L + ε) (4 * L)
    rw [hcp]
    exact ⟨by nlinarith, by nlinarith⟩
  · intro b hb
    have hm := (mem_chainBranch_iff (L := L) (ε := ε) (r, x) q (b 0)).1 hb.1
    have hle : rep q.1 ≤ L := (show rep q.1 ∈ Ioc (0 : ℝ) L from hm.1.1).2
    linarith

/-- Such a start exists whenever the carrier holds a weight below `1` on the measured factor. -/
theorem exists_record_yes_not_ready (hL0 : 0 < L) (hL : L < 1 / 8) (hε0 : 0 < ε) (hε : ε < L)
    (r : Equiv.Perm (Fin 3)) (x : CPN (7 + 1)) (he : measuredWeight r x < 1) :
    ∃ q : KTorus,
      rep (towerPointers 7 0 (fixedChain r L ε 0 ((x, q) : KSigma (7 + 1))) 0).1
          ∈ recordWindow L ε true
        ∧ ∀ b : Fin 1 → Bool, ¬ chainHistory L ε 1 (r, x) (fun _ => q) b := by
  have he0 : 0 ≤ measuredWeight r x :=
    expectation_nonneg_of_idempotent (bitProj_isHermitian _) (bitProj_mul_self _) x
  have hLe := mul_nonneg hL0.le he0
  have ha : L * (2 - measuredWeight r x) ∈ Ioc (0 : ℝ) 1 := ⟨by nlinarith, by nlinarith⟩
  have hb : (1 / 64 : ℝ) ∈ Ioc (0 : ℝ) 1 := ⟨by norm_num, by norm_num⟩
  refine ⟨(((L * (2 - measuredWeight r x) : ℝ) : AddCircle (1 : ℝ)),
    ((1 / 64 : ℝ) : AddCircle (1 : ℝ))), ?_⟩
  refine record_yes_of_not_ready hL0 hL hε0 hε r x ?_ ?_ ?_ ?_
  · show rep ((1 / 64 : ℝ) : AddCircle (1 : ℝ)) ∈ Ioc (0 : ℝ) (1 / 32)
    rw [rep_coe_of_mem_Ioc hb]
    exact ⟨by norm_num, by norm_num⟩
  · show L < rep ((L * (2 - measuredWeight r x) : ℝ) : AddCircle (1 : ℝ))
    rw [rep_coe_of_mem_Ioc ha]
    nlinarith
  · show _ < rep ((L * (2 - measuredWeight r x) : ℝ) : AddCircle (1 : ℝ))
    rw [rep_coe_of_mem_Ioc ha]
    nlinarith
  · show rep ((L * (2 - measuredWeight r x) : ℝ) : AddCircle (1 : ℝ)) ≤ _
    rw [rep_coe_of_mem_Ioc ha]

end Converse

end CSD.RecordLayer

end
