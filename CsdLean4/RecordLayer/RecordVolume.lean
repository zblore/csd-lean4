/-
Copyright (c) 2026 Zayn Blore. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zayn Blore
-/
module

public import CsdLean4.RecordLayer.TowerChainVolume

/-!
# RecordLayer/RecordVolume: the volume of all the starts that end with given records

**TERM-SCOPE(Hamiltonian)** — this module uses the *restricted* sense of "Hamiltonian";
`specs/TERMS.md` records what is backed and what is not.

**Category:** 7-SigmaLayer (dynamical measurement). The author's programme of 2026-12-13
("Physical origin of quantum measurement"), Tasks 4 and 5. BACKLOG #445.

`TowerChainVolume.lean` counts the starts of the arena that realise a list of outcomes `b`:
ready pointers, earlier runs outside their corridors, and the records `b` at the end. Their
symplectic volume carries the weights of the carriers (`towerVolume_records`). The other starts
that end with the records `b` were not counted. This module counts all of them at once.

The states whose record angles lie in the windows of `b` are a box in the pointer coordinates,
of volume `towerVolume univ · (L − ε)ⁿ⁺¹`: each window, `Yes` or `No`, has length `L − ε`
(`towerVolume_recordSet`). The chain with fixed energies preserves the symplectic volume. So
the starts from which it ends with the records `b` have that same volume
(`towerVolume_records_all`), whatever `b` is and whatever the roles are.

## Main results

* `recordSet`, `measurableSet_recordSet`, ★★ `towerVolume_recordSet`.
* ★★★ `towerVolume_records_all` — the volume of all the starts that end with the records `b`
  is `towerVolume univ · (L − ε)ⁿ⁺¹`.
* ★★ `towerVolume_records_all_eq` — it is the same for every two lists `b`, `b'` and every two
  choices of the roles.
* ★★ `towerVolume_records_split` — the starts that realise `b` and the other starts that end
  with the records `b` together have that volume.

## Exact scope

* **Proved.** Over all the starts of the arena, in its symplectic volume, every list of records
  has the same volume. The weights of the carriers appear only among the ready starts with the
  earlier runs outside their corridors (`towerVolume_records`), that is, under the calibration
  UA-24. The volume of the starts that end with `b` without realising it is the difference
  (`towerVolume_records_split`).
* **Not proved.** The uncounted starts are not described one by one: which of them are not
  ready and which have an earlier run in its corridor is not separated. Nothing is said about
  the carrier at the start: the count is over all carriers, not over a set `K` of them.
* This is no derivation of the weight, and it does not replace UA-24: it shows that the volume
  of all the starts cannot be the source of the weight. Posit 1 stands.
* The chain with fixed energies, three qubits, `N = 7`; `0 < ε < L < 1/8`.

## References

`RecordLayer/TowerChainVolume.lean` (`recordWindow`, `measurePreserving_fixedChain`,
`towerVolume_history`, `records_of_mem_history`, `historySet`);
`LF4/TowerVolume.lean` (`towerVolume`, `towerVolume_carrier_pi`, `towerCoords`);
`RecordLayer/RecordControlledChain.lean` (`fixedChain`);
`specs/unified-record-spacetime-plan.md` (UA-24); `specs/BACKLOG.md` #445;
`specs/future-work.md`.
-/

@[expose] public section

noncomputable section

open Projectivization MeasureTheory Set Filter CSD.LF4 DifferentialForm
open scoped Manifold ContDiff LinearAlgebra.Projectivization Matrix.Norms.L2Operator Topology
open scoped Matrix ENNReal

namespace CSD.RecordLayer

variable {L ε : ℝ}

/-- The first angles in the window of a record have Haar volume `L − ε`, for `Yes` and for
`No`. -/
theorem volume_recordWindow (hL : L < 1 / 8) (hε0 : 0 < ε) (hε : ε < L) (b : Bool) :
    (volume : Measure KTorus) ((rep ⁻¹' recordWindow L ε b) ×ˢ (Set.univ : Set (AddCircle (1 : ℝ))))
      = ENNReal.ofReal (L - ε) := by
  rw [Measure.volume_eq_prod, Measure.prod_prod, measure_univ, mul_one]
  cases b
  · show volume (rep ⁻¹' Ioc (2 * L) (3 * L - ε)) = _
    rw [volume_repPreimage (by linarith) (by linarith) (by linarith)]
    congr 1
    ring
  · show volume (rep ⁻¹' Ioc (3 * L + ε) (4 * L)) = _
    rw [volume_repPreimage (by linarith) (by linarith) (by linarith)]
    congr 1
    ring

theorem measurableSet_recordWindow (L ε : ℝ) (b : Bool) :
    MeasurableSet ((rep ⁻¹' recordWindow L ε b) ×ˢ (Set.univ : Set (AddCircle (1 : ℝ)))) := by
  refine (measurable_rep ?_).prod MeasurableSet.univ
  cases b <;> exact measurableSet_Ioc

/-- **The states with the records `b`**: every torus has its first angle in the window of its
record. -/
def recordSet (L ε : ℝ) (n : ℕ) (b : Fin (n + 1) → Bool) : Set (Tower 7 n) :=
  {z | ∀ i, rep (towerPointers 7 n z i).1 ∈ recordWindow L ε (b i)}

theorem recordSet_eq (L ε : ℝ) (n : ℕ) (b : Fin (n + 1) → Bool) :
    recordSet L ε n b = {z | towerCarrier 7 n z ∈ (Set.univ : Set (CPN (7 + 1)))
      ∧ ∀ i, towerPointers 7 n z i
        ∈ (rep ⁻¹' recordWindow L ε (b i)) ×ˢ (Set.univ : Set (AddCircle (1 : ℝ)))} := by
  ext z
  exact ⟨fun h => ⟨Set.mem_univ _, fun i => ⟨h i, Set.mem_univ _⟩⟩, fun h i => (h.2 i).1⟩

theorem measurableSet_recordSet (L ε : ℝ) (n : ℕ) (b : Fin (n + 1) → Bool) :
    MeasurableSet (recordSet L ε n b) := by
  have h : recordSet L ε n b = towerCoords 7 n ⁻¹' ((Set.univ : Set (CPN (7 + 1)))
      ×ˢ Set.pi Set.univ fun i =>
        (rep ⁻¹' recordWindow L ε (b i)) ×ˢ (Set.univ : Set (AddCircle (1 : ℝ)))) := by
    ext z
    exact ⟨fun h => ⟨Set.mem_univ _, Set.mem_univ_pi.2 fun i => ⟨h i, Set.mem_univ _⟩⟩,
      fun h i => (Set.mem_univ_pi.1 h.2 i).1⟩
  rw [h]
  exact (measurePreserving_towerCoords 7 (origin 0) n).measurable
    (MeasurableSet.univ.prod (MeasurableSet.univ_pi fun i => measurableSet_recordWindow L ε (b i)))

/-- ★★ **The states with the records `b` are a box of volume `towerVolume univ · (L − ε)ⁿ⁺¹`.** -/
theorem towerVolume_recordSet (hL : L < 1 / 8) (hε0 : 0 < ε) (hε : ε < L) (n : ℕ)
    (b : Fin (n + 1) → Bool) :
    towerVolume 7 n (recordSet L ε n b)
      = towerVolume 7 n Set.univ * ENNReal.ofReal (L - ε) ^ (n + 1) := by
  rw [recordSet_eq, towerVolume_carrier_pi 7 (origin 0) n MeasurableSet.univ
    (fun i => measurableSet_recordWindow L ε (b i)),
    measure_univ (μ := Matrix.UnitaryGroup.fsMeasure (origin 0)), one_mul]
  simp only [volume_recordWindow hL hε0 hε, Finset.prod_const, Finset.card_univ,
    Fintype.card_fin]

/-- ★★★ **The volume of all the starts that end with the records `b`.** The starts of the arena
from which the chain with fixed energies leaves every torus with its record angle in the window
of `b` have symplectic volume `towerVolume univ · (L − ε)ⁿ⁺¹`: no readiness, no condition on
the corridors, no weight. -/
theorem towerVolume_records_all (hL : L < 1 / 8) (hε0 : 0 < ε) (hε : ε < L)
    (r : Equiv.Perm (Fin 3)) (n : ℕ) (b : Fin (n + 1) → Bool) :
    towerVolume 7 n {z | ∀ i,
        rep (towerPointers 7 n (fixedChain r L ε n z) i).1 ∈ recordWindow L ε (b i)}
      = towerVolume 7 n Set.univ * ENNReal.ofReal (L - ε) ^ (n + 1) := by
  rw [← towerVolume_recordSet hL hε0 hε n b]
  exact (measurePreserving_fixedChain r L ε n).measure_preimage
    (measurableSet_recordSet L ε n b).nullMeasurableSet

/-- ★★ **Every list of records has the same volume of starts**, for every choice of the
roles. -/
theorem towerVolume_records_all_eq (hL : L < 1 / 8) (hε0 : 0 < ε) (hε : ε < L)
    (r r' : Equiv.Perm (Fin 3)) (n : ℕ) (b b' : Fin (n + 1) → Bool) :
    towerVolume 7 n {z | ∀ i,
        rep (towerPointers 7 n (fixedChain r L ε n z) i).1 ∈ recordWindow L ε (b i)}
      = towerVolume 7 n {z | ∀ i,
        rep (towerPointers 7 n (fixedChain r' L ε n z) i).1 ∈ recordWindow L ε (b' i)} := by
  rw [towerVolume_records_all hL hε0 hε r n b, towerVolume_records_all hL hε0 hε r' n b']

/-- ★★ **The starts that realise `b` and the other starts that end with `b`.** The volume of the
starts that realise the outcomes `b`, plus the volume of the starts that end with the records
`b` without realising them, is `towerVolume univ · (L − ε)ⁿ⁺¹`. -/
theorem towerVolume_records_split (hL0 : 0 < L) (hL : L < 1 / 8) (hε0 : 0 < ε) (hε : ε < L)
    (r : Equiv.Perm (Fin 3)) (n : ℕ) (b : Fin (n + 1) → Bool) :
    towerVolume 7 n {z | chainHistory L ε (n + 1) (r, towerCarrier 7 n z)
          (towerPointers 7 n z) b}
      + towerVolume 7 n {z | (∀ i,
            rep (towerPointers 7 n (fixedChain r L ε n z) i).1 ∈ recordWindow L ε (b i))
          ∧ ¬ chainHistory L ε (n + 1) (r, towerCarrier 7 n z) (towerPointers 7 n z) b}
      = towerVolume 7 n Set.univ * ENNReal.ofReal (L - ε) ^ (n + 1) := by
  have hH : MeasurableSet {z : Tower 7 n | chainHistory L ε (n + 1) (r, towerCarrier 7 n z)
      (towerPointers 7 n z) b} := by
    have h : {z : Tower 7 n | chainHistory L ε (n + 1) (r, towerCarrier 7 n z)
        (towerPointers 7 n z) b} = towerCoords 7 n ⁻¹' historySet L ε r b := rfl
    rw [h]
    exact (measurePreserving_towerCoords 7 (origin 0) n).measurable
      (measurableSet_historySet hL0 hL hε0 hε r b)
  have hsub : {z : Tower 7 n | chainHistory L ε (n + 1) (r, towerCarrier 7 n z)
      (towerPointers 7 n z) b} ⊆ {z | ∀ i,
        rep (towerPointers 7 n (fixedChain r L ε n z) i).1 ∈ recordWindow L ε (b i)} :=
    fun z hz i => by
      have h := records_of_mem_history hL0 hL hε0 hε r n z b hz i
      cases hb : b i <;> rw [hb] at h <;> simpa [recordWindow, hb] using h
  rw [← towerVolume_records_all hL hε0 hε r n b,
    ← measure_inter_add_sdiff {z : Tower 7 n | ∀ i,
      rep (towerPointers 7 n (fixedChain r L ε n z) i).1 ∈ recordWindow L ε (b i)} hH,
    Set.inter_eq_self_of_subset_right hsub]
  rfl

end CSD.RecordLayer

end
