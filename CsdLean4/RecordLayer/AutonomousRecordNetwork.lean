/-
Copyright (c) 2026 Zayn Blore. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zayn Blore
-/
module

public import CsdLean4.RecordLayer.LappedChain
public import CsdLean4.RecordLayer.ClockRestBound

/-!
# RecordLayer/AutonomousRecordNetwork: the chain as one energy from clock starts of known volume

**TERM-SCOPE(Hamiltonian)** — this module uses the *restricted* sense of "Hamiltonian";
`specs/TERMS.md` records what is backed and what is not.

**Category:** 7-SigmaLayer (dynamical measurement). The author's programme "From physical
records to emergent spacetime", RS3 (autonomous record formation and apparatus reuse), the
acceptance criterion and tasks 6 and 7. BACKLOG #445. No new assumption.

`LappedChain.lean` gives the chain of `n + 1` runs as the time-`1` map of one energy on the
arena with `n + 1` pointer tori, an inner clock and an outer clock. Its theorems start the
inner clock at `τ₁ = 1/4` and the outer clock at `σ₁ = 0` exactly. Those two equalities cut out
a set of clock starts of volume `0`. Here both first angles are free on arcs, and the statement
holds for a while after the time `1`.

* **The outer clock at rest.** Within `1/(16 K)` after the start of a lap every window of the
  `K` stages is shut, and the flow of the one energy moves the outer clock's first angle only
  (`seqFlowK_rest`). So a start with the outer clock at `σ₁ = a` in that arc is the start at
  `σ₁ = 0` flowed for the time `a`, and the time-`1` map from it is again the `K` stages
  (`seqFlowK_one_add_rest`).
* **The inner clock on its shut arc.** A lapped stage runs whole laps of the inner clock, and a
  whole lap has the same exposure from any starting angle (`lapFlow_laps`). The machine's
  energy is the inner clock's second angle wherever the inner window is shut, that is for
  `|τ₁ − 1/4| ≤ 1/12` (`clockEnergy_shut`).
* **The machine and the chain** from such starts: `machineFlow_one_add_rest`,
  `lappedChainFlow_one_add_rest`.
* **The clock starts and their volume.** `clockStarts K` is a product of four arcs:
  `τ₁ ∈ (1/6, 1/3]`, `τ₂ ∈ (0, 1/(400000 K)]`, `σ₁ ∈ (0, 1/(32 K)]`, `σ₂ ∈ (0, 1/32]`. Its volume
  is `(1/6) · (1/(400000 K)) · (1/(32 K)) · (1/32)` (`volume_clockStarts`).
* **The chain from every such start** (`lappedChain_autonomous`): with `K = 3 (n + 1)` and
  `1700` laps per stage, from every tower whose pointers' second angles are ready, every clock
  start in `clockStarts K` and every duration `0 ≤ L ≤ 1` of the detector, at every time `1 + u`
  with `0 ≤ u ≤ 1/(32 K)` the towers are at the chain of `n + 1` runs, the inner clock is where
  it started, and the outer clock's first angle has advanced by `u`.

* **The narrow start is necessary for this design.** If the outer clock runs uniformly (the
  hypothesis of the closed form) through a lapped stage whose energy is the inner clock's second
  angle `b₀`, then `|b₀| · m < 3/(4 K)` (`inner_start_lt_of_uniform`). The budget used above is
  `|b₀| ≤ 1/(400000 K)` with `m = 1700`. So the width of the inner clock's start falls as
  `1/K` necessarily, as long as the outer clock runs uniformly.

## What is explicit

* **Length:** `n + 1` runs, any `n`.
* **No intervention:** one energy that does not depend on time. The energies of the later runs
  read the earlier records (`RecordLayer/RecordControlledChain.lean`).
* **Resources:** `n + 1` pointer tori (one for every record), two clock tori, `3 (n + 1)`
  windows on the outer clock, `1700` laps of the inner clock per stage, time `1`.
* **Preparation:** the clock starts above, of volume
  `1 / (6 · 400000 · 32 · 32 · 9 (n + 1)²)`; it falls as `1/(n + 1)²`, one factor from the inner
  clock's second angle and one from the outer clock's rest arc.
* **Persistence:** the records stand unchanged for at least `1/(96 (n + 1))` of a lap of the
  outer clock after the chain ends. Then the first window opens again.
* **Accuracy** is that of the chain: from starts whose runs are all outside their corridors it
  is the chain chosen by the records (`fixedChain_eq_chainOnTower`), with the repeat bound of
  `RecordLayer/NearCalibratedChain.lean`. Nothing is added here.

## Main results

* `slotCos_lt_of_near_far`, `restSet`, `isOpen_restSet`, `seqEnergyK_eq_rest`, `seqFlowK_add`.
* ★★ `seqFlowK_rest`, ★★★ `seqFlowK_one_add_rest`.
* `clockEnergy_shut`, `seqStateK_machine_at`, ★★★ `machineFlow_one_add_rest`.
* ★★★ `lappedChainFlow_one_add_rest`.
* `clockStarts`, ★★ `volume_clockStarts`, ★★★ `lappedChain_autonomous`.
* `combMass_le`, ★★★ `abs_mul_lt_of_uniform`, ★★★ `inner_start_lt_of_uniform` — task 8.

## Exact scope

* **The arcs are sufficient.** The necessity statement is for a start from which the outer
  clock's second angle follows the closed form with slope `1` for all times. For an outer clock
  that leaves the part of its ramp where the slope is `1` nothing is proved: there the closed
  form is not available. A different design (other windows, another ramp, more clocks) is not
  excluded.
* **The persistence is a lower bound from one design.** After the rest arc the chain runs again
  on the towers that hold the records; by `tower_ae_eq_of_eventually_eq` no energy of the arena
  could stop it for good. A longer rest (idle pieces of the outer lap) is not built.
* **The second angles are on one side of `0`** in `clockStarts`, to state the set by
  representatives in `(0, 1]`. The budgets allow both signs.
* **The volume is that of the clock starts**, in the volume of the two clock tori. The towers'
  condition is `Ready2`; the volume of the towers' starts that realise a history is in
  `RecordLayer/TowerChainVolume.lean`.
* The detector's calibration (UA-24) is not used in this module. The weight is not derived.

## References

`RecordLayer/LappedChain.lean` (`lappedChainFlow`, `lappedChainFlow_one`);
`RecordLayer/ClockedSequence.lean` (`seqFlowK`, `seqFlowK_one`, `combPiece`, `machineFlow`,
`machineFlow_one`, `seqStateK_machine`); `RecordLayer/ClockedExchange.lean` (`lapFlow_laps`);
`RecordLayer/ClockedDetector.lean` (`lapWindow_eq_zero`); `RecordLayer/LapCounter.lean`
(`clockEnergy_quarter`, `tower_ae_eq_of_eventually_eq`); `RecordLayer/ClockedChain.lean`
(`Ready2`, `seqStateK_chainStage`); `RecordLayer/RecordControlledChain.lean` (`ctrlChain`,
`fixedChain_eq_chainOnTower`); `RecordLayer/ShearWitness.lean` (`volume_repPreimage`);
`RecordLayer/ClockRestBound.lean` (`abs_mul_window_lt`); `RecordLayer/ArcWindow.lean`
(`arcWindow_eq_one`, `arcWindow_eq_zero`);
`RecordLayer/RecordResourceBounds.lean` (the cost of a pointer reset every time);
`specs/unified-record-spacetime-plan.md` (UA-24); `specs/BACKLOG.md` #445;
`specs/future-work.md`.
-/

@[expose] public section

noncomputable section

open Projectivization MeasureTheory Set Filter CSD.LF4 DifferentialForm
open scoped Manifold ContDiff LinearAlgebra.Projectivization Matrix.Norms.L2Operator Topology
open scoped Matrix ENNReal

namespace CSD.RecordLayer

/-- At distance between `7δ/8` and `1 − 7δ/8` from `c` the cosine is strictly below that of the
window's radius `3δ/4`. -/
theorem slotCos_lt_of_near_far {δ c x : ℝ} (hδ0 : 0 < δ) (hδ : δ ≤ 1 / 2)
    (h1 : 7 * δ / 8 ≤ |x - c|) (h2 : |x - c| ≤ 1 - 7 * δ / 8) :
    slotCos c x < Real.cos (2 * Real.pi * (3 * δ / 4)) := by
  have hπ := Real.pi_pos
  have h := cos_two_pi_mul_le_of_le_abs (D := 7 * δ / 8) (by linarith) h1 h2
  have hlt : Real.cos (2 * Real.pi * (7 * δ / 8)) < Real.cos (2 * Real.pi * (3 * δ / 4)) :=
    Real.cos_lt_cos_of_nonneg_of_le_pi (by positivity) (by nlinarith) (by nlinarith)
  exact lt_of_le_of_lt h hlt

section Sequence

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {S : Type*} [TopologicalSpace S] [ChartedSpace E S] [IsManifold 𝓘(ℝ, E) ∞ S]
  {β : DifferentialForm 𝓘(ℝ, E) S ∞ (Fin 2) ℝ}

/-- The open set on which every window of the `K` stages is shut. -/
def restSet (K : ℕ) : Set (S × KTorus) :=
  ⋂ i ∈ Finset.range K, combFar (clockHalf K) (clockCtr K i)

omit [ChartedSpace E S] [IsManifold 𝓘(ℝ, E) ∞ S] in
theorem isOpen_restSet (K : ℕ) : IsOpen (restSet (S := S) K) :=
  isOpen_biInter_finset fun _ _ => isOpen_combFar _ _

omit [TopologicalSpace S] [ChartedSpace E S] [IsManifold 𝓘(ℝ, E) ∞ S] in
/-- Where every window is shut the energy is the clock's own. -/
theorem seqEnergyK_eq_rest {K : ℕ} (hK : 0 < K) (G : ℕ → S → ℝ) (L : ℕ → ℝ)
    {p : S × KTorus} (hp : p ∈ restSet K) :
    seqEnergyK K G L p
      = clockEnergy (fun _ : S => (0 : ℝ)) (combWindow_periodic (clockHalf K) 0 0)
        rampF_periodic p := by
  show torusPotential rampF_periodic p.2
      + ∑ i ∈ Finset.range K,
        G i p.1 * torusWindow (combWindow_periodic (clockHalf K) (clockCtr K i) (L i)) p.2
    = torusPotential rampF_periodic p.2
      + (0 : ℝ) * torusWindow (combWindow_periodic (clockHalf K) 0 0) p.2
  rw [Finset.sum_eq_zero fun i hi => by
    rw [torusWindow_combWindow_eq_zero (clockHalf_pos hK) (clockHalf_le hK) _ _
      (Set.mem_iInter₂.mp hp i hi), mul_zero], zero_mul]

variable [FiniteDimensional ℝ E] [CompactSpace S] [T2Space S]

theorem seqFlowK_add (hβ : β.IsSymplectic) (K : ℕ) {G : ℕ → S → ℝ}
    (hG : ∀ j, ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, ℝ) ∞ (G j)) (L : ℕ → ℝ) (t u : ℝ) (p : S × KTorus) :
    seqFlowK hβ K hG L (t + u) p = seqFlowK hβ K hG L t (seqFlowK hβ K hG L u p) := by
  unfold seqFlowK IsSymplectic.hamiltonianFlow
  exact integralFlow_add _ _ _ _

/-- ★★ **The clock at rest.** With the clock's angle in the first `1/8` of the first half-piece
of the lap, every window is shut: the flow advances the clock's angle and moves nothing else. -/
theorem seqFlowK_rest (hβ : β.IsSymplectic) {K : ℕ} (hK : 0 < K) {G : ℕ → S → ℝ}
    (hG : ∀ j, ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, ℝ) ∞ (G j)) (L : ℕ → ℝ) (s : S) {b₀ : ℝ}
    (hb : |b₀| < 1 / 16) {a T : ℝ} (ha : 0 ≤ a) (hT : 0 ≤ T) (haT : a + T ≤ clockHalf K / 8) :
    seqFlowK hβ K hG L T (s, ((a : AddCircle (1 : ℝ)), (b₀ : AddCircle (1 : ℝ))))
      = (s, (((a + T : ℝ) : AddCircle (1 : ℝ)), (b₀ : AddCircle (1 : ℝ)))) := by
  have hh := clockHalf_pos hK
  have hle := clockHalf_le hK
  have h2 := two_mul_clockHalf hK
  have h0 : ∀ x : ℝ, combWindow (clockHalf K) 0 0 x = 0 := fun x => by simp [combWindow]
  have hpiece := combPiece hβ hh hle (contMDiff_seqEnergyK K hG L)
    (G := fun _ : S => (0 : ℝ)) contMDiff_const (c := 0) (L := 0) (isOpen_restSet K)
    (fun p hp => seqEnergyK_eq_rest hK G L hp) (M := 0) s (by simp) le_rfl (b₀ := b₀)
    (by simpa using hb) a hT
    (fun u hu s' b => Set.mem_iInter₂.mpr fun i hi => by
      have hiK : (i : ℝ) + 1 ≤ K := by exact_mod_cast Finset.mem_range.mp hi
      have hi0 : (0 : ℝ) ≤ i := Nat.cast_nonneg i
      have hc1 : clockHalf K ≤ clockCtr K i := by
        unfold clockCtr
        nlinarith
      have hc2 : clockCtr K i ≤ 1 - clockHalf K := by
        unfold clockCtr
        nlinarith
      show (slotCos_periodic (clockCtr K i)).lift (((a + u : ℝ)) : AddCircle (1 : ℝ)) < _
      rw [Function.Periodic.lift_coe]
      refine slotCos_lt_of_near_far hh hle ?_ ?_
      · rw [abs_of_nonpos (by linarith [hu.1, hu.2])]
        linarith [hu.1, hu.2]
      · rw [abs_of_nonpos (by linarith [hu.1, hu.2])]
        linarith [hu.1, hu.2])
    (by simp [h0]) (h0 _) (h0 _)
  have hz : hβ.hamiltonianFlow (contMDiff_const (c := (0 : ℝ))) 0 s = s := by
    unfold IsSymplectic.hamiltonianFlow
    exact integralFlow_zero _ _
  rw [hz] at hpiece
  exact hpiece

/-- ★★★ **One lap from a clock on its rest arc, and the rest after it.** Under the budgets of
`seqFlowK_one`, from a clock whose angle is `a` with `0 ≤ a` and `a + u ≤ 1/(16 K)`, at the
time `1 + u` the arena has gone through the `K` stages, and the clock's angle is `a + u`. -/
theorem seqFlowK_one_add_rest (hβ : β.IsSymplectic) {K : ℕ} (hK : 0 < K) {G : ℕ → S → ℝ}
    (hG : ∀ j, ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, ℝ) ∞ (G j)) {L M : ℕ → ℝ} (s : S) {b₀ : ℝ}
    (hL : ∀ i < K, 0 ≤ L i) (hM : ∀ i < K, |G i (seqStateK hβ hG L s i)| ≤ M i)
    (hb : ∀ i < K, |b₀| + 6 * K * L i * M i < 1 / 16) {a u : ℝ} (ha : 0 ≤ a) (hu : 0 ≤ u)
    (hau : a + u ≤ clockHalf K / 8) :
    seqFlowK hβ K hG L (1 + u) (s, ((a : AddCircle (1 : ℝ)), (b₀ : AddCircle (1 : ℝ))))
      = (seqStateK hβ hG L s K,
        (((a + u : ℝ) : AddCircle (1 : ℝ)), (b₀ : AddCircle (1 : ℝ)))) := by
  have hb0 : |b₀| < 1 / 16 := by
    have h1 := hb 0 hK
    have h2 : 0 ≤ 6 * (K : ℝ) * L 0 * M 0 :=
      mul_nonneg (mul_nonneg (by positivity) (hL 0 hK)) ((abs_nonneg _).trans (hM 0 hK))
    linarith
  have h1 := seqFlowK_rest hβ hK hG L s hb0 (a := 0) (T := a) le_rfl ha (by linarith)
  have h2 := seqFlowK_rest hβ hK hG L (seqStateK hβ hG L s K) hb0 (a := 0) (T := a + u) le_rfl
    (by linarith) (by linarith)
  rw [zero_add] at h1 h2
  rw [← h1, ← seqFlowK_add, show 1 + u + a = (a + u) + 1 by ring, seqFlowK_add,
    seqFlowK_one hβ hK hG s hL hM hb, h2]

end Sequence

section Machine

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {S : Type*} [TopologicalSpace S] [ChartedSpace E S] [IsManifold 𝓘(ℝ, E) ∞ S]
  {β : DifferentialForm 𝓘(ℝ, E) S ∞ (Fin 2) ℝ}

omit [TopologicalSpace S] [ChartedSpace E S] [IsManifold 𝓘(ℝ, E) ∞ S] in
/-- Wherever the inner window is shut, `|τ₁ − 1/4| ≤ 1/12`, and `|b₀| ≤ 1/16`, the machine's
energy is `b₀`. -/
theorem clockEnergy_shut (G : S → ℝ) (ℓ : ℝ) (s : S) {a₁ b₀ : ℝ} (ha : |a₁ - 1 / 4| ≤ 1 / 12)
    (hb : |b₀| ≤ 1 / 16) :
    clockEnergy G (lapWindow_periodic ℓ) rampF_periodic
      (s, ((a₁ : AddCircle (1 : ℝ)), (b₀ : AddCircle (1 : ℝ)))) = b₀ := by
  show rampF_periodic.lift ((b₀ : ℝ) : AddCircle (1 : ℝ))
      + G s * (lapWindow_periodic ℓ).lift ((a₁ : ℝ) : AddCircle (1 : ℝ)) = b₀
  rw [Function.Periodic.lift_coe, Function.Periodic.lift_coe, rampF_eq_self hb,
    lapWindow_eq_zero ℓ ha, mul_zero, add_zero]

variable [FiniteDimensional ℝ E] [CompactSpace S] [T2Space S]

/-- The machine's stages take the arena through the flows of the stage energies for the
durations `d`, and return the inner clock, from any angle of the inner clock. -/
theorem seqStateK_machine_at (hβ : β.IsSymplectic) {G : ℕ → S → ℝ}
    (hG : ∀ j, ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, ℝ) ∞ (G j)) {d : ℕ → ℝ} {lapped : ℕ → Bool} {m : ℕ}
    (hm : m ≠ 0) {B : ℕ → ℝ} (s : S) (a₁ : ℝ) {b₀ : ℝ} {K : ℕ}
    (hlap : ∀ i < K, lapped i = true → |G i (seqStateK hβ hG d s i)| ≤ B i
      ∧ |b₀| + 16 * (d i / m) * B i < 1 / 16 ∧ 0 ≤ d i) :
    ∀ j ≤ K, seqStateK (stepForm_isSymplectic hβ)
        (fun i => contMDiff_machineEnergy hG d lapped m i) (machineDur d lapped m)
        (s, ((a₁ : AddCircle (1 : ℝ)), (b₀ : AddCircle (1 : ℝ)))) j
      = (seqStateK hβ hG d s j, ((a₁ : AddCircle (1 : ℝ)), (b₀ : AddCircle (1 : ℝ))))
  | 0, _ => rfl
  | j + 1, hj => by
    have ih := seqStateK_machine_at hβ hG hm s a₁ hlap j (Nat.le_of_succ_le hj)
    show (stepForm_isSymplectic hβ).hamiltonianFlow (contMDiff_machineEnergy hG d lapped m j)
        (machineDur d lapped m j)
        (seqStateK (stepForm_isSymplectic hβ)
          (fun i => contMDiff_machineEnergy hG d lapped m i) (machineDur d lapped m)
          (s, ((a₁ : AddCircle (1 : ℝ)), (b₀ : AddCircle (1 : ℝ)))) j)
      = (hβ.hamiltonianFlow (hG j) (d j) (seqStateK hβ hG d s j),
        ((a₁ : AddCircle (1 : ℝ)), (b₀ : AddCircle (1 : ℝ))))
    rw [ih]
    cases hl : lapped j
    · rw [hamiltonianFlow_congr (stepForm_isSymplectic hβ)
          (H' := fun p : S × KTorus => G j p.1) (by simp [machineEnergy, hl]) _
          (contMDiff_fstEnergy (hG j)),
        show machineDur d lapped m j = d j by simp [machineDur, hl]]
      exact hamiltonianFlow_fstEnergy hβ (hG j) (d j) _ _
    · obtain ⟨hB, hbud, hd⟩ := hlap j hj hl
      rw [hamiltonianFlow_congr (stepForm_isSymplectic hβ)
          (H' := clockEnergy (G j) (lapWindow_periodic (d j / m)) rampF_periodic)
          (by simp [machineEnergy, hl]) _
          (contMDiff_clockEnergy (hG j) (lapWindow_periodic _) (contDiff_lapWindow _)
            rampF_periodic contDiff_rampF),
        show machineDur d lapped m j = m by simp [machineDur, hl]]
      have h := lapFlow_laps hβ (hG j) (seqStateK hβ hG d s j) hB
        (div_nonneg hd (Nat.cast_nonneg m)) hbud a₁ m
      have hm' : (m : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hm
      rw [show (m : ℝ) * (d j / m) = d j by field_simp] at h
      exact h

/-- ★★★ **Any finite sequence of flows of the arena as one energy, from clocks on arcs.** The
budgets are those of `machineFlow_one`. The inner clock's angle is anywhere with
`|a₁ − 1/4| ≤ 1/12`; the outer clock's is `a` with `0 ≤ a` and `a + u ≤ 1/(16 K)`. At the time
`1 + u` the arena has gone through the `K` flows in order, the inner clock is exactly where it
started, and the outer clock's angle is `a + u`. -/
theorem machineFlow_one_add_rest (hβ : β.IsSymplectic) {K : ℕ} (hK : 0 < K) {G : ℕ → S → ℝ}
    (hG : ∀ j, ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, ℝ) ∞ (G j)) {d : ℕ → ℝ} {lapped : ℕ → Bool} {m : ℕ}
    (hm : m ≠ 0) {M B : ℕ → ℝ} (s : S) {a₁ b₀ a β₀ u : ℝ} (ha₁ : |a₁ - 1 / 4| ≤ 1 / 12)
    (hb16 : |b₀| ≤ 1 / 16) (ha : 0 ≤ a) (hu : 0 ≤ u) (hau : a + u ≤ clockHalf K / 8)
    (hdir : ∀ i < K, lapped i = false → |G i (seqStateK hβ hG d s i)| ≤ M i
      ∧ |β₀| + 6 * K * d i * M i < 1 / 16 ∧ 0 ≤ d i)
    (hlap : ∀ i < K, lapped i = true → |G i (seqStateK hβ hG d s i)| ≤ B i
      ∧ |b₀| + 16 * (d i / m) * B i < 1 / 16 ∧ 0 ≤ d i)
    (hout : |β₀| + 6 * K * m * |b₀| < 1 / 16) :
    machineFlow hβ K hG d lapped m (1 + u)
        ((s, ((a₁ : AddCircle (1 : ℝ)), (b₀ : AddCircle (1 : ℝ)))),
          ((a : AddCircle (1 : ℝ)), (β₀ : AddCircle (1 : ℝ))))
      = ((seqStateK hβ hG d s K, ((a₁ : AddCircle (1 : ℝ)), (b₀ : AddCircle (1 : ℝ)))),
          (((a + u : ℝ) : AddCircle (1 : ℝ)), (β₀ : AddCircle (1 : ℝ)))) := by
  have hst := seqStateK_machine_at hβ hG hm s a₁ hlap
  have h := seqFlowK_one_add_rest (stepForm_isSymplectic hβ) hK
    (fun i => contMDiff_machineEnergy hG d lapped m i) (L := machineDur d lapped m)
    (M := fun i => if lapped i then |b₀| else M i)
    (s, ((a₁ : AddCircle (1 : ℝ)), (b₀ : AddCircle (1 : ℝ)))) (b₀ := β₀)
    (fun i hi => by
      cases hl : lapped i
      · rw [show machineDur d lapped m i = d i by simp [machineDur, hl]]
        exact (hdir i hi hl).2.2
      · rw [show machineDur d lapped m i = m by simp [machineDur, hl]]
        exact Nat.cast_nonneg m)
    (fun i hi => by
      rw [hst i hi.le]
      cases hl : lapped i
      · rw [show machineEnergy G d lapped m i = fun p : S × KTorus => G i p.1 by
          simp [machineEnergy, hl]]
        simpa [hl] using (hdir i hi hl).1
      · rw [show machineEnergy G d lapped m i
            = clockEnergy (G i) (lapWindow_periodic (d i / m)) rampF_periodic by
          simp [machineEnergy, hl], clockEnergy_shut _ _ _ ha₁ hb16]
        simp)
    (fun i hi => by
      cases hl : lapped i
      · rw [show machineDur d lapped m i = d i by simp [machineDur, hl]]
        simpa [hl] using (hdir i hi hl).2.1
      · rw [show machineDur d lapped m i = m by simp [machineDur, hl]]
        simpa [hl] using hout)
    ha hu hau
  rw [hst K le_rfl] at h
  exact h

end Machine

section Chain

variable {N : ℕ} {r₀ : Equiv.Perm (Fin 3)}
  {FP FSy FSn : Equiv.Perm (Fin 3) → Matrix (Fin (N + 1)) (Fin (N + 1)) ℂ} {L ε : ℝ}

/-- ★★★ **The chain of `n + 1` runs as one energy, from clocks on arcs, and the rest after
it.** The budgets are those of `lappedChainFlow_one`, with `K = 3 (n + 1)`. The inner clock's
angle is anywhere with `|a₁ − 1/4| ≤ 1/12`; the outer clock's is `a` with `0 ≤ a` and
`a + u ≤ 1/(16 K)`. At the time `1 + u` the towers are at the chain with fixed energies. -/
theorem lappedChainFlow_one_add_rest (hP : ∀ r, (FP r).IsHermitian)
    (hPP : ∀ r, FP r * FP r = FP r)
    (hSy : ∀ r, (FSy r).IsHermitian) (hSyy : ∀ r, FSy r * FSy r = 1)
    (hSn : ∀ r, (FSn r).IsHermitian) (hSnn : ∀ r, FSn r * FSn r = 1) (n : ℕ)
    (z : Tower N n) (hz : Ready2 n z) (hL : 0 ≤ L) {m : ℕ} (hm : m ≠ 0) {a₁ b₀ a β₀ u : ℝ}
    (ha₁ : |a₁ - 1 / 4| ≤ 1 / 12) (ha : 0 ≤ a) (hu : 0 ≤ u)
    (hau : a + u ≤ clockHalf (3 * (n + 1)) / 8)
    (hb : |b₀| + 32 * (Real.pi / m) < 1 / 16)
    (hdet : |b₀| + 16 * (L / m) * (3 / 32) < 1 / 16)
    (hβ : |β₀| + 6 * ((3 * (n + 1) : ℕ) : ℝ) * m * |b₀| < 1 / 16) :
    lappedChainFlow r₀ FP FSy FSn L ε n m (1 + u)
        ((z, ((a₁ : AddCircle (1 : ℝ)), (b₀ : AddCircle (1 : ℝ)))),
          ((a : AddCircle (1 : ℝ)), (β₀ : AddCircle (1 : ℝ))))
      = ((ctrlChain r₀ FP FSy FSn L ε n z,
          ((a₁ : AddCircle (1 : ℝ)), (b₀ : AddCircle (1 : ℝ)))),
          (((a + u : ℝ) : AddCircle (1 : ℝ)), (β₀ : AddCircle (1 : ℝ)))) := by
  have hπm : 0 ≤ Real.pi / m := div_nonneg Real.pi_pos.le (Nat.cast_nonneg m)
  have h := machineFlow_one_add_rest (towerForm_isSymplectic N n) (K := 3 * (n + 1)) (by omega)
    (contMDiff_chainStage r₀ FP FSy FSn L ε n) (d := chainDur L)
    (lapped := fun _ => true) hm (M := fun _ => 0)
    (B := fun i => if i % 3 = 0 then 3 / 32 else 2) z
    (b₀ := b₀) (β₀ := β₀) ha₁ (by linarith [abs_nonneg b₀]) ha hu hau
    (fun i _ hl => by simp at hl)
    (fun i hi _ => by
      by_cases hi3 : i % 3 = 0
      · rw [chainDur_of_mod hi3]
        simp only [hi3, ↓reduceIte]
        exact ⟨abs_chainStage_det_le hP hPP n z hz i hi hi3, hdet, hL⟩
      · rw [chainDur_of_not_mod hi3]
        simp only [hi3, ↓reduceIte]
        exact ⟨abs_chainStage_le hSy hSyy hSn hSnn n i hi3 _, by linarith, Real.pi_pos.le⟩)
    hβ
  rw [seqStateK_chainStage] at h
  exact h

/-- **The clock starts** for a machine of `K` stages: the inner clock's first angle on its shut
arc `(1/6, 1/3]` and its second in `(0, 1/(400000 K)]`; the outer clock's first angle in
`(0, 1/(32 K)]` and its second in `(0, 1/32]`. -/
def clockStarts (K : ℕ) : Set (KTorus × KTorus) :=
  ((rep ⁻¹' Ioc (1 / 6 : ℝ) (1 / 3)) ×ˢ (rep ⁻¹' Ioc (0 : ℝ) (1 / (400000 * K))))
    ×ˢ ((rep ⁻¹' Ioc (0 : ℝ) (1 / (32 * K))) ×ˢ (rep ⁻¹' Ioc (0 : ℝ) (1 / 32)))

/-- ★★ **The volume of the clock starts**: `(1/6) · (1/(400000 K)) · (1/(32 K)) · (1/32)`. -/
theorem volume_clockStarts {K : ℕ} (hK : 0 < K) :
    (volume : Measure (KTorus × KTorus)) (clockStarts K)
      = ENNReal.ofReal (1 / 6) * ENNReal.ofReal (1 / (400000 * K))
        * (ENNReal.ofReal (1 / (32 * K)) * ENNReal.ofReal (1 / 32)) := by
  have hK1 : (1 : ℝ) ≤ K := by exact_mod_cast hK
  have h1 : (1 : ℝ) / (400000 * K) ≤ 1 := by
    rw [div_le_one (by positivity)]
    linarith
  have h2 : (1 : ℝ) / (32 * K) ≤ 1 := by
    rw [div_le_one (by positivity)]
    linarith
  unfold clockStarts
  rw [Measure.volume_eq_prod, Measure.prod_prod, Measure.volume_eq_prod, Measure.prod_prod,
    Measure.prod_prod, volume_repPreimage (by norm_num) (by norm_num) (by norm_num),
    volume_repPreimage le_rfl (by positivity) h1, volume_repPreimage le_rfl (by positivity) h2,
    volume_repPreimage le_rfl (by norm_num) (by norm_num)]
  norm_num

/-- ★★★ **A family of autonomous record histories, with everything explicit.** For every `n`:
one energy on the arena with `n + 1` pointer tori and two clocks, `1700` laps of the inner clock
per stage. From every tower whose pointers' second angles are ready, every clock start in
`clockStarts (3 (n + 1))` and every duration `0 ≤ L ≤ 1` of the detector, at every time `1 + u`
with `0 ≤ u ≤ 1/(96 (n + 1))` the towers are at the chain of `n + 1` runs, the inner clock is
where it started, and the outer clock's first angle has advanced by `u`. -/
theorem lappedChain_autonomous (hP : ∀ r, (FP r).IsHermitian)
    (hPP : ∀ r, FP r * FP r = FP r)
    (hSy : ∀ r, (FSy r).IsHermitian) (hSyy : ∀ r, FSy r * FSy r = 1)
    (hSn : ∀ r, (FSn r).IsHermitian) (hSnn : ∀ r, FSn r * FSn r = 1) (n : ℕ)
    (z : Tower N n) (hz : Ready2 n z) (hL : 0 ≤ L) (hL1 : L ≤ 1) {c : KTorus × KTorus}
    (hc : c ∈ clockStarts (3 * (n + 1))) {u : ℝ} (hu : 0 ≤ u) (hu1 : u ≤ 1 / (96 * (n + 1))) :
    lappedChainFlow r₀ FP FSy FSn L ε n 1700 (1 + u) ((z, c.1), c.2)
      = ((ctrlChain r₀ FP FSy FSn L ε n z, c.1), (c.2.1 + (u : AddCircle (1 : ℝ)), c.2.2)) := by
  obtain ⟨⟨h11, h12⟩, h21, h22⟩ := hc
  simp only [mem_preimage, mem_Ioc] at h11 h12 h21 h22
  have hπ := Real.pi_lt_d2
  have hn : (0 : ℝ) < (n : ℝ) + 1 := by positivity
  have hKr : ((3 * (n + 1) : ℕ) : ℝ) = 3 * ((n : ℝ) + 1) := by push_cast; ring
  rw [hKr] at h12 h21
  have hK0 : (0 : ℝ) < 3 * ((n : ℝ) + 1) := by positivity
  have hb1 : rep c.1.2 * (400000 * (3 * ((n : ℝ) + 1))) ≤ 1 := by
    have := (le_div_iff₀ (by positivity)).1 h12.2
    linarith
  have hb2 : rep c.1.2 ≤ 1 / 400000 := by
    rw [le_div_iff₀ (by norm_num)]
    nlinarith [h12.1]
  have ha2 : rep c.2.1 ≤ 1 / (96 * ((n : ℝ) + 1)) := by
    have e : (1 : ℝ) / (32 * (3 * ((n : ℝ) + 1))) = 1 / (96 * ((n : ℝ) + 1)) := by ring
    linarith [h21.2]
  have hhalf : clockHalf (3 * (n + 1)) / 8 = 2 * (1 / (96 * ((n : ℝ) + 1))) := by
    unfold clockHalf
    rw [hKr]
    field_simp
    ring
  have h := lappedChainFlow_one_add_rest (r₀ := r₀) (ε := ε) hP hPP hSy hSyy hSn hSnn n z hz hL
    (m := 1700) (by norm_num) (a₁ := rep c.1.1) (b₀ := rep c.1.2) (a := rep c.2.1)
    (β₀ := rep c.2.2) (u := u)
    (by rw [abs_le]; constructor <;> linarith [h11.1, h11.2])
    h21.1.le hu (by rw [hhalf]; linarith)
    (by
      rw [abs_of_pos h12.1]
      norm_num
      linarith)
    (by
      rw [abs_of_pos h12.1]
      norm_num
      linarith)
    (by
      rw [abs_of_pos h12.1, abs_of_pos h22.1, hKr]
      push_cast
      nlinarith [h22.2])
  rw [AddCircle.coe_add, coe_rep, coe_rep, coe_rep, coe_rep] at h
  exact h

end Chain

/-! ### The narrow start of the inner clock is necessary for a uniformly running outer clock -/

section Necessary

variable {δ : ℝ}

/-- The window's shape has integral at most `3δ/2` over a lap. -/
theorem combMass_le (hδ0 : 0 < δ) (hδ : δ ≤ 1 / 2) : combMass δ ≤ 3 * δ / 2 := by
  have hc := (contDiff_arcWindow 0 (3 * δ / 4) (3 * δ / 8)).continuous
  have i1 := hc.intervalIntegrable (μ := volume) 0 (3 * δ / 4)
  have i2 := hc.intervalIntegrable (μ := volume) (3 * δ / 4) (1 - 3 * δ / 4)
  have i3 := hc.intervalIntegrable (μ := volume) (1 - 3 * δ / 4) 1
  have e1 : (∫ _x in (0 : ℝ)..(3 * δ / 4), (1 : ℝ)) = 3 * δ / 4 := by simp
  have e3 : (∫ _x in (1 - 3 * δ / 4 : ℝ)..1, (1 : ℝ)) = 3 * δ / 4 := by simp
  have h1 := intervalIntegral.integral_mono_on (by linarith : (0 : ℝ) ≤ 3 * δ / 4) i1
    (intervalIntegrable_const (c := (1 : ℝ))) fun x _ => arcWindow_le_one _ _ _ x
  have h3 := intervalIntegral.integral_mono_on (by linarith : (1 - 3 * δ / 4 : ℝ) ≤ 1) i3
    (intervalIntegrable_const (c := (1 : ℝ))) fun x _ => arcWindow_le_one _ _ _ x
  have h2 : (∫ x in (3 * δ / 4 : ℝ)..(1 - 3 * δ / 4), arcWindow 0 (3 * δ / 4) (3 * δ / 8) x)
      = 0 := by
    have he : ∀ x ∈ Set.uIcc (3 * δ / 4 : ℝ) (1 - 3 * δ / 4),
        arcWindow 0 (3 * δ / 4) (3 * δ / 8) x = (fun _ : ℝ => (0 : ℝ)) x := by
      intro x hx
      rw [Set.uIcc_of_le (by linarith)] at hx
      have hx0 : 0 ≤ x := by linarith [hx.1]
      exact arcWindow_eq_zero (by linarith) (by linarith) (by linarith)
        (by rw [sub_zero, abs_of_nonneg hx0]; exact hx.1)
        (by rw [sub_zero, abs_of_nonneg hx0]; exact hx.2)
    rw [intervalIntegral.integral_congr (μ := volume) he, intervalIntegral.integral_const]
    simp
  have a1 := intervalIntegral.integral_add_adjacent_intervals i1 i2
  have a2 := intervalIntegral.integral_add_adjacent_intervals (i1.trans i2) i3
  unfold combMass
  linarith

/-- ★★★ **A clock that runs uniformly under a window of integral `L` and half-width `δ` has a
small stage energy.** Let the clock's second angle follow the closed form of
`hamiltonianFlow_clockEnergy` with slope `1`, from a start where the stage energy has the value
`γ`. Then `|γ| · L < 3δ/2`. -/
theorem abs_mul_lt_of_uniform (hδ0 : 0 < δ) (hδ : δ ≤ 1 / 2) (c : ℝ) {L : ℝ} (hL : 0 ≤ L)
    (γ a₀ b₀ : ℝ)
    (hslope : ∀ r : ℝ, rampF_periodic.deriv_periodic.lift
      ((b₀ - γ * (combWindow δ c L (a₀ + 1 * r) - combWindow δ c L a₀) / 1 : ℝ) :
        AddCircle (1 : ℝ)) = 1) :
    |γ| * L < 3 * δ / 2 := by
  have h := abs_mul_window_lt rampF_periodic contDiff_rampF one_ne_zero
    (contDiff_combWindow δ c L).continuous γ a₀ b₀ hslope c (c + 1 / 2)
  have hm := combMass_pos hδ0 hδ
  have e1 : combWindow δ c L c = L / combMass δ := by
    unfold combWindow
    rw [arcWindow_eq_one (by linarith) (by linarith) (by linarith)
      (by rw [sub_self, abs_zero]; linarith), mul_one]
  have ehalf : |c + 1 / 2 - c| = 1 / 2 := by
    rw [show c + 1 / 2 - c = 1 / 2 by ring, abs_of_pos (by norm_num)]
  have e2 : combWindow δ c L (c + 1 / 2) = 0 :=
    combWindow_eq_zero_of_far hδ0 hδ c L (by rw [ehalf]; exact hδ) (by rw [ehalf]; linarith)
  rw [e1, e2, sub_zero, abs_one, abs_of_nonneg (div_nonneg hL hm.le)] at h
  have h4 : |γ| * L < combMass δ := by
    have h5 := mul_lt_mul_of_pos_right h hm
    rwa [mul_assoc, div_mul_cancel₀ _ hm.ne', one_mul] at h5
  linarith [combMass_le hδ0 hδ]

/-- ★★★ **The inner clock's start must be narrow if the outer clock is to run uniformly.** In
the machine of `K` stages a lapped stage has exposure `m` on the outer clock, and its energy
at a start with the inner window shut is the inner clock's second angle `b₀`
(`clockEnergy_shut`). If the outer clock's second angle follows the closed form with slope `1`
through that stage, then `|b₀| · m < 3/(4 K)`. -/
theorem inner_start_lt_of_uniform {K : ℕ} (hK : 0 < K) (j m : ℕ) (b₀ a₀ β₀ : ℝ)
    (hslope : ∀ r : ℝ, rampF_periodic.deriv_periodic.lift
      ((β₀ - b₀ * (combWindow (clockHalf K) (clockCtr K j) m (a₀ + 1 * r)
          - combWindow (clockHalf K) (clockCtr K j) m a₀) / 1 : ℝ) : AddCircle (1 : ℝ)) = 1) :
    |b₀| * m < 3 / (4 * K) := by
  have h := abs_mul_lt_of_uniform (clockHalf_pos hK) (clockHalf_le hK) (clockCtr K j)
    (Nat.cast_nonneg m) b₀ a₀ β₀ hslope
  have e : 3 * clockHalf K / 2 = 3 / (4 * (K : ℝ)) := by
    unfold clockHalf
    have : (K : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hK.ne'
    field_simp
    ring
  rwa [e] at h

end Necessary

end CSD.RecordLayer
