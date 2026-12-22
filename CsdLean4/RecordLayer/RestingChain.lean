/-
Copyright (c) 2026 Zayn Blore. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zayn Blore
-/
module

public import CsdLean4.RecordLayer.AutonomousRecordNetwork

/-!
# RecordLayer/RestingChain: the records stand for half of the lap, whatever the length

**TERM-SCOPE(Hamiltonian)** — this module uses the *restricted* sense of "Hamiltonian";
`specs/TERMS.md` records what is backed and what is not.

**Category:** 7-SigmaLayer (dynamical measurement). The author's programme "From physical
records to emergent spacetime", RS3 (autonomous record formation and apparatus reuse), the
acceptance criterion: persistence. BACKLOG #445. No new assumption.

In `AutonomousRecordNetwork.lean` the records of the chain stand for `1/(96 (n + 1))` of a lap
of the outer clock after the chain ends: the lap is cut into `3 (n + 1)` pieces, all of them
used. Here the lap is cut into twice as many pieces and the second half is left idle. The chain
is done at the time `1/2`, and from then to the time `1` nothing moves but the outer clock.

* `seqFlowK_rest_of` — the clock at rest on any stretch of the lap on which the windows of the
  stages that have an energy are shut.
* `seqStateK_congr_lt` — the arena's point after `j` stages depends on the first `j` stages.
* ★★★ `machineFlow_half_rest` — a machine of `2 K` stages whose last `K` have no energy and no
  duration: from clocks on arcs, at every time `t` with `1/2 ≤ t ≤ 1` the arena has gone through
  the `K` flows and the inner clock is where it started.
* `restStage`, `restDur`, `restingChainFlow`, ★★★ `restingChainFlow_rest` — the chain.
* `restClockStarts`, ★★ `volume_restClockStarts`, ★★★ `restingChain_autonomous` — **for every
  `n`: from every tower with ready second angles, every clock start in
  `restClockStarts (3 (n + 1))` and every `0 ≤ L ≤ 1`, at every time `t` with `1/2 ≤ t ≤ 1` the
  towers are at the chain of `n + 1` runs.**

## What is explicit

* **Persistence:** the records stand unchanged for the time `1/2`, half of the outer clock's
  lap, for every number of runs.
* **Price:** the outer clock has `6 (n + 1)` pieces, so its windows are twice as narrow and
  twice as high; the inner clock's second angle must start in `(0, 1/(800000 K)]`, half the
  width of `clockStarts K`. The volume of the clock starts is
  `(1/6) · (1/(800000 K)) · (1/(32 K)) · (1/32)`, `K = 3 (n + 1)`.
* The rest is as in `lappedChain_autonomous`: one energy, `n + 1` pointer tori, two clock tori,
  `1700` laps of the inner clock per stage.

## Exact scope

* **Half of the first lap.** At the time `1` the outer clock is back on its rest arc and the
  first window is about to open: in the second lap the chain runs again on the towers that hold
  the records. By `tower_ae_eq_of_eventually_eq` no energy of the arena could keep them for
  good.
* **Half is one choice.** With `K` active pieces out of `K'` the rest lasts `1 − K/K'` of the
  lap and the windows are `K'/K` times as high. Only `K' = 2 K` is built.
* **The arcs are sufficient**, as before.
* The detector's calibration (UA-24) is not used in this module. The weight is not derived.

## References

`RecordLayer/AutonomousRecordNetwork.lean` (`seqFlowK_rest`, `seqFlowK_add`,
`seqStateK_machine_at`, `clockEnergy_shut`, `slotCos_lt_of_near_far`, `lappedChain_autonomous`);
`RecordLayer/ClockedSequence.lean` (`seqFlowK_apply`, `combPiece`, `machineFlow`);
`RecordLayer/ClockedChain.lean` (`chainStage`, `seqStateK_chainStage`, `Ready2`);
`RecordLayer/LapCounter.lean` (`tower_ae_eq_of_eventually_eq`);
`specs/unified-record-spacetime-plan.md` (UA-24); `specs/BACKLOG.md` #445;
`specs/future-work.md`.
-/

@[expose] public section

noncomputable section

open Projectivization MeasureTheory Set Filter CSD.LF4 DifferentialForm
open scoped Manifold ContDiff LinearAlgebra.Projectivization Matrix.Norms.L2Operator Topology
open scoped Matrix ENNReal

namespace CSD.RecordLayer

section Sequence

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {S : Type*} [TopologicalSpace S] [ChartedSpace E S] [IsManifold 𝓘(ℝ, E) ∞ S]
  {β : DifferentialForm 𝓘(ℝ, E) S ∞ (Fin 2) ℝ}

variable [FiniteDimensional ℝ E] [CompactSpace S] [T2Space S]

/-- ★★ **The clock at rest on any stretch where the stages that have an energy are shut.** The
stages outside `act` have the energy `0`. If on the stretch `[a, a + T]` the clock's angle is at
distance between `7/8` of a half-piece and `1` less that from the centre of every stage of
`act`, the flow advances the clock's angle and moves nothing else. -/
theorem seqFlowK_rest_of (hβ : β.IsSymplectic) {K : ℕ} (hK : 0 < K) {G : ℕ → S → ℝ}
    (hG : ∀ j, ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, ℝ) ∞ (G j)) (L : ℕ → ℝ) (s : S) {b₀ : ℝ}
    (hb : |b₀| < 1 / 16) (act : Finset ℕ)
    (hact : ∀ i ∈ Finset.range K, i ∉ act → ∀ s', G i s' = 0) (a : ℝ) {T : ℝ} (hT : 0 ≤ T)
    (hfar : ∀ u ∈ Icc (0 : ℝ) T, ∀ i ∈ act, 7 * clockHalf K / 8 ≤ |a + u - clockCtr K i|
      ∧ |a + u - clockCtr K i| ≤ 1 - 7 * clockHalf K / 8) :
    seqFlowK hβ K hG L T (s, ((a : AddCircle (1 : ℝ)), (b₀ : AddCircle (1 : ℝ))))
      = (s, (((a + T : ℝ) : AddCircle (1 : ℝ)), (b₀ : AddCircle (1 : ℝ)))) := by
  have hh := clockHalf_pos hK
  have hle := clockHalf_le hK
  have h0 : ∀ x : ℝ, combWindow (clockHalf K) 0 0 x = 0 := fun x => by simp [combWindow]
  have hV : IsOpen (⋂ i ∈ act, combFar (S := S) (clockHalf K) (clockCtr K i)) :=
    isOpen_biInter_finset fun _ _ => isOpen_combFar _ _
  have hE : ∀ p ∈ ⋂ i ∈ act, combFar (S := S) (clockHalf K) (clockCtr K i),
      seqEnergyK K G L p
        = clockEnergy (fun _ : S => (0 : ℝ)) (combWindow_periodic (clockHalf K) 0 0)
          rampF_periodic p := by
    intro p hp
    show torusPotential rampF_periodic p.2
        + ∑ i ∈ Finset.range K,
          G i p.1 * torusWindow (combWindow_periodic (clockHalf K) (clockCtr K i) (L i)) p.2
      = torusPotential rampF_periodic p.2
        + (0 : ℝ) * torusWindow (combWindow_periodic (clockHalf K) 0 0) p.2
    rw [Finset.sum_eq_zero fun i hi => by
      by_cases hia : i ∈ act
      · rw [torusWindow_combWindow_eq_zero hh hle _ _ (Set.mem_iInter₂.mp hp i hia), mul_zero]
      · rw [hact i hi hia, zero_mul], zero_mul]
  have hpiece := combPiece hβ hh hle (contMDiff_seqEnergyK K hG L)
    (G := fun _ : S => (0 : ℝ)) contMDiff_const (c := 0) (L := 0) hV hE (M := 0) s (by simp)
    le_rfl (b₀ := b₀) (by simpa using hb) a hT
    (fun u hu s' b => Set.mem_iInter₂.mpr fun i hi => by
      show (slotCos_periodic (clockCtr K i)).lift (((a + u : ℝ)) : AddCircle (1 : ℝ)) < _
      rw [Function.Periodic.lift_coe]
      exact slotCos_lt_of_near_far hh hle (hfar u hu i hi).1 (hfar u hu i hi).2)
    (by simp [h0]) (h0 _) (h0 _)
  have hz : hβ.hamiltonianFlow (contMDiff_const (c := (0 : ℝ))) 0 s = s := by
    unfold IsSymplectic.hamiltonianFlow
    exact integralFlow_zero _ _
  rw [hz] at hpiece
  exact hpiece

/-- The arena's point after `j` stages depends on the first `j` stages only. -/
theorem seqStateK_congr_lt (hβ : β.IsSymplectic) {G G' : ℕ → S → ℝ}
    (hG : ∀ j, ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, ℝ) ∞ (G j))
    (hG' : ∀ j, ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, ℝ) ∞ (G' j)) {d d' : ℕ → ℝ} (s : S) {K : ℕ}
    (hGe : ∀ i < K, G' i = G i) (hde : ∀ i < K, d' i = d i) :
    ∀ j ≤ K, seqStateK hβ hG' d' s j = seqStateK hβ hG d s j
  | 0, _ => rfl
  | j + 1, hj => by
    have ih := seqStateK_congr_lt hβ hG hG' s hGe hde j (Nat.le_of_succ_le hj)
    show hβ.hamiltonianFlow (hG' j) (d' j) (seqStateK hβ hG' d' s j)
      = hβ.hamiltonianFlow (hG j) (d j) (seqStateK hβ hG d s j)
    rw [ih, hde j hj, hamiltonianFlow_congr hβ (hGe j hj) (hG' j) (hG j)]

/-- ★★★ **A machine with an idle half-lap.** `2 K` stages on the outer clock; the last `K` have
no energy, no duration and are not lapped. Under the budgets of `machineFlow_one` with `2 K`
in place of `K`, from an inner clock anywhere with `|a₁ − 1/4| ≤ 1/12` and an outer clock at
`a` with `0 ≤ a ≤ 1/(32 K)`: at every time `t` with `1/2 ≤ t ≤ 1` the arena has gone through the
`K` flows in order, the inner clock is exactly where it started, and the outer clock's angle is
`a + t`. -/
theorem machineFlow_half_rest (hβ : β.IsSymplectic) {K : ℕ} (hK : 0 < K) {G : ℕ → S → ℝ}
    (hG : ∀ j, ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, ℝ) ∞ (G j)) {d : ℕ → ℝ} {lapped : ℕ → Bool} {m : ℕ}
    (hm : m ≠ 0) {M B : ℕ → ℝ} (s : S) {a₁ b₀ a β₀ t : ℝ} (ha₁ : |a₁ - 1 / 4| ≤ 1 / 12)
    (hb16 : |b₀| ≤ 1 / 16) (ha : 0 ≤ a) (ha' : a ≤ clockHalf (2 * K) / 8) (ht : 1 / 2 ≤ t)
    (ht1 : t ≤ 1)
    (hG0 : ∀ i, K ≤ i → ∀ s', G i s' = 0) (hd0 : ∀ i, K ≤ i → d i = 0)
    (hl0 : ∀ i, K ≤ i → lapped i = false)
    (hdir : ∀ i < K, lapped i = false → |G i (seqStateK hβ hG d s i)| ≤ M i
      ∧ |β₀| + 6 * ((2 * K : ℕ) : ℝ) * d i * M i < 1 / 16 ∧ 0 ≤ d i)
    (hlap : ∀ i < K, lapped i = true → |G i (seqStateK hβ hG d s i)| ≤ B i
      ∧ |b₀| + 16 * (d i / m) * B i < 1 / 16 ∧ 0 ≤ d i)
    (hout : |β₀| + 6 * ((2 * K : ℕ) : ℝ) * m * |b₀| < 1 / 16) :
    machineFlow hβ (2 * K) hG d lapped m t
        ((s, ((a₁ : AddCircle (1 : ℝ)), (b₀ : AddCircle (1 : ℝ)))),
          ((a : AddCircle (1 : ℝ)), (β₀ : AddCircle (1 : ℝ))))
      = ((seqStateK hβ hG d s K, ((a₁ : AddCircle (1 : ℝ)), (b₀ : AddCircle (1 : ℝ)))),
          (((a + t : ℝ) : AddCircle (1 : ℝ)), (β₀ : AddCircle (1 : ℝ)))) := by
  have hK2 : 0 < 2 * K := by omega
  have hKr : (0 : ℝ) < K := Nat.cast_pos.mpr hK
  have hh := clockHalf_pos hK2
  have hhe : clockHalf (2 * K) = 1 / (4 * (K : ℝ)) := by
    unfold clockHalf
    push_cast
    ring
  have hKh : (K : ℝ) * clockHalf (2 * K) = 1 / 4 := by
    rw [hhe]
    field_simp
  have hβ16 : |β₀| < 1 / 16 := by
    have : 0 ≤ 6 * ((2 * K : ℕ) : ℝ) * m * |b₀| := by positivity
    linarith
  have hst := seqStateK_machine_at hβ hG hm s a₁ hlap
  -- the machine's energies of the idle stages vanish
  have hidle : ∀ i, K ≤ i → ∀ p : S × KTorus, machineEnergy G d lapped m i p = 0 := by
    intro i hi p
    simp [machineEnergy, hl0 i hi, hG0 i hi]
  have hidleD : ∀ i, K ≤ i → machineDur d lapped m i = 0 := by
    intro i hi
    simp [machineDur, hl0 i hi, hd0 i hi]
  -- half a lap: the `K` stages
  have hhalf := seqFlowK_apply (stepForm_isSymplectic hβ) hK2
    (fun i => contMDiff_machineEnergy hG d lapped m i) (L := machineDur d lapped m)
    (M := fun i => if i < K then (if lapped i then |b₀| else M i) else 0)
    (s, ((a₁ : AddCircle (1 : ℝ)), (b₀ : AddCircle (1 : ℝ)))) (b₀ := β₀)
    (fun i _ => by
      by_cases hiK : i < K
      · cases hl : lapped i
        · rw [show machineDur d lapped m i = d i by simp [machineDur, hl]]
          exact (hdir i hiK hl).2.2
        · rw [show machineDur d lapped m i = m by simp [machineDur, hl]]
          exact Nat.cast_nonneg m
      · rw [hidleD i (not_lt.1 hiK)])
    (fun i _ => by
      by_cases hiK : i < K
      · rw [hst i hiK.le]
        simp only [hiK, ↓reduceIte]
        cases hl : lapped i
        · rw [show machineEnergy G d lapped m i = fun p : S × KTorus => G i p.1 by
            simp [machineEnergy, hl]]
          simpa using (hdir i hiK hl).1
        · rw [show machineEnergy G d lapped m i
              = clockEnergy (G i) (lapWindow_periodic (d i / m)) rampF_periodic by
            simp [machineEnergy, hl], clockEnergy_shut _ _ _ ha₁ hb16]
          simp
      · rw [hidle i (not_lt.1 hiK)]
        simp [hiK])
    (fun i _ => by
      by_cases hiK : i < K
      · simp only [hiK, ↓reduceIte]
        cases hl : lapped i
        · rw [show machineDur d lapped m i = d i by simp [machineDur, hl]]
          simpa using (hdir i hiK hl).2.1
        · rw [show machineDur d lapped m i = m by simp [machineDur, hl]]
          simpa using hout
      · rw [hidleD i (not_lt.1 hiK)]
        simpa [hiK] using hβ16)
    K (by omega)
  rw [hst K le_rfl, show (K : ℝ) * (2 * clockHalf (2 * K)) = 1 / 2 by linarith] at hhalf
  -- the rest before the first window and after the last active one
  have hr1 := seqFlowK_rest (stepForm_isSymplectic hβ) hK2
    (fun i => contMDiff_machineEnergy hG d lapped m i) (machineDur d lapped m)
    (s, ((a₁ : AddCircle (1 : ℝ)), (b₀ : AddCircle (1 : ℝ)))) hβ16 (a := 0) (T := a) le_rfl ha
    (by linarith)
  have hr2 := seqFlowK_rest_of (stepForm_isSymplectic hβ) hK2
    (fun i => contMDiff_machineEnergy hG d lapped m i) (machineDur d lapped m)
    (seqStateK hβ hG d s K, ((a₁ : AddCircle (1 : ℝ)), (b₀ : AddCircle (1 : ℝ)))) hβ16
    (Finset.range K)
    (fun i _ hi p => hidle i (by simpa using hi) p) (1 / 2) (T := t + a - 1 / 2)
    (by linarith)
    (fun u hu i hi => by
      have hiK : (i : ℝ) + 1 ≤ K := by exact_mod_cast Finset.mem_range.mp hi
      have hi0 : (0 : ℝ) ≤ i := Nat.cast_nonneg i
      have hc1 : clockHalf (2 * K) ≤ clockCtr (2 * K) i := by
        unfold clockCtr
        nlinarith
      have hc2 : clockCtr (2 * K) i ≤ 1 / 2 - clockHalf (2 * K) := by
        unfold clockCtr
        nlinarith
      rw [abs_of_nonneg (by linarith [hu.1])]
      constructor <;> linarith [hu.1, hu.2])
  rw [zero_add] at hr1
  show seqFlowK (stepForm_isSymplectic hβ) (2 * K)
      (fun i => contMDiff_machineEnergy hG d lapped m i) (machineDur d lapped m) t _ = _
  rw [← hr1, ← seqFlowK_add, show t + a = (t + a - 1 / 2) + 1 / 2 by ring, seqFlowK_add, hhalf,
    hr2, show (1 / 2 + (t + a - 1 / 2) : ℝ) = a + t by ring]

end Sequence

section Chain

variable {N : ℕ} (r₀ : Equiv.Perm (Fin 3))
  (FP FSy FSn : Equiv.Perm (Fin 3) → Matrix (Fin (N + 1)) (Fin (N + 1)) ℂ) (L ε : ℝ)

/-- The chain's stages followed by stages with no energy. -/
def restStage (n i : ℕ) : Tower N n → ℝ :=
  if i < 3 * (n + 1) then chainStage r₀ FP FSy FSn L ε n i else fun _ => 0

theorem contMDiff_restStage (n i : ℕ) :
    ContMDiff 𝓘(ℝ, TModel N n) 𝓘(ℝ, ℝ) ∞ (restStage r₀ FP FSy FSn L ε n i) := by
  unfold restStage
  split_ifs
  · exact contMDiff_chainStage r₀ FP FSy FSn L ε n i
  · exact contMDiff_const

/-- The chain's durations followed by `0`. -/
def restDur (n i : ℕ) : ℝ := if i < 3 * (n + 1) then chainDur L i else 0

/-- **The chain with an idle half-lap**: the flow of the one energy that puts the `3 (n + 1)`
stages of the chain, each lapped `m` times on the inner clock, on the first half of the outer
clock's lap, and nothing on the second half. -/
def restingChainFlow (n m : ℕ) (t : ℝ) :
    (Tower N n × KTorus) × KTorus → (Tower N n × KTorus) × KTorus :=
  machineFlow (towerForm_isSymplectic N n) (2 * (3 * (n + 1)))
    (contMDiff_restStage r₀ FP FSy FSn L ε n) (restDur L n)
    (fun i => decide (i < 3 * (n + 1))) m t

variable {r₀ FP FSy FSn L ε}

/-- ★★★ **The chain of `n + 1` runs as one energy, with the records standing for half the
lap.** With `K = 3 (n + 1)` and the budgets `|b₀| + 32 π / m < 1/16`,
`|b₀| + 16 (L / m) (3/32) < 1/16` and `|β₀| + 12 K m |b₀| < 1/16`, from clocks on arcs: at every
time `t` with `1/2 ≤ t ≤ 1` the towers are at the chain with fixed energies. -/
theorem restingChainFlow_rest (hP : ∀ r, (FP r).IsHermitian)
    (hPP : ∀ r, FP r * FP r = FP r)
    (hSy : ∀ r, (FSy r).IsHermitian) (hSyy : ∀ r, FSy r * FSy r = 1)
    (hSn : ∀ r, (FSn r).IsHermitian) (hSnn : ∀ r, FSn r * FSn r = 1) (n : ℕ)
    (z : Tower N n) (hz : Ready2 n z) (hL : 0 ≤ L) {m : ℕ} (hm : m ≠ 0) {a₁ b₀ a β₀ t : ℝ}
    (ha₁ : |a₁ - 1 / 4| ≤ 1 / 12) (ha : 0 ≤ a)
    (ha' : a ≤ clockHalf (2 * (3 * (n + 1))) / 8) (ht : 1 / 2 ≤ t) (ht1 : t ≤ 1)
    (hb : |b₀| + 32 * (Real.pi / m) < 1 / 16)
    (hdet : |b₀| + 16 * (L / m) * (3 / 32) < 1 / 16)
    (hβ : |β₀| + 6 * ((2 * (3 * (n + 1)) : ℕ) : ℝ) * m * |b₀| < 1 / 16) :
    restingChainFlow r₀ FP FSy FSn L ε n m t
        ((z, ((a₁ : AddCircle (1 : ℝ)), (b₀ : AddCircle (1 : ℝ)))),
          ((a : AddCircle (1 : ℝ)), (β₀ : AddCircle (1 : ℝ))))
      = ((ctrlChain r₀ FP FSy FSn L ε n z,
          ((a₁ : AddCircle (1 : ℝ)), (b₀ : AddCircle (1 : ℝ)))),
          (((a + t : ℝ) : AddCircle (1 : ℝ)), (β₀ : AddCircle (1 : ℝ)))) := by
  have hπm : 0 ≤ Real.pi / m := div_nonneg Real.pi_pos.le (Nat.cast_nonneg m)
  have hcong := seqStateK_congr_lt (towerForm_isSymplectic N n)
    (contMDiff_chainStage r₀ FP FSy FSn L ε n) (contMDiff_restStage r₀ FP FSy FSn L ε n)
    (d := chainDur L) (d' := restDur L n) z (K := 3 * (n + 1))
    (fun i hi => by simp [restStage, hi]) (fun i hi => by simp [restDur, hi])
  have h := machineFlow_half_rest (towerForm_isSymplectic N n) (K := 3 * (n + 1)) (by omega)
    (contMDiff_restStage r₀ FP FSy FSn L ε n) (d := restDur L n)
    (lapped := fun i => decide (i < 3 * (n + 1))) hm (M := fun _ => 0)
    (B := fun i => if i % 3 = 0 then 3 / 32 else 2) z
    (b₀ := b₀) (β₀ := β₀) ha₁ (by linarith [abs_nonneg b₀]) ha ha' ht ht1
    (fun i hi s' => by simp [restStage, not_lt.2 hi])
    (fun i hi => by simp [restDur, not_lt.2 hi])
    (fun i hi => by simp [not_lt.2 hi])
    (fun i hi hl => by simp [hi] at hl)
    (fun i hi _ => by
      rw [hcong i hi.le, show restStage r₀ FP FSy FSn L ε n i = chainStage r₀ FP FSy FSn L ε n i
        by simp [restStage, hi], show restDur L n i = chainDur L i by simp [restDur, hi]]
      by_cases hi3 : i % 3 = 0
      · rw [chainDur_of_mod hi3]
        simp only [hi3, ↓reduceIte]
        exact ⟨abs_chainStage_det_le hP hPP n z hz i hi hi3, hdet, hL⟩
      · rw [chainDur_of_not_mod hi3]
        simp only [hi3, ↓reduceIte]
        exact ⟨abs_chainStage_le hSy hSyy hSn hSnn n i hi3 _, by linarith, Real.pi_pos.le⟩)
    hβ
  rw [hcong _ le_rfl, seqStateK_chainStage] at h
  exact h

/-- **The clock starts** for the chain with an idle half-lap: as `clockStarts K`, with the inner
clock's second angle in `(0, 1/(800000 K)]`. -/
def restClockStarts (K : ℕ) : Set (KTorus × KTorus) :=
  ((rep ⁻¹' Ioc (1 / 6 : ℝ) (1 / 3)) ×ˢ (rep ⁻¹' Ioc (0 : ℝ) (1 / (800000 * K))))
    ×ˢ ((rep ⁻¹' Ioc (0 : ℝ) (1 / (32 * K))) ×ˢ (rep ⁻¹' Ioc (0 : ℝ) (1 / 32)))

/-- ★★ **The volume of these clock starts**:
`(1/6) · (1/(800000 K)) · (1/(32 K)) · (1/32)`. -/
theorem volume_restClockStarts {K : ℕ} (hK : 0 < K) :
    (volume : Measure (KTorus × KTorus)) (restClockStarts K)
      = ENNReal.ofReal (1 / 6) * ENNReal.ofReal (1 / (800000 * K))
        * (ENNReal.ofReal (1 / (32 * K)) * ENNReal.ofReal (1 / 32)) := by
  have hK1 : (1 : ℝ) ≤ K := by exact_mod_cast hK
  have h1 : (1 : ℝ) / (800000 * K) ≤ 1 := by
    rw [div_le_one (by positivity)]
    linarith
  have h2 : (1 : ℝ) / (32 * K) ≤ 1 := by
    rw [div_le_one (by positivity)]
    linarith
  unfold restClockStarts
  rw [Measure.volume_eq_prod, Measure.prod_prod, Measure.volume_eq_prod, Measure.prod_prod,
    Measure.prod_prod, volume_repPreimage (by norm_num) (by norm_num) (by norm_num),
    volume_repPreimage le_rfl (by positivity) h1, volume_repPreimage le_rfl (by positivity) h2,
    volume_repPreimage le_rfl (by norm_num) (by norm_num)]
  norm_num

/-- ★★★ **Autonomous record histories whose records stand for half the lap.** For every `n`:
one energy on the arena with `n + 1` pointer tori and two clocks, `1700` laps of the inner clock
per stage, the outer clock's lap cut into `6 (n + 1)` pieces of which the second half is idle.
From every tower whose pointers' second angles are ready, every clock start in
`restClockStarts (3 (n + 1))` and every duration `0 ≤ L ≤ 1` of the detector, at every time `t`
with `1/2 ≤ t ≤ 1` the towers are at the chain of `n + 1` runs, the inner clock is where it
started, and the outer clock's first angle has advanced by `t`. -/
theorem restingChain_autonomous (hP : ∀ r, (FP r).IsHermitian)
    (hPP : ∀ r, FP r * FP r = FP r)
    (hSy : ∀ r, (FSy r).IsHermitian) (hSyy : ∀ r, FSy r * FSy r = 1)
    (hSn : ∀ r, (FSn r).IsHermitian) (hSnn : ∀ r, FSn r * FSn r = 1) (n : ℕ)
    (z : Tower N n) (hz : Ready2 n z) (hL : 0 ≤ L) (hL1 : L ≤ 1) {c : KTorus × KTorus}
    (hc : c ∈ restClockStarts (3 * (n + 1))) {t : ℝ} (ht : 1 / 2 ≤ t) (ht1 : t ≤ 1) :
    restingChainFlow r₀ FP FSy FSn L ε n 1700 t ((z, c.1), c.2)
      = ((ctrlChain r₀ FP FSy FSn L ε n z, c.1), (c.2.1 + (t : AddCircle (1 : ℝ)), c.2.2)) := by
  obtain ⟨⟨h11, h12⟩, h21, h22⟩ := hc
  simp only [mem_preimage, mem_Ioc] at h11 h12 h21 h22
  have hπ := Real.pi_lt_d2
  have hn : (0 : ℝ) < (n : ℝ) + 1 := by positivity
  have hKr : ((3 * (n + 1) : ℕ) : ℝ) = 3 * ((n : ℝ) + 1) := by push_cast; ring
  have hK2r : ((2 * (3 * (n + 1)) : ℕ) : ℝ) = 6 * ((n : ℝ) + 1) := by push_cast; ring
  rw [hKr] at h12 h21
  have hb1 : rep c.1.2 * (800000 * (3 * ((n : ℝ) + 1))) ≤ 1 := by
    have := (le_div_iff₀ (by positivity)).1 h12.2
    linarith
  have hb2 : rep c.1.2 ≤ 1 / 800000 := by
    rw [le_div_iff₀ (by norm_num)]
    nlinarith [h12.1]
  have hhalf : clockHalf (2 * (3 * (n + 1))) / 8 = 1 / (32 * (3 * ((n : ℝ) + 1))) := by
    unfold clockHalf
    rw [hK2r]
    field_simp
    ring
  have h := restingChainFlow_rest (r₀ := r₀) (ε := ε) hP hPP hSy hSyy hSn hSnn n z hz hL
    (m := 1700) (by norm_num) (a₁ := rep c.1.1) (b₀ := rep c.1.2) (a := rep c.2.1)
    (β₀ := rep c.2.2) (t := t)
    (by rw [abs_le]; constructor <;> linarith [h11.1, h11.2])
    h21.1.le (by rw [hhalf]; exact h21.2) ht ht1
    (by
      rw [abs_of_pos h12.1]
      norm_num
      linarith)
    (by
      rw [abs_of_pos h12.1]
      norm_num
      linarith)
    (by
      rw [abs_of_pos h12.1, abs_of_pos h22.1, hK2r]
      push_cast
      nlinarith [h22.2])
  rw [AddCircle.coe_add, coe_rep, coe_rep, coe_rep, coe_rep] at h
  exact h

end Chain

end CSD.RecordLayer
