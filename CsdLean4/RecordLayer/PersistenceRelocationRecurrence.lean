/-
Copyright (c) 2026 Zayn Blore. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zayn Blore
-/
module

public import CsdLean4.RecordLayer.RestingChain
public import CsdLean4.RecordLayer.LapCounter

/-!
# RecordLayer/PersistenceRelocationRecurrence: how long a record stands, and where

**TERM-SCOPE(Hamiltonian)** — this module uses the *restricted* sense of "Hamiltonian";
`specs/TERMS.md` records what is backed and what is not.

**Category:** 7-SigmaLayer (dynamical measurement). The author's programme "From physical
records to emergent spacetime", RS3 task 11: persistence, relocation and recurrence in one
statement. BACKLOG #445.

Three earlier results are about one question, how long a record stands:

* `restingChain_autonomous` (`RestingChain.lean`): the records of `n + 1` runs stand for half a
  lap of the outer clock;
* `tower_ae_eq_of_eventually_eq` (`LapCounter.lean`): no reading of the state keeps a new value
  for good, for almost every start;
* the resets and exchanges, which move a record from one place of the arena to another.

This module joins them.

**Relocation does not help against recurrence.** Let a map preserve a finite measure, and let
finitely many continuous readings of the state be given, the places where a record may be
held. For almost every start: if from some step on the value `y` is held at every step by at
least one of the places, the place being allowed to change from step to step, then one of the
places held `y` at the start (`ae_exists_eq_of_eventually_relocated`). So a record that is new,
held nowhere at the start, cannot be kept for good by moving it among finitely many places.

**The resting chain, one energy, one set of starts.** For the energy of `RestingChain.lean`
on the arena with `n + 1` pointer tori and two clock tori (`Tower N (n + 2)`):

* the starts from which the chain is proved, `restStarts`, have symplectic volume
  `mass · (1/32)ⁿ⁺¹ · (1/6) · (1/(800000 K)) · (1/(32 K)) · (1/32)`, `K = 3 (n + 1)`
  (`towerVolume_restStarts`);
* from every one of them the towers are at the chain at every time in `[1/2, 1]`;
* for almost every start, a value that some place among finitely many readings of the towers
  holds at every late lap was held by one of them at the start.

That is `resting_records_persist_not_for_good`. For one reading: where the chain changes the
reading, there are infinitely many laps at which the towers do not show the chain's value
(`resting_record_lost`). For one run and the pointer's record angle the chain does change it,
by `L (2 + ⟨P⟩)`, so for almost every ready start the record angle is off the chain's value at
infinitely many laps (`one_run_record_lost`).

## Main results

* ★★★ `ae_exists_eq_of_eventually_relocated`, `tower_ae_exists_eq_of_eventually_relocated`.
* `towerMu_ready2`, `restStarts`, ★★ `towerVolume_restStarts`, `towerVolume_restStarts_pos`.
* `measurePreserving_restingChainFlow`.
* ★★★ `resting_records_persist_not_for_good`, ★★ `resting_record_lost`.
* `coe_ne_zero_of_mem_Ioo`, `ctrlChain_zero_pointer_ne`, ★★ `one_run_record_lost`.

## Exact scope

* **Almost every start, and the laps `k`.** Nothing is said about a set of starts of volume
  `0`, and no bound on the lap at which the record is first off is given.
* **Finitely many places, each a continuous reading.** A family of places that grows with the
  time is not covered; on an arena with finitely many tori there are finitely many.
* **The persistence is the half lap of `RestingChain.lean`**, nothing longer.
* `resting_record_lost` needs the chain to change the reading. That is proved here for one run
  and the record angle only (`ctrlChain_zero_pointer_ne`); for `n + 1` runs it is a hypothesis.
* The factor exchange of `RelocationObstruction.lean` (`pointerBankSwap_not_flow_time_one`) is
  a statement about another arena and is not used here.
* The detector's calibration (UA-24) is assumed. The weight is not derived. No new assumption.

## References

`RecordLayer/RestingChain.lean` (`restingChainFlow`, `restingChain_autonomous`,
`restClockStarts`, `volume_restClockStarts`); `RecordLayer/LapCounter.lean`
(`ae_eq_of_eventually_eq`, `tower_ae_eq_of_eventually_eq`); `LF4/TowerVolume.lean`
(`towerVolume`, `towerMu`, `towerVolume_apply`, `measurePreserving_tower_hamiltonianFlow`,
`towerVolume_univ_ne_zero`); `RecordLayer/ClockedChain.lean` (`Ready2`);
`RecordLayer/RecordControlledChain.lean` (`ctrlChain`);
`RecordLayer/RepeatableBinaryMeasurement.lean` (`repeatProtocol_pointer`);
`RecordLayer/HamiltonianBinaryMeasurement.lean` (`binaryFlow_apply`, `rampF_deriv_lift`);
`RecordLayer/RelocationObstruction.lean`; `RecordLayer/RecordResourceBounds.lean` (the price of
a reset in carrier volume); `specs/unified-record-spacetime-plan.md` (UA-24);
`specs/BACKLOG.md` #445; `specs/future-work.md`.
-/

@[expose] public section

noncomputable section

open Projectivization MeasureTheory Set Filter CSD.LF4 DifferentialForm
open scoped Manifold ContDiff LinearAlgebra.Projectivization Matrix.Norms.L2Operator Topology
open scoped Matrix ENNReal

namespace CSD.RecordLayer

/-! ### Relocation among finitely many places does not beat recurrence -/

/-- ★★★ **A record kept for good by moving it among finitely many places was at one of them at
the start.** For a map that preserves a finite measure and finitely many continuous readings
`π j` of the state, almost every start `z` has this property: if from some step on the value
`y` is read at every step at some place, then `y` is read at `z` at some place. -/
theorem ae_exists_eq_of_eventually_relocated {X W ι : Type*} [TopologicalSpace X]
    [MeasurableSpace X] [SecondCountableTopology X] [OpensMeasurableSpace X]
    [TopologicalSpace W] [T1Space W] [Finite ι] {μ : Measure X} [IsFiniteMeasure μ]
    {F : X → X} (hF : MeasurePreserving F μ μ) {π : ι → X → W}
    (hπ : ∀ j, Continuous (π j)) :
    ∀ᵐ z ∂μ, ∀ y : W, (∀ᶠ n in atTop, ∃ j, π j (F^[n] z) = y) → ∃ j, y = π j z := by
  filter_upwards [hF.conservative.ae_frequently_mem_of_mem_nhds] with z hz y hy
  by_contra hne
  rw [not_exists] at hne
  have hU : (⋂ j, {p : X | π j p ≠ y}) ∈ 𝓝 z :=
    (isOpen_iInter_of_finite fun j => isOpen_ne.preimage (hπ j)).mem_nhds
      (mem_iInter.2 fun j h => hne j h.symm)
  obtain ⟨n, h1, j, h2⟩ := ((hz _ hU).and_eventually hy).exists
  exact mem_iInter.1 h1 j h2

/-- The same for the flow of any smooth energy of the arena with `n + 1` tori and any time
step. -/
theorem tower_ae_exists_eq_of_eventually_relocated {N n : ℕ} {H : Tower N n → ℝ}
    (hH : ContMDiff 𝓘(ℝ, TModel N n) 𝓘(ℝ, ℝ) ∞ H) (τ : ℝ) {W ι : Type*} [TopologicalSpace W]
    [T1Space W] [Finite ι] {π : ι → Tower N n → W} (hπ : ∀ j, Continuous (π j)) :
    ∀ᵐ z ∂towerVolume N n, ∀ y : W,
      (∀ᶠ k in atTop, ∃ j,
          π j (((towerForm_isSymplectic N n).hamiltonianFlow hH τ)^[k] z) = y)
        → ∃ j, y = π j z :=
  ae_exists_eq_of_eventually_relocated (measurePreserving_tower_hamiltonianFlow hH τ) hπ

/-! ### The starts of the resting chain and their volume -/

section Starts

variable {N : ℕ}

/-- The towers with every second angle ready have product measure `(1/32)ⁿ⁺¹`. -/
theorem towerMu_ready2 (p₀ : CPN (N + 1)) : ∀ n,
    towerMu N p₀ n {z : Tower N n | Ready2 n z} = ENNReal.ofReal (1 / 32) ^ (n + 1)
  | 0 => by
    have h : {z : Tower N 0 | Ready2 0 z}
        = ((Set.univ : Set (CPN (N + 1)))
          ×ˢ ((Set.univ : Set (AddCircle (1 : ℝ))) ×ˢ (rep ⁻¹' Ioc (0 : ℝ) (1 / 32))) :
            Set (KSigma (N + 1))) := by
      ext z
      show rep (z : KSigma (N + 1)).2.2 ∈ Ioc (0 : ℝ) (1 / 32) ↔ _
      exact ⟨fun h => ⟨mem_univ _, mem_univ _, h⟩, fun h => h.2.2⟩
    show kMuL p₀ _ = _
    rw [h, kMuL, Measure.prod_prod, Measure.volume_eq_prod, Measure.prod_prod, measure_univ,
      measure_univ, one_mul, one_mul, volume_repPreimage le_rfl (by norm_num) (by norm_num),
      sub_zero, pow_one]
  | n + 1 => by
    have h : {z : Tower N (n + 1) | Ready2 (n + 1) z}
        = (({z : Tower N n | Ready2 n z})
          ×ˢ ((Set.univ : Set (AddCircle (1 : ℝ))) ×ˢ (rep ⁻¹' Ioc (0 : ℝ) (1 / 32))) :
            Set (Tower N n × KTorus)) := by
      ext z
      show Ready2 n (z : Tower N n × KTorus).1
          ∧ rep (z : Tower N n × KTorus).2.2 ∈ Ioc (0 : ℝ) (1 / 32) ↔ _
      exact ⟨fun h => ⟨h.1, mem_univ _, h.2⟩, fun h => ⟨h.1, h.2.2⟩⟩
    show ((towerMu N p₀ n).prod (volume : Measure KTorus)) _ = _
    rw [h, Measure.prod_prod, towerMu_ready2 p₀ n, Measure.volume_eq_prod, Measure.prod_prod,
      measure_univ, one_mul, volume_repPreimage le_rfl (by norm_num) (by norm_num), sub_zero]
    exact (pow_succ _ _).symm

/-- **The starts from which the resting chain is proved**: every pointer's second angle ready
and the two clocks in `restClockStarts (3 (n + 1))`. -/
def restStarts (n : ℕ) : Set (Tower N (n + 2)) :=
  (({z : Tower N n | Ready2 n z} ×ˢ
      ((rep ⁻¹' Ioc (1 / 6 : ℝ) (1 / 3))
        ×ˢ (rep ⁻¹' Ioc (0 : ℝ) (1 / (800000 * (3 * (n + 1) : ℕ))))))
    ×ˢ ((rep ⁻¹' Ioc (0 : ℝ) (1 / (32 * (3 * (n + 1) : ℕ)))) ×ˢ (rep ⁻¹' Ioc (0 : ℝ) (1 / 32))) :
    Set ((Tower N n × KTorus) × KTorus))

theorem mem_restStarts {n : ℕ} {z : Tower N n} {c : KTorus × KTorus} :
    (((z, c.1), c.2) : (Tower N n × KTorus) × KTorus) ∈ restStarts (N := N) n
      ↔ Ready2 n z ∧ c ∈ restClockStarts (3 * (n + 1)) := by
  show ((Ready2 n z ∧ _ ∧ _) ∧ _ ∧ _) ↔ Ready2 n z ∧ ((_ ∧ _) ∧ _ ∧ _)
  tauto

/-- ★★ **The symplectic volume of the starts of the resting chain**: the mass of the arena
times `(1/32)ⁿ⁺¹` times the volume of the clock starts. -/
theorem towerVolume_restStarts (p₀ : CPN (N + 1)) (n : ℕ) :
    towerVolume N (n + 2) (restStarts n)
      = towerVolume N (n + 2) Set.univ
        * (ENNReal.ofReal (1 / 32) ^ (n + 1)
          * (volume : Measure (KTorus × KTorus)) (restClockStarts (3 * (n + 1)))) := by
  rw [towerVolume_apply N p₀]
  congr 1
  show (((towerMu N p₀ n).prod (volume : Measure KTorus)).prod (volume : Measure KTorus)) _ = _
  unfold restStarts restClockStarts
  rw [Measure.prod_prod, Measure.prod_prod, towerMu_ready2 p₀ n,
    Measure.volume_eq_prod (α := KTorus) (β := KTorus), Measure.prod_prod, mul_assoc]

/-- The starts of the resting chain have positive symplectic volume. -/
theorem towerVolume_restStarts_pos (n : ℕ) :
    0 < towerVolume N (n + 2) (restStarts n) := by
  have p₀ : CPN (N + 1) := Classical.arbitrary _
  have hK : (0 : ℝ) < ((3 * (n + 1) : ℕ) : ℝ) := by positivity
  rw [towerVolume_restStarts p₀ n, volume_restClockStarts (by omega)]
  refine ENNReal.mul_pos (towerVolume_univ_ne_zero N (n + 2)) (mul_ne_zero ?_ ?_)
  · exact pow_ne_zero _ (ENNReal.ofReal_pos.2 (by norm_num)).ne'
  · refine mul_ne_zero (mul_ne_zero ?_ ?_) (mul_ne_zero ?_ ?_)
    all_goals exact (ENNReal.ofReal_pos.2 (by positivity)).ne'

end Starts

/-! ### The resting chain: the records stand for half a lap and not for good -/

section Resting

variable {N : ℕ} (r₀ : Equiv.Perm (Fin 3))
  (FP FSy FSn : Equiv.Perm (Fin 3) → Matrix (Fin (N + 1)) (Fin (N + 1)) ℂ) (L ε : ℝ)

/-- The resting chain's flow preserves the symplectic volume of the arena with `n + 1` pointer
tori and two clock tori: it is the flow of one energy of that arena. -/
theorem measurePreserving_restingChainFlow (n m : ℕ) (t : ℝ) :
    MeasurePreserving
      (restingChainFlow r₀ FP FSy FSn L ε n m t : Tower N (n + 2) → Tower N (n + 2))
      (towerVolume N (n + 2)) (towerVolume N (n + 2)) :=
  measurePreserving_tower_hamiltonianFlow (N := N) (n := n + 2)
    (contMDiff_seqEnergyK (2 * (3 * (n + 1)))
      (fun i => contMDiff_machineEnergy (contMDiff_restStage r₀ FP FSy FSn L ε n)
        (restDur L n) (fun i => decide (i < 3 * (n + 1))) m i)
      (machineDur (restDur L n) (fun i => decide (i < 3 * (n + 1))) m)) t

variable {r₀ FP FSy FSn L ε}

/-- ★★★ **Persistence, relocation and recurrence for one energy.** For the resting chain of
`n + 1` runs with `1700` laps, `0 ≤ L ≤ 1`, and finitely many continuous readings `π j` of
the towers:

* the starts `restStarts n` have positive symplectic volume;
* from every one of them, at every time `t` with `1/2 ≤ t ≤ 1`, the towers are at the chain;
* for almost every start of the arena, a value `y` that is read at every late lap at some
  place, the place free to change from lap to lap, is read at the start at some place. -/
theorem resting_records_persist_not_for_good (hP : ∀ r, (FP r).IsHermitian)
    (hPP : ∀ r, FP r * FP r = FP r)
    (hSy : ∀ r, (FSy r).IsHermitian) (hSyy : ∀ r, FSy r * FSy r = 1)
    (hSn : ∀ r, (FSn r).IsHermitian) (hSnn : ∀ r, FSn r * FSn r = 1) (n : ℕ)
    (hL : 0 ≤ L) (hL1 : L ≤ 1) {W ι : Type*} [TopologicalSpace W] [T1Space W] [Finite ι]
    {π : ι → Tower N n → W} (hπ : ∀ j, Continuous (π j)) :
    0 < towerVolume N (n + 2) (restStarts n)
      ∧ (∀ (z : Tower N n) (c : KTorus × KTorus),
          (((z, c.1), c.2) : (Tower N n × KTorus) × KTorus) ∈ restStarts (N := N) n →
          ∀ t : ℝ, 1 / 2 ≤ t → t ≤ 1 →
            (restingChainFlow r₀ FP FSy FSn L ε n 1700 t ((z, c.1), c.2)).1.1
              = ctrlChain r₀ FP FSy FSn L ε n z)
      ∧ ∀ᵐ w ∂towerVolume N (n + 2), ∀ y : W,
          (∀ᶠ k in atTop, ∃ j,
              π j (((restingChainFlow r₀ FP FSy FSn L ε n 1700 1)^[k]
                (w : (Tower N n × KTorus) × KTorus)).1.1) = y)
            → ∃ j, y = π j (w : (Tower N n × KTorus) × KTorus).1.1 := by
  refine ⟨towerVolume_restStarts_pos n, fun z c hc t ht ht1 => ?_, ?_⟩
  · obtain ⟨hz, hc'⟩ := mem_restStarts.1 hc
    rw [restingChain_autonomous hP hPP hSy hSyy hSn hSnn n z hz hL hL1 hc' ht ht1]
  · have hc : ∀ j, Continuous fun w : (Tower N n × KTorus) × KTorus => π j w.1.1 :=
      fun j => (hπ j).comp (continuous_fst.comp continuous_fst)
    exact ae_exists_eq_of_eventually_relocated (X := Tower N (n + 2))
      (measurePreserving_restingChainFlow r₀ FP FSy FSn L ε n 1700 1) hc

/-- ★★ **A record that the chain writes does not stand for good.** For almost every start of
the arena: if the chain changes the reading `π` of the towers, then at infinitely many laps
the towers do not show the chain's value. -/
theorem resting_record_lost (n : ℕ) {W : Type*} [TopologicalSpace W] [T1Space W]
    {π : Tower N n → W} (hπ : Continuous π) :
    ∀ᵐ w ∂towerVolume N (n + 2),
      π (ctrlChain r₀ FP FSy FSn L ε n (w : (Tower N n × KTorus) × KTorus).1.1)
          ≠ π (w : (Tower N n × KTorus) × KTorus).1.1 →
        ∃ᶠ k in atTop,
          π (((restingChainFlow r₀ FP FSy FSn L ε n 1700 1)^[k]
              (w : (Tower N n × KTorus) × KTorus)).1.1)
            ≠ π (ctrlChain r₀ FP FSy FSn L ε n (w : (Tower N n × KTorus) × KTorus).1.1) := by
  have hc : Continuous fun w : (Tower N n × KTorus) × KTorus => π w.1.1 :=
    hπ.comp (continuous_fst.comp continuous_fst)
  filter_upwards [ae_eq_of_eventually_eq (X := Tower N (n + 2))
    (measurePreserving_restingChainFlow r₀ FP FSy FSn L ε n 1700 1) hc] with w hw hne hev
  exact hne (hw _ (hev.mono fun k hk => not_not.1 hk))

/-! ### One run: the record angle -/

/-- A real number strictly between `0` and `1` is not `0` on the circle. -/
theorem coe_ne_zero_of_mem_Ioo {a : ℝ} (h0 : 0 < a) (h1 : a < 1) :
    ((a : ℝ) : AddCircle (1 : ℝ)) ≠ 0 := by
  intro h
  obtain ⟨m, hm⟩ := (AddCircle.coe_eq_zero_iff (p := (1 : ℝ))).1 h
  rw [zsmul_eq_mul, mul_one] at hm
  have h0' : (0 : ℝ) < (m : ℝ) := hm ▸ h0
  have h1' : (m : ℝ) < 1 := hm ▸ h1
  have h2 : (0 : ℤ) < m := by exact_mod_cast h0'
  have h3 : m < 1 := by exact_mod_cast h1'
  omega

/-- **One run changes the record angle**: from a ready second angle and `0 < L < 1/4`, the
pointer's first angle after the run is not where it started. -/
theorem ctrlChain_zero_pointer_ne (hP : (FP r₀).IsHermitian) (hPP : FP r₀ * FP r₀ = FP r₀)
    (hSy : (FSy r₀).IsHermitian) (hSn : (FSn r₀).IsHermitian) (hL0 : 0 < L) (hL : L < 1 / 4)
    (z : Tower N 0) (hz : Ready2 0 z) :
    (ctrlChain r₀ FP FSy FSn L ε 0 z : KSigma (N + 1)).2.1 ≠ (z : KSigma (N + 1)).2.1 := by
  have h0 := expectation_nonneg_of_idempotent hP hPP (z : KSigma (N + 1)).1
  have h1 := expectation_le_one_of_idempotent hP hPP (z : KSigma (N + 1)).1
  have hz' : rep (z : KSigma (N + 1)).2.2 ∈ Ioc (0 : ℝ) (1 / 32) := hz
  have h := repeatProtocol_pointer (P := FP r₀) hSy hSn L ε (z : KSigma (N + 1)).1
    (z : KSigma (N + 1)).2
  rw [binaryFlow_apply hP rampF_periodic contDiff_rampF L, rampF_deriv_lift hz', one_mul] at h
  intro heq
  have h' : (z : KSigma (N + 1)).2.1
      + ((L * (2 + expectation (FP r₀) (z : KSigma (N + 1)).1) : ℝ) : AddCircle (1 : ℝ))
        = (z : KSigma (N + 1)).2.1 := h.symm.trans heq
  exact coe_ne_zero_of_mem_Ioo (by nlinarith) (by nlinarith) (add_eq_left.1 h')

/-- ★★ **One run: the record angle is off the chain's value at infinitely many laps**, for
almost every start with a ready pointer, `0 < L < 1/4`. -/
theorem one_run_record_lost (hP : (FP r₀).IsHermitian) (hPP : FP r₀ * FP r₀ = FP r₀)
    (hSy : (FSy r₀).IsHermitian) (hSn : (FSn r₀).IsHermitian) (hL0 : 0 < L)
    (hL : L < 1 / 4) :
    ∀ᵐ w ∂towerVolume N 2, Ready2 0 (w : (Tower N 0 × KTorus) × KTorus).1.1 →
      ∃ᶠ k in atTop,
        (((restingChainFlow r₀ FP FSy FSn L ε 0 1700 1)^[k]
            (w : (Tower N 0 × KTorus) × KTorus)).1.1 : KSigma (N + 1)).2.1
          ≠ (ctrlChain r₀ FP FSy FSn L ε 0 (w : (Tower N 0 × KTorus) × KTorus).1.1 :
              KSigma (N + 1)).2.1 := by
  have hπ : Continuous fun z : Tower N 0 => (z : KSigma (N + 1)).2.1 :=
    continuous_fst.comp (continuous_snd : Continuous fun z : KSigma (N + 1) => z.2)
  filter_upwards [resting_record_lost (r₀ := r₀) (FP := FP) (FSy := FSy) (FSn := FSn)
    (L := L) (ε := ε) 0 hπ] with w hw hr
  exact hw (ctrlChain_zero_pointer_ne hP hPP hSy hSn hL0 hL _ hr)

end Resting

end CSD.RecordLayer

end
