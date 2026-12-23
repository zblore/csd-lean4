/-
Copyright (c) 2026 Zayn Blore. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zayn Blore
-/
module

public import CsdLean4.RecordLayer.ReuseEnergies
public import CsdLean4.RecordLayer.AutonomousRecordNetwork

/-!
# RecordLayer/ReuseOnOneClock: every lap of one energy is a run of the reused pointer

**TERM-SCOPE(Hamiltonian)** — this module uses the *restricted* sense of "Hamiltonian";
`specs/TERMS.md` records what is backed and what is not.

**Category:** 7-SigmaLayer (dynamical measurement). The author's programme "From physical
records to emergent spacetime", RS3 (autonomous record formation and apparatus reuse), task 2.
BACKLOG #445. No new assumption.

`ReuseEnergies.lean` gives three energies of the arena, fixed in advance, whose flows in
sequence are a run of the reused pointer (`autoRun`). The same three serve every run. So they
can be put on one clock once, and every lap of the clock is a run.

* **The machine.** `reuseMachine M a₀ ε δ` is the flow of one energy on the arena with one
  pointer torus, an inner clock and an outer clock: the three stages on the outer clock, each
  with `10000` laps of the inner clock.
* **`n` laps are `n` runs, from every point of the arena** (`reuseMachine_laps`). The inner
  clock's first angle is within `1/12` of `1/4` and its second angle is at most `10⁻⁷` in size.
  The outer clock's first angle is `a ≥ 0` with `a + u ≤ 1/48` and its second angle is at most
  `1/32` in size. Then at the time `n + u` the arena is at `autoRun` applied `n` times, the
  inner clock is where it started, and the outer clock's first angle is `a + u`. The bounds on
  the clocks do not depend on `n`.
* **`n` laps are the history of `ReusedPointer.lean`** (`reuseMachine_history`), from a
  calibrated state and a pointer that realises the outcomes with the second margin.

## Main results

* `abs_rampF_le`, `reuseStage`, `contMDiff_reuseStage`, `abs_reuseStage_le`, `reuseDur`,
  `seqStateK_reuseStage`.
* `reuseMachine`, `reuseMachine_add`, ★★ `reuseMachine_one`, ★★★ `reuseMachine_laps`,
  ★★★ `reuseMachine_history`, ★★ `reuseMachine_threeQubit`.

## Exact scope

* **One pointer torus for every run, and no reset.** The pointer holds the count
  (`reusedFinal_mem`), the carrier holds the registers.
* **`reuseMachine_laps` is for every point of the arena and every `n`**: the three energies are
  bounded everywhere, so the clock's budgets hold whatever the arena does. What `autoRun` does
  is known only under the hypotheses of `autoRun_iterate`; that is `reuseMachine_history`.
* **The outcomes are not independent.** They are fixed by the pointer's first angle, as in
  `ResetChain.lean`; the count of `Yes` is within `1` of `n p`.
* **The clock starts are arcs of positive volume that do not shrink with `n`.** This is unlike
  the chain with a new torus for every run (`AutonomousRecordNetwork.lean`), where the outer
  clock has `3 (n + 1)` stages.
* **Whole laps, and a rest of `1/48` of a lap after each.** Between laps the windows open
  again: the records are replaced by those of the next run.
* The volume of the pointers that satisfy `autoHistory` is computed for one run only
  (`volume_autoHistory_one`).
* The detector's calibration (UA-24) is assumed in `reuseMachine_history`. The weight is not
  derived.

## References

`RecordLayer/ReuseEnergies.lean` (`autoRun`, `autoRun_iterate`, `reuseEnergy`,
`abs_reuseEnergy_le`); `RecordLayer/AutonomousRecordNetwork.lean` (`machineFlow_one_add_rest`,
`seqFlowK_rest`, `seqFlowK_add`); `RecordLayer/ClockedSequence.lean` (`machineFlow`,
`seqStateK`, `clockHalf`); `RecordLayer/ReusedPointer.lean` (`reusedFinal`,
`reusedHistory_yesCount`); `specs/unified-record-spacetime-plan.md` (UA-24);
`specs/BACKLOG.md` #445; `specs/future-work.md`.
-/

@[expose] public section

noncomputable section

open Projectivization MeasureTheory Set Filter CSD.LF4 Matrix.UnitaryGroup DifferentialForm
open scoped Manifold ContDiff LinearAlgebra.Projectivization Matrix.Norms.L2Operator Topology
open scoped Matrix ENNReal

namespace CSD.RecordLayer

/-! ### The three stages and their bounds -/

/-- The detector's ramp is at most `1/4` in size, everywhere. -/
theorem abs_rampF_le (x : ℝ) : |rampF x| ≤ 1 / 4 := by
  unfold rampF rampG
  have hb0 : 0 ≤ rampBump (Real.sin (2 * Real.pi * x)) := rampBump.nonneg
  have hb1 : rampBump (Real.sin (2 * Real.pi * x)) ≤ 1 := rampBump.le_one
  have ha : |Real.arcsin (Real.sin (2 * Real.pi * x))| ≤ Real.pi / 2 :=
    abs_le.mpr ⟨Real.neg_pi_div_two_le_arcsin _, Real.arcsin_le_pi_div_two _⟩
  rw [abs_div, abs_mul, abs_of_nonneg hb0, abs_of_pos (by positivity : (0 : ℝ) < 2 * Real.pi),
    div_le_iff₀ (by positivity)]
  nlinarith [abs_nonneg (Real.arcsin (Real.sin (2 * Real.pi * x))), Real.pi_pos]

/-- **The three stage energies of the reused pointer**: the detector of two digits `1`, the
exchange named by the register of `0`, the exchange named by the register of `1`. -/
def reuseStage (M : ℕ) (a₀ ε δ : ℝ) : ℕ → KSigma (7 + 1) → ℝ
  | 0 => coupledEnergy 0 (binaryB (bitProj weightTwo)) rampF_periodic
  | 1 => reuseEnergy (lowInd δ) M a₀ (gapCut M ε) 1
  | _ + 2 => reuseEnergy (highInd δ) M a₀ (gapCut M ε) (-1)

theorem contMDiff_reuseStage (M : ℕ) (a₀ ε δ : ℝ) :
    ∀ i, ContMDiff 𝓘(ℝ, ArenaModel 7) 𝓘(ℝ, ℝ) ∞ (reuseStage M a₀ ε δ i)
  | 0 => contMDiff_coupledEnergy 0 (binaryB (bitProj weightTwo)) rampF_periodic contDiff_rampF
  | 1 => contMDiff_reuseEnergy (contDiff_lowInd δ) M a₀ (gapCut M ε) 1
  | _ + 2 => contMDiff_reuseEnergy (contDiff_highInd δ) M a₀ (gapCut M ε) (-1)

/-- Every stage energy is at most `6` in size, at every point of the arena. -/
theorem abs_reuseStage_le (M : ℕ) (a₀ ε δ : ℝ) :
    ∀ (i : ℕ) (z : KSigma (7 + 1)), |reuseStage M a₀ ε δ i z| ≤ 6
  | 0, z => by
    show |coupledEnergy 0 (binaryB (bitProj weightTwo)) rampF_periodic (z.1, z.2)| ≤ 6
    rw [coupledEnergy_binaryB, lift_eq_rep, abs_mul]
    have h0 := expectation_nonneg_of_idempotent (bitProj_isHermitian (N := 7) weightTwo)
      (bitProj_mul_self _) z.1
    have h1 := expectation_le_one_of_idempotent (bitProj_isHermitian (N := 7) weightTwo)
      (bitProj_mul_self _) z.1
    have h2 := abs_rampF_le (rep z.2.2)
    rw [abs_of_nonneg (by linarith : (0 : ℝ) ≤ 2 + expectation (bitProj weightTwo) z.1)]
    nlinarith [abs_nonneg (rampF (rep z.2.2))]
  | 1, z => abs_reuseEnergy_le (lowInd_mem δ) M a₀ _ _ z
  | _ + 2, z => abs_reuseEnergy_le (highInd_mem δ) M a₀ _ _ z

/-- The durations of the three stages: `1/M` for the detector, `π` for each exchange. -/
def reuseDur (M : ℕ) : ℕ → ℝ
  | 0 => 1 / (M : ℝ)
  | _ + 1 => Real.pi

theorem reuseDur_mem (M : ℕ) : ∀ i, reuseDur M i ∈ Icc (0 : ℝ) 4
  | 0 => by
    refine ⟨by unfold reuseDur; positivity, ?_⟩
    show (1 : ℝ) / M ≤ 4
    rcases Nat.eq_zero_or_pos M with h | h
    · simp [h]
    · have : (1 : ℝ) ≤ M := by exact_mod_cast h
      rw [div_le_iff₀ (by linarith)]
      linarith
  | _ + 1 => ⟨Real.pi_pos.le, by show Real.pi ≤ 4; linarith [Real.pi_lt_four]⟩

/-- The three stages in sequence are the run with three fixed energies. -/
theorem seqStateK_reuseStage (M : ℕ) (a₀ ε δ : ℝ) (z : KSigma (7 + 1)) :
    seqStateK (arenaForm_isSymplectic 7) (contMDiff_reuseStage M a₀ ε δ) (reuseDur M) z 3
      = autoRun M a₀ ε δ z := rfl

/-! ### One energy, and every lap a run -/

/-- **The reused pointer on one clock**: the flow of the one energy, on the arena with an inner
clock and an outer clock, that puts the three stages on the outer clock, each with `10000` laps
of the inner clock. -/
def reuseMachine (M : ℕ) (a₀ ε δ t : ℝ) :
    (KSigma (7 + 1) × KTorus) × KTorus → (KSigma (7 + 1) × KTorus) × KTorus :=
  machineFlow (arenaForm_isSymplectic 7) 3 (contMDiff_reuseStage M a₀ ε δ) (reuseDur M)
    (fun _ => true) 10000 t

theorem reuseMachine_add (M : ℕ) (a₀ ε δ t u : ℝ) (p : (KSigma (7 + 1) × KTorus) × KTorus) :
    reuseMachine M a₀ ε δ (t + u) p = reuseMachine M a₀ ε δ t (reuseMachine M a₀ ε δ u p) :=
  seqFlowK_add (stepForm_isSymplectic (arenaForm_isSymplectic 7)) 3
    (fun i => contMDiff_machineEnergy (contMDiff_reuseStage M a₀ ε δ) (reuseDur M)
      (fun _ => true) 10000 i) (machineDur (reuseDur M) (fun _ => true) 10000) t u p

/-- ★★ **One lap is one run**, from every point of the arena, and the clocks are back where
they started. -/
theorem reuseMachine_one (M : ℕ) (a₀ ε δ : ℝ) {a₁ b₀ a β₀ : ℝ} (ha₁ : |a₁ - 1 / 4| ≤ 1 / 12)
    (hb : |b₀| ≤ 1 / 10000000) (hβ : |β₀| ≤ 1 / 32) (ha : 0 ≤ a) (ha' : a ≤ 1 / 48)
    (z : KSigma (7 + 1)) :
    reuseMachine M a₀ ε δ 1
        ((z, ((a₁ : AddCircle (1 : ℝ)), (b₀ : AddCircle (1 : ℝ)))),
          ((a : AddCircle (1 : ℝ)), (β₀ : AddCircle (1 : ℝ))))
      = ((autoRun M a₀ ε δ z, ((a₁ : AddCircle (1 : ℝ)), (b₀ : AddCircle (1 : ℝ)))),
          ((a : AddCircle (1 : ℝ)), (β₀ : AddCircle (1 : ℝ)))) := by
  have h := machineFlow_one_add_rest (arenaForm_isSymplectic 7) (K := 3) (by norm_num)
    (contMDiff_reuseStage M a₀ ε δ) (d := reuseDur M) (lapped := fun _ => true) (m := 10000)
    (by norm_num) (M := fun _ => 0) (B := fun _ => 6) z (a₁ := a₁) (b₀ := b₀) (a := a)
    (β₀ := β₀) (u := 0) ha₁ (by linarith) ha le_rfl
    (by unfold clockHalf; norm_num; linarith)
    (fun i _ hl => by simp at hl)
    (fun i _ _ => by
      have hd := reuseDur_mem M i
      refine ⟨abs_reuseStage_le M a₀ ε δ i _, ?_, hd.1⟩
      have h1 : reuseDur M i / ((10000 : ℕ) : ℝ) ≤ 4 / 10000 := by
        push_cast
        linarith [hd.2]
      have h2 : 0 ≤ reuseDur M i / ((10000 : ℕ) : ℝ) := div_nonneg hd.1 (by positivity)
      nlinarith [abs_nonneg b₀])
    (by push_cast; nlinarith [abs_nonneg b₀, abs_nonneg β₀])
  rw [add_zero, add_zero, seqStateK_reuseStage] at h
  exact h

/-- ★★★ **`n` laps of the one energy are `n` runs of the reused pointer**, from every point of
the arena. The inner clock's first angle is within `1/12` of `1/4`, its second angle is at most
`10⁻⁷` in size; the outer clock's first angle is `a ≥ 0` with `a + u ≤ 1/48`, its second angle
is at most `1/32` in size. At the time `n + u` the arena is at `autoRun` applied `n` times, the
inner clock is where it started, and the outer clock's first angle is `a + u`. -/
theorem reuseMachine_laps (M : ℕ) (a₀ ε δ : ℝ) {a₁ b₀ a β₀ u : ℝ}
    (ha₁ : |a₁ - 1 / 4| ≤ 1 / 12) (hb : |b₀| ≤ 1 / 10000000) (hβ : |β₀| ≤ 1 / 32) (ha : 0 ≤ a)
    (hu : 0 ≤ u) (hau : a + u ≤ 1 / 48) :
    ∀ (n : ℕ) (z : KSigma (7 + 1)),
      reuseMachine M a₀ ε δ (n + u)
          ((z, ((a₁ : AddCircle (1 : ℝ)), (b₀ : AddCircle (1 : ℝ)))),
            ((a : AddCircle (1 : ℝ)), (β₀ : AddCircle (1 : ℝ))))
        = (((autoRun M a₀ ε δ)^[n] z, ((a₁ : AddCircle (1 : ℝ)), (b₀ : AddCircle (1 : ℝ)))),
            (((a + u : ℝ) : AddCircle (1 : ℝ)), (β₀ : AddCircle (1 : ℝ))))
  | 0, z => by
    rw [Nat.cast_zero, zero_add]
    exact seqFlowK_rest (stepForm_isSymplectic (arenaForm_isSymplectic 7)) (K := 3)
      (by norm_num)
      (fun i => contMDiff_machineEnergy (contMDiff_reuseStage M a₀ ε δ) (reuseDur M)
        (fun _ => true) 10000 i) (machineDur (reuseDur M) (fun _ => true) 10000)
      (z, ((a₁ : AddCircle (1 : ℝ)), (b₀ : AddCircle (1 : ℝ))))
      (by linarith [abs_nonneg β₀]) ha hu (by unfold clockHalf; norm_num; linarith)
  | n + 1, z => by
    rw [show ((n + 1 : ℕ) : ℝ) + u = (n + u) + 1 by push_cast; ring, reuseMachine_add,
      reuseMachine_one M a₀ ε δ ha₁ hb hβ ha (by linarith) z,
      reuseMachine_laps M a₀ ε δ ha₁ hb hβ ha hu hau n (autoRun M a₀ ε δ z),
      Function.iterate_succ_apply]

/-- ★★★ **`n` laps of the one energy are the history of the reused pointer.** `L = 1/M`,
`M > 8`; a calibrated state with `δ < p < 1 − δ`; a pointer that realises the outcomes `b` from
the turn `a₀ + j L` with the second margin; the clocks as in `reuseMachine_laps`. At the time
`n + u` the carrier and the pointer are those of `n` runs of `ReusedPointer.lean`. -/
theorem reuseMachine_history {M : ℕ} (hM : 8 < M) {ε δ p : ℝ} (hε0 : 0 < ε) (hδ : 0 < δ)
    (hpδ : δ < p) (hp1 : p < 1 - δ) (a₀ : ℝ) {a₁ b₀ a β₀ u : ℝ}
    (ha₁ : |a₁ - 1 / 4| ≤ 1 / 12) (hb : |b₀| ≤ 1 / 10000000) (hβ : |β₀| ≤ 1 / 32) (ha : 0 ≤ a)
    (hu : 0 ≤ u) (hau : a + u ≤ 1 / 48) (n : ℕ) (j : ℤ) (s : ChainState) (q : KTorus)
    (b : Fin n → Bool) (h : ChainHolds ![p, 1, 0] s)
    (hb' : autoHistory (1 / (M : ℝ)) ε n (a₀ + j * (1 / (M : ℝ))) s q b) :
    reuseMachine M a₀ ε δ (n + u)
        (((s.2, q), ((a₁ : AddCircle (1 : ℝ)), (b₀ : AddCircle (1 : ℝ)))),
          ((a : AddCircle (1 : ℝ)), (β₀ : AddCircle (1 : ℝ))))
      = ((((reusedState (1 / (M : ℝ)) ε n (a₀ + j * (1 / (M : ℝ))) s q b).2,
            reusedFinal (1 / (M : ℝ)) ε n (a₀ + j * (1 / (M : ℝ))) s q b),
          ((a₁ : AddCircle (1 : ℝ)), (b₀ : AddCircle (1 : ℝ)))),
          (((a + u : ℝ) : AddCircle (1 : ℝ)), (β₀ : AddCircle (1 : ℝ)))) := by
  rw [reuseMachine_laps M a₀ ε δ ha₁ hb hβ ha hu hau n (s.2, q),
    autoRun_iterate hM hε0 hδ hpδ hp1 a₀ n j s q b h hb']

/-- ★★ **The three-qubit instance.** The carrier is the calibrated ray `regRay` of
`RepeatableBinaryInstance.lean` with the identity roles: the system holds `p`, the register `y`
holds `1`, the register `n` holds `0`. -/
theorem reuseMachine_threeQubit {M : ℕ} (hM : 8 < M) {ε δ p : ℝ} (hε0 : 0 < ε) (hδ : 0 < δ)
    (hpδ : δ < p) (hp1 : p < 1 - δ) (a₀ : ℝ) {a₁ b₀ a β₀ u : ℝ}
    (ha₁ : |a₁ - 1 / 4| ≤ 1 / 12) (hb : |b₀| ≤ 1 / 10000000) (hβ : |β₀| ≤ 1 / 32) (ha : 0 ≤ a)
    (hu : 0 ≤ u) (hau : a + u ≤ 1 / 48) (n : ℕ) (j : ℤ) (q : KTorus) (b : Fin n → Bool)
    (hb' : autoHistory (1 / (M : ℝ)) ε n (a₀ + j * (1 / (M : ℝ)))
      ((1 : Equiv.Perm (Fin 3)), regRay (hδ.trans hpδ).le (by linarith)) q b) :
    reuseMachine M a₀ ε δ (n + u)
        (((regRay (hδ.trans hpδ).le (by linarith), q),
            ((a₁ : AddCircle (1 : ℝ)), (b₀ : AddCircle (1 : ℝ)))),
          ((a : AddCircle (1 : ℝ)), (β₀ : AddCircle (1 : ℝ))))
      = ((((reusedState (1 / (M : ℝ)) ε n (a₀ + j * (1 / (M : ℝ)))
              ((1 : Equiv.Perm (Fin 3)), regRay (hδ.trans hpδ).le (by linarith)) q b).2,
            reusedFinal (1 / (M : ℝ)) ε n (a₀ + j * (1 / (M : ℝ)))
              ((1 : Equiv.Perm (Fin 3)), regRay (hδ.trans hpδ).le (by linarith)) q b),
          ((a₁ : AddCircle (1 : ℝ)), (b₀ : AddCircle (1 : ℝ)))),
          (((a + u : ℝ) : AddCircle (1 : ℝ)), (β₀ : AddCircle (1 : ℝ)))) :=
  reuseMachine_history hM hε0 hδ hpδ hp1 a₀ ha₁ hb hβ ha hu hau n j _ q b
    (chainCalibrated_regRay _ _) hb'

end CSD.RecordLayer
