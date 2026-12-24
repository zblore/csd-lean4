/-
Copyright (c) 2026 Zayn Blore. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zayn Blore
-/
module

public import CsdLean4.RecordLayer.TorusOneArenaOpenStarts

/-!
# The readings of the one arena tend to the rate `2J`

**Category:** 7-SigmaLayer (the record layer; the geometry half of records→spacetime).
BACKLOG #447 (S6 of `specs/operational-spacetime-architecture.md`: the limiting speed as a
limit), towards #298 and #446. No new assumption.

`torus_record_and_two_groups_open_starts` bounds each reading of the rate by a multiple of
`1/k`. Along any sequence of members of the family with `k → ∞` the readings therefore tend to
`2 · 2`, the rate `2J` of the carrier's cone.

* `tendsto_of_abs_sub_le_div` — a sequence within `c/(d k_n)` of `a`, `k_n → ∞`, tends to `a`;
* ★★★ `torus_one_arena_rates_tendsto` — **along any sequence with `k → ∞`: the detector's
  distance over either end of the record's window tends to `2J`; from any starts in the sets
  of `torus_record_and_two_groups_open_starts` there are tick counts, recorded facts of the
  runs, whose readings of the rate tend to `2J` — the resting pair, the resting clock at the
  detector and the moving pair along the motion, and the resting pair and the moving pair
  across it.**

## Exact scope

* **A limit of the bounds already proved**, by squeezing; nothing new is estimated.
* **The sets of starts shrink with `k`**, as in `torus_record_and_two_groups_open_starts`; the
  starts of the sequence are any members of those sets, one for each member of the family.
* **The reading windows are located in the flow time** (UA-7), one sequence of reading times
  for each clock.

References: `specs/BACKLOG.md` #447; `specs/operational-spacetime-architecture.md` (N4, N10,
N11; S6); `specs/unified-record-spacetime-plan.md` (UD-388, UD-389, UO-32);
`RecordLayer/TorusOneArenaOpenStarts.lean` (`torus_record_and_two_groups_open_starts`);
`RecordLayer/TorusConeRecord.lean` (`famConeWindow_rate`);
`RecordLayer/UnifiedTorusFamilyLimit.lean` (`torus_two_groups_family_tendsto`);
`specs/future-work.md`.
-/

@[expose] public section

noncomputable section

open CSD.SigmaLayer
open CSD.CV CSD.LF4 CSD.LF2 Projectivization Matrix.UnitaryGroup MeasureTheory NormedSpace Set
open Filter
open scoped Manifold ContDiff Matrix Matrix.Norms.L2Operator LinearAlgebra.Projectivization
open scoped Topology Kronecker RealInnerProductSpace

namespace CSD.RecordLayer

/-- A sequence within `c/(d k_n)` of `a`, with `k_n → ∞`, tends to `a`. -/
theorem tendsto_of_abs_sub_le_div {k : ℕ → ℕ} (hk : Tendsto k atTop atTop) {f : ℕ → ℝ}
    {a c d : ℝ} (hd : 0 < d) (h : ∀ n, |f n - a| ≤ c / (d * (k n : ℝ))) :
    Tendsto f atTop (𝓝 a) := by
  have hkR : Tendsto (fun n => d * ((k n : ℕ) : ℝ)) atTop atTop :=
    (tendsto_natCast_atTop_atTop.comp hk).const_mul_atTop hd
  have hz : Tendsto (fun n => c / (d * (k n : ℝ))) atTop (𝓝 0) := hkR.const_div_atTop c
  exact tendsto_iff_norm_sub_tendsto_zero.2 (squeeze_zero (fun n => norm_nonneg _)
    (fun n => by rw [Real.norm_eq_abs]; exact h n) hz)

set_option maxHeartbeats 1600000 in
set_option synthInstance.maxSize 4096 in
/-- ★★★ **The readings of the one arena tend to the rate `2J`.** Along any sequence of members of
the family with `k → ∞`: the detector's distance `24576 Q k` over either end of the record's
window tends to `2 · 2`; and from any starts `z n ∈ U₀`, `z' n ∈ U₁` of
`torus_record_and_two_groups_open_starts` and reading times in the clocks' windows there are
tick counts, recorded facts of those runs, such that distance over elapsed clock time tends to
`2 · 2` for the resting pair, the resting clock at the detector and the moving pair along the
motion, and for the resting pair and the moving pair across it. -/
theorem torus_one_arena_rates_tendsto {L Q k N : ℕ → ℕ} [∀ n, NeZero (L n)]
    (hk1 : ∀ n, 1 ≤ k n) (hk : Tendsto k atTop atTop) (hQ : ∀ n, 10 ^ 40 * k n ^ 8 ≤ Q n)
    (hL : ∀ n, L n = 65536 * Q n * k n) (e : ∀ n, OneIdx (L n) ≃ Fin (N n + 1))
    (q : ℕ → GenArena (Fin 1)) :
    Tendsto (fun n => 24576 * (Q n : ℝ) * (k n : ℝ)
          / ((6144 * (Q n : ℝ) * (k n : ℝ) - (Q n : ℝ)) * (1 - 1 / (1000 * (k n : ℝ))))) atTop (𝓝
              (2 * 2))
      ∧ Tendsto (fun n => 24576 * (Q n : ℝ) * (k n : ℝ)
          / (6144 * (Q n : ℝ) * (k n : ℝ) + 384 / 2875 * (Q n : ℝ) + 192 / 14375 * (Q n : ℝ)))
          atTop (𝓝 (2 * 2))
      ∧ (∀ (z : ∀ n, Tower (N n) 9), (∀ n, z n ∈ turnedStartSet (e n) (oneRay (hk1 n) (hQ n) (hL n)
          (q n)
            (Projectivization.mk ℂ (famVec (L n) (Q n) (k n) 0)
              (famVec_ne_zero (hk1 n) (hQ n) (hL n) 0))) 9
            (1 / (10 ^ 9 * (k n : ℝ))) (1 / (10 ^ 15 * (k n : ℝ) ^ 2))) →
          ∀ {tA tB tD sA sB : ℕ → ℝ},
          (∀ n, ((5120 : ℕ) : ℝ) * (Q n : ℝ) * (k n : ℝ) - ((5120 : ℕ) : ℝ) * (Q n : ℝ) * (k n : ℝ)
              / (46000 * (k n : ℝ)) ≤ tA n) →
          (∀ n, tA n ≤ ((5120 : ℕ) : ℝ) * (Q n : ℝ) * (k n : ℝ) + ((5120 : ℕ) : ℝ) * (Q n : ℝ) * (k
              n : ℝ) / (46000 * (k n : ℝ))) →
          (∀ n, ((5760 : ℕ) : ℝ) * (Q n : ℝ) * (k n : ℝ) - ((5760 : ℕ) : ℝ) * (Q n : ℝ) * (k n : ℝ)
              / (46000 * (k n : ℝ)) ≤ tB n) →
          (∀ n, tB n ≤ ((5760 : ℕ) : ℝ) * (Q n : ℝ) * (k n : ℝ) + ((5760 : ℕ) : ℝ) * (Q n : ℝ) * (k
              n : ℝ) / (46000 * (k n : ℝ))) →
          (∀ n, ((6144 : ℕ) : ℝ) * (Q n : ℝ) * (k n : ℝ) - ((6144 : ℕ) : ℝ) * (Q n : ℝ) * (k n : ℝ)
              / (46000 * (k n : ℝ)) ≤ tD n) →
          (∀ n, tD n ≤ ((6144 : ℕ) : ℝ) * (Q n : ℝ) * (k n : ℝ) + ((6144 : ℕ) : ℝ) * (Q n : ℝ) * (k
              n : ℝ) / (46000 * (k n : ℝ))) →
          (∀ n, ((5120 : ℕ) : ℝ) * (Q n : ℝ) * (k n : ℝ) - ((5120 : ℕ) : ℝ) * (Q n : ℝ) * (k n : ℝ)
              / (((32000 : ℕ) : ℝ) * (k n : ℝ)) ≤ sA n) →
          (∀ n, sA n ≤ ((5120 : ℕ) : ℝ) * (Q n : ℝ) * (k n : ℝ) + ((5120 : ℕ) : ℝ) * (Q n : ℝ) * (k
              n : ℝ) / (((32000 : ℕ) : ℝ) * (k n : ℝ))) →
          (∀ n, ((5760 : ℕ) : ℝ) * (Q n : ℝ) * (k n : ℝ) - ((5760 : ℕ) : ℝ) * (Q n : ℝ) * (k n : ℝ)
              / (((32000 : ℕ) : ℝ) * (k n : ℝ)) ≤ sB n) →
          (∀ n, sB n ≤ ((5760 : ℕ) : ℝ) * (Q n : ℝ) * (k n : ℝ) + ((5760 : ℕ) : ℝ) * (Q n : ℝ) * (k
              n : ℝ) / (((32000 : ℕ) : ℝ) * (k n : ℝ))) →
          ∃ MA MB MD NA NB : ℕ → ℕ,
            (∀ n, z n ∈ (oneReadout (L n) (Q n) (k n) (e n)).semantics.event
                (TickReadout.startFact (1 : Fin 10) (tA n) (MA n))
              ∧ z n ∈ (oneReadout (L n) (Q n) (k n) (e n)).semantics.event
                (TickReadout.startFact (2 : Fin 10) (tB n) (MB n))
              ∧ z n ∈ (oneReadout (L n) (Q n) (k n) (e n)).semantics.event
                (TickReadout.startFact (3 : Fin 10) (tD n) (MD n))
              ∧ z n ∈ (oneReadout (L n) (Q n) (k n) (e n)).semantics.event
                (TickReadout.startFact (6 : Fin 10) (sA n) (NA n))
              ∧ z n ∈ (oneReadout (L n) (Q n) (k n) (e n)).semantics.event
                (TickReadout.startFact (7 : Fin 10) (sB n) (NB n)))
            ∧ Tendsto (fun n => 2560 * (Q n : ℝ) * (k n : ℝ)
                / ((MB n : ℝ) * (2 * Real.pi / (50 / (Q n : ℝ))) - (MA n : ℝ) * (2 * Real.pi / (50
                    / (Q n : ℝ)))))
              atTop (𝓝 (2 * 2))
            ∧ Tendsto (fun n => 24576 * (Q n : ℝ) * (k n : ℝ) / ((MD n : ℝ) * (2 * Real.pi / (50 /
                (Q n : ℝ)))))
              atTop (𝓝 (2 * 2))
            ∧ Tendsto (fun n => 1280 * (Q n : ℝ) * (k n : ℝ)
                / ((movReading ((Q n : ℝ) * (k n : ℝ)) ((NB n : ℝ) * (2 * Real.pi / (16 / (Q n :
                    ℝ)))) 9
                  - movReading ((Q n : ℝ) * (k n : ℝ)) ((NA n : ℝ) * (2 * Real.pi / (16 / (Q n :
                      ℝ)))) 8) / 4))
              atTop (𝓝 (2 * 2)))
      ∧ (∀ (z' : ∀ n, Tower (N n) 9), (∀ n, z' n ∈ turnedStartSet (e n) (oneRay (hk1 n) (hQ n) (hL
          n) (q n)
            (Projectivization.mk ℂ (famVec (L n) (Q n) (k n) 1)
              (famVec_ne_zero (hk1 n) (hQ n) (hL n) 1))) 9
            (1 / (10 ^ 9 * (k n : ℝ))) (1 / (10 ^ 15 * (k n : ℝ) ^ 2))) →
          ∀ {tA tB sA sB : ℕ → ℝ},
          (∀ n, ((5120 : ℕ) : ℝ) * (Q n : ℝ) * (k n : ℝ) - ((5120 : ℕ) : ℝ) * (Q n : ℝ) * (k n : ℝ)
              / (46000 * (k n : ℝ)) ≤ tA n) →
          (∀ n, tA n ≤ ((5120 : ℕ) : ℝ) * (Q n : ℝ) * (k n : ℝ) + ((5120 : ℕ) : ℝ) * (Q n : ℝ) * (k
              n : ℝ) / (46000 * (k n : ℝ))) →
          (∀ n, ((5760 : ℕ) : ℝ) * (Q n : ℝ) * (k n : ℝ) - ((5760 : ℕ) : ℝ) * (Q n : ℝ) * (k n : ℝ)
              / (46000 * (k n : ℝ)) ≤ tB n) →
          (∀ n, tB n ≤ ((5760 : ℕ) : ℝ) * (Q n : ℝ) * (k n : ℝ) + ((5760 : ℕ) : ℝ) * (Q n : ℝ) * (k
              n : ℝ) / (46000 * (k n : ℝ))) →
          (∀ n, ((5120 : ℕ) : ℝ) * (Q n : ℝ) * (k n : ℝ) - ((5120 : ℕ) : ℝ) * (Q n : ℝ) * (k n : ℝ)
              / (((64000 : ℕ) : ℝ) * (k n : ℝ)) ≤ sA n) →
          (∀ n, sA n ≤ ((5120 : ℕ) : ℝ) * (Q n : ℝ) * (k n : ℝ) + ((5120 : ℕ) : ℝ) * (Q n : ℝ) * (k
              n : ℝ) / (((64000 : ℕ) : ℝ) * (k n : ℝ))) →
          (∀ n, ((5760 : ℕ) : ℝ) * (Q n : ℝ) * (k n : ℝ) - ((5760 : ℕ) : ℝ) * (Q n : ℝ) * (k n : ℝ)
              / (((64000 : ℕ) : ℝ) * (k n : ℝ)) ≤ sB n) →
          (∀ n, sB n ≤ ((5760 : ℕ) : ℝ) * (Q n : ℝ) * (k n : ℝ) + ((5760 : ℕ) : ℝ) * (Q n : ℝ) * (k
              n : ℝ) / (((64000 : ℕ) : ℝ) * (k n : ℝ))) →
          ∃ MA MB NA NB : ℕ → ℕ,
            (∀ n, z' n ∈ (oneReadout (L n) (Q n) (k n) (e n)).semantics.event
                (TickReadout.startFact (4 : Fin 10) (tA n) (MA n))
              ∧ z' n ∈ (oneReadout (L n) (Q n) (k n) (e n)).semantics.event
                (TickReadout.startFact (5 : Fin 10) (tB n) (MB n))
              ∧ z' n ∈ (oneReadout (L n) (Q n) (k n) (e n)).semantics.event
                (TickReadout.startFact (8 : Fin 10) (sA n) (NA n))
              ∧ z' n ∈ (oneReadout (L n) (Q n) (k n) (e n)).semantics.event
                (TickReadout.startFact (9 : Fin 10) (sB n) (NB n)))
            ∧ Tendsto (fun n => 2560 * (Q n : ℝ) * (k n : ℝ)
                / ((MB n : ℝ) * (2 * Real.pi / (50 / (Q n : ℝ))) - (MA n : ℝ) * (2 * Real.pi / (50
                    / (Q n : ℝ)))))
              atTop (𝓝 (2 * 2))
            ∧ Tendsto (fun n => 3200 * (Q n : ℝ) * (k n : ℝ)
                / ((movReading ((Q n : ℝ) * (k n : ℝ)) ((NB n : ℝ) * (2 * Real.pi / (16 / (Q n :
                    ℝ)))) (-(27 / 2))
                  - movReading ((Q n : ℝ) * (k n : ℝ)) ((NA n : ℝ) * (2 * Real.pi / (16 / (Q n :
                      ℝ)))) (-12)) / 4))
              atTop (𝓝 (2 * 2))) := by
  have hQ1 : ∀ n, 1 ≤ Q n := fun n => by
    have : 1 ≤ 10 ^ 40 * k n ^ 8 :=
      Nat.one_le_iff_ne_zero.2 (by have := hk1 n; positivity)
    have := hQ n
    omega
  refine ⟨tendsto_of_abs_sub_le_div hk (by norm_num)
      (fun n => (famConeWindow_rate (hk1 n) (hQ1 n)).1),
    tendsto_of_abs_sub_le_div hk (by norm_num)
      (fun n => (famConeWindow_rate (hk1 n) (hQ1 n)).2), ?_, ?_⟩
  · intro z hz tA tB tD sA sB a1 a2 b1 b2 d1 d2 c1 c2 f1 f2
    have H := fun n => (torus_record_and_two_groups_open_starts (hk1 n) (hQ n) (hL n) (e n)
      (q n)).2.2.2.1 (z n) (hz n) (a1 n) (a2 n) (b1 n) (b2 n) (d1 n) (d2 n) (c1 n) (c2 n)
      (f1 n) (f2 n)
    choose MA MB MD NA NB hf using H
    exact ⟨MA, MB, MD, NA, NB,
      fun n => ⟨(hf n).1, (hf n).2.1, (hf n).2.2.1, (hf n).2.2.2.1, (hf n).2.2.2.2.1⟩,
      tendsto_of_abs_sub_le_div hk (by norm_num) (fun n => (hf n).2.2.2.2.2.1),
      tendsto_of_abs_sub_le_div hk (by norm_num) (fun n => (hf n).2.2.2.2.2.2.1),
      tendsto_of_abs_sub_le_div hk (by norm_num) (fun n => (hf n).2.2.2.2.2.2.2)⟩
  · intro z' hz tA tB sA sB a1 a2 b1 b2 c1 c2 f1 f2
    have H := fun n => (torus_record_and_two_groups_open_starts (hk1 n) (hQ n) (hL n) (e n)
      (q n)).2.2.2.2 (z' n) (hz n) (a1 n) (a2 n) (b1 n) (b2 n) (c1 n) (c2 n) (f1 n) (f2 n)
    choose MA MB NA NB hf using H
    exact ⟨MA, MB, NA, NB,
      fun n => ⟨(hf n).1, (hf n).2.1, (hf n).2.2.1, (hf n).2.2.2.1⟩,
      tendsto_of_abs_sub_le_div hk (by norm_num) (fun n => (hf n).2.2.2.2.1),
      tendsto_of_abs_sub_le_div hk (by norm_num) (fun n => (hf n).2.2.2.2.2)⟩

end CSD.RecordLayer

end
