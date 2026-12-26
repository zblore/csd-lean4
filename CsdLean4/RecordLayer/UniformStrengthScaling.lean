/-
Copyright (c) 2026 Zayn Blore. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zayn Blore
-/
module

public import CsdLean4.RecordLayer.UnifiedPentaRun
public import CsdLean4.RecordLayer.UnifiedDiracClockTicks

/-!
# A common factor on every strength is a change of the unit of time

**Category:** 7-SigmaLayer (the record layer). BACKLOG #447, RS11, tasks 1, 2 and 3, owed item
(b) of block (29); the architecture is `specs/operational-spacetime-architecture.md` §8
(nodes C1, C2, C3). No assumption.

What a local change of the configuration does to clocks and signals has two parts. One is
already in the corpus: two members whose matrices differ on a set of sites `Y` give
readings on a set `X` that differ only once the cone from `Y` reaches `X`
(`abs_arenaObs_flow_sub_flow_graph_le`, #439). The other is here: the one change that is
not physical. Multiplying every strength of a member (its matrix and its pointers'
couplings) by one factor `c > 0` multiplies every clock rate and every signal speed by `c`,
and nothing else changes: the scaled member at the flow time `t` is the unscaled member at
`c t`.

* `real_smul_isHermitian`;
* ★★ `idxFreeU_real_smul`, `arenaKick_idxFreeU_real_smul` — the carrier of the scaled matrix
  at `t` is the carrier of the unscaled matrix at `c t`;
* ★★ `freeShift_real_smul` — a pointer with the scaled coupling on the scaled carrier is, at
  `t`, where the unscaled pointer is at `c t`;
* ★★ `hasTicks_time_scale`, ★★★ `isTickCount_time_scale` — **a history run `c` times as fast
  has at `T` the tick count the original has at `c T`.**

## Exact scope

* **A common factor only.** A factor that varies from site to site is not a change of the
  unit of time of one member: it changes the matrix by more than a multiple. What it does to
  a clock inside the changed region is not computed; outside, it is bounded by the cone
  estimate above. A member of the family with site-dependent parameters and proved clock
  rates is not built.
* **With `rate_chain_closed` (UD-472)**: observers who each see every strength scaled by
  their own factor have clocks that differ by a field of rates, which has no holonomy. This
  is the precise sense in which such a variation is a choice of units.
* The pointers' statement is for the displacement `freeShift` on the fibre where the
  profiles vanish, the form in which the corpus's readings are proved.

References: `specs/future-work.md` (records to spacetime); `specs/BACKLOG.md` #447, #439;
`specs/operational-spacetime-architecture.md` (§8, C1 to C3);
`specs/unified-record-spacetime-plan.md` (UD-472, UD-475);
`RecordLayer/UnifiedPentaRun.lean` (`freeShift`); `RecordLayer/UnifiedDiracClock.lean`
(`idxFreeU`); `RecordLayer/UnifiedDiracClockTicks.lean` (`HasTicks`, `IsTickCount`);
`RecordLayer/GraphCone.lean` (`abs_arenaObs_flow_sub_flow_graph_le`);
`RecordLayer/RecordHolonomy.lean` (`rate_chain_closed`).
-/

@[expose] public section

noncomputable section

open CSD.CV CSD.LF4 MeasureTheory NormedSpace
open scoped Matrix.Norms.L2Operator

namespace CSD.RecordLayer

section Scaling

variable {ν : Type*} [Fintype ν] [DecidableEq ν] {H : Matrix ν ν ℂ}

omit [Fintype ν] [DecidableEq ν] in
/-- A real multiple of a Hermitian matrix is Hermitian. -/
theorem real_smul_isHermitian (hH : H.IsHermitian) (c : ℝ) :
    (((c : ℝ) : ℂ) • H).IsHermitian :=
  hH.smul (isSelfAdjoint_iff.2 (by rw [Complex.star_def, Complex.conj_ofReal]))

/-- ★★ **The scaled matrix's propagator at `t` is the unscaled one's at `c t`.** -/
theorem idxFreeU_real_smul (hH : H.IsHermitian) (c t : ℝ) :
    idxFreeU (real_smul_isHermitian hH c) t = idxFreeU hH (c * t) := by
  apply Subtype.ext
  rw [idxFreeU_val, idxFreeU_val]
  congr 1
  ext i j
  simp only [Matrix.smul_apply, Complex.real_smul, smul_eq_mul]
  push_cast
  ring

theorem arenaKick_idxFreeU_real_smul (hH : H.IsHermitian) (c t : ℝ) (p : GenArena ν) :
    arenaKick (idxFreeU (real_smul_isHermitian hH c) t) p
      = arenaKick (idxFreeU hH (c * t)) p := by
  rw [idxFreeU_real_smul]

/-- ★★ **The scaled pointer at `t` is where the unscaled pointer is at `c t`.** -/
theorem freeShift_real_smul (hH : H.IsHermitian) (G : Matrix ν ν ℂ) (z : ℝ) (p : GenArena ν)
    {c : ℝ} (hc : c ≠ 0) (t : ℝ) :
    freeShift (real_smul_isHermitian hH c) G (c * z) p t = freeShift hH G z p (c * t) := by
  unfold freeShift
  have e : ∀ u : ℝ, arenaObs G (arenaKick (idxFreeU (real_smul_isHermitian hH c) u) p)
      = (fun s => arenaObs G (arenaKick (idxFreeU hH s) p)) (c * u) := fun u => by
    rw [idxFreeU_real_smul]
  rw [intervalIntegral.integral_congr (fun u _ => e u),
    intervalIntegral.integral_comp_mul_left (a := 0) (b := t)
      (fun s => arenaObs G (arenaKick (idxFreeU hH s) p)) hc, mul_zero, smul_eq_mul]
  field_simp

end Scaling

section Ticks

variable {X : Type*} {rest disp : Set X} {γ : ℝ → X}

/-- ★★ **Ticks of a history run `c` times as fast.** -/
theorem hasTicks_time_scale {c : ℝ} (hc : 0 < c) (T : ℝ) (n : ℕ) :
    HasTicks rest disp (fun t => γ (c * t)) T n ↔ HasTicks rest disp γ (c * T) n := by
  constructor
  · rintro ⟨a, b, h1, h2⟩
    refine ⟨fun i => c * a i, fun i => c * b i, fun i hi => ?_, fun i hi => ?_⟩
    · obtain ⟨h0, hab, hbT, hr, hd⟩ := h1 i hi
      exact ⟨mul_nonneg hc.le h0, mul_lt_mul_of_pos_left hab hc,
        mul_le_mul_of_nonneg_left hbT hc.le, hr, hd⟩
    · exact mul_lt_mul_of_pos_left (h2 i hi) hc
  · rintro ⟨a, b, h1, h2⟩
    refine ⟨fun i => a i / c, fun i => b i / c, fun i hi => ?_, fun i hi => ?_⟩
    · obtain ⟨h0, hab, hbT, hr, hd⟩ := h1 i hi
      refine ⟨div_nonneg h0 hc.le, div_lt_div_of_pos_right hab hc, ?_, ?_, ?_⟩
      · rw [div_le_iff₀ hc]
        linarith [mul_comm c T]
      · show γ (c * (a i / c)) ∈ rest
        rwa [mul_div_cancel₀ _ hc.ne']
      · show γ (c * (b i / c)) ∈ disp
        rwa [mul_div_cancel₀ _ hc.ne']
    · exact div_lt_div_of_pos_right (h2 i hi) hc

/-- ★★★ **A history run `c` times as fast has at `T` the count the original has at `c T`.** -/
theorem isTickCount_time_scale {c : ℝ} (hc : 0 < c) (T : ℝ) (N : ℕ) :
    IsTickCount rest disp (fun t => γ (c * t)) T N ↔ IsTickCount rest disp γ (c * T) N := by
  unfold IsTickCount
  rw [hasTicks_time_scale hc, hasTicks_time_scale hc]

end Ticks

end CSD.RecordLayer

end
