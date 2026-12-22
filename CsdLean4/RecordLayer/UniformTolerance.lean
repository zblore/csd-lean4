/-
Copyright (c) 2026 Zayn Blore. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zayn Blore
-/
module

public import CsdLean4.RecordLayer.RestingChain

/-!
# RecordLayer/UniformTolerance: which preparation tolerances can be uniform in the length

**TERM-SCOPE(Hamiltonian)** — this module uses the *restricted* sense of "Hamiltonian";
`specs/TERMS.md` records what is backed and what is not.

**Category:** 7-SigmaLayer (dynamical measurement). The author's programme "From physical
records to emergent spacetime", RS3 task 9: a uniform preparation tolerance where possible.
BACKLOG #445.

The resting chain of `RestingChain.lean` is proved from clock starts on four arcs. With
`K = 3 (n + 1)` two of them do not depend on the number of runs (the inner clock's first angle,
width `1/6`; the outer clock's second angle, width `1/32`) and two shrink as `1/K` (the outer
clock's first angle, width `1/(32 K)`; the inner clock's second angle, width `1/(800000 K)`).
This module settles which of the two shrinking ones is needed.

**The outer clock's first angle: not needed.** The second half of the outer clock's lap is
idle. Started anywhere in that half, the clock runs to the end of the lap with nothing else
moving and then runs the chain (`restingChainFlow_from_idle`). So with the outer clock's first
angle anywhere in the last quarter of the lap, a width `1/4` for every `n`, the towers are at
the chain at every time in `[3/4, 1]` (`uniformStart_autonomous`). The volume of the clock
starts is then `(1/6) · (1/(800000 K)) · (1/4) · (1/32)`: it falls as `1/K`, not `1/K²`.

**The inner clock's second angle: needed, for every ramp and every window.** Let a clock with
any smooth periodic ramp run uniformly through a stage whose energy has the value `γ`, under
any continuous window that is shut somewhere and has integral `D` over an arc of length `ℓ`.
Then `|γ| · D < ℓ` (`abs_mul_integral_lt_of_uniform`). For finitely many stages on arcs of
total length at most `1`, `Σ |γ_j| D_j < 1` (`sum_abs_mul_integral_lt_of_uniform`). For `K`
lapped stages, each with the inner clock's second angle `b₀` as energy and `m` laps:
`K m |b₀| < 1` (`inner_start_lt_of_uniform_any`). `AutonomousRecordNetwork.lean` had this for
its own ramp and window shape only.

## Main results

* ★★★ `restingChainFlow_from_idle`.
* `uniformClockStarts`, ★★ `volume_uniformClockStarts`, ★★★ `uniformStart_autonomous`.
* ★★★ `abs_mul_integral_lt_of_uniform`, ★★ `sum_abs_mul_integral_lt_of_uniform`,
  ★★★ `inner_start_lt_of_uniform_any`.

## Exact scope

* **Three of the four clock tolerances are uniform; the fourth cannot be while the outer clock
  runs uniformly.** A machine whose outer clock leaves the linear part of its ramp during a
  stage and still gives every stage its right duration is not excluded. Nor is an arena with a
  different kind of clock.
* The records now stand on `[3/4, 1]`, a quarter of the lap, for all the starts together; for
  one start with the outer clock at `a` they stand on `[3/2 − a, 2 − a]`, half a lap.
* The towers' condition (`Ready2`: every pointer's second angle within `1/32`) is uniform per
  pointer; the volume of the towers' starts is `(1/32)ⁿ⁺¹` of the mass because there are
  `n + 1` pointers.
* The necessity is stated for the closed form of the clock's second angle
  (`hamiltonianFlow_clockEnergy`), as in `ClockRestBound.lean`.
* The detector's calibration (UA-24) is assumed. The weight is not derived. No new assumption.

## References

`RecordLayer/RestingChain.lean` (`seqFlowK_rest_of`, `restingChainFlow`,
`restingChainFlow_rest`, `restingChain_autonomous`, `restClockStarts`);
`RecordLayer/AutonomousRecordNetwork.lean` (`seqFlowK_add`, `inner_start_lt_of_uniform`,
`clockEnergy_shut`); `RecordLayer/ClockRestBound.lean` (`abs_mul_window_lt`);
`RecordLayer/ClockedSequence.lean` (`machineFlow`, `machineEnergy`, `clockHalf`, `clockCtr`);
`RecordLayer/PersistenceRelocationRecurrence.lean` (the volume of the towers' starts);
`specs/unified-record-spacetime-plan.md` (UA-24); `specs/BACKLOG.md` #445;
`specs/future-work.md`.
-/

@[expose] public section

noncomputable section

open Projectivization MeasureTheory Set Filter CSD.LF4 DifferentialForm
open scoped Manifold ContDiff LinearAlgebra.Projectivization Matrix.Norms.L2Operator Topology
open scoped Matrix ENNReal

namespace CSD.RecordLayer

/-! ### The outer clock started in the idle half -/

section Idle

variable {N : ℕ} {r₀ : Equiv.Perm (Fin 3)}
  {FP FSy FSn : Equiv.Perm (Fin 3) → Matrix (Fin (N + 1)) (Fin (N + 1)) ℂ} {L ε : ℝ}

/-- ★★★ **The resting chain from an outer clock anywhere in the idle half.** Under the budgets
of `restingChainFlow_rest`, from an outer clock at `a` with `1/2 ≤ a ≤ 1`: at every time `t`
with `3/2 − a ≤ t ≤ 2 − a` the towers are at the chain, the inner clock is where it started and
the outer clock's angle is `a + t − 1`. -/
theorem restingChainFlow_from_idle (hP : ∀ r, (FP r).IsHermitian)
    (hPP : ∀ r, FP r * FP r = FP r)
    (hSy : ∀ r, (FSy r).IsHermitian) (hSyy : ∀ r, FSy r * FSy r = 1)
    (hSn : ∀ r, (FSn r).IsHermitian) (hSnn : ∀ r, FSn r * FSn r = 1) (n : ℕ)
    (z : Tower N n) (hz : Ready2 n z) (hL : 0 ≤ L) {m : ℕ} (hm : m ≠ 0) {a₁ b₀ a β₀ t : ℝ}
    (ha₁ : |a₁ - 1 / 4| ≤ 1 / 12) (ha : 1 / 2 ≤ a) (ha' : a ≤ 1) (ht : 3 / 2 - a ≤ t)
    (ht1 : t ≤ 2 - a)
    (hb : |b₀| + 32 * (Real.pi / m) < 1 / 16)
    (hdet : |b₀| + 16 * (L / m) * (3 / 32) < 1 / 16)
    (hβ : |β₀| + 6 * ((2 * (3 * (n + 1)) : ℕ) : ℝ) * m * |b₀| < 1 / 16) :
    restingChainFlow r₀ FP FSy FSn L ε n m t
        ((z, ((a₁ : AddCircle (1 : ℝ)), (b₀ : AddCircle (1 : ℝ)))),
          ((a : AddCircle (1 : ℝ)), (β₀ : AddCircle (1 : ℝ))))
      = ((ctrlChain r₀ FP FSy FSn L ε n z,
          ((a₁ : AddCircle (1 : ℝ)), (b₀ : AddCircle (1 : ℝ)))),
          (((a + t - 1 : ℝ) : AddCircle (1 : ℝ)), (β₀ : AddCircle (1 : ℝ)))) := by
  have hK2 : 0 < 2 * (3 * (n + 1)) := by omega
  have hh := clockHalf_pos hK2
  have hKh : ((3 * (n + 1) : ℕ) : ℝ) * clockHalf (2 * (3 * (n + 1))) = 1 / 4 := by
    unfold clockHalf
    push_cast
    field_simp
    ring
  have hβ16 : |β₀| < 1 / 16 := by
    have : 0 ≤ 6 * ((2 * (3 * (n + 1)) : ℕ) : ℝ) * m * |b₀| := by positivity
    linarith
  have hact : ∀ i ∈ Finset.range (2 * (3 * (n + 1))), i ∉ Finset.range (3 * (n + 1)) →
      ∀ s' : Tower N n × KTorus,
        machineEnergy (restStage r₀ FP FSy FSn L ε n) (restDur L n)
          (fun i => decide (i < 3 * (n + 1))) m i s' = 0 := by
    intro i _ hi s'
    have hi' : ¬ i < 3 * (n + 1) := by simpa using hi
    simp [machineEnergy, restStage, hi']
  have hfar : ∀ u ∈ Icc (0 : ℝ) (1 - a), ∀ i ∈ Finset.range (3 * (n + 1)),
      7 * clockHalf (2 * (3 * (n + 1))) / 8 ≤ |a + u - clockCtr (2 * (3 * (n + 1))) i|
      ∧ |a + u - clockCtr (2 * (3 * (n + 1))) i|
        ≤ 1 - 7 * clockHalf (2 * (3 * (n + 1))) / 8 := by
    intro u hu i hi
    have hiK : (i : ℝ) + 1 ≤ ((3 * (n + 1) : ℕ) : ℝ) := by
      exact_mod_cast Finset.mem_range.mp hi
    have hi0 : (0 : ℝ) ≤ i := Nat.cast_nonneg i
    have hc1 : clockHalf (2 * (3 * (n + 1))) ≤ clockCtr (2 * (3 * (n + 1))) i := by
      unfold clockCtr
      nlinarith
    have hc2 : clockCtr (2 * (3 * (n + 1))) i ≤ 1 / 2 - clockHalf (2 * (3 * (n + 1))) := by
      unfold clockCtr
      nlinarith
    rw [abs_of_nonneg (by linarith [hu.1])]
    constructor <;> linarith [hu.1, hu.2]
  have hrest := seqFlowK_rest_of (stepForm_isSymplectic (towerForm_isSymplectic N n)) hK2
    (fun i => contMDiff_machineEnergy (contMDiff_restStage r₀ FP FSy FSn L ε n) (restDur L n)
      (fun i => decide (i < 3 * (n + 1))) m i)
    (machineDur (restDur L n) (fun i => decide (i < 3 * (n + 1))) m)
    ((z, ((a₁ : AddCircle (1 : ℝ)), (b₀ : AddCircle (1 : ℝ)))) : Tower N n × KTorus)
    (b₀ := β₀) hβ16 (Finset.range (3 * (n + 1))) hact a (T := 1 - a) (by linarith) hfar
  have h := restingChainFlow_rest (r₀ := r₀) (ε := ε) hP hPP hSy hSyy hSn hSnn n z hz hL hm
    ha₁ (a := 0) (β₀ := β₀) (t := t - (1 - a)) le_rfl (by linarith) (by linarith)
    (by linarith) hb hdet hβ
  have h1 : ((a + (1 - a) : ℝ) : AddCircle (1 : ℝ)) = ((0 : ℝ) : AddCircle (1 : ℝ)) := by
    rw [show a + (1 - a) = (1 : ℝ) by ring, AddCircle.coe_period]
    rfl
  have h2 : (0 : ℝ) + (t - (1 - a)) = a + t - 1 := by ring
  rw [h2] at h
  unfold restingChainFlow machineFlow at h ⊢
  conv_lhs => rw [show t = (t - (1 - a)) + (1 - a) by ring]
  rw [seqFlowK_add, hrest, h1, h]

/-- **Clock starts with three widths that do not depend on the length**: the inner clock's
first angle in `(1/6, 1/3]`, its second in `(0, 1/(800000 K)]`, the outer clock's first angle
in `(3/4, 1]` and its second in `(0, 1/32]`. -/
def uniformClockStarts (K : ℕ) : Set (KTorus × KTorus) :=
  ((rep ⁻¹' Ioc (1 / 6 : ℝ) (1 / 3)) ×ˢ (rep ⁻¹' Ioc (0 : ℝ) (1 / (800000 * K))))
    ×ˢ ((rep ⁻¹' Ioc (3 / 4 : ℝ) 1) ×ˢ (rep ⁻¹' Ioc (0 : ℝ) (1 / 32)))

/-- ★★ **The volume of these clock starts**: `(1/6) · (1/(800000 K)) · (1/4) · (1/32)`. -/
theorem volume_uniformClockStarts {K : ℕ} (hK : 0 < K) :
    (volume : Measure (KTorus × KTorus)) (uniformClockStarts K)
      = ENNReal.ofReal (1 / 6) * ENNReal.ofReal (1 / (800000 * K))
        * (ENNReal.ofReal (1 / 4) * ENNReal.ofReal (1 / 32)) := by
  have hK1 : (1 : ℝ) ≤ K := by exact_mod_cast hK
  have h1 : (1 : ℝ) / (800000 * K) ≤ 1 := by
    rw [div_le_one (by positivity)]
    linarith
  unfold uniformClockStarts
  rw [Measure.volume_eq_prod, Measure.prod_prod, Measure.volume_eq_prod, Measure.prod_prod,
    Measure.prod_prod, volume_repPreimage (by norm_num) (by norm_num) (by norm_num),
    volume_repPreimage le_rfl (by positivity) h1,
    volume_repPreimage (by norm_num) (by norm_num) le_rfl,
    volume_repPreimage le_rfl (by norm_num) (by norm_num)]
  norm_num

/-- ★★★ **Autonomous record histories from an outer clock anywhere in a quarter of its lap.**
For every `n`, with `1700` laps: from every tower whose pointers' second angles are ready,
every clock start in `uniformClockStarts (3 (n + 1))` and every `0 ≤ L ≤ 1`, at every time `t`
with `3/4 ≤ t ≤ 1` the towers are at the chain of `n + 1` runs and the inner clock is where it
started. -/
theorem uniformStart_autonomous (hP : ∀ r, (FP r).IsHermitian)
    (hPP : ∀ r, FP r * FP r = FP r)
    (hSy : ∀ r, (FSy r).IsHermitian) (hSyy : ∀ r, FSy r * FSy r = 1)
    (hSn : ∀ r, (FSn r).IsHermitian) (hSnn : ∀ r, FSn r * FSn r = 1) (n : ℕ)
    (z : Tower N n) (hz : Ready2 n z) (hL : 0 ≤ L) (hL1 : L ≤ 1) {c : KTorus × KTorus}
    (hc : c ∈ uniformClockStarts (3 * (n + 1))) {t : ℝ} (ht : 3 / 4 ≤ t) (ht1 : t ≤ 1) :
    (restingChainFlow r₀ FP FSy FSn L ε n 1700 t ((z, c.1), c.2)).1
      = (ctrlChain r₀ FP FSy FSn L ε n z, c.1) := by
  obtain ⟨⟨h11, h12⟩, h21, h22⟩ := hc
  simp only [mem_preimage, mem_Ioc] at h11 h12 h21 h22
  have hπ := Real.pi_lt_d2
  have hn : (0 : ℝ) < (n : ℝ) + 1 := by positivity
  have hKr : ((3 * (n + 1) : ℕ) : ℝ) = 3 * ((n : ℝ) + 1) := by push_cast; ring
  have hK2r : ((2 * (3 * (n + 1)) : ℕ) : ℝ) = 6 * ((n : ℝ) + 1) := by push_cast; ring
  rw [hKr] at h12
  have hb1 : rep c.1.2 * (800000 * (3 * ((n : ℝ) + 1))) ≤ 1 := by
    have := (le_div_iff₀ (by positivity)).1 h12.2
    linarith
  have hb2 : rep c.1.2 ≤ 1 / 800000 := by
    rw [le_div_iff₀ (by norm_num)]
    nlinarith [h12.1]
  have h := restingChainFlow_from_idle (r₀ := r₀) (ε := ε) hP hPP hSy hSyy hSn hSnn n z hz hL
    (m := 1700) (by norm_num) (a₁ := rep c.1.1) (b₀ := rep c.1.2) (a := rep c.2.1)
    (β₀ := rep c.2.2) (t := t)
    (by rw [abs_le]; constructor <;> linarith [h11.1, h11.2])
    (by linarith [h21.1]) h21.2 (by linarith [h21.1]) (by linarith [h21.2])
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
  rw [coe_rep, coe_rep, coe_rep, coe_rep] at h
  rw [h]

end Idle

/-! ### The inner clock's second angle must be narrow, for every ramp and every window -/

section Necessary

variable {g w : ℝ → ℝ}

/-- ★★★ **A clock that runs uniformly through a stage, any ramp and any window.** `g` a smooth
ramp of period `1`, `w` a continuous window that is `0` at some `y` and has integral `D` over
an arc `[c, c + ℓ]`. If the clock's second angle follows the closed form with slope `1` from a
start where the stage energy has the value `γ`, then `|γ| · D < ℓ`. -/
theorem abs_mul_integral_lt_of_uniform (hg : Function.Periodic g 1) (hcg : ContDiff ℝ ∞ g)
    (hcw : Continuous w) {c ℓ D y : ℝ} (hℓ : 0 < ℓ) (hint : ∫ x in c..(c + ℓ), w x = D)
    (hy : w y = 0) (γ a₀ b₀ : ℝ)
    (hslope : ∀ r : ℝ, hg.deriv_periodic.lift
      ((b₀ - γ * (w (a₀ + 1 * r) - w a₀) / 1 : ℝ) : AddCircle (1 : ℝ)) = 1) :
    |γ| * D < ℓ := by
  obtain ⟨x₀, _, hmax⟩ := isCompact_Icc.exists_isMaxOn (nonempty_Icc.2 (by linarith : c ≤ c + ℓ))
    hcw.continuousOn
  have hle : D ≤ ℓ * w x₀ := by
    have h := intervalIntegral.integral_mono_on (by linarith : c ≤ c + ℓ)
      (hcw.intervalIntegrable (μ := volume) c (c + ℓ))
      (intervalIntegrable_const (c := w x₀)) fun x hx => hmax hx
    rw [hint, intervalIntegral.integral_const, smul_eq_mul] at h
    linarith
  have h1 := abs_mul_window_lt hg hcg one_ne_zero hcw γ a₀ b₀ hslope x₀ y
  rw [hy, sub_zero, abs_one] at h1
  have h2 : w x₀ ≤ |w x₀| := le_abs_self _
  have h3 : 0 ≤ |γ| := abs_nonneg γ
  calc |γ| * D ≤ |γ| * (ℓ * |w x₀|) :=
        mul_le_mul_of_nonneg_left (hle.trans (mul_le_mul_of_nonneg_left h2 hℓ.le)) h3
    _ = ℓ * (|γ| * |w x₀|) := by ring
    _ < ℓ * 1 := mul_lt_mul_of_pos_left h1 hℓ
    _ = ℓ := mul_one ℓ

/-- ★★ **Finitely many stages on arcs of total length at most `1`.** If the clock runs
uniformly through every one of them, `Σ |γ_j| D_j < 1`. -/
theorem sum_abs_mul_integral_lt_of_uniform (hg : Function.Periodic g 1)
    (hcg : ContDiff ℝ ∞ g) {K : ℕ} (hK : 0 < K) {W : ℕ → ℝ → ℝ} {c ℓ D y γ a₀ b₀ : ℕ → ℝ}
    (hcw : ∀ j < K, Continuous (W j)) (hℓ : ∀ j < K, 0 < ℓ j)
    (hsum : ∑ j ∈ Finset.range K, ℓ j ≤ 1)
    (hint : ∀ j < K, ∫ x in (c j)..(c j + ℓ j), W j x = D j) (hy : ∀ j < K, W j (y j) = 0)
    (hslope : ∀ j < K, ∀ r : ℝ, hg.deriv_periodic.lift
      ((b₀ j - γ j * (W j (a₀ j + 1 * r) - W j (a₀ j)) / 1 : ℝ) : AddCircle (1 : ℝ)) = 1) :
    ∑ j ∈ Finset.range K, |γ j| * D j < 1 :=
  lt_of_lt_of_le
    (Finset.sum_lt_sum_of_nonempty (Finset.nonempty_range_iff.2 hK.ne') fun j hj =>
      abs_mul_integral_lt_of_uniform hg hcg (hcw j (Finset.mem_range.1 hj))
        (hℓ j (Finset.mem_range.1 hj)) (hint j (Finset.mem_range.1 hj))
        (hy j (Finset.mem_range.1 hj)) (γ j) (a₀ j) (b₀ j) (hslope j (Finset.mem_range.1 hj)))
    hsum

/-- ★★★ **`K` lapped stages: `K m |b₀| < 1`, for every ramp and every window.** If `K` stages
on arcs of total length at most `1` each have the energy `b₀` (the inner clock's second angle)
and the exposure `m`, and the clock runs uniformly through each, then `K · m · |b₀| < 1`. -/
theorem inner_start_lt_of_uniform_any (hg : Function.Periodic g 1) (hcg : ContDiff ℝ ∞ g)
    {K : ℕ} (hK : 0 < K) {W : ℕ → ℝ → ℝ} {c ℓ y a₀ β₀ : ℕ → ℝ} (m b₀ : ℝ)
    (hcw : ∀ j < K, Continuous (W j)) (hℓ : ∀ j < K, 0 < ℓ j)
    (hsum : ∑ j ∈ Finset.range K, ℓ j ≤ 1)
    (hint : ∀ j < K, ∫ x in (c j)..(c j + ℓ j), W j x = m) (hy : ∀ j < K, W j (y j) = 0)
    (hslope : ∀ j < K, ∀ r : ℝ, hg.deriv_periodic.lift
      ((β₀ j - b₀ * (W j (a₀ j + 1 * r) - W j (a₀ j)) / 1 : ℝ) : AddCircle (1 : ℝ)) = 1) :
    K * m * |b₀| < 1 := by
  have h := sum_abs_mul_integral_lt_of_uniform hg hcg hK (D := fun _ => m) (γ := fun _ => b₀)
    hcw hℓ hsum hint hy hslope
  rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul] at h
  linarith [h, mul_comm (|b₀|) m, mul_assoc (K : ℝ) m |b₀|, mul_assoc (K : ℝ) (|b₀|) m]

end Necessary

end CSD.RecordLayer

end
