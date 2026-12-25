/-
Copyright (c) 2026 Zayn Blore. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zayn Blore
-/
module

public import CsdLean4.RecordLayer.ClockRelativeError
public import CsdLean4.RecordLayer.FlowTimeSeparation

/-!
# Clocks of different mechanisms read one geometry; clocks that count the flow time do not

**Category:** 7-SigmaLayer (the record layer; the geometry half of records→spacetime).
BACKLOG #447, RS10, tasks 2, 3, 8, 9 and 13, and its acceptance criterion. No new assumption.

The class of observers here is defined by mechanism, not by what it reads: **a clock is a
device with two levels of the lattice Dirac field, of any rest energies `0 < μ₀ < μ₁`, at any
momentum, on a lattice of any hop `J ≠ 0`; its reading is its count times its own rest tick
`2π/(μ₁ − μ₀)`; and its count follows the phase of its own levels**, `|2π N − R t_a| ≤ B`. The
last clause is a theorem for the linear coupling (UD-328) and for every odd Lipschitz law
(UD-362), and it fails for laws of positive mean (UD-429).

* ★★★ `two_clocks_one_displacement` — **two clocks of the class with different hops, rest
  energies and momenta, on one displacement, agree within `clockErr + clockErr'`**;
* ★★★ `clock_rate_sub_lorentz_le` — **for every clock of the class, the reading over the
  duration is within `β + (μ₁ − μ₀)/μ₀ + κ` of `√(1 − ‖v‖²)`**: one bound, with no mention of
  the direction, the hop or the rest energy;
* ★★★ `clock_rate_tendsto_lorentz` — **along any sequence of clocks of the class with
  `β`, `(μ₁ − μ₀)/μ₀`, `κ → 0`, the rate less the Lorentz factor tends to `0`**;
* ★★★ `phase_and_flowTime_readings_differ` — **a clock of the class and a clock that counts the
  flow time differ by at least `t (1 − √(1 − ‖u‖²)) − δ − δ'` on the displacement `(t, t u)`**.

## What changes the calibration and what changes the geometry

* **Calibration only**: the rest energies and their splitting (the rest tick), the hop `J`
  (the unit of speed), the strength of the pointer's profile and the choice among odd laws
  (they enter the count's bound `B` and nothing else), the direction of the momentum (it enters
  `κ` only).
* **The geometry**: a response law of positive mean. Its clocks read `flowTime`
  (`RecordLayer/FlowTimeSeparation.lean`), not the proper time.

## Exact scope

* **The count's bound is a hypothesis.** It is derived from the flow for the family's clock
  (UD-345), for the clocks along the face diagonals (UD-427) and for the squares law at one
  run (UD-363). No theorem here derives it for every member of the class.
* **Each clock is compared with the Lorentz factor of its own velocity**, the group velocity
  of its lower level in units of its own lattice's speed. Two clocks on one displacement are
  supposed, by `hpq` and `hpq'`; no pair of runs sharing two events is exhibited here.
* **The limit is of rates.** It is not a statement about charts, events read from records or
  the transformations between groups.
* **The class is not shown to be the largest.** Clocks outside it are not all shown to fail.

References: `specs/BACKLOG.md` #447, #446; `specs/unified-record-spacetime-plan.md` (UD-238,
UD-328, UD-345, UD-362, UD-424, UD-427, UD-429, UD-430, UD-433);
`RecordLayer/ClockReadingAnySpeed.lean` (`clock_reading_interval`, `clockErr`, `clockVel`);
`RecordLayer/ClockRelativeError.lean` (`clock_reading_relative`);
`RecordLayer/FlowTimeSeparation.lean` (`flowTime_reading_sub_properTime_ge`);
`RecordLayer/UnifiedTorusLawClock.lean` (`torus_moving_clock_law_reading`);
`RecordLayer/TorusRoundCone.lean` (the carrier's cone, the same at every rest energy);
`specs/future-work.md`.
-/

@[expose] public section

noncomputable section

open CSD.CV Filter
open scoped RealInnerProductSpace Topology

namespace CSD.RecordLayer

variable {ι : Type*} [Fintype ι]

/-! ### Two mechanisms on one displacement -/

/-- ★★★ **Two clocks of different mechanisms on one displacement agree within their errors.**
Two lattice clocks, each with its own hop `J`, rest energies `μ₀ < μ₁` and momentum `k`, each
with a count within its own `B` of its own level phase `R t_a`. If both travel between the
events `p` and `q` (the displacement is `t_a` times each clock's velocity in units of its own
lattice's speed), the two counts times their own rest ticks differ by at most
`clockErr + clockErr'`, and each is within its own `clockErr` of the proper time of `q − p`. -/
theorem two_clocks_one_displacement {J μ₀ μ₁ J' μ₀' μ₁' : ℝ} (hJ : J ≠ 0) (h0 : 0 < μ₀)
    (h01 : μ₀ < μ₁) (hJ' : J' ≠ 0) (h0' : 0 < μ₀') (h01' : μ₀' < μ₁') (k k' : ι → ℝ)
    {N N' ta B B' : ℝ} (hta : 0 ≤ ta)
    (h : |N * (2 * Real.pi) - (latticeED J μ₁ k - latticeED J μ₀ k) * ta| ≤ B)
    (h' : |N' * (2 * Real.pi) - (latticeED J' μ₁' k' - latticeED J' μ₀' k') * ta| ≤ B')
    {p q : ℝ × EuclideanSpace ℝ ι} (hpq : q - p = (ta, ta • clockVel J μ₀ k))
    (hpq' : q - p = (ta, ta • clockVel J' μ₀' k')) :
    |N * (2 * Real.pi / (μ₁ - μ₀)) - N' * (2 * Real.pi / (μ₁' - μ₀'))|
        ≤ clockErr J μ₀ μ₁ k ta B + clockErr J' μ₀' μ₁' k' ta B'
      ∧ |N * (2 * Real.pi / (μ₁ - μ₀)) - properTime (q - p)| ≤ clockErr J μ₀ μ₁ k ta B
      ∧ |N' * (2 * Real.pi / (μ₁' - μ₀')) - properTime (q - p)|
          ≤ clockErr J' μ₀' μ₁' k' ta B' := by
  obtain ⟨-, a, -⟩ := clock_reading_interval hJ h0 h01 k hta h hpq
  obtain ⟨-, b, -⟩ := clock_reading_interval hJ' h0' h01' k' hta h' hpq'
  refine ⟨?_, a, b⟩
  have a' := abs_le.1 a
  have b' := abs_le.1 b
  rw [abs_le]
  constructor <;> linarith [a'.1, a'.2, b'.1, b'.2]

/-! ### One bound for every clock of the class -/

/-- ★★★ **The rate of every clock of the class is the Lorentz factor of its own velocity, within
one bound.** Any hop `J ≠ 0`, any rest energies `0 < μ₀ < μ₁`, any momentum with angles of size
at most `κ`, in any direction and any dimension: if the count is within `β (μ₁ − μ₀) t_a` of the
level phase, the count times the rest tick, over the duration, is within
`β + (μ₁ − μ₀)/μ₀ + κ` of `√(1 − ‖v‖²)`, `v` the clock's velocity in units of the lattice's
speed. The bound does not mention the direction, the hop or the rest energy. -/
theorem clock_rate_sub_lorentz_le {J μ₀ μ₁ : ℝ} (hJ : J ≠ 0) (h0 : 0 < μ₀) (h01 : μ₀ < μ₁)
    (k : ι → ℝ) {N ta β κ : ℝ} (hta : 0 < ta) (hκ0 : 0 ≤ κ) (hκ : ∀ i, |k i| ≤ κ)
    (h : |N * (2 * Real.pi) - (latticeED J μ₁ k - latticeED J μ₀ k) * ta|
      ≤ β * (μ₁ - μ₀) * ta) :
    |N * (2 * Real.pi / (μ₁ - μ₀)) / ta - Real.sqrt (1 - ‖clockVel J μ₀ k‖ ^ 2)|
      ≤ β + (μ₁ - μ₀) / μ₀ + κ := by
  have hpq : ((ta, ta • clockVel J μ₀ k) : ℝ × EuclideanSpace ℝ ι) - 0
      = (ta, ta • clockVel J μ₀ k) := sub_zero _
  obtain ⟨-, hb⟩ := clock_reading_relative hJ h0 h01 k hta.le hκ0 hκ h hpq
  rw [sub_zero, properTime_worldline _ hta.le] at hb
  have e : N * (2 * Real.pi / (μ₁ - μ₀)) / ta - Real.sqrt (1 - ‖clockVel J μ₀ k‖ ^ 2)
      = (N * (2 * Real.pi / (μ₁ - μ₀)) - Real.sqrt (1 - ‖clockVel J μ₀ k‖ ^ 2) * ta) / ta := by
    field_simp
  rw [e, abs_div, abs_of_pos hta, div_le_iff₀ hta]
  exact hb

/-- ★★★ **One limiting geometry for the class.** Along any sequence of clocks of the class
(hops, rest energies, momenta, directions and durations all free) whose count errors `β n`,
relative splittings `(μ₁ − μ₀)/μ₀` and momentum sizes `κ n` tend to `0`, the count times the
rest tick over the duration, less the Lorentz factor of the clock's own velocity, tends to
`0`. -/
theorem clock_rate_tendsto_lorentz {J μ₀ μ₁ : ℕ → ℝ} (hJ : ∀ n, J n ≠ 0) (h0 : ∀ n, 0 < μ₀ n)
    (h01 : ∀ n, μ₀ n < μ₁ n) (k : ℕ → ι → ℝ) {N ta β κ : ℕ → ℝ} (hta : ∀ n, 0 < ta n)
    (hκ0 : ∀ n, 0 ≤ κ n) (hκ : ∀ n i, |k n i| ≤ κ n)
    (h : ∀ n, |N n * (2 * Real.pi) - (latticeED (J n) (μ₁ n) (k n)
        - latticeED (J n) (μ₀ n) (k n)) * ta n| ≤ β n * (μ₁ n - μ₀ n) * ta n)
    (hβ : Tendsto β atTop (𝓝 0)) (hμ : Tendsto (fun n => (μ₁ n - μ₀ n) / μ₀ n) atTop (𝓝 0))
    (hκt : Tendsto κ atTop (𝓝 0)) :
    Tendsto (fun n => N n * (2 * Real.pi / (μ₁ n - μ₀ n)) / ta n
      - Real.sqrt (1 - ‖clockVel (J n) (μ₀ n) (k n)‖ ^ 2)) atTop (𝓝 0) := by
  have hsum : Tendsto (fun n => β n + (μ₁ n - μ₀ n) / μ₀ n + κ n) atTop (𝓝 0) := by
    simpa using (hβ.add hμ).add hκt
  exact squeeze_zero_norm (fun n => by
    rw [Real.norm_eq_abs]
    exact clock_rate_sub_lorentz_le (hJ n) (h0 n) (h01 n) (k n) (hta n) (hκ0 n) (hκ n) (h n))
    hsum

/-! ### The two kinds of clock disagree -/

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- ★★★ **A clock that counts its levels' phase and a clock that counts the flow time disagree
by the dilation.** On the displacement `(t, t u)`, a reading `ρ` within `δ` of the proper time
and a reading `ρ'` within `δ'` of the flow time: `ρ' − ρ ≥ t (1 − √(1 − ‖u‖²)) − δ − δ'`. -/
theorem phase_and_flowTime_readings_differ (u : E) {t ρ ρ' δ δ' : ℝ} (ht : 0 ≤ t)
    (h : |ρ - properTime ((t, t • u) : ℝ × E)| ≤ δ) (h' : |ρ' - t| ≤ δ') :
    t * (1 - Real.sqrt (1 - ‖u‖ ^ 2)) - δ - δ' ≤ ρ' - ρ := by
  have a := flowTime_reading_sub_properTime_ge u ht h'
  have b := abs_le.1 h
  linarith [b.2]

end CSD.RecordLayer

end
