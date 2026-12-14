/-
Copyright (c) 2026 Zayn Blore. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zayn Blore
-/
module

public import CsdLean4.RecordLayer.ClockedExchange
public import CsdLean4.LF4.TowerVolume
public import Mathlib.Dynamics.Ergodic.Conservative

/-!
# RecordLayer/LapCounter: the laps counted inside the arena, and no stop for good

**TERM-SCOPE(Hamiltonian)** — this module uses the *restricted* sense of "Hamiltonian";
`specs/TERMS.md` records what is backed and what is not.

**Category:** 7-SigmaLayer (dynamical measurement). The author's programme of 2026-12-13
("Physical origin of quantum measurement"), Task 4, the protocol as one energy. BACKLOG #445.

`ClockedExchange.lean` runs a stage on a clock torus over `k` laps, and the laps are counted
from outside. This module asks for a stage that stops by itself. It has two parts.

**No stop for good.** The flow of an energy of the arena preserves its symplectic volume, which
is finite. So almost every start returns arbitrarily near itself at arbitrarily late times
(Poincaré recurrence). Hence, for almost every start, no part of the state is constant from
some time on at a value other than its starting value (`ae_eq_of_eventually_eq`,
`tower_ae_eq_of_eventually_eq`). A stage that changes the carrier and then rests for ever is
therefore not the flow of any energy of the arena, whatever counter is added to it, outside a
set of starts of volume `0`.

**The laps counted inside, for one lap of a second clock.** Add a second clock torus
`(σ₁, σ₂)`, the counter, and let its window switch the whole machine of
`ClockedExchange.lean`, clock included:

  `f(σ₂) + w_L(σ₁) · [ f(τ₂) + w_ℓ(τ₁) G(s) ]`.

The bracket is constant along its own flow, and from a first clock at `τ₁ = 1/4` its value is
the first clock's second angle `b₀`. So the counter's budget is `|β₀| + 16 L |b₀| < 1/16`: it
does not see the size of `G`. With `L = k`, one lap of the counter runs `k` laps of the first
clock. Started at `σ₁ = 1/4`, at every time within `1/12` of `j` the arena is at the flow of
`G` run for `j k ℓ`, and the first clock is back where it started (`counterFlow_fst_at_lap`).
For the exchange: at every time within `1/12` of `1` the carrier and pointer are at the
finished exchange, from every carrier and pointer (`countedExchangeFlow_done`).

## Main results

* ★★★ `ae_eq_of_eventually_eq`, `tower_ae_eq_of_eventually_eq` — no stop for good.
* `clockEnergy_quarter` — the machine's energy from a shut window is `b₀`.
* `counterFlow`, ★★★ `counterFlow_fst_at_lap`.
* `countedExchangeFlow`, ★★★ `countedExchangeFlow_done`, `countedExchangeFlow_idle`.

## Exact scope

* **The no-go is for almost every start and for the times `n τ`.** It says nothing about a set
  of starts of volume `0`, and it does not bound the time of return.
* **The counter does not stop the stage for good**, in agreement with the no-go: in its second
  lap the stage runs again (`counterFlow_fst_at_lap` with `j = 2`). What the counter gives is
  that the time of the run is one lap of one clock and the rest lasts `1/6` of that lap, as for
  the detector; without it the run takes `k` laps and the rest lasts `1/6` of one of them.
* **The counter's window is high.** `w_k` has height up to `16 k`: while it is open the machine
  runs up to `16 k` times faster. The first clock must start nearer to `0` in its second angle
  as `k` grows: `|b₀| < 1 / (256 k)`.
* **One stage.** The sequence of stages is in `RecordLayer/ClockedProtocol.lean`.
* The clocks' starts are given by real lifts of their angles. The starts that meet the budgets
  have positive volume; that volume is not computed.
* The detector's calibration (UA-24) is not used here.

## References

`RecordLayer/ClockedExchange.lean` (`lapFlow`, `lapFlow_laps`, `lapFlow_fst_at_lap`,
`abs_exchangeEnergy_le`); `LF4/ClockedStage.lean` (`clockEnergy`, `contMDiff_clockEnergy`);
`LF4/TowerVolume.lean` (`towerVolume`, `measurePreserving_tower_hamiltonianFlow`);
Mathlib `MeasureTheory.Conservative.ae_frequently_mem_of_mem_nhds` (Poincaré recurrence);
`specs/BACKLOG.md` #445; `specs/future-work.md`.
-/

@[expose] public section

noncomputable section

open Projectivization MeasureTheory Set Filter CSD.LF4 DifferentialForm
open scoped Manifold ContDiff LinearAlgebra.Projectivization Matrix.Norms.L2Operator Topology
open scoped Matrix ENNReal

namespace CSD.RecordLayer

/-! ### No stop for good -/

/-- ★★★ **No stop for good.** For a map that preserves a finite measure, and a continuous
reading `π` of the state, almost every start `z` has this property: if the reading is
eventually constant along the iterates, the constant is the reading at `z`. -/
theorem ae_eq_of_eventually_eq {X W : Type*} [TopologicalSpace X] [MeasurableSpace X]
    [SecondCountableTopology X] [OpensMeasurableSpace X] [TopologicalSpace W] [T1Space W]
    {μ : Measure X} [IsFiniteMeasure μ] {F : X → X} (hF : MeasurePreserving F μ μ)
    {π : X → W} (hπ : Continuous π) :
    ∀ᵐ z ∂μ, ∀ y : W, (∀ᶠ n in atTop, π (F^[n] z) = y) → y = π z := by
  filter_upwards [hF.conservative.ae_frequently_mem_of_mem_nhds] with z hz y hy
  by_contra hne
  have hU : {p : X | π p ≠ y} ∈ 𝓝 z :=
    (isOpen_ne.preimage hπ).mem_nhds fun h => hne h.symm
  obtain ⟨n, h1, h2⟩ := ((hz _ hU).and_eventually hy).exists
  exact h1 h2

/-- ★★★ **No energy of the arena stops a stage for good.** For the flow of any smooth energy of
the arena with `n + 1` tori, any time step `τ` and any continuous reading of the state: for
almost every start, a reading that is constant from some step on has kept its starting
value. -/
theorem tower_ae_eq_of_eventually_eq {N n : ℕ} {H : Tower N n → ℝ}
    (hH : ContMDiff 𝓘(ℝ, TModel N n) 𝓘(ℝ, ℝ) ∞ H) (τ : ℝ) {W : Type*} [TopologicalSpace W]
    [T1Space W] {π : Tower N n → W} (hπ : Continuous π) :
    ∀ᵐ z ∂towerVolume N n, ∀ y : W,
      (∀ᶠ k in atTop, π (((towerForm_isSymplectic N n).hamiltonianFlow hH τ)^[k] z) = y)
        → y = π z :=
  ae_eq_of_eventually_eq (measurePreserving_tower_hamiltonianFlow hH τ) hπ

/-! ### The counter: a second clock that switches the whole machine -/

section Counter

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {S : Type*} [TopologicalSpace S] [ChartedSpace E S] [IsManifold 𝓘(ℝ, E) ∞ S]
  {β : DifferentialForm 𝓘(ℝ, E) S ∞ (Fin 2) ℝ}

omit [TopologicalSpace S] [ChartedSpace E S] [IsManifold 𝓘(ℝ, E) ∞ S] in
/-- From a clock at `τ₁ = 1/4` with `|b₀| ≤ 1/16`, the machine's energy is `b₀`: the window is
shut and the ramp is the identity. -/
theorem clockEnergy_quarter (G : S → ℝ) (ℓ : ℝ) (s : S) {b₀ : ℝ} (hb : |b₀| ≤ 1 / 16) :
    clockEnergy G (lapWindow_periodic ℓ) rampF_periodic
      (s, (((1 / 4 : ℝ) : AddCircle (1 : ℝ)), (b₀ : AddCircle (1 : ℝ)))) = b₀ := by
  show rampF_periodic.lift ((b₀ : ℝ) : AddCircle (1 : ℝ))
      + G s * (lapWindow_periodic ℓ).lift (((1 / 4 : ℝ) : ℝ) : AddCircle (1 : ℝ)) = b₀
  rw [Function.Periodic.lift_coe, Function.Periodic.lift_coe, rampF_eq_self hb,
    lapWindow_eq_zero ℓ (by norm_num), mul_zero, add_zero]

variable [FiniteDimensional ℝ E] [CompactSpace S] [T2Space S]

/-- **The machine with a counter**: the flow, on the arena, the clock and the counter torus, of
the one energy `f(σ₂) + w_L(σ₁) [f(τ₂) + w_ℓ(τ₁) G(s)]`. -/
def counterFlow (hβ : β.IsSymplectic) {G : S → ℝ} (hG : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, ℝ) ∞ G)
    (ℓ L t : ℝ) : (S × KTorus) × KTorus → (S × KTorus) × KTorus :=
  lapFlow (stepForm_isSymplectic hβ)
    (contMDiff_clockEnergy hG (lapWindow_periodic ℓ) (contDiff_lapWindow ℓ) rampF_periodic
      contDiff_rampF) L t

/-- ★★★ **One lap of the counter runs `k` laps of the clock.** With `|G(s)| ≤ M`,
`|b₀| + 16 ℓ M < 1/16` and `|β₀| + 16 k |b₀| < 1/16`, both clocks started at `1/4`: at every
time within `1/12` of `j` the arena is at the flow of `G` run for `j k ℓ`, and the first clock
is where it started. -/
theorem counterFlow_fst_at_lap (hβ : β.IsSymplectic) {G : S → ℝ}
    (hG : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, ℝ) ∞ G) {M : ℝ} (s : S) (hM : |G s| ≤ M) {ℓ : ℝ}
    (hℓ : 0 ≤ ℓ) {b₀ : ℝ} (hb : |b₀| + 16 * ℓ * M < 1 / 16) (k : ℕ) {β₀ : ℝ}
    (hβ₀ : |β₀| + 16 * k * |b₀| < 1 / 16) (j : ℕ) {t : ℝ} (ht : |t - j| ≤ 1 / 12) :
    (counterFlow hβ hG ℓ k t
      ((s, (((1 / 4 : ℝ) : AddCircle (1 : ℝ)), (b₀ : AddCircle (1 : ℝ)))),
        (((1 / 4 : ℝ) : AddCircle (1 : ℝ)), (β₀ : AddCircle (1 : ℝ))))).1
      = (hβ.hamiltonianFlow hG (j * k * ℓ) s,
        (((1 / 4 : ℝ) : AddCircle (1 : ℝ)), (b₀ : AddCircle (1 : ℝ)))) := by
  have hM0 : 0 ≤ M := (abs_nonneg _).trans hM
  have hb16 : |b₀| ≤ 1 / 16 := by nlinarith [mul_nonneg hℓ hM0]
  have hE : |clockEnergy G (lapWindow_periodic ℓ) rampF_periodic
      (s, (((1 / 4 : ℝ) : AddCircle (1 : ℝ)), (b₀ : AddCircle (1 : ℝ))))| ≤ |b₀| := by
    rw [clockEnergy_quarter G ℓ s hb16]
  have h := lapFlow_fst_at_lap (stepForm_isSymplectic hβ)
    (contMDiff_clockEnergy hG (lapWindow_periodic ℓ) (contDiff_lapWindow ℓ) rampF_periodic
      contDiff_rampF)
    (s, (((1 / 4 : ℝ) : AddCircle (1 : ℝ)), (b₀ : AddCircle (1 : ℝ)))) hE
    (Nat.cast_nonneg k) hβ₀ j ht
  have hl := lapFlow_laps hβ hG s hM hℓ hb (1 / 4) (j * k)
  rw [Nat.cast_mul] at hl
  exact h.trans hl

end Counter

/-! ### The exchange with its laps counted inside -/

section Exchange

variable {N : ℕ} {g : ℝ → ℝ} {S : Matrix (Fin (N + 1)) (Fin (N + 1)) ℂ}

/-- **The exchange with a counter**: the flow, on carrier, pointer, clock and counter, of the
one energy `f(σ₂) + w_L(σ₁) [f(τ₂) + w_ℓ(τ₁) (−2⟨Q⟩(x) g(θ₁))]`. -/
def countedExchangeFlow (S : Matrix (Fin (N + 1)) (Fin (N + 1)) ℂ)
    (hg : Function.Periodic g 1) (hc : ContDiff ℝ ∞ g) (ℓ L t : ℝ) :
    EchoSigma N × KTorus → EchoSigma N × KTorus :=
  counterFlow (arenaForm_isSymplectic N) (contMDiff_coupledEnergyFst 0 (exchangeQ S) hg hc)
    ℓ L t

/-- ★★★ **One lap of the counter is the exchange run for `π`.** With `|b₀| + 32 π / m < 1/16`
and `|β₀| + 16 m |b₀| < 1/16`, both clocks started at `1/4`: at every time within `1/12` of `1`
the carrier and pointer are at the exchange's flow at `π` and the first clock is where it
started, from every carrier and every pointer. -/
theorem countedExchangeFlow_done (hS : S.IsHermitian) (hSS : S * S = 1)
    (hg : Function.Periodic g 1) (hc : ContDiff ℝ ∞ g) (hg01 : ∀ x, g x ∈ Icc (0 : ℝ) 1)
    (p : KSigma (N + 1)) {m : ℕ} (hm : m ≠ 0) {b₀ : ℝ}
    (hb : |b₀| + 32 * (Real.pi / m) < 1 / 16) {β₀ : ℝ}
    (hβ₀ : |β₀| + 16 * m * |b₀| < 1 / 16) {t : ℝ} (ht : |t - 1| ≤ 1 / 12) :
    (countedExchangeFlow S hg hc (Real.pi / m) m t
      ((p, (((1 / 4 : ℝ) : AddCircle (1 : ℝ)), (b₀ : AddCircle (1 : ℝ)))),
        (((1 / 4 : ℝ) : AddCircle (1 : ℝ)), (β₀ : AddCircle (1 : ℝ))))).1
      = (exchangeFlow S hg hc Real.pi p,
        (((1 / 4 : ℝ) : AddCircle (1 : ℝ)), (b₀ : AddCircle (1 : ℝ)))) := by
  have hℓ : 0 ≤ Real.pi / m := div_nonneg Real.pi_pos.le (Nat.cast_nonneg m)
  have hbud : |b₀| + 16 * (Real.pi / m) * 2 < 1 / 16 := by linarith
  have h := counterFlow_fst_at_lap (arenaForm_isSymplectic N)
    (contMDiff_coupledEnergyFst 0 (exchangeQ S) hg hc) p
    (abs_exchangeEnergy_le hS hSS hg hg01 p) hℓ hbud m hβ₀ 1
    (t := t) (by simpa using ht)
  have hm' : (m : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hm
  have hmul : ((1 : ℕ) : ℝ) * m * (Real.pi / m) = Real.pi := by
    rw [Nat.cast_one, one_mul]
    field_simp
  rw [hmul] at h
  exact h

/-- **Off before.** With the same budgets, at every time within `1/12` of `0` the carrier, the
pointer and the first clock have not moved. -/
theorem countedExchangeFlow_idle (hS : S.IsHermitian) (hSS : S * S = 1)
    (hg : Function.Periodic g 1) (hc : ContDiff ℝ ∞ g) (hg01 : ∀ x, g x ∈ Icc (0 : ℝ) 1)
    (p : KSigma (N + 1)) {m : ℕ} {b₀ : ℝ}
    (hb : |b₀| + 32 * (Real.pi / m) < 1 / 16) {β₀ : ℝ}
    (hβ₀ : |β₀| + 16 * m * |b₀| < 1 / 16) {t : ℝ} (ht : |t| ≤ 1 / 12) :
    (countedExchangeFlow S hg hc (Real.pi / m) m t
      ((p, (((1 / 4 : ℝ) : AddCircle (1 : ℝ)), (b₀ : AddCircle (1 : ℝ)))),
        (((1 / 4 : ℝ) : AddCircle (1 : ℝ)), (β₀ : AddCircle (1 : ℝ))))).1
      = (p, (((1 / 4 : ℝ) : AddCircle (1 : ℝ)), (b₀ : AddCircle (1 : ℝ)))) := by
  have hℓ : 0 ≤ Real.pi / m := div_nonneg Real.pi_pos.le (Nat.cast_nonneg m)
  have hbud : |b₀| + 16 * (Real.pi / m) * 2 < 1 / 16 := by linarith
  have h := counterFlow_fst_at_lap (arenaForm_isSymplectic N)
    (contMDiff_coupledEnergyFst 0 (exchangeQ S) hg hc) p
    (abs_exchangeEnergy_le hS hSS hg hg01 p) hℓ hbud m hβ₀ 0
    (t := t) (by simpa using ht)
  rw [Nat.cast_zero, zero_mul, zero_mul] at h
  exact h.trans (Prod.ext (integralFlow_zero
    ((arenaForm_isSymplectic N).contMDiff_hamiltonianVectorField_tangent
      (contMDiff_coupledEnergyFst 0 (exchangeQ S) hg hc)) p) rfl)

end Exchange

end CSD.RecordLayer

end
