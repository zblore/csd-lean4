/-
Copyright (c) 2026 Zayn Blore. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zayn Blore
-/
module

public import CsdLean4.RecordLayer.ClockedDetector

/-!
# RecordLayer/ClockedExchange: a stage run by a clock torus over many laps; the exchange

**TERM-SCOPE(Hamiltonian)** — this module uses the *restricted* sense of "Hamiltonian";
`specs/TERMS.md` records what is backed and what is not.

**Category:** 7-SigmaLayer (dynamical measurement). The author's programme of 2026-12-13
("Physical origin of quantum measurement"), Task 4, the protocol as one energy. BACKLOG #445.

`ClockedDetector.lean` puts the detector on a clock torus: one lap of the clock is the
measurement of duration `L`. It leaves the exchange out, because an exchange runs for the time
`π` with an energy of size up to `2`, and one lap of a clock torus cannot time that: the window
moves the clock's second angle by the stage energy times the window's height, and that must
stay on the stretch where the clock's ramp has slope `1`.

Here the exposure is spread over many laps. On `S × T²`, a compact symplectic arena and a clock
torus, take the one energy

  `f(τ₂) + w_ℓ(τ₁) · G(s)`,

with `f` the corpus's ramp and `w_ℓ` the lap window whose integral over one lap is `ℓ`. If
`|G(s)| ≤ M` and `|b₀| + 16 ℓ M < 1/16`, the flow is solved for every time
(`lapFlow_apply`). The window's push on the clock's second angle is undone every time the window
shuts, so the budget is a budget for one lap, not for the whole run:

* after `k` laps the arena is at the flow of `G` run for `k ℓ`, and the clock is back exactly
  where it started (`lapFlow_laps`);
* started at `τ₁ = 1/4`, at every time within `1/12` of `k` the arena is at rest at the flow of
  `G` run for `k ℓ` (`lapFlow_fst_at_lap`).

**The exchange.** Its energy `−2⟨Q⟩(x) g(θ₁)` is at most `2` in size at every carrier and every
pointer, for a control `g` with values in `[0, 1]` (`abs_exchangeEnergy_le`). With `ℓ = π / m`
and `|b₀| + 32 π / m < 1/16`, the time-`m` map of the one energy is the exchange run for `π`,
with the clock back where it started (`clockedExchangeFlow_laps`), and around `t = m` the
carrier and pointer are at rest at the finished exchange (`clockedExchangeFlow_done`). No
pointer is assumed ready and no carrier is excluded.

## Main results

* `integral_lapWindow_nat`, `exposure_at_lap` — the exposure after `k` laps.
* `lap_slope` — the budget of one lap is met.
* `lapFlow`, ★★★ `lapFlow_apply`, ★★★ `lapFlow_laps`, ★★ `lapFlow_fst_at_lap`.
* `exchangeQ_mul_self`, `abs_exchangeEnergy_le`, `exchangeCtrl_mem_Icc`,
  `exchangeCtrlNeg_mem_Icc`.
* `clockedExchangeFlow`, ★★★ `clockedExchangeFlow_laps`, ★★ `clockedExchangeFlow_done`,
  `clockedExchangeFlow_idle`, `measurePreserving_clockedExchangeFlow`.

## Exact scope

* **Many laps.** The budget `|b₀| + 32 π / m < 1/16` needs `m > 512 π`, more than `1608` laps.
  The time of the run is `m`.
* **The laps are counted from outside.** The window opens again in every lap. The one energy
  stops nothing after lap `m`: at `t = m` the exchange is finished, and for `|t − m| ≤ 1/12`
  nothing moves the carrier and pointer; after that the exchange goes on.
  `RecordLayer/LapCounter.lean` counts the laps with a second clock torus, and proves that no
  energy of the arena stops a stage for good.
* **One stage.** The detector and the two exchanges are not put on one clock in sequence. With
  their windows at different angles of one clock they would alternate in slices, which is not
  the protocol, since their flows do not commute. `RecordLayer/ClockedProtocol.lean` puts the
  three stages on an outer clock, each exchange as this module's lap machine.
* **The bound on the energy is what is used.** `lapFlow_apply` is for any stage energy `G` of a
  compact symplectic arena with `|G(s)| ≤ M` at the start `s`; `G` is constant along its own
  flow, so the bound is needed at the start only.
* The clock's start is given by real lifts of its angles. The starts that meet the budget have
  positive volume; that volume is not computed.
* The detector's calibration (UA-24) is not used here.

## References

`LF4/ClockedStage.lean` (`clockEnergy`, `hamiltonianFlow_clockEnergy`);
`RecordLayer/ClockedDetector.lean` (`lapWindow`, `integral_lapWindow`, `lapWindow_eq_zero`,
`clockedDetectorFlow`); `RecordLayer/PointerControlledExchange.lean` (`exchangeQ`,
`exchangeFlow`); `RecordLayer/RepeatableBinaryMeasurement.lean` (`exchangeCtrl`,
`exchangeCtrlNeg`, `repeatProtocol`); `RecordLayer/TwoPointerRepeat.lean`
(`measurePreserving_echo_hamiltonianFlow`); `specs/BACKLOG.md` #445; `specs/future-work.md`.
-/

@[expose] public section

noncomputable section

open Projectivization MeasureTheory Set Filter CSD.LF4 DifferentialForm
open scoped Manifold ContDiff LinearAlgebra.Projectivization Matrix.Norms.L2Operator Topology
open scoped Matrix ENNReal

namespace CSD.RecordLayer

/-! ### The exposure after `k` laps -/

/-- **The exposure over `k` laps is `k ℓ`**, from any starting angle. -/
theorem integral_lapWindow_nat (ℓ a : ℝ) (k : ℕ) :
    (∫ u in (0 : ℝ)..k, lapWindow ℓ (a + u)) = k * ℓ := by
  have hc : Continuous fun u : ℝ => lapWindow ℓ (a + u) :=
    (contDiff_lapWindow ℓ).continuous.comp (continuous_const.add continuous_id)
  have hper : Function.Periodic (fun u : ℝ => lapWindow ℓ (a + u)) 1 := fun u => by
    show lapWindow ℓ (a + (u + 1)) = lapWindow ℓ (a + u)
    rw [← add_assoc, lapWindow_periodic ℓ (a + u)]
  induction k with
  | zero => simp
  | succ k ih =>
    have hp := hper.intervalIntegral_add_eq (k : ℝ) 0
    simp only [zero_add] at hp
    rw [integral_lapWindow] at hp
    rw [Nat.cast_succ, ← intervalIntegral.integral_add_adjacent_intervals
      (hc.intervalIntegrable 0 k) (hc.intervalIntegrable k (k + 1)), ih, hp]
    ring

/-- Started at `1/4`, the exposure is `k ℓ` at every time within `1/12` of `k`. -/
theorem exposure_at_lap (ℓ : ℝ) (k : ℕ) {t : ℝ} (ht : |t - k| ≤ 1 / 12) :
    (∫ u in (0 : ℝ)..t, lapWindow ℓ (1 / 4 + u)) = k * ℓ := by
  have hc : Continuous fun u : ℝ => lapWindow ℓ (1 / 4 + u) :=
    (contDiff_lapWindow ℓ).continuous.comp (continuous_const.add continuous_id)
  have ht' := abs_le.mp ht
  have hz : (∫ u in (k : ℝ)..t, lapWindow ℓ (1 / 4 + u)) = 0 := by
    rw [intervalIntegral.integral_congr (μ := volume) (g := fun _ => (0 : ℝ))]
    · simp
    · intro u hu
      have hu' := Set.uIcc_subset_Icc (a₂ := (k : ℝ) - 1 / 12) (b₂ := (k : ℝ) + 1 / 12)
        ⟨by linarith, by linarith⟩ ⟨by linarith, by linarith⟩ hu
      have hper : lapWindow ℓ (1 / 4 + u) = lapWindow ℓ (1 / 4 + (u - k)) := by
        have h := ((lapWindow_periodic ℓ).nat_mul k) (1 / 4 + (u - k))
        rw [← h]
        congr 1
        ring
      show lapWindow ℓ (1 / 4 + u) = 0
      rw [hper]
      exact lapWindow_eq_zero ℓ (by
        rw [add_sub_cancel_left]
        exact abs_le.mpr ⟨by linarith [hu'.1], by linarith [hu'.2]⟩)
  rw [← intervalIntegral.integral_add_adjacent_intervals (hc.intervalIntegrable 0 k)
    (hc.intervalIntegrable k t), hz, add_zero, integral_lapWindow_nat]

/-! ### A stage on the clock, over many laps -/

section Laps

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {S : Type*} [TopologicalSpace S] [ChartedSpace E S] [IsManifold 𝓘(ℝ, E) ∞ S]
  {β : DifferentialForm 𝓘(ℝ, E) S ∞ (Fin 2) ℝ}

omit [TopologicalSpace S] [ChartedSpace E S] [IsManifold 𝓘(ℝ, E) ∞ S] in
/-- **The budget of one lap is met.** If the stage energy is at most `M` in size at `s` and
`|b₀| + 16 ℓ M < 1/16`, the clock's second angle stays where the ramp has slope `1`. -/
theorem lap_slope {G : S → ℝ} {M : ℝ} (s : S) (hM : |G s| ≤ M) {ℓ : ℝ} (hℓ : 0 ≤ ℓ) {b₀ : ℝ}
    (hb : |b₀| + 16 * ℓ * M < 1 / 16) (a₀ r : ℝ) :
    rampF_periodic.deriv_periodic.lift
      ((b₀ - G s * (lapWindow ℓ (a₀ + r) - lapWindow ℓ a₀) : ℝ) : AddCircle (1 : ℝ)) = 1 := by
  rw [Function.Periodic.lift_coe]
  apply deriv_rampF
  have hw1 := lapWindow_nonneg hℓ (a₀ + r)
  have hw2 := lapWindow_le hℓ (a₀ + r)
  have hw3 := lapWindow_nonneg hℓ a₀
  have hw4 := lapWindow_le hℓ a₀
  have hd : |lapWindow ℓ (a₀ + r) - lapWindow ℓ a₀| ≤ 16 * ℓ :=
    abs_le.mpr ⟨by linarith, by linarith⟩
  have hprod : |G s * (lapWindow ℓ (a₀ + r) - lapWindow ℓ a₀)| ≤ M * (16 * ℓ) := by
    rw [abs_mul]
    exact mul_le_mul hM hd (abs_nonneg _) ((abs_nonneg _).trans hM)
  have htri := abs_sub b₀ (G s * (lapWindow ℓ (a₀ + r) - lapWindow ℓ a₀))
  linarith

variable [FiniteDimensional ℝ E] [CompactSpace S] [T2Space S]

/-- **A stage on the clock**: the flow, on the arena and a clock torus, of the one energy
`f(τ₂) + w_ℓ(τ₁) G(s)`. -/
def lapFlow (hβ : β.IsSymplectic) {G : S → ℝ} (hG : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, ℝ) ∞ G)
    (ℓ t : ℝ) : S × KTorus → S × KTorus :=
  (stepForm_isSymplectic hβ).hamiltonianFlow
    (contMDiff_clockEnergy hG (lapWindow_periodic ℓ) (contDiff_lapWindow ℓ) rampF_periodic
      contDiff_rampF) t

/-- ★★★ **The flow of a stage on the clock, in closed form, for every time.** If
`|G(s)| ≤ M` and `|b₀| + 16 ℓ M < 1/16`: the arena is at the flow of `G` run for the exposure
`∫₀ᵗ w_ℓ(a₀ + u) du`, the clock's angle is `a₀ + t`, and its second angle is
`b₀ − G(s) (w_ℓ(a₀ + t) − w_ℓ(a₀))`. -/
theorem lapFlow_apply (hβ : β.IsSymplectic) {G : S → ℝ}
    (hG : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, ℝ) ∞ G) {M : ℝ} (s : S) (hM : |G s| ≤ M) {ℓ : ℝ}
    (hℓ : 0 ≤ ℓ) {b₀ : ℝ} (hb : |b₀| + 16 * ℓ * M < 1 / 16) (a₀ t : ℝ) :
    lapFlow hβ hG ℓ t (s, ((a₀ : AddCircle (1 : ℝ)), (b₀ : AddCircle (1 : ℝ))))
      = (hβ.hamiltonianFlow hG (∫ u in (0 : ℝ)..t, lapWindow ℓ (a₀ + u)) s,
        (((a₀ + t : ℝ) : AddCircle (1 : ℝ)),
          ((b₀ - G s * (lapWindow ℓ (a₀ + t) - lapWindow ℓ a₀) : ℝ) : AddCircle (1 : ℝ)))) := by
  have h := hamiltonianFlow_clockEnergy hβ hG (lapWindow_periodic ℓ) (contDiff_lapWindow ℓ)
    rampF_periodic contDiff_rampF one_ne_zero s a₀ b₀
    (fun r => by simpa only [one_mul, div_one] using lap_slope (G := G) s hM hℓ hb a₀ r) t
  simp only [one_mul, div_one] at h
  exact h

/-- ★★★ **After `k` laps the stage has run for `k ℓ`, and the clock is back.** The budget is
that of one lap. -/
theorem lapFlow_laps (hβ : β.IsSymplectic) {G : S → ℝ}
    (hG : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, ℝ) ∞ G) {M : ℝ} (s : S) (hM : |G s| ≤ M) {ℓ : ℝ}
    (hℓ : 0 ≤ ℓ) {b₀ : ℝ} (hb : |b₀| + 16 * ℓ * M < 1 / 16) (a₀ : ℝ) (k : ℕ) :
    lapFlow hβ hG ℓ k (s, ((a₀ : AddCircle (1 : ℝ)), (b₀ : AddCircle (1 : ℝ))))
      = (hβ.hamiltonianFlow hG (k * ℓ) s,
        ((a₀ : AddCircle (1 : ℝ)), (b₀ : AddCircle (1 : ℝ)))) := by
  have hk : ((k : ℝ) : AddCircle (1 : ℝ)) = 0 := by
    have h : ((k • (1 : ℝ) : ℝ) : AddCircle (1 : ℝ)) = 0 := by
      rw [AddCircle.coe_nsmul, AddCircle.coe_period, nsmul_zero]
    simpa using h
  have hc : ((a₀ + k : ℝ) : AddCircle (1 : ℝ)) = a₀ := by
    rw [AddCircle.coe_add, hk, add_zero]
  have hw : lapWindow ℓ (a₀ + k) = lapWindow ℓ a₀ := by
    have h := ((lapWindow_periodic ℓ).nat_mul k) a₀
    rwa [mul_one] at h
  rw [lapFlow_apply hβ hG s hM hℓ hb a₀ k, integral_lapWindow_nat, hw, sub_self, mul_zero,
    sub_zero, hc]

/-- ★★ **At rest around every whole lap.** Started at `τ₁ = 1/4`, at every time within `1/12`
of `k` the arena is at the flow of `G` run for `k ℓ`. -/
theorem lapFlow_fst_at_lap (hβ : β.IsSymplectic) {G : S → ℝ}
    (hG : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, ℝ) ∞ G) {M : ℝ} (s : S) (hM : |G s| ≤ M) {ℓ : ℝ}
    (hℓ : 0 ≤ ℓ) {b₀ : ℝ} (hb : |b₀| + 16 * ℓ * M < 1 / 16) (k : ℕ) {t : ℝ}
    (ht : |t - k| ≤ 1 / 12) :
    (lapFlow hβ hG ℓ t
      (s, (((1 / 4 : ℝ) : AddCircle (1 : ℝ)), (b₀ : AddCircle (1 : ℝ))))).1
      = hβ.hamiltonianFlow hG (k * ℓ) s := by
  rw [lapFlow_apply hβ hG s hM hℓ hb (1 / 4) t, exposure_at_lap ℓ k ht]

end Laps

/-! ### The exchange on the clock -/

section Exchange

variable {N : ℕ} {g : ℝ → ℝ} {S : Matrix (Fin (N + 1)) (Fin (N + 1)) ℂ}

/-- The generator of an exchange is a projector. -/
theorem exchangeQ_mul_self (hSS : S * S = 1) : exchangeQ S * exchangeQ S = exchangeQ S := by
  unfold exchangeQ
  rw [add_mul, mul_add, mul_add, smul_mul_smul_comm, smul_mul_smul_comm, smul_mul_smul_comm,
    smul_mul_smul_comm, hSS, one_mul, one_mul, mul_one]
  module

/-- **The exchange's energy is at most `2` in size**, at every carrier and every pointer, for a
control with values in `[0, 1]`. -/
theorem abs_exchangeEnergy_le (hS : S.IsHermitian) (hSS : S * S = 1)
    (hg : Function.Periodic g 1) (hg01 : ∀ x, g x ∈ Icc (0 : ℝ) 1) (p : KSigma (N + 1)) :
    |coupledEnergyFst 0 (exchangeQ S) hg p| ≤ 2 := by
  have he0 := expectation_nonneg_of_idempotent (exchangeQ_isHermitian hS)
    (exchangeQ_mul_self hSS) p.1
  have he1 := expectation_le_one_of_idempotent (exchangeQ_isHermitian hS)
    (exchangeQ_mul_self hSS) p.1
  have hc := hg01 (rep p.2.1)
  have hE : coupledEnergyFst 0 (exchangeQ S) hg p
      = -2 * expectation (exchangeQ S) p.1 * g (rep p.2.1) := by
    show schrodingerHamiltonian 0 p.1 + schrodingerHamiltonian (exchangeQ S) p.1 * hg.lift p.2.1
      = _
    rw [schrodingerHamiltonian_zero_matrix, zero_add, lift_eq_rep hg]
    rfl
  rw [hE]
  have h1 := mul_nonneg he0 hc.1
  have h2 : expectation (exchangeQ S) p.1 * g (rep p.2.1) ≤ 1 := by
    have h := mul_le_mul he1 hc.2 hc.1 zero_le_one
    linarith
  exact abs_le.mpr ⟨by nlinarith, by nlinarith⟩

/-- The control of the protocol has values in `[0, 1]`. -/
theorem exchangeCtrl_mem_Icc (u w x : ℝ) : exchangeCtrl u w x ∈ Icc (0 : ℝ) 1 :=
  ⟨Real.smoothTransition.nonneg _, Real.smoothTransition.le_one _⟩

/-- The control of the other branch has values in `[0, 1]`. -/
theorem exchangeCtrlNeg_mem_Icc (u w x : ℝ) : exchangeCtrlNeg u w x ∈ Icc (0 : ℝ) 1 := by
  have h := exchangeCtrl_mem_Icc u w x
  exact ⟨sub_nonneg.mpr h.2, by unfold exchangeCtrlNeg; linarith [h.1]⟩

/-- **The exchange on the clock**: the flow, on carrier, pointer and clock, of the one energy
`f(τ₂) + w_ℓ(τ₁) (−2⟨Q⟩(x) g(θ₁))`. -/
def clockedExchangeFlow (S : Matrix (Fin (N + 1)) (Fin (N + 1)) ℂ)
    (hg : Function.Periodic g 1) (hc : ContDiff ℝ ∞ g) (ℓ t : ℝ) : EchoSigma N → EchoSigma N :=
  lapFlow (arenaForm_isSymplectic N) (contMDiff_coupledEnergyFst 0 (exchangeQ S) hg hc) ℓ t

/-- ★★★ **`m` laps are the exchange run for `π`, and the clock returns.** With the exposure
`π / m` per lap and `|b₀| + 32 π / m < 1/16`, the time-`m` map of the one energy takes carrier
and pointer to the exchange's flow at `π` and leaves the clock exactly where it started, from
every carrier and every pointer. -/
theorem clockedExchangeFlow_laps (hS : S.IsHermitian) (hSS : S * S = 1)
    (hg : Function.Periodic g 1) (hc : ContDiff ℝ ∞ g) (hg01 : ∀ x, g x ∈ Icc (0 : ℝ) 1)
    (p : KSigma (N + 1)) {m : ℕ} (hm : m ≠ 0) {b₀ : ℝ}
    (hb : |b₀| + 32 * (Real.pi / m) < 1 / 16) (a₀ : ℝ) :
    clockedExchangeFlow S hg hc (Real.pi / m) m
        (p, ((a₀ : AddCircle (1 : ℝ)), (b₀ : AddCircle (1 : ℝ))))
      = (exchangeFlow S hg hc Real.pi p,
        ((a₀ : AddCircle (1 : ℝ)), (b₀ : AddCircle (1 : ℝ)))) := by
  have hℓ : 0 ≤ Real.pi / m := div_nonneg Real.pi_pos.le (Nat.cast_nonneg m)
  have hbud : |b₀| + 16 * (Real.pi / m) * 2 < 1 / 16 := by linarith
  have h := lapFlow_laps (arenaForm_isSymplectic N)
    (contMDiff_coupledEnergyFst 0 (exchangeQ S) hg hc) p
    (abs_exchangeEnergy_le hS hSS hg hg01 p) hℓ hbud a₀ m
  have hm' : (m : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hm
  have hmul : (m : ℝ) * (Real.pi / m) = Real.pi := by field_simp
  rw [hmul] at h
  exact h

/-- ★★ **Off after.** Started at `τ₁ = 1/4`, at every time within `1/12` of `m` the carrier and
pointer are at rest at the exchange's flow at `π`. -/
theorem clockedExchangeFlow_done (hS : S.IsHermitian) (hSS : S * S = 1)
    (hg : Function.Periodic g 1) (hc : ContDiff ℝ ∞ g) (hg01 : ∀ x, g x ∈ Icc (0 : ℝ) 1)
    (p : KSigma (N + 1)) {m : ℕ} (hm : m ≠ 0) {b₀ : ℝ}
    (hb : |b₀| + 32 * (Real.pi / m) < 1 / 16) {t : ℝ} (ht : |t - m| ≤ 1 / 12) :
    (clockedExchangeFlow S hg hc (Real.pi / m) t
      (p, (((1 / 4 : ℝ) : AddCircle (1 : ℝ)), (b₀ : AddCircle (1 : ℝ))))).1
      = exchangeFlow S hg hc Real.pi p := by
  have hℓ : 0 ≤ Real.pi / m := div_nonneg Real.pi_pos.le (Nat.cast_nonneg m)
  have hbud : |b₀| + 16 * (Real.pi / m) * 2 < 1 / 16 := by linarith
  have h := lapFlow_fst_at_lap (arenaForm_isSymplectic N)
    (contMDiff_coupledEnergyFst 0 (exchangeQ S) hg hc) p
    (abs_exchangeEnergy_le hS hSS hg hg01 p) hℓ hbud m ht
  have hm' : (m : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hm
  have hmul : (m : ℝ) * (Real.pi / m) = Real.pi := by field_simp
  rw [hmul] at h
  exact h

/-- **Off before.** Started at `τ₁ = 1/4`, the carrier and pointer have not moved at any time
within `1/12` of `0`. -/
theorem clockedExchangeFlow_idle (hS : S.IsHermitian) (hSS : S * S = 1)
    (hg : Function.Periodic g 1) (hc : ContDiff ℝ ∞ g) (hg01 : ∀ x, g x ∈ Icc (0 : ℝ) 1)
    (p : KSigma (N + 1)) {ℓ : ℝ} (hℓ : 0 ≤ ℓ) {b₀ : ℝ} (hb : |b₀| + 32 * ℓ < 1 / 16) {t : ℝ}
    (ht : |t| ≤ 1 / 12) :
    (clockedExchangeFlow S hg hc ℓ t
      (p, (((1 / 4 : ℝ) : AddCircle (1 : ℝ)), (b₀ : AddCircle (1 : ℝ))))).1 = p := by
  have hbud : |b₀| + 16 * ℓ * 2 < 1 / 16 := by linarith
  have h := lapFlow_fst_at_lap (arenaForm_isSymplectic N)
    (contMDiff_coupledEnergyFst 0 (exchangeQ S) hg hc) p
    (abs_exchangeEnergy_le hS hSS hg hg01 p) hℓ hbud 0
    (t := t) (by simpa using ht)
  rw [Nat.cast_zero, zero_mul] at h
  exact h.trans (integralFlow_zero
    ((arenaForm_isSymplectic N).contMDiff_hamiltonianVectorField_tangent
      (contMDiff_coupledEnergyFst 0 (exchangeQ S) hg hc)) p)

set_option synthInstance.maxSize 1024 in
/-- The flow of the one energy preserves the symplectic volume of carrier, pointer and clock. -/
theorem measurePreserving_clockedExchangeFlow (S : Matrix (Fin (N + 1)) (Fin (N + 1)) ℂ)
    (hg : Function.Periodic g 1) (hc : ContDiff ℝ ∞ g) (ℓ t : ℝ) :
    MeasurePreserving (clockedExchangeFlow S hg hc ℓ t) (echoVolume N) (echoVolume N) :=
  measurePreserving_echo_hamiltonianFlow
    (contMDiff_clockEnergy (contMDiff_coupledEnergyFst 0 (exchangeQ S) hg hc)
      (lapWindow_periodic ℓ) (contDiff_lapWindow ℓ) rampF_periodic contDiff_rampF) t

end Exchange

end CSD.RecordLayer

end
