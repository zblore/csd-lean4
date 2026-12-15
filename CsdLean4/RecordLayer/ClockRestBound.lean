/-
Copyright (c) 2026 Zayn Blore. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zayn Blore
-/
module

public import CsdLean4.LF4.ClockedStage

/-!
# RecordLayer/ClockRestBound: how long a clocked stage can rest in each lap

**TERM-SCOPE(Hamiltonian)** — this module uses the *restricted* sense of "Hamiltonian";
`specs/TERMS.md` records what is backed and what is not.

**Category:** 7-SigmaLayer (dynamical measurement). The author's programme of 2026-12-13
("Physical origin of quantum measurement"), Task 4, the protocol as one energy. BACKLOG #445.

A stage switched by a clock is the flow of `g(σ₂) + w(σ₁) G(s)` (`LF4/ClockedStage.lean`). Where
the clock runs uniformly, that is, where the slope of `g` is a constant `κ ≠ 0` at every value
that the clock's second angle takes, the flow has the closed form of
`hamiltonianFlow_clockEnergy`: the second angle is `b₀ − G(s) (w(a₀ + κ t) − w(a₀)) / κ`, and
the arena does not move while the window `w` is shut
(`hamiltonianFlow_clockEnergy_fst_eq_of_shut`).

That uniformity limits the window. A periodic `g` cannot have the slope `κ ≠ 0` all round the
circle, so the second angle's lift moves by less than one turn (`abs_sub_lt_one_of_slope`), and
hence `|G(s)| · |w(x) − w(y)| < |κ|` for all `x, y` (`abs_mul_window_lt`). A window that is
shut somewhere is therefore lower than `|κ| / |G(s)|` everywhere, and a low window with integral
`L` over a lap must be open on a long part of the lap.

## Main results

* ★★ `abs_sub_lt_one_of_slope` — a uniformly running clock's second angle moves by less than
  one turn.
* ★★ `abs_mul_window_lt` — `|γ| · |w x − w y| < |κ|`.
* `integral_le_mul_volume_support` — a window below `H` with integral `L` is open on a set of
  measure at least `L / H`.
* ★★★ `abs_mul_exposure_le` — **the bound**: `|γ| · ∫₀¹ w ≤ |κ| · |{x ∈ (0, 1] : w x ≠ 0}|`.
* ★★★ `volume_shut_le` — the part of a lap on which the window is shut is at most
  `1 − |γ| (∫₀¹ w) / |κ|`.
* `abs_sub_mul_exposure_le` — for two starts on the same clock:
  `|γ₁ − γ₂| · ∫₀¹ w ≤ 2 |κ| · |{w ≠ 0}|`.
* `clockedStage_shut_le` — the statement for the stage energy `G` at the arena point `s`.

Here `γ = G(s)` is the value of the stage energy at the start. The exposure of the arena to `G`
in one lap, in time, is `Λ = (∫₀¹ w) / |κ|`. So the bound reads: **the stage runs for more than
the fraction `Λ |G(s)|` of each lap, and rests for at most `1 − Λ |G(s)|` of it**.

## Exact scope

* **Proved.** For one stage on one clock, from every start at which the clock runs uniformly
  for all times (the hypothesis of `hamiltonianFlow_clockEnergy`), with a window that is
  nonnegative and shut somewhere.
* **The bound is at the value `G(s)`, not at the flow of `G`.** Adding a constant to `G` does not
  change its flow and changes `G(s)`. At a start with `G(s) = 0` the bound is empty. For two
  starts on the same clock the difference `G(s₁) − G(s₂)` enters
  (`abs_sub_mul_exposure_le`), which no constant removes.
* **Not proved.** Nothing for a clock that does not run uniformly: there the closed form is not
  available and no bound is given. Nothing for the stages lapped on an inner clock under an
  outer clock (`LapCounter.lean`, `ClockedSequence.lean`), where the energy that the outer clock
  sees is the inner clock's second angle and can be `0`. No bound on the time of return of
  `LapCounter.lean`.
* The detector's calibration (UA-24) is not used. The weight is not derived.

## References

`LF4/ClockedStage.lean` (`clockEnergy`, `hamiltonianFlow_clockEnergy`,
`hamiltonianFlow_clockEnergy_fst_eq_of_shut`); `RecordLayer/LapCounter.lean`
(`ae_eq_of_eventually_eq`: no stop for good); `RecordLayer/ClockedDetector.lean`;
`specs/BACKLOG.md` #445; `specs/future-work.md`.
-/

@[expose] public section

noncomputable section

open MeasureTheory Set
open scoped ContDiff

namespace CSD.RecordLayer

variable {g w : ℝ → ℝ} {κ : ℝ}

/-- ★★ **A uniformly running clock's second angle moves by less than one turn.** If a periodic
`g` has the slope `κ ≠ 0` at every value of a continuous path `φ`, two values of `φ` differ by
less than `1`: otherwise the slope would be `κ` all round the circle. -/
theorem abs_sub_lt_one_of_slope (hg : Function.Periodic g 1) (hcg : ContDiff ℝ ∞ g)
    (hκ : κ ≠ 0) {φ : ℝ → ℝ} (hφ : Continuous φ)
    (hslope : ∀ r : ℝ, hg.deriv_periodic.lift ((φ r : ℝ) : AddCircle (1 : ℝ)) = κ)
    (r₁ r₂ : ℝ) : |φ r₁ - φ r₂| < 1 := by
  by_contra hge
  rw [not_lt] at hge
  have hd : ∀ y ∈ Set.uIcc (φ r₁) (φ r₂), deriv g y = κ := by
    intro y hy
    obtain ⟨r, -, rfl⟩ := intermediate_value_uIcc (hφ.continuousOn (s := Set.uIcc r₁ r₂)) hy
    have h := hslope r
    rwa [hg.deriv_periodic.lift_coe] at h
  obtain ⟨c, hc⟩ : ∃ c, Set.Icc c (c + 1) ⊆ Set.uIcc (φ r₁) (φ r₂) := by
    rcases le_total (φ r₁) (φ r₂) with h | h
    · refine ⟨φ r₁, ?_⟩
      rw [Set.uIcc_of_le h]
      rw [abs_sub_comm, abs_of_nonneg (sub_nonneg.2 h)] at hge
      exact Set.Icc_subset_Icc le_rfl (by linarith)
    · refine ⟨φ r₂, ?_⟩
      rw [Set.uIcc_of_ge h]
      rw [abs_of_nonneg (sub_nonneg.2 h)] at hge
      exact Set.Icc_subset_Icc le_rfl (by linarith)
  obtain ⟨x, hx, hxd⟩ := exists_deriv_eq_slope g (by linarith : c < c + 1)
    hcg.continuous.continuousOn (hcg.differentiable (by simp)).differentiableOn
  rw [hd x (hc ⟨hx.1.le, hx.2.le⟩), hg c, sub_self, zero_div] at hxd
  exact hκ hxd

/-- ★★ **The window of a uniformly running clock.** If the slope of `g` is `κ` at every value
that `b₀ − γ (w(a₀ + κ r) − w(a₀)) / κ` takes, then `|γ| · |w x − w y| < |κ|` for all `x`,
`y`. -/
theorem abs_mul_window_lt (hg : Function.Periodic g 1) (hcg : ContDiff ℝ ∞ g) (hκ : κ ≠ 0)
    (hcw : Continuous w) (γ a₀ b₀ : ℝ)
    (hslope : ∀ r : ℝ, hg.deriv_periodic.lift
      ((b₀ - γ * (w (a₀ + κ * r) - w a₀) / κ : ℝ) : AddCircle (1 : ℝ)) = κ) (x y : ℝ) :
    |γ| * |w x - w y| < |κ| := by
  have h := abs_sub_lt_one_of_slope hg hcg hκ
    (φ := fun r => b₀ - γ * (w (a₀ + κ * r) - w a₀) / κ) (by fun_prop) hslope
    ((x - a₀) / κ) ((y - a₀) / κ)
  have e1 : a₀ + κ * ((x - a₀) / κ) = x := by
    field_simp
    ring
  have e2 : a₀ + κ * ((y - a₀) / κ) = y := by
    field_simp
    ring
  simp only [e1, e2] at h
  have e : b₀ - γ * (w x - w a₀) / κ - (b₀ - γ * (w y - w a₀) / κ)
      = -(γ * (w x - w y)) / κ := by ring
  rw [e, abs_div, abs_neg, abs_mul, div_lt_one (abs_pos.2 hκ)] at h
  exact h

/-- A window below `H` is open on a set of measure at least its integral over `H`. -/
theorem integral_le_mul_volume_support (hcw : Continuous w) {H : ℝ} (hH : ∀ x, w x ≤ H) :
    ∫ x in (0 : ℝ)..1, w x
      ≤ H * (volume (Set.Ioc (0 : ℝ) 1 ∩ {x | w x ≠ 0})).toReal := by
  have hA : MeasurableSet {x | w x ≠ 0} := (isOpen_ne_fun hcw continuous_const).measurableSet
  have hfin : volume (Set.Ioc (0 : ℝ) 1 ∩ {x | w x ≠ 0}) ≠ ⊤ :=
    ((measure_mono Set.inter_subset_left).trans_lt (by simp)).ne
  have e : ∫ x in Set.Ioc (0 : ℝ) 1, w x = ∫ x in Set.Ioc (0 : ℝ) 1 ∩ {x | w x ≠ 0}, w x := by
    rw [← setIntegral_indicator hA]
    congr 1
    ext x
    by_cases h : w x = 0 <;> simp [Set.indicator, h]
  rw [intervalIntegral.integral_of_le zero_le_one, e]
  have hint : IntegrableOn w (Set.Ioc (0 : ℝ) 1 ∩ {x | w x ≠ 0}) :=
    (hcw.integrableOn_Ioc (a := 0) (b := 1)).mono_set Set.inter_subset_left
  have hconst : IntegrableOn (fun _ : ℝ => H) (Set.Ioc (0 : ℝ) 1 ∩ {x | w x ≠ 0}) :=
    integrableOn_const hfin
  refine (setIntegral_mono hint hconst hH).trans (le_of_eq ?_)
  rw [setIntegral_const, smul_eq_mul, mul_comm]
  rfl

/-- ★★★ **The bound on the rest.** A nonnegative window that is shut somewhere, on a clock that
runs uniformly with slope `κ` from the start with stage energy `γ`: the measure of the part of a
lap on which the window is open is at least `|γ| (∫₀¹ w) / |κ|`. -/
theorem abs_mul_exposure_le (hg : Function.Periodic g 1) (hcg : ContDiff ℝ ∞ g) (hκ : κ ≠ 0)
    (hcw : Continuous w) (hw0 : ∀ x, 0 ≤ w x) {z : ℝ} (hz : w z = 0) (γ a₀ b₀ : ℝ)
    (hslope : ∀ r : ℝ, hg.deriv_periodic.lift
      ((b₀ - γ * (w (a₀ + κ * r) - w a₀) / κ : ℝ) : AddCircle (1 : ℝ)) = κ) :
    |γ| * ∫ x in (0 : ℝ)..1, w x
      ≤ |κ| * (volume (Set.Ioc (0 : ℝ) 1 ∩ {x | w x ≠ 0})).toReal := by
  rcases eq_or_ne γ 0 with rfl | hγ
  · rw [abs_zero, zero_mul]
    positivity
  have hγ' : 0 < |γ| := abs_pos.2 hγ
  have hH : ∀ x, w x ≤ |κ| / |γ| := fun x => by
    have h := abs_mul_window_lt hg hcg hκ hcw γ a₀ b₀ hslope x z
    rw [hz, sub_zero, abs_of_nonneg (hw0 x)] at h
    rw [le_div_iff₀ hγ']
    linarith [mul_comm |γ| (w x)]
  have h := integral_le_mul_volume_support hcw hH
  calc |γ| * ∫ x in (0 : ℝ)..1, w x
      ≤ |γ| * (|κ| / |γ| * (volume (Set.Ioc (0 : ℝ) 1 ∩ {x | w x ≠ 0})).toReal) :=
        mul_le_mul_of_nonneg_left h hγ'.le
    _ = |κ| * (volume (Set.Ioc (0 : ℝ) 1 ∩ {x | w x ≠ 0})).toReal := by
        field_simp

/-- ★★★ **The part of a lap on which the window is shut** is at most
`1 − |γ| (∫₀¹ w) / |κ|`. -/
theorem volume_shut_le (hg : Function.Periodic g 1) (hcg : ContDiff ℝ ∞ g) (hκ : κ ≠ 0)
    (hcw : Continuous w) (hw0 : ∀ x, 0 ≤ w x) {z : ℝ} (hz : w z = 0) (γ a₀ b₀ : ℝ)
    (hslope : ∀ r : ℝ, hg.deriv_periodic.lift
      ((b₀ - γ * (w (a₀ + κ * r) - w a₀) / κ : ℝ) : AddCircle (1 : ℝ)) = κ) :
    (volume (Set.Ioc (0 : ℝ) 1 ∩ {x | w x = 0})).toReal
      ≤ 1 - |γ| * (∫ x in (0 : ℝ)..1, w x) / |κ| := by
  have hA : MeasurableSet {x | w x ≠ 0} := (isOpen_ne_fun hcw continuous_const).measurableSet
  have hfin : ∀ B : Set ℝ, volume (Set.Ioc (0 : ℝ) 1 ∩ B) ≠ ⊤ := fun B =>
    ((measure_mono Set.inter_subset_left).trans_lt (by simp)).ne
  have hdiff : Set.Ioc (0 : ℝ) 1 \ {x | w x ≠ 0} = Set.Ioc (0 : ℝ) 1 ∩ {x | w x = 0} := by
    ext x
    simp
  have hsplit := measure_inter_add_sdiff (μ := volume) (Set.Ioc (0 : ℝ) 1) hA
  rw [hdiff, Real.volume_Ioc, sub_zero, ENNReal.ofReal_one] at hsplit
  have hreal := congrArg ENNReal.toReal hsplit
  rw [ENNReal.toReal_add (hfin _) (hfin _), ENNReal.toReal_one] at hreal
  have hb := abs_mul_exposure_le hg hcg hκ hcw hw0 hz γ a₀ b₀ hslope
  have hκ' : 0 < |κ| := abs_pos.2 hκ
  have hdiv : |γ| * (∫ x in (0 : ℝ)..1, w x) / |κ|
      ≤ (volume (Set.Ioc (0 : ℝ) 1 ∩ {x | w x ≠ 0})).toReal := by
    rw [div_le_iff₀ hκ']
    linarith [mul_comm |κ| (volume (Set.Ioc (0 : ℝ) 1 ∩ {x | w x ≠ 0})).toReal]
  linarith

/-- **Two starts on the same clock.** If the clock runs uniformly from two starts with stage
energies `γ₁` and `γ₂`, the open part of a lap has measure at least
`|γ₁ − γ₂| (∫₀¹ w) / (2 |κ|)`. Adding a constant to the stage energy does not change this. -/
theorem abs_sub_mul_exposure_le (hg : Function.Periodic g 1) (hcg : ContDiff ℝ ∞ g)
    (hκ : κ ≠ 0) (hcw : Continuous w) (hw0 : ∀ x, 0 ≤ w x) {z : ℝ} (hz : w z = 0)
    (γ₁ a₁ b₁ γ₂ a₂ b₂ : ℝ)
    (h₁ : ∀ r : ℝ, hg.deriv_periodic.lift
      ((b₁ - γ₁ * (w (a₁ + κ * r) - w a₁) / κ : ℝ) : AddCircle (1 : ℝ)) = κ)
    (h₂ : ∀ r : ℝ, hg.deriv_periodic.lift
      ((b₂ - γ₂ * (w (a₂ + κ * r) - w a₂) / κ : ℝ) : AddCircle (1 : ℝ)) = κ) :
    |γ₁ - γ₂| * ∫ x in (0 : ℝ)..1, w x
      ≤ 2 * |κ| * (volume (Set.Ioc (0 : ℝ) 1 ∩ {x | w x ≠ 0})).toReal := by
  have e₁ := abs_mul_exposure_le hg hcg hκ hcw hw0 hz γ₁ a₁ b₁ h₁
  have e₂ := abs_mul_exposure_le hg hcg hκ hcw hw0 hz γ₂ a₂ b₂ h₂
  have hI : 0 ≤ ∫ x in (0 : ℝ)..1, w x :=
    intervalIntegral.integral_nonneg zero_le_one fun x _ => hw0 x
  have hab : |γ₁ - γ₂| ≤ |γ₁| + |γ₂| := abs_sub γ₁ γ₂
  nlinarith [mul_le_mul_of_nonneg_right hab hI]

/-- **The bound for a clocked stage.** Under the hypothesis of `hamiltonianFlow_clockEnergy` at
the arena point `s`, with a nonnegative window that is shut somewhere: the window is shut on at
most `1 − |G(s)| (∫₀¹ w) / |κ|` of each lap. While it is shut the arena does not move
(`hamiltonianFlow_clockEnergy_fst_eq_of_shut`). -/
theorem clockedStage_shut_le {S : Type*} (G : S → ℝ) (hg : Function.Periodic g 1)
    (hcg : ContDiff ℝ ∞ g) (hκ : κ ≠ 0) (hcw : ContDiff ℝ ∞ w) (hw0 : ∀ x, 0 ≤ w x) {z : ℝ}
    (hz : w z = 0) (s : S) (a₀ b₀ : ℝ)
    (hslope : ∀ r : ℝ, hg.deriv_periodic.lift
      ((b₀ - G s * (w (a₀ + κ * r) - w a₀) / κ : ℝ) : AddCircle (1 : ℝ)) = κ) :
    (volume (Set.Ioc (0 : ℝ) 1 ∩ {x | w x = 0})).toReal
      ≤ 1 - |G s| * (∫ x in (0 : ℝ)..1, w x) / |κ| :=
  volume_shut_le hg hcg hκ hcw.continuous hw0 hz (G s) a₀ b₀ hslope

end CSD.RecordLayer

end
