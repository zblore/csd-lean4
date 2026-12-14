/-
Copyright (c) 2026 Zayn Blore. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zayn Blore
-/
module

public import CsdLean4.RecordLayer.LapCounter
public import CsdLean4.RecordLayer.ArcWindow
public import CsdLean4.Mathlib.Geometry.Manifold.HamiltonianFlowLocality

/-!
# RecordLayer/ClockedProtocol: the protocol as one energy

**TERM-SCOPE(Hamiltonian)** — this module uses the *restricted* sense of "Hamiltonian";
`specs/TERMS.md` records what is backed and what is not.

**Category:** 7-SigmaLayer (dynamical measurement). The author's programme of 2026-12-13
("Physical origin of quantum measurement"), Task 4, the protocol as one energy. BACKLOG #445.

The protocol of `RepeatableBinaryMeasurement.lean` is three flows in sequence: the detector for
the time `L`, the exchange `S_y` for the time `π`, the exchange `S_n` for the time `π`. They do
not commute, and until now the sequence was switched from outside. Here it is the time-`1` map
of one energy that does not depend on time.

**Three stages on one clock.** Over a compact symplectic arena `S` add a clock torus
`(σ₁, σ₂)` and take

  `f(σ₂) + w₁(σ₁) G₁(s) + w₂(σ₁) G₂(s) + w₃(σ₁) G₃(s)`,

with three smooth windows open only near `σ₁ = 1/6`, `1/2`, `5/6`, of integrals `L₁`, `L₂`,
`L₃` over a lap. Between the windows all three are shut on an arc, so on each third of the lap
the energy is, on an open set, the one-stage energy of `LF4/ClockedStage.lean`. By the
locality of Hamiltonian flows the lap is the three one-stage flows in sequence
(`seqFlow_one`): the arena is at `Φ^{G₃}_{L₃} ∘ Φ^{G₂}_{L₂} ∘ Φ^{G₁}_{L₁}` and the clock is
back exactly where it started. The budget of stage `k` is `|b₀| + 16 L_k M_k < 1/16`, with
`M_k` a bound on `|G_k|` at the point where stage `k` begins.

**The protocol.** The arena is carrier, pointer and an inner clock. Stage 1 is the detector's
energy. Stages 2 and 3 are the lap machines of `ClockedExchange.lean` for the two exchanges,
on the same inner clock; each is run for `m` of its laps, and its energy at the point where its
stage begins is the inner clock's second angle (`clockEnergy_quarter`), so the outer budget does
not see the size of the exchanges' energies. The time-`1` map of the one energy is
`repeatProtocol` on carrier and pointer, with both clocks back where they started
(`protocolFlow_one`).

## Main results

* `slotMass`, `slotWindow`, `integral_slotWindow`, `slotWindow_eq_zero_of_far`,
  `exposure_slot` — the three windows.
* `slotFar`, `isOpen_slotFar`, `seqEnergy`, `contMDiff_seqEnergy`.
* ★★ `seqPiece` — one third of the lap is one stage.
* `seqFlow`, ★★★ `seqFlow_one` — the lap is the three stages in sequence.
* `protocolFlow`, ★★★ `protocolFlow_one` — the protocol is the time-`1` map of one energy.
* `protocolFlow_record_yes_iff` — the record after the lap.

## Exact scope

* **The time-`1` map.** The statement is at `t = 1`. Near `t = 1` all three windows are shut
  and nothing moves; that rest is not stated. In the next lap the protocol runs again, and by
  `tower_ae_eq_of_eventually_eq` no energy of the arena could stop it for good.
* **Budgets.** `|b₀| + 32 π / m < 1/16` for the inner clock, so `m > 512 π`;
  `|β₀| + 16 m |b₀| < 1/16` and `|β₀| + 3 L / 2 < 1/16` for the outer clock. The exchanges'
  windows on the outer clock have height up to `16 m`.
* **The pointer's second angle is ready**, `θ₂ ∈ (0, 1/32]`, as for the detector on a clock.
  The first angle is not restricted, and no carrier is excluded.
* **One run of the protocol.** The chain of `n + 1` runs with its record-controlled energies is
  in `RecordLayer/ClockedChain.lean`.
* **Three stages.** `seqFlow_one` is for three stage energies of any compact symplectic arena;
  the number three is fixed by the windows. `RecordLayer/ClockedSequence.lean` has any number
  of stages.
* The clocks' starts are given by real lifts of their angles. The starts that meet the budgets
  have positive volume; that volume is not computed.
* The detector's calibration (UA-24) is assumed in the reading of the record, as before. The
  weight is not derived.

## References

`LF4/ClockedStage.lean` (`clockEnergy`, `hamiltonianFlow_clockEnergy`);
`Mathlib/Geometry/Manifold/HamiltonianFlowLocality.lean`
(`IsSymplectic.hamiltonianFlow_eq_of_eqOn_isOpen`); `RecordLayer/ArcWindow.lean`
(`arcWindow`, `arcWindow_eq_one`, `cos_two_pi_mul_le_of_le_abs`);
`RecordLayer/ClockedExchange.lean` (`lapFlow_laps`, `clockedExchangeFlow_laps`);
`RecordLayer/LapCounter.lean` (`clockEnergy_quarter`, `tower_ae_eq_of_eventually_eq`);
`RecordLayer/RepeatableBinaryMeasurement.lean` (`repeatProtocol`);
`LF4/PointerTower.lean` (`hamiltonianFlow_fstEnergy`);
`specs/unified-record-spacetime-plan.md` (UA-24); `specs/BACKLOG.md` #445;
`specs/future-work.md`.
-/

@[expose] public section

noncomputable section

open Projectivization MeasureTheory Set Filter CSD.LF4 DifferentialForm
open scoped Manifold ContDiff LinearAlgebra.Projectivization Matrix.Norms.L2Operator Topology
open scoped Matrix ENNReal

namespace CSD.RecordLayer

/-! ### Three windows on one clock -/

/-- The integral over a lap of the window's shape. -/
def slotMass : ℝ := ∫ x in (0 : ℝ)..1, arcWindow 0 (1 / 8) (1 / 16) x

theorem slotMass_ge : 1 / 16 ≤ slotMass := by
  have hc := (contDiff_arcWindow 0 (1 / 8) (1 / 16)).continuous
  have h1 : (∫ x in (0 : ℝ)..(1 / 16), arcWindow 0 (1 / 8) (1 / 16) x) = 1 / 16 := by
    have he : ∀ x ∈ Set.uIcc (0 : ℝ) (1 / 16),
        arcWindow 0 (1 / 8) (1 / 16) x = (fun _ : ℝ => (1 : ℝ)) x := by
      intro x hx
      rw [Set.uIcc_of_le (by norm_num : (0 : ℝ) ≤ 1 / 16)] at hx
      exact arcWindow_eq_one (by norm_num) (by norm_num) (by norm_num)
        (by rw [sub_zero, abs_of_nonneg hx.1]; exact hx.2)
    rw [intervalIntegral.integral_congr (μ := volume) he, intervalIntegral.integral_const]
    norm_num
  have h2 : 0 ≤ ∫ x in (1 / 16 : ℝ)..1, arcWindow 0 (1 / 8) (1 / 16) x :=
    intervalIntegral.integral_nonneg (by norm_num) fun x _ => arcWindow_nonneg _ _ _ x
  have h3 := intervalIntegral.integral_add_adjacent_intervals
    (hc.intervalIntegrable (μ := volume) 0 (1 / 16)) (hc.intervalIntegrable (1 / 16) 1)
  unfold slotMass
  linarith

theorem slotMass_pos : 0 < slotMass := by linarith [slotMass_ge]

/-- **A window about the angle `c`**: `0` at distance between `1/8` and `7/8` from `c`, with
integral `L` over a lap. -/
def slotWindow (c L x : ℝ) : ℝ := L / slotMass * arcWindow c (1 / 8) (1 / 16) x

theorem contDiff_slotWindow (c L : ℝ) : ContDiff ℝ ∞ (slotWindow c L) :=
  contDiff_const.mul (contDiff_arcWindow c (1 / 8) (1 / 16))

theorem slotWindow_periodic (c L : ℝ) : Function.Periodic (slotWindow c L) 1 := fun x => by
  unfold slotWindow
  rw [arcWindow_periodic c (1 / 8) (1 / 16) x]

theorem slotWindow_nonneg (c : ℝ) {L : ℝ} (hL : 0 ≤ L) (x : ℝ) : 0 ≤ slotWindow c L x :=
  mul_nonneg (div_nonneg hL slotMass_pos.le) (arcWindow_nonneg _ _ _ x)

/-- The window's height is at most `16 L`. -/
theorem slotWindow_le (c : ℝ) {L : ℝ} (hL : 0 ≤ L) (x : ℝ) : slotWindow c L x ≤ 16 * L := by
  have h1 : L / slotMass ≤ 16 * L := by
    rw [div_le_iff₀ slotMass_pos]
    nlinarith [slotMass_ge]
  have h2 : slotWindow c L x ≤ L / slotMass * 1 :=
    mul_le_mul_of_nonneg_left (arcWindow_le_one _ _ _ x) (div_nonneg hL slotMass_pos.le)
  linarith

/-- The cosine that the window about `c` reads. -/
def slotCos (c x : ℝ) : ℝ := Real.cos (2 * Real.pi * (x - c))

theorem contDiff_slotCos (c : ℝ) : ContDiff ℝ ∞ (slotCos c) :=
  Real.contDiff_cos.comp (contDiff_const.mul (contDiff_id.sub contDiff_const))

theorem slotCos_periodic (c : ℝ) : Function.Periodic (slotCos c) 1 := fun x => by
  unfold slotCos
  rw [show 2 * Real.pi * (x + 1 - c) = 2 * Real.pi * (x - c) + 2 * Real.pi by ring,
    Real.cos_add_two_pi]

/-- The window is shut where its cosine is below that of the radius `1/8`. -/
theorem slotWindow_eq_zero_of_cos_lt (c L : ℝ) {x : ℝ}
    (h : slotCos c x < Real.cos (2 * Real.pi * (1 / 8))) : slotWindow c L x = 0 := by
  unfold slotCos at h
  unfold slotWindow arcWindow
  rw [Real.smoothTransition.zero_of_nonpos (div_nonpos_of_nonpos_of_nonneg (by linarith)
    (cos_arc_radius_lt (by norm_num) (by norm_num) (by norm_num)).le), mul_zero]

/-- At distance between `1/6` and `5/6` from `c` the cosine is strictly below that of the
radius `1/8`. -/
theorem slotCos_lt_of_far {c x : ℝ} (h1 : 1 / 6 ≤ |x - c|) (h2 : |x - c| ≤ 5 / 6) :
    slotCos c x < Real.cos (2 * Real.pi * (1 / 8)) := by
  have hπ := Real.pi_pos
  have h := cos_two_pi_mul_le_of_le_abs (D := 1 / 6) (by norm_num) h1 (by linarith)
  have hlt : Real.cos (2 * Real.pi * (1 / 6)) < Real.cos (2 * Real.pi * (1 / 8)) :=
    Real.cos_lt_cos_of_nonneg_of_le_pi (by positivity) (by nlinarith) (by nlinarith)
  exact lt_of_le_of_lt h hlt

theorem slotWindow_eq_zero_of_far (c L : ℝ) {x : ℝ} (h1 : 1 / 6 ≤ |x - c|)
    (h2 : |x - c| ≤ 5 / 6) : slotWindow c L x = 0 :=
  slotWindow_eq_zero_of_cos_lt c L (slotCos_lt_of_far h1 h2)

theorem far_of_nonneg {y : ℝ} (h1 : 1 / 6 ≤ y) (h2 : y ≤ 5 / 6) :
    1 / 6 ≤ |y| ∧ |y| ≤ 5 / 6 := by
  rw [abs_of_nonneg (by linarith)]
  exact ⟨h1, h2⟩

theorem far_of_nonpos {y : ℝ} (h1 : -(5 / 6) ≤ y) (h2 : y ≤ -(1 / 6)) :
    1 / 6 ≤ |y| ∧ |y| ≤ 5 / 6 := by
  rw [abs_of_nonpos (by linarith)]
  constructor <;> linarith

/-- **The window's integral over a lap is `L`.** -/
theorem integral_slotWindow (c L : ℝ) : (∫ x in (0 : ℝ)..1, slotWindow c L x) = L := by
  have hshift : ∀ x, arcWindow c (1 / 8) (1 / 16) x = arcWindow 0 (1 / 8) (1 / 16) (x - c) :=
    fun x => by
      unfold arcWindow
      rw [sub_zero]
  have hp := (arcWindow_periodic 0 (1 / 8) (1 / 16)).intervalIntegral_add_eq (0 - c) 0
  rw [zero_add] at hp
  unfold slotWindow
  rw [intervalIntegral.integral_const_mul]
  simp_rw [hshift]
  rw [intervalIntegral.integral_comp_sub_right (fun x => arcWindow 0 (1 / 8) (1 / 16) x) c,
    show (1 : ℝ) - c = 0 - c + 1 by ring, hp]
  exact div_mul_cancel₀ L slotMass_pos.ne'

theorem integral_slotWindow_eq_zero (c L : ℝ) {a b : ℝ} (hab : a ≤ b)
    (h : ∀ x ∈ Icc a b, 1 / 6 ≤ |x - c| ∧ |x - c| ≤ 5 / 6) :
    (∫ x in a..b, slotWindow c L x) = 0 := by
  rw [intervalIntegral.integral_congr (μ := volume) (g := fun _ => (0 : ℝ))]
  · simp
  · intro x hx
    rw [Set.uIcc_of_le hab] at hx
    exact slotWindow_eq_zero_of_far c L (h x hx).1 (h x hx).2

/-- **The exposure over a third of the lap that contains the window is `L`.** -/
theorem exposure_slot (c L : ℝ) {a : ℝ} (h0 : 0 ≤ a) (h1 : a + 1 / 3 ≤ 1)
    (hl : ∀ x ∈ Icc (0 : ℝ) a, 1 / 6 ≤ |x - c| ∧ |x - c| ≤ 5 / 6)
    (hr : ∀ x ∈ Icc (a + 1 / 3) (1 : ℝ), 1 / 6 ≤ |x - c| ∧ |x - c| ≤ 5 / 6) :
    (∫ u in (0 : ℝ)..(1 / 3), slotWindow c L (a + u)) = L := by
  have hc := (contDiff_slotWindow c L).continuous
  have e1 := intervalIntegral.integral_add_adjacent_intervals
    (hc.intervalIntegrable (μ := volume) 0 a) (hc.intervalIntegrable a (a + 1 / 3))
  have e2 := intervalIntegral.integral_add_adjacent_intervals
    (hc.intervalIntegrable (μ := volume) 0 (a + 1 / 3)) (hc.intervalIntegrable (a + 1 / 3) 1)
  rw [integral_slotWindow] at e2
  rw [integral_slotWindow_eq_zero c L h0 hl] at e1
  rw [integral_slotWindow_eq_zero c L h1 hr] at e2
  rw [intervalIntegral.integral_comp_add_left (fun x => slotWindow c L x) a, add_zero]
  linarith

/-! ### Three stages on one clock -/

section Sequence

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {S : Type*} [TopologicalSpace S] [ChartedSpace E S] [IsManifold 𝓘(ℝ, E) ∞ S]
  {β : DifferentialForm 𝓘(ℝ, E) S ∞ (Fin 2) ℝ}

omit [TopologicalSpace S] [ChartedSpace E S] [IsManifold 𝓘(ℝ, E) ∞ S] in
/-- The budget of one stage is met. -/
theorem slot_slope {G : S → ℝ} {M : ℝ} (s : S) (hM : |G s| ≤ M) (c : ℝ) {L : ℝ}
    (hL : 0 ≤ L) {b₀ : ℝ} (hb : |b₀| + 16 * L * M < 1 / 16) (a₀ r : ℝ) :
    rampF_periodic.deriv_periodic.lift
      ((b₀ - G s * (slotWindow c L (a₀ + r) - slotWindow c L a₀) : ℝ) : AddCircle (1 : ℝ))
      = 1 := by
  rw [Function.Periodic.lift_coe]
  apply deriv_rampF
  have hw1 := slotWindow_nonneg c hL (a₀ + r)
  have hw2 := slotWindow_le c hL (a₀ + r)
  have hw3 := slotWindow_nonneg c hL a₀
  have hw4 := slotWindow_le c hL a₀
  have hd : |slotWindow c L (a₀ + r) - slotWindow c L a₀| ≤ 16 * L :=
    abs_le.mpr ⟨by linarith, by linarith⟩
  have hprod : |G s * (slotWindow c L (a₀ + r) - slotWindow c L a₀)| ≤ M * (16 * L) := by
    rw [abs_mul]
    exact mul_le_mul hM hd (abs_nonneg _) ((abs_nonneg _).trans hM)
  have htri := abs_sub b₀ (G s * (slotWindow c L (a₀ + r) - slotWindow c L a₀))
  linarith

/-- The points whose clock angle is far from `c`: there the window about `c` is shut. -/
def slotFar (c : ℝ) : Set (S × KTorus) :=
  {p | torusWindow (slotCos_periodic c) p.2 < Real.cos (2 * Real.pi * (1 / 8))}

omit [ChartedSpace E S] [IsManifold 𝓘(ℝ, E) ∞ S] in
theorem isOpen_slotFar (c : ℝ) : IsOpen (slotFar (S := S) c) :=
  isOpen_lt ((contMDiff_torusWindow (slotCos_periodic c) (contDiff_slotCos c)).continuous.comp
    continuous_snd) continuous_const

omit [TopologicalSpace S] [ChartedSpace E S] [IsManifold 𝓘(ℝ, E) ∞ S] in
theorem torusWindow_slotWindow_eq_zero (c L : ℝ) {p : S × KTorus} (hp : p ∈ slotFar c) :
    torusWindow (slotWindow_periodic c L) p.2 = 0 := by
  have h : (slotCos_periodic c).lift p.2.1 < Real.cos (2 * Real.pi * (1 / 8)) := hp
  rw [lift_eq_rep] at h
  show (slotWindow_periodic c L).lift p.2.1 = 0
  rw [lift_eq_rep]
  exact slotWindow_eq_zero_of_cos_lt c L h

omit [TopologicalSpace S] [ChartedSpace E S] [IsManifold 𝓘(ℝ, E) ∞ S] in
theorem mem_slotFar_coe {c : ℝ} (s : S) {x : ℝ} (b : AddCircle (1 : ℝ))
    (h : 1 / 6 ≤ |x - c| ∧ |x - c| ≤ 5 / 6) :
    ((s, ((x : AddCircle (1 : ℝ)), b)) : S × KTorus) ∈ slotFar c := by
  show (slotCos_periodic c).lift ((x : ℝ) : AddCircle (1 : ℝ)) < _
  rw [Function.Periodic.lift_coe]
  exact slotCos_lt_of_far h.1 h.2

/-- **The energy of three stages on one clock**:
`f(σ₂) + w₁(σ₁) G₁(s) + w₂(σ₁) G₂(s) + w₃(σ₁) G₃(s)`, the windows about `1/6`, `1/2`, `5/6`. -/
def seqEnergy (G₁ G₂ G₃ : S → ℝ) (L₁ L₂ L₃ : ℝ) (p : S × KTorus) : ℝ :=
  torusPotential rampF_periodic p.2
    + G₁ p.1 * torusWindow (slotWindow_periodic (1 / 6) L₁) p.2
    + G₂ p.1 * torusWindow (slotWindow_periodic (1 / 2) L₂) p.2
    + G₃ p.1 * torusWindow (slotWindow_periodic (5 / 6) L₃) p.2

omit [IsManifold 𝓘(ℝ, E) ∞ S] in
theorem contMDiff_seqEnergy {G₁ G₂ G₃ : S → ℝ} (hG₁ : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, ℝ) ∞ G₁)
    (hG₂ : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, ℝ) ∞ G₂) (hG₃ : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, ℝ) ∞ G₃)
    (L₁ L₂ L₃ : ℝ) :
    ContMDiff 𝓘(ℝ, E × (ℝ × ℝ)) 𝓘(ℝ, ℝ) ∞ (seqEnergy G₁ G₂ G₃ L₁ L₂ L₃) :=
  (((contMDiff_clockTerm rampF_periodic contDiff_rampF).add
    (contMDiff_windowTerm hG₁ (slotWindow_periodic (1 / 6) L₁) (contDiff_slotWindow _ _))).add
    (contMDiff_windowTerm hG₂ (slotWindow_periodic (1 / 2) L₂) (contDiff_slotWindow _ _))).add
    (contMDiff_windowTerm hG₃ (slotWindow_periodic (5 / 6) L₃) (contDiff_slotWindow _ _))

variable [FiniteDimensional ℝ E] [CompactSpace S] [T2Space S]

/-- ★★ **One third of the lap is one stage.** Let `H` be an energy that, where the clock angle
is far from `c'` and from `c''`, is the one-stage energy of `G` with the window about `c`. If
the clock angle `a + u` is far from `c'` and `c''` for `u ∈ [0, 1/3]`, the exposure over that
third is `L`, and the window is shut at both ends, then the time-`1/3` map of `H` takes the
arena to the flow of `G` at `L`, advances the clock's angle by `1/3`, and leaves its second
angle where it was. -/
theorem seqPiece (hβ : β.IsSymplectic) {H : S × KTorus → ℝ}
    (hH : ContMDiff 𝓘(ℝ, E × (ℝ × ℝ)) 𝓘(ℝ, ℝ) ∞ H) {G : S → ℝ}
    (hG : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, ℝ) ∞ G) {c c' c'' L : ℝ}
    (hHH : ∀ p ∈ slotFar c' ∩ slotFar c'',
      H p = clockEnergy G (slotWindow_periodic c L) rampF_periodic p)
    {M : ℝ} (s : S) (hM : |G s| ≤ M) (hL : 0 ≤ L) {b₀ : ℝ}
    (hb : |b₀| + 16 * L * M < 1 / 16) (a : ℝ)
    (hfar' : ∀ u ∈ Icc (0 : ℝ) (1 / 3), 1 / 6 ≤ |a + u - c'| ∧ |a + u - c'| ≤ 5 / 6)
    (hfar'' : ∀ u ∈ Icc (0 : ℝ) (1 / 3), 1 / 6 ≤ |a + u - c''| ∧ |a + u - c''| ≤ 5 / 6)
    (hexp : (∫ u in (0 : ℝ)..(1 / 3), slotWindow c L (a + u)) = L)
    (hw0 : slotWindow c L a = 0) (hw1 : slotWindow c L (a + 1 / 3) = 0) :
    (stepForm_isSymplectic hβ).hamiltonianFlow hH (1 / 3)
        (s, ((a : AddCircle (1 : ℝ)), (b₀ : AddCircle (1 : ℝ))))
      = (hβ.hamiltonianFlow hG L s,
        (((a + 1 / 3 : ℝ) : AddCircle (1 : ℝ)), (b₀ : AddCircle (1 : ℝ)))) := by
  have hcl : ∀ u : ℝ, (stepForm_isSymplectic hβ).hamiltonianFlow
      (contMDiff_clockEnergy hG (slotWindow_periodic c L) (contDiff_slotWindow c L)
        rampF_periodic contDiff_rampF) u
        (s, ((a : AddCircle (1 : ℝ)), (b₀ : AddCircle (1 : ℝ))))
      = (hβ.hamiltonianFlow hG (∫ v in (0 : ℝ)..u, slotWindow c L (a + v)) s,
        (((a + u : ℝ) : AddCircle (1 : ℝ)),
          ((b₀ - G s * (slotWindow c L (a + u) - slotWindow c L a) : ℝ) :
            AddCircle (1 : ℝ)))) := fun u => by
    have h := hamiltonianFlow_clockEnergy hβ hG (slotWindow_periodic c L)
      (contDiff_slotWindow c L) rampF_periodic contDiff_rampF one_ne_zero s a b₀
      (fun r => by simpa only [one_mul, div_one] using slot_slope (G := G) s hM c hL hb a r) u
    simp only [one_mul, div_one] at h
    exact h
  rw [(stepForm_isSymplectic hβ).hamiltonianFlow_eq_of_eqOn_isOpen hH
    (contMDiff_clockEnergy hG (slotWindow_periodic c L) (contDiff_slotWindow c L)
      rampF_periodic contDiff_rampF)
    ((isOpen_slotFar c').inter (isOpen_slotFar c'')) hHH (by norm_num : (0 : ℝ) ≤ 1 / 3)
    (fun u hu0 hu1 => by
      rw [hcl u]
      exact ⟨mem_slotFar_coe _ _ (hfar' u ⟨hu0, hu1⟩), mem_slotFar_coe _ _ (hfar'' u ⟨hu0, hu1⟩)⟩)
    (by norm_num : (0 : ℝ) ≤ 1 / 3) le_rfl, hcl (1 / 3), hexp, hw0, hw1, sub_self, mul_zero,
    sub_zero]

/-- **Three stages on one clock**: the flow of `seqEnergy`. -/
def seqFlow (hβ : β.IsSymplectic) {G₁ G₂ G₃ : S → ℝ}
    (hG₁ : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, ℝ) ∞ G₁) (hG₂ : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, ℝ) ∞ G₂)
    (hG₃ : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, ℝ) ∞ G₃) (L₁ L₂ L₃ t : ℝ) : S × KTorus → S × KTorus :=
  (stepForm_isSymplectic hβ).hamiltonianFlow (contMDiff_seqEnergy hG₁ hG₂ hG₃ L₁ L₂ L₃) t

/-- ★★★ **One lap of the clock is the three stages in sequence.** If stage `k` meets its budget
`|b₀| + 16 L_k M_k < 1/16`, with `M_k` a bound on `|G_k|` at the point where stage `k` begins,
then the time-`1` map of the one energy takes the arena to
`Φ^{G₃}_{L₃} (Φ^{G₂}_{L₂} (Φ^{G₁}_{L₁} s))` and leaves the clock exactly where it started. -/
theorem seqFlow_one (hβ : β.IsSymplectic) {G₁ G₂ G₃ : S → ℝ}
    (hG₁ : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, ℝ) ∞ G₁) (hG₂ : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, ℝ) ∞ G₂)
    (hG₃ : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, ℝ) ∞ G₃) {M₁ M₂ M₃ : ℝ} (s : S) {L₁ L₂ L₃ : ℝ}
    (hL₁ : 0 ≤ L₁) (hL₂ : 0 ≤ L₂) (hL₃ : 0 ≤ L₃) {b₀ : ℝ}
    (h1 : |G₁ s| ≤ M₁) (hb1 : |b₀| + 16 * L₁ * M₁ < 1 / 16)
    (h2 : |G₂ (hβ.hamiltonianFlow hG₁ L₁ s)| ≤ M₂) (hb2 : |b₀| + 16 * L₂ * M₂ < 1 / 16)
    (h3 : |G₃ (hβ.hamiltonianFlow hG₂ L₂ (hβ.hamiltonianFlow hG₁ L₁ s))| ≤ M₃)
    (hb3 : |b₀| + 16 * L₃ * M₃ < 1 / 16) :
    seqFlow hβ hG₁ hG₂ hG₃ L₁ L₂ L₃ 1
        (s, (((0 : ℝ) : AddCircle (1 : ℝ)), (b₀ : AddCircle (1 : ℝ))))
      = (hβ.hamiltonianFlow hG₃ L₃
          (hβ.hamiltonianFlow hG₂ L₂ (hβ.hamiltonianFlow hG₁ L₁ s)),
        (((0 : ℝ) : AddCircle (1 : ℝ)), (b₀ : AddCircle (1 : ℝ)))) := by
  have hH := contMDiff_seqEnergy hG₁ hG₂ hG₃ L₁ L₂ L₃
  have hsplit : ∀ z : S × KTorus, seqFlow hβ hG₁ hG₂ hG₃ L₁ L₂ L₃ 1 z
      = (stepForm_isSymplectic hβ).hamiltonianFlow hH (1 / 3)
        ((stepForm_isSymplectic hβ).hamiltonianFlow hH (1 / 3)
          ((stepForm_isSymplectic hβ).hamiltonianFlow hH (1 / 3) z)) := fun z => by
    unfold seqFlow IsSymplectic.hamiltonianFlow
    rw [← integralFlow_add, ← integralFlow_add]
    norm_num
  have p1 := seqPiece hβ hH hG₁ (c := 1 / 6) (c' := 1 / 2) (c'' := 5 / 6) (L := L₁)
    (fun p hp => by
      show torusPotential rampF_periodic p.2
          + G₁ p.1 * torusWindow (slotWindow_periodic (1 / 6) L₁) p.2
          + G₂ p.1 * torusWindow (slotWindow_periodic (1 / 2) L₂) p.2
          + G₃ p.1 * torusWindow (slotWindow_periodic (5 / 6) L₃) p.2
        = torusPotential rampF_periodic p.2
          + G₁ p.1 * torusWindow (slotWindow_periodic (1 / 6) L₁) p.2
      rw [torusWindow_slotWindow_eq_zero (1 / 2) L₂ hp.1,
        torusWindow_slotWindow_eq_zero (5 / 6) L₃ hp.2]
      ring)
    s h1 hL₁ hb1 0
    (fun u hu => far_of_nonpos (by linarith [hu.1]) (by linarith [hu.2]))
    (fun u hu => far_of_nonpos (by linarith [hu.1]) (by linarith [hu.2]))
    (exposure_slot (1 / 6) L₁ le_rfl (by norm_num)
      (fun x hx => far_of_nonpos (by linarith [hx.1]) (by linarith [hx.2]))
      (fun x hx => far_of_nonneg (by linarith [hx.1]) (by linarith [hx.2])))
    (slotWindow_eq_zero_of_far _ _ (far_of_nonpos (by norm_num) (by norm_num)).1
      (far_of_nonpos (by norm_num) (by norm_num)).2)
    (slotWindow_eq_zero_of_far _ _ (far_of_nonneg (by norm_num) (by norm_num)).1
      (far_of_nonneg (by norm_num) (by norm_num)).2)
  have p2 := seqPiece hβ hH hG₂ (c := 1 / 2) (c' := 1 / 6) (c'' := 5 / 6) (L := L₂)
    (fun p hp => by
      show torusPotential rampF_periodic p.2
          + G₁ p.1 * torusWindow (slotWindow_periodic (1 / 6) L₁) p.2
          + G₂ p.1 * torusWindow (slotWindow_periodic (1 / 2) L₂) p.2
          + G₃ p.1 * torusWindow (slotWindow_periodic (5 / 6) L₃) p.2
        = torusPotential rampF_periodic p.2
          + G₂ p.1 * torusWindow (slotWindow_periodic (1 / 2) L₂) p.2
      rw [torusWindow_slotWindow_eq_zero (1 / 6) L₁ hp.1,
        torusWindow_slotWindow_eq_zero (5 / 6) L₃ hp.2]
      ring)
    (hβ.hamiltonianFlow hG₁ L₁ s) h2 hL₂ hb2 (1 / 3)
    (fun u hu => far_of_nonneg (by linarith [hu.1]) (by linarith [hu.2]))
    (fun u hu => far_of_nonpos (by linarith [hu.1]) (by linarith [hu.2]))
    (exposure_slot (1 / 2) L₂ (by norm_num) (by norm_num)
      (fun x hx => far_of_nonpos (by linarith [hx.1]) (by linarith [hx.2]))
      (fun x hx => far_of_nonneg (by linarith [hx.1]) (by linarith [hx.2])))
    (slotWindow_eq_zero_of_far _ _ (far_of_nonpos (by norm_num) (by norm_num)).1
      (far_of_nonpos (by norm_num) (by norm_num)).2)
    (slotWindow_eq_zero_of_far _ _ (far_of_nonneg (by norm_num) (by norm_num)).1
      (far_of_nonneg (by norm_num) (by norm_num)).2)
  have p3 := seqPiece hβ hH hG₃ (c := 5 / 6) (c' := 1 / 6) (c'' := 1 / 2) (L := L₃)
    (fun p hp => by
      show torusPotential rampF_periodic p.2
          + G₁ p.1 * torusWindow (slotWindow_periodic (1 / 6) L₁) p.2
          + G₂ p.1 * torusWindow (slotWindow_periodic (1 / 2) L₂) p.2
          + G₃ p.1 * torusWindow (slotWindow_periodic (5 / 6) L₃) p.2
        = torusPotential rampF_periodic p.2
          + G₃ p.1 * torusWindow (slotWindow_periodic (5 / 6) L₃) p.2
      rw [torusWindow_slotWindow_eq_zero (1 / 6) L₁ hp.1,
        torusWindow_slotWindow_eq_zero (1 / 2) L₂ hp.2]
      ring)
    (hβ.hamiltonianFlow hG₂ L₂ (hβ.hamiltonianFlow hG₁ L₁ s)) h3 hL₃ hb3 (2 / 3)
    (fun u hu => far_of_nonneg (by linarith [hu.1]) (by linarith [hu.2]))
    (fun u hu => far_of_nonneg (by linarith [hu.1]) (by linarith [hu.2]))
    (exposure_slot (5 / 6) L₃ (by norm_num) (by norm_num)
      (fun x hx => far_of_nonpos (by linarith [hx.1]) (by linarith [hx.2]))
      (fun x hx => far_of_nonneg (by linarith [hx.1]) (by linarith [hx.2])))
    (slotWindow_eq_zero_of_far _ _ (far_of_nonpos (by norm_num) (by norm_num)).1
      (far_of_nonpos (by norm_num) (by norm_num)).2)
    (slotWindow_eq_zero_of_far _ _ (far_of_nonneg (by norm_num) (by norm_num)).1
      (far_of_nonneg (by norm_num) (by norm_num)).2)
  have e1 : (0 : ℝ) + 1 / 3 = 1 / 3 := by norm_num
  have e2 : (1 / 3 : ℝ) + 1 / 3 = 2 / 3 := by norm_num
  have e3 : (2 / 3 : ℝ) + 1 / 3 = 1 := by norm_num
  have h10 : ((1 : ℝ) : AddCircle (1 : ℝ)) = ((0 : ℝ) : AddCircle (1 : ℝ)) := by
    rw [AddCircle.coe_period]
    rfl
  rw [e1] at p1
  rw [e2] at p2
  rw [e3, h10] at p3
  rw [hsplit, p1, p2, p3]

end Sequence

/-! ### The protocol as one energy -/

section Protocol

variable {N : ℕ} {P Sy Sn : Matrix (Fin (N + 1)) (Fin (N + 1)) ℂ}

/-- **The protocol on a clock**: the flow, on carrier, pointer, inner clock and outer clock, of
the one energy with the detector in the first window and the two exchanges' lap machines in the
second and third. -/
def protocolFlow (P Sy Sn : Matrix (Fin (N + 1)) (Fin (N + 1)) ℂ) (L ε ℓ K t : ℝ) :
    EchoSigma N × KTorus → EchoSigma N × KTorus :=
  seqFlow (stepForm_isSymplectic (arenaForm_isSymplectic N))
    (contMDiff_fstEnergy
      (contMDiff_coupledEnergy 0 (binaryB P) rampF_periodic contDiff_rampF))
    (contMDiff_clockEnergy
      (contMDiff_coupledEnergyFst 0 (exchangeQ Sy)
        (exchangeCtrl_periodic (3 * L - ε / 2) (3 * L + ε / 2)) (contDiff_exchangeCtrl _ _))
      (lapWindow_periodic ℓ) (contDiff_lapWindow ℓ) rampF_periodic contDiff_rampF)
    (contMDiff_clockEnergy
      (contMDiff_coupledEnergyFst 0 (exchangeQ Sn)
        (exchangeCtrlNeg_periodic (3 * L - ε / 2) (3 * L + ε / 2))
        (contDiff_exchangeCtrlNeg _ _))
      (lapWindow_periodic ℓ) (contDiff_lapWindow ℓ) rampF_periodic contDiff_rampF)
    L K K t

/-- ★★★ **The protocol is the time-`1` map of one energy.** From a pointer whose second angle
is ready, an inner clock at `τ₁ = 1/4` and an outer clock at `σ₁ = 0`, with the budgets
`|b₀| + 32 π / m < 1/16`, `|β₀| + 3 L / 2 < 1/16` and `|β₀| + 16 m |b₀| < 1/16`: after the
time `1` the carrier and pointer are at `repeatProtocol`, and both clocks are exactly where
they started. -/
theorem protocolFlow_one (hP : P.IsHermitian) (hPP : P * P = P) (hSy : Sy.IsHermitian)
    (hSyy : Sy * Sy = 1) (hSn : Sn.IsHermitian) (hSnn : Sn * Sn = 1) (x : CPN (N + 1))
    {q : KTorus} (hq : rep q.2 ∈ Ioc (0 : ℝ) (1 / 32)) {L : ℝ} (hL : 0 ≤ L) (ε : ℝ) {m : ℕ}
    (hm : m ≠ 0) {b₀ : ℝ} (hb : |b₀| + 32 * (Real.pi / m) < 1 / 16) {β₀ : ℝ}
    (hβ1 : |β₀| + 3 * L / 2 < 1 / 16) (hβ2 : |β₀| + 16 * m * |b₀| < 1 / 16) :
    protocolFlow P Sy Sn L ε (Real.pi / m) m 1
        (((x, q), (((1 / 4 : ℝ) : AddCircle (1 : ℝ)), (b₀ : AddCircle (1 : ℝ)))),
          (((0 : ℝ) : AddCircle (1 : ℝ)), (β₀ : AddCircle (1 : ℝ))))
      = ((repeatProtocol P Sy Sn L ε (x, q),
          (((1 / 4 : ℝ) : AddCircle (1 : ℝ)), (b₀ : AddCircle (1 : ℝ)))),
          (((0 : ℝ) : AddCircle (1 : ℝ)), (β₀ : AddCircle (1 : ℝ)))) := by
  have hπm : 0 ≤ Real.pi / m := div_nonneg Real.pi_pos.le (Nat.cast_nonneg m)
  have hb16 : |b₀| ≤ 1 / 16 := by linarith
  have hΦ1 : ∀ (t : ℝ) (z : KSigma (N + 1)) (ψ : KTorus),
      (stepForm_isSymplectic (arenaForm_isSymplectic N)).hamiltonianFlow
        (contMDiff_fstEnergy
          (contMDiff_coupledEnergy 0 (binaryB P) rampF_periodic contDiff_rampF)) t (z, ψ)
        = (binaryFlow P rampF_periodic contDiff_rampF t z, ψ) := fun t z ψ =>
    hamiltonianFlow_fstEnergy (arenaForm_isSymplectic N) _ t z ψ
  have hΦ2 : ∀ z : KSigma (N + 1),
      (stepForm_isSymplectic (arenaForm_isSymplectic N)).hamiltonianFlow
        (contMDiff_clockEnergy
          (contMDiff_coupledEnergyFst 0 (exchangeQ Sy)
            (exchangeCtrl_periodic (3 * L - ε / 2) (3 * L + ε / 2))
            (contDiff_exchangeCtrl _ _))
          (lapWindow_periodic (Real.pi / m)) (contDiff_lapWindow (Real.pi / m)) rampF_periodic
          contDiff_rampF) m
        (z, (((1 / 4 : ℝ) : AddCircle (1 : ℝ)), (b₀ : AddCircle (1 : ℝ))))
      = (exchangeFlow Sy (exchangeCtrl_periodic (3 * L - ε / 2) (3 * L + ε / 2))
          (contDiff_exchangeCtrl _ _) Real.pi z,
        (((1 / 4 : ℝ) : AddCircle (1 : ℝ)), (b₀ : AddCircle (1 : ℝ)))) := fun z =>
    clockedExchangeFlow_laps hSy hSyy _ _ (exchangeCtrl_mem_Icc _ _) z hm hb (1 / 4)
  have hΦ3 : ∀ z : KSigma (N + 1),
      (stepForm_isSymplectic (arenaForm_isSymplectic N)).hamiltonianFlow
        (contMDiff_clockEnergy
          (contMDiff_coupledEnergyFst 0 (exchangeQ Sn)
            (exchangeCtrlNeg_periodic (3 * L - ε / 2) (3 * L + ε / 2))
            (contDiff_exchangeCtrlNeg _ _))
          (lapWindow_periodic (Real.pi / m)) (contDiff_lapWindow (Real.pi / m)) rampF_periodic
          contDiff_rampF) m
        (z, (((1 / 4 : ℝ) : AddCircle (1 : ℝ)), (b₀ : AddCircle (1 : ℝ))))
      = (exchangeFlow Sn (exchangeCtrlNeg_periodic (3 * L - ε / 2) (3 * L + ε / 2))
          (contDiff_exchangeCtrlNeg _ _) Real.pi z,
        (((1 / 4 : ℝ) : AddCircle (1 : ℝ)), (b₀ : AddCircle (1 : ℝ)))) := fun z =>
    clockedExchangeFlow_laps hSn hSnn _ _ (exchangeCtrlNeg_mem_Icc _ _) z hm hb (1 / 4)
  obtain ⟨hD0, hD1⟩ := detectorEnergy_bounds hP hPP x hq
  have h := seqFlow_one (stepForm_isSymplectic (arenaForm_isSymplectic N))
    (contMDiff_fstEnergy
      (contMDiff_coupledEnergy 0 (binaryB P) rampF_periodic contDiff_rampF))
    (contMDiff_clockEnergy
      (contMDiff_coupledEnergyFst 0 (exchangeQ Sy)
        (exchangeCtrl_periodic (3 * L - ε / 2) (3 * L + ε / 2)) (contDiff_exchangeCtrl _ _))
      (lapWindow_periodic (Real.pi / m)) (contDiff_lapWindow (Real.pi / m)) rampF_periodic
      contDiff_rampF)
    (contMDiff_clockEnergy
      (contMDiff_coupledEnergyFst 0 (exchangeQ Sn)
        (exchangeCtrlNeg_periodic (3 * L - ε / 2) (3 * L + ε / 2))
        (contDiff_exchangeCtrlNeg _ _))
      (lapWindow_periodic (Real.pi / m)) (contDiff_lapWindow (Real.pi / m)) rampF_periodic
      contDiff_rampF)
    (M₁ := 3 / 32) (M₂ := |b₀|) (M₃ := |b₀|)
    ((x, q), (((1 / 4 : ℝ) : AddCircle (1 : ℝ)), (b₀ : AddCircle (1 : ℝ))))
    hL (Nat.cast_nonneg m) (Nat.cast_nonneg m) (b₀ := β₀)
    (abs_le.mpr ⟨by linarith, hD1⟩) (by linarith)
    (by rw [hΦ1, clockEnergy_quarter _ _ _ hb16]) hβ2
    (by rw [hΦ1, hΦ2, clockEnergy_quarter _ _ _ hb16]) hβ2
  rw [hΦ1, hΦ2, hΦ3] at h
  exact h

/-- **The record after the lap.** From a ready pointer pair, the pointer of the one energy
displays `Yes` after the time `1` exactly when the detector run for the duration `L` from
outside leaves it in `(3L, 4L]`. -/
theorem protocolFlow_record_yes_iff (hP : P.IsHermitian) (hPP : P * P = P)
    (hSy : Sy.IsHermitian) (hSyy : Sy * Sy = 1) (hSn : Sn.IsHermitian) (hSnn : Sn * Sn = 1)
    (x : CPN (N + 1)) {q : KTorus} (hq : rep q.2 ∈ Ioc (0 : ℝ) (1 / 32)) {L : ℝ} (hL : 0 ≤ L)
    (ε : ℝ) {m : ℕ} (hm : m ≠ 0) {b₀ : ℝ} (hb : |b₀| + 32 * (Real.pi / m) < 1 / 16) {β₀ : ℝ}
    (hβ1 : |β₀| + 3 * L / 2 < 1 / 16) (hβ2 : |β₀| + 16 * m * |b₀| < 1 / 16) :
    rep (protocolFlow P Sy Sn L ε (Real.pi / m) m 1
        (((x, q), (((1 / 4 : ℝ) : AddCircle (1 : ℝ)), (b₀ : AddCircle (1 : ℝ)))),
          (((0 : ℝ) : AddCircle (1 : ℝ)), (β₀ : AddCircle (1 : ℝ))))).1.1.2.1
        ∈ Ioc (3 * L) (4 * L)
      ↔ rep (binaryFlow P rampF_periodic contDiff_rampF L (x, q)).2.1 ∈ Ioc (3 * L) (4 * L) := by
  rw [protocolFlow_one hP hPP hSy hSyy hSn hSnn x hq hL ε hm hb hβ1 hβ2,
    show ((repeatProtocol P Sy Sn L ε (x, q),
        (((1 / 4 : ℝ) : AddCircle (1 : ℝ)), (b₀ : AddCircle (1 : ℝ)))),
        (((0 : ℝ) : AddCircle (1 : ℝ)), (β₀ : AddCircle (1 : ℝ)))).1.1.2.1
      = (repeatProtocol P Sy Sn L ε (x, q)).2.1 from rfl,
    repeatProtocol_pointer hSy hSn]

end Protocol

end CSD.RecordLayer

end
