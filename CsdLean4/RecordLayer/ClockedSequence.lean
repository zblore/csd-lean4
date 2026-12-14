/-
Copyright (c) 2026 Zayn Blore. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zayn Blore
-/
module

public import CsdLean4.RecordLayer.ClockedProtocol

/-!
# RecordLayer/ClockedSequence: any number of stages on one clock

**TERM-SCOPE(Hamiltonian)** — this module uses the *restricted* sense of "Hamiltonian";
`specs/TERMS.md` records what is backed and what is not.

**Category:** 7-SigmaLayer (dynamical measurement). The author's programme of 2026-12-13
("Physical origin of quantum measurement"), Task 4, the protocol as one energy. BACKLOG #445.

`ClockedProtocol.lean` puts three stages on one clock torus. Here the number of stages is any
`K ≥ 1`. Over a compact symplectic arena `S` add a clock torus `(σ₁, σ₂)` and take

  `f(σ₂) + Σ_{j < K} w_j(σ₁) G_j(s)`,

where `w_j` is a smooth window open only near `σ₁ = (2j + 1) / (2K)`, of integral `L_j` over a
lap. The lap is cut into `K` equal pieces. On piece `j` the energy is, on an open set, the
one-stage energy of `G_j` (`seqEnergyK_eq`), so by the locality of Hamiltonian flows that
piece is stage `j` (`combPiece`). By induction on the pieces (`seqFlowK_apply`), the time-`1`
map takes the arena through the stages in order and leaves the clock exactly where it started
(`seqFlowK_one`).

## Main results

* `combMass`, `combWindow`, `combWindow_le`, `integral_combWindow`, `exposure_comb`.
* `combFar`, `isOpen_combFar`, `clockHalf`, `clockCtr`, `far_clockCtr`.
* `seqEnergyK`, `contMDiff_seqEnergyK`, `seqEnergyK_eq`.
* ★★ `combPiece` — one piece of the lap is one stage.
* `seqStateK`, `seqFlowK`, ★★★ `seqFlowK_apply`, ★★★ `seqFlowK_one`.

## Exact scope

* **The budget grows with the number of stages.** Stage `j` needs
  `|b₀| + 6 K L_j M_j < 1/16`, where `M_j` bounds `|G_j|` at the point where stage `j`
  begins. A window `K` times narrower is `K` times higher for the same integral.
* **The stage energies are given as a sequence** `G : ℕ → S → ℝ`; only the first `K` are used.
* The statement is at the times `j / K`. Between the windows nothing moves; that rest is not
  stated.
* Compact base, as for `integralFlow`. The clock's start is given by real lifts of its angles.

## References

`RecordLayer/ClockedProtocol.lean` (`seqFlow_one`, `slotCos`);
`LF4/ClockedStage.lean` (`clockEnergy`, `hamiltonianFlow_clockEnergy`);
`Mathlib/Geometry/Manifold/HamiltonianFlowLocality.lean`
(`IsSymplectic.hamiltonianFlow_eq_of_eqOn_isOpen`); `RecordLayer/ArcWindow.lean`
(`arcWindow`, `cos_two_pi_mul_le_of_le_abs`); `specs/BACKLOG.md` #445; `specs/future-work.md`.
-/

@[expose] public section

noncomputable section

open Projectivization MeasureTheory Set Filter CSD.LF4 DifferentialForm
open scoped Manifold ContDiff LinearAlgebra.Projectivization Matrix.Norms.L2Operator Topology
open scoped Matrix ENNReal

namespace CSD.RecordLayer

/-! ### A window of any width -/

section Windows

variable {δ : ℝ}

/-- The integral over a lap of the shape of the window of half-width `δ`. -/
def combMass (δ : ℝ) : ℝ := ∫ x in (0 : ℝ)..1, arcWindow 0 (3 * δ / 4) (3 * δ / 8) x

theorem combMass_ge (hδ0 : 0 < δ) (hδ : δ ≤ 1 / 2) : 3 * δ / 8 ≤ combMass δ := by
  have hc := (contDiff_arcWindow 0 (3 * δ / 4) (3 * δ / 8)).continuous
  have h1 : (∫ x in (0 : ℝ)..(3 * δ / 8), arcWindow 0 (3 * δ / 4) (3 * δ / 8) x)
      = 3 * δ / 8 := by
    have he : ∀ x ∈ Set.uIcc (0 : ℝ) (3 * δ / 8),
        arcWindow 0 (3 * δ / 4) (3 * δ / 8) x = (fun _ : ℝ => (1 : ℝ)) x := by
      intro x hx
      rw [Set.uIcc_of_le (by linarith : (0 : ℝ) ≤ 3 * δ / 8)] at hx
      exact arcWindow_eq_one (by linarith) (by linarith) (by linarith)
        (by rw [sub_zero, abs_of_nonneg hx.1]; exact hx.2)
    rw [intervalIntegral.integral_congr (μ := volume) he, intervalIntegral.integral_const]
    simp
  have h2 : 0 ≤ ∫ x in (3 * δ / 8 : ℝ)..1, arcWindow 0 (3 * δ / 4) (3 * δ / 8) x :=
    intervalIntegral.integral_nonneg (by linarith) fun x _ => arcWindow_nonneg _ _ _ x
  have h3 := intervalIntegral.integral_add_adjacent_intervals
    (hc.intervalIntegrable (μ := volume) 0 (3 * δ / 8)) (hc.intervalIntegrable (3 * δ / 8) 1)
  unfold combMass
  linarith

theorem combMass_pos (hδ0 : 0 < δ) (hδ : δ ≤ 1 / 2) : 0 < combMass δ := by
  linarith [combMass_ge hδ0 hδ]

/-- **A window of half-width `δ` about the angle `c`**, with integral `L` over a lap. -/
def combWindow (δ c L x : ℝ) : ℝ :=
  L / combMass δ * arcWindow c (3 * δ / 4) (3 * δ / 8) x

theorem contDiff_combWindow (δ c L : ℝ) : ContDiff ℝ ∞ (combWindow δ c L) :=
  contDiff_const.mul (contDiff_arcWindow c (3 * δ / 4) (3 * δ / 8))

theorem combWindow_periodic (δ c L : ℝ) : Function.Periodic (combWindow δ c L) 1 := fun x => by
  unfold combWindow
  rw [arcWindow_periodic c (3 * δ / 4) (3 * δ / 8) x]

theorem combWindow_nonneg (hδ0 : 0 < δ) (hδ : δ ≤ 1 / 2) (c : ℝ) {L : ℝ} (hL : 0 ≤ L) (x : ℝ) :
    0 ≤ combWindow δ c L x :=
  mul_nonneg (div_nonneg hL (combMass_pos hδ0 hδ).le) (arcWindow_nonneg _ _ _ x)

/-- The window's height is at most `3 L / δ`. -/
theorem combWindow_le (hδ0 : 0 < δ) (hδ : δ ≤ 1 / 2) (c : ℝ) {L : ℝ} (hL : 0 ≤ L) (x : ℝ) :
    combWindow δ c L x ≤ 3 * L / δ := by
  have hm := combMass_pos hδ0 hδ
  have h1 : L / combMass δ ≤ 3 * L / δ := by
    rw [div_le_div_iff₀ hm hδ0]
    nlinarith [combMass_ge hδ0 hδ]
  have h2 : combWindow δ c L x ≤ L / combMass δ * 1 :=
    mul_le_mul_of_nonneg_left (arcWindow_le_one _ _ _ x) (div_nonneg hL hm.le)
  linarith

/-- The window is shut where its cosine is below that of its radius. -/
theorem combWindow_eq_zero_of_cos_lt (hδ0 : 0 < δ) (hδ : δ ≤ 1 / 2) (c L : ℝ) {x : ℝ}
    (h : slotCos c x < Real.cos (2 * Real.pi * (3 * δ / 4))) : combWindow δ c L x = 0 := by
  unfold slotCos at h
  unfold combWindow arcWindow
  rw [Real.smoothTransition.zero_of_nonpos (div_nonpos_of_nonpos_of_nonneg (by linarith)
    (cos_arc_radius_lt (by linarith) (by linarith) (by linarith)).le), mul_zero]

/-- At distance between `δ` and `1 − δ` from `c` the cosine is strictly below that of the
window's radius. -/
theorem slotCos_lt_of_far_comb (hδ0 : 0 < δ) (hδ : δ ≤ 1 / 2) {c x : ℝ} (h1 : δ ≤ |x - c|)
    (h2 : |x - c| ≤ 1 - δ) : slotCos c x < Real.cos (2 * Real.pi * (3 * δ / 4)) := by
  have hπ := Real.pi_pos
  have h := cos_two_pi_mul_le_of_le_abs (D := δ) hδ0.le h1 h2
  have hlt : Real.cos (2 * Real.pi * δ) < Real.cos (2 * Real.pi * (3 * δ / 4)) :=
    Real.cos_lt_cos_of_nonneg_of_le_pi (by positivity) (by nlinarith) (by nlinarith)
  exact lt_of_le_of_lt h hlt

theorem combWindow_eq_zero_of_far (hδ0 : 0 < δ) (hδ : δ ≤ 1 / 2) (c L : ℝ) {x : ℝ}
    (h1 : δ ≤ |x - c|) (h2 : |x - c| ≤ 1 - δ) : combWindow δ c L x = 0 :=
  combWindow_eq_zero_of_cos_lt hδ0 hδ c L (slotCos_lt_of_far_comb hδ0 hδ h1 h2)

/-- **The window's integral over a lap is `L`.** -/
theorem integral_combWindow (hδ0 : 0 < δ) (hδ : δ ≤ 1 / 2) (c L : ℝ) :
    (∫ x in (0 : ℝ)..1, combWindow δ c L x) = L := by
  have hshift : ∀ x, arcWindow c (3 * δ / 4) (3 * δ / 8) x
      = arcWindow 0 (3 * δ / 4) (3 * δ / 8) (x - c) := fun x => by
    unfold arcWindow
    rw [sub_zero]
  have hp := (arcWindow_periodic 0 (3 * δ / 4) (3 * δ / 8)).intervalIntegral_add_eq (0 - c) 0
  rw [zero_add] at hp
  unfold combWindow
  rw [intervalIntegral.integral_const_mul]
  simp_rw [hshift]
  rw [intervalIntegral.integral_comp_sub_right
      (fun x => arcWindow 0 (3 * δ / 4) (3 * δ / 8) x) c,
    show (1 : ℝ) - c = 0 - c + 1 by ring, hp]
  exact div_mul_cancel₀ L (combMass_pos hδ0 hδ).ne'

theorem integral_combWindow_eq_zero (hδ0 : 0 < δ) (hδ : δ ≤ 1 / 2) (c L : ℝ) {a b : ℝ}
    (hab : a ≤ b) (h : ∀ x ∈ Icc a b, δ ≤ |x - c| ∧ |x - c| ≤ 1 - δ) :
    (∫ x in a..b, combWindow δ c L x) = 0 := by
  rw [intervalIntegral.integral_congr (μ := volume) (g := fun _ => (0 : ℝ))]
  · simp
  · intro x hx
    rw [Set.uIcc_of_le hab] at hx
    exact combWindow_eq_zero_of_far hδ0 hδ c L (h x hx).1 (h x hx).2

/-- **The exposure over a stretch of the lap that contains the window is `L`.** -/
theorem exposure_comb (hδ0 : 0 < δ) (hδ : δ ≤ 1 / 2) (c L : ℝ) {a T : ℝ} (h0 : 0 ≤ a)
    (h1 : a + T ≤ 1)
    (hl : ∀ x ∈ Icc (0 : ℝ) a, δ ≤ |x - c| ∧ |x - c| ≤ 1 - δ)
    (hr : ∀ x ∈ Icc (a + T) (1 : ℝ), δ ≤ |x - c| ∧ |x - c| ≤ 1 - δ) :
    (∫ u in (0 : ℝ)..T, combWindow δ c L (a + u)) = L := by
  have hc := (contDiff_combWindow δ c L).continuous
  have e1 := intervalIntegral.integral_add_adjacent_intervals
    (hc.intervalIntegrable (μ := volume) 0 a) (hc.intervalIntegrable a (a + T))
  have e2 := intervalIntegral.integral_add_adjacent_intervals
    (hc.intervalIntegrable (μ := volume) 0 (a + T)) (hc.intervalIntegrable (a + T) 1)
  rw [integral_combWindow hδ0 hδ] at e2
  rw [integral_combWindow_eq_zero hδ0 hδ c L h0 hl] at e1
  rw [integral_combWindow_eq_zero hδ0 hδ c L h1 hr] at e2
  rw [intervalIntegral.integral_comp_add_left (fun x => combWindow δ c L x) a, add_zero]
  linarith

end Windows

/-! ### The cut of the lap into `K` pieces -/

/-- Half the length of a piece: `1 / (2K)`. -/
def clockHalf (K : ℕ) : ℝ := 1 / (2 * K)

/-- The centre of piece `j`: `(2j + 1) / (2K)`. -/
def clockCtr (K j : ℕ) : ℝ := (2 * j + 1) * clockHalf K

theorem clockHalf_pos {K : ℕ} (hK : 0 < K) : 0 < clockHalf K := by
  unfold clockHalf
  have : (0 : ℝ) < K := Nat.cast_pos.mpr hK
  positivity

theorem two_mul_clockHalf {K : ℕ} (hK : 0 < K) : 2 * (K * clockHalf K) = 1 := by
  unfold clockHalf
  have : (K : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hK.ne'
  field_simp

theorem clockHalf_le {K : ℕ} (hK : 0 < K) : clockHalf K ≤ 1 / 2 := by
  have h := two_mul_clockHalf hK
  have h1 : (1 : ℝ) ≤ K := Nat.one_le_cast.mpr hK
  nlinarith [clockHalf_pos hK]

/-- On piece `j` every other centre is far. -/
theorem far_clockCtr {K : ℕ} (hK : 0 < K) {i j : ℕ} (hi : i < K) (hj : j < K) (hij : i ≠ j)
    {x : ℝ} (hx : x ∈ Icc (j * (2 * clockHalf K)) ((j + 1) * (2 * clockHalf K))) :
    clockHalf K ≤ |x - clockCtr K i| ∧ |x - clockCtr K i| ≤ 1 - clockHalf K := by
  have hh := clockHalf_pos hK
  have h2 := two_mul_clockHalf hK
  have hiK : (i : ℝ) * clockHalf K + clockHalf K ≤ K * clockHalf K := by
    have h : (i : ℝ) + 1 ≤ K := by exact_mod_cast hi
    nlinarith
  have hjK : (j : ℝ) * clockHalf K + clockHalf K ≤ K * clockHalf K := by
    have h : (j : ℝ) + 1 ≤ K := by exact_mod_cast hj
    nlinarith
  have hi0 : 0 ≤ (i : ℝ) * clockHalf K := mul_nonneg (Nat.cast_nonneg i) hh.le
  have hj0 : 0 ≤ (j : ℝ) * clockHalf K := mul_nonneg (Nat.cast_nonneg j) hh.le
  obtain ⟨hx0, hx1⟩ := hx
  unfold clockCtr
  rcases lt_or_gt_of_ne hij with hlt | hgt
  · have hij' : (i : ℝ) * clockHalf K + clockHalf K ≤ j * clockHalf K := by
      have h : (i : ℝ) + 1 ≤ j := by exact_mod_cast hlt
      nlinarith
    rw [abs_of_nonneg (by nlinarith)]
    constructor <;> nlinarith
  · have hji' : (j : ℝ) * clockHalf K + clockHalf K ≤ i * clockHalf K := by
      have h : (j : ℝ) + 1 ≤ i := by exact_mod_cast hgt
      nlinarith
    rw [abs_of_nonpos (by nlinarith)]
    constructor <;> nlinarith

/-- Left of piece `j`, and right of it, its own centre is far. -/
theorem far_clockCtr_self {K : ℕ} (hK : 0 < K) {j : ℕ} (hj : j < K) {x : ℝ}
    (hx : x ∈ Icc (0 : ℝ) (j * (2 * clockHalf K)) ∨ x ∈ Icc ((j + 1) * (2 * clockHalf K)) 1) :
    clockHalf K ≤ |x - clockCtr K j| ∧ |x - clockCtr K j| ≤ 1 - clockHalf K := by
  have hh := clockHalf_pos hK
  have h2 := two_mul_clockHalf hK
  have hjK : (j : ℝ) * clockHalf K + clockHalf K ≤ K * clockHalf K := by
    have h : (j : ℝ) + 1 ≤ K := by exact_mod_cast hj
    nlinarith
  have hj0 : 0 ≤ (j : ℝ) * clockHalf K := mul_nonneg (Nat.cast_nonneg j) hh.le
  unfold clockCtr
  rcases hx with ⟨hx0, hx1⟩ | ⟨hx0, hx1⟩
  · rw [abs_of_nonpos (by nlinarith)]
    constructor <;> nlinarith
  · rw [abs_of_nonneg (by nlinarith)]
    constructor <;> nlinarith

/-! ### `K` stages on one clock -/

section Sequence

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {S : Type*} [TopologicalSpace S] [ChartedSpace E S] [IsManifold 𝓘(ℝ, E) ∞ S]
  {β : DifferentialForm 𝓘(ℝ, E) S ∞ (Fin 2) ℝ} {δ : ℝ}

omit [TopologicalSpace S] [ChartedSpace E S] [IsManifold 𝓘(ℝ, E) ∞ S] in
/-- The budget of one stage is met. -/
theorem comb_slope (hδ0 : 0 < δ) (hδ : δ ≤ 1 / 2) {G : S → ℝ} {M : ℝ} (s : S)
    (hM : |G s| ≤ M) (c : ℝ) {L : ℝ} (hL : 0 ≤ L) {b₀ : ℝ}
    (hb : |b₀| + 3 * L / δ * M < 1 / 16) (a₀ r : ℝ) :
    rampF_periodic.deriv_periodic.lift
      ((b₀ - G s * (combWindow δ c L (a₀ + r) - combWindow δ c L a₀) : ℝ) : AddCircle (1 : ℝ))
      = 1 := by
  rw [Function.Periodic.lift_coe]
  apply deriv_rampF
  have hw1 := combWindow_nonneg hδ0 hδ c hL (a₀ + r)
  have hw2 := combWindow_le hδ0 hδ c hL (a₀ + r)
  have hw3 := combWindow_nonneg hδ0 hδ c hL a₀
  have hw4 := combWindow_le hδ0 hδ c hL a₀
  have hd : |combWindow δ c L (a₀ + r) - combWindow δ c L a₀| ≤ 3 * L / δ :=
    abs_le.mpr ⟨by linarith, by linarith⟩
  have hprod : |G s * (combWindow δ c L (a₀ + r) - combWindow δ c L a₀)|
      ≤ M * (3 * L / δ) := by
    rw [abs_mul]
    exact mul_le_mul hM hd (abs_nonneg _) ((abs_nonneg _).trans hM)
  have htri := abs_sub b₀ (G s * (combWindow δ c L (a₀ + r) - combWindow δ c L a₀))
  linarith

/-- The points whose clock angle is far from `c`, for windows of half-width `δ`. -/
def combFar (δ c : ℝ) : Set (S × KTorus) :=
  {p | torusWindow (slotCos_periodic c) p.2 < Real.cos (2 * Real.pi * (3 * δ / 4))}

omit [ChartedSpace E S] [IsManifold 𝓘(ℝ, E) ∞ S] in
theorem isOpen_combFar (δ c : ℝ) : IsOpen (combFar (S := S) δ c) :=
  isOpen_lt ((contMDiff_torusWindow (slotCos_periodic c) (contDiff_slotCos c)).continuous.comp
    continuous_snd) continuous_const

omit [TopologicalSpace S] [ChartedSpace E S] [IsManifold 𝓘(ℝ, E) ∞ S] in
theorem torusWindow_combWindow_eq_zero (hδ0 : 0 < δ) (hδ : δ ≤ 1 / 2) (c L : ℝ)
    {p : S × KTorus} (hp : p ∈ combFar δ c) :
    torusWindow (combWindow_periodic δ c L) p.2 = 0 := by
  have h : (slotCos_periodic c).lift p.2.1 < Real.cos (2 * Real.pi * (3 * δ / 4)) := hp
  rw [lift_eq_rep] at h
  show (combWindow_periodic δ c L).lift p.2.1 = 0
  rw [lift_eq_rep]
  exact combWindow_eq_zero_of_cos_lt hδ0 hδ c L h

omit [TopologicalSpace S] [ChartedSpace E S] [IsManifold 𝓘(ℝ, E) ∞ S] in
theorem mem_combFar_coe (hδ0 : 0 < δ) (hδ : δ ≤ 1 / 2) {c : ℝ} (s : S) {x : ℝ}
    (b : AddCircle (1 : ℝ)) (h : δ ≤ |x - c| ∧ |x - c| ≤ 1 - δ) :
    ((s, ((x : AddCircle (1 : ℝ)), b)) : S × KTorus) ∈ combFar δ c := by
  show (slotCos_periodic c).lift ((x : ℝ) : AddCircle (1 : ℝ)) < _
  rw [Function.Periodic.lift_coe]
  exact slotCos_lt_of_far_comb hδ0 hδ h.1 h.2

/-- **The energy of `K` stages on one clock**: `f(σ₂) + Σ_{j < K} w_j(σ₁) G_j(s)`, the window
`w_j` about `(2j + 1) / (2K)` with integral `L j`. -/
def seqEnergyK (K : ℕ) (G : ℕ → S → ℝ) (L : ℕ → ℝ) (p : S × KTorus) : ℝ :=
  torusPotential rampF_periodic p.2
    + ∑ j ∈ Finset.range K,
      G j p.1 * torusWindow (combWindow_periodic (clockHalf K) (clockCtr K j) (L j)) p.2

omit [IsManifold 𝓘(ℝ, E) ∞ S] in
theorem contMDiff_seqEnergyK (K : ℕ) {G : ℕ → S → ℝ}
    (hG : ∀ j, ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, ℝ) ∞ (G j)) (L : ℕ → ℝ) :
    ContMDiff 𝓘(ℝ, E × (ℝ × ℝ)) 𝓘(ℝ, ℝ) ∞ (seqEnergyK K G L) :=
  (contMDiff_clockTerm rampF_periodic contDiff_rampF).add
    (contMDiff_finsetSum fun j _ =>
      contMDiff_windowTerm (hG j) (combWindow_periodic (clockHalf K) (clockCtr K j) (L j))
        (contDiff_combWindow _ _ _))

/-- The open set on which only the window of stage `j` can be open. -/
def stageSet (K j : ℕ) : Set (S × KTorus) :=
  ⋂ i ∈ (Finset.range K).erase j, combFar (clockHalf K) (clockCtr K i)

omit [ChartedSpace E S] [IsManifold 𝓘(ℝ, E) ∞ S] in
theorem isOpen_stageSet (K j : ℕ) : IsOpen (stageSet (S := S) K j) :=
  isOpen_biInter_finset fun _ _ => isOpen_combFar _ _

omit [TopologicalSpace S] [ChartedSpace E S] [IsManifold 𝓘(ℝ, E) ∞ S] in
/-- On the set of stage `j` the energy is the one-stage energy of `G j`. -/
theorem seqEnergyK_eq {K : ℕ} (hK : 0 < K) (G : ℕ → S → ℝ) (L : ℕ → ℝ) {j : ℕ} (hj : j < K)
    {p : S × KTorus} (hp : p ∈ stageSet K j) :
    seqEnergyK K G L p
      = clockEnergy (G j) (combWindow_periodic (clockHalf K) (clockCtr K j) (L j))
        rampF_periodic p := by
  show torusPotential rampF_periodic p.2
      + ∑ i ∈ Finset.range K,
        G i p.1 * torusWindow (combWindow_periodic (clockHalf K) (clockCtr K i) (L i)) p.2
    = torusPotential rampF_periodic p.2
      + G j p.1 * torusWindow (combWindow_periodic (clockHalf K) (clockCtr K j) (L j)) p.2
  rw [Finset.sum_eq_single j
    (fun i hi hij => by
      rw [torusWindow_combWindow_eq_zero (clockHalf_pos hK) (clockHalf_le hK) _ _
        (Set.mem_iInter₂.mp hp i (Finset.mem_erase.mpr ⟨hij, hi⟩)), mul_zero])
    (fun hjn => absurd (Finset.mem_range.mpr hj) hjn)]

variable [FiniteDimensional ℝ E] [CompactSpace S] [T2Space S]

/-- ★★ **One piece of the lap is one stage.** Let `H` be an energy that, on an open set `V`, is
the one-stage energy of `G` with the window about `c`. If the orbit's clock angle `a + u` keeps
the point in `V` for `u ∈ [0, T]`, the exposure over that stretch is `L`, and the window is
shut at both ends, then the time-`T` map of `H` takes the arena to the flow of `G` at `L`,
advances the clock's angle by `T`, and leaves its second angle where it was. -/
theorem combPiece (hβ : β.IsSymplectic) (hδ0 : 0 < δ) (hδ : δ ≤ 1 / 2)
    {H : S × KTorus → ℝ} (hH : ContMDiff 𝓘(ℝ, E × (ℝ × ℝ)) 𝓘(ℝ, ℝ) ∞ H) {G : S → ℝ}
    (hG : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, ℝ) ∞ G) {c L : ℝ} {V : Set (S × KTorus)} (hV : IsOpen V)
    (hHH : ∀ p ∈ V, H p = clockEnergy G (combWindow_periodic δ c L) rampF_periodic p)
    {M : ℝ} (s : S) (hM : |G s| ≤ M) (hL : 0 ≤ L) {b₀ : ℝ}
    (hb : |b₀| + 3 * L / δ * M < 1 / 16) (a : ℝ) {T : ℝ} (hT : 0 ≤ T)
    (htraj : ∀ u ∈ Icc (0 : ℝ) T, ∀ (s' : S) (b : AddCircle (1 : ℝ)),
      ((s', (((a + u : ℝ) : AddCircle (1 : ℝ)), b)) : S × KTorus) ∈ V)
    (hexp : (∫ u in (0 : ℝ)..T, combWindow δ c L (a + u)) = L)
    (hw0 : combWindow δ c L a = 0) (hw1 : combWindow δ c L (a + T) = 0) :
    (stepForm_isSymplectic hβ).hamiltonianFlow hH T
        (s, ((a : AddCircle (1 : ℝ)), (b₀ : AddCircle (1 : ℝ))))
      = (hβ.hamiltonianFlow hG L s,
        (((a + T : ℝ) : AddCircle (1 : ℝ)), (b₀ : AddCircle (1 : ℝ)))) := by
  have hcl : ∀ u : ℝ, (stepForm_isSymplectic hβ).hamiltonianFlow
      (contMDiff_clockEnergy hG (combWindow_periodic δ c L) (contDiff_combWindow δ c L)
        rampF_periodic contDiff_rampF) u
        (s, ((a : AddCircle (1 : ℝ)), (b₀ : AddCircle (1 : ℝ))))
      = (hβ.hamiltonianFlow hG (∫ v in (0 : ℝ)..u, combWindow δ c L (a + v)) s,
        (((a + u : ℝ) : AddCircle (1 : ℝ)),
          ((b₀ - G s * (combWindow δ c L (a + u) - combWindow δ c L a) : ℝ) :
            AddCircle (1 : ℝ)))) := fun u => by
    have h := hamiltonianFlow_clockEnergy hβ hG (combWindow_periodic δ c L)
      (contDiff_combWindow δ c L) rampF_periodic contDiff_rampF one_ne_zero s a b₀
      (fun r => by
        simpa only [one_mul, div_one] using comb_slope hδ0 hδ (G := G) s hM c hL hb a r) u
    simp only [one_mul, div_one] at h
    exact h
  rw [(stepForm_isSymplectic hβ).hamiltonianFlow_eq_of_eqOn_isOpen hH
    (contMDiff_clockEnergy hG (combWindow_periodic δ c L) (contDiff_combWindow δ c L)
      rampF_periodic contDiff_rampF) hV hHH hT
    (fun u hu0 hu1 => by
      rw [hcl u]
      exact htraj u ⟨hu0, hu1⟩ _ _)
    hT le_rfl, hcl T, hexp, hw0, hw1, sub_self, mul_zero, sub_zero]

/-- The arena's point after the first `j` stages. -/
def seqStateK (hβ : β.IsSymplectic) {G : ℕ → S → ℝ}
    (hG : ∀ j, ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, ℝ) ∞ (G j)) (L : ℕ → ℝ) (s : S) : ℕ → S
  | 0 => s
  | j + 1 => hβ.hamiltonianFlow (hG j) (L j) (seqStateK hβ hG L s j)

/-- **`K` stages on one clock**: the flow of `seqEnergyK`. -/
def seqFlowK (hβ : β.IsSymplectic) (K : ℕ) {G : ℕ → S → ℝ}
    (hG : ∀ j, ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, ℝ) ∞ (G j)) (L : ℕ → ℝ) (t : ℝ) :
    S × KTorus → S × KTorus :=
  (stepForm_isSymplectic hβ).hamiltonianFlow (contMDiff_seqEnergyK K hG L) t

/-- ★★★ **After `j` pieces of the lap the first `j` stages are done.** If every stage `i < K`
meets its budget `|b₀| + 6 K L_i M_i < 1/16`, with `M_i` a bound on `|G_i|` at the point where
stage `i` begins, then at the time `j / K` the arena is at the point after the first `j`
stages, the clock's angle is `j / K`, and its second angle is where it started. -/
theorem seqFlowK_apply (hβ : β.IsSymplectic) {K : ℕ} (hK : 0 < K) {G : ℕ → S → ℝ}
    (hG : ∀ j, ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, ℝ) ∞ (G j)) {L M : ℕ → ℝ} (s : S) {b₀ : ℝ}
    (hL : ∀ i < K, 0 ≤ L i) (hM : ∀ i < K, |G i (seqStateK hβ hG L s i)| ≤ M i)
    (hb : ∀ i < K, |b₀| + 6 * K * L i * M i < 1 / 16) :
    ∀ j ≤ K, seqFlowK hβ K hG L (j * (2 * clockHalf K))
        (s, (((0 : ℝ) : AddCircle (1 : ℝ)), (b₀ : AddCircle (1 : ℝ))))
      = (seqStateK hβ hG L s j,
        (((j * (2 * clockHalf K) : ℝ) : AddCircle (1 : ℝ)), (b₀ : AddCircle (1 : ℝ))))
  | 0, _ => by
    unfold seqFlowK IsSymplectic.hamiltonianFlow
    rw [Nat.cast_zero, zero_mul]
    exact integralFlow_zero _ _
  | j + 1, hj => by
    have hjK : j < K := hj
    have ih := seqFlowK_apply hβ hK hG s hL hM hb j hjK.le
    have hh := clockHalf_pos hK
    have hle := clockHalf_le hK
    have h2 := two_mul_clockHalf hK
    have hKr : (0 : ℝ) < K := Nat.cast_pos.mpr hK
    have hjK' : (j : ℝ) * clockHalf K + clockHalf K ≤ K * clockHalf K := by
      have h : (j : ℝ) + 1 ≤ K := by exact_mod_cast hjK
      nlinarith
    have hj0 : 0 ≤ (j : ℝ) * clockHalf K := mul_nonneg (Nat.cast_nonneg j) hh.le
    have hbud : |b₀| + 3 * L j / clockHalf K * M j < 1 / 16 := by
      have he : 3 * L j / clockHalf K = 6 * K * L j := by
        unfold clockHalf
        field_simp
        ring
      rw [he]
      exact hb j hjK
    have hsplit : ((j + 1 : ℕ) : ℝ) * (2 * clockHalf K)
        = 2 * clockHalf K + j * (2 * clockHalf K) := by
      push_cast
      ring
    have hpiece := combPiece hβ hh hle (contMDiff_seqEnergyK K hG L) (hG j)
      (c := clockCtr K j) (L := L j) (isOpen_stageSet K j)
      (fun p hp => seqEnergyK_eq hK G L hjK hp)
      (seqStateK hβ hG L s j) (hM j hjK) (hL j hjK) hbud (j * (2 * clockHalf K))
      (T := 2 * clockHalf K) (by linarith)
      (fun u hu s' b => Set.mem_iInter₂.mpr fun i hi =>
        mem_combFar_coe hh hle s' b
          (far_clockCtr hK (Finset.mem_range.mp (Finset.mem_of_mem_erase hi)) hjK
            (Finset.ne_of_mem_erase hi)
            ⟨by linarith [hu.1], by nlinarith [hu.2]⟩))
      (exposure_comb hh hle _ _ (by nlinarith) (by nlinarith)
        (fun x hx => far_clockCtr_self hK hjK (Or.inl hx))
        (fun x hx => far_clockCtr_self hK hjK
          (Or.inr ⟨by nlinarith [hx.1], hx.2⟩)))
      (combWindow_eq_zero_of_far hh hle _ _
        (far_clockCtr_self hK hjK (Or.inl ⟨by nlinarith, le_rfl⟩)).1
        (far_clockCtr_self hK hjK (Or.inl ⟨by nlinarith, le_rfl⟩)).2)
      (combWindow_eq_zero_of_far hh hle _ _
        (far_clockCtr_self hK hjK (Or.inr ⟨by nlinarith, by nlinarith⟩)).1
        (far_clockCtr_self hK hjK (Or.inr ⟨by nlinarith, by nlinarith⟩)).2)
    have hang : ((j : ℝ) * (2 * clockHalf K) + 2 * clockHalf K)
        = ((j + 1 : ℕ) : ℝ) * (2 * clockHalf K) := by
      push_cast
      ring
    rw [hang] at hpiece
    have hadd : seqFlowK hβ K hG L (2 * clockHalf K + j * (2 * clockHalf K))
          (s, (((0 : ℝ) : AddCircle (1 : ℝ)), (b₀ : AddCircle (1 : ℝ))))
        = (stepForm_isSymplectic hβ).hamiltonianFlow (contMDiff_seqEnergyK K hG L)
          (2 * clockHalf K) (seqFlowK hβ K hG L (j * (2 * clockHalf K))
            (s, (((0 : ℝ) : AddCircle (1 : ℝ)), (b₀ : AddCircle (1 : ℝ))))) := by
      unfold seqFlowK IsSymplectic.hamiltonianFlow
      exact integralFlow_add _ _ _ _
    rw [hsplit, hadd, ih, hpiece, ← hsplit]
    rfl

/-- ★★★ **One lap of the clock is the `K` stages in sequence.** Under the budgets of
`seqFlowK_apply`, the time-`1` map of the one energy takes the arena through the `K` stages in
order and leaves the clock exactly where it started. -/
theorem seqFlowK_one (hβ : β.IsSymplectic) {K : ℕ} (hK : 0 < K) {G : ℕ → S → ℝ}
    (hG : ∀ j, ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, ℝ) ∞ (G j)) {L M : ℕ → ℝ} (s : S) {b₀ : ℝ}
    (hL : ∀ i < K, 0 ≤ L i) (hM : ∀ i < K, |G i (seqStateK hβ hG L s i)| ≤ M i)
    (hb : ∀ i < K, |b₀| + 6 * K * L i * M i < 1 / 16) :
    seqFlowK hβ K hG L 1 (s, (((0 : ℝ) : AddCircle (1 : ℝ)), (b₀ : AddCircle (1 : ℝ))))
      = (seqStateK hβ hG L s K,
        (((0 : ℝ) : AddCircle (1 : ℝ)), (b₀ : AddCircle (1 : ℝ)))) := by
  have h := seqFlowK_apply hβ hK hG s hL hM hb K le_rfl
  have h1 : (K : ℝ) * (2 * clockHalf K) = 1 := by
    have := two_mul_clockHalf hK
    linarith
  have h10 : ((1 : ℝ) : AddCircle (1 : ℝ)) = ((0 : ℝ) : AddCircle (1 : ℝ)) := by
    rw [AddCircle.coe_period]
    rfl
  rw [h1, h10] at h
  exact h

end Sequence

/-! ### Any finite sequence of flows as one energy, with two clocks -/

section Machine

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {S : Type*} [TopologicalSpace S] [ChartedSpace E S] [IsManifold 𝓘(ℝ, E) ∞ S]
  {β : DifferentialForm 𝓘(ℝ, E) S ∞ (Fin 2) ℝ}

/-- **The stage energies of the machine**, on the arena with an inner clock. A stage that is
not lapped is the stage energy itself. A lapped stage is its lap machine, with exposure
`d i / m` per lap of the inner clock. -/
def machineEnergy (G : ℕ → S → ℝ) (d : ℕ → ℝ) (lapped : ℕ → Bool) (m i : ℕ) :
    S × KTorus → ℝ :=
  if lapped i then clockEnergy (G i) (lapWindow_periodic (d i / m)) rampF_periodic
  else fun p => G i p.1

omit [IsManifold 𝓘(ℝ, E) ∞ S] in
theorem contMDiff_machineEnergy {G : ℕ → S → ℝ}
    (hG : ∀ j, ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, ℝ) ∞ (G j)) (d : ℕ → ℝ) (lapped : ℕ → Bool) (m i : ℕ) :
    ContMDiff 𝓘(ℝ, E × (ℝ × ℝ)) 𝓘(ℝ, ℝ) ∞ (machineEnergy G d lapped m i) := by
  unfold machineEnergy
  split_ifs
  · exact contMDiff_clockEnergy (hG i) (lapWindow_periodic _) (contDiff_lapWindow _)
      rampF_periodic contDiff_rampF
  · exact contMDiff_fstEnergy (hG i)

/-- The exposure of stage `i` on the outer clock: `m` laps of the inner clock for a lapped
stage, the stage's own duration otherwise. -/
def machineDur (d : ℕ → ℝ) (lapped : ℕ → Bool) (m i : ℕ) : ℝ := if lapped i then m else d i

variable [FiniteDimensional ℝ E] [CompactSpace S] [T2Space S]

/-- The machine's stages take the arena through the flows of the stage energies for the
durations `d`, and return the inner clock. -/
theorem seqStateK_machine (hβ : β.IsSymplectic) {G : ℕ → S → ℝ}
    (hG : ∀ j, ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, ℝ) ∞ (G j)) {d : ℕ → ℝ} {lapped : ℕ → Bool} {m : ℕ}
    (hm : m ≠ 0) {B : ℕ → ℝ} (s : S) {b₀ : ℝ} {K : ℕ}
    (hlap : ∀ i < K, lapped i = true → |G i (seqStateK hβ hG d s i)| ≤ B i
      ∧ |b₀| + 16 * (d i / m) * B i < 1 / 16 ∧ 0 ≤ d i) :
    ∀ j ≤ K, seqStateK (stepForm_isSymplectic hβ)
        (fun i => contMDiff_machineEnergy hG d lapped m i) (machineDur d lapped m)
        (s, (((1 / 4 : ℝ) : AddCircle (1 : ℝ)), (b₀ : AddCircle (1 : ℝ)))) j
      = (seqStateK hβ hG d s j,
        (((1 / 4 : ℝ) : AddCircle (1 : ℝ)), (b₀ : AddCircle (1 : ℝ))))
  | 0, _ => rfl
  | j + 1, hj => by
    have ih := seqStateK_machine hβ hG hm s hlap j (Nat.le_of_succ_le hj)
    show (stepForm_isSymplectic hβ).hamiltonianFlow (contMDiff_machineEnergy hG d lapped m j)
        (machineDur d lapped m j)
        (seqStateK (stepForm_isSymplectic hβ)
          (fun i => contMDiff_machineEnergy hG d lapped m i) (machineDur d lapped m)
          (s, (((1 / 4 : ℝ) : AddCircle (1 : ℝ)), (b₀ : AddCircle (1 : ℝ)))) j)
      = (hβ.hamiltonianFlow (hG j) (d j) (seqStateK hβ hG d s j),
        (((1 / 4 : ℝ) : AddCircle (1 : ℝ)), (b₀ : AddCircle (1 : ℝ))))
    rw [ih]
    cases hl : lapped j
    · rw [hamiltonianFlow_congr (stepForm_isSymplectic hβ)
          (H' := fun p : S × KTorus => G j p.1) (by simp [machineEnergy, hl]) _
          (contMDiff_fstEnergy (hG j)),
        show machineDur d lapped m j = d j by simp [machineDur, hl]]
      exact hamiltonianFlow_fstEnergy hβ (hG j) (d j) _ _
    · obtain ⟨hB, hbud, hd⟩ := hlap j hj hl
      rw [hamiltonianFlow_congr (stepForm_isSymplectic hβ)
          (H' := clockEnergy (G j) (lapWindow_periodic (d j / m)) rampF_periodic)
          (by simp [machineEnergy, hl]) _
          (contMDiff_clockEnergy (hG j) (lapWindow_periodic _) (contDiff_lapWindow _)
            rampF_periodic contDiff_rampF),
        show machineDur d lapped m j = m by simp [machineDur, hl]]
      have h := lapFlow_laps hβ (hG j) (seqStateK hβ hG d s j) hB
        (div_nonneg hd (Nat.cast_nonneg m)) hbud (1 / 4) m
      have hm' : (m : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hm
      rw [show (m : ℝ) * (d j / m) = d j by field_simp] at h
      exact h

/-- **The machine**: the flow, on the arena, an inner clock and an outer clock, of the one
energy that puts the `K` machine stages on the outer clock. -/
def machineFlow (hβ : β.IsSymplectic) (K : ℕ) {G : ℕ → S → ℝ}
    (hG : ∀ j, ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, ℝ) ∞ (G j)) (d : ℕ → ℝ) (lapped : ℕ → Bool) (m : ℕ)
    (t : ℝ) : (S × KTorus) × KTorus → (S × KTorus) × KTorus :=
  seqFlowK (stepForm_isSymplectic hβ) K (fun i => contMDiff_machineEnergy hG d lapped m i)
    (machineDur d lapped m) t

/-- ★★★ **Any finite sequence of Hamiltonian flows of the arena is the time-`1` map of one
energy on the arena with two clock tori.** Stage `i` is the flow of `G i` for the duration
`d i`. A stage that is not lapped needs `|β₀| + 6 K d_i M_i < 1/16`, with `M_i` a bound on
`|G_i|` where the stage begins. A lapped stage needs only a bound `B_i` there with
`|b₀| + 16 (d_i / m) B_i < 1/16`; the outer clock then needs `|β₀| + 6 K m |b₀| < 1/16`. From
the inner clock at `τ₁ = 1/4` and the outer clock at `σ₁ = 0`, after the time `1` the arena has
gone through the `K` flows in order and both clocks are exactly where they started. -/
theorem machineFlow_one (hβ : β.IsSymplectic) {K : ℕ} (hK : 0 < K) {G : ℕ → S → ℝ}
    (hG : ∀ j, ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, ℝ) ∞ (G j)) {d : ℕ → ℝ} {lapped : ℕ → Bool} {m : ℕ}
    (hm : m ≠ 0) {M B : ℕ → ℝ} (s : S) {b₀ β₀ : ℝ} (hb16 : |b₀| ≤ 1 / 16)
    (hdir : ∀ i < K, lapped i = false → |G i (seqStateK hβ hG d s i)| ≤ M i
      ∧ |β₀| + 6 * K * d i * M i < 1 / 16 ∧ 0 ≤ d i)
    (hlap : ∀ i < K, lapped i = true → |G i (seqStateK hβ hG d s i)| ≤ B i
      ∧ |b₀| + 16 * (d i / m) * B i < 1 / 16 ∧ 0 ≤ d i)
    (hout : |β₀| + 6 * K * m * |b₀| < 1 / 16) :
    machineFlow hβ K hG d lapped m 1
        ((s, (((1 / 4 : ℝ) : AddCircle (1 : ℝ)), (b₀ : AddCircle (1 : ℝ)))),
          (((0 : ℝ) : AddCircle (1 : ℝ)), (β₀ : AddCircle (1 : ℝ))))
      = ((seqStateK hβ hG d s K,
          (((1 / 4 : ℝ) : AddCircle (1 : ℝ)), (b₀ : AddCircle (1 : ℝ)))),
          (((0 : ℝ) : AddCircle (1 : ℝ)), (β₀ : AddCircle (1 : ℝ)))) := by
  have hst := seqStateK_machine hβ hG hm s hlap
  have h := seqFlowK_one (stepForm_isSymplectic hβ) hK
    (fun i => contMDiff_machineEnergy hG d lapped m i) (L := machineDur d lapped m)
    (M := fun i => if lapped i then |b₀| else M i)
    (s, (((1 / 4 : ℝ) : AddCircle (1 : ℝ)), (b₀ : AddCircle (1 : ℝ)))) (b₀ := β₀)
    (fun i hi => by
      cases hl : lapped i
      · rw [show machineDur d lapped m i = d i by simp [machineDur, hl]]
        exact (hdir i hi hl).2.2
      · rw [show machineDur d lapped m i = m by simp [machineDur, hl]]
        exact Nat.cast_nonneg m)
    (fun i hi => by
      rw [hst i hi.le]
      cases hl : lapped i
      · rw [show machineEnergy G d lapped m i = fun p : S × KTorus => G i p.1 by
          simp [machineEnergy, hl]]
        simpa [hl] using (hdir i hi hl).1
      · rw [show machineEnergy G d lapped m i
            = clockEnergy (G i) (lapWindow_periodic (d i / m)) rampF_periodic by
          simp [machineEnergy, hl], clockEnergy_quarter _ _ _ hb16]
        simp)
    (fun i hi => by
      cases hl : lapped i
      · rw [show machineDur d lapped m i = d i by simp [machineDur, hl]]
        simpa [hl] using (hdir i hi hl).2.1
      · rw [show machineDur d lapped m i = m by simp [machineDur, hl]]
        simpa [hl] using hout)
  rw [hst K le_rfl] at h
  exact h

end Machine

end CSD.RecordLayer

end
