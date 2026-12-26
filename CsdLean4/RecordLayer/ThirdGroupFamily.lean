/-
Copyright (c) 2026 Zayn Blore. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zayn Blore
-/
module

public import CsdLean4.RecordLayer.FamilyDeviceCount
public import CsdLean4.RecordLayer.TriangleVelocityFamily
public import CsdLean4.RecordLayer.UnifiedTorusFamilySecondEvent

/-!
# A third group of five clocks, moving along the second axis, with its charts of both events

**Category:** 7-SigmaLayer (the record layer). BACKLOG #447, RS10, tasks 9, 11, 12 and 13, owed
item (a); obligations UO-28, UO-30, UO-31. No new assumption.

The family has two groups of five clocks: one at rest and one moving at `3/5` of the lattice's
speed along the first axis (UD-343 to UD-346). Here is a third, moving at `3/5` along the second
axis. The swap of the first two axes carries the family's four messenger directions `(3,0,0)`,
`(0,3,0)`, `(0,0,3)`, `(2,2,1)` to themselves as a set, so the third group's configuration is
the image of the moving group's under that swap, and every run is a run of
`torus_family_device_count` (UD-426) with the clock's momentum along the second axis
(`dirMom`, `RecordLayer/TriangleVelocityFamily.lean`).

For the first event (the origin at the time `0`) the group's five clocks are the swapped
clocks of the moving group. The second event is not at the group's origin: in its frame it is
at the time `4800 Q k` and the place `1024 Q k · (9/4, −45/16, 0)`. Five more clocks of the
group, in the same arrangement about that place, read it.

* `swapXY`, `norm_swapXY_sub`, `swapXY_swapXY`, `swapXY_fivePlace`, `norm_swapXY`;
* `crossPlaces`, ★★ `cross_chart_linear`, `cross_chart_linear_at` — **the third group's chart is
  linear in the error**, at its origin and about any place: the moving group's theorem carried
  by the swap;
* `crossE`, `norm_crossE`, `inner_crossE_fivePlace`, `crossEvent`,
  ★ `boostD_crossE_second_event`, `norm_crossEvent_sq`;
* `crossDir`, `crossRelV`, `crossC`, `crossAx`, ★ `cross_rel_le`;
* `crossClockRun`, ★★ `torus_cross_count` — one clock of the third group, from the flow;
* `CrossWindows`, `CrossTickCounts`, `crossReadingsFirst`, `crossReadingsSecond`;
* ★★★ `torus_cross_family_charts` — **ten tick counts, each of its own flow, whose corrected
  readings are within `52 Q` of the third group's distances from the first event, and of
  `4800 Q k` plus its distances from the second.**

## Exact scope

* **Ten flows, not one arena.** Each run has one messenger of the family, started at the origin
  of the lattice, and one clock, started at the relative place of the configuration: for the
  second event the pair is read from the origin here; with the family's second-event messengers
  at their places it is `cross_second_event_labelled` (`RecordLayer/ThirdGroupLabels.lean`,
  UD-450), the same flow by the gate's dependence on the difference of the sites.
* **The second event is read by five further clocks of the group**, not by the five that read
  the first: the arrangement about the event's place is the same.
* **The velocity `3/5` along the second axis, the places and the offsets are supplied** (the
  places are the fabric's, the author's decision under UO-28). The offsets are `3/4` of the
  clock's coordinate along the motion: `6, −9, −9, 1, 8` for the first event and
  `15/4, −45/4, −45/4, −5/4, 23/4` for the second.
* **The rate and the relative velocities are proved** (`dirRate_mem`, `cross_rel_le`).
* Flow times (UA-7); `Q ≥ 10⁴⁰ k⁸`.

References: `specs/future-work.md` (records to spacetime); `specs/BACKLOG.md` #447, #444;
`specs/unified-record-spacetime-plan.md` (UO-28, UO-30, UO-31, UD-334, UD-343 to UD-346, UD-426,
UD-447); `RecordLayer/FamilyDeviceCount.lean` (`torus_family_device_count`);
`RecordLayer/TriangleVelocityFamily.lean` (`dirMom`, `dirRate_mem`, `dir_vel_sub_le`);
`RecordLayer/ReceptionChartLinear.lean` (`moving_chart_linear`, `movPlaces`, `movDists`,
`FitsFive`, `FiveReadingsNear`); `RecordLayer/UnifiedTorusMovingFamily.lean`
(`torus_moving_family_chart`, `family_mov_reading_le`);
`RecordLayer/UnifiedTorusFamilySecondEvent.lean` (`torus_moving_family_second_event`).
-/

@[expose] public section

noncomputable section

open CSD.CV CSD.LF4 Projectivization Matrix.UnitaryGroup MeasureTheory NormedSpace Set
open scoped Manifold ContDiff Matrix Matrix.Norms.L2Operator LinearAlgebra.Projectivization
open scoped Topology Kronecker RealInnerProductSpace

namespace CSD.RecordLayer

/-! ### The swap of the first two axes -/

/-- The swap of the first two coordinates of space. -/
def swapXY (y : EuclideanSpace ℝ (Fin 3)) : EuclideanSpace ℝ (Fin 3) :=
  WithLp.toLp 2 ![y 1, y 0, y 2]

theorem swapXY_apply_zero (y : EuclideanSpace ℝ (Fin 3)) : swapXY y 0 = y 1 := by
  simp [swapXY]

theorem swapXY_apply_one (y : EuclideanSpace ℝ (Fin 3)) : swapXY y 1 = y 0 := by
  simp [swapXY]

theorem swapXY_apply_two (y : EuclideanSpace ℝ (Fin 3)) : swapXY y 2 = y 2 := by
  simp [swapXY]

/-- The swap keeps distances. -/
theorem norm_swapXY_sub (y q : EuclideanSpace ℝ (Fin 3)) : ‖swapXY y - swapXY q‖ = ‖y - q‖ := by
  have h : ‖swapXY y - swapXY q‖ ^ 2 = ‖y - q‖ ^ 2 := by
    rw [norm_sub_sq_three, norm_sub_sq_three]
    simp only [swapXY_apply_zero, swapXY_apply_one, swapXY_apply_two]
    ring
  exact (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).1 h

theorem swapXY_swapXY (y : EuclideanSpace ℝ (Fin 3)) : swapXY (swapXY y) = y := by
  ext k
  fin_cases k <;> simp [swapXY]

theorem swapXY_zero : swapXY 0 = 0 := by
  ext k
  fin_cases k <;> simp [swapXY]

theorem norm_swapXY (y : EuclideanSpace ℝ (Fin 3)) : ‖swapXY y‖ = ‖y‖ := by
  have h := norm_swapXY_sub y 0
  rwa [swapXY_zero, sub_zero, sub_zero] at h

theorem swapXY_fivePlace (Q a b c : ℝ) : swapXY (fivePlace Q a b c) = fivePlace Q b a c := by
  ext k
  fin_cases k <;> simp [swapXY, fivePlace]

/-! ### The third group's chart -/

/-- **The third group's five places**: the moving group's, with the first two axes swapped. -/
def crossPlaces (Q : ℝ) : Fin 5 → EuclideanSpace ℝ (Fin 3) := fun i => swapXY (movPlaces Q i)

/-- A point that fits readings at the third group's places is the swap of one that fits them
at the moving group's. -/
theorem fitsFive_cross {Q e T : ℝ} {σ : Fin 5 → ℝ} {y : EuclideanSpace ℝ (Fin 3)}
    (h : FitsFive (crossPlaces Q) σ e T y) : FitsFive (movPlaces Q) σ e T (swapXY y) := by
  intro i
  have h1 : |‖y - swapXY (movPlaces Q i)‖ - (σ i - T)| ≤ e := h i
  have e1 : ‖swapXY y - movPlaces Q i‖ = ‖y - swapXY (movPlaces Q i)‖ := by
    have := norm_swapXY_sub (swapXY y) (movPlaces Q i)
    rw [swapXY_swapXY] at this
    exact this.symm
  rw [e1]
  exact h1

/-- ★★ **The third group's chart is linear in the error.** For readings within `e ≤ 52 Q` of
`T₀` plus the distances of the five places, every `(T, y)` that fits them within `e` at the
third group's places has `‖y‖ ≤ 18 e` and `|T − T₀| ≤ 6 e`. -/
theorem cross_chart_linear {Q T T₀ e : ℝ} {σ : Fin 5 → ℝ} {y : EuclideanSpace ℝ (Fin 3)}
    (hQ : 0 < Q) (he : e ≤ 52 * Q) (hσ : FiveReadingsNear σ (movDists Q) T₀ e)
    (hf : FitsFive (crossPlaces Q) σ e T y) : ‖y‖ ≤ 18 * e ∧ |T - T₀| ≤ 6 * e := by
  have := moving_chart_linear hQ he hσ (fitsFive_cross hf)
  rwa [norm_swapXY] at this

/-- The same about any place `P`: five clocks in the third group's arrangement about `P`. -/
theorem cross_chart_linear_at {Q T T₀ e : ℝ} {σ : Fin 5 → ℝ} {y P : EuclideanSpace ℝ (Fin 3)}
    (hQ : 0 < Q) (he : e ≤ 52 * Q) (hσ : FiveReadingsNear σ (movDists Q) T₀ e)
    (hf : FitsFive (fun i => P + crossPlaces Q i) σ e T y) :
    ‖y - P‖ ≤ 18 * e ∧ |T - T₀| ≤ 6 * e := by
  refine cross_chart_linear hQ he hσ (fun i => ?_)
  have h1 : |‖y - (P + crossPlaces Q i)‖ - (σ i - T)| ≤ e := hf i
  rwa [show y - (P + crossPlaces Q i) = y - P - crossPlaces Q i by abel] at h1

/-! ### The boost along the second axis -/

/-- The third group's direction of motion: the second axis. -/
def crossE : EuclideanSpace ℝ (Fin 3) := EuclideanSpace.single 1 1

theorem norm_crossE : ‖crossE‖ = 1 := by
  simp [crossE]

theorem inner_crossE_fivePlace (Q a b c : ℝ) : ⟪crossE, fivePlace Q a b c⟫ = 1024 * Q * b := by
  simp [crossE, fivePlace, EuclideanSpace.inner_single_left]

/-- The place of the second event in the third group's frame. -/
def crossEvent (Q : ℝ) : EuclideanSpace ℝ (Fin 3) := fivePlace Q (9 / 4) (-45 / 16) 0

/-- ★ **The second event in the third group's frame**: the boost by `3/5` along the second axis
carries the resting time `3840 Q` and place `1024 Q · (9/4, 0, 0)` to the time `4800 Q` and the
place `1024 Q · (9/4, −45/16, 0)`. -/
theorem boostD_crossE_second_event (Q : ℝ) :
    boostD crossE (3 / 5) (3840 * Q, fivePlace Q (9 / 4) 0 0) = (4800 * Q, crossEvent Q) := by
  have hn : ⟪crossE, fivePlace Q (9 / 4) 0 0⟫ = 1024 * Q * 0 := inner_crossE_fivePlace Q _ _ _
  refine Prod.ext ?_ ?_
  · simp only [boostD, hn, boostGamma_three_fifths]
    ring
  · simp only [boostD, hn, boostGamma_three_fifths]
    ext k
    fin_cases k <;> (simp [fivePlace, crossE, crossEvent]; try ring)

theorem norm_crossEvent_sq (Q : ℝ) : ‖crossEvent Q‖ ^ 2 = 13602816 * Q ^ 2 := by
  have h := norm_sub_sq_three (crossEvent Q) 0
  rw [sub_zero] at h
  rw [h]
  simp only [crossEvent, fivePlace_zero, fivePlace_one, fivePlace_two, PiLp.zero_apply,
    sub_zero]
  ring

/-! ### The third group's clocks -/

/-- The direction of the third group's momentum: `3` along the second axis. -/
def crossDir : Fin 3 → ℤ := ![0, 3, 0]

theorem crossDir_sq_sum : ∑ l, ((crossDir l : ℤ) : ℝ) ^ 2 = 9 := by
  simp [Fin.sum_univ_three, crossDir]
  norm_num

/-- The velocity at which the messenger `m` gains on a clock of the third group. -/
def crossRelV (m : Fin 4) (i : Fin 3) : ℝ := 4 * (isoDir m i : ℝ) / 3 - 4 / 5 * (crossDir i : ℝ)

/-- The start of the clock that the messenger `m` meets, in units of `1024 Q k` sites for the
first event and `1280 Q k` for the second. -/
def crossC (m : Fin 4) (i : Fin 3) : ℤ := 5 * (isoDir m i : ℤ) - (if i = 1 then 9 else 0)

/-- An axis on which the messenger `m` and its clock start well apart. -/
def crossAx : Fin 4 → Fin 3 := ![0, 1, 2, 0]

theorem abs_crossC_le : ∀ m i, |crossC m i| ≤ 15 := by decide

theorem le_abs_crossC_crossAx : ∀ m, 5 ≤ |crossC m (crossAx m)| := by decide

/-- ★ **The messenger `m` gains on a clock of the third group at `crossRelV m`**, within
`151/(10⁷ k)`. -/
theorem cross_rel_le {k : ℕ} (hk : 1 ≤ k) (m : Fin 4) (i : Fin 3) :
    |groupVelD 2 (famMu k) (famMom k m) i - groupVelD 2 (famMovMu k) (dirMom k crossDir) i
      - crossRelV m i| ≤ 151 / (10 ^ 7 * k) := by
  have hk1 : (1 : ℝ) ≤ k := by exact_mod_cast hk
  have hk0 : (0 : ℝ) < k := by linarith
  have hm := abs_le.1 (abs_groupVelD_fam_sub_le hk m i)
  have hu := abs_le.1 (dir_vel_sub_le hk crossDir_sq_sum i)
  have hn3 := isoDir_cast_le m i
  have hn0 : (0 : ℝ) ≤ isoDir m i := Nat.cast_nonneg _
  have hq : 148 / 10 ^ 7 / (k : ℝ) ^ 2 ≤ 148 / (10 ^ 7 * k) := by
    rw [div_div]
    exact div_le_div_of_nonneg_left (by norm_num) (by positivity) (by nlinarith)
  have hq0 : 0 ≤ 148 / 10 ^ 7 / (k : ℝ) ^ 2 := by positivity
  have hmn : (isoDir m i : ℝ) / 3 * (148 / 10 ^ 7 / (k : ℝ) ^ 2) ≤ 148 / (10 ^ 7 * k) :=
    (mul_le_of_le_one_left hq0 (by linarith)).trans hq
  have e151 : (151 : ℝ) / (10 ^ 7 * k) = 148 / (10 ^ 7 * k) + 3 / (10 ^ 7 * k) := by ring
  unfold crossRelV
  rw [abs_le, e151]
  constructor <;> linarith [hm.1, hm.2, hu.1, hu.2]

section Runs

variable {L : ℕ} [NeZero L] {a b : ℕ}

/-- **The run of one clock of the third group**: the family's messenger `m`, started at the
origin, and a clock with its momentum along the second axis, started at `Q k · cv`, with the
family's gate and pointer. -/
def crossClockRun {Q k : ℕ} (hk : 1 ≤ k) (hQ : 10 ^ 40 * k ^ 8 ≤ Q) (hL : L = 65536 * Q * k)
    (m : Fin 4) (e₁ : (Fin 3 → ZMod L) × (Fin 2 × Fin 2) ≃ Fin (a + 1))
    (e₂ : ((Fin 3 → ZMod L) × (Fin 2 × Fin 2)) × Fin 2 ≃ Fin (b + 1)) (cv : Fin 3 → ℤ)
    (s : ℝ) : EchoSigma (a * (b + 1) + b) :=
  coincFlow e₁ e₂
    (latticeDiracHam (L := L) (fun i : Fin 3 => pauli 0 ⊗ₖ pauli i)
      (pauli 2 ⊗ₖ (1 : Matrix (Fin 2) (Fin 2) ℂ)) 2 (famMu k))
    (deviceHamD (L := L) (fun i : Fin 3 => pauli 0 ⊗ₖ pauli i)
      (pauli 2 ⊗ₖ (1 : Matrix (Fin 2) (Fin 2) ℂ)) 2 (famMovMu k)
      (famMovMu k + 16 / (Q : ℝ))) 0
    (gateOp (Prod.fst : (Fin 3 → ZMod L) × (Fin 2 × Fin 2) → Fin 3 → ZMod L)
      (shiftedDeviceSiteD (S := Fin 2 × Fin 2) (famMovSite L Q k cv))
      (fun k' k'' => ¬ torusNear L (fun _ => Real.pi / (20000 * k)) k' k'')
      (levelSwap ((Fin 3 → ZMod L) × (Fin 2 × Fin 2))))
    trainF_periodic (scaledTrainF_periodic (16 / (10 * (Q : ℝ)))) contDiff_trainF
    (contDiff_scaledTrainF (16 / (10 * (Q : ℝ)))) s
    ((idxArenaEquiv (prodIdx e₁ e₂)
      (prodRay (Projectivization.mk ℂ _ (famPacket_ne_zero hk hQ hL m))
        (Projectivization.mk ℂ _
          (famDevice_ne_zero hk hQ hL (famMovMu_pos hk) (dirLo Q crossDir)))), arrivalFibre),
      ((((1 / 12 : ℝ) : CircleFibre)), (0 : AddCircle (1 : ℝ))))

set_option maxHeartbeats 1600000 in
/-- ★★ **One clock of the third group, from the flow.** The lattice `L = 65536 Q k`,
`Q ≥ 10⁴⁰ k⁸`; the family's messenger `m` and a clock of the family's rest energy with its
momentum `κ/k` along the second axis, started at `Q k · cv` where `crossRelV m · τ = cv`. At
every reading time within `τ Q k/(W k)` of the meeting `τ Q k` the pointer has a tick count
whose product with the rest tick is within `Q · famMovB τ D W` of `(4/5) τ Q k`. -/
theorem torus_cross_count {Q k τ D W : ℕ} (hk : 1 ≤ k) (hQ : 10 ^ 40 * k ^ 8 ≤ Q)
    (hL : L = 65536 * Q * k) (m : Fin 4) (e₁ : (Fin 3 → ZMod L) × (Fin 2 × Fin 2) ≃ Fin (a + 1))
    (e₂ : ((Fin 3 → ZMod L) × (Fin 2 × Fin 2)) × Fin 2 ≃ Fin (b + 1)) (cv : Fin 3 → ℤ)
    (hτ0 : 0 < τ) (hτ : τ ≤ 6144) (hcv : ∀ l, crossRelV m l * τ = (cv l : ℝ))
    (hsn : ∀ l, 60000 * (|(cv l : ℝ)| / W + 152 * τ / 10 ^ 7) ≤ 32768)
    (i₀ : Fin 3) (hci : |(cv i₀ : ℝ)| ≤ 30000) (hD1 : 1 ≤ D) (hDW : D ≤ W) (hW : 1000 ≤ W)
    (hap : 32768 < 12000 * (|(cv i₀ : ℝ)| / D - 151 * τ / 10 ^ 7)) {t : ℝ}
    (ht1 : (τ : ℝ) * Q * k - (τ : ℝ) * Q * k / (W * k) ≤ t)
    (ht2 : t ≤ (τ : ℝ) * Q * k + (τ : ℝ) * Q * k / (W * k)) :
    ∃ N : ℕ, IsTickCount {x : EchoSigma (a * (b + 1) + b) | x.2 ∈ readyArc 2}
        {x : EchoSigma (a * (b + 1) + b) | x.2 ∈ displayArc}
        (crossClockRun hk hQ hL m e₁ e₂ cv) t N
      ∧ |(N : ℝ) * (2 * Real.pi / (16 / (Q : ℝ))) - 4 / 5 * ((τ : ℝ) * Q * k)|
          ≤ Q * famMovB τ D W := by
  have hk1 : (1 : ℝ) ≤ k := by exact_mod_cast hk
  have hQr : (10 : ℝ) ^ 40 * (k : ℝ) ^ 8 ≤ Q := by exact_mod_cast hQ
  have hk8 : (1 : ℝ) ≤ (k : ℝ) ^ 8 := one_le_pow₀ hk1
  have hQ0 : (0 : ℝ) < Q := lt_of_lt_of_le (by positivity) hQr
  have hQ1 : 1 ≤ Q := by
    have : 1 ≤ 10 ^ 40 * k ^ 8 := Nat.one_le_iff_ne_zero.2 (by positivity)
    omega
  have hΔ0 : (0 : ℝ) < 16 / (Q : ℝ) := by positivity
  have hΔμ : 16 / (Q : ℝ) ≤ 1 / (10 ^ 12 * (k : ℝ) ^ 2) := by
    rw [div_le_div_iff₀ hQ0 (by positivity)]
    have : (k : ℝ) ^ 2 ≤ (k : ℝ) ^ 8 := pow_le_pow_right₀ hk1 (by norm_num)
    nlinarith
  have hΔ : 16 / (Q : ℝ) ≤ famMovMu k / (10 ^ 9 * k) := by
    have h1 : 1 / (10 ^ 12 * (k : ℝ) ^ 2) = 1 / (1000 * (k : ℝ)) / (10 ^ 9 * k) := by
      field_simp
      ring
    have h2 : 1 / (1000 * (k : ℝ)) / (10 ^ 9 * k) ≤ famMovMu k / (10 ^ 9 * k) :=
      div_le_div_of_nonneg_right (one_div_le_famMovMu hk) (by positivity)
    linarith
  obtain ⟨N, hN, hb⟩ := torus_family_device_count hk hQ hL m e₁ e₂ (famMovMu_pos hk)
    (one_div_le_famMovMu hk) (dirLo Q crossDir)
    (fun l => dirMom_eq_angle hk hQ1 hL crossDir l) (r := 4 / 5) (by norm_num) le_rfl
    (dirRate_mem hk crossDir_sq_sum hΔ0 hΔ) (crossRelV m) (cross_rel_le hk m) cv hτ0 hτ hcv
    hsn i₀ hci hD1 hDW hW hap ht1 ht2
  refine ⟨N, hN, ?_⟩
  have e : movDevB (4 / 5) τ D W = famMovB τ D W := by
    unfold movDevB famMovB
    ring
  rw [e] at hb
  exact hb

/-- **The ten reading windows** of the third group: those of the moving group. -/
def CrossWindows (Q k : ℕ) (u₁ u₂ : Fin 4 → ℝ) (uE₁ uE₂ : ℝ) : Prop :=
  (∀ m, ((3840 : ℕ) * (Q : ℝ) * k - (3840 : ℕ) * (Q : ℝ) * k / (32000 * k) ≤ u₁ m
      ∧ u₁ m ≤ (3840 : ℕ) * (Q : ℝ) * k + (3840 : ℕ) * (Q : ℝ) * k / (32000 * k)))
  ∧ ((5120 : ℕ) * (Q : ℝ) * k - (5120 : ℕ) * (Q : ℝ) * k / (32000 * k) ≤ uE₁
      ∧ uE₁ ≤ (5120 : ℕ) * (Q : ℝ) * k + (5120 : ℕ) * (Q : ℝ) * k / (32000 * k))
  ∧ (∀ m, ((4800 : ℕ) * (Q : ℝ) * k - (4800 : ℕ) * (Q : ℝ) * k / (48000 * k) ≤ u₂ m
      ∧ u₂ m ≤ (4800 : ℕ) * (Q : ℝ) * k + (4800 : ℕ) * (Q : ℝ) * k / (48000 * k)))
  ∧ ((6080 : ℕ) * (Q : ℝ) * k - (6080 : ℕ) * (Q : ℝ) * k / (24000 * k) ≤ uE₂
      ∧ uE₂ ≤ (6080 : ℕ) * (Q : ℝ) * k + (6080 : ℕ) * (Q : ℝ) * k / (24000 * k))

/-- **The ten tick counts** of the third group, each of its own flow: for each event the four
clocks met by the family's four messengers and a fifth met by the second messenger. -/
def CrossTickCounts {Q k : ℕ} (hk : 1 ≤ k) (hQ : 10 ^ 40 * k ^ 8 ≤ Q)
    (hL : L = 65536 * Q * k) (e₁ : (Fin 3 → ZMod L) × (Fin 2 × Fin 2) ≃ Fin (a + 1))
    (e₂ : ((Fin 3 → ZMod L) × (Fin 2 × Fin 2)) × Fin 2 ≃ Fin (b + 1))
    (u₁ u₂ : Fin 4 → ℝ) (uE₁ uE₂ : ℝ) (C₁ C₂ : Fin 4 → ℕ) (CE₁ CE₂ : ℕ) : Prop :=
  (∀ m, IsTickCount {x : EchoSigma (a * (b + 1) + b) | x.2 ∈ readyArc 2}
      {x : EchoSigma (a * (b + 1) + b) | x.2 ∈ displayArc}
      (crossClockRun hk hQ hL m e₁ e₂ (fun l => 1024 * crossC m l)) (u₁ m) (C₁ m))
  ∧ IsTickCount {x : EchoSigma (a * (b + 1) + b) | x.2 ∈ readyArc 2}
      {x : EchoSigma (a * (b + 1) + b) | x.2 ∈ displayArc}
      (crossClockRun hk hQ hL 1 e₁ e₂ (![0, 8192, 0] : Fin 3 → ℤ)) uE₁ CE₁
  ∧ (∀ m, IsTickCount {x : EchoSigma (a * (b + 1) + b) | x.2 ∈ readyArc 2}
      {x : EchoSigma (a * (b + 1) + b) | x.2 ∈ displayArc}
      (crossClockRun hk hQ hL m e₁ e₂ (fun l => 1280 * crossC m l)) (u₂ m) (C₂ m))
  ∧ IsTickCount {x : EchoSigma (a * (b + 1) + b) | x.2 ∈ readyArc 2}
      {x : EchoSigma (a * (b + 1) + b) | x.2 ∈ displayArc}
      (crossClockRun hk hQ hL 1 e₁ e₂ (![0, 9728, 0] : Fin 3 → ℤ)) uE₂ CE₂

end Runs

/-- **The third group's corrected readings of the first event**, in the order of the moving
group's places: `C m` is the count of the clock met by the messenger `m`. -/
def crossReadingsFirst (Q k : ℕ) (C : Fin 4 → ℕ) (CE : ℕ) : Fin 5 → ℝ :=
  ![movReading ((Q : ℝ) * k) ((C 1 : ℝ) * (2 * Real.pi / (16 / (Q : ℝ)))) 6,
    movReading ((Q : ℝ) * k) ((C 0 : ℝ) * (2 * Real.pi / (16 / (Q : ℝ)))) (-9),
    movReading ((Q : ℝ) * k) ((C 2 : ℝ) * (2 * Real.pi / (16 / (Q : ℝ)))) (-9),
    movReading ((Q : ℝ) * k) ((C 3 : ℝ) * (2 * Real.pi / (16 / (Q : ℝ)))) 1,
    movReading ((Q : ℝ) * k) ((CE : ℝ) * (2 * Real.pi / (16 / (Q : ℝ)))) 8]

/-- **The third group's corrected readings of the second event.** -/
def crossReadingsSecond (Q k : ℕ) (C : Fin 4 → ℕ) (CE : ℕ) : Fin 5 → ℝ :=
  ![movReading ((Q : ℝ) * k) ((C 1 : ℝ) * (2 * Real.pi / (16 / (Q : ℝ)))) (15 / 4),
    movReading ((Q : ℝ) * k) ((C 0 : ℝ) * (2 * Real.pi / (16 / (Q : ℝ)))) (-45 / 4),
    movReading ((Q : ℝ) * k) ((C 2 : ℝ) * (2 * Real.pi / (16 / (Q : ℝ)))) (-45 / 4),
    movReading ((Q : ℝ) * k) ((C 3 : ℝ) * (2 * Real.pi / (16 / (Q : ℝ)))) (-5 / 4),
    movReading ((Q : ℝ) * k) ((CE : ℝ) * (2 * Real.pi / (16 / (Q : ℝ)))) (23 / 4)]

section Charts

variable {L : ℕ} [NeZero L] {a b : ℕ}

set_option maxHeartbeats 6400000 in
/-- ★★★ **The third group's readings of both events, from the flow.** For `k ≥ 1`,
`Q ≥ 10⁴⁰ k⁸`, `L = 65536 Q k`, and reading times in the ten windows: there are ten tick
counts, each of its own flow, such that the corrected readings of the first event are within
`52 Q` of the group's five distances, and those of the second within `52 Q` of `4800 Q k` plus
the same distances. -/
theorem torus_cross_family_charts {Q k : ℕ} (hk : 1 ≤ k) (hQ : 10 ^ 40 * k ^ 8 ≤ Q)
    (hL : L = 65536 * Q * k) (e₁ : (Fin 3 → ZMod L) × (Fin 2 × Fin 2) ≃ Fin (a + 1))
    (e₂ : ((Fin 3 → ZMod L) × (Fin 2 × Fin 2)) × Fin 2 ≃ Fin (b + 1))
    {u₁ u₂ : Fin 4 → ℝ} {uE₁ uE₂ : ℝ} (hw : CrossWindows Q k u₁ u₂ uE₁ uE₂) :
    ∃ (C₁ C₂ : Fin 4 → ℕ) (CE₁ CE₂ : ℕ),
      CrossTickCounts hk hQ hL e₁ e₂ u₁ u₂ uE₁ uE₂ C₁ C₂ CE₁ CE₂
      ∧ FiveReadingsNear (crossReadingsFirst Q k C₁ CE₁) (movDists ((Q : ℝ) * k)) 0 (52 * Q)
      ∧ FiveReadingsNear (crossReadingsSecond Q k C₂ CE₂) (movDists ((Q : ℝ) * k))
          (4800 * ((Q : ℝ) * k)) (52 * Q) := by
  obtain ⟨hu₁, huE₁, hu₂, huE₂⟩ := hw
  have hk1 : (1 : ℝ) ≤ k := by exact_mod_cast hk
  have hQr : (10 : ℝ) ^ 40 * (k : ℝ) ^ 8 ≤ Q := by exact_mod_cast hQ
  have hk8 : (1 : ℝ) ≤ (k : ℝ) ^ 8 := one_le_pow₀ hk1
  have hQ0 : (0 : ℝ) < Q := lt_of_lt_of_le (by positivity) hQr
  have hrec₁ : ∀ m l, crossRelV m l * ((3840 : ℕ) : ℝ) = (((1024 * crossC m l : ℤ)) : ℝ) := by
    intro m l
    fin_cases m <;> fin_cases l <;> norm_num [crossRelV, crossC, crossDir, isoDir]
  have hcl₁ : ∀ m l, |(((1024 * crossC m l : ℤ)) : ℝ)| ≤ 15360 := fun m l => by
    have := abs_crossC_le m l
    have h : |((crossC m l : ℤ) : ℝ)| ≤ 15 := by exact_mod_cast this
    push_cast
    rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 1024)]
    linarith
  have hc5₁ : ∀ m, (5120 : ℝ) ≤ |(((1024 * crossC m (crossAx m) : ℤ)) : ℝ)| := fun m => by
    have := le_abs_crossC_crossAx m
    have h : (5 : ℝ) ≤ |((crossC m (crossAx m) : ℤ) : ℝ)| := by exact_mod_cast this
    push_cast
    rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 1024)]
    linarith
  have hcount₁ := fun m => torus_cross_count (τ := 3840) (D := 1500) (W := 32000)
    hk hQ hL m e₁ e₂ (fun l => 1024 * crossC m l) (by norm_num) (by norm_num) (hrec₁ m)
    (fun l => by
      have := hcl₁ m l
      push_cast at this ⊢
      linarith)
    (crossAx m) ((hcl₁ m _).trans (by norm_num)) (by norm_num) (by norm_num) (by norm_num)
    (by
      have := hc5₁ m
      push_cast at this ⊢
      linarith)
    (by have := (hu₁ m).1; push_cast at this ⊢; exact this)
    (by have := (hu₁ m).2; push_cast at this ⊢; exact this)
  choose C₁ hC₁ using hcount₁
  have hE₁ : ∀ l, crossRelV 1 l * ((5120 : ℕ) : ℝ)
      = (((![0, 8192, 0] : Fin 3 → ℤ) l : ℤ) : ℝ) := by
    intro l
    fin_cases l <;> norm_num [crossRelV, crossDir, isoDir]
  obtain ⟨CE₁, hCE₁, hCE₁b⟩ := torus_cross_count (τ := 5120) (D := 2800) (W := 32000)
    hk hQ hL 1 e₁ e₂ (![0, 8192, 0] : Fin 3 → ℤ) (by norm_num) (by norm_num) hE₁
    (fun l => by fin_cases l <;> norm_num)
    1 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by have := huE₁.1; push_cast at this ⊢; exact this)
    (by have := huE₁.2; push_cast at this ⊢; exact this)
  have hrec₂ : ∀ m l, crossRelV m l * ((4800 : ℕ) : ℝ) = (((1280 * crossC m l : ℤ)) : ℝ) := by
    intro m l
    fin_cases m <;> fin_cases l <;> norm_num [crossRelV, crossC, crossDir, isoDir]
  have hcl₂ : ∀ m l, |(((1280 * crossC m l : ℤ)) : ℝ)| ≤ 19200 := fun m l => by
    have := abs_crossC_le m l
    have h : |((crossC m l : ℤ) : ℝ)| ≤ 15 := by exact_mod_cast this
    push_cast
    rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 1280)]
    linarith
  have hc5₂ : ∀ m, (6400 : ℝ) ≤ |(((1280 * crossC m (crossAx m) : ℤ)) : ℝ)| := fun m => by
    have := le_abs_crossC_crossAx m
    have h : (5 : ℝ) ≤ |((crossC m (crossAx m) : ℤ) : ℝ)| := by exact_mod_cast this
    push_cast
    rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 1280)]
    linarith
  have hcount₂ := fun m => torus_cross_count (τ := 4800) (D := 2000) (W := 48000)
    hk hQ hL m e₁ e₂ (fun l => 1280 * crossC m l) (by norm_num) (by norm_num) (hrec₂ m)
    (fun l => by
      have := hcl₂ m l
      push_cast at this ⊢
      linarith)
    (crossAx m) ((hcl₂ m _).trans (by norm_num)) (by norm_num) (by norm_num) (by norm_num)
    (by
      have := hc5₂ m
      push_cast at this ⊢
      linarith)
    (by have := (hu₂ m).1; push_cast at this ⊢; exact this)
    (by have := (hu₂ m).2; push_cast at this ⊢; exact this)
  choose C₂ hC₂ using hcount₂
  have hE₂ : ∀ l, crossRelV 1 l * ((6080 : ℕ) : ℝ)
      = (((![0, 9728, 0] : Fin 3 → ℤ) l : ℤ) : ℝ) := by
    intro l
    fin_cases l <;> norm_num [crossRelV, crossDir, isoDir]
  obtain ⟨CE₂, hCE₂, hCE₂b⟩ := torus_cross_count (τ := 6080) (D := 3300) (W := 24000)
    hk hQ hL 1 e₁ e₂ (![0, 9728, 0] : Fin 3 → ℤ) (by norm_num) (by norm_num) hE₂
    (fun l => by fin_cases l <;> norm_num)
    1 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by have := huE₂.1; push_cast at this ⊢; exact this)
    (by have := huE₂.2; push_cast at this ⊢; exact this)
  have hr₁ : ∀ (m : Fin 4) (c₀ : ℝ),
      |movReading ((Q : ℝ) * k) ((C₁ m : ℝ) * (2 * Real.pi / (16 / (Q : ℝ)))) c₀
        - (16 / 5 * (((3840 : ℕ) : ℝ) * Q * k) - 3 / 4 * c₀ * (1024 * ((Q : ℝ) * k)))|
        ≤ 52 * Q := fun m c₀ =>
    family_mov_reading_le hQ0 c₀ (by
      have := famMovB_reception
      push_cast
      exact this) (hC₁ m).2
  have hrE₁ : |movReading ((Q : ℝ) * k) ((CE₁ : ℝ) * (2 * Real.pi / (16 / (Q : ℝ)))) 8
      - (16 / 5 * (((5120 : ℕ) : ℝ) * Q * k) - 3 / 4 * 8 * (1024 * ((Q : ℝ) * k)))|
      ≤ 52 * Q :=
    family_mov_reading_le hQ0 8 (by
      have := famMovB_fifth
      push_cast
      exact this) hCE₁b
  have hr₂ : ∀ (m : Fin 4) (c₀ : ℝ),
      |movReading ((Q : ℝ) * k) ((C₂ m : ℝ) * (2 * Real.pi / (16 / (Q : ℝ)))) c₀
        - (16 / 5 * (((4800 : ℕ) : ℝ) * Q * k) - 3 / 4 * c₀ * (1024 * ((Q : ℝ) * k)))|
        ≤ 52 * Q := fun m c₀ =>
    family_mov_reading_le hQ0 c₀ (by
      have := famMovB_later_reception
      push_cast
      exact this) (hC₂ m).2
  have hrE₂ : |movReading ((Q : ℝ) * k) ((CE₂ : ℝ) * (2 * Real.pi / (16 / (Q : ℝ)))) (23 / 4)
      - (16 / 5 * (((6080 : ℕ) : ℝ) * Q * k) - 3 / 4 * (23 / 4) * (1024 * ((Q : ℝ) * k)))|
      ≤ 52 * Q :=
    family_mov_reading_le hQ0 (23 / 4) (by
      have := famMovB_later_fifth
      push_cast
      exact this) hCE₂b
  have hnear₁ : FiveReadingsNear
      ![movReading ((Q : ℝ) * k) ((C₁ 1 : ℝ) * (2 * Real.pi / (16 / (Q : ℝ)))) 6,
        movReading ((Q : ℝ) * k) ((C₁ 0 : ℝ) * (2 * Real.pi / (16 / (Q : ℝ)))) (-9),
        movReading ((Q : ℝ) * k) ((C₁ 2 : ℝ) * (2 * Real.pi / (16 / (Q : ℝ)))) (-9),
        movReading ((Q : ℝ) * k) ((C₁ 3 : ℝ) * (2 * Real.pi / (16 / (Q : ℝ)))) 1,
        movReading ((Q : ℝ) * k) ((CE₁ : ℝ) * (2 * Real.pi / (16 / (Q : ℝ)))) 8]
      (movDists ((Q : ℝ) * k)) 0 (52 * Q) := by
    intro i
    fin_cases i
    · exact (show |movReading ((Q : ℝ) * k) ((C₁ 1 : ℝ) * (2 * Real.pi / (16 / (Q : ℝ)))) 6
          - 0 - 1024 * ((Q : ℝ) * k) * (15 / 2)| ≤ 52 * Q by
        convert hr₁ 1 (6) using 2
        push_cast
        ring)
    · exact (show |movReading ((Q : ℝ) * k) ((C₁ 0 : ℝ) * (2 * Real.pi / (16 / (Q : ℝ)))) (-9)
          - 0 - 1024 * ((Q : ℝ) * k) * (75 / 4)| ≤ 52 * Q by
        convert hr₁ 0 (-9) using 2
        push_cast
        ring)
    · exact (show |movReading ((Q : ℝ) * k) ((C₁ 2 : ℝ) * (2 * Real.pi / (16 / (Q : ℝ)))) (-9)
          - 0 - 1024 * ((Q : ℝ) * k) * (75 / 4)| ≤ 52 * Q by
        convert hr₁ 2 (-9) using 2
        push_cast
        ring)
    · exact (show |movReading ((Q : ℝ) * k) ((C₁ 3 : ℝ) * (2 * Real.pi / (16 / (Q : ℝ)))) 1
          - 0 - 1024 * ((Q : ℝ) * k) * (45 / 4)| ≤ 52 * Q by
        convert hr₁ 3 (1) using 2
        push_cast
        ring)
    · exact (show |movReading ((Q : ℝ) * k) ((CE₁ : ℝ) * (2 * Real.pi / (16 / (Q : ℝ)))) 8
          - 0 - 1024 * ((Q : ℝ) * k) * 10| ≤ 52 * Q by
        convert hrE₁ using 2
        push_cast
        ring)
  have hnear₂ : FiveReadingsNear
      ![movReading ((Q : ℝ) * k) ((C₂ 1 : ℝ) * (2 * Real.pi / (16 / (Q : ℝ)))) (15 / 4),
        movReading ((Q : ℝ) * k) ((C₂ 0 : ℝ) * (2 * Real.pi / (16 / (Q : ℝ)))) (-45 / 4),
        movReading ((Q : ℝ) * k) ((C₂ 2 : ℝ) * (2 * Real.pi / (16 / (Q : ℝ)))) (-45 / 4),
        movReading ((Q : ℝ) * k) ((C₂ 3 : ℝ) * (2 * Real.pi / (16 / (Q : ℝ)))) (-5 / 4),
        movReading ((Q : ℝ) * k) ((CE₂ : ℝ) * (2 * Real.pi / (16 / (Q : ℝ)))) (23 / 4)]
      (movDists ((Q : ℝ) * k)) (4800 * ((Q : ℝ) * k)) (52 * Q) := by
    intro i
    fin_cases i
    · exact (show |movReading ((Q : ℝ) * k) ((C₂ 1 : ℝ) * (2 * Real.pi / (16 / (Q : ℝ)))) (15 / 4)
          - 4800 * ((Q : ℝ) * k) - 1024 * ((Q : ℝ) * k) * (15 / 2)| ≤ 52 * Q by
        convert hr₂ 1 (15 / 4) using 2
        push_cast
        ring)
    · exact (show |movReading ((Q : ℝ) * k) ((C₂ 0 : ℝ) * (2 * Real.pi / (16 / (Q : ℝ)))) (-45 / 4)
          - 4800 * ((Q : ℝ) * k) - 1024 * ((Q : ℝ) * k) * (75 / 4)| ≤ 52 * Q by
        convert hr₂ 0 (-45 / 4) using 2
        push_cast
        ring)
    · exact (show |movReading ((Q : ℝ) * k) ((C₂ 2 : ℝ) * (2 * Real.pi / (16 / (Q : ℝ)))) (-45 / 4)
          - 4800 * ((Q : ℝ) * k) - 1024 * ((Q : ℝ) * k) * (75 / 4)| ≤ 52 * Q by
        convert hr₂ 2 (-45 / 4) using 2
        push_cast
        ring)
    · exact (show |movReading ((Q : ℝ) * k) ((C₂ 3 : ℝ) * (2 * Real.pi / (16 / (Q : ℝ)))) (-5 / 4)
          - 4800 * ((Q : ℝ) * k) - 1024 * ((Q : ℝ) * k) * (45 / 4)| ≤ 52 * Q by
        convert hr₂ 3 (-5 / 4) using 2
        push_cast
        ring)
    · exact (show |movReading ((Q : ℝ) * k) ((CE₂ : ℝ) * (2 * Real.pi / (16 / (Q : ℝ)))) (23 / 4)
          - 4800 * ((Q : ℝ) * k) - 1024 * ((Q : ℝ) * k) * 10| ≤ 52 * Q by
        convert hrE₂ using 2
        push_cast
        ring)
  exact ⟨C₁, C₂, CE₁, CE₂, ⟨fun m => (hC₁ m).1, hCE₁, fun m => (hC₂ m).1, hCE₂⟩, hnear₁, hnear₂⟩

end Charts

end CSD.RecordLayer

end
