/-
Copyright (c) 2026 Zayn Blore. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zayn Blore
-/
module

public import CsdLean4.RecordLayer.UnifiedTorusDevice
public import CsdLean4.CV.DiracClockDilationD

/-!
# A clock packet on the torus swings at the splitting of its levels

**Category:** 7-SigmaLayer (the record layer). BACKLOG #444, fifteenth brick: statement S2 of
[`specs/unified-m7-feasibility.md`](../../specs/unified-m7-feasibility.md) §5, obligations UO-17
and UO-29. The second of the two hypotheses of `torus_moving_gate_reading` (UD-325) for the
flat device of UD-326. No new assumption beyond UA-12 and UA-18.

The pointer reads the level swap of the device, whose expectation is twice the real part of
the coherence between the two levels over the norm. For the flat device the coherence starts
at `i A₀`, `A₀ > 0`, and turns at the splitting `R = E¹(k₀) − E⁰(k₀)` of the two levels at the
centre `k₀` of the window, within the window's spread of splittings (UD-235, UD-238). So the
reading is `A₀ sin(R s)` within an error that grows with `s`, and its accumulation is
`(A₀/R)(1 − cos R t)` within an error of order `t²`.

* `chainInnerD_smul_right`; `flatAlignD` (`A₀`, the coherence of the two levels at the start,
  without the phase); ★ `flatCoherenceD_zero_eq`, `flatAlignD_pos`,
  `sum_norm_levelWeightD_flat` — the start's coherence is a positive real number, and it is
  the total weight of the momenta;
* `levelWeightD_flat_mem`, ★★ `flatAlignD_mem` — **`1 − ((μ₁ − μ₀)/μ₀)² ≤ A₀ ≤ 1`** (since
  UD-329);
* ★★ `arenaObs_levelSwap_flatDevice` — **the reading along the free orbit of the flat
  device's ray is the real part of `i` times the coherence**;
* ★★ `abs_arenaObs_levelSwap_flatDevice_sub_le` — **it is `A₀ sin(R s)` within
  `|s| A₀ · 4J² (μ₁ − μ₀)/μ₀² · w`**, `w` the window's width in angle;
* ★★★ `flatDevice_swing` — **the accumulated reading**: for `0 ≤ t`,
  `|−2z ∫₀ᵗ reading − (−2z A₀/R)(1 − cos R t)| ≤ |z| A₀ · 4J² (μ₁ − μ₀)/μ₀² · w · t²`. This is
  the hypothesis `hclock` of `torus_moving_gate_reading` with `A = −2z A₀/R`.

## Exact scope

* **The swing only, along the free orbit.** With UD-326 both hypotheses of UD-325 now hold
  for the flat device, but UD-325 is not instantiated here: no count of a moving clock is a
  theorem of this module. The device and the messenger both start at the origin, so the
  instance needs a device placed away from it.
* **The rate is the splitting at the centre of the window, in flow time.** That it is
  `√(1 − |u|²)` times the rest splitting `μ₁ − μ₀`, `u` the device's velocity over `2J`, is
  UD-238's, within its errors, and is not restated.
* **The error grows as `t²`** and is proportional to the window's width `w` and to
  `(μ₁ − μ₀)/μ₀²`. No values are chosen.
* **`0 < μ₀ ≤ μ₁`; flow times (UA-7).** UO-17 and UO-29 are not met.

References: `specs/future-work.md` (records to spacetime); `specs/BACKLOG.md` #444;
`specs/unified-record-spacetime-plan.md` (UA-12, UA-18, UO-17, UO-29, UD-235, UD-238, UD-325,
UD-326); `CV/DiracClockPacketD.lean` (`levelCoherenceD_eq`, `levelWeightD`,
`levelSpinOverlapD_eq`, `deviceCoherenceD_devicePacketD`); `CV/DiracClockDilationD.lean`
(`levelCoherenceD_rate_width`); `RecordLayer/UnifiedDiracClock.lean` (`levelSwap`,
`arenaObs_levelSwap_kick_mk`, `clockQuad`, `clockHand`, `integral_clockQuad`,
`abs_integral_clockFreeRead_sub_le`, the ring's form of this module);
`RecordLayer/UnifiedTorusMovingGate.lean` (`torus_moving_gate_reading`).
-/

@[expose] public section

noncomputable section

open CSD.CV CSD.LF4 Projectivization Matrix.UnitaryGroup MeasureTheory NormedSpace Set
open scoped Manifold ContDiff Matrix Matrix.Norms.L2Operator LinearAlgebra.Projectivization
open scoped Topology Kronecker

namespace CSD.RecordLayer

section Swing

variable {ι S : Type*} [Fintype ι] [DecidableEq ι] [Fintype S] [DecidableEq S] {L : ℕ}
  [NeZero L] {α : ι → Matrix S S ℂ} {β : Matrix S S ℂ}

omit [DecidableEq S] in
/-- The chain's inner product is linear in its second entry. -/
theorem chainInnerD_smul_right (c : ℂ) (u v : (ι → ZMod L) × S → ℂ) :
    chainInnerD u (c • v) = c * chainInnerD u v := by
  simp only [chainInnerD, Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
  exact Finset.sum_congr rfl fun p _ => by ring

variable (α β) in
/-- **The alignment of the flat device's two levels**: their coherence at the start, without
the phase of level `1`. -/
def flatAlignD (L : ℕ) [NeZero L] (J μ₀ μ₁ : ℝ) (e₀ : S → ℂ) (lo : ι → ℤ) (Nw : ι → ℕ) : ℝ :=
  (levelCoherenceD (L := L) α β J μ₀ μ₁ e₀ (boxWindowD lo Nw)
    (unitAmpD L J μ₀ (flatAmpD lo Nw)) (unitAmpD L J μ₁ (flatAmpD lo Nw)) 0).re

/-- The weight of a momentum in the flat device's coherence is a positive real number. -/
theorem levelWeightD_flat_eq (h : IsCliffordFamily α β) {e₀ : S → ℂ} (he : β *ᵥ e₀ = e₀)
    (hn : star e₀ ⬝ᵥ e₀ = 1) {J μ₀ μ₁ : ℝ} (h0 : 0 < μ₀) (h1 : 0 < μ₁) (lo : ι → ℤ)
    {Nw : ι → ℕ} (hN : ∀ j, 0 < Nw j) (m : ι → ℤ) :
    ∃ r : ℝ, 0 < r ∧ levelWeightD (L := L) α β J μ₀ μ₁ e₀ (unitAmpD L J μ₀ (flatAmpD lo Nw))
      (unitAmpD L J μ₁ (flatAmpD lo Nw)) m = (r : ℂ) := by
  have hov := levelSpinOverlapD_pos (L := L) h he hn J h0 h1 m
  rw [levelSpinOverlapD_eq h he hn, Complex.ofReal_re] at hov
  have hL : (0 : ℝ) < (L : ℝ) ^ Fintype.card ι := pow_pos (Nat.cast_pos.2 (NeZero.pos L)) _
  have hf : 0 < flatAmpD lo Nw m := inv_pos.2 (Real.sqrt_pos.2 (card_boxWindowD_pos lo hN))
  have hm0 := modeNormSqD_pos (L := L) (J := J) h0 m
  have hm1 := modeNormSqD_pos (L := L) (J := J) h1 m
  refine ⟨(L : ℝ) ^ Fintype.card ι
      * (flatAmpD lo Nw m * (Real.sqrt ((L : ℝ) ^ Fintype.card ι))⁻¹
        * (Real.sqrt (modeNormSqD L J μ₀ m))⁻¹)
      * (flatAmpD lo Nw m * (Real.sqrt ((L : ℝ) ^ Fintype.card ι))⁻¹
        * (Real.sqrt (modeNormSqD L J μ₁ m))⁻¹)
      * ((dispE μ₀ (sNorm (modeSD J (castZ L m))) + μ₀)
          * (dispE μ₀ (sNorm (modeSD J (castZ L m)))
            + dispE μ₁ (sNorm (modeSD J (castZ L m))) + μ₁ - μ₀)), by positivity, ?_⟩
  rw [levelWeightD, levelSpinOverlapD_eq h he hn, unitAmpD, unitAmpD, Complex.star_def,
    Complex.conj_ofReal]
  push_cast
  ring

/-- ★ **The flat device's coherence at the start is a positive real number**, and it is the
total weight of the momenta. -/
theorem flatCoherenceD_zero_eq (h : IsCliffordFamily α β) {e₀ : S → ℂ} (he : β *ᵥ e₀ = e₀)
    (hn : star e₀ ⬝ᵥ e₀ = 1) {J μ₀ μ₁ : ℝ} (h0 : 0 < μ₀) (h1 : 0 < μ₁) (lo : ι → ℤ)
    {Nw : ι → ℕ} (hN : ∀ j, 0 < Nw j) (hNL : ∀ j, Nw j < L) :
    levelCoherenceD (L := L) α β J μ₀ μ₁ e₀ (boxWindowD lo Nw)
        (unitAmpD L J μ₀ (flatAmpD lo Nw)) (unitAmpD L J μ₁ (flatAmpD lo Nw)) 0
      = ((flatAlignD α β L J μ₀ μ₁ e₀ lo Nw : ℝ) : ℂ)
    ∧ 0 < flatAlignD α β L J μ₀ μ₁ e₀ lo Nw
    ∧ ∑ m ∈ boxWindowD lo Nw, ‖levelWeightD (L := L) α β J μ₀ μ₁ e₀
        (unitAmpD L J μ₀ (flatAmpD lo Nw)) (unitAmpD L J μ₁ (flatAmpD lo Nw)) m‖
      = flatAlignD α β L J μ₀ μ₁ e₀ lo Nw := by
  classical
  obtain ⟨-, hD⟩ := noWrapD_distinctD_of_box (L := L) (W := boxWindowD lo Nw) (lo := lo)
    (fun m hm j => by
      have a := (Fintype.mem_piFinset.1 hm) j
      have b := hNL j
      simp only [Finset.mem_Ico] at a
      omega)
  choose r hr0 hr using fun m => levelWeightD_flat_eq (L := L) h he hn (J := J) h0 h1 lo hN m
  have hne : (boxWindowD lo Nw).Nonempty :=
    Finset.card_pos.1 (by exact_mod_cast card_boxWindowD_pos lo hN)
  have hsum : levelCoherenceD (L := L) α β J μ₀ μ₁ e₀ (boxWindowD lo Nw)
      (unitAmpD L J μ₀ (flatAmpD lo Nw)) (unitAmpD L J μ₁ (flatAmpD lo Nw)) 0
      = ((∑ m ∈ boxWindowD lo Nw, r m : ℝ) : ℂ) := by
    rw [levelCoherenceD_eq α β J μ₀ μ₁ e₀ hD]
    simp only [Complex.ofReal_zero, mul_zero, Complex.exp_zero, mul_one, hr]
    push_cast
    rfl
  have hA : flatAlignD α β L J μ₀ μ₁ e₀ lo Nw = ∑ m ∈ boxWindowD lo Nw, r m := by
    rw [flatAlignD, hsum, Complex.ofReal_re]
  refine ⟨by rw [hA]; exact hsum, by rw [hA]; exact Finset.sum_pos (fun m _ => hr0 m) hne, ?_⟩
  rw [hA]
  refine Finset.sum_congr rfl fun m _ => ?_
  rw [hr, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (hr0 m)]

/-- ★★ **The reading along the free orbit of the flat device's ray** is the real part of `i`
times the coherence of its two levels. -/
theorem arenaObs_levelSwap_flatDevice (h : IsCliffordFamily α β) {e₀ : S → ℂ}
    (he : β *ᵥ e₀ = e₀) (hn : star e₀ ⬝ᵥ e₀ = 1) {J μ₀ μ₁ : ℝ} (h0 : 0 < μ₀) (h1 : 0 < μ₁)
    (lo : ι → ℤ) {Nw : ι → ℕ} (hN : ∀ j, 0 < Nw j) (hNL : ∀ j, Nw j < L) (s : ℝ) :
    arenaObs (levelSwap ((ι → ZMod L) × S))
        (arenaKick (idxFreeU (deviceHamD_isHermitian (L := L) h J μ₀ μ₁) s)
          (Projectivization.mk ℂ _
            (flatDevicePacketD_ne_zero (L := L) (J := J) h he hn h0 h1 lo hN hNL 0)))
      = (Complex.I * levelCoherenceD (L := L) α β J μ₀ μ₁ e₀ (boxWindowD lo Nw)
          (unitAmpD L J μ₀ (flatAmpD lo Nw)) (unitAmpD L J μ₁ (flatAmpD lo Nw)) s).re := by
  have e : ((idxFreeU (deviceHamD_isHermitian (L := L) h J μ₀ μ₁) s).val *ᵥ fun j =>
        (WithLp.toLp 2 (devicePacketD (L := L) α β J μ₀ μ₁ e₀ (boxWindowD lo Nw)
          (flatDeviceAmpD L J μ₀ μ₁ lo Nw) 0) :
          EuclideanSpace ℂ (((ι → ZMod L) × S) × Fin 2)) j)
      = devicePacketD (L := L) α β J μ₀ μ₁ e₀ (boxWindowD lo Nw)
          (flatDeviceAmpD L J μ₀ μ₁ lo Nw) s := by
    rw [idxFreeU_val]
    exact exp_mulVec_devicePacketD h J μ₀ μ₁ e₀ _ _ s
  have hcoh : deviceCoherenceD (devicePacketD (L := L) α β J μ₀ μ₁ e₀ (boxWindowD lo Nw)
        (flatDeviceAmpD L J μ₀ μ₁ lo Nw) s)
      = Complex.I * levelCoherenceD (L := L) α β J μ₀ μ₁ e₀ (boxWindowD lo Nw)
          (unitAmpD L J μ₀ (flatAmpD lo Nw)) (unitAmpD L J μ₁ (flatAmpD lo Nw)) s := by
    rw [deviceCoherenceD_devicePacketD, flatDeviceAmpD_zero, flatDeviceAmpD_one,
      levelCoherenceD, levelCoherenceD, packetD_const_mul, chainInnerD_smul_right]
  rw [arenaObs_levelSwap_kick_mk, e,
    norm_sq_flatDevicePacketD (L := L) (J := J) h he hn h0 h1 lo hN hNL 0]
  change 2 * (deviceCoherenceD (devicePacketD (L := L) α β J μ₀ μ₁ e₀ (boxWindowD lo Nw)
    (flatDeviceAmpD L J μ₀ μ₁ lo Nw) s)).re / 2 = _
  rw [hcoh]
  ring

/-- ★★ **The reading is `A₀ sin(R s)` within the window's spread of splittings**, `R` the
splitting of the two levels at the centre `k₀`. -/
theorem abs_arenaObs_levelSwap_flatDevice_sub_le (h : IsCliffordFamily α β) {e₀ : S → ℂ}
    (he : β *ᵥ e₀ = e₀) (hn : star e₀ ⬝ᵥ e₀ = 1) {J μ₀ μ₁ : ℝ} (h0 : 0 < μ₀) (h01 : μ₀ ≤ μ₁)
    (lo : ι → ℤ) {Nw : ι → ℕ} (hN : ∀ j, 0 < Nw j) (hNL : ∀ j, Nw j < L) (k₀ : ι → ℝ)
    {w : ℝ} (hW : ∀ m ∈ boxWindowD lo Nw, ∑ i, |angleZD L m i - k₀ i| ≤ w) (s : ℝ) :
    |(Complex.I * levelCoherenceD (L := L) α β J μ₀ μ₁ e₀ (boxWindowD lo Nw)
          (unitAmpD L J μ₀ (flatAmpD lo Nw)) (unitAmpD L J μ₁ (flatAmpD lo Nw)) s).re
        - flatAlignD α β L J μ₀ μ₁ e₀ lo Nw
          * Real.sin ((latticeED J μ₁ k₀ - latticeED J μ₀ k₀) * s)|
      ≤ |s| * (flatAlignD α β L J μ₀ μ₁ e₀ lo Nw * (4 * J ^ 2 * (μ₁ - μ₀) / μ₀ ^ 2 * w)) := by
  classical
  obtain ⟨-, hD⟩ := noWrapD_distinctD_of_box (L := L) (W := boxWindowD lo Nw) (lo := lo)
    (fun m hm j => by
      have a := (Fintype.mem_piFinset.1 hm) j
      have b := hNL j
      simp only [Finset.mem_Ico] at a
      omega)
  obtain ⟨hC, -, hsum⟩ := flatCoherenceD_zero_eq (L := L) h he hn (J := J) h0
    (lt_of_lt_of_le h0 h01) lo hN hNL
  have hrate := levelCoherenceD_rate_width (L := L) α β h0 h01 J e₀ hD
    (unitAmpD L J μ₀ (flatAmpD lo Nw)) (unitAmpD L J μ₁ (flatAmpD lo Nw)) k₀ hW s
  rw [hsum, hC] at hrate
  have hq := re_exp_mul_eq_clockQuad (latticeED J μ₁ k₀ - latticeED J μ₀ k₀)
    (Complex.I * ((flatAlignD α β L J μ₀ μ₁ e₀ lo Nw : ℝ) : ℂ)) s
  have hre : (Complex.I * ((flatAlignD α β L J μ₀ μ₁ e₀ lo Nw : ℝ) : ℂ)).re = 0 := by simp
  have him : (Complex.I * ((flatAlignD α β L J μ₀ μ₁ e₀ lo Nw : ℝ) : ℂ)).im
      = flatAlignD α β L J μ₀ μ₁ e₀ lo Nw := by simp
  rw [clockQuad, hre, him, zero_mul, zero_add, neg_sub] at hq
  rw [← hq, ← Complex.sub_re]
  refine (Complex.abs_re_le_norm _).trans ?_
  have e : Complex.I * levelCoherenceD (L := L) α β J μ₀ μ₁ e₀ (boxWindowD lo Nw)
        (unitAmpD L J μ₀ (flatAmpD lo Nw)) (unitAmpD L J μ₁ (flatAmpD lo Nw)) s
      - Complex.exp (Complex.I * (((latticeED J μ₀ k₀ - latticeED J μ₁ k₀ : ℝ) : ℂ) * s))
        * (Complex.I * ((flatAlignD α β L J μ₀ μ₁ e₀ lo Nw : ℝ) : ℂ))
      = Complex.I * (levelCoherenceD (L := L) α β J μ₀ μ₁ e₀ (boxWindowD lo Nw)
          (unitAmpD L J μ₀ (flatAmpD lo Nw)) (unitAmpD L J μ₁ (flatAmpD lo Nw)) s
        - Complex.exp (Complex.I * (((latticeED J μ₀ k₀ - latticeED J μ₁ k₀ : ℝ) : ℂ) * s))
          * ((flatAlignD α β L J μ₀ μ₁ e₀ lo Nw : ℝ) : ℂ)) := by ring
  rw [e, norm_mul, Complex.norm_I, one_mul]
  exact hrate

/-- ★★★ **The flat device swings.** The pointer's accumulated reading of the level swap along
the free orbit of the flat device's ray, times `−2z`, is `(−2z A₀/R)(1 − cos R t)` within
`|z| A₀ · 4J² (μ₁ − μ₀)/μ₀² · w · t²`, for `0 ≤ t`; `R` is the splitting of the two levels at
the centre of the window and `A₀` their alignment. -/
theorem flatDevice_swing (h : IsCliffordFamily α β) {e₀ : S → ℂ} (he : β *ᵥ e₀ = e₀)
    (hn : star e₀ ⬝ᵥ e₀ = 1) {J μ₀ μ₁ : ℝ} (h0 : 0 < μ₀) (h01 : μ₀ ≤ μ₁) (lo : ι → ℤ)
    {Nw : ι → ℕ} (hN : ∀ j, 0 < Nw j) (hNL : ∀ j, Nw j < L) (k₀ : ι → ℝ) {w : ℝ}
    (hW : ∀ m ∈ boxWindowD lo Nw, ∑ i, |angleZD L m i - k₀ i| ≤ w)
    (hR : latticeED J μ₁ k₀ - latticeED J μ₀ k₀ ≠ 0) (z : ℝ) {t : ℝ} (ht : 0 ≤ t) :
    |-2 * z * (∫ s in (0 : ℝ)..t, arenaObs (levelSwap ((ι → ZMod L) × S))
          (arenaKick (idxFreeU (deviceHamD_isHermitian (L := L) h J μ₀ μ₁) s)
            (Projectivization.mk ℂ _ (flatDevicePacketD_ne_zero (L := L) (J := J) h he hn h0
              (lt_of_lt_of_le h0 h01) lo hN hNL 0))))
        - -2 * z * flatAlignD α β L J μ₀ μ₁ e₀ lo Nw / (latticeED J μ₁ k₀ - latticeED J μ₀ k₀)
          * (1 - Real.cos ((latticeED J μ₁ k₀ - latticeED J μ₀ k₀) * t))|
      ≤ |z| * (flatAlignD α β L J μ₀ μ₁ e₀ lo Nw * (4 * J ^ 2 * (μ₁ - μ₀) / μ₀ ^ 2 * w))
        * t ^ 2 := by
  classical
  obtain ⟨-, hD⟩ := noWrapD_distinctD_of_box (L := L) (W := boxWindowD lo Nw) (lo := lo)
    (fun m hm j => by
      have a := (Fintype.mem_piFinset.1 hm) j
      have b := hNL j
      simp only [Finset.mem_Ico] at a
      omega)
  set R := latticeED J μ₁ k₀ - latticeED J μ₀ k₀ with hRdef
  set A₀ := flatAlignD α β L J μ₀ μ₁ e₀ lo Nw with hA₀
  set E := A₀ * (4 * J ^ 2 * (μ₁ - μ₀) / μ₀ ^ 2 * w) with hE
  simp only [arenaObs_levelSwap_flatDevice (L := L) h he hn h0 (lt_of_lt_of_le h0 h01) lo hN
    hNL]
  have hF : Continuous fun s : ℝ => (Complex.I * levelCoherenceD (L := L) α β J μ₀ μ₁ e₀
      (boxWindowD lo Nw) (unitAmpD L J μ₀ (flatAmpD lo Nw))
      (unitAmpD L J μ₁ (flatAmpD lo Nw)) s).re := by
    simp_rw [levelCoherenceD_eq α β J μ₀ μ₁ e₀ hD]
    fun_prop
  have hQ : Continuous fun s : ℝ => A₀ * Real.sin (R * s) := by fun_prop
  have hI : ∫ s in (0 : ℝ)..t, A₀ * Real.sin (R * s) = A₀ / R * (1 - Real.cos (R * t)) := by
    rw [intervalIntegral.integral_const_mul,
      intervalIntegral.integral_comp_mul_left (fun x => Real.sin x) hR, integral_sin, mul_zero,
      Real.cos_zero, smul_eq_mul]
    field_simp
  have hbound : |(∫ s in (0 : ℝ)..t, (Complex.I * levelCoherenceD (L := L) α β J μ₀ μ₁ e₀
        (boxWindowD lo Nw) (unitAmpD L J μ₀ (flatAmpD lo Nw))
        (unitAmpD L J μ₁ (flatAmpD lo Nw)) s).re)
      - A₀ / R * (1 - Real.cos (R * t))| ≤ E * t ^ 2 / 2 := by
    rw [← hI, ← intervalIntegral.integral_sub (hF.intervalIntegrable 0 t)
      (hQ.intervalIntegrable 0 t)]
    have hc : Continuous fun s : ℝ => s * E := by fun_prop
    refine (intervalIntegral.abs_integral_le_integral_abs ht).trans ?_
    refine (intervalIntegral.integral_mono_on ht ((hF.sub hQ).abs.intervalIntegrable 0 t)
      (hc.intervalIntegrable 0 t) fun s hs => ?_).trans_eq ?_
    · have hs' := abs_arenaObs_levelSwap_flatDevice_sub_le (L := L) (J := J) h he hn h0 h01 lo hN
        hNL k₀ hW s
      rw [abs_of_nonneg hs.1] at hs'
      exact hs'
    · rw [intervalIntegral.integral_mul_const, integral_id]
      ring
  have hE0 : 0 ≤ E * t ^ 2 / 2 := (abs_nonneg _).trans hbound
  have e : -2 * z * (∫ s in (0 : ℝ)..t, (Complex.I * levelCoherenceD (L := L) α β J μ₀ μ₁ e₀
        (boxWindowD lo Nw) (unitAmpD L J μ₀ (flatAmpD lo Nw))
        (unitAmpD L J μ₁ (flatAmpD lo Nw)) s).re)
      - -2 * z * A₀ / R * (1 - Real.cos (R * t))
      = -2 * z * ((∫ s in (0 : ℝ)..t, (Complex.I * levelCoherenceD (L := L) α β J μ₀ μ₁ e₀
          (boxWindowD lo Nw) (unitAmpD L J μ₀ (flatAmpD lo Nw))
          (unitAmpD L J μ₁ (flatAmpD lo Nw)) s).re)
        - A₀ / R * (1 - Real.cos (R * t))) := by ring
  rw [e, abs_mul, abs_mul, abs_neg, abs_two]
  have h2 := mul_le_mul_of_nonneg_left hbound (by positivity : (0 : ℝ) ≤ 2 * |z|)
  calc 2 * |z| * |(∫ s in (0 : ℝ)..t, (Complex.I * levelCoherenceD (L := L) α β J μ₀ μ₁ e₀
          (boxWindowD lo Nw) (unitAmpD L J μ₀ (flatAmpD lo Nw))
          (unitAmpD L J μ₁ (flatAmpD lo Nw)) s).re) - A₀ / R * (1 - Real.cos (R * t))|
      ≤ 2 * |z| * (E * t ^ 2 / 2) := h2
    _ = |z| * E * t ^ 2 := by ring

/-- The weight of a momentum in the flat device's coherence is the square of its amplitude
times the cosine between the two levels' spinors, which is between `1 − ((μ₁ − μ₀)/μ₀)²` and
`1`. -/
theorem levelWeightD_flat_mem (h : IsCliffordFamily α β) {e₀ : S → ℂ} (he : β *ᵥ e₀ = e₀)
    (hn : star e₀ ⬝ᵥ e₀ = 1) {J μ₀ μ₁ : ℝ} (h0 : 0 < μ₀) (h01 : μ₀ ≤ μ₁) (lo : ι → ℤ)
    (Nw : ι → ℕ) (m : ι → ℤ) :
    ∃ r : ℝ, levelWeightD (L := L) α β J μ₀ μ₁ e₀ (unitAmpD L J μ₀ (flatAmpD lo Nw))
        (unitAmpD L J μ₁ (flatAmpD lo Nw)) m = (r : ℂ)
      ∧ (1 - ((μ₁ - μ₀) / μ₀) ^ 2) * flatAmpD lo Nw m ^ 2 ≤ r ∧ r ≤ flatAmpD lo Nw m ^ 2 := by
  have h1 : 0 < μ₁ := lt_of_lt_of_le h0 h01
  have hL : (0 : ℝ) < (L : ℝ) ^ Fintype.card ι := pow_pos (Nat.cast_pos.2 (NeZero.pos L)) _
  have hE0 : latticeED J μ₀ (angleZD L m) = dispE μ₀ (sNorm (sinS J (angleZD L m))) := rfl
  have hE1 : latticeED J μ₁ (angleZD L m) = dispE μ₁ (sNorm (sinS J (angleZD L m))) := rfl
  have hd0 := dispE_sq μ₀ (sNorm (sinS J (angleZD L m)))
  have hd1 := dispE_sq μ₁ (sNorm (sinS J (angleZD L m)))
  have hN0 : modeNormSqD L J μ₀ m = (μ₀ + dispE μ₀ (sNorm (sinS J (angleZD L m)))) ^ 2
      + sNorm (sinS J (angleZD L m)) ^ 2 := by
    rw [modeNormSqD, hE0]
    linear_combination hd0
  have hN1 : modeNormSqD L J μ₁ m = (μ₁ + dispE μ₁ (sNorm (sinS J (angleZD L m)))) ^ 2
      + sNorm (sinS J (angleZD L m)) ^ 2 := by
    rw [modeNormSqD, hE1]
    linear_combination hd1
  obtain ⟨hlo, hhi⟩ := level_align h0 h01 (sNorm (sinS J (angleZD L m)))
  rw [← hN0, ← hN1] at hlo hhi
  have hS0 : 0 < Real.sqrt (modeNormSqD L J μ₀ m) := Real.sqrt_pos.2 (modeNormSqD_pos h0 m)
  have hS1 : 0 < Real.sqrt (modeNormSqD L J μ₁ m) := Real.sqrt_pos.2 (modeNormSqD_pos h1 m)
  have hov : (dispE μ₀ (sNorm (sinS J (angleZD L m))) + μ₀)
        * (dispE μ₀ (sNorm (sinS J (angleZD L m))) + dispE μ₁ (sNorm (sinS J (angleZD L m)))
          + μ₁ - μ₀)
      = (μ₀ + dispE μ₀ (sNorm (sinS J (angleZD L m))))
          * (μ₁ + dispE μ₁ (sNorm (sinS J (angleZD L m))))
        + sNorm (sinS J (angleZD L m)) ^ 2 := by
    linear_combination hd0
  have ha : (L : ℝ) ^ Fintype.card ι * (Real.sqrt ((L : ℝ) ^ Fintype.card ι))⁻¹
      * (Real.sqrt ((L : ℝ) ^ Fintype.card ι))⁻¹ = 1 := by
    rw [mul_assoc, ← mul_inv, Real.mul_self_sqrt hL.le, mul_inv_cancel₀ hL.ne']
  have key : (L : ℝ) ^ Fintype.card ι
      * (flatAmpD lo Nw m * (Real.sqrt ((L : ℝ) ^ Fintype.card ι))⁻¹
        * (Real.sqrt (modeNormSqD L J μ₀ m))⁻¹)
      * (flatAmpD lo Nw m * (Real.sqrt ((L : ℝ) ^ Fintype.card ι))⁻¹
        * (Real.sqrt (modeNormSqD L J μ₁ m))⁻¹)
      * ((μ₀ + dispE μ₀ (sNorm (sinS J (angleZD L m))))
          * (μ₁ + dispE μ₁ (sNorm (sinS J (angleZD L m))))
        + sNorm (sinS J (angleZD L m)) ^ 2)
      = flatAmpD lo Nw m ^ 2
        * ((μ₀ + dispE μ₀ (sNorm (sinS J (angleZD L m))))
            * (μ₁ + dispE μ₁ (sNorm (sinS J (angleZD L m))))
          + sNorm (sinS J (angleZD L m)) ^ 2)
        / (Real.sqrt (modeNormSqD L J μ₀ m) * Real.sqrt (modeNormSqD L J μ₁ m)) := by
    calc _ = ((L : ℝ) ^ Fintype.card ι * (Real.sqrt ((L : ℝ) ^ Fintype.card ι))⁻¹
          * (Real.sqrt ((L : ℝ) ^ Fintype.card ι))⁻¹)
          * (flatAmpD lo Nw m ^ 2
            * ((μ₀ + dispE μ₀ (sNorm (sinS J (angleZD L m))))
                * (μ₁ + dispE μ₁ (sNorm (sinS J (angleZD L m))))
              + sNorm (sinS J (angleZD L m)) ^ 2)
            * ((Real.sqrt (modeNormSqD L J μ₀ m))⁻¹
              * (Real.sqrt (modeNormSqD L J μ₁ m))⁻¹)) := by ring
      _ = _ := by
          rw [ha, one_mul, ← mul_inv, div_eq_mul_inv]
  refine ⟨flatAmpD lo Nw m ^ 2
      * ((μ₀ + dispE μ₀ (sNorm (sinS J (angleZD L m))))
          * (μ₁ + dispE μ₁ (sNorm (sinS J (angleZD L m))))
        + sNorm (sinS J (angleZD L m)) ^ 2)
      / (Real.sqrt (modeNormSqD L J μ₀ m) * Real.sqrt (modeNormSqD L J μ₁ m)), ?_, ?_, ?_⟩
  · rw [← key, levelWeightD, levelSpinOverlapD_eq h he hn, dispE_modeSD_castZ,
      dispE_modeSD_castZ, hE0, hE1, hov, unitAmpD, unitAmpD, Complex.star_def,
      Complex.conj_ofReal]
    push_cast
    ring
  · rw [le_div_iff₀ (mul_pos hS0 hS1)]
    have h2 := mul_le_mul_of_nonneg_left hlo (sq_nonneg (flatAmpD lo Nw m))
    calc (1 - ((μ₁ - μ₀) / μ₀) ^ 2) * flatAmpD lo Nw m ^ 2
          * (Real.sqrt (modeNormSqD L J μ₀ m) * Real.sqrt (modeNormSqD L J μ₁ m))
        = flatAmpD lo Nw m ^ 2 * ((1 - ((μ₁ - μ₀) / μ₀) ^ 2)
          * (Real.sqrt (modeNormSqD L J μ₀ m) * Real.sqrt (modeNormSqD L J μ₁ m))) := by ring
      _ ≤ _ := h2
  · rw [div_le_iff₀ (mul_pos hS0 hS1)]
    exact mul_le_mul_of_nonneg_left hhi (sq_nonneg _)

/-- ★★ **The two levels of the flat device are nearly aligned**:
`1 − ((μ₁ − μ₀)/μ₀)² ≤ A₀ ≤ 1`. -/
theorem flatAlignD_mem (h : IsCliffordFamily α β) {e₀ : S → ℂ} (he : β *ᵥ e₀ = e₀)
    (hn : star e₀ ⬝ᵥ e₀ = 1) {J μ₀ μ₁ : ℝ} (h0 : 0 < μ₀) (h01 : μ₀ ≤ μ₁) (lo : ι → ℤ)
    {Nw : ι → ℕ} (hN : ∀ j, 0 < Nw j) (hNL : ∀ j, Nw j < L) :
    1 - ((μ₁ - μ₀) / μ₀) ^ 2 ≤ flatAlignD α β L J μ₀ μ₁ e₀ lo Nw
      ∧ flatAlignD α β L J μ₀ μ₁ e₀ lo Nw ≤ 1 := by
  classical
  obtain ⟨-, hD⟩ := noWrapD_distinctD_of_box (L := L) (W := boxWindowD lo Nw) (lo := lo)
    (fun m hm j => by
      have a := (Fintype.mem_piFinset.1 hm) j
      have b := hNL j
      simp only [Finset.mem_Ico] at a
      omega)
  choose r hr hrlo hrhi using fun m =>
    levelWeightD_flat_mem (L := L) h he hn (J := J) h0 h01 lo Nw m
  have hA : flatAlignD α β L J μ₀ μ₁ e₀ lo Nw = ∑ m ∈ boxWindowD lo Nw, r m := by
    rw [flatAlignD, levelCoherenceD_eq α β J μ₀ μ₁ e₀ hD]
    simp only [Complex.ofReal_zero, mul_zero, Complex.exp_zero, mul_one, hr]
    rw [← Complex.ofReal_sum, Complex.ofReal_re]
  have hs := sum_flatAmpD_sq lo hN
  rw [hA]
  constructor
  · calc 1 - ((μ₁ - μ₀) / μ₀) ^ 2
        = ∑ m ∈ boxWindowD lo Nw, (1 - ((μ₁ - μ₀) / μ₀) ^ 2) * flatAmpD lo Nw m ^ 2 := by
          rw [← Finset.mul_sum, hs, mul_one]
      _ ≤ _ := Finset.sum_le_sum fun m _ => hrlo m
  · calc ∑ m ∈ boxWindowD lo Nw, r m ≤ ∑ m ∈ boxWindowD lo Nw, flatAmpD lo Nw m ^ 2 :=
          Finset.sum_le_sum fun m _ => hrhi m
      _ = 1 := hs

end Swing

end CSD.RecordLayer

end
