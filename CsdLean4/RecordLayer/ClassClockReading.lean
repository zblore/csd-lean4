/-
Copyright (c) 2026 Zayn Blore. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zayn Blore
-/
module

public import CsdLean4.RecordLayer.FamilyDeviceCount
public import CsdLean4.RecordLayer.ClockReadingAnySpeed

/-!
# Every clock of the class that the detector reads and a messenger meets: its reading, from the flow

**Category:** 7-SigmaLayer (the record layer; the geometry half of records→spacetime).
BACKLOG #447, RS10, acceptance criterion and owed item (d). No new assumption.

`torus_family_device_count` (UD-426) has the clock's rate `r` and the messenger's relative
velocity as hypotheses. Both can be read off the clock itself: `r` is the splitting of its
levels over the rest splitting, whatever it is, and the relative velocity is fixed by where the
clock starts. With `levelClockRateD_dilation` and `abs_div_latticeED_sub_sqrt_le` the count
then reads the proper time of the clock's own displacement. So the count's bound of
`RecordLayer/ObserverUniversality.lean` is derived from the flow for a class of clocks defined
by two conditions that do not mention the count.

* ★★★ `torus_family_class_reading` — **any flat two-level device of the lattice field with
  lower rest energy at least `1/(1000 k)`, rest splitting `16/Q`, a window of the lattice about
  any momentum in any direction, whose level splitting is between `3/4` and `4/5` of the rest
  splitting, started where a messenger of the family meets it at `τ Q k`: its count times the
  rest tick is within `Q · movDevB (R/(16/Q)) τ D W + T ((16/Q)/E⁰ + √latticeTerm)` of the
  proper time of `(T, T · clockVel)`.**

## Exact scope

* **The band `3/4 ≤ R/(16/Q) ≤ 4/5`** is the detector's: the pointer's profile `16/(10 Q)` of
  UD-345 reads these rates. Clocks of the class outside the band (slower than `3/5` of the
  lattice's speed, or faster than about `0.66`) are not read by this theorem.
* **The meeting is a condition on the start**: `Q k · cv` within `151 τ/(10⁷ k)` sites, in units
  of `Q k`, of where the messenger's and the clock's group velocities bring them together, with
  the gate's geometry (`hsn`, `hci`, `hap`) as in UD-345. For a given clock such a start need
  not exist at a given `τ`.
* **The rest splitting is `16/Q` and the window is `10²⁰ k³` momenta per axis.**
* **One run, one clock, one messenger; the displacement is the ideal one of the lower level;
  the reading is of `t_a`; flow times (UA-7).**

References: `specs/future-work.md` (records to spacetime); `specs/BACKLOG.md` #447, #446;
`specs/unified-record-spacetime-plan.md` (UD-238, UD-345, UD-426, UD-433, UD-437);
`RecordLayer/FamilyDeviceCount.lean` (`torus_family_device_count`, `movDevB`);
`RecordLayer/ClockReadingAnySpeed.lean` (`clockVel`, `latticeTerm`,
`abs_div_latticeED_sub_sqrt_le`); `CV/DiracClockDilationD.lean` (`levelClockRateD_dilation`);
`RecordLayer/ObserverUniversality.lean` (`clock_rate_sub_lorentz_le`).
-/

@[expose] public section

noncomputable section

open CSD.CV CSD.LF4 Projectivization Matrix.UnitaryGroup MeasureTheory NormedSpace Set
open scoped Manifold ContDiff Matrix Matrix.Norms.L2Operator LinearAlgebra.Projectivization
open scoped Topology Kronecker RealInnerProductSpace

namespace CSD.RecordLayer

section Class

variable {L : ℕ} [NeZero L] {a b : ℕ}

set_option maxHeartbeats 1600000 in
/-- ★★★ **Every clock of the class in the detector's band, met by a messenger of the family,
reads the proper time of its own displacement, from the flow.** The lattice `L = 65536 Q k`,
`Q ≥ 10⁴⁰ k⁸`. Any flat device with a lower rest energy `μd ≥ 1/(1000 k)`, the rest splitting
`16/Q` and a window of the lattice about any momentum `kd`, in any direction. Two conditions,
neither about the count: the splitting `R` of its levels is between `3/4` and `4/5` of the rest
splitting (the band of the detector's pointer), and the start `Q k · cv` is where the messenger
`j` meets it at `τ Q k`, within `151 τ/(10⁷ k)` on each axis. Then at every reading time within
`T/(W k)` of `T = τ Q k` the pointer has a tick count `N` whose product with the rest tick is
within `Q · movDevB (R/(16/Q)) τ D W + T ((16/Q)/E⁰ + √latticeTerm)` of the proper time of
`(T, T · clockVel)`. -/
theorem torus_family_class_reading {Q k τ D W : ℕ} (hk : 1 ≤ k) (hQ : 10 ^ 40 * k ^ 8 ≤ Q)
    (hL : L = 65536 * Q * k) (j : Fin 4) (e₁ : (Fin 3 → ZMod L) × (Fin 2 × Fin 2) ≃ Fin (a + 1))
    (e₂ : ((Fin 3 → ZMod L) × (Fin 2 × Fin 2)) × Fin 2 ≃ Fin (b + 1))
    {μd : ℝ} (hμ : 0 < μd) (hμlo : 1 / (1000 * (k : ℝ)) ≤ μd) {kd : Fin 3 → ℝ}
    (lod : Fin 3 → ℤ) (hkd : ∀ l, kd l = 2 * Real.pi * ((lod l : ℤ) : ℝ) / L)
    (hband : 3 / 4 * (16 / (Q : ℝ)) ≤ latticeED 2 (μd + 16 / (Q : ℝ)) kd - latticeED 2 μd kd
      ∧ latticeED 2 (μd + 16 / (Q : ℝ)) kd - latticeED 2 μd kd ≤ 4 / 5 * (16 / (Q : ℝ)))
    (cv : Fin 3 → ℤ) (hτ0 : 0 < τ) (hτ : τ ≤ 6144)
    (hmeet : ∀ i, |(groupVelD 2 (famMu k) (famMom k j) i - groupVelD 2 μd kd i) * τ
      - (cv i : ℝ)| ≤ 151 * τ / (10 ^ 7 * k))
    (hsn : ∀ l, 60000 * (|(cv l : ℝ)| / W + 152 * τ / 10 ^ 7) ≤ 32768)
    (i₀ : Fin 3) (hci : |(cv i₀ : ℝ)| ≤ 30000) (hD1 : 1 ≤ D) (hDW : D ≤ W) (hW : 1000 ≤ W)
    (hap : 32768 < 12000 * (|(cv i₀ : ℝ)| / D - 151 * τ / 10 ^ 7)) {t : ℝ}
    (ht1 : (τ : ℝ) * Q * k - (τ : ℝ) * Q * k / (W * k) ≤ t)
    (ht2 : t ≤ (τ : ℝ) * Q * k + (τ : ℝ) * Q * k / (W * k)) :
    ∃ N : ℕ, IsTickCount {x : EchoSigma (a * (b + 1) + b) | x.2 ∈ readyArc 2}
        {x : EchoSigma (a * (b + 1) + b) | x.2 ∈ displayArc}
        (fun s => coincFlow e₁ e₂
          (latticeDiracHam (L := L) (fun i : Fin 3 => pauli 0 ⊗ₖ pauli i)
            (pauli 2 ⊗ₖ (1 : Matrix (Fin 2) (Fin 2) ℂ)) 2 (famMu k))
          (deviceHamD (L := L) (fun i : Fin 3 => pauli 0 ⊗ₖ pauli i)
            (pauli 2 ⊗ₖ (1 : Matrix (Fin 2) (Fin 2) ℂ)) 2 μd (μd + 16 / (Q : ℝ))) 0
          (gateOp (Prod.fst : (Fin 3 → ZMod L) × (Fin 2 × Fin 2) → Fin 3 → ZMod L)
            (shiftedDeviceSiteD (S := Fin 2 × Fin 2) (famMovSite L Q k cv))
            (fun k' k'' => ¬ torusNear L (fun _ => Real.pi / (20000 * k)) k' k'')
            (levelSwap ((Fin 3 → ZMod L) × (Fin 2 × Fin 2))))
          trainF_periodic (scaledTrainF_periodic (16 / (10 * (Q : ℝ)))) contDiff_trainF
          (contDiff_scaledTrainF (16 / (10 * (Q : ℝ)))) s
          ((idxArenaEquiv (prodIdx e₁ e₂)
            (prodRay (Projectivization.mk ℂ _ (famPacket_ne_zero hk hQ hL j))
              (Projectivization.mk ℂ _ (famDevice_ne_zero hk hQ hL hμ lod))), arrivalFibre),
            ((((1 / 12 : ℝ) : CircleFibre)), (0 : AddCircle (1 : ℝ))))) t N
      ∧ |(N : ℝ) * (2 * Real.pi / (16 / (Q : ℝ)))
          - properTime ((((τ : ℝ) * Q * k, ((τ : ℝ) * Q * k) • clockVel 2 μd kd)) :
            ℝ × EuclideanSpace ℝ (Fin 3))|
        ≤ Q * movDevB
            ((latticeED 2 (μd + 16 / (Q : ℝ)) kd - latticeED 2 μd kd) / (16 / (Q : ℝ))) τ D W
          + (τ : ℝ) * Q * k * ((16 / (Q : ℝ)) / latticeED 2 μd kd
            + Real.sqrt (latticeTerm 2 μd kd)) := by
  have hk1 : (1 : ℝ) ≤ k := by exact_mod_cast hk
  have hk0 : (0 : ℝ) < k := by linarith
  have hQr : (10 : ℝ) ^ 40 * (k : ℝ) ^ 8 ≤ Q := by exact_mod_cast hQ
  have hQ0 : (0 : ℝ) < Q := lt_of_lt_of_le (by positivity) hQr
  have hΔ0 : (0 : ℝ) < 16 / (Q : ℝ) := by positivity
  have hτr : (0 : ℝ) < τ := by exact_mod_cast hτ0
  have hT0 : (0 : ℝ) ≤ (τ : ℝ) * Q * k := by positivity
  obtain ⟨hlo, hhi⟩ := hband
  have hr : (latticeED 2 (μd + 16 / (Q : ℝ)) kd - latticeED 2 μd kd) / (16 / (Q : ℝ))
      * (16 / (Q : ℝ)) = (latticeED 2 (μd + 16 / (Q : ℝ)) kd - latticeED 2 μd kd) :=
    div_mul_cancel₀ _ hΔ0.ne'
  obtain ⟨N, hN, hb⟩ := torus_family_device_count
    (r := (latticeED 2 (μd + 16 / (Q : ℝ)) kd - latticeED 2 μd kd) / (16 / (Q : ℝ)))
    hk hQ hL j e₁ e₂ hμ
    hμlo lod hkd ((le_div_iff₀ hΔ0).2 hlo) ((div_le_iff₀ hΔ0).2 hhi)
    ⟨hr.le, by
      rw [add_mul, hr]
      have : (0 : ℝ) ≤ 1 / (10 ^ 6 * k) * (16 / (Q : ℝ)) := by positivity
      linarith⟩
    (fun i => (cv i : ℝ) / τ)
    (fun i => by
      have h := hmeet i
      have e : groupVelD 2 (famMu k) (famMom k j) i - groupVelD 2 μd kd i - (cv i : ℝ) / τ
          = ((groupVelD 2 (famMu k) (famMom k j) i - groupVelD 2 μd kd i) * τ - (cv i : ℝ))
            / τ := by
        field_simp
      rw [e, abs_div, abs_of_pos hτr, div_le_iff₀ hτr]
      refine h.trans (le_of_eq ?_)
      field_simp)
    cv hτ0 hτ (fun l => div_mul_cancel₀ _ hτr.ne') hsn i₀ hci hD1 hDW hW hap ht1 ht2
  refine ⟨N, hN, ?_⟩
  have h01 : μd < μd + 16 / (Q : ℝ) := by linarith
  have d1 := levelClockRateD_dilation hμ h01 2 kd
  rw [add_sub_cancel_left] at d1
  have d2 := abs_div_latticeED_sub_sqrt_le (J := 2) (by norm_num) hμ kd
  rw [properTime_worldline _ hT0]
  have a1 := abs_le.1 hb
  have a2 := abs_le.1 d1
  have a3 := abs_le.1 d2
  have b1 := mul_le_mul_of_nonneg_left a2.1 hT0
  have b2 := mul_le_mul_of_nonneg_left a2.2 hT0
  have b3 := mul_le_mul_of_nonneg_left a3.1 hT0
  have b4 := mul_le_mul_of_nonneg_left a3.2 hT0
  rw [abs_le]
  constructor <;> nlinarith

end Class

end CSD.RecordLayer

end
