/-
Copyright (c) 2026 Zayn Blore. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zayn Blore
-/
module

public import CsdLean4.RecordLayer.ClockReadingAnySpeed
public import CsdLean4.RecordLayer.UnifiedTorusBackFamily

/-!
# Three clocks and a triangle of events: the clock that stays counts more

**Category:** 7-SigmaLayer (the record layer; the geometry half of records→spacetime).
BACKLOG #446 (towards #298; the cone route, three events compared with counts of the library).

`twin_readings_gap` (`RecordLayer/ClockReadingAnySpeed.lean`) takes three readings as hypotheses.
Here they are tick counts of flows of the library, along the family `k ≥ 1` of UD-344
(`L = 65536 Q k`, `Q ≥ 10⁴⁰ k⁸`). With `T = 2560 Q k` and `n` a unit vector, the events are
`p`, `q = p + (T, T • (3/5) n)` and `s = q + (T, −T • (3/5) n)`, so `s = p + (2T, 0)`.

* **Out** (`p` to `q`): the moving clock of `torus_family_moving_count`, read at `T`.
* **Back** (`q` to `s`): the returning clock of `torus_family_back_count`, read at `T` and at
  `2T` in two runs; the reading is the difference of the two counts.
* **Stay** (`p` to `s`): the resting clock of `torus_family_count`, read at `2T`.

## What is proved

* `IsMovCount`, `IsBackCount`, `IsStayCount` — the three kinds of count, as predicates;
* `famMovB_out`, `famMovB_far` — the two bounds are at most `5`;
* ★★ `torus_out_reading`, `torus_back_reading_near`, `torus_back_reading_far`,
  `torus_stay_reading` — each count times its rest tick is within `5 Q` of `(4/5) T`,
  `(4/5) T`, `(4/5) 2T` and `2T`;
* `properTime_out_back`;
* ★★★ `torus_family_triangle` — **the three readings are within `5 Q`, `10 Q` and `5 Q` of the
  proper times of the three sides, and the reading of the clock that stays exceeds the sum of the
  other two by at least `1024 Q k − 20 Q`**, which is positive and grows with `k`.

## Exact scope

* **Four runs, not one arena.** Each count is of its own flow, with its own messenger; the
  returning clock is read in two runs and the difference of the counts is taken. Nothing in a
  flow says that the out clock and the returning clock meet at `q`.
* **The events are supplied.** `p`, `q`, `s` are any three events with the stated displacements,
  which are the nominal ones from the lattice's speeds; the starts of the four runs are chosen so
  that each messenger meets its clock at the stated flow time. No event is read from records.
* **One speed, along one axis and its reverse.** The returning clock is the moving clock with
  its window of momenta reflected.
* **The readings are of `t_a`**; flow times (UA-7); UA-12 and UA-18 as in UD-329. No new
  assumption.

References: `specs/BACKLOG.md` #446, #444, #298; `specs/unified-record-spacetime-plan.md`
(UD-329, UD-343, UD-344); `RecordLayer/UnifiedTorusMovingFamily.lean`
(`torus_family_moving_count`); `RecordLayer/UnifiedTorusBackFamily.lean`
(`torus_family_back_count`); `RecordLayer/UnifiedTorusRestFamily.lean` (`torus_family_count`);
`RecordLayer/ClockReadingAnySpeed.lean` (`twin_readings_gap`);
`RecordLayer/ClockReadingSeparation.lean` (`slowed_reading_interval`); `specs/future-work.md`.
-/

@[expose] public section

noncomputable section

open CSD.CV CSD.LF4 Projectivization Matrix.UnitaryGroup MeasureTheory NormedSpace Set
open scoped Manifold ContDiff Matrix Matrix.Norms.L2Operator LinearAlgebra.Projectivization
open scoped Topology Kronecker RealInnerProductSpace

namespace CSD.RecordLayer

theorem famMovB_out : famMovB 2560 3500 64000 ≤ 5 := by
  have hπ := Real.pi_lt_d2
  unfold famMovB
  norm_num
  linarith

theorem famMovB_far : famMovB 5120 7000 64000 ≤ 5 := by
  have hπ := Real.pi_lt_d2
  unfold famMovB
  norm_num
  linarith

section Counts

variable {L : ℕ} [NeZero L] {a b : ℕ}

/-- `N` is a tick count at the flow time `t` of the run of `torus_family_moving_count`: the
messenger `j` and the moving clock started at `Q k · cv`. -/
def IsMovCount {Q k : ℕ} (hk : 1 ≤ k) (hQ : 10 ^ 40 * k ^ 8 ≤ Q) (hL : L = 65536 * Q * k)
    (j : Fin 4) (e₁ : (Fin 3 → ZMod L) × (Fin 2 × Fin 2) ≃ Fin (a + 1))
    (e₂ : ((Fin 3 → ZMod L) × (Fin 2 × Fin 2)) × Fin 2 ≃ Fin (b + 1)) (cv : Fin 3 → ℤ)
    (t : ℝ) (N : ℕ) : Prop :=
  IsTickCount {x : EchoSigma (a * (b + 1) + b) | x.2 ∈ readyArc 2}
    {x : EchoSigma (a * (b + 1) + b) | x.2 ∈ displayArc}
    (fun s => coincFlow e₁ e₂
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
        (prodRay (Projectivization.mk ℂ _ (famPacket_ne_zero hk hQ hL j))
          (Projectivization.mk ℂ _ (famMovDevice_ne_zero hk hQ hL))), arrivalFibre),
        ((((1 / 12 : ℝ) : CircleFibre)), (0 : AddCircle (1 : ℝ))))) t N

/-- `N` is a tick count at the flow time `t` of the run of `torus_family_back_count`: the
messenger `j` and the returning clock started at `Q k · cv`. -/
def IsBackCount {Q k : ℕ} (hk : 1 ≤ k) (hQ : 10 ^ 40 * k ^ 8 ≤ Q) (hL : L = 65536 * Q * k)
    (j : Fin 4) (e₁ : (Fin 3 → ZMod L) × (Fin 2 × Fin 2) ≃ Fin (a + 1))
    (e₂ : ((Fin 3 → ZMod L) × (Fin 2 × Fin 2)) × Fin 2 ≃ Fin (b + 1)) (cv : Fin 3 → ℤ)
    (t : ℝ) (N : ℕ) : Prop :=
  IsTickCount {x : EchoSigma (a * (b + 1) + b) | x.2 ∈ readyArc 2}
    {x : EchoSigma (a * (b + 1) + b) | x.2 ∈ displayArc}
    (fun s => coincFlow e₁ e₂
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
        (prodRay (Projectivization.mk ℂ _ (famPacket_ne_zero hk hQ hL j))
          (Projectivization.mk ℂ _ (backDevice_ne_zero hk hQ hL))), arrivalFibre),
        ((((1 / 12 : ℝ) : CircleFibre)), (0 : AddCircle (1 : ℝ))))) t N

/-- `N` is a tick count at the flow time `t` of the run of `torus_family_count`: the family's
first messenger and the resting clock at the site `20480 Q k` of the first axis. -/
def IsStayCount {Q k : ℕ} (hk : 1 ≤ k) (hQ : 10 ^ 40 * k ^ 8 ≤ Q) (hL : L = 65536 * Q * k)
    (e₁ : (Fin 3 → ZMod L) × (Fin 2 × Fin 2) ≃ Fin (a + 1)) (t : ℝ) (N : ℕ) : Prop :=
  IsTickCount {x : EchoSigma (a * (1 + 1) + 1) | x.2 ∈ readyArc 2}
    {x : EchoSigma (a * (1 + 1) + 1) | x.2 ∈ displayArc}
    (fun s => coincFlow e₁ (Equiv.refl (Fin 2))
      (latticeDiracHam (L := L) (fun i : Fin 3 => pauli 0 ⊗ₖ pauli i)
        (pauli 2 ⊗ₖ (1 : Matrix (Fin 2) (Fin 2) ℂ)) 2 (famMu k))
      (tickClockH (50 / (Q : ℝ))) 0
      (gateOp (Prod.fst : (Fin 3 → ZMod L) × (Fin 2 × Fin 2) → Fin 3 → ZMod L)
        (fun _ : Fin 2 => famSite L Q k ![20480, 0, 0])
        (fun k' k'' => ¬ torusNear L (fun _ => Real.pi / (20000 * k)) k' k'') tickClockY)
      trainF_periodic (scaledTrainF_periodic (50 / (8 * (Q : ℝ)))) contDiff_trainF
      (contDiff_scaledTrainF (50 / (8 * (Q : ℝ)))) s
      ((idxArenaEquiv (prodIdx e₁ (Equiv.refl (Fin 2)))
        (prodRay (Projectivization.mk ℂ _ (famPacket_ne_zero hk hQ hL 0))
          (Projectivization.mk ℂ tickClockVec tickClockVec_ne_zero)), arrivalFibre),
        ((((1 / 12 : ℝ) : CircleFibre)), (0 : AddCircle (1 : ℝ)))))
    t N

/-- ★★ **The out clock**: read within `2560 Q k/(64000 k)` of `2560 Q k`, its count times the
rest tick is within `5 Q` of `(4/5) · 2560 Q k`. -/
theorem torus_out_reading {Q k : ℕ} (hk : 1 ≤ k) (hQ : 10 ^ 40 * k ^ 8 ≤ Q)
    (hL : L = 65536 * Q * k) (e₁ : (Fin 3 → ZMod L) × (Fin 2 × Fin 2) ≃ Fin (a + 1))
    (e₂ : ((Fin 3 → ZMod L) × (Fin 2 × Fin 2)) × Fin 2 ≃ Fin (b + 1)) {t : ℝ}
    (ht1 : 2560 * (Q : ℝ) * k - 2560 * Q * k / (64000 * k) ≤ t)
    (ht2 : t ≤ 2560 * (Q : ℝ) * k + 2560 * Q * k / (64000 * k)) :
    ∃ N : ℕ, IsMovCount hk hQ hL 1 e₁ e₂ ![-6144, 10240, 0] t N
      ∧ |(N : ℝ) * (2 * Real.pi / (16 / (Q : ℝ))) - 4 / 5 * (2560 * (Q : ℝ) * k)|
          ≤ (5 : ℝ) * Q := by
  have hQ0 : (0 : ℝ) ≤ Q := Nat.cast_nonneg _
  have hcv : ∀ l, famRelV 1 l * ((2560 : ℕ) : ℝ)
      = (((![-6144, 10240, 0] : Fin 3 → ℤ) l : ℤ) : ℝ) := by
    intro l
    fin_cases l <;> norm_num [famRelV, isoDir]
  obtain ⟨N, hN, hb⟩ := torus_family_moving_count (τ := 2560) (D := 3500) (W := 64000)
    hk hQ hL 1 e₁ e₂ (![-6144, 10240, 0] : Fin 3 → ℤ) (by norm_num) (by norm_num) hcv
    (fun l => by fin_cases l <;> norm_num)
    1 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by have := ht1; push_cast at this ⊢; exact this)
    (by have := ht2; push_cast at this ⊢; exact this)
  refine ⟨N, hN, ?_⟩
  have hB := mul_le_mul_of_nonneg_left famMovB_out hQ0
  push_cast at hb
  linarith

/-- ★★ **The returning clock at the nearer event**: read within `2560 Q k/(64000 k)` of
`2560 Q k`, its count times the rest tick is within `5 Q` of `(4/5) · 2560 Q k`. -/
theorem torus_back_reading_near {Q k : ℕ} (hk : 1 ≤ k) (hQ : 10 ^ 40 * k ^ 8 ≤ Q)
    (hL : L = 65536 * Q * k) (e₁ : (Fin 3 → ZMod L) × (Fin 2 × Fin 2) ≃ Fin (a + 1))
    (e₂ : ((Fin 3 → ZMod L) × (Fin 2 × Fin 2)) × Fin 2 ≃ Fin (b + 1)) {t : ℝ}
    (ht1 : 2560 * (Q : ℝ) * k - 2560 * Q * k / (64000 * k) ≤ t)
    (ht2 : t ≤ 2560 * (Q : ℝ) * k + 2560 * Q * k / (64000 * k)) :
    ∃ N : ℕ, IsBackCount hk hQ hL 1 e₁ e₂ ![6144, 10240, 0] t N
      ∧ |(N : ℝ) * (2 * Real.pi / (16 / (Q : ℝ))) - 4 / 5 * (2560 * (Q : ℝ) * k)|
          ≤ (5 : ℝ) * Q := by
  have hQ0 : (0 : ℝ) ≤ Q := Nat.cast_nonneg _
  have hcv : ∀ l, backRelV 1 l * ((2560 : ℕ) : ℝ)
      = (((![6144, 10240, 0] : Fin 3 → ℤ) l : ℤ) : ℝ) := by
    intro l
    fin_cases l <;> norm_num [backRelV, isoDir]
  obtain ⟨N, hN, hb⟩ := torus_family_back_count (τ := 2560) (D := 3500) (W := 64000)
    hk hQ hL 1 e₁ e₂ (![6144, 10240, 0] : Fin 3 → ℤ) (by norm_num) (by norm_num) hcv
    (fun l => by fin_cases l <;> norm_num)
    1 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by have := ht1; push_cast at this ⊢; exact this)
    (by have := ht2; push_cast at this ⊢; exact this)
  refine ⟨N, hN, ?_⟩
  have hB := mul_le_mul_of_nonneg_left famMovB_out hQ0
  push_cast at hb
  linarith

/-- ★★ **The returning clock at the farther event**: read within `5120 Q k/(64000 k)` of
`5120 Q k`, its count times the rest tick is within `5 Q` of `(4/5) · 5120 Q k`. -/
theorem torus_back_reading_far {Q k : ℕ} (hk : 1 ≤ k) (hQ : 10 ^ 40 * k ^ 8 ≤ Q)
    (hL : L = 65536 * Q * k) (e₁ : (Fin 3 → ZMod L) × (Fin 2 × Fin 2) ≃ Fin (a + 1))
    (e₂ : ((Fin 3 → ZMod L) × (Fin 2 × Fin 2)) × Fin 2 ≃ Fin (b + 1)) {t : ℝ}
    (ht1 : 5120 * (Q : ℝ) * k - 5120 * Q * k / (64000 * k) ≤ t)
    (ht2 : t ≤ 5120 * (Q : ℝ) * k + 5120 * Q * k / (64000 * k)) :
    ∃ N : ℕ, IsBackCount hk hQ hL 1 e₁ e₂ ![12288, 20480, 0] t N
      ∧ |(N : ℝ) * (2 * Real.pi / (16 / (Q : ℝ))) - 4 / 5 * (5120 * (Q : ℝ) * k)|
          ≤ (5 : ℝ) * Q := by
  have hQ0 : (0 : ℝ) ≤ Q := Nat.cast_nonneg _
  have hcv : ∀ l, backRelV 1 l * ((5120 : ℕ) : ℝ)
      = (((![12288, 20480, 0] : Fin 3 → ℤ) l : ℤ) : ℝ) := by
    intro l
    fin_cases l <;> norm_num [backRelV, isoDir]
  obtain ⟨N, hN, hb⟩ := torus_family_back_count (τ := 5120) (D := 7000) (W := 64000)
    hk hQ hL 1 e₁ e₂ (![12288, 20480, 0] : Fin 3 → ℤ) (by norm_num) (by norm_num) hcv
    (fun l => by fin_cases l <;> norm_num)
    1 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by have := ht1; push_cast at this ⊢; exact this)
    (by have := ht2; push_cast at this ⊢; exact this)
  refine ⟨N, hN, ?_⟩
  have hB := mul_le_mul_of_nonneg_left famMovB_far hQ0
  push_cast at hb
  linarith

/-- ★★ **The clock that stays**: read within `5120 Q k/(46000 k)` of `5120 Q k`, its count times
its rest tick `2π/(50/Q)` is within `5 Q` of `5120 Q k`. -/
theorem torus_stay_reading {Q k : ℕ} (hk : 1 ≤ k) (hQ : 10 ^ 40 * k ^ 8 ≤ Q)
    (hL : L = 65536 * Q * k) (e₁ : (Fin 3 → ZMod L) × (Fin 2 × Fin 2) ≃ Fin (a + 1)) {t : ℝ}
    (ht1 : 5120 * (Q : ℝ) * k - 5120 * Q * k / (46000 * k) ≤ t)
    (ht2 : t ≤ 5120 * (Q : ℝ) * k + 5120 * Q * k / (46000 * k)) :
    ∃ N : ℕ, IsStayCount hk hQ hL e₁ t N
      ∧ |(N : ℝ) * (2 * Real.pi / (50 / (Q : ℝ))) - 5120 * (Q : ℝ) * k| ≤ (5 : ℝ) * Q := by
  have hk1 : (1 : ℝ) ≤ k := by exact_mod_cast hk
  have hk0 : (0 : ℝ) < k := by linarith
  have hQr : (10 : ℝ) ^ 40 * (k : ℝ) ^ 8 ≤ Q := by exact_mod_cast hQ
  have hQ0 : (0 : ℝ) < Q := lt_of_lt_of_le (by positivity) hQr
  have hπ := Real.pi_lt_d2
  have hπ0 := Real.pi_pos
  obtain ⟨N, hN, hb⟩ := torus_family_count (τ := 5120) hk hQ hL e₁ 0 ![20480, 0, 0]
    (by decide) (by norm_num) 0 (by decide)
    (by have := ht1; push_cast at this ⊢; exact this)
    (by have := ht2; push_cast at this ⊢; exact this)
  refine ⟨N, hN, ?_⟩
  push_cast at hb
  have eu : 5120 * (Q : ℝ) * k / (5900 * k) = 5120 * Q / 5900 := by field_simp
  have ev : 5120 * (Q : ℝ) * k / (46000 * k) = 5120 * Q / 46000 := by field_simp
  have ew : 7 * Real.pi / (50 / (Q : ℝ)) = 7 * (Real.pi * Q) / 50 := by field_simp
  rw [eu, ev, ew] at hb
  have hP : Real.pi * Q ≤ 3.15 * Q := mul_le_mul_of_nonneg_right hπ.le hQ0.le
  have hP0 : 0 ≤ Real.pi * Q := by positivity
  have hb' := abs_le.1 hb
  rw [abs_le]
  constructor <;> nlinarith

end Counts

section Triangle

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
variable {L : ℕ} [NeZero L] {a b : ℕ}

/-- Out at `u` for `T` and back at `−u`: the straight side has the proper time `2T`. -/
theorem properTime_out_back {u : E} {T : ℝ} (hT : 0 ≤ T) {p q s : ℝ × E}
    (hpq : q - p = (T, T • u)) (hqs : s - q = (T, T • (-u))) :
    properTime (s - p) = 2 * T := by
  have hps : s - p = (2 * T, (2 * T) • (0 : E)) := by
    rw [← sub_add_sub_cancel s q p, hqs, hpq]
    refine Prod.ext ?_ ?_
    · simp only [Prod.mk_add_mk]
      ring
    · simp
  rw [hps, properTime_worldline _ (by positivity), norm_zero]
  norm_num

/-- ★★★ **Three clocks of the library on a triangle of events.** The family `k ≥ 1`,
`L = 65536 Q k`, `Q ≥ 10⁴⁰ k⁸`, `T = 2560 Q k`, `n` a unit vector, and events with
`q − p = (T, T • (3/5) n)` and `s − q = (T, −T • (3/5) n)`. With the out clock read about `T`, the
returning clock about `T` and about `2T`, and the resting clock about `2T`, there are tick counts
`N_A`, `N_B`, `N_B'`, `N_C` of the four flows such that the readings `r₁ = N_A · 2π/(16/Q)`,
`r₂ = (N_B' − N_B) · 2π/(16/Q)` and `r₃ = N_C · 2π/(50/Q)` are within `5 Q`, `10 Q` and `5 Q` of
the proper times of `q − p`, `s − q` and `s − p`, and `r₃ − r₁ − r₂ ≥ 1024 Q k − 20 Q`. -/
theorem torus_family_triangle {Q k : ℕ} (hk : 1 ≤ k) (hQ : 10 ^ 40 * k ^ 8 ≤ Q)
    (hL : L = 65536 * Q * k) (e₁ : (Fin 3 → ZMod L) × (Fin 2 × Fin 2) ≃ Fin (a + 1))
    (e₂ : ((Fin 3 → ZMod L) × (Fin 2 × Fin 2)) × Fin 2 ≃ Fin (b + 1)) {tA tB tB' tC : ℝ}
    (hA1 : 2560 * (Q : ℝ) * k - 2560 * Q * k / (64000 * k) ≤ tA)
    (hA2 : tA ≤ 2560 * (Q : ℝ) * k + 2560 * Q * k / (64000 * k))
    (hB1 : 2560 * (Q : ℝ) * k - 2560 * Q * k / (64000 * k) ≤ tB)
    (hB2 : tB ≤ 2560 * (Q : ℝ) * k + 2560 * Q * k / (64000 * k))
    (hB1' : 5120 * (Q : ℝ) * k - 5120 * Q * k / (64000 * k) ≤ tB')
    (hB2' : tB' ≤ 5120 * (Q : ℝ) * k + 5120 * Q * k / (64000 * k))
    (hC1 : 5120 * (Q : ℝ) * k - 5120 * Q * k / (46000 * k) ≤ tC)
    (hC2 : tC ≤ 5120 * (Q : ℝ) * k + 5120 * Q * k / (46000 * k)) {n : E} (hn : ‖n‖ = 1)
    {p q s : ℝ × E}
    (hpq : q - p = (2560 * (Q : ℝ) * k, (2560 * (Q : ℝ) * k) • ((3 / 5 : ℝ) • n)))
    (hqs : s - q = (2560 * (Q : ℝ) * k, (2560 * (Q : ℝ) * k) • (-((3 / 5 : ℝ) • n)))) :
    ∃ NA NB NB' NC : ℕ,
      IsMovCount hk hQ hL 1 e₁ e₂ ![-6144, 10240, 0] tA NA
      ∧ IsBackCount hk hQ hL 1 e₁ e₂ ![6144, 10240, 0] tB NB
      ∧ IsBackCount hk hQ hL 1 e₁ e₂ ![12288, 20480, 0] tB' NB'
      ∧ IsStayCount hk hQ hL e₁ tC NC
      ∧ (|(NA : ℝ) * (2 * Real.pi / (16 / (Q : ℝ))) - properTime (q - p)| ≤ (5 : ℝ) * Q)
      ∧ (|((NB' : ℝ) - NB) * (2 * Real.pi / (16 / (Q : ℝ))) - properTime (s - q)|
          ≤ (10 : ℝ) * Q)
      ∧ (|(NC : ℝ) * (2 * Real.pi / (50 / (Q : ℝ))) - properTime (s - p)| ≤ (5 : ℝ) * Q)
      ∧ (1024 * (Q : ℝ) * k - 20 * Q
          ≤ (NC : ℝ) * (2 * Real.pi / (50 / (Q : ℝ)))
            - (NA : ℝ) * (2 * Real.pi / (16 / (Q : ℝ)))
            - ((NB' : ℝ) - NB) * (2 * Real.pi / (16 / (Q : ℝ)))) := by
  have hk1 : (1 : ℝ) ≤ k := by exact_mod_cast hk
  have hk0 : (0 : ℝ) < k := by linarith
  have hQr : (10 : ℝ) ^ 40 * (k : ℝ) ^ 8 ≤ Q := by exact_mod_cast hQ
  have hQ0 : (0 : ℝ) < Q := lt_of_lt_of_le (by positivity) hQr
  have hT : (0 : ℝ) < 2560 * (Q : ℝ) * k := by positivity
  obtain ⟨NA, hNA, hbA⟩ := torus_out_reading hk hQ hL e₁ e₂ hA1 hA2
  obtain ⟨NB, hNB, hbB⟩ := torus_back_reading_near hk hQ hL e₁ e₂ hB1 hB2
  obtain ⟨NB', hNB', hbB'⟩ := torus_back_reading_far hk hQ hL e₁ e₂ hB1' hB2'
  obtain ⟨NC, hNC, hbC⟩ := torus_stay_reading hk hQ hL e₁ hC1 hC2
  have h1 := (slowed_reading_interval hn hT hpq hbA).2.1
  have hbd : |((NB' : ℝ) - NB) * (2 * Real.pi / (16 / (Q : ℝ)))
      - 4 / 5 * (2560 * (Q : ℝ) * k)| ≤ 10 * Q := by
    have a1 := abs_le.1 hbB
    have a2 := abs_le.1 hbB'
    rw [abs_le]
    constructor <;> linarith
  have hqs' : s - q = (2560 * (Q : ℝ) * k, (2560 * (Q : ℝ) * k) • ((3 / 5 : ℝ) • (-n))) := by
    rw [hqs, smul_neg (3 / 5 : ℝ) n]
  have h2 := (slowed_reading_interval (by rwa [norm_neg]) hT hqs' hbd).2.1
  have hps := properTime_out_back hT.le hpq hqs
  have h3 : |(NC : ℝ) * (2 * Real.pi / (50 / (Q : ℝ))) - properTime (s - p)| ≤ 5 * Q := by
    rw [hps, show 2 * (2560 * (Q : ℝ) * k) = 5120 * Q * k by ring]
    exact hbC
  have hgap := twin_readings_gap hT.le hpq hqs h1 h2 h3
  have hu : ‖(3 / 5 : ℝ) • n‖ = 3 / 5 := by
    rw [norm_smul, hn, mul_one, Real.norm_eq_abs, abs_of_pos (by norm_num)]
  rw [hu, sqrt_one_sub_three_fifths_sq] at hgap
  refine ⟨NA, NB, NB', NC, hNA, hNB, hNB', hNC, h1, h2, h3, ?_⟩
  linarith

end Triangle

end CSD.RecordLayer
