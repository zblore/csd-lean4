/-
Copyright (c) 2026 Zayn Blore. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zayn Blore
-/
module

public import CsdLean4.RecordLayer.ApproximateSeparation
public import CsdLean4.RecordLayer.UnifiedTorusMovingFamily

/-!
# A clock's tick count as a reading of the interval between two events

**Category:** 7-SigmaLayer (the record layer; the geometry half of records→spacetime).
BACKLOG #446 (towards #298; the cone route, the reading that is a record).

`RecordLayer/ApproximateSeparation.lean` bounds the square of a reading against the Minkowski
interval when the reading is within `δ` of the proper time, and supplies no such reading. This
file supplies one from the library's moving clock: the tick count of
`torus_moving_clock_instance` (UD-329) and of `torus_family_moving_count` (UD-344), read as a
reading between the event where the clock starts and the event where the messenger meets it.

Events are pairs (flow time, place), the place in sites divided by the lattice's speed `4`. The
clock moves at `12/5` sites per unit of flow time, which is `3/5` in these units, along a unit
vector `n`; over the flow time `T` its displacement is `(T, T • (3/5) n)`, whose proper time is
`(4/5) T`.

## What is proved

* `worldline_mem_futureCone`, `sqrt_one_sub_three_fifths_sq`;
* `abs_sq_sub_minkowskiSqD_le_of_near` — `|r − proper time| ≤ δ` gives
  `|r² − interval| ≤ δ (2 · proper time + δ)`;
* ★ `abs_sq_div_minkowskiSqD_sub_one_le` — and `|r²/interval − 1| ≤ ρ (2 + ρ)` with
  `ρ = δ / proper time`;
* ★★ `slowed_reading_interval` — **a reading within `δ` of `(4/5) T` is within `δ` of the proper
  time of `(T, T • (3/5) n)`**, with both bounds on its square;
* ★★★ `torus_moving_clock_interval` — **the tick count of UD-329 times its rest tick is within
  `17 Q` of the proper time between the clock's start and its meeting with the messenger, its
  square within `17 Q (8192 Q + 17 Q)` of the Minkowski interval, and their ratio within `1/120`
  of `1`**;
* ★★★ `torus_family_fifth_interval` — **along the family `k ≥ 1` the same clock's reading is within
  `13 Q` of the proper time `4096 Q k`, and the ratio of its square to the Minkowski interval is
  within `1/(150 k)` of `1`.**

## Exact scope

* **The two events are supplied.** The displacement `(T, T • (3/5) n)` is the nominal one: `T`
  is the flow time at which the lattice's speeds put the meeting, and `3/5` is the clock's
  nominal speed (the packet's is `12/5` within `3/10⁷`). Neither event's place or time is read
  from records. The reading is taken at any flow time in the stated window about `T`.
* **One clock, one speed, one pair of events for each lattice.** The statement is not a function
  on pairs of events; the hypothesis of `reading_add_le` (a reading for every pair in the cone) is
  not supplied, and no three events are compared.
* **The reading is a count of a flow** (UA-7 flow time, UA-12 and UA-18 as in UD-329). `Q ≥ 10⁴⁰`
  (`10⁴⁰ k⁸` along the family). No new assumption.

References: `specs/BACKLOG.md` #446, #444, #298; `specs/unified-record-spacetime-plan.md`
(UD-329, UD-344); `RecordLayer/ApproximateSeparation.lean`
(`abs_reading_sq_sub_minkowskiSqD_le`); `RecordLayer/UnifiedTorusMovingClockInstance.lean`
(`torus_moving_clock_instance`); `RecordLayer/UnifiedTorusMovingFamily.lean`
(`torus_family_moving_count`, `famMovB_fifth`); `RecordLayer/LorentzKinematics.lean`
(`properTime_worldline`); `specs/future-work.md`.
-/

@[expose] public section

noncomputable section

open CSD.CV CSD.LF4 Projectivization Matrix.UnitaryGroup MeasureTheory NormedSpace Set
open scoped Manifold ContDiff Matrix Matrix.Norms.L2Operator LinearAlgebra.Projectivization
open scoped Topology Kronecker RealInnerProductSpace

namespace CSD.RecordLayer

section Reading

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

omit [InnerProductSpace ℝ E] in
/-- A segment of a worldline of speed at most `1` lies in the future cone. -/
theorem worldline_mem_futureCone [NormedSpace ℝ E] {u : E} (hu : ‖u‖ ≤ 1) {T : ℝ}
    (hT : 0 ≤ T) : ((T, T • u) : ℝ × E) ∈ futureCone := by
  rw [mem_futureCone, norm_smul, Real.norm_eq_abs, abs_of_nonneg hT]
  exact mul_le_of_le_one_right hT hu

theorem sqrt_one_sub_three_fifths_sq : Real.sqrt (1 - (3 / 5 : ℝ) ^ 2) = 4 / 5 := by
  rw [show (1 : ℝ) - (3 / 5) ^ 2 = (4 / 5) ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]

/-- A number within `δ` of the proper time of a displacement in the future cone has its square
within `δ (2 · proper time + δ)` of the Minkowski interval. -/
theorem abs_sq_sub_minkowskiSqD_le_of_near {p : ℝ × E} (hp : p ∈ futureCone) {r δ : ℝ}
    (h : |r - properTime p| ≤ δ) :
    |r ^ 2 - minkowskiSqD p| ≤ δ * (2 * properTime p + δ) := by
  rw [← properTime_sq hp]
  exact abs_sq_sub_sq_le_of_near (properTime_nonneg _) h

/-- ★ **The relative form.** With `ρ = δ / proper time`, the ratio of the square of the reading
to the Minkowski interval is within `ρ (2 + ρ)` of `1`. -/
theorem abs_sq_div_minkowskiSqD_sub_one_le {p : ℝ × E} (hp : p ∈ futureCone)
    (h0 : 0 < properTime p) {r δ : ℝ} (h : |r - properTime p| ≤ δ) :
    |r ^ 2 / minkowskiSqD p - 1| ≤ δ / properTime p * (2 + δ / properTime p) := by
  have h1 := abs_sq_sub_minkowskiSqD_le_of_near hp h
  rw [← properTime_sq hp] at h1 ⊢
  have hs2 : 0 < properTime p ^ 2 := by positivity
  rw [show r ^ 2 / properTime p ^ 2 - 1 = (r ^ 2 - properTime p ^ 2) / properTime p ^ 2 by
    field_simp, abs_div, abs_of_pos hs2, div_le_iff₀ hs2]
  refine h1.trans (le_of_eq ?_)
  field_simp

/-- ★★ **A reading within `δ` of `(4/5) T` is a reading of the interval of a displacement of
speed `3/5`.** -/
theorem slowed_reading_interval {n : E} (hn : ‖n‖ = 1) {T r δ : ℝ} (hT : 0 < T)
    {e₁ e₂ : ℝ × E} (he : e₂ - e₁ = (T, T • ((3 / 5 : ℝ) • n))) (h : |r - 4 / 5 * T| ≤ δ) :
    e₂ - e₁ ∈ futureCone ∧ |r - properTime (e₂ - e₁)| ≤ δ
      ∧ |r ^ 2 - minkowskiSqD (e₂ - e₁)| ≤ δ * (2 * (4 / 5 * T) + δ)
      ∧ |r ^ 2 / minkowskiSqD (e₂ - e₁) - 1| ≤ δ / (4 / 5 * T) * (2 + δ / (4 / 5 * T)) := by
  have hu : ‖(3 / 5 : ℝ) • n‖ = 3 / 5 := by
    rw [norm_smul, hn, mul_one, Real.norm_eq_abs, abs_of_pos (by norm_num)]
  have hmem : e₂ - e₁ ∈ futureCone := by
    rw [he]
    exact worldline_mem_futureCone (by rw [hu]; norm_num) hT.le
  have hpt : properTime (e₂ - e₁) = 4 / 5 * T := by
    rw [he, properTime_worldline _ hT.le, hu, sqrt_one_sub_three_fifths_sq]
  have hnear : |r - properTime (e₂ - e₁)| ≤ δ := by rwa [hpt]
  have h0 : 0 < properTime (e₂ - e₁) := by rw [hpt]; positivity
  have h2 := abs_sq_sub_minkowskiSqD_le_of_near hmem hnear
  have h3 := abs_sq_div_minkowskiSqD_sub_one_le hmem h0 hnear
  rw [hpt] at h2 h3
  exact ⟨hmem, hnear, h2, h3⟩

end Reading

section Clock

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
variable {L : ℕ} [NeZero L] {a b : ℕ}

/-- ★★★ **The moving clock of UD-329 reads the interval between its start and its meeting.**
The run of `torus_moving_clock_instance`. The events `e₁` (the clock's start) and `e₂` (the
meeting) are any two with `e₂ − e₁ = (5120 Q, 5120 Q • (3/5) n)`, `n` a unit vector: flow time
and place in sites over the lattice's speed `4`. At any reading time in the window the pointer
has a tick count `N` whose product `r` with the rest tick is within `17 Q` of the proper time
of `e₂ − e₁`; `r²` is within `17 Q (8192 Q + 17 Q)` of the Minkowski interval, and
`r² / interval` within `1/120` of `1`. -/
theorem torus_moving_clock_interval {Q : ℕ} (hL : L = 65536 * Q) (hQ : 10 ^ 40 ≤ Q)
    (e₁ : (Fin 3 → ZMod L) × (Fin 2 × Fin 2) ≃ Fin (a + 1))
    (e₂ : ((Fin 3 → ZMod L) × (Fin 2 × Fin 2)) × Fin 2 ≃ Fin (b + 1)) {t : ℝ}
    (ht1 : 5120 * (Q : ℝ) - 5120 * Q / 20000 ≤ t)
    (ht2 : t ≤ 5120 * (Q : ℝ) + 5120 * Q / 20000) {n : E} (hn : ‖n‖ = 1) {p q : ℝ × E}
    (hpq : q - p = (5120 * (Q : ℝ), (5120 * (Q : ℝ)) • ((3 / 5 : ℝ) • n))) :
    ∃ N : ℕ, IsTickCount {x : EchoSigma (a * (b + 1) + b) | x.2 ∈ readyArc 2}
        {x : EchoSigma (a * (b + 1) + b) | x.2 ∈ displayArc}
        (fun s => coincFlow e₁ e₂
          (latticeDiracHam (L := L) (fun i : Fin 3 => pauli 0 ⊗ₖ pauli i)
            (pauli 2 ⊗ₖ (1 : Matrix (Fin 2) (Fin 2) ℂ)) 2 fastMu)
          (deviceHamD (L := L) (fun i : Fin 3 => pauli 0 ⊗ₖ pauli i)
            (pauli 2 ⊗ₖ (1 : Matrix (Fin 2) (Fin 2) ℂ)) 2 movMu (movMu + 16 / (Q : ℝ))) 0
          (gateOp (Prod.fst : (Fin 3 → ZMod L) × (Fin 2 × Fin 2) → Fin 3 → ZMod L)
            (shiftedDeviceSiteD (S := Fin 2 × Fin 2) (movSite L Q))
            (fun k k' => ¬ torusNear L (fun _ => Real.pi / 20000) k k')
            (levelSwap ((Fin 3 → ZMod L) × (Fin 2 × Fin 2))))
          trainF_periodic (scaledTrainF_periodic (16 / (10 * (Q : ℝ)))) contDiff_trainF
          (contDiff_scaledTrainF (16 / (10 * (Q : ℝ)))) s
          ((idxArenaEquiv (prodIdx e₁ e₂)
            (prodRay (Projectivization.mk ℂ _ (fastPacket_ne_zero hQ hL 0))
              (Projectivization.mk ℂ _ (movDevice_ne_zero hQ hL))), arrivalFibre),
            ((((1 / 12 : ℝ) : CircleFibre)), (0 : AddCircle (1 : ℝ))))) t N
      ∧ q - p ∈ futureCone
      ∧ (|(N : ℝ) * (2 * Real.pi / (16 / (Q : ℝ))) - properTime (q - p)| ≤ (17 : ℝ) * Q)
      ∧ (|((N : ℝ) * (2 * Real.pi / (16 / (Q : ℝ)))) ^ 2 - minkowskiSqD (q - p)|
          ≤ (17 : ℝ) * Q * (8192 * Q + 17 * Q))
      ∧ (|((N : ℝ) * (2 * Real.pi / (16 / (Q : ℝ)))) ^ 2 / minkowskiSqD (q - p) - 1|
          ≤ (1 : ℝ) / 120) := by
  have hQr : (10 : ℝ) ^ 40 ≤ Q := by exact_mod_cast hQ
  have hQ0 : (0 : ℝ) < Q := lt_of_lt_of_le (by positivity) hQr
  obtain ⟨N, hN, hb⟩ := torus_moving_clock_instance hL hQ e₁ e₂ ht1 ht2
  rw [show (4096 : ℝ) * Q = 4 / 5 * (5120 * Q) by ring] at hb
  obtain ⟨hmem, h1, h2, h3⟩ := slowed_reading_interval hn (by positivity) hpq hb
  refine ⟨N, hN, hmem, h1, ?_, h3.trans ?_⟩
  · rw [show (8192 : ℝ) * Q = 2 * (4 / 5 * (5120 * Q)) by ring]
    exact h2
  rw [show 17 * (Q : ℝ) / (4 / 5 * (5120 * Q)) = 17 / 4096 by field_simp; norm_num]
  norm_num

/-- ★★★ **Along the family the reading's relative error falls as `1/k`.** The fifth clock of
`torus_moving_family_chart`: the lattice `L = 65536 Q k`, `Q ≥ 10⁴⁰ k⁸`, the family's first
messenger, the moving clock of UD-329 rescaled and started `8192 Q k` sites ahead on the first
axis. The events `p`, `q` are any two with `q − p = (5120 Q k, 5120 Q k • (3/5) n)`. At any
reading time in the window the pointer has a tick count `N` whose product `r` with the rest
tick is within `13 Q` of the proper time of `q − p` (which is `4096 Q k`), and `r² / interval`
is within `1/(150 k)` of `1`. -/
theorem torus_family_fifth_interval {Q k : ℕ} (hk : 1 ≤ k) (hQ : 10 ^ 40 * k ^ 8 ≤ Q)
    (hL : L = 65536 * Q * k) (e₁ : (Fin 3 → ZMod L) × (Fin 2 × Fin 2) ≃ Fin (a + 1))
    (e₂ : ((Fin 3 → ZMod L) × (Fin 2 × Fin 2)) × Fin 2 ≃ Fin (b + 1)) {t : ℝ}
    (ht1 : 5120 * (Q : ℝ) * k - 5120 * Q * k / (32000 * k) ≤ t)
    (ht2 : t ≤ 5120 * (Q : ℝ) * k + 5120 * Q * k / (32000 * k)) {n : E} (hn : ‖n‖ = 1)
    {p q : ℝ × E}
    (hpq : q - p = (5120 * (Q : ℝ) * k, (5120 * (Q : ℝ) * k) • ((3 / 5 : ℝ) • n))) :
    ∃ N : ℕ, IsTickCount {x : EchoSigma (a * (b + 1) + b) | x.2 ∈ readyArc 2}
        {x : EchoSigma (a * (b + 1) + b) | x.2 ∈ displayArc}
        (fun s => coincFlow e₁ e₂
          (latticeDiracHam (L := L) (fun i : Fin 3 => pauli 0 ⊗ₖ pauli i)
            (pauli 2 ⊗ₖ (1 : Matrix (Fin 2) (Fin 2) ℂ)) 2 (famMu k))
          (deviceHamD (L := L) (fun i : Fin 3 => pauli 0 ⊗ₖ pauli i)
            (pauli 2 ⊗ₖ (1 : Matrix (Fin 2) (Fin 2) ℂ)) 2 (famMovMu k)
            (famMovMu k + 16 / (Q : ℝ))) 0
          (gateOp (Prod.fst : (Fin 3 → ZMod L) × (Fin 2 × Fin 2) → Fin 3 → ZMod L)
            (shiftedDeviceSiteD (S := Fin 2 × Fin 2)
              (famMovSite L Q k (![8192, 0, 0] : Fin 3 → ℤ)))
            (fun k' k'' => ¬ torusNear L (fun _ => Real.pi / (20000 * k)) k' k'')
            (levelSwap ((Fin 3 → ZMod L) × (Fin 2 × Fin 2))))
          trainF_periodic (scaledTrainF_periodic (16 / (10 * (Q : ℝ)))) contDiff_trainF
          (contDiff_scaledTrainF (16 / (10 * (Q : ℝ)))) s
          ((idxArenaEquiv (prodIdx e₁ e₂)
            (prodRay (Projectivization.mk ℂ _ (famPacket_ne_zero hk hQ hL 0))
              (Projectivization.mk ℂ _ (famMovDevice_ne_zero hk hQ hL))), arrivalFibre),
            ((((1 / 12 : ℝ) : CircleFibre)), (0 : AddCircle (1 : ℝ))))) t N
      ∧ q - p ∈ futureCone
      ∧ properTime (q - p) = (4096 : ℝ) * Q * k
      ∧ (|(N : ℝ) * (2 * Real.pi / (16 / (Q : ℝ))) - properTime (q - p)| ≤ (13 : ℝ) * Q)
      ∧ (|((N : ℝ) * (2 * Real.pi / (16 / (Q : ℝ)))) ^ 2 / minkowskiSqD (q - p) - 1|
          ≤ (1 : ℝ) / (150 * k)) := by
  have hk1 : (1 : ℝ) ≤ k := by exact_mod_cast hk
  have hk0 : (0 : ℝ) < k := by linarith
  have hQr : (10 : ℝ) ^ 40 * (k : ℝ) ^ 8 ≤ Q := by exact_mod_cast hQ
  have hQ0 : (0 : ℝ) < Q := lt_of_lt_of_le (by positivity) hQr
  have hE8 : ∀ l, famRelV 0 l * ((5120 : ℕ) : ℝ)
      = (((![8192, 0, 0] : Fin 3 → ℤ) l : ℤ) : ℝ) := by
    intro l
    fin_cases l <;> norm_num [famRelV, isoDir]
  obtain ⟨N, hN, hb⟩ := torus_family_moving_count (τ := 5120) (D := 2800) (W := 32000)
    hk hQ hL 0 e₁ e₂ (![8192, 0, 0] : Fin 3 → ℤ) (by norm_num) (by norm_num) hE8
    (fun l => by fin_cases l <;> norm_num)
    0 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by have := ht1; push_cast at this ⊢; exact this)
    (by have := ht2; push_cast at this ⊢; exact this)
  have hB : (Q : ℝ) * famMovB ((5120 : ℕ) : ℝ) ((2800 : ℕ) : ℝ) ((32000 : ℕ) : ℝ) ≤ 13 * Q := by
    have := famMovB_fifth
    push_cast
    nlinarith
  have hb' : |(N : ℝ) * (2 * Real.pi / (16 / (Q : ℝ))) - 4 / 5 * (5120 * (Q : ℝ) * k)|
      ≤ 13 * Q := by
    have := hb.trans hB
    push_cast at this
    exact this
  obtain ⟨hmem, h1, -, h3⟩ := slowed_reading_interval hn (by positivity) hpq hb'
  have hpt : properTime (q - p) = 4096 * Q * k := by
    have hu : ‖(3 / 5 : ℝ) • n‖ = 3 / 5 := by
      rw [norm_smul, hn, mul_one, Real.norm_eq_abs, abs_of_pos (by norm_num)]
    rw [hpq, properTime_worldline _ (by positivity), hu, sqrt_one_sub_three_fifths_sq]
    ring
  refine ⟨N, hN, hmem, hpt, h1, h3.trans ?_⟩
  rw [show 13 * (Q : ℝ) / (4 / 5 * (5120 * Q * k)) = 13 / 4096 * (1 / k) by field_simp; norm_num,
    show 1 / (150 * (k : ℝ)) = 1 / 150 * (1 / k) by field_simp]
  have hx0 : 0 < 1 / (k : ℝ) := by positivity
  have hx1 : 1 / (k : ℝ) ≤ 1 := by rw [div_le_one hk0]; exact hk1
  nlinarith

end Clock

end CSD.RecordLayer
