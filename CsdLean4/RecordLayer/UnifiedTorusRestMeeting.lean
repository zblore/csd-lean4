/-
Copyright (c) 2026 Zayn Blore. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zayn Blore
-/
module

public import CsdLean4.RecordLayer.UnifiedTorusMeetingFamily

/-!
# A clock at rest meeting the moving clocks, with values

**Category:** 7-SigmaLayer (the record layer). BACKLOG #446 (towards #298; the cone route, the
events `p` and `s` as facts of the flow). Values for `torus_family_meeting_count`. No new
assumption: the clocks and the coupling are those of UD-329 and UD-344.

The clock at rest is the family's moving clock with its window of momenta about zero: the same
rest energies `π/(2048 k)` and `π/(2048 k) + 16/Q`, the same number of momenta, the same rest tick
`2π/(16/Q)`. Its rate is its rest rate. Three events on the first axis, in flow time: `p` at
`1000 Q k`, where the out clock passes the resting clock; `q` at `3560 Q k`, where the out clock
meets the returning clock; `s` at `6120 Q k`, where the returning clock passes the resting clock.
At each event each of the two clocks present is read by a gate with the other.

* `latticeED_zero_mom`, `groupVelD_zero_mom`, `restRate_mem` — the clock at rest: energy `μ`,
  velocity zero, rate one;
* `out_vel_sub_le`, `rest_out_rel_le`, `out_rest_rel_le`, `rest_back_rel_le`,
  `back_rest_rel_le` — the relative velocities `∓12/5` within `151/(10⁷ k)`;
* ★★★ `torus_out_passes_rest`, `torus_rest_passed_by_out` — **the two counts at `p`**: the out
  clock's within `6 Q` of `(4/5) · 1000 Q k`, the resting clock's within `7 Q` of `1000 Q k`;
* ★★★ `torus_out_meets_back_late`, `torus_back_meets_out_late` — **the two counts at `q`**: each
  within `4 Q` of `(4/5) · 3560 Q k`;
* ★★★ `torus_back_passes_rest`, `torus_rest_passed_by_back` — **the two counts at `s`**: the
  returning clock's within `7 Q` of `(4/5) · 6120 Q k`, the resting clock's within `7 Q` of
  `6120 Q k`.

## Exact scope

* **One pointer for each run; six runs.** Each is a pair of clocks with one gated pointer that
  reads the second clock of the pair.
* **The start of the second clock of each pair is supplied**: it is where the lattice's speeds put
  the meeting at the stated flow time. A count is from the start of its run, so a clock's reading
  between two events is a difference of two counts from two runs.
* **The reading is of `t_a`**; flow times (UA-7); one speed along one axis and its reverse.

References: `specs/future-work.md` (records to spacetime); `specs/BACKLOG.md` #446, #444;
`specs/unified-record-spacetime-plan.md` (UD-328, UD-329, UD-344);
`RecordLayer/UnifiedTorusMeetingFamily.lean` (`torus_family_meeting_count`, `IsMeetCount`,
`fwd_back_rel_le`, `back_fwd_rel_le`); `RecordLayer/UnifiedTorusMovingFamily.lean`
(`famMovRate_mem`, `abs_groupVelD_famMov_sub_le`, `famMovB`);
`RecordLayer/UnifiedTorusBackFamily.lean` (`backRate_mem`, `groupVelD_backMom`).
-/

@[expose] public section

noncomputable section

open CSD.CV CSD.LF4 Projectivization Matrix.UnitaryGroup MeasureTheory NormedSpace Set
open scoped Manifold ContDiff Matrix Matrix.Norms.L2Operator LinearAlgebra.Projectivization
open scoped Topology Kronecker RealInnerProductSpace

namespace CSD.RecordLayer

section Rest

variable {ι : Type*} [Fintype ι]

/-- **At zero momentum the lattice energy is the rest energy.** -/
theorem latticeED_zero_mom (J : ℝ) {μ : ℝ} (hμ : 0 < μ) :
    latticeED J μ (0 : ι → ℝ) = μ := by
  have h2 : latticeED J μ (0 : ι → ℝ) ^ 2 = μ ^ 2 := by
    rw [latticeED_sq]
    simp
  have hpos : 0 < latticeED J μ (0 : ι → ℝ) := dispE_pos hμ _
  exact (sq_eq_sq₀ hpos.le hμ.le).1 h2

/-- **At zero momentum the group velocity is zero.** -/
theorem groupVelD_zero_mom (J μ : ℝ) (i : ι) : groupVelD J μ (0 : ι → ℝ) i = 0 := by
  simp [groupVelD, sinS]

end Rest

/-- **The clock at rest runs at its rest rate.** -/
theorem restRate_mem {k : ℕ} (hk : 1 ≤ k) {Δ : ℝ} (hΔ0 : 0 < Δ) :
    1 * Δ ≤ latticeED 2 (famMovMu k + Δ) (0 : Fin 3 → ℝ)
        - latticeED 2 (famMovMu k) (0 : Fin 3 → ℝ)
      ∧ latticeED 2 (famMovMu k + Δ) (0 : Fin 3 → ℝ) - latticeED 2 (famMovMu k) (0 : Fin 3 → ℝ)
        ≤ (1 + 1 / (10 ^ 6 * k)) * Δ := by
  have hμ := famMovMu_pos hk
  rw [latticeED_zero_mom 2 (by linarith : 0 < famMovMu k + Δ), latticeED_zero_mom 2 hμ]
  have h : 0 ≤ 1 / (10 ^ 6 * (k : ℝ)) * Δ := mul_nonneg (by positivity) hΔ0.le
  refine ⟨by linarith, ?_⟩
  rw [add_mul]
  linarith

/-- **The out clock's velocity is `12/5` along the first axis** within `3/(10⁷ k)`. -/
theorem out_vel_sub_le {k : ℕ} (hk : 1 ≤ k) (i : Fin 3) :
    |groupVelD 2 (famMovMu k) (famMom k 0) i - (if i = 0 then 12 / 5 else 0)|
      ≤ 3 / (10 ^ 7 * k) := by
  have hk1 : (1 : ℝ) ≤ k := by exact_mod_cast hk
  have hk0 : (0 : ℝ) < k := by linarith
  have hq3 : 3 / (10 ^ 7 * (k : ℝ) ^ 2) ≤ 3 / (10 ^ 7 * k) :=
    div_le_div_of_nonneg_left (by norm_num) (by positivity) (by nlinarith)
  by_cases hi : i = 0
  · subst hi
    simp only [↓reduceIte]
    exact (abs_groupVelD_famMov_sub_le hk).trans hq3
  · simp only [hi, ↓reduceIte]
    rw [groupVelD_famMom_zero_of_ne k _ _ hi, sub_zero, abs_zero]
    positivity

/-- **The resting clock gains on the out clock at `−12/5` on the first axis.** -/
theorem rest_out_rel_le {k : ℕ} (hk : 1 ≤ k) (i : Fin 3) :
    |groupVelD 2 (famMovMu k) (0 : Fin 3 → ℝ) i - groupVelD 2 (famMovMu k) (famMom k 0) i
      - (if i = 0 then -(12 / 5) else 0)| ≤ 151 / (10 ^ 7 * k) := by
  have h := abs_le.1 (out_vel_sub_le hk i)
  have h3 : (3 : ℝ) / (10 ^ 7 * k) ≤ 151 / (10 ^ 7 * k) :=
    div_le_div_of_nonneg_right (by norm_num) (by positivity)
  rw [groupVelD_zero_mom, abs_le]
  by_cases hi : i = 0
  · simp only [hi, ↓reduceIte] at h ⊢
    constructor <;> linarith [h.1, h.2]
  · simp only [hi, ↓reduceIte] at h ⊢
    constructor <;> linarith [h.1, h.2]

/-- **The out clock gains on the resting clock at `12/5` on the first axis.** -/
theorem out_rest_rel_le {k : ℕ} (hk : 1 ≤ k) (i : Fin 3) :
    |groupVelD 2 (famMovMu k) (famMom k 0) i - groupVelD 2 (famMovMu k) (0 : Fin 3 → ℝ) i
      - (if i = 0 then 12 / 5 else 0)| ≤ 151 / (10 ^ 7 * k) := by
  have h3 : (3 : ℝ) / (10 ^ 7 * k) ≤ 151 / (10 ^ 7 * k) :=
    div_le_div_of_nonneg_right (by norm_num) (by positivity)
  rw [groupVelD_zero_mom, sub_zero]
  exact (out_vel_sub_le hk i).trans h3

/-- **The resting clock gains on the returning clock at `12/5` on the first axis.** -/
theorem rest_back_rel_le {k : ℕ} (hk : 1 ≤ k) (i : Fin 3) :
    |groupVelD 2 (famMovMu k) (0 : Fin 3 → ℝ) i - groupVelD 2 (famMovMu k) (backMom k) i
      - (if i = 0 then 12 / 5 else 0)| ≤ 151 / (10 ^ 7 * k) := by
  have h3 : (3 : ℝ) / (10 ^ 7 * k) ≤ 151 / (10 ^ 7 * k) :=
    div_le_div_of_nonneg_right (by norm_num) (by positivity)
  rw [groupVelD_zero_mom, groupVelD_backMom, zero_sub, neg_neg]
  exact (out_vel_sub_le hk i).trans h3

/-- **The returning clock gains on the resting clock at `−12/5` on the first axis.** -/
theorem back_rest_rel_le {k : ℕ} (hk : 1 ≤ k) (i : Fin 3) :
    |groupVelD 2 (famMovMu k) (backMom k) i - groupVelD 2 (famMovMu k) (0 : Fin 3 → ℝ) i
      - (if i = 0 then -(12 / 5) else 0)| ≤ 151 / (10 ^ 7 * k) := by
  have h := abs_le.1 (out_vel_sub_le hk i)
  have h3 : (3 : ℝ) / (10 ^ 7 * k) ≤ 151 / (10 ^ 7 * k) :=
    div_le_div_of_nonneg_right (by norm_num) (by positivity)
  rw [groupVelD_zero_mom, groupVelD_backMom, abs_le]
  by_cases hi : i = 0
  · simp only [hi, ↓reduceIte] at h ⊢
    constructor <;> linarith [h.1, h.2]
  · simp only [hi, ↓reduceIte] at h ⊢
    constructor <;> linarith [h.1, h.2]

/-! ### The bounds -/

theorem famMovB_pass : famMovB 1000 870 4600 ≤ 6 := by
  have hπ := Real.pi_lt_d2
  unfold famMovB
  norm_num
  linarith

theorem famMovB_pass_rest : famMovB 1000 870 4600 + (1 - 4 / 5) * (1000 / 870) ≤ 7 := by
  have hπ := Real.pi_lt_d2
  unfold famMovB
  norm_num
  linarith

theorem famMovB_meet_late : famMovB 3560 6100 35000 ≤ 4 := by
  have hπ := Real.pi_lt_d2
  unfold famMovB
  norm_num
  linarith

theorem famMovB_return : famMovB 6120 5200 32500 ≤ 7 := by
  have hπ := Real.pi_lt_d2
  unfold famMovB
  norm_num
  linarith

theorem famMovB_return_rest : famMovB 6120 5200 32500 + (1 - 4 / 5) * (6120 / 5200) ≤ 7 := by
  have hπ := Real.pi_lt_d2
  unfold famMovB
  norm_num
  linarith

/-! ### The six counts -/

section Count

variable {L : ℕ} [NeZero L] {a b : ℕ}

/-- ★★★ **The out clock's count up to the event `p`.** The resting clock at the origin and the
out clock `2400 Q k` sites behind on the first axis; the out clock passes the resting clock at the
flow time `1000 Q k`. The pointer reads the out clock. At any reading time within
`1000 Q k/(4600 k)` of `1000 Q k` it has a tick count whose product with the rest tick is within
`6 Q` of `(4/5) · 1000 Q k`. -/
theorem torus_out_passes_rest {Q k : ℕ} (hk : 1 ≤ k) (hQ : 10 ^ 40 * k ^ 8 ≤ Q)
    (hL : L = 65536 * Q * k)
    (e₁ : ((Fin 3 → ZMod L) × (Fin 2 × Fin 2)) × Fin 2 ≃ Fin (a + 1))
    (e₂ : ((Fin 3 → ZMod L) × (Fin 2 × Fin 2)) × Fin 2 ≃ Fin (b + 1)) {t : ℝ}
    (ht1 : 1000 * (Q : ℝ) * k - 1000 * Q * k / (4600 * k) ≤ t)
    (ht2 : t ≤ 1000 * (Q : ℝ) * k + 1000 * Q * k / (4600 * k)) :
    ∃ N : ℕ, IsMeetCount hk hQ hL e₁ e₂ 0 (fastLo Q 0) ![-2400, 0, 0] t N
      ∧ |(N : ℝ) * (2 * Real.pi / (16 / (Q : ℝ))) - 4 / 5 * (1000 * (Q : ℝ) * k)|
          ≤ (6 : ℝ) * Q := by
  have hQ0 : (0 : ℝ) ≤ Q := Nat.cast_nonneg _
  have hQ1 : 1 ≤ Q := by
    have : 1 ≤ 10 ^ 40 * k ^ 8 := Nat.one_le_iff_ne_zero.2 (by positivity)
    omega
  obtain ⟨N, hN, hb⟩ := torus_family_meeting_count (τ := 1000) (D := 870) (W := 4600)
    hk hQ hL e₁ e₂ 0 (fastLo Q 0) 0 (famMom k 0)
    (fun l => by simp) (fun l => famMom_eq_angle hk hQ1 hL 0 l)
    (4 / 5) le_rfl (by norm_num)
    (fun h1 h2 => famMovRate_mem hk h1 h2) (fun i => if i = 0 then -(12 / 5) else 0)
    (rest_out_rel_le hk) (![-2400, 0, 0] : Fin 3 → ℤ) (by norm_num) (by norm_num)
    (fun l => by fin_cases l <;> norm_num)
    (fun l => by fin_cases l <;> norm_num)
    0 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by have := ht1; push_cast at this ⊢; exact this)
    (by have := ht2; push_cast at this ⊢; exact this)
  refine ⟨N, hN, ?_⟩
  have hB := mul_le_mul_of_nonneg_left famMovB_pass hQ0
  rw [sub_self, zero_mul, add_zero] at hb
  push_cast at hb
  linarith

/-- ★★★ **The resting clock's count up to the event `p`.** The out clock at the origin and the
resting clock `2400 Q k` sites ahead on the first axis; the out clock reaches it at the flow time
`1000 Q k`. The pointer reads the resting clock. At any reading time within `1000 Q k/(4600 k)` of
`1000 Q k` it has a tick count whose product with the rest tick is within `7 Q` of `1000 Q k`. -/
theorem torus_rest_passed_by_out {Q k : ℕ} (hk : 1 ≤ k) (hQ : 10 ^ 40 * k ^ 8 ≤ Q)
    (hL : L = 65536 * Q * k)
    (e₁ : ((Fin 3 → ZMod L) × (Fin 2 × Fin 2)) × Fin 2 ≃ Fin (a + 1))
    (e₂ : ((Fin 3 → ZMod L) × (Fin 2 × Fin 2)) × Fin 2 ≃ Fin (b + 1)) {t : ℝ}
    (ht1 : 1000 * (Q : ℝ) * k - 1000 * Q * k / (4600 * k) ≤ t)
    (ht2 : t ≤ 1000 * (Q : ℝ) * k + 1000 * Q * k / (4600 * k)) :
    ∃ N : ℕ, IsMeetCount hk hQ hL e₁ e₂ (fastLo Q 0) 0 ![2400, 0, 0] t N
      ∧ |(N : ℝ) * (2 * Real.pi / (16 / (Q : ℝ))) - 1000 * (Q : ℝ) * k| ≤ (7 : ℝ) * Q := by
  have hQ0 : (0 : ℝ) ≤ Q := Nat.cast_nonneg _
  have hQ1 : 1 ≤ Q := by
    have : 1 ≤ 10 ^ 40 * k ^ 8 := Nat.one_le_iff_ne_zero.2 (by positivity)
    omega
  obtain ⟨N, hN, hb⟩ := torus_family_meeting_count (τ := 1000) (D := 870) (W := 4600)
    hk hQ hL e₁ e₂ (fastLo Q 0) 0 (famMom k 0) 0
    (fun l => famMom_eq_angle hk hQ1 hL 0 l) (fun l => by simp)
    1 (by norm_num) le_rfl
    (fun h1 _ => restRate_mem hk h1) (fun i => if i = 0 then 12 / 5 else 0)
    (out_rest_rel_le hk) (![2400, 0, 0] : Fin 3 → ℤ) (by norm_num) (by norm_num)
    (fun l => by fin_cases l <;> norm_num)
    (fun l => by fin_cases l <;> norm_num)
    0 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by have := ht1; push_cast at this ⊢; exact this)
    (by have := ht2; push_cast at this ⊢; exact this)
  refine ⟨N, hN, ?_⟩
  have hB := mul_le_mul_of_nonneg_left famMovB_pass_rest hQ0
  push_cast at hb
  rw [one_mul] at hb
  linarith

/-- ★★★ **The out clock's count up to the event `q`.** The returning clock at the origin and the
out clock `17088 Q k` sites behind on the first axis; they meet at the flow time `3560 Q k`. The
pointer reads the out clock. At any reading time within `3560 Q k/(35000 k)` of `3560 Q k` it has
a tick count whose product with the rest tick is within `4 Q` of `(4/5) · 3560 Q k`. -/
theorem torus_back_meets_out_late {Q k : ℕ} (hk : 1 ≤ k) (hQ : 10 ^ 40 * k ^ 8 ≤ Q)
    (hL : L = 65536 * Q * k)
    (e₁ : ((Fin 3 → ZMod L) × (Fin 2 × Fin 2)) × Fin 2 ≃ Fin (a + 1))
    (e₂ : ((Fin 3 → ZMod L) × (Fin 2 × Fin 2)) × Fin 2 ≃ Fin (b + 1)) {t : ℝ}
    (ht1 : 3560 * (Q : ℝ) * k - 3560 * Q * k / (35000 * k) ≤ t)
    (ht2 : t ≤ 3560 * (Q : ℝ) * k + 3560 * Q * k / (35000 * k)) :
    ∃ N : ℕ, IsMeetCount hk hQ hL e₁ e₂ (backLo Q) (fastLo Q 0) ![-17088, 0, 0] t N
      ∧ |(N : ℝ) * (2 * Real.pi / (16 / (Q : ℝ))) - 4 / 5 * (3560 * (Q : ℝ) * k)|
          ≤ (4 : ℝ) * Q := by
  have hQ0 : (0 : ℝ) ≤ Q := Nat.cast_nonneg _
  have hQ1 : 1 ≤ Q := by
    have : 1 ≤ 10 ^ 40 * k ^ 8 := Nat.one_le_iff_ne_zero.2 (by positivity)
    omega
  obtain ⟨N, hN, hb⟩ := torus_family_meeting_count (τ := 3560) (D := 6100) (W := 35000)
    hk hQ hL e₁ e₂ (backLo Q) (fastLo Q 0) (backMom k) (famMom k 0)
    (fun l => backMom_eq_angle hk hQ1 hL l) (fun l => famMom_eq_angle hk hQ1 hL 0 l)
    (4 / 5) le_rfl (by norm_num)
    (fun h1 h2 => famMovRate_mem hk h1 h2) (fun i => if i = 0 then -(24 / 5) else 0)
    (back_fwd_rel_le hk) (![-17088, 0, 0] : Fin 3 → ℤ) (by norm_num) (by norm_num)
    (fun l => by fin_cases l <;> norm_num)
    (fun l => by fin_cases l <;> norm_num)
    0 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by have := ht1; push_cast at this ⊢; exact this)
    (by have := ht2; push_cast at this ⊢; exact this)
  refine ⟨N, hN, ?_⟩
  have hB := mul_le_mul_of_nonneg_left famMovB_meet_late hQ0
  rw [sub_self, zero_mul, add_zero] at hb
  push_cast at hb
  linarith

/-- ★★★ **The returning clock's count up to the event `q`.** The out clock at the origin and the
returning clock `17088 Q k` sites ahead on the first axis; they meet at the flow time `3560 Q k`.
The pointer reads the returning clock. At any reading time within `3560 Q k/(35000 k)` of
`3560 Q k` it has a tick count whose product with the rest tick is within `4 Q` of
`(4/5) · 3560 Q k`. -/
theorem torus_out_meets_back_late {Q k : ℕ} (hk : 1 ≤ k) (hQ : 10 ^ 40 * k ^ 8 ≤ Q)
    (hL : L = 65536 * Q * k)
    (e₁ : ((Fin 3 → ZMod L) × (Fin 2 × Fin 2)) × Fin 2 ≃ Fin (a + 1))
    (e₂ : ((Fin 3 → ZMod L) × (Fin 2 × Fin 2)) × Fin 2 ≃ Fin (b + 1)) {t : ℝ}
    (ht1 : 3560 * (Q : ℝ) * k - 3560 * Q * k / (35000 * k) ≤ t)
    (ht2 : t ≤ 3560 * (Q : ℝ) * k + 3560 * Q * k / (35000 * k)) :
    ∃ N : ℕ, IsMeetCount hk hQ hL e₁ e₂ (fastLo Q 0) (backLo Q) ![17088, 0, 0] t N
      ∧ |(N : ℝ) * (2 * Real.pi / (16 / (Q : ℝ))) - 4 / 5 * (3560 * (Q : ℝ) * k)|
          ≤ (4 : ℝ) * Q := by
  have hQ0 : (0 : ℝ) ≤ Q := Nat.cast_nonneg _
  have hQ1 : 1 ≤ Q := by
    have : 1 ≤ 10 ^ 40 * k ^ 8 := Nat.one_le_iff_ne_zero.2 (by positivity)
    omega
  obtain ⟨N, hN, hb⟩ := torus_family_meeting_count (τ := 3560) (D := 6100) (W := 35000)
    hk hQ hL e₁ e₂ (fastLo Q 0) (backLo Q) (famMom k 0) (backMom k)
    (fun l => famMom_eq_angle hk hQ1 hL 0 l) (fun l => backMom_eq_angle hk hQ1 hL l)
    (4 / 5) le_rfl (by norm_num)
    (fun h1 h2 => backRate_mem hk h1 h2) (fun i => if i = 0 then 24 / 5 else 0)
    (fwd_back_rel_le hk) (![17088, 0, 0] : Fin 3 → ℤ) (by norm_num) (by norm_num)
    (fun l => by fin_cases l <;> norm_num)
    (fun l => by fin_cases l <;> norm_num)
    0 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by have := ht1; push_cast at this ⊢; exact this)
    (by have := ht2; push_cast at this ⊢; exact this)
  refine ⟨N, hN, ?_⟩
  have hB := mul_le_mul_of_nonneg_left famMovB_meet_late hQ0
  rw [sub_self, zero_mul, add_zero] at hb
  push_cast at hb
  linarith

/-- ★★★ **The returning clock's count up to the event `s`.** The resting clock at the origin and
the returning clock `14688 Q k` sites ahead on the first axis; it reaches the resting clock at the
flow time `6120 Q k`. The pointer reads the returning clock. At any reading time within
`6120 Q k/(32500 k)` of `6120 Q k` it has a tick count whose product with the rest tick is within
`7 Q` of `(4/5) · 6120 Q k`. -/
theorem torus_back_passes_rest {Q k : ℕ} (hk : 1 ≤ k) (hQ : 10 ^ 40 * k ^ 8 ≤ Q)
    (hL : L = 65536 * Q * k)
    (e₁ : ((Fin 3 → ZMod L) × (Fin 2 × Fin 2)) × Fin 2 ≃ Fin (a + 1))
    (e₂ : ((Fin 3 → ZMod L) × (Fin 2 × Fin 2)) × Fin 2 ≃ Fin (b + 1)) {t : ℝ}
    (ht1 : 6120 * (Q : ℝ) * k - 6120 * Q * k / (32500 * k) ≤ t)
    (ht2 : t ≤ 6120 * (Q : ℝ) * k + 6120 * Q * k / (32500 * k)) :
    ∃ N : ℕ, IsMeetCount hk hQ hL e₁ e₂ 0 (backLo Q) ![14688, 0, 0] t N
      ∧ |(N : ℝ) * (2 * Real.pi / (16 / (Q : ℝ))) - 4 / 5 * (6120 * (Q : ℝ) * k)|
          ≤ (7 : ℝ) * Q := by
  have hQ0 : (0 : ℝ) ≤ Q := Nat.cast_nonneg _
  have hQ1 : 1 ≤ Q := by
    have : 1 ≤ 10 ^ 40 * k ^ 8 := Nat.one_le_iff_ne_zero.2 (by positivity)
    omega
  obtain ⟨N, hN, hb⟩ := torus_family_meeting_count (τ := 6120) (D := 5200) (W := 32500)
    hk hQ hL e₁ e₂ 0 (backLo Q) 0 (backMom k)
    (fun l => by simp) (fun l => backMom_eq_angle hk hQ1 hL l)
    (4 / 5) le_rfl (by norm_num)
    (fun h1 h2 => backRate_mem hk h1 h2) (fun i => if i = 0 then 12 / 5 else 0)
    (rest_back_rel_le hk) (![14688, 0, 0] : Fin 3 → ℤ) (by norm_num) (by norm_num)
    (fun l => by fin_cases l <;> norm_num)
    (fun l => by fin_cases l <;> norm_num)
    0 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by have := ht1; push_cast at this ⊢; exact this)
    (by have := ht2; push_cast at this ⊢; exact this)
  refine ⟨N, hN, ?_⟩
  have hB := mul_le_mul_of_nonneg_left famMovB_return hQ0
  rw [sub_self, zero_mul, add_zero] at hb
  push_cast at hb
  linarith

/-- ★★★ **The resting clock's count up to the event `s`.** The returning clock at the origin and
the resting clock `14688 Q k` sites behind on the first axis; the returning clock reaches it at
the flow time `6120 Q k`. The pointer reads the resting clock. At any reading time within
`6120 Q k/(32500 k)` of `6120 Q k` it has a tick count whose product with the rest tick is within
`7 Q` of `6120 Q k`. -/
theorem torus_rest_passed_by_back {Q k : ℕ} (hk : 1 ≤ k) (hQ : 10 ^ 40 * k ^ 8 ≤ Q)
    (hL : L = 65536 * Q * k)
    (e₁ : ((Fin 3 → ZMod L) × (Fin 2 × Fin 2)) × Fin 2 ≃ Fin (a + 1))
    (e₂ : ((Fin 3 → ZMod L) × (Fin 2 × Fin 2)) × Fin 2 ≃ Fin (b + 1)) {t : ℝ}
    (ht1 : 6120 * (Q : ℝ) * k - 6120 * Q * k / (32500 * k) ≤ t)
    (ht2 : t ≤ 6120 * (Q : ℝ) * k + 6120 * Q * k / (32500 * k)) :
    ∃ N : ℕ, IsMeetCount hk hQ hL e₁ e₂ (backLo Q) 0 ![-14688, 0, 0] t N
      ∧ |(N : ℝ) * (2 * Real.pi / (16 / (Q : ℝ))) - 6120 * (Q : ℝ) * k| ≤ (7 : ℝ) * Q := by
  have hQ0 : (0 : ℝ) ≤ Q := Nat.cast_nonneg _
  have hQ1 : 1 ≤ Q := by
    have : 1 ≤ 10 ^ 40 * k ^ 8 := Nat.one_le_iff_ne_zero.2 (by positivity)
    omega
  obtain ⟨N, hN, hb⟩ := torus_family_meeting_count (τ := 6120) (D := 5200) (W := 32500)
    hk hQ hL e₁ e₂ (backLo Q) 0 (backMom k) 0
    (fun l => backMom_eq_angle hk hQ1 hL l) (fun l => by simp)
    1 (by norm_num) le_rfl
    (fun h1 _ => restRate_mem hk h1) (fun i => if i = 0 then -(12 / 5) else 0)
    (back_rest_rel_le hk) (![-14688, 0, 0] : Fin 3 → ℤ) (by norm_num) (by norm_num)
    (fun l => by fin_cases l <;> norm_num)
    (fun l => by fin_cases l <;> norm_num)
    0 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by have := ht1; push_cast at this ⊢; exact this)
    (by have := ht2; push_cast at this ⊢; exact this)
  refine ⟨N, hN, ?_⟩
  have hB := mul_le_mul_of_nonneg_left famMovB_return_rest hQ0
  push_cast at hb
  rw [one_mul] at hb
  linarith

end Count

end CSD.RecordLayer
