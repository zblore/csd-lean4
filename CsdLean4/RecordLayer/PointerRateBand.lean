/-
Copyright (c) 2026 Zayn Blore. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zayn Blore
-/
module

public import CsdLean4.RecordLayer.CausalRecordNetworkOpen
public import CsdLean4.RecordLayer.UnifiedDiracClockTicks

/-!
# No pointer of one strength reads clocks of every rate

**Category:** 7-SigmaLayer (the record layer). BACKLOG #447, RS10, tasks 2, 5, 8 and 14, owed
item (d) of block (24). No new assumption; about pointer histories, with no carrier.

`torus_family_device_count_band` (UD-443) reads a clock of rate `r` with a pointer whose
strength is fitted to `r`. The question left was whether one strength could serve all rates.
**It cannot.** With the linear coupling the pointer's displacement is `A (1 − cos R t)` with
the amplitude `A = c/r` inversely proportional to the clock's rate, `c` the amplitude at the
rest rate. A pointer whose full swing `2A` does not reach the displayed arc never ticks. A
pointer whose full swing passes a whole turn comes through the ready arc again near the top of
each swing and through the displayed arc again on the way down: it ticks at least twice in
every turn of the levels' phase. For every `c` one of the two happens at some rate in `(0, 1]`.

* ★★ `hasTicks_two_per_turn` — a history that rests at every whole turn of a phase, displays
  at `φ₁`, rests at `φ₂` and displays at `2π − φ₁`, `0 < φ₁ < φ₂ ≤ π`, has `2n` ticks by `n`
  turns;
* ★★ `pointer_no_ticks_of_small_swing` — **a full swing that ends at or below a third of a
  turn gives the count `0`**;
* ★★★ `pointer_double_ticks_of_wrap` — **a full swing that passes a whole turn gives at least
  `2n` ticks by `n` turns of the phase, so any count is at least twice the phase's**;
* ★★★ `no_pointer_serves_all_rates` — **for every amplitude `c > 0` at the rest rate and every
  ready start there is a rate `r ∈ (0, 1]` at which the pointer of amplitude `c/r` either never
  ticks or ticks at least twice a turn.**

## Exact scope

* **An exact pointer.** The displacement is `A (1 − cos R t)` with no error: the linear
  coupling's swing on the fibre where the profiles vanish, from a clock whose reading is an
  exact sine. The tails' and the alignment's errors of the lattice runs are not in these
  statements.
* **The linear coupling's swing only.** Another response law gives another profile; the
  amplitude's dependence `c/r` on the rate is the linear law's.
* **Rates in `(0, 1]` are a clock's possible rates** (`r = μ/E`); the rate found is `1` or `c`.
  It is not shown that the lattice has a clock at that rate with a window for every `Q`.
* **The band a single strength does serve** is where `1/3 < r₀ + 2c/r ≤ 5/6` holds with the
  thresholds' margins: a factor of at most `5/2` in the rate. UD-426 and
  `torus_family_meeting_count` use `[3/4, 1]`.
* **The arcs are the library's**: ready `(0, 1/6]`, displayed `(1/3, 5/6]`.

References: `specs/future-work.md` (records to spacetime); `specs/BACKLOG.md` #447;
`specs/unified-record-spacetime-plan.md` (UD-328, UD-426, UD-443, UD-452);
`RecordLayer/UnifiedDiracClockTicks.lean` (`HasTicks`, `IsTickCount`,
`pshift_mem_readyArc_iff`, `pshift_mem_displayArc_iff`);
`RecordLayer/CausalRecordNetworkOpen.lean` (`isTickCount_zero_of_not_disp`);
`RecordLayer/FamilyDeviceBand.lean` (`torus_family_device_count_band`).
-/

@[expose] public section

noncomputable section

open CSD.CV CSD.LF4 Set

namespace CSD.RecordLayer

/-! ### Two ticks in every turn -/

section Abstract

variable {X : Type*} {rest disp : Set X} {γ : ℝ → X}

/-- ★★ **Two ticks in every turn.** A history that rests at every whole turn of the phase
`R t`, displays at the phase `φ₁` of each turn, rests at `φ₂` and displays at `2π − φ₁`, with
`0 < φ₁ < φ₂ ≤ π`, has `2n` ticks once the phase has made `n` turns. -/
theorem hasTicks_two_per_turn {R T φ₁ φ₂ : ℝ} (hR : 0 < R) (h1 : 0 < φ₁) (h12 : φ₁ < φ₂)
    (h2 : φ₂ ≤ Real.pi)
    (hr0 : ∀ i : ℕ, γ (((i : ℝ) * (2 * Real.pi) + 0) / R) ∈ rest)
    (hd1 : ∀ i : ℕ, γ (((i : ℝ) * (2 * Real.pi) + φ₁) / R) ∈ disp)
    (hr2 : ∀ i : ℕ, γ (((i : ℝ) * (2 * Real.pi) + φ₂) / R) ∈ rest)
    (hd2 : ∀ i : ℕ, γ (((i : ℝ) * (2 * Real.pi) + (2 * Real.pi - φ₁)) / R) ∈ disp)
    {n : ℕ} (hn : (n : ℝ) * (2 * Real.pi) ≤ R * T) : HasTicks rest disp γ T (2 * n) := by
  have hπ := Real.pi_pos
  have hT : ∀ (i : ℕ) (x : ℝ), i < n → x ≤ 2 * Real.pi →
      ((i : ℝ) * (2 * Real.pi) + x) / R ≤ T := fun i x hi hx => by
    rw [div_le_iff₀ hR]
    have hin : (i : ℝ) + 1 ≤ n := by exact_mod_cast hi
    have := mul_le_mul_of_nonneg_right hin (by positivity : (0 : ℝ) ≤ 2 * Real.pi)
    nlinarith
  have hpos : ∀ (i : ℕ) (x : ℝ), 0 ≤ x → 0 ≤ ((i : ℝ) * (2 * Real.pi) + x) / R :=
    fun i x hx => by positivity
  have hlt : ∀ (i : ℕ) (x y : ℝ), x < y →
      ((i : ℝ) * (2 * Real.pi) + x) / R < ((i : ℝ) * (2 * Real.pi) + y) / R :=
    fun i x y hxy => div_lt_div_of_pos_right (by linarith) hR
  refine ⟨fun j => (((j / 2 : ℕ) : ℝ) * (2 * Real.pi) + if j % 2 = 0 then 0 else φ₂) / R,
    fun j => (((j / 2 : ℕ) : ℝ) * (2 * Real.pi)
      + if j % 2 = 0 then φ₁ else 2 * Real.pi - φ₁) / R, fun j hj => ?_, fun j hj => ?_⟩
  · obtain ⟨i, rfl | rfl⟩ := Nat.even_or_odd' j
    · have e1 : 2 * i / 2 = i := by omega
      have e2 : 2 * i % 2 = 0 := by omega
      have hi : i < n := by omega
      simp only [e1, e2, ↓reduceIte]
      exact ⟨hpos i 0 le_rfl, hlt i 0 φ₁ h1, hT i φ₁ hi (by linarith), hr0 i, hd1 i⟩
    · have e1 : (2 * i + 1) / 2 = i := by omega
      have e2 : (2 * i + 1) % 2 = 1 := by omega
      have hi : i < n := by omega
      simp only [e1, e2, one_ne_zero, ↓reduceIte]
      exact ⟨hpos i φ₂ (by linarith), hlt i φ₂ (2 * Real.pi - φ₁) (by linarith),
        hT i (2 * Real.pi - φ₁) hi (by linarith), hr2 i, hd2 i⟩
  · obtain ⟨i, rfl | rfl⟩ := Nat.even_or_odd' j
    · have e1 : 2 * i / 2 = i := by omega
      have e2 : 2 * i % 2 = 0 := by omega
      have e3 : (2 * i + 1) / 2 = i := by omega
      have e4 : (2 * i + 1) % 2 = 1 := by omega
      simp only [e1, e2, e3, e4, one_ne_zero, ↓reduceIte]
      exact hlt i φ₁ φ₂ h12
    · have e1 : (2 * i + 1) / 2 = i := by omega
      have e2 : (2 * i + 1) % 2 = 1 := by omega
      have e3 : (2 * i + 1 + 1) / 2 = i + 1 := by omega
      have e4 : (2 * i + 1 + 1) % 2 = 0 := by omega
      simp only [e1, e2, e3, e4, one_ne_zero, ↓reduceIte]
      rw [div_lt_div_iff_of_pos_right hR]
      push_cast
      linarith

end Abstract

/-! ### A pointer that swings as `A (1 − cos R t)` -/

section Pointer

variable {Y : Type*} {γ : ℝ → Y × KTorus} {q : KTorus}

/-- ★★ **A swing that does not reach the displayed arc gives no tick.** A pointer started in
the ready arc and displaced by `A (1 − cos R t)`, `A ≥ 0`, whose full swing `2A` ends at or
below a third of a turn: its tick count at every `T ≥ 0` is `0`. -/
theorem pointer_no_ticks_of_small_swing {A R T : ℝ} (hA : 0 ≤ A) (hq : q ∈ readyArc 2)
    (hlow : rep q.1 + 2 * A ≤ 1 / 3)
    (hγ : ∀ t, 0 ≤ t → (γ t).2 = pshift (A * (1 - Real.cos (R * t))) q) :
    IsTickCount {x : Y × KTorus | x.2 ∈ readyArc 2} {x : Y × KTorus | x.2 ∈ displayArc}
      γ T 0 := by
  have hr : rep q.1 ∈ Ioc (0 : ℝ) (shearWidth 2) := hq
  refine isTickCount_zero_of_not_disp fun u hu0 _ hd => ?_
  have hd' : (γ u).2 ∈ displayArc := hd
  have hc1 := Real.cos_le_one (R * u)
  have hc2 := Real.neg_one_le_cos (R * u)
  have h0 : 0 ≤ A * (1 - Real.cos (R * u)) := mul_nonneg hA (by linarith)
  have h2 : A * (1 - Real.cos (R * u)) ≤ A * 2 := mul_le_mul_of_nonneg_left (by linarith) hA
  rw [hγ u hu0, pshift_mem_displayArc_iff (by linarith [hr.1]) (by linarith)] at hd'
  linarith

/-- ★★★ **A swing that passes a whole turn ticks at least twice a turn.** A pointer started
in the ready arc and displaced by `A (1 − cos R t)`, whose full swing carries it past a whole
turn (`rep + 2A > 1`): once the phase `R T` has made `n` turns it has `2n` ticks, and any tick
count at `T` is at least `2n`, twice the phase's. -/
theorem pointer_double_ticks_of_wrap {A R T : ℝ} (hR : 0 < R) (hq : q ∈ readyArc 2)
    (hwrap : 1 < rep q.1 + 2 * A)
    (hγ : ∀ t, 0 ≤ t → (γ t).2 = pshift (A * (1 - Real.cos (R * t))) q) {n : ℕ}
    (hn : (n : ℝ) * (2 * Real.pi) ≤ R * T) :
    HasTicks {x : Y × KTorus | x.2 ∈ readyArc 2} {x : Y × KTorus | x.2 ∈ displayArc} γ T
        (2 * n)
      ∧ ∀ N : ℕ, IsTickCount {x : Y × KTorus | x.2 ∈ readyArc 2}
          {x : Y × KTorus | x.2 ∈ displayArc} γ T N → 2 * n ≤ N := by
  have hπ := Real.pi_pos
  have hr : rep q.1 ∈ Ioc (0 : ℝ) (shearWidth 2) := hq
  rw [shearWidth_two] at hr
  obtain ⟨hr0, hr6⟩ := hr
  have hA : 0 < A := by linarith
  set ε : ℝ := min (1 / 6) (rep q.1 + 2 * A - 1) with hε
  have hε0 : 0 < ε := lt_min (by norm_num) (by linarith)
  have hε6 : ε ≤ 1 / 6 := min_le_left _ _
  have hεA : ε ≤ rep q.1 + 2 * A - 1 := min_le_right _ _
  set c₁ : ℝ := 1 - (1 / 2 - rep q.1) / A with hc₁
  set c₂ : ℝ := 1 - (1 + ε - rep q.1) / A with hc₂
  have e₁ : A * (1 - c₁) = 1 / 2 - rep q.1 := by
    rw [hc₁]
    field_simp
    ring
  have e₂ : A * (1 - c₂) = 1 + ε - rep q.1 := by
    rw [hc₂]
    field_simp
    ring
  have hc1lt : c₁ < 1 := by
    have : 0 < (1 / 2 - rep q.1) / A := div_pos (by linarith) hA
    rw [hc₁]
    linarith
  have hc21 : c₂ < c₁ := by
    rw [hc₁, hc₂]
    have : (1 / 2 - rep q.1) / A < (1 + ε - rep q.1) / A :=
      div_lt_div_of_pos_right (by linarith) hA
    linarith
  have hc2ge : -1 ≤ c₂ := by
    have : (1 + ε - rep q.1) / A ≤ 2 := by
      rw [div_le_iff₀ hA]
      linarith
    rw [hc₂]
    linarith
  have hcos₁ : Real.cos (Real.arccos c₁) = c₁ :=
    Real.cos_arccos (by linarith) hc1lt.le
  have hcos₂ : Real.cos (Real.arccos c₂) = c₂ :=
    Real.cos_arccos hc2ge (by linarith)
  have hφ1 : 0 < Real.arccos c₁ := Real.arccos_pos.2 hc1lt
  have hφ12 : Real.arccos c₁ < Real.arccos c₂ :=
    Real.arccos_lt_arccos hc2ge hc21 hc1lt.le
  have hφ2 : Real.arccos c₂ ≤ Real.pi := Real.arccos_le_pi _
  have ht0 : ∀ (i : ℕ) (x : ℝ), 0 ≤ x → 0 ≤ ((i : ℝ) * (2 * Real.pi) + x) / R :=
    fun i x hx => by positivity
  have hcosat : ∀ (i : ℕ) (x : ℝ),
      Real.cos (R * (((i : ℝ) * (2 * Real.pi) + x) / R)) = Real.cos x := fun i x => by
    rw [mul_div_cancel₀ _ hR.ne', add_comm]
    exact Real.cos_add_nat_mul_two_pi x i
  have hdisp : pshift (1 / 2 - rep q.1) q ∈ displayArc := by
    rw [pshift_mem_displayArc_iff (by linarith) (by linarith)]
    linarith
  have hrest : pshift (1 + ε - rep q.1) q ∈ readyArc 2 := by
    have e : pshift (1 + ε - rep q.1) q = pshift (ε - rep q.1) q := by
      rw [show 1 + ε - rep q.1 = 1 + (ε - rep q.1) by ring, ← pshift_add, pshift_one]
    rw [e, pshift_mem_readyArc_iff (by linarith) (by linarith)]
    linarith
  have hticks := hasTicks_two_per_turn (rest := {x : Y × KTorus | x.2 ∈ readyArc 2})
    (disp := {x : Y × KTorus | x.2 ∈ displayArc}) (γ := γ) hR hφ1 hφ12 hφ2
    (fun i => by
      show (γ _).2 ∈ readyArc 2
      rw [hγ _ (ht0 i 0 le_rfl), hcosat, Real.cos_zero, sub_self, mul_zero, pshift_zero]
      exact hq)
    (fun i => by
      show (γ _).2 ∈ displayArc
      rw [hγ _ (ht0 i _ hφ1.le), hcosat, hcos₁, e₁]
      exact hdisp)
    (fun i => by
      show (γ _).2 ∈ readyArc 2
      rw [hγ _ (ht0 i _ (hφ1.le.trans hφ12.le)), hcosat, hcos₂, e₂]
      exact hrest)
    (fun i => by
      show (γ _).2 ∈ displayArc
      rw [hγ _ (ht0 i _ (by linarith)), hcosat, Real.cos_two_pi_sub, hcos₁, e₁]
      exact hdisp)
    hn
  refine ⟨hticks, fun N hN => ?_⟩
  by_contra hlt
  rw [not_le] at hlt
  exact hN.2 (hticks.mono_count (by omega))

/-- ★★★ **No pointer of one strength reads clocks of every rate.** Let `c > 0` be the
amplitude of the pointer's swing for a clock at its rest rate, so that for a clock of rate `r`
the swing is `(c/r)(1 − cos R t)`, and let the pointer start in the ready arc. There is a rate
`r ∈ (0, 1]` at which every such history either has the tick count `0` at every time, or has
at least `2n` ticks whenever the phase has made `n` turns. -/
theorem no_pointer_serves_all_rates {c : ℝ} (hc : 0 < c) (hq : q ∈ readyArc 2) :
    ∃ r : ℝ, 0 < r ∧ r ≤ 1 ∧ ∀ (γ : ℝ → Y × KTorus) (R : ℝ), 0 < R →
      (∀ t, 0 ≤ t → (γ t).2 = pshift (c / r * (1 - Real.cos (R * t))) q) →
      (∀ T, IsTickCount {x : Y × KTorus | x.2 ∈ readyArc 2}
          {x : Y × KTorus | x.2 ∈ displayArc} γ T 0)
        ∨ ∀ (T : ℝ) (n : ℕ), (n : ℝ) * (2 * Real.pi) ≤ R * T →
            HasTicks {x : Y × KTorus | x.2 ∈ readyArc 2}
              {x : Y × KTorus | x.2 ∈ displayArc} γ T (2 * n) := by
  have hr : rep q.1 ∈ Ioc (0 : ℝ) (shearWidth 2) := hq
  rw [shearWidth_two] at hr
  by_cases h : rep q.1 + 2 * c ≤ 1 / 3
  · refine ⟨1, one_pos, le_rfl, fun γ R _ hγ => Or.inl fun T => ?_⟩
    rw [div_one] at hγ
    exact pointer_no_ticks_of_small_swing hc.le hq h hγ
  · rw [not_le] at h
    by_cases h2 : 1 < rep q.1 + 2 * c
    · refine ⟨1, one_pos, le_rfl, fun γ R hR hγ => Or.inr fun T n hn => ?_⟩
      rw [div_one] at hγ
      exact (pointer_double_ticks_of_wrap hR hq h2 hγ hn).1
    · rw [not_lt] at h2
      refine ⟨c, hc, by linarith [hr.1], fun γ R hR hγ => Or.inr fun T n hn => ?_⟩
      rw [div_self hc.ne'] at hγ
      exact (pointer_double_ticks_of_wrap hR hq (by linarith [hr.1]) hγ hn).1

end Pointer

end CSD.RecordLayer

end
