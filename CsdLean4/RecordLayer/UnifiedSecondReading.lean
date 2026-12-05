/-
Copyright (c) 2026 Zayn Blore. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zayn Blore
-/
module

public import CsdLean4.RecordLayer.UnifiedTwoRelays

/-!
# A second reading of one pointer

**Category:** 7-SigmaLayer (the record layer). BACKLOG #443 (obligations UO-27 and UO-30;
assumption UA-18 (e′); link L1 of the skeleton for a second event,
`specs/unified-record-spacetime-plan.md` §9.1; criteria 4 and 5 of §9.6).

By UA-18 (e) a reading is the number of tick records in a gated pointer's first open
period, and ticks written later belong to no reading. A run with two events at one clock
needs a second reading. UA-18 (e′) admits it: the count of the same pointer in the window
after its gate has closed a second time. Nothing is added to the arena. The pointer's gate
closes when the messenger arrives, reopens when it leaves, and closes when it arrives
again; the pointer ticks in the two open periods.

While the gate is shut the clock runs on and the pointer does not follow it, so after the
gate reopens the pointer swings about a lowered centre: its displacement is
`(1/4)(1 − cos R t) − c`, `c` the part of the swing it missed (BACKLOG ~~#398~~). Its ticks
in the second open period are counted by `offset_swing_count` when `1/12 − c` is in one of
the two bands of ~~#398~~, which holds when the gate was shut for a short part of a period.

* `next_pointer_count` — a pointer with a count `N_s` at `s`, a transition, an offset swing
  on `[t_b, t₃]`, a transition and a stop: at every flow time of the stop it has a count `N`
  with `N_s ≤ N` and `|2π (N − N_s) − R (t₃ − t_b)| ≤ 2π (3 v ((t_b − s) + (t₄ − t₃)) + 7)`;
* ★★★ `IsGatedHistory.exists_second_count` — **a gated pointer whose gate reopens and closes
  again has two readings in one run**: counts `N₁` in the first window and `N₂` in the
  second, `N₁ ≤ N₂`, `2π N₁` within the gated error of `R t_a`, and `2π (N₂ − N₁)` within a
  stated error of `R (t₃ − t_b')`, the clock's phase over the second open period;
* ★★ `IsGatedHistory.second_count_lt` — if that phase exceeds the error the two counts
  differ, and the smaller is the earlier reading (`readings_order_iff`).

## Honest scope

⚠️ **Pointer histories, not a run.** The hypotheses are on the displacement `D` of one
pointer: where it swings, where it stops. That the relay pointer of the walled chain has
such a history needs the messenger's second arrival at the far clock and its second
departure, with the weights of `flat_gate_open` and `flat_gate_closed` at the later times.
None of that is proved. No run of the corpus is shown to have a second reading.

⚠️ **The second reading is the clock's phase over the two open periods.** `2π N₂` is near
`R (t_a + (t₃ − t_b'))`: the time of the second closing less the time from the first
closing to the reopening. To make it a time of the second event, that dwell has to be
bounded or read. It is not here.

⚠️ **The band is a hypothesis.** `1/12 − c` in one of the two bands; in the dead band
between them the pointer does not tick however long the gate is open
(`offset_swing_dead`). For a gate shut for a short part of a period `c` is small and the
first band holds; that is not proved for any gate.

⚠️ **One clock.** The moving clock's second radar pair needs second readings of its
emission and return pointers, which have other histories (`IsAwayHistory`); not treated.

Assumption: UA-18 (e′), written for this file.

References: `specs/BACKLOG.md` #443, ~~#394~~, ~~#398~~, ~~#399~~, ~~#402~~;
`specs/unified-record-spacetime-plan.md` (UA-18 (d), (e), (e′), UO-27, UO-30, UD-163,
UD-310); `RecordLayer/UnifiedRadarSkeleton.lean` (`IsGatedHistory`,
`IsGatedHistory.exists_count`, `IsAwayHistory`); `RecordLayer/UnifiedReturnReading.lean`
(`count_after_transition`, `away_pointer_count`); `RecordLayer/UnifiedWindowSwing.lean`
(`offset_swing_count`, `offset_swing_dead`); `RecordLayer/UnifiedTwoRelays.lean`
(`IsTickCount.mono`, `readings_order_iff`); `specs/future-work.md`.
-/

@[expose] public section

noncomputable section

open CSD.LF4 Set

namespace CSD.RecordLayer

/-- **The next count of a pointer.** A last pointer with a count `N_s` at `s ≥ 0` whose
displacement changes at speed at most `v` on `[s, t_b]` and on `[t₃, t₄]`, is within
`η < 1/12` of `(1/4)(1 − cos R t) − c` on `[t_b, t₃]` with the lower turning point in one of
the two bands of #398, and changes by at most a sixth of a turn inside `[t₄, t₅]`. At every
flow time of `[t₄, t₅]` it has a count `N ≥ N_s` with
`|2π (N − N_s) − R (t₃ − t_b)| ≤ 2π (3 v ((t_b − s) + (t₄ − t₃)) + 7)`. -/
theorem next_pointer_count {Y : Type*} {γ : ℝ → Y × KTorus} {q : KTorus} {D : ℝ → ℝ}
    {R c v η s tb t3 t4 t5 : ℝ} (hR : 0 < R) (hs : 0 ≤ s) (hsb : s ≤ tb) (hb3 : tb ≤ t3)
    (h34 : t3 ≤ t4) (h45 : t4 ≤ t5)
    (hγ : ∀ t, s ≤ t → t ≤ t5 → (γ t).2 = pshift (D t) q)
    (hmid1 : ∀ a b, s ≤ a → a ≤ b → b ≤ tb → |D b - D a| ≤ v * (b - a)) (hη : 0 ≤ η)
    (hη1 : η < 1 / 12)
    (hopen : ∀ t, tb ≤ t → t ≤ t3 → |D t - (1 / 4 * (1 - Real.cos (R * t)) - c)| ≤ η)
    (hband : (-1 / 6 + η < rep q.1 - c ∧ rep q.1 - c ≤ 1 / 6 - η)
      ∨ (-1 / 2 + η < rep q.1 - c ∧ rep q.1 - c < -1 / 6 - η))
    (hmid2 : ∀ a b, t3 ≤ a → a ≤ b → b ≤ t4 → |D b - D a| ≤ v * (b - a))
    (hclosed1 : ∀ a b, t4 ≤ a → a ≤ b → b ≤ t5 → |D b - D a| ≤ 1 / 6) {Ns : ℕ}
    (hNs : IsTickCount {x : Y × KTorus | x.2 ∈ readyArc 2}
      {x : Y × KTorus | x.2 ∈ displayArc} γ s Ns) :
    ∀ t, t4 ≤ t → t ≤ t5 →
      ∃ N : ℕ, IsTickCount {x : Y × KTorus | x.2 ∈ readyArc 2}
          {x : Y × KTorus | x.2 ∈ displayArc} γ t N
        ∧ Ns ≤ N
        ∧ |((N : ℝ) - Ns) * (2 * Real.pi) - R * (t3 - tb)|
            ≤ 2 * Real.pi * (3 * v * ((tb - s) + (t4 - t3)) + 7) := by
  have hπ := Real.pi_pos
  have h0b : 0 ≤ tb := hs.trans hsb
  -- the count at `t_b`
  obtain ⟨Nb, hNb, hsNb, hNb', -⟩ := count_after_transition (γ := γ) (D := D) (v := v) hsb
    (le_refl tb) (fun t h1 h2 => hγ t h1 (h2.trans (hb3.trans (h34.trans h45))))
    hmid1 (fun a b h1 h2 h3 => by
      have e : b = a := le_antisymm (h3.trans h1) h2
      rw [e, sub_self, abs_zero]
      norm_num) hNs
  -- the count at `t₃`
  obtain ⟨N3, hN3, hN3'⟩ := offset_swing_count (γ := γ) (D := D) hR hη hη1 h0b hb3
    (fun t h1 h2 => hγ t (hsb.trans h1) (h2.trans (h34.trans h45))) hopen hband hNb
  -- the counts after `t₃`
  obtain ⟨N4, hN4, hN34, hN4', hwin⟩ := count_after_transition (γ := γ) (D := D) (v := v) h34
    h45 (fun t h1 h2 => hγ t ((hsb.trans hb3).trans h1) h2) hmid2 hclosed1 hN3
  intro t h4t ht5
  obtain ⟨N, hN, hN4N, hNN4⟩ := hwin t h4t ht5
  have hb3N : Nb ≤ N3 := IsTickCount.mono hb3 hNb hN3
  refine ⟨N, hN, hsNb.trans (hb3N.trans (hN34.trans hN4N)), ?_⟩
  have c1 : (N4 : ℝ) ≤ N := by exact_mod_cast hN4N
  have c2 : (N : ℝ) ≤ N4 + 1 := by exact_mod_cast hNN4
  have c3 : (N3 : ℝ) ≤ N4 := by exact_mod_cast hN34
  have c4 : (Ns : ℝ) ≤ Nb := by exact_mod_cast hsNb
  have hs3 := abs_le.1 hN3'
  have hp : (0 : ℝ) ≤ 2 * Real.pi := by linarith only [hπ]
  have m1 := mul_le_mul_of_nonneg_right c1 hp
  have m2 := mul_le_mul_of_nonneg_right c2 hp
  have m3 := mul_le_mul_of_nonneg_right c3 hp
  have m4 := mul_le_mul_of_nonneg_right hN4' hp
  have m5 := mul_le_mul_of_nonneg_right c4 hp
  have m6 := mul_le_mul_of_nonneg_right hNb' hp
  rw [abs_le]
  constructor
  · linarith only [hs3.1, m1, m2, m3, m4, m5, m6, hπ]
  · linarith only [hs3.2, m1, m2, m3, m4, m5, m6, hπ]

/-- ★★★ **Two readings of one gated pointer in one run** (UA-18 (e′)). A pointer read through
the projection `π`, started at `1/12`, with a gated history that closes at `t_a` and is read
in `[t_b, t_c]`. Suppose that after `t_c` its displacement changes at speed at most `v'` up
to `t_b'`, is within `η < 1/12` of `(1/4)(1 − cos R t) − c` on `[t_b', t₃]` with `1/12 − c`
in one of the two bands of #398, changes at speed at most `v'` on `[t₃, t₄]`, and by at most
a sixth of a turn inside `[t₄, t₅]`. Then for every flow time `t₁` of the first window and
`t₂` of the second, the pointer has counts `N₁ ≤ N₂` there, with

`|2π N₁ − R t_a| ≤ 2π (3 v (t_b − t_a) + 7/2)` and
`|2π (N₂ − N₁) − R (t₃ − t_b')| ≤ 4π (3 v (t_b − t_a) + 7/2)
  + 2π (3 v' ((t_b' − t_c) + (t₄ − t₃)) + 7)`. -/
theorem IsGatedHistory.exists_second_count {X : Type*} {π : X → KTorus} {γ : ℝ → X}
    {q : KTorus} {D : ℝ → ℝ} {R δ v ta tb tc : ℝ} (h : IsGatedHistory D R δ v ta tb tc)
    (hq : rep q.1 = 1 / 12) {c v' η tb' t3 t4 t5 : ℝ} (hcb : tc ≤ tb') (hb3 : tb' ≤ t3)
    (h34 : t3 ≤ t4) (h45 : t4 ≤ t5)
    (hγ : ∀ t, 0 ≤ t → t ≤ t5 → π (γ t) = pshift (D t) q)
    (hmid1 : ∀ a b, tc ≤ a → a ≤ b → b ≤ tb' → |D b - D a| ≤ v' * (b - a)) (hη : 0 ≤ η)
    (hη1 : η < 1 / 12)
    (hopen : ∀ t, tb' ≤ t → t ≤ t3 → |D t - (1 / 4 * (1 - Real.cos (R * t)) - c)| ≤ η)
    (hband : (-1 / 6 + η < 1 / 12 - c ∧ 1 / 12 - c ≤ 1 / 6 - η)
      ∨ (-1 / 2 + η < 1 / 12 - c ∧ 1 / 12 - c < -1 / 6 - η))
    (hmid2 : ∀ a b, t3 ≤ a → a ≤ b → b ≤ t4 → |D b - D a| ≤ v' * (b - a))
    (hclosed1 : ∀ a b, t4 ≤ a → a ≤ b → b ≤ t5 → |D b - D a| ≤ 1 / 6) :
    ∀ t₁, tb ≤ t₁ → t₁ ≤ tc → ∀ t₂, t4 ≤ t₂ → t₂ ≤ t5 →
      ∃ N₁ N₂ : ℕ,
        IsTickCount {x : X | π x ∈ readyArc 2} {x : X | π x ∈ displayArc} γ t₁ N₁
        ∧ IsTickCount {x : X | π x ∈ readyArc 2} {x : X | π x ∈ displayArc} γ t₂ N₂
        ∧ N₁ ≤ N₂
        ∧ |(N₁ : ℝ) * (2 * Real.pi) - R * ta| ≤ 2 * Real.pi * (3 * v * (tb - ta) + 7 / 2)
        ∧ |((N₂ : ℝ) - N₁) * (2 * Real.pi) - R * (t3 - tb')|
            ≤ 2 * (2 * Real.pi * (3 * v * (tb - ta) + 7 / 2))
              + 2 * Real.pi * (3 * v' * ((tb' - tc) + (t4 - t3)) + 7) := by
  intro t₁ hb1 h1c t₂ h42 h25
  have h0c : 0 ≤ tc := h.ta_nonneg.trans (h.ta_le.trans h.tb_le)
  have hc5 : tc ≤ t5 := hcb.trans (hb3.trans (h34.trans h45))
  have hγc : ∀ t, 0 ≤ t → t ≤ tc → π (γ t) = pshift (D t) q :=
    fun t h1 h2 => hγ t h1 (h2.trans hc5)
  obtain ⟨N₁, hN₁, e₁⟩ := h.exists_count hq hγc t₁ hb1 h1c
  obtain ⟨Nc, hNc, ec⟩ := h.exists_count hq hγc tc h.tb_le le_rfl
  obtain ⟨N₂, hN₂, hle, e₂⟩ := next_pointer_count (Y := Unit)
    (γ := fun t => ((), π (γ t))) (q := q) (D := D) h.rate_pos h0c hcb hb3 h34 h45
    (fun t h1 h2 => hγ t (h0c.trans h1) h2) hmid1 hη hη1 hopen (by rw [hq]; exact hband)
    hmid2 hclosed1 hNc t₂ h42 h25
  have h1c' : N₁ ≤ Nc := IsTickCount.mono h1c hN₁ hNc
  refine ⟨N₁, N₂, hN₁, hN₂, h1c'.trans hle, e₁, ?_⟩
  have a1 := abs_le.1 e₁
  have ac := abs_le.1 ec
  have a2 := abs_le.1 e₂
  rw [abs_le]
  constructor
  · linarith only [a1.1, a1.2, ac.1, ac.2, a2.1]
  · linarith only [a1.1, a1.2, ac.1, ac.2, a2.2]

/-- ★★ **The two readings differ when the clock has turned between them**, and then the
smaller count is the earlier reading. In `IsGatedHistory.exists_second_count`: if the phase
`R (t₃ − t_b')` of the second open period exceeds `2π (3 v' ((t_b' − t_c) + (t₄ − t₃)) + 7)`,
any count at `t_c` is below any count in the second window. -/
theorem IsGatedHistory.second_count_lt {X : Type*} {π : X → KTorus} {γ : ℝ → X}
    {q : KTorus} {D : ℝ → ℝ} {R δ v ta tb tc : ℝ} (h : IsGatedHistory D R δ v ta tb tc)
    {c v' η tb' t3 t4 t5 : ℝ} (hcb : tc ≤ tb') (hb3 : tb' ≤ t3)
    (h34 : t3 ≤ t4) (h45 : t4 ≤ t5)
    (hγ : ∀ t, 0 ≤ t → t ≤ t5 → π (γ t) = pshift (D t) q)
    (hmid1 : ∀ a b, tc ≤ a → a ≤ b → b ≤ tb' → |D b - D a| ≤ v' * (b - a)) (hη : 0 ≤ η)
    (hη1 : η < 1 / 12)
    (hopen : ∀ t, tb' ≤ t → t ≤ t3 → |D t - (1 / 4 * (1 - Real.cos (R * t)) - c)| ≤ η)
    (hband : (-1 / 6 + η < rep q.1 - c ∧ rep q.1 - c ≤ 1 / 6 - η)
      ∨ (-1 / 2 + η < rep q.1 - c ∧ rep q.1 - c < -1 / 6 - η))
    (hmid2 : ∀ a b, t3 ≤ a → a ≤ b → b ≤ t4 → |D b - D a| ≤ v' * (b - a))
    (hclosed1 : ∀ a b, t4 ≤ a → a ≤ b → b ≤ t5 → |D b - D a| ≤ 1 / 6)
    (hturn : 2 * Real.pi * (3 * v' * ((tb' - tc) + (t4 - t3)) + 7) < R * (t3 - tb'))
    {Nc : ℕ} (hNc : IsTickCount {x : X | π x ∈ readyArc 2} {x : X | π x ∈ displayArc} γ tc Nc)
    {t₂ : ℝ} (h42 : t4 ≤ t₂) (h25 : t₂ ≤ t5) {N₂ : ℕ}
    (hN₂ : IsTickCount {x : X | π x ∈ readyArc 2} {x : X | π x ∈ displayArc} γ t₂ N₂) :
    Nc < N₂ := by
  have h0c : 0 ≤ tc := h.ta_nonneg.trans (h.ta_le.trans h.tb_le)
  obtain ⟨N, hN, -, e⟩ := next_pointer_count (Y := Unit)
    (γ := fun t => ((), π (γ t))) (q := q) (D := D) h.rate_pos h0c hcb hb3 h34 h45
    (fun t h1 h2 => hγ t (h0c.trans h1) h2) hmid1 hη hη1 hopen hband
    hmid2 hclosed1 hNc t₂ h42 h25
  have hNN : N = N₂ := IsTickCount.unique hN hN₂
  rw [hNN] at e
  have a := (abs_le.1 e).1
  have hpos : 0 < ((N₂ : ℝ) - Nc) * (2 * Real.pi) := by linarith only [a, hturn]
  have h2 : (0 : ℝ) < (N₂ : ℝ) - Nc := by
    by_contra hn
    have := mul_nonpos_of_nonpos_of_nonneg (not_lt.1 hn)
      (by linarith only [Real.pi_pos] : (0 : ℝ) ≤ 2 * Real.pi)
    linarith only [this, hpos]
  exact_mod_cast sub_pos.1 h2

end CSD.RecordLayer

end
