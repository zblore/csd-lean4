/-
Copyright (c) 2026 Zayn Blore. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zayn Blore
-/
module

public import CsdLean4.RecordLayer.ClockReadingTriangleOneRun
public import CsdLean4.RecordLayer.UnifiedTorusRestMeeting

/-!
# The triangle of events with every event read by a gate between two clocks

**Category:** 7-SigmaLayer (the record layer; the geometry half of records→spacetime).
BACKLOG #446 (towards #298; the cone route, the events `p` and `s` as facts of the flow). No new
assumption.

In `torus_family_triangle_meeting` the event `q` is read by gates between the two moving clocks,
and `p` and `s` are marked by supplied starts and a messenger, the resting clock being a
different carrier (a tick clock). Here the three clocks are the same device, at rest, at `3/5`
of the lattice speed and at its reverse, and each of the three events is the meeting of two of
them, read by gates between those two (`RecordLayer/UnifiedTorusRestMeeting.lean`):

* `p`, flow time `1000 Q k`: the out clock passes the resting clock;
* `q`, flow time `3560 Q k`: the out clock meets the returning clock;
* `s`, flow time `6120 Q k`: the returning clock passes the resting clock.

A clock's reading between two events is its count at the later less its count at the earlier.

* `gate_triangle_bounds` — the triangle's inequalities from the bounds on the six counts;
* ★★★ `torus_family_triangle_gates` — **the six pointers have tick counts; the three readings
  are within `10 Q`, `11 Q`, `14 Q` of the proper times of the three sides, and the resting
  clock's reading exceeds the sum of the other two by at least `1024 Q k − 35 Q`.**

## Exact scope

* **Six runs, one pointer each.** Each run is a pair of clocks whose gate closes when their boxes
  are near, with the second clock of the pair read. The two counts of one clock are from two runs
  with different partners, so the difference of counts is a statement about two flow lines.
  One flow holding the six pointers needs an arena with six pointers; the arena of #381 has four.
* **The start of the second clock of each pair is supplied**, where the lattice's speeds put the
  meeting at the stated flow time; the events' times and places are not read from records.
* **Each count is read at its own flow time** within its window; flow times (UA-7); one speed
  along one axis and its reverse; `n` any unit vector of any real inner product space.

References: `specs/BACKLOG.md` #446, #444, #298; `specs/unified-record-spacetime-plan.md`
(UD-329, UD-344); `RecordLayer/UnifiedTorusRestMeeting.lean` (the six counts);
`RecordLayer/UnifiedTorusMeetingFamily.lean` (`IsMeetCount`, `torus_family_meeting_count`);
`RecordLayer/ClockReadingSeparation.lean` (`slowed_reading_interval`);
`RecordLayer/ClockReadingAnySpeed.lean` (`twin_readings_gap`);
`RecordLayer/ClockReadingTriangle.lean` (`properTime_out_back`); `specs/future-work.md`.
-/

@[expose] public section

noncomputable section

open CSD.CV CSD.LF4 Projectivization Matrix.UnitaryGroup MeasureTheory NormedSpace Set
open scoped Manifold ContDiff Matrix Matrix.Norms.L2Operator LinearAlgebra.Projectivization
open scoped Topology Kronecker RealInnerProductSpace

namespace CSD.RecordLayer

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- The triangle's inequalities from the bounds on the six counts' readings: the out clock's
`aP`, `aQ` at `p`, `q`; the returning clock's `bQ`, `bS` at `q`, `s`; the resting clock's `cP`,
`cS` at `p`, `s`. -/
theorem gate_triangle_bounds {Q k : ℝ} (hQ : 0 < Q) (hk : 0 < k) {n : E} (hn : ‖n‖ = 1)
    {p q s : ℝ × E} (hpq : q - p = (2560 * Q * k, (2560 * Q * k) • ((3 / 5 : ℝ) • n)))
    (hqs : s - q = (2560 * Q * k, (2560 * Q * k) • (-((3 / 5 : ℝ) • n))))
    {aP aQ bQ bS cP cS : ℝ}
    (hAp : |aP - 4 / 5 * (1000 * Q * k)| ≤ 6 * Q) (hAq : |aQ - 4 / 5 * (3560 * Q * k)| ≤ 4 * Q)
    (hBq : |bQ - 4 / 5 * (3560 * Q * k)| ≤ 4 * Q) (hBs : |bS - 4 / 5 * (6120 * Q * k)| ≤ 7 * Q)
    (hCp : |cP - 1000 * Q * k| ≤ 7 * Q) (hCs : |cS - 6120 * Q * k| ≤ 7 * Q) :
    |(aQ - aP) - properTime (q - p)| ≤ 10 * Q ∧ |(bS - bQ) - properTime (s - q)| ≤ 11 * Q
      ∧ |(cS - cP) - properTime (s - p)| ≤ 14 * Q
      ∧ 1024 * Q * k - 35 * Q ≤ (cS - cP) - (aQ - aP) - (bS - bQ) := by
  have hT : (0 : ℝ) < 2560 * Q * k := by positivity
  have a1 := abs_le.1 hAp
  have a2 := abs_le.1 hAq
  have a3 := abs_le.1 hBq
  have a4 := abs_le.1 hBs
  have a5 := abs_le.1 hCp
  have a6 := abs_le.1 hCs
  have hA : |(aQ - aP) - 4 / 5 * (2560 * Q * k)| ≤ 10 * Q := by
    rw [abs_le]
    constructor <;> linarith
  have hB : |(bS - bQ) - 4 / 5 * (2560 * Q * k)| ≤ 11 * Q := by
    rw [abs_le]
    constructor <;> linarith
  have h1 := (slowed_reading_interval hn hT hpq hA).2.1
  have hqs' : s - q = (2560 * Q * k, (2560 * Q * k) • ((3 / 5 : ℝ) • (-n))) := by
    rw [hqs, smul_neg (3 / 5 : ℝ) n]
  have h2 := (slowed_reading_interval (by rwa [norm_neg]) hT hqs' hB).2.1
  have hps := properTime_out_back hT.le hpq hqs
  have h3 : |(cS - cP) - properTime (s - p)| ≤ 14 * Q := by
    rw [hps, abs_le]
    constructor <;> linarith
  have hgap := twin_readings_gap hT.le hpq hqs h1 h2 h3
  have hu : ‖(3 / 5 : ℝ) • n‖ = 3 / 5 := by
    rw [norm_smul, hn, mul_one, Real.norm_eq_abs, abs_of_pos (by norm_num)]
  rw [hu, sqrt_one_sub_three_fifths_sq] at hgap
  exact ⟨h1, h2, h3, by linarith⟩

section Run

variable {L : ℕ} [NeZero L] {a b : ℕ}

/-- ★★★ **The triangle with every event read by a gate between two clocks.** The family
`k ≥ 1`, `L = 65536 Q k`, `Q ≥ 10⁴⁰ k⁸`; three copies of one clock, at rest, at `3/5` of the
lattice speed along the first axis, and at its reverse; `n` a unit vector, events with
`q − p = (T, T • (3/5) n)` and `s − q = (T, −T • (3/5) n)`, `T = 2560 Q k`. Six pairs of clocks,
each with a pointer gated by "the two clocks are near" that reads the second clock: at `p`
(flow time `1000 Q k`) the out clock and the resting clock, at `q` (`3560 Q k`) the out clock
and the returning clock, at `s` (`6120 Q k`) the returning clock and the resting clock. The six
pointers have tick counts; with the rest tick `2π/(16/Q)`, the out clock's reading
`N_A(q) − N_A(p)`, the returning clock's `N_B(s) − N_B(q)` and the resting clock's
`N_C(s) − N_C(p)` are within `10 Q`, `11 Q` and `14 Q` of the proper times of `q − p`, `s − q`
and `s − p`, and the third exceeds the sum of the first two by at least `1024 Q k − 35 Q`. -/
theorem torus_family_triangle_gates {Q k : ℕ} (hk : 1 ≤ k) (hQ : 10 ^ 40 * k ^ 8 ≤ Q)
    (hL : L = 65536 * Q * k)
    (e₁ : ((Fin 3 → ZMod L) × (Fin 2 × Fin 2)) × Fin 2 ≃ Fin (a + 1))
    (e₂ : ((Fin 3 → ZMod L) × (Fin 2 × Fin 2)) × Fin 2 ≃ Fin (b + 1))
    {tAp tCp tAq tBq tBs tCs : ℝ}
    (hAp : |tAp - 1000 * (Q : ℝ) * k| ≤ 1000 * Q * k / (4600 * k))
    (hCp : |tCp - 1000 * (Q : ℝ) * k| ≤ 1000 * Q * k / (4600 * k))
    (hAq : |tAq - 3560 * (Q : ℝ) * k| ≤ 3560 * Q * k / (35000 * k))
    (hBq : |tBq - 3560 * (Q : ℝ) * k| ≤ 3560 * Q * k / (35000 * k))
    (hBs : |tBs - 6120 * (Q : ℝ) * k| ≤ 6120 * Q * k / (32500 * k))
    (hCs : |tCs - 6120 * (Q : ℝ) * k| ≤ 6120 * Q * k / (32500 * k)) {n : E} (hn : ‖n‖ = 1)
    {p q s : ℝ × E}
    (hpq : q - p = (2560 * (Q : ℝ) * k, (2560 * (Q : ℝ) * k) • ((3 / 5 : ℝ) • n)))
    (hqs : s - q = (2560 * (Q : ℝ) * k, (2560 * (Q : ℝ) * k) • (-((3 / 5 : ℝ) • n)))) :
    ∃ NAp NCp NAq NBq NBs NCs : ℕ,
      IsMeetCount hk hQ hL e₁ e₂ 0 (fastLo Q 0) ![-2400, 0, 0] tAp NAp
      ∧ IsMeetCount hk hQ hL e₁ e₂ (fastLo Q 0) 0 ![2400, 0, 0] tCp NCp
      ∧ IsMeetCount hk hQ hL e₁ e₂ (backLo Q) (fastLo Q 0) ![-17088, 0, 0] tAq NAq
      ∧ IsMeetCount hk hQ hL e₁ e₂ (fastLo Q 0) (backLo Q) ![17088, 0, 0] tBq NBq
      ∧ IsMeetCount hk hQ hL e₁ e₂ 0 (backLo Q) ![14688, 0, 0] tBs NBs
      ∧ IsMeetCount hk hQ hL e₁ e₂ (backLo Q) 0 ![-14688, 0, 0] tCs NCs
      ∧ (|((NAq : ℝ) * (2 * Real.pi / (16 / (Q : ℝ))) - (NAp : ℝ) * (2 * Real.pi / (16 / (Q : ℝ))))
            - properTime (q - p)| ≤ (10 : ℝ) * Q)
      ∧ (|((NBs : ℝ) * (2 * Real.pi / (16 / (Q : ℝ))) - (NBq : ℝ) * (2 * Real.pi / (16 / (Q : ℝ))))
            - properTime (s - q)| ≤ (11 : ℝ) * Q)
      ∧ (|((NCs : ℝ) * (2 * Real.pi / (16 / (Q : ℝ))) - (NCp : ℝ) * (2 * Real.pi / (16 / (Q : ℝ))))
            - properTime (s - p)| ≤ (14 : ℝ) * Q)
      ∧ (1024 * (Q : ℝ) * k - 35 * Q
          ≤ ((NCs : ℝ) * (2 * Real.pi / (16 / (Q : ℝ)))
              - (NCp : ℝ) * (2 * Real.pi / (16 / (Q : ℝ))))
            - ((NAq : ℝ) * (2 * Real.pi / (16 / (Q : ℝ)))
              - (NAp : ℝ) * (2 * Real.pi / (16 / (Q : ℝ))))
            - ((NBs : ℝ) * (2 * Real.pi / (16 / (Q : ℝ)))
              - (NBq : ℝ) * (2 * Real.pi / (16 / (Q : ℝ))))) := by
  have hk1 : (1 : ℝ) ≤ k := by exact_mod_cast hk
  have hk0 : (0 : ℝ) < k := by linarith
  have hQr : (10 : ℝ) ^ 40 * (k : ℝ) ^ 8 ≤ Q := by exact_mod_cast hQ
  have hQ0 : (0 : ℝ) < Q := lt_of_lt_of_le (by positivity) hQr
  have wAp := abs_le.1 hAp
  have wCp := abs_le.1 hCp
  have wAq := abs_le.1 hAq
  have wBq := abs_le.1 hBq
  have wBs := abs_le.1 hBs
  have wCs := abs_le.1 hCs
  obtain ⟨NAp, hNAp, bAp⟩ := torus_out_passes_rest hk hQ hL e₁ e₂ (t := tAp)
    (by linarith [wAp.1]) (by linarith [wAp.2])
  obtain ⟨NCp, hNCp, bCp⟩ := torus_rest_passed_by_out hk hQ hL e₁ e₂ (t := tCp)
    (by linarith [wCp.1]) (by linarith [wCp.2])
  obtain ⟨NAq, hNAq, bAq⟩ := torus_back_meets_out_late hk hQ hL e₁ e₂ (t := tAq)
    (by linarith [wAq.1]) (by linarith [wAq.2])
  obtain ⟨NBq, hNBq, bBq⟩ := torus_out_meets_back_late hk hQ hL e₁ e₂ (t := tBq)
    (by linarith [wBq.1]) (by linarith [wBq.2])
  obtain ⟨NBs, hNBs, bBs⟩ := torus_back_passes_rest hk hQ hL e₁ e₂ (t := tBs)
    (by linarith [wBs.1]) (by linarith [wBs.2])
  obtain ⟨NCs, hNCs, bCs⟩ := torus_rest_passed_by_back hk hQ hL e₁ e₂ (t := tCs)
    (by linarith [wCs.1]) (by linarith [wCs.2])
  obtain ⟨b1, b2, b3, b4⟩ := gate_triangle_bounds hQ0 hk0 hn hpq hqs bAp bAq bBq bBs bCp bCs
  exact ⟨NAp, NCp, NAq, NBq, NBs, NCs, hNAp, hNCp, hNAq, hNBq, hNBs, hNCs, b1, b2, b3, b4⟩

end Run

end CSD.RecordLayer
