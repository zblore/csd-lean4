/-
Copyright (c) 2026 Zayn Blore. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zayn Blore
-/
module

public import CsdLean4.RecordLayer.ClockReadingTrianglePlacedClocks
public import CsdLean4.RecordLayer.EventFromReadings

/-!
# The triangle's events from the six tick counts

**Category:** 7-SigmaLayer (the record layer; the geometry half of records→spacetime).
BACKLOG #446 (towards #298; the cone route, the events' times and places from records). No new
assumption.

In `torus_family_triangle_placed_clocks` the three events `p`, `q`, `s` are supplied, and the
readings are compared with their proper times. Here the events are computed from the readings.
In the resting clock's frame `p` is at the time `0` and `s` at the time of the resting clock's
reading, both at the clock's place. The time of `q` and its distance from the resting clock are
`eventTime` and `eventDist` of the three readings (`RecordLayer/EventFromReadings.lean`). No
signal between the clocks is used: the six numbers are counts of pointers gated on two clocks
being near each other.

* ★ `triangle_event_bounds` — real arithmetic: readings within `10 Q`, `11 Q`, `14 Q` of
  `2048 m`, `2048 m`, `5120 m`, `m ≥ Q > 0`, give a time within `16 Q` of `2560 m` and a
  distance within `81 Q` of `1536 m`;
* ★★★ `torus_family_triangle_event_from_counts` — **in the one flow `placedClocksRun`, the six
  pointers have tick counts such that the resting clock's reading is within `14 Q` of the time
  from `p` to `s`, and the time and the distance of `q` computed from the three readings are
  within `16 Q` of the time `2560 Q k` and within `81 Q` of the distance `1536 Q k` of the
  supplied event.**

## Exact scope

* **The time and the distance of `q`, not its direction**: three readings do not give the
  direction. Relative to the distance the bound is about `5%/k`.
* **The frame is the resting clock's**, and the unit of length is the one in which the
  limiting speed is `1`. The readings are counts times the rest tick `2π/(16/Q)`, which is
  supplied.
* **The comparison is with the supplied events** `q − p = (T, T • (3/5) n)`,
  `s − q = (T, −T • (3/5) n)`, `T = 2560 Q k`, which are the nominal ones from the lattice's
  speeds and the clocks' places. The theorem says that the events computed from the counts are
  near them; it does not obtain the places of the starts from records.
* **Only the fibre where the six profiles vanish**; each count is read at its own flow time
  (UA-7); one speed along one axis and its reverse.

References: `specs/BACKLOG.md` #446, #444, #298; `specs/unified-record-spacetime-plan.md`
(UD-238, UD-329, UD-344); `RecordLayer/ClockReadingTrianglePlacedClocks.lean`
(`torus_family_triangle_placed_clocks`, `placedClocksRun`);
`RecordLayer/EventFromReadings.lean` (`eventTime`, `eventDist`, `event_of_properTimes`,
`abs_eventTime_sub_le`, `abs_sqrt_sub_sqrt_le_div`); `RecordLayer/ApproximateSeparation.lean`
(`abs_sq_sub_sq_le_of_near`); `RecordLayer/ClockReadingTriangle.lean` (`properTime_out_back`);
`specs/future-work.md`.
-/

@[expose] public section

noncomputable section

open CSD.CV CSD.LF4 Projectivization Matrix.UnitaryGroup MeasureTheory NormedSpace Set
open scoped Manifold ContDiff Matrix Matrix.Norms.L2Operator LinearAlgebra.Projectivization
open scoped Topology Kronecker RealInnerProductSpace

namespace CSD.RecordLayer

/-- ★ **The triangle's middle event from three readings, in numbers.** Readings within `10 Q`,
`11 Q` and `14 Q` of `2048 m`, `2048 m` and `5120 m`, with `m ≥ Q > 0`, give a time within
`16 Q` of `2560 m` and a distance within `81 Q` of `1536 m`. -/
theorem triangle_event_bounds {Q m rA rB rC : ℝ} (hQ : 0 < Q) (hm : Q ≤ m)
    (hA : |rA - 2048 * m| ≤ 10 * Q) (hB : |rB - 2048 * m| ≤ 11 * Q)
    (hC : |rC - 5120 * m| ≤ 14 * Q) :
    |eventTime rA rB rC - 2560 * m| ≤ 16 * Q ∧ |eventDist rA rB rC - 1536 * m| ≤ 81 * Q := by
  have hm0 : 0 < m := hQ.trans_le hm
  have hC' : 5106 * m ≤ rC := by linarith [(abs_le.1 hC).1]
  have hrC : 0 < rC := by linarith
  have ea := abs_sq_sub_sq_le_of_near (by positivity : (0 : ℝ) ≤ 2048 * m) hA
  have eb := abs_sq_sub_sq_le_of_near (by positivity : (0 : ℝ) ≤ 2048 * m) hB
  have hex : eventTime (2048 * m) (2048 * m) (5120 * m) = 2560 * m := by
    unfold eventTime
    field_simp
    ring
  have hQm : Q * Q ≤ Q * m := mul_le_mul_of_nonneg_left hm hQ.le
  have ht : |eventTime rA rB rC - 2560 * m| ≤ 16 * Q := by
    have h := abs_eventTime_sub_le (by positivity : (0 : ℝ) < 5120 * m) hrC ea eb hC
    rw [hex, sub_self, abs_zero, zero_mul, zero_div, add_zero] at h
    refine h.trans ?_
    have h9 : (10 * Q * (2 * (2048 * m) + 10 * Q) + 11 * Q * (2 * (2048 * m) + 11 * Q))
        / (2 * rC) ≤ 9 * Q := by
      rw [div_le_iff₀ (by positivity)]
      nlinarith [mul_le_mul_of_nonneg_left hC' hQ.le]
    linarith
  refine ⟨ht, ?_⟩
  have et := abs_sq_sub_sq_le_of_near (by positivity : (0 : ℝ) ≤ 2560 * m) ht
  have hd : (0 : ℝ) < (1536 * m) ^ 2 := by positivity
  have h := abs_sqrt_sub_sqrt_le_div (eventTime rA rB rC ^ 2 - rA ^ 2) hd
  rw [Real.sqrt_sq (by positivity : (0 : ℝ) ≤ 1536 * m)] at h
  refine h.trans ?_
  rw [div_le_iff₀ (by positivity)]
  have hsplit : eventTime rA rB rC ^ 2 - rA ^ 2 - (1536 * m) ^ 2
      = (eventTime rA rB rC ^ 2 - (2560 * m) ^ 2) - (rA ^ 2 - (2048 * m) ^ 2) := by ring
  rw [hsplit]
  refine (abs_sub _ _).trans ?_
  nlinarith [mul_pos hQ hm0]

section Run

variable {L : ℕ} [NeZero L] {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

set_option synthInstance.maxSize 4096 in
/-- ★★★ **The triangle's events from the six tick counts.** The family `k ≥ 1`,
`L = 65536 Q k`, `Q ≥ 10⁴⁰ k⁸`, `T = 2560 Q k`, `n` a unit vector, events with
`q − p = (T, T • (3/5) n)` and `s − q = (T, −T • (3/5) n)`. In the one flow `placedClocksRun`
the six pointers have tick counts such that, with the readings `r_A = (N_A(q) − N_A(p))`,
`r_B = (N_B(s) − N_B(q))`, `r_C = (N_C(s) − N_C(p))` times the rest tick `2π/(16/Q)`: `s − p`
has no spatial part and `r_C` is within `14 Q` of its time; `eventTime r_A r_B r_C` is within
`16 Q` of the time of `q − p`; and `eventDist r_A r_B r_C` is within `81 Q` of the distance
`‖(q − p).2‖`. -/
theorem torus_family_triangle_event_from_counts {Q k : ℕ} (hk : 1 ≤ k) (hQ : 10 ^ 40 * k ^ 8 ≤ Q)
    (hL : L = 65536 * Q * k) {m : ℕ} (e : ThreeIdx L ≃ Fin (m + 1))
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
      IsTickCount {x : HexaSigma m | x.1.1.1.1.1.2 ∈ readyArc 2}
          {x : HexaSigma m | x.1.1.1.1.1.2 ∈ displayArc} (placedClocksRun hk hQ hL e) tAp NAp
      ∧ IsTickCount {x : HexaSigma m | x.1.1.1.1.2 ∈ readyArc 2}
          {x : HexaSigma m | x.1.1.1.1.2 ∈ displayArc} (placedClocksRun hk hQ hL e) tCp NCp
      ∧ IsTickCount {x : HexaSigma m | x.1.1.1.2 ∈ readyArc 2}
          {x : HexaSigma m | x.1.1.1.2 ∈ displayArc} (placedClocksRun hk hQ hL e) tAq NAq
      ∧ IsTickCount {x : HexaSigma m | x.1.1.2 ∈ readyArc 2}
          {x : HexaSigma m | x.1.1.2 ∈ displayArc} (placedClocksRun hk hQ hL e) tBq NBq
      ∧ IsTickCount {x : HexaSigma m | x.1.2 ∈ readyArc 2}
          {x : HexaSigma m | x.1.2 ∈ displayArc} (placedClocksRun hk hQ hL e) tBs NBs
      ∧ IsTickCount {x : HexaSigma m | x.2 ∈ readyArc 2}
          {x : HexaSigma m | x.2 ∈ displayArc} (placedClocksRun hk hQ hL e) tCs NCs
      ∧ (s - p).2 = 0
      ∧ |((NCs : ℝ) * (2 * Real.pi / (16 / (Q : ℝ))) - (NCp : ℝ) * (2 * Real.pi / (16 / (Q : ℝ))))
            - (s - p).1| ≤ (14 : ℝ) * Q
      ∧ |eventTime
          ((NAq : ℝ) * (2 * Real.pi / (16 / (Q : ℝ))) - (NAp : ℝ) * (2 * Real.pi / (16 / (Q : ℝ))))
          ((NBs : ℝ) * (2 * Real.pi / (16 / (Q : ℝ))) - (NBq : ℝ) * (2 * Real.pi / (16 / (Q : ℝ))))
          ((NCs : ℝ) * (2 * Real.pi / (16 / (Q : ℝ))) - (NCp : ℝ) * (2 * Real.pi / (16 / (Q : ℝ))))
            - (q - p).1| ≤ (16 : ℝ) * Q
      ∧ |eventDist
          ((NAq : ℝ) * (2 * Real.pi / (16 / (Q : ℝ))) - (NAp : ℝ) * (2 * Real.pi / (16 / (Q : ℝ))))
          ((NBs : ℝ) * (2 * Real.pi / (16 / (Q : ℝ))) - (NBq : ℝ) * (2 * Real.pi / (16 / (Q : ℝ))))
          ((NCs : ℝ) * (2 * Real.pi / (16 / (Q : ℝ))) - (NCp : ℝ) * (2 * Real.pi / (16 / (Q : ℝ))))
            - ‖(q - p).2‖| ≤ (81 : ℝ) * Q := by
  obtain ⟨NAp, NCp, NAq, NBq, NBs, NCs, h1, h2, h3, h4, h5, h6, b1, b2, b3, -⟩ :=
    torus_family_triangle_placed_clocks hk hQ hL e hAp hCp hAq hBq hBs hCs hn hpq hqs
  have hk1 : (1 : ℝ) ≤ k := by exact_mod_cast hk
  have hQr : (10 : ℝ) ^ 40 * (k : ℝ) ^ 8 ≤ Q := by exact_mod_cast hQ
  have hQ0 : (0 : ℝ) < Q := lt_of_lt_of_le (by positivity) hQr
  have hT : (0 : ℝ) < 2560 * (Q : ℝ) * k := by positivity
  have hm : (Q : ℝ) ≤ (Q : ℝ) * k := le_mul_of_one_le_right hQ0.le hk1
  have hu : ‖(3 / 5 : ℝ) • n‖ = 3 / 5 := by
    rw [norm_smul, hn, mul_one, Real.norm_eq_abs, abs_of_pos (by norm_num)]
  have hps : s - p = (5120 * (Q : ℝ) * k, (0 : E)) := by
    rw [← sub_add_sub_cancel s q p, hqs, hpq]
    refine Prod.ext ?_ ?_
    · simp only [Prod.mk_add_mk]
      ring
    · simp
  have pA : properTime (q - p) = 2048 * ((Q : ℝ) * k) := by
    rw [hpq, properTime_worldline _ hT.le, hu, sqrt_one_sub_three_fifths_sq]
    ring
  have pB : properTime (s - q) = 2048 * ((Q : ℝ) * k) := by
    rw [hqs, properTime_worldline _ hT.le, norm_neg, hu, sqrt_one_sub_three_fifths_sq]
    ring
  have pC : properTime (s - p) = 5120 * ((Q : ℝ) * k) := by
    rw [properTime_out_back hT.le hpq hqs]
    ring
  rw [pA] at b1
  rw [pB] at b2
  rw [pC] at b3
  obtain ⟨ht, hd⟩ := triangle_event_bounds hQ0 hm b1 b2 b3
  have hq1 : (q - p).1 = 2560 * ((Q : ℝ) * k) := by
    rw [hpq]
    ring
  have hq2 : ‖(q - p).2‖ = 1536 * ((Q : ℝ) * k) := by
    rw [hpq]
    simp only
    rw [norm_smul, hu, Real.norm_eq_abs, abs_of_pos hT]
    ring
  have hs1 : (s - p).1 = 5120 * ((Q : ℝ) * k) := by
    rw [hps]
    ring
  refine ⟨NAp, NCp, NAq, NBq, NBs, NCs, h1, h2, h3, h4, h5, h6, ?_, ?_, ?_, ?_⟩
  · rw [hps]
  · rw [hs1]
    exact b3
  · rw [hq1]
    exact ht
  · rw [hq2]
    exact hd

end Run

end CSD.RecordLayer
