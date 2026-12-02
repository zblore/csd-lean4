/-
Copyright (c) 2026 Zayn Blore. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zayn Blore
-/
module

public import CsdLean4.RecordLayer.UnifiedReleasedNarrowMeeting
public import CsdLean4.RecordLayer.UnifiedReleasedMovingClock
public import CsdLean4.RecordLayer.GalileanTransformation

/-!
# The released return: two stopped counts and the boost between them

**Category:** 7-SigmaLayer (the record layer). BACKLOG #437 (obligation UO-26; links L2 and L4
of the skeleton, `specs/unified-record-spacetime-plan.md` §9.4, conditions R1 and R7; route
(γ8n) of the task plans; contract UD-303).

UD-301 has a count stopped by a meeting at the clock's place, and the clock's rate does not
depend on its motion. UD-302 has a count that depends on the clock's momentum, and that
clock has no place. They are on two arenas. The author's remark of 2026-12-02: "we've been
here before. the geometry joins them." It is taken here as: the two results are not to be
joined by a packet that has both a place and a momentum, which is one more estimate of the
quantum orbit; they are joined by the relation between their records, as the wall run's five
counts are joined by `csd_operational_lorentz_from_records`. The reading is the assistant's.

**What is proved.** The count `c` of the clock at the meeting place (UD-301) and the count
`c'` of UA-12's device with momentum (UD-302), each stopped by the record of an arrival, with
the same event carrier, return carrier, sizes and start `θ`, and with the device's rest
splitting equal to the placed clock's rate `Δ`: the phase `2π c'` is within
`125π + (Δ/E₀) 2π c` of the time coordinate of the boost by `v = 3/5` of the pair
`(2π c, v · 2π c)`. That pair is the placed clock's reading and the place, in the same
unit, of a body that left with the velocity `v` and has travelled for that reading. So the
device's stopped count is the placed clock's stopped count seen from the frame of the
device's velocity, within errors that are small against the count for large `k` and small
`Δ/a`. The boost preserves the interval, so `(2π c')²` is close to
`(2π c)² − (v · 2π c)²`.

* ★ `abs_phase_sub_dilated_le` — two phases read against one flow time, the second at a
  rate `R'` with `R'/Δ` within `ε` of `λ`: `|2π c' − λ 2π c| ≤ E' + E + ε · 2π c`;
* `rate_mul_readingTime_ge` — the placed clock's phase at the first reading is at least
  `(5/2)(κ π/2 − 1)`;
* `lorentzBoost_three_fifths` — the boost by `3/5` of `(τ, (3/5) τ)` is `((4/5) τ, 0)`;
* ★★ `deviceExample_range` — the device of UD-302's example at one step of momentum is in
  the stamp's range, and its rate over `Δ` is within `Δ/(5a)` of `4/5`;
* ★★★ `released_meeting_deviceClock_boost` — **the capstone**.

## Honest scope

⚠️ **Two arenas and two runs.** The two counts are facts of two runs on two arenas that share
the event carrier, the return carrier and every size. They are related through the flow
time up to the detector's first reading, which is the same number in both statements. No
single run holds both counts.

⚠️ **The velocity and the place `v · 2π c` are supplied.** `v = 3/5` is the device's momentum
term over its lower level's energy, a number of the arena, not a reading (UO-28). The second
entry of the pair is where a body with that velocity would be; the device is in one momentum
mode and no record holds its place. Only the two counts are read.

⚠️ **This is the dilation law between two counts, not a chart.** One relation, the time
component of one boost at one velocity. No radar, no event located by an observer, no second
event (UO-27, UO-30).

⚠️ **The errors.** `125π` is sixty-two ticks and a half, from the two counts' own errors;
`Δ/(5a)` is the finite level splitting against the energy. The count `c` is at least
`5k/8 − 33`, so the relative error is at most `62.5/(5k/8 − 33) + Δ/(5a)`. No limit is
taken.

⚠️ **Everything else as UD-301 and UD-302**, including UA-18 (c′) and the note under UA-12,
neither confirmed by the author.

References: `specs/BACKLOG.md` #437; `specs/unified-record-spacetime-plan.md` (UA-12, UA-18,
UA-22, UO-26, UO-27, UO-28, UO-30, UD-301, UD-302, UD-303; §9.1, §9.3, §9.4);
`specs/unified-records-spacetime-task-plans.md` (§9, route (γ8n));
`RecordLayer/GalileanTransformation.lean` (`lorentzBoost`, `lorentzBoost_worldline`);
`RecordLayer/UnifiedRadarGeometry.lean` (`csd_operational_lorentz_from_records`,
`lorentzBoost_interval`); `CV/DiracClockChain.lean` (`abs_clockRate_div_sub_le`,
`div_dispE_eq_sqrt`, `clockRate_mem`);
`RecordLayer/UnifiedReleasedNarrowMeeting.lean`
(`released_narrowMeeting_stayingClock_open_starts`);
`RecordLayer/UnifiedReleasedMovingClock.lean` (`released_anyClock_open_starts`,
`arenaObs_quadrature_deviceModeRay_run`, `levelAlign_mem`, `movingClock_rates`);
`specs/future-work.md`.
-/

@[expose] public section

noncomputable section

open CSD.CV CSD.LF4 CSD.SigmaLayer Projectivization Matrix.UnitaryGroup MeasureTheory
open NormedSpace Set
open scoped Manifold ContDiff Matrix Matrix.Norms.L2Operator LinearAlgebra.Projectivization
open scoped Topology Kronecker

namespace CSD.RecordLayer

/-! ### Two phases against one flow time -/

section Numbers

/-- ★ **Two phases read against one flow time.** If `C` is within `E` of `Δ t` and `C'` within
`E'` of `R' t`, with `0 ≤ R' ≤ Δ` and `R'/Δ` within `ε` of `lam`, then `C'` is within
`E' + E + ε C` of `lam · C`. The flow time `t` is not in the conclusion. -/
theorem abs_phase_sub_dilated_le {C C' Δ R' t E E' lam ε : ℝ} (hΔ : 0 < Δ) (hC0 : 0 ≤ C)
    (hC : |C - Δ * t| ≤ E) (hC' : |C' - R' * t| ≤ E') (hR0 : 0 ≤ R') (hRΔ : R' ≤ Δ)
    (hlam : |R' / Δ - lam| ≤ ε) :
    |C' - lam * C| ≤ E' + E + ε * C := by
  have hρ0 : 0 ≤ R' / Δ := div_nonneg hR0 hΔ.le
  have hρ1 : R' / Δ ≤ 1 := (div_le_one hΔ).2 hRΔ
  have hρ : R' = R' / Δ * Δ := by
    field_simp
  obtain ⟨c1, c2⟩ := abs_le.1 hC
  obtain ⟨d1, d2⟩ := abs_le.1 hC'
  obtain ⟨l1, l2⟩ := abs_le.1 hlam
  have hE0 : 0 ≤ E := le_trans (abs_nonneg _) hC
  have a1 := mul_le_mul_of_nonneg_left c2 hρ0
  have a2 := mul_le_mul_of_nonneg_left c1 hρ0
  have a3 := mul_le_mul_of_nonneg_right hρ1 hE0
  have b1 := mul_le_mul_of_nonneg_right l2 hC0
  have b2 := mul_le_mul_of_nonneg_right l1 hC0
  have e : R' * t = R' / Δ * (Δ * t) := by
    rw [← mul_assoc, ← hρ]
  rw [e] at d1 d2
  rw [abs_le]
  constructor <;> nlinarith

/-- The placed clock's phase at the detector's first reading is at least
`(5/2)(κ π/2 − 1)`, for `a ≤ b` and `κ ≥ 1`. -/
theorem rate_mul_readingTime_ge {a b κ θ : ℝ} (ha : 0 < a) (hab : a ≤ b) (hκ : 1 ≤ κ)
    (hθ : θ ≤ 1250 * a * (Real.pi / 2 - 1 / κ)) :
    5 / 2 * (κ * Real.pi / 2 - 1)
      ≤ κ / (250 * (a + b)) * (1250 * (a + b) * (Real.pi / 2 - 1 / κ) - θ) := by
  have hκ0 : 0 < κ := by linarith
  have hS : 0 < a + b := by linarith
  have hπ := Real.pi_gt_three
  have h1k : 1 / κ ≤ 1 := by
    rw [div_le_one hκ0]
    exact hκ
  have hκx : κ * (Real.pi / 2 - 1 / κ) = κ * Real.pi / 2 - 1 := by
    field_simp
  have hx0 : 0 < Real.pi / 2 - 1 / κ := by linarith
  have hta : 1250 * b * (Real.pi / 2 - 1 / κ)
      ≤ 1250 * (a + b) * (Real.pi / 2 - 1 / κ) - θ := by linarith
  have hD0 : 0 < κ / (250 * (a + b)) := by positivity
  have hb : 1 / 2 ≤ b / (a + b) := by
    rw [le_div_iff₀ hS]
    linarith
  have hDb : 5 / 2 * (κ * (Real.pi / 2 - 1 / κ))
      ≤ κ / (250 * (a + b)) * (1250 * b * (Real.pi / 2 - 1 / κ)) := by
    have e : κ / (250 * (a + b)) * (1250 * b * (Real.pi / 2 - 1 / κ))
        = 5 * (κ * (Real.pi / 2 - 1 / κ)) * (b / (a + b)) := by
      field_simp
      ring
    rw [e]
    nlinarith [mul_nonneg hκ0.le hx0.le]
  have h2 := mul_le_mul_of_nonneg_left hta hD0.le
  rw [hκx] at hDb
  linarith

/-- The boost by `3/5` of the pair `(τ, (3/5) τ)` is `((4/5) τ, 0)`. -/
theorem lorentzBoost_three_fifths (τ : ℝ) :
    lorentzBoost 1 (3 / 5) (τ, 3 / 5 * τ) = (4 / 5 * τ, 0) := by
  have h : Real.sqrt (1 - (3 / 5 : ℝ) ^ 2 / 1 ^ 2) = 4 / 5 := by
    rw [show (1 : ℝ) - (3 / 5) ^ 2 / 1 ^ 2 = (4 / 5) ^ 2 by norm_num,
      Real.sqrt_sq (by norm_num)]
  rw [lorentzBoost_worldline (c := 1) (y := 3 / 5) (by
    rw [abs_of_pos (by norm_num)]
    norm_num) τ, h, mul_comm]

/-- ★★ **The device of UD-302's example at one step of momentum.** On a ring of twelve sites
with the hop `3a` and the rest energies `4a`, `4a + Δ`, `0 < Δ ≤ a`, at the momentum `2π/12`:
the momentum term is `3a`; the quadrature's amplitude is positive; with `ρ = Δ/4` the swing is
in the stamp's range; the rate is at most `Δ`, and over `Δ` it is within `Δ/(5a)` of `4/5`. -/
theorem deviceExample_range {a Δ : ℝ} (hΔ : 0 < Δ) (ha : Δ ≤ a) :
    2 * (3 * a) * Real.sin (angleZ (11 + 1) 1) = 3 * a
      ∧ 0 < levelAlign (3 * a) (4 * a) (4 * a + Δ) (angleZ (11 + 1) 1)
      ∧ 13 / 100 * levelClockRate (4 * a) (4 * a + Δ) (3 * a)
        ≤ levelAlign (3 * a) (4 * a) (4 * a + Δ) (angleZ (11 + 1) 1) * (Δ / 4)
      ∧ levelAlign (3 * a) (4 * a) (4 * a + Δ) (angleZ (11 + 1) 1) * (Δ / 4)
        ≤ 37 / 100 * levelClockRate (4 * a) (4 * a + Δ) (3 * a)
      ∧ levelClockRate (4 * a) (4 * a + Δ) (3 * a) ≤ Δ
      ∧ |levelClockRate (4 * a) (4 * a + Δ) (3 * a) / Δ - 4 / 5| ≤ Δ / (5 * a) := by
  have ha0 : 0 < a := hΔ.trans_le ha
  have h0 : (0 : ℝ) < 4 * a := by positivity
  obtain ⟨-, r1, r2⟩ := movingClock_rates hΔ ha
  have es1 : 2 * (3 * a) * Real.sin (angleZ (11 + 1) 1) = 3 * a := by
    have h2 : angleZ (11 + 1) 1 = Real.pi / 6 := by
      unfold angleZ
      push_cast
      ring
    rw [h2, Real.sin_pi_div_six]
    ring
  obtain ⟨l1, l2⟩ := levelAlign_mem (J := 3 * a) h0
    (by linarith : 4 * a ≤ 4 * a + Δ) (angleZ (11 + 1) 1)
  have hq : 15 / 16 ≤ levelAlign (3 * a) (4 * a) (4 * a + Δ) (angleZ (11 + 1) 1) := by
    refine le_trans ?_ l1
    have hr1 : (4 * a + Δ - 4 * a) / (4 * a) ≤ 1 / 4 := by
      rw [div_le_iff₀ h0]
      linarith
    have hr0 : 0 ≤ (4 * a + Δ - 4 * a) / (4 * a) := div_nonneg (by linarith) h0.le
    nlinarith
  have p1 := mul_le_mul_of_nonneg_right hq hΔ.le
  have p2 := mul_le_mul_of_nonneg_right l2 hΔ.le
  refine ⟨es1, by linarith, by linarith, by linarith, by linarith, ?_⟩
  have h3 := abs_clockRate_div_sub_le (c := 1) one_ne_zero h0
    (by linarith : 4 * a < 4 * a + Δ) (3 * a)
  rw [← div_dispE_eq_sqrt one_ne_zero h0, dispE_four_three ha0.le, add_sub_cancel_left] at h3
  have e : 4 * a / (5 * a) = 4 / 5 := by
    field_simp
  rw [e] at h3
  exact h3

end Numbers

/-! ### The count at the meeting place and the count of the device with momentum -/

section Boost

variable {N N' : ℕ}

set_option synthInstance.maxSize 1024 in
/-- ★★★ **The stopped count of the device with momentum is the boosted reading of the clock
at the meeting place.** Two arenas with the same event carrier, return carrier, sizes and
start `θ`. On the first (UD-301) the event is a narrow meeting with a target that hops, and
the stamp's clock stays at the place where the return carrier is met; its rate is
`Δ = k/(250 (m² + n²))`. On the second (UD-302) the stamp's clock is UA-12's device with the
rest energies `4a`, `4a + Δ` on a ring of twelve sites with the hop `3a`, with one step of
momentum. There are open sets of starts of positive measure `U`, `U'`, one on each arena
around its prepared start, such that for every `z ∈ U`, `z' ∈ U'` and all flow times `t`,
`t'` of the window: the stamp has counted `c` at `t` in the run from `z` and `c'` at `t'` in
the run from `z'`, each a fact of its run together with the detector's counts `0` and `1`;
`c ≥ 5k/8 − 33`; and `2π c'` is within `125π + (Δ/(5a)) 2π c` of the time coordinate of the
boost by `3/5` of `(2π c, (3/5) 2π c)`. -/
theorem released_meeting_deviceClock_boost {J K D m n k : ℕ} {a : ℝ}
    (hD : ringAngle (J + 1) ((D : ℕ) : ZMod (J + 1)) = Real.pi / 2 + Real.pi / (k : ℝ))
    {g : ℝ} (hg : |g| ≤ 2)
    {G : ℕ} (hK4 : K + 1 = 4 * G) {h : ℝ} (hh : |h| ≤ 2) (hk5 : 5 ≤ k) (hm : 0 < m)
    (hn : 0 < n) (hmk : 400 * k ^ 3 ≤ m) (hnk : 800 * k ^ 3 ≤ n)
    (hmn : 7 * (m ^ 2 + n ^ 2) ≤ 3 * k * n ^ 2) (hmn' : m ≤ n) (hJ : 640000 * m ^ 3 ≤ J + 1)
    (hK : 640000 * n ^ 3 ≤ K + 1) {θ : ℝ} (hθ0 : 0 ≤ θ)
    (hθ1 : θ ≤ 1250 * (m : ℝ) ^ 2 * (Real.pi / 2 - 1 / (k : ℝ)))
    (ha : (k : ℝ) / (250 * ((m : ℝ) ^ 2 + (n : ℝ) ^ 2)) ≤ a)
    (h0 : (0 : ℝ) < 4 * a)
    (h1 : (0 : ℝ) < 4 * a + (k : ℝ) / (250 * ((m : ℝ) ^ 2 + (n : ℝ) ^ 2)))
    (e : (((ZMod (J + 1) × Fin 2) × ZMod (J + 1)) × (ZMod (K + 1) × Fin 2))
      × (ZMod (K + 1) × Fin 2) ≃ Fin (N + 1))
    (e' : ((ZMod (J + 1) × Fin 2) × ((ZMod (11 + 1) × Fin 2) × Fin 2))
      × (ZMod (K + 1) × Fin 2) ≃ Fin (N' + 1)) :
    ∃ U : Set (TriSigma N), ∃ U' : Set (TriSigma N'), IsOpen U ∧ IsOpen U'
      ∧ (eventOneRunStart D (oneSiteRay ((G : ℕ) : ZMod (K + 1))) hm hJ θ hn hK e) ∈ U
      ∧ (anyClockOneRunStart (deviceModeRay (M := 11) (J := 3 * a) h0 h1 1)
        hm hJ θ hn hK e') ∈ U'
      ∧ 0 < ((echoVolume N).prod (volume : Measure KTorus)) U
      ∧ 0 < ((echoVolume N').prod (volume : Measure KTorus)) U'
      ∧ ∀ z ∈ U, ∀ z' ∈ U', ∀ t t',
        (1250 * ((m : ℝ) ^ 2 + (n : ℝ) ^ 2) * (Real.pi / 2 + 6 / (k : ℝ)) - θ) ≤ t →
        t ≤ (1250 * ((m : ℝ) ^ 2 + (n : ℝ) ^ 2) * (Real.pi / 2 + 8 / (k : ℝ)) - θ) →
        (1250 * ((m : ℝ) ^ 2 + (n : ℝ) ^ 2) * (Real.pi / 2 + 6 / (k : ℝ)) - θ) ≤ t' →
        t' ≤ (1250 * ((m : ℝ) ^ 2 + (n : ℝ) ^ 2) * (Real.pi / 2 + 8 / (k : ℝ)) - θ) →
        ∃ c c' : ℕ,
          z ∈ compatibleSet (targetEventReadout (ringHopH (K + 1) h) g m k hn hK
            (narrowMeetProj J (Real.pi / (k : ℝ))) e).semantics
              [TickReadout.startFact (1 : Fin 3)
                  (1250 * ((m : ℝ) ^ 2 + (n : ℝ) ^ 2) * (Real.pi / 2 - 1 / (k : ℝ)) - θ) 0,
                TickReadout.startFact (1 : Fin 3)
                  (1250 * ((m : ℝ) ^ 2 + (n : ℝ) ^ 2) * (Real.pi / 2 + 6 / (k : ℝ)) - θ) 1,
                TickReadout.startFact (2 : Fin 3) t c]
          ∧ z' ∈ compatibleSet (anyClockReadout (deviceHam (L := 11 + 1) (3 * a) (4 * a)
              (4 * a + (k : ℝ) / (250 * ((m : ℝ) ^ 2 + (n : ℝ) ^ 2)))) m k hn hK
            (regionProj (farHalf (J + 1))) e').semantics
              [TickReadout.startFact (1 : Fin 3)
                  (1250 * ((m : ℝ) ^ 2 + (n : ℝ) ^ 2) * (Real.pi / 2 - 1 / (k : ℝ)) - θ) 0,
                TickReadout.startFact (1 : Fin 3)
                  (1250 * ((m : ℝ) ^ 2 + (n : ℝ) ^ 2) * (Real.pi / 2 + 6 / (k : ℝ)) - θ) 1,
                TickReadout.startFact (2 : Fin 3) t' c']
          ∧ 5 * (k : ℝ) / 8 - 33 ≤ (c : ℝ)
          ∧ |(c' : ℝ) * (2 * Real.pi)
              - (lorentzBoost 1 (3 / 5)
                  ((c : ℝ) * (2 * Real.pi), 3 / 5 * ((c : ℝ) * (2 * Real.pi)))).1|
            ≤ 125 * Real.pi
              + (k : ℝ) / (250 * ((m : ℝ) ^ 2 + (n : ℝ) ^ 2)) / (5 * a)
                * ((c : ℝ) * (2 * Real.pi)) := by
  have hkr : (5 : ℝ) ≤ k := by exact_mod_cast hk5
  have hk0 : (0 : ℝ) < k := by linarith
  have hmr : (0 : ℝ) < m := by exact_mod_cast hm
  have hnr : (0 : ℝ) < n := by exact_mod_cast hn
  have ha2 : (0 : ℝ) < (m : ℝ) ^ 2 := by positivity
  have hab : (m : ℝ) ^ 2 ≤ (n : ℝ) ^ 2 :=
    pow_le_pow_left₀ hmr.le (by exact_mod_cast hmn') 2
  have hS : (0 : ℝ) < (m : ℝ) ^ 2 + (n : ℝ) ^ 2 := by positivity
  have hΔ : (0 : ℝ) < (k : ℝ) / (250 * ((m : ℝ) ^ 2 + (n : ℝ) ^ 2)) := by positivity
  have hπ := Real.pi_gt_three
  obtain ⟨es1, hq, hA1, hA2, hRΔ, hlam⟩ := deviceExample_range hΔ ha
  have eρ : (k : ℝ) / (1000 * ((m : ℝ) ^ 2 + (n : ℝ) ^ 2))
      = (k : ℝ) / (250 * ((m : ℝ) ^ 2 + (n : ℝ) ^ 2)) / 4 := by
    field_simp
    ring
  have hR' := levelClockRate_pos h0
    (by linarith : 4 * a < 4 * a + (k : ℝ) / (250 * ((m : ℝ) ^ 2 + (n : ℝ) ^ 2))) (3 * a)
  obtain ⟨U, hU, hx, hsub⟩ := released_narrowMeeting_stayingClock_open_starts hD hg hK4 hh
    hk5 hm hn hmk hnk hmn hmn' hJ hK hθ0 hθ1 e
  obtain ⟨U', hU', hx', hsub'⟩ := released_anyClock_open_starts
    (deviceHam_isHermitian (L := 11 + 1) (3 * a) (4 * a)
      (4 * a + (k : ℝ) / (250 * ((m : ℝ) ^ 2 + (n : ℝ) ^ 2))))
    (deviceModeRay (M := 11) (J := 3 * a) h0 h1 1)
    (R := levelClockRate (4 * a) (4 * a + (k : ℝ) / (250 * ((m : ℝ) ^ 2 + (n : ℝ) ^ 2)))
      (3 * a))
    hR' hq
    (fun u => by
      rw [arenaObs_quadrature_deviceModeRay_run h0 h1 1 u, es1])
    (by rw [eρ]; exact hA1) (by rw [eρ]; exact hA2) hk5 hm hn
    (le_trans (Nat.mul_le_mul_right _ (by norm_num)) hmk)
    (le_trans (Nat.mul_le_mul_right _ (by norm_num)) hnk) hmn hmn' hJ hK hθ0 hθ1 e'
  have i1 := isOpenPosMeasure_stampMeasure N
  have i2 := isOpenPosMeasure_stampMeasure N'
  refine ⟨U, U', hU, hU', hx, hx', hU.measure_pos _ ⟨_, hx⟩, hU'.measure_pos _ ⟨_, hx'⟩,
    fun z hz z' hz' t t' t1 t2 t1' t2' => ?_⟩
  obtain ⟨c, hc, hb⟩ := hsub z hz t t1 t2
  obtain ⟨c', hc', hb'⟩ := hsub' z' hz' t' t1' t2'
  refine ⟨c, c', hc, hc', ?_⟩
  have e5 : (k : ℝ) / (250 * ((m : ℝ) ^ 2 + (n : ℝ) ^ 2))
        * (625 * Real.pi * ((m : ℝ) ^ 2 + (n : ℝ) ^ 2) - θ)
      = (k : ℝ) / (250 * ((m : ℝ) ^ 2 + (n : ℝ) ^ 2))
        * (1250 * ((m : ℝ) ^ 2 + (n : ℝ) ^ 2) * (Real.pi / 2 - 1 / (k : ℝ)) - θ) + 5 := by
    field_simp
    ring
  rw [e5] at hb
  have hge := rate_mul_readingTime_ge ha2 hab (by linarith : (1 : ℝ) ≤ k) hθ1
  obtain ⟨b1, b2⟩ := abs_le.1 hb
  have hC : |(c : ℝ) * (2 * Real.pi)
      - (k : ℝ) / (250 * ((m : ℝ) ^ 2 + (n : ℝ) ^ 2))
        * (1250 * ((m : ℝ) ^ 2 + (n : ℝ) ^ 2) * (Real.pi / 2 - 1 / (k : ℝ)) - θ)|
      ≤ 64 * Real.pi := by
    rw [abs_le]
    constructor <;> linarith
  have hC0 : (0 : ℝ) ≤ (c : ℝ) * (2 * Real.pi) := by positivity
  have key := abs_phase_sub_dilated_le hΔ hC0 hC hb' hR'.le hRΔ hlam
  constructor
  · have h2 : (5 * (k : ℝ) / 8 - 33) * (2 * Real.pi) ≤ (c : ℝ) * (2 * Real.pi) := by
      nlinarith
    exact le_of_mul_le_mul_right h2 (by positivity)
  · rw [lorentzBoost_three_fifths]
    refine key.trans (le_of_eq ?_)
    ring

end Boost

end CSD.RecordLayer

end
