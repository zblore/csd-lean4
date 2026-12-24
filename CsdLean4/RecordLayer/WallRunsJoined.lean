/-
Copyright (c) 2026 Zayn Blore. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zayn Blore
-/
module

public import CsdLean4.RecordLayer.WallRunUnitTest

/-!
# The wall runs of the family, joined by one boost read from records

**Category:** 7-SigmaLayer (the record layer). BACKLOG #447, RS8 ("Operational reconstruction of
coordinates"), tasks 13 and 14 on runs whose signal is a packet on a carrier with sites.
Obligations UO-30 and UO-32. Assumptions of the wall run (UA-4, UA-7, UA-8, UA-12, UA-18); no new
assumption. Plan row UD-402 of `specs/unified-record-spacetime-plan.md`; the route is
`specs/future-work.md` §9.6, criterion 5.

The wall run of #423 has two clocks in relative motion, one messenger packet and one event that
both observers chart: the rest observer by its own clock, the moving observer by radar. The
corpus proves its Lorentz statement for every member `k ≥ 100` of a family
(`csd_operational_lorentz_from_records`), each member on its own ring. Here two members are
joined by the relation between their records, following the author's decision of 2026-12-02:
the velocity is read from one run's records and the boost by that read velocity is tested on
the other run's records.

* ★ `abs_gamma_sub_le` — the dilation factor `1/√(1 − w²)` changes by at most the change of the
  velocity, up to half the limiting speed;
* `lorentzBoost_rest` — the boost of an event at the rest observer's own place;
* ★★ `abs_velocityRead_sub_le` — the ratio of the moving observer's radar distance to its radar
  time is within `2E / (|T| − E)` of the velocity;
* ★★ `abs_boostRead_sub_le` — the boost by a velocity within `δ` of the true one predicts the
  radar coordinates within `E₁ + |T| δ` and `E₂ + 2 |T| δ`;
* ★★★ `WallRadarGeometry.joined` — **for two runs that satisfy the wall run's geometry statement
  with one velocity: ten tick counts, five of each run; the velocity read from the first run's
  moving observer alone; and the boost by that read velocity of the second run's rest
  coordinates within stated errors of the second run's radar coordinates**;
* ★★★ `wall_family_joined` — **for the family: the fitting run with `k₁ ≥ 2000`, the tested run
  with `k₂ ≥ 100`; the read velocity is within `90/k₁` of the band velocity and the prediction
  within `K₂ (151/k₂ + 480/k₁)` and `K₂ (151/k₂ + 960/k₁)`.** Against the distance `π K₂` of the
  tested run these are `(151/k₂ + 960/k₁)/π` at most, which tends to `0`;
* ★★ `meeting_before_second_overtake_iff`, ★★ `wall_family_meeting_before_second_overtake` —
  **on a chain, the moving clock reaches the far clock before the messenger can overtake it a
  second time exactly when its speed exceeds a third of the messenger's; the family's does.**

## Exact scope

* **The events are on different arenas.** Each member of the family is its own ring with its own
  messenger; one event is read in each. The statement is that one boost, fitted on one
  experiment, predicts the records of the others. It is not several events of one run. A second
  relay on the family's arena is not available: by `wall_family_meeting_before_second_overtake`
  the clocks meet before the messenger can come round again (kinematic times, messenger at the
  speed `1`). A second event of one run needs a clock slower than a third of the limiting
  speed, or a different arena.
* **Every event is at the rest observer's own place, with the meeting as the origin.** So the
  rest coordinates are all of the form `(T, 0)`. What is fitted is one number, the velocity, a
  ratio of two of the moving observer's counts; what is tested is that the same velocity and the
  dilation factor computed from it give the other run's two radar coordinates. A second
  direction of events, and so the relativity of simultaneity as a separate test, is not
  exercised.
* **The statements are conditional on the geometry statement** of the wall run for each of the
  two runs. `csd_operational_lorentz_from_records` proves it from every start of an open set of
  pointer angles, for every `k ≥ 100` and every admissible ring.
* **That a Galilean map fails this test is not drawn here**; the dilation factor at the band
  velocity is at least `1/√(1 − (2/5)²)`, and the comparison with the errors is a calculation
  not in Lean.
* The relay event is the messenger's reflection at the wall; criterion 2 of §9.6 is not met.
* `1 + 1` dimensions; the limiting speed is the literal `1` and the unit is the rest clock's.

References: `specs/BACKLOG.md` #447 (RS8), #423; `specs/unified-record-spacetime-plan.md` (UO-30,
UO-32, §9.6, UD-201 to UD-205, UD-305, UD-309, UD-310); `RecordLayer/UnifiedRadarGeometry.lean`
(`WallRadarGeometry`, `csd_operational_lorentz_from_records`, `radar_kinematic_time_bounds`);
`RecordLayer/WallRunUnitTest.lean` (`WallRadarGeometry.unit_test`);
`RecordLayer/GalileanTransformation.lean` (`lorentzBoost`); `specs/future-work.md`.
-/

@[expose] public section

noncomputable section

open CSD.CV CSD.LF4

namespace CSD.RecordLayer

/-! ### The dilation factor read from a velocity -/

theorem five_sixths_le_sqrt {a : ℝ} (ha : |a| ≤ 1 / 2) : 5 / 6 ≤ Real.sqrt (1 - a ^ 2) := by
  have h2 : a ^ 2 ≤ 1 / 4 := by
    have := sq_abs a
    nlinarith [abs_nonneg a]
  have hs := Real.sq_sqrt (show (0 : ℝ) ≤ 1 - a ^ 2 by linarith)
  have h0 := Real.sqrt_nonneg (1 - a ^ 2)
  by_contra hc
  rw [not_le] at hc
  nlinarith

/-- ★ **The dilation factor changes by at most the change of the velocity**, for velocities up
to half the limiting speed. -/
theorem abs_gamma_sub_le {a b : ℝ} (ha : |a| ≤ 1 / 2) (hb : |b| ≤ 1 / 2) :
    |1 / Real.sqrt (1 - a ^ 2) - 1 / Real.sqrt (1 - b ^ 2)| ≤ |a - b| := by
  have ha2 : a ^ 2 ≤ 1 / 4 := by
    have := sq_abs a
    nlinarith [abs_nonneg a]
  have hb2 : b ^ 2 ≤ 1 / 4 := by
    have := sq_abs b
    nlinarith [abs_nonneg b]
  obtain ⟨p, hp⟩ : ∃ p, p = Real.sqrt (1 - a ^ 2) := ⟨_, rfl⟩
  obtain ⟨q, hq⟩ : ∃ q, q = Real.sqrt (1 - b ^ 2) := ⟨_, rfl⟩
  have hp1 : 5 / 6 ≤ p := hp ▸ five_sixths_le_sqrt ha
  have hq1 : 5 / 6 ≤ q := hq ▸ five_sixths_le_sqrt hb
  have hpp : p ^ 2 = 1 - a ^ 2 := by rw [hp]; exact Real.sq_sqrt (by linarith)
  have hqq : q ^ 2 = 1 - b ^ 2 := by rw [hq]; exact Real.sq_sqrt (by linarith)
  rw [← hp, ← hq]
  have hs : 0 < q + p := by linarith
  have hab : |(a - b) * (a + b)| ≤ |a - b| := by
    rw [abs_mul]
    have : |a + b| ≤ 1 := (abs_add_le a b).trans (by linarith)
    exact mul_le_of_le_one_right (abs_nonneg _) this
  have hprod : (q - p) * (q + p) = (a - b) * (a + b) := by nlinarith
  have hd : |q - p| ≤ 3 / 5 * |a - b| := by
    have e : |q - p| = |(q - p) * (q + p)| / (q + p) := by
      rw [abs_mul, abs_of_pos hs, mul_div_cancel_right₀ _ hs.ne']
    rw [e, hprod, div_le_iff₀ hs]
    nlinarith [abs_nonneg (a - b)]
  have hpq : 0 < p * q := by positivity
  have hpq1 : 25 / 36 ≤ p * q := by nlinarith
  have e2 : 1 / p - 1 / q = (q - p) / (p * q) := by
    have hp0 : p ≠ 0 := by linarith
    have hq0 : q ≠ 0 := by linarith
    field_simp
  rw [e2, abs_div, abs_of_pos hpq, div_le_iff₀ hpq]
  nlinarith [abs_nonneg (a - b), mul_nonneg (abs_nonneg (a - b)) (sub_nonneg.2 hpq1)]

/-- The boost of an event at the rest observer's own place. -/
theorem lorentzBoost_rest (w T : ℝ) :
    lorentzBoost 1 (-w) (T, 0)
      = (T / Real.sqrt (1 - w ^ 2), w * T / Real.sqrt (1 - w ^ 2)) := by
  unfold lorentzBoost
  have e : (1 : ℝ) - (-w) ^ 2 / 1 ^ 2 = 1 - w ^ 2 := by ring
  rw [e]
  refine Prod.ext ?_ ?_
  · show (T - -w * 0 / 1 ^ 2) / Real.sqrt (1 - w ^ 2) = T / Real.sqrt (1 - w ^ 2)
    congr 1
    ring
  · show (0 - -w * T) / Real.sqrt (1 - w ^ 2) = w * T / Real.sqrt (1 - w ^ 2)
    congr 1
    ring

/-- ★★ **The velocity read from the moving observer's radar coordinates.** If the coordinates
`(τ, ξ)` are within `E` of the boost by `v` of `(T, 0)`, the ratio `ξ / τ` is within
`2E / (|T| − E)` of `v`. -/
theorem abs_velocityRead_sub_le {T τ ξ v s E : ℝ} (hs0 : 0 < s) (hs1 : s ≤ 1) (hv0 : 0 ≤ v)
    (hv1 : v ≤ 1) (h1 : |T / s - τ| ≤ E) (h2 : |v * T / s - ξ| ≤ E) (hE : E < |T|) :
    |ξ / τ - v| ≤ 2 * E / (|T| - E) := by
  have hE0 : 0 ≤ E := (abs_nonneg _).trans h1
  have hTs : |T| ≤ |T / s| := by
    rw [abs_div, abs_of_pos hs0, le_div_iff₀ hs0]
    nlinarith [abs_nonneg T]
  have hτ : |T| - E ≤ |τ| := by
    have := abs_sub_abs_le_abs_sub (T / s) τ
    linarith
  have hτ0 : 0 < |τ| := by linarith
  have hτne : τ ≠ 0 := abs_pos.1 hτ0
  have hnum : |ξ - v * τ| ≤ 2 * E := by
    have e : ξ - v * τ = -(v * T / s - ξ) + v * (T / s - τ) := by ring
    rw [e]
    refine (abs_add_le _ _).trans ?_
    rw [abs_neg, abs_mul, abs_of_nonneg hv0]
    nlinarith [abs_nonneg (T / s - τ)]
  have e : ξ / τ - v = (ξ - v * τ) / τ := by field_simp
  rw [e, abs_div, div_le_div_iff₀ hτ0 (by linarith)]
  nlinarith [abs_nonneg (ξ - v * τ)]

/-- ★★ **The boost by a velocity read elsewhere predicts the radar coordinates.** If `(τ, ξ)`
are within `E₁`, `E₂` of the boost by `v` of `(T, 0)` and `w` is within `δ` of `v`, both at most
half the limiting speed, the boost by `w` of `(T, 0)` is within `E₁ + |T| δ` and `E₂ + 2 |T| δ` of
`(τ, ξ)`. -/
theorem abs_boostRead_sub_le {T τ ξ v w E₁ E₂ δ : ℝ} (hv0 : 0 ≤ v) (hv : v ≤ 1 / 2)
    (hw : |w| ≤ 1 / 2) (hδ : |w - v| ≤ δ) (h1 : |T / Real.sqrt (1 - v ^ 2) - τ| ≤ E₁)
    (h2 : |v * T / Real.sqrt (1 - v ^ 2) - ξ| ≤ E₂) :
    |(lorentzBoost 1 (-w) (T, 0)).1 - τ| ≤ E₁ + |T| * δ
      ∧ |(lorentzBoost 1 (-w) (T, 0)).2 - ξ| ≤ E₂ + 2 * (|T| * δ) := by
  have hva : |v| ≤ 1 / 2 := by rw [abs_of_nonneg hv0]; exact hv
  have hg := abs_gamma_sub_le hw hva
  have hgw : 1 / Real.sqrt (1 - w ^ 2) ≤ 6 / 5 := by
    have h := five_sixths_le_sqrt hw
    rw [div_le_iff₀ (by linarith)]
    linarith
  have hgw0 : 0 ≤ 1 / Real.sqrt (1 - w ^ 2) := by positivity
  obtain ⟨gw, hgwd⟩ : ∃ g, g = 1 / Real.sqrt (1 - w ^ 2) := ⟨_, rfl⟩
  obtain ⟨gv, hgvd⟩ : ∃ g, g = 1 / Real.sqrt (1 - v ^ 2) := ⟨_, rfl⟩
  rw [← hgwd] at hgw hgw0 hg
  rw [← hgvd] at hg
  have e1 : T / Real.sqrt (1 - v ^ 2) = T * gv := by rw [hgvd]; ring
  have e2 : v * T / Real.sqrt (1 - v ^ 2) = v * T * gv := by rw [hgvd]; ring
  rw [e1] at h1
  rw [e2] at h2
  rw [lorentzBoost_rest]
  have e3 : T / Real.sqrt (1 - w ^ 2) = T * gw := by rw [hgwd]; ring
  have e4 : w * T / Real.sqrt (1 - w ^ 2) = w * T * gw := by rw [hgwd]; ring
  have hT0 := abs_nonneg T
  have hgd : |gw - gv| ≤ δ := hg.trans hδ
  have hδ0 : 0 ≤ δ := (abs_nonneg _).trans hδ
  constructor
  · show |T / Real.sqrt (1 - w ^ 2) - τ| ≤ _
    rw [e3, show T * gw - τ = T * (gw - gv) + (T * gv - τ) by ring]
    refine (abs_add_le _ _).trans ?_
    rw [abs_mul]
    nlinarith [mul_le_mul_of_nonneg_left hgd hT0]
  · show |w * T / Real.sqrt (1 - w ^ 2) - ξ| ≤ _
    rw [e4, show w * T * gw - ξ = T * ((w - v) * gw + v * (gw - gv)) + (v * T * gv - ξ) by ring]
    refine (abs_add_le _ _).trans ?_
    rw [abs_mul]
    have hin : |(w - v) * gw + v * (gw - gv)| ≤ 2 * δ := by
      refine (abs_add_le _ _).trans ?_
      rw [abs_mul, abs_mul, abs_of_nonneg hgw0, abs_of_nonneg hv0]
      nlinarith [abs_nonneg (w - v), abs_nonneg (gw - gv)]
    nlinarith [mul_le_mul_of_nonneg_left hin hT0]

/-! ### Two runs, one boost -/

set_option maxHeartbeats 1600000 in
/-- ★★★ **Two wall runs joined by the relation between their records.** Take two runs, each
on its own arena, that satisfy the wall run's geometry statement for one velocity `0 < v ≤ 9/20`.
At every choice of the reading times of both there are ten tick counts, five of each run, such
that:

* the velocity read from the first run's moving observer alone, the ratio of its radar
  distance to its radar time, is within `δ` of `v`;
* the boost by **that read velocity** of the second run's rest observer's coordinates is within
  `E₁' + Tm δ` and `E₂' + 2 Tm δ` of the second run's moving observer's radar coordinates.

`L` is a lower bound of the first run's rest time, `δ` any number with `2E ≤ δ (L − E)` and
`δ ≤ 1/20`, and `Tm` an upper bound of the second run's rest time. -/
theorem WallRadarGeometry.joined {M M' : ℕ}
    {run : ∀ {D : ℕ}, ((ZMod (M + 1) × Fin 2) × (((ZMod (M + 1) × Fin 2) × Fin 2)
      × ((ZMod (M + 1) × Fin 2) × Fin 2)) ≃ Fin (D + 1)) → ℝ → PentaSigma D}
    {run' : ∀ {D : ℕ}, ((ZMod (M' + 1) × Fin 2) × (((ZMod (M' + 1) × Fin 2) × Fin 2)
      × ((ZMod (M' + 1) × Fin 2) × Fin 2)) ≃ Fin (D + 1)) → ℝ → PentaSigma D}
    {R₀ v tb t3 t4 t5 tbM tcM tbR tcR E T₀ B : ℝ}
    {R₀' tb' t3' t4' t5' tbM' tcM' tbR' tcR' E₁' E₂' T₀' B' L δ Tm : ℝ}
    (H : WallRadarGeometry M run R₀ v tb t3 t4 t5 tbM tcM tbR tcR E E T₀ B)
    (H' : WallRadarGeometry M' run' R₀' v tb' t3' t4' t5' tbM' tcM' tbR' tcR' E₁' E₂' T₀' B')
    (hv0 : 0 < v) (hv : v ≤ 9 / 20) (hL : L ≤ |T₀| - B) (hEL : E < L)
    (hδ : 2 * E ≤ δ * (L - E)) (hδ1 : δ ≤ 1 / 20) (hTm : |T₀'| + B' ≤ Tm) :
    ∀ (D : ℕ) (e : (ZMod (M + 1) × Fin 2) × (((ZMod (M + 1) × Fin 2) × Fin 2)
        × ((ZMod (M + 1) × Fin 2) × Fin 2)) ≃ Fin (D + 1)),
      ∀ se, tb ≤ se → se ≤ t3 → ∀ sr, t4 ≤ sr → sr ≤ t5 → ∀ sμ, tbM ≤ sμ → sμ ≤ tcM →
      ∀ sρ, tbR ≤ sρ → sρ ≤ tcR → ∀ sm, tbM ≤ sm → sm ≤ tcM →
      ∀ (D' : ℕ) (e' : (ZMod (M' + 1) × Fin 2) × (((ZMod (M' + 1) × Fin 2) × Fin 2)
        × ((ZMod (M' + 1) × Fin 2) × Fin 2)) ≃ Fin (D' + 1)),
      ∀ se', tb' ≤ se' → se' ≤ t3' → ∀ sr', t4' ≤ sr' → sr' ≤ t5' →
      ∀ sμ', tbM' ≤ sμ' → sμ' ≤ tcM' → ∀ sρ', tbR' ≤ sρ' → sρ' ≤ tcR' →
      ∀ sm', tbM' ≤ sm' → sm' ≤ tcM' →
      ∃ Ne Nr Nμ Nρ Nm Ne' Nr' Nμ' Nρ' Nm' : ℕ,
        (IsTickCount {x : PentaSigma D | x.1.1.1.1.2 ∈ readyArc 2}
            {x : PentaSigma D | x.1.1.1.1.2 ∈ displayArc} (run e) se Ne
          ∧ IsTickCount {x : PentaSigma D | x.1.1.1.2 ∈ readyArc 2}
            {x : PentaSigma D | x.1.1.1.2 ∈ displayArc} (run e) sr Nr
          ∧ IsTickCount {x : PentaSigma D | x.1.1.2 ∈ readyArc 2}
            {x : PentaSigma D | x.1.1.2 ∈ displayArc} (run e) sμ Nμ
          ∧ IsTickCount {x : PentaSigma D | x.1.2 ∈ readyArc 2}
            {x : PentaSigma D | x.1.2 ∈ displayArc} (run e) sρ Nρ
          ∧ IsTickCount {x : PentaSigma D | x.2 ∈ readyArc 2}
            {x : PentaSigma D | x.2 ∈ displayArc} (run e) sm Nm)
        ∧ (IsTickCount {x : PentaSigma D' | x.1.1.1.1.2 ∈ readyArc 2}
            {x : PentaSigma D' | x.1.1.1.1.2 ∈ displayArc} (run' e') se' Ne'
          ∧ IsTickCount {x : PentaSigma D' | x.1.1.1.2 ∈ readyArc 2}
            {x : PentaSigma D' | x.1.1.1.2 ∈ displayArc} (run' e') sr' Nr'
          ∧ IsTickCount {x : PentaSigma D' | x.1.1.2 ∈ readyArc 2}
            {x : PentaSigma D' | x.1.1.2 ∈ displayArc} (run' e') sμ' Nμ'
          ∧ IsTickCount {x : PentaSigma D' | x.1.2 ∈ readyArc 2}
            {x : PentaSigma D' | x.1.2 ∈ displayArc} (run' e') sρ' Nρ'
          ∧ IsTickCount {x : PentaSigma D' | x.2 ∈ readyArc 2}
            {x : PentaSigma D' | x.2 ∈ displayArc} (run' e') sm' Nm')
        ∧ |(movingEvent R₀ Ne Nr Nμ).2 / (movingEvent R₀ Ne Nr Nμ).1 - v| ≤ δ
        ∧ |(lorentzBoost 1 (-((movingEvent R₀ Ne Nr Nμ).2 / (movingEvent R₀ Ne Nr Nμ).1))
              (restEvent R₀' Nρ' Nm')).1 - (movingEvent R₀' Ne' Nr' Nμ').1| ≤ E₁' + Tm * δ
        ∧ |(lorentzBoost 1 (-((movingEvent R₀ Ne Nr Nμ).2 / (movingEvent R₀ Ne Nr Nμ).1))
              (restEvent R₀' Nρ' Nm')).2 - (movingEvent R₀' Ne' Nr' Nμ').2|
            ≤ E₂' + 2 * (Tm * δ) := by
  intro D e se a1 a2 sr a3 a4 sμ a5 a6 sρ a7 a8 sm a9 a10 D' e' se' b1 b2 sr' b3 b4 sμ' b5 b6 sρ'
    b7 b8 sm' b9 b10
  obtain ⟨Ne, Nr, Nμ, Nρ, Nm, c1, c2, c3, c4, c5, c6, c7, c8, -⟩ :=
    H D e se a1 a2 sr a3 a4 sμ a5 a6 sρ a7 a8 sm a9 a10
  obtain ⟨Ne', Nr', Nμ', Nρ', Nm', d1, d2, d3, d4, d5, d6, d7, d8, -⟩ :=
    H' D' e' se' b1 b2 sr' b3 b4 sμ' b5 b6 sρ' b7 b8 sm' b9 b10
  refine ⟨Ne, Nr, Nμ, Nρ, Nm, Ne', Nr', Nμ', Nρ', Nm', ⟨c1, c2, c3, c4, c5⟩,
    ⟨d1, d2, d3, d4, d5⟩, ?_⟩
  obtain ⟨T, hT⟩ : ∃ T, T = (restEvent R₀ Nρ Nm).1 := ⟨_, rfl⟩
  obtain ⟨T', hT'⟩ : ∃ T, T = (restEvent R₀' Nρ' Nm').1 := ⟨_, rfl⟩
  have hr : restEvent R₀ Nρ Nm = (T, 0) := by rw [hT]; rfl
  have hr' : restEvent R₀' Nρ' Nm' = (T', 0) := by rw [hT']; rfl
  have c6' : |T / Real.sqrt (1 - v ^ 2) - (movingEvent R₀ Ne Nr Nμ).1| ≤ E := by
    have h := c6
    rw [hr, lorentzBoost_rest] at h
    exact h
  have c7' : |v * T / Real.sqrt (1 - v ^ 2) - (movingEvent R₀ Ne Nr Nμ).2| ≤ E := by
    have h := c7
    rw [hr, lorentzBoost_rest] at h
    exact h
  have c8' : |T - T₀| ≤ B := by rw [hT]; exact c8
  have d6' : |T' / Real.sqrt (1 - v ^ 2) - (movingEvent R₀' Ne' Nr' Nμ').1| ≤ E₁' := by
    have h := d6
    rw [hr', lorentzBoost_rest] at h
    exact h
  have d7' : |v * T' / Real.sqrt (1 - v ^ 2) - (movingEvent R₀' Ne' Nr' Nμ').2| ≤ E₂' := by
    have h := d7
    rw [hr', lorentzBoost_rest] at h
    exact h
  have d8' : |T' - T₀'| ≤ B' := by rw [hT']; exact d8
  rw [hr']
  have hE0 : 0 ≤ E := (abs_nonneg _).trans c6'
  have hs0 : 0 < Real.sqrt (1 - v ^ 2) := Real.sqrt_pos.2 (by nlinarith)
  have hs1 : Real.sqrt (1 - v ^ 2) ≤ 1 := by
    rw [Real.sqrt_le_iff]
    exact ⟨zero_le_one, by nlinarith⟩
  have hTL : L ≤ |T| := by
    have h := abs_sub_abs_le_abs_sub T₀ T
    rw [abs_sub_comm] at h
    linarith
  have hδ0 : 0 ≤ δ := by
    by_contra hc
    rw [not_le] at hc
    have := mul_neg_of_neg_of_pos hc (show 0 < L - E by linarith)
    linarith
  have hvel := abs_velocityRead_sub_le hs0 hs1 hv0.le (by linarith) c6' c7' (by linarith)
  have hvel' : |(movingEvent R₀ Ne Nr Nμ).2 / (movingEvent R₀ Ne Nr Nμ).1 - v| ≤ δ := by
    refine hvel.trans ?_
    rw [div_le_iff₀ (by linarith)]
    have := mul_le_mul_of_nonneg_left (show L - E ≤ |T| - E by linarith) hδ0
    linarith
  have hw : |(movingEvent R₀ Ne Nr Nμ).2 / (movingEvent R₀ Ne Nr Nμ).1| ≤ 1 / 2 := by
    have h := abs_add_le ((movingEvent R₀ Ne Nr Nμ).2 / (movingEvent R₀ Ne Nr Nμ).1 - v) v
    rw [sub_add_cancel, abs_of_pos hv0] at h
    linarith
  have hT'm : |T'| ≤ Tm := by
    have h := abs_sub_abs_le_abs_sub T' T₀'
    linarith
  obtain ⟨p1, p2⟩ := abs_boostRead_sub_le hv0.le (by linarith) hw hvel' d6' d7'
  have hm : |T'| * δ ≤ Tm * δ := mul_le_mul_of_nonneg_right hT'm hδ0
  exact ⟨hvel', p1.trans (by linarith), p2.trans (by linarith)⟩

set_option maxHeartbeats 1600000 in
/-- ★★★ **The wall runs of the family, joined.** Take the run of the family with `k₁ ≥ 2000`
and the run with `k₂ ≥ 100`, each on its own ring. From the first run's moving observer's three
counts alone read the velocity `w`, within `90/k₁` of the band velocity. The boost by `w` of
the second run's rest observer's coordinates is within `K₂ (151/k₂ + 480/k₁)` and
`K₂ (151/k₂ + 960/k₁)` of the second run's moving observer's radar coordinates, `K₂` the second
chain's scale. The hypotheses are the conclusions of `csd_operational_lorentz_from_records`
for the two runs. -/
theorem wall_family_joined {k₁ k₂ : ℕ} (hk₁ : 2000 ≤ k₁) (hk₂ : 100 ≤ k₂) {M M' : ℕ}
    {run : ∀ {D : ℕ}, ((ZMod (M + 1) × Fin 2) × (((ZMod (M + 1) × Fin 2) × Fin 2)
      × ((ZMod (M + 1) × Fin 2) × Fin 2)) ≃ Fin (D + 1)) → ℝ → PentaSigma D}
    {run' : ∀ {D : ℕ}, ((ZMod (M' + 1) × Fin 2) × (((ZMod (M' + 1) × Fin 2) × Fin 2)
      × ((ZMod (M' + 1) × Fin 2) × Fin 2)) ≃ Fin (D + 1)) → ℝ → PentaSigma D}
    {R₀ tb t3 t4 t5 tbM tcM tbR tcR R₀' tb' t3' t4' t5' tbM' tcM' tbR' tcR' : ℝ}
    (H : WallRadarGeometry M run R₀ (vRel 1 1 (1 / 2)) tb t3 t4 t5 tbM tcM tbR tcR
      (151 * (wallK k₁ / k₁)) (151 * (wallK k₁ / k₁))
      (Real.pi * wallK k₁ - Real.pi * wallK k₁ / vRel 1 1 (1 / 2)) (52 * (wallK k₁ / k₁)))
    (H' : WallRadarGeometry M' run' R₀' (vRel 1 1 (1 / 2)) tb' t3' t4' t5' tbM' tcM' tbR' tcR'
      (151 * (wallK k₂ / k₂)) (151 * (wallK k₂ / k₂))
      (Real.pi * wallK k₂ - Real.pi * wallK k₂ / vRel 1 1 (1 / 2)) (52 * (wallK k₂ / k₂))) :
    ∀ (D : ℕ) (e : (ZMod (M + 1) × Fin 2) × (((ZMod (M + 1) × Fin 2) × Fin 2)
        × ((ZMod (M + 1) × Fin 2) × Fin 2)) ≃ Fin (D + 1)),
      ∀ se, tb ≤ se → se ≤ t3 → ∀ sr, t4 ≤ sr → sr ≤ t5 → ∀ sμ, tbM ≤ sμ → sμ ≤ tcM →
      ∀ sρ, tbR ≤ sρ → sρ ≤ tcR → ∀ sm, tbM ≤ sm → sm ≤ tcM →
      ∀ (D' : ℕ) (e' : (ZMod (M' + 1) × Fin 2) × (((ZMod (M' + 1) × Fin 2) × Fin 2)
        × ((ZMod (M' + 1) × Fin 2) × Fin 2)) ≃ Fin (D' + 1)),
      ∀ se', tb' ≤ se' → se' ≤ t3' → ∀ sr', t4' ≤ sr' → sr' ≤ t5' →
      ∀ sμ', tbM' ≤ sμ' → sμ' ≤ tcM' → ∀ sρ', tbR' ≤ sρ' → sρ' ≤ tcR' →
      ∀ sm', tbM' ≤ sm' → sm' ≤ tcM' →
      ∃ Ne Nr Nμ Nρ Nm Ne' Nr' Nμ' Nρ' Nm' : ℕ,
        (IsTickCount {x : PentaSigma D | x.1.1.1.1.2 ∈ readyArc 2}
            {x : PentaSigma D | x.1.1.1.1.2 ∈ displayArc} (run e) se Ne
          ∧ IsTickCount {x : PentaSigma D | x.1.1.1.2 ∈ readyArc 2}
            {x : PentaSigma D | x.1.1.1.2 ∈ displayArc} (run e) sr Nr
          ∧ IsTickCount {x : PentaSigma D | x.1.1.2 ∈ readyArc 2}
            {x : PentaSigma D | x.1.1.2 ∈ displayArc} (run e) sμ Nμ
          ∧ IsTickCount {x : PentaSigma D | x.1.2 ∈ readyArc 2}
            {x : PentaSigma D | x.1.2 ∈ displayArc} (run e) sρ Nρ
          ∧ IsTickCount {x : PentaSigma D | x.2 ∈ readyArc 2}
            {x : PentaSigma D | x.2 ∈ displayArc} (run e) sm Nm)
        ∧ (IsTickCount {x : PentaSigma D' | x.1.1.1.1.2 ∈ readyArc 2}
            {x : PentaSigma D' | x.1.1.1.1.2 ∈ displayArc} (run' e') se' Ne'
          ∧ IsTickCount {x : PentaSigma D' | x.1.1.1.2 ∈ readyArc 2}
            {x : PentaSigma D' | x.1.1.1.2 ∈ displayArc} (run' e') sr' Nr'
          ∧ IsTickCount {x : PentaSigma D' | x.1.1.2 ∈ readyArc 2}
            {x : PentaSigma D' | x.1.1.2 ∈ displayArc} (run' e') sμ' Nμ'
          ∧ IsTickCount {x : PentaSigma D' | x.1.2 ∈ readyArc 2}
            {x : PentaSigma D' | x.1.2 ∈ displayArc} (run' e') sρ' Nρ'
          ∧ IsTickCount {x : PentaSigma D' | x.2 ∈ readyArc 2}
            {x : PentaSigma D' | x.2 ∈ displayArc} (run' e') sm' Nm')
        ∧ |(movingEvent R₀ Ne Nr Nμ).2 / (movingEvent R₀ Ne Nr Nμ).1 - vRel 1 1 (1 / 2)|
            ≤ 90 / k₁
        ∧ |(lorentzBoost 1 (-((movingEvent R₀ Ne Nr Nμ).2 / (movingEvent R₀ Ne Nr Nμ).1))
              (restEvent R₀' Nρ' Nm')).1 - (movingEvent R₀' Ne' Nr' Nμ').1|
            ≤ 151 * (wallK k₂ / k₂) + 480 * (wallK k₂ / k₁)
        ∧ |(lorentzBoost 1 (-((movingEvent R₀ Ne Nr Nμ).2 / (movingEvent R₀ Ne Nr Nμ).1))
              (restEvent R₀' Nρ' Nm')).2 - (movingEvent R₀' Ne' Nr' Nμ').2|
            ≤ 151 * (wallK k₂ / k₂) + 960 * (wallK k₂ / k₁) := by
  have hk₁' : 100 ≤ k₁ := by omega
  have ha : 0 < wallK k₁ := (radar_family_rates hk₁' 0).1
  have ha' : 0 < wallK k₂ := (radar_family_rates hk₂ 0).1
  have hc : (2000 : ℝ) ≤ k₁ := by exact_mod_cast hk₁
  have hc' : (100 : ℝ) ≤ k₂ := by exact_mod_cast hk₂
  have hc0 : (0 : ℝ) < k₁ := by linarith
  obtain ⟨y, hy⟩ : ∃ y, y = wallK k₁ / k₁ := ⟨_, rfl⟩
  have hy0 : 0 ≤ y := by rw [hy]; positivity
  have hy1 : y ≤ wallK k₁ / 2000 := by
    rw [hy]
    exact div_le_div_of_nonneg_left ha.le (by norm_num) hc
  have hy' : wallK k₂ / k₂ ≤ wallK k₂ / 100 :=
    div_le_div_of_nonneg_left ha'.le (by norm_num) hc'
  obtain ⟨-, hu⟩ := radar_kinematic_time_bounds hk₁'
  obtain ⟨hl', hu'⟩ := radar_kinematic_time_bounds hk₂
  have hπ3 := Real.pi_gt_three
  have hπ4 := Real.pi_lt_d2
  have hδ1 : (90 : ℝ) / k₁ ≤ 1 / 20 := by
    rw [div_le_iff₀ hc0]
    linarith
  have hδ0 : (0 : ℝ) ≤ 90 / k₁ := by positivity
  have hδa : (90 : ℝ) / k₁ * wallK k₁ = 90 * y := by rw [hy]; ring
  have hq0 : (0 : ℝ) ≤ wallK k₂ / k₁ := by positivity
  rw [← hy] at H
  have J := WallRadarGeometry.joined H H' vRel_half_one.1 vRel_half_one.2
    (L := 364 / 100 * wallK k₁) (δ := 90 / k₁) (Tm := 53 / 10 * wallK k₂)
    (by
      rw [abs_of_nonpos (by nlinarith)]
      nlinarith)
    (by nlinarith)
    (by
      have e : (90 : ℝ) / k₁ * (364 / 100 * wallK k₁ - 151 * y)
          = 364 / 100 * (90 * y) - 151 * (90 / k₁ * y) := by rw [← hδa]; ring
      rw [e]
      nlinarith [mul_le_mul_of_nonneg_right hδ1 hy0])
    hδ1
    (by
      rw [abs_of_nonpos (by nlinarith)]
      nlinarith)
  intro D e se a1 a2 sr a3 a4 sμ a5 a6 sρ a7 a8 sm a9 a10 D' e' se' b1 b2 sr' b3 b4 sμ' b5 b6 sρ'
    b7 b8 sm' b9 b10
  obtain ⟨Ne, Nr, Nμ, Nρ, Nm, Ne', Nr', Nμ', Nρ', Nm', C, C', hvel, p1, p2⟩ :=
    J D e se a1 a2 sr a3 a4 sμ a5 a6 sρ a7 a8 sm a9 a10
      D' e' se' b1 b2 sr' b3 b4 sμ' b5 b6 sρ' b7 b8 sm' b9 b10
  have e1 : (53 : ℝ) / 10 * wallK k₂ * (90 / k₁) = 477 * (wallK k₂ / k₁) := by ring
  rw [e1] at p1 p2
  exact ⟨Ne, Nr, Nμ, Nρ, Nm, Ne', Nr', Nμ', Nρ', Nm', C, C', hvel, p1.trans (by linarith),
    p2.trans (by linarith)⟩

/-! ### No second relay before the meeting -/

/-- ★★ **When a second relay fits before the meeting.** Kinematic times on a chain of length
`L`, with no arena: a messenger at the speed `1` and a clock at the speed `v` leave the near
wall together. The messenger reflects at the far wall, passes the clock, reflects at the near
wall at `2L` and overtakes the clock at `2L / (1 − v)`; only then can it reach the far wall a
second time. The clock reaches the far wall, where the other clock is, at `L / v`. The clock
arrives before the second overtaking exactly when `v > 1/3`. -/
theorem meeting_before_second_overtake_iff {L v : ℝ} (hL : 0 < L) (hv0 : 0 < v) (hv1 : v < 1) :
    L / v < 2 * L / (1 - v) ↔ 1 / 3 < v := by
  rw [div_lt_div_iff₀ hv0 (by linarith)]
  constructor
  · intro h
    by_contra hc
    rw [not_lt] at hc
    nlinarith
  · intro h
    nlinarith

/-- ★★ **The wall family has no second relay before the meeting**: its clock moves at the band
velocity, which is at least `2/5`. -/
theorem wall_family_meeting_before_second_overtake {L : ℝ} (hL : 0 < L) :
    L / vRel 1 1 (1 / 2) < 2 * L / (1 - vRel 1 1 (1 / 2)) :=
  (meeting_before_second_overtake_iff hL vRel_half_one.1
    (by linarith [vRel_half_one.2])).2 (by linarith [two_fifths_le_vRel_half_one])

end CSD.RecordLayer

end
