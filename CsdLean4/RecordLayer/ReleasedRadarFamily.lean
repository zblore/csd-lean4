/-
Copyright (c) 2026 Zayn Blore. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zayn Blore
-/
module

public import CsdLean4.RecordLayer.ReleasedRadarRun
public import CsdLean4.RecordLayer.ReleasedWallFamily
public import CsdLean4.RecordLayer.RadarFamilyHistories
public import CsdLean4.RecordLayer.WallRunsJoined
public import CsdLean4.RecordLayer.UnifiedRadarVelocity

/-!
# Two events read by both observers in one run, and one boost on the two

**TERM-SCOPE(Hamiltonian)** — this module uses the *restricted* sense of "Hamiltonian";
`specs/TERMS.md` records what is backed and what is not.

**Category:** 7-SigmaLayer (the record layer). BACKLOG #447, RS8: the far wall's clock in the
released arena. Assumptions UA-18, UA-22 and UA-25. Plan row UD-410 of
`specs/unified-record-spacetime-plan.md`; the route is `specs/future-work.md` §9.6, criteria 1,
3, 5, 6 and 7.

The wall family (#425) has one event, the messenger at the far wall, read by a clock at rest
there and by the moving clock. The released wall family (UD-407) has another, the messenger at
the mid clock, read by that clock and, through the released packet, by the moving clock. They
were two arenas. Here they are one: the messenger, the far clock, the moving clock, the mid
clock and the return packet under one energy, with the event pointer and seven further
pointers. Both events are read by both observers in one run, and the same boost takes the rest
observer's coordinates of each to the moving observer's.

* `restEventAt`, `movingEventDirect` — the two observers' coordinates of an event at another
  place than the far clock, from counts;
* `lorentzBoost_neg_apply`, ★★★ `radar_lorentz_error_at` — the Lorentz residual for such an event
  is linear in the six reading errors (real arithmetic);
* ★★ `abs_boost_sub_boost_le` — two boosts of one pair differ by the difference of their
  velocities times the size of the pair;
* `radHa`, `radEventP`, `radGm`, `relRadarRunAt` — the arena's run;
* ★★★ `released_radar_family` — **for every `k ≥ 100` and every ring with `4Q` sites: in one run,
  seven counts; the boost by `v` of the rest observer's coordinates of the far event and of the
  mid event is within `150 K/k` of the moving observer's radar coordinates of each, component
  by component; and for `k ≥ 2000` the velocity read from the far event's records is within
  `85/k` of `v`, and the boost by the read velocity does the same for both events within
  `1400 K/k`.**

## Exact scope

* **In the first four comparisons `v` is the lattice's band velocity, in the statement as a
  number.** In the last five the velocity is `radarVelocity (movingEvent …)`, a function of the
  moving clock's three counts of the far event. It is read from one event and tested on the
  other; the far event's own comparison with the read velocity is then partly a restatement of
  the reading.
* **The read velocity's comparisons hold from `k = 2000` and within `1400 K/k`**, against
  coordinates of size `1.6 K` to `6.4 K`: informative only for large `k`. The constant is the
  velocity's error `85/k` times those sizes.
* **The mid event's place in the rest observer's coordinates is a difference of two rest clocks'
  readings**: the far clock's reading of the messenger less the mid clock's. That the two rest
  clocks are set alike is assumed (UA-25): they are one packet prepared at two sites of the
  fabric, and no signal between them sets them. Given that, the messenger's speed between them
  is read from the run: the difference of the two readings is the fabric's distance `(π/2) K`
  within `50 K/k`. The distance itself is the fabric's, not a record.
* **A boost in `1 + 1` dimensions with a fixed origin has one parameter.** The origin is the
  meeting of the moving clock and the far clock. One event fixes the velocity; the second event
  is one more than fixes it. There are two events, not a family of them.
* **Seven reading windows, each for its own pointer.** The counts are read at flow times in
  those windows; the windows are not one time.
* **The control of UD-408 is not restated for this arena.** `released_wall_family` has it for
  the arena without the far clock.
* **The moving clock's reading of the mid event's return** counts from the start of the run;
  its reading of the far event's return counts from the emission pointer's reading window, as in
  the wall run.
* **The event is the entry into a zone**, of half-width `1000 δ`; the wall run's gates have
  width `3 δ`. **One start**, on the fibres where the profiles vanish; product rays. No open
  set.
* The four strengths exist and are not given by a formula. `1 + 1` dimensions.

References: `specs/BACKLOG.md` #447 (RS8); `specs/unified-record-spacetime-plan.md` (UA-18, UA-22,
§9.6, UD-305, UD-407, UD-408, UD-409); `RecordLayer/ReleasedRadarRun.lean` (`relRadarDrive`,
`relRadar_shift_mid` to `relRadar_shift_meetF`, `relRadar_event_obs`, `relClock_congr`);
`RecordLayer/ReleasedWallFamily.lean` (`released_wall_histories`, `relFamClock`);
`RecordLayer/RadarFamilyHistories.lean` (`radar_family_histories`);
`RecordLayer/ReleasedCascade.lean` (`relCascade_flow`); `RecordLayer/UnifiedRadarGeometry.lean`
(`restEvent`, `movingEvent`); `RecordLayer/UnifiedRadarVelocity.lean` (`radarVelocity`,
`radarVelocity_sub_le`); `RecordLayer/WallRunsJoined.lean` (`abs_gamma_sub_le`,
`five_sixths_le_sqrt`); `RecordLayer/DiracTwoCharts.lean` (`radar_lorentz_error`);
`specs/future-work.md`.
-/

@[expose] public section

noncomputable section

open CSD.CV CSD.SigmaLayer CSD.LF4 Projectivization Matrix.UnitaryGroup MeasureTheory
open NormedSpace Set
open scoped Manifold ContDiff Matrix Matrix.Norms.L2Operator LinearAlgebra.Projectivization
open scoped Topology Kronecker

namespace CSD.RecordLayer

/-! ### Two observers' coordinates of an event at another place -/

/-- **The rest observer's coordinates of an event read by a rest clock at another place**, from
three counts: the time is that clock's reading less the far clock's reading of the meeting; the
place is the light time from that clock to the far clock (the far clock's reading of the
messenger less this clock's), counted towards the far clock. -/
def restEventAt (R₀ : ℝ) (Nb Nρ Nm : ℕ) : ℝ × ℝ :=
  ((Nb : ℝ) * (2 * Real.pi) / R₀ - (Nm : ℝ) * (2 * Real.pi) / R₀,
    (Nρ : ℝ) * (2 * Real.pi) / R₀ - (Nb : ℝ) * (2 * Real.pi) / R₀)

/-- **The moving observer's radar coordinates of an event whose return it reads on a pointer
that counts from the start**: the radar time (the mean of the emission and return readings)
less the meeting reading, and the radar distance (half their difference), on the side the
signal was sent. -/
def movingEventDirect (R₀ : ℝ) (Ne Nc Nμ : ℕ) : ℝ × ℝ :=
  (((Ne : ℝ) * (2 * Real.pi) / R₀ + (Nc : ℝ) * (2 * Real.pi) / R₀) / 2
      - (Nμ : ℝ) * (2 * Real.pi) / R₀,
    -(((Nc : ℝ) * (2 * Real.pi) / R₀ - (Ne : ℝ) * (2 * Real.pi) / R₀) / 2))

/-- The boost by `−v` with the limiting speed `1`, in components. -/
theorem lorentzBoost_neg_apply (v : ℝ) (p : ℝ × ℝ) :
    lorentzBoost 1 (-v) p
      = ((p.1 + v * p.2) / Real.sqrt (1 - v ^ 2), (p.2 + v * p.1) / Real.sqrt (1 - v ^ 2)) := by
  have hsq : Real.sqrt (1 - (-v) ^ 2 / 1 ^ 2) = Real.sqrt (1 - v ^ 2) := by
    congr 1
    ring
  simp only [lorentzBoost, hsq, Prod.mk.injEq]
  constructor <;> ring

/-- ★★★ **The Lorentz residual for an event at another place is linear in the reading errors.**
A signal leaves the moving observer at the time `0`, reaches a rest clock at the time `t_b`
and the far clock, at the place `d = v t_M`, at the time `d`; a return from the first reaches
the moving observer at `t_A`, `t_A (1 + v) = 2 t_b`; the moving observer reaches the far clock
at `t_M`. If the moving observer's readings `e`, `c`, `μ` are within `d_E`, `d_C`, `d_MB` of its
proper times `0`, `√(1 − v²) t_A`, `√(1 − v²) t_M`, and the rest readings `b`, `ρ`, `m` within
`d_B`, `d_R`, `d_MA` of `t_b`, `d`, `t_M`: the boost of the rest coordinates `(b − m, ρ − b)` is
within `(d_E + d_C)/2 + d_MB + (d_B + d_R + d_MA)/s` in time and
`(d_E + d_C)/2 + (d_B + d_R + d_MA)/s` in place of the radar coordinates
`((e + c)/2 − μ, −(c − e)/2)`, `s = √(1 − v²)`. -/
theorem radar_lorentz_error_at {v tM tb tA d e c μ b ρ m dE dC dMB dB dR dMA : ℝ}
    (hv0 : 0 < v) (hv : v < 1) (hd : d = v * tM) (hA : tA * (1 + v) = 2 * tb)
    (he : |e| ≤ dE) (hc : |c - Real.sqrt (1 - v ^ 2) * tA| ≤ dC)
    (hμ : |μ - Real.sqrt (1 - v ^ 2) * tM| ≤ dMB) (hb : |b - tb| ≤ dB) (hρ : |ρ - d| ≤ dR)
    (hm : |m - tM| ≤ dMA) :
    |(lorentzBoost 1 (-v) (b - m, ρ - b)).1 - ((e + c) / 2 - μ)|
        ≤ (dE + dC) / 2 + dMB + (dB + dR + dMA) / Real.sqrt (1 - v ^ 2)
      ∧ |(lorentzBoost 1 (-v) (b - m, ρ - b)).2 - (-((c - e) / 2))|
        ≤ (dE + dC) / 2 + (dB + dR + dMA) / Real.sqrt (1 - v ^ 2) := by
  obtain ⟨s, hsd⟩ : ∃ s, s = Real.sqrt (1 - v ^ 2) := ⟨_, rfl⟩
  have hs0 : 0 < s := by
    rw [hsd]
    exact Real.sqrt_pos.2 (by nlinarith only [hv0, hv])
  have hs2 : s ^ 2 = 1 - v ^ 2 := by
    rw [hsd]
    exact Real.sq_sqrt (by nlinarith only [hv0, hv])
  have h1v : (1 : ℝ) + v ≠ 0 := by linarith only [hv0]
  have htA : tA = 2 * tb / (1 + v) := by
    rw [eq_div_iff h1v]
    exact hA
  rw [lorentzBoost_neg_apply]
  rw [← hsd] at hc hμ ⊢
  have k1 : (tb - tM + v * (d - tb)) / s = s * tA / 2 - s * tM := by
    rw [div_eq_iff hs0.ne']
    have e1 : (s * tA / 2 - s * tM) * s = s ^ 2 * (tA / 2 - tM) := by ring
    rw [e1, hs2, hd, htA]
    field_simp
    ring
  have k2 : (d - tb + v * (tb - tM)) / s = -(s * tA / 2) := by
    rw [div_eq_iff hs0.ne']
    have e1 : -(s * tA / 2) * s = -(s ^ 2 * (tA / 2)) := by ring
    rw [e1, hs2, hd, htA]
    field_simp
    ring
  have a1 : |(1 - v) * (b - tb)| ≤ dB := by
    rw [abs_mul, abs_of_pos (by linarith only [hv])]
    nlinarith only [hb, abs_nonneg (b - tb), hv0, hv]
  have a2 : |v * (ρ - d)| ≤ dR := by
    rw [abs_mul, abs_of_pos hv0]
    nlinarith only [hρ, abs_nonneg (ρ - d), hv0, hv]
  have a3 : |v * (m - tM)| ≤ dMA := by
    rw [abs_mul, abs_of_pos hv0]
    nlinarith only [hm, abs_nonneg (m - tM), hv0, hv]
  have b1 := abs_le.1 a1
  have b2 := abs_le.1 a2
  have b3 := abs_le.1 a3
  have c1 := abs_le.1 hb
  have c2 := abs_le.1 hρ
  have c3 := abs_le.1 hm
  have c4 := abs_le.1 he
  have c5 := abs_le.1 hc
  have c6 := abs_le.1 hμ
  have hN1 : |((1 - v) * (b - tb) - (m - tM) + v * (ρ - d)) / s| ≤ (dB + dR + dMA) / s := by
    rw [abs_div, abs_of_pos hs0]
    refine div_le_div_of_nonneg_right ?_ hs0.le
    rw [abs_le]
    constructor <;> linarith only [b1.1, b1.2, b2.1, b2.2, c3.1, c3.2]
  have hN2 : |((ρ - d) - (1 - v) * (b - tb) - v * (m - tM)) / s| ≤ (dB + dR + dMA) / s := by
    rw [abs_div, abs_of_pos hs0]
    refine div_le_div_of_nonneg_right ?_ hs0.le
    rw [abs_le]
    constructor <;> linarith only [b1.1, b1.2, b3.1, b3.2, c2.1, c2.2]
  have n1 := abs_le.1 hN1
  have n2 := abs_le.1 hN2
  constructor
  · have e1 : (b - m + v * (ρ - b)) / s - ((e + c) / 2 - μ)
        = (tb - tM + v * (d - tb)) / s
          + ((1 - v) * (b - tb) - (m - tM) + v * (ρ - d)) / s - ((e + c) / 2 - μ) := by
      rw [← add_div]
      congr 2
      ring
    show |(b - m + v * (ρ - b)) / s - ((e + c) / 2 - μ)| ≤ _
    rw [e1, k1, abs_le]
    constructor <;> linarith only [n1.1, n1.2, c4.1, c4.2, c5.1, c5.2, c6.1, c6.2]
  · have e2 : (ρ - b + v * (b - m)) / s - -((c - e) / 2)
        = (d - tb + v * (tb - tM)) / s
          + ((ρ - d) - (1 - v) * (b - tb) - v * (m - tM)) / s - -((c - e) / 2) := by
      rw [← add_div]
      congr 2
      ring
    show |(ρ - b + v * (b - m)) / s - -((c - e) / 2)| ≤ _
    rw [e2, k2, abs_le]
    constructor <;> linarith only [n2.1, n2.2, c4.1, c4.2, c5.1, c5.2]

/-- ★★ **The boost by a velocity read elsewhere, for an event at any place.** For velocities up
to half the limiting speed that differ by at most `δ`, the two boosts of `(T, X)` differ by at
most `(|T| + 2 |X|) δ` in time and `(|X| + 2 |T|) δ` in place. -/
theorem abs_boost_sub_boost_le {T X v w δ : ℝ} (hv : |v| ≤ 1 / 2) (hw : |w| ≤ 1 / 2)
    (hδ : |w - v| ≤ δ) :
    |(lorentzBoost 1 (-w) (T, X)).1 - (lorentzBoost 1 (-v) (T, X)).1| ≤ (|T| + 2 * |X|) * δ
      ∧ |(lorentzBoost 1 (-w) (T, X)).2 - (lorentzBoost 1 (-v) (T, X)).2|
        ≤ (|X| + 2 * |T|) * δ := by
  have hg := abs_gamma_sub_le hw hv
  have hgw : 1 / Real.sqrt (1 - w ^ 2) ≤ 6 / 5 := by
    have h := five_sixths_le_sqrt hw
    rw [div_le_iff₀ (by linarith only [h])]
    linarith only [h]
  have hgw0 : 0 ≤ 1 / Real.sqrt (1 - w ^ 2) := by positivity
  obtain ⟨gw, hgwd⟩ : ∃ g, g = 1 / Real.sqrt (1 - w ^ 2) := ⟨_, rfl⟩
  obtain ⟨gv, hgvd⟩ : ∃ g, g = 1 / Real.sqrt (1 - v ^ 2) := ⟨_, rfl⟩
  rw [← hgwd] at hgw hgw0 hg
  rw [← hgvd] at hg
  have hδ0 : 0 ≤ δ := (abs_nonneg _).trans hδ
  have ha : |gw - gv| ≤ δ := hg.trans hδ
  have hc : |w * gw - v * gv| ≤ 2 * δ := by
    have e : w * gw - v * gv = (w - v) * gw + v * (gw - gv) := by ring
    rw [e]
    refine (abs_add_le _ _).trans ?_
    rw [abs_mul, abs_mul, abs_of_nonneg hgw0]
    nlinarith only [hδ, ha, hgw, hgw0, hv, abs_nonneg (w - v), abs_nonneg v,
      abs_nonneg (gw - gv)]
  rw [lorentzBoost_neg_apply, lorentzBoost_neg_apply]
  have e1 : (T + w * X) / Real.sqrt (1 - w ^ 2) - (T + v * X) / Real.sqrt (1 - v ^ 2)
      = T * (gw - gv) + X * (w * gw - v * gv) := by
    rw [hgwd, hgvd]
    ring
  have e2 : (X + w * T) / Real.sqrt (1 - w ^ 2) - (X + v * T) / Real.sqrt (1 - v ^ 2)
      = X * (gw - gv) + T * (w * gw - v * gv) := by
    rw [hgwd, hgvd]
    ring
  constructor
  · show |(T + w * X) / Real.sqrt (1 - w ^ 2) - (T + v * X) / Real.sqrt (1 - v ^ 2)| ≤ _
    rw [e1]
    refine (abs_add_le _ _).trans ?_
    rw [abs_mul, abs_mul]
    nlinarith only [ha, hc, abs_nonneg T, abs_nonneg X, abs_nonneg (gw - gv),
      abs_nonneg (w * gw - v * gv)]
  · show |(X + w * T) / Real.sqrt (1 - w ^ 2) - (X + v * T) / Real.sqrt (1 - v ^ 2)| ≤ _
    rw [e2]
    refine (abs_add_le _ _).trans ?_
    rw [abs_mul, abs_mul]
    nlinarith only [ha, hc, abs_nonneg T, abs_nonneg X, abs_nonneg (gw - gv),
      abs_nonneg (w * gw - v * gv)]

/-! ### The family's run -/

-- The index type of the five carriers is a product nested six deep; the default size limit of
-- instance synthesis is too small for its `DecidableEq`.
set_option synthInstance.maxSize 2048

/-- The earlier carriers' Hamiltonian: the messenger, the far clock, the moving clock and the
mid clock, uncoupled. -/
abbrev radHa (k M : ℕ) : Matrix ((WMi M × (WDi M × WDi M)) × WDi M) ((WMi M × (WDi M × WDi M)) ×
    WDi M) ℂ :=
  compositeH (compositeH (famDirac k M) (compositeH (famDevice k M) (famDevice k M)))
    (famDevice k M)

/-- The event's relation: the messenger is within `1000 δ` of the mid clock. -/
abbrev radEventP (k M : ℕ) : Matrix ((WMi M × (WDi M × WDi M)) × WDi M) ((WMi M × (WDi M × WDi
    M)) × WDi M) ℂ :=
  coincProj (fun k' : WMi M × (WDi M × WDi M) => (Prod.fst : WMi M → ZMod (M + 1)) k'.1)
    (fun x : WDi M => x.1.1) (wallNear (M + 1) (1000 * wallDelta k))

/-- The seven further pointers' observables: the mid clock's and the return packet's gates of
`relGm`, with the half-widths `1000 δ` and `3000 δ`, and the wall run's five gates of width
`3 δ`. -/
abbrev radGm (k M : ℕ) (gA gC gW gF : ℝ) :
    ℕ → Matrix (((WMi M × (WDi M × WDi M)) × WDi M) × WMi M) (((WMi M × (WDi M × WDi M)) × WDi M)
        × WMi M) ℂ :=
  relRadarDrive (Prod.fst : WMi M → ZMod (M + 1)) (fun x : WDi M => x.1.1) (fun x : WDi M => x.1.1)
    (fun x : WDi M => x.1.1) (Prod.fst : WMi M → ZMod (M + 1))
    (fun s s' => ¬ wallNear (M + 1) (1000 * wallDelta k) s s')
    (fun s s' => ¬ wallNear (M + 1) (3000 * wallDelta k) s' s)
    (wallNear (M + 1) (3 * wallDelta k))
    (fun s s' => ¬ wallNear (M + 1) (3 * wallDelta k) s s')
    (fun s s' => ¬ wallNear (M + 1) (3 * wallDelta k) s s')
    (fun s s' => ¬ wallNear (M + 1) (3 * wallDelta k) s s')
    (fun s s' => ¬ wallNear (M + 1) (3 * wallDelta k) s s')
    (levelSwap (WMi M)) (levelSwap (WMi M)) (levelSwap (WMi M)) gA gC gW gF

/-- **The run of the released radar arena**, from the start `(1/12, 0)` of the eight pointers:
the messenger `m`, the far clock `qf`, the moving clock `qb`, the mid clock `qa` and the return
packet `r`. Pointer `0` is the event pointer of `relWallRunAt`. Pointers `1` and `2` are the mid
clock's and the moving clock's pointers of `relWallRunAt`. Pointers `3` to `7` are the wall
run's five: the moving clock's emission, return and meeting pointers and the far clock's relay
and meeting pointers. -/
def relRadarRunAt (k M : ℕ) (gA gC gW gF : ℝ) {D : ℕ}
    (e : ((WMi M × (WDi M × WDi M)) × WDi M) × WMi M ≃ Fin (D + 1))
    (m r : GenArena (WMi M)) (qf qb qa : GenArena (WDi M)) (s : ℝ) : Tower D 7 :=
  cascadeFlow
    (contMDiff_relBase e (radHa k M) (radEventP k M) (famDirac k M)
      (scaledTrainF_periodic (1 / (16 * wallK k)))
      (arcWindow_periodic (1 / 12 + 3 / 8) (3 / 8 - 50 * wallDelta k) (3 / 8 - 100 * wallDelta k))
      (contDiff_scaledTrainF (1 / (16 * wallK k)))
      (contDiff_arcWindow (1 / 12 + 3 / 8) (3 / 8 - 50 * wallDelta k) (3 / 8 - 100 * wallDelta
          k)) 1 r)
    (contMDiff_relDrive e (radGm k M gA gC gW gF))
    (scaledTrainF_periodic 1) (contDiff_scaledTrainF 1) 7 s
    (gatedStart D 7 (idxArenaEquiv e (prodRay (prodRay (prodRay m (prodRay qf qb)) qa) r))
      (fun _ => ((((1 / 12 : ℝ) : CircleFibre)), (0 : AddCircle (1 : ℝ)))))

set_option maxHeartbeats 3200000 in
/-- ★★★ **Two events read by both observers in one run, and one boost on the two.** For every
`k ≥ 100` and every ring with `M + 1 = 4Q` sites, `M ≥ 210000 N³`, `N = 10¹⁶ k⁴`: on one arena
under one energy, the wall family's light messenger, a clock at rest at the far wall, the
family's moving clock, a clock at rest at the quarter turn and a second light packet at rest
there until the event pointer's window releases it. There are strengths such that, from the
start `(1/12, 0)` of the eight pointers, at every choice of flow times in the seven reading
windows there are seven counts of the one run with:

* **the far event** (the messenger at the far wall): the boost by `v` of the rest observer's
  coordinates `restEvent` is within `150 K/k` of the moving observer's radar coordinates
  `movingEvent`, in time and in place;
* **the mid event** (the messenger at the mid clock): the boost by the same `v` of the rest
  observer's coordinates `restEventAt` is within `150 K/k` of the moving observer's radar
  coordinates `movingEventDirect`, in time and in place;
* **the messenger's speed, read**: the far clock's reading of the messenger less the mid
  clock's is within `50 K/k` of the fabric's distance `(π/2) K` between the two clocks, so the
  speed between them is `1` within `100/(π k)`. This uses UA-25: the two rest clocks are set
  alike;
* **for `k ≥ 2000`, the velocity read from the run**: `radarVelocity` of the moving observer's
  coordinates of the far event is within `85/k` of `v`, and the boost by that read velocity
  takes the rest observer's coordinates of each of the two events within `1400 K/k` of the
  moving observer's.

`v = vRel 1 1 (1/2)` is the band velocity of the moving clock; the origin of both observers'
coordinates is their meeting at the far wall. -/
theorem released_radar_family {k : ℕ} (hk : 100 ≤ k) {M Q : ℕ}
    (hM : 210000 * wallN k ^ 2 * wallN k ≤ M) (hQ : M + 1 = 4 * Q) :
    ∃ (hψ : oddWall (L := M + 1) 1 (wallMu k) (ringLen (1200 * wallN k * wallN k))
          (Finset.Ico (600 * (wallN k : ℤ) * wallN k) (600 * (wallN k : ℤ) * wallN k + wallN k))
          (flatAmpN (wallN k)) (radarRateB k * radarTau k M / radarRateA k) ≠ 0)
      (hψR : oddWall (L := M + 1) 1 (wallMu k) (ringLen (1200 * wallN k * wallN k))
          (Finset.Ico (600 * (wallN k : ℤ) * wallN k) (600 * (wallN k : ℤ) * wallN k + wallN k))
          (flatAmpN (wallN k)) (-(Real.pi / 2) / radarRateA k) ≠ 0)
      (gA gC gW gF : ℝ)
      (hΨR : devicePacket (L := M + 1) (ringHop (1200 * wallN k * wallN k) M) 1
        (1 + wallGap k) (wallWindow (wallN k) ∪ negWin (wallWindow (wallN k)))
        (oddExt (wallWindow (wallN k)) (flatAmpN (wallN k)))
        (-(Real.pi / (2 * ringRate (1200 * wallN k * wallN k) M 0 (wallGap k)))) ≠ 0)
      (hΨV : devicePacket (L := M + 1) (ringHop (1200 * wallN k * wallN k) M) 1
        (1 + wallGap k) (flatWindow (wallN k) (wallN k) ∪ negWin (flatWindow (wallN k) (wallN k)))
        (oddExt (flatWindow (wallN k) (wallN k)) (flatAmpN (wallN k)))
        (-(Real.pi / (2 * ringRate (1200 * wallN k * wallN k) M (1 / 2) (wallGap k)))) ≠ 0),
      0 < gA ∧ 0 < gC ∧ 0 < gW ∧ 0 < gF
      ∧ ∀ (D : ℕ) (e : ((WMi M × (WDi M × WDi M)) × WDi M) × WMi M ≃ Fin (D + 1)),
        ∀ sb, relTb k M ≤ sb → sb ≤ relTc k M → ∀ sc, relTB k ≤ sc → sc ≤ relTC k →
        ∀ se, famTb k ≤ se → se ≤ famT3 k → ∀ sr, famT4 k ≤ sr → sr ≤ famT5 k →
        ∀ sμ, famTbM k M ≤ sμ → sμ ≤ famTcM k M → ∀ sρ, famTbR k M ≤ sρ → sρ ≤ famTcR k M →
        ∀ sm, famTbM k M ≤ sm → sm ≤ famTcM k M →
        ∃ Nb Nc Ne Nr Nμ Nρ Nm : ℕ,
          IsTickCount {x : Tower D 7 | towerPointers D 7 x 1 ∈ readyArc 2}
              {x : Tower D 7 | towerPointers D 7 x 1 ∈ displayArc}
              (relRadarRunAt k M gA gC gW gF e (chainRay _ hψ) (chainRay _ hψR)
                (deviceRay (deviceShift (((2 * Q : ℕ) : ZMod (M + 1))) _) (deviceShift_ne_zero _
                    hΨR))
                (deviceRay _ hΨV)
                (deviceRay (deviceShift (((Q : ℕ) : ZMod (M + 1))) _) (deviceShift_ne_zero _
                    hΨR))) sb Nb
          ∧ IsTickCount {x : Tower D 7 | towerPointers D 7 x 2 ∈ readyArc 2}
              {x : Tower D 7 | towerPointers D 7 x 2 ∈ displayArc}
              (relRadarRunAt k M gA gC gW gF e (chainRay _ hψ) (chainRay _ hψR)
                (deviceRay (deviceShift (((2 * Q : ℕ) : ZMod (M + 1))) _) (deviceShift_ne_zero _
                    hΨR))
                (deviceRay _ hΨV)
                (deviceRay (deviceShift (((Q : ℕ) : ZMod (M + 1))) _) (deviceShift_ne_zero _
                    hΨR))) sc Nc
          ∧ IsTickCount {x : Tower D 7 | towerPointers D 7 x 3 ∈ readyArc 2}
              {x : Tower D 7 | towerPointers D 7 x 3 ∈ displayArc}
              (relRadarRunAt k M gA gC gW gF e (chainRay _ hψ) (chainRay _ hψR)
                (deviceRay (deviceShift (((2 * Q : ℕ) : ZMod (M + 1))) _) (deviceShift_ne_zero _
                    hΨR))
                (deviceRay _ hΨV)
                (deviceRay (deviceShift (((Q : ℕ) : ZMod (M + 1))) _) (deviceShift_ne_zero _
                    hΨR))) se Ne
          ∧ IsTickCount {x : Tower D 7 | towerPointers D 7 x 4 ∈ readyArc 2}
              {x : Tower D 7 | towerPointers D 7 x 4 ∈ displayArc}
              (relRadarRunAt k M gA gC gW gF e (chainRay _ hψ) (chainRay _ hψR)
                (deviceRay (deviceShift (((2 * Q : ℕ) : ZMod (M + 1))) _) (deviceShift_ne_zero _
                    hΨR))
                (deviceRay _ hΨV)
                (deviceRay (deviceShift (((Q : ℕ) : ZMod (M + 1))) _) (deviceShift_ne_zero _
                    hΨR))) sr Nr
          ∧ IsTickCount {x : Tower D 7 | towerPointers D 7 x 5 ∈ readyArc 2}
              {x : Tower D 7 | towerPointers D 7 x 5 ∈ displayArc}
              (relRadarRunAt k M gA gC gW gF e (chainRay _ hψ) (chainRay _ hψR)
                (deviceRay (deviceShift (((2 * Q : ℕ) : ZMod (M + 1))) _) (deviceShift_ne_zero _
                    hΨR))
                (deviceRay _ hΨV)
                (deviceRay (deviceShift (((Q : ℕ) : ZMod (M + 1))) _) (deviceShift_ne_zero _
                    hΨR))) sμ Nμ
          ∧ IsTickCount {x : Tower D 7 | towerPointers D 7 x 6 ∈ readyArc 2}
              {x : Tower D 7 | towerPointers D 7 x 6 ∈ displayArc}
              (relRadarRunAt k M gA gC gW gF e (chainRay _ hψ) (chainRay _ hψR)
                (deviceRay (deviceShift (((2 * Q : ℕ) : ZMod (M + 1))) _) (deviceShift_ne_zero _
                    hΨR))
                (deviceRay _ hΨV)
                (deviceRay (deviceShift (((Q : ℕ) : ZMod (M + 1))) _) (deviceShift_ne_zero _
                    hΨR))) sρ Nρ
          ∧ IsTickCount {x : Tower D 7 | towerPointers D 7 x 7 ∈ readyArc 2}
              {x : Tower D 7 | towerPointers D 7 x 7 ∈ displayArc}
              (relRadarRunAt k M gA gC gW gF e (chainRay _ hψ) (chainRay _ hψR)
                (deviceRay (deviceShift (((2 * Q : ℕ) : ZMod (M + 1))) _) (deviceShift_ne_zero _
                    hΨR))
                (deviceRay _ hΨV)
                (deviceRay (deviceShift (((Q : ℕ) : ZMod (M + 1))) _) (deviceShift_ne_zero _
                    hΨR))) sm Nm
          ∧ |(lorentzBoost 1 (-vRel 1 1 (1 / 2)) (restEvent (wallGap k) Nρ Nm)).1
              - (movingEvent (wallGap k) Ne Nr Nμ).1| ≤ 150 * (wallK k / k)
          ∧ |(lorentzBoost 1 (-vRel 1 1 (1 / 2)) (restEvent (wallGap k) Nρ Nm)).2
              - (movingEvent (wallGap k) Ne Nr Nμ).2| ≤ 150 * (wallK k / k)
          ∧ |(lorentzBoost 1 (-vRel 1 1 (1 / 2)) (restEventAt (wallGap k) Nb Nρ Nm)).1
              - (movingEventDirect (wallGap k) Ne Nc Nμ).1| ≤ 150 * (wallK k / k)
          ∧ |(lorentzBoost 1 (-vRel 1 1 (1 / 2)) (restEventAt (wallGap k) Nb Nρ Nm)).2
              - (movingEventDirect (wallGap k) Ne Nc Nμ).2| ≤ 150 * (wallK k / k)
          ∧ |(restEventAt (wallGap k) Nb Nρ Nm).2 - Real.pi / 2 * wallK k|
              ≤ 50 * (wallK k / k)
          ∧ (2000 ≤ k →
            |radarVelocity (movingEvent (wallGap k) Ne Nr Nμ) - vRel 1 1 (1 / 2)| ≤ 85 / (k : ℝ)
            ∧ |(lorentzBoost 1 (-radarVelocity (movingEvent (wallGap k) Ne Nr Nμ)) (restEvent
                (wallGap k) Nρ Nm)).1
                - (movingEvent (wallGap k) Ne Nr Nμ).1| ≤ 1400 * (wallK k / k)
            ∧ |(lorentzBoost 1 (-radarVelocity (movingEvent (wallGap k) Ne Nr Nμ)) (restEvent
                (wallGap k) Nρ Nm)).2
                - (movingEvent (wallGap k) Ne Nr Nμ).2| ≤ 1400 * (wallK k / k)
            ∧ |(lorentzBoost 1 (-radarVelocity (movingEvent (wallGap k) Ne Nr Nμ)) (restEventAt
                (wallGap k) Nb Nρ Nm)).1
                - (movingEventDirect (wallGap k) Ne Nc Nμ).1| ≤ 1400 * (wallK k / k)
            ∧ |(lorentzBoost 1 (-radarVelocity (movingEvent (wallGap k) Ne Nr Nμ)) (restEventAt
                (wallGap k) Nb Nρ Nm)).2
                - (movingEventDirect (wallGap k) Ne Nc Nμ).2| ≤ 1400 * (wallK k / k)) := by
  have hX : (100 : ℝ) ≤ k := by exact_mod_cast hk
  have hX0 : (0 : ℝ) < k := by linarith only [hX]
  obtain ⟨hK0, -, -, -, -, -, -, -, -, -, -⟩ := radar_family_rates hk M
  obtain ⟨hψ, hψ0, hψR, gA, gC, hΨR, hΨV, hgA0, hgC0, HB, HC, -, -, -, -, -, -, -, Har⟩ :=
    released_wall_histories hk hM hQ
  obtain ⟨hψ', gF, gW, hΨA', hΨB', hgF0, hgW0, He, Hr, Hμ, Hρ, Hm, Har'⟩ :=
    radar_family_histories hk hM (H := 2 * Q) (by omega)
  refine ⟨hψ, hψR, gA, gC, gW, gF, hΨR, hΨV, hgA0, hgC0, hgW0, hgF0,
    fun D e sb hb1 hb2 sc hc1 hc2 se he1 he2 sr hr1 hr2 sμ hμ1 hμ2 sρ hρ1 hρ2 sm hm1 hm2 => ?_⟩
  have hslope : (scaledTrainF_periodic 1).deriv_periodic.lift (0 : AddCircle (1 : ℝ)) = -1 :=
    scaledTrainF_deriv_lift_zero 1
  have hflow := relCascade_flow e (compositeH_isHermitian (compositeH_isHermitian
      (famDirac_isHermitian k M)
          (compositeH_isHermitian (famDevice_isHermitian k M) (famDevice_isHermitian k M)))
              (famDevice_isHermitian k M))
    (coincProj_isHermitian (fun k' : WMi M × (WDi M × WDi M) => (Prod.fst : WMi M → ZMod (M + 1))
        k'.1)
          (fun x : WDi M => x.1.1) (wallNear (M + 1) (1000 * wallDelta k))) (famDirac_isHermitian
              k M)
    (scaledTrainF_periodic (1 / (16 * wallK k)))
    (arcWindow_periodic (1 / 12 + 3 / 8) (3 / 8 - 50 * wallDelta k) (3 / 8 - 100 * wallDelta k))
    (scaledTrainF_periodic 1) (contDiff_scaledTrainF (1 / (16 * wallK k)))
    (contDiff_arcWindow _ _ _) (contDiff_scaledTrainF 1) (radGm k M gA gC gW gF) 1
    (prodRay (prodRay (chainRay _ hψ) (prodRay (deviceRay (deviceShift (((2 * Q : ℕ) : ZMod (M +
        1))) _) (deviceShift_ne_zero _ hΨR))
            (deviceRay _ hΨV)))
          (deviceRay (deviceShift (((Q : ℕ) : ZMod (M + 1))) _) (deviceShift_ne_zero _ hΨR)))
              (chainRay _ hψR) (1 / 12) (0 : AddCircle (1 : ℝ))
    (ψ := fun _ => ((((1 / 12 : ℝ) : CircleFibre)), (0 : AddCircle (1 : ℝ)))) rfl
    (fun _ => scaledTrainF_lift_zero 1) 7
  have hrep : rep (((1 / 12 : ℝ) : CircleFibre)) = 1 / 12 :=
    rep_coe_of_mem_Ioc ⟨by norm_num, by norm_num⟩
  have hκeq : ∀ s : ℝ, relClock (compositeH_isHermitian (compositeH_isHermitian
      (famDirac_isHermitian k M)
          (compositeH_isHermitian (famDevice_isHermitian k M) (famDevice_isHermitian k M)))
              (famDevice_isHermitian k M))
        (coincProj_isHermitian (fun k' : WMi M × (WDi M × WDi M) => (Prod.fst : WMi M → ZMod (M +
            1)) k'.1)
          (fun x : WDi M => x.1.1) (wallNear (M + 1) (1000 * wallDelta k)))
        (scaledTrainF_periodic (1 / (16 * wallK k))) (arcWindow (1 / 12 + 3 / 8) (3 / 8 - 50 *
            wallDelta k) (3 / 8 - 100 * wallDelta k)) 1
        (prodRay (prodRay (chainRay _ hψ) (prodRay (deviceRay (deviceShift (((2 * Q : ℕ) : ZMod
            (M + 1))) _) (deviceShift_ne_zero _ hΨR))
            (deviceRay _ hΨV)))
          (deviceRay (deviceShift (((Q : ℕ) : ZMod (M + 1))) _) (deviceShift_ne_zero _ hΨR))) (1
              / 12) (0 : AddCircle (1 : ℝ)) s
      = relFamClock k M (chainRay _ hψ) (deviceRay (deviceShift (((Q : ℕ) : ZMod (M + 1))) _)
          (deviceShift_ne_zero _ hΨR)) (deviceRay _ hΨV) s := fun s =>
    relClock_congr _ _ _ _ (scaledTrainF_periodic (1 / (16 * wallK k))) _ 1 (1 / 12) (0 :
        AddCircle (1 : ℝ))
      (fun u => (relRadar_event_obs (Prod.fst : WMi M → ZMod (M + 1)) (fun x : WDi M => x.1.1)
          (wallNear (M + 1) (1000 * wallDelta k)) (famDirac_isHermitian k M)
              (famDevice_isHermitian k M) (famDevice_isHermitian k M) (famDevice_isHermitian k M)
          (scaledTrainF_periodic (1 / (16 * wallK k))) (scaledTrainF_lift_zero _) _ _ _ _ u).trans
        (relWall_event_obs (Prod.fst : WMi M → ZMod (M + 1)) (fun x : WDi M => x.1.1)
          (wallNear (M + 1) (1000 * wallDelta k)) (famDirac_isHermitian k M)
              (famDevice_isHermitian k M) (famDevice_isHermitian k M)
          (scaledTrainF_periodic (1 / (16 * wallK k))) (scaledTrainF_lift_zero _) _ _ _ u).symm) s
  obtain ⟨Nb, cb, eb⟩ := HB.exists_count (X := Tower D 7)
    (π := fun x => towerPointers D 7 x 1) (γ := (relRadarRunAt k M gA gC gW gF e (chainRay _ hψ)
        (chainRay _ hψR)
                (deviceRay (deviceShift (((2 * Q : ℕ) : ZMod (M + 1))) _) (deviceShift_ne_zero _
                    hΨR))
                (deviceRay _ hΨV)
                (deviceRay (deviceShift (((Q : ℕ) : ZMod (M + 1))) _) (deviceShift_ne_zero _
                    hΨR)))) hrep
    (fun t _ _ => by
      refine (congrArg (fun z => towerPointers D 7 z 1) (hflow t)).trans ?_
      rw [towerPointers_gatedStart]
      show pshift ((scaledTrainF_periodic 1).deriv_periodic.lift (0 : AddCircle (1 : ℝ))
        * ∫ u in (0 : ℝ)..t, -2 * arenaObs (radGm k M gA gC gW gF 0) _) _ = _
      rw [relRadar_shift_mid (Prod.fst : WMi M → ZMod (M + 1)) (fun x : WDi M => x.1.1) (fun x :
          WDi M => x.1.1) (fun x : WDi M => x.1.1)
          (Prod.fst : WMi M → ZMod (M + 1)) (wallNear (M + 1) (1000 * wallDelta k)) _ _ _ _ _ _ _
          (famDirac_isHermitian k M) (famDevice_isHermitian k M) (famDevice_isHermitian k M)
              (famDevice_isHermitian k M) (famDirac_isHermitian k M)
          (scaledTrainF_periodic (1 / (16 * wallK k))) (scaledTrainF_lift_zero _), hslope,
              neg_one_mul]) sb hb1 hb2
  obtain ⟨Nc, cc, ec⟩ := HC.exists_count (X := Tower D 7)
    (π := fun x => towerPointers D 7 x 2) (γ := (relRadarRunAt k M gA gC gW gF e (chainRay _ hψ)
        (chainRay _ hψR)
                (deviceRay (deviceShift (((2 * Q : ℕ) : ZMod (M + 1))) _) (deviceShift_ne_zero _
                    hΨR))
                (deviceRay _ hΨV)
                (deviceRay (deviceShift (((Q : ℕ) : ZMod (M + 1))) _) (deviceShift_ne_zero _
                    hΨR)))) hrep
    (fun t _ _ => by
      refine (congrArg (fun z => towerPointers D 7 z 2) (hflow t)).trans ?_
      rw [towerPointers_gatedStart]
      show pshift ((scaledTrainF_periodic 1).deriv_periodic.lift (0 : AddCircle (1 : ℝ))
        * ∫ u in (0 : ℝ)..t, -2 * arenaObs (radGm k M gA gC gW gF 1) _) _ = _
      rw [relRadar_shift_ret (Prod.fst : WMi M → ZMod (M + 1)) (fun x : WDi M => x.1.1) (fun x :
          WDi M => x.1.1) (fun x : WDi M => x.1.1)
          (Prod.fst : WMi M → ZMod (M + 1)) (wallNear (M + 1) (1000 * wallDelta k)) _ _ _ _ _ _ _
          (famDirac_isHermitian k M) (famDevice_isHermitian k M) (famDevice_isHermitian k M)
              (famDevice_isHermitian k M) (famDirac_isHermitian k M)
          (scaledTrainF_periodic (1 / (16 * wallK k))) (scaledTrainF_lift_zero _), hslope,
              neg_one_mul]
      simp only [hκeq]
      rfl) sc hc1 hc2
  obtain ⟨Ne, ce, be⟩ := He.exists_count (X := Tower D 7)
    (π := fun x => towerPointers D 7 x 3) (γ := (relRadarRunAt k M gA gC gW gF e (chainRay _ hψ)
        (chainRay _ hψR)
                (deviceRay (deviceShift (((2 * Q : ℕ) : ZMod (M + 1))) _) (deviceShift_ne_zero _
                    hΨR))
                (deviceRay _ hΨV)
                (deviceRay (deviceShift (((Q : ℕ) : ZMod (M + 1))) _) (deviceShift_ne_zero _
                    hΨR)))) hrep
    (fun t _ _ => by
      refine (congrArg (fun z => towerPointers D 7 z 3) (hflow t)).trans ?_
      rw [towerPointers_gatedStart]
      show pshift ((scaledTrainF_periodic 1).deriv_periodic.lift (0 : AddCircle (1 : ℝ))
        * ∫ u in (0 : ℝ)..t, -2 * arenaObs (radGm k M gA gC gW gF 2) _) _ = _
      rw [relRadar_shift_emit (Prod.fst : WMi M → ZMod (M + 1)) (fun x : WDi M => x.1.1) (fun x :
          WDi M => x.1.1) (fun x : WDi M => x.1.1)
          (Prod.fst : WMi M → ZMod (M + 1)) (wallNear (M + 1) (1000 * wallDelta k)) _ _ _ _ _ _ _
          (famDirac_isHermitian k M) (famDevice_isHermitian k M) (famDevice_isHermitian k M)
              (famDevice_isHermitian k M) (famDirac_isHermitian k M)
          (scaledTrainF_periodic (1 / (16 * wallK k))) (scaledTrainF_lift_zero _), hslope,
              neg_one_mul]) se he1 he2
  obtain ⟨Nr, cr, br⟩ := Hr.exists_count (X := Tower D 7)
    (π := fun x => towerPointers D 7 x 4) (γ := (relRadarRunAt k M gA gC gW gF e (chainRay _ hψ)
        (chainRay _ hψR)
                (deviceRay (deviceShift (((2 * Q : ℕ) : ZMod (M + 1))) _) (deviceShift_ne_zero _
                    hΨR))
                (deviceRay _ hΨV)
                (deviceRay (deviceShift (((Q : ℕ) : ZMod (M + 1))) _) (deviceShift_ne_zero _
                    hΨR)))) hrep
    (fun t _ _ => by
      refine (congrArg (fun z => towerPointers D 7 z 4) (hflow t)).trans ?_
      rw [towerPointers_gatedStart]
      show pshift ((scaledTrainF_periodic 1).deriv_periodic.lift (0 : AddCircle (1 : ℝ))
        * ∫ u in (0 : ℝ)..t, -2 * arenaObs (radGm k M gA gC gW gF 3) _) _ = _
      rw [relRadar_shift_back (Prod.fst : WMi M → ZMod (M + 1)) (fun x : WDi M => x.1.1) (fun x :
          WDi M => x.1.1) (fun x : WDi M => x.1.1)
          (Prod.fst : WMi M → ZMod (M + 1)) (wallNear (M + 1) (1000 * wallDelta k)) _ _ _ _ _ _ _
          (famDirac_isHermitian k M) (famDevice_isHermitian k M) (famDevice_isHermitian k M)
              (famDevice_isHermitian k M) (famDirac_isHermitian k M)
          (scaledTrainF_periodic (1 / (16 * wallK k))) (scaledTrainF_lift_zero _), hslope,
              neg_one_mul]) sr hr1 hr2
  obtain ⟨Nμ, cμ, bμ⟩ := Hμ.exists_count (X := Tower D 7)
    (π := fun x => towerPointers D 7 x 5) (γ := (relRadarRunAt k M gA gC gW gF e (chainRay _ hψ)
        (chainRay _ hψR)
                (deviceRay (deviceShift (((2 * Q : ℕ) : ZMod (M + 1))) _) (deviceShift_ne_zero _
                    hΨR))
                (deviceRay _ hΨV)
                (deviceRay (deviceShift (((Q : ℕ) : ZMod (M + 1))) _) (deviceShift_ne_zero _
                    hΨR)))) hrep
    (fun t _ _ => by
      refine (congrArg (fun z => towerPointers D 7 z 5) (hflow t)).trans ?_
      rw [towerPointers_gatedStart]
      show pshift ((scaledTrainF_periodic 1).deriv_periodic.lift (0 : AddCircle (1 : ℝ))
        * ∫ u in (0 : ℝ)..t, -2 * arenaObs (radGm k M gA gC gW gF 4) _) _ = _
      rw [relRadar_shift_meetB (Prod.fst : WMi M → ZMod (M + 1)) (fun x : WDi M => x.1.1) (fun x
          : WDi M => x.1.1) (fun x : WDi M => x.1.1)
          (Prod.fst : WMi M → ZMod (M + 1)) (wallNear (M + 1) (1000 * wallDelta k)) _ _ _ _ _ _ _
          (famDirac_isHermitian k M) (famDevice_isHermitian k M) (famDevice_isHermitian k M)
              (famDevice_isHermitian k M) (famDirac_isHermitian k M)
          (scaledTrainF_periodic (1 / (16 * wallK k))) (scaledTrainF_lift_zero _), hslope,
              neg_one_mul]) sμ hμ1 hμ2
  obtain ⟨Nρ, cρ, bρ⟩ := Hρ.exists_count (X := Tower D 7)
    (π := fun x => towerPointers D 7 x 6) (γ := (relRadarRunAt k M gA gC gW gF e (chainRay _ hψ)
        (chainRay _ hψR)
                (deviceRay (deviceShift (((2 * Q : ℕ) : ZMod (M + 1))) _) (deviceShift_ne_zero _
                    hΨR))
                (deviceRay _ hΨV)
                (deviceRay (deviceShift (((Q : ℕ) : ZMod (M + 1))) _) (deviceShift_ne_zero _
                    hΨR)))) hrep
    (fun t _ _ => by
      refine (congrArg (fun z => towerPointers D 7 z 6) (hflow t)).trans ?_
      rw [towerPointers_gatedStart]
      show pshift ((scaledTrainF_periodic 1).deriv_periodic.lift (0 : AddCircle (1 : ℝ))
        * ∫ u in (0 : ℝ)..t, -2 * arenaObs (radGm k M gA gC gW gF 5) _) _ = _
      rw [relRadar_shift_relay (Prod.fst : WMi M → ZMod (M + 1)) (fun x : WDi M => x.1.1) (fun x
          : WDi M => x.1.1) (fun x : WDi M => x.1.1)
          (Prod.fst : WMi M → ZMod (M + 1)) (wallNear (M + 1) (1000 * wallDelta k)) _ _ _ _ _ _ _
          (famDirac_isHermitian k M) (famDevice_isHermitian k M) (famDevice_isHermitian k M)
              (famDevice_isHermitian k M) (famDirac_isHermitian k M)
          (scaledTrainF_periodic (1 / (16 * wallK k))) (scaledTrainF_lift_zero _), hslope,
              neg_one_mul]) sρ hρ1 hρ2
  obtain ⟨Nm, cm, bm⟩ := Hm.exists_count (X := Tower D 7)
    (π := fun x => towerPointers D 7 x 7) (γ := (relRadarRunAt k M gA gC gW gF e (chainRay _ hψ)
        (chainRay _ hψR)
                (deviceRay (deviceShift (((2 * Q : ℕ) : ZMod (M + 1))) _) (deviceShift_ne_zero _
                    hΨR))
                (deviceRay _ hΨV)
                (deviceRay (deviceShift (((Q : ℕ) : ZMod (M + 1))) _) (deviceShift_ne_zero _
                    hΨR)))) hrep
    (fun t _ _ => by
      refine (congrArg (fun z => towerPointers D 7 z 7) (hflow t)).trans ?_
      rw [towerPointers_gatedStart]
      show pshift ((scaledTrainF_periodic 1).deriv_periodic.lift (0 : AddCircle (1 : ℝ))
        * ∫ u in (0 : ℝ)..t, -2 * arenaObs (radGm k M gA gC gW gF 6) _) _ = _
      rw [relRadar_shift_meetF (Prod.fst : WMi M → ZMod (M + 1)) (fun x : WDi M => x.1.1) (fun x
          : WDi M => x.1.1) (fun x : WDi M => x.1.1)
          (Prod.fst : WMi M → ZMod (M + 1)) (wallNear (M + 1) (1000 * wallDelta k)) _ _ _ _ _ _ _
          (famDirac_isHermitian k M) (famDevice_isHermitian k M) (famDevice_isHermitian k M)
              (famDevice_isHermitian k M) (famDirac_isHermitian k M)
          (scaledTrainF_periodic (1 / (16 * wallK k))) (scaledTrainF_lift_zero _), hslope,
              neg_one_mul]) sm hm1 hm2
  obtain ⟨-, -, db, dc⟩ := Har 0 le_rfl zero_le_one Nb Nc (by rw [add_zero]; exact eb)
    (by rw [add_zero]; exact ec)
  rw [add_zero] at db dc
  obtain ⟨y1, y2, de, dμ, dρ, dm⟩ := Har' Ne Nr Nμ Nρ Nm be br bμ bρ bm
  have hv := vRel_half_one
  have hv2 := two_fifths_le_vRel_half_one
  have hπ3 := Real.pi_gt_d2
  have hπ4 := Real.pi_lt_d2
  have hq0 : 0 < wallK k / (k : ℝ) := div_pos hK0 hX0
  have hs : 89 / 100 ≤ Real.sqrt (1 - vRel 1 1 (1 / 2) ^ 2) :=
    Real.le_sqrt_of_sq_le (by nlinarith only [hv.1, hv.2])
  have hs0 : 0 < Real.sqrt (1 - vRel 1 1 (1 / 2) ^ 2) := by linarith only [hs]
  obtain ⟨z1, z2⟩ := radar_lorentz_error_at (v := vRel 1 1 (1 / 2)) (tM := Real.pi * wallK k /
      vRel 1 1 (1 / 2))
    (tb := Real.pi / 2 * wallK k) (tA := Real.pi * wallK k / (1 + vRel 1 1 (1 / 2)))
    (d := Real.pi * wallK k) hv.1 (by linarith only [hv.2])
    (by rw [mul_div_cancel₀ _ hv.1.ne'])
    (by
      have h1v : (1 : ℝ) + vRel 1 1 (1 / 2) ≠ 0 := by linarith only [hv.1]
      field_simp)
    de dc dμ db dρ dm
  have h77 : (25 * (wallK k / k) + 25 * (wallK k / k) + 27 * (wallK k / k))
      / Real.sqrt (1 - vRel 1 1 (1 / 2) ^ 2) ≤ 87 * (wallK k / k) := by
    rw [div_le_iff₀ hs0]
    nlinarith only [hs, hq0]
  obtain ⟨A77, hA77⟩ : ∃ x : ℝ, x = (25 * (wallK k / k) + 25 * (wallK k / k)
      + 27 * (wallK k / k)) / Real.sqrt (1 - vRel 1 1 (1 / 2) ^ 2) := ⟨_, rfl⟩
  rw [← hA77] at h77 z1 z2
  have w1 : |(lorentzBoost 1 (-vRel 1 1 (1 / 2)) (restEventAt (wallGap k) Nb Nρ Nm)).1
      - (movingEventDirect (wallGap k) Ne Nc Nμ).1| ≤ 150 * (wallK k / k) :=
    z1.trans (by linarith only [h77, hq0])
  have w2 : |(lorentzBoost 1 (-vRel 1 1 (1 / 2)) (restEventAt (wallGap k) Nb Nρ Nm)).2
      - (movingEventDirect (wallGap k) Ne Nc Nμ).2| ≤ 150 * (wallK k / k) :=
    z2.trans (by linarith only [h77, hq0])
  have y1 : |(lorentzBoost 1 (-vRel 1 1 (1 / 2)) (restEvent (wallGap k) Nρ Nm)).1
      - (movingEvent (wallGap k) Ne Nr Nμ).1| ≤ 150 * (wallK k / k) := y1
  have y2 : |(lorentzBoost 1 (-vRel 1 1 (1 / 2)) (restEvent (wallGap k) Nρ Nm)).2
      - (movingEvent (wallGap k) Ne Nr Nμ).2| ≤ 150 * (wallK k / k) := y2
  have sp1 : |(restEventAt (wallGap k) Nb Nρ Nm).2 - Real.pi / 2 * wallK k|
      ≤ 50 * (wallK k / k) := by
    have a := abs_le.1 db
    have b := abs_le.1 dρ
    show |(Nρ : ℝ) * (2 * Real.pi) / wallGap k - (Nb : ℝ) * (2 * Real.pi) / wallGap k
      - Real.pi / 2 * wallK k| ≤ _
    rw [abs_le]
    constructor <;> linarith only [a.1, a.2, b.1, b.2]
  refine ⟨Nb, Nc, Ne, Nr, Nμ, Nρ, Nm, cb, cc, ce, cr, cμ, cρ, cm, y1, y2, w1, w2, sp1,
    fun hk2 => ?_⟩
  -- the velocity read from the far event's records
  have hX2 : (2000 : ℝ) ≤ k := by exact_mod_cast hk2
  have hq2 : wallK k / (k : ℝ) ≤ wallK k / 2000 := by
    rw [div_le_div_iff₀ hX0 (by norm_num)]
    nlinarith only [hX2, hK0]
  have hqk : wallK k / (k : ℝ) * k = wallK k := div_mul_cancel₀ _ hX0.ne'
  have hπK : 0 < Real.pi * wallK k := mul_pos Real.pi_pos hK0
  have hi1 : 20 / 9 * (Real.pi * wallK k) ≤ Real.pi * wallK k / vRel 1 1 (1 / 2) := by
    rw [le_div_iff₀ hv.1]
    nlinarith only [hv.2, hπK]
  have hi2 : Real.pi * wallK k / vRel 1 1 (1 / 2) ≤ 5 / 2 * (Real.pi * wallK k) := by
    rw [div_le_iff₀ hv.1]
    nlinarith only [hv2, hπK]
  have hπK1 : 314 / 100 * wallK k ≤ Real.pi * wallK k :=
    mul_le_mul_of_nonneg_right (by linarith only [hπ3]) hK0.le
  have hπK2 : Real.pi * wallK k ≤ 315 / 100 * wallK k :=
    mul_le_mul_of_nonneg_right (by linarith only [hπ4]) hK0.le
  obtain ⟨ρ', hρ'⟩ : ∃ x : ℝ, x = (Nρ : ℝ) * (2 * Real.pi) / wallGap k := ⟨_, rfl⟩
  obtain ⟨m', hm'⟩ : ∃ x : ℝ, x = (Nm : ℝ) * (2 * Real.pi) / wallGap k := ⟨_, rfl⟩
  obtain ⟨b', hb'⟩ : ∃ x : ℝ, x = (Nb : ℝ) * (2 * Real.pi) / wallGap k := ⟨_, rfl⟩
  rw [← hρ'] at dρ
  rw [← hm'] at dm
  rw [← hb'] at db
  have aρ := abs_le.1 dρ
  have am := abs_le.1 dm
  have ab := abs_le.1 db
  have eR : restEvent (wallGap k) Nρ Nm = (ρ' - m', 0) := by
    rw [hρ', hm']
    rfl
  have eA : restEventAt (wallGap k) Nb Nρ Nm = (b' - m', ρ' - b') := by
    rw [hρ', hm', hb']
    rfl
  have hTn : ρ' - m' ≤ -(37 / 10 * wallK k) := by
    linarith only [aρ.2, am.1, hi1, hπK1, hq2, hK0]
  have hTl : -(24 / 5 * wallK k) ≤ ρ' - m' := by
    linarith only [aρ.1, am.2, hi2, hπK2, hq2, hK0]
  have hTabs : |ρ' - m'| ≤ 24 / 5 * wallK k := by
    rw [abs_le]
    constructor <;> linarith only [hTn, hTl, hK0]
  have hL : 37 / 10 * wallK k ≤ |ρ' - m'| := by
    rw [abs_of_nonpos (by linarith only [hTn, hK0])]
    linarith only [hTn]
  rw [eR] at y1 y2
  have rv := radarVelocity_sub_le (L := 37 / 10 * wallK k)
    (by rw [abs_of_pos hv.1]; linarith only [hv.2]) hL
    (by linarith only [hq2, hK0]) y1 y2
  have h85 : (85 : ℝ) / k ≤ 85 / 2000 := by
    rw [div_le_div_iff₀ hX0 (by norm_num)]
    linarith only [hX2]
  have h850 : (0 : ℝ) ≤ 85 / k := by positivity
  have hwδ : |radarVelocity (movingEvent (wallGap k) Ne Nr Nμ) - vRel 1 1 (1 / 2)| ≤ 85 / (k : ℝ)
      := by
    refine rv.2.2.trans ?_
    rw [div_le_div_iff₀ (by linarith only [hq2, hK0]) hX0]
    have e : (150 * (wallK k / k) + 150 * (wallK k / k)) * k = 300 * (wallK k / k * k) := by
      ring
    rw [e, hqk]
    linarith only [hq2, hK0]
  have hv12 : |vRel 1 1 (1 / 2)| ≤ 1 / 2 := by
    rw [abs_of_pos hv.1]
    linarith only [hv.2]
  obtain ⟨dk, hdk⟩ : ∃ x : ℝ, x = 85 / (k : ℝ) := ⟨_, rfl⟩
  have hwd : |radarVelocity (movingEvent (wallGap k) Ne Nr Nμ) - vRel 1 1 (1 / 2)| ≤ dk := by
    rw [hdk]
    exact hwδ
  have hdk0 : 0 ≤ dk := by
    rw [hdk]
    exact h850
  have hdk2 : dk ≤ 85 / 2000 := by
    rw [hdk]
    exact h85
  have hw12 : |radarVelocity (movingEvent (wallGap k) Ne Nr Nμ)| ≤ 1 / 2 := by
    have a := abs_le.1 hwd
    rw [abs_le]
    constructor <;> linarith only [a.1, a.2, hv.1, hv.2, hdk2]
  have hδK : ∀ c : ℝ, c * wallK k * dk = 85 * c * (wallK k / k) := fun c => by
    rw [hdk]
    ring
  obtain ⟨f1, f2⟩ := abs_boost_sub_boost_le (T := ρ' - m') (X := 0) hv12 hw12 hwd
  rw [abs_zero, mul_zero, add_zero] at f1
  rw [abs_zero, zero_add] at f2
  have f0 : |ρ' - m'| * dk ≤ 408 * (wallK k / k) := by
    have := mul_le_mul_of_nonneg_right hTabs hdk0
    rw [hδK] at this
    linarith only [this]
  have hXb : |ρ' - b'| ≤ 8 / 5 * wallK k := by
    rw [abs_le]
    constructor <;> linarith only [aρ.1, aρ.2, ab.1, ab.2, hπK1, hπK2, hq2, hK0]
  have hTb : |b' - m'| ≤ 32 / 5 * wallK k := by
    rw [abs_le]
    constructor <;> linarith only [ab.1, ab.2, am.1, am.2, hi1, hi2, hπK1, hπK2, hq2, hK0]
  obtain ⟨g1, g2⟩ := abs_boost_sub_boost_le (T := b' - m') (X := ρ' - b') hv12 hw12 hwd
  have g0 : |b' - m'| * dk ≤ 544 * (wallK k / k) := by
    have := mul_le_mul_of_nonneg_right hTb hdk0
    rw [hδK] at this
    linarith only [this]
  have g0' : |ρ' - b'| * dk ≤ 136 * (wallK k / k) := by
    have := mul_le_mul_of_nonneg_right hXb hdk0
    rw [hδK] at this
    linarith only [this]
  rw [eA] at w1 w2
  rw [eR, eA]
  refine ⟨hwδ, ?_, ?_, ?_, ?_⟩
  · exact (abs_sub_le _ _ _).trans ((add_le_add f1 y1).trans (by linarith only [f0, hq0]))
  · exact (abs_sub_le _ _ _).trans ((add_le_add f2 y2).trans (by linarith only [f0, hq0]))
  · exact (abs_sub_le _ _ _).trans ((add_le_add g1 w1).trans (by linarith only [g0, g0', hq0]))
  · exact (abs_sub_le _ _ _).trans ((add_le_add g2 w2).trans (by linarith only [g0, g0', hq0]))

end CSD.RecordLayer

end
