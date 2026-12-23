/-
Copyright (c) 2026 Zayn Blore. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zayn Blore
-/
module

public import CsdLean4.RecordLayer.FastestRecordArrival
public import CsdLean4.RecordLayer.RecordSpeedResources
public import CsdLean4.RecordLayer.UnifiedArrivalRecord

/-!
# A massless packet and one arc: the two times

**Category:** 7-SigmaLayer (the record layer). BACKLOG #447, RS6 ("The limiting speed of
physical information"), Tasks B and C, the instance; obligation UO-32, both halves, for the
weight on one arc and for a pointer coupled to it. No new assumption.

`RecordLayer/FastestRecordArrival.lean` has the two halves in two geometries. Here they are
put on one arc of the ring. The source is the set `srcSites L r` of sites within ring distance
`r` of the site `0`; the detector is the arc `arcSites L φ θ` of sites whose angle is within
`θ` of `φ`.

## The geometry

* `cos_le_cos_of_mem`, `siteAngle_nonneg`, `siteAngle_lt`;
* `srcSites`, `arcSites`, `mem_srcSites`, `mem_arcSites`;
* `cos_le_of_not_mem_srcSites` — off the source a site's angle has cosine at most
  `cos(2π r/L)`;
* `cos_le_of_not_mem_arcSites` — off the arc a site is at an angle of at least `θ/2` from any
  point within `θ/2` of `φ`;
* `cos_le_of_mem_arcSites` — on the arc a site is at an angle of at least `δ` from any point
  between `φ + θ + δ − 2π` and `φ − θ − δ`;
* `le_ringDist0_of_mem_arcSites` — the arc is at ring distance at least `L (φ − θ)/(2π)`.

## The weight on the arc

* ★★★ `massless_arc_window` — for the normalised massless packet of `massless_record_two_sided`,
  `0 < θ ≤ φ`, `φ + θ ≤ π`, `0 < r ≤ L/2`:
  1. *not before:* at every `t ≥ 0` and `λ ≥ 0`,
     `√(weight on the arc) ≤ exp(−λ (L (φ − θ)/(2π) − r) + (c L/ℓ) sinh(λ) t)
     + √((1 − Re T(0))/(1 − cos(2π r/L)))`;
  2. *outside a faster cone:* for `ε > 0` and `(c L/ℓ + ε) t ≤ L (φ − θ)/(2π) − r`, the first
     term is at most `exp(−κ t)`, `κ = coneRate (c L/(2ℓ)) ε · ε/2`;
  3. *arrival:* at every `t` with `|Ω t − φ| ≤ θ/2`, `Ω = (2π/ℓ) c cos(a p₀)`, the weight on
     the arc is at least `1 − (1 − Re T(0) + |t| · masslessErr)/(1 − cos(θ/2))`.

## A pointer's record

* `detectTime_le_of_weights`, `le_detectTime_of_weights` — for a response
  `δ(t) = −2z ∫₀ᵗ (f − g)`: an upper and a lower bound on the earliest time at a resolution;
* `arcResponse` — the pointer of strength `z` coupled to the arc, on the fibre where its
  profile vanishes: its displacement from the packet less its displacement from the same
  packet delayed by `τ`;
* ★★★ `massless_pointer_record_window` — **the record's time, from both sides.** If over
  `[t_a, t_b]` the packet's predicted position is within `θ/2` of `φ`, and over `[0, t_b]` the
  delayed packet's is at least `δ` away from the arc, then with the two weights' bounds
  `η_A`, `η_B` and `r ≤ 2|z| ((1 − η_A − η_B)(t_b − t_a) − η_B t_a)` the earliest time at
  which the pointer tells the two preparations apart at the resolution `r` is at most `t_b`;
  and it is at least any `t₀` such that both weights stay at most `m` on `[0, t₀]` and
  `2|z| m t₀ < r`.

## The two times, in units of length

With the spacing `a = ℓ/L`: the arc's centre is at the distance `φ ℓ/(2π)` and its near edge
at `(φ − θ) ℓ/(2π)`; the source's radius is `r a`. The predicted position reaches the centre
at `t₊ = φ ℓ/(2π c cos(a p₀))`, so distance over `t₊` is `c cos(a p₀)`, within `c (a p₀)²/2`
of `c`. The cone's exponent is `−(λ/a) (distance of the near edge − r a − c (sinh λ/λ) t)`.
Along a family with `a → 0`, `θ → 0` and `r a → 0`, both ratios of distance to time tend to
`c`.

## Exact scope

* **The limit is described, not proved as a limit.** The bounds are explicit at every member;
  no `Tendsto` statement is made.
* **The pointer is on the fibre where its profile vanishes** (it does not act back). The
  upper bound with the pointer acting back is `RecordLayer/RecordSpeedResources.lean`, for a
  kick; here the two preparations are two packets.
* **The second preparation is the same packet delayed.** Both are localised near the site
  `0`; they are not equal off a bounded region, and the tails are in the bounds.
* **The lower bound on the earliest time is stated with a bound `m` on the two weights**; `m`
  is supplied by conjunct 1 of `massless_arc_window` for each packet.
* **Massless, right-moving, one dimension, the ring of `M + 1` sites for the pointer.**

References: `specs/BACKLOG.md` #447 (RS6), #278, #445 (RS5);
`specs/unified-record-spacetime-plan.md`
(§9.7, UO-32, UD-372, UD-373, UD-374, UD-376); `RecordLayer/FastestRecordArrival.lean`
(`massless_record_two_sided`); `RecordLayer/DiracMasslessTails.lean`
(`regionWeight_massless_le`); `RecordLayer/SharpDiracCone.lean` (`ringDist0`, `coneRate`,
`two_mul_sinh_coneRate_le`); `RecordLayer/UnifiedArrivalRecord.lean`
(`arenaObs_regionProj_free_chainRay`, `regionProj`); `RecordLayer/OperationalInfluence.lean`
(`detectTime`); `CV/DiracMassless.lean` (`dirac_massless_limit`, `masslessErr`);
`specs/future-work.md`.
-/

@[expose] public section

noncomputable section

open CSD.CV CSD.LF4 CSD.SigmaLayer Matrix.UnitaryGroup MeasureTheory NormedSpace Set
open scoped Matrix Matrix.Norms.L2Operator
open scoped Topology Kronecker

namespace CSD.RecordLayer

/-! ### The geometry of one arc -/

/-- On `[δ, 2π − δ]` the cosine is at most `cos δ`. -/
theorem cos_le_cos_of_mem {δ y : ℝ} (hδ0 : 0 ≤ δ) (h1 : δ ≤ y) (h2 : y ≤ 2 * Real.pi - δ) :
    Real.cos y ≤ Real.cos δ := by
  rcases le_total y Real.pi with h | h
  · exact Real.cos_le_cos_of_nonneg_of_le_pi hδ0 h h1
  · rw [← Real.cos_two_pi_sub y]
    exact Real.cos_le_cos_of_nonneg_of_le_pi hδ0 (by linarith) (by linarith)

section Geometry

variable {L : ℕ} [NeZero L]

omit [NeZero L] in
theorem siteAngle_nonneg (k : ZMod L) : 0 ≤ 2 * Real.pi * (k.val : ℝ) / L := by
  have := Real.pi_pos
  positivity

theorem siteAngle_lt (k : ZMod L) : 2 * Real.pi * (k.val : ℝ) / L < 2 * Real.pi := by
  have hπ := Real.pi_pos
  have hL : (0 : ℝ) < L := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne L)
  have hk : (k.val : ℝ) < L := by exact_mod_cast ZMod.val_lt k
  rw [div_lt_iff₀ hL]
  nlinarith

open Classical in
/-- **The source**: the sites within ring distance `r` of the site `0`. -/
def srcSites (L : ℕ) [NeZero L] (r : ℝ) : Finset (ZMod L) :=
  Finset.univ.filter fun k => ringDist0 L k ≤ r

open Classical in
/-- **The arc**: the sites whose angle `2π k/L` is within `θ` of `φ`. -/
def arcSites (L : ℕ) [NeZero L] (φ θ : ℝ) : Finset (ZMod L) :=
  Finset.univ.filter fun k => |2 * Real.pi * (k.val : ℝ) / L - φ| ≤ θ

theorem mem_srcSites {r : ℝ} {k : ZMod L} : k ∈ srcSites L r ↔ ringDist0 L k ≤ r := by
  simp [srcSites]

theorem mem_arcSites {φ θ : ℝ} {k : ZMod L} :
    k ∈ arcSites L φ θ ↔ |2 * Real.pi * (k.val : ℝ) / L - φ| ≤ θ := by
  simp [arcSites]

/-- Off the source a site's angle has cosine at most `cos(2π r/L)`. -/
theorem cos_le_of_not_mem_srcSites {r : ℝ} (hr0 : 0 ≤ r) {k : ZMod L}
    (hk : k ∉ srcSites L r) :
    Real.cos (2 * Real.pi * (k.val : ℝ) / L) ≤ Real.cos (2 * Real.pi * r / L) := by
  have hπ := Real.pi_pos
  have hL : (0 : ℝ) < L := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne L)
  rw [mem_srcSites, not_le, ringDist0, lt_min_iff] at hk
  refine cos_le_cos_of_mem (by positivity) ?_ ?_
  · rw [div_le_div_iff_of_pos_right hL]
    nlinarith [hk.1]
  · have e : 2 * Real.pi - 2 * Real.pi * r / L = 2 * Real.pi * ((L : ℝ) - r) / L := by
      field_simp
    rw [e, div_le_div_iff_of_pos_right hL]
    nlinarith [hk.2]

/-- Off the arc a site is at an angle of at least `θ/2` from any point within `θ/2` of `φ`. -/
theorem cos_le_of_not_mem_arcSites {φ θ s : ℝ} (hθ : 0 < θ) (hθφ : θ ≤ φ)
    (hφ : φ + θ / 2 ≤ Real.pi) (hs : |s - φ| ≤ θ / 2) {k : ZMod L}
    (hk : k ∉ arcSites L φ θ) :
    Real.cos (2 * Real.pi * (k.val : ℝ) / L - s) ≤ Real.cos (θ / 2) := by
  have hπ := Real.pi_pos
  have h0 := siteAngle_nonneg k
  have h1 := siteAngle_lt k
  have hs' := abs_le.1 hs
  rw [mem_arcSites, not_le, lt_abs] at hk
  rcases hk with hk | hk
  · exact cos_le_cos_of_mem (by linarith) (by linarith) (by linarith)
  · rw [← Real.cos_neg]
    exact cos_le_cos_of_mem (by linarith) (by linarith) (by linarith)

/-- On the arc a site is at an angle of at least `δ` from any point between
`φ + θ + δ − 2π` and `φ − θ − δ`. -/
theorem cos_le_of_mem_arcSites {φ θ δ s : ℝ} (hδ : 0 ≤ δ) (hs1 : φ + θ + δ - 2 * Real.pi ≤ s)
    (hs2 : s ≤ φ - θ - δ) {k : ZMod L} (hk : k ∈ arcSites L φ θ) :
    Real.cos (2 * Real.pi * (k.val : ℝ) / L - s) ≤ Real.cos δ := by
  have hk' := abs_le.1 (mem_arcSites.1 hk)
  exact cos_le_cos_of_mem hδ (by linarith) (by linarith)

/-- The arc is at ring distance at least `L (φ − θ)/(2π)` from the site `0`. -/
theorem le_ringDist0_of_mem_arcSites {φ θ : ℝ} (hφ : φ + θ ≤ Real.pi) {k : ZMod L}
    (hk : k ∈ arcSites L φ θ) : (L : ℝ) * (φ - θ) / (2 * Real.pi) ≤ ringDist0 L k := by
  have hπ := Real.pi_pos
  have hL : (0 : ℝ) < L := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne L)
  have hk' := abs_le.1 (mem_arcSites.1 hk)
  have e1 : (φ - θ) * L ≤ 2 * Real.pi * (k.val : ℝ) := by
    have := hk'.1
    rw [le_sub_iff_add_le, le_div_iff₀ hL] at this
    linarith
  have e2 : 2 * Real.pi * (k.val : ℝ) ≤ (φ + θ) * L := by
    have := hk'.2
    rw [sub_le_iff_le_add, div_le_iff₀ hL] at this
    linarith
  rw [ringDist0, le_min_iff, div_le_iff₀ (by positivity), div_le_iff₀ (by positivity)]
  constructor
  · nlinarith
  · nlinarith

end Geometry

/-! ### The weight on the arc -/

section Window

variable {L : ℕ} [NeZero L]

omit [NeZero L] in
/-- A weight less a constant changes along an edge as the weight does. -/
theorem edgeLip_sub_const {w : ZMod L → ℝ} (hw : EdgeLip w) (r : ℝ) :
    EdgeLip fun k => w k - r := fun j => by
  have h := hw j
  show |w (j + 1) - r - (w j - r)| ≤ 1
  rwa [sub_sub_sub_cancel_right]

/-- ★★★ **A massless packet and one arc: not before, and arrival.** The normalised massless
packet of `massless_record_two_sided`; the arc of half-width `θ` about the angle `φ`,
`0 < θ ≤ φ`, `φ + θ ≤ π`; the source of radius `0 < r ≤ L/2` about the site `0`. -/
theorem massless_arc_window {c ℓ D p₀ : ℝ} (hc : 0 < c) (hℓ : 0 < ℓ) (hD0 : 0 ≤ D)
    {W : Finset ℤ} {lo : ℤ} (hWin : ∀ m ∈ W, lo ≤ m ∧ m + 1 < lo + L) (hR : RightWindow L W)
    (hWD : ∀ m ∈ W, |2 * Real.pi * m / ℓ - p₀| ≤ D) (β : ℤ → ℂ)
    (hβ : ∑ m ∈ W, ‖β m‖ ^ 2 = 1) {φ θ r : ℝ} (hθ : 0 < θ) (hθφ : θ ≤ φ)
    (hφ : φ + θ ≤ Real.pi) (hr0 : 0 < r) (hr : r ≤ (L : ℝ) / 2) :
    (∀ t : ℝ, 0 ≤ t → ∀ lam : ℝ, 0 ≤ lam →
      Real.sqrt (regionWeight (ringPacket (L := L) c 0 ℓ W β t) (arcSites L φ θ))
        ≤ Real.exp (-lam * ((L : ℝ) * (φ - θ) / (2 * Real.pi) - r)
            + c * L / ℓ * Real.sinh lam * t)
          + Real.sqrt ((1 - (transPhase (ringPacket (L := L) c 0 ℓ W β 0)).re)
            / (1 - Real.cos (2 * Real.pi * r / L))))
    ∧ (∀ ε : ℝ, 0 < ε → ∀ t : ℝ, 0 ≤ t →
        (c * L / ℓ + ε) * t ≤ (L : ℝ) * (φ - θ) / (2 * Real.pi) - r →
        Real.sqrt (regionWeight (ringPacket (L := L) c 0 ℓ W β t) (arcSites L φ θ))
          ≤ Real.exp (-(coneRate (c * L / (2 * ℓ)) ε * ε / 2) * t)
            + Real.sqrt ((1 - (transPhase (ringPacket (L := L) c 0 ℓ W β 0)).re)
              / (1 - Real.cos (2 * Real.pi * r / L))))
    ∧ (∀ t : ℝ, |2 * Real.pi / ℓ * (c * Real.cos (ℓ / L * p₀)) * t - φ| ≤ θ / 2 →
        1 - (1 - (transPhase (ringPacket (L := L) c 0 ℓ W β 0)).re
            + |t| * masslessErr c ℓ D (ℓ / L)) / (1 - Real.cos (θ / 2))
          ≤ regionWeight (ringPacket (L := L) c 0 ℓ W β t) (arcSites L φ θ)) := by
  have hπ := Real.pi_pos
  have hLr : (0 : ℝ) < L := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne L)
  obtain ⟨h1, h2, -⟩ := massless_record_two_sided hc hℓ hD0 hWin hR hWD β hβ
    (w := fun k => ringDist0 L k - r) (edgeLip_sub_const edgeLip_ringDist0 r)
    (X := srcSites L r) (Y := arcSites L φ θ) (d := (L : ℝ) * (φ - θ) / (2 * Real.pi) - r)
    (fun x hx => by
      have := mem_srcSites.1 hx
      linarith)
    (fun y hy => by
      have := le_ringDist0_of_mem_arcSites (by linarith) hy
      linarith)
  have hx0 : 0 < 2 * Real.pi * r / L := by positivity
  have hxπ : 2 * Real.pi * r / L ≤ Real.pi := by
    rw [div_le_iff₀ hLr]
    nlinarith
  have hcos : Real.cos (2 * Real.pi * r / L) < 1 := by
    have := Real.cos_lt_cos_of_nonneg_of_le_pi le_rfl hxπ hx0
    rwa [Real.cos_zero] at this
  have htail : regionWeight (ringPacket (L := L) c 0 ℓ W β 0) (srcSites L r)ᶜ
      ≤ (1 - (transPhase (ringPacket (L := L) c 0 ℓ W β 0)).re)
        / (1 - Real.cos (2 * Real.pi * r / L)) := by
    have h := regionWeight_massless_le hc hℓ hD0 hWin hR hWD β hβ
      (B := (srcSites L r)ᶜ) (γ := Real.cos (2 * Real.pi * r / L)) 0 fun k hk => by
        rw [mul_zero, sub_zero]
        exact cos_le_of_not_mem_srcSites hr0.le (Finset.mem_compl.1 hk)
    rw [abs_zero, zero_mul, add_zero] at h
    rwa [le_div_iff₀ (by linarith)]
  have key : ∀ t : ℝ, 0 ≤ t → ∀ lam : ℝ, 0 ≤ lam →
      Real.sqrt (regionWeight (ringPacket (L := L) c 0 ℓ W β t) (arcSites L φ θ))
        ≤ Real.exp (-lam * ((L : ℝ) * (φ - θ) / (2 * Real.pi) - r)
            + c * L / ℓ * Real.sinh lam * t)
          + Real.sqrt ((1 - (transPhase (ringPacket (L := L) c 0 ℓ W β 0)).re)
            / (1 - Real.cos (2 * Real.pi * r / L))) := fun t ht lam hlam =>
    (h1 t ht lam hlam).trans (by gcongr)
  refine ⟨key, fun ε hε t ht hd => ?_, fun t hs => ?_⟩
  · have hl := coneRate_pos (c * L / (2 * ℓ)) hε
    refine (key t ht _ hl.le).trans (add_le_add_left (Real.exp_le_exp.2 ?_) _)
    have e2 : 2 * |c * L / (2 * ℓ)| = c * L / ℓ := by
      rw [abs_of_pos (by positivity)]
      field_simp
    have ha := mul_le_mul_of_nonneg_right (two_mul_sinh_coneRate_le (c * L / (2 * ℓ)) hε) ht
    rw [e2] at ha
    have hb := mul_le_mul_of_nonneg_left hd hl.le
    nlinarith
  · have hθ2 : Real.cos (θ / 2) < 1 := by
      have := Real.cos_lt_cos_of_nonneg_of_le_pi le_rfl (by linarith : θ / 2 ≤ Real.pi)
        (by linarith : (0 : ℝ) < θ / 2)
      rwa [Real.cos_zero] at this
    exact h2 t hθ2 fun k hk => cos_le_of_not_mem_arcSites hθ hθφ (by linarith) hs hk

end Window

/-! ### The earliest time from two weight histories -/

/-- **A record is formed by `t_b`.** A response `−2z ∫₀ᵗ (f − g)`, `f ≥ 0`, `f ≥ 1 − η_A` on
`[t_a, t_b]` and `g ≤ η_B` on `[0, t_b]`: a resolution
`r ≤ 2|z| ((1 − η_A − η_B)(t_b − t_a) − η_B t_a)` is reached by `t_b`. -/
theorem detectTime_le_of_weights {f g : ℝ → ℝ} (hf : Continuous f) (hg : Continuous g)
    {z ηA ηB ta tb r : ℝ} (hta : 0 ≤ ta) (hab : ta ≤ tb) (hf0 : ∀ u, 0 ≤ f u)
    (hfA : ∀ u, ta ≤ u → u ≤ tb → 1 - ηA ≤ f u) (hgB : ∀ u, 0 ≤ u → u ≤ tb → g u ≤ ηB)
    (hr : r ≤ 2 * |z| * ((1 - ηA - ηB) * (tb - ta) - ηB * ta)) :
    detectTime (fun t => -2 * z * ∫ u in (0 : ℝ)..t, (f u - g u)) r ≤ tb := by
  refine detectTime_le (hta.trans hab) ?_
  have hc : Continuous fun u => f u - g u := hf.sub hg
  have hsplit := intervalIntegral.integral_add_adjacent_intervals (μ := volume)
    (hc.intervalIntegrable 0 ta) (hc.intervalIntegrable ta tb)
  have h1 : ∫ _u in (0 : ℝ)..ta, (-ηB) ≤ ∫ u in (0 : ℝ)..ta, (f u - g u) :=
    intervalIntegral.integral_mono_on hta intervalIntegrable_const (hc.intervalIntegrable _ _)
      fun u hu => by
        have := hgB u hu.1 (hu.2.trans hab)
        have := hf0 u
        linarith
  have h2 : ∫ _u in ta..tb, (1 - ηA - ηB) ≤ ∫ u in ta..tb, (f u - g u) :=
    intervalIntegral.integral_mono_on hab intervalIntegrable_const (hc.intervalIntegrable _ _)
      fun u hu => by
        have := hgB u (hta.trans hu.1) hu.2
        have := hfA u hu.1 hu.2
        linarith
  rw [intervalIntegral.integral_const, smul_eq_mul, sub_zero] at h1
  rw [intervalIntegral.integral_const, smul_eq_mul] at h2
  have hI : (1 - ηA - ηB) * (tb - ta) - ηB * ta ≤ ∫ u in (0 : ℝ)..tb, (f u - g u) := by
    rw [← hsplit]
    linarith
  show r ≤ |-2 * z * ∫ u in (0 : ℝ)..tb, (f u - g u)|
  rw [abs_mul, abs_mul, abs_neg, abs_two]
  have hz := abs_nonneg z
  have habs := le_abs_self (∫ u in (0 : ℝ)..tb, (f u - g u))
  nlinarith [mul_le_mul_of_nonneg_left (hI.trans habs) (by positivity : (0 : ℝ) ≤ 2 * |z|)]

/-- **No record before `t₀`.** A response `−2z ∫₀ᵗ (f − g)` with `|f − g| ≤ m` on `[0, t₀]`:
if `2|z| m t₀ < r`, a resolution `r` is not reached before `t₀`. -/
theorem le_detectTime_of_weights {f g : ℝ → ℝ} {z m r t₀ : ℝ}
    (hm : ∀ u, 0 ≤ u → u ≤ t₀ → |f u - g u| ≤ m)
    (hne : (detectSet (fun t => -2 * z * ∫ u in (0 : ℝ)..t, (f u - g u)) r).Nonempty)
    (hsmall : 2 * |z| * m * t₀ < r) :
    t₀ ≤ detectTime (fun t => -2 * z * ∫ u in (0 : ℝ)..t, (f u - g u)) r := by
  refine le_detectTime hne fun s hs hlt => ?_
  have hm0 : 0 ≤ m := (abs_nonneg _).trans (hm 0 le_rfl (hs.trans hlt.le))
  have hint := intervalIntegral.norm_integral_le_of_norm_le_const (a := (0 : ℝ)) (b := s)
    (f := fun u => f u - g u) (C := m) fun u hu => by
      rw [Set.uIoc_of_le hs] at hu
      rw [Real.norm_eq_abs]
      exact hm u hu.1.le (hu.2.trans hlt.le)
  rw [Real.norm_eq_abs, sub_zero, abs_of_nonneg hs] at hint
  show |-2 * z * ∫ u in (0 : ℝ)..s, (f u - g u)| < r
  rw [abs_mul, abs_mul, abs_neg, abs_two]
  have hz := abs_nonneg z
  have h1 : 2 * |z| * |∫ u in (0 : ℝ)..s, (f u - g u)| ≤ 2 * |z| * (m * s) :=
    mul_le_mul_of_nonneg_left hint (by positivity)
  have h2 : 2 * |z| * (m * s) ≤ 2 * |z| * (m * t₀) :=
    mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hlt.le hm0) (by positivity)
  linarith

/-! ### A pointer coupled to the arc -/

section PointerRecord

variable {M : ℕ}

/-- **The response of a pointer on the arc**, on the fibre where its profile vanishes: `−2z`
times the accumulated weight of the packet on the arc, less that of the same packet delayed by
`τ`. By `arcResponse_eq_freeShift_sub` it is the difference of the pointer's displacements from
the two preparations. -/
def arcResponse (M : ℕ) (c ℓ : ℝ) (W : Finset ℤ) (β : ℤ → ℂ) (φ θ z τ : ℝ) (t : ℝ) : ℝ :=
  -2 * z * ∫ u in (0 : ℝ)..t,
    (regionWeight (ringPacket (L := M + 1) c 0 ℓ W β u) (arcSites (M + 1) φ θ)
      - regionWeight (ringPacket (L := M + 1) c 0 ℓ W β (u - τ)) (arcSites (M + 1) φ θ))

variable {c ℓ D p₀ : ℝ} {W : Finset ℤ} {lo : ℤ}

/-- Along the uncoupled chain from the packet at the time `s`, the expectation of the arc's
projector is the packet's weight on the arc at `s + u`. -/
theorem arenaObs_regionProj_ringPacket (β : ℤ → ℂ) (A : Finset (ZMod (M + 1))) (s : ℝ)
    (hn : chainInner (ringPacket (L := M + 1) c 0 ℓ W β s) (ringPacket c 0 ℓ W β s) = 1)
    (u : ℝ) :
    arenaObs (regionProj A)
        (arenaKick (idxFreeU (diracHam_isHermitian (L := M + 1)
            (scaledHop c (ℓ / ((M + 1 : ℕ) : ℝ))) 0) u)
          (chainRay (ringPacket (L := M + 1) c 0 ℓ W β s) (ne_zero_of_chainInner_eq_one hn)))
      = regionWeight (ringPacket (L := M + 1) c 0 ℓ W β (s + u)) A := by
  rw [arenaObs_regionProj_free_chainRay, chainProp_ringPacket, hn, Complex.one_re, div_one]

/-- The packet's weight on a set of sites is continuous in the time. -/
theorem continuous_regionWeight_ringPacket (β : ℤ → ℂ) (A : Finset (ZMod (M + 1))) (s : ℝ)
    (hn : chainInner (ringPacket (L := M + 1) c 0 ℓ W β s) (ringPacket c 0 ℓ W β s) = 1) :
    Continuous fun u : ℝ => regionWeight (ringPacket (L := M + 1) c 0 ℓ W β (s + u)) A := by
  have h := continuous_arenaObs_idxFreeU (diracHam_isHermitian (L := M + 1)
    (scaledHop c (ℓ / ((M + 1 : ℕ) : ℝ))) 0) (regionProj A)
    (chainRay (ringPacket (L := M + 1) c 0 ℓ W β s) (ne_zero_of_chainInner_eq_one hn))
  simpa only [arenaObs_regionProj_ringPacket β A s hn] using h

/-- ★ **The response is the difference of the pointer's two displacements**: from the packet,
and from the packet delayed by `τ`, on the chain of spacing `ℓ/(M + 1)` and hop `c/(2a)`. -/
theorem arcResponse_eq_freeShift_sub (β : ℤ → ℂ) (φ θ z τ : ℝ)
    (hn : ∀ s, chainInner (ringPacket (L := M + 1) c 0 ℓ W β s) (ringPacket c 0 ℓ W β s) = 1)
    (t : ℝ) :
    arcResponse M c ℓ W β φ θ z τ t
      = freeShift (diracHam_isHermitian (L := M + 1) (scaledHop c (ℓ / ((M + 1 : ℕ) : ℝ))) 0)
            (regionProj (arcSites (M + 1) φ θ)) z
            (chainRay (ringPacket (L := M + 1) c 0 ℓ W β 0)
              (ne_zero_of_chainInner_eq_one (hn 0))) t
        - freeShift (diracHam_isHermitian (L := M + 1)
              (scaledHop c (ℓ / ((M + 1 : ℕ) : ℝ))) 0)
            (regionProj (arcSites (M + 1) φ θ)) z
            (chainRay (ringPacket (L := M + 1) c 0 ℓ W β (-τ))
              (ne_zero_of_chainInner_eq_one (hn (-τ)))) t := by
  have c1 := continuous_regionWeight_ringPacket (M := M) (c := c) (ℓ := ℓ) (W := W) β
    (arcSites (M + 1) φ θ) 0 (hn 0)
  have c2 := continuous_regionWeight_ringPacket (M := M) (c := c) (ℓ := ℓ) (W := W) β
    (arcSites (M + 1) φ θ) (-τ) (hn (-τ))
  rw [arcResponse, freeShift, freeShift]
  simp only [arenaObs_regionProj_ringPacket β _ _ (hn 0),
    arenaObs_regionProj_ringPacket β _ _ (hn (-τ))]
  rw [← mul_sub, ← intervalIntegral.integral_sub (c1.intervalIntegrable 0 t)
    (c2.intervalIntegrable 0 t)]
  congr 1
  refine intervalIntegral.integral_congr fun u _ => ?_
  show _ = regionWeight (ringPacket (L := M + 1) c 0 ℓ W β (0 + u)) _
    - regionWeight (ringPacket (L := M + 1) c 0 ℓ W β (-τ + u)) _
  rw [zero_add, show -τ + u = u - τ by ring]

/-- ★★★ **The record's time, from both sides.** The normalised massless packet of
`massless_record_two_sided` on the ring of `M + 1` sites, a pointer of strength `z` coupled to
the arc of half-width `θ` about `φ`, and the two preparations "the packet" and "the packet
delayed by `τ`". Write `Ω = (2π/ℓ) c cos(a p₀)`.

1. *Formed by `t_b`.* If `|Ω u − φ| ≤ θ/2` on `[t_a, t_b]` and `Ω (u − τ)` is between
   `φ + θ + δ − 2π` and `φ − θ − δ` on `[0, t_b]`, then with
   `η_A = (1 − Re T(0) + t_b · masslessErr)/(1 − cos(θ/2))` and
   `η_B = (1 − Re T(0) + (t_b + |τ|) · masslessErr)/(1 − cos δ)`, every resolution
   `r ≤ 2|z| ((1 − η_A − η_B)(t_b − t_a) − η_B t_a)` is reached by `t_b`.
2. *Not before `t₀`.* If both packets' weights on the arc are at most `m` on `[0, t₀]` and
   `2|z| m t₀ < r`, a resolution `r` that is reached at all is not reached before `t₀`. -/
theorem massless_pointer_record_window (hc : 0 < c) (hℓ : 0 < ℓ) (hD0 : 0 ≤ D)
    (hWin : ∀ m ∈ W, lo ≤ m ∧ m + 1 < lo + ((M + 1 : ℕ) : ℤ)) (hR : RightWindow (M + 1) W)
    (hWD : ∀ m ∈ W, |2 * Real.pi * m / ℓ - p₀| ≤ D) (β : ℤ → ℂ)
    (hβ : ∑ m ∈ W, ‖β m‖ ^ 2 = 1) {φ θ δ z τ : ℝ} (hθ : 0 < θ) (hθφ : θ ≤ φ)
    (hφ : φ + θ ≤ Real.pi) (hδ0 : 0 < δ) (hδπ : δ ≤ Real.pi) :
    (∀ {ta tb r : ℝ}, 0 ≤ ta → ta ≤ tb →
      (∀ u, ta ≤ u → u ≤ tb →
        |2 * Real.pi / ℓ * (c * Real.cos (ℓ / ((M + 1 : ℕ) : ℝ) * p₀)) * u - φ| ≤ θ / 2) →
      (∀ u, 0 ≤ u → u ≤ tb →
        φ + θ + δ - 2 * Real.pi
            ≤ 2 * Real.pi / ℓ * (c * Real.cos (ℓ / ((M + 1 : ℕ) : ℝ) * p₀)) * (u - τ)
          ∧ 2 * Real.pi / ℓ * (c * Real.cos (ℓ / ((M + 1 : ℕ) : ℝ) * p₀)) * (u - τ)
            ≤ φ - θ - δ) →
      r ≤ 2 * |z| * ((1
            - (1 - (transPhase (ringPacket (L := M + 1) c 0 ℓ W β 0)).re
                + tb * masslessErr c ℓ D (ℓ / ((M + 1 : ℕ) : ℝ))) / (1 - Real.cos (θ / 2))
            - (1 - (transPhase (ringPacket (L := M + 1) c 0 ℓ W β 0)).re
                + (tb + |τ|) * masslessErr c ℓ D (ℓ / ((M + 1 : ℕ) : ℝ))) / (1 - Real.cos δ))
          * (tb - ta)
          - (1 - (transPhase (ringPacket (L := M + 1) c 0 ℓ W β 0)).re
              + (tb + |τ|) * masslessErr c ℓ D (ℓ / ((M + 1 : ℕ) : ℝ))) / (1 - Real.cos δ)
            * ta) →
      detectTime (arcResponse M c ℓ W β φ θ z τ) r ≤ tb)
    ∧ (∀ {m r t₀ : ℝ},
        (∀ u, 0 ≤ u → u ≤ t₀ →
          regionWeight (ringPacket (L := M + 1) c 0 ℓ W β u) (arcSites (M + 1) φ θ) ≤ m
            ∧ regionWeight (ringPacket (L := M + 1) c 0 ℓ W β (u - τ)) (arcSites (M + 1) φ θ)
              ≤ m) →
        (detectSet (arcResponse M c ℓ W β φ θ z τ) r).Nonempty →
        2 * |z| * m * t₀ < r → t₀ ≤ detectTime (arcResponse M c ℓ W β φ θ z τ) r) := by
  have hπ := Real.pi_pos
  obtain ⟨hn, -, -, -, -, -⟩ := dirac_massless_limit hc hℓ hD0 hWin hR hWD β hβ
  have hLr : (0 : ℝ) < ((M + 1 : ℕ) : ℝ) := by positivity
  have hE : 0 ≤ masslessErr c ℓ D (ℓ / ((M + 1 : ℕ) : ℝ)) := by
    unfold masslessErr
    positivity
  have cA : Continuous fun u : ℝ =>
      regionWeight (ringPacket (L := M + 1) c 0 ℓ W β u) (arcSites (M + 1) φ θ) := by
    have h := continuous_regionWeight_ringPacket (M := M) (c := c) (ℓ := ℓ) (W := W) β
      (arcSites (M + 1) φ θ) 0 (hn 0)
    simpa only [zero_add] using h
  have cB : Continuous fun u : ℝ =>
      regionWeight (ringPacket (L := M + 1) c 0 ℓ W β (u - τ)) (arcSites (M + 1) φ θ) := by
    have h := continuous_regionWeight_ringPacket (M := M) (c := c) (ℓ := ℓ) (W := W) β
      (arcSites (M + 1) φ θ) (-τ) (hn (-τ))
    have e : (fun u : ℝ => regionWeight (ringPacket (L := M + 1) c 0 ℓ W β (-τ + u))
          (arcSites (M + 1) φ θ))
        = fun u : ℝ => regionWeight (ringPacket (L := M + 1) c 0 ℓ W β (u - τ))
          (arcSites (M + 1) φ θ) := by
      funext u
      rw [show -τ + u = u - τ by ring]
    rwa [e] at h
  have hθ2 : Real.cos (θ / 2) < 1 := by
    have := Real.cos_lt_cos_of_nonneg_of_le_pi le_rfl (by linarith : θ / 2 ≤ Real.pi)
      (by linarith : (0 : ℝ) < θ / 2)
    rwa [Real.cos_zero] at this
  have hδ1 : Real.cos δ < 1 := by
    have := Real.cos_lt_cos_of_nonneg_of_le_pi le_rfl hδπ hδ0
    rwa [Real.cos_zero] at this
  refine ⟨fun {ta tb r} hta hab hA hB hr => ?_, fun {m r t₀} hm hne hsmall => ?_⟩
  · refine detectTime_le_of_weights cA cB hta hab (fun u => regionWeight_nonneg _ _)
      (fun u h1 h2 => ?_) (fun u h1 h2 => ?_) hr
    · have h := le_regionWeight_massless hc hℓ hD0 hWin hR hWD β hβ hθ2 u
        (A := arcSites (M + 1) φ θ) fun k hk =>
          cos_le_of_not_mem_arcSites hθ hθφ (by linarith) (hA u h1 h2) hk
      refine le_trans ?_ h
      have hu : |u| ≤ tb := by rw [abs_of_nonneg (hta.trans h1)]; exact h2
      have : (1 - (transPhase (ringPacket (L := M + 1) c 0 ℓ W β 0)).re
            + |u| * masslessErr c ℓ D (ℓ / ((M + 1 : ℕ) : ℝ))) / (1 - Real.cos (θ / 2))
          ≤ (1 - (transPhase (ringPacket (L := M + 1) c 0 ℓ W β 0)).re
            + tb * masslessErr c ℓ D (ℓ / ((M + 1 : ℕ) : ℝ))) / (1 - Real.cos (θ / 2)) :=
        div_le_div_of_nonneg_right
          (by nlinarith [mul_le_mul_of_nonneg_right hu hE]) (by linarith)
      linarith
    · have h := regionWeight_massless_le hc hℓ hD0 hWin hR hWD β hβ
        (B := arcSites (M + 1) φ θ) (γ := Real.cos δ) (u - τ) fun k hk =>
          cos_le_of_mem_arcSites hδ0.le (hB u h1 h2).1 (hB u h1 h2).2 hk
      rw [le_div_iff₀ (by linarith)]
      refine h.trans ?_
      have hu : |u - τ| ≤ tb + |τ| := by
        have := abs_sub u τ
        rw [abs_of_nonneg h1] at this
        linarith
      nlinarith [mul_le_mul_of_nonneg_right hu hE]
  · refine le_detectTime_of_weights (fun u h1 h2 => ?_) hne hsmall
    obtain ⟨a1, a2⟩ := hm u h1 h2
    have b1 := regionWeight_nonneg (ringPacket (L := M + 1) c 0 ℓ W β u)
      (arcSites (M + 1) φ θ)
    have b2 := regionWeight_nonneg (ringPacket (L := M + 1) c 0 ℓ W β (u - τ))
      (arcSites (M + 1) φ θ)
    rw [abs_le]
    constructor <;> linarith

end PointerRecord

end CSD.RecordLayer

end
