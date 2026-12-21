/-
Copyright (c) 2026 Zayn Blore. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zayn Blore
-/
module

public import CsdLean4.RecordLayer.UnifiedTorusClockMeeting
public import CsdLean4.RecordLayer.UnifiedTorusOneArena
public import CsdLean4.RecordLayer.TickCountLaw

/-!
# A record of a meeting that persists

**Category:** 7-SigmaLayer (the record layer). BACKLOG #447 (work packages 3 and 5; nodes N1 and
N5 of `specs/operational-spacetime-architecture.md`), obligation UO-26. No new assumption: the
coupling is UA-18 (c′), a pointer on a coincidence projector alone.

The gated pointers of the torus count while two carriers are apart and stop only while they are
near, so the count of a meeting is fixed only inside the window of nearness (UA-18 (e)). Here a
pointer is coupled to the projector "the two carriers are near" with no clock operator beside
it. Its angle only advances, at a rate of at most `2|z|`, and only while the carriers are near.
So its count is `0` until the meeting, and from the end of a stretch of nearness on it is at
least `1` at every later flow time: an angle that only advances cannot lose a tick.

* `card_tickIndices_eq_zero`, `one_le_card_tickIndices` — the count law of a pointer started at
  `1/12`: no tick while the displacement is at most `1/4`, at least one once it exceeds `1/4`;
* ★ `driftShift_continuous`, ★ `driftShift_mono` — the displacement `c ∫₀ᵗ g` for `c ≥ 0` and a
  continuous `g ≥ 0`;
* ★★ `drift_pointer_count_zero`, ★★ `drift_pointer_one_le_count` — a pointer with that
  displacement has the count `0` while `c ∫₀ᵀ g ≤ 1/4`, and a count of at least `1` at every
  flow time from which `c ∫₀ᵀ g > 1/4`;
* ★★★ `torus_two_box_meeting_record` — **two carriers in moving boxes on the torus, on a fibre
  where both profiles vanish, the last pointer coupled to "the two carriers are within `w` on
  every axis": if the boxes are apart on some axis up to `t_a` and within `w` on every axis on
  `[t_b, t_c]`, the pointer's count is `0` at every flow time up to `t_a` and at least `1` at
  every flow time from `t_c` on, with no bound on that time;**
* ★★ `torus_two_box_apart_record`, ★★ `torus_clock_apart_record` — the control: carriers whose
  boxes stay apart up to `t_a` leave the count `0` up to `t_a`;
* ★★★ `torus_clock_meeting_record` — the meeting record for two flat clock devices, from their
  predicted angles.

## Exact scope

* **"At least one tick" persists; the number of ticks need not.** If the carriers meet again the
  count grows. What cannot happen is a return to `0`.
* **The control is the first conclusion.** For a start whose boxes stay apart up to a flow time
  `T₁` (with `t_a = T₁`), the count is `0` up to `T₁`. So the count at a time `≥ t_c` tells a
  start that met from a start that had not met by then. No instance with values is given here:
  the boxes' angles for the family's clocks are inside the proof of
  `torus_family_meeting_count` and are not yet stated on their own.
* **The record says that a meeting took place, not when.** The clock's reading at the meeting
  is still a count fixed only inside the window of nearness.
* **Only the fibre where both profiles vanish, and a product start.** The pointer does not act
  back on the carriers there.
* **Conditions on the strength**: `2|z| ε t_a ≤ 1/4` and `1/4 < 2|z| (1 − ε)(t_c − t_b)`, `ε` the
  weight the carriers have outside their boxes.

References: `specs/BACKLOG.md` #447, #437; `specs/operational-spacetime-architecture.md` (N1, N5,
F4); `specs/unified-record-spacetime-plan.md` (UA-18 (c′), (e), UO-26, UD-296, UD-298);
`RecordLayer/UnifiedTorusClockMeeting.lean` (`torus_two_box_gate_reading`);
`RecordLayer/TickCountLaw.lean` (`isTickCount_pointer`, `mem_tickIndices`);
`RecordLayer/UnifiedTorusOneArena.lean` (`coincFlow_snd`);
`RecordLayer/UnifiedGatedReading.lean` (`arenaObs_coincProj_prodRay_le_of_disjoint`,
`arenaObs_coincProj_add_not`); `RecordLayer/UnifiedReleasedMeetingEvent.lean`
(`released_meetingEvent_measure_pos`, the same kind of record on a ring); `specs/future-work.md`.
-/

@[expose] public section

noncomputable section

open CSD.CV CSD.LF4 Projectivization Matrix.UnitaryGroup MeasureTheory NormedSpace Set
open scoped Manifold ContDiff Matrix Matrix.Norms.L2Operator LinearAlgebra.Projectivization
open scoped Topology Kronecker

namespace CSD.RecordLayer

/-! ### The count of a pointer that only advances, started at `1/12` -/

/-- No tick while the displacement is at most `1/4`. -/
theorem card_tickIndices_eq_zero {Δ : ℝ} (h : Δ ≤ 1 / 4) :
    (tickIndices (1 / 6) (1 / 3) (1 / 12) Δ).card = 0 := by
  rw [Finset.card_eq_zero, Finset.eq_empty_iff_forall_notMem]
  intro m hm
  obtain ⟨h1, h2⟩ := mem_tickIndices.1 hm
  have h3 : (-1 : ℝ) < m := by linarith
  have h4 : (m : ℝ) < 0 := by linarith
  have h5 : (-1 : ℤ) < m := by exact_mod_cast h3
  have h6 : m < 0 := by exact_mod_cast h4
  omega

/-- At least one tick once the displacement exceeds `1/4`. -/
theorem one_le_card_tickIndices {Δ : ℝ} (h : 1 / 4 < Δ) :
    1 ≤ (tickIndices (1 / 6) (1 / 3) (1 / 12) Δ).card :=
  Finset.card_pos.2 ⟨0, mem_tickIndices.2 ⟨by norm_num, by push_cast; linarith⟩⟩

section Drift

variable {g : ℝ → ℝ} {c : ℝ}

/-- ★ The displacement `c ∫₀ᵗ g` is continuous. -/
theorem driftShift_continuous (hg : Continuous g) (c : ℝ) :
    Continuous fun t : ℝ => c * ∫ u in (0 : ℝ)..t, g u :=
  continuous_const.mul
    (intervalIntegral.continuous_primitive (μ := volume)
      (fun a b => hg.intervalIntegrable a b) 0)

/-- ★ The displacement `c ∫₀ᵗ g` does not decrease, for `c ≥ 0` and `g ≥ 0`. -/
theorem driftShift_mono (hg : Continuous g) (hg0 : ∀ u, 0 ≤ g u) (hc : 0 ≤ c) {s t : ℝ}
    (hst : s ≤ t) : c * ∫ u in (0 : ℝ)..s, g u ≤ c * ∫ u in (0 : ℝ)..t, g u := by
  refine mul_le_mul_of_nonneg_left ?_ hc
  have h := intervalIntegral.integral_add_adjacent_intervals (μ := volume)
    (hg.intervalIntegrable 0 s) (hg.intervalIntegrable s t)
  have h2 : 0 ≤ ∫ u in s..t, g u := intervalIntegral.integral_nonneg hst fun u _ => hg0 u
  linarith

variable {X : Type*} {π : X → KTorus} {γ : ℝ → X} {q : KTorus}

/-- ★★ **No tick while the displacement is at most `1/4`.** -/
theorem drift_pointer_count_zero (hg : Continuous g) (hg0 : ∀ u, 0 ≤ g u) (hc : 0 ≤ c)
    (hq : rep q.1 = 1 / 12) {T : ℝ} (hT : 0 ≤ T)
    (hγ : ∀ t, 0 ≤ t → t ≤ T → π (γ t) = pshift (c * ∫ u in (0 : ℝ)..t, g u) q)
    (hD : c * ∫ u in (0 : ℝ)..T, g u ≤ 1 / 4) :
    IsTickCount {x : X | π x ∈ readyArc 2} {x : X | π x ∈ displayArc} γ T 0 := by
  have h := isTickCount_pointer (π := π) (γ := γ) (q := q)
    (D := fun t => c * ∫ u in (0 : ℝ)..t, g u) hT
    (driftShift_continuous hg c).continuousOn
    (fun s _ t _ hst => driftShift_mono hg hg0 hc hst) (by simp) hγ
  rwa [hq, card_tickIndices_eq_zero hD] at h

/-- ★★ **At least one tick once the displacement exceeds `1/4`.** -/
theorem drift_pointer_one_le_count (hg : Continuous g) (hg0 : ∀ u, 0 ≤ g u) (hc : 0 ≤ c)
    (hq : rep q.1 = 1 / 12) {T : ℝ} (hT : 0 ≤ T)
    (hγ : ∀ t, 0 ≤ t → t ≤ T → π (γ t) = pshift (c * ∫ u in (0 : ℝ)..t, g u) q)
    (hD : 1 / 4 < c * ∫ u in (0 : ℝ)..T, g u) :
    ∃ N : ℕ, 1 ≤ N
      ∧ IsTickCount {x : X | π x ∈ readyArc 2} {x : X | π x ∈ displayArc} γ T N := by
  have h := isTickCount_pointer (π := π) (γ := γ) (q := q)
    (D := fun t => c * ∫ u in (0 : ℝ)..t, g u) hT
    (driftShift_continuous hg c).continuousOn
    (fun s _ t _ hst => driftShift_mono hg hg0 hc hst) (by simp) hγ
  rw [hq] at h
  exact ⟨_, one_le_card_tickIndices hD, h⟩

end Drift

/-! ### Two carriers in moving boxes -/

section TwoBoxes

variable {ι ν κ : Type*} [Fintype ι] [DecidableEq ι] [Fintype ν] [DecidableEq ν] [Fintype κ]
  [DecidableEq κ] {L : ℕ} [NeZero L] {a b : ℕ}
  (e₁ : ν ≃ Fin (a + 1)) (e₂ : κ ≃ Fin (b + 1)) {f g : ℝ → ℝ}
  (σ : ν → ι → ZMod L) (τ : κ → ι → ZMod L) {A₀ : Matrix ν ν ℂ} {C₀ : Matrix κ κ ℂ}
  {G₁ : Matrix (ν × κ) (ν × κ) ℂ}

/-- ★★★ **A record of a meeting that persists.** Two carriers on the torus with site maps `σ`,
`τ`, on a fibre where both profiles vanish, from a product ray; the last pointer, started at
`1/12` with a profile of derivative `z < 0`, coupled to the projector "the two carriers are
within `w i` on every axis". Up to `t_c` the first carrier keeps all but `ε_p` of its weight in
the box about `x s` and the second all but `ε_c` in the box about `y s`. If the boxes are apart
on some axis up to `t_a` and within `w` on every axis on `[t_b, t_c]`, with
`2|z| ε t_a ≤ 1/4` and `1/4 < 2|z| (1 − ε)(t_c − t_b)`, then the pointer's count is `0` at every
flow time up to `t_a`, and at least `1` at every flow time from `t_c` on. -/
theorem torus_two_box_meeting_record (hA : A₀.IsHermitian) (hC : C₀.IsHermitian)
    (hG₁ : G₁.IsHermitian) (hf : Function.Periodic f 1) (hg : Function.Periodic g 1)
    (hc : ContDiff ℝ ∞ f) (hcg : ContDiff ℝ ∞ g) (p : GenArena ν) (q : GenArena κ)
    {θ ψ : KTorus} (hθ : hf.lift θ.2 = 0) (hψ : hg.lift ψ.2 = 0)
    (hz : hg.deriv_periodic.lift ψ.2 < 0) (hψ1 : rep ψ.1 = 1 / 12)
    {w δ : ι → ℝ} {x y : ℝ → ι → ℝ} (hδ : ∀ i, 0 ≤ δ i)
    (hw : ∀ i, 2 * δ i ≤ w i) (hwπ : ∀ i, w i + 2 * δ i ≤ Real.pi)
    {ε εp εc ta tb tc : ℝ} (hε : εp + εc ≤ ε) (hta : 0 ≤ ta) (hab : ta ≤ tb) (hbc : tb ≤ tc)
    (hboxp : ∀ s, 0 ≤ s → s ≤ tc →
      1 - ∑ k ∈ torusArcBox L (x s) δ, arenaObs (siteSel σ k) (arenaKick (idxFreeU hA s) p) ≤ εp)
    (hbox : ∀ s, 0 ≤ s → s ≤ tc →
      1 - ∑ k ∈ torusArcBox L (y s) δ, arenaObs (siteSel τ k) (arenaKick (idxFreeU hC s) q) ≤ εc)
    (hapart : ∀ s, 0 ≤ s → s ≤ ta → ∃ i,
      Real.cos (x s i - y s i) < Real.cos (w i + 2 * δ i))
    (hnear : ∀ s, tb ≤ s → s ≤ tc → ∀ i,
      Real.cos (w i - 2 * δ i) ≤ Real.cos (x s i - y s i))
    (h₀ : 2 * |hg.deriv_periodic.lift ψ.2| * ε * ta ≤ 1 / 4)
    (h₁ : 1 / 4 < 2 * |hg.deriv_periodic.lift ψ.2| * (1 - ε) * (tc - tb)) :
    (∀ T, 0 ≤ T → T ≤ ta →
        IsTickCount {x : EchoSigma (a * (b + 1) + b) | x.2 ∈ readyArc 2}
          {x : EchoSigma (a * (b + 1) + b) | x.2 ∈ displayArc}
          (fun t => coincFlow e₁ e₂ A₀ C₀ G₁ (coincProj σ τ (torusNear L w)) hf hg hc hcg t
            ((idxArenaEquiv (prodIdx e₁ e₂) (prodRay p q), θ), ψ)) T 0)
      ∧ ∀ T, tc ≤ T →
        ∃ N : ℕ, 1 ≤ N ∧
          IsTickCount {x : EchoSigma (a * (b + 1) + b) | x.2 ∈ readyArc 2}
            {x : EchoSigma (a * (b + 1) + b) | x.2 ∈ displayArc}
            (fun t => coincFlow e₁ e₂ A₀ C₀ G₁ (coincProj σ τ (torusNear L w)) hf hg hc hcg t
              ((idxArenaEquiv (prodIdx e₁ e₂) (prodRay p q), θ), ψ)) T N := by
  have hw0 : ∀ i, 0 ≤ w i := fun i => by linarith [hδ i, hw i]
  have hwπ' : ∀ i, w i ≤ Real.pi := fun i => by linarith [hδ i, hwπ i]
  set z := hg.deriv_periodic.lift ψ.2 with hzdef
  have hzabs : |z| = -z := abs_of_neg hz
  have hc0 : (0 : ℝ) ≤ -2 * z := by linarith
  -- the reading of the projector along the orbit
  set gn : ℝ → ℝ := fun u =>
    arenaObs (coincProj σ τ (torusNear L w))
      (prodRay (arenaKick (idxFreeU hA u) p) (arenaKick (idxFreeU hC u) q)) with hgn
  have hgc : Continuous gn := continuous_arenaObs_prodRay_free hA hC _ p q
  have hg0 : ∀ u, 0 ≤ gn u := fun u => arenaObs_coincProj_prodRay_nonneg σ τ _ _ _
  have hε0 : 0 ≤ ε := by
    have h1 := hboxp 0 le_rfl ((hta.trans hab).trans hbc)
    have h2 := hbox 0 le_rfl ((hta.trans hab).trans hbc)
    have h3 := hapart 0 le_rfl hta
    obtain ⟨i, hi⟩ := h3
    have h4 := arenaObs_coincProj_prodRay_le_of_disjoint σ τ (torusNear L w)
      (torusArcBox L (x 0) δ) (torusArcBox L (y 0) δ)
      (fun _ hk _ hk' => not_torusNear_of_mem_torusArcBox (hδ i) (hw0 i) (hwπ i) hi hk hk')
      (arenaKick (idxFreeU hA 0) p) (arenaKick (idxFreeU hC 0) q)
    linarith [hg0 0]
  have hlo : ∀ s, 0 ≤ s → s ≤ ta → gn s ≤ ε := fun s hs0 hs => by
    obtain ⟨i, hi⟩ := hapart s hs0 hs
    have h1 := arenaObs_coincProj_prodRay_le_of_disjoint σ τ (torusNear L w)
      (torusArcBox L (x s) δ) (torusArcBox L (y s) δ)
      (fun _ hk _ hk' => not_torusNear_of_mem_torusArcBox (hδ i) (hw0 i) (hwπ i) hi hk hk')
      (arenaKick (idxFreeU hA s) p) (arenaKick (idxFreeU hC s) q)
    linarith [hboxp s hs0 (hs.trans (hab.trans hbc)), hbox s hs0 (hs.trans (hab.trans hbc))]
  have hhi : ∀ s, tb ≤ s → s ≤ tc → 1 - ε ≤ gn s := fun s hbs hs => by
    have hs0 : 0 ≤ s := (hta.trans hab).trans hbs
    have h1 := arenaObs_coincProj_prodRay_le_of_disjoint σ τ
      (fun k k' => ¬ torusNear L w k k')
      (torusArcBox L (x s) δ) (torusArcBox L (y s) δ)
      (fun _ hk _ hk' hn =>
        hn (torusNear_of_mem_torusArcBox hδ hw hwπ' (hnear s hbs hs) hk hk'))
      (arenaKick (idxFreeU hA s) p) (arenaKick (idxFreeU hC s) q)
    have h2 := arenaObs_coincProj_add_not σ τ (torusNear L w)
      (prodRay (arenaKick (idxFreeU hA s) p) (arenaKick (idxFreeU hC s) q))
    linarith [hboxp s hs0 hs, hbox s hs0 hs]
  -- the pointer's angle
  have hγ : ∀ t : ℝ,
      (coincFlow e₁ e₂ A₀ C₀ G₁ (coincProj σ τ (torusNear L w)) hf hg hc hcg t
          ((idxArenaEquiv (prodIdx e₁ e₂) (prodRay p q), θ), ψ)).2
        = pshift (-2 * z * ∫ u in (0 : ℝ)..t, gn u) ψ := fun t => by
    rw [coincFlow_snd e₁ e₂ hA hC hG₁ (coincProj_isHermitian σ τ _) hf hg hc hcg t p q hθ hψ,
      freeShift]
    simp only [arenaKick_idxFreeU_composite hA hC]
    rfl
  constructor
  · intro T hT0 hTa
    refine drift_pointer_count_zero (π := fun x : EchoSigma (a * (b + 1) + b) => x.2) hgc hg0
      hc0 hψ1 hT0 (fun t _ _ => hγ t) ?_
    have h1 : ∫ u in (0 : ℝ)..T, gn u ≤ ∫ _u in (0 : ℝ)..T, ε :=
      intervalIntegral.integral_mono_on hT0 (hgc.intervalIntegrable 0 T)
        (continuous_const.intervalIntegrable 0 T)
        (fun u hu => hlo u hu.1 (hu.2.trans hTa))
    rw [intervalIntegral.integral_const, smul_eq_mul, sub_zero] at h1
    have h2 : -2 * z * ∫ u in (0 : ℝ)..T, gn u ≤ -2 * z * (T * ε) :=
      mul_le_mul_of_nonneg_left h1 hc0
    have h3 : -2 * z * (T * ε) ≤ -2 * z * (ta * ε) :=
      mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hTa hε0) hc0
    rw [hzabs] at h₀
    nlinarith
  · intro T hcT
    have hT0 : 0 ≤ T := ((hta.trans hab).trans hbc).trans hcT
    refine drift_pointer_one_le_count (π := fun x : EchoSigma (a * (b + 1) + b) => x.2) hgc hg0
      hc0 hψ1 hT0 (fun t _ _ => hγ t) ?_
    have hmono : -2 * z * ∫ u in (0 : ℝ)..tc, gn u ≤ -2 * z * ∫ u in (0 : ℝ)..T, gn u :=
      driftShift_mono hgc hg0 hc0 hcT
    have hsplit := intervalIntegral.integral_add_adjacent_intervals (μ := volume)
      (hgc.intervalIntegrable 0 tb) (hgc.intervalIntegrable tb tc)
    have h0b : 0 ≤ ∫ u in (0 : ℝ)..tb, gn u :=
      intervalIntegral.integral_nonneg (hta.trans hab) fun u _ => hg0 u
    have hbc' : ∫ _u in tb..tc, (1 - ε) ≤ ∫ u in tb..tc, gn u :=
      intervalIntegral.integral_mono_on hbc (continuous_const.intervalIntegrable tb tc)
        (hgc.intervalIntegrable tb tc) (fun u hu => hhi u hu.1 hu.2)
    rw [intervalIntegral.integral_const, smul_eq_mul] at hbc'
    have h4 : -2 * z * ((tc - tb) * (1 - ε)) ≤ -2 * z * ∫ u in (0 : ℝ)..tc, gn u :=
      mul_le_mul_of_nonneg_left (by linarith) hc0
    rw [hzabs] at h₁
    nlinarith

/-- ★★ **No meeting, no record.** Two carriers on the torus as in
`torus_two_box_meeting_record`, with the boxes apart on some axis at every flow time up to
`t_a` and `2|z| ε t_a ≤ 1/4`: the pointer's count is `0` at every flow time up to `t_a`. -/
theorem torus_two_box_apart_record (hA : A₀.IsHermitian) (hC : C₀.IsHermitian)
    (hG₁ : G₁.IsHermitian) (hf : Function.Periodic f 1) (hg : Function.Periodic g 1)
    (hc : ContDiff ℝ ∞ f) (hcg : ContDiff ℝ ∞ g) (p : GenArena ν) (q : GenArena κ)
    {θ ψ : KTorus} (hθ : hf.lift θ.2 = 0) (hψ : hg.lift ψ.2 = 0)
    (hz : hg.deriv_periodic.lift ψ.2 < 0) (hψ1 : rep ψ.1 = 1 / 12)
    {w δ : ι → ℝ} {x y : ℝ → ι → ℝ} (hδ : ∀ i, 0 ≤ δ i)
    (hw : ∀ i, 2 * δ i ≤ w i) (hwπ : ∀ i, w i + 2 * δ i ≤ Real.pi)
    {ε εp εc ta : ℝ} (hε0 : 0 ≤ ε) (hε : εp + εc ≤ ε)
    (hboxp : ∀ s, 0 ≤ s → s ≤ ta →
      1 - ∑ k ∈ torusArcBox L (x s) δ, arenaObs (siteSel σ k) (arenaKick (idxFreeU hA s) p) ≤ εp)
    (hbox : ∀ s, 0 ≤ s → s ≤ ta →
      1 - ∑ k ∈ torusArcBox L (y s) δ, arenaObs (siteSel τ k) (arenaKick (idxFreeU hC s) q) ≤ εc)
    (hapart : ∀ s, 0 ≤ s → s ≤ ta → ∃ i,
      Real.cos (x s i - y s i) < Real.cos (w i + 2 * δ i))
    (h₀ : 2 * |hg.deriv_periodic.lift ψ.2| * ε * ta ≤ 1 / 4) :
    ∀ T, 0 ≤ T → T ≤ ta →
      IsTickCount {x : EchoSigma (a * (b + 1) + b) | x.2 ∈ readyArc 2}
        {x : EchoSigma (a * (b + 1) + b) | x.2 ∈ displayArc}
        (fun t => coincFlow e₁ e₂ A₀ C₀ G₁ (coincProj σ τ (torusNear L w)) hf hg hc hcg t
          ((idxArenaEquiv (prodIdx e₁ e₂) (prodRay p q), θ), ψ)) T 0 := by
  have hw0 : ∀ i, 0 ≤ w i := fun i => by linarith [hδ i, hw i]
  set z := hg.deriv_periodic.lift ψ.2 with hzdef
  have hzabs : |z| = -z := abs_of_neg hz
  have hc0 : (0 : ℝ) ≤ -2 * z := by linarith
  set gn : ℝ → ℝ := fun u =>
    arenaObs (coincProj σ τ (torusNear L w))
      (prodRay (arenaKick (idxFreeU hA u) p) (arenaKick (idxFreeU hC u) q)) with hgn
  have hgc : Continuous gn := continuous_arenaObs_prodRay_free hA hC _ p q
  have hg0 : ∀ u, 0 ≤ gn u := fun u => arenaObs_coincProj_prodRay_nonneg σ τ _ _ _
  have hlo : ∀ s, 0 ≤ s → s ≤ ta → gn s ≤ ε := fun s hs0 hs => by
    obtain ⟨i, hi⟩ := hapart s hs0 hs
    have h1 := arenaObs_coincProj_prodRay_le_of_disjoint σ τ (torusNear L w)
      (torusArcBox L (x s) δ) (torusArcBox L (y s) δ)
      (fun _ hk _ hk' => not_torusNear_of_mem_torusArcBox (hδ i) (hw0 i) (hwπ i) hi hk hk')
      (arenaKick (idxFreeU hA s) p) (arenaKick (idxFreeU hC s) q)
    linarith [hboxp s hs0 hs, hbox s hs0 hs]
  have hγ : ∀ t : ℝ,
      (coincFlow e₁ e₂ A₀ C₀ G₁ (coincProj σ τ (torusNear L w)) hf hg hc hcg t
          ((idxArenaEquiv (prodIdx e₁ e₂) (prodRay p q), θ), ψ)).2
        = pshift (-2 * z * ∫ u in (0 : ℝ)..t, gn u) ψ := fun t => by
    rw [coincFlow_snd e₁ e₂ hA hC hG₁ (coincProj_isHermitian σ τ _) hf hg hc hcg t p q hθ hψ,
      freeShift]
    simp only [arenaKick_idxFreeU_composite hA hC]
    rfl
  intro T hT0 hTa
  refine drift_pointer_count_zero (π := fun x : EchoSigma (a * (b + 1) + b) => x.2) hgc hg0
    hc0 hψ1 hT0 (fun t _ _ => hγ t) ?_
  have h1 : ∫ u in (0 : ℝ)..T, gn u ≤ ∫ _u in (0 : ℝ)..T, ε :=
    intervalIntegral.integral_mono_on hT0 (hgc.intervalIntegrable 0 T)
      (continuous_const.intervalIntegrable 0 T)
      (fun u hu => hlo u hu.1 (hu.2.trans hTa))
  rw [intervalIntegral.integral_const, smul_eq_mul, sub_zero] at h1
  have h2 : -2 * z * ∫ u in (0 : ℝ)..T, gn u ≤ -2 * z * (T * ε) :=
    mul_le_mul_of_nonneg_left h1 hc0
  have h3 : -2 * z * (T * ε) ≤ -2 * z * (ta * ε) :=
    mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hTa hε0) hc0
  rw [hzabs] at h₀
  nlinarith

/-! ### The projector's reading, before any pointer -/

/-- ★★ **Boxes apart: the weight inside the gate is small.** Two carriers on the torus from a
product ray, each keeping all but `ε_p`, `ε_c` of its weight in a moving box up to `t_a`, with
the boxes apart on some axis: the expectation of "the two carriers are within `w` on every
axis" along the uncoupled orbit is at most `ε` up to `t_a`. -/
theorem torus_two_box_apart_obs (hA : A₀.IsHermitian) (hC : C₀.IsHermitian)
    (p : GenArena ν) (q : GenArena κ)
    {w δ : ι → ℝ} {x y : ℝ → ι → ℝ} (hδ : ∀ i, 0 ≤ δ i)
    (hw : ∀ i, 2 * δ i ≤ w i) (hwπ : ∀ i, w i + 2 * δ i ≤ Real.pi)
    {ε εp εc ta : ℝ} (hε : εp + εc ≤ ε)
    (hboxp : ∀ s, 0 ≤ s → s ≤ ta →
      1 - ∑ k ∈ torusArcBox L (x s) δ, arenaObs (siteSel σ k) (arenaKick (idxFreeU hA s) p) ≤ εp)
    (hbox : ∀ s, 0 ≤ s → s ≤ ta →
      1 - ∑ k ∈ torusArcBox L (y s) δ, arenaObs (siteSel τ k) (arenaKick (idxFreeU hC s) q) ≤ εc)
    (hapart : ∀ s, 0 ≤ s → s ≤ ta → ∃ i,
      Real.cos (x s i - y s i) < Real.cos (w i + 2 * δ i)) :
    ∀ s, 0 ≤ s → s ≤ ta →
      arenaObs (coincProj σ τ (torusNear L w))
        (prodRay (arenaKick (idxFreeU hA s) p) (arenaKick (idxFreeU hC s) q)) ≤ ε := by
  have hw0 : ∀ i, 0 ≤ w i := fun i => by linarith [hδ i, hw i]
  intro s hs0 hs
  obtain ⟨i, hi⟩ := hapart s hs0 hs
  have h1 := arenaObs_coincProj_prodRay_le_of_disjoint σ τ (torusNear L w)
    (torusArcBox L (x s) δ) (torusArcBox L (y s) δ)
    (fun _ hk _ hk' => not_torusNear_of_mem_torusArcBox (hδ i) (hw0 i) (hwπ i) hi hk hk')
    (arenaKick (idxFreeU hA s) p) (arenaKick (idxFreeU hC s) q)
  linarith [hboxp s hs0 hs, hbox s hs0 hs]

/-- ★★ **Boxes near: the weight inside the gate is nearly all.** As in
`torus_two_box_apart_obs`, with the boxes within `w` on every axis on `[t_b, t_c]`: the
expectation of the projector is at least `1 − ε` there. -/
theorem torus_two_box_near_obs (hA : A₀.IsHermitian) (hC : C₀.IsHermitian)
    (p : GenArena ν) (q : GenArena κ)
    {w δ : ι → ℝ} {x y : ℝ → ι → ℝ} (hδ : ∀ i, 0 ≤ δ i)
    (hw : ∀ i, 2 * δ i ≤ w i) (hwπ : ∀ i, w i + 2 * δ i ≤ Real.pi)
    {ε εp εc tb tc : ℝ} (hε : εp + εc ≤ ε) (htb : 0 ≤ tb)
    (hboxp : ∀ s, 0 ≤ s → s ≤ tc →
      1 - ∑ k ∈ torusArcBox L (x s) δ, arenaObs (siteSel σ k) (arenaKick (idxFreeU hA s) p) ≤ εp)
    (hbox : ∀ s, 0 ≤ s → s ≤ tc →
      1 - ∑ k ∈ torusArcBox L (y s) δ, arenaObs (siteSel τ k) (arenaKick (idxFreeU hC s) q) ≤ εc)
    (hnear : ∀ s, tb ≤ s → s ≤ tc → ∀ i,
      Real.cos (w i - 2 * δ i) ≤ Real.cos (x s i - y s i)) :
    ∀ s, tb ≤ s → s ≤ tc →
      1 - ε ≤ arenaObs (coincProj σ τ (torusNear L w))
        (prodRay (arenaKick (idxFreeU hA s) p) (arenaKick (idxFreeU hC s) q)) := by
  have hwπ' : ∀ i, w i ≤ Real.pi := fun i => by linarith [hδ i, hwπ i]
  intro s hbs hs
  have hs0 : 0 ≤ s := htb.trans hbs
  have h1 := arenaObs_coincProj_prodRay_le_of_disjoint σ τ
    (fun k k' => ¬ torusNear L w k k')
    (torusArcBox L (x s) δ) (torusArcBox L (y s) δ)
    (fun _ hk _ hk' hn =>
      hn (torusNear_of_mem_torusArcBox hδ hw hwπ' (hnear s hbs hs) hk hk'))
    (arenaKick (idxFreeU hA s) p) (arenaKick (idxFreeU hC s) q)
  have h2 := arenaObs_coincProj_add_not σ τ (torusNear L w)
    (prodRay (arenaKick (idxFreeU hA s) p) (arenaKick (idxFreeU hC s) q))
  linarith [hboxp s hs0 hs, hbox s hs0 hs]

/-- ★★ **The count is `0` while the weight inside the gate has been small.** The pointer of
`torus_two_box_meeting_record` for any relation `r`: if the expectation of the projector along
the uncoupled orbit is at most `ε` up to `t_a` and `2|z| ε t_a ≤ 1/4`, the count is `0` at every
flow time up to `t_a`. -/
theorem coinc_count_zero_of_obs {S' : Type*} [Fintype S'] [DecidableEq S'] (σ' : ν → S')
    (τ' : κ → S') (r : S' → S' → Prop) [DecidableRel r] (hA : A₀.IsHermitian) (hC : C₀.IsHermitian)
    (hG₁ : G₁.IsHermitian) (hf : Function.Periodic f 1) (hg : Function.Periodic g 1)
    (hc : ContDiff ℝ ∞ f) (hcg : ContDiff ℝ ∞ g) (p : GenArena ν) (q : GenArena κ)
    {θ ψ : KTorus} (hθ : hf.lift θ.2 = 0) (hψ : hg.lift ψ.2 = 0)
    (hz : hg.deriv_periodic.lift ψ.2 < 0) (hψ1 : rep ψ.1 = 1 / 12)
    {ε ta : ℝ} (hε0 : 0 ≤ ε)
    (hlo : ∀ s, 0 ≤ s → s ≤ ta →
      arenaObs (coincProj σ' τ' r)
        (prodRay (arenaKick (idxFreeU hA s) p) (arenaKick (idxFreeU hC s) q)) ≤ ε)
    (h₀ : 2 * |hg.deriv_periodic.lift ψ.2| * ε * ta ≤ 1 / 4) :
    ∀ T, 0 ≤ T → T ≤ ta →
      IsTickCount {x : EchoSigma (a * (b + 1) + b) | x.2 ∈ readyArc 2}
        {x : EchoSigma (a * (b + 1) + b) | x.2 ∈ displayArc}
        (fun t => coincFlow e₁ e₂ A₀ C₀ G₁ (coincProj σ' τ' r) hf hg hc hcg t
          ((idxArenaEquiv (prodIdx e₁ e₂) (prodRay p q), θ), ψ)) T 0 := by
  set z := hg.deriv_periodic.lift ψ.2 with hzdef
  have hzabs : |z| = -z := abs_of_neg hz
  have hc0 : (0 : ℝ) ≤ -2 * z := by linarith
  set gn : ℝ → ℝ := fun u =>
    arenaObs (coincProj σ' τ' r)
      (prodRay (arenaKick (idxFreeU hA u) p) (arenaKick (idxFreeU hC u) q)) with hgn
  have hgc : Continuous gn := continuous_arenaObs_prodRay_free hA hC _ p q
  have hg0 : ∀ u, 0 ≤ gn u := fun u => arenaObs_coincProj_prodRay_nonneg σ' τ' _ _ _
  have hγ : ∀ t : ℝ,
      (coincFlow e₁ e₂ A₀ C₀ G₁ (coincProj σ' τ' r) hf hg hc hcg t
          ((idxArenaEquiv (prodIdx e₁ e₂) (prodRay p q), θ), ψ)).2
        = pshift (-2 * z * ∫ u in (0 : ℝ)..t, gn u) ψ := fun t => by
    rw [coincFlow_snd e₁ e₂ hA hC hG₁ (coincProj_isHermitian σ' τ' _) hf hg hc hcg t p q hθ hψ,
      freeShift]
    simp only [arenaKick_idxFreeU_composite hA hC]
    rfl
  intro T hT0 hTa
  refine drift_pointer_count_zero (π := fun x : EchoSigma (a * (b + 1) + b) => x.2) hgc hg0
    hc0 hψ1 hT0 (fun t _ _ => hγ t) ?_
  have h1 : ∫ u in (0 : ℝ)..T, gn u ≤ ∫ _u in (0 : ℝ)..T, ε :=
    intervalIntegral.integral_mono_on hT0 (hgc.intervalIntegrable 0 T)
      (continuous_const.intervalIntegrable 0 T)
      (fun u hu => hlo u hu.1 (hu.2.trans hTa))
  rw [intervalIntegral.integral_const, smul_eq_mul, sub_zero] at h1
  have h2 : -2 * z * ∫ u in (0 : ℝ)..T, gn u ≤ -2 * z * (T * ε) :=
    mul_le_mul_of_nonneg_left h1 hc0
  have h3 : -2 * z * (T * ε) ≤ -2 * z * (ta * ε) :=
    mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hTa hε0) hc0
  rw [hzabs] at h₀
  nlinarith

/-- ★★ **The count is at least `1` once the weight inside the gate has been nearly all for long
enough.** If the expectation of the projector is at least `1 − ε` on `[t_b, t_c]` and
`1/4 < 2|z| (1 − ε)(t_c − t_b)`, the count is at least `1` at every flow time from `t_c` on. -/
theorem coinc_one_le_count_of_obs {S' : Type*} [Fintype S'] [DecidableEq S'] (σ' : ν → S')
    (τ' : κ → S') (r : S' → S' → Prop) [DecidableRel r] (hA : A₀.IsHermitian) (hC : C₀.IsHermitian)
    (hG₁ : G₁.IsHermitian) (hf : Function.Periodic f 1) (hg : Function.Periodic g 1)
    (hc : ContDiff ℝ ∞ f) (hcg : ContDiff ℝ ∞ g) (p : GenArena ν) (q : GenArena κ)
    {θ ψ : KTorus} (hθ : hf.lift θ.2 = 0) (hψ : hg.lift ψ.2 = 0)
    (hz : hg.deriv_periodic.lift ψ.2 < 0) (hψ1 : rep ψ.1 = 1 / 12)
    {ε tb tc : ℝ} (htb : 0 ≤ tb) (hbc : tb ≤ tc)
    (hhi : ∀ s, tb ≤ s → s ≤ tc →
      1 - ε ≤ arenaObs (coincProj σ' τ' r)
        (prodRay (arenaKick (idxFreeU hA s) p) (arenaKick (idxFreeU hC s) q)))
    (h₁ : 1 / 4 < 2 * |hg.deriv_periodic.lift ψ.2| * (1 - ε) * (tc - tb)) :
    ∀ T, tc ≤ T →
      ∃ N : ℕ, 1 ≤ N ∧
        IsTickCount {x : EchoSigma (a * (b + 1) + b) | x.2 ∈ readyArc 2}
          {x : EchoSigma (a * (b + 1) + b) | x.2 ∈ displayArc}
          (fun t => coincFlow e₁ e₂ A₀ C₀ G₁ (coincProj σ' τ' r) hf hg hc hcg t
            ((idxArenaEquiv (prodIdx e₁ e₂) (prodRay p q), θ), ψ)) T N := by
  set z := hg.deriv_periodic.lift ψ.2 with hzdef
  have hzabs : |z| = -z := abs_of_neg hz
  have hc0 : (0 : ℝ) ≤ -2 * z := by linarith
  set gn : ℝ → ℝ := fun u =>
    arenaObs (coincProj σ' τ' r)
      (prodRay (arenaKick (idxFreeU hA u) p) (arenaKick (idxFreeU hC u) q)) with hgn
  have hgc : Continuous gn := continuous_arenaObs_prodRay_free hA hC _ p q
  have hg0 : ∀ u, 0 ≤ gn u := fun u => arenaObs_coincProj_prodRay_nonneg σ' τ' _ _ _
  have hγ : ∀ t : ℝ,
      (coincFlow e₁ e₂ A₀ C₀ G₁ (coincProj σ' τ' r) hf hg hc hcg t
          ((idxArenaEquiv (prodIdx e₁ e₂) (prodRay p q), θ), ψ)).2
        = pshift (-2 * z * ∫ u in (0 : ℝ)..t, gn u) ψ := fun t => by
    rw [coincFlow_snd e₁ e₂ hA hC hG₁ (coincProj_isHermitian σ' τ' _) hf hg hc hcg t p q hθ hψ,
      freeShift]
    simp only [arenaKick_idxFreeU_composite hA hC]
    rfl
  intro T hcT
  have hT0 : 0 ≤ T := (htb.trans hbc).trans hcT
  refine drift_pointer_one_le_count (π := fun x : EchoSigma (a * (b + 1) + b) => x.2) hgc hg0
    hc0 hψ1 hT0 (fun t _ _ => hγ t) ?_
  have hmono : -2 * z * ∫ u in (0 : ℝ)..tc, gn u ≤ -2 * z * ∫ u in (0 : ℝ)..T, gn u :=
    driftShift_mono hgc hg0 hc0 hcT
  have hsplit := intervalIntegral.integral_add_adjacent_intervals (μ := volume)
    (hgc.intervalIntegrable 0 tb) (hgc.intervalIntegrable tb tc)
  have h0b : 0 ≤ ∫ u in (0 : ℝ)..tb, gn u :=
    intervalIntegral.integral_nonneg htb fun u _ => hg0 u
  have hbc' : ∫ _u in tb..tc, (1 - ε) ≤ ∫ u in tb..tc, gn u :=
    intervalIntegral.integral_mono_on hbc (continuous_const.intervalIntegrable tb tc)
      (hgc.intervalIntegrable tb tc) (fun u hu => hhi u hu.1 hu.2)
  rw [intervalIntegral.integral_const, smul_eq_mul] at hbc'
  have h4 : -2 * z * ((tc - tb) * (1 - ε)) ≤ -2 * z * ∫ u in (0 : ℝ)..tc, gn u :=
    mul_le_mul_of_nonneg_left (by linarith) hc0
  rw [hzabs] at h₁
  nlinarith

end TwoBoxes

/-! ### Two clock devices -/

section Meeting

variable {ι S : Type*} [Fintype ι] [DecidableEq ι] [Fintype S] [DecidableEq S] {L : ℕ}
  [NeZero L] {α : ι → Matrix S S ℂ} {β : Matrix S S ℂ} {a b : ℕ}
  (e₁ : ((ι → ZMod L) × S) × Fin 2 ≃ Fin (a + 1))
  (e₂ : ((ι → ZMod L) × S) × Fin 2 ≃ Fin (b + 1)) {f g : ℝ → ℝ}
  {G₁ : Matrix ((((ι → ZMod L) × S) × Fin 2) × (((ι → ZMod L) × S) × Fin 2))
    ((((ι → ZMod L) × S) × Fin 2) × (((ι → ZMod L) × S) × Fin 2)) ℂ}

/-- ★★★ **Two clocks that meet leave a record that persists.** Two flat devices of the lattice
Dirac field as in `torus_clock_meeting_reading`, the second placed at `x₀`; the last pointer,
started at `1/12` with a profile of derivative `z < 0`, coupled to the projector "the two
devices are within `w i` on every axis". With the predicted angles as there, apart on some axis
up to `t_a` and within `w` on every axis on `[t_b, t_c]`, and with `2|z| ε t_a ≤ 1/4` and
`1/4 < 2|z| (1 − ε)(t_c − t_b)`: the pointer's count is `0` at every flow time up to `t_a` and
at least `1` at every flow time from `t_c` on. -/
theorem torus_clock_meeting_record (h : IsCliffordFamily α β) {e₀ : S → ℂ}
    (he : β *ᵥ e₀ = e₀) (hn : star e₀ ⬝ᵥ e₀ = 1) {Jp ν₀ ν₁ : ℝ} (hp0 : 0 < ν₀)
    (hp01 : ν₀ ≤ ν₁) {Jd μ₀ μ₁ : ℝ} (h0 : 0 < μ₀) (h01 : μ₀ ≤ μ₁) (hG₁ : G₁.IsHermitian)
    (hf : Function.Periodic f 1) (hg : Function.Periodic g 1) (hc : ContDiff ℝ ∞ f)
    (hcg : ContDiff ℝ ∞ g)
    -- the first device
    (lop : ι → ℤ) {Np : ι → ℕ} (hNp : ∀ j, 0 < Np j) (hNpL : ∀ j, Np j < L) (kp : ι → ℝ)
    {wp : ι → ℝ} (hwp0 : ∀ j, 0 ≤ wp j)
    (hwp : ∀ m ∈ boxWindowD lop Np, ∀ j, |angleZD L m j - kp j| ≤ wp j)
    -- the second device
    (lod : ι → ℤ) {Nd : ι → ℕ} (hNd : ∀ j, 0 < Nd j) (hNdL : ∀ j, Nd j < L) (kd : ι → ℝ)
    {wd : ι → ℝ} (hwd0 : ∀ j, 0 ≤ wd j)
    (hwd : ∀ m ∈ boxWindowD lod Nd, ∀ j, |angleZD L m j - kd j| ≤ wd j)
    (x₀ : ι → ZMod L)
    -- the fibre
    {θ ψ : KTorus} (hθ : hf.lift θ.2 = 0) (hψ : hg.lift ψ.2 = 0)
    (hz : hg.deriv_periodic.lift ψ.2 < 0) (hψ1 : rep ψ.1 = 1 / 12)
    -- the boxes
    {w δ' δd : ι → ℝ} {c₁ c : ℝ → ι → ℝ} (hδd : ∀ i, 0 ≤ δd i)
    (hγd : ∀ i, Real.cos (δd i) < 1) (hδ' : ∀ i, δd i ≤ δ' i)
    (hw : ∀ i, 2 * δ' i ≤ w i) (hwπ : ∀ i, w i + 2 * δ' i ≤ Real.pi)
    {ε ta tb tc : ℝ}
    (hε : (flatTailD L Jp ν₀ Np wp (fun i => Real.cos (δd i)) tc
        + flatTailD L Jp ν₁ Np wp (fun i => Real.cos (δd i)) tc) / 2
      + (flatTailD L Jd μ₀ Nd wd (fun i => Real.cos (δd i)) tc
        + flatTailD L Jd μ₁ Nd wd (fun i => Real.cos (δd i)) tc) / 2 ≤ ε)
    (hta : 0 ≤ ta) (hab : ta ≤ tb) (hbc : tb ≤ tc)
    (hlevp0 : ∀ s, 0 ≤ s → s ≤ tc → ∀ i, Real.cos (δ' i - δd i)
      ≤ Real.cos (2 * Real.pi / L * groupVelD Jp ν₀ kp i * s - c₁ s i))
    (hlevp1 : ∀ s, 0 ≤ s → s ≤ tc → ∀ i, Real.cos (δ' i - δd i)
      ≤ Real.cos (2 * Real.pi / L * groupVelD Jp ν₁ kp i * s - c₁ s i))
    (hlev0 : ∀ s, 0 ≤ s → s ≤ tc → ∀ i, Real.cos (δ' i - δd i)
      ≤ Real.cos (2 * Real.pi / L * groupVelD Jd μ₀ kd i * s - c s i))
    (hlev1 : ∀ s, 0 ≤ s → s ≤ tc → ∀ i, Real.cos (δ' i - δd i)
      ≤ Real.cos (2 * Real.pi / L * groupVelD Jd μ₁ kd i * s - c s i))
    (hapart : ∀ s, 0 ≤ s → s ≤ ta → ∃ i,
      Real.cos (c₁ s i - (c s i + 2 * Real.pi * (x₀ i).val / L))
        < Real.cos (w i + 2 * δ' i))
    (hnear : ∀ s, tb ≤ s → s ≤ tc → ∀ i, Real.cos (w i - 2 * δ' i)
      ≤ Real.cos (c₁ s i - (c s i + 2 * Real.pi * (x₀ i).val / L)))
    (h₀ : 2 * |hg.deriv_periodic.lift ψ.2| * ε * ta ≤ 1 / 4)
    (h₁ : 1 / 4 < 2 * |hg.deriv_periodic.lift ψ.2| * (1 - ε) * (tc - tb)) :
    (∀ T, 0 ≤ T → T ≤ ta →
        IsTickCount {x : EchoSigma (a * (b + 1) + b) | x.2 ∈ readyArc 2}
          {x : EchoSigma (a * (b + 1) + b) | x.2 ∈ displayArc}
          (fun t => coincFlow e₁ e₂ (deviceHamD (L := L) α β Jp ν₀ ν₁)
            (deviceHamD (L := L) α β Jd μ₀ μ₁) G₁
            (coincProj (deviceSiteD (ι := ι) (S := S) (L := L))
              (shiftedDeviceSiteD (S := S) x₀) (torusNear L w))
            hf hg hc hcg t
            ((idxArenaEquiv (prodIdx e₁ e₂)
              (prodRay
                (Projectivization.mk ℂ _ (flatDevicePacketD_ne_zero (L := L) (J := Jp) h he hn
                  hp0 (lt_of_lt_of_le hp0 hp01) lop hNp hNpL 0))
                (Projectivization.mk ℂ _ (flatDevicePacketD_ne_zero (L := L) (J := Jd) h he hn
                  h0 (lt_of_lt_of_le h0 h01) lod hNd hNdL 0))), θ), ψ)) T 0)
      ∧ ∀ T, tc ≤ T →
        ∃ N : ℕ, 1 ≤ N ∧
          IsTickCount {x : EchoSigma (a * (b + 1) + b) | x.2 ∈ readyArc 2}
            {x : EchoSigma (a * (b + 1) + b) | x.2 ∈ displayArc}
            (fun t => coincFlow e₁ e₂ (deviceHamD (L := L) α β Jp ν₀ ν₁)
              (deviceHamD (L := L) α β Jd μ₀ μ₁) G₁
              (coincProj (deviceSiteD (ι := ι) (S := S) (L := L))
                (shiftedDeviceSiteD (S := S) x₀) (torusNear L w))
              hf hg hc hcg t
              ((idxArenaEquiv (prodIdx e₁ e₂)
                (prodRay
                  (Projectivization.mk ℂ _ (flatDevicePacketD_ne_zero (L := L) (J := Jp) h he
                    hn hp0 (lt_of_lt_of_le hp0 hp01) lop hNp hNpL 0))
                  (Projectivization.mk ℂ _ (flatDevicePacketD_ne_zero (L := L) (J := Jd) h he
                    hn h0 (lt_of_lt_of_le h0 h01) lod hNd hNdL 0))), θ), ψ)) T N := by
  have h1 : 0 < μ₁ := lt_of_lt_of_le h0 h01
  have hp1 : 0 < ν₁ := lt_of_lt_of_le hp0 hp01
  have hπ : ∀ i, δ' i ≤ Real.pi := fun i => by linarith [hδd i, hδ' i, hw i, hwπ i]
  have hδ'0 : ∀ i, 0 ≤ δ' i := fun i => (hδd i).trans (hδ' i)
  refine torus_two_box_meeting_record e₁ e₂ (deviceSiteD (ι := ι) (S := S) (L := L))
    (shiftedDeviceSiteD (S := S) x₀)
    (deviceHamD_isHermitian (L := L) h Jp ν₀ ν₁)
    (deviceHamD_isHermitian (L := L) h Jd μ₀ μ₁) hG₁ hf hg hc hcg _ _ hθ hψ hz hψ1 hδ'0 hw hwπ
    (x := c₁) (y := fun s i => c s i + 2 * Real.pi * (x₀ i).val / L)
    (εp := (flatTailD L Jp ν₀ Np wp (fun i => Real.cos (δd i)) tc
        + flatTailD L Jp ν₁ Np wp (fun i => Real.cos (δd i)) tc) / 2)
    (εc := (flatTailD L Jd μ₀ Nd wd (fun i => Real.cos (δd i)) tc
        + flatTailD L Jd μ₁ Nd wd (fun i => Real.cos (δd i)) tc) / 2)
    hε hta hab hbc (fun s hs0 hs => ?_) (fun s hs0 hs => ?_) hapart hnear h₀ h₁
  · -- the first device's place
    have hb := one_sub_sum_arenaObs_torusArcBox_flatDevice_le (L := L) h he hn hp0 hp1 lop
      hNp hNpL kp hwp0 hwp hδd hγd hδ' hπ hs0 (hlevp0 s hs0 hs) (hlevp1 s hs0 hs)
    have m0 := flatTailD_mono (L := L) (J := Jp) hp0 Np hwp0 hγd hs
    have m1 := flatTailD_mono (L := L) (J := Jp) hp1 Np hwp0 hγd hs
    linarith
  · -- the second device's place
    rw [sum_arenaObs_siteSel_shiftedDeviceSiteD]
    have hb := one_sub_sum_arenaObs_torusArcBox_flatDevice_le (L := L) h he hn h0 h1 lod hNd
      hNdL kd hwd0 hwd hδd hγd hδ' hπ hs0 (hlev0 s hs0 hs) (hlev1 s hs0 hs)
    have m0 := flatTailD_mono (L := L) (J := Jd) h0 Nd hwd0 hγd hs
    have m1 := flatTailD_mono (L := L) (J := Jd) h1 Nd hwd0 hγd hs
    linarith

/-- ★★ **Two clocks that do not meet leave no record.** Two flat devices as in
`torus_clock_meeting_record`, with their predicted angles apart on some axis at every flow time
up to `t_a` and `2|z| ε t_a ≤ 1/4`: the pointer's count is `0` at every flow time up to
`t_a`. -/
theorem torus_clock_apart_record (h : IsCliffordFamily α β) {e₀ : S → ℂ}
    (he : β *ᵥ e₀ = e₀) (hn : star e₀ ⬝ᵥ e₀ = 1) {Jp ν₀ ν₁ : ℝ} (hp0 : 0 < ν₀)
    (hp01 : ν₀ ≤ ν₁) {Jd μ₀ μ₁ : ℝ} (h0 : 0 < μ₀) (h01 : μ₀ ≤ μ₁) (hG₁ : G₁.IsHermitian)
    (hf : Function.Periodic f 1) (hg : Function.Periodic g 1) (hc : ContDiff ℝ ∞ f)
    (hcg : ContDiff ℝ ∞ g)
    (lop : ι → ℤ) {Np : ι → ℕ} (hNp : ∀ j, 0 < Np j) (hNpL : ∀ j, Np j < L) (kp : ι → ℝ)
    {wp : ι → ℝ} (hwp0 : ∀ j, 0 ≤ wp j)
    (hwp : ∀ m ∈ boxWindowD lop Np, ∀ j, |angleZD L m j - kp j| ≤ wp j)
    (lod : ι → ℤ) {Nd : ι → ℕ} (hNd : ∀ j, 0 < Nd j) (hNdL : ∀ j, Nd j < L) (kd : ι → ℝ)
    {wd : ι → ℝ} (hwd0 : ∀ j, 0 ≤ wd j)
    (hwd : ∀ m ∈ boxWindowD lod Nd, ∀ j, |angleZD L m j - kd j| ≤ wd j)
    (x₀ : ι → ZMod L)
    {θ ψ : KTorus} (hθ : hf.lift θ.2 = 0) (hψ : hg.lift ψ.2 = 0)
    (hz : hg.deriv_periodic.lift ψ.2 < 0) (hψ1 : rep ψ.1 = 1 / 12)
    {w δ' δd : ι → ℝ} {c₁ c : ℝ → ι → ℝ} (hδd : ∀ i, 0 ≤ δd i)
    (hγd : ∀ i, Real.cos (δd i) < 1) (hδ' : ∀ i, δd i ≤ δ' i)
    (hw : ∀ i, 2 * δ' i ≤ w i) (hwπ : ∀ i, w i + 2 * δ' i ≤ Real.pi)
    {ε ta : ℝ} (hε0 : 0 ≤ ε)
    (hε : (flatTailD L Jp ν₀ Np wp (fun i => Real.cos (δd i)) ta
        + flatTailD L Jp ν₁ Np wp (fun i => Real.cos (δd i)) ta) / 2
      + (flatTailD L Jd μ₀ Nd wd (fun i => Real.cos (δd i)) ta
        + flatTailD L Jd μ₁ Nd wd (fun i => Real.cos (δd i)) ta) / 2 ≤ ε)
    (hlevp0 : ∀ s, 0 ≤ s → s ≤ ta → ∀ i, Real.cos (δ' i - δd i)
      ≤ Real.cos (2 * Real.pi / L * groupVelD Jp ν₀ kp i * s - c₁ s i))
    (hlevp1 : ∀ s, 0 ≤ s → s ≤ ta → ∀ i, Real.cos (δ' i - δd i)
      ≤ Real.cos (2 * Real.pi / L * groupVelD Jp ν₁ kp i * s - c₁ s i))
    (hlev0 : ∀ s, 0 ≤ s → s ≤ ta → ∀ i, Real.cos (δ' i - δd i)
      ≤ Real.cos (2 * Real.pi / L * groupVelD Jd μ₀ kd i * s - c s i))
    (hlev1 : ∀ s, 0 ≤ s → s ≤ ta → ∀ i, Real.cos (δ' i - δd i)
      ≤ Real.cos (2 * Real.pi / L * groupVelD Jd μ₁ kd i * s - c s i))
    (hapart : ∀ s, 0 ≤ s → s ≤ ta → ∃ i,
      Real.cos (c₁ s i - (c s i + 2 * Real.pi * (x₀ i).val / L))
        < Real.cos (w i + 2 * δ' i))
    (h₀ : 2 * |hg.deriv_periodic.lift ψ.2| * ε * ta ≤ 1 / 4) :
    ∀ T, 0 ≤ T → T ≤ ta →
      IsTickCount {x : EchoSigma (a * (b + 1) + b) | x.2 ∈ readyArc 2}
        {x : EchoSigma (a * (b + 1) + b) | x.2 ∈ displayArc}
        (fun t => coincFlow e₁ e₂ (deviceHamD (L := L) α β Jp ν₀ ν₁)
          (deviceHamD (L := L) α β Jd μ₀ μ₁) G₁
          (coincProj (deviceSiteD (ι := ι) (S := S) (L := L))
            (shiftedDeviceSiteD (S := S) x₀) (torusNear L w))
          hf hg hc hcg t
          ((idxArenaEquiv (prodIdx e₁ e₂)
            (prodRay
              (Projectivization.mk ℂ _ (flatDevicePacketD_ne_zero (L := L) (J := Jp) h he hn
                hp0 (lt_of_lt_of_le hp0 hp01) lop hNp hNpL 0))
              (Projectivization.mk ℂ _ (flatDevicePacketD_ne_zero (L := L) (J := Jd) h he hn
                h0 (lt_of_lt_of_le h0 h01) lod hNd hNdL 0))), θ), ψ)) T 0 := by
  have h1 : 0 < μ₁ := lt_of_lt_of_le h0 h01
  have hp1 : 0 < ν₁ := lt_of_lt_of_le hp0 hp01
  have hπ : ∀ i, δ' i ≤ Real.pi := fun i => by linarith [hδd i, hδ' i, hw i, hwπ i]
  have hδ'0 : ∀ i, 0 ≤ δ' i := fun i => (hδd i).trans (hδ' i)
  refine torus_two_box_apart_record e₁ e₂ (deviceSiteD (ι := ι) (S := S) (L := L))
    (shiftedDeviceSiteD (S := S) x₀)
    (deviceHamD_isHermitian (L := L) h Jp ν₀ ν₁)
    (deviceHamD_isHermitian (L := L) h Jd μ₀ μ₁) hG₁ hf hg hc hcg _ _ hθ hψ hz hψ1 hδ'0 hw hwπ
    (x := c₁) (y := fun s i => c s i + 2 * Real.pi * (x₀ i).val / L)
    (εp := (flatTailD L Jp ν₀ Np wp (fun i => Real.cos (δd i)) ta
        + flatTailD L Jp ν₁ Np wp (fun i => Real.cos (δd i)) ta) / 2)
    (εc := (flatTailD L Jd μ₀ Nd wd (fun i => Real.cos (δd i)) ta
        + flatTailD L Jd μ₁ Nd wd (fun i => Real.cos (δd i)) ta) / 2)
    hε0 hε (fun s hs0 hs => ?_) (fun s hs0 hs => ?_) hapart h₀
  · have hb := one_sub_sum_arenaObs_torusArcBox_flatDevice_le (L := L) h he hn hp0 hp1 lop
      hNp hNpL kp hwp0 hwp hδd hγd hδ' hπ hs0 (hlevp0 s hs0 hs) (hlevp1 s hs0 hs)
    have m0 := flatTailD_mono (L := L) (J := Jp) hp0 Np hwp0 hγd hs
    have m1 := flatTailD_mono (L := L) (J := Jp) hp1 Np hwp0 hγd hs
    linarith
  · rw [sum_arenaObs_siteSel_shiftedDeviceSiteD]
    have hb := one_sub_sum_arenaObs_torusArcBox_flatDevice_le (L := L) h he hn h0 h1 lod hNd
      hNdL kd hwd0 hwd hδd hγd hδ' hπ hs0 (hlev0 s hs0 hs) (hlev1 s hs0 hs)
    have m0 := flatTailD_mono (L := L) (J := Jd) h0 Nd hwd0 hγd hs
    have m1 := flatTailD_mono (L := L) (J := Jd) h1 Nd hwd0 hγd hs
    linarith

/-- ★★ **Two clocks apart: the weight inside the gate is small.** Two flat devices as in
`torus_clock_apart_record`, before any pointer: the expectation of "the two devices are within
`w` on every axis" along the uncoupled orbit is at most `ε` up to `t_a`. -/
theorem torus_clock_apart_obs (h : IsCliffordFamily α β) {e₀ : S → ℂ}
    (he : β *ᵥ e₀ = e₀) (hn : star e₀ ⬝ᵥ e₀ = 1) {Jp ν₀ ν₁ : ℝ} (hp0 : 0 < ν₀)
    (hp01 : ν₀ ≤ ν₁) {Jd μ₀ μ₁ : ℝ} (h0 : 0 < μ₀) (h01 : μ₀ ≤ μ₁)
    (lop : ι → ℤ) {Np : ι → ℕ} (hNp : ∀ j, 0 < Np j) (hNpL : ∀ j, Np j < L) (kp : ι → ℝ)
    {wp : ι → ℝ} (hwp0 : ∀ j, 0 ≤ wp j)
    (hwp : ∀ m ∈ boxWindowD lop Np, ∀ j, |angleZD L m j - kp j| ≤ wp j)
    (lod : ι → ℤ) {Nd : ι → ℕ} (hNd : ∀ j, 0 < Nd j) (hNdL : ∀ j, Nd j < L) (kd : ι → ℝ)
    {wd : ι → ℝ} (hwd0 : ∀ j, 0 ≤ wd j)
    (hwd : ∀ m ∈ boxWindowD lod Nd, ∀ j, |angleZD L m j - kd j| ≤ wd j)
    (x₀ : ι → ZMod L)
    {w δ' δd : ι → ℝ} {c₁ c : ℝ → ι → ℝ} (hδd : ∀ i, 0 ≤ δd i)
    (hγd : ∀ i, Real.cos (δd i) < 1) (hδ' : ∀ i, δd i ≤ δ' i)
    (hw : ∀ i, 2 * δ' i ≤ w i) (hwπ : ∀ i, w i + 2 * δ' i ≤ Real.pi)
    {ε ta : ℝ}
    (hε : (flatTailD L Jp ν₀ Np wp (fun i => Real.cos (δd i)) ta
        + flatTailD L Jp ν₁ Np wp (fun i => Real.cos (δd i)) ta) / 2
      + (flatTailD L Jd μ₀ Nd wd (fun i => Real.cos (δd i)) ta
        + flatTailD L Jd μ₁ Nd wd (fun i => Real.cos (δd i)) ta) / 2 ≤ ε)
    (hlevp0 : ∀ s, 0 ≤ s → s ≤ ta → ∀ i, Real.cos (δ' i - δd i)
      ≤ Real.cos (2 * Real.pi / L * groupVelD Jp ν₀ kp i * s - c₁ s i))
    (hlevp1 : ∀ s, 0 ≤ s → s ≤ ta → ∀ i, Real.cos (δ' i - δd i)
      ≤ Real.cos (2 * Real.pi / L * groupVelD Jp ν₁ kp i * s - c₁ s i))
    (hlev0 : ∀ s, 0 ≤ s → s ≤ ta → ∀ i, Real.cos (δ' i - δd i)
      ≤ Real.cos (2 * Real.pi / L * groupVelD Jd μ₀ kd i * s - c s i))
    (hlev1 : ∀ s, 0 ≤ s → s ≤ ta → ∀ i, Real.cos (δ' i - δd i)
      ≤ Real.cos (2 * Real.pi / L * groupVelD Jd μ₁ kd i * s - c s i))
    (hapart : ∀ s, 0 ≤ s → s ≤ ta → ∃ i,
      Real.cos (c₁ s i - (c s i + 2 * Real.pi * (x₀ i).val / L))
        < Real.cos (w i + 2 * δ' i)) :
    ∀ s, 0 ≤ s → s ≤ ta →
      arenaObs (coincProj (deviceSiteD (ι := ι) (S := S) (L := L))
          (shiftedDeviceSiteD (S := S) x₀) (torusNear L w))
        (prodRay
          (arenaKick (idxFreeU (deviceHamD_isHermitian (L := L) h Jp ν₀ ν₁) s)
            (Projectivization.mk ℂ _ (flatDevicePacketD_ne_zero (L := L) (J := Jp) h he hn
              hp0 (lt_of_lt_of_le hp0 hp01) lop hNp hNpL 0)))
          (arenaKick (idxFreeU (deviceHamD_isHermitian (L := L) h Jd μ₀ μ₁) s)
            (Projectivization.mk ℂ _ (flatDevicePacketD_ne_zero (L := L) (J := Jd) h he hn
              h0 (lt_of_lt_of_le h0 h01) lod hNd hNdL 0)))) ≤ ε := by
  have h1 : 0 < μ₁ := lt_of_lt_of_le h0 h01
  have hp1 : 0 < ν₁ := lt_of_lt_of_le hp0 hp01
  have hπ : ∀ i, δ' i ≤ Real.pi := fun i => by linarith [hδd i, hδ' i, hw i, hwπ i]
  have hδ'0 : ∀ i, 0 ≤ δ' i := fun i => (hδd i).trans (hδ' i)
  refine torus_two_box_apart_obs (deviceSiteD (ι := ι) (S := S) (L := L))
    (shiftedDeviceSiteD (S := S) x₀)
    (deviceHamD_isHermitian (L := L) h Jp ν₀ ν₁)
    (deviceHamD_isHermitian (L := L) h Jd μ₀ μ₁) _ _ hδ'0 hw hwπ
    (x := c₁) (y := fun s i => c s i + 2 * Real.pi * (x₀ i).val / L)
    (εp := (flatTailD L Jp ν₀ Np wp (fun i => Real.cos (δd i)) ta
        + flatTailD L Jp ν₁ Np wp (fun i => Real.cos (δd i)) ta) / 2)
    (εc := (flatTailD L Jd μ₀ Nd wd (fun i => Real.cos (δd i)) ta
        + flatTailD L Jd μ₁ Nd wd (fun i => Real.cos (δd i)) ta) / 2)
    hε (fun s hs0 hs => ?_) (fun s hs0 hs => ?_) hapart
  · have hb := one_sub_sum_arenaObs_torusArcBox_flatDevice_le (L := L) h he hn hp0 hp1 lop
      hNp hNpL kp hwp0 hwp hδd hγd hδ' hπ hs0 (hlevp0 s hs0 hs) (hlevp1 s hs0 hs)
    have m0 := flatTailD_mono (L := L) (J := Jp) hp0 Np hwp0 hγd hs
    have m1 := flatTailD_mono (L := L) (J := Jp) hp1 Np hwp0 hγd hs
    linarith
  · rw [sum_arenaObs_siteSel_shiftedDeviceSiteD]
    have hb := one_sub_sum_arenaObs_torusArcBox_flatDevice_le (L := L) h he hn h0 h1 lod hNd
      hNdL kd hwd0 hwd hδd hγd hδ' hπ hs0 (hlev0 s hs0 hs) (hlev1 s hs0 hs)
    have m0 := flatTailD_mono (L := L) (J := Jd) h0 Nd hwd0 hγd hs
    have m1 := flatTailD_mono (L := L) (J := Jd) h1 Nd hwd0 hγd hs
    linarith

/-- ★★ **Two clocks near: the weight inside the gate is nearly all.** Two flat devices as in
`torus_clock_meeting_record`, before any pointer: with the predicted angles within `w` on every
axis on `[t_b, t_c]`, the expectation of the projector along the uncoupled orbit is at least
`1 − ε` there. -/
theorem torus_clock_near_obs (h : IsCliffordFamily α β) {e₀ : S → ℂ}
    (he : β *ᵥ e₀ = e₀) (hn : star e₀ ⬝ᵥ e₀ = 1) {Jp ν₀ ν₁ : ℝ} (hp0 : 0 < ν₀)
    (hp01 : ν₀ ≤ ν₁) {Jd μ₀ μ₁ : ℝ} (h0 : 0 < μ₀) (h01 : μ₀ ≤ μ₁)
    (lop : ι → ℤ) {Np : ι → ℕ} (hNp : ∀ j, 0 < Np j) (hNpL : ∀ j, Np j < L) (kp : ι → ℝ)
    {wp : ι → ℝ} (hwp0 : ∀ j, 0 ≤ wp j)
    (hwp : ∀ m ∈ boxWindowD lop Np, ∀ j, |angleZD L m j - kp j| ≤ wp j)
    (lod : ι → ℤ) {Nd : ι → ℕ} (hNd : ∀ j, 0 < Nd j) (hNdL : ∀ j, Nd j < L) (kd : ι → ℝ)
    {wd : ι → ℝ} (hwd0 : ∀ j, 0 ≤ wd j)
    (hwd : ∀ m ∈ boxWindowD lod Nd, ∀ j, |angleZD L m j - kd j| ≤ wd j)
    (x₀ : ι → ZMod L)
    {w δ' δd : ι → ℝ} {c₁ c : ℝ → ι → ℝ} (hδd : ∀ i, 0 ≤ δd i)
    (hγd : ∀ i, Real.cos (δd i) < 1) (hδ' : ∀ i, δd i ≤ δ' i)
    (hw : ∀ i, 2 * δ' i ≤ w i) (hwπ : ∀ i, w i + 2 * δ' i ≤ Real.pi)
    {ε tb tc : ℝ}
    (hε : (flatTailD L Jp ν₀ Np wp (fun i => Real.cos (δd i)) tc
        + flatTailD L Jp ν₁ Np wp (fun i => Real.cos (δd i)) tc) / 2
      + (flatTailD L Jd μ₀ Nd wd (fun i => Real.cos (δd i)) tc
        + flatTailD L Jd μ₁ Nd wd (fun i => Real.cos (δd i)) tc) / 2 ≤ ε)
    (htb : 0 ≤ tb)
    (hlevp0 : ∀ s, 0 ≤ s → s ≤ tc → ∀ i, Real.cos (δ' i - δd i)
      ≤ Real.cos (2 * Real.pi / L * groupVelD Jp ν₀ kp i * s - c₁ s i))
    (hlevp1 : ∀ s, 0 ≤ s → s ≤ tc → ∀ i, Real.cos (δ' i - δd i)
      ≤ Real.cos (2 * Real.pi / L * groupVelD Jp ν₁ kp i * s - c₁ s i))
    (hlev0 : ∀ s, 0 ≤ s → s ≤ tc → ∀ i, Real.cos (δ' i - δd i)
      ≤ Real.cos (2 * Real.pi / L * groupVelD Jd μ₀ kd i * s - c s i))
    (hlev1 : ∀ s, 0 ≤ s → s ≤ tc → ∀ i, Real.cos (δ' i - δd i)
      ≤ Real.cos (2 * Real.pi / L * groupVelD Jd μ₁ kd i * s - c s i))
    (hnear : ∀ s, tb ≤ s → s ≤ tc → ∀ i, Real.cos (w i - 2 * δ' i)
      ≤ Real.cos (c₁ s i - (c s i + 2 * Real.pi * (x₀ i).val / L))) :
    ∀ s, tb ≤ s → s ≤ tc →
      1 - ε ≤ arenaObs (coincProj (deviceSiteD (ι := ι) (S := S) (L := L))
          (shiftedDeviceSiteD (S := S) x₀) (torusNear L w))
        (prodRay
          (arenaKick (idxFreeU (deviceHamD_isHermitian (L := L) h Jp ν₀ ν₁) s)
            (Projectivization.mk ℂ _ (flatDevicePacketD_ne_zero (L := L) (J := Jp) h he hn
              hp0 (lt_of_lt_of_le hp0 hp01) lop hNp hNpL 0)))
          (arenaKick (idxFreeU (deviceHamD_isHermitian (L := L) h Jd μ₀ μ₁) s)
            (Projectivization.mk ℂ _ (flatDevicePacketD_ne_zero (L := L) (J := Jd) h he hn
              h0 (lt_of_lt_of_le h0 h01) lod hNd hNdL 0)))) := by
  have h1 : 0 < μ₁ := lt_of_lt_of_le h0 h01
  have hp1 : 0 < ν₁ := lt_of_lt_of_le hp0 hp01
  have hπ : ∀ i, δ' i ≤ Real.pi := fun i => by linarith [hδd i, hδ' i, hw i, hwπ i]
  have hδ'0 : ∀ i, 0 ≤ δ' i := fun i => (hδd i).trans (hδ' i)
  refine torus_two_box_near_obs (deviceSiteD (ι := ι) (S := S) (L := L))
    (shiftedDeviceSiteD (S := S) x₀)
    (deviceHamD_isHermitian (L := L) h Jp ν₀ ν₁)
    (deviceHamD_isHermitian (L := L) h Jd μ₀ μ₁) _ _ hδ'0 hw hwπ
    (x := c₁) (y := fun s i => c s i + 2 * Real.pi * (x₀ i).val / L)
    (εp := (flatTailD L Jp ν₀ Np wp (fun i => Real.cos (δd i)) tc
        + flatTailD L Jp ν₁ Np wp (fun i => Real.cos (δd i)) tc) / 2)
    (εc := (flatTailD L Jd μ₀ Nd wd (fun i => Real.cos (δd i)) tc
        + flatTailD L Jd μ₁ Nd wd (fun i => Real.cos (δd i)) tc) / 2)
    hε htb (fun s hs0 hs => ?_) (fun s hs0 hs => ?_) hnear
  · have hb := one_sub_sum_arenaObs_torusArcBox_flatDevice_le (L := L) h he hn hp0 hp1 lop
      hNp hNpL kp hwp0 hwp hδd hγd hδ' hπ hs0 (hlevp0 s hs0 hs) (hlevp1 s hs0 hs)
    have m0 := flatTailD_mono (L := L) (J := Jp) hp0 Np hwp0 hγd hs
    have m1 := flatTailD_mono (L := L) (J := Jp) hp1 Np hwp0 hγd hs
    linarith
  · rw [sum_arenaObs_siteSel_shiftedDeviceSiteD]
    have hb := one_sub_sum_arenaObs_torusArcBox_flatDevice_le (L := L) h he hn h0 h1 lod hNd
      hNdL kd hwd0 hwd hδd hγd hδ' hπ hs0 (hlev0 s hs0 hs) (hlev1 s hs0 hs)
    have m0 := flatTailD_mono (L := L) (J := Jd) h0 Nd hwd0 hγd hs
    have m1 := flatTailD_mono (L := L) (J := Jd) h1 Nd hwd0 hγd hs
    linarith

end Meeting

end CSD.RecordLayer
